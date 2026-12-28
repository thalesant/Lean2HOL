(* A written claim can include several judgments over one archive.
   The predicate on transactions can fix just the written data, leaving
   auxiliary witnesses free. It sees neither the ceiling nor the table. *)
let LH_VALIDATED_CLAIM = new_definition
 `lh_validated_claim test m gs r cap ds <=>
    test (MAP FST ds) /\ lh_wr_validations lh_catalog cap [] ds /\
    ALL (lh_derives (lh_wr_run [] (MAP lh_wr_node ds)) m r cap) gs`;;

let LH_FS_NODE = new_definition
 `lh_fs_node (d:lh_tx#(num->num)#(num->num)list) =
    let f = lh_fs_at (FST d) (lh_wr_public_items (FST d)) in
    (FST d,f (FST (SND d)),MAP f (SND (SND d)))`;;

let LH_FS_NODES = prove
 (`!ds. MAP lh_wr_node (MAP lh_fs_node ds) = MAP lh_fs_record (MAP lh_wr_node ds) /\
        MAP FST (MAP lh_fs_node ds) = MAP FST ds /\
        ALL (\d. lh_fs (FST (SND d)) /\ ALL lh_fs (SND (SND d))) (MAP lh_fs_node ds)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; ALL] THEN
  REWRITE_TAC[LH_FS_NODE; LET_DEF; LET_END_DEF; LH_WR_NODE; LH_FS_RECORD;
              MAP; FST; SND; LH_FS_AT_SPEC; ALL_MAP; o_DEF] THEN
  REWRITE_TAC[GSYM ALL_MEM; LH_FS_AT_SPEC]);;

let LH_FINITE_NODES = prove
 (`!ds cap. lh_wr_validations lh_catalog cap [] ds ==>
     let l = MAP lh_wr_node ds and u = MAP lh_wr_node (MAP lh_fs_node ds) in
     lh_wr_validations lh_catalog cap [] (MAP lh_fs_node ds) /\
     MAP lh_wr_record u = MAP lh_wr_record l /\ lh_wr_run [] u = lh_wr_run [] l /\
     !k:num->A->bool raw. lh_wr_table k raw u = lh_wr_table k raw l /\
                        (lh_wr_tests k raw u <=> lh_wr_tests k raw l)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WR_EXTRACT; LH_FS_NODES] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `MAP lh_wr_node ds` LH_FINITE_WITNESSES) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GSYM LH_WR_PREFIX; LH_WR_TABLE] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `cap:num`]
          LH_WR_POSTULATES) THEN ASM_MESON_TAC[]);;

let LH_RAISE_CLAIM_LIST = prove
 (`!test m gs r cap ds.
    lh_validated_claim test m gs r cap ds
    ==> !n. cap <= n ==> lh_validated_claim test m gs r n ds`,
  REWRITE_TAC[LH_VALIDATED_CLAIM; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_PROGRAM_CEILING) THEN
  ASM_MESON_TAC[]);;

let LH_POLY_VALIDATIONS = prove
 (`!test m gs.
    (!s. lh_fs s ==> ?b. !cap. b <= cap ==>
       ?ds. lh_validated_claim test m gs s cap ds)
    <=> !r. ?ds b.
       ALL (\d. lh_fs (FST (SND d)) /\ ALL lh_fs (SND (SND d))) ds /\
       !cap. b <= cap ==> lh_validated_claim test m gs r cap ds`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `r:num->num` THEN
    MP_TAC(SPECL [`m:num`; `r:num->num`] LH_SCOPED_CLAIM) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num->num` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP (SPEC `s:num->num` th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` (MP_TAC o SPEC `b:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [LH_VALIDATED_CLAIM] THEN
    DISCH_THEN(X_CHOOSE_THEN `ds:(lh_tx#(num->num)#(num->num)list)list` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_FINITE_NODES) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`MAP lh_fs_node ds`; `b:num`] THEN
    REWRITE_TAC[LH_FS_NODES] THEN MATCH_MP_TAC LH_RAISE_CLAIM_LIST THEN
    ASM_REWRITE_TAC[LH_VALIDATED_CLAIM; LH_FS_NODES];
    MESON_TAC[]]);;

let LH_VALIDATED_MEANINGS = prove
 (`!k:num->A->bool test m gs r cap ds raw.
    let l = MAP lh_wr_node ds in
    let e = lh_wr_run [] l and w = lh_wr_table k raw l in
    oc_sizes k /\ lh_validated_claim test m gs r cap ds /\ lh_wr_tests k raw l
    ==> lh_interpretation k e w /\
        (?q. lh_schemes k w e m r cap q /\ ALL (lh_meaning k w r q) gs) /\
        (!xs ys. ds = APPEND xs ys ==>
          let old = lh_wr_run [] (MAP lh_wr_node xs) in
          let u = lh_wr_table k raw (MAP lh_wr_node xs) in
          lh_interpretation k old u /\ lh_agrees (lh_vocab old) u w)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_VALIDATED_CLAIM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `cap:num`;
                 `ds:(lh_tx#(num->num)#(num->num)list)list`] LH_VALIDATED_HISTORY) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_INTERPRETATION]) THEN
  REWRITE_TAC[LH_LIVE; LH_REALIZATION; LH_MEETS; LH_STABLE] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `r:num->num`; `cap:num`] o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `lh_wr_table (k:num->A->bool) raw (MAP lh_wr_node ds)`)) THEN
  REWRITE_TAC[LH_AGREES_REFL] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:lh_entry list->num->lh_term->lh_level->num->lh_term->bool`) THEN
  EXISTS_TAC `q:lh_entry list->num->lh_term->lh_level->num->lh_term->bool` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  ASM_MESON_TAC[REWRITE_RULE[SUBSET; IN] LH_DERIVATION_SOUND]);;

(* The proposition and its proof share the same checked keys. *)
let LH_POLY_COMPILE = prove
 (`!k:num->A->bool test m g p t.
    let gs = [lh_eq g p p (lh_sort_tm lh_zero); lh_eq g t t p] in
    oc_sizes k /\
    (!s. lh_fs s ==> ?b. !cap. b <= cap ==>
       ?ds. lh_validated_claim test m gs s cap ds)
    ==> !r. ?ds b.
       ALL (\d. lh_fs (FST (SND d)) /\ ALL lh_fs (SND (SND d))) ds /\
       (!cap. b <= cap ==> lh_validated_claim test m gs r cap ds) /\
       (!raw. let l = MAP lh_wr_node ds in
              let w = lh_wr_table k raw l in
         lh_wr_tests k raw l ==>
         !d. lh_fits k w r g d ==>
             lh_eval k w r d p IN lh_class k 0 /\
             lh_eval k w r d t IN lh_el k (lh_eval k w r d p) /\
             lh_code_holds k (lh_eval k w r d p))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o GEN_REWRITE_RULE I [LH_POLY_VALIDATIONS])) THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:num`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[LH_VALIDATED_CLAIM; ALL] th)) THEN
  MATCH_MP_TAC LH_COMPILE_HOLDS THEN
  MAP_EVERY EXISTS_TAC [`lh_wr_run [] (MAP lh_wr_node ds)`; `m:num`; `b:num`] THEN
  ASM_REWRITE_TAC[LH_HAS] THEN
  ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_VALIDATED_MEANINGS]);;
