let LH_HEADER_FIBRE = prove
 (`!k:num->A->bool w v y e m r cap fs ps h f j c qs ds is xs d js.
    lh_ctor_site k w v y e m r cap fs ps h f j c qs ds is /\
    lh_walk_fields k w r (\i. lh_star k) (lh_pars f) xs d /\
    lh_index_spine k (lh_eval k w r) d (lh_indices f) js
    ==> lh_restored_fibre k (lh_leval r (lh_height f)) (lh_name f) (list_of_seq r m) xs js
        (lh_ctor_meanings k v r d f)
        (lh_run_args k (y (lh_global (lh_name f) (list_of_seq r m)) []) (APPEND xs js))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_SITE_HEADER_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  SUBGOAL_THEN `lh_header_ok e m r cap ps h f` MP_TAC THENL
   [ASM_MESON_TAC[LH_CHECK_FAMILIES; GSYM ALL_MEM]; ALL_TAC] THEN
  REWRITE_TAC[LH_HEADER_OK;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ps:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`[]:lh_entry list`;`lh_pars f`;
    `\i:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`] LH_ALIGN_WALK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LH_FITS_EMPTY] THEN ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN FIRST_ASSUM(MP_TAC o SPECL [`xs:A list`;
    `d:num->A`;`js:A list`] o GEN_REWRITE_RULE I [LH_OWNER_LAWS]) THEN
  ASM_REWRITE_TAC[]);;

let LH_ISSUED_FIBRE = prove
 (`!k:num->A->bool y e f j i.
    lh_ctor_data k y e /\ lh_listed e f /\ j < LENGTH (lh_ctors f) /\
    MEM (lh_checked (lh_cname (EL j (lh_ctors f))) [i]) e
    ==> ?w v r. oc_sizes k /\ r 0 = i /\
        v (lh_global (lh_name f) [i]) = y (lh_global (lh_name f) [i]) /\
        !xs d js. lh_walk_fields k w r (\p. lh_star k) (lh_pars f) xs d /\
          lh_index_spine k (lh_eval k w r) d (lh_indices f) js
          ==> lh_restored_fibre k (lh_leval r (lh_height f)) (lh_name f) [i] xs js
              (lh_ctor_meanings k v r d f)
              (lh_run_args k (y (lh_global (lh_name f) [i]) []) (APPEND xs js))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:lh_family` o GEN_REWRITE_RULE I [LH_CTOR_DATA]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[LH_KEEPS_CTOR] THEN DISCH_THEN(MP_TAC o SPEC `[i:num]`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CTOR_SITE]) THEN
  SUBGOAL_THEN `(b:num->num) 0 = i` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `LENGTH:num list->num` o check
       (fun th -> is_eq(concl th) && rhs(concl th) = `[i:num]`)) THEN
    REWRITE_TAC[LENGTH_LIST_OF_SEQ;LENGTH;GSYM (num_CONV `1`)] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[num_CONV `1`;list_of_seq;APPEND;CONS_11]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;`b:num->num`] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LH_SITE_HEADER_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> FIRST_ASSUM(fun s ->
     MP_TAC(MATCH_MP LH_HEADER_FIBRE (CONJ p (CONJ q s)))))) THEN ASM_REWRITE_TAC[]);;
