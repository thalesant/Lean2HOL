(* Constructor names determine the owner and the local position, even
   when the block is mutual. Both are needed to compute the label. *)
let LH_CTOR_POSITION = prove
 (`!e fs f i g j.
    lh_fresh e (lh_names fs) /\ MEM f fs /\ i < LENGTH (lh_ctors f) /\
    MEM g fs /\ j < LENGTH (lh_ctors g) /\
    lh_cname (EL i (lh_ctors f)) = lh_cname (EL j (lh_ctors g))
    ==> f = g /\ i = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_FRESH]) THEN
  MP_TAC(ISPECL [`fs:lh_family list`;`lh_cname (EL i (lh_ctors f))`;`f:lh_family`;
    `EL i (lh_ctors f)`;`g:lh_family`;`EL j (lh_ctors g)`] LH_CONSTRUCTOR_UNIQUE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LH_CONSTRUCTOR_AT; MEM_EL]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:lh_family` o MATCH_MP LH_FLAT_PIECE o CONJUNCT1 o
    CONJUNCT2 o REWRITE_RULE[LH_NAMES; PAIRWISE_APPEND]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`i:num`;`j:num`] o MATCH_MP LH_DISTINCT_EL) THEN
  ASM_SIMP_TAC[LENGTH_MAP; EL_MAP]);;

let LH_BLOCK_CTOR_SIGNATURE = prove
 (`!e m fs vs packs f c j t.
    lh_fresh e (lh_names fs) /\
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    MEM f fs /\ MEM c (lh_ctors f)
    ==> (MEM (lh_sig (lh_cname c) j t) (lh_block_items m fs vs packs) <=>
         j = m /\ t = lh_con_type m f c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_sig (lh_cname c) m (lh_con_type m f c)) (lh_skeleton m fs vs)`
  ASSUME_TAC THENL [REWRITE_TAC[LH_SKELETON_ITEMS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT] THEN EQ_TAC THENL
   [DISCH_THEN DISJ_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_SKELETON_ITEMS]) THEN
      REWRITE_TAC[injectivity "lh_item"; distinctness "lh_item"] THEN
      ASSUME_TAC(CONJUNCT1(REWRITE_RULE[LH_FRESH] (ASSUME `lh_fresh e (lh_names fs)`))) THEN
      DISCH_THEN DISJ_CASES_TAC THENL [ASM_MESON_TAC[LH_NO_CTOR_ALIAS]; ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `g:lh_family` (X_CHOOSE_THEN `u:lh_ctor` STRIP_ASSUME_TAC)) THEN
      MP_TAC(SPECL [`fs:lh_family list`;`lh_cname c`;`f:lh_family`;`c:lh_ctor`;
        `g:lh_family`;`u:lh_ctor`] LH_CONSTRUCTOR_UNIQUE) THEN
      ASM_REWRITE_TAC[LH_CONSTRUCTOR_AT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [LH_FRESH]) THEN
      REWRITE_TAC[MEM_APPEND; LH_MEM_FLAT] THEN ASM_MESON_TAC[LH_PACK_NAME]];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let LH_ISSUED_CTOR = prove
 (`!cap e a m fs ks hits wide vs packs f c.
    lh_step_check lh_catalog cap e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs /\ MEM c (lh_ctors f)
    ==> lh_fresh e [lh_cname c] /\
        (!j t. MEM (lh_sig (lh_cname c) j t) (lh_contribution a) <=>
               j = m /\ t = lh_con_type m f c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    STRIP_ASSUME_TAC(MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ p q))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_FRESH_ONE] THEN
    SUBGOAL_THEN `MEM (lh_cname c) (lh_names fs)` ASSUME_TAC THENL
     [REWRITE_TAC[LH_NAMES; MEM_APPEND; LH_MEM_FLAT; MEM_MAP] THEN
      DISJ2_TAC THEN EXISTS_TAC `f:lh_family` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[LH_FRESH]];
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `MEM (lh_sig (lh_cname c) j t) (lh_contribution a) <=>
                  MEM (lh_sig (lh_cname c) j t) (FST (SND a))` SUBST1_TAC THENL
     [EQ_TAC THENL [ASM_MESON_TAC[LH_RECORD_ITEMS; distinctness "lh_item"];
       REWRITE_TAC[LH_CONTRIBUTION; MEM_APPEND] THEN MESON_TAC[]];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_BLOCK_CTOR_SIGNATURE THEN
      EXISTS_TAC `e:lh_item list` THEN ASM_REWRITE_TAC[]]]);;

let LH_RECORD_CTOR_KEY = prove
 (`!limit e a m fs ks hits wide vs packs f c ns.
    let b = lh_select_levels e a ns in
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs /\ MEM c (lh_ctors f) /\
    MEM (lh_checked (lh_cname c) ns) (lh_record_out e a)
    ==> MEM (lh_checked (lh_cname c) ns) (lh_contribution a) /\
        list_of_seq b m = ns /\
        lh_install e m b (lh_select_cap e a) fs ks hits wide vs packs (APPEND e (FST (SND a))) /\
        (!g. MEM g fs ==> MEM (lh_checked (lh_name g) ns) (lh_contribution a)) /\
        (!i t. MEM (lh_sig (lh_cname c) i t) (lh_record_out e a) ==>
               i = m /\ t = lh_con_type m f c) /\
        (!i t. MEM (lh_sig (lh_name f) i t) (lh_record_out e a) ==>
               i = m /\ t = lh_header f)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let args = [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`f:lh_family`] in
  MP_TAC(SPECL (args @ [`c:lh_ctor`]) LH_ISSUED_CTOR) THEN
  MP_TAC(SPECL args LH_ISSUED_HEADER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_checked (lh_cname c) ns) (lh_contribution a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER; LH_FRESH_KEY]; ALL_TAC] THEN
  MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
     `lh_cname c`;`ns:num list`] LH_HISTORY_SELECTION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (ns:num list) = m` ASSUME_TAC THENL
   [SUBGOAL_THEN `MEM (lh_sig (lh_cname c) (LENGTH (ns:num list)) t) (lh_contribution a)`
      MP_TAC THENL [REWRITE_TAC[LH_CONTRIBUTION; MEM_APPEND] THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[LH_BACKED_INSTALL];
    X_GEN_TAC `g:lh_family` THEN DISCH_TAC THEN
    MP_TAC(SPECL (fst(chop_list 10 args) @ [`g:lh_family`]) LH_ISSUED_HEADER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `MEM (lh_sig (lh_name g) (LENGTH (ns:num list)) (lh_header g)) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`
      ASSUME_TAC THENL
     [MATCH_MP_TAC LH_RECORD_ITEMS THEN MAP_EVERY EXISTS_TAC [`limit:num`;`e:lh_item list`] THEN
      ASM_REWRITE_TAC[distinctness "lh_item"]; ASM_MESON_TAC[]];
    ASM_MESON_TAC[LH_FRESH_ONE]; ASM_MESON_TAC[LH_FRESH_ONE]]);;
