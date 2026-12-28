let LH_ROOT_FRONT = prove
 (`!e m fs ps keys hits wide q roots bundles i.
    lh_renaming e m fs ps keys hits wide q roots bundles /\ i < LENGTH fs
    ==> i < LENGTH wide /\ lh_name (EL i wide) = lh_name (EL i fs) /\
        lh_indices (EL i wide) = lh_indices (EL i fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_RENAMING_ORDER) THEN
  SUBGOAL_THEN `i < LENGTH (wide:lh_family list)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `LENGTH:(num#lh_entry list#lh_entry list#lh_level)list->num`) THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH_MAP] THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `EL i:(num#lh_entry list#lh_entry list#lh_level)list->
     num#lh_entry list#lh_entry list#lh_level`) THEN
  ASM_SIMP_TAC[EL_MAP; EL_APPEND; LENGTH_MAP; LH_FRONT; PAIR_EQ] THEN MESON_TAC[]);;

let LH_ROOT_KEY = prove
 (`!e m r fs i. i < LENGTH fs ==>
    lh_global (lh_name (EL i fs)) (list_of_seq r m) IN
      lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN
  DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`lh_name (EL i fs)`;`list_of_seq (r:num->num) m`] THEN
  REWRITE_TAC[LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM] THEN DISJ1_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_name (EL i fs)`;`m:num`;`lh_header (EL i fs)`] THEN
  REWRITE_TAC[LH_HEADERS; MEM_MAP] THEN EXISTS_TAC `EL i (fs:lh_family list)` THEN
  ASM_SIMP_TAC[MEM_EL]);;

let LH_COMPARISON_ROOT = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i ys.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ i < LENGTH fs
    ==> let v = lh_root_table k w e m r cap fs wide ps h vs in
        let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
        lh_loaded_code k u r m wide xs d c (i,ys) = c (i,ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  MP_TAC(ISPECL args LH_ROOT_LIVE) THEN
  MP_TAC(ISPECL (args @ [`q:lh_instance->num->num`;`roots:lh_family list`;
       `bundles:(lh_family list)list`]) LH_COMPARISON_LIVE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  REWRITE_TAC[LH_LOADED_CODE; FST; SND] THEN COND_CASES_TAC THENL [ALL_TAC; REFL_TAC] THEN
  SUBGOAL_THEN `lh_name (EL i wide) = lh_name (EL i fs) /\
      lh_indices (EL i wide) = lh_indices (EL i fs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ROOT_FRONT]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:lh_symbol->A list->A) (lh_global (lh_name (EL i fs)) (list_of_seq r m)) =
      v (lh_global (lh_name (EL i fs)) (list_of_seq r m))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ROOT_KEY; LH_AGREES_AT]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_index_domain (k:num->A->bool) w r d wide (i,ys)` MP_TAC THENL
   [MATCH_MP_TAC LH_INDEX_RETURN THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`u:lh_symbol->A list->A`;`m:num`;`cap:num`;`ps:lh_entry list`;`h:lh_level`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
    MATCH_MP_TAC LH_AGREES_TRANS THEN EXISTS_TAC `v:lh_symbol->A list->A` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET];
    ASM_REWRITE_TAC[LH_INDEX_DOMAIN; FST; SND] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `lh_index_domain (k:num->A->bool) w r d fs (i,ys)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_INDEX_DOMAIN; FST; SND];
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[LH_DESCRIPTOR_ROOT]]);;
