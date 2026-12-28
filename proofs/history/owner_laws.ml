(* Common interface for a restored original owner, with no assumption
   about the constructor or peer implementation. *)
let LH_RESTORED_FIBRE = new_definition
 `lh_restored_fibre (k:num->A->bool) h f ns xs js cs a <=>
    if h = 0 then lh_local_predicate k js cs a
    else ?t. lh_local_laws k h (lh_family k f ns 0 h) xs js cs a t`;;

let LH_OWNER_LAWS = new_definition
 `lh_owner_laws (k:num->A->bool) w v m r ps h f <=>
    !xs d js.
      lh_walk_fields k w r (\i. lh_star k) ps xs d /\
      lh_index_spine k (lh_eval k w r) d (lh_indices f) js ==>
      lh_restored_fibre k (lh_leval r h) (lh_name f) (list_of_seq r m) xs js
        (lh_ctor_meanings k v r d f)
        (lh_run_args k (v (lh_global (lh_name f) (list_of_seq r m)) []) (APPEND xs js))`;;

let LH_RESTORED_CASES = prove
 (`!k:num->A->bool h f ns xs js cs a.
    oc_sizes k /\ lh_restored_fibre k h f ns xs js cs a
    ==> a IN lh_class k h /\
        (!z. z IN lh_el k a <=>
          ?j ys. j < LENGTH cs /\ SND (EL j cs) js ys /\ z = lh_make k h a j ys) /\
        (!j ys. 0 < h /\ ALL (lh_valid k) ys ==>
          lh_public_node k (lh_make k h a j ys) f j ys /\
          (!i. lh_select_field k i (lh_make k h a j ys) = EL i ys))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_RESTORED_FIBRE] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[LH_LOCAL_PREDICATE; LH_PRP; LH_MAKE; LT] THEN
    COND_CASES_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; LH_EL_POINTS; NOT_IN_EMPTY;
      IN_SING] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`f:num`;`ns:num list`;`0`;
      `xs:A list`;`js:A list`;`cs:((num->A)#(A list->A list->bool))list`;
      `a:A`;`t:num->A`] LH_LOCAL_MAKE) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(h = 0) ==> 0 < h`]]);;

let LH_OWNER_INTRO = prove
 (`!k:num->A->bool w v e m r cap fs ps h f j c xs d u ys p js.
    let a = lh_run_args k (v (lh_global (lh_name f) (list_of_seq r m)) []) (APPEND xs js) in
    oc_sizes k /\ lh_check_families e m r cap fs ps h /\ MEM f fs /\
    j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = c /\
    lh_owner_laws k w v m r ps h f /\
    lh_walk_fields k w r (\i. lh_star k) ps xs d /\
    lh_index_spine k (lh_eval k w r) d (lh_indices f) js /\
    (!i. i < LENGTH (lh_pars f) ==> d i = u i) /\
    lh_walk_fields k v r u (lh_fields c) ys p /\ MAP (lh_eval k v r p) (lh_results c) = js
    ==> lh_restored_fibre k (lh_leval r h) (lh_name f) (list_of_seq r m) xs js
          (lh_ctor_meanings k v r u f) a /\
        a IN lh_class k (lh_leval r h) /\
        lh_make k (lh_leval r h) a j ys IN lh_el k a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_OWNER_LAWS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`xs:A list`;`d:num->A`;`js:A list`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`f:lh_family`;`d:num->A`;`u:num->A`] LH_MEANINGS_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(fun th -> CONJ_TAC THENL [ACCEPT_TAC th;
    STRIP_ASSUME_TAC(MATCH_MP LH_RESTORED_CASES
      (CONJ (ASSUME `oc_sizes (k:num->A->bool)`) th))]) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`j:num`;`ys:A list`] THEN
  ASM_SIMP_TAC[LH_CTOR_MEANINGS; LENGTH_MAP; EL_MAP; LH_CTOR_MEANING; SND] THEN
  EXISTS_TAC `p:num->A` THEN ASM_REWRITE_TAC[]);;

let LH_READ_BELOW_FIELDS = prove
 (`!ds k:num->A->bool v r u ys p n.
    lh_walk_fields k v r u ds ys p ==>
    MAP (lh_eval k v r p) (lh_vars n (LENGTH ds)) = REVERSE (list_of_seq u n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF; LH_EVAL] THEN
  SUBGOAL_THEN `(\i. (p:num->A) (LENGTH (ds:lh_entry list) + i)) = u` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[LH_WALK_FIELDS_OFFSET]; REFL_TAC]);;

let LH_READ_SAME = prove
 (`!ps k:num->A->bool w r d u p.
    lh_walk_fields k w r p ps (REVERSE (list_of_seq u (LENGTH ps))) d
    ==> !i. i < LENGTH ps ==> d i = u i`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP LH_WALK_SEQUENCE) THEN
  DISCH_THEN(MP_TAC o AP_TERM `REVERSE:A list->A list`) THEN
  REWRITE_TAC[REVERSE_REVERSE] THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `EL i:A list->A`) THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ]);;
