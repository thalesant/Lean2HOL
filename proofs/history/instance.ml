let LH_PREPARED = new_definition
 `lh_prepared e <=> lh_register e /\ lh_bound_names e /\ lh_env_support e`;;

let LH_EQUATION_KEYS = prove
 (`!e r n cap x a. lh_prepared e /\ lh_derives e n r cap (lh_eq [] x x a)
   ==> lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n)) x /\
       lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n)) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_SCOPED; ALL] o MATCH_MP LH_EQ_SUPPORT) THEN
  MP_TAC(SPECL [`e:lh_item list`;`n:num`;`r:num->num`;`cap:num`;`[]:lh_entry list`;
    `x:lh_term`;`x:lh_term`;`a:lh_term`] LH_SUPPORTED_LAW) THEN
  REWRITE_TAC[LH_SUPPORTED] THEN ASM_MESON_TAC[LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS;
    LH_KEY_READS]);;

let LH_ORDINARY_KEYS = prove
 (`!e r cap c n a b. lh_prepared e /\ lh_ordinary_ok e r cap c n a b
   ==> lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n)) a /\
       (!t. b = lh_open_def t ==> lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n)) t)`,
  REWRITE_TAC[LH_ORDINARY_OK; LH_FORM; LH_TYPE_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_EQUATION_KEYS];
    GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_BODY_OK; LH_HAS]) THEN
    ASM_MESON_TAC[LH_EQUATION_KEYS]]);;

let LH_NEW_KEY = prove
 (`!k:num->A->bool w raw e n s cap c a b items r v.
    oc_sizes k /\ lh_prepared e /\ lh_realization k w e n s cap /\
    lh_ordinary_ok e s cap c n a b /\ MEM (lh_checked c (list_of_seq s n)) items /\
    lh_raw_test k w raw items (lh_ordinary c n a b) /\
    v = lh_update k w raw c b items ==>
    lh_meets k v r (lh_value_req c (list_of_seq s n) a) /\
    (!t. b = lh_open_def t ==> lh_meets k v r (lh_delta_req c (list_of_seq s n) a t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab e) (w:lh_symbol->A list->A) v` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_UPDATE_OLD THEN
    ASM_MESON_TAC[LH_ORDINARY_OK; LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`s:num->num`;`cap:num`;`c:num`;`n:num`;
                 `a:lh_term`;`b:lh_body`] LH_ORDINARY_KEYS) THEN
  MP_TAC(ISPECL [`b:lh_body`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`raw:lh_symbol->A`;
    `e:lh_item list`;`n:num`;`s:num->num`;`cap:num`;`c:num`;`a:lh_term`;
    `items:lh_item list`] LH_INSTANCE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:lh_symbol->A list->A) (lh_global c (list_of_seq s n)) [] =
    lh_at_body k w raw c (list_of_seq s n) b` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_UPDATE_AT]; ALL_TAC] THEN
  REWRITE_TAC[LH_MEETS] THEN
  SUBGOAL_THEN `!d. (v:lh_symbol->A list->A) (lh_global c (list_of_seq s n)) [] IN
    lh_el k (lh_eval k v (lh_from_list (list_of_seq s n)) d a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_EVAL_AGREE]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `t:lh_term` THEN DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_ORDINARY_OK; LH_BODY_OK; LH_HAS; LH_AT_BODY;
    injectivity "lh_body"]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`n:num`;
    `s:num->num`;`cap:num`;`t:lh_term`;`a:lh_term`] LH_AT_KEY) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_EVAL_AGREE]);;
