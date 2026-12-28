(* The written application prefix already checks the scope of each
   fixed argument. Only base coordinates may occur in these terms. *)
let LH_SPINE_ARGUMENT_SCOPE = prove
 (`!xs e m r cap g a b t.
    lh_spine r cap (lh_derives e m r cap) g t a xs b
    ==> ALL (lh_scoped m g) xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_SPINE; LH_HAS; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[LH_EQ_SUPPORT; ALL]);;

let LH_COPY_LEVELS = prove
 (`!sigs m b cap ps us args f r.
    lh_k52 sigs m b cap ps us args f /\ list_of_seq r m = list_of_seq b m
    ==> MAP (lh_leval r) us = MAP (lh_leval b) us /\
        ALL (lh_scoped m ps) args`,
  REWRITE_TAC[LH_K52; LET_DEF; LET_END_DEF; LH_PREFIX; LH_DECL; LH_ARGUMENTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    X_GEN_TAC `u:lh_level` THEN DISCH_TAC THEN MATCH_MP_TAC LH_LEVAL_AGREE THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i < m:num` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM; LH_LSCOPE]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o AP_TERM `EL i:num list->num`) THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ];
    ASM_MESON_TAC[LH_SPINE_ARGUMENT_SCOPE]]);;

let LH_PACK_FIXED = prove
 (`!k:num->A->bool u y sigs m b cap ps us args f r d.
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) u y /\
    lh_k52 sigs m b cap ps us args f /\ list_of_seq r m = list_of_seq b m
    ==> MAP (lh_leval r) us = MAP (lh_leval b) us /\
        MAP (lh_eval k y r d) args = MAP (lh_eval k u b d) args /\
        MAP (lh_eval k y r d) args = MAP (lh_eval k y b d) args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p ->
    STRIP_ASSUME_TAC(MATCH_MP LH_COPY_LEVELS (CONJ th p)))) THEN
  SUBGOAL_THEN `MAP (lh_eval (k:num->A->bool) y r d) args = MAP (lh_eval k y b d) args`
    ASSUME_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC LH_SCOPE_EVAL_AT THEN MAP_EVERY EXISTS_TAC [`m:num`;`LENGTH (ps:lh_entry list)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM; LH_SCOPED];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_K52_ARGUMENTS]]);;

let LH_SPECIAL_MEANING = prove
 (`!k:num->A->bool y r d ps us args a.
    lh_binders (lh_fields a) ==>
    lh_ctor_meaning k y r d (lh_special_ctor ps us args a) =
    lh_ctor_meaning k y (lh_leval r o lh_actuals us)
      (lh_eval k y r d o lh_feed lh_var args) a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LH_PARALLEL_MEANING THEN
  REWRITE_TAC[LH_SPECIAL_CTOR; LET_DEF; LET_END_DEF; LH_FIELDS; LH_RESULTS; LH_TOPEN] THEN
  ASM_SIMP_TAC[LH_SPECIAL_DOMAINS]);;

let LH_PACK_FEED = prove
 (`!f:lh_term->A g args.
    MAP f args = MAP g args ==> !i. i < LENGTH args ==>
      (f o lh_feed lh_var args) i = (g o lh_feed lh_var args) i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `EL i:A list->A` o AP_TERM `REVERSE:A list->A list`) THEN
  ASM_SIMP_TAC[o_THM; LH_FEED_AT; MAP_REVERSE; EL_MAP; LENGTH_REVERSE]);;

(* The caller changes from the comparison table to the pack table.
   Retain the same earlier root and its parameter coordinates. *)
let LH_KEPT_MEANING = prove
 (`!k:num->A->bool u y sigs f j r d b x us.
    lh_keeps_ctor k u sigs f j /\ lh_agrees (lh_vocab sigs) u y /\
    MEM (lh_checked (lh_cname (EL j (lh_ctors f))) (MAP (lh_leval b) us)) sigs /\
    MAP (lh_leval r) us = MAP (lh_leval b) us /\
    (!i. i < LENGTH (lh_pars f) ==> d i = x i)
    ==> lh_ctor_meaning k y (lh_leval r o lh_actuals us) d (EL j (lh_ctors f)) =
        lh_ctor_meaning k u (lh_leval b o lh_actuals us) x (EL j (lh_ctors f))`,
  REWRITE_TAC[LH_KEEPS_CTOR] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `MAP (lh_leval b) us`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:lh_symbol->A list->A`
    (X_CHOOSE_THEN `v:lh_symbol->A list->A` (X_CHOOSE_THEN `e:lh_item list`
     (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `s:num->num` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `m = LENGTH (us:lh_level list)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[LENGTH_LIST_OF_SEQ; LENGTH_MAP]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `lh_ctor_meaning (k:num->A->bool) v s x (lh_con c qs ds js)` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC LH_SITE_MEANING THEN MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;
    `e:lh_item list`;`LENGTH (us:lh_level list)`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`] THEN
  ASM_REWRITE_TAC[LH_ARGUMENT_KEY] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  ASM_REWRITE_TAC[LH_CTOR_SITE; LET_DEF; LET_END_DEF] THEN ASM_MESON_TAC[LH_AGREES; SUBSET]);;
