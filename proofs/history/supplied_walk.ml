(* Caller w,r,d and stored interpretation v,b,u need agree only on
   the stored syntax. The argument substitution need not read that
   vocabulary. *)
let LH_ARGUMENT_KEY = prove
 (`!r us. list_of_seq (lh_leval r o lh_actuals us) (LENGTH us) = MAP (lh_leval r) us`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [LIST_EQ] THEN
  SIMP_TAC[LENGTH_LIST_OF_SEQ; LENGTH_MAP; EL_LIST_OF_SEQ; EL_MAP; o_THM; LH_ACTUALS]);;

let LH_SUPPLY_EVAL = prove
 (`!k:num->A->bool w v r b d u us S l s t.
    lh_scope l t /\ lh_uscope (LENGTH us) t /\ lh_reads S b t /\
    lh_agrees S v w /\ list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < l ==> lh_eval k w r d (s i) = u i)
    ==> lh_eval k w r d (lh_sub s (lh_inst (lh_actuals us) t)) =
        lh_eval k v b u t`,
  REWRITE_TAC[LH_EVAL_SUB; LH_EVAL_INST] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) w (lh_leval r o lh_actuals us) u t` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_EVAL_FREE THEN REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[LH_SCOPE_USES];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) w b u t` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`b:num->num`;
       `u:num->A`;`LENGTH (us:lh_level list)`;`t:lh_term`] LH_KEY_EVAL) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`lh_leval r o lh_actuals us`;
       `u:num->A`;`LENGTH (us:lh_level list)`;`t:lh_term`] LH_KEY_EVAL) THEN
    ASM_REWRITE_TAC[LH_ARGUMENT_KEY] THEN MESON_TAC[];
    ASM_MESON_TAC[LH_EVAL_AGREE]]);;

let LH_SUPPLY_PLUG = prove
 (`!s x t. lh_plug x (lh_sub (lh_lift s) t) = lh_sub (lh_push x s) t`,
  REWRITE_TAC[LH_PLUG; LH_SUB_COMPOSE; LH_PUSH_LIFT] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; LH_PUSH; o_THM; LH_SUB_ID] THEN
  GEN_REWRITE_TAC I [LH_FORALL_INDEX] THEN REWRITE_TAC[LH_PUSH; LH_SUB_ID; o_THM]);;

let LH_SUPPLY_WALK_AT = prove
 (`!es k:num->A->bool w v r b d u us S l s t xs out.
    lh_binders es /\ LENGTH xs = LENGTH es /\
    lh_scope l (lh_close es t) /\ lh_uscope (LENGTH us) (lh_close es t) /\
    lh_reads S b (lh_close es t) /\ lh_agrees S v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < l ==> lh_eval k w r d (s i) = u i)
    ==> (lh_supplied k w r d (lh_sub s (lh_inst (lh_actuals us) (lh_close es t))) xs out <=>
       out = lh_sub (lh_feed s xs) (lh_inst (lh_actuals us) t) /\
       ?y. lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y /\
           lh_eval k w r d out = lh_eval k v b y t)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_CLOSE; ITLIST; LENGTH; LENGTH_EQ_NIL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_SUPPLIED; LH_FEED; LH_WALK_FIELDS; MAP] THEN
    EQ_TAC THENL [DISCH_THEN(SUBST_ALL_TAC o SYM); MESON_TAC[]] THEN
    REWRITE_TAC[] THEN EXISTS_TAC `u:num->A` THEN ASM_MESON_TAC[LH_SUPPLY_EVAL]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL; LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x rest. xs = CONS (x:lh_term) rest` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `xs:lh_term list` list_CASES) THEN ASM_MESON_TAC[LENGTH; NOT_SUC]; ALL_TAC] THEN
  SUBST_ALL_TAC(ASSUME `h = lh_assume a`) THEN
  SUBST_ALL_TAC(ASSUME `xs = CONS (x:lh_term) rest`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CLOSE; ITLIST; LH_BIND; GSYM LH_BINDERS; LENGTH; SUC_INJ]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LH_CLOSE; LH_SCOPE; LH_READS; LH_USCOPE; LH_PARAMS;
    IN_UNION; FORALL_AND_THM; TAUT `(p \/ q ==> a) <=> (p ==> a) /\ (q ==> a)`]) THEN
  REWRITE_TAC[LH_CLOSE; ITLIST; LH_BIND; LH_INST; LH_MAP_LEVELS; LH_SUB; LH_SUPPLIED;
    LH_TERM_INJ; LH_WALK_FIELDS; MAP; LH_ENTRY_INJ; CONS_11; LH_FEED] THEN
  REWRITE_TAC[GSYM LH_CLOSE; GSYM LH_INST] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d (lh_sub s (lh_inst (lh_actuals us) a)) =
      lh_eval k v b u a` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SUPPLY_EVAL THEN MAP_EVERY EXISTS_TAC [`S:lh_symbol->bool`;`l:num`] THEN
    ASM_REWRITE_TAC[LH_USCOPE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`;`r:num->num`;`b:num->num`;`d:num->A`;
    `lh_push (lh_eval (k:num->A->bool) w r d x) u`;`us:lh_level list`;
    `S:lh_symbol->bool`;`SUC l`;`lh_push x (s:num->lh_term)`;`t':lh_term`;
    `rest:lh_term list`;`out:lh_term`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[LH_PUSH; LT_SUC]; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_REWRITE_TAC[LH_SUPPLY_PLUG] THEN
  MESON_TAC[]);;

let LH_WALK_COORDINATES = prove
 (`!k:num->A->bool w v r b d u es xs y.
    lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y /\ LENGTH xs = LENGTH es
    ==> !i. i < LENGTH es ==> lh_eval k w r d (lh_feed lh_var xs i) = y i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `REVERSE:A list->A list` o CONJUNCT1 o MATCH_MP LH_WALK_SEQUENCE) THEN
  REWRITE_TAC[REVERSE_REVERSE; MAP_REVERSE] THEN DISCH_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `EL i (list_of_seq (y:num->A) (LENGTH (es:lh_entry list))) = y i` MP_TAC THENL
   [ASM_SIMP_TAC[EL_LIST_OF_SEQ]; ASM_SIMP_TAC[EL_MAP; LENGTH_REVERSE; LH_FEED_AT]]);;

let LH_READ_TAIL = prove
 (`!es t S b. lh_binders es /\ lh_reads S b (lh_close es t) ==> lh_reads S b t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CLOSE; ITLIST; LH_BINDERS; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_BIND; LH_READS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LH_CLOSE; GSYM LH_BINDERS]) THEN ASM_MESON_TAC[]);;

let LH_RESIDUAL_EVAL = prove
 (`!es k:num->A->bool w v r b d u us S t xs y.
    lh_binders es /\ LENGTH xs = LENGTH es /\
    lh_scope 0 (lh_close es t) /\ lh_uscope (LENGTH us) (lh_close es t) /\
    lh_reads S b (lh_close es t) /\ lh_agrees S v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y
    ==> lh_eval k w r d (lh_open_many xs (lh_inst (lh_actuals us) t)) = lh_eval k v b y t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_OPEN_MANY] THEN MATCH_MP_TAC LH_SUPPLY_EVAL THEN
  MAP_EVERY EXISTS_TAC [`S:lh_symbol->bool`;`LENGTH (es:lh_entry list)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_CLOSE_SCOPE; ADD_CLAUSES];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_USCOPE; LH_CLOSE_PARAMS; IN_UNION]) THEN
    ASM_MESON_TAC[LH_USCOPE];
    ASM_MESON_TAC[LH_READ_TAIL];
    ASM_MESON_TAC[LH_WALK_COORDINATES]]);;

(* An arbitrary prefix can stop before the first index. The residual t
   can itself be a product. The terms xs are evaluated only at w,r,d. *)
let LH_SUPPLIED_WALK = prove
 (`!es k:num->A->bool w v r b d u us S t xs out.
    lh_binders es /\ LENGTH xs = LENGTH es /\
    lh_scope 0 (lh_close es t) /\ lh_uscope (LENGTH us) (lh_close es t) /\
    lh_reads S b (lh_close es t) /\ lh_agrees S v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us
    ==> (lh_supplied k w r d (lh_inst (lh_actuals us) (lh_close es t)) xs out <=>
         out = lh_open_many xs (lh_inst (lh_actuals us) t) /\
         ?y. lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`es:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`;`r:num->num`;`b:num->num`;`d:num->A`;`u:num->A`;
    `us:lh_level list`;`S:lh_symbol->bool`;`0`;`lh_var`;`t:lh_term`;`xs:lh_term list`;
    `out:lh_term`] LH_SUPPLY_WALK_AT) THEN
  ASM_REWRITE_TAC[LH_SUB_ID; LT; GSYM LH_OPEN_MANY] THEN DISCH_THEN SUBST1_TAC THEN
  EQ_TAC THENL [MESON_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `y:num->A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_RESIDUAL_EVAL THEN
  MAP_EVERY EXISTS_TAC [`es:lh_entry list`;`u:num->A`;`S:lh_symbol->bool`] THEN
  ASM_REWRITE_TAC[]);;
