(* Read a supplied result in the original binder environment and
   retain the value of the residual term. *)
let LH_SUPPLY_CLOSED = prove
 (`!es k:num->A->bool w v r b d u us S t xs out.
    lh_binders es /\ LENGTH xs = LENGTH es /\
    lh_scope 0 (lh_close es t) /\ lh_uscope (LENGTH us) (lh_close es t) /\
    lh_reads S b (lh_close es t) /\ lh_agrees S v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_supplied k w r d (lh_inst (lh_actuals us) (lh_close es t)) xs out
    ==> out = lh_open_many xs (lh_inst (lh_actuals us) t) /\
        ?y. lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y /\
            lh_eval k w r d out = lh_eval k v b y t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`es:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`;`r:num->num`;`b:num->num`;`d:num->A`;`u:num->A`;
    `us:lh_level list`;`S:lh_symbol->bool`;`0`;`lh_var`;`t:lh_term`;`xs:lh_term list`;
    `out:lh_term`] LH_SUPPLY_WALK_AT) THEN
  ASM_REWRITE_TAC[LH_SUB_ID; LT; GSYM LH_OPEN_MANY]);;

let LH_WALK_VALID = prove
 (`!es k:num->A->bool w e m r cap g d ys u.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\ lh_fits k w r g d /\ lh_walk_fields k w r d es ys u
    ==> ALL (lh_valid k) ys /\ LENGTH ys = LENGTH es`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_BINDERS; ALL; LH_WALK_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ALL; LENGTH] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`a':lh_term`;`t:lh_entry list`] LH_N2_HEAD) THEN
  SUBGOAL_THEN `h = lh_assume a'` SUBST_ALL_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`lh_ext g a'`;`lh_push (x:A) d`;`xs:A list`;`u:num->A`]) THEN
  ASM_REWRITE_TAC[LH_FITS_EXT; LH_BINDERS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_ELEMENT_VALID]);;

let LH_CLOSE_ACCESS = prove
 (`!xs e m r cap g t.
    lh_prepared e /\ lh_binders xs /\
    lh_derives e m r cap (lh_ctx (APPEND g xs)) /\
    lh_scoped m (APPEND g xs) t /\ lh_reads (lh_vocab e) r t
    ==> lh_scoped m g (lh_close xs t) /\ lh_reads (lh_vocab e) r (lh_close xs t)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[APPEND_NIL; LH_CLOSE; ITLIST] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND; GSYM LH_BINDERS]) THEN
  SUBGOAL_THEN `lh_derives e m r cap (lh_ctx (lh_ext g a))` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_CTX_INIT THEN EXISTS_TAC `t:lh_entry list` THEN
    ASM_REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP LH_CTX_LAST o REWRITE_RULE[LH_EXT]) THEN
  DISCH_THEN(MP_TAC o SPEC `a:lh_term`) THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:lh_level`) THEN
  SUBGOAL_THEN `lh_scoped m g a /\ lh_reads (lh_vocab e) r a` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `lh_known e r (lh_derives e m r cap)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
      ASM_MESON_TAC[LH_KNOWN_EQ; LH_EQ_SUPPORT; ALL]]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `lh_ext g a`;`t':lh_term`]) THEN
  ASM_REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_SCOPED; LH_USCOPE]) THEN
  ASM_REWRITE_TAC[LH_CLOSE; ITLIST; LH_BIND; LH_READS; LH_SCOPED; LH_USCOPE;
    LH_SCOPE; LH_PARAMS; LENGTH_APPEND; LENGTH; ADD_CLAUSES; IN_UNION] THEN
  ASM_MESON_TAC[]);;

let LH_CTOR_ACCESS = prove
 (`!e m r cap fs ps h f c qs ds js.
    lh_prepared e /\ lh_ctor_ok e m r cap fs ps h f (lh_con c qs ds js)
    ==> let a = lh_con_type m f (lh_con c qs ds js) in
        lh_scope 0 a /\ lh_uscope m a /\ lh_reads (lh_vocab e) r a`,
  REWRITE_TAC[LH_CTOR_OK; LET_DEF; LET_END_DEF; LH_HAS; LH_CON_TYPE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qs:lh_entry list`;`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `[]:lh_entry list`;`lh_con_tail m f ds js`] LH_CLOSE_ACCESS) THEN
  REWRITE_TAC[APPEND] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `lh_known e r (lh_derives e m r cap)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
      ASM_MESON_TAC[LH_KNOWN_EQ; LH_EQ_SUPPORT; ALL; LH_ALIGN_BINDERS]];
    REWRITE_TAC[LH_SCOPED; LENGTH] THEN MESON_TAC[]]);;

let LH_WALK_TELESCOPE = prove
 (`!es k:num->A->bool w v r b d u us S l s f vs ts ys p.
    let t = lh_close es (lh_call f vs ts) in
    lh_scope l t /\ lh_uscope (LENGTH us) t /\ lh_reads S b t /\
    lh_agrees S v w /\ list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < l ==> lh_eval k w r d (s i) = u i) /\
    lh_walk_fields k v b u es ys p
    ==> lh_telescope_values k w r d (lh_sub s (lh_inst (lh_actuals us) t)) ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WALK_FIELDS] THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_TELESCOPE_VALUES; LH_CLOSE; ITLIST; LH_CALL; LH_SUB;
      LH_APPS_SUB; LH_INST; LH_APPS_MAP; LH_MAP_LEVELS] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBST_ALL_TAC(ASSUME `h = lh_assume a`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CLOSE; ITLIST; LH_BIND]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LH_CLOSE; LH_SCOPE; LH_READS; LH_USCOPE; LH_PARAMS;
    IN_UNION; FORALL_AND_THM; TAUT `(p \/ q ==> a) <=> (p ==> a) /\ (q ==> a)`]) THEN
  ASM_REWRITE_TAC[LH_CLOSE; ITLIST; LH_BIND; LH_INST; LH_MAP_LEVELS; LH_SUB;
    LH_TELESCOPE_VALUES; LH_TERM_INJ] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN REWRITE_TAC[GSYM LH_CLOSE; GSYM LH_INST] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d (lh_sub s (lh_inst (lh_actuals us) a)) =
      lh_eval k v b u a` SUBST1_TAC THENL
     [MATCH_MP_TAC LH_SUPPLY_EVAL THEN MAP_EVERY EXISTS_TAC [`S:lh_symbol->bool`;`l:num`] THEN
      ASM_REWRITE_TAC[LH_USCOPE]; ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:lh_symbol->A list->A`;`b:num->num`;`lh_push (x:A) u`;
      `S:lh_symbol->bool`;`SUC l`;`p:num->A`] THEN
    ASM_REWRITE_TAC[LH_USCOPE] THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[LH_LIFT_CLAUSES; LH_PUSH; LT_SUC; LH_EVAL; LH_EVAL_RENAME; LH_PUSH_SUC]]);;
