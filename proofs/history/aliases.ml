(* In the comparison table a private key denotes the public family
   abstracted over the current parameters. All other keys stay put. *)
let LH_ALIAS_TABLE = new_definition
 `lh_alias_table (k:num->A->bool) v m r ps links z xs =
    let matchkey = \x. MEM x links /\ z = lh_global (FST x) (list_of_seq r m) in
    if ?x. matchkey x then
      let x = @x. matchkey x in
      lh_special_value k v r ps (FST (SND x)) (FST (SND (SND x))) (SND (SND (SND x)))
    else v z xs`;;

let LH_ALIAS_KEY = prove
 (`!k:num->A->bool v m r ps links c us qs f.
    PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\ MEM (c,us,qs,f) links
    ==> lh_alias_table k v m r ps links (lh_global c (list_of_seq r m)) [] =
        lh_special_value k v r ps us qs f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_ALIAS_TABLE; LET_DEF; LET_END_DEF; LH_SYMBOL_INJ] THEN
  SUBGOAL_THEN `(@x. MEM x links /\ c = FST x) = (c:num,us:lh_level list,qs:lh_term list,f:lh_family)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN BETA_TAC THEN GEN_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC (INST_TYPE [`:num`,`:B`] LH_SINGLETON_MAP) THEN
      MAP_EVERY EXISTS_TAC [`links:(num#lh_level list#lh_term list#lh_family)list`;
        `FST:num#lh_level list#lh_term list#lh_family->num`] THEN ASM_REWRITE_TAC[FST];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[FST]];
    REWRITE_TAC[FST; SND] THEN COND_CASES_TAC THENL [REFL_TAC; ASM_MESON_TAC[FST]]]);;

let LH_ALIAS_AGREES = prove
 (`!k:num->A->bool v e m r ps links.
    lh_prepared e /\ (!x. MEM x links ==> lh_fresh e [FST x])
    ==> lh_agrees (lh_vocab e) v (lh_alias_table k v m r ps links)`,
  REWRITE_TAC[LH_PREPARED; LH_REGISTER; LH_AGREES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; LH_ALIAS_TABLE; LET_DEF; LET_END_DEF] THEN GEN_TAC THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[LH_FRESH_KEY]; REFL_TAC]);;

let LH_ALIAS_CALL = prove
 (`!k:num->A->bool v sigs m r cap ps links c us qs f xs d.
    let u = lh_alias_table k v m r ps links in
    PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\ MEM (c,us,qs,f) links /\
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v u /\
    lh_k52 sigs m r cap ps us qs f /\ lh_walk_fields k v r (\j. lh_star k) ps xs d /\
    lh_run_args k (lh_special_value k v r ps us qs f) xs =
      lh_eval k v r d (lh_call (lh_name f) us qs)
    ==> lh_eval k u r d (lh_call c (lh_formals m) (lh_vars (LENGTH ps) 0)) =
        lh_eval k u r d (lh_call (lh_name f) us qs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_reads (lh_vocab sigs) r (lh_call (lh_name f) us qs)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_K52; LET_DEF; LET_END_DEF]) THEN
    SUBGOAL_THEN `lh_known sigs r (lh_derives sigs m r cap)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
      ASM_MESON_TAC[LH_KNOWN_PREFIX]]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) v r d (lh_call (lh_name f) us qs)` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [LH_RUN_CALL] THEN ASM_SIMP_TAC[LH_FORMAL_KEY; LH_ALIAS_KEY] THEN
    REWRITE_TAC[LH_VARS; GSYM MAP_REVERSE; MAP_LIST_OF_SEQ; o_DEF; ADD_CLAUSES; LH_EVAL; ETA_AX] THEN
    ASM_MESON_TAC[LH_WALK_SEQUENCE];
    ASM_MESON_TAC[LH_EVAL_AGREE]]);;
