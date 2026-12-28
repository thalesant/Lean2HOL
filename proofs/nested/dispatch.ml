(* Curry on all raw inputs. xs and p are stacks, last argument first.
   An individual application still passes through the evaluator's mask. *)
let LH_CURRY_NOTES = new_recursive_definition num_RECURSION
 `(!N:A->bool body xs:A list p:num->A lh_note->bool.
    lh_curry_notes N body xs p 0 = (body xs p:A lh_note->bool)) /\
  (!N body xs p n. lh_curry_notes N body xs p (SUC n) =
      lh_tabulate N (:A)
        (\x u. lh_curry_notes N body (CONS x xs) (lh_push u p) n))`;;

let LH_CURRY_NOTES_FLOW = prove
 (`!n N:A->bool body xs p:(X->bool)->num->A lh_note->bool.
    (!ys v:(X->bool)->num->A lh_note->bool.
       (!i. lh_flow (\s. v s i)) ==> lh_flow (\s. body s ys (v s))) /\
    (!i. lh_flow (\s. p s i))
    ==> lh_flow (\s. lh_curry_notes N (body s) xs (p s) n)`,
  INDUCT_TAC THEN REWRITE_TAC[LH_CURRY_NOTES] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_FLOW_TABULATE THEN REPEAT GEN_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH; LH_FLOW_BASE]]);;

let LH_CURRY_NOTES_CLEAN = prove
 (`!n N:A->bool body xs p.
    (!ys v. (!i. lh_pure (v i)) ==> lh_pure (body ys v)) /\
    (!i. lh_pure (p i))
    ==> lh_pure (lh_curry_notes N body xs p n)`,
  INDUCT_TAC THEN REWRITE_TAC[LH_CURRY_NOTES] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_CLEAN_TABULATE THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LH_PURE_PUSH]]);;

(* Direct templates use the captured stack, e.g. a method on projections.
   Ordinary clauses inspect the major in slot 0. slot removes the major
   and skips the indices to recover the row prefix. All choices here
   depend only on the fixed values or the declaration. *)
let LH_DISPATCH = new_definition
 `lh_dispatch (k:num->A->bool) w r N J direct expr state slot tags row G (xs:A list) p =
    if direct xs then lh_notes k w r N J G (state xs) p (expr xs)
    else {t | ?j. tags xs j /\
      t IN lh_read_notes j (p 0)
        (lh_row_notes k w r N J G (lh_row_values (state xs)) (p o slot xs) (row xs j))}`;;

let LH_DISPATCH_FLOW = prove
 (`!k:num->A->bool w r N J direct expr state slot tags row G xs
     p:(X->bool)->num->A lh_note->bool.
    (!z. lh_flow (\s. G s z)) /\ (!i. lh_flow (\s. p s i)) ==>
    lh_flow (\s. lh_dispatch k w r N J direct expr state slot tags row (G s) xs (p s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_DISPATCH] THEN
  ASM_CASES_TAC `(direct:A list->bool) xs` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC LH_NOTES_FLOW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_FLOW; IN_ELIM_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_NEED_EXISTS THEN GEN_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC LH_NEED_GUARD THEN DISCH_TAC THEN
  SPEC_TAC(`y:A lh_note`,`y:A lh_note`) THEN REWRITE_TAC[GSYM LH_FLOW] THEN
  MATCH_MP_TAC LH_ROW_INSTRUCTION THEN
  BETA_TAC THEN ASM_REWRITE_TAC[o_THM]);;

let LH_PURE_TAGS = prove
 (`!tags:num->bool f:num->A lh_note->bool.
    (!j. lh_pure (f j)) ==> lh_pure {t | ?j. tags j /\ t IN f j}`,
  REWRITE_TAC[LH_PURE; IN_ELIM_THM] THEN MESON_TAC[]);;

let LH_DISPATCH_CLEAN = prove
 (`!k:num->A->bool w r N J direct expr state slot tags row G xs p.
    (!z. lh_pure (G z)) /\ (!i. lh_pure (p i)) ==>
    lh_pure (lh_dispatch k w r N J direct expr state slot tags row G xs p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_DISPATCH] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC LH_CLEAN_NOTES THEN EXISTS_TAC `[]:num list` THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`(expr:A list->lh_term) xs`,`t:lh_term`) THEN
    MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_ABSENT; MEM];
    MATCH_MP_TAC LH_PURE_TAGS THEN GEN_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC LH_ROW_CLEAN THEN ASM_REWRITE_TAC[o_THM]]);;

let LH_DISPATCH_CALL = prove
 (`!k:num->A->bool w r N J direct expr state slot tags row G xs p n x u.
    lh_admissible N x u ==>
    lh_ask (lh_curry_notes N
      (lh_dispatch k w r N J direct expr state slot tags row G) xs p (SUC n)) x u =
    lh_curry_notes N (lh_dispatch k w r N J direct expr state slot tags row G)
       (CONS x xs) (lh_push u p) n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[LH_CURRY_NOTES] THEN
  MATCH_MP_TAC (BETA_RULE (ISPECL [`N:A->bool`;`(:A)`;
    `\a v. lh_curry_notes N
        (lh_dispatch (k:num->A->bool) w r N J direct expr state slot tags row G)
        (CONS a xs) (lh_push v p) n`;`x:A`;`u:A lh_note->bool`] LH_ASK_TABULATE)) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  MATCH_MP_TAC LH_CURRY_NOTES_FLOW THEN BETA_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_DISPATCH_FLOW THEN ASM_REWRITE_TAC[LH_FLOW_BASE];
    INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH; LH_FLOW_BASE]]);;

let LH_PEER_STEP = new_definition
 `lh_peer_step (k:num->A->bool) w r N J active base arity direct expr state slot tags row G (z:lh_symbol) =
    if active z then lh_curry_notes N
      (lh_dispatch k w r N J (direct z) (expr z) (state z) (slot z) (tags z) (row z) G)
      [] (\i. {}) (arity z)
    else base z`;;

let LH_SIMULTANEOUS_PEERS = prove
 (`!k:num->A->bool w r N J active base arity direct expr state slot tags row.
    (!z:lh_symbol. lh_pure (base z)) ==>
    let step = lh_peer_step k w r N J active base arity direct expr state slot tags row in
    let G = lh_bank (lh_tables (lh_simultaneous step)) in
    G = step G /\ (!z. lh_pure (G z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PEER_TABLES) THEN REWRITE_TAC[LH_PEER_STEP] THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `(active:lh_symbol->bool) z` THEN
    ASM_REWRITE_TAC[LH_FLOW_BASE] THEN MATCH_MP_TAC LH_CURRY_NOTES_FLOW THEN
    BETA_TAC THEN REWRITE_TAC[LH_FLOW_BASE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LH_DISPATCH_FLOW THEN ASM_REWRITE_TAC[LH_BANK_FLOW];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_CURRY_NOTES_CLEAN THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_DISPATCH_CLEAN THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[LH_PURE; NOT_IN_EMPTY]]]);;
