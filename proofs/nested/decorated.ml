(* Interpretation of a source term. d supplies ordinary values, p the
   local records, G the records of symbols. J selects the constructor
   tag for a legal projection. No observation is read by lh_eval. *)
let LH_NOTES = new_recursive_definition LH_TERM_RECURSION
 `(!k:num->A->bool w:lh_symbol->A list->A r:num->num N:A->bool J:num->num
    G:lh_symbol->A lh_note->bool d:num->A p:num->A lh_note->bool i.
    lh_notes k w r N J G d p (lh_var i) = p i) /\
  (!k w r N J G d p l. lh_notes k w r N J G d p (lh_sort_tm l) = {}) /\
  (!k w r N J G d p c us. lh_notes k w r N J G d p (lh_const_tm c us) =
     lh_mask N (lh_eval k w r d (lh_const_tm c us)) (G (lh_global c (MAP (lh_leval r) us)))) /\
  (!k w r N J G d p f x. lh_notes k w r N J G d p (lh_apply f x) =
     lh_mask N (lh_eval k w r d (lh_apply f x))
       (lh_ask (lh_notes k w r N J G d p f) (lh_eval k w r d x) (lh_notes k w r N J G d p x))) /\
  (!k w r N J G d p a b. lh_notes k w r N J G d p (lh_lam_tm a b) =
     lh_mask N (lh_eval k w r d (lh_lam_tm a b))
       (lh_tabulate N (lh_el k (lh_eval k w r d a))
        (\x u. lh_notes k w r N J G (lh_push x d) (lh_push u p) b))) /\
  (!k w r N J G d p a b. lh_notes k w r N J G d p (lh_pi_tm a b) =
     lh_mask N (lh_eval k w r d (lh_pi_tm a b))
       (lh_product_notes (lh_eval k w r d a) (lh_el k (lh_eval k w r d a))
        (\x. lh_notes k w r N J G (lh_push x d) (lh_push {} p) b))) /\
  (!k w r N J G d p a x b. lh_notes k w r N J G d p (lh_let a x b) =
     lh_notes k w r N J G (lh_push (lh_eval k w r d x) d)
       (lh_push (lh_notes k w r N J G d p x) p) b) /\
  (!k w r N J G d p f i x. lh_notes k w r N J G d p (lh_proj_tm f i x) =
     lh_mask N (lh_eval k w r d (lh_proj_tm f i x))
       (lh_select_notes (J f) i (lh_notes k w r N J G d p x))) /\
  (!k w r N J G d p n. lh_notes k w r N J G d p (lh_numeral n) = {}) /\
  (!k w r N J G d p bs. lh_notes k w r N J G d p (lh_string bs) =
     lh_mask N (lh_eval k w r d (lh_string bs)) (G (lh_bytes bs)))`;;

let LH_DECORATED = new_definition
 `lh_decorated (k:num->A->bool) w r N J G d p t =
    (lh_eval k w r d t,lh_notes k w r N J G d p t)`;;

let LH_ERASE = prove
 (`!k:num->A->bool w r N J G d p t.
    FST (lh_decorated k w r N J G d p t) = lh_eval k w r d t`,
  REWRITE_TAC[LH_DECORATED]);;

let LH_NOTES_RENAME = prove
 (`!t k:num->A->bool w r N J G d p f.
    lh_notes k w r N J G d p (lh_rename f t) = lh_notes k w r N J G (d o f) (p o f) t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_RENAME; LH_NOTES; LH_EVAL; LH_EVAL_RENAME; LH_PUSH_RENAME; o_THM]);;

let LH_NOTES_LIFT = prove
 (`!k:num->A->bool w r N J G d p s x h.
    lh_notes k w r N J G (lh_push x d) (lh_push h p) o lh_lift s =
    lh_push h (lh_notes k w r N J G d p o s)`,
  REWRITE_TAC[LH_NUM_EXT; LH_LIFT_CLAUSES; o_THM; LH_NOTES; LH_PUSH;
    LH_NOTES_RENAME; LH_PUSH_SUC]);;

let LH_NOTES_SUB = prove
 (`!t k:num->A->bool w r N J G d p s.
    lh_notes k w r N J G d p (lh_sub s t) =
    lh_notes k w r N J G (lh_eval k w r d o s) (lh_notes k w r N J G d p o s) t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_SUB; LH_NOTES; LH_EVAL; LH_EVAL_SUB; LH_EVAL_LIFT; LH_NOTES_LIFT; o_THM]);;

let LH_NOTES_INST = prove
 (`!t k:num->A->bool w r N J G d p s.
    lh_notes k w r N J G d p (lh_inst s t) =
    lh_notes k w (lh_leval r o s) N J G d p t`,
  REWRITE_TAC[LH_INST] THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_MAP_LEVELS; LH_NOTES; LH_EVAL; REWRITE_RULE[LH_INST] LH_EVAL_INST;
    LH_LEVAL_SUB; GSYM MAP_o; o_DEF; ETA_AX]);;

let LH_NOTES_PLUG = prove
 (`!k:num->A->bool w r N J G d p x b.
    lh_notes k w r N J G d p (lh_plug x b) =
    lh_notes k w r N J G (lh_push (lh_eval k w r d x) d)
      (lh_push (lh_notes k w r N J G d p x) p) b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_PLUG; LH_NOTES_SUB] THEN
  AP_THM_TAC THEN BINOP_TAC THEN REWRITE_TAC[LH_NUM_EXT; LH_PUSH; o_THM; LH_EVAL; LH_NOTES]);;

let LH_FLOW_PUSH = prove
 (`!p:(X->bool)->num->Y->bool h.
    lh_flow h /\ (!i. lh_flow (\s. p s i))
    ==> !i. lh_flow (\s. lh_push (h s) (p s) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH; ETA_AX]);;

let LH_NOTES_FLOW = prove
 (`!t k:num->A->bool w r N J G d p:(X->bool)->num->A lh_note->bool.
    (!z. lh_flow (\s. G s z)) /\ (!i. lh_flow (\s. p s i)) ==>
    lh_flow (\s. lh_notes k w r N J (G s) d (p s) t)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_NOTES] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LH_FLOW_BASE; LH_FLOW_MASK; LH_FLOW_ASK; LH_FLOW_TABULATE;
    LH_FLOW_PRODUCT; LH_FLOW_SELECT; LH_FLOW_PUSH] THEN
  MATCH_MP_TAC LH_FLOW_MASK THEN
  (MATCH_MP_TAC LH_FLOW_TABULATE ORELSE MATCH_MP_TAC LH_FLOW_PRODUCT) THEN
  REPEAT GEN_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH; LH_FLOW_BASE]);;

let LH_BODY_FLOW = prove
 (`!b k:num->A->bool w r N J G d p x.
    lh_flow (\u. lh_notes k w r N J G (lh_push x d) (lh_push u p) b)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LH_NOTES_FLOW THEN
  REWRITE_TAC[LH_FLOW_BASE] THEN INDUCT_TAC THEN REWRITE_TAC[LH_PUSH; LH_FLOW_BASE]);;

let LH_PURE_PUSH = prove
 (`!p:num->A lh_note->bool h.
    lh_pure h /\ (!i. lh_pure (p i)) ==> !i. lh_pure (lh_push h p i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH]);;

let LH_PURE_EMPTY = prove
 (`lh_pure ({}:A lh_note->bool)`, REWRITE_TAC[LH_PURE; NOT_IN_EMPTY]);;

let LH_CLEAN_NOTES = prove
 (`!names t k:num->A->bool w r N J G d p.
    lh_absent names t /\ (!i ns. ~MEM i names ==> lh_pure (G (lh_global i ns))) /\
    (!bs. lh_pure (G (lh_bytes bs))) /\ (!i. lh_pure (p i))
    ==> lh_pure (lh_notes k w r N J G d p t)`,
  GEN_TAC THEN MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_NOTES; LH_ABSENT] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST [MATCH_ACCEPT_TAC LH_PURE_EMPTY; FIRST_ASSUM MATCH_ACCEPT_TAC;
    CHANGED_TAC BETA_TAC; CONJ_TAC;
    MATCH_MP_TAC (last(CONJUNCTS(SPEC_ALL LH_MASK_LAWS)));
    MATCH_MP_TAC LH_CLEAN_ASK; MATCH_MP_TAC LH_CLEAN_SELECT;
    MATCH_MP_TAC LH_CLEAN_PRODUCT; MATCH_MP_TAC LH_CLEAN_TABULATE;
    MATCH_MP_TAC LH_PURE_PUSH; FIRST_ASSUM MATCH_MP_TAC;
    GEN_TAC; DISCH_THEN STRIP_ASSUME_TAC]));;

let LH_ADMISSIBLE_PUSH = prove
 (`!N:A->bool d p x s.
    lh_admissible N x s /\ (!i. lh_admissible N (d i) (p i))
    ==> !i. lh_admissible N (lh_push x d i) (lh_push s p i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH]);;

let LH_NOTES_ADMISSIBLE = prove
 (`!t k:num->A->bool w r N J G d p.
    (!i. lh_admissible N (d i) (p i))
    ==> lh_admissible N (lh_eval k w r d t) (lh_notes k w r N J G d p t)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_NOTES; LH_EVAL; LH_MASK_LAWS; LH_ADMISSIBLE_PUSH;
    MESON[LH_ADMISSIBLE] `!N:A->bool x. lh_admissible N x {}`]);;

let LH_NOTES_BETA = prove
 (`!k:num->A->bool w r N J G d p a b x.
    (!i. lh_admissible N (d i) (p i)) /\
    ~(N (lh_eval k w r d (lh_lam_tm a b))) /\
    lh_eval k w r d x IN lh_el k (lh_eval k w r d a) /\
    lh_eval k w r d (lh_apply (lh_lam_tm a b) x) = lh_eval k w r d (lh_plug x b)
    ==> lh_notes k w r N J G d p (lh_apply (lh_lam_tm a b) x) =
        lh_notes k w r N J G d p (lh_plug x b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [LH_NOTES] THEN
  ASM_REWRITE_TAC[LH_NOTES] THEN
  SUBGOAL_THEN `!s. lh_mask N (lh_eval (k:num->A->bool) w r d (lh_lam_tm a b)) s = s`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[LH_MASK]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_ASK_TABULATE; LH_BODY_FLOW; LH_NOTES_ADMISSIBLE] THEN
  MP_TAC(ISPECL [`lh_plug x b`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;
    `p:num->A lh_note->bool`] LH_NOTES_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[LH_NOTES_PLUG] THEN SIMP_TAC[LH_MASK_LAWS]);;
