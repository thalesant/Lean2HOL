(* A predicate conclusion is the pair (member, index values).
   This is a second use of the stage 7 rule system. There is no
   choice of proof value at a premise. *)
let LH_TRUTH_RULES = new_definition
 `lh_truth_rules (k:num->A->bool) v d cs rows owner result =
    lh_rules (lh_shape_set k v d cs rows) (lh_shape_index k v d owner result)
      (lh_shape_ports k v d rows) (lh_shape_target k v d rows)`;;

let LH_TRUTH_GENERATED = prove
 (`!k:num->A->bool v d cs rows owner result q.
    q IN lh_generated (lh_truth_rules k v d cs rows owner result) <=>
    lh_star k IN lh_fiber (lh_pred_rules k v d cs rows owner result) q`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [SPEC_TAC(`q:num#A list`,`q:num#A list`) THEN
    MATCH_MP_TAC LH_GENERATED_INDUCT THEN
    REWRITE_TAC[LH_TRUTH_RULES; LH_APPLICABLE; LH_ENABLED; LH_OUT; LH_POSITIONS; LH_INPUT_AT] THEN
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[LH_PRED_INTRO_CASES] THEN
    EXISTS_TAC `w:A` THEN RULE_ASSUM_TAC(REWRITE_RULE[IN]) THEN ASM_REWRITE_TAC[IN];
    MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
      `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
      `\s:A f:A->A. lh_star (k:num->A->bool)`;
      `\q:num#A list. \z:A. q IN lh_generated (lh_truth_rules (k:num->A->bool) v d cs rows owner result)`]
       LH_COMPACT_INDUCTION) THEN BETA_TAC THEN REWRITE_TAC[GSYM LH_PRED_RULES] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LH_PRED_RULES; LH_COMPACT_APPLICABLE] THEN
      REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[LH_GENERATED_CASES] THEN
      EXISTS_TAC `s:A` THEN REWRITE_TAC[LH_APPLICABLE; LH_TRUTH_RULES; LH_ENABLED; LH_OUT;
        LH_POSITIONS; LH_INPUT_AT] THEN RULE_ASSUM_TAC(REWRITE_RULE[IN; LH_TRUTH_RULES]) THEN ASM_REWRITE_TAC[IN];
      MESON_TAC[]]]);;

let LH_COPY_MASK = new_definition
 `lh_copy_mask (c:num->bool) = {q:num#A list | c (FST q)}`;;

let LH_PRED_F = new_definition
 `lh_pred_f (s:(num,A,A list,A)lh_system) c X Y =
    lh_original_step s (lh_copy_mask c) (X DIFF lh_copy_mask c) (Y INTER lh_copy_mask c)`;;

let LH_PRED_G = new_definition
 `lh_pred_g (s:(num,A,A list,A)lh_system) c X Y =
    lh_copy_step s (lh_copy_mask c) (X DIFF lh_copy_mask c) (Y INTER lh_copy_mask c)`;;

let LH_PRED_JOINT = prove
 (`!s:(num,A,A list,A)lh_system c. lh_joint (lh_pred_f s c) (lh_pred_g s c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_JOINT; LH_PRED_F; LH_PRED_G] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LH_JOINT] (ISPECL
     [`s:(num,A,A list,A)lh_system`;`lh_copy_mask c:num#A list->bool`] LH_SPLIT_JOINT)) THEN
  ASM SET_TAC[]);;

let LH_PRED_LEAST = prove
 (`!s:(num,A,A list,A)lh_system c.
    lh_least_pair (lh_pred_f s c) (lh_pred_g s c)
      (lh_generated s DIFF lh_copy_mask c) (lh_generated s INTER lh_copy_mask c)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:(num,A,A list,A)lh_system`;`lh_copy_mask c:num#A list->bool`]
    LH_SPLIT_GENERATED) THEN
  REWRITE_TAC[LH_LEAST_PAIR; LH_PRED_F; LH_PRED_G;
    SET_RULE `(a DIFF c) DIFF c = (a:A->bool) DIFF c`;
    SET_RULE `(a INTER c) INTER c = (a:A->bool) INTER c`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
    [`u DIFF lh_copy_mask c:num#A list->bool`;`v INTER lh_copy_mask c:num#A list->bool`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_ORIGINAL_STEP; LH_COPY_STEP]) THEN
  REWRITE_TAC[LH_ORIGINAL_STEP; LH_COPY_STEP] THEN ASM SET_TAC[]);;

let LH_NEEDS = new_definition
 `lh_needs (s:(num,A,A list,A)lh_system) w Z <=>
    !p. p IN lh_positions s w ==> lh_input_at s w p IN Z`;;

let LH_MIX = new_definition
 `lh_mix c (X:num#A list->bool) Y =
    (X DIFF lh_copy_mask c) UNION (Y INTER lh_copy_mask c)`;;

let LH_MIX_AT = prove
 (`!c X Y q:num#A list.
    q IN lh_mix c X Y <=> if c (FST q) then q IN Y else q IN X`,
  REWRITE_TAC[LH_MIX; LH_COPY_MASK; IN_DIFF; IN_UNION; IN_INTER; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let LH_PRED_G_CASES = prove
 (`!s:(num,A,A list,A)lh_system c X Y q.
    q IN lh_pred_g s c X Y <=>
    c (FST q) /\ ?w. lh_enabled s w /\ q = lh_out s w /\ lh_needs s w (lh_mix c X Y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_PRED_G; LH_COPY_STEP; LH_MIX; LH_NEEDS; IN_INTER; LH_COPY_MASK;
    IN_ELIM_THM] THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [IN] THEN
  REWRITE_TAC[LH_GEN_STEP] THEN MESON_TAC[]);;
