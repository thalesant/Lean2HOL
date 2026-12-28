(* A witness uses exactly the same ordinary tuple and child positions
   before and after the change of copied predicates. *)
let LH_RULE_TRANSFER = prove
 (`!s:(num,A,A list,A)lh_system c X P w.
    lh_enabled s w /\ c (FST (lh_out s w)) /\ lh_needs s w (lh_mix c X P) /\
    (!p. p IN lh_positions s w /\ c (FST (lh_input_at s w p))
       ==> lh_input_at s w p IN lh_lfp (lh_pred_g s c X))
    ==> lh_out s w IN lh_lfp (lh_pred_g s c X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV
   [GSYM (SPEC `X:num#A list->bool` (MATCH_MP LH_INNER_FIXED (ISPECL [`s:(num,A,A list,A)lh_system`;
     `c:num->bool`] LH_PRED_JOINT)))] THEN
  ASM_REWRITE_TAC[LH_PRED_G_CASES] THEN EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `lh_needs (s:(num,A,A list,A)lh_system) w (lh_mix c X P)` THEN
  REWRITE_TAC[LH_NEEDS; LH_MIX_AT] THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let LH_PUBLIC_CLOSED = new_definition
 `lh_public_closed (s:(num,A,A list,A)lh_system) c X P <=>
    !w. lh_enabled s w /\ c (FST (lh_out s w)) /\ lh_needs s w (lh_mix c X P)
        ==> lh_out s w IN P`;;

let LH_LEAST_PUBLIC = prove
 (`!s:(num,A,A list,A)lh_system c X P.
    lh_public_closed s c X P ==> lh_lfp (lh_pred_g s c X) SUBSET P`,
  REWRITE_TAC[LH_PUBLIC_CLOSED] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_LFP_LEAST THEN
  REWRITE_TAC[SUBSET; LH_PRED_G_CASES] THEN ASM_MESON_TAC[]);;

(* The ordinary and recursive slots of a legal shape can be filled
   when every child proposition holds. Reuse the section construction
   for the full dependent input telescope, including empty branches. *)
let LH_TRUTH_FIELDS = prove
 (`!k:num->A->bool v d cs rows owner result h s Z.
    oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    s IN lh_shape_set k v d cs rows /\
    lh_needs (lh_truth_rules k v d cs rows owner result) s Z ==>
    ?ys. lh_actual_fields k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
      (\p. lh_prp k (lh_shape_target k v d rows s p IN Z)) ys /\
      lh_field_tuple k (rows (lh_row_number k s)) ys = SND (lh_unpair k s)`,
  REWRITE_TAC[LH_NEEDS; LH_TRUTH_RULES; LH_POSITIONS; LH_INPUT_AT; LH_SHAPE_PORTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`h:num`;
    `d:num->A`;`cs:num->bool`;`rows:num->lh_slot list`;`s:A`] LH_SHAPE_LAYOUT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(rows:num->lh_slot list) (lh_row_number (k:num->A->bool) s)`;
    `k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;`0`;
    `SND (lh_unpair (k:num->A->bool) s)`;
    `\p. lh_prp (k:num->A->bool) (lh_shape_target k v d rows s p IN Z)`;
    `\p:A. lh_star (k:num->A->bool)`] LH_FIELD_UNPACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LH_CHOICE_WIRED THEN MAP_EVERY EXISTS_TAC [`h:num`;`0`] THEN
      ASM_SIMP_TAC[LH_CLASS_ZERO; LH_PRP; LH_TRUTHS; IN_INSERT];
      ASM_SIMP_TAC[LH_PRP; LH_EL_POINTS; IN_SING]];
    MESON_TAC[]]);;

let LH_FILLED = new_definition
 `lh_filled (k:num->A->bool) v d rows s Z <=>
    ?ys. lh_actual_fields k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
      (\p. lh_prp k (lh_shape_target k v d rows s p IN Z)) ys /\
      lh_field_tuple k (rows (lh_row_number k s)) ys = SND (lh_unpair k s)`;;

let LH_TRUTH_PREMISES = prove
 (`!k:num->A->bool v d cs rows owner result h s Z.
    oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    s IN lh_shape_set k v d cs rows ==>
    (lh_needs (lh_truth_rules k v d cs rows owner result) s Z <=> lh_filled k v d rows s Z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_FILLED] THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC LH_TRUTH_FIELDS THEN MAP_EVERY EXISTS_TAC
      [`cs:num->bool`;`owner:num->num`;`result:num->lh_term list`;`h:num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`h:num`;
    `d:num->A`;`cs:num->bool`;`rows:num->lh_slot list`;`s:A`] LH_SHAPE_LAYOUT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(rows:num->lh_slot list) (lh_row_number (k:num->A->bool) s)`;
    `k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;`0`;
    `SND (lh_unpair (k:num->A->bool) s)`;
    `\p. lh_prp (k:num->A->bool) (lh_shape_target k v d rows s p IN Z)`;
    `ys:A list`] LH_FIELD_REPACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_CHOICE_WIRED THEN
    MAP_EVERY EXISTS_TAC [`h:num`;`0`] THEN ASM_SIMP_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[LH_PRP; LH_CLASS_ZERO; LH_TRUTHS] THEN
    COND_CASES_TAC THEN REWRITE_TAC[IN_INSERT];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[LH_NEEDS; LH_TRUTH_RULES;
       LH_INPUT_AT; LH_POSITIONS; LH_SHAPE_PORTS] THEN
    DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[LH_PRP] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[LH_EL_POINTS; NOT_IN_EMPTY]]);;

let LH_PUBLIC_INTROS = prove
 (`!k:num->A->bool v d cs rows owner result h c X P.
    oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    (!s. s IN lh_shape_set k v d cs rows /\ c (FST (lh_shape_index k v d owner result s)) /\
         lh_filled k v d rows s (lh_mix c X P)
         ==> lh_shape_index k v d owner result s IN P)
    ==> lh_public_closed (lh_truth_rules k v d cs rows owner result) c X P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_PUBLIC_CLOSED] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;
    `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
    `h:num`;`w:A`;`lh_mix c X P:num#A list->bool`] LH_TRUTH_PREMISES) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_TRUTH_RULES; LH_ENABLED; LH_OUT; IN]) THEN
  ASM_REWRITE_TAC[LH_TRUTH_RULES; LH_OUT; IN] THEN ASM_MESON_TAC[]);;
