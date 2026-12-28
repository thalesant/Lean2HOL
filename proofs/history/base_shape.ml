(* Closure under taking one field is what makes a numerical
   instruction with empty field evidence sound. *)
let LH_BASE_SHAPE = new_definition
 `lh_base_shape e c <=>
   ?cs nr. MEM (lh_block 0 [lh_fam c [] [] (lh_succ lh_zero) cs] nr) e /\
           LENGTH cs = 2 /\
           ALL (\t. lh_fields t = [] \/ lh_fields t = [lh_assume (lh_const_tm c [])]) cs`;;

let LH_BASE_SHAPE_TX = prove
 (`!tx e r cap items op c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items /\ (op = lh_r_nat \/ op = lh_r_bool)
    ==> lh_base_shape e c`,
  lh_numeral_transaction_tac LH_BASE_SHAPE
    (DISCH_TAC THEN FIRST_ASSUM(fun th ->
       let args = snd(strip_comb (rand (rator (concl th)))) in
       let cs = rand (rand (rator (el 1 args))) in
       MAP_EVERY EXISTS_TAC [cs; el 2 args]) THEN
     ASM_REWRITE_TAC[LENGTH; ALL; LH_FIELDS; ARITH]));;

let LH_BASE_SHAPE_PROGRAM = prove
 (`!l cap e. lh_program lh_catalog cap e l /\
    (!op c. MEM (lh_roleof op c) e /\ (op = lh_r_nat \/ op = lh_r_bool)
       ==> lh_base_shape e c)
    ==> !op c. MEM (lh_roleof op c) (lh_record_run e l) /\
               (op = lh_r_nat \/ op = lh_r_bool)
            ==> lh_base_shape (lh_record_run e l) c`,
  lh_numeral_program_tac LH_BASE_SHAPE LH_BASE_SHAPE_TX);;

let LH_BASE_CASES = prove
 (`!k:num->A->bool raw next cap l c cs nr.
    let handler = lh_with_roots k next in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\
    MEM (lh_block 0 [lh_fam c [] [] (lh_succ lh_zero) cs] nr) (lh_record_run [] l)
    ==> ?b t. lh_local_laws k 1 (lh_family k c [] 0 1) [] []
      (lh_ctor_meanings k w b (\j. lh_star k) (lh_fam c [] [] (lh_succ lh_zero) cs))
      (w (lh_global c []) []) t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  lh_closed_laws_tac THEN MESON_TAC[]);;

let LH_BASE_FIELDS = prove
 (`!k:num->A->bool w b c t ys.
    (lh_fields t = [] \/ lh_fields t = [lh_assume (lh_const_tm c [])]) /\
    SND (lh_ctor_meaning k w b (\j. lh_star k) t) [] ys
    ==> ALL (\y. y IN lh_el k (w (lh_global c []) [])) ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_CTOR_MEANING] THEN STRIP_TAC THEN
  UNDISCH_TAC `lh_walk_fields (k:num->A->bool) w b (\j. lh_star k) (lh_fields t) ys u` THEN
  ASM_REWRITE_TAC[LH_WALK_FIELDS; LH_ENTRY_INJ; LH_EVAL; MAP] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
  ASM_MESON_TAC[LH_EVAL; MAP]);;
