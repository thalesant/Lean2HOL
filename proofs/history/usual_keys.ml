(* The three continuations let the same pattern match certify the syntax
   alone, or additionally say which of the three curried values to use. *)
let LH_USUAL_CASE = new_definition
 `lh_usual_case e n t ns ext pick sound <=>
    (?c d eq_id refl. n = 0 /\ ns = [] /\ t = lh_propext_type c eq_id /\
      lh_listed e (lh_iff_family c d) /\ MEM (lh_checked d []) e /\
      lh_listed e (lh_identity_family eq_id refl) /\ MEM (lh_checked refl [SUC 0]) e /\ ext c) \/
    (?c d i. n = 1 /\ ns = [i] /\ t = lh_choice_type c /\
      lh_listed e (lh_nonempty_family c d) /\ MEM (lh_checked d [i]) e /\ pick c i) \/
    (?qt mk eq_id refl i. n = 1 /\ ns = [i] /\ t = lh_quot_sound_type qt mk eq_id /\
      lh_listed e (lh_identity_family eq_id refl) /\ MEM (lh_checked refl [i]) e /\
      MEM (lh_roleof lh_r_quot qt) e /\ MEM (lh_checked qt [i]) e /\
      MEM (lh_roleof lh_r_mk mk) e /\ MEM (lh_checked mk [i]) e /\ sound i)`;;

let LH_USUAL_SHAPE = new_definition
 `lh_usual_shape e n t ns <=> lh_usual_case e n t ns (\c. T) (\c i. T) (\i. T)`;;

let LH_USUAL_WITNESS = new_definition
 `lh_usual_witness (k:num->A->bool) (w:lh_symbol->B list->A) e n t ns v <=>
    lh_usual_case e n t ns
      (\c. v = lh_propext k (\p q. lh_app k (lh_app k (w (lh_global c []) []) p) q))
      (\c i. v = lh_choice k i (\a. lh_app k (w (lh_global c [i]) []) a))
      (\i. v = lh_quot_sound k i)`;;

let LH_USUAL_EXISTS = prove
 (`!k:num->A->bool w:lh_symbol->A list->A e n t ns. lh_usual_shape e n t ns
    ==> ?v. lh_usual_witness k w e n t ns v`,
  REWRITE_TAC[LH_USUAL_SHAPE;LH_USUAL_WITNESS;LH_USUAL_CASE;
    EXISTS_OR_THM; LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM] THEN
  MESON_TAC[]);;

let LH_USUAL_SHAPES = prove
 (`!k:num->A->bool raw limit xs e w n t ns v u.
    lh_history_inv k raw limit xs e w /\ lh_usual_witness k w e n t ns v
    ==> v IN lh_el k (lh_eval k w (lh_from_list ns) u t)`,
  REWRITE_TAC[LH_USUAL_WITNESS;LH_USUAL_CASE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun p ->
    let facts = CONJUNCTS(MATCH_MP LH_HISTORY_INV_ELIM p) in
    ASSUME_TAC(hd facts) THEN ASSUME_TAC(el 7 facts) THEN
    ASSUME_TAC(REWRITE_RULE[LH_QUOTIENT_ENTRIES] (MATCH_MP LH_HISTORY_QUOTIENT_ENTRIES p)))
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC LH_PROPEXT_AT THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`d:num`;`refl:num`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_CHOICE_POSTULATE_AT THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`d:num`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_QUOT_SOUND_AT THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`refl:num`] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`lh_r_quot`;`qt:num`;`[i:num]`]) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`lh_r_mk`;`mk:num`;`[i:num]`]) THEN
    REWRITE_TAC[LH_QUOTIENT_ROLES;MEM;LH_QUOTIENT_OPERATION;LH_FROM_LIST;LENGTH;LT;EL;HD;
      distinctness "lh_role"] THEN ASM_MESON_TAC[]]);;

let LH_USUAL_KEY = new_definition
 `lh_usual_key e (a:lh_tx#lh_item list#(lh_item list)list) z <=>
    ?c n t ns. FST a = lh_ordinary c n t lh_postulate /\ z = lh_global c ns /\
               lh_usual_shape e n t ns`;;

let LH_USUAL_PROVIDE = new_definition
 `lh_usual_provide (k:num->A->bool) e (w:lh_symbol->A list->A)
                    (a:lh_tx#lh_item list#(lh_item list)list) z =
    @v. ?c n t ns. FST a = lh_ordinary c n t lh_postulate /\ z = lh_global c ns /\
                   lh_usual_witness k w e n t ns v`;;

let LH_USUAL_RAW = new_definition
 `lh_usual_raw (k:num->A->bool) base l =
    lh_chosen_raw k (lh_concrete_handler k) lh_usual_key (lh_usual_provide k) base l`;;

let LH_USUAL_TEST = prove
 (`!k:num->A->bool raw limit xs e w a. lh_history_inv k raw limit xs e w
    ==> lh_test_subset k lh_usual_key (lh_usual_provide k e w a) w e a`,
  REWRITE_TAC[LH_TEST_SUBSET] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_usual_shape e n t ns` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_USUAL_KEY]) THEN
    ASM_REWRITE_TAC[injectivity "lh_tx";injectivity "lh_symbol"] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_USUAL_PROVIDE;injectivity "lh_tx";injectivity "lh_symbol";
    GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2] THEN
  MATCH_MP_TAC LH_USUAL_SHAPES THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`limit:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;`e:lh_item list`;`n:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_ACCEPT_TAC o SELECT_RULE o MATCH_MP
    (ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`] LH_USUAL_EXISTS)));;
