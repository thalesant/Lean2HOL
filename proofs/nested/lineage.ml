(* Only copies need a trace. R contains the earlier inputs of the
   current witness. W includes earlier auxiliary components. A supplied
   expression uses the depth-aware argument test. For a marked child
   use the successful exposure itself, also under input binders. *)
let LH_CHILD_TRACE = new_definition
 `lh_child_trace (k:num->A->bool) names s W (R:num#A list->bool) z js <=>
    lh_from_args names s z \/
    ?w r N J G d h t earlier later paint C n Q m public xs ds b.
      lh_retraced t earlier /\ lh_retraced (lh_sub s t) later /\
      lh_past k w r N J G d h (paint (lh_sub s earlier)) C
        (\i ys cs is. (i,is) IN R) n /\
      lh_exposure k w r N J G d h (paint later) Q m /\
      (!i j. C i j ==> public j = lh_sub s (W i)) /\
      z = public b /\ Q xs ds b js`;;

let LH_TRACE_SOURCE = prove
 (`!k:num->A->bool names s W R z js.
    lh_child_trace k names s W R z js ==>
    lh_from_args names s z \/ ?i. z = lh_sub s (W i) /\ (i,js) IN R`,
  REWRITE_TAC[LH_CHILD_TRACE] THEN REPEAT GEN_TAC THEN DISCH_THEN DISJ_CASES_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  POP_ASSUM(REPEAT_TCL CHOOSE_THEN (fun pre ->
    let old,rest = CONJ_PAIR pre in
    let fresh,rest = CONJ_PAIR rest in
    let past,rest = CONJ_PAIR rest in
    let exposure,rest = CONJ_PAIR rest in
    let catalogue,rest = CONJ_PAIR rest in
    let target,mark = CONJ_PAIR rest in
    let undo = [MATCH_MP LH_RETRACED_EQ old; MATCH_MP LH_RETRACED_EQ fresh] in
    let observed = MATCH_MP LH_OBSERVATION_STABILITY (REWRITE_RULE undo exposure) in
    let source = MATCH_MP LH_PAST_PREMISE (REWRITE_RULE undo past) in
    let read = BETA_RULE(REWRITE_RULE[observed] source) in
    MP_TAC(MATCH_MP read mark) THEN MP_TAC catalogue THEN
    REWRITE_TAC[target] THEN MESON_TAC[])));;
