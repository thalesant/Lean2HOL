(* Compare before reading a particular sample. The observers may differ
   in signature, levels, assignment and number of input binders. *)
let LH_MARKED_CHILD = prove
 (`!k:num->A->bool w0 r0 N0 J0 G0 d0 h0 w r N J G d h t earlier later s
     paint0 paint names W R public i v u ds ts b n l Q m xs cs j js.
    lh_retraced t earlier /\ lh_retraced (lh_sub s t) later /\
    lh_exposure k w0 r0 N0 J0 G0 d0 h0 (paint0 earlier) (lh_input_route k v u ds ts b) n /\
    lh_exposure k w r N J G d h (paint later) Q m /\
    lh_notes k w0 r0 N0 J0 G0 d0 h0 (paint0 earlier) =
      lh_notes k w r N J G d h (paint later) /\
    oc_sizes k /\ lh_bounded k v l u ds /\
    (!y. y IN lh_samples k v u ds ==> (i,MAP (v (lh_extend_tuple k u y)) ts) IN R) /\
    public b = lh_sub s (W i) /\ Q xs cs j js
    ==> lh_child_trace k names s W R (public j) js`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun pre ->
    let undo,rest = CONJ_PAIR pre in
    let back,rest = CONJ_PAIR rest in
    let prev,rest = CONJ_PAIR rest in
    let fresh,rest = CONJ_PAIR rest in
    let notes,rest = CONJ_PAIR rest in
    let sizes,rest = CONJ_PAIR rest in
    let bounded,rest = CONJ_PAIR rest in
    let inputs,rest = CONJ_PAIR rest in
    let eq = MATCH_MP LH_COMPARE_EXPOSURES (CONJ prev (CONJ fresh notes)) in
    let aligned = ONCE_REWRITE_RULE[GSYM eq] fresh in
    let past = MATCH_MP LH_ROUTE_PAST (CONJ sizes (CONJ bounded (CONJ aligned inputs))) in
    let same = TRANS (AP_TERM `lh_sub s` (MATCH_MP LH_RETRACED_EQ undo))
                     (SYM(MATCH_MP LH_RETRACED_EQ back)) in
    REWRITE_TAC[LH_CHILD_TRACE] THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;`J:num->num`;
      `G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;`t:lh_term`;
      `earlier:lh_term`;`later:lh_term`;`paint:lh_term->lh_term`;`\a:num c:num. a = i /\ c = b`;
      `m:num`;`Q:A list->A list->num->A list->bool`;`m:num`;`public:num->lh_term`;
      `xs:A list`;`cs:A list`;`j:num`] THEN
    REWRITE_TAC[undo; back; same; past; fresh; rest] THEN MESON_TAC[CONJUNCT1 rest]));;
