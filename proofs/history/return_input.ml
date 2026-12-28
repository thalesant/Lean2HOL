(* Only the supported parameters carry observations.  Fill the tail
   with empty notes so that the frame is admissible everywhere. *)
let LH_PARAMETER_NOTES = new_definition
 `lh_parameter_notes (k:num->A->bool) v r N K H d s l i =
    if i < l then lh_notes k v r N K H d (\j. {}) (s i) else {}`;;

let LH_PARAMETER_FRAME = prove
 (`!k:num->A->bool w v r0 r ps x d N K H s.
    let h = lh_parameter_notes k v r N K H d s (LENGTH ps) in
    lh_binders ps /\ lh_fits k w r0 ps x /\
    (!i. i < LENGTH ps ==> x i = lh_eval k v r d (s i) /\
                lh_pure (lh_notes k v r N K H d (\j. {}) (s i)))
    ==> lh_paint_frame k w r0 N ps x ps x h /\
        (!i. i < LENGTH ps ==> x i = lh_eval k v r d (s i) /\
                h i = lh_notes k v r N K H d (\j. {}) (s i))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PAINT_FRAME; LH_PARAMETER_NOTES; LH_SHIFTED;
              LE_REFL; SUB_REFL; ADD_CLAUSES; o_DEF; ETA_AX] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[LH_PURE_EMPTY];
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC LH_NOTES_ADMISSIBLE THEN REWRITE_TAC[LH_ADMISSIBLE];
      REWRITE_TAC[LH_ADMISSIBLE]];
    DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* The row and the field list come from the earlier witness.  Keep
   its original evaluator for the compact slots. *)
let LH_RETURN_ROW = new_definition
 `lh_return_row (k:num->A->bool) w e m r cap fs ps x zs fields y
          coords rows owner result witness <=>
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let slots = rows (lh_row_number k witness) and shape = SND (lh_unpair k witness) in
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\
    lh_binders ps /\ lh_fits k w r ps x /\
    (?endd. lh_walk_fields k w r x zs fields endd) /\
    (?height own js ss rs.
       lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
         fs ps height ps ps I own js zs ss slots rs) /\
    lh_match_given k slots shape fields /\
    (?l. 0 < l /\ lh_layout k (lh_eval k y r) l x slots) /\
    shape IN lh_choices k (lh_eval k y r) x slots /\
    lh_applicable (lh_truth_rules k (lh_eval k y r) x coords rows owner result) witness`;;

let LH_RETURN_INPUT = prove
 (`!k:num->A->bool w e m r cap fs ps x zs fields y coords rows owner result witness
       N J G h P g s W B tag count n f marked inputs cs is.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_return_row k w e m r cap fs ps x zs fields y coords rows owner result witness /\
    lh_descent_data k w exp m r cap N J G fs ps x P g (\i. lh_sub s (W i)) B tag count /\
    lh_paint_frame k w r N ps x ps x h /\ n < LENGTH zs /\ EL n zs = lh_assume f /\
    lh_painted P g n f marked /\
    lh_follow k (lh_notes k w r N J G (lh_before_field x fields n)
                 (ITER n (lh_push {}) h) marked) inputs cs tag is
    ==> ?i. B = lh_sub s (W i) /\ i < LENGTH fs /\
          (i,is) IN lh_prior_inputs (lh_truth_rules k (lh_eval k y r) x coords rows owner result) witness`,
  REWRITE_TAC[LH_RETURN_ROW; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let exp = `APPEND e (lh_permit r (lh_headers m fs))` in
  MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    exp;`m:num`;`r:num->num`;`cap:num`;`lh_derives e m r cap`;`fs:lh_family list`;
    `ps:lh_entry list`;`height:lh_level`;`ps:lh_entry list`;`ps:lh_entry list`;
    `I:num->num`;`own:num`;`js:lh_term list`;`ss:lh_shape list`;
    `(rows:num->lh_slot list) (lh_row_number (k:num->A->bool) witness)`;`rs:lh_term list`;
    `x:num->A`;`fields:A list`;`endd:num->A`;`SND (lh_unpair (k:num->A->bool) witness)`;
    `n:num`;`f:lh_term`;`N:A->bool`;`x:num->A`;`h:num->A lh_note->bool`;
    `J:num->num`;`G:lh_symbol->A lh_note->bool`;`P:lh_term->bool`;`g:num`;
    `\i. lh_sub s ((W:num->lh_term) i)`;`B:lh_term`;`tag:num`;`count:num`;
    `inputs:A list`;`cs:A list`;`tag:num`;`is:A list`;`e:lh_item list`;
    `y:lh_symbol->A list->A`;`l:num`;`coords:num->bool`;`rows:num->lh_slot list`;
    `owner:num->num`;`result:num->lh_term list`;`witness:A`] LH_HISTORY_SAMPLE_DESCENT) THEN
  REWRITE_TAC[I_O_ID; SUB_REFL; ADD_CLAUSES] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [EXISTS_TAC `marked:lh_term` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LH_DERIVATION_SUPPORT THEN FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_PREPARED]) THEN
      MESON_TAC[LH_REGISTER; LH_REGISTER_LAWS]];
    STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]]);;
