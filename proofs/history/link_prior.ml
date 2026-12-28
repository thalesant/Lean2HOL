(* Index comparison is needed for every legal tuple of this component.
   It uses the fixed arguments and agreement on the earlier vocabulary. *)
let LH_COPIED_DOMAIN = prove
 (`!k:num->A->bool w v e m r cap wide ps h b f us qs y r0 x d.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_check_families e m r cap wide ps h /\
    lh_indices (EL b wide) = lh_indices (lh_special ps us qs f) /\
    (!js. lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) js <=>
          lh_index_spine k (lh_eval k y r0) x (lh_indices f) js)
    ==> !js. js IN lh_catalogue_domain k w r d wide b
              ==> lh_index_spine k (lh_eval k y r0) x (lh_indices f) js`,
  REWRITE_TAC[LH_CATALOGUE_DOMAIN; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_index_domain (k:num->A->bool) v r d wide (b,js)` MP_TAC THENL
   [MATCH_MP_TAC LH_INDEX_RETURN THEN MAP_EVERY EXISTS_TAC
     [`e:lh_item list`;`w:lh_symbol->A list->A`;`m:num`;`cap:num`;`ps:lh_entry list`;`h:lh_level`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES];
    ASM_REWRITE_TAC[LH_INDEX_DOMAIN; FST; SND] THEN MESON_TAC[]]);;

let LH_PRIOR_AT = new_definition
 `lh_prior_at (sys:(num,A,A list,A)lh_system) copy D X P prefix (rank:num->num) b j us qs <=>
    ?names W prev i.
      (!c. ~MEM c names ==> rank c < rank j) /\
      prefix b = lh_sub (lh_feed lh_var qs) (W i) /\
      (!js. js IN D b /\ (b,js) IN P ==> (i,js) IN lh_generated prev) /\
      lh_replay_origins sys copy X P prefix names (lh_feed lh_var qs) W prev`;;

let LH_ALL_PRIOR = prove
 (`!sys:(num,A,A list,A)lh_system copy D X P prefix rank.
    lh_prior_blocks sys copy D X P prefix rank <=>
    !j us qs b. copy b /\ lh_call j us qs = prefix b /\ ~(D b = {})
       ==> lh_prior_at sys copy D X P prefix rank b j us qs`,
  REWRITE_TAC[LH_PRIOR_BLOCKS; LH_PRIOR_AT]);;

let LH_LINK_PRIOR = prove
 (`!k:num->A->bool y e m r cap fs ks hits wide vs packs out x d w b a us qs f sys1 copy D X P prefix rank j names vs1.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k y e m r cap fs wide ps h vs in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let prev = lh_truth_rules k (lh_eval k y r) d (lh_row_range vs) rows (lh_row_index vs) result in
    oc_sizes k /\ lh_live k e y /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_walk_fields k y r (\j. lh_star k) ps x d /\ lh_leval r h = 0 /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v w /\
    MEM f fs /\ m = LENGTH us /\ list_of_seq r m = MAP (lh_leval b) us /\
    x = MAP (lh_eval k w b a) qs /\
    (!c. ~MEM c names ==> (rank:num->num) c < rank (lh_name f)) /\
    prefix j = lh_call (lh_name f) us qs /\ lh_address (EL j vs1) = (us,qs,f) /\
    (!js. js IN D j ==> lh_index_spine k (lh_eval k y r) d (lh_indices f) js) /\
    (!js. (j,js) IN P ==> lh_star k IN lh_el k (lh_public_code k w b a vs1 (j,js))) /\
    lh_replay_origins sys1 copy X P prefix names (lh_feed lh_var qs)
      (\i. lh_inst (lh_actuals us) (lh_catalogue_call vs i)) prev
    ==> lh_prior_at sys1 copy D X P prefix rank j (lh_name f) us qs`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PRIOR_COORDINATE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `i:num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))] THEN
  let prev = `lh_truth_rules (k:num->A->bool) (lh_eval k y r) d (lh_row_range vs)
    (FST o lh_at_row vs (lh_pick_row e (APPEND e (lh_permit r (lh_headers m wide))) m r cap wide
      (lh_pars (HD fs)) (lh_height (HD fs)) vs)) (lh_row_index vs)
    (SND o lh_at_row vs (lh_pick_row e (APPEND e (lh_permit r (lh_headers m wide))) m r cap wide
      (lh_pars (HD fs)) (lh_height (HD fs)) vs))` in
  REWRITE_TAC[LH_PRIOR_AT] THEN MAP_EVERY EXISTS_TAC
    [`names:num list`;`\i. lh_inst (lh_actuals us) (lh_catalogue_call vs i)`;prev;`i:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `lh_address (EL j vs1) = (us,qs,f)` THEN
    REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(j:num,js:A list) IN P`) o SPEC `js:A list`) THEN
    ASM_REWRITE_TAC[LH_PUBLIC_CODE; LET_DEF; LET_END_DEF; FST; SND]]);;
