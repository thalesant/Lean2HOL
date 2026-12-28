let LH_IOTA_VALUE = prove
 (`!k:num->A->bool w e m r cap g d p x y t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_iota e m r cap p g x y t
    ==> lh_eval k w r d x = lh_eval k w r d y`,
  REWRITE_TAC[LH_REALIZATION; LH_MEETS; LH_STABLE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:lh_symbol->A list->A`) THEN
  REWRITE_TAC[LH_AGREES_REFL] THEN DISCH_THEN(CHOOSE_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `lh_premises (k:num->A->bool) w r q p` ASSUME_TAC THENL
   [REWRITE_TAC[LH_PREMISES] THEN ASM_MESON_TAC[REWRITE_RULE[SUBSET; IN] LH_DERIVATION_SOUND];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_SCHEMES]) THEN
  REWRITE_TAC[LH_BLOCK_LAWS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:lh_goal->bool`;`g:lh_entry list`;
    `x:lh_term`;`y:lh_term`;`t:lh_term`]) THEN
  ASM_REWRITE_TAC[LH_HOLDS; LH_SAT] THEN DISCH_THEN(MP_TAC o SPEC `d:num->A`) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LH_SLOT_ADMISSIBLE = prove
 (`!xs k:num->A->bool w r N J G d h.
    (!i. lh_admissible N (d i) (h i)) ==>
    ALL2 (lh_admissible N) (MAP (lh_eval k w r d) xs)
      (MAP (lh_notes k w r N J G d h) xs)`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[MAP; ALL2; LH_NOTES_ADMISSIBLE]);;

let LH_PREFIX_BUILD = prove
 (`!k:num->A->bool w e m r cap g N J G d h p c us ps xs b.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_prefix e m r cap p g c us (APPEND ps xs) b /\
    G (lh_global c (MAP (lh_leval r) us)) =
      lh_curry_notes N (lh_slot_build c (LENGTH ps)) [] (\i. {}) (LENGTH (APPEND ps xs))
    ==> let z = lh_call c us (APPEND ps xs) in
        R z = lh_mask N (E z) (lh_build_notes c (MAP E xs) (lh_vector_notes R xs))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`N:A->bool`;`J:num->num`;
    `G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;
    `p:lh_goal->bool`;`c:num`;`us:lh_level list`;`APPEND (ps:lh_term list) xs`;`b:lh_term`]
    LH_PREFIX_ASKS) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`N:A->bool`;`c:num`;`MAP (lh_eval (k:num->A->bool) w r d) ps`;
    `MAP (lh_eval (k:num->A->bool) w r d) xs`;
    `MAP (lh_notes (k:num->A->bool) w r N J G d h) ps`;
    `MAP (lh_notes (k:num->A->bool) w r N J G d h) xs`] LH_SLOT_BUILD_CALL) THEN
  ASM_SIMP_TAC[LH_SLOT_ADMISSIBLE; LH_SLOT_MAP; MAP_APPEND; LENGTH_APPEND; LENGTH_MAP]);;

(* The observer needs only the support bound at this row. Group
   membership can be witnessed at an earlier public prefix. *)
let LH_ORDINARY_ASKS = prove
 (`!k:num->A->bool w r N J G d h u l bound n v vs peers rows i z j us args ix a xs s.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let t = lh_row_body (lh_formals n) vs peers z in
    let major = lh_build_notes (lh_cname (lh_row_ctor vs z)) xs s in
    lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j /\
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
    lh_scope (LENGTH args + LENGTH xs) t /\
    (!i. lh_admissible N (d i) (h i)) /\ lh_admissible N a major ==>
    lh_asks (APPEND (MAP E args) (APPEND (MAP E ix) [a]))
      (APPEND (MAP R args) (APPEND (MAP R ix) [major]))
      (lh_ordinary_entry k w N J G u n vs peers i (MAP (lh_leval r) us)) =
    lh_peer_program k w r N J G d h args (lh_actuals us) n vs peers z xs s`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`u:num->A`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`bound:num`;`n:num`;`v:lh_level`;
    `vs:lh_view list`;`peers:num list`;`rows:lh_term list`;`i:num`;`z:num`;
    `j:num`;`us:lh_level list`;`MAP (lh_eval (k:num->A->bool) w r d) args`;
    `MAP (lh_notes (k:num->A->bool) w r N J G d h) args`;
    `MAP (lh_eval (k:num->A->bool) w r d) ix`;
    `MAP (lh_notes (k:num->A->bool) w r N J G d h) ix`;
    `a:A`;`xs:A list`;`s:num#A lh_note->bool`] LH_HISTORY_ROW_STACK) THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF; LENGTH_MAP; LH_SLOT_ADMISSIBLE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SLOT_PROGRAM) THEN
  ASM_REWRITE_TAC[]);;

let LH_ORDINARY_PEER_RESULT = prove
 (`!k:num->A->bool w e m r cap g N J G d h p u l bound n v vs peers rows i z j
    us args ix a xs s b.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let ys = APPEND args (APPEND ix [a]) in
    let x = lh_call (EL i peers) us ys in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j /\
    LENGTH args = lh_pcount vs + lh_width vs /\
    LENGTH ix = LENGTH (lh_indices (lh_spec (EL i vs))) /\
    lh_scope (LENGTH args + LENGTH xs) (lh_row_body (lh_formals n) vs peers z) /\
    lh_prefix e m r cap p g (EL i peers) us ys b /\
    G (lh_global (EL i peers) (MAP (lh_leval r) us)) =
       lh_ordinary_entry k w N J G u n vs peers i (MAP (lh_leval r) us) /\
    R a = lh_build_notes (lh_cname (lh_row_ctor vs z)) xs s ==>
    R x = lh_mask N (E x)
      (lh_peer_program k w r N J G d h args (lh_actuals us) n vs peers z xs s)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`g:lh_entry list`;`N:A->bool`;`J:num->num`;
    `G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;
    `p:lh_goal->bool`;`EL i (peers:num list)`;`us:lh_level list`;
    `APPEND args (APPEND ix [a:lh_term])`;`b:lh_term`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PREFIX_ASKS)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; MAP_APPEND; MAP] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ORDINARY_ASKS) THEN
  MAP_EVERY EXISTS_TAC [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`bound:num`;
    `v:lh_level`;`rows:lh_term list`;`j:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:lh_term`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;
    `h:num->A lh_note->bool`] LH_NOTES_ADMISSIBLE) THEN ASM_REWRITE_TAC[]);;
