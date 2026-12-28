(* Ordinary explicit branch of lh_action. The constructor and peer
   entries are premises on the bank. The demonstrated site supplies
   both actual spines, the exact generated row and its reduct. *)
let LH_ORDINARY_ACTION = prove
 (`!k:num->A->bool w e m r cap g N J G d h p u l bound x y t n v vs peers rows
    i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\
    lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z)))
       (lh_row_body (lh_formals n) vs peers z) /\
    lh_site e m r cap p g x y t n v vs peers rows i z j us ps ls js a view c
       subst levels qs xs a' carrier ra ca b out /\
    a = a' /\ ~N (E a) /\
    G (lh_global (lh_cname c) (MAP (lh_leval r) levels)) =
      lh_curry_notes N (lh_slot_build (lh_cname c) (LENGTH qs)) []
        (\i. {}) (LENGTH (APPEND qs xs)) /\
    G (lh_global (EL i peers) (MAP (lh_leval r) us)) =
       lh_ordinary_entry k w N J G u n vs peers i (MAP (lh_leval r) us)
    ==> lh_action e m r cap p g vs view c (lh_row_shapes vs z) levels qs xs a a' carrier
           N E R (lh_peer_program k w r N J G d h (APPEND ps ls) subst n vs peers z) (R x)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d x = lh_eval k w r d y` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_IOTA_VALUE THEN MAP_EVERY EXISTS_TAC
     [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;`p:lh_goal->bool`;`t:lh_term`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[LH_SITE_CASES] THEN
    MAP_EVERY EXISTS_TAC [`n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;
      `rows:lh_term list`;`i:num`;`z:num`;`j:num`;`us:lh_level list`;`ps:lh_term list`;
      `ls:lh_term list`;`js:lh_term list`;`a:lh_term`;`view:lh_view`;`c:lh_ctor`;
      `subst:num->lh_level`;`levels:lh_level list`;`qs:lh_term list`;`xs:lh_term list`;
      `a':lh_term`;`carrier:lh_term`;`ra:lh_term list`;`ca:lh_term list`;
      `b:lh_term`;`out:lh_term`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_SITE]) THEN
  REWRITE_TAC[LH_PEER_AT; LH_RECUR_ARGS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_notes (k:num->A->bool) w r N J G d h a =
      lh_build_notes (lh_cname c) (MAP (lh_eval k w r d) xs)
        (lh_vector_notes (lh_notes k w r N J G d h) xs)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
       `r:num->num`;`cap:num`;`g:lh_entry list`;`N:A->bool`;`J:num->num`;
       `G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;`p:lh_goal->bool`;
       `lh_cname c`;`levels:lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`b:lh_term`]
       (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_PREFIX_BUILD)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      GEN_REWRITE_TAC (LAND_CONV) [GSYM (ASSUME `ca = APPEND (qs:lh_term list) xs`)] THEN
      FIRST_ASSUM ACCEPT_TAC;
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
        [GSYM (ASSUME `ca = APPEND (qs:lh_term list) xs`)] THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
        [GSYM (ASSUME `a' = lh_call (lh_cname c) levels ca`)] THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM (ASSUME `a:lh_term = a'`)] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LH_MASK] THEN
      REWRITE_TAC[ASSUME `~N (lh_eval (k:num->A->bool) w r d a)`]];
    ALL_TAC] THEN
  REWRITE_TAC[LH_ACTION] THEN DISJ1_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [ASSUME
   `lh_notes (k:num->A->bool) w r N J G d h a =
      lh_build_notes (lh_cname c) (MAP (lh_eval k w r d) xs)
        (lh_vector_notes (lh_notes k w r N J G d h) xs)`] THEN
  SIMP_TAC[LH_READ_BUILD; prove(
    `!k:num->A->bool w r N J G d h args s n vs peers z ys.
       lh_flow (lh_peer_program k w r N J G d h args s n vs peers z ys)`,
    REWRITE_TAC[LH_PEER_PROGRAM; LH_ROW_FLOW])] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`N:A->bool`;`J:num->num`;
    `G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;
    `p:lh_goal->bool`;`u:num->A`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `bound:num`;`n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;
    `rows:lh_term list`;`i:num`;`z:num`;`j:num`;`us:lh_level list`;
    `APPEND (ps:lh_term list) ls`;`js:lh_term list`;`a:lh_term`;
    `MAP (lh_eval (k:num->A->bool) w r d) xs`;
    `lh_vector_notes (lh_notes (k:num->A->bool) w r N J G d h) xs`;`out:lh_term`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_ORDINARY_PEER_RESULT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[LENGTH_APPEND];
      ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_MAP];
      REWRITE_TAC[GSYM APPEND_ASSOC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM (ASSUME `ra = APPEND ps (APPEND ls (APPEND js [a:lh_term]))`)] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM (ASSUME `c = lh_row_ctor vs z`)] THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[GSYM APPEND_ASSOC] THEN
    REWRITE_TAC[GSYM (ASSUME `ra = APPEND ps (APPEND ls (APPEND js [a:lh_term]))`);
      GSYM (ASSUME `x = lh_call (EL i peers) us ra`);
      GSYM (ASSUME `subst = lh_actuals us`)] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
      `N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;
      `ps:lh_term list`;`ls:lh_term list`;`subst:num->lh_level`;`n:num`;`vs:lh_view list`;
      `peers:num list`;`z:num`;`rows:lh_term list`;`xs:lh_term list`] LH_PEER_PROGRAM_EQ) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM (ASSUME `y = lh_open_many (APPEND ps (APPEND ls xs)) (lh_inst subst (EL z rows))`);
      ASSUME `lh_eval (k:num->A->bool) w r d x = lh_eval k w r d y`] THEN
    MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (SPEC_ALL LH_MASK_LAWS))) THEN
    MATCH_MP_TAC LH_NOTES_ADMISSIBLE THEN FIRST_ASSUM ACCEPT_TAC]);;
