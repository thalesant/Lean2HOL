(* The body stored at a numerical tuple is the caller's instance,
   even if the caller uses a different local stack or formal parameters. *)
let LH_ISSUED_DELTA = prove
 (`!k:num->A->bool w l bound N J u tag D G m r cap d h c us a j b.
    let e = lh_record_run [] l in
    lh_program lh_catalog bound [] l /\ lh_issued_notes k w e N J u tag D G /\
    lh_decl e m r cap c us a /\ MEM (lh_delta c j b) e ==>
    G (lh_global c (MAP (lh_leval r) us)) =
       lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_scope 0 b` ASSUME_TAC THENL
   [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DELTA_SUPPORT]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`lh_delta c j b`; `c:num`; `MAP (lh_leval r) us`] o
      CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_ISSUED_NOTES]) THEN
  ASM_REWRITE_TAC[LH_ENTRY_NAMES; MEM; LH_ITEM_INSTRUCTION; LH_NOTES_INST; LH_RESOLVE_LEVELS] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC LH_NOTES_LOCAL THEN
  EXISTS_TAC `0` THEN ASM_REWRITE_TAC[LT]);;

let LH_ISSUED_BYTES = prove
 (`!k:num->A->bool w l bound N J u tag D G r d h.
    let e = lh_record_run [] l in
    lh_program lh_catalog bound [] l /\ lh_issued_notes k w e N J u tag D G /\
    lh_present e lh_text_roles ==> lh_string_notes k w e r N J G d h`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ISSUED_NOTES; LH_STRING_NOTES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`; `bound:num`;
    `r:num->num`; `bs:num list`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BYTE_SUPPORT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `bs:num list` o C MATCH_MP
    (ASSUME `lh_present (lh_record_run [] l) lh_text_roles`)) THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC LH_SCOPE_NOTES_AT THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN ASM_REWRITE_TAC[LT; list_of_seq]);;

(* The per-key choice is made outside the fixed point. The policy
   returns direct?, project?, tag, a field decoder and a row selector.
   The ordinary alternative has no decoder. *)
let LH_GROUP_INSTRUCTION = new_definition
 `lh_group_instruction (k:num->A->bool) w N J d policy n v vs peers i ns =
    let mode = policy n (v:lh_level) vs peers i ns in
    let h = LENGTH (lh_indices (lh_spec (EL i vs))) in
    if FST mode then
      (\G. lh_direct_entry k w N J G d ns (lh_pcount vs + lh_width vs + (h + 1)) h
         (FST (SND mode)) (FST (SND (SND mode))) (FST (SND (SND (SND mode))))
         (SND (SND (SND (SND mode)))))
    else (\G. lh_ordinary_entry k w N J G d n vs peers i ns)`;;

let LH_GROUP_RULES = prove
 (`!k:num->A->bool w N J d policy n v vs peers i ns.
    lh_instruction (lh_group_instruction k w N J d policy n v vs peers i ns)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_GROUP_INSTRUCTION; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LH_DIRECT_INSTRUCTION; LH_ORDINARY_INSTRUCTION]);;

let LH_HISTORY_NOTE_BANK = prove
 (`!k:num->A->bool w l bound N J u tag policy.
    let e = lh_record_run [] l and D = lh_group_instruction k w N J u policy in
    lh_program lh_catalog bound [] l ==>
    ?G. lh_issued_notes k w e N J u tag D G /\ lh_q_entries e N G tag /\
        (!m r cap d h c us a j b. lh_decl e m r cap c us a /\ MEM (lh_delta c j b) e ==>
          G (lh_global c (MAP (lh_leval r) us)) =
            lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)) /\
        (!r d h. lh_present e lh_text_roles ==> lh_string_notes k w e r N J G d h) /\
        (!n fs nr f ns. MEM (lh_block n fs nr) e /\ MEM f fs ==>
           G (lh_global (lh_name f) ns) = {} /\
           (!t. MEM t (lh_ctors f) ==>
             G (lh_global (lh_cname t) ns) = lh_ctor_instruction N (lh_cname t) f t G)) /\
        (!n v vs peers rows i ns. MEM (lh_group n v vs peers rows) e /\ i < LENGTH peers ==>
           G (lh_global (EL i peers) ns) = D n v vs peers i ns G)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_HISTORY_ENTRY_NAMES) THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `w:lh_symbol->A list->A`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`; `bound:num`;
    `N:A->bool`; `J:num->num`; `u:num->A`; `tag:num`;
    `lh_group_instruction (k:num->A->bool) w N J u policy`] LH_ISSUED_NOTES_EXISTS) THEN
  ASM_REWRITE_TAC[LH_GROUP_RULES] THEN
  DISCH_THEN(X_CHOOSE_TAC `G:lh_symbol->A lh_note->bool`) THEN
  EXISTS_TAC `G:lh_symbol->A lh_note->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_ISSUED_Q];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ISSUED_DELTA) THEN
    MAP_EVERY EXISTS_TAC [`l:(lh_tx#lh_item list#(lh_item list)list)list`; `bound:num`;
      `u:num->A`; `tag:num`; `lh_group_instruction (k:num->A->bool) w N J u policy`;
      `m:num`; `cap:num`; `a:lh_term`; `j:num`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ISSUED_BYTES];
    ASM_MESON_TAC[LH_ISSUED_BLOCK]; ASM_MESON_TAC[LH_ISSUED_GROUP]]);;
