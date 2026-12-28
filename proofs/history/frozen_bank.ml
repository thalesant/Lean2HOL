(* One numerical mask, projection map, quotient tag and row policy for
   every use of a completed prefix. Only temporary heads change. *)
let LH_PUBLIC_INSTRUCTIONS = new_definition
 `lh_public_instructions (k:num->A->bool) v e =
    let N = lh_role_mask k v e and J = lh_projection_tag e in
    lh_group_instruction k v N J (\i. lh_star k) (lh_public_policy k v e J)`;;

let LH_FROZEN_BANK = new_definition
 `lh_frozen_bank (k:num->A->bool) v e P <=>
    let N = lh_role_mask k v e and J = lh_projection_tag e in
    let D = lh_public_instructions k v e in
    lh_issued_notes k v e N J (\i. lh_star k) (lh_spare e) D P /\
    lh_public_notes e P /\ lh_builder_notes e N P /\
    (!r d h. lh_present e lh_text_roles ==> lh_string_notes k v e r N J P d h) /\
    (!n l vs peers rows i ns. MEM (lh_group n l vs peers rows) e /\ i < LENGTH peers ==>
        P (lh_global (EL i peers) ns) = D n l vs peers i ns P)`;;

let LH_FREEZE_BANK = prove
 (`!k:num->A->bool v l limit. lh_program lh_catalog limit [] l
    ==> ?P. lh_frozen_bank k v (lh_record_run [] l) P`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `e = lh_record_run [] l` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`lh_role_mask (k:num->A->bool) v e`;
    `lh_projection_tag e`;`\i:num. lh_star (k:num->A->bool)`;`lh_spare e`;
    `lh_public_policy (k:num->A->bool) v e (lh_projection_tag e)`] LH_HISTORY_NOTE_BANK) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_FROZEN_BANK; LH_PUBLIC_INSTRUCTIONS] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[LH_PUBLIC_NOTES; LH_OLDER; MEM_MAP] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_ISSUED_NOTES]) THEN ASM_MESON_TAC[];
    REWRITE_TAC[LH_BUILDER_NOTES; LH_LISTED] THEN ASM_MESON_TAC[]]);;

let LH_FROZEN_GROUP = prove
 (`!k:num->A->bool v public P old e wide c ns note.
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_frozen_bank k v public P /\ lh_prepared old /\ lh_indexed old /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\ lh_static old e /\ lh_includes old public
    ==> !n l vs peers rows i ls. MEM (lh_group n l vs peers rows) e /\ i < LENGTH peers
        ==> G (lh_global (EL i peers) ls) = lh_public_instructions k v public n l vs peers i ls P`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_FROZEN_BANK] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`old:lh_item list`,`e:lh_item list`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OVERLAY_PUBLIC))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_group n l vs peers rows) old` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_STATIC]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_named old (EL i peers)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INDEXED; MEM_EL]; ASM_SIMP_TAC[] THEN ASM_MESON_TAC[LH_INCLUDES]]);;

let LH_PREFIX_INCLUDES = prove
 (`!xs ys. lh_includes (lh_record_run [] xs) (lh_record_run [] (APPEND xs ys))`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND_NIL; LH_INCLUDES];
    MP_TAC(ISPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`h:lh_tx#lh_item list#(lh_item list)list`;
       `t:(lh_tx#lh_item list#(lh_item list)list)list`] LH_WRITTEN_PREFIX) THEN
    REWRITE_TAC[LH_INCLUDES; MEM_APPEND] THEN MESON_TAC[]]);;
