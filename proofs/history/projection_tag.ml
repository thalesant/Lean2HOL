let LH_PROJECTION_TAG = new_definition
 `lh_projection_tag e f = @j. ?a c. lh_listed e a /\ lh_name a = f /\
       lh_ctors a = [c] /\ j = lh_cname c`;;

let LH_PROJECTION_TAG_AT = prove
 (`!e a c. lh_register e /\ lh_listed e a /\ lh_ctors a = [c]
    ==> lh_projection_tag e (lh_name a) = lh_cname c`,
  REWRITE_TAC[LH_REGISTER; LH_PROJECTION_TAG] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN SUBGOAL_THEN `a':lh_family = a` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[CONS_11]];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`a:lh_family`;`c:lh_ctor`] THEN ASM_REWRITE_TAC[]]);;

let LH_BUILDER_NOTES = new_definition
 `lh_builder_notes e (N:A->bool) G <=>
    !a c ns. lh_listed e a /\ MEM c (lh_ctors a)
      ==> G (lh_global (lh_cname c) ns) = lh_ctor_instruction N (lh_cname c) a c G`;;

let LH_BUILDER_OVERLAY = prove
 (`!e old wide P:lh_symbol->A lh_note->bool N c ns note.
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_includes old e /\ lh_prepared old /\ lh_indexed old /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\ lh_builder_notes e N P
    ==> lh_builder_notes old N G`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`old:lh_item list`,`e:lh_item list`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OVERLAY_PUBLIC))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[LH_BUILDER_NOTES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_named old (lh_cname c')` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_LISTED]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_INDEXED]) THEN
    MAP_EVERY EXISTS_TAC [`m:num`;`fs:lh_family list`;`nr:num list`] THEN
    ASM_REWRITE_TAC[LH_NAMES; MEM_APPEND] THEN DISJ2_TAC THEN
    REWRITE_TAC[LH_MEM_FLAT; MEM_MAP] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[LH_CTOR_INSTRUCTION] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_BUILDER_NOTES; LH_CTOR_INSTRUCTION]) THEN
    ASM_MESON_TAC[LH_INCLUDES; LH_LISTED]]);;
