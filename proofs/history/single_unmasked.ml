let LH_SINGLE_NOT_NUMERIC = prove
 (`!l cap f c.
     let e = lh_record_run [] l in
     lh_program lh_catalog cap [] l /\ lh_listed e f /\ lh_ctors f = [c]
     ==> ~lh_numeric_owner e (lh_name f)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`;
    `lh_component f [] [] f []`] LH_NUMERIC_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_NOMINAL; LH_OWNER; LH_SPEC; LENGTH] THEN ARITH_TAC);;

let LH_SINGLE_UNMASKED = prove
 (`!k:num->A->bool raw next limit l f c z xs.
    let e = lh_record_run [] l and w = lh_prefix_table k raw (lh_with_roots k next) l in
    lh_prefix_ready k raw (lh_with_roots k next) limit l /\
    lh_listed e f /\ lh_ctors f = [c] /\
    (z = lh_star k \/ lh_public_node k z (lh_name f) 0 xs)
    ==> ~lh_role_mask k w e z`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP
      (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_CLEARANCE)) THEN ASM_MESON_TAC[];
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
    MP_TAC(INST [`limit:num`,`cap:num`;`lh_name f`,`f:num`;`0`,`j:num`]
      (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_MASK_OWNER))) THEN
    ASM_MESON_TAC[LH_NUMERIC_OWNER; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SINGLE_NOT_NUMERIC]]);;
