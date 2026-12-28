(* Read the direct fixed point in the direction needed to retain
   the cases law for later declarations. *)
let LH_DECODED_STEP = prove
 (`!k:num->A->bool s:(I,A,A,W)lh_system c.
    (!q. lh_el k (c q) = lh_fiber s q)
    ==> !q z. z IN lh_el k (c q) <=> lh_gen_step s (lh_decoded k c) (q,z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_decoded (k:num->A->bool) (c:I->A) =
                lh_generated (s:(I,A,A,W)lh_system)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; LH_DECODED; IN_ELIM_THM; LH_FIBER];
    ASM_REWRITE_TAC[LH_FIBER; IN_ELIM_THM; LH_GEN_STEP] THEN
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_GENERATED_CASES] THEN
    REWRITE_TAC[LH_APPLICABLE; CONJ_ASSOC]]);;

let LH_DIRECT_DECODED_CASES = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag D c.
    let sys = lh_direct_rules k h v d b tab cs rows owner result tag in
    lh_direct_ready k h v d b tab cs rows /\
    lh_targets k v d cs rows owner result D /\
    (!q. c q IN lh_class k h /\ lh_el k (c q) = lh_fiber sys q)
    ==> !q z. D q ==> (z IN lh_el k (c q) <=>
         lh_from_rows k v d b cs rows owner result tag (lh_sequence k h v d b tab)
                      (lh_row_fields k v d rows c) q z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_direct_rules (k:num->A->bool) h v d b tab cs rows owner result tag`;
    `c:num#A list->A`] LH_DECODED_STEP) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_PUBLIC_STEP THEN
  EXISTS_TAC `D:num#A list->bool` THEN ASM_MESON_TAC[]);;
