(* Each node and each premise keeps its expression and its numerical
   image. Check the two columns locally, including the premise edges. *)
let LH_MARK_GOAL = new_definition
 `lh_mark_goal r z = (z,lh_num_goal r z)`;;

let LH_MARK_PROOF = new_definition
 `lh_mark_proof r proof = MAP (\a. lh_mark_goal r (FST a),MAP (lh_mark_goal r) (SND a)) proof`;;

let LH_VERIFY_NODES = new_recursive_definition list_RECURSION
 `(!e m r cap. lh_verify_nodes e m r cap [] <=> T) /\
  (!e m r cap a l. lh_verify_nodes e m r cap (CONS a l) <=>
     lh_verify_nodes e m r cap l /\
     SND (FST a) = lh_num_goal r (FST (FST a)) /\
     ALL (\z. MEM z (MAP FST l)) (SND a) /\
     lh_rule e m r cap (\z. MEM z (MAP FST (SND a))) (FST (FST a)))`;;

let LH_MARK_MAP = prove
 (`!r l. MAP FST (MAP (lh_mark_goal r) l) = l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; LH_MARK_GOAL; FST]);;

let LH_MARK_MEM = prove
 (`!l z r. MEM (lh_mark_goal r z) (MAP FST (lh_mark_proof r l)) <=> MEM z (MAP FST l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_MARK_PROOF; MAP; MEM; FST; LH_MARK_GOAL; PAIR_EQ] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_MARK_PROOF; LH_MARK_GOAL]) THEN ASM_MESON_TAC[]);;

let LH_MARK_VALID = prove
 (`!l e m r cap. lh_verify_nodes e m r cap (lh_mark_proof r l) <=> lh_proof_list e m r cap l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_MARK_PROOF; MAP; LH_VERIFY_NODES; LH_PROOF_LIST;
    FST; SND; LH_MARK_MAP; ALL_MAP; o_DEF] THEN
  REWRITE_TAC[GSYM LH_MARK_PROOF; LH_MARK_MEM] THEN
  ASM_REWRITE_TAC[LH_MARK_GOAL; FST; SND]);;

let LH_NODE_SOUND = prove
 (`!l e m r cap. lh_verify_nodes e m r cap l ==>
     !z. MEM z (MAP FST l) ==>
       lh_derives e m r cap (FST z) /\ SND z = lh_num_goal r (FST z)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MEM; LH_VERIFY_NODES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_INTRO THEN
    EXISTS_TAC `MAP FST (SND (h:(lh_goal#lh_goal)#(lh_goal#lh_goal)list))` THEN
    ASM_REWRITE_TAC[ALL_MAP; GSYM ALL_MEM; o_DEF] THEN ASM_MESON_TAC[ALL_MEM];
    ASM_MESON_TAC[]]);;

let LH_NODE_EXACT = prove
 (`!e m r cap z y. (?l. lh_verify_nodes e m r cap l /\ MEM (z,y) (MAP FST l)) <=>
    lh_derives e m r cap z /\ y = lh_num_goal r z`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [MESON_TAC[LH_NODE_SOUND; FST; SND]; ALL_TAC] THEN
  REWRITE_TAC[LH_PROOF_COMPLETE] THEN STRIP_TAC THEN
  EXISTS_TAC `lh_mark_proof r l` THEN ASM_REWRITE_TAC[LH_MARK_VALID] THEN
  ASM_MESON_TAC[LH_MARK_MEM; LH_MARK_GOAL]);;
