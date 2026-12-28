(* A proof is a list in reverse dependency order. Each entry carries
   the actual finite premise list used by lh_infer, including duplicates.
   The same verifier works over temporary environments. *)
let LH_PROOF_LIST = new_recursive_definition list_RECURSION
 `(!e m r cap. lh_proof_list e m r cap [] <=> T) /\
  (!e m r cap a l. lh_proof_list e m r cap (CONS a l) <=>
     lh_proof_list e m r cap l /\
     ALL (\z. MEM z (MAP FST l)) (SND a) /\
     lh_rule e m r cap (\z. MEM z (SND a)) (FST a))`;;

let LH_PROOF_APPEND = prove
 (`!l j e m r cap. lh_proof_list e m r cap l /\ lh_proof_list e m r cap j
      ==> lh_proof_list e m r cap (APPEND l j)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; LH_PROOF_LIST; MAP_APPEND; GSYM ALL_MEM;
    MEM_APPEND] THEN ASM_MESON_TAC[]);;

let LH_PROOF_JOIN = prove
 (`!ps e m r cap.
   ALL (\z. ?l. lh_proof_list e m r cap l /\ MEM z (MAP FST l)) ps
   ==> ?l. lh_proof_list e m r cap l /\ ALL (\z. MEM z (MAP FST l)) ps`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `[]:(lh_goal#lh_goal list)list` THEN REWRITE_TAC[LH_PROOF_LIST];
    FIRST_X_ASSUM(MP_TAC o SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:(lh_goal#lh_goal list)list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `APPEND l j:(lh_goal#lh_goal list)list` THEN
    ASM_SIMP_TAC[LH_PROOF_APPEND; MAP_APPEND; MEM_APPEND] THEN
    ASM_MESON_TAC[ALL_MEM; MEM_APPEND]]);;

let LH_PROOF_SOUND = prove
 (`!l e m r cap. lh_proof_list e m r cap l ==> ALL (lh_derives e m r cap) (MAP FST l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROOF_LIST; MAP; ALL] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC `SND (h:lh_goal#lh_goal list)` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
    ASM_MESON_TAC[]]);;

let LH_PROOF_COMPLETE = prove
 (`!e m r cap z. lh_derives e m r cap z <=>
     ?l. lh_proof_list e m r cap l /\ MEM z (MAP FST l)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [SPEC_TAC(`z:lh_goal`,`z:lh_goal`) THEN
    MATCH_MP_TAC (REWRITE_RULE[SUBSET; IN] (ISPECL
       [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
        `\z. ?l. lh_proof_list e m r cap l /\ MEM z (MAP FST l)`] LH_DERIVES_LEAST)) THEN
    REWRITE_TAC[LH_INFER] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP LH_PROOF_JOIN) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:(lh_goal#lh_goal list)list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `CONS (z:lh_goal,ps:lh_goal list) l` THEN
    ASM_REWRITE_TAC[LH_PROOF_LIST; FST; SND; MEM; MAP];
    MESON_TAC[LH_PROOF_SOUND; ALL_MEM]]);;
