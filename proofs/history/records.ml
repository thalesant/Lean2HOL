(* Recover independent declaration checks from their finite grant rows.
   This is a logical verifier. It requires no unbounded table as data. *)
let LH_PAYLOADS = prove
 (`!rows catalog cap e tx items.
   ALL (\gs. ?s. lh_payload catalog cap e tx items s gs) rows <=>
   ?ss. rows = MAP (\s. lh_grants s items) ss /\
        ALL (\s. lh_transaction catalog e s cap tx (APPEND e items)) ss`,
  REWRITE_TAC[LH_PAYLOAD] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  REPEAT GEN_TAC THENL
   [EXISTS_TAC `[]:(num->num)list` THEN REWRITE_TAC[MAP; ALL];
    ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THENL
     [EXISTS_TAC `CONS (s:num->num) ss` THEN ASM_REWRITE_TAC[ALL; MAP];
      UNDISCH_TAC `CONS (h:lh_item list) t = MAP (\s. lh_grants s items) ss` THEN
      UNDISCH_TAC `ALL (\s. lh_transaction catalog e s cap tx (APPEND e items)) ss` THEN
      SPEC_TAC(`ss:(num->num)list`,`ss:(num->num)list`) THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ALL; NOT_CONS_NIL; CONS_11] THEN MESON_TAC[]]]);;

let LH_RECORD_STEP = prove
 (`!a catalog cap e. lh_step_check catalog cap e a ==>
    ?r more. lh_extend catalog r cap e (FST a) more (lh_record_out e a)`,
  REWRITE_TAC[LH_STEP_CHECK; LH_PAYLOADS; LH_RECORD_OUT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?r more. ss = CONS (r:num->num) more` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[list_CASES; MAP];
    MAP_EVERY EXISTS_TAC [`r:num->num`;`more:(num->num)list`] THEN
    REWRITE_TAC[LH_EXTEND] THEN EXISTS_TAC `FST (SND (a:lh_tx#lh_item list#(lh_item list)list))` THEN
    ASM_REWRITE_TAC[LH_FLAT_MAP] THEN ASM_MESON_TAC[]]);;

let LH_PROGRAM_REGISTER = prove
 (`!l catalog cap e. lh_register e /\ lh_program catalog cap e l
      ==> lh_register (lh_record_run e l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THEN
  ASM_MESON_TAC[LH_RECORD_STEP; LH_REGISTER_EXTEND]);;

let LH_PROGRAM_NAMES = prove
 (`!l catalog cap m r b. lh_program catalog cap [] l ==>
     ~MEM lh_templates (lh_record_run [] l) /\
     lh_unique_single (lh_record_run [] l) m r b /\ lh_row_owner (lh_record_run [] l) m r b`,
  SUBGOAL_THEN `lh_register []` ASSUME_TAC THENL
   [REWRITE_TAC[LH_REGISTER; LH_LISTED; MEM];
    ASM_MESON_TAC[LH_PROGRAM_REGISTER; LH_REGISTER_LAWS; LH_REGISTER]]);;
