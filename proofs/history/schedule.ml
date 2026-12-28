(* One record per transaction. The first projection is the complete
   source transaction, including the written copy and peer data. Its
   other columns store the new items and one grant vector per check. *)
let LH_RECORD_OUT = new_definition
 `lh_record_out e (a:lh_tx#lh_item list#(lh_item list)list) =
    APPEND e (APPEND (FST (SND a)) (lh_concat_map I (SND (SND a))))`;;

let LH_RECORD_RUN = new_recursive_definition list_RECURSION
 `(!e. lh_record_run e [] = e) /\
  (!e a l. lh_record_run e (CONS a l) = lh_record_run (lh_record_out e a) l)`;;

let LH_PAYLOAD = new_definition
 `lh_payload catalog cap e tx items s gs <=>
    lh_transaction catalog e s cap tx (APPEND e items) /\ gs = lh_grants s items`;;

let LH_STEP_CHECK = new_definition
 `lh_step_check catalog cap e a <=>
    ~(SND (SND a) = []) /\
    ALL (\gs. ?s. lh_payload catalog cap e (FST a) (FST (SND a)) s gs) (SND (SND a))`;;

let LH_PROGRAM = new_recursive_definition list_RECURSION
 `(!catalog cap e. lh_program catalog cap e [] <=> T) /\
  (!catalog cap e a l. lh_program catalog cap e (CONS a l) <=>
    lh_step_check catalog cap e a /\ lh_program catalog cap (lh_record_out e a) l)`;;

(* The trace connects a specified legacy schedule to exactly the
   instances it validated. The verifier above has no function-valued
   input column and also allows independently chosen first instances. *)
let LH_ARCHIVE = new_recursive_definition list_RECURSION
 `(!catalog r cap e l. lh_archive catalog r cap e [] l <=> l = []) /\
  (!catalog r cap e d ds l. lh_archive catalog r cap e (CONS d ds) l <=>
    ?items j. let a = (FST d,items,MAP (\s. lh_grants s items) (CONS r (SND d))) in
      l = CONS a j /\
      ALL (\s. lh_transaction catalog e s cap (FST d) (APPEND e items)) (CONS r (SND d)) /\
      lh_archive catalog r cap (lh_record_out e a) ds j)`;;

let LH_FLAT_MAP = prove
 (`!xs f:A->B list. lh_concat_map I (MAP f xs) = lh_concat_map f xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_CONCAT_MAP; ITLIST; MAP; I_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CONCAT_MAP; I_THM]) THEN ASM_REWRITE_TAC[]);;

let LH_ARCHIVE_EXACT = prove
 (`!ds catalog r cap e out. lh_history catalog r cap e ds out <=>
    ?l. lh_archive catalog r cap e ds l /\ out = lh_record_run e l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_HISTORY; LH_ARCHIVE; LET_DEF; LET_END_DEF;
    LH_EXTEND] THENL
   [MESON_TAC[LH_RECORD_RUN];
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
     [EXISTS_TAC `CONS (FST (h:lh_tx#(num->num)list),items,
                     MAP (\s. lh_grants s items) (CONS r (SND h))) l` THEN
      CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`items:lh_item list`;`l:(lh_tx#lh_item list#(lh_item list)list)list`];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[LH_RECORD_RUN; LH_RECORD_OUT; FST; SND; LH_FLAT_MAP] THEN
      ASM_MESON_TAC[];
      EXISTS_TAC `lh_record_out e (FST (h:lh_tx#(num->num)list),items,
                      MAP (\s. lh_grants s items) (CONS r (SND h)))` THEN
      CONJ_TAC THENL
       [EXISTS_TAC `items:lh_item list` THEN ASM_REWRITE_TAC[LH_RECORD_OUT; FST; SND; LH_FLAT_MAP];
        EXISTS_TAC `j:(lh_tx#lh_item list#(lh_item list)list)list` THEN
        ASM_REWRITE_TAC[LH_RECORD_RUN]]]]);;

let LH_ARCHIVE_CHECK = prove
 (`!ds catalog r cap e l. lh_archive catalog r cap e ds l
    ==> lh_program catalog cap e l /\ MAP FST l = MAP FST ds`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ARCHIVE; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_PROGRAM; MAP; FST] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LH_STEP_CHECK; FST; SND; NOT_CONS_NIL; ALL; ALL_MAP; LH_PAYLOAD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ALL; GSYM ALL_MEM]) THEN
    REWRITE_TAC[GSYM ALL_MEM; o_THM] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[MAP];
    ASM_MESON_TAC[MAP]]);;

let LH_PROGRAM_APPEND = prove
 (`!xs ys catalog cap e.
   lh_record_run e (APPEND xs ys) = lh_record_run (lh_record_run e xs) ys /\
   (lh_program catalog cap e (APPEND xs ys) <=>
      lh_program catalog cap e xs /\ lh_program catalog cap (lh_record_run e xs) ys)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; LH_RECORD_RUN; LH_PROGRAM; CONJ_ASSOC]);;

let LH_FINITE_PRESENTATION = prove
 (`!catalog ds e m r cap z. lh_source catalog ds e m r cap z <=>
   ?l proof. lh_archive catalog r cap [] ds l /\ lh_program catalog cap [] l /\
     e = lh_record_run [] l /\ lh_verify_goal e m r cap (z,lh_num_goal r z) proof`,
  REWRITE_TAC[LH_SOURCE; LH_ADMITTED; LH_ARCHIVE_EXACT] THEN
  MESON_TAC[LH_GOAL_EXACT; LH_ARCHIVE_CHECK]);;
