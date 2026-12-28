(* The decorated copy retains the witnesses for universal tests.
   The numerical column can be evaluated at any assignment. *)
let LH_VERIFY_GOAL = new_definition
 `lh_verify_goal e m r cap pair proof <=>
    SND pair = lh_num_goal r (FST pair) /\
    lh_proof_list e m r cap proof /\ MEM (FST pair) (MAP FST proof)`;;

let LH_GOAL_EXACT = prove
 (`!e m r cap z y. (?l. lh_verify_goal e m r cap (z,y) l) <=>
      lh_derives e m r cap z /\ y = lh_num_goal r z`,
  REWRITE_TAC[LH_VERIFY_GOAL; FST; SND; LH_PROOF_COMPLETE] THEN MESON_TAC[]);;

let LH_NUM_LOCAL = prove
 (`!g r i u. lh_local (lh_tground r g) i u <=>
    ?a. lh_local g i a /\ u = lh_emap (lh_ground r) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_LOCAL; LH_TGROUND; LH_TMAP; LH_GROUND;
    MAP_REVERSE; LENGTH_MAP] THEN
  ASM_CASES_TAC `i < LENGTH (g:lh_entry list)` THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_REVERSE] THEN
  SUBGOAL_THEN `!a. lh_emap (lh_weaken (SUC i)) (lh_emap (lh_ground r) a) =
                    lh_emap (lh_ground r) (lh_emap (lh_weaken (SUC i)) a)` MP_TAC THENL
   [MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_EMAP; LH_GROUND; LH_WEAKEN; LH_RENAME_MAP];
    REWRITE_TAC[LH_GROUND] THEN MESON_TAC[]]);;

let LH_NUM_FITS = prove
 (`!k:num->A->bool w r s g d.
    lh_fits k w s (lh_tground r g) d <=> lh_fits k w r g d`,
  SUBGOAL_THEN `!a k:num->A->bool w r s d x.
    lh_entry_sat k w s d x (lh_emap (lh_ground r) a) <=> lh_entry_sat k w r d x a`
  MP_TAC THENL
   [MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_EMAP; LH_ENTRY_SAT; LH_EVAL_GROUND];
    REWRITE_TAC[LH_FITS; LH_NUM_LOCAL] THEN MESON_TAC[]]);;

let LH_NUM_HOLDS = prove
 (`!k:num->A->bool w r s g x y a.
    lh_holds k w s (lh_tground r g) (lh_ground r x) (lh_ground r y) (lh_ground r a)
    <=> lh_holds k w r g x y a`,
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_NUM_FITS; LH_EVAL_GROUND]);;

let LH_FORMAL_KEY = prove
 (`!n r. MAP (lh_leval r) (lh_formals n) = list_of_seq r n`,
  REWRITE_TAC[LH_FORMALS; MAP_LIST_OF_SEQ; o_DEF; LH_LEVAL; ETA_AX]);;

let LH_KEY_TERM = prove
 (`!n r t. lh_uscope n t
     ==> lh_ground (lh_from_list (list_of_seq r n)) t = lh_ground r t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_GROUND_AGREE THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_USCOPE]) THEN
  ASM_SIMP_TAC[LH_FROM_LIST; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let LH_KEY_EVAL = prove
 (`!k:num->A->bool w r d n t. lh_uscope n t
   ==> lh_eval k w (lh_from_list (list_of_seq r n)) d t = lh_eval k w r d t`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP (SPECL [`n:num`;`r:num->num`] LH_KEY_TERM)) THEN
  DISCH_THEN(MP_TAC o AP_TERM `lh_eval (k:num->A->bool) w r d`) THEN REWRITE_TAC[LH_EVAL_GROUND]);;

let LH_GROUND_REQUEST = prove
 (`!e m r cap c us a. lh_decl e m r cap c us a /\ ~MEM lh_templates e
   ==> MEM (lh_checked c (MAP (lh_leval r) us)) e /\
       MEM (lh_sig c (LENGTH us) (lh_ground r a)) (lh_resolve e c (MAP (lh_leval r) us))`,
  REWRITE_TAC[LH_DECL; LH_INSTANCE_OK; LH_ARGUMENTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_RESOLVE; MEM_MAP; MEM_FILTER] THEN EXISTS_TAC `lh_sig c n b` THEN
  ASM_REWRITE_TAC[LH_RESOLVE_INSTANCE; LH_ASSOCIATED] THEN MESON_TAC[]);;
