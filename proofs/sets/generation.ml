(* A supported predicate s generates c s from the elements of s. *)

let LH_STEP = new_definition
 `lh_step (b:(A->bool)->bool) (c:(A->bool)->A) p =
    {y | ?s. s IN b /\ s SUBSET p /\ y = c s}`;;

let LH_STEP_MONO = prove
 (`!b:(A->bool)->bool c:(A->bool)->A p q.
     p SUBSET q ==> lh_step b c p SUBSET lh_step b c q`,
  REWRITE_TAC[LH_STEP; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let LH_STAGE_LEAST = prove
 (`!b:(A->bool)->bool c:(A->bool)->A p.
     (!s. s IN b /\ s SUBSET p ==> c s IN p) ==> oc_stage b c SUBSET p`,
  REWRITE_TAC[SUBSET; IN; OC_STAGE] THEN MESON_TAC[]);;

let LH_STEP_CLOSED = prove
 (`!b:(A->bool)->bool c:(A->bool)->A p.
     lh_step b c p SUBSET p <=>
     !s. s IN b /\ s SUBSET p ==> c s IN p`,
  REWRITE_TAC[LH_STEP; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let LH_STAGE_LFP = prove
 (`!b:(A->bool)->bool c:(A->bool)->A.
     oc_stage b c = lh_lfp (lh_step b c)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_STAGE_LEAST THEN REWRITE_TAC[GSYM LH_STEP_CLOSED] THEN
    MATCH_MP_TAC LH_LFP_CLOSED THEN REWRITE_TAC[LH_STEP_MONO];
    MATCH_MP_TAC LH_LFP_LEAST THEN REWRITE_TAC[LH_STEP_CLOSED] THEN
    REWRITE_TAC[SUBSET; IN] THEN MESON_TAC[REWRITE_RULE[IN] OC_INTRO]]);;

let LH_STAGE_CASES = prove
 (`!b:(A->bool)->bool c:(A->bool)->A y.
     y IN oc_stage b c <=>
     ?s. s IN b /\ s SUBSET oc_stage b c /\ y = c s`,
  REPEAT GEN_TAC THEN
  MP_TAC (SPEC `lh_step (b:(A->bool)->bool) (c:(A->bool)->A)` LH_LFP_FIXED) THEN
  REWRITE_TAC[LH_STEP_MONO; GSYM LH_STAGE_LFP] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  REWRITE_TAC[LH_STEP; IN_ELIM_THM]);;

let LH_STAGE_MONO = prove
 (`!b d:(A->bool)->bool c:(A->bool)->A.
     b SUBSET d ==> oc_stage b c SUBSET oc_stage d c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_STAGE_LEAST THEN
  UNDISCH_TAC `(b:(A->bool)->bool) SUBSET d` THEN
  REWRITE_TAC[SUBSET; IN] THEN MESON_TAC[REWRITE_RULE[IN] OC_INTRO]);;
