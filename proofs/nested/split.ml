(* Split conclusions, never rules' premises. Cross references in either
   direction are allowed, including cycles in the discovery graph. *)
let LH_ORIGINAL_STEP = new_definition
 `lh_original_step (s:(I,P,V,W)lh_system) c x y =
    lh_gen_step s (x UNION y) DIFF c`;;

let LH_COPY_STEP = new_definition
 `lh_copy_step (s:(I,P,V,W)lh_system) c x y =
    lh_gen_step s (x UNION y) INTER c`;;

let LH_SPLIT_JOINT = prove
 (`!s:(I,P,V,W)lh_system c.
    lh_joint (lh_original_step s c) (lh_copy_step s c)`,
  REWRITE_TAC[LH_JOINT; LH_ORIGINAL_STEP; LH_COPY_STEP] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(I,P,V,W)lh_system`;`x UNION y:I#V->bool`;
    `u UNION v:I#V->bool`] LH_GEN_MONO) THEN ASM SET_TAC[]);;

let LH_SPLIT_GENERATED = prove
 (`!s:(I,P,V,W)lh_system c.
    lh_least_pair (lh_original_step s c) (lh_copy_step s c)
      (lh_generated s DIFF c) (lh_generated s INTER c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_LEAST_PAIR; LH_ORIGINAL_STEP; LH_COPY_STEP;
    SET_RULE `(x DIFF c) UNION (x INTER c) = (x:A->bool)`; LH_GENERATED] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[ETA_AX] (MATCH_MP LH_LFP_FIXED (ISPEC `s:(I,P,V,W)lh_system` LH_GEN_MONO)))] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_generated (s:(I,P,V,W)lh_system) SUBSET u UNION v` ASSUME_TAC THENL
   [REWRITE_TAC[LH_GENERATED] THEN MATCH_MP_TAC LH_LFP_LEAST THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(I,P,V,W)lh_system`;`lh_generated (s:(I,P,V,W)lh_system)`;
    `u UNION v:I#V->bool`] LH_GEN_MONO) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_GENERATED]) THEN REWRITE_TAC[LH_GENERATED] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[ETA_AX] (MATCH_MP LH_LFP_FIXED (ISPEC `s:(I,P,V,W)lh_system` LH_GEN_MONO)))] THEN
  ASM SET_TAC[]);;

let LH_FROZEN_COPIES = prove
 (`!s:(I,P,V,W)lh_system c. lh_generated s INTER c =
     lh_lfp (lh_copy_step s c (lh_generated s DIFF c))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LH_FREEZE_RIGHT THEN
  EXISTS_TAC `lh_original_step (s:(I,P,V,W)lh_system) c` THEN
  REWRITE_TAC[LH_SPLIT_JOINT; LH_SPLIT_GENERATED]);;

(* Only active inputs of a successful rule have to be smaller. *)
let LH_FALLS = new_definition
 `lh_falls k (s:(I,P,A,W)lh_system) D X <=>
    !w. lh_enabled s w /\ D (FST (lh_out s w)) /\
        (!p. p IN lh_positions s w ==> lh_input_at s w p IN X)
        ==> !p. p IN lh_positions s w ==>
          D (FST (lh_input_at s w p)) /\
          TC (lh_mem k) (SND (lh_input_at s w p)) (SND (lh_out s w))`;;

let LH_SMALLER_STEP = prove
 (`!k s:(I,P,A,W)lh_system D X Y q.
    lh_falls k s D X /\ D (FST q) /\
    (!p. D (FST p) /\ TC (lh_mem k) (SND p) (SND q) /\ p IN X ==> p IN Y) /\
    lh_gen_step s X q ==> lh_gen_step s Y q`,
  REWRITE_TAC[LH_FALLS; LH_GEN_STEP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `w:W` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_UNIQUE_DATA = prove
 (`!k s:(I,P,A,W)lh_system D C X.
    oc_sizes k /\ lh_falls k s D X /\ lh_falls k s D (lh_generated s) /\
    (!q. D (FST q) ==>
         (q IN X <=> if C (FST q) then lh_gen_step s X q else q IN lh_generated s))
    ==> !z q. SND q = z /\ D (FST q) ==> (q IN X <=> q IN lh_generated s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[WF_IND] (MATCH_MP LH_TC_WF (ASSUME `oc_sizes (k:num->A->bool)`))) THEN
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:I#A`) THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [IN] THEN
  GEN_REWRITE_TAC RAND_CONV [REWRITE_RULE[ETA_AX; GSYM LH_GENERATED]
    (AP_THM (MATCH_MP LH_LFP_FIXED (ISPEC `s:(I,P,A,W)lh_system` LH_GEN_MONO)) `q:I#A`)] THEN
  EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_SMALLER_STEP THEN
  MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`D:I->bool`] THENL
   [EXISTS_TAC `X:I#A->bool`; EXISTS_TAC `lh_generated (s:(I,P,A,W)lh_system)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
