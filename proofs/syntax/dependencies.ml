(* Collect the pieces of a finite claim. The list of levels also covers
   intermediate classifiers and side tests outside the displayed terms. *)
let LH_DEPENDENCIES = new_definition
 `lh_dependencies us es ts =
    lh_collect lh_lvars us UNION lh_collect lh_entry_params es UNION
    lh_collect lh_params ts`;;

let LH_DEPENDENCIES_FINITE = prove
 (`!us es ts. FINITE (lh_dependencies us es ts)`,
  SIMP_TAC[LH_DEPENDENCIES; FINITE_UNION; LH_COLLECT_FINITE;
           LH_LVARS_FINITE; LH_ENTRY_PARAMS_FINITE; LH_PARAMS_FINITE]);;

let LH_DEPENDENCIES_AGREE = prove
 (`!us es ts r q. (!i. i IN lh_dependencies us es ts ==> q i = r i)
     ==> MAP (lh_leval q) us = MAP (lh_leval r) us /\
         lh_tground q es = lh_tground r es /\
         MAP (lh_ground q) ts = MAP (lh_ground r) ts`,
  REWRITE_TAC[LH_DEPENDENCIES; IN_UNION] THEN
  MESON_TAC[LH_LEVELS_AGREE; LH_TGROUND_AGREE; LH_GROUND_LIST_AGREE]);;

let LH_CLAIM_AGREEMENT = prove
 (`!us es ts r. ?q. lh_fs q /\
       (!i. i IN lh_dependencies us es ts ==> q i = r i) /\
       MAP (lh_leval q) us = MAP (lh_leval r) us /\
       lh_tground q es = lh_tground r es /\
       MAP (lh_ground q) ts = MAP (lh_ground r) ts`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`lh_dependencies us es ts`; `r:num->num`] LH_FINITE_AGREEMENT) THEN
  REWRITE_TAC[LH_DEPENDENCIES_FINITE] THEN MESON_TAC[LH_DEPENDENCIES_AGREE]);;

(* The judgement predicate can close over the written syntax. Its
   dependence on the assignment here is through the three evaluated lists. *)
let LH_CLAIM_CEILING = prove
 (`!us es ts j:num list->lh_entry list->lh_term list->num->bool.
     (!r. lh_fs r ==> ?b. !n. b <= n ==>
       j (MAP (lh_leval r) us) (lh_tground r es) (MAP (lh_ground r) ts) n) <=>
     (!r. ?b. !n. b <= n ==>
       j (MAP (lh_leval r) us) (lh_tground r es) (MAP (lh_ground r) ts) n)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`lh_dependencies us es ts`;
    `\r. (j:num list->lh_entry list->lh_term list->num->bool)
          (MAP (lh_leval r) us) (lh_tground r es) (MAP (lh_ground r) ts)`]
    LH_FINITE_CLAIM) THEN
  BETA_TAC THEN REWRITE_TAC[LH_DEPENDENCIES_FINITE] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_DEPENDENCIES_AGREE) THEN
  ASM_REWRITE_TAC[]);;

(* All levels in a finite written list have a common numerical bound at
   this assignment. There is no uniform bound on parameter values. *)
let LH_LEVEL_BOUND = prove
 (`!us r. ?cap. !u. MEM u us ==> lh_leval r u <= cap`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `set_of_list (MAP (lh_leval r) us)` FINITE_SUBSET_NUMSEG) THEN
  REWRITE_TAC[FINITE_SET_OF_LIST; SUBSET; IN_SET_OF_LIST; MEM_MAP; IN_NUMSEG; LE_0] THEN
  MESON_TAC[]);;

let LH_UNBOUNDED_PARAM = prove
 (`!i b. ?r. lh_fs r /\ b < lh_leval r (lh_param i)`,
  REPEAT GEN_TAC THEN EXISTS_TAC `\j:num. if j = i then SUC b else 0` THEN
  REWRITE_TAC[LH_LEVAL; LH_FS; LT] THEN
  EXISTS_TAC `SUC i` THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
