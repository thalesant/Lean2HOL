let LH_PAINTED_PROJECTIONS = prove
 (`!P g n a u f j. lh_painted P g n a u
    ==> ALL2 (lh_painted P g n) (list_of_seq (\i. lh_proj_tm f i a) j)
                                (list_of_seq (\i. lh_proj_tm f i u) j)`,
  REPLICATE_TAC 6 GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[list_of_seq; ALL2] THEN
  DISCH_TAC THEN MATCH_MP_TAC LH_PAINT_APPEND THEN ASM_SIMP_TAC[ALL2; LH_PAINTED] THEN
  ASM_MESON_TAC[]);;

let LH_REBUILT_SLOTS = prove
 (`!k:num->A->bool w r N J G d h base P g n a u f j.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let xs = list_of_seq (\i. lh_proj_tm f i a) j in
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_painted P g n a u
    ==> ?ys. ALL2 (lh_painted P g n) xs ys /\
             lh_direct_records N T (J f) (MAP E xs) (R u) = lh_slot_vector (MAP R ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `list_of_seq (\i. lh_proj_tm f i u) j` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_PAINTED_PROJECTIONS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;`J:num->num`;
    `G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;`f:num`;`j:num`;`u:lh_term`]
    LH_PROJECT_RECORDS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_SLOT_MAP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d u = lh_eval k w r d a` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PAINT_VALUE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PROJECT_REBUILT]);;

let LH_PAINT_MAJOR = prove
 (`!k:num->A->bool w old e m r cap ctx N J G d h base P g n p vs view c shapes levels qs xs a a' carrier b u.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_inert_cuts old P /\ lh_named old (lh_cname c) /\
    lh_prefix e m r cap p ctx (lh_cname c) levels (APPEND qs xs) b /\
    LENGTH qs = LENGTH (lh_pars (lh_owner view)) /\ LENGTH xs = LENGTH (lh_fields c) /\
    G (lh_global (lh_cname c) (MAP (lh_leval r) levels)) =
       lh_ctor_instruction N (lh_cname c) (lh_owner view) c G /\
    a' = lh_call (lh_cname c) levels (APPEND qs xs) /\
    lh_major_mode e m r cap p ctx vs view c shapes levels qs xs a a' carrier /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\ lh_painted P g n a u
    ==> ?ys. ALL2 (lh_painted P g n) xs ys /\
        lh_major_slots N J vs view c a a' (E a) (MAP E xs) (R u) (MAP R ys)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF; LH_MAJOR_SLOTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `lh_k_guard vs view c` THENL
   [EXISTS_TAC `xs:lh_term list` THEN ASM_REWRITE_TAC[LH_PAINT_IDENTICAL]; ALL_TAC] THEN
  ASM_CASES_TAC `a = (a':lh_term)` THENL
   [SUBST_ALL_TAC(ASSUME `a = (a':lh_term)`) THEN
    SUBST_ALL_TAC(ASSUME `a' = lh_call (lh_cname c) levels (APPEND qs xs)`) THEN
    MP_TAC(SPECL [`old:lh_item list`;`P:lh_term->bool`;`g:num`;`n:num`;`lh_cname c`;
      `levels:lh_level list`;`APPEND qs (xs:lh_term list)`;`u:lh_term`] LH_PAINTED_CALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `args:lh_term list` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `params:lh_term list` (X_CHOOSE_THEN `ys:lh_term list` STRIP_ASSUME_TAC) o
      MATCH_MP LH_SPLIT_PAINT) THEN
    EXISTS_TAC `ys:lh_term list` THEN ASM_REWRITE_TAC[LH_SLOT_MAP] THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_PAINTED_BUILD) THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`ctx:lh_entry list`;
      `p:lh_goal->bool`;`b:lh_term`;`base:num->A`;`P:lh_term->bool`;`g:num`;`n:num`;`lh_owner view`] THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_MAJOR_MODE]) THEN
    ASM_REWRITE_TAC[LH_REBUILD] THEN STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `xs:lh_term list`)) THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REBUILT_SLOTS) THEN
    EXISTS_TAC `base:num->A` THEN ASM_REWRITE_TAC[]]);;

let LH_PAINTED_SPINE = prove
 (`!old P g b c us ps ls js a u.
    lh_inert_cuts old P /\ lh_named old c /\
    lh_painted P g b (lh_call c us (lh_recur_args ps ls js a)) u
    ==> ?args ix major.
        u = lh_call c us (APPEND args (APPEND ix [major])) /\
        ALL2 (lh_painted P g b) (APPEND ps ls) args /\
        ALL2 (lh_painted P g b) js ix /\ lh_painted P g b a major /\
        ALL2 (lh_painted P g b) (lh_recur_args ps ls js a) (APPEND args (APPEND ix [major]))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_PAINTED_CALL) THEN
  REWRITE_TAC[LH_RECUR_ARGS; APPEND_ASSOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ys:lh_term list` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `front:lh_term list` (X_CHOOSE_THEN `tail:lh_term list`
    STRIP_ASSUME_TAC) o MATCH_MP LH_SPLIT_PAINT) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `args:lh_term list` (X_CHOOSE_THEN `ix:lh_term list`
    STRIP_ASSUME_TAC) o MATCH_MP LH_SPLIT_PAINT) THEN
  SUBGOAL_THEN `?major. tail = [major] /\ lh_painted P g b a major` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ALL2 (lh_painted P g b) [a] tail` THEN
    SPEC_TAC(`tail:lh_term list`,`tail:lh_term list`) THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2] THEN
    SPEC_TAC(`t:lh_term list`,`t:lh_term list`) THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2] THEN MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`args:lh_term list`;`ix:lh_term list`;`major:lh_term`] THEN
    ASM_SIMP_TAC[LH_PAINT_APPEND; ALL2]]);;
