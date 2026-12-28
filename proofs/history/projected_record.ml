let LH_PAINT_IDENTICAL = prove
 (`!xs P g n. ALL2 (lh_painted P g n) xs xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL2; LH_PAINT_ID]);;

let LH_PROJECTED_RECORD = prove
 (`!k:num->A->bool w old e m r cap ctx N J G d h base P g n p f us a c ps xs b qs ys.
    let R = lh_notes k w r N J G d h in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_projection_calls k w old e m r cap N J G /\
    lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_prefix e m r cap p ctx (lh_cname c) us (APPEND ps xs) b /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    ALL2 (lh_painted P g n) ps qs /\ ALL2 (lh_painted P g n) xs ys
    ==> R (lh_call (lh_cname c) us (APPEND qs ys)) =
        lh_build_notes (J f) (MAP (lh_eval k w r d) xs) (lh_vector_notes R ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PROJECTION_CALLS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`ctx:lh_entry list`;`p:lh_goal->bool`;`d:num->A`;`f:num`;
    `us:lh_level list`;`a:lh_family`;`c:lh_ctor`;`ps:lh_term list`;`xs:lh_term list`;`b:lh_term`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(INST [`a:lh_family`,`f:lh_family`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAINTED_BUILD))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[LH_MASK]]);;

let LH_OBS_PROJECTION_TABLE = prove
 (`!k:num->A->bool w old e m r cap ctx N J G d h p x y t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!i. lh_admissible N (d i) (h i)) /\ lh_projection_calls k w old e m r cap N J G /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_proj_beta e m r cap p ctx x y t
    ==> lh_proj_table J (lh_eval k w r d) (lh_notes k w r N J G d h) x y`,
  REWRITE_TAC[LH_PROJ_BETA; LH_PROJ_TABLE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`f:num`;`i:num`;`z:lh_term`;`xs:lh_term list`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(INST [`ps:lh_term list`,`qs:lh_term list`;`xs:lh_term list`,`ys:lh_term list`;
    `d:num->A`,`base:num->A`;`0`,`n:num`;`0`,`g:num`;`\z:lh_term. F`,`P:lh_term->bool`;
    `out:lh_term`,`b:lh_term`] (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PROJECTED_RECORD))) THEN
  ASM_REWRITE_TAC[LH_PAINT_IDENTICAL; LH_SHIFTED; ADD_CLAUSES; o_DEF; ETA_AX]);;
