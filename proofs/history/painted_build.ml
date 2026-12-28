let LH_PAINTED_BUILD = prove
 (`!k:num->A->bool w e m r cap ctx N J G d h p c us ps xs b qs ys base P g n f.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    let z = lh_call (lh_cname c) us (APPEND ps xs) in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ctx d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\
    lh_prefix e m r cap p ctx (lh_cname c) us (APPEND ps xs) b /\
    LENGTH ps = LENGTH (lh_pars f) /\ LENGTH xs = LENGTH (lh_fields c) /\
    G (lh_global (lh_cname c) (MAP (lh_leval r) us)) = lh_ctor_instruction N (lh_cname c) f c G /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    ALL2 (lh_painted P g n) ps qs /\ ALL2 (lh_painted P g n) xs ys
    ==> R (lh_call (lh_cname c) us (APPEND qs ys)) =
        lh_mask N (E z) (lh_build_notes (lh_cname c) (MAP E xs) (lh_vector_notes R ys))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let ev = `lh_eval (k:num->A->bool) w r d`
  and obs = `lh_notes (k:num->A->bool) w r N J G d h` in
  MP_TAC(INST [`lh_cname c`,`c:num`;`APPEND ps (xs:lh_term list)`,`xs:lh_term list`;
    `APPEND qs (ys:lh_term list)`,`ys:lh_term list`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAINTED_PREFIX))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LH_PAINT_APPEND]; DISCH_THEN SUBST1_TAC] THEN
  let mapf f xs = list_mk_comb(`MAP:(lh_term->A)->lh_term list->A list`,[f;xs])
  and mapr xs = list_mk_comb(`MAP:(lh_term->A lh_note->bool)->lh_term list->(A lh_note->bool)list`,[obs;xs]) in
  MP_TAC(ISPECL [`N:A->bool`;`lh_cname c`;mapf ev `ps:lh_term list`;mapf ev `xs:lh_term list`;
    mapr `qs:lh_term list`;mapr `ys:lh_term list`] LH_SLOT_BUILD_CALL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LH_PAINTED_SLOTS THEN MAP_EVERY EXISTS_TAC
      [`base:num->A`;`P:lh_term->bool`;`g:num`;`n:num`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[MAP_APPEND; LENGTH_APPEND; LENGTH_MAP; LH_POSITION_VECTOR; LH_CTOR_INSTRUCTION] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let LH_SPLIT_PAINT = prove
 (`!xs zs ys P g n. ALL2 (lh_painted P g n) (APPEND xs ys) zs
    ==> ?as0 bs. zs = APPEND as0 bs /\ ALL2 (lh_painted P g n) xs as0 /\ ALL2 (lh_painted P g n) ys bs`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; ALL2] THENL
   [MESON_TAC[APPEND; ALL2]; MESON_TAC[APPEND; ALL2]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t':lh_term list`;`ys:lh_term list`;`P:lh_term->bool`;`g:num`;`n:num`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`CONS (h':lh_term) as0`;`bs:lh_term list`] THEN
  ASM_REWRITE_TAC[APPEND; ALL2]);;

let LH_PAINTED_CALL = prove
 (`!e P g n c us xs t.
    lh_inert_cuts e P /\ lh_named e c /\ lh_painted P g n (lh_call c us xs) t
    ==> ?ys. ALL2 (lh_painted P g n) xs ys /\ t = lh_call c us ys`,
  REWRITE_TAC[LH_CALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`xs:lh_term list`;`e:lh_item list`;`P:lh_term->bool`;`g:num`;
    `n:num`;`lh_const_tm c us`;`t:lh_term`] LH_MOVING_SPINE) THEN
  ASM_REWRITE_TAC[LH_MOVING; LH_TIP; LH_PAINTED; distinctness "lh_term";
    injectivity "lh_term"] THEN ASM_MESON_TAC[]);;
