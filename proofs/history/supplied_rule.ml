let LH_SUPPLIED_RULE = prove
 (`!k:num->A->bool y public n r cap u us ps xs vs' qs t m pars j js i tag vs b h
      v rows sys:(num#A list,A,A,A#(A->A))lh_system.
    let ev = lh_eval k y r u and rho = lh_leval r o lh_actuals us in
    let d = lh_row_values (\z. lh_star k) (MAP ev ps) and a = EL i vs in
    let c = lh_row_ctor vs j and f = lh_owner a in
    let op = lh_eval k y rho d (lh_call (lh_cname c) (lh_levels a) (lh_fixed_args a)) in
    ~MEM lh_templates public /\ lh_ctor_data k y public /\ lh_row_at vs i j tag /\
    lh_listed public f /\ lh_q1 b h (lh_spec a) /\
    (lh_original_view m pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    tag < LENGTH (lh_ctors f) /\ LENGTH ps = LENGTH pars /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    ALL2 lh_lequiv vs' (MAP (lh_lsub (lh_actuals us)) (lh_levels a)) /\
    MAP ev qs = MAP ev (MAP (lh_open_many ps o lh_inst (lh_actuals us)) (lh_fixed_args a)) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_supplied_prefix k y public n r cap u (lh_cname c) vs' (APPEND qs xs) t /\
    MAP ev js = MAP ev (MAP (lh_open_many (APPEND ps xs) o lh_inst (lh_actuals us)) (lh_results c)) /\
    (!ix ys. SND (lh_ctor_meaning k y rho d c) ix ys ==>
       lh_public_code k y rho d vs (i,ix) IN lh_class k (lh_leval b h) /\
       ?s g. lh_applicable sys (s,g) /\ lh_row_number k s = j /\
             lh_out sys (s,g) = ((i,ix),lh_run_args k op ys) /\
             lh_stored k v d rows s g F = ys)
    ==> (lh_k_guard vs a c ==> ev (lh_call (lh_name f) vs' (APPEND qs js)) IN lh_class k 0) /\
        ?s g. lh_applicable sys (s,g) /\ lh_row_number k s = j /\
              lh_out sys (s,g) = ((i,MAP ev js),ev (lh_call (lh_cname c) vs' (APPEND qs xs))) /\
              lh_stored k v d rows s g F = MAP ev xs`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `lh_keeps_ctor (k:num->A->bool) y public (lh_owner (EL i vs)) tag` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_CTOR_DATA]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_row_ctor vs j = EL tag (lh_ctors (lh_spec (EL i vs)))` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ROW_AT]) THEN
    ASM_REWRITE_TAC[LH_ROW_CTOR; FST; SND]; ALL_TAC] THEN
  let c = GSYM (ASSUME `lh_row_ctor vs j = EL tag (lh_ctors (lh_spec (EL i vs)))`) in
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`public:lh_item list`;`n:num`;
    `r:num->num`;`cap:num`;`u:num->A`;`us:lh_level list`;`ps:lh_term list`;`xs:lh_term list`;
    `vs':lh_level list`;`qs:lh_term list`;`t:lh_term`;`EL i (vs:lh_view list)`;`m:num`;
    `pars:lh_entry list`;`tag:num`;`js:lh_term list`;`\z:num. lh_star (k:num->A->bool)`]
    LH_SUPPLIED_BASE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; c] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "base")] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`MAP (lh_eval (k:num->A->bool) y r u) js`;
    `MAP (lh_eval (k:num->A->bool) y r u) xs`]) THEN
  ANTS_TAC THENL [USE_THEN "base" (ACCEPT_TAC o last o CONJUNCTS); ALL_TAC] THEN
  REMOVE_THEN "base" (fun th -> REWRITE_TAC (CONJUNCTS th @ [LH_PUBLIC_CODE; LET_DEF; LET_END_DEF; FST; SND; LH_RUN_CALL; MAP_APPEND;
    LH_RUN_APPEND])) THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_leval b h = 0` (fun th -> ASM_MESON_TAC[th]) THEN
  ASM_MESON_TAC[LH_Q1; LH_K_GUARD; LH_LEQUIV; LH_LEVAL]);;
