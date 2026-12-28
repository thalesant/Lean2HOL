let LH_RULE_ELIM = prove
 (`!k:num->A->bool y rho d vs z p is level j ev rows R target ok v.
    let es = lh_fields (lh_row_ctor vs z) and ss = lh_row_shapes vs z in
    let ts = lh_children ss in
    let hyp = \l. lh_ih (LENGTH p) (LENGTH ss + l) (EL l ts) (EL (EL l ts) ss) in
    let t = lh_method_result vs z (LENGTH p) (LENGTH ts) in
    oc_sizes k /\ LENGTH p = LENGTH vs + z /\ lh_class_path k y rho d es is /\
    v IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs z)) /\
    (!ys. lh_walk_fields k y rho d es ys (lh_row_values d ys) ==>
          ?s f. R s f /\ lh_stored k ev d rows s f F = ys) /\
    (!s f. R s f ==>
      let ys = lh_stored k ev d rows s f F in
      let q = lh_row_values d (APPEND p ys) in
      lh_walk_fields k y rho d es ys (lh_row_values d ys) /\
      target s f IN lh_class k j /\
      (!ih. LENGTH ih = LENGTH ts ==> lh_eval k y rho (lh_row_values q ih) t = target s f) /\
      (!l ih. l < LENGTH ts /\ LENGTH ih = l ==>
            lh_eval k y rho (lh_row_values q ih) (hyp l) IN lh_class k (level l)) /\
      (!a. ok s f a ==>
          let hs = lh_stored k ev d rows s a T in
          LENGTH hs = LENGTH ts /\
          lh_walk_fields k y rho q (list_of_seq (\l. lh_assume (hyp l)) (LENGTH ts))
            hs (lh_row_values q hs)))
    ==> !s f a. R s f /\ ok s f a ==>
        lh_run_args k v (APPEND (lh_stored k ev d rows s f F)
          (lh_stored k ev d rows s a T)) IN lh_el k (target s f)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`;`d:num->A`;
    `vs:lh_view list`;`z:num`;`p:A list`;`is:num list`;`level:num->num`;`j:num`] LH_METHOD_ELIM) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  let rule = FIRST_ASSUM(fun th ->
    let t = SPECL [`s:A`;`f:A->A`] th in
    STRIP_ASSUME_TAC(MP t (ASSUME `(R:A->(A->A)->bool) s f`))) in
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[]; GEN_TAC THEN DISCH_TAC] THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a ->
      STRIP_ASSUME_TAC(MP (SPEC `ys:A list` th) a))) THEN
    rule THEN FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq (concl th) &&
      rand(concl th) = `ys:A list`)) THEN ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "elim") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN rule THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a -> STRIP_ASSUME_TAC(MP (SPEC `a:A->A` th) a))) THEN
    REMOVE_THEN "elim" (MP_TAC o SPECL
      [`lh_stored (k:num->A->bool) ev d rows s f F`;
       `lh_stored (k:num->A->bool) ev d rows s a T`;`v:A`]) THEN
    REWRITE_TAC[LH_RUN_APPEND] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[]]]);;

let LH_RULE_MOTIVES = prove
 (`!k:num->A->bool ev d vs rows result node D j ls p.
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    (!q. D q ==> FST q < LENGTH vs /\
       !x. x IN lh_fiber sys q ==> lh_motive_code k ls q x IN lh_class k j) /\
    (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
       D (lh_shape_index k ev d (lh_row_index vs) result s) /\
       (!b. b IN lh_shape_ports k ev d rows s ==> D (lh_shape_target k ev d rows s b))) /\
    (!i. i < LENGTH vs ==> EL i p = EL i ls)
    ==> !s f. lh_applicable sys (s,f) ==>
      let z = lh_shape_index k ev d (lh_row_index vs) result s in
      let t = lh_shape_target k ev d rows s in
      lh_motive_code k ls z (node s f) IN lh_class k j /\
      lh_motive_code k p z (node s f) = lh_motive_code k ls z (node s f) /\
      (!b. b IN lh_shape_ports k ev d rows s ==>
        lh_motive_code k p (t b) (f b) IN lh_class k j /\
        lh_motive_code k p (t b) (f b) = lh_motive_code k ls (t b) (f b))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_COMPACT_APPLICABLE]) THEN
  SUBGOAL_THEN `!q x. D q ==> lh_motive_code (k:num->A->bool) p q x = lh_motive_code k ls q x`
    ASSUME_TAC THENL [REWRITE_TAC[LH_MOTIVE_CODE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(node:A->(A->A)->A) s f IN
    lh_fiber (lh_compact_rules (k:num->A->bool) ev d (lh_row_range vs) rows
      (lh_row_index vs) result node) (lh_shape_index k ev d (lh_row_index vs) result s)`
    ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_GENERATED_INTRO) THEN
    REWRITE_TAC[LH_FIBER; IN_ELIM_THM; LH_COMPACT_RULES; LH_SHAPE_RULES; LH_OUT];
    ASM_MESON_TAC[]]);;
