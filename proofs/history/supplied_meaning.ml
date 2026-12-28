(* Keep the actual substitution for levels and the tail of the caller's
   stack. This identity needs no scope bounds on the written terms. *)
let LH_OPENED_VECTOR = prove
 (`!k:num->A->bool w r u us xs ts.
    let ev = lh_eval k w r u in
    MAP ev (MAP (lh_open_many xs o lh_inst (lh_actuals us)) ts) =
    MAP (lh_eval k w (lh_leval r o lh_actuals us) (lh_row_values u (MAP ev xs))) ts`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM MAP_o; o_DEF; LH_OPEN_MANY; LH_EVAL_SUB; LH_EVAL_INST] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`xs:lh_term list`;`lh_var`;`lh_eval (k:num->A->bool) w r u`] LH_FEED_VALUES) THEN
  REWRITE_TAC[o_DEF; LH_EVAL; ETA_AX] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th; ETA_AX]));;

let LH_PREFIX_STACK = prove
 (`!k:num->A->bool w r u xs vs d.
    MAP (lh_eval k w r u) xs = vs ==>
    !i. i < LENGTH xs ==> (lh_eval k w r u o lh_feed lh_var xs) i = lh_row_values d vs i`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM LH_FEED_VALUES; LH_ROW_VALUES; LENGTH_MAP] THEN SIMP_TAC[]);;

let LH_SITE_SUPPLIED_MEANING = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ys t rho u.
    let ev = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH ds /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)))
      (APPEND xs ys) t /\
    list_of_seq rho m = MAP (lh_leval r) us /\
    (!i. i < LENGTH xs ==> u i = lh_row_values d (MAP ev xs) i)
    ==> lh_binders ds /\
        ?ix. SND (lh_ctor_meaning k y rho u (EL j (lh_ctors f))) ix (MAP ev ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let site = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`j:num`;
    `c:num`;`qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`] in
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_BINDERS; ALL_APPEND] o
    MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[LH_BINDERS]; ALL_TAC] THEN
  MP_TAC(ISPECL (site @ [`r:num->num`;`d:num->A`;`us:lh_level list`;
    `xs:lh_term list`;`ys:lh_term list`;`t:lh_term`]) LH_CTOR_SUPPLY) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (fun th ->
    if is_exists(concl th) then X_CHOOSE_THEN `x:num->A` (X_CHOOSE_THEN `p:num->A`
      STRIP_ASSUME_TAC) th else ALL_TAC)) THEN
  MP_TAC(ISPECL (site @ [`rho:num->num`;`u:num->A`;`x:num->A`]) LH_SITE_MEANING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT2 o MATCH_MP LH_WALK_STACK o
      check (fun th -> aconv (rand(concl th)) `x:num->A`)) THEN
    REWRITE_TAC[LH_ROW_VALUES; LENGTH_MAP] THEN ASM_MESON_TAC[LH_ROW_VALUES; LENGTH_MAP];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[LH_CTOR_MEANING; SND; LH_FIELDS; LH_RESULTS] THEN
    MAP_EVERY EXISTS_TAC [`MAP (lh_eval (k:num->A->bool) v b p) js`;`p:num->A`] THEN
    ASM_REWRITE_TAC[]]);;

let LH_SUPPLIED_MEANING = prove
 (`!k:num->A->bool y public f j n r cap d us xs ys t rho u.
    let ev = lh_eval k y r d and c = EL j (lh_ctors f) in
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    lh_supplied_prefix k y public n r cap d (lh_cname c) us (APPEND xs ys) t /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH (lh_fields c) /\
    list_of_seq rho (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < LENGTH xs ==> u i = lh_row_values d (MAP ev xs) i)
    ==> lh_binders (lh_fields c) /\
        ?ix. SND (lh_ctor_meaning k y rho u c) ix (MAP ev ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_SUPPLIED_PREFIX] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`public:lh_item list`;
    `f:lh_family`;`j:num`;`n:num`;`r:num->num`;`cap:num`;`us:lh_level list`;`a:lh_term`]
    LH_KEPT_CALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:lh_symbol->A list->A`
    (X_CHOOSE_THEN `v:lh_symbol->A list->A` (X_CHOOSE_THEN `e:lh_item list`
      (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `b:num->num` (X_CHOOSE_THEN `limit:num`
        STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`b:num->num`;`limit:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`j:num`;
    `c:num`;`qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`;`r:num->num`;
    `d:num->A`;`us:lh_level list`;`xs:lh_term list`;`ys:lh_term list`;`t:lh_term`;
    `rho:num->num`;`u:num->A`] LH_SITE_SUPPLIED_MEANING) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[LH_FIELDS]; ASM_REWRITE_TAC[LH_FIELDS]]);;
