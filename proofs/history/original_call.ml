(* Both tables see the root, but only y need publish its constructor. *)
let LH_ROOT_EXACT = prove
 (`!k:num->A->bool w v y u e m r cap fs ps h f j xs d ix ys.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = EL j (lh_ctors f) and ns = list_of_seq r m in
    let t = lh_run_args k (u (lh_global (lh_name f) ns) []) (APPEND xs ix) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_live k sigs v /\ lh_agrees (lh_vocab sigs) v y /\ lh_agrees (lh_vocab sigs) v u /\
    lh_check_families e m r cap fs ps h /\ MEM f fs /\ j < LENGTH (lh_ctors f) /\
    lh_owner_laws k w v m r ps h f /\
    y (lh_global (lh_cname a) ns) [] = lh_constructor k v m r h f j a /\
    lh_walk_fields k w r (\i. lh_star k) ps xs d /\
    SND (lh_ctor_meaning k v r d a) ix ys
    ==> lh_run_args k (y (lh_global (lh_cname a) ns) []) (APPEND xs ys) =
          lh_make k (lh_leval r h) t j ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `EL j (lh_ctors f)` (cases "lh_ctor")) THEN STRIP_TAC THEN
  let eq = ASSUME `EL j (lh_ctors f) = lh_con a0 a1 a2 a3` in
  RULE_ASSUM_TAC(REWRITE_RULE[eq; LH_CNAME]) THEN ASSUME_TAC eq THEN
  ASM_REWRITE_TAC[LH_CNAME] THEN
  let site = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`] in
  let tail = [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`j:num`;`a0:num`;`a1:lh_entry list`;
    `a2:lh_entry list`;`a3:lh_term list`] in
  let header table = MP_TAC(ISPECL (site @ [table] @ tail) LH_SITE_HEADER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LH_CTOR_SITE; LET_DEF; LET_END_DEF]; STRIP_TAC] in
  header `u:lh_symbol->A list->A` THEN header `y:lh_symbol->A list->A` THEN
  MP_TAC(ISPECL (site @ [`y:lh_symbol->A list->A`] @ tail @
    [`xs:A list`;`d:num->A`;`ix:A list`;`ys:A list`]) LH_SITE_EXACT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_CTOR_SITE; LET_DEF; LET_END_DEF]; ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let LH_ROOT_OPERATIONS = new_definition
 `lh_root_operations (k:num->A->bool) w v y m r fs ps h <=>
    !f. MEM f fs ==>
        lh_owner_laws k w v m r ps h f /\
        !j. j < LENGTH (lh_ctors f) ==>
          let a = EL j (lh_ctors f) in
          y (lh_global (lh_cname a) (list_of_seq r m)) [] = lh_constructor k v m r h f j a`;;

let LH_ORIGINAL_CALL = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d i j y.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let a = EL i vs in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ lh_root_operations k w v y m r fs ps h /\
    i < LENGTH fs /\ j < LENGTH (lh_ctors (EL i wide)) /\ j < LENGTH (lh_ctors (lh_owner a))
    ==> !ix ys. SND (lh_ctor_meaning k u r d (EL j (lh_ctors (EL i wide)))) ix ys ==>
        lh_run_args k (lh_eval k y r d
            (lh_call (lh_cname (EL j (lh_ctors (lh_owner a)))) (lh_levels a) (lh_fixed_args a))) ys =
        lh_make k (lh_leval r h) (lh_public_code k u r d vs (i,ix)) j ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL base LH_ROOT_LIVE) THEN use (ISPECL ren LH_COMPARISON_LIVE) THEN
  let root = `lh_root_table (k:num->A->bool) w e m r cap fs wide
      (lh_pars (HD fs)) (lh_height (HD fs)) vs` in
  MP_TAC(ISPECL (args @ [`i:num`;root]) LH_LATER_MEANINGS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_AGREES_REFL] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LH_CTOR_MEANINGS] THEN
  DISCH_THEN(MP_TAC o AP_TERM `EL j:((num->A)#(A list->A list->bool))list->(num->A)#(A list->A list->bool)`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_BLOCK_CONTEXT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p ->
    STRIP_ASSUME_TAC(REWRITE_RULE[LH_ORIGINAL_VIEW] (MATCH_MP LH_ROOT_VIEW (CONJ th p))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
    `EL i vs = lh_component (EL i fs) (lh_formals m) (lh_vars (LENGTH (ps:lh_entry list)) 0) (EL i fs) ss`;
    LH_OWNER]) THEN
  ASSUME_TAC(ASSUME
    `EL i vs = lh_component (EL i fs) (lh_formals m) (lh_vars (LENGTH (ps:lh_entry list)) 0) (EL i fs) ss`) THEN
  ASM_SIMP_TAC[EL_MAP; LH_PUBLIC_CODE; FST; SND; LET_DEF; LET_END_DEF;
    LH_OWNER; LH_LEVELS; LH_FIXED_ARGS; LH_RUN_CALL; LH_FORMAL_KEY; GSYM LH_RUN_APPEND] THEN
  DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN `!z. lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v z ==>
      MAP (lh_eval (k:num->A->bool) z r d) (lh_vars (LENGTH (ps:lh_entry list)) 0) = xs`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `z:lh_symbol->A list->A`;`m:num`;`r:num->num`;`cap:num`;`ps:lh_entry list`;
      `xs:A list`;`d:num->A`] LH_PARAMS_AGREE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AGREES; SUBSET; LH_VOCAB_APPEND; LH_LIVE];
      MESON_TAC[]]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROOT_EXACT) THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`d:num->A`] THEN
  FIRST_ASSUM(MP_TAC o SPEC `EL i (fs:lh_family list)` o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROOT_OPERATIONS]) THEN
  ASM_SIMP_TAC[MEM_EL] THEN MESON_TAC[]);;
