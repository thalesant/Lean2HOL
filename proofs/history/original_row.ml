let LH_ORIGINAL_LAYER = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows rho.
    let ps = lh_pars (HD fs) in
    let out = APPEND e (lh_permit rho (lh_skeleton m fs vs)) in
    let gen = APPEND out (lh_permit rho (lh_generated_sigs n ps vs l peers)) in
    let pub = lh_advance k raw (lh_concrete_handler k) e w a in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows /\
    list_of_seq s n = list_of_seq rho n
    ==> oc_sizes k /\ lh_live k gen pub`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun p ->
    let skel = CONJUNCTS(MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_SKELETON_LIVE) p) in
    ASSUME_TAC(el 2 (CONJUNCTS(MATCH_MP LH_ACTIVE_PACK_FACTS p))) THEN
    ASSUME_TAC(hd skel) THEN ASSUME_TAC(el 1 skel) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_TEMPORARY_PEERS) p)))
    ASSUME_TAC) THEN
  SUBGOAL_THEN `list_of_seq (lh_select_levels e a (list_of_seq s n)) n = list_of_seq rho n`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun full -> FIRST_ASSUM(fun small ->
    let short = MATCH_MP LH_SHORT_KEY (CONJ small full) in
    let skel = MATCH_MP LH_SKELETON_TUPLE short and gens = MATCH_MP LH_GENERATED_TUPLE full in
    FIRST_ASSUM(fun p -> MATCH_ACCEPT_TAC(CONJ (ASSUME `oc_sizes (k:num->A->bool)`)
      (REWRITE_RULE[skel;gens] p))))));;

let LH_RETAIN_ORIGINAL_ROW = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows rho b j i c t ss rhs.
    let ps = lh_pars (HD fs) in
    let out = APPEND e (lh_permit rho (lh_skeleton m fs vs)) in
    let gen = APPEND out (lh_permit rho (lh_generated_sigs n ps vs l peers)) in
    let pub = lh_advance k raw (lh_concrete_handler k) e w a in
    let g = APPEND (lh_shared ps vs l)
              (lh_tren (\z. lh_width vs + z) (lh_fields (lh_row_ctor vs j))) in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows /\
    list_of_seq s n = list_of_seq rho n /\
    lh_compare_original_row gen n rho b ps vs l peers j (i,c,t,ss,rhs)
    ==> t = j /\ lh_holds k pub rho g (lh_row_body (lh_formals n) vs peers j) rhs
                     (lh_method_result vs j (lh_width vs) 0)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun p ->
    let fs = CONJUNCTS p in
    MP_TAC(el 2 fs) THEN STRIP_ASSUME_TAC(MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_ORIGINAL_LAYER)
      (CONJ (hd fs) (el 1 fs)))) THEN
  REWRITE_TAC[LH_COMPARE_ORIGINAL_ROW;LET_DEF;LET_END_DEF;PAIR_EQ] THEN
  STRIP_TAC THEN ASM_MESON_TAC[LH_LIVE;LH_RELATIVE]);;
