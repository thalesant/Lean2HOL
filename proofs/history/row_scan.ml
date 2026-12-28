let LH_ROW_EXPANSION = prove
 (`!e m r cap fs ps h ks hits wide vs q roots bundles i.
    let a = lh_spec (EL i vs) in
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ i < LENGTH vs
    ==> i < LENGTH wide /\ MEM a (APPEND fs (lh_concat_map (lh_bundle ps) ks)) /\
        ?ren. lh_expand_fam e (MAP lh_name fs) (lh_formals m,LENGTH ps) q ren a (EL i wide)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (wide:lh_family list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WIDE_ORDER; LENGTH_MAP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[MEM_APPEND] THEN ASM_CASES_TAC `i < LENGTH (fs:lh_family list)` THENL
   [FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p ->
      STRIP_ASSUME_TAC(REWRITE_RULE[LH_ORIGINAL_VIEW] (MATCH_MP LH_ROOT_VIEW (CONJ th p))))) THEN
    ASM_REWRITE_TAC[LH_SPEC] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[MEM_EL]; ASM_MESON_TAC[LH_ROOT_MATCH]]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`i:num`] LH_COPY_MATCH) THEN
  ASM_REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> FIRST_ASSUM(fun a ->
    ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] (MATCH_MP LH_COPY_SPEC (CONJ th (CONJ p a))))))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISJ2_TAC THEN REWRITE_TAC[LH_MEM_FLAT] THEN EXISTS_TAC `lh_nested gs us qs` THEN
    ASM_REWRITE_TAC[LH_BUNDLE; MEM_MAP] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let LH_SCANNED_BINDERS = prove
 (`!e m r cap fs ps h ks hits wide vs f c.
    lh_block_sources e /\ lh_check_families e m r cap fs ps h /\
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    MEM f (APPEND fs (lh_concat_map (lh_bundle ps) ks)) /\ MEM c (lh_ctors f)
    ==> lh_binders (lh_fields c)`,
  REWRITE_TAC[MEM_APPEND; LH_MEM_FLAT] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_FIELD_BINDERS]; ALL_TAC] THEN
  MP_TAC(ISPEC `x:lh_instance` (cases "lh_instance")) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MEM_MAP] o
    GEN_REWRITE_RULE RAND_CONV [LH_BUNDLE]) THEN UNDISCH_TAC `MEM (c:lh_ctor) (lh_ctors f)` THEN
  ASM_REWRITE_TAC[LH_SPECIAL; LH_CTORS; MEM_MAP] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_SPECIAL_BINDERS THEN ASM_MESON_TAC[LH_EARLIER_BINDERS]);;

let LH_SCAN_AT = prove
 (`!ds e s p q n es hits i.
    let T = lh_sort_tm lh_zero in
    lh_binders ds /\ lh_binders es /\
    lh_close es T = SND (lh_walk e s p q n [] [] (lh_close ds T)) /\
    (!u. MEM u (FST (lh_walk e s p q n [] [] (lh_close ds T))) ==> MEM u hits) /\
    i < LENGTH ds
    ==> ?t. EL i ds = lh_assume t /\
         EL i es = lh_assume (SND (lh_walk e s p q (i+n) [] [] t)) /\
         (!u. MEM u (FST (lh_walk e s p q (i+n) [] [] t)) ==> MEM u hits)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; LENGTH; CONJUNCT1 LT] THEN
  MAP_EVERY X_GEN_TAC [`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
    `q:lh_instance->num->num`;`n:num`] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq (concl th) && is_var (lhs (concl th))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ LH_CLOSE; ITLIST; LH_BIND;
    LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; SND; FST; LH_APPS; LH_TERM_DISTINCT;
    LH_TERM_INJ; MEM_APPEND]) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `i:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THEN
  ASM_REWRITE_TAC[EL; HD; TL; LH_ENTRY_INJ; ADD_CLAUSES] THENL
   [ASM_MESON_TAC[];
    FIRST_ASSUM(MP_TAC o ISPECL [`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
       `q:lh_instance->num->num`;`SUC n`;`t':lh_entry list`;`hits:lh_hit list`;`j:num`]) THEN
    REWRITE_TAC[LH_BINDERS; ADD_CLAUSES; LH_CLOSE] THEN ASM_MESON_TAC[LT_SUC]]);;

let LH_SCAN_CTOR = prove
 (`!a e s p q ren b hits.
    let ds = lh_fields a and es = lh_fields b in
    lh_expand_ctor e s p q ren a b /\ lh_binders ds /\ lh_binders es /\
    (!u. MEM u (FST (lh_walk e s p q 0 [] [] (lh_close ds (lh_sort_tm lh_zero))))
         ==> MEM u hits)
    ==> LENGTH es = LENGTH ds /\ lh_results b = lh_results a /\
        !i. i < LENGTH ds ==>
          ?t. EL i ds = lh_assume t /\
              EL i es = lh_assume (SND (lh_walk e s p q i [] [] t)) /\
              (!u. MEM u (FST (lh_walk e s p q i [] [] t)) ==> MEM u hits)`,
  MATCH_MP_TAC LH_CTOR_INDUCT THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_EXPAND_CTOR; LH_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var (lhs (concl th)))) THEN ASM_REWRITE_TAC[LH_FIELDS; LH_RESULTS] THEN
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; ADD_CLAUSES]
    (SPECL [`a2:lh_entry list`;`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
      `q:lh_instance->num->num`;`0`;`es:lh_entry list`;`hits:lh_hit list`;`i:num`] LH_SCAN_AT)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_FIELDS]) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_ROW_SCAN = prove
 (`!e m r cap fs ks hits wide vs packs out q roots bundles i z j.
    let ps = lh_pars (HD fs) and s = MAP lh_name fs in
    let p = (lh_formals m,LENGTH ps) in
    let a = lh_row_ctor vs z and b = EL j (lh_ctors (EL i wide)) in
    lh_block_sources e /\ lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_row_at vs i z j
    ==> i < LENGTH wide /\ j < LENGTH (lh_ctors (EL i wide)) /\
        lh_binders (lh_fields a) /\ lh_binders (lh_fields b) /\
        LENGTH (lh_fields b) = LENGTH (lh_fields a) /\ lh_results b = lh_results a /\
        !n. n < LENGTH (lh_fields a) ==>
          ?t. EL n (lh_fields a) = lh_assume t /\
              EL n (lh_fields b) = lh_assume (SND (lh_walk e s p q n [] [] t)) /\
              (!u. MEM u (FST (lh_walk e s p q n [] [] t)) ==> MEM u hits)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROW_BOUNDS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ROW_AT]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ASM_REWRITE_TAC[LH_ROW_CTOR; FST; SND] THEN
  let e = `e:lh_item list` and m = `m:num` and fs = `fs:lh_family list`
  and ps = `lh_pars (HD fs)` and h = `lh_height (HD fs)` in
  let args = [e;m;`r:num->num`;`cap:num`;fs;ps;h;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`] in
  let a = `lh_spec (EL i vs)` and c = `EL j (lh_ctors (lh_spec (EL i vs)))` in
  MP_TAC(SPECL (args @ [`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`i:num`]) LH_ROW_EXPANSION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[LH_CHECK_FAMILIES]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ORDERED_AT o MATCH_MP LH_EXPANDED_CTORS) THEN
  SUBGOAL_THEN `j < LENGTH (lh_ctors (EL i wide))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_binders (lh_fields (EL j (lh_ctors (EL i wide))))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_FIELD_BINDERS; MEM_EL]; ALL_TAC] THEN
  MP_TAC(SPECL (args @ [a;c]) LH_SCANNED_BINDERS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MEM_EL]; DISCH_TAC] THEN
  REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]]) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SCAN_CTOR) THEN
  EXISTS_TAC `ren:num->num` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_CTOR_HITS THEN
    MAP_EVERY EXISTS_TAC [e;`MAP lh_name fs`;`lh_formals m,LENGTH (lh_pars (HD fs))`;
      `q:lh_instance->num->num`;fs;ps;`ks:lh_instance list`;a;c] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]) THEN
    ASM_SIMP_TAC[MEM_EL]]);;
