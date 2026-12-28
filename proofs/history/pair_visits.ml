let LH_SPECIAL_FIELD_AT = prove
 (`!c ps us qs n t.
    n < LENGTH (lh_fields c) /\ EL n (lh_fields c) = lh_assume t
    ==> n < LENGTH (lh_fields (lh_special_ctor ps us qs c)) /\
        EL n (lh_fields (lh_special_ctor ps us qs c)) =
          lh_assume (lh_sub (ITER n lh_lift (lh_feed lh_var qs)) (lh_inst (lh_actuals us) t))`,
  REWRITE_TAC[LH_SPECIAL_CTOR; LET_DEF; LET_END_DEF; LH_FIELDS; LH_TOPEN;
    LH_TINST; LH_TMAP; LH_INST] THEN SIMP_TAC[LH_TSUB_LENGTH; LENGTH_MAP;
    LH_TSUB_AT; EL_MAP; LH_EMAP]);;

let LH_PAIR_VISITS = prove
 (`!e0 us r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 q0 roots0 bundles0
     e m r cap fs ks hits wide vs packs out q roots bundles qs i z b z' j n.
    let ps = lh_pars (HD fs) and ps0 = lh_pars (HD fs0) in
    let p = (lh_formals m,LENGTH ps) and p0 = (lh_formals (LENGTH us),LENGTH ps0) in
    let s = MAP lh_name fs and s0 = MAP lh_name fs0 in
    let a = lh_row_ctor vs z' and a0 = lh_row_ctor vs0 z in
    let c = EL j (lh_ctors (EL b wide)) and c0 = EL j (lh_ctors (EL i wide0)) in
    lh_block_sources e0 /\ lh_block_sources e /\
    lh_install e0 (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_renaming e0 (LENGTH us) fs0 ps0 ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_row_at vs0 i z j /\ lh_row_at vs b z' j /\ a = lh_special_ctor ps us qs a0 /\
    n < LENGTH (lh_fields c)
    ==> n < LENGTH (lh_fields c0) /\
        ?t. let t' = lh_sub (ITER n lh_lift (lh_feed lh_var qs)) (lh_inst (lh_actuals us) t) in
            EL n (lh_fields a0) = lh_assume t /\ EL n (lh_fields a) = lh_assume t' /\
            EL n (lh_fields c0) = lh_assume (SND (lh_walk e0 s0 p0 q0 n [] [] t)) /\
            EL n (lh_fields c) = lh_assume (SND (lh_walk e s p q n [] [] t')) /\
            (!u. MEM u (FST (lh_walk e0 s0 p0 q0 n [] [] t)) ==> MEM u hits0) /\
            (!u. MEM u (FST (lh_walk e s p q n [] [] t')) ==> MEM u hits)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let scan args label = MP_TAC(SPECL (args @ [`j:num`]) LH_ROW_SCAN) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> let parts = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC parts THEN LABEL_TAC label (SPEC `n:num` (last parts)))] in
  scan [`e0:lh_item list`;`LENGTH (us:lh_level list)`;`r0:num->num`;`cap0:num`;
    `fs0:lh_family list`;`ks0:lh_instance list`;`hits0:lh_hit list`;`wide0:lh_family list`;
    `vs0:lh_view list`;`packs0:lh_pack list`;`out0:lh_item list`;`q0:lh_instance->num->num`;
    `roots0:lh_family list`;`bundles0:(lh_family list)list`;`i:num`;`z:num`] "old" THEN
  scan [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `b:num`;`z':num`] "new" THEN
  SUBGOAL_THEN `n < LENGTH (lh_fields (lh_row_ctor vs z'))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `n < LENGTH (lh_fields (lh_row_ctor vs0 z))` ASSUME_TAC THENL
   [UNDISCH_TAC `n < LENGTH (lh_fields (lh_row_ctor vs z'))` THEN
    ASM_REWRITE_TAC[LH_SPECIAL_CTOR; LET_DEF; LET_END_DEF; LH_FIELDS; LH_TOPEN;
      LH_TSUB_LENGTH; LH_TINST; LH_TMAP; LENGTH_MAP]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "old" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `n < LENGTH (lh_fields (lh_row_ctor vs0 z))`)) THEN
  REMOVE_THEN "new" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `n < LENGTH (lh_fields (lh_row_ctor vs z'))`)) THEN
  EXISTS_TAC `t:lh_term` THEN
  MP_TAC(SPECL [`lh_row_ctor vs0 z`;`lh_pars (HD fs)`;`us:lh_level list`;`qs:lh_term list`;
    `n:num`;`t:lh_term`] LH_SPECIAL_FIELD_AT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM (ASSUME
    `lh_row_ctor vs z' = lh_special_ctor (lh_pars (HD fs)) us qs (lh_row_ctor vs0 z)`)] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT2 th) THEN
    SUBST_ALL_TAC(GEN_REWRITE_RULE I [LH_ENTRY_INJ] (TRANS
      (SYM(ASSUME `EL n (lh_fields (lh_row_ctor vs z')) = lh_assume t'`)) (CONJUNCT2 th)))) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
