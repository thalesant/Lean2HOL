let LH_HISTORY_PAIRED_FIELDS = prove
 (`!l0 limit0 l limit e0 us r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 q0 roots0 bundles0
     e m r cap fs ks hits wide vs packs out q roots bundles qs i z b z' j n.
    let ps = lh_pars (HD fs) and ps0 = lh_pars (HD fs0) in
    let p = (lh_formals m,LENGTH ps) and p0 = (lh_formals (LENGTH us),LENGTH ps0) in
    let s = MAP lh_name fs and s0 = MAP lh_name fs0 in
    let a = lh_row_ctor vs z' and a0 = lh_row_ctor vs0 z in
    let c = EL j (lh_ctors (EL b wide)) and c0 = EL j (lh_ctors (EL i wide0)) in
    let sigs0 = APPEND e0 (lh_permit r0 (lh_headers (LENGTH us) fs0)) in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_program lh_catalog limit0 [] l0 /\ e0 = lh_record_run [] l0 /\ lh_prepared sigs0 /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\ lh_prepared sigs /\
    lh_install e0 (LENGTH us) r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 /\
    lh_renaming e0 (LENGTH us) fs0 ps0 ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_row_at vs0 i z j /\ lh_row_at vs b z' j /\ a = lh_special_ctor ps us qs a0 /\
    n < LENGTH (lh_fields c)
    ==> n < LENGTH (lh_fields a0) /\ n < LENGTH (lh_fields a) /\ n < LENGTH (lh_fields c0) /\
        ?t. let t' = lh_sub (ITER n lh_lift (lh_feed lh_var qs)) (lh_inst (lh_actuals us) t) in
            EL n (lh_fields a0) = lh_assume t /\ EL n (lh_fields a) = lh_assume t' /\
            EL n (lh_fields c0) = lh_assume (SND (lh_walk e0 s0 p0 q0 n [] [] t)) /\
            EL n (lh_fields c) = lh_assume (SND (lh_walk e s p q n [] [] t')) /\
            (!u. MEM u (FST (lh_walk e0 s0 p0 q0 n [] [] t)) ==> MEM u hits0) /\
            (!u. MEM u (FST (lh_walk e s p q n [] [] t')) ==> MEM u hits) /\
            lh_scope (n + LENGTH ps0) t /\ lh_uscope (LENGTH us) t /\ lh_reads (lh_vocab sigs0) r0 t /\
            lh_scope (n + LENGTH ps) t' /\ lh_uscope m t' /\ lh_reads (lh_vocab sigs) r t'`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_block_sources e0 /\ lh_block_sources e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SOURCES_PROGRAM; LH_SOURCES_EMPTY]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAIR_VISITS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  let access l lim args =
    MP_TAC(SPECL (args @ [`j:num`]) LH_ROW_SCAN) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> let eq = el 4 (CONJUNCTS th) in
        SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,`n:num`),rhs (concl eq))) ASSUME_TAC THENL
         [ONCE_REWRITE_TAC[GSYM eq] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC])] THEN
    MP_TAC(SPECL ([l;lim] @ args @ [`j:num`]) LH_ROW_ACCESS) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> FIRST_ASSUM(fun a -> FIRST_ASSUM(fun p ->
        STRIP_ASSUME_TAC(MATCH_MP th (CONJ a p)))))] in
  access `l0:(lh_tx#lh_item list#(lh_item list)list)list` `limit0:num`
    [`e0:lh_item list`;`LENGTH (us:lh_level list)`;`r0:num->num`;`cap0:num`;
     `fs0:lh_family list`;`ks0:lh_instance list`;`hits0:lh_hit list`;`wide0:lh_family list`;
     `vs0:lh_view list`;`packs0:lh_pack list`;`out0:lh_item list`;`q0:lh_instance->num->num`;
     `roots0:lh_family list`;`bundles0:(lh_family list)list`;`i:num`;`z:num`] THEN
  access `l:(lh_tx#lh_item list#(lh_item list)list)list` `limit:num`
    [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
     `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
     `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
     `b:num`;`z':num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN EXISTS_TAC `t:lh_term` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
