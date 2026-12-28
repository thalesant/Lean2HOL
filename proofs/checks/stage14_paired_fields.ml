(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ROW_EXPANSION; LH_SCANNED_BINDERS; LH_SCAN_AT;
     LH_SCAN_CTOR; LH_ROW_SCAN; LH_SPECIAL_FIELD_AT;
     LH_PAIR_VISITS; LH_FIELDS_CLOSED; LH_FIELDS_LEVELS;
     LH_FIELD_SLOT; LH_ROOT_FIELD_ACCESS; LH_FEED_READS;
     LH_OPEN_ACCESS; LH_INST_FIELD_READS; LH_SPECIAL_FIELD_ACCESS;
     LH_SCANNED_ACCESS; LH_ROW_ACCESS; LH_HISTORY_PAIRED_FIELDS] in
  if List.length results <> 18 || List.length (List.sort_uniq compare results) <> 18
  then failwith "stage 14 paired_fields inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 paired_fields result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ROW_EXPANSION" LH_ROW_EXPANSION
    `!e m r cap fs ps h ks hits wide vs q roots bundles i.
    let a = lh_spec (EL i vs) in
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ i < LENGTH vs
    ==> i < LENGTH wide /\ MEM a (APPEND fs (lh_concat_map (lh_bundle ps) ks)) /\
        ?ren. lh_expand_fam e (MAP lh_name fs) (lh_formals m,LENGTH ps) q ren a (EL i wide)`;
  lh_check "LH_SCANNED_BINDERS" LH_SCANNED_BINDERS
    `!e m r cap fs ps h ks hits wide vs f c.
    lh_block_sources e /\ lh_check_families e m r cap fs ps h /\
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    MEM f (APPEND fs (lh_concat_map (lh_bundle ps) ks)) /\ MEM c (lh_ctors f)
    ==> lh_binders (lh_fields c)`;
  lh_check "LH_SCAN_AT" LH_SCAN_AT
    `!ds e s p q n es hits i.
    let T = lh_sort_tm lh_zero in
    lh_binders ds /\ lh_binders es /\
    lh_close es T = SND (lh_walk e s p q n [] [] (lh_close ds T)) /\
    (!u. MEM u (FST (lh_walk e s p q n [] [] (lh_close ds T))) ==> MEM u hits) /\
    i < LENGTH ds
    ==> ?t. EL i ds = lh_assume t /\
         EL i es = lh_assume (SND (lh_walk e s p q (i+n) [] [] t)) /\
         (!u. MEM u (FST (lh_walk e s p q (i+n) [] [] t)) ==> MEM u hits)`;
  lh_check "LH_SCAN_CTOR" LH_SCAN_CTOR
    `!a e s p q ren b hits.
    let ds = lh_fields a and es = lh_fields b in
    lh_expand_ctor e s p q ren a b /\ lh_binders ds /\ lh_binders es /\
    (!u. MEM u (FST (lh_walk e s p q 0 [] [] (lh_close ds (lh_sort_tm lh_zero))))
         ==> MEM u hits)
    ==> LENGTH es = LENGTH ds /\ lh_results b = lh_results a /\
        !i. i < LENGTH ds ==>
          ?t. EL i ds = lh_assume t /\
              EL i es = lh_assume (SND (lh_walk e s p q i [] [] t)) /\
              (!u. MEM u (FST (lh_walk e s p q i [] [] t)) ==> MEM u hits)`;
  lh_check "LH_ROW_SCAN" LH_ROW_SCAN
    `!e m r cap fs ks hits wide vs packs out q roots bundles i z j.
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
              (!u. MEM u (FST (lh_walk e s p q n [] [] t)) ==> MEM u hits)`;
  lh_check "LH_SPECIAL_FIELD_AT" LH_SPECIAL_FIELD_AT
    `!c ps us qs n t.
    n < LENGTH (lh_fields c) /\ EL n (lh_fields c) = lh_assume t
    ==> n < LENGTH (lh_fields (lh_special_ctor ps us qs c)) /\
        EL n (lh_fields (lh_special_ctor ps us qs c)) =
          lh_assume (lh_sub (ITER n lh_lift (lh_feed lh_var qs)) (lh_inst (lh_actuals us) t))`;
  lh_check "LH_PAIR_VISITS" LH_PAIR_VISITS
    `!e0 us r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 q0 roots0 bundles0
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
            (!u. MEM u (FST (lh_walk e s p q n [] [] t')) ==> MEM u hits)`;
  lh_check "LH_FIELDS_CLOSED" LH_FIELDS_CLOSED
    `!ds s r t.
    lh_reads s r (lh_close ds t)
    ==> lh_reads s r t /\ lh_reads s r (lh_close ds (lh_sort_tm lh_zero))`;
  lh_check "LH_FIELDS_LEVELS" LH_FIELDS_LEVELS
    `!ds m t. lh_uscope m (lh_close ds t)
    ==> lh_uscope m (lh_close ds (lh_sort_tm lh_zero))`;
  lh_check "LH_FIELD_SLOT" LH_FIELD_SLOT
    `!ds m l s r n t.
    lh_binders ds /\ lh_scope l (lh_close ds (lh_sort_tm lh_zero)) /\
    lh_uscope m (lh_close ds (lh_sort_tm lh_zero)) /\
    lh_reads s r (lh_close ds (lh_sort_tm lh_zero)) /\
    n < LENGTH ds /\ EL n ds = lh_assume t
    ==> lh_scope (n+l) t /\ lh_uscope m t /\ lh_reads s r t`;
  lh_check "LH_ROOT_FIELD_ACCESS" LH_ROOT_FIELD_ACCESS
    `!c e m r cap fs ps h f.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let T = lh_close (lh_fields c) (lh_sort_tm lh_zero) in
    lh_prepared sigs /\ lh_check_families e m r cap fs ps h /\ MEM f fs /\ MEM c (lh_ctors f)
    ==> lh_scope (LENGTH ps) T /\ lh_uscope m T /\ lh_reads (lh_vocab sigs) r T`;
  lh_check "LH_FEED_READS" LH_FEED_READS
    `!xs s r q. ALL (lh_reads s r) xs /\ (!i. lh_reads s r (q i))
    ==> !i. lh_reads s r (lh_feed q xs i)`;
  lh_check "LH_OPEN_ACCESS" LH_OPEN_ACCESS
    `!t s m r ps us qs.
    lh_scope (LENGTH qs) t /\ ALL (lh_lscope m) us /\
    ALL (lh_scoped m ps) qs /\ ALL (lh_reads s r) qs /\
    lh_reads s r (lh_inst (lh_actuals us) t)
    ==> let a = lh_open_many qs (lh_inst (lh_actuals us) t) in
        lh_scope (LENGTH ps) a /\ lh_uscope m a /\ lh_reads s r a`;
  lh_check "LH_INST_FIELD_READS" LH_INST_FIELD_READS
    `!c S r us n f.
    lh_reads S r (lh_inst (lh_actuals us) (lh_con_type n f c))
    ==> lh_reads S r (lh_inst (lh_actuals us) (lh_close (lh_fields c) (lh_sort_tm lh_zero)))`;
  lh_check "LH_SPECIAL_FIELD_ACCESS" LH_SPECIAL_FIELD_ACCESS
    `!sigs m r cap ps us qs f c.
    let T = lh_close (lh_fields (lh_special_ctor ps us qs c)) (lh_sort_tm lh_zero) in
    lh_prepared sigs /\ lh_k52 sigs m r cap ps us qs f /\
    lh_decl sigs m r cap (lh_cname c) us (lh_inst (lh_actuals us) (lh_con_type (LENGTH us) f c)) /\
    lh_tscope (LENGTH (lh_pars f)) (lh_fields c)
    ==> lh_scope (LENGTH ps) T /\ lh_uscope m T /\ lh_reads (lh_vocab sigs) r T`;
  lh_check "LH_SCANNED_ACCESS" LH_SCANNED_ACCESS
    `!l limit e m r cap fs ps h ks hits wide vs f c.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let T = lh_close (lh_fields c) (lh_sort_tm lh_zero) in
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\ lh_prepared sigs /\
    lh_check_families e m r cap fs ps h /\ lh_expansion e m r cap fs ps h ks hits wide vs /\
    MEM f (APPEND fs (lh_concat_map (lh_bundle ps) ks)) /\ MEM c (lh_ctors f)
    ==> lh_scope (LENGTH ps) T /\ lh_uscope m T /\ lh_reads (lh_vocab sigs) r T`;
  lh_check "LH_ROW_ACCESS" LH_ROW_ACCESS
    `!l limit e m r cap fs ks hits wide vs packs out q roots bundles i z j.
    let ps = lh_pars (HD fs) and sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    let ds = lh_fields (lh_row_ctor vs z) in
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\ lh_prepared sigs /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_row_at vs i z j
    ==> !n t. n < LENGTH ds /\ EL n ds = lh_assume t
        ==> lh_scope (n + LENGTH ps) t /\ lh_uscope m t /\ lh_reads (lh_vocab sigs) r t`;
  lh_check "LH_HISTORY_PAIRED_FIELDS" LH_HISTORY_PAIRED_FIELDS
    `!l0 limit0 l limit e0 us r0 cap0 fs0 ks0 hits0 wide0 vs0 packs0 out0 q0 roots0 bundles0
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
            lh_scope (n + LENGTH ps) t' /\ lh_uscope m t' /\ lh_reads (lh_vocab sigs) r t'`;;
