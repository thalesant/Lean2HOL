(* One pair of installed systems. The observers are indexed only by
   the copied target. The row comparison takes the actual field list
   of the given earlier witness. *)
let LH_EXPANDED_ORIGINS = prove
 (`!k:num->A->bool v0 x r d qs us xs ys limit limit0 e r0 cap fs ks hits wide vs packs out q roots bundles
       nr names y past l a m1 cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 q1 roots1 bundles1 args X P l1.
    let now = lh_record_run [] (APPEND xs ys) and m = LENGTH us in
    let s = lh_feed lh_var qs and rho = lh_actuals us in
    let ps = lh_pars (HD fs) and ps1 = lh_pars (HD fs1) in
    let h = lh_height (HD fs) and h1 = lh_height (HD fs1) in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let sigs1 = APPEND now (lh_permit r (lh_headers m1 fs1)) in
    let exp = APPEND e (lh_permit r0 (lh_headers m wide)) in
    let exp1 = APPEND now (lh_permit r (lh_headers m1 wide1)) in
    let v = lh_comparison_table k a now m1 r cap1 fs1 wide1 ps1 h1 vs1 ks1 q1 in
    let pick = lh_pick_row e exp m r0 cap wide ps h vs in
    let pick1 = lh_pick_row now exp1 m1 r cap1 wide1 ps1 h1 vs1 in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let rows1 = FST o lh_at_row vs1 pick1 and result1 = SND o lh_at_row vs1 pick1 in
    let ev = lh_eval k y r0 and ev1 = lh_eval k a r in
    let cs = lh_row_range vs and cs1 = lh_row_range vs1 in
    let owner = lh_row_index vs and owner1 = lh_row_index vs1 in
    let old = lh_truth_rules k ev x cs rows owner result in
    let sys = lh_truth_rules k ev1 d cs1 rows1 owner1 result1 in
    let C = lh_written_at k v0 r0 x wide vs and C1 = lh_written_at k v r d wide1 vs1 in
    let prefix = lh_catalogue_prefix now wide1 vs1 and copy = \i. ~(i < LENGTH fs1) in
    let W = \i. lh_inst rho (lh_catalogue_call vs i) in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_program lh_catalog limit0 [] xs /\ lh_prepared e /\ lh_prepared sigs /\
    MEM (lh_block m fs nr) now /\ lh_indexed e /\ lh_prepared sigs1 /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < LENGTH ps /\
    lh_prepared exp /\ lh_agrees (lh_vocab e) y v0 /\
    lh_walk_fields k y r0 (\j. lh_star k) ps past x /\
    oc_sizes k /\ lh_live k now a /\ lh_indexed now /\
    lh_install now m1 r cap1 fs1 ks1 hits1 wide1 vs1 packs1 out1 /\
    lh_renaming now m1 fs1 ps1 ks1 hits1 wide1 q1 roots1 bundles1 /\
    lh_walk_fields k a r (\j. lh_star k) ps1 args d /\
    0 < l /\ (!j. j IN cs ==> lh_layout k ev l x (rows j)) /\
    lh_predicate_presentation k ev x cs rows owner result (lh_generated old) C /\
    0 < l1 /\ (!j. j IN cs1 ==> lh_layout k ev1 l1 d (rows1 j)) /\
    lh_predicate_presentation k ev1 d cs1 rows1 owner1 result1 (lh_mix copy X P) C1 /\
    (!p z fields b.
       z IN cs /\ C p z fields /\ copy b /\ prefix b = lh_sub s (W (FST p))
       ==> b < LENGTH wide1 /\ lh_row_at vs (FST p) z (lh_row_tag vs z) /\
           ?z'. z' IN cs1 /\ lh_row_at vs1 b z' (lh_row_tag vs z) /\
             lh_row_ctor vs1 z' = lh_special_ctor ps1 us qs (lh_row_ctor vs z) /\
             C1 (b,SND p) z' fields) /\
    lh_observed_copies k v0 v x r d s rho e m r0 cap fs hits wide vs q
        now m1 cap1 fs1 hits1 wide1 vs1 q1 names
    ==> lh_replay_origins sys copy X P prefix names s W old`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let k = `k:num->A->bool` and m = `LENGTH (us:lh_level list)` and now = `lh_record_run [] (APPEND xs ys)`
  and ev = `lh_eval (k:num->A->bool) y r0` and ev1 = `lh_eval (k:num->A->bool) a r` in
  let pick = `lh_pick_row e (APPEND e (lh_permit r0 (lh_headers (LENGTH (us:lh_level list)) wide)))
      (LENGTH us) r0 cap wide (lh_pars (HD fs)) (lh_height (HD fs)) vs`
  and pick1 = `lh_pick_row (lh_record_run [] (APPEND xs ys))
      (APPEND (lh_record_run [] (APPEND xs ys)) (lh_permit r (lh_headers m1 wide1)))
      m1 r cap1 wide1 (lh_pars (HD fs1)) (lh_height (HD fs1)) vs1` in
  let data v p = [mk_comb(`lh_row_range`,v);
      subst [p,`pick:num->num->lh_slot list#lh_term list`;v,`vs:lh_view list`]
       `FST o lh_at_row vs pick`;mk_comb(`lh_row_index`,v);
      subst [p,`pick:num->num->lh_slot list#lh_term list`;v,`vs:lh_view list`]
       `SND o lh_at_row vs pick`] in
  let prior = data `vs:lh_view list` pick and fresh = data `vs1:lh_view list` pick1 in
  let C = `lh_written_at (k:num->A->bool) v0 r0 x wide vs`
  and C1 = `lh_written_at (k:num->A->bool)
    (lh_comparison_table k a (lh_record_run [] (APPEND xs ys)) m1 r cap1 fs1 wide1
        (lh_pars (HD fs1)) (lh_height (HD fs1)) vs1 ks1 q1) r d wide1 vs1`
  and copy = `\i. ~(i < LENGTH (fs1:lh_family list))`
  and prefix = `lh_catalogue_prefix (lh_record_run [] (APPEND xs ys)) wide1 vs1`
  and s = `lh_feed lh_var qs` and rho = `lh_actuals us` in
  let earlier = [k;ev;`x:num->A`] @ prior and later = [ev1;`d:num->A`] @ fresh in
  let old = list_mk_comb (`lh_truth_rules (k:num->A->bool)`,tl earlier) in
  MP_TAC(ISPECL (earlier @ [C;`l:num`] @ later @ [C1;`l1:num`;copy;`X:num#A list->bool`;
    `P:num#A list->bool`;prefix;`names:num list`;s;`\i. lh_inst (lh_actuals us) (lh_catalogue_call vs i)`])
    LH_MATCHED_ORIGINS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC [`witness:A`;`b:num`;`fields:A list`] THEN STRIP_TAC THEN
  let p = mk_comb(mk_comb(`lh_out:(num,A,A list,A)lh_system->A->num#A list`,old),`witness:A`)
  and z0 = `lh_row_number (k:num->A->bool) witness` in
  FIRST_ASSUM(MP_TAC o ISPECL [p;z0;`fields:A list`;`b:num`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z:num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))] THEN
  EXISTS_TAC `z:num` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  let p1 = mk_pair(`b:num`,mk_comb(`SND:num#A list->A list`,p)) in
  let zfields = `lh_fields (EL (lh_row_tag vs (lh_row_number (k:num->A->bool) witness))
    (lh_ctors (EL (lh_row_index vs (lh_row_number k witness)) wide)))` in
  let shape = subst [pick1,`pick1:num->num->lh_slot list#lh_term list`]
    `lh_field_tuple (k:num->A->bool) ((FST o lh_at_row vs1 pick1) z) fields` in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] in
  let prev = [m;`r0:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let extra = [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let cur = [now;`m1:num`;`r:num->num`;`cap1:num`;`fs1:lh_family list`;`ks1:lh_instance list`;
    `hits1:lh_hit list`;`wide1:lh_family list`;`vs1:lh_view list`;`packs1:lh_pack list`;`out1:lh_item list`;
    `q1:lh_instance->num->num`;`roots1:lh_family list`;`bundles1:(lh_family list)list`] in
  use (ISPECL ([k;`e:lh_item list`] @ prev @ [`v0:lh_symbol->A list->A`;`x:num->A`;`fields:A list`;
    `y:lh_symbol->A list->A`;`past:A list`;`witness:A`;`l:num`;p]) LH_PERSISTENT_RETURN) THEN
  use (ISPECL ([`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`limit0:num`;
      `APPEND xs (ys:(lh_tx#lh_item list#(lh_item list)list)list)`;`limit:num`;
      `e:lh_item list`;`us:lh_level list`] @ tl prev @ extra @ cur @
      [`qs:lh_term list`;mk_comb(`FST:num#A list->num`,p);z0;`b:num`;`z:num`;
       `lh_row_tag vs (lh_row_number (k:num->A->bool) witness)`]) LH_ROW_TWINS) THEN
  FIRST_ASSUM(fun th -> let a = SPEC `z:num` (GEN_REWRITE_RULE I [LH_PREDICATE_PRESENTATION] th) in
    if aconv (fst(dest_imp(concl a))) `z IN lh_row_range vs1` then MP_TAC a else failwith "later") THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o SPECL [p1;`fields:A list`] o CONJUNCT1)] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(INST ([s,`s:num->lh_term`;rho,`rho:num->lh_level`;m,`m:num`;
      zfields,`zs:lh_entry list`;p1,`p:num#A list`;shape,`shape:A`] @
      zip prior [`coords:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`])
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROW_ORIGINS))) THEN
  REWRITE_TAC[o_THM] THEN RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
