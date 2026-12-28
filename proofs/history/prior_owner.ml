let LH_PRIOR_OWNER = prove
 (`!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs f j.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) and ev = lh_eval k w r in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs = lh_row_range vs in
    let sys = lh_truth_rules k ev d cs rows (lh_row_index vs) result in
    let copy = \i. ~(i < LENGTH fs) and pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | lh_index_domain k w r d wide z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\ lh_ctor_data k y old /\
    lh_predicate_complete k y old /\ lh_observed_block k raw next l m r cap fs ks hits wide vs q d /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    lh_leval r h = 0 /\ MEM f gs /\ j < LENGTH wide /\ lh_address (EL j vs) = (us,qs,f) /\
    lh_indices (EL j wide) = lh_indices (lh_special ps us qs f) /\
    lh_owner_at k v r ps d gs us qs old y a
    ==> lh_prior_at sys copy (lh_catalogue_domain k w r d wide) X P (lh_catalogue_prefix e wide vs)
          (lh_call_rank l fs) j (lh_name f) us qs`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_OWNER_AT]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ks0:lh_instance list` (X_CHOOSE_THEN `hits0:lh_hit list`
    (X_CHOOSE_THEN `wide0:lh_family list` (X_CHOOSE_THEN `vs0:lh_view list`
     (X_CHOOSE_THEN `packs0:lh_pack list` (X_CHOOSE_THEN `x:num->A`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))))))) THEN
  let old = `lh_record_run [] xs` and now = `lh_record_run [] (APPEND xs (CONS a ys))` in
  let installed env th =
    if aconv (hd(snd(strip_comb(concl th)))) env then
      GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL] th
    else failwith "installation" in
  FIRST_ASSUM(STRIP_ASSUME_TAC o installed old) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_RENAMING_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:lh_instance->num->num` (X_CHOOSE_THEN `roots0:lh_family list`
    (X_CHOOSE_THEN `bundles0:(lh_family list)list` ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o installed now) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF; GSYM ALL_MEM]
    LH_EXPANSION] o check (fun th -> aconv (hd(snd(strip_comb(concl th)))) now)) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `MEM (lh_nested gs us qs) ks`) o SPEC `lh_nested gs us qs`) THEN
  REWRITE_TAC[LH_COPY_GUARDS; LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `MEM (f:lh_family) gs`) o CONJUNCT2) THEN
  let n = `LENGTH (us:lh_level list)`
  and r0 = `lh_select_levels (lh_record_run [] xs) a (MAP (lh_leval r) us)`
  and c = `lh_select_cap (lh_record_run [] xs) a` and pars = `lh_pars (HD gs)`
  and f = `f:lh_family` and gs = `gs:lh_family list` and us = `us:lh_level list`
  and qs = `qs:lh_term list` and x = `x:num->A` in
  MP_TAC(ISPECL [old;r0;c;gs;pars;`lh_height (HD gs)`;f;`r:num->num`;
    `lh_pars (HD fs)`;us;qs;`lh_height (HD fs)`] LH_OWNER_HEIGHT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ASSUME `lh_leval r (lh_height (HD fs)) = 0`] THEN DISCH_TAC] THEN
  let past = [`ks0:lh_instance list`;`hits0:lh_hit list`;`wide0:lh_family list`;
    `vs0:lh_view list`;`packs0:lh_pack list`] in
  let ren = [`q0:lh_instance->num->num`;`roots0:lh_family list`;`bundles0:(lh_family list)list`] in
  let a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let inputs = `MAP (lh_eval (k:num->A->bool) (lh_root_table k
    (lh_prefix_table k raw (lh_with_roots k next) (APPEND xs (CONS a ys)))
    (lh_record_run [] (APPEND xs (CONS a ys))) m r cap fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs)
    r d) qs` in
  FIRST_ASSUM(MP_TAC o ISPECL ([n;r0;c;gs] @ past @
    [`APPEND (lh_record_run [] xs) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`] @
    ren @ [inputs;x]) o GEN_REWRITE_RULE I [LH_PREDICATE_COMPLETE]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[LH_PREDICATE_AT; LET_DEF; LET_END_DEF] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  FIRST_ASSUM(MP_TAC o ISPECL ([`xs:(lh_tx#lh_item list#(lh_item list)list)list`;a;
      `ys:(lh_tx#lh_item list#(lh_item list)list)list`;gs;us;qs] @ past @ ren @ [x;f]) o
      GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OBSERVED_BLOCK]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_PRIOR)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `MEM (f:lh_family) gs`) o SPEC `f:lh_family`) THEN
  DISCH_THEN ACCEPT_TAC);;
