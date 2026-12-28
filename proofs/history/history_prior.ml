let LH_HISTORY_PRIOR = prove
 (`!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x f j.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD gs) in
    let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) and ev0 = lh_eval k y r0 in
    let pick0 = lh_pick_row old exp0 n r0 c wide0 pars (lh_height (HD gs)) vs0 in
    let rows0 = FST o lh_at_row vs0 pick0 and result0 = SND o lh_at_row vs0 pick0 in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) and ev = lh_eval k w r in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs0 = lh_row_range vs0 and cs = lh_row_range vs in
    let prev = lh_truth_rules k ev0 x cs0 rows0 (lh_row_index vs0) result0 in
    let sys = lh_truth_rules k ev d cs rows (lh_row_index vs) result in
    let C0 = lh_written_at k u0 r0 x wide0 vs0 and C = lh_written_at k u r d wide vs in
    let copy = \i. ~(i < LENGTH fs) and pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | lh_index_domain k w r d wide z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    let s = lh_feed lh_var qs and rho = lh_actuals us in
    let names = lh_call_mask l fs (lh_name f) in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\ lh_ctor_data k y old /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
    list_of_seq r0 n = MAP (lh_leval r) us /\
    lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i) /\
    lh_leval r h = 0 /\ (!j. j IN cs0 ==> lh_layout k ev0 (SUC c) x (rows0 j)) /\
    lh_predicate_presentation k ev0 x cs0 rows0 (lh_row_index vs0) result0 (lh_generated prev) C0 /\
    MEM f gs /\ j < LENGTH wide /\ lh_address (EL j vs) = (us,qs,f) /\
    lh_indices (EL j wide) = lh_indices (lh_special ps us qs f) /\
    (!js. lh_index_spine k (lh_eval k v r) d (lh_indices (lh_special ps us qs f)) js <=>
          lh_index_spine k (lh_eval k y r0) x (lh_indices f) js) /\
    lh_leval r0 (lh_height (HD gs)) = 0 /\
    lh_observed_copies k u0 u x r d s rho old n r0 c gs hits0 wide0 vs0 q0
        e m cap fs hits wide vs q names
    ==> lh_prior_at sys copy (lh_catalogue_domain k w r d wide) X P (lh_catalogue_prefix e wide vs)
          (lh_call_rank l fs) j (lh_name f) us qs`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE o CONJUNCT1 o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(fun th -> let _ = MATCH_MP LH_READY_PREFIX th in
    STRIP_ASSUME_TAC(MATCH_MP LH_READY_LIVE th) THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [LH_PREFIX_READY] th)) THEN
  let k = `k:num->A->bool` and e = `lh_record_run [] (APPEND xs (CONS a ys))`
  and old = `lh_record_run [] xs`
  and n = `LENGTH (us:lh_level list)` and c = `lh_select_cap (lh_record_run [] xs) a`
  and w = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND xs (CONS a ys))`
  and y = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) xs`
  and r0 = `lh_select_levels (lh_record_run [] xs) a (MAP (lh_leval r) us)` in
  let v = `lh_root_table (k:num->A->bool)
    (lh_prefix_table k raw (lh_with_roots k next) (APPEND xs (CONS a ys)))
    (lh_record_run [] (APPEND xs (CONS a ys))) m r cap fs wide (lh_pars (HD fs))
    (lh_height (HD fs)) vs` in
  let past = list_mk_comb (`MAP:(lh_term->A)->lh_term list->A list`,
    [list_mk_comb(`lh_eval (k:num->A->bool)`,[v;`r:num->num`;`d:num->A`]);`qs:lh_term list`]) in
  let args = [e;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let prev = [old;n;r0;c;`gs:lh_family list`;`ks0:lh_instance list`;`hits0:lh_hit list`;
     `wide0:lh_family list`;`vs0:lh_view list`;`packs0:lh_pack list`;
     `APPEND (lh_record_run [] xs) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`;
     `q0:lh_instance->num->num`;`roots0:lh_family list`;`bundles0:(lh_family list)list`] in
  let current = [k;w] @ args @ [`zs:A list`;`d:num->A`] in
  let take i l = fst(chop_list i l) and drop i l = snd(chop_list i l) in
  let u = list_mk_comb(`lh_comparison_table (k:num->A->bool)`,
    [w;e;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`wide:lh_family list`;
     `lh_pars (HD fs)`;`lh_height (HD fs)`;`vs:lh_view list`;`ks:lh_instance list`;
     `q:lh_instance->num->num`]) in
  let sigs = `APPEND (lh_record_run [] (APPEND xs (CONS a ys))) (lh_permit r (lh_headers m fs))`
  and names = `lh_call_mask (APPEND xs (CONS a ys)) fs (lh_name f)` in
  use (ISPECL current LH_ORIGIN_ACCESS) THEN
  use (ISPECL ([k;w] @ args) LH_COMPARISON_LIVE) THEN
  use (ISPECL ([k;w] @ take 11 args @ [`gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`])
    LH_CURRENT_COPY_CONTEXT) THEN
  FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `MEM (f:lh_family) gs`) o SPEC `f:lh_family`) THEN
  use (ISPECL [k;v;u;sigs;`m:num`;`r:num->num`;`cap:num`;`lh_pars (HD fs)`;`us:lh_level list`;
    `qs:lh_term list`;`f:lh_family`;`d:num->A`] LH_K52_ARGUMENTS) THEN
  let start = [k;`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;`limit:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`] in
  use (ISPECL (start @ take 6 (drop 4 prev) @ [u;sigs;`m:num`;`r:num->num`;`cap:num`;
    `lh_pars (HD fs)`;`us:lh_level list`;`qs:lh_term list`]) LH_HISTORY_ROOT) THEN
  FIRST_ASSUM(fun th -> let t = MATCH_MP LH_BLOCK_CONTEXT th in
    if aconv (hd(snd(strip_comb(concl t)))) e then
      STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL] th)
    else failwith "current") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES] o check
    (fun th -> aconv (List.nth (snd(strip_comb(concl th))) 4) `fs:lh_family list`)) THEN
  use (ISPECL (drop 4 start @ [`limit:num`;n] @ take 6 (drop 4 prev) @ [`f:lh_family`;`fs:lh_family list`])
    LH_CALL_RANK_CUT) THEN
  use (INST [names,`names:num list`] (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_REPLAY_ORIGINS))) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_LINK_PRIOR) THEN
  MAP_EVERY EXISTS_TAC ([k;y] @ take 11 prev @
     [past;`x:num->A`;u;`r:num->num`;`d:num->A`;names;`vs:lh_view list`]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY REFL_TAC THENL
   [UNDISCH_TAC `lh_address (EL j vs) = (us,qs,f)` THEN
    REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_CATALOGUE_PREFIX; LH_CATALOGUE_CALL];
    MP_TAC(ISPECL [k;w;v;e;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
      `lh_pars (HD fs)`;`lh_height (HD fs)`;`j:num`;`f:lh_family`;`us:lh_level list`;
      `qs:lh_term list`;y;r0;`x:num->A`;`d:num->A`] LH_COPIED_DOMAIN) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;
