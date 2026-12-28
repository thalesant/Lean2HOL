let LH_OBSERVER_BLOCK = prove
 (`!old m r cap fs ks hits wide vs packs out e.
     lh_install old m r cap fs ks hits wide vs packs out /\ lh_includes out e
     ==> lh_includes old e /\ (?nr. MEM (lh_block m fs nr) e)`,
  REWRITE_TAC[LH_INSTALL; LET_DEF; LET_END_DEF; LH_INCLUDES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[MEM_APPEND; MEM]);;

let LH_OBSERVED_TARGET = prove
 (`!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x f i.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD gs) in
    let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) in
    let B = lh_catalogue_prefix e wide vs i and names = lh_call_mask l fs (lh_name f) in
    lh_prefix_ready k raw handler limit l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
    list_of_seq r0 n = MAP (lh_leval r) us /\
    lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i) /\
    MEM f gs /\ i < LENGTH wide /\ ~(i < LENGTH fs) /\ ~lh_from_args names (lh_feed lh_var qs) B /\
    lh_comparison_watches k u0 u x r d old n r0 c gs wide0 e m cap fs wide B i
    ==> ?z g N J G K H label.
       lh_agrees (lh_vocab exp0) u0 z /\
       lh_origin_tables k z u x r d (lh_feed lh_var qs) (lh_actuals us)
         old n r0 c gs hits0 wide0 vs0 q0 e m cap fs hits wide vs q names i g N J G K H label`,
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
  let args = [e;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let prev = [old;n;r0;c;`gs:lh_family list`;`ks0:lh_instance list`;`hits0:lh_hit list`;
     `wide0:lh_family list`;`vs0:lh_view list`;`packs0:lh_pack list`;
     `APPEND (lh_record_run [] xs) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`;
     `q0:lh_instance->num->num`;`roots0:lh_family list`;`bundles0:(lh_family list)list`] in
  let take i l = fst(chop_list i l) and drop i l = snd(chop_list i l) in
  let table w args = list_mk_comb(`lh_comparison_table (k:num->A->bool)`,
    [w] @ take 4 args @ [List.nth args 4;List.nth args 7;
      mk_comb(`lh_pars`,mk_comb(`HD:lh_family list->lh_family`,List.nth args 4));
      mk_comb(`lh_height`,mk_comb(`HD:lh_family list->lh_family`,List.nth args 4));
      List.nth args 8;List.nth args 5;List.nth args 11]) in
  let u0 = table y prev and u = table w args in
  use (ISPECL ([k;y] @ prev) LH_COMPARISON_LIVE) THEN
  let left = take 8 prev @ drop 11 prev and right = take 2 args @ drop 3 (take 8 args) @ drop 11 args in
  let B = `lh_catalogue_prefix (lh_record_run [] (APPEND xs (CONS a ys))) wide vs i` in
  MP_TAC(ISPECL ([k;u0;u;`x:num->A`;`r:num->num`;`d:num->A`] @ left @ right @ [B;`i:num`])
     (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_COMPARISON_PAIR)) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC_ALL LH_WRITTEN_PREFIX) THEN DISCH_TAC THEN
    use (ISPECL (take 11 prev @ [e]) LH_OBSERVER_BLOCK) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE])) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES] o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL])) THEN
    ASM_MESON_TAC[];
    DISCH_THEN(fun th ->
      let vars,_ = strip_exists(concl th) in
      STRIP_ASSUME_TAC th THEN
      MAP_EVERY EXISTS_TAC vars THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ORIGIN_SETUP)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC])]);;
