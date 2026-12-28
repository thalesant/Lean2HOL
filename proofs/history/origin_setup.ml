let LH_ORIGIN_SETUP = prove
 (`!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x f i z g N J G K H label.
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
    lh_agrees (lh_vocab exp0) u0 z /\
    lh_joint_watch k z u x r d old n r0 c gs wide0 e m cap fs ks wide q B i g N J G K H label
    ==> lh_origin_tables k z u x r d (lh_feed lh_var qs) (lh_actuals us)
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
  in
  use (ISPECL current LH_ORIGIN_ACCESS) THEN
  use (ISPECL ([k;w] @ args) LH_COMPARISON_LIVE) THEN
  use (ISPECL ([k;w] @ take 11 args @ [`gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`])
    LH_CURRENT_COPY_CONTEXT) THEN
  FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `MEM (f:lh_family) gs`) o SPEC `f:lh_family`) THEN
  let start = [k;`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;`limit:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`] in
  use (ISPECL (start @ take 6 (drop 4 prev) @ [u;sigs;`m:num`;`r:num->num`;`cap:num`;
    `lh_pars (HD fs)`;`us:lh_level list`;`qs:lh_term list`]) LH_HISTORY_ROOT) THEN

  let l = `APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys)`
  and G = `G:lh_symbol->A lh_note->bool` and H = `H:lh_symbol->A lh_note->bool` in
  use (ISPECL ([k;y] @ prev) LH_COMPARISON_LIVE) THEN
  use (ISPECL ([k;y] @ prev @ [past;`x:num->A`;`z:lh_symbol->A list->A`]) LH_REBASED_HITS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_JOINT_WATCH]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_EARLIER_OBSERVER]) THEN
  use (ISPECL ([G;old;n;r0;`gs:lh_family list`;`lh_pars (HD gs)`] @ take 3 (drop 5 prev) @ drop 11 prev)
    LH_EARLIER_SCAN_HEADS) THEN
  use (ISPECL ([H;l;`limit:num`] @ args @ [`i:num`]) LH_LATER_SCAN_HEADS) THEN
  use (ISPECL (current @ [`N:A->bool`;`K:num->num`;H;`label:num->num`;`i:num`;l;`limit:num`])
     LH_INSTALLED_SELECTED_HEADS) THEN
  FIRST_ASSUM(fun th -> let t = MATCH_MP LH_BLOCK_CONTEXT th in
    if aconv (hd(snd(strip_comb(concl t)))) e then
      STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL] th)
    else failwith "current") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES] o check
    (fun th -> aconv (List.nth (snd(strip_comb(concl th))) 4) `wide:lh_family list`)) THEN
  use (ISPECL ([k;v;u;e;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`lh_pars (HD fs)`] @
    take 3 (drop 5 args) @ drop 11 args @ [`us:lh_level list`;`qs:lh_term list`;`f:lh_family`;
    `x:num->A`;`d:num->A`;`N:A->bool`;`K:num->num`;H]) LH_ORIGIN_PARAMETERS) THEN
  FIRST_ASSUM(fun th -> use (SPECL [`zs:A list`;`d:num->A`] th)) THEN
  REWRITE_TAC[LH_ORIGIN_TABLES; LET_DEF; LET_END_DEF; LH_SCAN_OBSERVERS] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`gs:lh_family list`;`lh_pars (HD gs)`;`ks0:lh_instance list`] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]);
    MAP_EVERY EXISTS_TAC [`fs:lh_family list`;`lh_pars (HD fs)`;`ks:lh_instance list`] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]);
    ASM_REWRITE_TAC[LH_ARGUMENT_KEY];
    POP_ASSUM_LIST(fun ths -> MAP_EVERY ASSUME_TAC
      (filter (fun th -> is_const(fst(strip_comb(concl th))) &&
          fst(dest_const(fst(strip_comb(concl th)))) = "lh_agrees") ths)) THEN
    ASM_MESON_TAC[LH_AGREES];
    SUBGOAL_THEN `LENGTH (qs:lh_term list) = LENGTH (lh_pars (HD gs))` (fun th -> REWRITE_TAC[GSYM th]) THENL
     [FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[LENGTH_MAP] o CONJUNCT1 o MATCH_MP LH_WALK_STACK);
      FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL ([e;old;`us:lh_level list`;`qs:lh_term list`] @ drop 2 prev @ drop 1 args @
      [`j:num`;`i:num`]) LH_MATCHED_INDEX_COUNT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREPARED]);
        MATCH_ACCEPT_TAC LH_WRITTEN_PREFIX; ASM_ARITH_TAC; CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC];
      MESON_TAC[]]]);;
