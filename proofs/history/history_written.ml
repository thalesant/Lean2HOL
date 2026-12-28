let LH_HISTORY_WRITTEN = prove
 (`!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD gs) in
    let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\ lh_ctor_data k y old /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
    list_of_seq r0 n = MAP (lh_leval r) us /\
    lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i)
    ==> !p z fields b.
        z IN lh_row_range vs0 /\ lh_written_at k u0 r0 x wide0 vs0 p z fields /\
        ~(b < LENGTH fs) /\ lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs0 (FST p)))
        ==> b < LENGTH wide /\ lh_row_at vs0 (FST p) z (lh_row_tag vs0 z) /\
            ?z'. z' IN lh_row_range vs /\ lh_row_at vs b z' (lh_row_tag vs0 z) /\
               lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
               lh_written_at k u r d wide vs (b,SND p) z' fields`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A`
  and next = `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
        lh_symbol->A list->A` and limit = `limit:num` in
  let xs = `xs:(lh_tx#lh_item list#(lh_item list)list)list`
  and a = `a:lh_tx#lh_item list#(lh_item list)list`
  and ys = `ys:(lh_tx#lh_item list#(lh_item list)list)list`
  and l = `APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys)` in
  let e = `lh_record_run [] (APPEND xs (CONS a ys))`
  and w = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND xs (CONS a ys))`
  and ps = `lh_pars (HD fs)` in
  let args = [`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;
    `packs:lh_pack list`;`out:lh_item list`] in
  let rest = [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let prev = [`gs:lh_family list`;`ks0:lh_instance list`;`hits0:lh_hit list`;`wide0:lh_family list`;
    `vs0:lh_view list`;`packs0:lh_pack list`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL ([k;raw;`lh_with_roots (k:num->A->bool) next`;limit;l] @ args @ rest @
    [`zs:A list`;`d:num->A`]) LH_READ_CURRENT) THEN
  use (ISPECL ([k;w;e] @ args @ [`gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`])
      LH_CURRENT_COPY_CONTEXT) THEN
  let v = `lh_root_table (k:num->A->bool)
    (lh_prefix_table k raw (lh_with_roots k next) (APPEND xs (CONS a ys)))
    (lh_record_run [] (APPEND xs (CONS a ys))) m r cap fs wide (lh_pars (HD fs))
    (lh_height (HD fs)) vs` in
  use (ISPECL ([k;raw;next;limit;xs;a;ys] @ prev @
    [`q0:lh_instance->num->num`;`roots0:lh_family list`;`bundles0:(lh_family list)list`;
       v;`APPEND (lh_record_run [] (APPEND xs (CONS a ys))) (lh_permit r (lh_headers m fs))`;
       `m:num`;`r:num->num`;`cap:num`;ps;`us:lh_level list`;`qs:lh_term list`;`d:num->A`;`x:num->A`])
       LH_READ_PAST) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAIR_INSTALLATIONS) THEN
  MAP_EVERY EXISTS_TAC [k;v;`r:num->num`;`d:num->A`;`x:num->A`;`lh_record_run [] xs`;
    `lh_select_levels (lh_record_run [] xs) a (MAP (lh_leval r) us)`;
    `lh_select_cap (lh_record_run [] xs) a`;`gs:lh_family list`;`ks0:lh_instance list`;
    `hits0:lh_hit list`;`wide0:lh_family list`;`packs0:lh_pack list`;
    `APPEND (lh_record_run [] xs) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`;
    `m:num`;`cap:num`;`ks:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[ETA_AX; LH_WRITTEN_PREFIX] THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[LH_LIVE; LH_PREPARED]);;
