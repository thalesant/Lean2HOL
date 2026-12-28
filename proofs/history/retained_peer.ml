let LH_SINGLE_PEER_KEY = prove
 (`!limit e t m fs ks hits wide v packs n l c tys rows ns out.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e t /\
    FST t = lh_inductives m fs ks hits wide [v] packs /\
    MEM (lh_peers n l [c] tys rows) packs /\ lh_same_keys (lh_record_out e t) out /\
    MEM (lh_checked c ns) out /\ LENGTH ns = n
    ==> MEM (lh_sig c n (lh_close (FST (EL 0 tys)) (SND (EL 0 tys)))) out /\
        ?s. lh_backs e t s /\ list_of_seq s n = ns`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  let e = `e:lh_item list` and t = `t:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `[v:lh_view]`;`packs:lh_pack list`;`n:num`;`l:lh_level`;`[c:num]`;`tys:(lh_entry list#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  MP_TAC(SPECL ([e;t;`s:num->num`] @ tx) LH_BACKED_PEER_KEYS) THEN
  MP_TAC(SPECL ([`limit:num`;e;t] @ tx @ [`0`]) LH_ISSUED_PEER) THEN
  ASM_REWRITE_TAC[LENGTH;LT_0;EL;HD] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `0` o last o CONJUNCTS) THEN REWRITE_TAC[LT_0;EL;HD] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:num` o GEN_REWRITE_RULE I [LH_SAME_KEYS]) THEN
  REWRITE_TAC[LH_NAMED;LH_OUT_CONTRIBUTION;LH_CONTRIBUTION;MEM_APPEND] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (lh_checked c ns) (lh_contribution t)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_CONTRIBUTION; MEM_APPEND] THEN
    ASM_MESON_TAC[LH_PREPARED;LH_BOUND_NAMES;LH_NAMED]; ALL_TAC] THEN
  MP_TAC(SPECL [`limit:num`;e;t;`c:num`;`ns:num list`] LH_BACKING_KEY) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let LH_RETAIN_PEER_SKELETON = prove
 (`!k:num->A->bool raw next limit xs t ys m fs ks hits wide vs packs s n l peers tys rows.
    let handler = lh_block_handler k next and e = lh_record_run [] xs in
    let w = lh_prefix_table k raw handler xs in
    let after = APPEND xs [t] and all = APPEND xs (CONS t ys) in
    let pub = lh_prefix_table k raw handler after in
    let rho = lh_select_levels e t (list_of_seq s n) in
    let old = APPEND e (lh_permit rho (lh_skeleton m fs vs)) in
    lh_realized_prefix k raw handler limit all /\
    lh_step_check lh_catalog limit e t /\ lh_backs e t s /\
    FST t = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n l peers tys rows) packs /\ lh_agrees (lh_vocab e) w (next e w t)
    ==> lh_live k old pub /\
        lh_agrees (lh_vocab old) pub (lh_prefix_table k raw handler all) /\
        list_of_seq rho n = list_of_seq s n /\
        lh_pack_ok old (APPEND e (lh_permit rho (lh_headers m wide))) m rho (lh_select_cap e t)
          (lh_pars (HD fs)) (lh_height (HD fs)) wide vs (lh_peers n l peers tys rows)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and
    next = `next:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`
    and e = `lh_record_run [] xs` and w = `lh_prefix_table (k:num->A->bool) raw (lh_block_handler k next) xs`
    and t = `t:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`] in
  let peer = [`s:num->num`;`n:num`;`l:lh_level`;`peers:num list`;`tys:(lh_entry list#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_REALIZED_EARLIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REALIZED_HERE)
    o check (fun th -> rand(concl th) = `xs:(lh_tx#lh_item list#(lh_item list)list)list`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_REALIZED_PREFIX] o
    check (fun th -> rand(concl th) = `xs:(lh_tx#lh_item list#(lh_item list)list)list`)) THEN
  MP_TAC(ISPECL ([k;raw;next;`limit:num`;`xs:(lh_tx#lh_item list#(lh_item list)list)list`;t] @ tx)
    (REWRITE_RULE[LET_DEF;LET_END_DEF;GSYM (ISPECL [k;raw;next] LH_BLOCK_HANDLER_AT)]
      LH_BLOCK_FROM_PREFIXES)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o SPEC `s:num->num` o GEN_REWRITE_RULE I [LH_BLOCK_RESTORED] o el 2 o CONJUNCTS)] THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL ([e;t] @ [hd peer] @ tx @ tl peer)
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PEER_BASE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [e;t;`s:num->num`;`m:num`;`n:num`] LH_SELECT_RESTRICT) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPECL ([k;raw;next;e;w;t] @ tx @ peer)
    (REWRITE_RULE[LET_DEF;LET_END_DEF;GSYM (ISPECL [k;raw;next] LH_BLOCK_HANDLER_AT)]
      LH_PEER_PUBLICATION)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS)] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_PREFIX_TABLE]) THEN
    ASM_REWRITE_TAC[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_BUILD]; ALL_TAC] THEN
  let pub = `lh_prefix_table (k:num->A->bool) raw (lh_block_handler k next) (APPEND xs [t])`
  and final = `lh_prefix_table (k:num->A->bool) raw (lh_block_handler k next) (APPEND xs (CONS t ys))` in
  MP_TAC(ISPECL ([e;t;`lh_select_levels (lh_record_run [] xs) t (list_of_seq s n)`] @
    tx @ tl peer @ [pub;final]) (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PACK_AGREEMENT)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC); MESON_TAC[]] THEN
  MP_TAC(ISPECL [k;raw;`lh_block_handler (k:num->A->bool) next`;`limit:num`;
      `APPEND xs [t:lh_tx#lh_item list#(lh_item list)list]`;`ys:(lh_tx#lh_item list#(lh_item list)list)list`]
    LH_READY_PREFIX) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;LH_PROGRAM_APPEND; LH_RECORD_RUN] THEN
  ASM_MESON_TAC[LH_REALIZED_PREFIX]);;
