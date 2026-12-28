let LH_RESIDUAL_ACTIONS = prove
 (`!k:num->A->bool raw next limit xs ys w m r cap wide P c ns note.
    let l = APPEND xs ys and handler = lh_with_roots k next in
    let public = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prefix_ready k raw handler limit l /\ lh_frozen_bank k v public P /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\ lh_ctor_data k v public /\
    lh_ctor_data k y old /\ lh_prior_uses k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_projection_calls k w old e m r cap N J G /\
        (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
        (!ctx d. lh_fits k w r ctx d ==> lh_site_responses k w old e m r cap ctx N J G d) /\
        (!ctx d h. lh_binders ctx /\ lh_fits k w r ctx d /\ (!i. lh_admissible N (d i) (h i))
          ==> lh_watch k w e m r cap ctx N J G d h)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] in
  let k = `k:num->A->bool` and xs = `xs:(lh_tx#lh_item list#(lh_item list)list)list`
  and ys = `ys:(lh_tx#lh_item list#(lh_item list)list)list`
  and old = `lh_record_run [] xs` and public = `lh_record_run [] (APPEND xs ys)`
  and e = `APPEND (lh_record_run [] xs) (lh_permit r (lh_headers m wide))`
  and v = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND xs ys)`
  and bank = `P:lh_symbol->A lh_note->bool` and wide = `wide:lh_family list`
  and temp = `lh_overlay (P:lh_symbol->A lh_note->bool) wide (lh_global c ns) note`
  and note = `note:A lh_note->bool` in
  let mask = list_mk_comb(`lh_role_mask (k:num->A->bool)`,[v;public]) in
  use (SPEC_ALL LH_FROZEN_SCOPE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE o CONJUNCT1 o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_FROZEN_BANK]) THEN
  ASSUME_TAC(SPEC_ALL LH_PREFIX_INCLUDES) THEN
  use (ISPECL [public;old;wide;bank;mask;`c:num`;`ns:num list`;note] LH_BUILDER_OVERLAY) THEN
  use (ISPECL [old;`m:num`;`r:num->num`;wide] LH_HEADER_STATIC) THEN
  SUBGOAL_THEN `lh_dispatch_tables (k:num->A->bool) raw next limit xs ys w
      (APPEND (lh_record_run [] xs) (lh_permit r (lh_headers m wide)))` ASSUME_TAC THENL
   [REWRITE_TAC[LH_DISPATCH_TABLES;LET_DEF;LET_END_DEF] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  use (ISPECL [k;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `limit:num`;xs;ys;`w:lh_symbol->A list->A`;e;`m:num`;`r:num->num`;`cap:num`;`ctx:lh_entry list`;
    `d:num->A`;bank;temp] LH_HISTORY_SITE_RESPONSES) THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN FIRST_ASSUM MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC LH_RESPONSE_PEERS THEN EXISTS_TAC old THEN ASM_REWRITE_TAC[]);;
