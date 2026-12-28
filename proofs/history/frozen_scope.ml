let LH_FROZEN_SCOPE = prove
 (`!k:num->A->bool raw next limit xs ys w m r cap wide P c ns note.
    let l = APPEND xs ys and handler = lh_with_roots k next in
    let public = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prefix_ready k raw handler limit l /\ lh_frozen_bank k v public P /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_ctor_data k y old /\ lh_prior_uses k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_agrees (lh_vocab old) v w /\ (!z. z IN lh_vocab old ==> G z = P z) /\
        (!n h vs peers rows i ls. MEM (lh_group n h vs peers rows) e /\ i < LENGTH peers
           ==> G (lh_global (EL i peers) ls) = lh_public_instructions k v public n h vs peers i ls P) /\
        lh_projection_calls k w old e m r cap N J G /\
        (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
        (!ctx d h. lh_binders ctx /\ lh_fits k w r ctx d /\ (!i. lh_admissible N (d i) (h i)) /\
            lh_peer_installed k w e m r cap ctx N J G d h
          ==> lh_watch k w e m r cap ctx N J G d h)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] in
  let k = `k:num->A->bool` and l = `APPEND xs (ys:(lh_tx#lh_item list#(lh_item list)list)list)`
  and xs = `xs:(lh_tx#lh_item list#(lh_item list)list)list`
  and old = `lh_record_run [] xs` and public = `lh_record_run [] (APPEND xs ys)`
  and e = `APPEND (lh_record_run [] xs) (lh_permit r (lh_headers m wide))`
  and y = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) xs`
  and v = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND xs ys)`
  and w = `w:lh_symbol->A list->A` and p = `P:lh_symbol->A lh_note->bool`
  and note = `note:A lh_note->bool` and limit = `limit:num` in
  let mask = list_mk_comb(`lh_role_mask (k:num->A->bool)`,[v;public])
  and proj = mk_comb(`lh_projection_tag`,public)
  and bank = list_mk_comb(`lh_public_instructions (k:num->A->bool)`,[v;public])
  and obs = `lh_overlay (P:lh_symbol->A lh_note->bool) wide (lh_global c ns) note`
  and r = `r:num->num` and m = `m:num` and cap = `cap:num` and wide = `wide:lh_family list` in
  let marked = [`c:num`;`ns:num list`;note] in
  let frozen = [k;v;public;mask;proj;`\i:num. lh_star (k:num->A->bool)`;
    mk_comb(`lh_spare`,public);bank;p] in
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_FROZEN_BANK]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF; LET_END_DEF] o
    MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_CLEARANCE)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE o CONJUNCT1 o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY] o CONJUNCT1 o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  ASSUME_TAC(SPEC_ALL LH_PREFIX_INCLUDES) THEN use (INST [limit,cap] (SPEC_ALL LH_PREFIX_ROLES)) THEN
  use (ISPECL [old;m;r;wide] LH_HEADER_STATIC) THEN
  use (ISPECL [old;wide;m;r] LH_HEADER_PERSISTENCE) THEN
  use (ISPECL [old;m;r;wide] LH_TEMPORARY_NAMES) THEN
  use (ISPECL ([p;wide] @ marked @ [old]) LH_OVERLAY_PUBLIC) THEN
  use (ISPECL ([k;v;public;p;old;e;wide] @ marked) LH_FROZEN_GROUP) THEN
  use (ISPECL (frozen @ [y;w;old;m;r;cap;wide] @ marked) LH_SCOPE_QUOTIENTS) THEN
  use (ISPECL ([k;`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
      lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;limit;l;y;w;old;m;r;cap;wide;p] @ marked)
    LH_SCOPE_PROJECTIONS) THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab (lh_record_run [] xs))
    (lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND xs ys)) w` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_AGREES]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  use (ISPECL (frozen @ [xs;limit;m;r;cap;`d:num->A`;`h:num->A lh_note->bool`;w;obs;e]) LH_SCOPE_DELTA) THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [r;`d:num->A`;`h:num->A lh_note->bool`]) THEN
  use (ISPECL [k;xs;limit;public;e;v;w;r;mask;proj;p;obs;`d:num->A`;`h:num->A lh_note->bool`] LH_SCOPE_BYTES) THEN
  use (ISPECL [old;public;e;w;v;k] LH_SCOPE_NUM_MASK) THEN
  MATCH_MP_TAC LH_SCOPE_WATCH THEN EXISTS_TAC old THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_LIVE]);;
