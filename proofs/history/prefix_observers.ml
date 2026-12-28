let LH_PREFIX_OBSERVER = prove
 (`!k:num->A->bool raw next limit xs ys w m r cap wide P g note ps base.
    let l = APPEND xs ys and handler = lh_with_roots k next in
    let public = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    let G = lh_overlay P wide (lh_global g []) note in
    lh_prefix_ready k raw handler limit l /\ lh_frozen_bank k v public P /\
    lh_fresh old (lh_names wide) /\ ~lh_named old g /\ ~lh_named e g /\ lh_ctor_data k v public /\
    lh_ctor_data k y old /\ lh_prior_uses k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_earlier_observer k w old m r cap N J G wide ps base g`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`g:num`,`c:num`;`[]:num list`,`ns:num list`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_RESIDUAL_ACTIONS))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE o CONJUNCT1 o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LH_PUBLIC_NOTES] o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF;LET_END_DEF] LH_FROZEN_BANK]) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WATCH_EARLIER) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[LH_PAINT_FRAME] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_MARKED_RECURSOR THEN
    MAP_EVERY EXISTS_TAC [`lh_record_run [] xs`;`APPEND (lh_record_run [] xs) (lh_permit r (lh_headers m wide))`;
      `m:num`;`cap:num`;`ctx:lh_entry list`;`base:num->A`;`p:lh_goal->bool`;`t:lh_term`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SIMP_TAC[]]);;

let LH_PREFIX_SELECTION = prove
 (`!k:num->A->bool raw next limit l w m r cap wide P ps label i.
    let handler = lh_with_roots k next and public = lh_record_run [] l in
    let v = lh_prefix_table k raw handler l in
    let e = APPEND public (lh_permit r (lh_headers m wide)) in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    let key = lh_global (lh_name (EL i wide)) (list_of_seq r m) in
    let note = lh_header_mark k N (label i) (w key []) (LENGTH (lh_indices (EL i wide))) (LENGTH ps) in
    let H = lh_overlay P wide key note in
    lh_prefix_ready k raw handler limit l /\ lh_frozen_bank k v public P /\
    lh_fresh public (lh_names wide) /\ i < LENGTH wide /\ lh_ctor_data k v public /\
    lh_prior_uses k v public /\ lh_agrees (lh_vocab public) v w /\ lh_live k e w
    ==> lh_selected_scope k w e m r cap wide ps N J H label i`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~lh_named (lh_record_run [] l) (lh_name (EL i wide))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_NAMED;LH_FRESH; LH_NAMES; MEM_APPEND; MEM_MAP; MEM_EL]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WATCH_SELECTED) THEN
  let note = `lh_header_mark (k:num->A->bool)
    (lh_role_mask k (lh_prefix_table k raw (lh_with_roots k next) l) (lh_record_run [] l))
    ((label:num->num) i) ((w:lh_symbol->A list->A)
      (lh_global (lh_name (EL i wide)) (list_of_seq r m)) [])
    (LENGTH (lh_indices (EL i wide))) (LENGTH (ps:lh_entry list))` in
  MP_TAC(INST [`l:(lh_tx#lh_item list#(lh_item list)list)list`,`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `[]:(lh_tx#lh_item list#(lh_item list)list)list`,`ys:(lh_tx#lh_item list#(lh_item list)list)list`;
    `lh_name (EL i wide)`,`c:num`;`list_of_seq (r:num->num) m`,`ns:num list`;note,`note:A lh_note->bool`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_RESIDUAL_ACTIONS))) THEN
  REWRITE_TAC[APPEND_NIL] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LH_ADMISSIBLE]);;

let LH_COMMON_OBSERVERS = prove
 (`!k:num->A->bool raw next limit xs ys P u0 u x r d n r0 c gs wide0 m cap fs wide B i.
    let l = APPEND xs ys and handler = lh_with_roots k next in
    let old = lh_record_run [] xs and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler xs and v = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_frozen_bank k v e P /\
    lh_ctor_data k y old /\ lh_prior_uses k y old /\ lh_ctor_data k v e /\ lh_prior_uses k v e /\
    lh_fresh old (lh_names wide0) /\ lh_agrees (lh_vocab old) y u0 /\
    lh_live k (APPEND old (lh_permit r0 (lh_headers n wide0))) u0 /\
    lh_fresh e (lh_names wide) /\ lh_agrees (lh_vocab e) v u /\
    lh_live k (APPEND e (lh_permit r (lh_headers m wide))) u /\ i < LENGTH wide
    ==> lh_comparison_watches k u0 u x r d old n r0 c gs wide0 e m cap fs wide B i`,
  REWRITE_TAC[LH_COMPARISON_WATCHES; LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool`
  and limit = `limit:num` and bank = `P:lh_symbol->A lh_note->bool`
  and old = `lh_record_run [] xs` and e = `lh_record_run [] (APPEND xs ys)`
  and v = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND xs ys)`
  and y = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) xs` in
  MP_TAC(ISPECL [k;y;`u0:lh_symbol->A list->A`;old;`n:num`;`r0:num->num`;`wide0:lh_family list`;
    `lh_eval (k:num->A->bool) u r d B`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_GHOST_ACCESS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [bank;list_mk_comb(`lh_role_mask (k:num->A->bool)`,[v;e]);
    mk_comb(`lh_projection_tag`,e);`I:num->num`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_FROZEN_BANK];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PREFIX_OBSERVER) THEN
    EXISTS_TAC limit THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PREFIX_SELECTION) THEN
    EXISTS_TAC limit THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
