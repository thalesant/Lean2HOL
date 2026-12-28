let LH_FROZEN_INSTRUCTIONS = prove
 (`!k:num->A->bool raw next limit l.
    let handler = lh_with_roots k next in
    let public = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    lh_prefix_ready k raw handler limit l
    ==> ?P. lh_frozen_bank k v public P /\
        !xs ys w m r cap wide c ns note.
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let G = lh_overlay P wide (lh_global c ns) note in
    l = APPEND xs ys /\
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
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) l`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] LH_FREEZE_BANK) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC MONO_EXISTS] THEN
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_FROZEN_SCOPE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;
