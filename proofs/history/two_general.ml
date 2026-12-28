let LH_EMPTY_USES = prove
 (`!k:num->A->bool y. lh_ctor_data k y [] /\ lh_prior_uses k y []`,
  REWRITE_TAC[LH_CTOR_DATA; LH_LISTED; LH_PRIOR_USES; LH_PRIMITIVES_READY;
    LH_Q_DOMAINS; LH_SUPPLIED_PREFIX; LH_DECL; LH_INSTALLED_PEERS; LH_PEER_AT;
    LH_PRESENT; LH_NAT_ROLES; ALL; MEM]);;

(* No hand-written constructor or recursor is used in this replay. *)
let LH_TWO_GENERAL = prove
 (`!k:num->A->bool raw next s.
    let handler = lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next)) in
    let history = [lh_two_record s] and env = lh_permit s lh_two_out in
    let pub = lh_prefix_table k raw handler history in
    oc_sizes k ==>
      lh_prefix_ready k raw handler 3 history /\ lh_live k env pub /\
      lh_ctor_data k pub env /\ lh_prior_uses k pub env /\
      (!caller n r cap. lh_agrees (lh_vocab env) pub caller ==>
         lh_installed_nodes k caller env env n r cap /\ lh_installed_peers k caller env n r cap) /\
      (!m r cap g x y t. lh_derives env m r cap (lh_eq g x y t)
         ==> lh_holds k pub r g x y t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A`
  and next = `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
        lh_symbol->A list->A` in
  MP_TAC(ISPECL [k;raw;next;`3`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`;
    `lh_two_record s`;`0`;`[lh_two_family]`;`[]:lh_instance list`;`[]:lh_hit list`;
    `[lh_two_family]`;`lh_two_views`;`[lh_two_pack]`] LH_SIMPLE_BLOCK) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; APPEND; LH_RECORD_RUN; LH_TWO_CHECK] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_PREFIX_READY; LH_PROGRAM; LH_AX; LH_REMAINING; LH_EMPTY_USES;
      LH_TWO_RECORD; LH_TWO_TX; FST; LH_AGREES; LH_VOCAB; IN_ELIM_THM; MEM;
      LH_PRESENT; LH_NAT_ROLES; ALL];
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MP_TAC(ISPECL [k;raw;`lh_with_roots (k:num->A->bool)
    (lh_with_ctors k (lh_with_peers k raw next))`;`lh_catalog`;`3`;
    `[lh_two_record s]`] LH_MIXED_SOUND) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_RECORD_RUN; LH_TWO_CHECK; LH_PREFIX_TABLE] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]);;
