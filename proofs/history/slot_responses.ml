let LH_SLOT_RESPONSES = new_definition
 `lh_slot_responses (k:num->A->bool) w r N J G E n vs peers i z us ps ls js a view c xs a' <=>
    let args = APPEND ps ls and t = lh_row_body (lh_formals n) vs peers z in
    lh_scope (LENGTH args + LENGTH xs) t /\
    (!obs ev s fs.
      ALL2 (lh_admissible N) (MAP E args) obs /\
      ALL2 (lh_admissible N) (MAP E js) ev /\
      lh_admissible N (E a) s /\ ALL2 (lh_admissible N) (MAP E xs) fs /\
      lh_major_slots N J vs view c a a' (E a) (MAP E xs) s fs
      ==> lh_asks (MAP E (lh_recur_args ps ls js a)) (APPEND obs (APPEND ev [s]))
           (G (lh_global (EL i peers) (MAP (lh_leval r) us))) =
          lh_row_notes k w r N J G (lh_row_values (lh_row_values (\i. lh_star k) (MAP E args)))
            (lh_row_values (\i. {}) obs) (lh_inst (lh_actuals us) t)
            (MAP E xs) (lh_slot_vector fs))`;;

let LH_HISTORY_SLOT_RESPONSES = prove
 (`!k:num->A->bool raw next bound earlier later w e m r cap g d p x y t n v vs peers rows
    i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out P G.
    let l = APPEND earlier later and handler = lh_with_roots k next in
    let public = lh_record_run [] l and u = lh_prefix_table k raw handler l in
    let N = lh_role_mask k u public and J = lh_projection_tag public in
    lh_dispatch_tables k raw next bound earlier later w e /\ lh_fits k w r g d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\
    (!q. q IN lh_vocab (lh_record_run [] earlier) ==> G q = P q) /\
    G (lh_global (EL i peers) (MAP (lh_leval r) us)) =
      lh_public_instructions k u public n v vs peers i (MAP (lh_leval r) us) P /\
    lh_site e m r cap p g x y t n v vs peers rows i z j us ps ls js a view c
      subst levels qs xs a' carrier ra ca b out
    ==> lh_slot_responses k w r N J G (lh_eval k w r d) n vs peers i z us ps ls js a view c xs a'`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and w = `w:lh_symbol->A list->A` and e = `e:lh_item list`
  and earlier = `earlier:(lh_tx#lh_item list#(lh_item list)list)list`
  and l = `APPEND earlier (later:(lh_tx#lh_item list#(lh_item list)list)list)`
  and old = `lh_record_run [] earlier` and public = `lh_record_run [] (APPEND earlier later)`
  and u = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND earlier later)`
  and orig = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) earlier`
  and bound = `bound:num` and r = `r:num->num` and d = `d:num->A` and g = `g:lh_entry list`
  and p = `p:lh_goal->bool` and ctx = [`m:num`;`r:num->num`;`cap:num`]
  and group = [`n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;`rows:lh_term list`]
  and pos = [`i:num`;`z:num`;`j:num`] and major = [`a:lh_term`;`view:lh_view`;`c:lh_ctor`]
  and inst = [`us:lh_level list`;`ps:lh_term list`;`ls:lh_term list`;`js:lh_term list`]
  and fields = [`levels:lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`a':lh_term`;`carrier:lh_term`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] in
  let site = [k;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    bound;earlier;`later:(lh_tx#lh_item list#(lh_item list)list)list`;w;e] @ ctx @
    [g;d;p;`x:lh_term`;`y:lh_term`;`t:lh_term`] @ group @ pos @ inst @ major @ [`subst:num->lh_level`] @
    fields @ [`ra:lh_term list`;`ca:lh_term list`;`b:lh_term`;`out:lh_term`] in
  use (ISPECL site LH_HISTORY_DISPATCH) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DISPATCH_TABLES]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_PREFIX) THEN
  use (ISPECL [k;`raw:lh_symbol->A`;`lh_with_roots (k:num->A->bool) next`;bound;l] LH_READY_LIVE) THEN
  use (ISPECL [k;`raw:lh_symbol->A`;`lh_with_roots (k:num->A->bool) next`;bound;earlier] LH_READY_LIVE) THEN
  ASSUME_TAC(ISPECL [earlier;`later:(lh_tx#lh_item list#(lh_item list)list)list`] LH_PREFIX_INCLUDES) THEN
  MAP_EVERY (fun t -> STRIP_ASSUME_TAC(REWRITE_RULE[LH_LIVE; LH_PREPARED] (ASSUME t)))
   [`lh_live (k:num->A->bool) e w`;
    list_mk_comb(`lh_live (k:num->A->bool)`,[old;orig]);
    list_mk_comb(`lh_live (k:num->A->bool)`,[public;u])] THEN
  MAP_EVERY (fun t -> STRIP_ASSUME_TAC(REWRITE_RULE[LH_PREFIX_READY] (ASSUME
    (mk_comb(`lh_prefix_ready (k:num->A->bool) raw (lh_with_roots k next) bound`,t))))) [l;earlier] THEN
  ASSUME_TAC(SPECL ctx (CONJUNCT2 (REWRITE_RULE[LH_LIVE] (ASSUME `lh_live (k:num->A->bool) e w`)))) THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab (lh_record_run [] earlier))
    (lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND earlier later)) w` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_AGREES]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SITE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PEER_AT]) THEN
  SUBGOAL_THEN `MEM (lh_group n v vs peers rows) (lh_record_run [] earlier)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_STATIC]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (lh_group n v vs peers rows) (lh_record_run [] (APPEND earlier later))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INCLUDES]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_ROW_AT]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ASSUME `ra = lh_recur_args ps ls js a`] o
    check (can (term_match [] `lh_prefix e m r cap p g (EL i peers) us ra out`) o concl)) THEN
  use (ISPECL ([k;w;earlier;bound;e] @ ctx @ [p;g;d] @ group @ [`i:num`] @ inst @
    [`a:lh_term`;`out:lh_term`;`z:num`]) LH_CALL_ROW_READS) THEN
  REWRITE_TAC[LH_SLOT_RESPONSES; LET_DEF; LET_END_DEF] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let obs = `obs:(A lh_note->bool)list` and ev = `ev:(A lh_note->bool)list` and s = `s:A lh_note->bool`
  and fa = `fs:(A lh_note->bool)list` and bank = `P:lh_symbol->A lh_note->bool`
  and temp = `G:lh_symbol->A lh_note->bool` in
  MP_TAC(ISPECL ([k;u;r;bank;l;bound] @ group @ pos @
    [`us:lh_level list`;`MAP (lh_eval (k:num->A->bool) w r d) (APPEND ps ls)`;obs;
     `MAP (lh_eval (k:num->A->bool) w r d) js`;ev;w;e;`m:num`;`cap:num`;p;g;d] @
    major @ fields @ [s;fa]) (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_MODE_RESPONSE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[LENGTH_MAP; LENGTH_APPEND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [k;u;w;r;`us:lh_level list`;list_mk_comb(`lh_role_mask (k:num->A->bool)`,[u;public]);
    mk_comb(`lh_projection_tag`,public);bank;temp;mk_comb(`lh_vocab`,old);
    `lh_row_body (lh_formals n) vs peers z`] LH_TRANSFER_ROW_NOTES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th; LH_RECUR_ARGS; MAP_APPEND; APPEND_ASSOC; MAP])] THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) =
    `(G:lh_symbol->A lh_note->bool) (lh_global (EL i peers) (MAP (lh_leval r) us))`)) THEN
  REWRITE_TAC[]);;
