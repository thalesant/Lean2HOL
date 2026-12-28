let LH_DISPATCH_TABLES = new_definition
 `lh_dispatch_tables (k:num->A->bool) raw next bound earlier later w e <=>
    let l = APPEND earlier later and handler = lh_with_roots k next in
    let old = lh_record_run [] earlier and public = lh_record_run [] l in
    let u = lh_prefix_table k raw handler l and y = lh_prefix_table k raw handler earlier in
    lh_prefix_ready k raw handler bound l /\ lh_ctor_data k u public /\
    lh_ctor_data k y old /\ lh_agrees (lh_vocab old) y w /\ lh_static old e /\ lh_live k e w`;;

let LH_MEMBER_VIEW = prove
 (`!e n v vs peers rows i view.
    lh_register e /\ MEM (lh_group n v vs peers rows) e /\ i < LENGTH vs /\ view = EL i vs
    ==> lh_nominal e view`,
  MESON_TAC[LH_REGISTER; ALL_EL]);;

let LH_HISTORY_DISPATCH = prove
 (`!k:num->A->bool raw next bound earlier later w e m r cap g d p x y t n v vs peers rows
    i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out.
    let l = APPEND earlier later and handler = lh_with_roots k next in
    let public = lh_record_run [] l and u = lh_prefix_table k raw handler l in
    lh_dispatch_tables k raw next bound earlier later w e /\ lh_fits k w r g d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\
    lh_site e m r cap p g x y t n v vs peers rows i z j us ps ls js a view c
      subst levels qs xs a' carrier ra ca b out
    ==> lh_row_modes k u public w e m r cap p g d vs i z j us a view c levels qs xs a' carrier`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and w = `w:lh_symbol->A list->A` and e = `e:lh_item list`
  and earlier = `earlier:(lh_tx#lh_item list#(lh_item list)list)list`
  and l = `APPEND earlier (later:(lh_tx#lh_item list#(lh_item list)list)list)`
  and old = `lh_record_run [] earlier` and public = `lh_record_run [] (APPEND earlier later)`
  and u = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND earlier later)`
  and orig = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) earlier`
  and bound = `bound:num` and d = `d:num->A` and g = `g:lh_entry list`
  and p = `p:lh_goal->bool` and ctx = [`m:num`;`r:num->num`;`cap:num`]
  and group = [`n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;`rows:lh_term list`]
  and pos = [`i:num`;`z:num`;`j:num`] and major = [`a:lh_term`;`view:lh_view`;`c:lh_ctor`]
  and inst = [`us:lh_level list`;`ps:lh_term list`;`ls:lh_term list`;`js:lh_term list`]
  and fields = [`levels:lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`a':lh_term`;`carrier:lh_term`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] in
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
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[LH_LIVE]
    (ASSUME (list_mk_comb(`lh_live (k:num->A->bool)`,[old;orig]))))) THEN
  use (ISPECL ([k;orig;w;old;e] @ ctx) LH_SCOPE_NODES) THEN
  use (ISPECL ([k;w;e] @ ctx @ [g;d;p;earlier;bound;`x:lh_term`;`y:lh_term`;`t:lh_term`] @
    group @ pos @ inst @ major @ [`subst:num->lh_level`] @ fields @
    [`ra:lh_term list`;`ca:lh_term list`;`b:lh_term`;`out:lh_term`]) LH_SITE_NODE) THEN
  use (ISPECL [k;`raw:lh_symbol->A`;
     `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
     bound;l;`lh_eval (k:num->A->bool) w r d a'`;`lh_dispatch_height (MAP (lh_leval r) us) view`;
     `lh_name (lh_owner view)`;`j:num`;`MAP (lh_eval (k:num->A->bool) w r d) xs`] LH_DISPATCH_MASK) THEN
  MAP_EVERY (fun env -> use (ISPECL ([env] @ group @ [`i:num`;`view:lh_view`]) LH_MEMBER_VIEW))
    [old;public;e] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[LH_TINST; LH_TMAP; LENGTH_MAP] o
    check (fun th -> lhs(concl th) = `LENGTH (qs:lh_term list)`) o MATCH_MP LH_ARGUMENT_COUNT) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ASSUME `subst = lh_actuals us`] o
    check (can (term_match [] `ALL2 lh_lequiv s t`) o concl)) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROW_MODES_AT) THEN EXISTS_TAC old THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  DISCH_TAC THEN MP_TAC(ISPECL ([k;u;w;orig;l;bound;old;e] @ ctx @ group @ pos @ [p;g;d] @
    [`levels:lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`js:lh_term list`;
     `b:lh_term`;`a':lh_term`;`carrier:lh_term`]) (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_NUMERIC_ROW)) THEN
  let eqs = [ASSUME `view = EL i (vs:lh_view list)`; ASSUME `c = lh_row_ctor vs z`;
    ASSUME `ca = APPEND (qs:lh_term list) xs`] in
  REWRITE_TAC eqs THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE eqs); REWRITE_TAC[]]);;
