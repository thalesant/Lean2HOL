let LH_SITE_RESPONSES = new_definition
 `lh_site_responses (k:num->A->bool) w old e m r cap g N J G d <=>
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!p x y t n v vs peers rows i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out.
      let E = lh_eval k w r d in
      (!goal. p goal ==> lh_derives e m r cap goal) /\
      lh_site e m r cap p g x y t n v vs peers rows i z j us ps ls js a view c
        subst levels qs xs a' carrier ra ca b out
      ==> E x = E y /\ lh_named old (EL i peers) /\ lh_named old (lh_cname c) /\
          LENGTH qs = LENGTH (lh_pars (lh_owner view)) /\
          G (lh_global (lh_cname c) (MAP (lh_leval r) levels)) =
             lh_ctor_instruction N (lh_cname c) (lh_owner view) c G /\
          (N (E a') ==> ALL N (MAP E xs)) /\
          lh_slot_responses k w r N J G E n vs peers i z us ps ls js a view c xs a')`;;

let LH_ROW_MASK_FIELDS = prove
 (`!k:num->A->bool u public w e m r cap p g d vs i z j us a view c levels qs xs a' carrier.
    let N = lh_role_mask k u public and E = lh_eval k w r d in
    lh_row_modes k u public w e m r cap p g d vs i z j us a view c levels qs xs a' carrier
    ==> (N (E a') ==> ALL N (MAP E xs))`,
  REWRITE_TAC[LH_ROW_MODES; LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN MESON_TAC[MAP; ALL]);;

let LH_HISTORY_SITE_RESPONSES = prove
 (`!k:num->A->bool raw next bound earlier later w e m r cap g d P G.
    let l = APPEND earlier later and handler = lh_with_roots k next in
    let public = lh_record_run [] l and u = lh_prefix_table k raw handler l in
    let N = lh_role_mask k u public and J = lh_projection_tag public in
    let old = lh_record_run [] earlier in
    lh_dispatch_tables k raw next bound earlier later w e /\ lh_fits k w r g d /\
    lh_builder_notes old N G /\ (!q. q IN lh_vocab old ==> G q = P q) /\
    (!n v vs peers rows i ns. MEM (lh_group n v vs peers rows) e /\ i < LENGTH peers
      ==> G (lh_global (EL i peers) ns) = lh_public_instructions k u public n v vs peers i ns P)
    ==> lh_site_responses k w old e m r cap g N J G d`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_SITE_RESPONSES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DISPATCH_TABLES]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE o CONJUNCT1 o MATCH_MP LH_READY_PREFIX) THEN
  ASSUME_TAC(CONJUNCT2(REWRITE_RULE[LH_LIVE] (ASSUME `lh_live (k:num->A->bool) e w`))) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[]; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_CLEARANCE));
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and w = `w:lh_symbol->A list->A` and e = `e:lh_item list`
  and earlier = `earlier:(lh_tx#lh_item list#(lh_item list)list)list`
  and old = `lh_record_run [] earlier`
  and orig = `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) earlier`
  and bound = `bound:num` and d = `d:num->A` and g = `g:lh_entry list`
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
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_ROW_MASK_FIELDS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SITE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PEER_AT]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[LH_TINST;LH_TMAP;LENGTH_MAP] o
    check (fun th -> lhs(concl th) = `LENGTH (qs:lh_term list)`) o MATCH_MP LH_ARGUMENT_COUNT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY] o CONJUNCT1 o MATCH_MP LH_READY_PREFIX) THEN
  ASSUME_TAC(CONJUNCT1(CONJUNCT1(REWRITE_RULE[LH_LIVE;LH_PREPARED]
    (ASSUME (list_mk_comb(`lh_live (k:num->A->bool)`,[old;orig])))))) THEN
  SUBGOAL_THEN `MEM (lh_group n v vs peers rows) (lh_record_run [] earlier)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_STATIC]; ALL_TAC] THEN
  use (ISPECL ([earlier;bound] @ group @ pos @
    [`lh_role_mask (k:num->A->bool) (lh_prefix_table k raw (lh_with_roots k next) (APPEND earlier later))
       (lh_record_run [] (APPEND earlier later))`;`G:lh_symbol->A lh_note->bool`;`MAP (lh_leval r) levels`])
       LH_ROW_CTOR_INSTRUCTION) THEN
  FIRST_ASSUM(MP_TAC o SPECL (group @ [`i:num`;`MAP (lh_leval r) us`])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  use (ISPECL (site @ [`P:lh_symbol->A lh_note->bool`;`G:lh_symbol->A lh_note->bool`]) LH_HISTORY_SLOT_RESPONSES) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC LH_IOTA_VALUE THEN MAP_EVERY EXISTS_TAC [e;`m:num`;`cap:num`;g;p;`t:lh_term`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL [ASM_SIMP_TAC[]; REWRITE_TAC[LH_SITE_CASES]] THEN
    MAP_EVERY EXISTS_TAC (group @ pos @ inst @ major @ [`subst:num->lh_level`] @ fields @
     [`ra:lh_term list`;`ca:lh_term list`;`b:lh_term`;`out:lh_term`]) THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC LH_PEER_NAMES_AT THEN MAP_EVERY EXISTS_TAC (ctx @ [`n:num`;`v:lh_level`;`vs:lh_view list`;`rows:lh_term list`] @ inst) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_STATIC_PEER];
    REWRITE_TAC[ASSUME `c = lh_row_ctor vs z`] THEN MATCH_MP_TAC LH_ROW_NAMED THEN
    MAP_EVERY EXISTS_TAC [`n:num`;`v:lh_level`;`peers:num list`;`rows:lh_term list`;`i:num`;`j:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ASSUME `c = lh_row_ctor vs z`; ASSUME `view = EL i (vs:lh_view list)`] THEN FIRST_ASSUM ACCEPT_TAC]);;
