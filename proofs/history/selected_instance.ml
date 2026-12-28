let LH_CALLER_OPERATIONS = prove
 (`!k:num->A->bool w v pub:lh_symbol->A list->A caller m b fs ps h.
    lh_root_operations k w v pub m b fs ps h /\
    (!c. MEM c (lh_names fs) ==>
         pub (lh_global c (list_of_seq b m)) = caller (lh_global c (list_of_seq b m)))
    ==> lh_root_operations k w v caller m b fs ps h`,
  REWRITE_TAC[LH_ROOT_OPERATIONS; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN X_GEN_TAC `f:lh_family` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:lh_family`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (lh_cname (EL j (lh_ctors f))) (lh_names fs)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_NAMES; MEM_APPEND; LH_MEM_FLAT; MEM_MAP] THEN DISJ2_TAC THEN
    EXISTS_TAC `f:lh_family` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MEM_EL];
    ASM_MESON_TAC[]]);;

let LH_CALLER_LEVELS = prove
 (`!g us m n r b. LENGTH us = n /\ list_of_seq r n = MAP (lh_leval g) us /\
    m <= n /\ list_of_seq b m = list_of_seq r m
    ==> list_of_seq (lh_leval g o lh_actuals us) m = list_of_seq b m`,
  MESON_TAC[LH_ARGUMENT_KEY; LH_SHORT_KEY]);;

let LH_SELECTED_INSTANCE = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles history limit
     caller bound g ceil z us args ls bodies.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    let pub = lh_advance k raw
      (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a in
    lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z) /\
    lh_step_check lh_catalog limit e a /\ list_of_seq s n = MAP (lh_leval g) us /\
    ~MEM lh_templates (lh_record_out e a) /\ lh_ctor_data k caller (lh_record_out e a) /\
    lh_agrees (lh_vocab (lh_record_out e a)) pub caller /\
    (?i js x t. lh_peer_at (lh_record_out e a) bound g ceil n l vs peers bodies i us args ls js /\
       lh_supplied_prefix k caller (lh_record_out e a) bound g ceil z (EL i peers) us
         (lh_recur_args args ls js x) t)
    ==> lh_peer_instance k caller (lh_record_out e a) bound g ceil z n l vs peers bodies us args ls`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let inputs = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL (inputs @ [`s:num->num`] @ pack) LH_PACK_SKELETON) THEN
  use (SPECL [e;a;`s:num->num`;`m:num`;`n:num`] LH_SELECT_RESTRICT) THEN
  use (ISPECL (inputs @ [`lh_select_levels e a (list_of_seq s n)`]) LH_BASE_TABLE) THEN
  let more = [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let history = `history:(lh_tx#lh_item list#(lh_item list)list)list` and lim = `limit:num` in
  let selected = inputs @ [`s:num->num`] @ pack in
  use (ISPECL selected LH_PEER_PUBLICATION) THEN
  use (ISPECL (selected @ more @ [history;lim]) LH_PUBLISHED_CALLS) THEN
  MP_TAC(ISPECL (selected @ more @ [history;lim]) LH_PUBLISHED_ROWS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "published")] THEN
  let newnext = list_mk_comb(`lh_with_peers:(num->A->bool)->(lh_symbol->A)->
    (lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A)->
    lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`,
    [hd inputs;el 1 inputs;el 2 inputs]) in
  let public = map (fun t -> if t = el 2 inputs then newnext else t) inputs in
  use (ISPECL (public @ [`lh_select_levels e a (list_of_seq s n)`]) LH_BASE_TABLE) THEN
  ABBREV_TAC `r = lh_select_levels e a (list_of_seq s n)` THEN
  ABBREV_TAC `b = lh_select_levels e a (list_of_seq r m)` THEN
  ABBREV_TAC `cap = lh_select_cap e a` THEN
  ABBREV_TAC `y = lh_advance (k:num->A->bool) raw (lh_with_roots k (lh_with_ctors k next)) e w a` THEN
  ABBREV_TAC `pub = lh_advance (k:num->A->bool) raw
    (lh_with_roots k (lh_with_ctors k (lh_with_peers k raw next))) e w a` THEN
  let k = hd inputs and w = `w:lh_symbol->A list->A` and m = `m:num` and n = `n:num`
  and b = `b:num->num` and r = `r:num->num` and cap = `cap:num` and vs = `vs:lh_view list`
  and caller = `caller:lh_symbol->A list->A` and pub = `pub:lh_symbol->A list->A`
  and y = `y:lh_symbol->A list->A` and env = `lh_record_out e a` in
  let actual = [`bound:num`;`g:num->num`;`ceil:num`;`z:num->A`;`us:lh_level list`;
    `args:lh_term list`;`ls:lh_term list`;`bodies:lh_term list`] in
  let vsargs = [`MAP (lh_eval (k:num->A->bool) caller g z) args`;
    `MAP (lh_eval (k:num->A->bool) caller g z) ls`] in
  SUBGOAL_THEN `list_of_seq r n = MAP (lh_leval g) us` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL ([k;lim;e;a] @ tx @ pack @ [r;cap;y;pub;caller;
    `lh_common_answer (k:num->A->bool) w e m b cap wide (lh_pars (HD fs)) (lh_height (HD fs)) vs`]
    @ actual) LH_RECORD_CALL) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "calls")] THEN
  USE_THEN "calls" (MP_TAC o SPECL [`i:num`;`js:lh_term list`;`x:lh_term`;`t:lh_term`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REMOVE_THEN "published" (MP_TAC o SPECL vsargs) THEN ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_MAP] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  use (ISPECL ([e;a;b] @ tx @ pack @ [pub;caller]) LH_PACK_AGREEMENT) THEN
  use (SPECL [`g:num->num`;`us:lh_level list`;m;n;r;b] LH_CALLER_LEVELS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE] o
    check (fun th -> aconv (concl th) `lh_live (k:num->A->bool) e w`)) THEN
  MP_TAC(ISPECL ([k;w;y;e;m;b;r;cap;`fs:lh_family list`;`lh_height (HD fs)`;vs;`l:lh_level`] @ vsargs)
    LH_SHARED_VALUES) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_MAP] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  let first = [k;w;e;m;b;cap] @ tl tx @ [`APPEND e (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`]
    @ more in
  MP_TAC(ISPECL (first @ [caller;history;lim;env] @ fst(chop_list 6 actual)) LH_PACK_SUPPLIED) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[LH_AGREES];
      MATCH_MP_TAC LH_CALLER_OPERATIONS THEN EXISTS_TAC pub THEN
      REWRITE_TAC[LH_ROOT_OPERATIONS; LET_DEF; LET_END_DEF] THEN ASM_MESON_TAC[]];
    DISCH_THEN(LABEL_TAC "rule")] THEN

  let pick = `lh_pick_row e (APPEND e (lh_permit b (lh_headers m wide))) m b cap wide
    (lh_pars (HD fs)) (lh_height (HD fs)) vs` in
  let slot f = mk_comb(f,pick) in
  let data = [`lh_eval (k:num->A->bool) w b`;
    slot `\p. FST o lh_at_row vs p`;slot `\p. SND o lh_at_row vs p`;
    `lh_compiled_node (k:num->A->bool) w e m b cap wide (lh_pars (HD fs)) (lh_height (HD fs)) vs
      (lh_row_values (\j:num. lh_star k) (MAP (lh_eval k caller g z) args))`] in
  MP_TAC(ISPECL ([k;caller;env] @ fst(chop_list 4 actual) @
    [n;`l:lh_level`;vs;`peers:num list`;last actual] @ fst(chop_list 3 (snd(chop_list 4 actual))) @
    [pub;r;`lh_vocab (lh_record_out e a)`] @ data) LH_PEER_JOIN) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL ([e;a;r] @ tx @ pack @ [`j:num`]) LH_BACKED_ROW_SUPPORT) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`ii:num`;`jj:lh_term list`;`xx:lh_term`;`tt:lh_term`] THEN DISCH_TAC THEN
    REMOVE_THEN "calls" (MP_TAC o SPECL [`ii:num`;`jj:lh_term list`;`xx:lh_term`;`tt:lh_term`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[LH_COMMON_ANSWER; LET_DEF; LET_END_DEF] o last o CONJUNCTS)];
    MAP_EVERY X_GEN_TAC [`ss:A`;`ff:A->A`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ss:A`;`ff:A->A`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> CONJ_TAC THENL [ACCEPT_TAC(el 1 (CONJUNCTS th));
        ACCEPT_TAC(REWRITE_RULE[LH_COMMON_ANSWER; LET_DEF; LET_END_DEF] (el 5 (CONJUNCTS th)))])]]);;
