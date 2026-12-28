let LH_HISTORY_GENERATED_GROUP = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows i.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let ans = lh_common_answer k w e m b cap wide ps h vs and start = \j. lh_star k in
    let op = lh_curried_peer k y r ps vs l i ans in
    let pub = lh_advance k raw
      (lh_concrete_handler k) e w a in
    let key = lh_global (EL i peers) (list_of_seq r n) and pair = EL i tys in
    let t = lh_close (FST pair) (SND pair) in
    let ty = lh_eval k y r start (lh_peer_type ps vs l i) in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows /\ i < LENGTH vs
    ==> pub key [] = op /\ op IN lh_el k ty /\
        ty = lh_eval k y r start t /\
        (!p. lh_meets k pub p (lh_value_req (EL i peers) (list_of_seq r n) t)) /\
        (!xs ls ix x.
          let d = lh_row_values start xs in
          LENGTH xs = LENGTH ps /\ LENGTH ls = lh_width vs /\
          lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls)
            (lh_row_values start (APPEND xs ls)) /\
          lh_walk_fields k y r d (lh_indices (lh_spec (EL i vs))) ix (lh_row_values d ix) /\
          x IN lh_el k (lh_public_code k y r d vs (i,ix))
          ==> lh_run_args k (pub key []) (APPEND (APPEND xs ls) (APPEND ix [x])) =
              ans xs ls ((i,ix),x))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun p -> STRIP_ASSUME_TAC(MATCH_MP LH_ACTIVE_PACK_FACTS p) THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_SEMANTIC_PEERS) p)) ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:lh_instance->num->num` (X_CHOOSE_THEN `roots:lh_family list`
    (X_CHOOSE_THEN `bundles:(lh_family list)list` STRIP_ASSUME_TAC))) THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and next = `lh_combined_update (k:num->A->bool)` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`s:num->num`;`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let inputs = [k;raw;next;`e:lh_item list`;`w:lh_symbol->A list->A`;`a:lh_tx#lh_item list#(lh_item list)list`] @ tx in
  let hist = [`history:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] in
  let more = [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  MP_TAC(ISPECL (inputs @ pack @ more @ [`i:num`] @ hist) LH_PUBLISHED_PEER) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_CONCRETE_HANDLER;ISPECL [k;raw;next] LH_BLOCK_HANDLER_AT] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;

let LH_TEMPORARY_PEERS = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let pub = lh_advance k raw
      (lh_concrete_handler k) e w a in
    let gen = APPEND out (lh_permit r (lh_generated_sigs n ps vs l peers)) in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> lh_live k gen pub /\
        (!j i c t ss rhs d.
          j < LENGTH (lh_rows vs) /\ EL j rows = (i,c,t,ss,rhs) /\
          lh_fits k pub r (APPEND (lh_shared ps vs l)
            (lh_tren (\a. lh_width vs + a) (lh_fields (lh_row_ctor vs j)))) d
          ==> t = j /\ lh_eval k pub r d (lh_row_body (lh_formals n) vs peers j) =
                      lh_eval k pub r d rhs)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun p -> STRIP_ASSUME_TAC(MATCH_MP LH_ACTIVE_PACK_FACTS p) THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_SEMANTIC_PEERS) p)) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:lh_instance->num->num` (X_CHOOSE_THEN `roots:lh_family list`
    (X_CHOOSE_THEN `bundles:(lh_family list)list` STRIP_ASSUME_TAC))) THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and next = `lh_combined_update (k:num->A->bool)` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`s:num->num`;`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let inputs = [k;raw;next;`e:lh_item list`;`w:lh_symbol->A list->A`;`a:lh_tx#lh_item list#(lh_item list)list`] @ tx in
  let hist = [`history:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] in
  let more = [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  MP_TAC(ISPECL (inputs @ pack @ more @ hist) LH_PUBLISHED_PACK) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_CONCRETE_HANDLER;ISPECL [k;raw;next] LH_BLOCK_HANDLER_AT] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;

let LH_HISTORY_METHODS = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> !xs ls. let start = \j. lh_star k in
        LENGTH xs = LENGTH ps /\
        lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls) (lh_row_values start (APPEND xs ls))
        ==> let d = lh_row_values start xs in
            let exp = APPEND e (lh_permit b (lh_headers m wide)) in
            let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
            let slots = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
            let node = lh_compiled_node k w e m b cap wide ps h vs d in
            let sys = lh_compact_rules k ev d (lh_row_range vs) slots (lh_row_index vs) result node in
            let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
            let act = lh_run_method k ev d slots (\z. EL (LENGTH vs + z) ls) in
            let ans = lh_common_answer k w e m b cap wide ps h vs in
            lh_methods sys goal act /\ lh_compatible sys goal act /\
            lh_solves sys goal act (ans xs ls)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_SEMANTIC_PEERS)) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (MP_TAC o last o CONJUNCTS)) THEN
  DISCH_THEN(fun p -> REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP p)) THEN
  MESON_TAC[]);;

(* One bank works at every earlier split of the actual run. *)
let LH_HISTORY_ACTIONS = prove
 (`!k:num->A->bool raw limit l.
    let handler = lh_concrete_handler k in
    let public = lh_record_run [] l and v = lh_prefix_table k raw handler l in
    let N = lh_role_mask k v public and J = lh_projection_tag public in
    oc_sizes k /\ lh_program lh_catalog limit [] l /\ lh_ax k raw handler [] (lh_initial k) l
    ==> ?P. lh_frozen_bank k v public P /\
        !xs ys w m r cap wide c ns note.
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let G = lh_overlay P wide (lh_global c ns) note in
    l = APPEND xs ys /\
    lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_agrees (lh_vocab old) v w /\ (!z. z IN lh_vocab old ==> G z = P z) /\
        (!n h vs peers rows i ls. MEM (lh_group n h vs peers rows) e /\ i < LENGTH peers
           ==> G (lh_global (EL i peers) ls) = lh_public_instructions k v public n h vs peers i ls P) /\
        lh_projection_calls k w old e m r cap N J G /\
        (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
        (!ctx d h. lh_binders ctx /\ lh_fits k w r ctx d /\ (!i. lh_admissible N (d i) (h i)) /\
            lh_peer_installed k w e m r cap ctx N J G d h
          ==> lh_watch k w e m r cap ctx N J G d h)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun p -> MP_TAC(MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_FACTS) p) THEN
    STRIP_ASSUME_TAC p) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `lh_with_ctors k (lh_with_peers k (\z. lh_bot k) (lh_combined_update (k:num->A->bool)))`;
    `limit:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`] LH_FROZEN_INSTRUCTIONS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_CONCRETE_HANDLER;LH_BLOCK_HANDLER;LH_PREFIX_READY] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CONCRETE_HANDLER;LH_BLOCK_HANDLER]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CHOOSE_THEN (fun p ->
      EXISTS_TAC(rand(concl(CONJUNCT1 p))) THEN CONJ_TAC THENL
       [ACCEPT_TAC(CONJUNCT1 p); MP_TAC(CONJUNCT2 p)]))] THEN
  DISCH_THEN(fun bank -> REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC bank) THEN
  EXISTS_TAC `ys:(lh_tx#lh_item list#(lh_item list)list)list` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    MP_TAC(MATCH_MP LH_HISTORY_INV_ELIM (CONJUNCT1(MATCH_MP q p))))) THEN
  REWRITE_TAC[LH_CONCRETE_HANDLER;LH_BLOCK_HANDLER] THEN MESON_TAC[]);;
