(* The input describes the original transaction and a granted pack.
   It mentions neither a restored header nor an interpreter for its peers. *)
let LH_ACTIVE_PACK = new_definition
 `lh_active_pack (k:num->A->bool) raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows <=>
    lh_history_inv k raw limit history e w /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_backs e a s /\ MEM (lh_peers n l peers tys rows) packs`;;

let LH_ACTIVE_PACK_FACTS = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> lh_program lh_catalog limit [] history /\ e = lh_record_run [] history /\
        oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
        lh_ctor_data k w e /\ lh_prior_uses k w e /\
        FST a = lh_inductives m fs ks hits wide vs packs /\
        lh_agrees (lh_vocab e) w (lh_combined_update k e w a) /\
        MEM (lh_peers n l peers tys rows) packs /\
        lh_block_restored k w e a m fs ks hits wide vs`,
  REWRITE_TAC[LH_ACTIVE_PACK] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun p ->
    STRIP_ASSUME_TAC(MATCH_MP LH_HISTORY_INV_ELIM (CONJUNCT1 p)) THEN
    STRIP_ASSUME_TAC(MATCH_MP LH_INSTALLED_PREDICATES (CONJ (CONJUNCT1 p) (el 1 (CONJUNCTS p)))) THEN
    STRIP_ASSUME_TAC p) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_SEMANTIC_PEERS = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let pub = lh_advance k raw
      (lh_concrete_handler k) e w a in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> ?q roots bundles.
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    /\
    (!j. j < LENGTH (lh_rows vs) ==>
      let t = lh_row_body (lh_formals n) vs peers j in
      lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs j))) t /\
      lh_uscope n t /\ lh_reads (lh_vocab (lh_record_out e a)) (lh_from_list (list_of_seq r n)) t) /\
    !xs ls. let start = \j. lh_star k in
        LENGTH xs = LENGTH ps /\
        lh_walk_fields k y r start (lh_shared ps vs l) (APPEND xs ls) (lh_row_values start (APPEND xs ls))
        ==> let d = lh_row_values start xs in
            let exp = APPEND e (lh_permit b (lh_headers m wide)) in
            let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
            let slots = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
            let node = lh_compiled_node k w e m b cap wide ps h vs d in
            let sys = lh_compact_rules k ev d (lh_row_range vs) slots (lh_row_index vs) result node in
            let D = lh_index_domain k w b d wide in
            let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
            let act = lh_run_method k ev d slots (\z. EL (LENGTH vs + z) ls) in
            let ans = lh_common_answer k w e m b cap wide ps h vs in
            lh_methods sys goal act /\ lh_compatible sys goal act /\
            lh_solves sys goal act (ans xs ls) /\
            (!q x. D q /\ x IN lh_fiber sys q ==>
              lh_peer_call_at k pub r peers (lh_formals n) (APPEND xs ls) q x = ans xs ls (q,x)) /\
            (!s f. lh_applicable sys (s,f) ==>
              let z = lh_row_number k s and ys = lh_stored k ev d slots s f F in
              let ss = lh_row_shapes vs z and E = lh_eval k pub r (lh_row_values d (APPEND ls ys)) in
              let q = FST (lh_out sys (s,f)) and x = SND (lh_out sys (s,f)) in
              z IN lh_row_range vs /\ LENGTH ss = LENGTH ys /\ D q /\ x IN lh_fiber sys q /\
              lh_written_at k tab b d wide vs q z ys /\
              lh_stored k ev d slots s (ans xs ls o lh_input_at sys (s,f)) T =
                MAP (\j. E (lh_recur_call (lh_formals n) vs peers (LENGTH ss) j (EL j ss))) (lh_children ss) /\
              lh_peer_call_at k pub r peers (lh_formals n) (APPEND xs ls) q x =
                E (lh_row_body (lh_formals n) vs peers z))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_CONCRETE_HANDLER] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_ACTIVE_PACK_FACTS) THEN
  let k = `k:num->A->bool` and raw = `raw:lh_symbol->A` and next = `lh_combined_update (k:num->A->bool)` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`s:num->num`;`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let inputs = [k;raw;next;`e:lh_item list`;`w:lh_symbol->A list->A`;`a:lh_tx#lh_item list#(lh_item list)list`] @ tx in
  let hist = [`history:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] in
  MP_TAC(ISPECL (inputs @ pack @ hist) LH_RESTORED_ROWS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;ISPECL [k;raw;next] LH_BLOCK_HANDLER_AT] THEN
  DISCH_THEN MATCH_ACCEPT_TAC);;

let LH_SKELETON_LIVE = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> m <= n /\ list_of_seq r n = list_of_seq s n /\ list_of_seq b m = list_of_seq r m /\
        lh_pack_ok out (APPEND e (lh_permit r (lh_headers m wide))) m r cap ps h wide vs
          (lh_peers n l peers tys rows) /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
        lh_ctor_data k y out /\ lh_prior_uses k y out /\
        lh_extension_data k e w out y /\ lh_live k out y`,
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
  MP_TAC(ISPECL (inputs @ pack) LH_PACK_SKELETON) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;

let LH_HISTORY_SHARED = prove
 (`!k:num->A->bool raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k (lh_combined_update k))) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    lh_active_pack k raw limit history e w a m fs ks hits wide vs packs s n l peers tys rows
    ==> ?q roots bundles.
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    !i. i < LENGTH vs ==>
    let sh = lh_shared ps vs l and p = lh_derives out n r cap in
    let maj = lh_major_tel (EL i vs) (lh_width vs) and pair = EL i tys in
?ds ts. FST pair = APPEND ds ts /\ lh_align r cap p [] sh ds /\
      lh_align r cap p sh maj ts /\ LENGTH ds = LENGTH sh /\
      !u. lh_fits k y r ds u ==>
      let args = REVERSE (list_of_seq u (LENGTH ds)) and start = \j. lh_star k in
      ?xs ls d. args = APPEND xs ls /\ LENGTH xs = LENGTH ps /\
        lh_walk_fields k w b start ps xs d /\ d = lh_row_values start xs /\
        lh_fits k y r sh (lh_row_values d ls) /\
        (!j. j < LENGTH sh ==> lh_row_values d ls j = u j) /\ LENGTH ls = lh_width vs /\
        (!i. i < LENGTH vs ==>
           ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
               EL i ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_motive vs l i))) /\
        (!j. j < LENGTH (lh_rows vs) ==>
           ?p. LENGTH p = LENGTH vs + j /\
               (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
               EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_method vs j))) /\
        let exp = APPEND e (lh_permit b (lh_headers m wide)) in
        let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
        let fields = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let node = lh_compiled_node k w e m b cap wide ps h vs d in
        let sys = lh_compact_rules k ev d (lh_row_range vs) fields (lh_row_index vs) result node in
        let D = lh_index_domain k w b d wide and public = lh_public_code k tab b d vs in
        (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k (lh_leval r l)) /\
        (!s. s IN lh_shape_set k ev d (lh_row_range vs) fields ==>
             let z = lh_shape_index k ev d (lh_row_index vs) result s in
             D z /\ (!p. p IN lh_shape_ports k ev d fields s ==>
                          D (lh_shape_target k ev d fields s p)))`,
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
  let more = [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  MAP_EVERY EXISTS_TAC more THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;GEN_TAC THEN DISCH_TAC] THEN
  MP_TAC(ISPECL (inputs @ pack @ more @ [`i:num`]) LH_SELECTED_SHARED) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
