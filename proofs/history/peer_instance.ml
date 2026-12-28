(* Isolate exactly the witness requested for one supplied prefix.
   The two quantifiers below have independent majors. *)
let LH_PEER_INSTANCE = new_definition
 `lh_peer_instance (k:num->A->bool) w e m r cap u n l vs peers bodies us ps ls <=>
    ?v d cs rows owner result node p methods.
    let sys = lh_compact_rules k v d cs rows owner result node in
    let act = lh_run_method k v d rows methods in
    let ans = lh_answer sys p act in
    let ev = lh_eval k w r u in
    lh_methods sys p act /\ lh_compatible sys p act /\
    (!i js z ra t.
      lh_peer_at e m r cap n l vs peers bodies i us ps ls js /\
      ra = lh_recur_args ps ls js z /\
      lh_supplied_prefix k w e m r cap u (EL i peers) us ra t ==>
      ev (lh_call (EL i peers) us ra) = ans ((i,MAP ev js),ev z)) /\
    (!i js j a c s vs' qs xs z' carrier ca t idx.
      lh_peer_at e m r cap n l vs peers bodies i us ps ls js /\
      lh_row_at vs i j idx /\ a = EL i vs /\ c = lh_row_ctor vs j /\
      s = lh_actuals us /\ ALL2 lh_lequiv vs' (MAP (lh_lsub s) (lh_levels a)) /\
      MAP ev qs = MAP ev (MAP (lh_open_many ps o lh_inst s) (lh_fixed_args a)) /\
      LENGTH xs = LENGTH (lh_fields c) /\
      MAP ev js = MAP ev (MAP (lh_open_many (APPEND ps xs) o lh_inst s) (lh_results c)) /\
      carrier = lh_call (lh_name (lh_owner a)) vs' (APPEND qs js) /\
      ca = APPEND qs xs /\ z' = lh_call (lh_cname c) vs' ca /\
      lh_supplied_prefix k w e m r cap u (lh_cname c) vs' ca t /\
      ev z' IN lh_el k (ev carrier)
      ==> LENGTH (lh_row_shapes vs j) = LENGTH xs /\
          (lh_k_guard vs a c ==> ev carrier IN lh_class k 0) /\
          ?shape f. lh_applicable sys (shape,f) /\ lh_row_number k shape = j /\
            lh_out sys (shape,f) = ((i,MAP ev js),ev z') /\
            methods j = ev (EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls)) /\
            lh_stored k v d rows shape f F = MAP ev xs /\
            lh_stored k v d rows shape (ans o lh_input_at sys (shape,f)) T =
                MAP ev (lh_row_args vs peers n j ps ls xs us))`;;

let LH_PEER_INSTANCES = prove
 (`!k:num->A->bool w e m r cap.
    lh_installed_peers (k:num->A->bool) w e m r cap <=>
    !u n l vs peers bodies us ps ls.
    (?i js z t. lh_peer_at e m r cap n l vs peers bodies i us ps ls js /\
        lh_supplied_prefix k w e m r cap u (EL i peers) us (lh_recur_args ps ls js z) t) ==>
    lh_peer_instance k w e m r cap u n l vs peers bodies us ps ls`,
  REWRITE_TAC[LH_INSTALLED_PEERS; LH_PEER_INSTANCE]);;

let LH_PEER_JOIN = prove
 (`!k:num->A->bool y env n g bound z m l vs peers bodies us args ls
    pub rho S ev rows result node.
    let E = lh_eval k y g z and start = \i. lh_star k in
    let d = lh_row_values start (MAP E args) and vec = MAP E ls in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let goal = \p. lh_el k (lh_motive_code k vec (FST p) (SND p)) in
    let act = lh_run_method k ev d rows (\j. EL (LENGTH vs + j) vec) in
    let ans = lh_answer sys goal act in
    LENGTH args = lh_pcount vs /\ LENGTH ls = lh_width vs /\ LENGTH us = m /\
    list_of_seq rho m = MAP (lh_leval g) us /\ lh_agrees S pub y /\
    (!j. j < LENGTH (lh_rows vs) ==>
      let t = lh_row_body (lh_formals m) vs peers j in
      lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs j))) t /\
      lh_uscope m t /\ lh_reads S (lh_from_list (list_of_seq rho m)) t) /\
    lh_methods sys goal act /\ lh_compatible sys goal act /\
    (!i js a t.
      lh_peer_at env n g bound m l vs peers bodies i us args ls js /\
      lh_supplied_prefix k y env n g bound z (EL i peers) us (lh_recur_args args ls js a) t
      ==> E (lh_call (EL i peers) us (lh_recur_args args ls js a)) = ans ((i,MAP E js),E a)) /\
    (!s f. lh_applicable sys (s,f) ==>
       let j = lh_row_number k s and ys = lh_stored k ev d rows s f F in
       let ss = lh_row_shapes vs j and read = lh_eval k pub rho (lh_row_values d (APPEND vec ys)) in
       LENGTH ss = LENGTH ys /\
       lh_stored k ev d rows s (ans o lh_input_at sys (s,f)) T =
         MAP (\i. read (lh_recur_call (lh_formals m) vs peers (LENGTH ss) i (EL i ss)))
           (lh_children ss)) /\
    (!i j tag vs' qs ys js t.
        let a = EL i vs and con = lh_row_ctor vs j in
        lh_row_at vs i j tag /\
        ALL2 lh_lequiv vs' (MAP (lh_lsub (lh_actuals us)) (lh_levels a)) /\
        MAP E qs = MAP E (MAP (lh_open_many args o lh_inst (lh_actuals us)) (lh_fixed_args a)) /\
        LENGTH ys = LENGTH (lh_fields con) /\
        lh_supplied_prefix k y env n g bound z (lh_cname con) vs' (APPEND qs ys) t /\
        MAP E js = MAP E (MAP (lh_open_many (APPEND args ys) o lh_inst (lh_actuals us)) (lh_results con))
        ==> (lh_k_guard vs a con ==>
              E (lh_call (lh_name (lh_owner a)) vs' (APPEND qs js)) IN lh_class k 0) /\
            ?s f. lh_applicable sys (s,f) /\ lh_row_number k s = j /\
                  lh_out sys (s,f) = ((i,MAP E js),E (lh_call (lh_cname con) vs' (APPEND qs ys))) /\
                  lh_stored k ev d rows s f F = MAP E ys)
    ==> lh_peer_instance k y env n g bound z m l vs peers bodies us args ls`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[LH_PEER_INSTANCE; LET_DEF; LET_END_DEF] THEN
  MAP_EVERY EXISTS_TAC [`ev:(num->A)->lh_term->A`;
    `lh_row_values (\i:num. lh_star (k:num->A->bool)) (MAP (lh_eval k y g z) args)`;
    `lh_row_range vs`;`rows:num->lh_slot list`;`lh_row_index vs`;`result:num->lh_term list`;
    `node:A->(A->A)->A`;
    `\p. lh_el (k:num->A->bool) (lh_motive_code k (MAP (lh_eval k y g z) ls) (FST p) (SND p))`;
    `\j. EL (LENGTH (vs:lh_view list) + j) (MAP (lh_eval (k:num->A->bool) y g z) ls)`] THEN
  BETA_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`;`js:lh_term list`;`z':lh_term`;`t:lh_term`]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && is_var(lhand(concl th))))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`;`j:num`;`idx:num`;`vs':lh_level list`;
    `qs:lh_term list`;`xs:lh_term list`;`js:lh_term list`;`t:lh_term`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `shape:A`
    (X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_ROW_AT]) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`shape:A`;`f:A->A`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && is_const(fst(strip_comb(lhand(concl th)))) &&
     fst(dest_const(fst(strip_comb(lhand(concl th))))) = "lh_stored"
    then REWRITE_TAC[th; ASSUME `lh_row_number (k:num->A->bool) shape = j`; LENGTH_MAP]
    else failwith "fields") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vector")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]] THEN
  MAP_EVERY EXISTS_TAC [`shape:A`;`f:A->A`] THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC LH_SUPPLIED_METHOD THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REMOVE_THEN "vector" SUBST1_TAC THEN CONV_TAC SYM_CONV] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `j < LENGTH (lh_rows vs)`) o SPEC `j:num`) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`g:num->num`;`z:num->A`;
    `us:lh_level list`;`args:lh_term list`;`ls:lh_term list`;`xs:lh_term list`;
    `pub:lh_symbol->A list->A`;`rho:num->num`;`\j:num. lh_star (k:num->A->bool)`;
    `S:lh_symbol->bool`;`m:num`;`vs:lh_view list`;`peers:num list`;`j:num`]
    LH_SUPPLIED_RECURSION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]);;
