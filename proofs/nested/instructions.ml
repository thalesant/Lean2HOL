(* Keep the actual row witnesses of the source step. This is merely
   the existential in lh_iota opened up, as checked by LH_SITE_CASES. *)
let LH_SITE = new_definition
 `lh_site e m r cap p g x y t
      n v vs peers rows i k j us ps ls js z a c s vs' qs xs z' carrier ra ca b d <=>
      lh_peer_at e m r cap n v vs peers rows i us ps ls js /\
      lh_row_at vs i k j /\ a = EL i vs /\ c = lh_row_ctor vs k /\
      s = lh_actuals us /\ ALL2 lh_lequiv vs' (MAP (lh_lsub s) (lh_levels a)) /\
      lh_arg_eq p g [] (lh_tinst (lh_actuals vs') (lh_pars (lh_owner a))) qs
         (MAP (lh_open_many ps o lh_inst s) (lh_fixed_args a)) /\
      LENGTH xs = LENGTH (lh_fields c) /\
      lh_arg_eq p g ps (lh_tinst s (lh_indices (lh_spec a))) js
         (MAP (lh_open_many (APPEND ps xs) o lh_inst s) (lh_results c)) /\
      carrier = lh_call (lh_name (lh_owner a)) vs' (APPEND qs js) /\
      ca = APPEND qs xs /\ z' = lh_call (lh_cname c) vs' ca /\
      lh_prefix e m r cap p g (lh_cname c) vs' ca b /\
      lh_has p g z' carrier /\ lh_has p g z carrier /\
      lh_major_mode e m r cap p g vs a c (lh_row_shapes vs k) vs' qs xs z z' carrier /\
      ra = lh_recur_args ps ls js z /\ x = lh_call (EL i peers) us ra /\
      lh_prefix e m r cap p g (EL i peers) us ra d /\
      t = lh_apply (lh_apps (EL i ls) js) z /\
      EL k rows = lh_row_body (lh_formals n) vs peers k /\
      y = lh_open_many (APPEND ps (APPEND ls xs)) (lh_inst s (EL k rows)) /\
      lh_has p g x t /\ lh_has p g y t`;;

let LH_SITE_CASES = prove
 (`!e m r cap p g x y t. lh_iota e m r cap p g x y t <=>
     ?n v vs peers rows i k j us ps ls js z a c s vs' qs xs z' carrier ra ca b d.
       lh_site e m r cap p g x y t
      n v vs peers rows i k j us ps ls js z a c s vs' qs xs z' carrier ra ca b d`,
  REWRITE_TAC[LH_IOTA; LH_SITE]);;

(* The local interface specifies how a peer reads the major, not a
   conversion principle on the right hand side. R is the generated
   row with the recursor prefix already supplied. *)
let LH_ACTION = new_definition
 `lh_action e m r cap p g vs a c ss us qs xs z z' carrier
            (N:A->bool) E P (R:A list->(num#A lh_note->bool)->A lh_note->bool) out <=>
    (z = z' /\
     P z = lh_build_notes (lh_cname c) (MAP E xs) (lh_vector_notes P xs) /\
     out = lh_read_notes (lh_cname c) (P z) R) \/
    (z = z' /\ N (E z) /\ ALL (\x. N (E x)) xs /\ out = R (MAP E xs) {}) \/
    (lh_k_guard vs a c /\ out = R [] {}) \/
    (0 < lh_leval r (lh_lsub (lh_actuals us) (lh_height (lh_owner a))) /\
     ALL (\sh. sh = lh_plain) ss /\
     lh_rebuild e m r cap p g (lh_name (lh_owner a)) us qs z xs carrier /\
     out = R (MAP E xs) (lh_vector_notes P
       (list_of_seq (\i. lh_proj_tm (lh_name (lh_owner a)) i z) (LENGTH xs))))`;;

let LH_ERASE_VECTOR = prove
 (`!N:A->bool E P xs.
    (!x. lh_admissible N (E x) (P x)) /\ ALL (\x. N (E x)) xs ==>
    lh_vector_notes P xs = {}`,
  REWRITE_TAC[LH_ADMISSIBLE; GSYM ALL_EL; LH_VECTOR_NOTES; EXTENSION; IN_ELIM_THM;
    NOT_IN_EMPTY] THEN MESON_TAC[NOT_IN_EMPTY]);;

let LH_REBUILT_LIST = prove
 (`!e m r cap p g f us qs z xs carrier.
    lh_rebuild e m r cap p g f us qs z xs carrier
    ==> xs = list_of_seq (\i. lh_proj_tm f i z) (LENGTH xs)`,
  REWRITE_TAC[LH_REBUILD] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ]);;

let LH_ACTION_FIRES = prove
 (`!e m r cap p g vs a c ss us qs xs z z' carrier N:A->bool E P R out.
    LENGTH xs = LENGTH (lh_fields c) /\ (!x. lh_admissible N (E x) (P x)) /\
    (!ys. lh_flow (R ys)) /\
    lh_action e m r cap p g vs a c ss us qs xs z z' carrier N E P R out
    ==> out = R (MAP E xs) (lh_vector_notes P xs)`,
  REWRITE_TAC[LH_ACTION] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[LH_READ_BUILD];
    ASM_MESON_TAC[LH_ERASE_VECTOR];
    SUBGOAL_THEN `xs:lh_term list = []` SUBST1_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LH_K_GUARD]) THEN
      REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_MESON_TAC[LENGTH];
      ASM_REWRITE_TAC[MAP] THEN AP_TERM_TAC THEN
      REWRITE_TAC[LH_VECTOR_NOTES; EXTENSION; IN_ELIM_THM; LENGTH; LT; NOT_IN_EMPTY]];
    FIRST_ASSUM(fun th -> let eq = MATCH_MP LH_REBUILT_LIST th in
      RULE_ASSUM_TAC(REWRITE_RULE[SYM eq])) THEN ASM_REWRITE_TAC[]]);;

let LH_PEER_PROGRAM = new_definition
 `lh_peer_program (k:num->A->bool) w r N J G d h args s n vs peers i =
    lh_row_notes k w r N J G
      (lh_row_values (lh_eval k w r d o lh_feed lh_var args))
      (lh_notes k w r N J G d h o lh_feed lh_var args)
      (lh_inst s (lh_row_body (lh_formals n) vs peers i))`;;

let LH_PEER_PROGRAM_EQ = prove
 (`!k:num->A->bool w r N J G d h ps ls s n vs peers i rows xs.
    EL i rows = lh_row_body (lh_formals n) vs peers i ==>
    lh_peer_program k w r N J G d h (APPEND ps ls) s n vs peers i
       (MAP (lh_eval k w r d) xs) (lh_vector_notes (lh_notes k w r N J G d h) xs) =
    lh_notes k w r N J G d h (lh_open_many (APPEND ps (APPEND ls xs)) (lh_inst s (EL i rows)))`,
  SIMP_TAC[LH_PEER_PROGRAM; LH_OPEN_ROW; APPEND_ASSOC]);;

let LH_PEER_INSTALLED = new_definition
 `lh_peer_installed (k:num->A->bool) w e m r cap g N J G d h <=>
    !p x y t n v vs peers rows i l j us ps ls js z a c s vs' qs xs z' carrier ra ca b u.
      (!goal. p goal ==> lh_derives e m r cap goal) /\
      lh_site e m r cap p g x y t n v vs peers rows i l j us ps ls js z a c s vs' qs xs z' carrier ra ca b u
      ==> lh_action e m r cap p g vs a c (lh_row_shapes vs l) vs' qs xs z z' carrier
            N (lh_eval k w r d) (lh_notes k w r N J G d h)
            (lh_peer_program k w r N J G d h (APPEND ps ls) s n vs peers l)
            (lh_notes k w r N J G d h x)`;;

let LH_IOTA_NOTES = prove
 (`!k:num->A->bool w e m r cap g N J G d h p x y t.
    lh_peer_installed k w e m r cap g N J G d h /\
    (!i. lh_admissible N (d i) (h i)) /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\
    lh_iota e m r cap p g x y t
    ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`,
  REWRITE_TAC[LH_PEER_INSTALLED; LH_SITE_CASES] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun premises ->
    let install,rest = CONJ_PAIR premises in
    let adm,rest = CONJ_PAIR rest in
    let support,site = CONJ_PAIR rest in
    ASSUME_TAC adm THEN
    REPEAT_TCL CHOOSE_THEN (fun step ->
      let action = MATCH_MP install (CONJ support step) in
      let conds = CONJUNCTS(REWRITE_RULE[LH_SITE] step) in
      MAP_EVERY ASSUME_TAC conds THEN
      MP_TAC(MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
         (REWRITE_RULE[CONJ_ASSOC] LH_ACTION_FIRES)) action)) site) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LH_PEER_PROGRAM; LH_ROW_FLOW; LH_NOTES_ADMISSIBLE];
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `y:lh_term`
        then SUBST1_TAC th else failwith "rhs") THEN
    MATCH_MP_TAC LH_PEER_PROGRAM_EQ THEN ASM_REWRITE_TAC[]]);;
