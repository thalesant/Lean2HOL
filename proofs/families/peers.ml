(* Read the generated source row without reducing a recursive call. *)
let LH_OPEN_FIELDS = prove
 (`!xs ps ls s. MAP (lh_open_many (APPEND ps (APPEND ls xs)) o lh_inst s)
                      (lh_vars (LENGTH xs) 0) = xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VARS; GSYM MAP_REVERSE] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REVERSE_REVERSE] THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ; LENGTH_REVERSE] THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ; o_THM; LH_INST; LH_MAP_LEVELS;
    LH_OPEN_MANY; LH_SUB; LH_FEED_APPEND; ADD_CLAUSES; LH_FEED_AT]);;

let LH_OPEN_METHOD = prove
 (`!xs ps ls s vs j. j < LENGTH (lh_rows vs) /\ LENGTH ls = lh_width vs ==>
   lh_open_many (APPEND ps (APPEND ls xs))
      (lh_inst s (lh_select_method vs j (LENGTH xs))) =
   EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_WIDTH; LH_SELECT_METHOD; LH_AT_POS;
    LH_OPEN_MANY; LH_INST; LH_MAP_LEVELS; LH_SUB; LH_FEED_APPEND] THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `(LENGTH (xs:lh_term list) + LENGTH (lh_rows vs)) - SUC j =
     LENGTH xs + (LENGTH (lh_rows vs) - SUC j)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[LH_FEED_TAIL] THEN MATCH_MP_TAC LH_FEED_AT THEN ASM_ARITH_TAC]);;

let LH_ROW_ARGS = new_definition
 `lh_row_args vs peers n j ps ls xs us =
    let ss = lh_row_shapes vs j in
    MAP (lh_open_many (APPEND ps (APPEND ls xs)) o lh_inst (lh_actuals us))
       (MAP (\i. lh_recur_call (lh_formals n) vs peers (LENGTH ss) i (EL i ss))
            (lh_children ss))`;;

let LH_OPEN_APPS = prove
 (`!xs ys s f. lh_open_many ys (lh_inst s (lh_apps f xs)) =
      lh_apps (lh_open_many ys (lh_inst s f)) (MAP (lh_open_many ys o lh_inst s) xs)`,
  REWRITE_TAC[LH_OPEN_MANY; LH_INST; LH_APPS_MAP; LH_APPS_SUB; GSYM MAP_o]);;

let LH_EVAL_ROW = prove
 (`!k:num->A->bool w r d vs peers n j ps ls xs us.
    j < LENGTH (lh_rows vs) /\ LENGTH ls = lh_width vs /\
    LENGTH (lh_row_shapes vs j) = LENGTH xs ==>
    lh_eval k w r d
      (lh_open_many (APPEND ps (APPEND ls xs))
         (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers j))) =
    lh_run_args k (lh_eval k w r d (EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls)))
      (APPEND (MAP (lh_eval k w r d) xs)
        (MAP (lh_eval k w r d) (lh_row_args vs peers n j ps ls xs us)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_ROW_BODY; LH_ROW_ARGS; LET_DEF; LET_END_DEF;
    LH_OPEN_APPS; LH_RUN_APPS; MAP_APPEND; LH_OPEN_METHOD; LH_OPEN_FIELDS]);;

let LH_ARGUMENT_VALUES = prove
 (`!es k:num->A->bool w r p q g d acc xs ys.
    lh_premises k w r q p /\ lh_fits k w r g d /\ lh_arg_eq p g acc es xs ys
    ==> MAP (lh_eval k w r d) xs = MAP (lh_eval k w r d) ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ARG_EQ] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MAP; CONS_11] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PREM_EQ; LH_AT_VALUE]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let LH_STORED_ROW_VALUE = prove
 (`!k:num->A->bool w e n r cap ps vs v peers j i c l ss rhs d.
    oc_sizes k /\ lh_realization k w e n r cap /\
    lh_row_check e n r cap ps vs v peers j (i,c,l,ss,rhs) /\
    lh_fits k w r (APPEND (lh_shared ps vs v)
       (lh_tren (\a. lh_width vs + a) (lh_fields (lh_row_ctor vs j)))) d
    ==> l = j /\ lh_eval k w r d (lh_row_body (lh_formals n) vs peers j) =
                 lh_eval k w r d rhs`,
  MESON_TAC[LH_ROW_COMPARISON; LH_RELATIVE; LH_AT_VALUE]);;

(* A suffix is the value of a partial application, even if that suffix
   is empty. The terminal function may in particular be lh_answer. *)
let LH_SUFFIX = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d es f:A->A.
    lh_suffix k v d es f [] = lh_curry_inputs k v d es f) /\
  (!k v d es f x xs. lh_suffix k v d es f (CONS x xs) =
    lh_suffix k v (lh_push x d) (TL es) (f o lh_pair k x) xs)`;;

let LH_PARTIAL = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d es:lh_term list.
    lh_partial k v d es ([]:A list) <=> T) /\
  (!k v d es x xs. lh_partial k v d es (CONS x xs) <=>
     ?a rest. es = CONS a rest /\ x IN lh_el k (v d a) /\
              lh_partial k v (lh_push x d) rest xs)`;;

let LH_PARTIAL_APPLICATION = prove
 (`!xs k:num->A->bool v d es b f.
    oc_sizes k /\ lh_input_types k v d es b /\
    (!t. t IN lh_samples k v d es ==> f t IN lh_el k (b t)) /\
    lh_partial k v d es xs ==>
    lh_run_args k (lh_curry_inputs k v d es f) xs = lh_suffix k v d es f xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_RUN_ARGS; LH_SUFFIX; LH_PARTIAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBST_ALL_TAC(ASSUME `es = CONS a (rest:lh_term list)`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_INPUT_TYPES; LH_SAMPLES; LH_IN_SIGMA]) THEN
  FIRST_X_ASSUM(fun th -> if is_conj (concl th) then STRIP_ASSUME_TAC th else failwith "types") THEN
  SUBGOAL_THEN
   `!x:A. x IN lh_el k (v d a) ==>
      (!y. y IN lh_samples k v (lh_push x d) rest ==>
         (f o lh_pair k x) y IN lh_el k ((b o lh_pair k x) y))` ASSUME_TAC THENL
   [REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `i:num`; `j:num`; `(v:(num->A)->lh_term->A) d a`;
    `\x:A. lh_input_product k v (lh_push x d) rest (b o lh_pair k x)`;
    `\x:A. lh_curry_inputs k v (lh_push x d) rest (f o lh_pair k x)`] LH_BETA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_SECTION] THEN ASM_MESON_TAC[LH_INPUT_BETA]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[TL; LH_CURRY_INPUTS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `(b:A->A) o lh_pair k h` THEN ASM_SIMP_TAC[]);;

(* A peer is installed for an entire parameter and method tuple. Its
   interpretation must cover all indices, majors and matching constructors.
   The requirements below contain no equation between a peer and a row. *)
let LH_INSTALLED_PEERS = new_definition
 `lh_installed_peers (k:num->A->bool) w e m r cap <=>
    !u n l vs peers bodies us ps ls.
    (?i js z t. lh_peer_at e m r cap n l vs peers bodies i us ps ls js /\
        lh_supplied_prefix k w e m r cap u (EL i peers) us (lh_recur_args ps ls js z) t) ==>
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

(* Specialization may change parameters, fields and indices. The
   public constructor reference in the rebuilt application is nominal. *)
let LH_ROW_OWNER = new_definition
 `lh_row_owner e m r cap <=>
    !n l vs peers bodies i us ps ls js j idx vs' a c.
      lh_peer_at e m r cap n l vs peers bodies i us ps ls js /\
      lh_row_at vs i j idx /\
      lh_single e m r cap (lh_name (lh_owner (EL i vs))) vs' a c
      ==> lh_cname c = lh_cname (lh_row_ctor vs j)`;;

let LH_PUBLIC_OPERATIONS = new_definition
 `lh_public_operations (k:num->A->bool) w e m r cap <=>
    lh_record_cases k w e m r cap /\ lh_projection_table k w e m r cap /\
    lh_builds k w e m r cap /\ lh_unique_single e m r cap /\
    lh_row_owner e m r cap /\ lh_installed_peers k w e m r cap`;;

let LH_MAJOR_VALUE = prove
 (`!k:num->A->bool w e m r cap p q g u n l vs peers bodies i us ps ls js j idx
      a c vs' qs xs z z' t.
    oc_sizes k /\ lh_public_operations k w e m r cap /\ lh_premises k w r q p /\
    lh_fits k w r g u /\ lh_peer_at e m r cap n l vs peers bodies i us ps ls js /\
    lh_row_at vs i j idx /\ a = EL i vs /\ c = lh_row_ctor vs j /\
    z' = lh_call (lh_cname c) vs' (APPEND qs xs) /\
    lh_has p g z' t /\ lh_has p g z t /\
    (lh_k_guard vs a c ==> lh_eval k w r u t IN lh_class k 0) /\
    lh_major_mode e m r cap p g vs a c (lh_row_shapes vs j) vs' qs xs z z' t
    ==> lh_eval k w r u z = lh_eval k w r u z'`,
  REWRITE_TAC[LH_PUBLIC_OPERATIONS; LH_MAJOR_MODE] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_PROOF_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`lh_eval (k:num->A->bool) w r u t`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_HAS_VALUE];
    SUBGOAL_THEN `lh_struct_eta e m r cap p g z z' t` ASSUME_TAC THENL
     [REWRITE_TAC[LH_STRUCT_ETA] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_REBUILD]) THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`lh_name (lh_owner a)`;`vs':lh_level list`;`qs:lh_term list`;
                            `xs:lh_term list`;`a':lh_family`;`c':lh_ctor`] THEN
      SUBGOAL_THEN `lh_cname c = lh_cname c'` ASSUME_TAC THENL
       [ASM_MESON_TAC[LH_ROW_OWNER]; ASM_MESON_TAC[]];
      SUBGOAL_THEN `lh_holds (k:num->A->bool) w r g z z' t` MP_TAC THENL
       [ASM_MESON_TAC[LH_PUBLIC_ETA]; ASM_MESON_TAC[LH_AT_VALUE]]]]);;

let LH_PEER_EQUATION = prove
 (`!k:num->A->bool w r u vs peers n i j ps ls js xs us z z' x y
     v d cs rows owner result node p methods shape f.
    let sys = lh_compact_rules k v d cs rows owner result node in
    let act = lh_run_method k v d rows methods in
    let ans = lh_answer sys p act in
    let ev = lh_eval k w r u in
    lh_methods sys p act /\ lh_compatible sys p act /\
    ev x = ans ((i,MAP ev js),ev z) /\ ev z = ev z' /\
    j < LENGTH (lh_rows vs) /\ LENGTH ls = lh_width vs /\
    LENGTH (lh_row_shapes vs j) = LENGTH xs /\
    y = lh_open_many (APPEND ps (APPEND ls xs))
          (lh_inst (lh_actuals us) (lh_row_body (lh_formals n) vs peers j)) /\
    lh_applicable sys (shape,f) /\ lh_row_number k shape = j /\
    lh_out sys (shape,f) = ((i,MAP ev js),ev z') /\
    methods j = ev (EL (LENGTH (lh_rows vs) - SUC j) (REVERSE ls)) /\
    lh_stored k v d rows shape f F = MAP ev xs /\
    lh_stored k v d rows shape (ans o lh_input_at sys (shape,f)) T =
        MAP ev (lh_row_args vs peers n j ps ls xs us)
    ==> ev x = ev y`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lh_compact_rules (k:num->A->bool) v d cs rows owner result node`;
    `p:(num#A list)#A->A->bool`;`lh_run_method (k:num->A->bool) v d rows methods`;
    `(shape:A,f:A->A)`] LH_ANSWER_ROW) THEN
  ASM_SIMP_TAC[LH_EVAL_ROW] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [LH_RUN_METHOD] THEN ASM_REWRITE_TAC[LH_RUN_METHOD]);;

let LH_PUBLIC_IOTA = prove
 (`!k:num->A->bool w e m r cap p q g x y t.
    oc_sizes k /\ lh_public_operations k w e m r cap /\ lh_premises k w r q p /\
    lh_iota e m r cap p g x y t ==> lh_holds k w r g x y t`,
  REWRITE_TAC[LH_IOTA; LH_HOLDS; LH_SAT] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (itlist X_CHOOSE_THEN
     [`n:num`;`l:lh_level`;`vs:lh_view list`;`peers:num list`;`bodies:lh_term list`;
      `i:num`;`j:num`;`idx:num`;`us:lh_level list`;`ps:lh_term list`;`ls:lh_term list`;
      `js:lh_term list`;`z:lh_term`;`a:lh_view`;`c:lh_ctor`;`s:num->lh_level`;
      `vs':lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`z':lh_term`;`carrier:lh_term`;
      `ra:lh_term list`;`ca:lh_term list`;`b:lh_term`;`t':lh_term`] STRIP_ASSUME_TAC)))) THEN
  X_GEN_TAC `u:num->A` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[LH_HAS_VALUE]] THEN
  SUBGOAL_THEN `lh_installed_peers (k:num->A->bool) w e m r cap` MP_TAC THENL
   [ASM_MESON_TAC[LH_PUBLIC_OPERATIONS]; ALL_TAC] THEN
  REWRITE_TAC[LH_INSTALLED_PEERS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:num->A`;`n:num`;`l:lh_level`;`vs:lh_view list`;
    `peers:num list`;`bodies:lh_term list`;`us:lh_level list`;`ps:lh_term list`;`ls:lh_term list`]) THEN
  ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`i:num`;`js:lh_term list`;`z:lh_term`;`t':lh_term`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[LH_PREFIX_VALUES]];
    ALL_TAC] THEN
  DISCH_THEN(itlist X_CHOOSE_THEN
    [`v:(num->A)->lh_term->A`;`d:num->A`;`cs:num->bool`;`rows:num->lh_slot list`;
     `owner:num->num`;`result:num->lh_term list`;`node:A->(A->A)->A`;
     `mot:(num#A list)#A->A->bool`;`methods:num->A`]
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "peer") (LABEL_TAC "row"))))) THEN
  REMOVE_THEN "peer" (MP_TAC o SPECL [`i:num`;`js:lh_term list`;`z:lh_term`;
    `ra:lh_term list`;`t':lh_term`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_MESON_TAC[LH_PREFIX_VALUES]];
    DISCH_TAC] THEN
  REMOVE_THEN "row" (MP_TAC o SPECL
    [`i:num`;`js:lh_term list`;`j:num`;`a:lh_view`;`c:lh_ctor`;`s:num->lh_level`;
     `vs':lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`z':lh_term`;
     `carrier:lh_term`;`ca:lh_term list`;`b:lh_term`;`idx:num`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC LH_ARGUMENT_VALUES THEN ASM_MESON_TAC[];
      MATCH_MP_TAC LH_PREFIX_VALUES THEN ASM_MESON_TAC[];
      MATCH_MP_TAC LH_HAS_VALUE THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r u z = lh_eval k w r u z'` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_MAJOR_VALUE THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`p:lh_goal->bool`;
      `q:lh_entry list->num->lh_term->lh_level->num->lh_term->bool`;`g:lh_entry list`;
      `n:num`;`l:lh_level`;`vs:lh_view list`;`peers:num list`;`bodies:lh_term list`;
      `i:num`;`us:lh_level list`;`ps:lh_term list`;`ls:lh_term list`;`js:lh_term list`;
      `j:num`;`idx:num`;`a:lh_view`;`c:lh_ctor`;`vs':lh_level list`;`qs:lh_term list`;
      `xs:lh_term list`;`carrier:lh_term`] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PEER_EQUATION) THEN
  MAP_EVERY EXISTS_TAC [`vs:lh_view list`;`peers:num list`;`n:num`;`i:num`;`j:num`;
    `ps:lh_term list`;`ls:lh_term list`;`js:lh_term list`;`xs:lh_term list`;`us:lh_level list`;
    `z:lh_term`;`z':lh_term`;`v:(num->A)->lh_term->A`;`d:num->A`;`cs:num->bool`;
    `rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;`node:A->(A->A)->A`;
    `mot:(num#A list)#A->A->bool`;`methods:num->A`;`shape:A`;`f:A->A`] THEN
  REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[LH_ROW_AT; LH_PEER_AT]]);;

let LH_PUBLIC_LAWS = prove
 (`!k:num->A->bool w e m r cap.
    oc_sizes k /\ lh_public_operations k w e m r cap
    ==> lh_field_contract k w e m r cap (lh_residual k w r) /\
        lh_block_laws k w e m r cap (lh_residual k w r)`,
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[LH_PUBLIC_OPERATIONS; LH_PUBLIC_FIELDS];
    REWRITE_TAC[LH_BLOCK_LAWS] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ASM_MESON_TAC[LH_PUBLIC_OPERATIONS; LH_PUBLIC_BETA];
      ASM_MESON_TAC[LH_PUBLIC_OPERATIONS; LH_PUBLIC_ETA];
      ASM_MESON_TAC[LH_PUBLIC_IOTA]]]);;

let LH_STABLE_OPERATIONS = prove
 (`!k:num->A->bool w s e m r cap.
    oc_sizes k /\
    (!v. lh_agrees s w v ==> lh_public_operations k v e m r cap /\
           lh_primitive_laws k v e m r cap (lh_residual k v r))
    ==> lh_stable k w s e m r cap`,
  REWRITE_TAC[LH_STABLE; LH_SCHEMES] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `lh_residual (k:num->A->bool) v r` THEN ASM_MESON_TAC[LH_PUBLIC_LAWS]);;
