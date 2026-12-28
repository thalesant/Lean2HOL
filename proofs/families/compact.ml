(* Recover witnesses without changing the stage 5 admissibility tests.
   The compact index arguments are checked successively, with exactly
   the same embeddings and opening operations as in lh_compact_args. *)
let LH_ARG_TRACE = new_recursive_definition list_RECURSION
 `(!p q g k w xs ys js ts.
     lh_arg_trace p q g k w xs ys [] js ts <=> js = [] /\ ts = []) /\
  (!p q g k w xs ys e es js ts.
     lh_arg_trace p q g k w xs ys (CONS e es) js ts <=>
     ?a j b rest tail. e = lh_assume a /\ js = CONS j rest /\ ts = CONS b tail /\
       lh_has q k b (lh_open_many ys a) /\
       p (lh_eq g j (lh_rename w b) (lh_open_many xs a)) /\
       lh_arg_trace p q g k w (APPEND xs [j]) (APPEND ys [b]) es rest tail)`;;

let LH_ARG_RECOVER = prove
 (`!es p q g k w xs ys js.
    lh_compact_args p q g k w xs ys es js <=>
    ?ts. lh_arg_trace p q g k w xs ys es js ts`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_COMPACT_ARGS; LH_ARG_TRACE] THEN
  MESON_TAC[]);;

let LH_ENDPOINT_TRACE = new_definition
 `lh_endpoint_trace e m r cap p q fs ps g k w i js a ts <=>
    lh_endpoint e m r cap p q fs ps g k w i js a /\
    lh_arg_trace p q g k w
      (lh_vars (LENGTH ps) (LENGTH g - LENGTH ps))
      (lh_vars (LENGTH ps) (LENGTH k - LENGTH ps))
      (lh_indices (EL i fs)) js ts`;;

let LH_ENDPOINT_RECOVER = prove
 (`!e m r cap p q fs ps g k w i js a.
    lh_endpoint e m r cap p q fs ps g k w i js a <=>
    ?ts. lh_endpoint_trace e m r cap p q fs ps g k w i js a ts`,
  REWRITE_TAC[LH_ENDPOINT_TRACE; LH_ENDPOINT; LET_DEF; LET_END_DEF;
              LH_ARG_RECOVER] THEN MESON_TAC[]);;

(* Only a marked field has recursive inputs. ds are the compact
   domains and ts are the target expressions in the final context. *)
let LH_INPUT_TRACE = new_recursive_definition list_RECURSION
 `(!e m r cap p q fs ps h g k w a i js ds ts.
    lh_input_trace e m r cap p q fs ps h g k w a [] i js ds ts <=>
      ds = [] /\ ?u b. lh_leval r u <= cap /\ lh_path p g a b (lh_sort_tm u) /\
        lh_endpoint_trace e m r cap p q fs ps g k w i js b ts) /\
  (!e m r cap p q fs ps h g k w a z zs i js ds ts.
    lh_input_trace e m r cap p q fs ps h g k w a (CONS z zs) i js ds ts <=>
      ?u b c d rest. lh_leval r u <= cap /\ z = lh_assume b /\ ds = CONS d rest /\
        lh_path p g a (lh_pi_tm b c) (lh_sort_tm u) /\
        lh_pos_domain (MAP lh_name fs) b c /\
        lh_compact_domain p q r cap h g k w b d /\
        lh_input_trace e m r cap p q fs ps h (lh_ext g b) (lh_ext k d)
                       (lh_rup w) c zs i js rest ts)`;;

let LH_INPUT_RECOVER = prove
 (`!bs e m r cap p q fs ps h g k w a i js.
    lh_expose e m r cap p q fs ps h g k w a bs (lh_child i bs js) <=>
    ?ds ts. lh_input_trace e m r cap p q fs ps h g k w a bs i js ds ts`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_EXPOSE; LH_INPUT_TRACE; distinctness "lh_shape";
              injectivity "lh_shape"; CONS_11; LH_ENDPOINT_RECOVER] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LH_SLOT_INDUCT,LH_SLOT_RECURSION = define_type
 "lh_slot = lh_given lh_term | lh_branch num (lh_term list) (lh_term list)";;

let LH_FIELD_TRACE = new_recursive_definition list_RECURSION
 `(!e m r cap p q fs ps h g k w i js ss slots ts.
    lh_field_trace e m r cap p q fs ps h g k w i js [] ss slots ts <=>
      ss = [] /\ slots = [] /\ ?a. lh_endpoint_trace e m r cap p q fs ps g k w i js a ts) /\
  (!e m r cap p q fs ps h g k w i js z zs ss slots ts.
    lh_field_trace e m r cap p q fs ps h g k w i js (CONS z zs) ss slots ts <=>
      ?a sh rest bs slot tail.
        z = lh_assume a /\ ss = CONS sh rest /\ slots = CONS slot tail /\
        lh_expose e m r cap p q fs ps h g k w a bs sh /\
        ((sh = lh_plain /\ ?b. slot = lh_given b /\
           lh_compact_domain p q r cap h g k w a b /\
           lh_field_trace e m r cap p q fs ps h (lh_ext g a) (lh_ext k b)
                          (lh_rup w) i js zs rest tail ts) \/
         (?j us ds vs. sh = lh_child j bs us /\ slot = lh_branch j ds vs /\
           lh_input_trace e m r cap p q fs ps h g k w a bs j us ds vs /\
           lh_field_trace e m r cap p q fs ps h (lh_ext g a) k
                          (SUC o w) i js zs rest tail ts)))`;;

let LH_FIELD_RECOVER = prove
 (`!zs e m r cap p q fs ps h g k w i js ss.
     lh_pos_fields e m r cap p q fs ps h g k w i js zs ss <=>
     ?slots ts. lh_field_trace e m r cap p q fs ps h g k w i js zs ss slots ts`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LH_POS_FIELDS; LH_FIELD_TRACE; LH_ENDPOINT_RECOVER] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THENL [MESON_TAC[]; ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ts:lh_term list`; `a:lh_term`; `sh:lh_shape`;
      `rest:lh_shape list`;`bs:lh_entry list`; `lh_given b`;`slots:lh_slot list`] THEN
    REPEAT (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:lh_term` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_EXPOSE_MARK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`
      (X_CHOOSE_THEN `us:lh_term list` SUBST_ALL_TAC)) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_INPUT_RECOVER]) THEN
    DISCH_THEN(X_CHOOSE_THEN `ds:lh_term list` (X_CHOOSE_THEN `vs:lh_term list` ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`ts:lh_term list`;`a:lh_term`;`lh_child j bs us`;
      `rest:lh_shape list`;`bs:lh_entry list`;`lh_branch j ds vs`;`slots:lh_slot list`] THEN
    ASM_REWRITE_TAC[distinctness "lh_shape"; injectivity "lh_shape"] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`a:lh_term`;`sh:lh_shape`;`rest:lh_shape list`;`bs:lh_entry list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`a:lh_term`;`sh:lh_shape`;`rest:lh_shape list`;`bs:lh_entry list`] THEN
    ASM_REWRITE_TAC[distinctness "lh_shape"] THEN ASM_MESON_TAC[]]);;
