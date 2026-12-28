(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_PRP_LAWS; LH_PROP_CODE; LH_IDENTITY; LH_ALL_CODE; LH_IMPLIES_CODE; LH_FUNCTION_VALUE;
     LH_ARROW_EXT; LH_TWICE; LH_RELTYPE; LH_EDGE; LH_EDGES; LH_ORBIT; LH_ORBIT_EQ; LH_REL_APP;
     LH_EDGE_READ; LH_EDGE_EXT; LH_MK; LH_RANGE_Q; LH_QUOT; LH_QUOT_FIELDS; LH_QUOT_DATA;
     LH_QUOT_LAWS; LH_MK_IN; LH_CLASS_COMPARE; LH_MK_EQ; LH_QUOT_RECOVER; LH_QUOT_ZERO;
     LH_REVERSED; LH_RESPECT_CODE; LH_RESPECT_TRUE; LH_REP_Q; LH_REPRESENTED; LH_LIFT_COMPUTE;
     LH_IND_METHOD; LH_IND_COMPUTE; LH_DELIVERS; LH_NEXT_ARG; LH_DELIVERS_STEP;
     LH_RELTYPE_FORM; LH_RESPECT_FORM; LH_MOTIVE_FORM; LH_METHOD_FORM; LH_LIFT_VALUE;
     LH_QUOT_VALUE; LH_QUOT_VALUE_FULL; LH_MK_VALUE; LH_MK_VALUE_FULL; LH_QLIFT_VALUE;
     LH_QLIFT_VALUE_FULL; LH_QIND_VALUE; LH_QIND_VALUE_FULL; LH_IFF_CASES; LH_IFF_EQUAL;
     LH_SOUND_EDGE; LH_INHABITED_CASES; LH_PROPEXT; LH_PROPEXT_FULL; LH_QUOT_SOUND;
     LH_QUOT_SOUND_FULL; LH_CHOICE; LH_CHOICE_FULL; LH_DECODE_NUM; LH_COORDS; LH_COORDS_BIJ;
     LH_COUNTING; LH_NAT_COORDS; LH_BOOL_COORDS; LH_VAL; LH_EVAL_SYM; LH_NUMBERS; LH_BOOLEANS;
     LH_TRANSPORT_OP; LH_TRANSPORT_FULL; LH_PARTIAL_AGREEMENT; LH_NATIVE; LH_RESULT;
     LH_ROLE_DISTINCT; LH_RESULT_IN; LH_OP_VALUE; LH_OPERATION_FULL; LH_NUMERAL_CHAIN;
     LH_DIGIT_VALUE; LH_CLOSED_RESULT; LH_OPERATIONS; LH_OPERATIONS_INSTALL; LH_EVAL_BINARY;
     LH_TYPED_NUMBER; LH_PATTERN_READ; LH_OPEN_VALUE; LH_NUMERIC_VALUE; LH_UTF8_PREFIX;
     LH_UTF8_BYTES; LH_UTF8_NONEMPTY; LH_BYTES_UNIQUE; LH_SCALARS; LH_DECODE_UNIQUE;
     LH_BAD_UTF8; LH_LIST_AT_CHAR; LH_SCALAR_LIST; LH_STRINGS; LH_CHARS_VALUE; LH_STRING_IN;
     LH_TEXT_ROLES; LH_LITERAL_VALUE; LH_MK_AT; LH_IND_AT; LH_LIFT_AT; LH_Q_DOMAINS;
     LH_Q_REDUCE; LH_PRIMITIVES_READY; LH_REALIZE_PRIMITIVES; LH_PRIMITIVES_STABLE; LH_BELOW;
     LH_BREC; LH_PREVIOUS; LH_LOOP; LH_LOOP_CLAUSES; LH_ARROW_MAP; LH_ARROW_MAP_LAWS;
     LH_ARROW_COORDS; LH_ITER_TM; LH_RUN_REC; LH_NUM_REC; LH_REC_COORDS; LH_LINK; LH_REP_AT;
     LH_REP_ARR; LH_LINK_ITER; LH_LINK_LAM; LH_AT_NUM; LH_LINK_APP; LH_LINK_SUC; LH_USES_OP;
     LH_LINK_OP; LH_LINK_VAR; LH_LINK_NUM; LH_LINK_BOOL; LH_REP_N; LH_REP_B; LH_ADD_TERM;
     LH_ADD_BODY; LH_ADD_LINK; LH_SUBTRACT_TERM; LH_SUBTRACT_BODY; LH_SUBTRACT_LINK;
     LH_MUL_TERM; LH_MUL_BODY; LH_MUL_LINK; LH_POW_TERM; LH_POW_BODY; LH_POW_LINK; LH_BEQ_TERM;
     LH_BEQ_BODY; LH_BEQ_LINK; LH_BLE_TERM; LH_BLE_BODY; LH_BLE_LINK; LH_SHL_TERM; LH_SHL_BODY;
     LH_SHL_LINK; LH_SHR_TERM; LH_SHR_BODY; LH_SHR_LINK; LH_DIV_TERM; LH_DIV_BODY; LH_DIV_LINK;
     LH_MOD_TERM; LH_MOD_BODY; LH_MOD_LINK; LH_GCD_TERM; LH_GCD_BODY; LH_GCD_LINK;
     LH_LAND_TERM; LH_LAND_BODY; LH_LAND_LINK; LH_LOR_TERM; LH_LOR_BODY; LH_LOR_LINK;
     LH_XOR_TERM; LH_XOR_BODY; LH_XOR_LINK; LH_CASE_NUM; LH_PRED_NUM; LH_ADD_ALL;
     LH_SUBTRACT_ALL; LH_MUL_ALL; LH_POW_ALL; LH_BEQ_ALL; LH_BLE_ALL; LH_SHL_ALL; LH_SHR_ALL;
     LH_SUB_DIVMOD; LH_FUEL_DIV; LH_FUEL_MOD; LH_DIV_ALL; LH_MOD_ALL; LH_FIRST_MEASURE;
     LH_GCD_EUCLID; LH_GCD_ALL; LH_DIGITWISE; LH_DIGIT_READ; LH_LOW_DIGIT; LH_DIGIT_STEP;
     LH_DIGIT_ZERO; LH_BIT_ITER; LH_LOW_BRANCHES; LH_LAND_ALL; LH_LOR_ALL; LH_XOR_ALL;
     LH_BODY_TM; LH_BODY_DEPS; LH_NAT_PEER; LH_CATALOG; LH_CATALOG_OPEN; LH_DEPS_EARLIER;
     LH_EARLY_MATH; LH_BODY_EVAL; LH_NUMERAL_EXT; LH_CATALOG_COMPATIBLE; LH_BAD_ADD; LH_REJECT_ADD;
     LH_BAD_ADD_TYPED; LH_NUMERIC_EDGES; LH_Q_ROW; LH_Q_FLOW; LH_Q_CALL; LH_Q_BANK;
     LH_Q_CONTEXT; LH_Q_RECORDS; LH_NUM_MASK; LH_NUMERIC_WATCH; LH_STRING_NOTES;
     LH_LITERAL_WATCH; LH_PRIM_SUPPORT; LH_VAL_AGREE; LH_OPS_AGREE; LH_TEXT_AGREE;
     LH_PRIMITIVE_EXTENSION; LH_NUM_ROWS; LH_METHOD_VALUE; LH_REC_FROM_ROWS;
     LH_INSTALL_BY_NUMERALS; LH_INSTALL_NUMERIC; LH_INSTALL_WITNESS; LH_SINGLE_EDGE; LH_REVERSED_EXAMPLE;
     LH_OPEN_GUARD; LH_DECISION; LH_INSTANCE_PROJECTION; LH_QUOT_OBSERVERS; LH_QUOT_WATCH;
     LH_PRIMITIVE_WATCH] in
  if List.length results <> 252 || List.length (List.sort_uniq compare results) <> 252
  then failwith "Stage 13 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 13 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PRP_LAWS" LH_PRP_LAWS
    `!k:num->A->bool. oc_sizes k ==>
     (!b. lh_prp k b IN lh_class k 0) /\
     (!b z. z IN lh_el k (lh_prp k b) <=> b /\ z = lh_star k) /\
     (!b. lh_prp k b = lh_top k <=> b)`;
  lh_check "LH_PROP_CODE" LH_PROP_CODE
    `!k:num->A->bool a. oc_sizes k /\ a IN lh_class k 0
     ==> a = lh_prp k (lh_star k IN lh_el k a)`;
  lh_check "LH_IDENTITY" LH_IDENTITY
    `!k:num->A->bool a x id.
    oc_sizes k /\ x IN lh_el k a /\
    (!y. y IN lh_el k a ==> id y IN lh_class k 0) /\
    lh_star k IN lh_el k (id x) /\
    (!y p. y IN lh_el k a /\ p IN lh_el k (id y) ==> y = x)
    ==> !y. y IN lh_el k a ==> id y = lh_prp k (x = y)`;
  lh_check "LH_ALL_CODE" LH_ALL_CODE
    `!k:num->A->bool a p.
    oc_sizes k ==> lh_pi k a (\x. lh_prp k (p x)) =
                    lh_prp k (!x. x IN lh_el k a ==> p x)`;
  lh_check "LH_IMPLIES_CODE" LH_IMPLIES_CODE
    `!k:num->A->bool p q. oc_sizes k /\ p IN lh_class k 0
    ==> lh_arrow k p (lh_prp k q) =
        lh_prp k (lh_star k IN lh_el k p ==> q)`;
  lh_check "LH_FUNCTION_VALUE" LH_FUNCTION_VALUE
    `!k:num->A->bool i j a b f.
    oc_sizes k /\ a IN lh_class k i /\
    (!x. x IN lh_el k a ==> b x IN lh_class k j /\ f x IN lh_el k (b x))
    ==> lh_pi k a b IN lh_class k (lh_imax i j) /\
        lh_lam k a f IN lh_el k (lh_pi k a b) /\
        (!x. x IN lh_el k a ==> lh_app k (lh_lam k a f) x = f x)`;
  lh_check "LH_ARROW_EXT" LH_ARROW_EXT
    `!k:num->A->bool i j a b z w.
     oc_sizes k /\ a IN lh_class k i /\ b IN lh_class k j /\
     z IN lh_el k (lh_arrow k a b) /\ w IN lh_el k (lh_arrow k a b)
     ==> (z = w <=> !x. x IN lh_el k a ==> lh_app k z x = lh_app k w x)`;
  lh_check "LH_ORBIT_EQ" LH_ORBIT_EQ
    `!k:num->A->bool a r x y. y IN lh_el k a
    ==> (lh_orbit k a r x = lh_orbit k a r y <=> RSTC (lh_edge k a r) x y)`;
  lh_check "LH_REL_APP" LH_REL_APP
    `!k:num->A->bool i a r.
    oc_sizes k /\ a IN lh_class k i /\ r IN lh_el k (lh_reltype k a)
    ==> !x y. x IN lh_el k a /\ y IN lh_el k a ==> lh_twice k r x y IN lh_class k 0`;
  lh_check "LH_EDGE_READ" LH_EDGE_READ
    `!k:num->A->bool i a r x y. oc_sizes k /\ 0 < i /\ a IN lh_class k i /\
    x IN lh_el k a /\ y IN lh_el k a
    ==> (lh_pair k x y IN lh_edges k a r <=> lh_edge k a r x y)`;
  lh_check "LH_EDGE_EXT" LH_EDGE_EXT
    `!k:num->A->bool i a r s. oc_sizes k /\ 0 < i /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ s IN lh_el k (lh_reltype k a)
    ==> (lh_edges k a r = lh_edges k a s <=> r = s)`;
  lh_check "LH_QUOT_FIELDS" LH_QUOT_FIELDS
    `!k:num->A->bool i a r. oc_sizes k /\ 0 < i /\ a IN lh_class k i ==>
    a IN lh_stage k i /\
    lh_code k (lh_edges k a r) IN lh_stage k i /\
    lh_elts k (lh_code k (lh_edges k a r)) = lh_edges k a r /\
    (!x. lh_code k (lh_orbit k a r x) IN lh_stage k i /\
         lh_elts k (lh_code k (lh_orbit k a r x)) = lh_orbit k a r x)`;
  lh_check "LH_QUOT_DATA" LH_QUOT_DATA
    `!k:num->A->bool i a r. oc_sizes k /\ 0 < i /\ a IN lh_class k i ==>
    lh_data k i (lh_tag k 10 []) (lh_pair k a (lh_code k (lh_edges k a r)))
                (lh_code k (lh_range_q k i a r)) /\
    lh_elts k (lh_code k (lh_range_q k i a r)) = lh_range_q k i a r`;
  lh_check "LH_QUOT_LAWS" LH_QUOT_LAWS
    `!k:num->A->bool i a r. oc_sizes k /\ a IN lh_class k i ==>
    lh_quot k i a r IN lh_class k i /\
    lh_el k (lh_quot k i a r) = lh_range_q k i a r`;
  lh_check "LH_MK_IN" LH_MK_IN
    `!k:num->A->bool i a r x. oc_sizes k /\ a IN lh_class k i /\ x IN lh_el k a
    ==> lh_mk k i a r x IN lh_el k (lh_quot k i a r)`;
  lh_check "LH_CLASS_COMPARE" LH_CLASS_COMPARE
    `!k:num->A->bool i a r s x y. oc_sizes k /\ 0 < i /\ a IN lh_class k i
    ==> (lh_mk k i a r x = lh_mk k i a s y <=>
         lh_edges k a r = lh_edges k a s /\ lh_orbit k a r x = lh_orbit k a s y)`;
  lh_check "LH_MK_EQ" LH_MK_EQ
    `!k:num->A->bool i a r x y. oc_sizes k /\ a IN lh_class k i /\
    x IN lh_el k a /\ y IN lh_el k a
    ==> (lh_mk k i a r x = lh_mk k i a r y <=> RSTC (lh_edge k a r) x y)`;
  lh_check "LH_QUOT_RECOVER" LH_QUOT_RECOVER
    `!k:num->A->bool i a r s. oc_sizes k /\ 0 < i /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ s IN lh_el k (lh_reltype k a)
    ==> (lh_quot k i a r = lh_quot k i a s <=> r = s) /\
        (~(r = s) ==> DISJOINT (lh_el k (lh_quot k i a r)) (lh_el k (lh_quot k i a s)))`;
  lh_check "LH_QUOT_ZERO" LH_QUOT_ZERO
    `!k:num->A->bool a r. oc_sizes k /\ a IN lh_class k 0
    ==> lh_quot k 0 a r = a /\ (!x. lh_mk k 0 a r x = lh_star k)`;
  lh_check "LH_REVERSED" LH_REVERSED
    `!k:num->A->bool i a r s x y. oc_sizes k /\ 0 < i /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ s IN lh_el k (lh_reltype k a) /\
    x IN lh_el k a /\ y IN lh_el k a /\ ~(x = y) /\
    (!u v. lh_edge k a r u v <=> u = x /\ v = y) /\
    (!u v. lh_edge k a s u v <=> u = y /\ v = x)
    ==> RSTC (lh_edge k a r) = RSTC (lh_edge k a s) /\
        lh_mk k i a r x = lh_mk k i a r y /\
        lh_mk k i a s x = lh_mk k i a s y /\
        ~(lh_quot k i a r = lh_quot k i a s) /\
        DISJOINT (lh_el k (lh_quot k i a r)) (lh_el k (lh_quot k i a s))`;
  lh_check "LH_RESPECT_TRUE" LH_RESPECT_TRUE
    `!k:num->A->bool i a r f. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a)
    ==> lh_respect_code k a r f =
        lh_prp k (!x y. lh_edge k a r x y ==> lh_app k f x = lh_app k f y)`;
  lh_check "LH_REPRESENTED" LH_REPRESENTED
    `!k:num->A->bool i a r z. oc_sizes k /\ a IN lh_class k i /\
    z IN lh_el k (lh_quot k i a r) ==> lh_rep_q k i a r z IN lh_el k a /\
       z = lh_mk k i a r (lh_rep_q k i a r z)`;
  lh_check "LH_LIFT_COMPUTE" LH_LIFT_COMPUTE
    `!k:num->A->bool i a r f h. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ h IN lh_el k (lh_respect_code k a r f)
    ==> !x. x IN lh_el k a ==>
      lh_app k f (lh_rep_q k i a r (lh_mk k i a r x)) = lh_app k f x`;
  lh_check "LH_IND_COMPUTE" LH_IND_COMPUTE
    `!k:num->A->bool i a r p g. oc_sizes k /\ a IN lh_class k i /\
    p IN lh_el k (lh_arrow k (lh_quot k i a r) (lh_sort k 0)) /\
    g IN lh_el k (lh_ind_method k i a r p)
    ==> (!z. z IN lh_el k (lh_quot k i a r) ==> lh_star k IN lh_el k (lh_app k p z)) /\
        (!x. x IN lh_el k a ==> lh_star k = lh_app k g x)`;
  lh_check "LH_DELIVERS_STEP" LH_DELIVERS_STEP
    `!k:num->A->bool i j a b f check.
    oc_sizes k /\ a IN lh_class k i /\
    (!x. x IN lh_el k a ==> lh_delivers k j (b x) (f x) (check x))
    ==> lh_delivers k (lh_imax i j) (lh_pi k a b) (lh_lam k a f)
           (lh_next_arg k a check)`;
  lh_check "LH_RELTYPE_FORM" LH_RELTYPE_FORM
    `!k:num->A->bool i a. oc_sizes k /\ a IN lh_class k i
    ==> lh_reltype k a IN lh_class k (lh_imax i (lh_imax i (SUC 0)))`;
  lh_check "LH_RESPECT_FORM" LH_RESPECT_FORM
    `!k:num->A->bool i a r f. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) ==> lh_respect_code k a r f IN lh_class k 0`;
  lh_check "LH_MOTIVE_FORM" LH_MOTIVE_FORM
    `!k:num->A->bool i a r p. oc_sizes k /\ a IN lh_class k i /\
    p IN lh_el k (lh_arrow k (lh_quot k i a r) (lh_sort k 0))
    ==> !z. z IN lh_el k (lh_quot k i a r) ==> lh_app k p z IN lh_class k 0`;
  lh_check "LH_METHOD_FORM" LH_METHOD_FORM
    `!k:num->A->bool i a r p. oc_sizes k /\ a IN lh_class k i /\
    p IN lh_el k (lh_arrow k (lh_quot k i a r) (lh_sort k 0))
    ==> lh_ind_method k i a r p IN lh_class k 0`;
  lh_check "LH_LIFT_VALUE" LH_LIFT_VALUE
    `!k:num->A->bool i j a r b f z. oc_sizes k /\ a IN lh_class k i /\
    b IN lh_class k j /\ f IN lh_el k (lh_arrow k a b) /\ z IN lh_el k (lh_quot k i a r)
    ==> lh_app k f (lh_rep_q k i a r z) IN lh_el k b`;
  lh_check "LH_QUOT_VALUE_FULL" LH_QUOT_VALUE_FULL
    `!k:num->A->bool i. oc_sizes k
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax (lh_imax i (lh_imax i (SUC 0))) (SUC i)))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (lh_reltype k a) (\r.
       lh_sort k i)))
      (lh_quot_value k i)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (lh_reltype k a) (\r.
       (\zout. zout = lh_quot k i a r))))`;
  lh_check "LH_MK_VALUE_FULL" LH_MK_VALUE_FULL
    `!k:num->A->bool i. oc_sizes k
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax (lh_imax i (lh_imax i (SUC 0))) (lh_imax i i)))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (lh_reltype k a) (\r.
       lh_pi k a (\x.
       lh_quot k i a r))))
      (lh_mk_value k i)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (lh_reltype k a) (\r.
       lh_next_arg k a (\x.
       (\zout. zout = lh_mk k i a r x)))))`;
  lh_check "LH_QLIFT_VALUE_FULL" LH_QLIFT_VALUE_FULL
    `!k:num->A->bool i j. oc_sizes k
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax (lh_imax i (lh_imax i (SUC 0))) (lh_imax (SUC j) (lh_imax (lh_imax i j) (lh_imax 0 (lh_imax i j))))))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (lh_reltype k a) (\r.
       lh_pi k (lh_sort k j) (\b.
       lh_pi k (lh_arrow k a b) (\f.
       lh_pi k (lh_respect_code k a r f) (\h.
       lh_pi k (lh_quot k i a r) (\z.
       b)))))))
      (lh_qlift_value k i j)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (lh_reltype k a) (\r.
       lh_next_arg k (lh_sort k j) (\b.
       lh_next_arg k (lh_arrow k a b) (\f.
       lh_next_arg k (lh_respect_code k a r f) (\h.
       lh_next_arg k (lh_quot k i a r) (\z.
       (\zout. zout = lh_app k f (lh_rep_q k i a r z)))))))))`;
  lh_check "LH_QIND_VALUE_FULL" LH_QIND_VALUE_FULL
    `!k:num->A->bool i. oc_sizes k
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax (lh_imax i (lh_imax i (SUC 0))) (lh_imax (lh_imax i (SUC 0)) (lh_imax 0 (lh_imax i 0)))))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (lh_reltype k a) (\r.
       lh_pi k (lh_arrow k (lh_quot k i a r) (lh_sort k 0)) (\p.
       lh_pi k (lh_ind_method k i a r p) (\g.
       lh_pi k (lh_quot k i a r) (\z.
       lh_app k p z))))))
      (lh_qind_value k i)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (lh_reltype k a) (\r.
       lh_next_arg k (lh_arrow k (lh_quot k i a r) (lh_sort k 0)) (\p.
       lh_next_arg k (lh_ind_method k i a r p) (\g.
       lh_next_arg k (lh_quot k i a r) (\z.
       (\zout. zout = lh_star k)))))))`;
  lh_check "LH_IFF_EQUAL" LH_IFF_EQUAL
    `!k:num->A->bool eqv p q h. oc_sizes k /\ lh_iff_cases k eqv /\
    p IN lh_class k 0 /\ q IN lh_class k 0 /\ h IN lh_el k (eqv p q) ==> p = q`;
  lh_check "LH_SOUND_EDGE" LH_SOUND_EDGE
    `!k:num->A->bool i a r x y h. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ x IN lh_el k a /\ y IN lh_el k a /\
    h IN lh_el k (lh_twice k r x y) ==> lh_mk k i a r x = lh_mk k i a r y`;
  lh_check "LH_PROPEXT_FULL" LH_PROPEXT_FULL
    `!k:num->A->bool eqv. oc_sizes k /\ lh_iff_cases k eqv
    ==> lh_delivers k (lh_imax (SUC 0) (lh_imax (SUC 0) (lh_imax 0 0)))
      (lh_pi k (lh_sort k 0) (\p.
       lh_pi k (lh_sort k 0) (\q.
       lh_pi k (eqv p q) (\h.
       lh_prp k (p = q)))))
      (lh_propext k eqv)
      (lh_next_arg k (lh_sort k 0) (\p.
       lh_next_arg k (lh_sort k 0) (\q.
       lh_next_arg k (eqv p q) (\h.
       (\zout. zout = lh_star k)))))`;
  lh_check "LH_QUOT_SOUND_FULL" LH_QUOT_SOUND_FULL
    `!k:num->A->bool i. oc_sizes k
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax (lh_imax i (lh_imax i (SUC 0))) (lh_imax i (lh_imax i (lh_imax 0 0)))))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (lh_reltype k a) (\r.
       lh_pi k a (\x.
       lh_pi k a (\y.
       lh_pi k (lh_twice k r x y) (\h.
       lh_prp k (lh_mk k i a r x = lh_mk k i a r y)))))))
      (lh_quot_sound k i)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (lh_reltype k a) (\r.
       lh_next_arg k a (\x.
       lh_next_arg k a (\y.
       lh_next_arg k (lh_twice k r x y) (\h.
       (\zout. zout = lh_star k)))))))`;
  lh_check "LH_CHOICE_FULL" LH_CHOICE_FULL
    `!k:num->A->bool i ne. oc_sizes k /\ lh_inhabited_cases k i ne
    ==> lh_delivers k (lh_imax (SUC i) (lh_imax 0 i))
      (lh_pi k (lh_sort k i) (\a.
       lh_pi k (ne a) (\h.
       a)))
      (lh_choice k i ne)
      (lh_next_arg k (lh_sort k i) (\a.
       lh_next_arg k (ne a) (\h.
       (\zout. zout = (@x. x IN lh_el k a)))))`;
  lh_check "LH_COORDS_BIJ" LH_COORDS_BIJ
    `!d:A->bool en:B->A. lh_coords d en <=> BIJ en (:B) d`;
  lh_check "LH_NAT_COORDS" LH_NAT_COORDS
    `!d:A->bool z s. lh_counting d z s ==> lh_coords d (\n. ITER n s z)`;
  lh_check "LH_BOOL_COORDS" LH_BOOL_COORDS
    `!d:A->bool f t. ~(f = t) /\ (!x. x IN d <=> x = f \/ x = t)
    ==> lh_coords d (\b. if b then t else f)`;
  lh_check "LH_EVAL_SYM" LH_EVAL_SYM
    `!k:num->A->bool w r d e op. lh_eval k w r d (lh_sym e op) = lh_val w e op`;
  lh_check "LH_TRANSPORT_FULL" LH_TRANSPORT_FULL
    `!k:num->A->bool a b en:num->A f. oc_sizes k /\ a IN lh_class k 1 /\ b IN lh_class k 1 /\
    lh_coords (lh_el k a) en /\ (!m n. f m n IN lh_el k b)
    ==> lh_transport_op k a en f IN lh_el k (lh_arrow k a (lh_arrow k a b)) /\
        (!m n. lh_twice k (lh_transport_op k a en f) (en m) (en n) = f m n)`;
  lh_check "LH_PARTIAL_AGREEMENT" LH_PARTIAL_AGREEMENT
    `!k:num->A->bool a b en:num->A f g. oc_sizes k /\ a IN lh_class k 1 /\
    b IN lh_class k 1 /\ lh_coords (lh_el k a) en /\
    f IN lh_el k (lh_arrow k a (lh_arrow k a b)) /\
    g IN lh_el k (lh_arrow k a (lh_arrow k a b)) /\
    (!m n. lh_twice k f (en m) (en n) = lh_twice k g (en m) (en n))
    ==> f = g /\ (!x. x IN lh_el k a ==> lh_app k f x = lh_app k g x)`;
  lh_check "LH_RESULT_IN" LH_RESULT_IN
    `!k:num->A->bool w e en bt op.
    lh_numbers k w e en /\ (lh_compare op ==> lh_booleans k w e bt)
    ==> !m n. lh_result en bt op m n IN
       lh_el k (lh_val w e (if lh_compare op then lh_r_bool else lh_r_nat))`;
  lh_check "LH_OPERATION_FULL" LH_OPERATION_FULL
    `!k:num->A->bool w e en bt op.
    oc_sizes k /\ lh_numbers k w e en /\ (lh_compare op ==> lh_booleans k w e bt)
    ==> lh_operation_value k w e en bt op IN
        lh_el k (lh_arrow k (lh_val w e lh_r_nat) (lh_arrow k (lh_val w e lh_r_nat)
                    (lh_val w e (if lh_compare op then lh_r_bool else lh_r_nat)))) /\
        (!m n. lh_twice k (lh_operation_value k w e en bt op) (en m) (en n) =
               lh_result en bt op m n)`;
  lh_check "LH_NUMERAL_CHAIN" LH_NUMERAL_CHAIN
    `!i k:num->A->bool w r d e en t j.
    lh_numbers k w e en /\ lh_eval k w r d t = en j ==>
    lh_eval k w r d (lh_succs e i t) = en (i+j)`;
  lh_check "LH_DIGIT_VALUE" LH_DIGIT_VALUE
    `!k:num->A->bool w r d e en t n. lh_numbers k w e en /\ lh_digits e t n
    ==> lh_eval k w r d t = en n`;
  lh_check "LH_CLOSED_RESULT" LH_CLOSED_RESULT
    `!k:num->A->bool w r d e en bt op i j.
    lh_numbers k w e en /\ (lh_compare op ==> lh_booleans k w e bt)
    ==> lh_eval k w r d (lh_arith e op i j) = lh_result en bt op i j`;
  lh_check "LH_OPERATIONS_INSTALL" LH_OPERATIONS_INSTALL
    `!k:num->A->bool w e en bt. oc_sizes k /\ lh_numbers k w e en /\
    (lh_present e lh_bool_roles ==> lh_booleans k w e bt) /\
    (!op. MEM op lh_ops /\ lh_present e [op] ==>
       (lh_compare op ==> lh_present e lh_bool_roles) /\
       lh_val w e op = lh_operation_value k w e en bt op)
    ==> lh_operations k w e en bt`;
  lh_check "LH_EVAL_BINARY" LH_EVAL_BINARY
    `!k:num->A->bool w r d e op a b.
      lh_eval k w r d (lh_binary e op a b) =
      lh_twice k (lh_val w e op) (lh_eval k w r d a) (lh_eval k w r d b)`;
  lh_check "LH_TYPED_NUMBER" LH_TYPED_NUMBER
    `!k:num->A->bool w e r d en p g q.
    lh_numbers k w e en /\ lh_premises k w r q p /\ lh_fits k w r g d
    ==> !x. lh_has p g x (lh_sym e lh_r_nat) ==> ?i. lh_eval k w r d x = en i`;
  lh_check "LH_PATTERN_READ" LH_PATTERN_READ
    `!k:num->A->bool w e r d en p g.
    lh_numbers k w e en /\
    (!x. lh_has p g x (lh_sym e lh_r_nat) ==> ?i. lh_eval k w r d x = en i)
    ==> (!x. lh_zero_pat e x ==> lh_eval k w r d x = en 0) /\
        (!x y. lh_suc_pat e p g x y ==>
               ?i. lh_eval k w r d x = en (SUC i) /\ lh_eval k w r d y = en i)`;
  lh_check "LH_OPEN_VALUE" LH_OPEN_VALUE
    `!k:num->A->bool w e r d en bt p g op a b y.
    lh_operations k w e en bt /\
    (!x. lh_has p g x (lh_sym e lh_r_nat) ==> ?i. lh_eval k w r d x = en i) /\
    lh_present e [op] /\ (lh_compare op ==> lh_present e lh_bool_roles) /\
    lh_has p g a (lh_sym e lh_r_nat) /\ lh_has p g b (lh_sym e lh_r_nat) /\
    lh_open_eq e p g op a b y
    ==> lh_eval k w r d (lh_binary e op a b) = lh_eval k w r d y`;
  lh_check "LH_NUMERIC_VALUE" LH_NUMERIC_VALUE
    `!k:num->A->bool w e r d en bt p g q x y t.
    lh_operations k w e en bt /\ lh_premises k w r q p /\ lh_fits k w r g d /\
    lh_numeric e p g x y t
    ==> lh_eval k w r d x = lh_eval k w r d y`;
  lh_check "LH_UTF8_PREFIX" LH_UTF8_PREFIX
    `!m n xs ys. lh_scalar m /\ lh_scalar n /\
    APPEND (lh_utf8 m) xs = APPEND (lh_utf8 n) ys ==> m = n /\ xs = ys`;
  lh_check "LH_UTF8_BYTES" LH_UTF8_BYTES
    `!n. lh_scalar n ==> ALL (\b. b < 256) (lh_utf8 n)`;
  lh_check "LH_UTF8_NONEMPTY" LH_UTF8_NONEMPTY
    `!n xs. ~(APPEND (lh_utf8 n) xs = [])`;
  lh_check "LH_BYTES_UNIQUE" LH_BYTES_UNIQUE
    `!ns ms. ALL lh_scalar ns /\ ALL lh_scalar ms /\
    lh_concat_map lh_utf8 ns = lh_concat_map lh_utf8 ms ==> ns = ms`;
  lh_check "LH_DECODE_UNIQUE" LH_DECODE_UNIQUE
    `!bs ns. lh_decode_bytes bs ns ==> lh_scalars bs = ns`;
  lh_check "LH_BAD_UTF8" LH_BAD_UTF8
    `~(?ns. lh_decode_bytes [192;128] ns) /\
    ~lh_scalar 55296 /\ ~lh_scalar 57343 /\ ~lh_scalar 1114112 /\
    lh_decode_bytes [65;226;130;172;240;159;152;128] [65;8364;128512]`;
  lh_check "LH_CHARS_VALUE" LH_CHARS_VALUE
    `!ns k:num->A->bool w e en r d. lh_numbers k w e en ==>
    lh_eval k w r d (lh_chars e ns) = lh_scalar_list k w e en ns`;
  lh_check "LH_STRING_IN" LH_STRING_IN
    `!k:num->A->bool w e en. oc_sizes k /\ lh_numbers k w e en /\ lh_strings k w e en
    ==> !bs. w (lh_bytes bs) [] IN lh_el k (lh_val w e lh_r_str)`;
  lh_check "LH_LITERAL_VALUE" LH_LITERAL_VALUE
    `!k:num->A->bool w e en r g x y t.
    oc_sizes k /\ lh_numbers k w e en /\
    (lh_present e lh_text_roles ==> lh_strings k w e en) /\ lh_literal e x y t
    ==> lh_holds k w r g x y t`;
  lh_check "LH_MK_AT" LH_MK_AT
    `!k:num->A->bool i a r x. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ x IN lh_el k a ==>
    lh_app k (lh_twice k (lh_mk_value k i) a r) x = lh_mk k i a r x`;
  lh_check "LH_IND_AT" LH_IND_AT
    `!k:num->A->bool i a r p g x. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ x IN lh_el k a /\
    p IN lh_el k (lh_arrow k (lh_quot k i a r) (lh_sort k 0)) /\
    g IN lh_el k (lh_ind_method k i a r p)
    ==> lh_app k (lh_twice k (lh_twice k (lh_qind_value k i) a r) p g)
                 (lh_app k (lh_twice k (lh_mk_value k i) a r) x) = lh_app k g x`;
  lh_check "LH_LIFT_AT" LH_LIFT_AT
    `!k:num->A->bool i j a r b f h x. oc_sizes k /\ a IN lh_class k i /\
    r IN lh_el k (lh_reltype k a) /\ x IN lh_el k a /\ b IN lh_class k j /\
    f IN lh_el k (lh_arrow k a b) /\ h IN lh_el k (lh_respect_code k a r f)
    ==> lh_twice k (lh_twice k (lh_twice k (lh_qlift_value k i j) a r) b f) h
                 (lh_app k (lh_twice k (lh_mk_value k i) a r) x) = lh_app k f x`;
  lh_check "LH_Q_REDUCE" LH_Q_REDUCE
    `!k:num->A->bool w e m r cap p g q0 x y t d.
    oc_sizes k /\ lh_q_domains k w e m r cap /\ lh_premises k w r q0 p /\
    lh_fits k w r g d /\ lh_quot_beta e m r cap p g x y t
    ==> lh_eval k w r d x = lh_eval k w r d y`;
  lh_check "LH_REALIZE_PRIMITIVES" LH_REALIZE_PRIMITIVES
    `!k:num->A->bool w e m r cap q.
    oc_sizes k /\ lh_primitives_ready k w e m r cap
    ==> lh_primitive_laws k w e m r cap q`;
  lh_check "LH_PRIMITIVES_STABLE" LH_PRIMITIVES_STABLE
    `!k:num->A->bool w s e m r cap.
    oc_sizes k /\ (!v. lh_agrees s w v ==> lh_primitives_ready k v e m r cap)
    ==> !v q. lh_agrees s w v ==> lh_primitive_laws k v e m r cap q`;
  lh_check "LH_PREVIOUS" LH_PREVIOUS
    `!step:num->A list->A n.
    lh_brec_on step n = step n (lh_brec_stack step n) /\
    HD (lh_brec_stack step (SUC n)) = lh_brec_on step n`;
  lh_check "LH_LOOP_CLAUSES" LH_LOOP_CLAUSES
    `(!z:A step. lh_iteration z step 0 = z) /\
   (!z:A step n. lh_iteration z step (SUC n) = step n (lh_iteration z step n))`;
  lh_check "LH_ARROW_MAP_LAWS" LH_ARROW_MAP_LAWS
    `!k:num->A->bool a b en:num->A rep:B->A. oc_sizes k /\ a IN lh_class k 1 /\
    b IN lh_class k 1 /\ lh_coords (lh_el k a) (en:num->A) /\ lh_coords (lh_el k b) rep
    ==> (!f. lh_arrow_map k a en rep f IN lh_el k (lh_arrow k a b)) /\
        (!f n. lh_app k (lh_arrow_map k a en rep f) (en n) = rep (f n))`;
  lh_check "LH_ARROW_COORDS" LH_ARROW_COORDS
    `!k:num->A->bool a b en:num->A rep:B->A.
    oc_sizes k /\ a IN lh_class k 1 /\ b IN lh_class k 1 /\
    lh_coords (lh_el k a) en /\ lh_coords (lh_el k b) rep
    ==> lh_coords (lh_el k (lh_arrow k a b)) (lh_arrow_map k a en rep)`;
  lh_check "LH_REC_COORDS" LH_REC_COORDS
    `!k:num->A->bool a en rc b rep:B->A z s f.
    lh_num_rec k a en rc /\ lh_coords (lh_el k a) en /\
    b IN lh_class k 1 /\ lh_coords (lh_el k b) rep /\
    (!n x. s (en n) (rep x) = rep (f n x))
    ==> !n. lh_run_rec k a rc b (rep z) s (en n) = rep (lh_iteration z f n)`;
  lh_check "LH_REP_ARR" LH_REP_ARR
    `!k:num->A->bool w r d e en rep:B->A b.
    oc_sizes k /\ lh_numbers k w e en /\ lh_rep_at k w r d rep b ==>
    lh_rep_at k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en rep)
      (lh_arr_tm (lh_sym e lh_r_nat) b)`;
  lh_check "LH_LINK_ITER" LH_LINK_ITER
    `!k:num->A->bool w e r d en c rep:B->A b z s x v f n.
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_rep_at k w r d rep b /\ lh_link k w r d en n x /\ lh_link k w r d rep v z /\
    (!i u. lh_link k w r (lh_push (rep u) (lh_push (en i) d)) rep (f i u) s)
    ==> lh_link k w r d rep (lh_iteration v f n) (lh_iter_tm e c b z s x)`;
  lh_check "LH_LINK_LAM" LH_LINK_LAM
    `!k:num->A->bool w e r d en rep:B->A t f. lh_numbers k w e en /\
    (!i. lh_link k w r (lh_push (en i) d) rep (f i) t)
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en rep)
          f (lh_lam_tm (lh_sym e lh_r_nat) t)`;
  lh_check "LH_LINK_APP" LH_LINK_APP
    `!k:num->A->bool w e r d en rep:B->A b t x f i.
    oc_sizes k /\ lh_numbers k w e en /\ lh_rep_at k w r d rep b /\
    lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en rep) f t /\
    lh_link k w r d en i x
    ==> lh_link k w r d rep (lh_at_num f i) (lh_apply t x)`;
  lh_check "LH_LINK_SUC" LH_LINK_SUC
    `!k:num->A->bool w e en r d i t.
    lh_numbers k w e en /\ lh_link k w r d en i t
    ==> lh_link k w r d en (SUC i) (lh_apply (lh_sym e lh_r_s) t)`;
  lh_check "LH_LINK_OP" LH_LINK_OP
    `!k:num->A->bool w e r d en op i j a b.
    lh_uses_op k w e en op /\ lh_link k w r d en i a /\ lh_link k w r d en j b
    ==> lh_link k w r d en (lh_native op i j) (lh_binary e op a b)`;
  lh_check "LH_LINK_VAR" LH_LINK_VAR
    `!k:num->A->bool w r d rep:B->A v i.
    d i = rep v ==> lh_link k w r d rep v (lh_var i)`;
  lh_check "LH_LINK_NUM" LH_LINK_NUM
    `!k:num->A->bool w e r d en n. lh_numbers k w e en
    ==> lh_link k w r d en n (lh_numeral n)`;
  lh_check "LH_LINK_BOOL" LH_LINK_BOOL
    `!k:num->A->bool w e r d bt b. lh_booleans k w e bt
    ==> lh_link k w r d bt b (lh_truth e b)`;
  lh_check "LH_REP_N" LH_REP_N
    `!k:num->A->bool w e r d en. lh_numbers k w e en
   ==> lh_rep_at k w r d en (lh_sym e lh_r_nat)`;
  lh_check "LH_REP_B" LH_REP_B
    `!k:num->A->bool w e r d bt. lh_booleans k w e bt
   ==> lh_rep_at k w r d bt (lh_sym e lh_r_bool)`;
  lh_check "LH_ADD_LINK" LH_ADD_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) [])
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_add_body (lh_add_term e c)`;
  lh_check "LH_SUBTRACT_LINK" LH_SUBTRACT_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) [])
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_subtract_body (lh_subtract_term e c)`;
  lh_check "LH_MUL_LINK" LH_MUL_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_add
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_mul_body (lh_mul_term e c)`;
  lh_check "LH_POW_LINK" LH_POW_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_mul
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_pow_body (lh_pow_term e c)`;
  lh_check "LH_BEQ_LINK" LH_BEQ_LINK
    `!k:num->A->bool w e r d c en bt. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_booleans k w e bt
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en bt)) lh_beq_body (lh_eq_test_term e c)`;
  lh_check "LH_BLE_LINK" LH_BLE_LINK
    `!k:num->A->bool w e r d c en bt. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_booleans k w e bt
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en bt)) lh_ble_body (lh_ble_term e c)`;
  lh_check "LH_SHL_LINK" LH_SHL_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_mul
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_shl_body (lh_shl_term e c)`;
  lh_check "LH_SHR_LINK" LH_SHR_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_div
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_shr_body (lh_shr_term e c)`;
  lh_check "LH_DIV_LINK" LH_DIV_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_subtract
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_div_body (lh_div_term e c)`;
  lh_check "LH_MOD_LINK" LH_MOD_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_subtract
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_mod_body (lh_mod_term e c)`;
  lh_check "LH_GCD_LINK" LH_GCD_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_mod
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_gcd_body (lh_gcd_term e c)`;
  lh_check "LH_LAND_LINK" LH_LAND_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_div /\
    lh_uses_op k w e en lh_r_add /\
    lh_uses_op k w e en lh_r_mod
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_land_body (lh_land_term e c)`;
  lh_check "LH_LOR_LINK" LH_LOR_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_div /\
    lh_uses_op k w e en lh_r_add /\
    lh_uses_op k w e en lh_r_mod
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_lor_body (lh_lor_term e c)`;
  lh_check "LH_XOR_LINK" LH_XOR_LINK
    `!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_div /\
    lh_uses_op k w e en lh_r_add /\
    lh_uses_op k w e en lh_r_mod
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_xor_body (lh_xor_term e c)`;
  lh_check "LH_CASE_NUM" LH_CASE_NUM
    `!x:A y n. lh_iteration x (\i v. y) n = if n = 0 then x else y`;
  lh_check "LH_PRED_NUM" LH_PRED_NUM
    `!n. lh_iteration 0 (\p q. p) n = PRE n`;
  lh_check "LH_ADD_ALL" LH_ADD_ALL
    `!x y. lh_add_body x y = x + y`;
  lh_check "LH_SUBTRACT_ALL" LH_SUBTRACT_ALL
    `!x y. lh_subtract_body x y = x - y`;
  lh_check "LH_MUL_ALL" LH_MUL_ALL
    `!x y. lh_mul_body x y = x * y`;
  lh_check "LH_POW_ALL" LH_POW_ALL
    `!x y. lh_pow_body x y = x EXP y`;
  lh_check "LH_BEQ_ALL" LH_BEQ_ALL
    `!x y. lh_beq_body x y <=> x = y`;
  lh_check "LH_BLE_ALL" LH_BLE_ALL
    `!x y. lh_ble_body x y <=> x <= y`;
  lh_check "LH_SHL_ALL" LH_SHL_ALL
    `!x y. lh_shl_body x y = x * 2 EXP y`;
  lh_check "LH_SHR_ALL" LH_SHR_ALL
    `!x y. lh_shr_body x y = x DIV (2 EXP y)`;
  lh_check "LH_SUB_DIVMOD" LH_SUB_DIVMOD
    `!m n. ~(n = 0) /\ n <= m
    ==> m DIV n = SUC ((m-n) DIV n) /\ m MOD n = (m-n) MOD n`;
  lh_check "LH_FUEL_DIV" LH_FUEL_DIV
    `!k y x. ~(y = 0) /\ x < k ==>
    lh_iteration (\m. 0)
      (\i prev m. if y - m = 0 then SUC (prev (m-y)) else 0) k x = x DIV y`;
  lh_check "LH_FUEL_MOD" LH_FUEL_MOD
    `!k y x. ~(y = 0) /\ x < k ==>
    lh_iteration (\m. 0)
      (\i prev m. if y - m = 0 then prev (m-y) else m) k x = x MOD y`;
  lh_check "LH_DIV_ALL" LH_DIV_ALL
    `!x y. lh_div_body x y = x DIV y`;
  lh_check "LH_MOD_ALL" LH_MOD_ALL
    `!x y. lh_mod_body x y = x MOD y`;
  lh_check "LH_FIRST_MEASURE" LH_FIRST_MEASURE
    `!step:(num->num->num)->num->num->num f.
    (!x y g. (!u v. u < x ==> g u v = f u v) ==> step g x y = f x y)
    ==> !x y. lh_iteration (\m n. 0) (\i g. step g) (SUC x) x y = f x y`;
  lh_check "LH_GCD_EUCLID" LH_GCD_EUCLID
    `!x y. gcd(x,y) = gcd(y MOD x,x)`;
  lh_check "LH_GCD_ALL" LH_GCD_ALL
    `!x y. lh_gcd_body x y = gcd(x,y)`;
  lh_check "LH_DIGIT_READ" LH_DIGIT_READ
    `!f. ~f F F ==>
    !m n i. (i IN bitset (lh_digitwise f m n) <=> f (i IN bitset m) (i IN bitset n))`;
  lh_check "LH_LOW_DIGIT" LH_LOW_DIGIT
    `(!m. 0 IN bitset m <=> m MOD 2 = 1) /\
   (!m i. SUC i IN bitset m <=> i IN bitset (m DIV 2))`;
  lh_check "LH_DIGIT_STEP" LH_DIGIT_STEP
    `!f. ~f F F ==> !m n.
    lh_digitwise f m n =
    2 * lh_digitwise f (m DIV 2) (n DIV 2) +
          (if f (m MOD 2 = 1) (n MOD 2 = 1) then 1 else 0)`;
  lh_check "LH_DIGIT_ZERO" LH_DIGIT_ZERO
    `!f. ~f F F ==>
   (!n. lh_digitwise f 0 n = if f F T then n else 0) /\
   (!m. lh_digitwise f m 0 = if f T F then m else 0)`;
  lh_check "LH_BIT_ITER" LH_BIT_ITER
    `!f. ~f F F ==> !x y.
    lh_iteration (\m n. 0) (\i prev m n.
      if m = 0 then (if f F T then n else 0) else
      if n = 0 then (if f T F then m else 0) else
      (prev (m DIV 2) (n DIV 2) + prev (m DIV 2) (n DIV 2)) +
        (if f (m MOD 2 = 1) (n MOD 2 = 1) then 1 else 0)) (SUC x) x y =
      lh_digitwise f x y`;
  lh_check "LH_LOW_BRANCHES" LH_LOW_BRANCHES
    `!m n.
    (if m MOD 2 = 0 then 0 else n MOD 2) =
      (if m MOD 2 = 1 /\ n MOD 2 = 1 then 1 else 0) /\
    (if m MOD 2 = 0 then n MOD 2 else 1) =
      (if m MOD 2 = 1 \/ n MOD 2 = 1 then 1 else 0) /\
    (if m MOD 2 = 0 then n MOD 2 else if n MOD 2 = 0 then 1 else 0) =
      (if ~(m MOD 2 = 1 <=> n MOD 2 = 1) then 1 else 0)`;
  lh_check "LH_LAND_ALL" LH_LAND_ALL
    `!x y. lh_land_body x y = binarysum (bitset x INTER bitset y)`;
  lh_check "LH_LOR_ALL" LH_LOR_ALL
    `!x y. lh_lor_body x y = binarysum (bitset x UNION bitset y)`;
  lh_check "LH_XOR_ALL" LH_XOR_ALL
    `!x y. lh_xor_body x y =
          binarysum ((bitset x DIFF bitset y) UNION (bitset y DIFF bitset x))`;
  lh_check "LH_CATALOG_OPEN" LH_CATALOG_OPEN
    `!e r cap op name n a t out.
    lh_transaction lh_catalog e r cap (lh_builtin op name n a (lh_open_def t)) out <=>
    lh_ordinary_ok e r cap name n a (lh_open_def t) /\ lh_prim_scheme e op n a /\
    (!i. ~MEM (lh_roleof op i) e) /\ lh_catalog e op name t /\
    out = APPEND e [lh_sig name n a;lh_roleof op name;lh_delta name n t]`;
  lh_check "LH_DEPS_EARLIER" LH_DEPS_EARLIER
    `!op. MEM op lh_ops ==> ~MEM op (lh_body_deps op) /\
    (!j. MEM j (lh_body_deps op) ==> MEM j lh_ops /\ ~lh_compare j)`;
  lh_check "LH_EARLY_MATH" LH_EARLY_MATH
    `!k:num->A->bool w e en bt op.
    lh_operations k w e en bt /\ MEM op lh_ops /\ lh_present e (lh_body_deps op)
    ==> ALL (lh_uses_op k w e en) (lh_body_deps op)`;
  lh_check "LH_BODY_EVAL" LH_BODY_EVAL
    `!k:num->A->bool w e r d c en bt op.
    oc_sizes k /\ lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    (lh_compare op ==> lh_booleans k w e bt) /\
    ALL (lh_uses_op k w e en) (lh_body_deps op) /\ MEM op lh_ops
    ==> lh_eval k w r d (lh_body_tm e c op) = lh_operation_value k w e en bt op`;
  lh_check "LH_NUMERAL_EXT" LH_NUMERAL_EXT `!k:num->A->bool a b en u v.
    oc_sizes k /\ a IN lh_class k 1 /\ b IN lh_class k 1 /\
    lh_coords (lh_el k a) (en:num->A) /\
    u IN lh_el k (lh_arrow k a (lh_arrow k a b)) /\
    v IN lh_el k (lh_arrow k a (lh_arrow k a b))
    ==> (u = v <=> !i j. lh_twice k u (en i) (en j) = lh_twice k v (en i) (en j))`;
  lh_check "LH_INSTALL_BY_NUMERALS" LH_INSTALL_BY_NUMERALS `!k:num->A->bool w e cap s js c op t en bt.
    let r = lh_from_list [] in
    let a = lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
             (lh_sym e (if lh_compare op then lh_r_bool else lh_r_nat))) in
    let v = lh_operation_value k w e en bt op in
    oc_sizes k /\ lh_realization k w e 0 r cap /\ lh_derives e 0 r cap (lh_eq [] t t a) /\
    lh_numbers k w e en /\ (lh_compare op ==> lh_booleans k w e bt) /\
    lh_signature k w r js /\ ALL (lh_supported s r) js /\ ~(lh_global c [] IN s) /\
    lh_reads s r a /\ lh_reads s r t
    ==> (lh_signature k (lh_put w (lh_global c []) v) r
           (APPEND js (lh_body_entries T c [] a t)) <=>
         !i j. lh_twice k (lh_eval k w r (\n. lh_star k) t) (en i) (en j) =
               lh_result en bt op i j)`;
  lh_check "LH_CATALOG_COMPATIBLE" LH_CATALOG_COMPATIBLE `!k:num->A->bool w e op name t en bt.
    oc_sizes k /\ lh_catalog e op name t /\ lh_operations k w e en bt /\
    (!r b x y a. lh_derives e 0 r b (lh_eq [] x y a) ==> lh_holds k w r [] x y a) /\
    (!c. lh_nat_peer e c ==>
         lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []))
    ==> !r d. lh_eval k w r d t = lh_operation_value k w e en bt op /\
        (!x. lh_app k (lh_eval k w r d t) x = lh_app k (lh_operation_value k w e en bt op) x) /\
        (!m n. lh_twice k (lh_eval k w r d t) (en m) (en n) = lh_result en bt op m n)`;
  lh_check "LH_REJECT_ADD" LH_REJECT_ADD `!k:num->A->bool w e name en bt.
    oc_sizes k /\ lh_operations k w e en bt /\
    (!r b x y a. lh_derives e 0 r b (lh_eq [] x y a) ==> lh_holds k w r [] x y a) /\
    (!c. lh_nat_peer e c ==>
         lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []))
    ==> ~lh_catalog e lh_r_add name (lh_bad_add e)`;
  lh_check "LH_BAD_ADD_TYPED" LH_BAD_ADD_TYPED
    `!k:num->A->bool w e en bt r d. oc_sizes k /\ lh_numbers k w e en ==>
    lh_eval k w r d (lh_bad_add e) IN
     lh_el k (lh_arrow k (lh_val w e lh_r_nat)
               (lh_arrow k (lh_val w e lh_r_nat) (lh_val w e lh_r_nat))) /\
    lh_twice k (lh_eval k w r d (lh_bad_add e)) (en 1) (en 0) = en 0 /\
    ~(lh_eval k w r d (lh_bad_add e) = lh_operation_value k w e en bt lh_r_add)`;
  lh_check "LH_NUMERIC_EDGES" LH_NUMERIC_EDGES
    `(!m. lh_div_body m 0 = 0 /\ lh_mod_body m 0 = m) /\
    lh_pow_body 0 0 = 1 /\ lh_gcd_body 0 0 = 0 /\ lh_subtract_body 2 5 = 0`;
  lh_check "LH_Q_FLOW" LH_Q_FLOW
    `!j slot xs:A list p:(X->bool)->num->A lh_note->bool.
    (!i. lh_flow (\s. p s i)) ==> lh_flow (\s. lh_q_row j slot xs (p s))`;
  lh_check "LH_Q_CALL" LH_Q_CALL
    `!N:A->bool j slot xs p n x u. lh_admissible N x u ==>
    lh_ask (lh_curry_notes N (lh_q_row j slot) xs p (SUC n)) x u =
    lh_curry_notes N (lh_q_row j slot) (CONS x xs) (lh_push u p) n`;
  lh_check "LH_Q_RECORDS" LH_Q_RECORDS
    `!k:num->A->bool w r d N J G h e j u a rel x f y.
    (!i. lh_admissible N (d i) (h i)) /\
    lh_q_context N (lh_eval k w r d) G e r j u a rel x f /\
    ((?p g. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;p;g] /\ y = lh_apply g x) \/
     (?v b l z. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;z] /\ y = lh_apply l x))
    ==> lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h)
         (lh_apply f (lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x])) y`;
  lh_check "LH_NUMERIC_WATCH" LH_NUMERIC_WATCH
    `!k:num->A->bool w e m r cap N d g p x y t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_primitives_ready k w e m r cap /\ lh_num_mask k w e N /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_numeric e p g x y t
    ==> N (lh_eval k w r d x)`;
  lh_check "LH_LITERAL_WATCH" LH_LITERAL_WATCH
    `!k:num->A->bool w e m r cap N J G d h x y t.
    oc_sizes k /\ lh_primitives_ready k w e m r cap /\ lh_num_mask k w e N /\
    (lh_present e lh_text_roles ==> lh_string_notes k w e r N J G d h) /\ lh_literal e x y t
    ==> N (lh_eval k w r d x) \/
        ?bs. x = lh_string bs /\ G (lh_bytes bs) = lh_notes k w r N J G d h y`;
  lh_check "LH_VAL_AGREE" LH_VAL_AGREE
    `!e s w:lh_symbol->A list->A v.
    lh_prim_support e s /\ lh_agrees s w v
    ==> !op. lh_present e [op] ==> lh_val v e op = lh_val w e op`;
  lh_check "LH_OPS_AGREE" LH_OPS_AGREE
    `!k:num->A->bool w v e en bt s.
    lh_prim_support e s /\ lh_agrees s w v /\ lh_present e lh_nat_roles /\
    lh_operations k w e en bt ==> lh_operations k v e en bt`;
  lh_check "LH_TEXT_AGREE" LH_TEXT_AGREE
    `!k:num->A->bool w v e en s.
    lh_prim_support e s /\ lh_agrees s w v /\ lh_present e lh_nat_roles /\
    lh_present e lh_text_roles /\ lh_strings k w e en ==> lh_strings k v e en`;
  lh_check "LH_PRIMITIVE_EXTENSION" LH_PRIMITIVE_EXTENSION
    `!k:num->A->bool w e m r cap s.
    oc_sizes k /\ lh_prim_support e s /\ lh_primitives_ready k w e m r cap /\
    (!v. lh_agrees s w v ==> lh_q_domains k v e m r cap)
    ==> !v q. lh_agrees s w v ==> lh_primitive_laws k v e m r cap q`;
  lh_check "LH_METHOD_VALUE" LH_METHOD_VALUE
    `!k:num->A->bool a b s. oc_sizes k /\ a IN lh_class k 1 /\ b IN lh_class k 1 /\
    (!u v. u IN lh_el k a /\ v IN lh_el k b ==> s u v IN lh_el k b)
    ==> lh_delivers k (lh_imax 1 (lh_imax 1 1)) (lh_arrow k a (lh_arrow k b b))
         (lh_lam k a (\u. lh_lam k b (s u)))
         (lh_next_arg k a (\u. lh_next_arg k b (\v w. w = s u v)))`;
  lh_check "LH_REC_FROM_ROWS" LH_REC_FROM_ROWS
    `!k:num->A->bool a en rc. oc_sizes k /\ a IN lh_class k 1 /\
    lh_coords (lh_el k a) en /\ lh_num_rows k a en rc
    ==> lh_num_rec k a en rc`;
  lh_check "LH_INSTALL_NUMERIC" LH_INSTALL_NUMERIC `!k:num->A->bool w e cap s js name a t op out en bt.
    oc_sizes k /\ (!r b. lh_realization k w e 0 r b) /\
    lh_transaction lh_catalog e (lh_from_list []) cap (lh_builtin op name 0 a (lh_open_def t)) out /\
    lh_operations k w e en bt /\
    (!c. lh_nat_peer e c ==> lh_num_rows k (lh_val w e lh_r_nat) en (w (lh_global c [1]) [])) /\
    lh_signature k w (lh_from_list []) js /\ ALL (lh_supported s (lh_from_list [])) js /\
    ~(lh_global name [] IN s) /\ lh_reads s (lh_from_list []) a /\ lh_reads s (lh_from_list []) t
    ==> lh_signature k (lh_put w (lh_global name []) (lh_operation_value k w e en bt op))
         (lh_from_list []) (APPEND js (lh_body_entries T name [] a t))`;
  lh_check "LH_INSTALL_WITNESS" LH_INSTALL_WITNESS
    `!k:num->A->bool w r s js c ns a i b x test.
    lh_signature k w r js /\ ALL (lh_supported s r) js /\
    ~(lh_global c ns IN s) /\ lh_reads s (lh_from_list ns) a /\
    (!d. lh_eval k w (lh_from_list ns) d a = b) /\ lh_delivers k i b x test
    ==> lh_signature k (lh_put w (lh_global c ns) x) r (APPEND js [lh_value_req c ns a])`;
  lh_check "LH_SINGLE_EDGE" LH_SINGLE_EDGE
    `!k:num->A->bool i a u v. oc_sizes k /\ a IN lh_class k i /\
    u IN lh_el k a /\ v IN lh_el k a ==>
    ?r. r IN lh_el k (lh_reltype k a) /\ (!x y. lh_edge k a r x y <=> x = u /\ y = v)`;
  lh_check "LH_REVERSED_EXAMPLE" LH_REVERSED_EXAMPLE
    `!k:num->A->bool. oc_sizes k ==> ?r s.
    r IN lh_el k (lh_reltype k (lh_sort k 0)) /\
    s IN lh_el k (lh_reltype k (lh_sort k 0)) /\
    RSTC (lh_edge k (lh_sort k 0) r) = RSTC (lh_edge k (lh_sort k 0) s) /\
    ~(lh_quot k 1 (lh_sort k 0) r = lh_quot k 1 (lh_sort k 0) s) /\
    DISJOINT (lh_el k (lh_quot k 1 (lh_sort k 0) r))
             (lh_el k (lh_quot k 1 (lh_sort k 0) s))`;
  lh_check "LH_OPEN_GUARD" LH_OPEN_GUARD
    `!e p g u. lh_suc_pat e p g (lh_apply (lh_sym e lh_r_s) u) u <=>
              lh_has p g u (lh_sym e lh_r_nat)`;
  lh_check "LH_DECISION" LH_DECISION
    `!k:num->A->bool p b h yes:A->B no:A->B.
    oc_sizes k /\ h IN lh_el k (lh_prp k (if b then p else ~p)) ==>
    (b <=> p) /\ (if b then yes h else no h) =
                 (if p then yes (lh_star k) else no (lh_star k))`;
  lh_check "LH_INSTANCE_PROJECTION" LH_INSTANCE_PROJECTION
    `!k:num->A->bool op x y. oc_sizes k /\ lh_valid k op ==>
    lh_twice k (lh_proj k (lh_tuple k [op]) 0) x y = lh_twice k op x y`;
  lh_check "LH_QUOT_WATCH" LH_QUOT_WATCH
    `!k:num->A->bool w e m r cap g N J G d h p x y t.
    (!i. lh_admissible N (d i) (h i)) /\ lh_quot_observers k w e m r cap g N G d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\ lh_quot_beta e m r cap p g x y t
    ==> lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h) x y`;
  lh_check "LH_PRIMITIVE_WATCH" LH_PRIMITIVE_WATCH
    `!k:num->A->bool w e m r cap g N J G d h.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_primitives_ready k w e m r cap /\ (lh_present e lh_nat_roles ==> lh_num_mask k w e N) /\
    lh_quot_observers k w e m r cap g N G d /\
    (lh_present e lh_text_roles ==> lh_string_notes k w e r N J G d h) /\
    (!i. lh_admissible N (d i) (h i)) /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7) /\
    (!i a y. lh_local g i (lh_define a y) ==> h i = lh_notes k w r N J G d h y) /\
    (!c n us b a. lh_decl e m r cap c us a /\ MEM (lh_delta c n b) e
        ==> G (lh_global c (MAP (lh_leval r) us)) =
            lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)) /\
    lh_peer_installed k w e m r cap g N J G d h /\
    (!p x y t. (!goal. p goal ==> lh_derives e m r cap goal) /\
       lh_proj_beta e m r cap p g x y t
       ==> lh_proj_table J (lh_eval k w r d) (lh_notes k w r N J G d h) x y)
    ==> lh_watch k w e m r cap g N J G d h`;;
