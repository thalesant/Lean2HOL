(* Every theorem returned by the stage, including datatype packages. *)
let () =
  let results =
    [LH_CTOR_INDUCT; LH_CTOR_RECURSION; LH_FAM_INDUCT; LH_FAM_RECURSION;
     LH_SHAPE_INDUCT; LH_SHAPE_RECURSION; LH_VIEW_INDUCT; LH_VIEW_RECURSION;
     LH_ROLE_INDUCT; LH_ROLE_RECURSION; LH_ITEM_INDUCT; LH_ITEM_RECURSION;
     LH_GOAL_INDUCT; LH_GOAL_RECURSION; LH_CNAME; LH_FIELDS; LH_RESULTS; LH_NAME;
     LH_PARS; LH_INDICES; LH_HEIGHT; LH_CTORS; LH_OWNER; LH_LEVELS; LH_FIXED_ARGS;
     LH_SPEC; LH_SHAPES; LH_VARS; LH_FORMALS; LH_CALL; LH_EXT; LH_INSTANCE_OK;
     LH_GRANT; LH_GRANTS; LH_PERMIT; LH_DECL; LH_HAS; LH_TYPE_EQ; LH_FORM;
     LH_PI_PREM; LH_LET_PREM; LH_SPINE; LH_PREFIX; LH_SORT_GUARD; LH_CONTEXT_RULE;
     LH_CORE; LH_SINGLE; LH_LEGAL; LH_TRAVERSE; LH_PROJECT; LH_REBUILD;
     LH_STRUCT_ETA; LH_PROJ_BETA; LH_UNFOLD;
     LH_ID_OF; LH_PRESENT; LH_SYM; LH_NAT_ROLES; LH_BOOL_ROLES; LH_OPS; LH_COMPARE;
     LH_TRUTH; LH_ARITH; LH_SUCCS; LH_DIGITS; LH_ZERO_PAT; LH_SUC_PAT; LH_BINARY;
     LH_OPEN_EQ; LH_NUMERIC; LH_SCALAR; LH_UTF8; LH_CONCAT_MAP; LH_DECODE_BYTES;
     LH_CHARS; LH_LITERAL; LH_QMAJOR; LH_QUOT_BETA;
     LH_ENUM; LH_ROWS; LH_WIDTH; LH_PCOUNT; LH_AT_POS; LH_ROW_CTOR; LH_ROW_SHAPES;
     LH_CHILDREN; LH_TARGET; LH_INPUTS; LH_CHILD_ARGS; LH_ABSTRACT;
     LH_INSERT_PREFIX; LH_CHILD_BODY; LH_IH; LH_ANSWER_BODY; LH_RECUR_CALL;
     LH_SELECT_METHOD; LH_ROW_BODY; LH_MAJOR_TEL; LH_MOTIVE; LH_METHOD_RESULT;
     LH_METHOD; LH_SHARED; LH_PEER_TEL; LH_PEER_RESULT; LH_PEER_TYPE; LH_ARG_EQ;
     LH_PEER_AT; LH_RECUR_ARGS; LH_MAJOR_PREFIX; LH_ROW_AT; LH_K_GUARD;
     LH_MAJOR_MODE; LH_IOTA;
     LH_PRINCIPAL; LH_FRAME; LH_DIRECTED; LH_SCOPED; LH_EQUATION; LH_RULE; LH_INFER;
     LH_DERIVES; LH_INFER_MONO; LH_DERIVES_CASES; LH_DERIVES_INDUCT;
     LH_DERIVES_LEAST; LH_INTRO; LH_GOAL_INJ; LH_GOAL_DISTINCT; LH_EQ_SUPPORT;
     LH_WH_EQ; LH_EQ_INTRO; LH_EQ_TRANS; LH_EQ_SYM; LH_ENDPOINTS; LH_PATH;
     LH_PATH_ZERO; LH_PATH_EQ;
     LH_KEY5_INDUCT; LH_KEY5_RECURSION; LH_HIT_INDUCT; LH_HIT_RECURSION; LH_HIT_KEY;
     LH_ABSENT; LH_FIRST_N; LH_AFTER; LH_OLDER; LH_VISIT; LH_PAIR_WALK; LH_WALK;
     LH_SPECIAL_CTOR; LH_SPECIAL; LH_BUNDLE; LH_GOOD_HIT; LH_SCAN; LH_FIRSTS;
     LH_DISCOVERY;
     LH_COMPACT_DOMAIN; LH_COMPACT_ARGS; LH_POS_DOMAIN; LH_ENDPOINT; LH_EXPOSE;
     LH_POS_FIELDS; LH_POSITIVE; LH_PROOF_FIELD; LH_SINGLETON_FIELDS; LH_LARGE_ELIM;
     LH_ELIM; LH_ABSENT_APPS; LH_ENDPOINT_OCCURS; LH_EXPOSE_MARK;
     LH_FRESH; LH_NAMES; LH_BINDERS; LH_ALIGN; LH_HEADER; LH_HEADERS; LH_HEADER_OK;
     LH_CON_TAIL; LH_CON_TYPE; LH_CON_SIGS; LH_FIELD_SIZE; LH_CTOR_OK;
     LH_CHECK_FAMILIES; LH_K52; LH_N2; LH_N3; LH_Q1; LH_COPY_GUARDS; LH_Q1_FROM_N3;
     LH_ORIGINAL_VIEW; LH_SIBLINGS; LH_COPY_VIEW; LH_EXPAND_CTOR; LH_EXPAND_FAM;
     LH_EXPANSION; LH_PACK_INDUCT; LH_PACK_RECURSION; LH_STORED_SIG;
     LH_GENERATED_SIGS; LH_STORED_SIGS; LH_ANSWER_MATCH; LH_ROW_MATCH; LH_ROW_CHECK;
     LH_PACK_OK; LH_PUBLISH; LH_PEER_NAMES; LH_NONREC; LH_INSTALL;
     LH_ROW_COMPARISON;
     LH_TYPE_ONE; LH_ARR_TM; LH_BASE_DATA; LH_DESIGNATE; LH_QPARAMS; LH_QAT;
     LH_RESPECT; LH_QUOT_SCHEME; LH_PRIM_SCHEME;
     LH_BODY_INDUCT; LH_BODY_RECURSION; LH_TX_INDUCT; LH_TX_RECURSION; LH_BODY_OK;
     LH_PUBLIC_BODY; LH_ORDINARY_OK; LH_TRANSACTION; LH_EXTEND; LH_HISTORY;
     LH_ADMITTED; LH_SOURCE; LH_HISTORY_APPEND; LH_HISTORY_PREFIX; LH_SEALED;
     LH_PRESENT_TERM; LH_PRESENT_TEL; LH_NUM_GOAL; LH_NUM_CTOR; LH_NUM_FAM;
     LH_NUM_SHAPE; LH_NUM_VIEW; LH_ASSOCIATED; LH_NUM_ITEM; LH_FROM_LIST;
     LH_RESOLVE; LH_PRESENTATION; LH_PRESENT_SUB; LH_PRESENT_TSUB; LH_PRESENT_INST;
     LH_PRESENT_OPEN; LH_RESOLVE_LEVELS; LH_RESOLVE_INSTANCE;
     LH_EMPTY_CTX; LH_ZERO_CEILING; LH_SORT_INTRO; LH_TOP_CLASSIFIER;
     LH_MISSING_INSTANCE; LH_NO_INDICES; LH_EMPTY_FIBER_TEST; LH_MISSING_SIBLING;
     LH_NEGATIVE_DOMAIN; LH_WRONG_METHOD; LH_GUARD_SHARING; LH_NO_FIELD_CAPTURE;
     LH_POSTULATE_EXAMPLE; LH_SAMPLE_VIEW; LH_SUCCESSOR_ROW; LH_SCALAR_BOUNDARIES;
     LH_NO_RECURSIVE_CONTRACTION; LH_PLAIN_EXPOSURE; LH_CHILD_NEEDS_INPUT;
     LH_PLAIN_WHOLE] in
  if List.length results <> 271 || List.length (List.sort_uniq compare results) <> 271
  then failwith "Stage 5 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 5 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_DERIVES_CASES" LH_DERIVES_CASES
    `!e m r cap z. lh_derives e m r cap z <=>
          ?ps. ALL (lh_derives e m r cap) ps /\ lh_rule e m r cap (\x. MEM x ps) z`;
  lh_check "LH_DERIVES_INDUCT" LH_DERIVES_INDUCT
    `!e m r cap p.
         lh_infer e m r cap (lh_derives e m r cap INTER p) SUBSET p
         ==> lh_derives e m r cap SUBSET p`;
  lh_check "LH_WH_EQ" LH_WH_EQ
    `!e m r cap g x y a. lh_derives e m r cap (lh_wh g x y a)
       ==> lh_derives e m r cap (lh_eq g x y a)`;
  lh_check "LH_EQ_TRANS" LH_EQ_TRANS
    `!e m r cap g x y z a.
       lh_derives e m r cap (lh_eq g x y a) /\ lh_derives e m r cap (lh_eq g y z a)
       ==> lh_derives e m r cap (lh_eq g x z a)`;
  lh_check "LH_ENDPOINTS" LH_ENDPOINTS
    `!e m r cap g x y a. lh_derives e m r cap (lh_eq g x y a)
        ==> lh_has (lh_derives e m r cap) g x a /\ lh_has (lh_derives e m r cap) g y a`;
  lh_check "LH_PATH_ZERO" LH_PATH_ZERO
    `!p g x a. lh_path p g x x a <=> lh_has p g x a`;
  lh_check "LH_PATH_EQ" LH_PATH_EQ
    `!e m r cap g a x y. lh_path (lh_derives e m r cap) g x y a
         ==> lh_derives e m r cap (lh_eq g x y a)`;
  lh_check "LH_ENDPOINT_OCCURS" LH_ENDPOINT_OCCURS
    `!e m r cap p q fs ps g k w i js a.
       lh_endpoint e m r cap p q fs ps g k w i js a
       ==> ~lh_absent (MAP lh_name fs) a`;
  lh_check "LH_EXPOSE_MARK" LH_EXPOSE_MARK
    `!bs e m r cap p q fs ps h g k w a sh.
       lh_expose e m r cap p q fs ps h g k w a bs sh
       ==> sh = lh_plain \/ ?i js. sh = lh_child i bs js`;
  lh_check "LH_Q1_FROM_N3" LH_Q1_FROM_N3
    `!r h a. lh_n3 h a ==> lh_q1 r h a`;
  lh_check "LH_ROW_COMPARISON" LH_ROW_COMPARISON
    `!e n r cap ps vs v peers k i c j ss rhs.
       lh_row_check e n r cap ps vs v peers k (i,c,j,ss,rhs)
       ==> j = k /\
           lh_derives e n r cap
             (lh_eq (APPEND (lh_shared ps vs v)
                       (lh_tren (\a. lh_width vs + a) (lh_fields (lh_row_ctor vs k))))
                    (lh_row_body (lh_formals n) vs peers k) rhs
                    (lh_method_result vs k (lh_width vs) 0))`;
  lh_check "LH_HISTORY_PREFIX" LH_HISTORY_PREFIX
    `!ds catalog r cap e out. lh_history catalog r cap e ds out
         ==> ?rest. out = APPEND e rest`;
  lh_check "LH_PRESENT_SUB" LH_PRESENT_SUB
    `!r s t. lh_present_term r (lh_sub s t) =
         (lh_sub s t,lh_sub (lh_ground r o s) (SND (lh_present_term r t)))`;
  lh_check "LH_PRESENT_TSUB" LH_PRESENT_TSUB
    `!r s es. lh_present_tel r (lh_tsub s es) =
         (lh_tsub s es,lh_tsub (lh_ground r o s) (SND (lh_present_tel r es)))`;
  lh_check "LH_PRESENT_INST" LH_PRESENT_INST
    `!r s t es.
        SND (lh_present_term r (lh_inst s t)) = lh_ground (lh_leval r o s) t /\
        SND (lh_present_tel r (lh_tinst s es)) = lh_tground (lh_leval r o s) es`;
  lh_check "LH_PRESENT_OPEN" LH_PRESENT_OPEN
    `!r xs t es.
        lh_ground r (lh_open_many xs t) =
          lh_open_many (MAP (lh_ground r) xs) (lh_ground r t) /\
        lh_tground r (lh_topen xs es) =
          lh_topen (MAP (lh_ground r) xs) (lh_tground r es) /\
        lh_ground r (lh_close es t) = lh_close (lh_tground r es) (lh_ground r t)`;
  lh_check "LH_RESOLVE_INSTANCE" LH_RESOLVE_INSTANCE
    `!c n t r us.
        lh_num_item (lh_from_list (MAP (lh_leval r) us)) (lh_sig c n t) =
        lh_sig c n (lh_ground r (lh_inst (lh_actuals us) t))`;
  lh_check "LH_ZERO_CEILING" LH_ZERO_CEILING
    `!catalog m r. lh_source catalog [] [] m r 0 (lh_ctx []) /\
                     (!u v. ~lh_sort_guard r 0 u v)`;
  lh_check "LH_TOP_CLASSIFIER" LH_TOP_CLASSIFIER
    `!catalog r. lh_source catalog [] [] 0 r 1
           (lh_eq [] (lh_sort_tm lh_zero) (lh_sort_tm lh_zero) lh_type_one) /\
          ~lh_sort_guard r 1 (lh_succ lh_zero) (lh_succ lh_zero)`;
  lh_check "LH_MISSING_INSTANCE" LH_MISSING_INSTANCE
    `!e m r cap c us a. ~MEM lh_templates e /\
        ~MEM (lh_checked c (MAP (lh_leval r) us)) e ==> ~lh_decl e m r cap c us a`;
  lh_check "LH_NO_INDICES" LH_NO_INDICES
    `!p q g k w. lh_compact_args p q g k w [] [] [] []`;
  lh_check "LH_EMPTY_FIBER_TEST" LH_EMPTY_FIBER_TEST
    `!p q g k w a. ~(?b. lh_has q k b a)
       ==> !js. ~lh_compact_args p q g k w [] [] [lh_assume a] js`;
  lh_check "LH_MISSING_SIBLING" LH_MISSING_SIBLING
    `!a b v. ~lh_siblings [a;b] [v]`;
  lh_check "LH_PLAIN_EXPOSURE" LH_PLAIN_EXPOSURE
    `!bs e m r cap p q fs ps h g k w a.
    lh_expose e m r cap p q fs ps h g k w a bs lh_plain
    ==> !q' k' w'. lh_expose e m r cap p q' fs ps h g k' w' a bs lh_plain`;
  lh_check "LH_CHILD_NEEDS_INPUT" LH_CHILD_NEEDS_INPUT
    `!e m r cap p q fs ps h g k w a b bs i js.
    lh_expose e m r cap p q fs ps h g k w a (CONS (lh_assume b) bs)
        (lh_child i (CONS (lh_assume b) bs) js)
    ==> ?d. lh_compact_domain p q r cap h g k w b d`;
  lh_check "LH_PLAIN_WHOLE" LH_PLAIN_WHOLE
    `!e m r cap p q fs ps h g k w i js a ds ss.
    lh_pos_fields e m r cap p q fs ps h g k w i js
      (CONS (lh_assume a) ds) (CONS lh_plain ss)
    ==> ?b. lh_compact_domain p q r cap h g k w a b`;
  lh_check "LH_NEGATIVE_DOMAIN" LH_NEGATIVE_DOMAIN
    `!f us b. ~lh_pos_domain [f] (lh_const_tm f us) b /\
               ~lh_pos_domain [f] (lh_pi_tm (lh_const_tm f us) b) b`;
  lh_check "LH_WRONG_METHOD" LH_WRONG_METHOD
    `!r cap p g us vs peers k i c j ss b rhs.
         ~(j = k) ==> ~lh_row_match r cap p g us vs peers k (i,c,j,ss,b) rhs`;
  lh_check "LH_GUARD_SHARING" LH_GUARD_SHARING
    `!a b:lh_instance. ~(a = b) ==> lh_firsts [a;b;a] = [a;b]`;
  lh_check "LH_NO_FIELD_CAPTURE" LH_NO_FIELD_CAPTURE
    `!ps fs us qs f. ~lh_good_hit ps (lh_found (lh_nested fs us qs) f 1 [lh_var 0])`;
  lh_check "LH_POSTULATE_EXAMPLE" LH_POSTULATE_EXAMPLE
    `!catalog r c.
       lh_admitted catalog r 1 [(lh_ordinary c 0 (lh_sort_tm lh_zero) lh_postulate,[])]
          [lh_sig c 0 (lh_sort_tm lh_zero);lh_checked c []]`;
  lh_check "LH_SUCCESSOR_ROW" LH_SUCCESSOR_ROW
    `!f z s peer. lh_row_body [] [lh_sample_view f z s] [peer] 1 =
       lh_apps (lh_var 1)
          [lh_var 0;lh_call peer [] [lh_var 3;lh_var 2;lh_var 1;lh_var 0]]`;
  lh_check "LH_NO_RECURSIVE_CONTRACTION" LH_NO_RECURSIVE_CONTRACTION
    `!e m r cap p g vs a c ss us qs xs z z' carrier i bs js.
       MEM (lh_child i bs js) ss /\
       lh_major_mode e m r cap p g vs a c ss us qs xs z z' carrier
       ==> z = z' \/ lh_k_guard vs a c`;
  lh_check "LH_SCALAR_BOUNDARIES" LH_SCALAR_BOUNDARIES
    `lh_scalar 55295 /\ ~lh_scalar 55296 /\ ~lh_scalar 57343 /\ lh_scalar 57344 /\
      lh_scalar 1114111 /\ ~lh_scalar 1114112 /\ lh_utf8 8364 = [226;130;172]`;;
