(* Acceptance tests. Negative statements name the precise failing
   premise. They do not quantify over alternative checking derivations. *)
let LH_EMPTY_CTX = prove
 (`!e m r cap. lh_derives e m r cap (lh_ctx [])`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC `[]:lh_goal list` THEN
  REWRITE_TAC[ALL; LH_RULE; LH_CONTEXT_RULE]);;

let LH_ZERO_CEILING = prove
 (`!catalog m r. lh_source catalog [] [] m r 0 (lh_ctx []) /\
                  (!u v. ~lh_sort_guard r 0 u v)`,
  REWRITE_TAC[LH_SOURCE; LH_ADMITTED; LH_HISTORY; LH_EMPTY_CTX; LH_SORT_GUARD; LT]);;

let LH_SORT_INTRO = prove
 (`!e m r cap u. lh_lscope m u /\ lh_leval r u < cap
    ==> lh_derives e m r cap (lh_eq [] (lh_sort_tm u) (lh_sort_tm u)
                                           (lh_sort_tm (lh_succ u)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx []]` THEN
  ASM_REWRITE_TAC[LH_EMPTY_CTX; MEM; ALL; LH_SCOPED; LH_SCOPE; LH_USCOPE;
                  LH_PARAMS; LH_LVARS; GSYM LH_LSCOPE; LH_EQUATION] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:lh_level`;`u:lh_level`] THEN
  ASM_REWRITE_TAC[LH_SORT_GUARD; LH_LEQUIV]);;

let LH_TOP_CLASSIFIER = prove
 (`!catalog r. lh_source catalog [] [] 0 r 1
        (lh_eq [] (lh_sort_tm lh_zero) (lh_sort_tm lh_zero) lh_type_one) /\
       ~lh_sort_guard r 1 (lh_succ lh_zero) (lh_succ lh_zero)`,
  REWRITE_TAC[LH_SOURCE; LH_ADMITTED; LH_HISTORY; LH_TYPE_ONE; LH_SORT_GUARD;
              LH_LEVAL; ARITH] THEN
  GEN_TAC THEN MATCH_MP_TAC LH_SORT_INTRO THEN
  REWRITE_TAC[LH_LSCOPE; LH_LVARS; NOT_IN_EMPTY; LH_LEVAL; ARITH]);;

let LH_MISSING_INSTANCE = prove
 (`!e m r cap c us a. ~MEM lh_templates e /\
     ~MEM (lh_checked c (MAP (lh_leval r) us)) e ==> ~lh_decl e m r cap c us a`,
  SIMP_TAC[LH_DECL; LH_INSTANCE_OK]);;

let LH_NO_INDICES = prove
 (`!p q g k w. lh_compact_args p q g k w [] [] [] []`,
  REWRITE_TAC[LH_COMPACT_ARGS]);;

let LH_EMPTY_FIBER_TEST = prove
 (`!p q g k w a. ~(?b. lh_has q k b a)
    ==> !js. ~lh_compact_args p q g k w [] [] [lh_assume a] js`,
  REWRITE_TAC[LH_COMPACT_ARGS; LH_OPEN_MANY; LH_FEED; LH_SUB_ID;
              injectivity "lh_entry"] THEN MESON_TAC[]);;

let LH_MISSING_SIBLING = prove
 (`!a b v. ~lh_siblings [a;b] [v]`,
  REWRITE_TAC[LH_SIBLINGS; MAP; CONS_11; NOT_CONS_NIL]);;

let LH_NEGATIVE_DOMAIN = prove
 (`!f us b. ~lh_pos_domain [f] (lh_const_tm f us) b /\
            ~lh_pos_domain [f] (lh_pi_tm (lh_const_tm f us) b) b`,
  REWRITE_TAC[LH_POS_DOMAIN; LH_ABSENT; MEM]);;

let LH_WRONG_METHOD = prove
 (`!r cap p g us vs peers k i c j ss b rhs.
      ~(j = k) ==> ~lh_row_match r cap p g us vs peers k (i,c,j,ss,b) rhs`,
  SIMP_TAC[LH_ROW_MATCH; PAIR_EQ] THEN MESON_TAC[]);;

let LH_GUARD_SHARING = prove
 (`!a b:lh_instance. ~(a = b) ==> lh_firsts [a;b;a] = [a;b]`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_FIRSTS; ITLIST; FILTER] THEN
  ASM_MESON_TAC[]);;

let LH_NO_FIELD_CAPTURE = prove
 (`!ps fs us qs f. ~lh_good_hit ps (lh_found (lh_nested fs us qs) f 1 [lh_var 0])`,
  REWRITE_TAC[LH_GOOD_HIT; injectivity "lh_hit"; injectivity "lh_instance"] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t. ~(lh_weaken 1 t = lh_var 0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`t:lh_term`;`1`;`0`] LH_WEAKEN_USES) THEN
    ASM_REWRITE_TAC[LH_USES; ARITH_RULE `!i. ~(1+i = 0)`];
    UNDISCH_TAC `MAP (lh_weaken d) qs' = xs` THEN
    SUBST1_TAC(SYM(ASSUME `1 = d`)) THEN
    SUBST1_TAC(SYM(ASSUME `[lh_var 0] = xs`)) THEN
    DISCH_THEN(MP_TAC o AP_TERM `MEM (lh_var 0)`) THEN REWRITE_TAC[MEM_MAP; MEM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:lh_term` STRIP_ASSUME_TAC) THEN
    ASM_MESON_TAC[]]);;

(* The witness is a real signature and one checked numerical instance. *)
let LH_POSTULATE_EXAMPLE = prove
 (`!catalog r c.
    lh_admitted catalog r 1 [(lh_ordinary c 0 (lh_sort_tm lh_zero) lh_postulate,[])]
       [lh_sig c 0 (lh_sort_tm lh_zero);lh_checked c []]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_ADMITTED; LH_HISTORY; LH_EXTEND; FST; SND] THEN
  EXISTS_TAC `[lh_sig c 0 (lh_sort_tm lh_zero);lh_checked c []]` THEN
  REWRITE_TAC[] THEN EXISTS_TAC `[lh_sig c 0 (lh_sort_tm lh_zero)]` THEN
  REWRITE_TAC[ALL; LH_TRANSACTION; LH_ORDINARY_OK; LH_PUBLIC_BODY; LH_BODY_OK;
              LH_FRESH; PAIRWISE; MEM; APPEND; LH_CONCAT_MAP; ITLIST; LH_GRANTS;
              LH_GRANT; LH_FORMALS; list_of_seq; MAP; LH_FORM; LH_TYPE_EQ] THEN
  EXISTS_TAC `lh_succ lh_zero` THEN REWRITE_TAC[LH_LEVAL; ARITH] THEN
  MATCH_MP_TAC LH_SORT_INTRO THEN REWRITE_TAC[LH_LSCOPE; LH_LVARS; NOT_IN_EMPTY; LH_LEVAL; ARITH]);;

let LH_SAMPLE_VIEW = new_definition
 `lh_sample_view f z s =
    let a = lh_fam f [] [] (lh_succ lh_zero)
             [lh_con z [] [] [];lh_con s [] [lh_assume (lh_const_tm f [])] []] in
    lh_component a [] [] a [[];[lh_child 0 [] []]]`;;

(* In context M, zero method, successor method, x, the successor row
   passes x first and the recursive result second. *)
let LH_SUCCESSOR_ROW = prove
 (`!f z s peer. lh_row_body [] [lh_sample_view f z s] [peer] 1 =
    lh_apps (lh_var 1)
       [lh_var 0;lh_call peer [] [lh_var 3;lh_var 2;lh_var 1;lh_var 0]]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_ROW_BODY; LH_SAMPLE_VIEW; LH_ROW_SHAPES; LH_ROWS; LH_CONCAT_MAP;
    LH_SPEC; LH_SHAPES; LH_CTORS; LH_ENUM; LH_CHILDREN; LH_SELECT_METHOD;
    LH_AT_POS; LH_RECUR_CALL; LH_ANSWER_BODY; LH_CHILD_BODY; LH_INPUTS; LH_CHILD_ARGS; LH_TARGET;
    LH_WIDTH; LH_PCOUNT; LH_FIXED_ARGS; LH_ABSTRACT; LH_VARS; LH_APPS; LH_CALL;
    LH_TREN; LH_TSUB; LET_DEF; LET_END_DEF; ITLIST; I_THM; LENGTH; list_of_seq;
    EL; HD; TL; MAP; REVERSE; FILTER; APPEND; FST; SND; distinctness "lh_shape";
    ONE; ADD_CLAUSES; SUB_SUC; SUB_0; PRE] THEN CONV_TAC NUM_REDUCE_CONV);;

let LH_SCALAR_BOUNDARIES = prove
 (`lh_scalar 55295 /\ ~lh_scalar 55296 /\ ~lh_scalar 57343 /\ lh_scalar 57344 /\
   lh_scalar 1114111 /\ ~lh_scalar 1114112 /\ lh_utf8 8364 = [226;130;172]`,
  REWRITE_TAC[LH_SCALAR; LH_UTF8] THEN CONV_TAC NUM_REDUCE_CONV);;

(* A recursive field in the expanded row rules out the structure shortcut. *)
let LH_NO_RECURSIVE_CONTRACTION = prove
 (`!e m r cap p g vs a c ss us qs xs z z' carrier i bs js.
       MEM (lh_child i bs js) ss /\
       lh_major_mode e m r cap p g vs a c ss us qs xs z z' carrier
       ==> z = z' \/ lh_k_guard vs a c`,
  REWRITE_TAC[LH_MAJOR_MODE; GSYM ALL_MEM] THEN MESON_TAC[distinctness "lh_shape"]);;

(* Descent to a plain suffix inspects the full context. No compact
   comparison of an intermediate input is consumed on this path. *)
let LH_PLAIN_EXPOSURE = prove
 (`!bs e m r cap p q fs ps h g k w a.
    lh_expose e m r cap p q fs ps h g k w a bs lh_plain
    ==> !q' k' w'. lh_expose e m r cap p q' fs ps h g k' w' a bs lh_plain`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_EXPOSE; distinctness "lh_shape"] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`u:lh_level`;`b:lh_term`;`c:lh_term`;`d:lh_term`;`tail:lh_shape`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* Apply the same hostile change of compact judgments to a genuine
   function input. Even the first binder must still pass U4. *)
let LH_CHILD_NEEDS_INPUT = prove
 (`!e m r cap p q fs ps h g k w a b bs i js.
    lh_expose e m r cap p q fs ps h g k w a (CONS (lh_assume b) bs)
        (lh_child i (CONS (lh_assume b) bs) js)
    ==> ?d. lh_compact_domain p q r cap h g k w b d`,
  REWRITE_TAC[LH_EXPOSE; distinctness "lh_shape"; injectivity "lh_entry"] THEN
  MESON_TAC[]);;

let LH_PLAIN_WHOLE = prove
 (`!e m r cap p q fs ps h g k w i js a ds ss.
    lh_pos_fields e m r cap p q fs ps h g k w i js
      (CONS (lh_assume a) ds) (CONS lh_plain ss)
    ==> ?b. lh_compact_domain p q r cap h g k w a b`,
  REWRITE_TAC[LH_POS_FIELDS; injectivity "lh_entry"; CONS_11] THEN
  MESON_TAC[]);;
