(* A data family with two Prop indices and plain fields. The public
   names 0, 1, 2 stand for the family, its constructor and its peer. *)
let LH_TWO_FIELDS = new_definition
 `lh_two_fields = [lh_assume (lh_sort_tm lh_zero);lh_assume (lh_sort_tm lh_zero)]`;;

let LH_TWO_FAMILY = new_definition
 `lh_two_family = lh_fam 0 [] lh_two_fields (lh_succ lh_zero)
     [lh_con 1 [] lh_two_fields [lh_var 1;lh_var 0]]`;;

let LH_TWO_VIEWS = new_definition
 `lh_two_views = [lh_component lh_two_family [] [] lh_two_family [[lh_plain;lh_plain]]]`;;

let LH_TWO_METHOD = new_definition
 `lh_two_method = lh_lam_tm (lh_sort_tm lh_zero)
                     (lh_lam_tm (lh_sort_tm lh_zero) (lh_var 0))`;;

let LH_TWO_LAYOUT = prove
 (`lh_rows lh_two_views = [(0,0)] /\
   lh_width lh_two_views = 2 /\ lh_pcount lh_two_views = 0 /\
   lh_indices (lh_spec (EL 0 lh_two_views)) = lh_two_fields /\
   lh_row_shapes lh_two_views 0 = [lh_plain;lh_plain] /\
   lh_cname (lh_row_ctor lh_two_views 0) = 1 /\
   lh_children [lh_plain;lh_plain] = []`,
  REWRITE_TAC[LH_ROWS; LH_WIDTH; LH_PCOUNT; LH_ROW_CTOR; LH_ROW_SHAPES;
    LH_ENUM; LH_CONCAT_MAP; LH_CHILDREN; LH_TWO_VIEWS; LH_TWO_FAMILY;
    LH_SPEC; LH_CTORS; LH_SHAPES; LH_CNAME; LH_FIXED_ARGS; LH_INDICES;
    LENGTH; list_of_seq; I_THM; MAP; ITLIST; APPEND; FILTER;
    EL; HD; TL; FST; SND; ADD_CLAUSES; ARITH_RULE `2 = SUC(SUC 0)`]);;

let LH_TWO_BODY = prove
 (`!us peers. lh_row_body us lh_two_views peers 0 =
     lh_apply (lh_apply (lh_var 2) (lh_var 1)) (lh_var 0)`,
  REWRITE_TAC[LH_ROW_BODY; LET_DEF; LET_END_DEF; LH_TWO_LAYOUT; LH_SELECT_METHOD;
    LH_AT_POS; LH_VARS; LENGTH; list_of_seq; REVERSE; MAP; APPEND; LH_APPS; ARITH_RULE `1 = SUC 0`; ARITH_RULE `2 = SUC(SUC 0)`; ADD_CLAUSES; SUB_SUC; SUB_0]);;

let LH_TWO_OPEN = prove
 (`!m f x y us peers.
    lh_scope (LENGTH (APPEND [m;f] [x;y])) (lh_row_body us lh_two_views peers 0) /\
    lh_open_many (APPEND [m;f] [x;y]) (lh_row_body us lh_two_views peers 0) =
      lh_apply (lh_apply f x) y`,
  REWRITE_TAC[LH_TWO_BODY; LH_OPEN_MANY; LH_FEED; LH_SUB; APPEND; LENGTH;
    LH_SCOPE; LH_PUSH; ARITH_RULE `2 = SUC(SUC 0)`; ARITH_RULE `1 = SUC 0`;
    LT_SUC; LT_0]);;

let LH_TWO_RETURN = prove
 (`!k:num->A->bool w r J G d h x y.
    let E = lh_eval k w r d and R = lh_notes k w r (\u. F) J G d h in
    E x IN lh_el k (lh_sort k 0) /\ E y IN lh_el k (lh_sort k 0)
    ==> R (lh_apply (lh_apply lh_two_method x) y) = R y`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TWO_METHOD; LH_NOTES; LH_PUSH;
    LH_EVAL; LH_LEVAL; LH_MASK] THEN
  SIMP_TAC[LH_ASK_TABULATE; LH_FLOW_BASE; LH_ADMISSIBLE]);;

(* No agreement between the two index records, or between repeated
   field records, is needed. The method is the actual lambda term. *)
let LH_TWO_INDEX_READ = prove
 (`!k:num->A->bool w r J G d h m x y g z u v.
    let E = lh_eval k w r d and R = lh_notes k w r (\a. F) J G d h in
    let args = [m;lh_two_method] and row = lh_row_body [] lh_two_views [2] 0 in
    E x IN lh_el k (lh_sort k 0) /\ E y IN lh_el k (lh_sort k 0) /\
    E x = w (lh_global g []) [] /\
    ALL2 (lh_painted (\t. t = x) g 0) [x;x] [x;y]
    ==> lh_painted (\t. t = x) g 0 (lh_open_many (APPEND args [x;x]) row)
                                     (lh_apply (lh_apply lh_two_method x) y) /\
        lh_stack_read k w r (\a. F) J G 2 1 row
          (lh_row_values (E o lh_var) (APPEND (MAP E args) [E x;E x;z]))
          (lh_row_values (R o lh_var)
            (APPEND (MAP R args) [u;v;lh_build_notes 1 [E x;E x] (lh_vector_notes R [x;y])])) =
        R y`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `(\a:A. F)`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;
    `h:num->A lh_note->bool`;`d:num->A`;`(\t:lh_term. t = x)`;`g:num`;`0`;
    `[m;lh_two_method]`;`[m;lh_two_method]`;`[x:lh_term;x]`;`[x:lh_term;y]`;
    `lh_row_body [] lh_two_views [2] 0`;`1`;`[lh_eval (k:num->A->bool) w r d x;lh_eval k w r d x]`;
    `[u:A lh_note->bool;v]`;`z:A`] LH_STACK_PAINT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_TWO_OPEN; LENGTH; LH_SHIFTED; ADD_CLAUSES;
        o_DEF; ETA_AX; FORALL_UNWIND_THM2] THEN REWRITE_TAC[ALL2; LH_PAINT_ID];
    ASM_SIMP_TAC[LH_TWO_OPEN; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_RETURN] THEN
    ASM_REWRITE_TAC[APPEND; MAP; LENGTH; ARITH] THEN MESON_TAC[]]);;

let LH_TWO_POINT = prove
 (`!k:num->A->bool. oc_sizes k ==>
    lh_top k IN lh_el k (lh_sort k 0) /\
    lh_app k (lh_lam k (lh_sort k 0) I) (lh_top k) = lh_top k`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[LH_EL_POINTS; LH_TOP_CLASS];
    MP_TAC(ISPECL [`k:num->A->bool`;`SUC 0`;`SUC 0`;`lh_sort (k:num->A->bool) 0`;
      `(\x:A. lh_sort (k:num->A->bool) 0)`; `I:A->A`] LH_BETA) THEN
    ASM_SIMP_TAC[LH_TYPED; LH_SORT_CLASS; LH_SECTION; I_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `lh_top (k:num->A->bool)`) THEN
    ASM_SIMP_TAC[LH_EL_POINTS; LH_TOP_CLASS; I_THM]]);;

let LH_TWO_INDEX_TEST = prove
 (`!k:num->A->bool m z u v.
    let x = lh_apply (lh_var 0) (lh_var 1) and y = lh_const_tm 3 [] in
    let w = \s (xs:A list). lh_top k
    and G = \s:lh_symbol. if s = lh_global 3 [] then {lh_stop 7 ([]:A list)} else {}
    and d = lh_push (lh_lam k (lh_sort k 0) I) (\i. lh_top k) in
    let E = lh_eval k w I d and R = lh_notes k w I (\a. F) I G d (\i. {}) in
    let args = [m;lh_two_method] in
    oc_sizes k ==>
    E x = E y /\ R x = {} /\ R y = {lh_stop 7 []} /\
    ~(?Q. lh_vector_notes Q [x;x] = lh_vector_notes R [x;y]) /\
    lh_stack_read k w I (\a. F) I G 2 1 (lh_row_body [] lh_two_views [2] 0)
      (lh_row_values (E o lh_var) (APPEND (MAP E args) [E x;E x;z]))
      (lh_row_values (R o lh_var)
        (APPEND (MAP R args) [u;v;lh_build_notes 1 [E x;E x] (lh_vector_notes R [x;y])])) =
    {lh_stop 7 []}`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`x = lh_apply (lh_var 0) (lh_var 1)`; `y = lh_const_tm 3 []`;
    `w = \s:lh_symbol (xs:A list). lh_top (k:num->A->bool)`;
    `G = \s:lh_symbol. if s = lh_global 3 [] then {lh_stop 7 ([]:A list)} else {}`;
    `d = lh_push (lh_lam (k:num->A->bool) (lh_sort k 0) I) (\i. lh_top k)`] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`I:num->num`;
     `(\a:A. F)`;`I:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;
     `(\i:num. {}:A lh_note->bool)`;`0`;`lh_var 1`;`3`;`7`] LH_PAINT_DUPLICATE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w";"G";"d"] THEN
    SIMP_TAC[MATCH_MP LH_TWO_POINT (ASSUME `oc_sizes (k:num->A->bool)`); LH_EVAL; LH_PUSH; ARITH_RULE `1 = SUC 0`];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`I:num->num`;
     `I:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;
     `(\i:num. {}:A lh_note->bool)`;`m:lh_term`;`x:lh_term`;`y:lh_term`;`3`;
     `z:A`;`u:A lh_note->bool`;`v:A lh_note->bool`] LH_TWO_INDEX_READ) THEN
  MAP_EVERY EXPAND_TAC ["x";"y"] THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY EXPAND_TAC ["w";"d"] THEN
    SIMP_TAC[MATCH_MP LH_TWO_POINT (ASSUME `oc_sizes (k:num->A->bool)`); LH_EVAL; MAP; LH_PUSH; ARITH_RULE `1 = SUC 0`];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN MAP_EVERY EXPAND_TAC ["w";"G";"d"] THEN
    SIMP_TAC[MATCH_MP LH_TWO_POINT (ASSUME `oc_sizes (k:num->A->bool)`); LH_NOTES; LH_MASK; LH_EVAL; MAP; LH_PUSH;
      ARITH_RULE `1 = SUC 0`; LH_ASK; NOT_IN_EMPTY; EMPTY_GSPEC]]);;

let LH_TWO_NUMERAL = prove
 (`!k:num->A->bool w r N J G d h j a b u n x y.
    let f = lh_lam_tm (lh_sort_tm lh_zero)
              (lh_lam_tm (lh_sort_tm lh_zero) (lh_numeral n)) in
    let R = lh_notes k w r N J G d h and E = lh_eval k w r d in
    lh_stack_read k w r N J G 2 1 (lh_row_body [] lh_two_views [2] 0)
       (lh_row_values d [j;E f;a;b;u])
       (lh_row_values h [{};R f;{};{};lh_build_notes 1 [a;b] (lh_vector_notes R [x;y])]) = {}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TWO_BODY] THEN
  REWRITE_TAC[LH_STACK_READ; LH_ROW_VALUES; LENGTH; SUB_SUC; SUB_0; LT_0; EL; HD; TL] THEN
  SIMP_TAC[LH_READ_BUILD; LH_ROW_FLOW] THEN
  REWRITE_TAC[LH_ROW_NOTES; LH_FIELD_NOTES; LH_NOTES; LENGTH;
    ARITH_RULE `2 = SUC(SUC 0)`; ARITH_RULE `1 = SUC 0`; LT_SUC; LT_0; CONJUNCT1 LT;
    SUB_SUC; SUB_0; ADD_CLAUSES; EL; HD; TL;
    prove(`!N:A->bool c. lh_tabulate N c (\x v. {}) = {}`,
      REWRITE_TAC[LH_TABULATE; NOT_IN_EMPTY; EMPTY_GSPEC]);
    prove(`!x:A s. lh_ask {} x s = {}`,
      REWRITE_TAC[LH_ASK; NOT_IN_EMPTY; EMPTY_GSPEC]);
    prove(`!N:A->bool x. lh_mask N x {} = {}`, REWRITE_TAC[LH_MASK; COND_ID])]);;
