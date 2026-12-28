(* At a marked prefix, keep the actual index values and discard
   the evidence supplied with the indices. *)
let LH_MARKER = new_recursive_definition num_RECURSION
 `(!k:num->A->bool N b js a.
      lh_marker k N b js a 0 = lh_mask N a {lh_stop b js}) /\
  (!k N b js a n. lh_marker k N b js a (SUC n) =
    lh_mask N a (lh_tabulate N (:A)
      (\x s. lh_marker k N b (APPEND js [x]) (lh_app k a x) n)))`;;

let LH_CLEAR = new_recursive_definition list_RECURSION
 `(!N:A->bool E f. lh_clear N E f [] <=> ~N (E f)) /\
  (!N E f x xs. lh_clear N E f (CONS x xs) <=>
    ~N (E f) /\ lh_clear N E (lh_apply f x) xs)`;;

let LH_MARKER_STEP = prove
 (`!k:num->A->bool N b js a n x s.
    ~N a /\ lh_admissible N x s ==>
    lh_ask (lh_marker k N b js a (SUC n)) x s =
    lh_marker k N b (APPEND js [x]) (lh_app k a x) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_MARKER; LH_MASK] THEN
  ASM_SIMP_TAC[LH_ASK_TABULATE; IN_UNIV; LH_FLOW_BASE]);;

let LH_SATURATE = prove
 (`!xs k:num->A->bool w r N J G d h f b js.
    (!i. lh_admissible N (d i) (h i)) /\ lh_clear N (lh_eval k w r d) f xs /\
    lh_notes k w r N J G d h f = lh_marker k N b js (lh_eval k w r d f) (LENGTH xs)
    ==> lh_notes k w r N J G d h (lh_apps f xs) =
        {lh_stop b (APPEND js (MAP (lh_eval k w r d) xs))}`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LH_CLEAR; LH_APPS; LENGTH; MAP] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[LH_MARKER; LH_MASK; APPEND_NIL];
    STRIP_TAC THEN
    ONCE_REWRITE_TAC[(REWRITE_RULE[APPEND]
       (ISPECL [`js:A list`;`[lh_eval (k:num->A->bool) w r d h]`;
          `MAP (lh_eval (k:num->A->bool) w r d) t`] APPEND_ASSOC))] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LH_NOTES] THEN
    ASM_SIMP_TAC[LH_MARKER_STEP; LH_NOTES_ADMISSIBLE; LH_EVAL] THEN
    SPEC_TAC(`LENGTH (t:lh_term list)`,`n:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[LH_MARKER; LH_MASK] THEN COND_CASES_TAC THEN REWRITE_TAC[]]);;

(* One observation uses only one legal tuple. No arbitrary inverse
   operation on proposition-valued products is required. *)
let LH_FOLLOW = new_recursive_definition list_RECURSION
 `(!k:num->A->bool s ds b js.
    lh_follow k s [] ds b js <=> ds = [] /\ lh_stop b js IN s) /\
  (!k s x xs ds b js. lh_follow k s (CONS x xs) ds b js <=>
     ?a rest. ds = CONS a rest /\ lh_domain a IN s /\ x IN lh_el k a /\
       lh_follow k {t | lh_response x t IN s} xs rest b js)`;;

let LH_PURE_RESPONSE = prove
 (`!s x:A. lh_pure s ==> lh_pure {t | lh_response x t IN s}`,
  REWRITE_TAC[LH_PURE; IN_ELIM_THM] THEN MESON_TAC[LH_CLEAN]);;

let LH_PURE_NO_END = prove
 (`!xs k:num->A->bool s ds b js.
    lh_pure s ==> ~lh_follow k s xs ds b js`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_FOLLOW; LH_PURE] THEN MESON_TAC[LH_CLEAN];
    REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[LH_FOLLOW] THEN
    ASM_MESON_TAC[LH_PURE_RESPONSE]]);;

let LH_FOLLOW_END = prove
 (`!xs k:num->A->bool i ys ds b js.
    lh_follow k {lh_stop i ys} xs ds b js <=>
      xs = [] /\ ds = [] /\ b = i /\ js = ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FOLLOW; IN_SING; injectivity "lh_note";
    distinctness "lh_note"; NOT_CONS_NIL]);;

let LH_PRODUCT_READ = prove
 (`!a:A d h.
    (!c. lh_domain c IN lh_product_notes a d h <=> c = a) /\
    (!x. x IN d ==> {t | lh_response x t IN lh_product_notes a d h} = h x) /\
    (!b js. ~(lh_stop b js IN lh_product_notes a d h))`,
  REWRITE_TAC[LH_PRODUCT_NOTES; IN_INSERT; IN_ELIM_THM; EXTENSION;
    distinctness "lh_note"; injectivity "lh_note"] THEN MESON_TAC[]);;

let LH_FOLLOW_PRODUCT = prove
 (`!k:num->A->bool a h x xs ds b js.
    lh_follow k (lh_product_notes a (lh_el k a) h) (CONS x xs) ds b js <=>
    x IN lh_el k a /\
    ?rest. ds = CONS a rest /\ lh_follow k (h x) xs rest b js`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_FOLLOW; LH_PRODUCT_READ] THEN
  ASM_CASES_TAC `x:A IN lh_el k a` THEN ASM_SIMP_TAC[LH_PRODUCT_READ] THEN
  ASM_MESON_TAC[]);;
