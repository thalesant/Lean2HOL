(* Ordinary publication reads the previous state at the declaration's
   own key. The raw table is consulted only in the postulate clause. *)
let LH_AT_BODY = new_recursive_definition LH_BODY_RECURSION
 `(!k:num->A->bool w:lh_symbol->A list->A raw c ns. lh_at_body k w raw c ns lh_postulate = (raw:lh_symbol->A) (lh_global c ns)) /\
  (!k:num->A->bool w raw c ns b. lh_at_body k w raw c ns (lh_open_def b) =
       lh_eval k w (lh_from_list ns) (\i. lh_star k) b) /\
  (!k:num->A->bool w raw c ns b. lh_at_body k w raw c ns (lh_opaque_def b) =
       lh_eval k w (lh_from_list ns) (\i. lh_star k) b) /\
  (!k:num->A->bool w raw c ns b. lh_at_body k w raw c ns (lh_theorem b) =
       lh_eval k w (lh_from_list ns) (\i. lh_star k) b)`;;

let LH_UPDATE = new_recursive_definition LH_SYMBOL_RECURSION
 `(!k:num->A->bool w raw c b items j ns xs. lh_update k w raw c b items (lh_global j ns) xs =
      if j = c /\ MEM (lh_checked j ns) items then lh_at_body k w raw c ns b
      else w (lh_global j ns) xs) /\
  (!k:num->A->bool w:lh_symbol->A list->A raw:lh_symbol->A c:num b:lh_body items:lh_item list f i xs. lh_update k w raw c b items (lh_projection f i) xs = w (lh_projection f i) xs) /\
  (!k:num->A->bool w:lh_symbol->A list->A raw:lh_symbol->A c:num b:lh_body items:lh_item list n xs. lh_update k w raw c b items (lh_number n) xs = w (lh_number n) xs) /\
  (!k:num->A->bool w:lh_symbol->A list->A raw:lh_symbol->A c:num b:lh_body items:lh_item list bs xs. lh_update k w raw c b items (lh_bytes bs) xs = w (lh_bytes bs) xs) /\
  (!k:num->A->bool w:lh_symbol->A list->A raw:lh_symbol->A c:num b:lh_body items:lh_item list n xs. lh_update k w raw c b items (lh_operation n) xs = w (lh_operation n) xs)`;;

let LH_RAW_TEST = new_definition
 `lh_raw_test (k:num->A->bool) w raw items tx <=>
    !c n a ns. tx = lh_ordinary c n a lh_postulate /\ MEM (lh_checked c ns) items ==>
      raw (lh_global c ns) IN lh_el k (lh_eval k w (lh_from_list ns) (\i. lh_star k) a)`;;

let LH_CONTRIBUTION = new_definition
 `lh_contribution (a:lh_tx#lh_item list#(lh_item list)list) =
    APPEND (FST (SND a)) (lh_concat_map I (SND (SND a)))`;;

let LH_OUT_CONTRIBUTION = prove
 (`!e a. lh_record_out e a = APPEND e (lh_contribution a)`,
  REWRITE_TAC[LH_RECORD_OUT; LH_CONTRIBUTION]);;

let LH_UPDATE_OLD = prove
 (`!k:num->A->bool w raw c b items e.
     lh_bound_names e /\ ~MEM lh_templates e /\ lh_fresh e [c] ==>
     lh_agrees (lh_vocab e) w (lh_update k w raw c b items)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_FRESH_KEY) THEN
  STRIP_TAC THEN REWRITE_TAC[LH_AGREES] THEN MATCH_MP_TAC LH_SYMBOL_INDUCT THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; LH_UPDATE] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_UPDATE_AT = prove
 (`!k:num->A->bool w raw c b items ns.
    MEM (lh_checked c ns) items ==>
    lh_update k w raw c b items (lh_global c ns) [] = lh_at_body k w raw c ns b`,
  SIMP_TAC[LH_UPDATE]);;

let LH_AT_KEY = prove
 (`!k:num->A->bool w e n s cap t a.
    oc_sizes k /\ lh_realization k w e n s cap /\ lh_derives e n s cap (lh_eq [] t t a)
    ==> !d u. lh_eval k w (lh_from_list (list_of_seq s n)) d t =
              lh_eval k w (lh_from_list (list_of_seq s n)) u t /\
              lh_eval k w (lh_from_list (list_of_seq s n)) d t IN
              lh_el k (lh_eval k w (lh_from_list (list_of_seq s n)) u a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_SCOPED; ALL] o MATCH_MP LH_EQ_SUPPORT) THEN
  ASM_SIMP_TAC[LH_KEY_EVAL] THEN ASM_MESON_TAC[LH_BODY_VALUE]);;

let LH_INSTANCE_VALUE = prove
 (`!b k:num->A->bool w raw e n s cap c a items.
    oc_sizes k /\ lh_realization k w e n s cap /\ lh_ordinary_ok e s cap c n a b /\
    MEM (lh_checked c (list_of_seq s n)) items /\
    lh_raw_test k w raw items (lh_ordinary c n a b) ==>
    !d. lh_at_body k w raw c (list_of_seq s n) b IN
       lh_el k (lh_eval k w (lh_from_list (list_of_seq s n)) d a)`,
  MATCH_MP_TAC LH_BODY_INDUCT THEN REWRITE_TAC[LH_ORDINARY_OK; LH_BODY_OK; LH_AT_BODY; LH_HAS] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LH_RAW_TEST; LH_FORM; LH_TYPE_EQ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALL; LH_SCOPED; LENGTH] o MATCH_MP LH_EQ_SUPPORT) THEN
    GEN_TAC THEN
    MP_TAC(ISPECL [`a:lh_term`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
       `lh_from_list (list_of_seq s n)`;`d:num->A`;`\i:num. lh_star (k:num->A->bool)`] LH_EVAL_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    MESON_TAC[LH_AT_KEY]; MESON_TAC[LH_AT_KEY]; MESON_TAC[LH_AT_KEY]]);;
