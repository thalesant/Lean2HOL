(* Public family names are globally fresh, including across siblings.
   Use that public number as a singleton namespace (member slot 0).
   A copy uses the same namespace and the selected formal tuple. *)
let LH_ORIGINAL_LABEL = new_definition
 `lh_original_label (k:num->A->bool) h r vs i =
    lh_family k (lh_name (lh_owner (EL i vs))) (MAP (lh_leval r) (lh_levels (EL i vs))) 0 h`;;

let LH_ORIGINAL_DESC = new_definition
 `lh_original_desc (k:num->A->bool) h b (args:num->A list) (q:num#A list) =
    lh_seed k h b (FST q,APPEND (args (FST q)) (SND q))`;;

let LH_ORIGINAL_SMALL = prove
 (`!k:num->A->bool h r vs args q. oc_sizes k /\ 0 < h
   ==> lh_original_desc k h (lh_original_label k h r vs) args q IN lh_stage k h`,
  SIMP_TAC[LH_ORIGINAL_DESC; LH_SEED_STAGE; LH_ORIGINAL_LABEL; LH_FAMILY_STAGE]);;

let LH_COMPILED_LAYOUT = prove
 (`!k:num->A->bool w e exp m r cap wide ps h vs d z.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ z IN lh_row_range vs
    ==> lh_layout k (lh_eval k w r) (lh_layout_height r cap h) d
         ((FST o lh_at_row vs (lh_pick_row e exp m r cap wide ps h vs)) z)`,
  REWRITE_TAC[o_THM; LH_AT_ROW] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_PICK_LAYOUT THEN ASM_MESON_TAC[LH_WIDE_ROW; LH_ROW_RANGE_AT]);;

let LH_COMPILED_READY = prove
 (`!k:num->A->bool w e exp m r cap wide ps h vs d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ 0 < lh_leval r h
    ==> let pick = lh_pick_row e exp m r cap wide ps h vs in
        lh_direct_ready k (lh_leval r h) (lh_eval k w r) d
          (lh_original_label k (lh_leval r h) r vs)
          (lh_ordered_table wide (\i j. FST (pick i j))) (lh_row_range vs)
          (FST o lh_at_row vs pick)`,
  REWRITE_TAC[LH_DIRECT_READY; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_ORDERED_PRESENTS THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LH_ORIGINAL_LABEL; LH_FAMILY_STAGE];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
        `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
        `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`;`i:num`;`j:num`] LH_PICK_LAYOUT) THEN
      ASM_SIMP_TAC[LH_LAYOUT_HEIGHT; ARITH_RULE `0 < a ==> ~(a = 0)`]];
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
      `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`] LH_COMPILED_LAYOUT) THEN
    ASM_SIMP_TAC[LH_LAYOUT_HEIGHT; ARITH_RULE `0 < a ==> ~(a = 0)`];
    REWRITE_TAC[LH_ORIGINAL_LABEL] THEN MESON_TAC[]]);;

let LH_COMPILED_POSITIVE = prove
 (`!k:num->A->bool w e exp m r cap wide ps h vs d args.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ 0 < lh_leval r h
    ==> let pick = lh_pick_row e exp m r cap wide ps h vs in
        let l = lh_leval r h and ev = lh_eval k w r in
        let b = lh_original_label k l r vs and tab = lh_ordered_table wide (\i j. FST (pick i j)) in
        let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let sys = lh_direct_rules k l ev d b tab (lh_row_range vs) rows
                    (lh_row_index vs) result (lh_row_tag vs) in
        let a = lh_direct_header k l ev d b tab (lh_row_range vs) rows
                   (lh_row_index vs) result (lh_row_tag vs) (lh_original_desc k l b args) in
        lh_distinguishes k ev d rows sys /\
        lh_connected k ev d (lh_row_range vs) rows (lh_row_index vs) result
           (lh_direct_node k l ev d b tab rows (lh_row_index vs) result (lh_row_tag vs)) a /\
        (!q. a q IN lh_class k l /\ lh_el k (a q) = lh_fiber sys q)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`] LH_COMPILED_READY) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_DIRECT_DISTINGUISHES THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[LH_ROW_RANGE_AT; LH_ROW_UNIQUE];
    MATCH_MP_TAC LH_DIRECT_CONNECTED THEN ASM_SIMP_TAC[LH_ORIGINAL_SMALL];
    ASM_SIMP_TAC[LH_DIRECT_REALIZE; LH_ORIGINAL_SMALL]]);;

let LH_COMPILED_PREDICATE = prove
 (`!k:num->A->bool w e exp m r cap wide ps h vs d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ lh_leval r h = 0
    ==> let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
        let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let sys = lh_pred_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
        let a = lh_pred_header k ev d (lh_row_range vs) rows (lh_row_index vs) result in
        lh_connected k ev d (lh_row_range vs) rows (lh_row_index vs) result (\s f. lh_star k) a /\
        (!q. a q IN lh_class k 0 /\ lh_el k (a q) = lh_fiber sys q)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_PRED_REALIZE] THEN MATCH_MP_TAC LH_PRED_CONNECTED THEN
  EXISTS_TAC `lh_layout_height r cap h` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[LH_LAYOUT_HEIGHT; LT_0]; ASM_MESON_TAC[LH_COMPILED_LAYOUT]]);;
