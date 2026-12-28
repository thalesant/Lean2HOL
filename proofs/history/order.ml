let LH_PARALLEL_MAP = prove
 (`!xs:A list ys:B list p f:A->C g:B->C.
    ALL2 p xs ys /\ (!x y. p x y ==> f x = g y) ==> MAP f xs = MAP g ys`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; MAP; CONS_11] THEN
  ASM_MESON_TAC[]);;

let LH_FLATTEN = prove
 (`!xs:A list ys:(B list)list p f:A->C list g:B->C.
   ALL2 p xs ys /\ (!x y. p x y ==> f x = MAP g y)
   ==> lh_concat_map f xs = MAP g (lh_concat_map I ys)`,
  REWRITE_TAC[LH_CONCAT_MAP] THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL2; ITLIST; MAP; MAP_APPEND; I_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[I_THM]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN BINOP_TAC THEN ASM_MESON_TAC[]);;

let LH_ROW_DATA = new_definition
 `lh_row_data c = (LENGTH (lh_fields c),lh_results c)`;;

let LH_OUTLINE = new_definition
 `lh_outline f = MAP lh_row_data (lh_ctors f)`;;

let LH_EXPANDED_OUTLINE = prove
 (`!f e s p q ren g. lh_expand_fam e s p q ren f g ==> lh_outline f = lh_outline g`,
  SUBGOAL_THEN `!c e s p q ren d. lh_expand_ctor e s p q ren c d ==> lh_row_data c = lh_row_data d`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LH_CTOR_INDUCT THEN REWRITE_TAC[LH_EXPAND_CTOR; LH_ROW_DATA] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_FIELDS; LH_RESULTS];
    MATCH_MP_TAC LH_FAM_INDUCT THEN REWRITE_TAC[LH_EXPAND_FAM; LH_OUTLINE] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_CTORS] THEN
    MATCH_MP_TAC LH_PARALLEL_MAP THEN EXISTS_TAC `lh_expand_ctor e s p q ren` THEN ASM_MESON_TAC[]]);;

let LH_BUNDLE_OUTLINE = prove
 (`!key ps vs. lh_copy_view ps key vs ==>
     MAP lh_outline (lh_bundle ps key) = MAP (lh_outline o lh_spec) vs`,
  MATCH_MP_TAC LH_KEY5_INDUCT THEN REWRITE_TAC[LH_COPY_VIEW; LH_BUNDLE; GSYM MAP_o] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PARALLEL_MAP THEN
  FIRST_ASSUM(fun th -> let f,args = strip_comb(concl th) in
    if fst(dest_const f) = "ALL2" then EXISTS_TAC (hd args) else failwith "pair") THEN
  ASM_REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_SPEC]);;
