let LH_WIDE_ORDER = prove
 (`!e m r cap fs ps h keys hits wide vs.
    lh_expansion e m r cap fs ps h keys hits wide vs ==>
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs`,
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MAP_APPEND] THEN BINOP_TAC THENL
   [TRANS_TAC EQ_TRANS `MAP lh_outline fs` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_PARALLEL_MAP THEN
      EXISTS_TAC `lh_expand_fam e (MAP lh_name fs) (lh_formals m,LENGTH (ps:lh_entry list)) q I` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[LH_EXPANDED_OUTLINE];
      MATCH_MP_TAC LH_PARALLEL_MAP THEN EXISTS_TAC `lh_original_view m ps` THEN
      ASM_REWRITE_TAC[LH_ORIGINAL_VIEW; o_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_SPEC]];
    TRANS_TAC EQ_TRANS `lh_concat_map (\key. MAP lh_outline (lh_bundle ps key)) keys` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_FLATTEN THEN
      EXISTS_TAC `\key bs. ALL2 (lh_expand_fam e (MAP lh_name fs)
          (lh_formals m,LENGTH (ps:lh_entry list)) q (q key)) (lh_bundle ps key) bs` THEN
      ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_PARALLEL_MAP THEN
      EXISTS_TAC `lh_expand_fam e (MAP lh_name fs) (lh_formals m,LENGTH (ps:lh_entry list)) q (q x)` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[LH_EXPANDED_OUTLINE];
      MATCH_MP_TAC LH_FLATTEN THEN EXISTS_TAC `lh_copy_view ps` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[LH_BUNDLE_OUTLINE]]]);;

let LH_WIDE_ROW = prove
 (`!wide vs i k j.
     MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ lh_row_at vs i k j
     ==> i < LENGTH wide /\ j < LENGTH (lh_ctors (EL i wide)) /\
         lh_results (EL j (lh_ctors (EL i wide))) = lh_results (lh_row_ctor vs k) /\
         LENGTH (lh_fields (EL j (lh_ctors (EL i wide)))) = LENGTH (lh_fields (lh_row_ctor vs k)) /\
         EL j (lh_shapes (EL i vs)) = lh_row_shapes vs k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROW_BOUNDS) THEN
  SUBGOAL_THEN `LENGTH (wide:lh_family list) = LENGTH (vs:lh_view list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_outline (EL i wide) = lh_outline (lh_spec (EL i vs))` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `EL i:((num#lh_term list)list)list->(num#lh_term list)list`)
    THEN ASM_SIMP_TAC[EL_MAP; o_THM];
    REWRITE_TAC[LH_OUTLINE] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `j < LENGTH (lh_ctors (EL i wide))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_MAP]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `EL j:(num#lh_term list)list->num#lh_term list`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_ROW_AT]) THEN
  ASM_SIMP_TAC[EL_MAP; LH_ROW_CTOR; LH_ROW_SHAPES; FST; SND; LH_ROW_DATA; PAIR_EQ] THEN
  MESON_TAC[]);;

let LH_CHOSEN_ROWS = prove
 (`!k:num->A->bool w e exp m r cap wide ps h vs.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> ?pick. !i z j. lh_row_at vs i z j ==>
        lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
          wide ps h ps ps I i (lh_results (lh_row_ctor vs z))
          (lh_fields (EL j (lh_ctors (EL i wide)))) (lh_row_shapes vs z)
          (FST (pick z)) (SND (pick z)) /\
        (!d. lh_fits k w r ps d ==>
          lh_layout k (lh_eval k w r) (lh_layout_height r cap h) d (FST (pick z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`] LH_ORDERED_ROWS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `pick:num->num->lh_slot list#lh_term list` (LABEL_TAC "rows")) THEN
  EXISTS_TAC `\z. (pick:num->num->lh_slot list#lh_term list)
                     (FST (EL z (lh_rows vs))) (SND (EL z (lh_rows vs)))` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`wide:lh_family list`;`vs:lh_view list`;`i:num`;`z:num`;`j:num`] LH_WIDE_ROW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "rows" (MP_TAC o SPECL [`i:num`;`j:num`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_ROW_AT]) THEN ASM_REWRITE_TAC[FST; SND]);;
