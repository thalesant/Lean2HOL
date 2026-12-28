let LH_PRIVATE_FRONTS = prove
 (`!key ps e s p q bs.
    ALL2 (lh_expand_fam e s p q (q key)) (lh_bundle ps key) bs
    ==> MAP (lh_private_front ps) (lh_sibling_list q key) = MAP lh_front bs`,
  MATCH_MP_TAC LH_KEY5_INDUCT THEN MAP_EVERY X_GEN_TAC [`a0:lh_family list`;`a1:lh_level list`;`a2:lh_term list`] THEN REWRITE_TAC[LH_PRIVATE_LIST; LH_BUNDLE; GSYM MAP_o] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `MAP (\b. ((q:lh_instance->num->num) (lh_nested a0 a1 a2) (lh_name b),lh_pars b,lh_indices b,lh_height b))
                        (lh_bundle ps (lh_nested a0 a1 a2))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_BUNDLE; GSYM MAP_o; o_DEF; LH_PRIVATE_FRONT; LET_DEF; LET_END_DEF;
       FST; SND; LH_SPECIAL; LH_NAME; LH_PARS];
    MATCH_MP_TAC LH_PARALLEL_MAP THEN
    EXISTS_TAC `lh_expand_fam e s p (q:lh_instance->num->num) (q (lh_nested a0 a1 a2))` THEN
    ASM_REWRITE_TAC[LH_BUNDLE] THEN MESON_TAC[LH_EXPAND_FRONT]]);;

let LH_MAP_FLAT = prove
 (`!xs:A list f:A->B list g:B->C.
    MAP g (lh_concat_map f xs) = lh_concat_map (\x. MAP g (f x)) xs`,
  REWRITE_TAC[LH_CONCAT_MAP] THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; ITLIST; MAP_APPEND]);;

let LH_FRONT_ORDER = prove
 (`!fs roots e s p q ps keys bundles.
    ALL2 (lh_expand_fam e s p q I) fs roots /\
    ALL2 (\key bs. ALL2 (lh_expand_fam e s p q (q key)) (lh_bundle ps key) bs)
         keys bundles
    ==> MAP lh_front (APPEND roots (lh_concat_map I bundles)) =
        APPEND (MAP lh_front fs)
               (MAP (lh_private_front ps) (lh_concat_map (lh_sibling_list q) keys))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MAP_APPEND] THEN
  CONV_TAC SYM_CONV THEN BINOP_TAC THENL
   [MATCH_MP_TAC LH_PARALLEL_MAP THEN EXISTS_TAC `lh_expand_fam e s p (q:lh_instance->num->num) I` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[REWRITE_RULE[I_THM]
      (SPECL [`a:lh_family`;`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
              `q:lh_instance->num->num`;`I:num->num`;`b:lh_family`] LH_EXPAND_FRONT); LH_FRONT];
    GEN_REWRITE_TAC LAND_CONV [LH_MAP_FLAT] THEN MATCH_MP_TAC LH_FLATTEN THEN
    EXISTS_TAC `\key bs. ALL2 (lh_expand_fam e s p (q:lh_instance->num->num) (q key)) (lh_bundle ps key) bs` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[LH_PRIVATE_FRONTS]]);;
