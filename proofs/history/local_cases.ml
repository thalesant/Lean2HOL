let LH_LOCAL_ROW = prove
 (`!wide vs i j.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    i < LENGTH wide /\ j < LENGTH (lh_ctors (EL i wide))
    ==> ?z. lh_row_at vs i z j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_ROW_EXISTS THEN
  SUBGOAL_THEN `LENGTH (wide:lh_family list) = LENGTH (vs:lh_view list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_MAP]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `EL i:((num#lh_term list)list)list->(num#lh_term list)list`) THEN
  SUBGOAL_THEN `i < LENGTH (vs:lh_view list)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[EL_MAP; o_THM; LH_OUTLINE] THEN ASM_MESON_TAC[LENGTH_MAP]);;

let LH_AT_LOCAL = prove
 (`!k:num->A->bool v r d wide vs i z j js ys.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ lh_row_at vs i z j
    ==> z IN lh_row_range vs /\ lh_row_tag vs z = j /\
        j < LENGTH (lh_ctor_meanings k v r d (EL i wide)) /\
        (lh_written_at k v r d wide vs (i,js) z ys <=>
         SND (EL j (lh_ctor_meanings k v r d (EL i wide))) js ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`wide:lh_family list`;`vs:lh_view list`;`i:num`;`z:num`;`j:num`] LH_WIDE_ROW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ROW_AT]) THEN
  ASM_SIMP_TAC[LH_WRITTEN_AT; LH_ROW_TAG; LH_ROW_INDEX; LH_ROW_RANGE; IN_ELIM_THM;
    LH_CTOR_MEANINGS; LENGTH_MAP; EL_MAP; LH_CTOR_MEANING; LH_WRITTEN_CASE;
    LH_INDEX_AT; PAIR_EQ] THEN MESON_TAC[]);;

let LH_LOCAL_CASES = prove
 (`!k:num->A->bool v r d wide vs i js ys j.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ i < LENGTH wide
    ==> ((?z. z IN lh_row_range vs /\ lh_row_tag vs z = j /\
              lh_written_at k v r d wide vs (i,js) z ys) <=>
         j < LENGTH (lh_ctor_meanings k v r d (EL i wide)) /\
         SND (EL j (lh_ctor_meanings k v r d (EL i wide))) js ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `lh_row_index vs z = i` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_WRITTEN_AT; LH_WRITTEN_CASE; LH_INDEX_AT; PAIR_EQ]; ALL_TAC] THEN
    MP_TAC(SPECL [`vs:lh_view list`;`z:num`] LH_ROW_RANGE_AT) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_AT_LOCAL];
    DISCH_TAC THEN SUBGOAL_THEN `?z. lh_row_at vs i z j` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC LH_LOCAL_ROW THEN EXISTS_TAC `wide:lh_family list` THEN
      ASM_MESON_TAC[LH_CTOR_MEANINGS; LENGTH_MAP]; ASM_MESON_TAC[LH_AT_LOCAL]]]);;
