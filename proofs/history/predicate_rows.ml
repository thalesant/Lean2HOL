let LH_PREDICATE_ROWS = prove
 (`!k:num->A->bool u r d wide vs i js value.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ i < LENGTH wide
    ==> (lh_local_predicate k js (lh_ctor_meanings k u r d (EL i wide)) value <=>
          value = lh_prp k (?j ys. j IN lh_row_range vs /\
                        lh_written_at k u r d wide vs (i,js) j ys))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_LOCAL_PREDICATE] THEN
  SUBGOAL_THEN
   `!j ys. j < LENGTH (lh_ctor_meanings (k:num->A->bool) u r d (EL i wide)) /\
      SND (EL j (lh_ctor_meanings k u r d (EL i wide))) js ys <=>
      ?z. z IN lh_row_range vs /\ lh_row_tag vs z = j /\
          lh_written_at k u r d wide vs (i,js) z ys`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_LOCAL_CASES THEN
    ASM_REWRITE_TAC[]; AP_TERM_TAC THEN AP_TERM_TAC THEN MESON_TAC[]]);;
