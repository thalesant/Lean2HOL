let LH_COMPLETION = new_definition
 `lh_completion fs i (f:(num->A)->num#A list->A) u =
    let n = LENGTH (lh_indices (EL i fs)) in
    f (u o (\j. n+j)) (i,REVERSE (list_of_seq u n))`;;

let LH_HEADER_VALUE = new_definition
 `lh_header_value (k:num->A->bool) w r fs i f =
    lh_curry_telescope k w r (\j. lh_star k)
      (APPEND (lh_pars (EL i fs)) (lh_indices (EL i fs))) (lh_completion fs i f)`;;

let LH_COMPLETION_AT = prove
 (`!k:num->A->bool w r fs i d ys u f.
    lh_walk_fields k w r d (lh_indices (EL i fs)) ys u
    ==> lh_completion fs i f u = f d (i,ys)`,
  REWRITE_TAC[LH_COMPLETION; LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_MESON_TAC[LH_WALK_FIELDS_OFFSET]);;

let LH_HEADER_FACTS = prove
 (`!e m r cap fs ps h i. lh_check_families e m r cap fs ps h /\ i < LENGTH fs
   ==> let a = EL i fs in
       lh_align r cap (lh_derives e m r cap) [] ps (lh_pars a) /\
       lh_binders (lh_pars a) /\ lh_binders (lh_indices a) /\
       lh_n2 e m r cap [] (APPEND (lh_pars a) (lh_indices a)) /\
       lh_leval r (lh_height a) = lh_leval r h`,
  REWRITE_TAC[LH_CHECK_FAMILIES; LH_HEADER_OK; LET_DEF; LET_END_DEF; GSYM ALL_MEM; LH_N2;
    APPEND; LH_LEQUIV] THEN MESON_TAC[LH_ALIGN_BINDERS; MEM_EL]);;

let LH_HEADER_END = prove
 (`!k:num->A->bool w e m r cap fs ps h i f.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    i < LENGTH fs /\
    (!d q. lh_fits k w r ps d /\ lh_index_domain k w r d fs q ==>
           f d q IN lh_class k (lh_leval r h))
    ==> !u. lh_fits k w r (APPEND (lh_pars (EL i fs)) (lh_indices (EL i fs))) u ==>
        lh_completion fs i f u IN lh_class k (lh_leval r h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`i:num`] LH_HEADER_FACTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`lh_indices (EL i fs)`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `lh_pars (EL i fs)`;`u:num->A`] LH_FITS_READ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lh_pars (EL i fs)`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `[]:lh_entry list`;`d:num->A`] LH_FITS_READ) THEN
  ASM_REWRITE_TAC[APPEND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`fs:lh_family list`;
    `i:num`;`d:num->A`;`ys:A list`;`u:num->A`;`f:(num->A)->num#A list->A`] LH_COMPLETION_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[LH_INDEX_DOMAIN; FST; SND] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`ps:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `r:num->num`;`[]:lh_entry list`;`d':num->A`;`ys':A list`;`d:num->A`] LH_WALK_FITS) THEN
    ASM_REWRITE_TAC[APPEND] THEN ASM_MESON_TAC[LH_ALIGN_WALK];
    ASM_MESON_TAC[LH_WALK_SEQUENCE]]);;
