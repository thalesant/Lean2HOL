let LH_PAIR_ROW = prove
 (`!k:num->A->bool y r d u e vs0 i z j pars us qs ps wide vs b.
    let a = EL i vs0 and t = EL b vs in
    lh_block_sources e /\ lh_register e /\ lh_row_at vs0 i z j /\
    lh_listed e (lh_owner a) /\ LENGTH qs = LENGTH pars /\
    (lh_original_view (LENGTH us) pars (lh_owner a) a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) (lh_owner a)) /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars (lh_owner a)) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    (!n. n < LENGTH qs ==> lh_eval k y r d (lh_feed lh_var qs n) = u n) /\
    lh_catalogue_prefix e wide vs b =
      lh_sub (lh_feed lh_var qs) (lh_inst (lh_actuals us) (lh_catalogue_call vs0 i)) /\
    (b < LENGTH wide ==> b < LENGTH vs /\ lh_listed e (lh_owner t) /\
       lh_spec t = lh_special ps (lh_levels t) (lh_fixed_args t) (lh_owner t))
    ==> b < LENGTH wide /\ lh_owner t = lh_owner a /\
        lh_levels t = MAP (lh_lsub (lh_actuals us)) (lh_levels a) /\
        lh_fixed_args t = MAP (lh_open_many qs o lh_inst (lh_actuals us)) (lh_fixed_args a) /\
        ?z'. lh_row_at vs b z' j /\
            lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
            lh_ctor_meaning k y r d (lh_row_ctor vs z') =
            lh_ctor_meaning k y (lh_leval r o lh_actuals us) u (lh_row_ctor vs0 z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROW_BOUNDS) THEN
  MP_TAC(SPECL [`e:lh_item list`;`wide:lh_family list`;`vs:lh_view list`;`b:num`;
    `vs0:lh_view list`;`i:num`;`us:lh_level list`;`qs:lh_term list`] LH_PAIR_PREFIX) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `b < LENGTH (wide:lh_family list)`)) THEN
  MP_TAC(SPECL [`e:lh_item list`;`EL i (vs0:lh_view list)`;`pars:lh_entry list`;
    `ps:lh_entry list`;`us:lh_level list`;`qs:lh_term list`;`j:num`] LH_PAIR_VIEW) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`vs:lh_view list`;`b:num`;`j:num`] LH_ROW_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `z':num` ASSUME_TAC)] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN EXISTS_TAC `z':num` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_ROW_AT]) THEN ASM_REWRITE_TAC[LH_ROW_CTOR; FST; SND] THEN
  ASM_SIMP_TAC[LH_SPECIAL_MEANING] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_VIEW_TAIL) THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`LENGTH (us:lh_level list)`;`pars:lh_entry list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[o_THM]);;

let LH_PAIR_COPY = prove
 (`!e m r cap fs ps h ks hits wide vs q roots bundles b.
    let t = EL b vs in
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_fresh e (lh_names wide) /\
    LENGTH fs <= b /\ b < LENGTH wide
    ==> b < LENGTH vs /\ lh_listed e (lh_owner t) /\
        lh_spec t = lh_special ps (lh_levels t) (lh_fixed_args t) (lh_owner t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `b < LENGTH (vs:lh_view list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WIDE_ORDER; LENGTH_MAP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
      `ps:lh_entry list`;`h:lh_level`;`ks:lh_instance list`;`hits:lh_hit list`;
      `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
      `bundles:(lh_family list)list`;`b:num`] LH_COPY_MATCH) THEN
    ASM_REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_EXPANSION]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `lh_nested gs us qs`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[LH_COPY_GUARDS] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
    REWRITE_TAC[LH_LISTED] THEN MAP_EVERY EXISTS_TAC [`n:num`;`gs:lh_family list`;`nr:num list`] THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_COPY_SPEC]]);;

(* The written half of the premise of LH_MATCHED_ORIGINS. Keep the
   ordinal and specialized syntax for the later path argument. *)
let LH_PAIR_WRITTEN = prove
 (`!k:num->A->bool y r d u e vs0 z pars us qs ps wide vs b C0 C p ys.
    let i = FST p and j = lh_row_tag vs0 z in
    let a = EL i vs0 and t = EL b vs in
    lh_block_sources e /\ lh_register e /\ z IN lh_row_range vs0 /\
    lh_listed e (lh_owner a) /\ LENGTH qs = LENGTH pars /\
    (lh_original_view (LENGTH us) pars (lh_owner a) a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) (lh_owner a)) /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars (lh_owner a)) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    (!n. n < LENGTH qs ==> lh_eval k y r d (lh_feed lh_var qs n) = u n) /\
    lh_catalogue_prefix e wide vs b =
      lh_sub (lh_feed lh_var qs) (lh_inst (lh_actuals us) (lh_catalogue_call vs0 i)) /\
    (b < LENGTH wide ==> b < LENGTH vs /\ lh_listed e (lh_owner t) /\
       lh_spec t = lh_special ps (lh_levels t) (lh_fixed_args t) (lh_owner t)) /\
    C0 p z ys /\
    (C0 p z ys ==> i = lh_row_index vs0 z /\
      SND (lh_ctor_meaning k y (lh_leval r o lh_actuals us) u (lh_row_ctor vs0 z)) (SND p) ys) /\
    (!z' p' xs. z' IN lh_row_range vs /\ FST p' = lh_row_index vs z' /\
       SND (lh_ctor_meaning k y r d (lh_row_ctor vs z')) (SND p') xs ==> C p' z' xs)
    ==> b < LENGTH wide /\ lh_row_at vs0 i z j /\
        ?z'. z' IN lh_row_range vs /\ lh_row_at vs b z' j /\
            lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
            C (b,SND p) z' ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
    `(C0:num#A list->num->A list->bool) p z ys`)) THEN
  SUBGOAL_THEN `lh_row_at vs0 (FST (p:num#A list)) z (lh_row_tag vs0 z)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `FST (p:num#A list) = lh_row_index vs0 z`] THEN
    MATCH_MP_TAC LH_ROW_RANGE_AT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;`u:num->A`;
    `e:lh_item list`;`vs0:lh_view list`;`FST (p:num#A list)`;`z:num`;`lh_row_tag vs0 z`;
    `pars:lh_entry list`;`us:lh_level list`;`qs:lh_term list`;`ps:lh_entry list`;`wide:lh_family list`;
    `vs:lh_view list`;`b:num`] LH_PAIR_ROW) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `z':num` THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[LH_ROW_AT] (ASSUME `lh_row_at vs b z' (lh_row_tag vs0 z)`)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_REWRITE_TAC[LH_ROW_RANGE; IN_ELIM_THM];
    FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[FST; SND; LH_ROW_INDEX; LH_ROW_RANGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[FST; SND]]);;
