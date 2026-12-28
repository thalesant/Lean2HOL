let LH_SINGLE_VIEW_OWNER = prove
 (`!e m r cap fs ks hits wide v packs out.
    lh_install e m r cap fs ks hits wide [v] packs out
    ==> MEM (lh_owner v) fs /\
        ?ss. v = lh_component (lh_owner v) (lh_formals m)
          (lh_vars (LENGTH (lh_pars (HD fs))) 0) (lh_owner v) ss`,
  REWRITE_TAC[LH_INSTALL;LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF;LET_END_DEF] LH_EXPANSION]) THEN
  SUBGOAL_THEN `0 < LENGTH (fs:lh_family list)` ASSUME_TAC THENL
   [REWRITE_TAC[LT_NZ; LENGTH_EQ_NIL] THEN FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES]); ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ORDERED_AT o
    check(fun th -> is_comb(concl th) && rand(concl th) = `orig:lh_view list`)) THEN
  SUBGOAL_THEN `v:lh_view = EL 0 orig` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `EL 0:lh_view list->lh_view` o check
      (fun th -> is_eq(concl th) && lhs(concl th) = `[v:lh_view]`)) THEN
    SUBGOAL_THEN `0 < LENGTH (orig:lh_view list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[EL_APPEND] THEN REWRITE_TAC[EL; HD]];
    FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th -> is_forall(concl th) &&
      is_imp(snd(dest_forall(concl th))) && lhand(snd(dest_forall(concl th))) = `j < LENGTH (fs:lh_family list)`)) THEN
    ASM_REWRITE_TAC[LH_ORIGINAL_VIEW] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_OWNER] THEN
    ASM_SIMP_TAC[MEM_EL] THEN MESON_TAC[]]);;

let LH_NAT_WIDE = prove
 (`!e r cap a z s ks hits wide v packs out.
    lh_install e 0 r cap [lh_nat_family a z s] ks hits wide [v] packs out
    ==> wide = [lh_nat_family a z s]`,
  REWRITE_TAC[LH_INSTALL;LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF;LET_END_DEF] LH_EXPANSION]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_ORDERED_AT o check(fun th ->
    is_comb(concl th) && rand(concl th) = `roots:lh_family list`)) THEN
  REWRITE_TAC[LENGTH; MAP; LH_NAT_FAMILY; LH_NAME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SYM) (MP_TAC o REWRITE_RULE[EL;HD;LT_0] o SPEC `0`)) THEN
  REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_POSITIVE]) THEN
  ASM_REWRITE_TAC[LENGTH; LENGTH_APPEND; ADD_CLAUSES; SUC_INJ] THEN
  DISCH_THEN(SUBST1_TAC o REWRITE_RULE[LENGTH_EQ_NIL] o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) && rand(concl th) = `HD (roots:lh_family list)`)) THEN
  ASM_REWRITE_TAC[HD; APPEND_NIL; GSYM LH_NAT_FAMILY] THEN
  REWRITE_TAC[CONS_11] THEN DISCH_THEN(ACCEPT_TAC o MATCH_MP LH_NAT_EXPANDS));;

let LH_NAT_RECORD = prove
 (`!xs t ys cap m fs ks hits wide v packs a z s nr.
    let e = lh_record_run [] xs in
    lh_program lh_catalog cap [] (APPEND xs (CONS t ys)) /\
    FST t = lh_inductives m fs ks hits wide [v] packs /\
    lh_name (lh_owner v) = a /\
    MEM (lh_block 0 [lh_nat_family a z s] nr) (lh_record_run [] (APPEND xs (CONS t ys)))
    ==> m = 0 /\ fs = [lh_nat_family a z s] /\ v = lh_nat_view a z s`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_BACKS]) THEN
  ASM_REWRITE_TAC[LH_TRANSACTION] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_SINGLE_VIEW_OWNER) THEN
  MP_TAC(SPECL [`APPEND xs (CONS (t:lh_tx#lh_item list#(lh_item list)list) ys)`;`cap:num`;
    `0`;`[lh_nat_family a z s]`;`nr:num list`;`a:num`] LH_BLOCK_AT_RANK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MAP;MEM;LH_NAT_FAMILY; LH_NAME]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_record_rank (APPEND xs (CONS t ys)) a = SUC (LENGTH xs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_RANK_BLOCK]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`;EL_APPEND;LT_REFL;SUB_REFL;EL;HD;
    injectivity "lh_tx";CONS_11] THEN STRIP_TAC THEN
  SUBST_ALL_TAC (ASSUME `m = 0`) THEN SUBST_ALL_TAC (ASSUME `fs = [lh_nat_family a z s]`) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP LH_NAT_WIDE) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF;LET_END_DEF] LH_INSTALL]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES])
    (ASSUME_TAC o el 2 o CONJUNCTS)) THEN
  SUBGOAL_THEN `lh_shapes v = [[];[lh_child 0 [] []]]` ASSUME_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_SUCCESSOR_SHAPES) THEN
    MAP_EVERY EXISTS_TAC [`lh_record_run [] xs`;`s':num->num`;`lh_select_cap (lh_record_run [] xs) t`;
      `a:num`;`z:num`;`s:num`;`lh_height (HD [lh_nat_family a z s])`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) && rand(concl th) = `[v:lh_view]`)) THEN
    REWRITE_TAC[HD;LH_NAT_FAMILY;LH_PARS]; ALL_TAC] THEN
  REWRITE_TAC[] THEN SUBGOAL_THEN `lh_owner v = lh_nat_family a z s` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM]; ALL_TAC] THEN
  UNDISCH_TAC `lh_shapes v = [[];[lh_child 0 [] []]]` THEN
  FIRST_X_ASSUM(MP_TAC o check(fun th -> is_eq(concl th) && lhs(concl th) = `v:lh_view`)) THEN
  ASM_REWRITE_TAC[LH_FORMALS; LH_VARS; LH_NAT_VIEW; LH_NAT_FAMILY; HD;LH_PARS;LENGTH;
    list_of_seq;REVERSE] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LH_SHAPES] THEN MESON_TAC[]);;
