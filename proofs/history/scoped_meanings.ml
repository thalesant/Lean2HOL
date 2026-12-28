(* Reading a stored constructor uses only its formal levels and the
   parameter coordinates in scope. Keep the first domain even if empty. *)
let LH_SCOPE_EVAL_AT = prove
 (`!k:num->A->bool w r b d u n l t.
    lh_scope l t /\ lh_uscope n t /\ list_of_seq r n = list_of_seq b n /\
    (!i. i < l ==> d i = u i)
    ==> lh_eval k w r d t = lh_eval k w b u t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) w r u t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_EVAL_FREE THEN ASM_MESON_TAC[LH_SCOPE_USES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`b:num->num`;
      `u:num->A`;`n:num`;`t:lh_term`] LH_KEY_EVAL) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
      `u:num->A`;`n:num`;`t:lh_term`] LH_KEY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LH_SPINE_USCOPE = prove
 (`!js n t. lh_uscope n (lh_apps t js) <=> lh_uscope n t /\ ALL (lh_uscope n) js`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; ALL] THEN
  REWRITE_TAC[LH_USCOPE; LH_PARAMS; IN_UNION] THEN MESON_TAC[]);;

let LH_SCOPE_PARALLEL = prove
 (`!ds k:num->A->bool w r b d u n l t js.
    lh_binders ds /\ lh_scope l (lh_close ds (lh_apps t js)) /\
    lh_uscope n (lh_close ds (lh_apps t js)) /\
    list_of_seq r n = list_of_seq b n /\ (!i. i < l ==> d i = u i)
    ==> lh_parallel k w r d ds w b u ds
          (\y. MAP (lh_eval k w r y) js) (\y. MAP (lh_eval k w b y) js)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CLOSE; ITLIST; LH_PARALLEL; LH_BINDERS;
    ALL; LH_APPS_SCOPE; LH_SPINE_USCOPE] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_MESON_TAC[LH_SCOPE_EVAL_AT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_ENTRY_INJ; CONS_11] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `h = lh_assume a`; LH_BIND; LH_SCOPE; GSYM LH_CLOSE;
    GSYM LH_BINDERS; LH_USCOPE; LH_PARAMS; IN_UNION; FORALL_AND_THM;
    TAUT `(p \/ q ==> a) <=> (p ==> a) /\ (q ==> a)`]) THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`;`a:lh_term`;`t:lh_entry list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_SCOPE_EVAL_AT THEN MAP_EVERY EXISTS_TAC [`n:num`;`l:num`] THEN
    ASM_REWRITE_TAC[LH_USCOPE]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`SUC l`;`t':lh_term`] THEN
  ASM_REWRITE_TAC[LH_USCOPE] THEN INDUCT_TAC THEN ASM_SIMP_TAC[LH_PUSH; LT_SUC]);;

let LH_ALIGN_ARITY = prove
 (`!ps r cap p g qs. lh_align r cap p g ps qs ==> LENGTH ps = LENGTH qs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ALIGN] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ASM_MESON_TAC[]);;

let LH_CTOR_AT = prove
 (`!a k:num->A->bool w e m r b cap fs ps h f d u.
    lh_ctor_ok e m b cap fs ps h f a /\ lh_binders (lh_fields a) /\
    list_of_seq r m = list_of_seq b m /\ (!i. i < LENGTH ps ==> d i = u i)
    ==> lh_ctor_meaning k w r d a = lh_ctor_meaning k w b u a`,
  MATCH_MP_TAC LH_CTOR_INDUCT THEN
  REWRITE_TAC[LH_CTOR_OK; LET_DEF; LET_END_DEF; LH_HAS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PARALLEL_MEANING THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_SCOPED; ALL; LH_CON_TAIL; LH_CALL;
    LH_APPS_APPEND] o MATCH_MP LH_EQ_SUPPORT) THEN
  REWRITE_TAC[LH_FIELDS; LH_RESULTS] THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_FIELDS]) THEN
  MATCH_MP_TAC LH_SCOPE_PARALLEL THEN ASM_MESON_TAC[LH_ALIGN_ARITY]);;

let LH_MEANINGS_AT = prove
 (`!k:num->A->bool w e m r b cap fs ps h f d u.
    lh_check_families e m b cap fs ps h /\ MEM f fs /\
    list_of_seq r m = list_of_seq b m /\ (!i. i < LENGTH (lh_pars f) ==> d i = u i)
    ==> lh_ctor_meanings k w r d f = lh_ctor_meanings k w b u f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_CTOR_MEANINGS] THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
  MATCH_MP_TAC LH_CTOR_AT THEN
  MAP_EVERY EXISTS_TAC [`APPEND e (lh_permit b (lh_headers m fs))`;`m:num`;`cap:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`f:lh_family`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[LH_FIELD_BINDERS];
    ASM_MESON_TAC[LH_ALIGN_ARITY; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_OK]]);;
