let LH_SECTION_PRODUCT = prove
 (`!ds k:num->A->bool y rho q es w r d f:(num->A)->B g t b.
    lh_parallel k w r d (MAP lh_assume ds) y rho q es f g /\
    (!zs p. lh_walk_fields k y rho q es zs p ==>
       lh_eval k y rho p t = b (lh_tuple k zs))
    ==> lh_eval k y rho q (lh_close es t) = lh_input_product k (lh_eval k w r) d ds b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; LH_PARALLEL; LH_ENTRY_INJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_INPUT_PRODUCT; LH_CLOSE; ITLIST] THEN ASM_MESON_TAC[LH_WALK_FIELDS];
    ASM_REWRITE_TAC[LH_INPUT_PRODUCT; LH_CLOSE; ITLIST; LH_BIND; LH_EVAL] THEN
    REWRITE_TAC[GSYM LH_CLOSE] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_PI_CONG THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN GEN_TAC THEN DISCH_TAC THEN
    BETA_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`f:(num->A)->B`;`g:(num->A)->B`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (x:A) zs`;`p:num->A`]) THEN
      ASM_REWRITE_TAC[LH_WALK_FIELDS; CONS_11; LH_ENTRY_INJ; LH_TUPLE] THEN ASM_MESON_TAC[]]]);;

let LH_SECTION_LAMBDA = prove
 (`!ds k:num->A->bool y rho q es w r d f:(num->A)->B g t b.
    lh_parallel k w r d (MAP lh_assume ds) y rho q es f g /\
    (!zs p. lh_walk_fields k y rho q es zs p ==>
       lh_eval k y rho p t = b (lh_tuple k zs))
    ==> lh_eval k y rho q (lh_abstract es t) = lh_curry_inputs k (lh_eval k w r) d ds b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; LH_PARALLEL; LH_ENTRY_INJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_CURRY_INPUTS; LH_ABSTRACT; ITLIST] THEN ASM_MESON_TAC[LH_WALK_FIELDS];
    ASM_REWRITE_TAC[LH_CURRY_INPUTS; LH_ABSTRACT; ITLIST; LH_ENTRY_INJ; SELECT_REFL; LH_EVAL] THEN
    REWRITE_TAC[GSYM LH_ABSTRACT] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_LAM_CONG THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN GEN_TAC THEN DISCH_TAC THEN
    BETA_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`f:(num->A)->B`;`g:(num->A)->B`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (x:A) zs`;`p:num->A`]) THEN
      ASM_REWRITE_TAC[LH_WALK_FIELDS; CONS_11; LH_ENTRY_INJ; LH_TUPLE] THEN ASM_MESON_TAC[]]]);;

(* Only equality of binder domains is needed for insertion. Endpoint
   values are recovered separately after the actual input walk. *)
let LH_SECTION_SHIFT = prove
 (`!ds k:num->A->bool w r d y rho p es f:(num->A)->B g q u.
    lh_parallel k w r d (MAP lh_assume ds) y rho p es f g /\ q o u = p
    ==> lh_parallel k w r d (MAP lh_assume ds) y rho q (lh_tren u es)
          (\z. T) (\z. T)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; LH_PARALLEL; LH_ENTRY_INJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_REWRITE_TAC[LH_TREN; LH_TSUB]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_TREN; LH_TSUB; LH_EMAP; LH_ENTRY_INJ; LH_LIFT_REN;
    GSYM LH_RENAME_AS_SUB; LH_EVAL_RENAME] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  MAP_EVERY EXISTS_TAC [`lh_rename u b`;`lh_tren (lh_rup u) ts`] THEN
  ASM_REWRITE_TAC[LH_TREN; LH_EVAL_RENAME] THEN REWRITE_TAC[GSYM LH_TREN] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_push (x:A) p`;`f:(num->A)->B`;`g:(num->A)->B`] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[o_THM; LH_RUP; LH_PUSH] THEN ASM_MESON_TAC[o_THM]);;
