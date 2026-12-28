let LH_REBASE_ASSEMBLE = prove
 (`!slots s r k:num->A->bool w v.
    lh_agrees s w v /\ ALL (lh_slot_reads s r) slots ==>
    !d j x f flag. lh_assemble k (lh_eval k w r) d slots j x f flag =
                  lh_assemble k (lh_eval k v r) d slots j x f flag`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_ASSEMBLE]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[ALL; LH_SLOT_READS; LH_ASSEMBLE; LH_SLOT_CASE; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:lh_symbol->bool`;`r:num->num`;`k:num->A->bool`;
    `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[CONS_11] THEN
  MP_TAC(ISPECL [`a1:lh_term list`;`s:lh_symbol->bool`;`r:num->num`;`k:num->A->bool`;
    `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`] LH_REBASE_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let LH_ACTUAL_MATCH = prove
 (`!slots k:num->A->bool v d j x b ys.
    lh_actual_fields k v d slots j x b ys ==> lh_match_given k slots x ys`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_ACTUAL_FIELDS; LH_MATCH_GIVEN]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_ACTUAL_FIELDS; LH_MATCH_GIVEN; LH_SLOT_CASE] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let LH_PORT_DATA = prove
 (`!k:num->A->bool w r d cs rows owner result n c s f vocab u.
    let v = lh_eval k w r and ev = lh_eval k u r in
    let slots = rows (lh_row_number k s) and x = SND (lh_unpair k s) in
    let sys = lh_compact_rules k v d cs rows owner result n in
    let ys = lh_stored k v d rows s f F and t = lh_shape_target k v d rows s in
    oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
    lh_applicable sys (s,f) /\ ALL (lh_slot_reads vocab r) slots /\ lh_agrees vocab u w
    ==> lh_wired k ev d slots 0 x (c o t) /\ lh_match_given k slots x ys /\
        (!p. p IN lh_ports k ev d slots 0 x ==>
             lh_child_at k slots 0 ys p = f p /\ p IN lh_shape_ports k v d rows s /\
             lh_port_target k ev d slots 0 x p = t p /\ f p IN lh_fiber sys (t p)) /\
        (!a. lh_assemble k ev d slots 0 x a T = lh_stored k v d rows s a T)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`(rows:num->lh_slot list) (lh_row_number k (s:A))`;`vocab:lh_symbol->bool`;
    `r:num->num`;`k:num->A->bool`;`u:lh_symbol->A list->A`;`w:lh_symbol->A list->A`] in
  MP_TAC(ISPECL args LH_REBASE_ASSEMBLE) THEN MP_TAC(ISPECL args LH_REBASE_SLOTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(MATCH_MP LH_COMPACT_FIELDS (CONJ th (CONJ a b)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_COMPACT_APPLICABLE]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `s:A` o GEN_REWRITE_RULE I [LH_CONNECTED]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_ACTUAL_MATCH) THEN
  ASM_REWRITE_TAC[LH_SHAPE_TARGET; LH_STORED] THEN
  ASM_MESON_TAC[LH_SHAPE_PORTS; LH_SHAPE_TARGET; LH_STORED]);;
