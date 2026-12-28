(* Local obligations left at a nonordinary update. Old values and
   source-side invariants are consequences, not input obligations. *)
let LH_EXTENSION_DATA = new_definition
 `lh_extension_data (k:num->A->bool) e w out v <=>
    lh_agrees (lh_vocab e) w v /\
    (!j r. lh_export out j /\ ~lh_export e j ==> lh_meets k v r j) /\
    (!m r b. lh_primitives_ready k v out m r b /\
       !u. lh_agrees (lh_vocab out) v u ==>
          lh_record_cases k u out m r b /\ lh_projection_table k u out m r b /\
          lh_builds k u out m r b /\ lh_installed_peers k u out m r b /\ lh_q_domains k u out m r b)`;;

let LH_LIVE_EXPORTS = prove
 (`!k:num->A->bool w e j r. lh_live k e w /\ lh_export e j ==> lh_meets k w r j`,
  REWRITE_TAC[LH_LIVE; LH_REALIZATION; LH_PREPARED; LH_REGISTER] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `r:num->num`] LH_MANIFEST_VALUES) THEN
  ASM_REWRITE_TAC[LH_SIGNATURE; GSYM ALL_MEM; LH_MANIFEST_MEM] THEN ASM_MESON_TAC[]);;

let LH_EXTENDED_VALUES = prove
 (`!k:num->A->bool w e out v r. lh_live k e w /\ lh_prepared out /\
    lh_extension_data k e w out v ==> lh_values k v r out`,
  REWRITE_TAC[LH_EXTENSION_DATA] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`out:lh_item list`;
    `r:num->num`] LH_MANIFEST_VALUES) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LH_SIGNATURE; GSYM ALL_MEM; LH_MANIFEST_MEM] THEN
  X_GEN_TAC `j:lh_request` THEN DISCH_TAC THEN ASM_CASES_TAC `lh_export e j` THENL
   [MATCH_MP_TAC LH_MEETS_AGREE THEN MAP_EVERY EXISTS_TAC [`lh_vocab e`;`w:lh_symbol->A list->A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LH_LIVE; LH_PREPARED; LH_ENV_SUPPORT]; ASM_MESON_TAC[LH_LIVE_EXPORTS]];
    ASM_MESON_TAC[]]);;

let LH_EXTENSION_LIVE = prove
 (`!k:num->A->bool w e out v. oc_sizes k /\ lh_live k e w /\ lh_prepared out /\
    lh_extension_data k e w out v ==> lh_live k out v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_LIVE; LH_REALIZATION] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[LH_EXTENDED_VALUES]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_EXTENSION_DATA]) THEN
  REWRITE_TAC[LH_MEETS] THEN MATCH_MP_TAC LH_STABLE_OPERATIONS THEN
  ASM_REWRITE_TAC[LH_PUBLIC_OPERATIONS] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`out:lh_item list`;`m:num`;
     `r:num->num`;`cap:num`;`lh_vocab out`] LH_PRIMITIVE_EXTENSION) THEN
  ASM_SIMP_TAC[LH_PRIM_VOCAB] THEN ASM_MESON_TAC[LH_REGISTER_LAWS; LH_PREPARED]);;
