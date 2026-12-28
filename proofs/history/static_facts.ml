let LH_NO_NEW_BLOCKS = prove
 (`!k:num->A->bool e w out y.
    lh_prepared e /\ lh_indexed e /\ lh_same_keys e out /\ lh_vocab e SUBSET lh_vocab out /\
    lh_agrees (lh_vocab e) w y /\ lh_ctor_data k w e /\
    (!n fs nr. MEM (lh_block n fs nr) out ==> MEM (lh_block n fs nr) e)
    ==> lh_ctor_data k y out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_CTOR_DATA] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_EARLIER_CTOR THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_LISTED]);;

let LH_ORDINARY_STATIC = prove
 (`!e a limit.
    lh_step_check lh_catalog limit e a /\ lh_plain_record a
    ==> lh_static e (lh_record_out e a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_RECORD_STEP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PLAIN]) THEN
  ASM_REWRITE_TAC[LH_ORDINARY_EXTEND; ALL; LH_ORDINARY_OK] THEN MESON_TAC[LH_PAGES_STATIC]);;

let LH_STATIC_FACTS = prove
 (`!k:num->A->bool e w out v.
    lh_prepared e /\ lh_indexed e /\ lh_prepared out /\ lh_same_keys e out /\
    lh_vocab e SUBSET lh_vocab out /\ lh_agrees (lh_vocab e) w v /\ lh_static e out /\
    lh_ctor_data k w e /\ lh_prior_uses k w e
    ==> lh_ctor_data k v out /\ lh_prior_uses k v out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_NO_NEW_BLOCKS THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`w:lh_symbol->A list->A`];
    MATCH_MP_TAC LH_PRIOR_EXTENSION THEN MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`]] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_STATIC]);;
