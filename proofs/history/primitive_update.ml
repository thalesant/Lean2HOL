let LH_PRIMITIVE_UPDATE = new_definition
 `lh_primitive_update (k:num->A->bool) fallback e w t =
    if ?op c n a b. FST (t:lh_tx#lh_item list#(lh_item list)list) = lh_builtin op c n a b
    then @v. ?op c n a b. FST t = lh_builtin op c n a b /\
         v = (if MEM op lh_ops then lh_put w (lh_global c []) (lh_arithmetic_choice k w e op)
              else fallback e w t)
    else lh_role_update k e w t`;;

let LH_PRIMITIVE_AT = prove
 (`!k:num->A->bool fallback e w t op c n a b.
    FST t = lh_builtin op c n a b ==>
      lh_primitive_update k fallback e w t =
      if MEM op lh_ops then lh_put w (lh_global c []) (lh_arithmetic_choice k w e op)
      else fallback e w t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[LH_PRIMITIVE_UPDATE;injectivity "lh_tx"] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN MESON_TAC[]; ASM_MESON_TAC[]]);;

let LH_PRIMITIVE_BLOCK = prove
 (`!k:num->A->bool fallback e w t.
    lh_inductive_record t ==> lh_primitive_update k fallback e w t = w`,
  REWRITE_TAC[LH_INDUCTIVE_RECORD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_PRIMITIVE_UPDATE;LH_ROLE_UPDATE;distinctness "lh_tx"]);;

let LH_PRIMITIVE_ROLES = prove
 (`!k:num->A->bool fallback e w t ks cs.
    FST t = lh_designation ks cs ==> lh_primitive_update k fallback e w t = lh_role_update k e w t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[LH_PRIMITIVE_UPDATE;distinctness "lh_tx"]);;

let LH_ARITHMETIC_RECORD = new_definition
 `lh_arithmetic_record t <=>
    lh_before_builtins t \/ ?op c n a b. FST t = lh_builtin op c n a b /\ MEM op lh_ops`;;

let LH_ARITHMETIC_ADVANCE = prove
 (`!k:num->A->bool raw fallback limit l t.
    let handler = lh_block_handler k (lh_primitive_update k fallback) in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_arithmetic_prefix k raw handler limit l /\ lh_step_check lh_catalog limit e t /\
    lh_raw_test k w raw (lh_contribution t) (FST t) /\ lh_arithmetic_record t
    ==> lh_arithmetic_prefix k raw handler limit (APPEND l [t])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ARITHMETIC_RECORD; LH_BEFORE_BUILTINS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_UNCHANGED_STEP) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_UNCHANGED_STEP) THEN
    ASM_SIMP_TAC[LH_PRIMITIVE_BLOCK; LH_AGREES_REFL];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_DESIGNATED_STEP) THEN
    MAP_EVERY EXISTS_TAC [`ks:lh_role list`;`cs:num list`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LH_PRIMITIVE_ROLES];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_ARITHMETIC) THEN
    MAP_EVERY EXISTS_TAC [`op:lh_role`;`c:num`;`n:num`;`a:lh_term`;`b:lh_body`] THEN
    ASM_SIMP_TAC[LH_PRIMITIVE_BLOCK] THEN
    ASM_MESON_TAC[LH_PRIMITIVE_AT]]);;
