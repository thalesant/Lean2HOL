let LH_WALK_FITS = prove
 (`!zs k:num->A->bool w r g d ys u. lh_fits k w r g d /\ lh_walk_fields k w r d zs ys u
   ==> lh_fits k w r (APPEND g zs) u`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WALK_FIELDS; APPEND_NIL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
     `lh_ext g a`;`lh_push (x:A) d`;`xs:A list`;`u:num->A`]) THEN
  ASM_REWRITE_TAC[LH_FITS_EXT] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND]);;

let LH_WALK_JOIN = prove
 (`!xs k:num->A->bool w r d ys u zs ts v.
   lh_walk_fields k w r d xs ys u /\ lh_walk_fields k w r u zs ts v ==>
   lh_walk_fields k w r d (APPEND xs zs) (APPEND ys ts) v`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WALK_FIELDS; APPEND] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[APPEND]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`;`x:A`;`APPEND (xs:A list) ts`] THEN
  ASM_REWRITE_TAC[APPEND] THEN ASM_MESON_TAC[]);;

let LH_ALIGN_WALK = prove
 (`!xs k:num->A->bool w e m r cap g ys d zs u.
   oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
   lh_align r cap (lh_derives e m r cap) g xs ys ==>
   (lh_walk_fields k w r d xs zs u <=> lh_walk_fields k w r d ys zs u)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ALIGN] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_WALK_FIELDS; LH_ENTRY_INJ] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d a = lh_eval k w r d b` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_TYPE_EQ; LH_RELATIVE; LH_AT_VALUE]; ALL_TAC] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`b:lh_term`;`x:A`;`xs:A list`];
    MAP_EVERY EXISTS_TAC [`a:lh_term`;`x:A`;`xs:A list`]] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`lh_ext g a`;`bs:lh_entry list`;
    `lh_push (x:A) d`;`xs:A list`;`u:num->A`]) THEN
  ASM_REWRITE_TAC[LH_FITS_EXT] THEN ASM_MESON_TAC[]);;

let LH_ALIGN_BINDERS = prove
 (`!xs r cap p g ys. lh_align r cap p g xs ys ==> lh_binders ys`,
  REWRITE_TAC[LH_BINDERS] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ALIGN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[]);;
