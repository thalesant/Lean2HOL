(* Decorate every successful route by its earlier catalogue entry and
   premise. A pure leaf and an empty domain need no decoration. *)
let LH_EXPOSURE_PAST = prove
 (`!n k:num->A->bool w r N J G d h t R C P.
    lh_exposure k w r N J G d h t R n /\
    (!xs cs b js. R xs cs b js ==> ?i. C i b /\ P i xs cs js)
    ==> lh_past k w r N J G d h t C P n`,
  INDUCT_TAC THEN ONCE_REWRITE_TAC[LH_EXPOSURE; LH_PAST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
     [`[]:A list`;`[]:A list`;`i:num`;`MAP (lh_eval (k:num->A->bool) w r d) args`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`j:num`;`i:num`;`f:lh_term`;`args:lh_term list`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`;`u:lh_term`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `(B:A->A list->A list->num->A list->bool) x` THEN ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`xs:A list`;`cs:A list`;`b:num`;`js:A list`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (x:A) xs`;`CONS (lh_eval (k:num->A->bool) w r d a) cs`;
    `b:num`;`js:A list`]) THEN
  ASM_REWRITE_TAC[CONS_11] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]);;
