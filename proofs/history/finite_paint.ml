(* Trim one completed placement, before varying any semantic inputs.
   The site predicate may range over an unrestricted collection. *)
let LH_FINITE_USE = new_definition
 `lh_finite_use (P:A->bool) R <=>
    ?S. FINITE S /\ S SUBSET P /\ !Q. S SUBSET Q ==> R Q`;;

let LH_USE_NONE = prove
 (`!P:A->bool. lh_finite_use P (\Q. T)`,
  REWRITE_TAC[LH_FINITE_USE] THEN MESON_TAC[FINITE_EMPTY; EMPTY_SUBSET]);;

let LH_USE_ONE = prove
 (`!P:A->bool x. P x ==> lh_finite_use P (\Q. Q x)`,
  REWRITE_TAC[LH_FINITE_USE] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `{x:A}` THEN ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN]);;

let LH_USE_BOTH = prove
 (`!P:A->bool R S T'. lh_finite_use P R /\ lh_finite_use P S /\
    (!Q. R Q /\ S Q ==> T' Q) ==> lh_finite_use P T'`,
  REWRITE_TAC[LH_FINITE_USE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `U:A->bool` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `V:A->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC `U UNION V:A->bool` THEN ASM_SIMP_TAC[FINITE_UNION; UNION_SUBSET]);;

let LH_USE_WEAKEN = prove
 (`!P:A->bool R S. lh_finite_use P R /\ (!Q. R Q ==> S Q) ==> lh_finite_use P S`,
  REWRITE_TAC[LH_FINITE_USE] THEN MESON_TAC[]);;

let LH_USE_AND = prove
 (`!P:A->bool R S. lh_finite_use P R /\ lh_finite_use P S
    ==> lh_finite_use P (\Q. R Q /\ S Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_USE_BOTH THEN
  MAP_EVERY EXISTS_TAC [`R:(A->bool)->bool`;`S:(A->bool)->bool`] THEN ASM_REWRITE_TAC[]);;

let LH_PAINT_USES = prove
 (`!t P g n u. lh_painted P g n t u ==> lh_finite_use P (\Q. lh_painted Q g n t u)`,
  let use r = MATCH_MP_TAC LH_USE_WEAKEN THEN EXISTS_TAC r THEN
    BETA_TAC THEN CONJ_TAC THENL
     [REPEAT (MATCH_MP_TAC LH_USE_AND THEN CONJ_TAC) THEN ASM_SIMP_TAC[LH_USE_ONE];
      MESON_TAC[]] in
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_PAINTED] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_USE_NONE] THENL
   [use `\Q:lh_term->bool. Q p`;
    use `\Q. lh_painted Q g n a0 a /\ lh_painted Q g n a1 b`;
    use `\Q. lh_painted Q g n a0 x /\ lh_painted Q g (SUC n) a1 y`;
    use `\Q. lh_painted Q g n a0 x /\ lh_painted Q g (SUC n) a1 y`;
    use `\Q. lh_painted Q g n a0 x /\ lh_painted Q g n a1 z /\ lh_painted Q g (SUC n) a2 y`;
    use `\Q. lh_painted Q g n a2 x`]);;

let LH_PAINT_FINITE = prove
 (`!t P g n u. lh_painted P g n t u ==>
    ?S. FINITE S /\ S SUBSET P /\ lh_painted S g n t u /\
        !Q. S SUBSET Q ==> lh_painted Q g n t u`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_PAINT_USES) THEN
  REWRITE_TAC[LH_FINITE_USE] THEN MESON_TAC[SUBSET_REFL]);;
