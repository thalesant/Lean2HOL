(* A piece is a written subexpression at its own binder depth. Lift
   the supplied substitution once per intervening binder. *)
let LH_PIECE = new_recursive_definition LH_TERM_RECURSION
 `(!z i. lh_piece z (lh_var i) <=> z = lh_var i) /\
  (!z l. lh_piece z (lh_sort_tm l) <=> z = lh_sort_tm l) /\
  (!z f us. lh_piece z (lh_const_tm f us) <=> z = lh_const_tm f us) /\
  (!z f x. lh_piece z (lh_apply f x) <=>
     z = lh_apply f x \/ lh_piece z f \/ lh_piece z x) /\
  (!z a b. lh_piece z (lh_lam_tm a b) <=>
     z = lh_lam_tm a b \/ lh_piece z a \/ lh_piece z b) /\
  (!z a b. lh_piece z (lh_pi_tm a b) <=>
     z = lh_pi_tm a b \/ lh_piece z a \/ lh_piece z b) /\
  (!z a v b. lh_piece z (lh_let a v b) <=>
     z = lh_let a v b \/ lh_piece z a \/ lh_piece z v \/ lh_piece z b) /\
  (!z f i x. lh_piece z (lh_proj_tm f i x) <=>
     z = lh_proj_tm f i x \/ lh_piece z x) /\
  (!z n. lh_piece z (lh_numeral n) <=> z = lh_numeral n) /\
  (!z bs. lh_piece z (lh_string bs) <=> z = lh_string bs)`;;

let LH_PIECE_REFL = prove
 (`!t. lh_piece t t`, MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_PIECE]);;

let LH_PIECE_SOURCE = prove
 (`!t z s n. lh_piece z (lh_sub (ITER n lh_lift s) t) ==>
     (?m i. lh_piece z (ITER m lh_lift s i)) \/
     (?m u. lh_piece u t /\ lh_sub (ITER m lh_lift s) u = z)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_SUB; LH_PIECE; GSYM(CONJUNCT2 ITER)] THEN
  REPEAT STRIP_TAC THEN
  TRY (DISJ2_TAC THEN EXISTS_TAC `n:num` THEN
       REWRITE_TAC[RIGHT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2; LH_SUB;
                   GSYM(CONJUNCT2 ITER)] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ASM_MESON_TAC[]);;

let LH_EXTERNAL = new_definition
 `lh_external names s z <=>
    ?n t. lh_absent names t /\ lh_piece z (lh_sub (ITER n lh_lift s) t)`;;

let LH_INHERITED = new_definition
 `lh_inherited names s t f us xs <=>
    ?n u. lh_piece u t /\ ~lh_absent names u /\
      ((?ys. u = lh_call f us ys /\ xs = MAP (lh_sub (ITER n lh_lift s)) ys) \/
       (?i ys zs. u = lh_apps (lh_var i) ys /\ ~(ys = []) /\
          ITER n lh_lift s i = lh_call f us zs /\
          xs = APPEND zs (MAP (lh_sub (ITER n lh_lift s)) ys)))`;;

let LH_CLASSIFY_PIECE = prove
 (`!names s t f us xs. lh_piece (lh_call f us xs) (lh_sub s t)
    ==> lh_external names s (lh_call f us xs) \/ lh_inherited names s t f us xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC(ISPECL [`t:lh_term`;`lh_call f us xs`;
    `s:num->lh_term`;`0`] LH_PIECE_SOURCE) THEN
  ASM_REWRITE_TAC[ITER; LH_EXTERNAL; LH_INHERITED] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`m:num`;`lh_var i`] THEN
    ASM_REWRITE_TAC[LH_SUB; LH_ABSENT];
    ASM_CASES_TAC `lh_absent names u` THENL
     [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`m:num`;`u:lh_term`] THEN
      ASM_REWRITE_TAC[LH_PIECE_REFL]; ALL_TAC] THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`m:num`;`u:lh_term`] THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_FORMAL_HEAD) THEN
    STRIP_TAC THENL
     [DISJ1_TAC THEN EXISTS_TAC `ys:lh_term list` THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`;`ys:lh_term list`;`zs:lh_term list`] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN UNDISCH_TAC `~lh_absent names u` THEN
      ASM_REWRITE_TAC[LH_APPS; LH_ABSENT]]]);;
