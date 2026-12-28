(* A registered expression is written in the common parameter
   context. Count the binders crossed on the way to its occurrence. *)
let LH_UNDER = new_recursive_definition LH_TERM_RECURSION
 `(!n i z. lh_under n (lh_var i) z <=> lh_var i = lh_weaken n z) /\
  (!n l z. lh_under n (lh_sort_tm l) z <=> lh_sort_tm l = lh_weaken n z) /\
  (!n f us z. lh_under n (lh_const_tm f us) z <=> lh_const_tm f us = lh_weaken n z) /\
  (!n f x z. lh_under n (lh_apply f x) z <=>
     lh_apply f x = lh_weaken n z \/ lh_under n f z \/ lh_under n x z) /\
  (!n a b z. lh_under n (lh_lam_tm a b) z <=>
     lh_lam_tm a b = lh_weaken n z \/ lh_under n a z \/ lh_under (SUC n) b z) /\
  (!n a b z. lh_under n (lh_pi_tm a b) z <=>
     lh_pi_tm a b = lh_weaken n z \/ lh_under n a z \/ lh_under (SUC n) b z) /\
  (!n a v b z. lh_under n (lh_let a v b) z <=>
     lh_let a v b = lh_weaken n z \/ lh_under n a z \/ lh_under n v z \/
     lh_under (SUC n) b z) /\
  (!n f i x z. lh_under n (lh_proj_tm f i x) z <=>
     lh_proj_tm f i x = lh_weaken n z \/ lh_under n x z) /\
  (!n j z. lh_under n (lh_numeral j) z <=> lh_numeral j = lh_weaken n z) /\
  (!n bs z. lh_under n (lh_string bs) z <=> lh_string bs = lh_weaken n z)`;;

let LH_SKIP = new_definition
 `lh_skip n r <=> (?q. q o r = I) /\ (!i. r (n+i) = SUC (n+i))`;;

let LH_SKIP_BIND = prove
 (`!n r. lh_skip n r ==> lh_skip (SUC n) (lh_rup r)`,
  REWRITE_TAC[LH_SKIP; ADD; LH_RUP] THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `lh_rup q` THEN ASM_REWRITE_TAC[GSYM LH_RUP_COMPOSE; LH_RUP_ID];
    ASM_REWRITE_TAC[]]);;

let LH_SKIP_EQ = prove
 (`!n r t z. lh_skip n r ==>
    (lh_rename r t = lh_weaken (SUC n) z <=> t = lh_weaken n z)`,
  REWRITE_TAC[LH_SKIP] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lh_weaken (SUC n) z = lh_rename r (lh_weaken n z)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[LH_WEAKEN; LH_RENAME_COMPOSE; o_DEF; ADD]; ALL_TAC] THEN
  EQ_TAC THENL [DISCH_THEN(MP_TAC o AP_TERM `lh_rename q`) THEN
    ASM_REWRITE_TAC[LH_RENAME_COMPOSE; LH_RENAME_ID]; SIMP_TAC[]]);;

let LH_UNDER_SKIP = prove
 (`!t n r z. lh_skip n r ==>
    (lh_under (SUC n) (lh_rename r t) z <=> lh_under n t z)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REPEAT STRIP_TAC THEN
  W(fun (_,w) ->
    let args = snd(strip_comb(rhs w)) in
    let r = rand(rator(rand(rator(lhs w)))) in
    let eq = SPECL [hd args;r;el 1 args;el 2 args] LH_SKIP_EQ in
    ASM_SIMP_TAC[LH_RENAME; LH_UNDER; LH_SKIP_BIND; REWRITE_RULE[LH_RENAME] eq]));;

let LH_SKIP_ZERO = prove
 (`lh_skip 0 SUC`,
  REWRITE_TAC[LH_SKIP] THEN EXISTS_TAC `PRE` THEN REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM; PRE]);;

let LH_WEAKEN_STEP = prove
 (`!n t. lh_weaken (SUC n) t = lh_rename SUC (lh_weaken n t)`,
  REWRITE_TAC[LH_WEAKEN; LH_RENAME_COMPOSE; ADD; o_DEF]);;

let LH_UNDER_WEAKEN = prove
 (`!n t z. lh_under n (lh_weaken n t) z <=> lh_under 0 t z`,
  INDUCT_TAC THEN REWRITE_TAC[LH_WEAKEN_ZERO; LH_WEAKEN_STEP] THEN
  ASM_SIMP_TAC[LH_UNDER_SKIP; REWRITE_RULE[LH_SKIP] LH_SKIP_ZERO;
    MESON[LH_SKIP; LH_SKIP_ZERO] `!n. lh_skip n SUC`]);;

let LH_WEAKEN_EQ = prove
 (`!n t z. lh_weaken n t = lh_weaken n z <=> t = z`,
  INDUCT_TAC THEN REWRITE_TAC[LH_WEAKEN_ZERO] THEN
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [LH_WEAKEN_STEP] THEN
  ASM_SIMP_TAC[LH_SKIP_EQ; MESON[LH_SKIP; LH_SKIP_ZERO] `!n. lh_skip n SUC`]);;

let LH_WEAKEN_APPLICATION = prove
 (`!t n f x. lh_apply f x = lh_weaken n t <=>
     ?a b. t = lh_apply a b /\ f = lh_weaken n a /\ x = lh_weaken n b`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WEAKEN; LH_RENAME; LH_TERM_INJ; distinctness "lh_term"] THEN MESON_TAC[]);;

let LH_WEAKEN_CONST = prove
 (`!t n f us. lh_const_tm f us = lh_weaken n t <=> t = lh_const_tm f us`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WEAKEN; LH_RENAME; LH_TERM_INJ; distinctness "lh_term"] THEN MESON_TAC[]);;
