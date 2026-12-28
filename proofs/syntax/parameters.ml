(* All free universe parameters of a list of objects, in any order. *)
let LH_COLLECT = new_definition
 `lh_collect (f:A->num->bool) xs = UNIONS (IMAGE f (set_of_list xs))`;;

let LH_IN_COLLECT = prove
 (`!f:A->num->bool xs i.
     i IN lh_collect f xs <=> ?x. MEM x xs /\ i IN f x`,
  REWRITE_TAC[LH_COLLECT; UNIONS_IMAGE; IN_ELIM_THM; IN_SET_OF_LIST]);;

let LH_COLLECT_FINITE = prove
 (`!f:A->num->bool xs. (!x. FINITE (f x)) ==> FINITE (lh_collect f xs)`,
  SIMP_TAC[LH_COLLECT; FINITE_UNIONS; FINITE_IMAGE; FINITE_SET_OF_LIST;
           FORALL_IN_IMAGE]);;

let LH_COLLECT_CLAUSES = prove
 (`(!f:A->num->bool. lh_collect f [] = {}) /\
   (!f:A->num->bool x xs. lh_collect f (CONS x xs) = f x UNION lh_collect f xs)`,
  REWRITE_TAC[EXTENSION; LH_IN_COLLECT; IN_UNION; NOT_IN_EMPTY; MEM] THEN MESON_TAC[]);;

let LH_LSCOPE = new_definition
 `lh_lscope n u <=> !i. i IN lh_lvars u ==> i < n`;;

let LH_LSCOPE_SUB = prove
 (`!n m u s.
     lh_lscope n u /\ (!i. i < n ==> lh_lscope m (s i))
     ==> lh_lscope m (lh_lsub s u)`,
  REWRITE_TAC[LH_LSCOPE; LH_LVARS_SUB] THEN MESON_TAC[]);;

(* Formal universe parameter 0 selects the first written argument.
   The default is unreachable for a well-scoped declaration. *)
let LH_ACTUALS = new_definition
 `lh_actuals us i = if i < LENGTH us then EL i us else lh_zero`;;

let LH_ARGUMENTS = new_definition
 `lh_arguments n m r cap us <=>
    LENGTH us = n /\ ALL (lh_lscope m) us /\ ALL (\u. lh_leval r u <= cap) us`;;

let LH_ARGUMENT_AT = prove
 (`!n m r cap us i.
     lh_arguments n m r cap us /\ i < n
     ==> lh_actuals us i = EL i us /\ lh_lscope m (lh_actuals us i) /\
         lh_leval r (lh_actuals us i) = EL i (MAP (lh_leval r) us) /\
         lh_leval r (lh_actuals us i) <= cap`,
  REWRITE_TAC[LH_ARGUMENTS; GSYM ALL_EL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (us:lh_level list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[LH_ACTUALS; EL_MAP]]);;

let LH_LEVEL_INSTANCE = prove
 (`!n m r cap us u.
     lh_arguments n m r cap us /\ lh_lscope n u
     ==> lh_lscope m (lh_lsub (lh_actuals us) u) /\
         lh_leval r (lh_lsub (lh_actuals us) u) =
         lh_leval (\i. EL i (MAP (lh_leval r) us)) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_LEVAL_SUB] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_LSCOPE_SUB THEN EXISTS_TAC `n:num` THEN ASM_MESON_TAC[LH_ARGUMENT_AT];
    MATCH_MP_TAC LH_LEVAL_AGREE THEN REWRITE_TAC[o_THM] THEN
    ASM_MESON_TAC[LH_ARGUMENT_AT; LH_LSCOPE]]);;

let LH_LEVELS_AGREE = prove
 (`!us r q. (!i. i IN lh_collect lh_lvars us ==> r i = q i)
            ==> MAP (lh_leval r) us = MAP (lh_leval q) us`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[LH_LEVAL_AGREE; LH_IN_COLLECT]);;

let LH_LEVELS_EQ = prove
 (`!us vs. ALL2 lh_lequiv us vs <=>
           !r. MAP (lh_leval r) us = MAP (lh_leval r) vs`,
  LIST_INDUCT_TAC THEN X_GEN_TAC `vs:lh_level list` THEN
  MP_TAC(ISPEC `vs:lh_level list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `v:lh_level` (X_CHOOSE_THEN `vs':lh_level list` SUBST1_TAC))) THEN
  ASM_REWRITE_TAC[ALL2; MAP; CONS_11; NOT_CONS_NIL; LH_LEQUIV] THEN
  MESON_TAC[NOT_CONS_NIL]);;

let LH_LEVELS_SUB = prove
 (`!r s us. MAP (lh_leval r) (MAP (lh_lsub s) us) =
            MAP (lh_leval (lh_leval r o s)) us`,
  REWRITE_TAC[GSYM MAP_o; o_DEF; LH_LEVAL_SUB; ETA_AX]);;

(* Source occurrences use a position in a written tree. A ground
   constant key uses a resolved declaration number and numerical levels. *)
let LH_KEY = new_definition
 `lh_key r (c:num) us = (c,MAP (lh_leval r) us)`;;

let LH_OCCURRENCE = new_definition
 `lh_occurrence r (path:num list) c us = ((path,c,us),lh_key r c us)`;;

let LH_KEY_EQ = prove
 (`!c d us vs. (!r. lh_key r c us = lh_key r d vs) <=>
              c = d /\ ALL2 lh_lequiv us vs`,
  REWRITE_TAC[LH_KEY; PAIR_EQ; LH_LEVELS_EQ] THEN MESON_TAC[]);;

let LH_KEY_SUB = prove
 (`!r c us s. lh_key r c (MAP (lh_lsub s) us) = lh_key (lh_leval r o s) c us`,
  REWRITE_TAC[LH_KEY; LH_LEVELS_SUB]);;

(* An arbitrary finite dependency set admits a zero-tail assignment.
   The eventual bound stays inside the assignment quantifier. *)
let LH_FS = new_definition
 `lh_fs (r:num->num) <=> ?m. !i. m <= i ==> r i = 0`;;

let LH_FINITE_AGREEMENT = prove
 (`!s:num->bool r:num->num. FINITE s ==> ?q. lh_fs q /\ !i. i IN s ==> q i = r i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_SUBSET_NUMSEG; SUBSET; IN_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  EXISTS_TAC `\i:num. if i IN s then (r:num->num) i else 0` THEN
  REWRITE_TAC[LH_FS] THEN CONJ_TAC THENL
   [EXISTS_TAC `SUC m` THEN X_GEN_TAC `i:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    SIMP_TAC[]]);;

let LH_FINITE_CLAIM = prove
 (`!s:num->bool j:(num->num)->num->bool.
     FINITE s /\ (!r q. (!i. i IN s ==> q i = r i) ==> j q = j r)
     ==> ((!r. lh_fs r ==> ?b. !n. b <= n ==> j r n) <=>
          (!r. ?b. !n. b <= n ==> j r n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `r:num->num` THEN
    MP_TAC(SPECL [`s:num->bool`; `r:num->num`] LH_FINITE_AGREEMENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `q:num->num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(j:(num->num)->num->bool) r = j q` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
    MESON_TAC[]]);;
