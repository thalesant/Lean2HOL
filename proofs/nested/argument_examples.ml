(* The live member has one legal empty tuple, the sibling has no
   legal tuple. Only the live member can justify a descent. *)
let LH_LIVE_VAC = prove
 (`!k:num->A->bool E c prefix D P L a b f xs.
    oc_sizes k /\ lh_catalogue k E c prefix D /\
    c a /\ c b /\ D a = {[]} /\ D b = {} /\ lh_apps f xs = prefix a
    ==> ALL (\u. TC (lh_mem k) (E u) (E f)) xs /\ lh_member_good D P L b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_COMPLETION_DROP THEN MAP_EVERY EXISTS_TAC
      [`c:num->bool`;`prefix:num->lh_term`;`D:num->A list->bool`;`a:num`] THEN
    ASM_REWRITE_TAC[NOT_INSERT_EMPTY]; ASM_SIMP_TAC[LH_MEMBER_EMPTY]]);;

let LH_NO_CAPTURE = prove
 (`!f us.
    let t = lh_apply (lh_const_tm f us) (lh_var 0) in
    lh_under 1 (lh_apply (lh_const_tm f us) (lh_var 1)) t /\
    ~lh_under 1 (lh_apply (lh_const_tm f us) (lh_var 0)) t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_UNDER; LH_WEAKEN_ONE; LH_RENAME;
    LH_TERM_INJ; distinctness "lh_term"; ONE; NOT_SUC]);;

(* The old field is f(p), where f and p are both supplied.
   The template alone has no global head to inspect. *)
let LH_WRAP_SUPPLIED = prove
 (`!names s a:num b:num. lh_from_args names s (lh_apply (s a) (s b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_FROM_ARGS] THEN
  MAP_EVERY EXISTS_TAC [`0`;`lh_apply (lh_var a) (lh_var b)`] THEN
  REWRITE_TAC[LH_ABSENT; ITER; LH_SUB; LH_UNDER_ROOT]);;

let LH_WRAP_PREMISE = prove
 (`!k:num->A->bool E c prefix D M g s:num->lh_term a b j.
    lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\
    (!i. c i /\ D i = {} ==> M i) /\ (!i. g (s i)) /\
    c j /\ prefix j = lh_apply (s a) (s b) ==> M j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:num->bool`;`prefix:num->lh_term`;`D:num->A list->bool`;
    `M:num->bool`;`g:lh_term->bool`;`0`;`(s:num->lh_term) a`;`(s:num->lh_term) b`]
    LH_TEST_APP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_GOOD_ARGS]; ALL_TAC] THEN
  REWRITE_TAC[LH_TEST_ARG] THEN DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[LH_UNDER_ROOT]);;

let LH_BOTH_POSITIONS = prove
 (`!c prefix s W L i js:A list a b.
    c a /\ c b /\ prefix a = lh_sub s (W i) /\ prefix b = lh_sub s (W i) /\
    lh_matches c prefix s W L (i,js)
    ==> (a,js) IN L /\ (b,js) IN L`,
  REWRITE_TAC[LH_MATCHES; FST; SND] THEN MESON_TAC[]);;
