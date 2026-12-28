(* An auxiliary valuation can use other checked keys. At the actual
   valuation every dependency belongs to the predecessor or headers. *)
let LH_WR_KEYS = new_definition
 `lh_wr_keys xs = MAP (\z:num#num list. lh_checked (FST z) (SND z)) xs`;;

let LH_WR_STATUS = new_definition
 `lh_wr_status exp m r g a <=>
    !s. ?xs b. (s = r ==> ALL (\i. MEM i exp) (lh_wr_keys xs)) /\
       !n. b <= n ==> lh_has (lh_derives (APPEND (lh_wr_keys xs) exp) m s n)
                                g a (lh_sort_tm lh_zero)`;;

let LH_WR_ERASE = prove
 (`!exp xs. lh_wr_scope (APPEND (lh_wr_keys xs) exp) (CONS lh_templates exp) /\
    (ALL (\i. MEM i exp) (lh_wr_keys xs) ==> lh_wr_scope (APPEND (lh_wr_keys xs) exp) exp)`,
  REWRITE_TAC[LH_WR_SCOPE; LH_INSTANCE_OK; LH_WR_KEYS; MEM_APPEND; MEM_MAP;
    MEM; GSYM ALL_MEM; distinctness "lh_item"] THEN MESON_TAC[]);;

let LH_WR_STATUS_BOUND = prove
 (`!exp m r g a. lh_wr_status exp m r g a ==>
       ?b. !n. b <= n ==> lh_proof_field exp m r n g a`,
  REWRITE_TAC[LH_WR_STATUS; LH_PROOF_FIELD; LH_HAS] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:num->num`) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `b:num` THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`exp:lh_item list`; `xs:(num#num list)list`] LH_WR_ERASE) THEN
    ASM_MESON_TAC[LH_WR_DERIVATION; LE_REFL];
    FIRST_X_ASSUM(MP_TAC o SPEC `s:num->num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `ys:(num#num list)list`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `d:num` THEN MP_TAC(SPECL [`exp:lh_item list`; `ys:(num#num list)list`]
      LH_WR_ERASE) THEN ASM_MESON_TAC[LH_WR_DERIVATION; LE_REFL]]);;

let LH_WR_EVENT = new_definition
 `lh_wr_event p <=> ?b:num. !n. b <= n ==> p n`;;

let LH_WR_BOTH = prove
 (`!p q. lh_wr_event p /\ lh_wr_event q ==> lh_wr_event (\n. p n /\ q n)`,
  REWRITE_TAC[LH_WR_EVENT] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `MAX b b'` THEN ASM_MESON_TAC[ARITH_RULE
    `!i j n. MAX i j <= n ==> i <= n /\ j <= n`]);;

let LH_WR_COMBINE = prove
 (`!p q h. lh_wr_event p /\ lh_wr_event q /\
           (!n. p n /\ q n ==> h n) ==> lh_wr_event h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num->bool`; `q:num->bool`] LH_WR_BOTH) THEN
  ASM_REWRITE_TAC[LH_WR_EVENT] THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_WR_EVENT]) THEN
  ASM_MESON_TAC[]);;

let LH_WR_FINITE = prove
 (`!xs p:A->num->bool. ALL (\x. lh_wr_event (p x)) xs
    ==> lh_wr_event (\n. ALL (\x. p x n) xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THENL
   [REWRITE_TAC[LH_WR_EVENT]; GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC LH_WR_BOTH THEN ASM_SIMP_TAC[ETA_AX]]);;

let LH_WR_FIELDS = new_recursive_definition list_RECURSION
 `(!exp m r g js. lh_wr_fields exp m r g js [] <=> T) /\
  (!exp m r g js z zs. lh_wr_fields exp m r g js (CONS z zs) <=>
     ?a. z = lh_assume a /\
       (MEM (lh_var (LENGTH zs)) js \/ lh_wr_status exp m r g a) /\
       lh_wr_fields exp m r (lh_ext g a) js zs)`;;

let LH_WR_FIELD_BOUND = prove
 (`!zs exp m r g js. lh_wr_fields exp m r g js zs ==>
    lh_wr_event (\n. lh_singleton_fields exp m r n g js zs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WR_FIELDS; LH_SINGLETON_FIELDS] THENL
   [REWRITE_TAC[LH_WR_EVENT]; REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:lh_term` (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))] THEN
  MATCH_MP_TAC LH_WR_COMBINE THEN
  MAP_EVERY EXISTS_TAC
    [`\n. MEM (lh_var (LENGTH (t:lh_entry list))) js \/ lh_proof_field exp m r n g a`;
     `\n. lh_singleton_fields exp m r n (lh_ext g a) js t`] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[LH_WR_EVENT] THEN ASM_MESON_TAC[LH_WR_STATUS_BOUND]);;

let LH_WR_ELIM = new_definition
 `lh_wr_elim exp m r cap fs h v <=>
    lh_leval r v < cap /\
    (lh_lequiv v lh_zero \/ (!s. 0 < lh_leval s h) \/
     ?f. fs = [f] /\ (lh_ctors f = [] \/
      ?c. lh_ctors f = [c] /\
          lh_wr_fields exp m r (lh_pars f) (lh_results c) (lh_fields c)))`;;

let LH_SOURCE_SINGLETON = prove
 (`!exp m r cap fs h v. lh_wr_elim exp m r cap fs h v
    ==> lh_wr_event (\n. cap <= n /\ lh_elim exp m r n fs h v)`,
  REWRITE_TAC[LH_WR_ELIM; LH_WR_EVENT; LH_ELIM; LH_LARGE_ELIM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `cap:num`; EXISTS_TAC `cap:num`; EXISTS_TAC `cap:num`;
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_WR_FIELD_BOUND) THEN
    REWRITE_TAC[LH_WR_EVENT] THEN STRIP_TAC THEN EXISTS_TAC `MAX cap b`] THEN
  GEN_TAC THEN DISCH_TAC THEN
  (SUBGOAL_THEN `cap <= n /\ lh_leval r v < n` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]) THEN
  TRY(DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `f:lh_family` THEN
      ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `c:lh_ctor` THEN
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC));;
