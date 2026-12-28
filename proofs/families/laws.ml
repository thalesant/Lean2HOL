(* A single constructor computes to a node, or to the proof point.
   Only in the unindexed case must the label be common to all subjects. *)
let LH_BUILDS = new_definition
 `lh_builds (k:num->A->bool) w e m r cap <=>
    !d f us a c ps xs out.
    lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_supplied_prefix k w e m r cap d (lh_cname c) us (APPEND ps xs) out
    ==> let ev = lh_eval k w r d in
        let u = ev (lh_call (lh_cname c) us (APPEND ps xs)) in
        let s = lh_el k (ev (lh_call f us ps)) in
        (u = lh_star k /\ (lh_indices a = [] ==> !z. z IN s ==> z = lh_star k)) \/
        (?l. lh_valid k l /\ ALL (lh_valid k) (MAP ev xs) /\ u = lh_node k l (MAP ev xs) /\
             (lh_indices a = [] ==> !z. z IN s ==>
                ?ys. ALL (lh_valid k) ys /\ LENGTH ys = LENGTH (lh_fields c) /\
                     z = lh_node k l ys))`;;

let LH_HAS_VALUE = prove
 (`!k:num->A->bool w r p q g d x t.
     lh_premises k w r q p /\ lh_has p g x t /\ lh_fits k w r g d
     ==> lh_eval k w r d x IN lh_el k (lh_eval k w r d t)`,
  MESON_TAC[LH_PREM_HAS; LH_AT_VALUE]);;

let LH_BUILT_SELECT = prove
 (`!k:num->A->bool w e m r cap d f us a c ps xs out i.
    oc_sizes k /\ lh_projection_table k w e m r cap /\ lh_builds k w e m r cap /\
    lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
    LENGTH xs = LENGTH (lh_fields c) /\
    lh_supplied_prefix k w e m r cap d (lh_cname c) us (APPEND ps xs) out /\ i < LENGTH xs
    ==> let z = lh_call (lh_cname c) us (APPEND ps xs) in
        lh_eval k w r d (lh_proj_tm f i z) = lh_eval k w r d (EL i xs) \/
        (lh_eval k w r d z = lh_star k /\ lh_eval k w r d (lh_proj_tm f i z) = lh_star k)`,
  REWRITE_TAC[LH_PROJECTION_TABLE; LH_BUILDS; LET_DEF; LET_END_DEF; LH_EVAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:num->A`;`f:num`;`us:lh_level list`;`a:lh_family`;
    `c:lh_ctor`;`ps:lh_term list`;`xs:lh_term list`;`out:lh_term`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_PROJECT_STAR]; DISJ1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:num`;`us:lh_level list`;`a:lh_family`;`c:lh_ctor`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[LH_PROJECT_NODE; EL_MAP]]);;

let LH_PUBLIC_BETA = prove
 (`!k:num->A->bool w e m r cap p g x y t.
    oc_sizes k /\ lh_projection_table k w e m r cap /\ lh_builds k w e m r cap /\
    lh_premises k w r (lh_residual k w r) p /\ lh_proj_beta e m r cap p g x y t
    ==> lh_holds k w r g x y t`,
  REWRITE_TAC[LH_PROJ_BETA; LH_HOLDS; LH_SAT] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[LH_HAS_VALUE]] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`d:num->A`;`f:num`;`us:lh_level list`;`a:lh_family`;
    `c:lh_ctor`;`ps:lh_term list`;`xs:lh_term list`;`out:lh_term`;`i:num`] LH_BUILT_SELECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PREFIX_VALUES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN DISJ_CASES_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d t IN lh_class k 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LEGAL_RESIDUAL]; ALL_TAC] THEN
  ASM_MESON_TAC[LH_PROOF_IS_STAR; LH_HAS_VALUE]);;

let LH_RECORD_READ = prove
 (`!k:num->A->bool w r d f x l ys.
    oc_sizes k /\ lh_valid k l /\ ALL (lh_valid k) ys /\
    lh_eval k w r d x = lh_node k l ys /\
    (!i z. w (lh_projection f i) [z] = lh_select_field k i z)
    ==> MAP (lh_eval k w r d) (list_of_seq (\i. lh_proj_tm f i x) (LENGTH ys)) = ys`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [LIST_EQ] THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ; LH_EVAL; LH_PROJECT_NODE]);;

let LH_REBUILD_VALUE = prove
 (`!k:num->A->bool w e m r cap d f us a c ps xs x.
    oc_sizes k /\ lh_projection_table k w e m r cap /\ lh_builds k w e m r cap /\
    lh_single e m r cap f us a c /\ lh_indices a = [] /\ LENGTH ps = LENGTH (lh_pars a) /\
    xs = list_of_seq (\i. lh_proj_tm f i x) (LENGTH (lh_fields c)) /\
    lh_supplied_prefix k w e m r cap d (lh_cname c) us (APPEND ps xs) (lh_call f us ps) /\
    lh_eval k w r d x IN lh_el k (lh_eval k w r d (lh_call f us ps))
    ==> lh_eval k w r d x = lh_eval k w r d (lh_call (lh_cname c) us (APPEND ps xs))`,
  REWRITE_TAC[LH_PROJECTION_TABLE; LH_BUILDS; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:num->A`;`f:num`;`us:lh_level list`;`a:lh_family`;
    `c:lh_ctor`;`ps:lh_term list`;`xs:lh_term list`;`lh_call f us ps`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LENGTH_LIST_OF_SEQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lh_eval (k:num->A->bool) w r d x`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `d:num->A`;`f:num`;`x:lh_term`;`l:A`;`ys:A list`] LH_RECORD_READ) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[]]);;

let LH_UNIQUE_SINGLE = new_definition
 `lh_unique_single e m r cap <=>
    !f us a b c d. lh_single e m r cap f us a c /\ lh_single e m r cap f us b d
                   ==> a = b /\ c = d`;;

let LH_PUBLIC_ETA = prove
 (`!k:num->A->bool w e m r cap p q g x y t.
    oc_sizes k /\ lh_projection_table k w e m r cap /\ lh_builds k w e m r cap /\
    lh_unique_single e m r cap /\ lh_premises k w r q p /\ lh_struct_eta e m r cap p g x y t
    ==> lh_holds k w r g x y t`,
  REWRITE_TAC[LH_STRUCT_ETA; LH_HOLDS; LH_SAT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_REBUILD]) THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[LH_HAS_VALUE]] THEN
  SUBGOAL_THEN `c:lh_ctor = c'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[LH_UNIQUE_SINGLE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`d:num->A`;`f:num`;`us:lh_level list`;`a':lh_family`;
    `c':lh_ctor`;`ps:lh_term list`;`xs:lh_term list`;`x:lh_term`] LH_REBUILD_VALUE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];
      ASM_MESON_TAC[LH_PREFIX_VALUES]; ASM_MESON_TAC[LH_HAS_VALUE]];
    ASM_REWRITE_TAC[]]);;
