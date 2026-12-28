(* Reduce the lookup to the public prefix. All arguments remain in
   the caller's table, including arguments that mention new names. *)
let LH_LISTED_CONSTRUCTOR = prove
 (`!e f j. lh_indexed e /\ lh_listed e f /\ j < LENGTH (lh_ctors f)
    ==> lh_named e (lh_cname (EL j (lh_ctors f)))`,
  REWRITE_TAC[LH_INDEXED; LH_LISTED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `fs:lh_family list`; `nr:num list`;
    `lh_cname (EL j (lh_ctors f))`]) THEN ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[LH_NAMES; MEM_APPEND; LH_MEM_FLAT; MEM_MAP] THEN DISJ2_TAC THEN
  EXISTS_TAC `f:lh_family` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `EL j (lh_ctors f)` THEN
  ASM_SIMP_TAC[MEM_EL]);;

let LH_PUBLIC_SUPPLIED = prove
 (`!k:num->A->bool w public e m r cap d c us args b.
    (lh_static public e \/ (lh_same_keys public e /\ ~MEM lh_templates e)) /\
    lh_named public c /\ lh_supplied_prefix k w e m r cap d c us args b
    ==> lh_supplied_prefix k w public m r cap d c us args b`,
  REWRITE_TAC[LH_SUPPLIED_PREFIX] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN DISJ_CASES_TAC THEN EXISTS_TAC `a:lh_term` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[LH_STATIC];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_SAME_KEYS; LH_DECL; LH_INSTANCE_OK]) THEN
    REWRITE_TAC[LH_DECL; LH_INSTANCE_OK] THEN ASM_MESON_TAC[]]);;

let LH_TRANSPORT_NODES = prove
 (`!k:num->A->bool w public e m r cap.
    lh_indexed public /\
    (lh_static public e \/ (lh_same_keys public e /\ ~MEM lh_templates e)) /\
    lh_installed_nodes k w public public m r cap
    ==> lh_installed_nodes k w public e m r cap`,
  REWRITE_TAC[LH_INSTALLED_NODES; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:lh_family`; `j:num`; `us:lh_level list`;
    `qs:lh_term list`; `xs:lh_term list`; `d:num->A`; `b:lh_term`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
  MATCH_MP_TAC LH_PUBLIC_SUPPLIED THEN EXISTS_TAC `e:lh_item list` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_LISTED_CONSTRUCTOR THEN ASM_REWRITE_TAC[]);;
