(* Exact support. Going under a binder contributes the newly bound
   variable at index 0. Its level support is empty. *)
let LH_LIFT_USES = prove
 (`!b s i. (?j. lh_uses j b /\ lh_uses (SUC i) (lh_lift s j)) <=>
            ?j. lh_uses (SUC j) b /\ lh_uses i (s j)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` MP_TAC) THEN
    MP_TAC(SPEC `j:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `n:num` SUBST1_TAC)) THEN
    REWRITE_TAC[LH_LIFT_CLAUSES; LH_USES; NOT_SUC; LH_RENAME_USES; SUC_INJ] THEN
    MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[LH_LIFT_CLAUSES; LH_RENAME_USES; SUC_INJ] THEN
    ASM_MESON_TAC[]]);;

let LH_SUB_USES = prove
 (`!t s i. lh_uses i (lh_sub s t) <=> ?j. lh_uses j t /\ lh_uses i (s j)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_SUB; LH_USES; LH_LIFT_USES] THEN
  MESON_TAC[]);;

let LH_LIFT_PARAMS = prove
 (`!b s i. (?j. lh_uses j b /\ i IN lh_params (lh_lift s j)) <=>
            ?j. lh_uses (SUC j) b /\ i IN lh_params (s j)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` MP_TAC) THEN
    MP_TAC(SPEC `j:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `n:num` SUBST1_TAC)) THEN
    REWRITE_TAC[LH_LIFT_CLAUSES; LH_PARAMS; NOT_IN_EMPTY; LH_RENAME_PARAMS] THEN
    MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[LH_LIFT_CLAUSES; LH_RENAME_PARAMS]]);;

let LH_SUB_PARAMS = prove
 (`!t s i. i IN lh_params (lh_sub s t) <=>
            i IN lh_params t \/ ?j. lh_uses j t /\ i IN lh_params (s j)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_SUB; LH_PARAMS; LH_USES; NOT_IN_EMPTY; LH_LIFT_PARAMS; IN_UNION] THEN
  MESON_TAC[]);;

let LH_LIFT_AGREE = prove
 (`!b s q. (!i. lh_uses (SUC i) b ==> s i = q i)
           ==> !j. lh_uses j b ==> lh_lift s j = lh_lift q j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[LH_LIFT_CLAUSES]);;

let LH_SUB_AGREE = prove
 (`!t s q. (!i. lh_uses i t ==> s i = q i) ==> lh_sub s t = lh_sub q t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_SUB; LH_USES; LH_TERM_INJ] THEN
  MESON_TAC[LH_LIFT_AGREE]);;

let LH_RENAME_AGREE = prove
 (`!t r q. (!i. lh_uses i t ==> r i = q i) ==> lh_rename r t = lh_rename q t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_RENAME_AS_SUB] THEN
  MATCH_MP_TAC LH_SUB_AGREE THEN ASM_SIMP_TAC[o_THM]);;

let LH_SUB_OK = new_definition
 `lh_sub_ok n m s <=> !i. i < n ==> lh_scope m (s i)`;;

let LH_LIFT_OK = prove
 (`!n m s. lh_sub_ok n m s ==> lh_sub_ok (SUC n) (SUC m) (lh_lift s)`,
  REWRITE_TAC[LH_SUB_OK] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[LH_LIFT_CLAUSES; LH_SCOPE; LT_0; LT_SUC] THEN
  DISCH_TAC THEN MATCH_MP_TAC LH_RENAME_SCOPE THEN EXISTS_TAC `m:num` THEN
  ASM_SIMP_TAC[LH_REN_OK; LT_SUC]);;

let LH_SUB_SCOPE = prove
 (`!t n m s. lh_scope n t /\ lh_sub_ok n m s ==> lh_scope m (lh_sub s t)`,
  REWRITE_TAC[LH_SUB_OK; LH_SCOPE_USES; LH_SUB_USES] THEN MESON_TAC[]);;

let LH_SUB_USCOPE = prove
 (`!t n s.
     lh_uscope n t /\ (!i. lh_uses i t ==> lh_uscope n (s i))
     ==> lh_uscope n (lh_sub s t)`,
  REWRITE_TAC[LH_USCOPE; LH_SUB_PARAMS] THEN MESON_TAC[]);;

let LH_SUB_OK_COMPOSE = prove
 (`!n m d s q. lh_sub_ok n m s /\ lh_sub_ok m d q ==> lh_sub_ok n d (lh_sub q o s)`,
  REWRITE_TAC[LH_SUB_OK; o_THM] THEN MESON_TAC[LH_SUB_SCOPE; LH_SUB_OK]);;

let LH_PLUG_OK = prove
 (`!n x. lh_scope n x ==> lh_sub_ok (SUC n) n (lh_push x lh_var)`,
  REWRITE_TAC[LH_SUB_OK] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH; LH_SCOPE; LT_SUC]);;

let LH_PLUG_SCOPE = prove
 (`!n b x. lh_scope (SUC n) b /\ lh_scope n x ==> lh_scope n (lh_plug x b)`,
  REWRITE_TAC[LH_PLUG] THEN MESON_TAC[LH_PLUG_OK; LH_SUB_SCOPE]);;

(* Skipping an unused field removes a binder without needing a term of
   the field's type. Legality of a projected field belongs to stage 5. *)
let LH_PLUG_UNUSED = prove
 (`!b x. ~lh_uses 0 b ==> lh_plug x b = lh_rename PRE b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_PLUG; LH_RENAME_AS_SUB] THEN
  MATCH_MP_TAC LH_SUB_AGREE THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH; o_THM; PRE]);;

let LH_SKIP_SCOPE = prove
 (`!n b. lh_scope (SUC n) b /\ ~lh_uses 0 b
         ==> lh_scope n (lh_rename PRE b) /\ lh_rename SUC (lh_rename PRE b) = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`n:num`; `b:lh_term`; `lh_numeral 0`] LH_PLUG_SCOPE) THEN
    ASM_SIMP_TAC[LH_SCOPE; LH_PLUG_UNUSED];
    REWRITE_TAC[LH_RENAME_COMPOSE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM LH_RENAME_ID] THEN
    MATCH_MP_TAC LH_RENAME_AGREE THEN INDUCT_TAC THEN ASM_REWRITE_TAC[o_THM; I_THM; PRE]]);;
