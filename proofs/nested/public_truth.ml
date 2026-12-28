(* One typed path from the bare symbol to the final proposition
   provides the descent witnesses at every cut of the prefix. *)
let LH_TO_PROP_TAIL = prove
 (`!xs k:num->A->bool z ys. lh_to_prop k z (APPEND xs ys)
    ==> lh_to_prop k (lh_run_args k z xs) ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; LH_TO_PROP; LH_RUN_ARGS] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let LH_TO_PROP_RESULT = prove
 (`!k:num->A->bool z xs. lh_to_prop k z xs ==> lh_run_args k z xs IN lh_class k 0`,
  MESON_TAC[LH_TO_PROP_TAIL; APPEND_NIL; LH_TO_PROP]);;

let LH_CATALOGUE_TYPED = prove
 (`!k:num->A->bool w r d c prefix D.
    (!a. c a ==> ?f us x xs.
       prefix a = lh_call f us (CONS x xs) /\
       !js. js IN D a ==>
         lh_to_prop k (lh_eval k w r d (lh_const_tm f us))
           (APPEND (MAP (lh_eval k w r d) (CONS x xs)) js))
    ==> lh_catalogue k (lh_eval k w r d) c prefix D`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_CATALOGUE] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?zs. t = lh_call f us zs /\ CONS x xs' = APPEND zs xs`
    STRIP_ASSUME_TAC THENL [MATCH_MP_TAC LH_SHORTER_CALL THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_CALL; LH_RUN_APPS] THEN MATCH_MP_TAC LH_TO_PROP_TAIL THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `js:A list`) THEN
  ASM_REWRITE_TAC[MAP_APPEND; APPEND_ASSOC]);;

let LH_PUBLIC_TRUTH = new_definition
 `lh_public_truth (k:num->A->bool) w r d (c:num->bool) prefix D =
    {q | c (FST q) /\ SND q IN D (FST q) /\
         lh_run_args k (lh_eval k w r d (prefix (FST q))) (SND q) = lh_top k}`;;

let LH_PUBLIC_TRUTH_CODE = prove
 (`!k:num->A->bool w r d c prefix D a js.
    lh_catalogue k (lh_eval k w r d) c prefix D /\ c a /\ js IN D a ==>
    lh_prp k ((a,js) IN lh_public_truth k w r d c prefix D) =
       lh_run_args k (lh_eval k w r d (prefix a)) js`,
  REWRITE_TAC[LH_CATALOGUE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`;`(prefix:num->lh_term) a`;
    `[]:lh_term list`;`js:A list`]) THEN
  ASM_REWRITE_TAC[LH_APPS; MAP; APPEND] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_TO_PROP_RESULT) THEN
  ASM_REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY;
    LH_PUBLIC_TRUTH; IN_ELIM_THM; FST; SND; LH_PRP] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let LH_PUBLIC_COPY_DATA = prove
 (`!k:num->A->bool w r d sys c X prefix D rank.
    lh_catalogue k (lh_eval k w r d) c prefix D /\
    lh_prior_blocks sys c D X (lh_public_truth k w r d c prefix D) prefix rank
    ==> lh_copy_data k sys c X (lh_public_truth k w r d c prefix D)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_COPY_DATA] THEN
  MAP_EVERY EXISTS_TAC [`D:num->A list->bool`;`lh_eval (k:num->A->bool) w r d`;
    `prefix:num->lh_term`;`rank:num->num`] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[LH_PUBLIC_TRUTH; IN_ELIM_THM]);;

(* At the chosen original solution, equality of truth coordinates
   gives literal equality of proposition codes at each legal index. *)
let LH_PUBLIC_PREDICATE_CODE = prove
 (`!k:num->A->bool v d cs rows owner result w r env c prefix D a js.
    lh_catalogue k (lh_eval k w r env) c prefix D /\
    lh_generated (lh_truth_rules k v d cs rows owner result) INTER lh_copy_mask c =
       lh_public_truth k w r env c prefix D /\
    c a /\ js IN D a
    ==> lh_pred_header k v d cs rows owner result (a,js) =
        lh_run_args k (lh_eval k w r env (prefix a)) js`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
     `env:num->A`;`c:num->bool`;`prefix:num->lh_term`;`D:num->A list->bool`;
     `a:num`;`js:A list`] LH_PUBLIC_TRUTH_CODE) THEN
  ASM_REWRITE_TAC[LH_PRED_HEADER; GSYM LH_TRUTH_GENERATED] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) then REWRITE_TAC[SYM th] else failwith "copies") THEN
  ASM_REWRITE_TAC[IN_INTER; LH_COPY_MASK; IN_ELIM_THM; FST]);;
