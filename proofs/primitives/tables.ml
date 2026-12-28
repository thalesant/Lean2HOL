(* Previous answers are nested pairs with an unused unit tail. The
   flattened stack projects its first field by HD, at any answer type. *)
let LH_BELOW = new_recursive_definition num_RECURSION
 `(!step:num->A list->A. lh_brec_stack step 0 = []) /\
  (!step n. lh_brec_stack step (SUC n) =
     CONS (step n (lh_brec_stack step n)) (lh_brec_stack step n))`;;

let LH_BREC = new_definition
 `lh_brec_on step n = HD (lh_brec_stack (step:num->A list->A) (SUC n))`;;

let LH_PREVIOUS = prove
 (`!step:num->A list->A n.
    lh_brec_on step n = step n (lh_brec_stack step n) /\
    HD (lh_brec_stack step (SUC n)) = lh_brec_on step n`,
  REWRITE_TAC[LH_BREC; LH_BELOW; HD]);;

let LH_LOOP = new_definition
 `lh_iteration (z:A) step =
    lh_brec_on (\n prev. if n = 0 then z else step (PRE n) (HD prev))`;;

let LH_LOOP_CLAUSES = prove
 (`(!z:A step. lh_iteration z step 0 = z) /\
   (!z:A step n. lh_iteration z step (SUC n) = step n (lh_iteration z step n))`,
  REWRITE_TAC[LH_LOOP; LH_BREC; LH_BELOW; HD; NOT_SUC; PRE]);;

let LH_ARROW_MAP = new_definition
 `lh_arrow_map (k:num->A->bool) a (en:num->A) (rep:B->A) (f:num->B) =
    lh_lam k a (\x. rep (f (lh_decode_num en x)))`;;

let LH_ARROW_MAP_LAWS = prove
 (`!k:num->A->bool a b en:num->A rep:B->A. oc_sizes k /\ a IN lh_class k 1 /\
    b IN lh_class k 1 /\ lh_coords (lh_el k a) (en:num->A) /\ lh_coords (lh_el k b) rep
    ==> (!f. lh_arrow_map k a en rep f IN lh_el k (lh_arrow k a b)) /\
        (!f n. lh_app k (lh_arrow_map k a en rep f) (en n) = rep (f n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_COORDS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!f:num->B. lh_arrow_map k a en rep f IN lh_el (k:num->A->bool) (lh_arrow k a b) /\
    (!n. lh_app k (lh_arrow_map k a en rep f) (en n) = rep (f n))`
    (fun th -> MESON_TAC[th]) THEN
  GEN_TAC THEN MP_TAC(ISPECL [`k:num->A->bool`;`1`;`1`;`a:A`;`\x:A. b:A`;
     `\x:A. (rep:B->A) (f (lh_decode_num (en:num->A) x))`] LH_FUNCTION_VALUE) THEN
  ASM_SIMP_TAC[LH_ARROW; LH_ARROW_MAP] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let LH_ARROW_COORDS = prove
 (`!k:num->A->bool a b en:num->A rep:B->A.
    oc_sizes k /\ a IN lh_class k 1 /\ b IN lh_class k 1 /\
    lh_coords (lh_el k a) en /\ lh_coords (lh_el k b) rep
    ==> lh_coords (lh_el k (lh_arrow k a b)) (lh_arrow_map k a en rep)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
   STRIP_ASSUME_TAC(MATCH_MP LH_ARROW_MAP_LAWS th) THEN STRIP_ASSUME_TAC th) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_COORDS]) THEN
  REWRITE_TAC[LH_COORDS_BIJ; BIJ; SURJ; INJ; IN_UNIV] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    POP_ASSUM(MP_TAC o AP_TERM `\v:A. lh_decode_num (rep:B->A)
       (lh_app (k:num->A->bool) v ((en:num->A) x'))`) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    EXISTS_TAC `\n:num. lh_decode_num (rep:B->A) (lh_app (k:num->A->bool) v ((en:num->A) n))` THEN
    REWRITE_TAC[LH_ARROW_MAP] THEN
    TRANS_TAC EQ_TRANS `lh_lam (k:num->A->bool) a (lh_app k v)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LH_LAM_CONG THEN ASM_SIMP_TAC[] THEN GEN_TAC THEN
      DISCH_TAC THEN ASM_SIMP_TAC[] THEN FIRST_ASSUM (MATCH_MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC LH_ARROW_OUT THEN MAP_EVERY EXISTS_TAC [`1`;`1`;`a:A`] THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:num->A->bool`;`1`;`1`;`a:A`;`\x:A. b:A`;`v:A`] LH_ETA) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LH_ARROW]) THEN ASM_SIMP_TAC[LH_TYPED]]]);;
