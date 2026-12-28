(* The paper's positive levels are SUC n in the handoff. Keep the shell
   occupied by each supported input, which OC_MODEL does not expose. *)

let LH_SIZES_ZERO = prove
 (`!k:num->A->bool. oc_sizes k ==> k 0 = {}`,
  SIMP_TAC[OC_SIZES]);;

let LH_SIZES_MONO = prove
 (`!k:num->A->bool. oc_sizes k ==> !i j. i <= j ==> k i SUBSET k j`,
  REWRITE_TAC[OC_SIZES] THEN MESON_TAC[]);;

let LH_SIZES_LT = prove
 (`!k:num->A->bool. oc_sizes k ==> !i. k i <_c k (SUC i)`,
  REWRITE_TAC[OC_SIZES] THEN MESON_TAC[]);;

let LH_SMALL = prove
 (`!d s:A->bool. s IN oc_small d <=> s SUBSET d /\ s <_c d`,
  REWRITE_TAC[OC_SMALL; IN_ELIM_THM]);;

let LH_SMALL_EMPTY = prove
 (`!s:A->bool. ~(s IN oc_small {})`,
  REWRITE_TAC[LH_SMALL; SUBSET_EMPTY] THEN MESON_TAC[CARD_LT_REFL]);;

let LH_SMALL_MONO = prove
 (`!d e:A->bool. d SUBSET e ==> oc_small d SUBSET oc_small e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET] THEN REWRITE_TAC[LH_SMALL] THEN
  X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS];
    MATCH_MP_TAC (ISPECL [`s:A->bool`; `d:A->bool`; `e:A->bool`] CARD_LTE_TRANS) THEN
    ASM_SIMP_TAC[CARD_LE_SUBSET]]);;

let LH_SUPPORT_MONO = prove
 (`!k:num->A->bool. oc_sizes k ==> !i j.
     i <= j ==> oc_small (k i) SUBSET oc_small (k j)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_SMALL_MONO THEN
  ASM_MESON_TAC[LH_SIZES_MONO]);;

(* Every element of shell m enters the increasing sequence exactly at m+1. *)
let LH_SHELL_LEVEL = prove
 (`!k:num->A->bool.
     (!i j. i <= j ==> k i SUBSET k j)
     ==> !m n x. x IN k (SUC m) DIFF k m
                 ==> (x IN k (SUC n) <=> m <= n)`,
  REWRITE_TAC[IN_DIFF; SUBSET] THEN
  MESON_TAC[LE_SUC; ARITH_RULE `m <= n \/ SUC n <= m`]);;

let LH_GLUE = prove
 (`!k:num->A->bool b:num->B->bool.
     (!i j. i <= j ==> k i SUBSET k j) /\
     (!i j. i <= j ==> b i SUBSET b j) /\
     (!n. b n <=_c (k (SUC n) DIFF k n))
     ==> ?c:B->A.
         (!m n s. s IN b m ==> (c s IN k (SUC n) <=> s IN b n)) /\
         (!m n s t. s IN b m /\ t IN b n /\ c s = c t ==> s = t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[le_c; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->B->A` ASSUME_TAC) THEN
  X_CHOOSE_THEN `r:B->num` ASSUME_TAC (ISPEC `b:num->B->bool` OC_FIRST) THEN
  SUBGOAL_THEN
   `!m s. s IN (b:num->B->bool) m
          ==> (f:num->B->A) (r s) s IN k (SUC (r s)) DIFF k (r s)`
   ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `\s:B. (f:num->B->A) (r s) s` THEN BETA_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:num->B->A) (r s) s IN k (SUC n) <=> (r:B->num) s <= n`
     SUBST1_TAC THENL
     [MATCH_MP_TAC (MATCH_MP LH_SHELL_LEVEL
        (ASSUME `!i j. i <= j ==> (k:num->A->bool) i SUBSET k j`)) THEN
      ASM_MESON_TAC[];
      UNDISCH_TAC `!i j. i <= j ==> (b:num->B->bool) i SUBSET b j` THEN
      REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(r:B->num) s = r t` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`(r:B->num) s`; `(r:B->num) t`;
                           `(f:num->B->A) (r s) s`]
        (MATCH_MP OC_DISJOINT
          (ASSUME `!i j. i <= j ==> (k:num->A->bool) i SUBSET k j`))) THEN
      ASM_MESON_TAC[];
      SUBGOAL_THEN
       `!n x y. x IN (b:num->B->bool) n /\ y IN b n /\
                (f:num->B->A) n x = f n y ==> x = y` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o SPECL [`(r:B->num) t`; `s:B`; `t:B`]) THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(f:num->B->A) (r s) s = f (r t) t` THEN ASM_REWRITE_TAC[]]]);;

(* Choose once for the entire development, independently of any ceiling. *)
let LH_CODING = new_definition
 `lh_coding (k:num->A->bool) (c:(A->bool)->A) <=>
    (!m n s. s IN oc_small (k (SUC m))
             ==> (c s IN k (SUC n) <=> s IN oc_small (k (SUC n)))) /\
    (!m n s t. s IN oc_small (k (SUC m)) /\ t IN oc_small (k (SUC n)) /\
               c s = c t ==> s = t)`;;

let LH_CODE = new_definition
 `lh_code (k:num->A->bool) = @c. lh_coding k c`;;

let LH_CODE_SPEC = prove
 (`!k:num->A->bool. oc_sizes k ==> lh_coding k (lh_code k)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_CODE] THEN
  CONV_TAC SELECT_CONV THEN REWRITE_TAC[LH_CODING] THEN
  MATCH_MP_TAC (ISPECL [`k:num->A->bool`;
    `\n. oc_small ((k:num->A->bool) (SUC n))`] LH_GLUE |> BETA_RULE) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_SIZES_MONO];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_SMALL_MONO THEN
    ASM_MESON_TAC[LH_SIZES_MONO; LE_SUC];
    ASM_MESON_TAC[OC_SHELL]]);;

let LH_SUPPORT_POS = prove
 (`!k:num->A->bool i s.
     oc_sizes k /\ s IN oc_small (k i) ==> ?n. i = SUC n`,
  REPEAT STRIP_TAC THEN MP_TAC (SPEC `i:num` num_CASES) THEN
  ASM_MESON_TAC[LH_SIZES_ZERO; LH_SMALL_EMPTY]);;

let LH_CODE_LEVEL = prove
 (`!k:num->A->bool i j s.
     oc_sizes k /\ s IN oc_small (k i)
     ==> (lh_code k s IN k j <=> s IN oc_small (k j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPEC `j:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `n:num` SUBST1_TAC)) THENL
   [ASM_SIMP_TAC[LH_SIZES_ZERO; NOT_IN_EMPTY; LH_SMALL_EMPTY];
    MP_TAC (REWRITE_RULE[LH_CODING]
      (MATCH_MP LH_CODE_SPEC (ASSUME `oc_sizes (k:num->A->bool)`))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_MESON_TAC[LH_SUPPORT_POS]]);;

let LH_CODE_BOUND = prove
 (`!k:num->A->bool i s.
     oc_sizes k /\ s IN oc_small (k i) ==> lh_code k s IN k i`,
  MESON_TAC[LH_CODE_LEVEL]);;

let LH_CODE_INJ = prove
 (`!k:num->A->bool i j s t.
     oc_sizes k /\ s IN oc_small (k i) /\ t IN oc_small (k j) /\
     lh_code k s = lh_code k t ==> s = t`,
  REPEAT STRIP_TAC THEN
  MP_TAC (REWRITE_RULE[LH_CODING]
    (MATCH_MP LH_CODE_SPEC (ASSUME `oc_sizes (k:num->A->bool)`))) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_MESON_TAC[LH_SUPPORT_POS]);;
