(* One carrier. Load after Library/card.ml in standard HOL Light.
   The size condition stays a hypothesis. No extra axiom is installed. *)

let OC_SIZES = new_definition
 `oc_sizes (k:num->A->bool) <=>
   k 0 = {} /\
   (!i j. i <= j ==> k i SUBSET k j) /\
   (!n. (:num) <_c k (SUC n) /\ k n <_c k (SUC n) /\
        (!s:A->bool. s SUBSET k (SUC n) /\ s <_c k (SUC n)
                 ==> {t | t SUBSET s} <_c k (SUC n)) /\
        (!j:A->bool f:A->A->bool.
           j SUBSET k (SUC n) /\ j <_c k (SUC n) /\
           (!x. x IN j ==> f x SUBSET k (SUC n) /\ f x <_c k (SUC n))
           ==> UNIONS (IMAGE f j) <_c k (SUC n)))`;;

let OC_SMALL = new_definition
 `oc_small (k:A->bool) = {s | s SUBSET k /\ s <_c k}`;;

let OC_INSERT = prove
 (`!k:A->bool a:A s. INFINITE k /\ s <_c k ==> a INSERT s <_c (k:A->bool)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[SET_RULE `a INSERT s = {a} UNION s`] THEN
  TRANS_TAC CARD_LET_TRANS `{a:A} +_c (s:A->bool)` THEN
  ASM_SIMP_TAC[UNION_LE_ADD_C; CARD_ADD2_ABSORB_LT;
               CARD_LT_FINITE_INFINITE; FINITE_SING]);;

(* Enough small closed initial segments of a well-order on a predicate k. *)
let OC_SEGMENTS = prove
 (`!k:A->bool l b.
    INFINITE k /\ woset l /\ fld l = k /\
    (!i. i IN b <=> i IN k /\ {x | l x i} <_c k)
    ==> k <=_c b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM CARD_NOT_LT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?x:A. x IN k /\ ~(x IN b)` ASSUME_TAC THENL
   [REWRITE_TAC[TAUT `(p /\ ~q) <=> ~(p ==> q)`; GSYM NOT_FORALL_THM; GSYM SUBSET] THEN DISCH_THEN(MP_TAC o MATCH_MP CARD_LE_SUBSET) THEN ASM_REWRITE_TAC[GSYM CARD_NOT_LT]; ALL_TAC] THEN
  MP_TAC(SPEC `\i:A. i IN k /\ ~(i IN b)`
    (MATCH_MP WOSET_WELL_CONTRAPOS (ASSUME `woset(l:A->A->bool)`))) THEN
  BETA_TAC THEN ANTS_TAC THENL [REWRITE_TAC[ASSUME `fld(l:A->A->bool) = k`; ASSUME `?x:A. x IN k /\ ~(x IN b)`] THEN REWRITE_TAC[IN] THEN MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x:A. (l:A->A->bool) x m ==> x IN k` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM (ASSUME `fld(l:A->A->bool) = k`)] THEN REWRITE_TAC[IN_FLD] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{x:A | (l:A->A->bool) x m} <_c (k:A->bool)` MP_TAC THENL
   [TRANS_TAC CARD_LET_TRANS `(m:A) INSERT b` THEN ASM_SIMP_TAC[OC_INSERT] THEN
    MATCH_MP_TAC CARD_LE_SUBSET THEN REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[properly]) THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let OC_COFINAL = prove
 (`!k:A->bool. INFINITE k /\
   (!j:A->bool f:A->A->bool.
     j SUBSET k /\ j <_c k /\ (!i. i IN j ==> f i SUBSET k /\ f i <_c k)
     ==> UNIONS (IMAGE f j) <_c k)
   ==> ?b:A->bool e:A->A->bool. b SUBSET k /\
       (!i. i IN b ==> e i SUBSET k /\ e i <_c k) /\
       (!s. s SUBSET k /\ s <_c k ==> ?i. i IN b /\ s SUBSET e i)`,
  GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `l:A->A->bool` STRIP_ASSUME_TAC (SPEC `k:A->bool` WO) THEN
  ABBREV_TAC `b = {i:A | i IN k /\ {x:A | (l:A->A->bool) x i} <_c k}` THEN
  SUBGOAL_THEN `!i:A. i IN b <=> i IN k /\ {x:A | (l:A->A->bool) x i} <_c (k:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:A. {x:A | (l:A->A->bool) x i} SUBSET k` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM (ASSUME `fld(l:A->A->bool) = k`)] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_FLD] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(k:A->bool) <=_c (b:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPEC `l:A->A->bool` (SPEC `k:A->bool` OC_SEGMENTS)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[le_c] (ASSUME `(k:A->bool) <=_c (b:A->bool)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`b:A->bool`; `\i:A. {x:A | x IN k /\ (l:A->A->bool) (h x) i}`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:A` THEN DISCH_TAC THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    TRANS_TAC CARD_LET_TRANS `{x:A | (l:A->A->bool) x i}` THEN CONJ_TAC THENL
     [REWRITE_TAC[le_c] THEN EXISTS_TAC `h:A->A` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
    ABBREV_TAC `d = \i:A. {x:A | (l:A->A->bool) x (h i)}` THEN
    SUBGOAL_THEN `UNIONS (IMAGE (d:A->A->bool) s) <_c (k:A->bool)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "d" THEN ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `?i:A. i IN b /\ ~(i IN UNIONS (IMAGE (d:A->A->bool) s))` MP_TAC THENL
     [REWRITE_TAC[TAUT `(p /\ ~q) <=> ~(p ==> q)`; GSYM NOT_FORALL_THM;
                  GSYM SUBSET] THEN
      DISCH_THEN(fun th -> MP_TAC (MATCH_MP CARD_LE_TRANS
        (CONJ (ASSUME `(k:A->bool) <=_c (b:A->bool)`) (MATCH_MP CARD_LE_SUBSET th)))) THEN
      ASM_REWRITE_TAC[GSYM CARD_NOT_LT];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:A` THEN
      STRIP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN k` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBSET];ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:A->A) x IN k /\ (i:A) IN k` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[];ALL_TAC] THEN
      MP_TAC(MATCH_MP WOSET_TOTAL (ASSUME `woset(l:A->A->bool)`)) THEN
      DISCH_THEN(MP_TAC o SPECL [`(h:A->A) x`;`i:A`]) THEN
      REWRITE_TAC[ASSUME `fld(l:A->A->bool) = k`] THEN
      REWRITE_TAC[REWRITE_RULE[IN] (ASSUME `(h:A->A) x IN k`); REWRITE_RULE[IN] (ASSUME `(i:A) IN k`)] THEN
      UNDISCH_TAC `~((i:A) IN UNIONS (IMAGE (d:A->A->bool) s))` THEN
      EXPAND_TAC "d" THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE;
                                     IN_ELIM_THM] THEN
      MP_TAC(ASSUME `(x:A) IN s`) THEN MESON_TAC[]]]);;

let OC_BOUND = prove
 (`!k:A->bool. INFINITE k /\
   (!s. s SUBSET k /\ s <_c k ==> {t | t SUBSET s} <_c k) /\
   (!j:A->bool f:A->A->bool.
     j SUBSET k /\ j <_c k /\ (!i. i IN j ==> f i SUBSET k /\ f i <_c k)
     ==> UNIONS (IMAGE f j) <_c k)
   ==> oc_small k <=_c k`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPEC `k:A->bool` OC_COFINAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool`
    (X_CHOOSE_THEN `e:A->A->bool` STRIP_ASSUME_TAC)) THEN
  TRANS_TAC CARD_LE_TRANS `UNIONS (IMAGE (\i:A. {t:A->bool | t SUBSET e i}) b)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_LE_SUBSET THEN
    GEN_REWRITE_TAC I [SUBSET] THEN
    REWRITE_TAC[OC_SMALL; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC CARD_LE_UNIONS THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [TRANS_TAC CARD_LE_TRANS `b:A->bool` THEN
      ASM_SIMP_TAC[CARD_LE_IMAGE; CARD_LE_SUBSET];
      ASM_MESON_TAC[CARD_LT_IMP_LE]]]);;


let OC_SHELL = prove
 (`!k:num->A->bool. oc_sizes k ==> !n.
     oc_small (k (SUC n)) <=_c (k (SUC n) DIFF k n)`,
  REWRITE_TAC[OC_SIZES] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `INFINITE ((k:num->A->bool) (SUC n))` ASSUME_TAC THENL
   [REWRITE_TAC[INFINITE_CARD_LE] THEN ASM_MESON_TAC[CARD_LT_IMP_LE]; ALL_TAC] THEN
  TRANS_TAC CARD_LE_TRANS `(k:num->A->bool) (SUC n)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC OC_BOUND THEN ASM_MESON_TAC[];
    MATCH_MP_TAC CARD_EQ_IMP_LE THEN ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN
    MATCH_MP_TAC CARD_DIFF_ABSORB THEN ASM_MESON_TAC[]]);;

(* Select an injection at each stage, then remember the first stage. *)
let OC_FIRST = prove
 (`!b:num->A->bool. ?r:A->num. !x n. x IN b n ==> x IN b(r x) /\ r x <= n`,
  GEN_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `?n:num. (x:A) IN b n` THENL
   [FIRST_X_ASSUM(MP_TAC o ONCE_REWRITE_RULE[num_WOP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m:num` THEN REWRITE_TAC[GSYM NOT_LT] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let OC_DISJOINT = prove
 (`!k:num->A->bool. (!i j. i <= j ==> k i SUBSET k j)
    ==> !m n x. x IN k (SUC m) DIFF k m /\ x IN k (SUC n) DIFF k n ==> m = n`,
  REWRITE_TAC[IN_DIFF; SUBSET] THEN
  MESON_TAC[ARITH_RULE `m = n \/ SUC m <= n \/ SUC n <= m`]);;

let OC_GLUE = prove
 (`!k:num->A->bool b:num->B->bool.
    (!i j. i <= j ==> k i SUBSET k j) /\
    (!n. b n <=_c (k (SUC n) DIFF k n))
    ==> ?c:B->A.
       (!n s. s IN b n ==> c s IN k (SUC n)) /\
       (!n m s t. s IN b n /\ t IN b m /\ c s = c t ==> s = t)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[le_c; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->B->A` ASSUME_TAC) THEN
  X_CHOOSE_THEN `r:B->num` ASSUME_TAC (ISPEC `b:num->B->bool` OC_FIRST) THEN
  EXISTS_TAC `\s:B. (f:num->B->A) (r s) s` THEN BETA_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(r:B->num) s <= n /\ s IN b (r s)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(k:num->A->bool) (SUC (r (s:B))) SUBSET k (SUC n)` MP_TAC THENL
     [ASM_MESON_TAC[LE_SUC]; REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[IN_DIFF]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(r:B->num) s = r t` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`(r:B->num) s`;`(r:B->num) t`;`(f:num->B->A) (r s) s`]
         (MATCH_MP OC_DISJOINT (ASSUME `!i j. i <= j ==> (k:num->A->bool) i SUBSET k j`))) THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
      SUBGOAL_THEN
       `!n x y. x IN (b:num->B->bool) n /\ y IN b n /\
                (f:num->B->A) n x = f n y ==> x = y` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o SPECL [`(r:B->num) t`; `s:B`; `t:B`]) THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(f:num->B->A) (r s) s = f (r t) t` THEN ASM_REWRITE_TAC[]]]);;

let OC_COHERENCE = prove
 (`!k:num->A->bool. oc_sizes k ==> ?c:(A->bool)->A.
       (!n s. s IN oc_small(k(SUC n)) ==> c s IN k (SUC n)) /\
       (!n m s t. s IN oc_small(k(SUC n)) /\ t IN oc_small(k(SUC m)) /\
                  c s = c t ==> s = t)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `\n. oc_small ((k:num->A->bool)(SUC n))`] OC_GLUE) THEN
  SUBGOAL_THEN `!i j. i <= j ==> (k:num->A->bool) i SUBSET k j` ASSUME_TAC THENL
   [UNDISCH_TAC `oc_sizes (k:num->A->bool)` THEN REWRITE_TAC[OC_SIZES] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN SIMP_TAC[];
    ASM_SIMP_TAC[OC_SHELL]]);;

(* b n denotes the supported predicates at level n+1. *)
let OC_STAGE = new_definition
 `oc_stage (b:(A->bool)->bool) (c:(A->bool)->A) x <=>
    !p:A->bool. (!s. s IN b /\ (!z. z IN s ==> p z) ==> p (c s))
                ==> p x`;;

let OC_MEM = new_definition
 `oc_mem (b:num->(A->bool)->bool) (c:(A->bool)->A) x y <=>
    ?n s. s IN b n /\ (!z. z IN s ==> oc_stage (b n) c z) /\
          y = c s /\ x IN s`;;

let OC_WF = prove
 (`!b:num->(A->bool)->bool c:(A->bool)->A.
    (!n m s t. s IN b n /\ t IN b m /\ c s = c t ==> s = t)
    ==> WF (oc_mem b c)`,
  REWRITE_TAC[WF_IND] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `!n:num y:A. oc_stage ((b:num->(A->bool)->bool) n) c y ==> P y`
    ASSUME_TAC THENL
   [REWRITE_TAC[OC_STAGE] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(MATCH_MP_TAC o SPEC `P:A->bool`) THEN
    X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC (ASSUME `!x:A. (!y. oc_mem (b:num->(A->bool)->bool) c y x ==> P y) ==> P x`) THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[OC_MEM] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(s:A->bool) = t` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    X_GEN_TAC `y:A` THEN MATCH_MP_TAC (ASSUME `!x:A. (!y. oc_mem (b:num->(A->bool)->bool) c y x ==> P y) ==> P x`) THEN
    REWRITE_TAC[OC_MEM] THEN ASM_MESON_TAC[]]);;

(* Consume the very same coding in both membership and the packing rule. *)
let OC_INTRO = prove
 (`!b:(A->bool)->bool c:(A->bool)->A s.
     s IN b /\ (!x. x IN s ==> oc_stage b c x) ==> oc_stage b c (c s)`,
  REWRITE_TAC[OC_STAGE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (ASSUME `!s. s IN (b:(A->bool)->bool) /\ (!z. z IN s ==> p z) ==> p ((c:(A->bool)->A) s)`) THEN ASM_MESON_TAC[]);;

let OC_PACK = prove
 (`!b:num->(A->bool)->bool c:(A->bool)->A.
    (!n m s t. s IN b n /\ t IN b m /\ c s = c t ==> s = t)
    ==> !n s. s IN b n /\ (!z. z IN s ==> oc_stage (b n) c z)
              ==> oc_stage (b n) c (c s) /\
                  (!x. oc_mem b c x (c s) <=> x IN s)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC OC_INTRO THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[OC_MEM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(s:A->bool) = t` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
      DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`n:num`;`s:A->bool`] THEN
      ASM_REWRITE_TAC[]]]);;

let OC_MODEL = prove
 (`!k:num->A->bool. oc_sizes k ==> ?c:(A->bool)->A.
      (!n s. s IN oc_small (k (SUC n)) ==> c s IN k (SUC n)) /\
      (!n m s t. s IN oc_small (k (SUC n)) /\ t IN oc_small (k (SUC m)) /\
                 c s = c t ==> s = t) /\
      WF (oc_mem (\i. oc_small (k (SUC i))) c) /\
      (!n s. s IN oc_small (k (SUC n)) /\
             (!z. z IN s ==> oc_stage (oc_small (k (SUC n))) c z)
             ==> oc_stage (oc_small (k (SUC n))) c (c s) /\
                 (!x. oc_mem (\i. oc_small (k (SUC i))) c x (c s) <=> x IN s))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP OC_COHERENCE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:(A->bool)->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC OC_WF THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`\i. oc_small ((k:num->A->bool) (SUC i))`;
                  `c:(A->bool)->A`] OC_PACK) THEN ASM_REWRITE_TAC[]]);;

check_axioms ();;
List.iter (fun th -> if hyp th <> [] then failwith "open"; print_thm th; print_newline())
 [OC_INSERT;OC_SEGMENTS;OC_COFINAL;OC_BOUND;OC_SHELL;OC_FIRST;OC_DISJOINT;OC_GLUE;OC_COHERENCE;OC_WF;OC_INTRO;OC_PACK;OC_MODEL ];;
print_endline "PASS stock axiom check";;
