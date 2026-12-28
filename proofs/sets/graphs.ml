(* A total HOL function represents a graph only on its given domain. *)
let LH_GRAPH = new_definition
 `lh_graph (k:num->A->bool) d f =
    lh_code k (IMAGE (\x. lh_pair k x (f x)) d)`;;

let LH_GRAPH_CONG = prove
 (`!k:num->A->bool d f g.
     (!x. x IN d ==> f x = g x) ==> lh_graph k d f = lh_graph k d g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_GRAPH] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[]);;

let LH_GRAPH_PACK = prove
 (`!k:num->A->bool i d f.
     oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> f x IN lh_stage k i)
     ==> lh_graph k d f IN lh_stage k i /\
         lh_elts k (lh_graph k d f) = IMAGE (\x. lh_pair k x (f x)) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_GRAPH] THEN
  MATCH_MP_TAC LH_SMALL_PACK THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_MAP_SMALL THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LH_PAIR_STAGE; LH_SMALL_IN]);;

let LH_GRAPH_MEM = prove
 (`!k:num->A->bool i d f.
     oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> f x IN lh_stage k i)
     ==> !p. lh_mem k p (lh_graph k d f) <=>
             ?x. x IN d /\ p = lh_pair k x (f x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_GRAPH_PACK) THEN
  SIMP_TAC[GSYM LH_IN_ELTS; IN_IMAGE] THEN MESON_TAC[]);;

(* Check both coordinates before using pair injectivity. A raw carrier
   element need not be a valid set, even if some total coding function
   happens to give it the same output as a supported input. *)
let LH_GRAPH_PAIR = prove
 (`!k:num->A->bool i d f x y.
     oc_sizes k /\ lh_small k i d /\ (!z. z IN d ==> f z IN lh_stage k i) /\
     lh_valid k x /\ lh_valid k y
     ==> (lh_mem k (lh_pair k x y) (lh_graph k d f) <=> x IN d /\ y = f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `d:A->bool`; `f:A->A`] LH_GRAPH_MEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `x:A = z /\ y = (f:A->A) z` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_PAIR_EQ; LH_SMALL_IN; LH_STAGE_VALID];
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]]);;

let LH_GET = new_definition
 `lh_get (k:num->A->bool) g x =
    @y. lh_valid k y /\ lh_mem k (lh_pair k x y) g`;;

let LH_GET_GRAPH = prove
 (`!k:num->A->bool i d f x.
     oc_sizes k /\ lh_small k i d /\ (!z. z IN d ==> f z IN lh_stage k i) /\
     x IN d ==> lh_get k (lh_graph k d f) x = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_GET] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:A` THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) x /\ lh_valid k (f x)` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[LH_SMALL_IN; LH_STAGE_VALID]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `d:A->bool`; `f:A->A`; `x:A`; `y:A`]
               LH_GRAPH_PAIR) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_GRAPH_DOMAIN = prove
 (`!k:num->A->bool i d f.
     oc_sizes k /\ lh_small k i d /\ (!z. z IN d ==> f z IN lh_stage k i)
     ==> !x. x IN d <=>
             lh_valid k x /\
             ?y. lh_valid k y /\ lh_mem k (lh_pair k x y) (lh_graph k d f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LH_SMALL_IN; LH_STAGE_VALID];
      EXISTS_TAC `(f:A->A) x` THEN ASM_MESON_TAC[LH_GRAPH_MEM; LH_STAGE_VALID]];
    ASM_MESON_TAC[LH_GRAPH_PAIR]]);;

let LH_GRAPH_RECONSTRUCT = prove
 (`!k:num->A->bool i d f.
     oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> f x IN lh_stage k i)
     ==> lh_graph k d (lh_get k (lh_graph k d f)) = lh_graph k d f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_GRAPH_CONG THEN
  ASM_MESON_TAC[LH_GET_GRAPH]);;

let LH_GRAPH_EQ = prove
 (`!k:num->A->bool i d f g.
     oc_sizes k /\ lh_small k i d /\
     (!x. x IN d ==> f x IN lh_stage k i) /\
     (!x. x IN d ==> g x IN lh_stage k i)
     ==> (lh_graph k d f = lh_graph k d g <=> !x. x IN d ==> f x = g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `lh_get k (lh_graph k d f) (x:A)` THEN
    ASM_MESON_TAC[LH_GET_GRAPH];
    MATCH_ACCEPT_TAC (SPECL [`k:num->A->bool`; `d:A->bool`; `f:A->A`; `g:A->A`]
                           LH_GRAPH_CONG)]);;

let LH_GRAPH_BELOW = prove
 (`!k:num->A->bool i d f x.
     oc_sizes k /\ lh_small k i d /\ (!z. z IN d ==> f z IN lh_stage k i) /\
     x IN d
     ==> TC (lh_mem k) x (lh_graph k d f) /\
         TC (lh_mem k) (f x) (lh_graph k d f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_mem (k:num->A->bool) (lh_pair k x (f x)) (lh_graph k d f)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_GRAPH_MEM]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC TC_TRANS_L THEN
  EXISTS_TAC `lh_pair (k:num->A->bool) x (f x)` THEN
  ASM_MESON_TAC[LH_PAIR_BELOW; LH_SMALL_IN; LH_STAGE_VALID]);;

(* HOL Light's cartesian_product selects one total representative for
   each section. Graph congruence removes this convention from the API. *)
let LH_SECTIONS = new_definition
 `lh_sections (k:num->A->bool) d b =
    IMAGE (lh_graph k d) (cartesian_product d b)`;;

let LH_IN_SECTIONS = prove
 (`!k:num->A->bool d b g.
     g IN lh_sections k d b <=>
     ?f. (!x. x IN d ==> f x IN b x) /\ g = lh_graph k d f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_SECTIONS; IN_IMAGE] THEN EQ_TAC THENL
   [REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION d (f:A->A)` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    MATCH_MP_TAC LH_GRAPH_CONG THEN SIMP_TAC[RESTRICTION_DEFINED]]);;

let LH_SECTIONS_EMPTY_DOMAIN = prove
 (`!k:num->A->bool b. lh_sections k {} b = {lh_code k {}}`,
  REWRITE_TAC[LH_SECTIONS; CARTESIAN_PRODUCT_EMPTY; IMAGE_CLAUSES; LH_GRAPH]);;

let LH_SECTIONS_EMPTY = prove
 (`!k:num->A->bool d b.
     lh_sections k d b = {} <=> ?x. x IN d /\ b x = {}`,
  REWRITE_TAC[LH_SECTIONS; IMAGE_EQ_EMPTY; CARTESIAN_PRODUCT_EQ_EMPTY]);;

let LH_SECTION_RECONSTRUCT = prove
 (`!k:num->A->bool i d b g.
     oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> lh_small k i (b x)) /\
     g IN lh_sections k d b
     ==> (!x. x IN d ==> lh_get k g x IN b x) /\
         lh_graph k d (lh_get k g) = g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_IN_SECTIONS] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!x. x IN d ==> lh_get (k:num->A->bool) g x = f x`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_GET_GRAPH; LH_SMALL_IN];
    ASM_MESON_TAC[LH_GRAPH_CONG]]);;

let LH_SECTION_EXT = prove
 (`!k:num->A->bool i d b g h.
     oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> lh_small k i (b x)) /\
     g IN lh_sections k d b /\ h IN lh_sections k d b
     ==> (g = h <=> !x. x IN d ==> lh_get k g x = lh_get k h x)`,
  MESON_TAC[LH_SECTION_RECONSTRUCT; LH_GRAPH_CONG]);;

(* All graph members belong to the product with the union of the fibers.
   No cardinal estimate on the ambient HOL function type is needed. *)
let LH_SECTIONS_BOUND = prove
 (`!k:num->A->bool d b.
     lh_sections k d b SUBSET lh_power k (lh_product k d (UNIONS (IMAGE b d)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; LH_IN_SECTIONS; LH_IN_POWER] THEN
  X_GEN_TAC `g:A` THEN DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (\x. lh_pair (k:num->A->bool) x (f x)) d` THEN
  ASM_REWRITE_TAC[LH_GRAPH; FORALL_IN_IMAGE; LH_IN_PRODUCT; UNIONS_IMAGE;
                  IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`x:A`; `(f:A->A) x`] THEN
  ASM_MESON_TAC[]);;

let LH_SECTIONS_SMALL = prove
 (`!k:num->A->bool i d b.
     oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> lh_small k i (b x))
     ==> lh_small k i (lh_sections k d b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_SUBSET_SMALL THEN
  EXISTS_TAC `lh_power k (lh_product (k:num->A->bool) d (UNIONS (IMAGE b d)))` THEN
  REWRITE_TAC[LH_SECTIONS_BOUND] THEN MATCH_MP_TAC LH_POWER_SMALL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_PRODUCT_SMALL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_UNIONS_SMALL THEN ASM_REWRITE_TAC[]);;

let LH_SECTION_BELOW = prove
 (`!k:num->A->bool i d b g x.
     oc_sizes k /\ lh_small k i d /\ (!z. z IN d ==> lh_small k i (b z)) /\
     g IN lh_sections k d b /\ x IN d
     ==> TC (lh_mem k) x g /\ TC (lh_mem k) (lh_get k g x) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `d:A->bool`; `b:A->A->bool`; `g:A`]
               LH_SECTION_RECONSTRUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `d:A->bool`;
                `lh_get (k:num->A->bool) g`; `x:A`] LH_GRAPH_BELOW) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_SMALL_IN]);;
