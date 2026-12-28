(* Section 6.1. Addresses are finite words of child positions. The
   parent's label is already recoverable at the preceding address. *)
let LH_PATHS = new_definition
 `lh_paths (d:A->bool) = {xs | ALL (\x. x IN d) xs}`;;

let LH_FOREST = new_definition
 `lh_forest (d:A->bool) s = {t | t SUBSET (lh_paths d CROSS (s:A->bool))}`;;

let LH_ADDRESS_BOUND = prove
 (`!k:num->A->bool h d s.
     oc_sizes k /\ lh_small k h d /\ lh_small k h s
     ==> lh_paths d CROSS s <=_c lh_product k (lh_sequences k d) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[le_c] THEN
  EXISTS_TAC `\(xs,a). lh_pair (k:num->A->bool) (lh_tuple k xs) a` THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; LH_PATHS; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_IN_PRODUCT; LH_IN_SEQUENCES] THEN MESON_TAC[];
    SUBGOAL_THEN `!xs. ALL (\x:A. x IN d) xs ==> ALL (lh_valid k) xs` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[LH_SMALL_IN; LH_STAGE_VALID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN s ==> lh_valid k x` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_SMALL_IN; LH_STAGE_VALID]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[LH_PAIR_EQ; LH_TUPLE_VALID; LH_TUPLE_EQ; PAIR_EQ]]);;

let LH_FOREST_BOUND = prove
 (`!k:num->A->bool h d s.
     oc_sizes k /\ lh_small k h d /\ lh_small k h s
     ==> lh_forest d s <_c k h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_FOREST] THEN
  TRANS_TAC CARD_LET_TRANS
    `{t | t SUBSET lh_product (k:num->A->bool) (lh_sequences k d) s}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_LE_POWERSET THEN ASM_MESON_TAC[LH_ADDRESS_BOUND];
    MP_TAC(SPECL [`k:num->A->bool`; `h:num`;
      `lh_product (k:num->A->bool) (lh_sequences k d) s`] LH_SIZES_CLOSURE) THEN
    ASM_SIMP_TAC[LH_SMALL_SUPPORT; LH_PRODUCT_SMALL; LH_SEQUENCES_SMALL]]);;

let LH_GRAFT = new_definition
 `lh_graft (s:A) (b:A->bool) (r:A->A list#A->bool) =
    {z | if FST z = [] then SND z = s
         else HD (FST z) IN b /\ (TL (FST z),SND z) IN r (HD (FST z))}`;;

let LH_GRAFT_CLAUSES = prove
 (`!s:A b r a x xs.
     (([],a) IN lh_graft s b r <=> a = s) /\
     ((CONS x xs,a) IN lh_graft s b r <=> x IN b /\ (xs,a) IN r x)`,
  REWRITE_TAC[LH_GRAFT; IN_ELIM_THM; FST; SND; NOT_CONS_NIL; HD; TL]);;

let LH_GRAFT_EQ = prove
 (`!s:A b r t c u.
     lh_graft s b r = lh_graft t c u
     ==> s = t /\ (!x. x IN b /\ x IN c ==> r x = u x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; FORALL_PAIR_THM] THEN
  MESON_TAC[LH_GRAFT_CLAUSES]);;

let LH_GRAFT_CONG = prove
 (`!s:A b r u. (!x. x IN b ==> r x = u x)
     ==> lh_graft s b r = lh_graft s b u`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EXTENSION; FORALL_PAIR_THM] THEN
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[LH_GRAFT_CLAUSES] THEN ASM_MESON_TAC[]);;

let LH_GRAFT_IN = prove
 (`!d:A->bool s a b r.
     a IN s /\ b SUBSET d /\ (!x. x IN b ==> r x IN lh_forest d s)
     ==> lh_graft a b r IN lh_forest d s`,
  REWRITE_TAC[LH_FOREST; IN_ELIM_THM; SUBSET; FORALL_PAIR_THM; IN_CROSS;
              LH_PATHS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_GRAFT_CLAUSES; IN_ELIM_THM; ALL] THEN
  ASM_MESON_TAC[]);;

(* A label determines the active positions. Together with the answers
   at those positions it determines the entire indexed conclusion. *)
let LH_LABELLED = new_definition
 `lh_labelled (r:(I,A,A,W)lh_system) (l:W->A) d s <=>
    (!w. lh_enabled r w ==> l w IN s /\ lh_positions r w SUBSET d) /\
    (!w u. lh_enabled r w /\ lh_enabled r u /\ l w = l u
           ==> lh_positions r w = lh_positions r u /\
               ((!x. x IN lh_positions r w ==> lh_input_at r w x = lh_input_at r u x)
                ==> lh_out r w = lh_out r u))`;;

let LH_WITNESS = new_definition
 `lh_witness (r:(I,A,A,W)lh_system) (l:W->A) d s =
    lh_answers r (\q. lh_forest d s) (\w. lh_graft (l w) (lh_positions r w))`;;

let LH_TREE_METHODS = prove
 (`!r:(I,A,A,W)lh_system l d s.
     lh_labelled r l d s ==>
     lh_methods r (\q. lh_forest d s) (\w. lh_graft (l w) (lh_positions r w))`,
  REWRITE_TAC[LH_LABELLED; LH_METHODS; LH_LEGAL_ANSWERS; LH_APPLICABLE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC LH_GRAFT_IN; MATCH_MP_TAC LH_GRAFT_CONG] THEN ASM_MESON_TAC[]);;

let LH_WITNESS_EXISTS = prove
 (`!r:(I,A,A,W)lh_system l d s q.
     lh_labelled r l d s /\ q IN lh_generated r ==> ?t. (q,t) IN lh_witness r l d s`,
  REWRITE_TAC[LH_WITNESS] THEN MESON_TAC[LH_ANSWER_EXISTS; LH_TREE_METHODS]);;

let LH_WITNESS_IN = prove
 (`!r:(I,A,A,W)lh_system l d s q t.
     lh_labelled r l d s /\ (q,t) IN lh_witness r l d s
     ==> q IN lh_generated r /\ t IN lh_forest d s`,
  REWRITE_TAC[LH_WITNESS] THEN MESON_TAC[LH_ANSWER_TYPED; LH_TREE_METHODS]);;

let LH_WITNESS_CASES = prove
 (`!r:(I,A,A,W)lh_system l d s q t.
     (q,t) IN lh_witness r l d s ==>
     ?w a. lh_enabled r w /\
           (!x. x IN lh_positions r w ==> (lh_input_at r w x,a x) IN lh_witness r l d s) /\
           q = lh_out r w /\ t = lh_graft (l w) (lh_positions r w) a`,
  REWRITE_TAC[LH_WITNESS] THEN
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_ANSWER_CASES] THEN
  REWRITE_TAC[LH_APPLICABLE] THEN MESON_TAC[]);;

(* Here uniqueness goes from tree to conclusion. We do not need a
   unique derivation, or a unique tree, for any particular conclusion. *)
let LH_WITNESS_UNIQUE = prove
 (`!r:(I,A,A,W)lh_system l d s.
     lh_labelled r l d s ==>
     !q t. (q,t) IN lh_witness r l d s ==>
           !p. (p,t) IN lh_witness r l d s ==> q = p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_WITNESS] THEN MATCH_MP_TAC LH_ANSWER_INDUCT THEN
  REWRITE_TAC[GSYM LH_WITNESS; LH_APPLICABLE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_WITNESS_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:W` (X_CHOOSE_THEN `b:A->A list#A->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_GRAFT_EQ) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`w:W`;`u:W`] o CONJUNCT2 o REWRITE_RULE[LH_LABELLED]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let LH_TREE_READ = new_definition
 `lh_tree_read (r:(I,A,A,W)lh_system) l d s t =
    @q. (q,t) IN lh_witness r l d s`;;

let LH_TREE_READBACK = prove
 (`!r:(I,A,A,W)lh_system l d s q t.
     lh_labelled r l d s /\ (q,t) IN lh_witness r l d s
     ==> lh_tree_read r l d s t = q`,
  REWRITE_TAC[LH_TREE_READ] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[LH_WITNESS_UNIQUE]);;

let LH_FIBER = new_definition
 `lh_fiber (r:(I,A,A,W)lh_system) i = {v | (i,v) IN lh_generated r}`;;

let LH_TREE_IMAGE = prove
 (`!r:(I,A,A,W)lh_system l d s i.
     lh_labelled r l d s ==>
     lh_fiber r i = IMAGE (SND o lh_tree_read r l d s)
       {t | ?v. ((i,v),t) IN lh_witness r l d s}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; LH_FIBER; IN_IMAGE; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:(I,A,A,W)lh_system`; `l:W->A`; `d:A->bool`;
                   `s:A->bool`; `i:I,x:A`] LH_WITNESS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A list#A->bool`) THEN
    EXISTS_TAC `t:A list#A->bool` THEN
    ASM_SIMP_TAC[LH_TREE_READBACK] THEN ASM_MESON_TAC[LH_TREE_READBACK; SND];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_WITNESS_IN; LH_TREE_READBACK; SND]]);;

let LH_STAGE_CLOSED = new_definition
 `lh_stage_closed (k:num->A->bool) h (r:(I,A,A,W)lh_system) <=>
    !w. lh_enabled r w /\
        (!x. x IN lh_positions r w ==> SND (lh_input_at r w x) IN lh_stage k h)
        ==> SND (lh_out r w) IN lh_stage k h`;;

let LH_GENERATED_STAGE = prove
 (`!k:num->A->bool h r:(I,A,A,W)lh_system.
     lh_stage_closed k h r ==> !q. q IN lh_generated r ==> SND q IN lh_stage k h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_STAGE_CLOSED] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_GENERATED_INDUCT THEN REWRITE_TAC[LH_APPLICABLE] THEN
  ASM_MESON_TAC[]);;

let LH_TREE_BOUND = prove
 (`!k:num->A->bool h r:(I,A,A,W)lh_system l d s i.
     oc_sizes k /\ lh_small k h d /\ lh_small k h s /\
     lh_labelled r l d s /\ lh_stage_closed k h r
     ==> lh_small k h (lh_fiber r i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[MATCH_MP LH_TREE_IMAGE th]) THEN
  MATCH_MP_TAC LH_IMAGE_SMALL THEN CONJ_TAC THENL
   [TRANS_TAC CARD_LET_TRANS `lh_forest (d:A->bool) s` THEN
    ASM_SIMP_TAC[LH_FOREST_BOUND] THEN MATCH_MP_TAC CARD_LE_SUBSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[LH_WITNESS_IN];
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    ASM_MESON_TAC[LH_WITNESS_IN; LH_TREE_READBACK; LH_GENERATED_STAGE]]);;

(* The shape rule of the manuscript. The index type I remains external. *)
let LH_SHAPE_RULES = new_definition
 `lh_shape_rules (s:A->bool) (b:A->A->bool) (i:A->I) (j:A->A->I) (n:A->(A->A)->A) =
    lh_rules (\w. FST w IN s) (\w. i (FST w),n (FST w) (SND w))
             (\w. b (FST w)) (\w x. j (FST w) x,SND w x)`;;

let LH_SHAPE_BOUNDS = new_definition
 `lh_shape_bounds (k:num->A->bool) h s b n <=>
    lh_small k h s /\ (!a. a IN s ==> lh_small k h (b a)) /\
    (!a f g. a IN s /\ (!x. x IN b a ==> f x = g x)
             ==> (n:A->(A->A)->A) a f = n a g) /\
    (!a f. a IN s /\ (!x. x IN b a ==> f x IN lh_stage k h)
           ==> n a f IN lh_stage k h)`;;

let LH_SHAPE_BOUND = prove
 (`!k:num->A->bool h s b i:A->I j n u.
     oc_sizes k /\ lh_shape_bounds k h s b n
     ==> lh_small k h (lh_fiber (lh_shape_rules s b i j n) u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_SHAPE_BOUNDS] THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_TREE_BOUND THEN
  MAP_EVERY EXISTS_TAC [`FST:A#(A->A)->A`; `UNIONS (IMAGE (b:A->A->bool) s)`; `s:A->bool`] THEN
  ASM_SIMP_TAC[LH_UNIONS_SMALL; LH_LABELLED; LH_STAGE_CLOSED; LH_SHAPE_RULES;
               LH_ENABLED; LH_POSITIONS; LH_OUT; LH_INPUT_AT; PAIR_EQ] THEN
  REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let LH_FIBER_PACK = prove
 (`!k:num->A->bool h s b i:A->I j n u.
     oc_sizes k /\ lh_shape_bounds k h s b n
     ==> lh_code k (lh_fiber (lh_shape_rules s b i j n) u) IN lh_stage k h /\
         lh_elts k (lh_code k (lh_fiber (lh_shape_rules s b i j n) u)) =
           lh_fiber (lh_shape_rules s b i j n) u`,
  MESON_TAC[LH_SHAPE_BOUND; LH_SMALL_PACK]);;
