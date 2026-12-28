(* Section 2.2. Represent a label and its tuple by a Kuratowski pair.
   No disjointness of the carriers of distinct types is assumed. *)
let LH_TAG = new_definition
 `lh_tag (k:num->A->bool) j xs = lh_pair k (lh_nat k j) (lh_tuple k xs)`;;

let LH_TAG_STAGE = prove
 (`!k:num->A->bool i j xs.
     oc_sizes k /\ 0 < i /\ ALL (\x. x IN lh_stage k i) xs
     ==> lh_tag k j xs IN lh_stage k i`,
  SIMP_TAC[LH_TAG; LH_PAIR_STAGE; LH_NAT_STAGE; LH_TUPLE_STAGE]);;

let LH_TAG_VALID = prove
 (`!k:num->A->bool j xs.
     oc_sizes k /\ ALL (lh_valid k) xs ==> lh_valid k (lh_tag k j xs)`,
  SIMP_TAC[LH_TAG; LH_PAIR_ELTS; LH_NAT_VALID; LH_TUPLE_VALID]);;

let LH_TAG_EQ = prove
 (`!k:num->A->bool j xs r ys.
     oc_sizes k /\ ALL (lh_valid k) xs /\ ALL (lh_valid k) ys
     ==> (lh_tag k j xs = lh_tag k r ys <=> j = r /\ xs = ys)`,
  SIMP_TAC[LH_TAG; LH_PAIR_EQ; LH_NAT_VALID; LH_TUPLE_VALID; LH_NAT_EQ;
           LH_TUPLE_EQ]);;

let LH_TAG_BELOW = prove
 (`!k:num->A->bool j xs.
     oc_sizes k /\ ALL (lh_valid k) xs
     ==> TC (lh_mem k) (lh_nat k j) (lh_tag k j xs) /\
         TC (lh_mem k) (lh_tuple k xs) (lh_tag k j xs) /\
         (!x. MEM x xs ==> TC (lh_mem k) x (lh_tag k j xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_TAG; LH_PAIR_BELOW; LH_TUPLE_VALID; LH_NAT_VALID] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TC_TRANS THEN
  EXISTS_TAC `lh_tuple (k:num->A->bool) xs` THEN
  ASM_SIMP_TAC[LH_TUPLE_BELOW; LH_PAIR_BELOW; LH_TUPLE_VALID; LH_NAT_VALID]);;

let LH_TAG_STAGE_IFF = prove
 (`!k:num->A->bool i j xs.
     oc_sizes k /\ ALL (lh_valid k) xs
     ==> (lh_tag k j xs IN lh_stage k i <=>
          0 < i /\ ALL (\x. x IN lh_stage k i) xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    ASM_MESON_TAC[LH_TAG_BELOW; LH_TC_STAGE; LH_STAGE_POS];
    ASM_SIMP_TAC[LH_TAG_STAGE]]);;

(* Numerical coordinates use lh_nat. The kind, descriptor, label,
   graph, carrier, relation and equivalence class are already codes. *)
let LH_BOT = new_definition
 `lh_bot (k:num->A->bool) = lh_tag k 0 []`;;

let LH_TOP = new_definition
 `lh_top (k:num->A->bool) = lh_tag k 1 []`;;

let LH_SORT = new_definition
 `lh_sort (k:num->A->bool) i = lh_tag k 2 [lh_nat k i]`;;

let LH_TY = new_definition
 `lh_ty (k:num->A->bool) i b d s = lh_tag k 3 [lh_nat k i; b; d; s]`;;

let LH_STAR = new_definition
 `lh_star (k:num->A->bool) = lh_tag k 4 []`;;

let LH_PROD = new_definition
 `lh_prod (k:num->A->bool) a g s = lh_tag k 5 [a;g;s]`;;

let LH_FN = new_definition
 `lh_fn (k:num->A->bool) a g = lh_tag k 6 [a;g]`;;

let LH_NODE = new_definition
 `lh_node (k:num->A->bool) d xs = lh_tag k 7 [d; lh_tuple k xs]`;;

let LH_QCLASS = new_definition
 `lh_qclass (k:num->A->bool) i a r l = lh_tag k 8 [lh_nat k i; a; r; l]`;;

let LH_POINTS_DISTINCT = prove
 (`!k:num->A->bool. oc_sizes k
     ==> ~(lh_bot k = lh_top k) /\ ~(lh_bot k = lh_star k) /\
         ~(lh_top k = lh_star k)`,
  SIMP_TAC[LH_BOT; LH_TOP; LH_STAR; LH_TAG_EQ; ALL] THEN CONV_TAC NUM_REDUCE_CONV);;

let LH_NODE_EQ = prove
 (`!k:num->A->bool d xs e ys.
     oc_sizes k /\ lh_valid k d /\ ALL (lh_valid k) xs /\
     lh_valid k e /\ ALL (lh_valid k) ys
     ==> (lh_node k d xs = lh_node k e ys <=> d = e /\ xs = ys)`,
  SIMP_TAC[LH_NODE; LH_TAG_EQ; ALL; LH_TUPLE_VALID; CONS_11; LH_TUPLE_EQ]);;

let LH_NODE_BELOW = prove
 (`!k:num->A->bool d xs.
     oc_sizes k /\ lh_valid k d /\ ALL (lh_valid k) xs
     ==> TC (lh_mem k) d (lh_node k d xs) /\
         (!x. MEM x xs ==> TC (lh_mem k) x (lh_node k d xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_NODE] THEN
  MP_TAC(SPECL [`k:num->A->bool`; `7`; `[d; lh_tuple (k:num->A->bool) xs]`]
               LH_TAG_BELOW) THEN
  ASM_SIMP_TAC[ALL; LH_TUPLE_VALID; MEM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TC_TRANS THEN
  EXISTS_TAC `lh_tuple (k:num->A->bool) xs` THEN ASM_MESON_TAC[LH_TUPLE_BELOW]);;
