(* Audit every binding, including the recursion equations for both
   numerals and tuples. Check the public contracts again after all loads. *)
let () =
  let results =
    [LH_PACKABLE; LH_SMALL_SUPPORT; LH_SMALL_PACK; LH_ELTS_SMALL;
     LH_SMALL_POS; LH_SMALL_IN; LH_NUM_LT; LH_FINITE_SMALL;
     LH_EMPTY_SMALL; LH_SUBSET_SMALL; LH_IMAGE_SMALL; LH_MAP_SMALL;
     LH_SIZES_CLOSURE; LH_UNIONS_SMALL; LH_UNION_MEMBERS_SMALL; LH_POWER;
     LH_IN_POWER; LH_POWER_SMALL; LH_POWER_ELTS; LH_SMALL_LIFT;
     LH_SIZE_INFINITE; LH_UNION_SMALL;
     LH_TC_WF; LH_TC_STAGE; LH_STAGE_VALID; LH_STAGE_POS; LH_COMMON_STAGE;
     LH_EMPTY_CODE; LH_DOUBLE_STAGE; LH_DOUBLE_CODE; LH_SINGLE_STAGE;
     LH_SINGLE_CODE; LH_PAIR; LH_PAIR_STAGE; LH_PAIR_ELTS; LH_PAIR_EQ;
     LH_PAIR_NONEMPTY; LH_PAIR_BELOW; LH_SIGMA; LH_IN_SIGMA;
     LH_SIGMA_SMALL; LH_PRODUCT; LH_IN_PRODUCT; LH_PRODUCT_SMALL;
     LH_GRAPH; LH_GRAPH_CONG; LH_GRAPH_PACK; LH_GRAPH_MEM; LH_GRAPH_PAIR;
     LH_GET; LH_GET_GRAPH; LH_GRAPH_DOMAIN; LH_GRAPH_RECONSTRUCT;
     LH_GRAPH_EQ; LH_GRAPH_BELOW; LH_SECTIONS; LH_IN_SECTIONS;
     LH_SECTIONS_EMPTY_DOMAIN; LH_SECTIONS_EMPTY; LH_SECTION_RECONSTRUCT;
     LH_SECTION_EXT; LH_SECTIONS_BOUND; LH_SECTIONS_SMALL;
     LH_SECTION_BELOW;
     LH_NAT; LH_NAT_STAGE; LH_NAT_VALID; LH_NAT_ELTS; LH_NAT_EQ;
     LH_NATS_SMALL; LH_NATS_PACK; LH_TUPLE; LH_TUPLE_STAGE;
     LH_TUPLE_VALID; LH_TUPLE_EQ; LH_TUPLE_BELOW; LH_UNTUPLE;
     LH_UNTUPLE_TUPLE; LH_PROJ; LH_PROJ_TUPLE; LH_LIST_BOUND;
     LH_SEQUENCES; LH_IN_SEQUENCES; LH_SEQUENCES_SMALL;
     LH_TAG; LH_TAG_STAGE; LH_TAG_VALID; LH_TAG_EQ; LH_TAG_BELOW;
     LH_TAG_STAGE_IFF; LH_BOT; LH_TOP; LH_SORT; LH_TY; LH_STAR; LH_PROD;
     LH_FN; LH_NODE; LH_QCLASS; LH_POINTS_DISTINCT; LH_NODE_EQ;
     LH_NODE_BELOW] in
  if List.length results <> 102 || List.length (List.sort_uniq compare results) <> 102
  then failwith "Stage 2 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 2 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SMALL_PACK" LH_SMALL_PACK
    `!k:num->A->bool i s.
       oc_sizes k /\ lh_small k i s
       ==> lh_code k s IN lh_stage k i /\ lh_elts k (lh_code k s) = s`;
  lh_check "LH_UNIONS_SMALL" LH_UNIONS_SMALL
    `!k:num->A->bool i d f.
       oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> lh_small k i (f x))
       ==> lh_small k i (UNIONS (IMAGE f d))`;
  lh_check "LH_POWER_ELTS" LH_POWER_ELTS
    `!k:num->A->bool i s a.
       oc_sizes k /\ lh_small k i s
       ==> (a IN lh_power k s <=> a IN lh_stage k i /\ lh_elts k a SUBSET s)`;
  lh_check "LH_TC_WF" LH_TC_WF
    `!k:num->A->bool. oc_sizes k ==> WF (TC (lh_mem k))`;
  lh_check "LH_PAIR_EQ" LH_PAIR_EQ
    `!k:num->A->bool x y u v.
       oc_sizes k /\ lh_valid k x /\ lh_valid k y /\ lh_valid k u /\ lh_valid k v
       ==> (lh_pair k x y = lh_pair k u v <=> x = u /\ y = v)`;
  lh_check "LH_PAIR_BELOW" LH_PAIR_BELOW
    `!k:num->A->bool x y.
       oc_sizes k /\ lh_valid k x /\ lh_valid k y
       ==> TC (lh_mem k) x (lh_pair k x y) /\ TC (lh_mem k) y (lh_pair k x y)`;
  lh_check "LH_SIGMA_SMALL" LH_SIGMA_SMALL
    `!k:num->A->bool i d b.
       oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> lh_small k i (b x))
       ==> lh_small k i (lh_sigma k d b)`;
  lh_check "LH_GRAPH_CONG" LH_GRAPH_CONG
    `!k:num->A->bool d f g.
       (!x. x IN d ==> f x = g x) ==> lh_graph k d f = lh_graph k d g`;
  lh_check "LH_GRAPH_PAIR" LH_GRAPH_PAIR
    `!k:num->A->bool i d f x y.
       oc_sizes k /\ lh_small k i d /\ (!z. z IN d ==> f z IN lh_stage k i) /\
       lh_valid k x /\ lh_valid k y
       ==> (lh_mem k (lh_pair k x y) (lh_graph k d f) <=> x IN d /\ y = f x)`;
  lh_check "LH_GET_GRAPH" LH_GET_GRAPH
    `!k:num->A->bool i d f x.
       oc_sizes k /\ lh_small k i d /\ (!z. z IN d ==> f z IN lh_stage k i) /\
       x IN d ==> lh_get k (lh_graph k d f) x = f x`;
  lh_check "LH_GRAPH_DOMAIN" LH_GRAPH_DOMAIN
    `!k:num->A->bool i d f.
       oc_sizes k /\ lh_small k i d /\ (!z. z IN d ==> f z IN lh_stage k i)
       ==> !x. x IN d <=>
               lh_valid k x /\
               ?y. lh_valid k y /\ lh_mem k (lh_pair k x y) (lh_graph k d f)`;
  lh_check "LH_GRAPH_EQ" LH_GRAPH_EQ
    `!k:num->A->bool i d f g.
       oc_sizes k /\ lh_small k i d /\
       (!x. x IN d ==> f x IN lh_stage k i) /\
       (!x. x IN d ==> g x IN lh_stage k i)
       ==> (lh_graph k d f = lh_graph k d g <=> !x. x IN d ==> f x = g x)`;
  lh_check "LH_SECTIONS_EMPTY_DOMAIN" LH_SECTIONS_EMPTY_DOMAIN
    `!k:num->A->bool b. lh_sections k {} b = {lh_code k {}}`;
  lh_check "LH_SECTIONS_EMPTY" LH_SECTIONS_EMPTY
    `!k:num->A->bool d b.
       lh_sections k d b = {} <=> ?x. x IN d /\ b x = {}`;
  lh_check "LH_SECTION_RECONSTRUCT" LH_SECTION_RECONSTRUCT
    `!k:num->A->bool i d b g.
       oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> lh_small k i (b x)) /\
       g IN lh_sections k d b
       ==> (!x. x IN d ==> lh_get k g x IN b x) /\
           lh_graph k d (lh_get k g) = g`;
  lh_check "LH_SECTIONS_SMALL" LH_SECTIONS_SMALL
    `!k:num->A->bool i d b.
       oc_sizes k /\ lh_small k i d /\ (!x. x IN d ==> lh_small k i (b x))
       ==> lh_small k i (lh_sections k d b)`;
  lh_check "LH_SECTION_BELOW" LH_SECTION_BELOW
    `!k:num->A->bool i d b g x.
       oc_sizes k /\ lh_small k i d /\ (!z. z IN d ==> lh_small k i (b z)) /\
       g IN lh_sections k d b /\ x IN d
       ==> TC (lh_mem k) x g /\ TC (lh_mem k) (lh_get k g x) g`;
  lh_check "LH_NAT_EQ" LH_NAT_EQ
    `!k:num->A->bool. oc_sizes k ==> !m n. lh_nat k m = lh_nat k n <=> m = n`;
  lh_check "LH_NATS_PACK" LH_NATS_PACK
    `!k:num->A->bool. oc_sizes k
       ==> lh_code k (IMAGE (lh_nat k) (:num)) IN lh_stage k 1 /\
           lh_elts k (lh_code k (IMAGE (lh_nat k) (:num))) =
           IMAGE (lh_nat k) (:num)`;
  lh_check "LH_TUPLE_EQ" LH_TUPLE_EQ
    `!k:num->A->bool. oc_sizes k
       ==> !xs ys. ALL (lh_valid k) xs /\ ALL (lh_valid k) ys
                   ==> (lh_tuple k xs = lh_tuple k ys <=> xs = ys)`;
  lh_check "LH_PROJ_TUPLE" LH_PROJ_TUPLE
    `!k:num->A->bool xs n.
       oc_sizes k /\ ALL (lh_valid k) xs /\ n < LENGTH xs
       ==> lh_proj k (lh_tuple k xs) n = EL n xs /\
           TC (lh_mem k) (lh_proj k (lh_tuple k xs) n) (lh_tuple k xs)`;
  lh_check "LH_SEQUENCES_SMALL" LH_SEQUENCES_SMALL
    `!k:num->A->bool i d.
       oc_sizes k /\ lh_small k i d ==> lh_small k i (lh_sequences k d)`;
  lh_check "LH_TAG_EQ" LH_TAG_EQ
    `!k:num->A->bool j xs r ys.
       oc_sizes k /\ ALL (lh_valid k) xs /\ ALL (lh_valid k) ys
       ==> (lh_tag k j xs = lh_tag k r ys <=> j = r /\ xs = ys)`;
  lh_check "LH_TAG_BELOW" LH_TAG_BELOW
    `!k:num->A->bool j xs.
       oc_sizes k /\ ALL (lh_valid k) xs
       ==> TC (lh_mem k) (lh_nat k j) (lh_tag k j xs) /\
           TC (lh_mem k) (lh_tuple k xs) (lh_tag k j xs) /\
           (!x. MEM x xs ==> TC (lh_mem k) x (lh_tag k j xs))`;
  lh_check "LH_TAG_STAGE_IFF" LH_TAG_STAGE_IFF
    `!k:num->A->bool i j xs.
       oc_sizes k /\ ALL (lh_valid k) xs
       ==> (lh_tag k j xs IN lh_stage k i <=>
            0 < i /\ ALL (\x. x IN lh_stage k i) xs)`;
  lh_check "LH_NODE_BELOW" LH_NODE_BELOW
    `!k:num->A->bool d xs.
       oc_sizes k /\ lh_valid k d /\ ALL (lh_valid k) xs
       ==> TC (lh_mem k) d (lh_node k d xs) /\
           (!x. MEM x xs ==> TC (lh_mem k) x (lh_node k d xs))`;;

(* Exercise the degenerate cases directly using only the public laws. *)
let () =
  ignore(prove
   (`!k:num->A->bool x y.
       oc_sizes k /\ lh_valid k x /\ lh_valid k y
       ==> (lh_pair k x x = lh_pair k x y <=> x = y)`,
    SIMP_TAC[LH_PAIR_EQ]));
  ignore(prove
   (`!k:num->A->bool x. lh_sections k {x} (\z. {}) = {}`,
    REWRITE_TAC[LH_SECTIONS_EMPTY; IN_SING] THEN MESON_TAC[]));
  ignore(prove
   (`!k:num->A->bool x y z.
       lh_graph k {x} (\a. if a = x then y else z) = lh_graph k {x} (\a. y)`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC LH_GRAPH_CONG THEN SIMP_TAC[IN_SING]));;
