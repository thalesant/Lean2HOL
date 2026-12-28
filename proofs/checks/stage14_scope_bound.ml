(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_WR_SCOPE; LH_WR_KEYS; LH_WR_STATUS;
     LH_WR_EVENT; LH_WR_FIELDS; LH_WR_ELIM;
     LH_WR_ALL; LH_WR_ALL2; LH_WR_LIMITS;
     LH_WR_SPINE; LH_WR_FIXED; LH_WR_RULE;
     LH_WR_DERIVATION; LH_WR_LIFT; LH_WR_ERASE;
     LH_WR_STATUS_BOUND; LH_WR_BOTH; LH_WR_COMBINE;
     LH_WR_FINITE; LH_WR_FIELD_BOUND; LH_SOURCE_SINGLETON;
     LH_WR_ALIGN; LH_WR_FIELD_SIZE; LH_WR_COMPACT_ARGS;
     LH_WR_EXPOSE; LH_WR_POS_FIELDS; LH_WR_POSITIVE;
     LH_WR_CTOR_OK; LH_WR_HEADER_OK; LH_WR_CHECK_FAMILIES;
     LH_WR_COPY_GUARDS; LH_WR_EXPANSION; LH_WR_ORDINARY_OK;
     LH_WR_STORED_SIG; LH_WR_CHILD_CONTEXTS; LH_WR_COMPARE_ORIGINAL_ROW] in
  if List.length results <> 36 || List.length (List.sort_uniq compare results) <> 36
  then failwith "stage 14 scope_bound inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 scope_bound result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_WR_ALL" LH_WR_ALL
    `!p q:A->bool. (!z. p z ==> q z) ==> !xs. ALL p xs ==> ALL q xs`;
  lh_check "LH_WR_ALL2" LH_WR_ALL2
    `!p q:A->B->bool. (!x y. p x y ==> q x y)
    ==> !xs ys. ALL2 p xs ys ==> ALL2 q xs ys`;
  lh_check "LH_WR_LIMITS" LH_WR_LIMITS
    `!cap top. cap <= top ==>
    (!x. x <= cap ==> x <= top) /\ (!x. x < cap ==> x < top)`;
  lh_check "LH_WR_SPINE" LH_WR_SPINE
    `!xs cap top p q. cap <= top /\ (!z. p z ==> q z)
    ==> !r g f a b. lh_spine r cap p g f a xs b ==> lh_spine r top q g f a xs b`;
  lh_check "LH_WR_FIXED" LH_WR_FIXED
    `!xs cap top p r g f a b. cap <= top
    ==> lh_spine r cap p g f a xs b ==> lh_spine r top p g f a xs b`;
  lh_check "LH_WR_RULE" LH_WR_RULE
    `!e env cap top. lh_wr_scope e env /\ cap <= top ==>
     !m r p z. lh_rule e m r cap p z ==> lh_rule env m r top p z`;
  lh_check "LH_WR_DERIVATION" LH_WR_DERIVATION
    `!e env m r cap top. lh_wr_scope e env /\ cap <= top
    ==> !z. lh_derives e m r cap z ==> lh_derives env m r top z`;
  lh_check "LH_WR_LIFT" LH_WR_LIFT
    `!cap top e m r z. cap <= top ==> lh_derives e m r cap z ==> lh_derives e m r top z`;
  lh_check "LH_WR_ERASE" LH_WR_ERASE
    `!exp xs. lh_wr_scope (APPEND (lh_wr_keys xs) exp) (CONS lh_templates exp) /\
    (ALL (\i. MEM i exp) (lh_wr_keys xs) ==> lh_wr_scope (APPEND (lh_wr_keys xs) exp) exp)`;
  lh_check "LH_WR_STATUS_BOUND" LH_WR_STATUS_BOUND
    `!exp m r g a. lh_wr_status exp m r g a ==>
       ?b. !n. b <= n ==> lh_proof_field exp m r n g a`;
  lh_check "LH_WR_BOTH" LH_WR_BOTH
    `!p q. lh_wr_event p /\ lh_wr_event q ==> lh_wr_event (\n. p n /\ q n)`;
  lh_check "LH_WR_COMBINE" LH_WR_COMBINE
    `!p q h. lh_wr_event p /\ lh_wr_event q /\
           (!n. p n /\ q n ==> h n) ==> lh_wr_event h`;
  lh_check "LH_WR_FINITE" LH_WR_FINITE
    `!xs p:A->num->bool. ALL (\x. lh_wr_event (p x)) xs
    ==> lh_wr_event (\n. ALL (\x. p x n) xs)`;
  lh_check "LH_WR_FIELD_BOUND" LH_WR_FIELD_BOUND
    `!zs exp m r g js. lh_wr_fields exp m r g js zs ==>
    lh_wr_event (\n. lh_singleton_fields exp m r n g js zs)`;
  lh_check "LH_SOURCE_SINGLETON" LH_SOURCE_SINGLETON
    `!exp m r cap fs h v. lh_wr_elim exp m r cap fs h v
    ==> lh_wr_event (\n. cap <= n /\ lh_elim exp m r n fs h v)`;
  lh_check "LH_WR_ALIGN" LH_WR_ALIGN
    `!cap top. cap <= top ==>
    !es e m r g ds.
    lh_align r cap (lh_derives e m r cap) g es ds
    ==> lh_align r top (lh_derives e m r top) g es ds`;
  lh_check "LH_WR_FIELD_SIZE" LH_WR_FIELD_SIZE
    `!cap top. cap <= top ==>
    !es e m r h g.
    lh_field_size (lh_derives e m r cap) r cap h g es
    ==> lh_field_size (lh_derives e m r top) r top h g es`;
  lh_check "LH_WR_COMPACT_ARGS" LH_WR_COMPACT_ARGS
    `!cap top. cap <= top ==>
    !es e env m r g k w xs ys js.
    lh_compact_args (lh_derives e m r cap) (lh_derives env m r cap) g k w xs ys es js
    ==> lh_compact_args (lh_derives e m r top) (lh_derives env m r top) g k w xs ys es js`;
  lh_check "LH_WR_EXPOSE" LH_WR_EXPOSE
    `!cap top. cap <= top ==>
    !bs e env m r fs ps h g k w a sh.
    lh_expose e m r cap (lh_derives e m r cap) (lh_derives env m r cap) fs ps h g k w a bs sh
    ==> lh_expose e m r top (lh_derives e m r top) (lh_derives env m r top) fs ps h g k w a bs sh`;
  lh_check "LH_WR_POS_FIELDS" LH_WR_POS_FIELDS
    `!cap top. cap <= top ==>
    !zs e env m r fs ps h g k w i js ss.
    lh_pos_fields e m r cap (lh_derives e m r cap) (lh_derives env m r cap) fs ps h g k w i js zs ss
    ==> lh_pos_fields e m r top (lh_derives e m r top) (lh_derives env m r top) fs ps h g k w i js zs ss`;
  lh_check "LH_WR_POSITIVE" LH_WR_POSITIVE
    `!cap top. cap <= top ==>
    !e exp m r fs ps h vs.
    lh_positive e exp m r cap fs ps h vs
    ==> lh_positive e exp m r top fs ps h vs`;
  lh_check "LH_WR_CTOR_OK" LH_WR_CTOR_OK
    `!cap top. cap <= top ==>
    !c e m r fs ps h f.
    lh_ctor_ok e m r cap fs ps h f c
    ==> lh_ctor_ok e m r top fs ps h f c`;
  lh_check "LH_WR_HEADER_OK" LH_WR_HEADER_OK
    `!cap top. cap <= top ==>
    !e m r ps h f.
    lh_header_ok e m r cap ps h f
    ==> lh_header_ok e m r top ps h f`;
  lh_check "LH_WR_CHECK_FAMILIES" LH_WR_CHECK_FAMILIES
    `!cap top. cap <= top ==>
    !e m r fs ps h.
    lh_check_families e m r cap fs ps h
    ==> lh_check_families e m r top fs ps h`;
  lh_check "LH_WR_COPY_GUARDS" LH_WR_COPY_GUARDS
    `!cap top. cap <= top ==>
    !k e sigs m r ps h.
    lh_copy_guards e sigs m r cap ps h k
    ==> lh_copy_guards e sigs m r top ps h k`;
  lh_check "LH_WR_EXPANSION" LH_WR_EXPANSION
    `!cap top. cap <= top ==>
    !e m r fs ps h keys hits wide vs.
    lh_expansion e m r cap fs ps h keys hits wide vs
    ==> lh_expansion e m r top fs ps h keys hits wide vs`;
  lh_check "LH_WR_ORDINARY_OK" LH_WR_ORDINARY_OK
    `!cap top. cap <= top ==>
    !b e r c n a.
    lh_ordinary_ok e r cap c n a b
    ==> lh_ordinary_ok e r top c n a b`;
  lh_check "LH_WR_STORED_SIG" LH_WR_STORED_SIG
    `!cap top. cap <= top ==>
    !ps vs v r e m i pair.
    lh_stored_sig ps vs v r cap (lh_derives e m r cap) i pair
    ==> lh_stored_sig ps vs v r top (lh_derives e m r top) i pair`;
  lh_check "LH_WR_CHILD_CONTEXTS" LH_WR_CHILD_CONTEXTS
    `!cap top. cap <= top ==>
    !r e m g vs peers k.
    lh_child_contexts r cap (lh_derives e m r cap) g vs peers k
    ==> lh_child_contexts r top (lh_derives e m r top) g vs peers k`;
  lh_check "LH_WR_COMPARE_ORIGINAL_ROW" LH_WR_COMPARE_ORIGINAL_ROW
    `!cap top. cap <= top ==>
    !e n r ps vs v peers k row.
    lh_compare_original_row e n r cap ps vs v peers k row
    ==> lh_compare_original_row e n r top ps vs v peers k row`;;
