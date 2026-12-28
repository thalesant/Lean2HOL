(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_TWO_PI; LH_TWO_LAM; LH_TWO_NODE;
     LH_TWO_CTOR; LH_TWO_OVER; LH_TWO_ABS;
     LH_TWO_MOT; LH_TWO_BRANCH; LH_TWO_TARGET;
     LH_TWO_ANSWER; LH_TWO_AFTER; LH_TWO_PEER_TYPE;
     LH_TWO_AFTER_VALUE; LH_TWO_PEER; LH_TWO_NEXT;
     LH_TWO_TABLE; LH_TWO_VALUES; LH_TWO_MOTIVE;
     LH_TWO_CON; LH_BIND_LAWS; LH_TWO_BIND;
     LH_TWO_NODE_LAWS; LH_TWO_CTOR_LAWS; LH_TWO_DEPENDENT;
     LH_TWO_MOT_LAWS; LH_TWO_ANSWER_LAWS; LH_TWO_AFTER_LAWS;
     LH_TWO_PEER_LAWS; LH_TWO_REDUCE; LH_TWO_VALUES_AT;
     LH_TWO_EXAMPLE_INPUTS; LH_TWO_EVALUATE; LH_TWO_ENV;
     LH_TWO_NO_ROLES; LH_TWO_POLICY; LH_TWO_FULL_BANK;
     LH_TWO_PUBLIC_CALL; LH_TWO_ACCEPT] in
  if List.length results <> 38 || List.length (List.sort_uniq compare results) <> 38
  then failwith "stage 14 two_accept inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 two_accept result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_BIND_LAWS" LH_BIND_LAWS
    `!k:num->A->bool i j a b.
    oc_sizes k /\ a IN lh_class k i /\ (!x. x IN lh_el k a ==> b x IN lh_class k j)
    ==> lh_pi k a b IN lh_class k (lh_imax i j) /\
        (!z x. z IN lh_el k (lh_pi k a b) /\ x IN lh_el k a
               ==> lh_app k z x IN lh_el k (b x)) /\
        (!f. (!x. x IN lh_el k a ==> f x IN lh_el k (b x))
             ==> lh_lam k a f IN lh_el k (lh_pi k a b) /\
                 (!x. x IN lh_el k a ==> lh_app k (lh_lam k a f) x = f x))`;
  lh_check "LH_TWO_BIND" LH_TWO_BIND
    `!k:num->A->bool j B.
    oc_sizes k /\ 0 < j /\
    (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==> B a b IN lh_class k j)
    ==> lh_two_pi k B IN lh_class k j /\
        (!z a b. z IN lh_el k (lh_two_pi k B) /\
                 a IN lh_class k 0 /\ b IN lh_class k 0
             ==> lh_run_args k z [a;b] IN lh_el k (B a b)) /\
        (!f. (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==> f a b IN lh_el k (B a b))
             ==> lh_two_lam k f IN lh_el k (lh_two_pi k B) /\
                 (!a b. a IN lh_class k 0 /\ b IN lh_class k 0
                       ==> lh_run_args k (lh_two_lam k f) [a;b] = f a b))`;
  lh_check "LH_TWO_NODE_LAWS" LH_TWO_NODE_LAWS
    `!k:num->A->bool D. lh_two_fibres k D ==>
    !a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
       lh_run_args k D [a;b] IN lh_class k (SUC 0) /\
       (!z. z IN lh_el k (lh_run_args k D [a;b]) <=> z = lh_two_node k D a b) /\
       lh_public_node k (lh_two_node k D a b) 0 0 [a;b] /\
       lh_select_field k 0 (lh_two_node k D a b) = a /\
       lh_select_field k 1 (lh_two_node k D a b) = b`;
  lh_check "LH_TWO_CTOR_LAWS" LH_TWO_CTOR_LAWS
    `!k:num->A->bool D. oc_sizes k /\ lh_two_fibres k D ==>
    lh_two_pi k (\a b. lh_run_args k D [a;b]) IN lh_class k (SUC 0) /\
    lh_two_ctor k D IN lh_el k (lh_two_pi k (\a b. lh_run_args k D [a;b])) /\
    (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
        lh_run_args k (lh_two_ctor k D) [a;b] = lh_two_node k D a b)`;
  lh_check "LH_TWO_DEPENDENT" LH_TWO_DEPENDENT
    `!k:num->A->bool D j B.
    oc_sizes k /\ lh_two_fibres k D /\ 0 < j /\
    (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
           B a b (lh_two_node k D a b) IN lh_class k j)
    ==> lh_two_over k D B IN lh_class k j /\
        (!z a b. z IN lh_el k (lh_two_over k D B) /\
              a IN lh_class k 0 /\ b IN lh_class k 0
         ==> lh_run_args k z [a;b;lh_two_node k D a b] IN
             lh_el k (B a b (lh_two_node k D a b))) /\
        (!f. (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
              f a b (lh_two_node k D a b) IN lh_el k (B a b (lh_two_node k D a b)))
         ==> lh_two_abs k D f IN lh_el k (lh_two_over k D B) /\
             (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
              lh_run_args k (lh_two_abs k D f) [a;b;lh_two_node k D a b] =
              f a b (lh_two_node k D a b)))`;
  lh_check "LH_TWO_MOT_LAWS" LH_TWO_MOT_LAWS
    `!k:num->A->bool D. oc_sizes k /\ lh_two_fibres k D ==>
    lh_two_mot k D IN lh_class k (SUC(SUC 0)) /\
    (!m a b. m IN lh_el k (lh_two_mot k D) /\ a IN lh_class k 0 /\ b IN lh_class k 0
       ==> lh_run_args k m [a;b;lh_two_node k D a b] IN lh_class k (SUC 0)) /\
    lh_two_abs k D (\a b z. lh_sort k 0) IN lh_el k (lh_two_mot k D) /\
    (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
      lh_run_args k (lh_two_abs k D (\x y z. lh_sort k 0))
         [a;b;lh_two_node k D a b] = lh_sort k 0)`;
  lh_check "LH_TWO_ANSWER_LAWS" LH_TWO_ANSWER_LAWS
    `!k:num->A->bool D m.
    oc_sizes k /\ lh_two_fibres k D /\ m IN lh_el k (lh_two_mot k D)
    ==> lh_two_branch k D m IN lh_class k (SUC 0) /\
        lh_two_target k D m IN lh_class k (SUC 0) /\
        (!f. f IN lh_el k (lh_two_branch k D m) ==>
             lh_two_answer k D f IN lh_el k (lh_two_target k D m) /\
             (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
               lh_run_args k (lh_two_answer k D f) [a;b;lh_two_node k D a b] =
               lh_run_args k f [a;b]))`;
  lh_check "LH_TWO_AFTER_LAWS" LH_TWO_AFTER_LAWS
    `!k:num->A->bool D m.
    oc_sizes k /\ lh_two_fibres k D /\ m IN lh_el k (lh_two_mot k D)
    ==> lh_two_after k D m IN lh_class k (SUC 0) /\
        lh_two_after_value k D m IN lh_el k (lh_two_after k D m) /\
        (!f. f IN lh_el k (lh_two_branch k D m) ==>
             lh_app k (lh_two_after_value k D m) f = lh_two_answer k D f)`;
  lh_check "LH_TWO_PEER_LAWS" LH_TWO_PEER_LAWS
    `!k:num->A->bool D. oc_sizes k /\ lh_two_fibres k D
    ==> lh_two_peer_type k D IN lh_class k (SUC(SUC 0)) /\
        lh_two_peer k D IN lh_el k (lh_two_peer_type k D) /\
        (!m. m IN lh_el k (lh_two_mot k D) ==>
             lh_app k (lh_two_peer k D) m = lh_two_after_value k D m)`;
  lh_check "LH_TWO_REDUCE" LH_TWO_REDUCE
    `!k:num->A->bool D m f a b z.
    oc_sizes k /\ lh_two_fibres k D /\
    m IN lh_el k (lh_two_mot k D) /\ f IN lh_el k (lh_two_branch k D m) /\
    a IN lh_class k 0 /\ b IN lh_class k 0 /\ z IN lh_el k (lh_run_args k D [a;b])
    ==> lh_run_args k (lh_two_peer k D) [m;f;a;b;z] = lh_run_args k f [a;b] /\
        lh_run_args k f [a;b] IN lh_el k (lh_run_args k m [a;b;z])`;
  lh_check "LH_TWO_VALUES_AT" LH_TWO_VALUES_AT
    `!k:num->A->bool raw r.
    lh_two_values k (lh_two_root k r) (lh_two_table k raw r)`;
  lh_check "LH_TWO_EXAMPLE_INPUTS" LH_TWO_EXAMPLE_INPUTS
    `!k:num->A->bool D w r d.
    let E = lh_eval k w r d in
    oc_sizes k /\ lh_two_fibres k D /\ lh_two_values k D w
    ==> E lh_two_motive IN lh_el k (lh_two_mot k D) /\
        E lh_two_method IN lh_el k (lh_two_branch k D (E lh_two_motive)) /\
        (!a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
               lh_run_args k (E lh_two_method) [a;b] = b)`;
  lh_check "LH_TWO_EVALUATE" LH_TWO_EVALUATE
    `!k:num->A->bool raw s r d a b.
    let w = lh_two_table k raw s in
    let E = lh_eval k w r d and D = w (lh_global 0 []) [] in
    let z = lh_run_args k (w (lh_global 1 []) []) [a;b] in
    oc_sizes k /\ a IN lh_class k 0 /\ b IN lh_class k 0 ==>
      E lh_two_motive IN lh_el k (lh_two_mot k D) /\
      E lh_two_method IN lh_el k (lh_two_branch k D (E lh_two_motive)) /\
      z = lh_make k (SUC 0) (lh_run_args k D [a;b]) 0 [a;b] /\
      z IN lh_el k (lh_run_args k D [a;b]) /\
      w (lh_projection 0 0) [z] = a /\ w (lh_projection 0 1) [z] = b /\
      lh_run_args k (w (lh_global 2 []) []) [E lh_two_motive;E lh_two_method;a;b;z] = b`;
  lh_check "LH_TWO_ENV" LH_TWO_ENV
    `!r. lh_permit r lh_two_out =
    [lh_sig 0 0 (lh_header lh_two_family);
     lh_sig 1 0 (lh_con_type 0 lh_two_family lh_two_con);
     lh_block 0 [lh_two_family] [0];
     lh_sig 2 0 (lh_peer_type [] lh_two_views (lh_succ lh_zero) 0);
     lh_group 0 (lh_succ lh_zero) lh_two_views [2] [lh_row_body [] lh_two_views [2] 0];
     lh_checked 0 [];lh_checked 1 [];lh_checked 2 []]`;
  lh_check "LH_TWO_NO_ROLES" LH_TWO_NO_ROLES
    `!r. ~lh_present (lh_permit r lh_two_out) lh_nat_roles /\
        ~lh_present (lh_permit r lh_two_out) lh_bool_roles /\
        ~lh_present (lh_permit r lh_two_out) [lh_r_quot;lh_r_mk]`;
  lh_check "LH_TWO_POLICY" LH_TWO_POLICY
    `!k:num->A->bool w r J.
    ~FST (lh_public_policy k w (lh_permit r lh_two_out) J
            0 (lh_succ lh_zero) lh_two_views [2] 0 [])`;
  lh_check "LH_TWO_FULL_BANK" LH_TWO_FULL_BANK
    `!k:num->A->bool w r J d tag.
    let e = lh_permit r lh_two_out in
    let D = lh_group_instruction k w (\x. F) J d (lh_public_policy k w e J) in
    ?G. lh_issued_notes k w e (\x. F) J d tag D G /\
        G (lh_global 0 []) = {} /\
        G (lh_global 1 []) =
         lh_curry_notes (\x. F) (lh_slot_build 1 0) [] (\i. {}) 2 /\
        G (lh_global 2 []) =
         lh_ordinary_entry k w (\x. F) J G d 0 lh_two_views [2] 0 []`;
  lh_check "LH_TWO_PUBLIC_CALL" LH_TWO_PUBLIC_CALL
    `!k:num->A->bool w J d G m f u v a b x y z s t.
    G (lh_global 1 []) =
       lh_curry_notes (\x. F) (lh_slot_build 1 0) [] (\i. {}) 2 /\
    G (lh_global 2 []) =
       lh_ordinary_entry k w (\x. F) J G d 0 lh_two_views [2] 0 []
    ==> lh_asks [m;f;a;b;z] [u;v;x;y;lh_asks [a;b] [s;t] (G (lh_global 1 []))]
          (G (lh_global 2 [])) = lh_ask (lh_ask v a s) b t`;
  lh_check "LH_TWO_ACCEPT" LH_TWO_ACCEPT
    `!k:num->A->bool raw s r J d h u tag.
    let w = lh_two_table k raw s and e = lh_permit s lh_two_out in
    let D = lh_group_instruction k w (\x. F) J u (lh_public_policy k w e J)
    and E = lh_eval k w r d and a = lh_top k and b = lh_bot k in
    let C = w (lh_global 1 []) [] and P = w (lh_global 2 []) [] in
    let z = lh_run_args k C [a;a] and z' = lh_run_args k C [a;b] in
    oc_sizes k ==>
      ~(b = a) /\
      lh_run_args k P [E lh_two_motive;E lh_two_method;a;b;z'] = b /\
      lh_run_args k P [E lh_two_motive;E lh_two_method;a;a;z] = a /\
      ?G. lh_issued_notes k w e (\x. F) J u tag D G /\
          let R = lh_notes k w r (\x. F) J G d h in
          lh_asks [E lh_two_motive;E lh_two_method;a;a;z]
            [R lh_two_motive;R lh_two_method;{};{};
             lh_asks [a;a] [{};{lh_stop 7 []}] (G (lh_global 1 []))]
            (G (lh_global 2 [])) = {lh_stop 7 []}`;;
