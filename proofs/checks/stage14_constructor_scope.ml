(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_WR_POSITIONS; LH_WR_PROP_NODES; LH_WR_FIRST;
     LH_WR_COMMON; LH_WR_POS_FIELD; LH_WR_SINGLE_CTOR;
     LH_WR_ALIGNED_RECOVERY; LH_WR_PROP_AT; LH_WR_CHANGING_KEYS] in
  if List.length results <> 9 || List.length (List.sort_uniq compare results) <> 9
  then failwith "stage 14 constructor_scope inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 constructor_scope result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_WR_FIRST" LH_WR_FIRST
    `!fs roots e s p q ren extra.
    ~(fs = []) /\ ALL2 (lh_expand_fam e s p q ren) fs roots
    ==> lh_pars (HD (APPEND roots extra)) = lh_pars (HD fs)`;
  lh_check "LH_WR_COMMON" LH_WR_COMMON
    `!e m r cap fs ps h ks hits wide vs.
    ~(fs = []) /\ lh_expansion e m r cap fs ps h ks hits wide vs
    ==> lh_pars (HD wide) = lh_pars (HD fs)`;
  lh_check "LH_WR_POS_FIELD" LH_WR_POS_FIELD
    `!fields ds txs catalog m wide ps js.
    lh_wr_positions ds txs catalog m wide ps js fields ==>
    !r. lh_wr_fields
        (APPEND (lh_wr_run [] (MAP lh_wr_node (ds r))) (lh_permit r (lh_headers m wide)))
        m r ps js fields`;
  lh_check "LH_WR_SINGLE_CTOR" LH_WR_SINGLE_CTOR
    `!ds txs catalog m r cap fs h ks hits f c vs v.
    let e = lh_wr_run [] (MAP lh_wr_node (ds r)) and ps = lh_pars (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m [f])) in
    ~(fs = []) /\ lh_expansion e m r cap fs ps h ks hits [f] vs /\
    lh_ctors f = [c] /\ lh_leval r v < cap /\
    lh_wr_positions ds txs catalog m [f] ps (lh_results c) (lh_fields c)
    ==> lh_wr_elim exp m r cap [f] h v /\
        lh_wr_event (\n. cap <= n /\ lh_elim exp m r n [f] h v)`;
  lh_check "LH_WR_ALIGNED_RECOVERY" LH_WR_ALIGNED_RECOVERY
    `!k:num->A->bool w e m r cap ps qs d p ds fields js xs ys u v.
    oc_sizes k /\ (!n. lh_realization k w e m r n) /\ lh_fits k w r [] d /\
    lh_align r cap (lh_derives e m r cap) [] ps qs /\
    lh_walk_fields k w r d ps p ds /\
    lh_wr_fields e m r qs js fields /\
    lh_walk_fields k w r ds fields xs u /\ lh_walk_fields k w r ds fields ys v /\
    MAP (lh_eval k w r u) js = MAP (lh_eval k w r v) js
    ==> xs = ys`;
  lh_check "LH_WR_PROP_AT" LH_WR_PROP_AT
    `!s. let e = [lh_sig 4 1 (lh_sort_tm lh_zero); lh_checked 4 [s 0]] in
    lh_wr_validations lh_catalog (SUC (s 0)) [] (lh_wr_prop_nodes s) /\
    lh_wr_run [] (MAP lh_wr_node (lh_wr_prop_nodes s)) = e /\
    lh_has (lh_derives e 1 s (SUC (s 0))) [] (lh_const_tm 4 [lh_param 0])
           (lh_sort_tm lh_zero)`;
  lh_check "LH_WR_CHANGING_KEYS" LH_WR_CHANGING_KEYS
    `!r. let e = [lh_sig 4 1 (lh_sort_tm lh_zero); lh_checked 4 [r 0]] in
       let a = lh_const_tm 4 [lh_param 0] in
       lh_wr_status e 1 r [] a /\
       lh_wr_event (\n. lh_proof_field e 1 r n [] a) /\
       (!j. MEM (lh_checked 4 [j]) e <=> j = r 0)`;;
