(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_ARGUMENT_KEY; LH_SUPPLY_EVAL; LH_SUPPLY_PLUG;
     LH_SUPPLY_WALK_AT; LH_WALK_COORDINATES; LH_READ_TAIL;
     LH_RESIDUAL_EVAL; LH_SUPPLIED_WALK; LH_SUPPLY_INDICES;
     LH_K52_SUPPLIES; LH_OWNER_SCOPE; LH_K52_WALK] in
  if List.length results <> 12 || List.length (List.sort_uniq compare results) <> 12
  then failwith "Stage 14 supply inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 supply result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_ARGUMENT_KEY" LH_ARGUMENT_KEY
    `!r us. list_of_seq (lh_leval r o lh_actuals us) (LENGTH us) = MAP (lh_leval r) us`;
  lh_check "LH_SUPPLY_EVAL" LH_SUPPLY_EVAL
    `!k:num->A->bool w v r b d u us S l s t.
    lh_scope l t /\ lh_uscope (LENGTH us) t /\ lh_reads S b t /\
    lh_agrees S v w /\ list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < l ==> lh_eval k w r d (s i) = u i)
    ==> lh_eval k w r d (lh_sub s (lh_inst (lh_actuals us) t)) =
        lh_eval k v b u t`;
  lh_check "LH_SUPPLY_PLUG" LH_SUPPLY_PLUG
    `!s x t. lh_plug x (lh_sub (lh_lift s) t) = lh_sub (lh_push x s) t`;
  lh_check "LH_SUPPLY_WALK_AT" LH_SUPPLY_WALK_AT
    `!es k:num->A->bool w v r b d u us S l s t xs out.
    lh_binders es /\ LENGTH xs = LENGTH es /\
    lh_scope l (lh_close es t) /\ lh_uscope (LENGTH us) (lh_close es t) /\
    lh_reads S b (lh_close es t) /\ lh_agrees S v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < l ==> lh_eval k w r d (s i) = u i)
    ==> (lh_supplied k w r d (lh_sub s (lh_inst (lh_actuals us) (lh_close es t))) xs out <=>
       out = lh_sub (lh_feed s xs) (lh_inst (lh_actuals us) t) /\
       ?y. lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y /\
           lh_eval k w r d out = lh_eval k v b y t)`;
  lh_check "LH_WALK_COORDINATES" LH_WALK_COORDINATES
    `!k:num->A->bool w v r b d u es xs y.
    lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y /\ LENGTH xs = LENGTH es
    ==> !i. i < LENGTH es ==> lh_eval k w r d (lh_feed lh_var xs i) = y i`;
  lh_check "LH_READ_TAIL" LH_READ_TAIL
    `!es t S b. lh_binders es /\ lh_reads S b (lh_close es t) ==> lh_reads S b t`;
  lh_check "LH_RESIDUAL_EVAL" LH_RESIDUAL_EVAL
    `!es k:num->A->bool w v r b d u us S t xs y.
    lh_binders es /\ LENGTH xs = LENGTH es /\
    lh_scope 0 (lh_close es t) /\ lh_uscope (LENGTH us) (lh_close es t) /\
    lh_reads S b (lh_close es t) /\ lh_agrees S v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y
    ==> lh_eval k w r d (lh_open_many xs (lh_inst (lh_actuals us) t)) = lh_eval k v b y t`;
  lh_check "LH_SUPPLIED_WALK" LH_SUPPLIED_WALK
    `!es k:num->A->bool w v r b d u us S t xs out.
    lh_binders es /\ LENGTH xs = LENGTH es /\
    lh_scope 0 (lh_close es t) /\ lh_uscope (LENGTH us) (lh_close es t) /\
    lh_reads S b (lh_close es t) /\ lh_agrees S v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us
    ==> (lh_supplied k w r d (lh_inst (lh_actuals us) (lh_close es t)) xs out <=>
         out = lh_open_many xs (lh_inst (lh_actuals us) t) /\
         ?y. lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y)`;
  lh_check "LH_SUPPLY_INDICES" LH_SUPPLY_INDICES
    `!es k:num->A->bool w v r b d u us S l s t js.
    lh_binders es /\ lh_scope l (lh_close es t) /\
    lh_uscope (LENGTH us) (lh_close es t) /\ lh_reads S b (lh_close es t) /\
    lh_agrees S v w /\ list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < l ==> lh_eval k w r d (s i) = u i)
    ==> (lh_index_spine k (lh_eval k w r) d (lh_tsub s (lh_tinst (lh_actuals us) es)) js <=>
         lh_index_spine k (lh_eval k v b) u es js)`;
  lh_check "LH_K52_SUPPLIES" LH_K52_SUPPLIES
    `!k:num->A->bool w e m r cap ps us qs f d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_k52 e m r cap ps us qs f
    ==> ?a t. lh_decl e m r cap (lh_name f) us a /\ LENGTH qs = LENGTH (lh_pars f) /\
              lh_supplied k w r d a qs t`;
  lh_check "LH_OWNER_SCOPE" LH_OWNER_SCOPE
    `!e n b cap ps h f.
    lh_prepared e /\ lh_header_ok e n b cap ps h f
    ==> lh_binders (lh_pars f) /\ lh_binders (lh_indices f) /\
        lh_scope 0 (lh_header f) /\ lh_uscope n (lh_header f) /\
        lh_reads (lh_vocab e) b (lh_header f)`;
  lh_check "LH_K52_WALK" LH_K52_WALK
    `!k:num->A->bool w v e old m r cap g us qs f d b bound ps h.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_k52 e m r cap g us qs f /\
    (!a. lh_decl e m r cap (lh_name f) us a ==> a = lh_inst (lh_actuals us) (lh_header f)) /\
    lh_live k old v /\ lh_agrees (lh_vocab old) v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_header_ok old (LENGTH us) b bound ps h f
    ==> ?u. lh_walk_fields k v b (\j. lh_star k) ps (MAP (lh_eval k w r d) qs) u /\
          (!i. i < LENGTH qs ==> lh_eval k w r d (lh_feed lh_var qs i) = u i) /\
          (!js. lh_index_spine k (lh_eval k w r) d (lh_indices (lh_special g us qs f)) js <=>
                lh_index_spine k (lh_eval k v b) u (lh_indices f) js)`;;
