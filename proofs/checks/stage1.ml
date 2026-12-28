(* Recheck the current bindings, including definition theorems, at the end
   of the load. Each prove call checks its own target in the source file. *)
let () =
  let results =
 [LH_LFP; LH_LFP_LE; LH_LFP_LEAST; LH_LFP_CLOSED; LH_LFP_INVERSION;
  LH_LFP_FIXED; LH_LFP_INDUCT;
  LH_STEP; LH_STEP_MONO; LH_STAGE_LEAST; LH_STEP_CLOSED; LH_STAGE_LFP;
  LH_STAGE_CASES; LH_STAGE_MONO;
  LH_SIZES_ZERO; LH_SIZES_MONO; LH_SIZES_LT; LH_SMALL; LH_SMALL_EMPTY;
  LH_SMALL_MONO; LH_SUPPORT_MONO; LH_SHELL_LEVEL; LH_GLUE; LH_CODING;
  LH_CODE; LH_CODE_SPEC; LH_SUPPORT_POS; LH_CODE_LEVEL; LH_CODE_BOUND; LH_CODE_INJ;
  LH_STAGE; LH_VALID; LH_MEM; LH_ELTS; LH_IN_ELTS; LH_STAGE_GENERATED;
  LH_STAGE_ZERO; LH_STAGE_MONOTONE; LH_STAGE_BOUND; LH_MEM_WF;
  LH_PACK_SUPPORTED; LH_STAGE_INVERSION; LH_STAGE_TRANS; LH_VALID_EXT;
  LH_MEM_VALID; LH_VALID_BOUNDED; LH_STAGE_EXACT;
  LH_PACK; LH_PACK_IFF; LH_PACK_UNIQUE; LH_UNIVERSE; LH_UNIVERSE_MEMBERS;
  LH_UNIVERSE_CHAIN; LH_BOUNDED_IMAGE; LH_REPLACEMENT;
  LH_REPACK; LH_UNIVERSE_OUTSIDE; LH_UNIVERSES_UNBOUNDED; LH_NO_UNIVERSE_SET] in
  if List.length results <> 59 || List.length (List.sort_uniq compare results) <> 59
  then failwith "Stage 1 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 1 result: " ^ string_of_thm th)) results;;

(* Independently pin the main interface, including the hypotheses required
   for membership inversion, extensionality and packing. *)
let () =
  lh_check "LH_LFP_FIXED" LH_LFP_FIXED
    `!f:(A->bool)->A->bool.
       (!u v. u SUBSET v ==> f u SUBSET f v) ==> lh_lfp f = f (lh_lfp f)`;
  lh_check "LH_STAGE_CASES" LH_STAGE_CASES
    `!b:(A->bool)->bool c:(A->bool)->A y.
       y IN oc_stage b c <=>
       ?s. s IN b /\ s SUBSET oc_stage b c /\ y = c s`;
  lh_check "LH_STAGE_MONO" LH_STAGE_MONO
    `!b d:(A->bool)->bool c:(A->bool)->A.
       b SUBSET d ==> oc_stage b c SUBSET oc_stage d c`;
  lh_check "LH_CODE_LEVEL" LH_CODE_LEVEL
    `!k:num->A->bool i j s. oc_sizes k /\ s IN oc_small (k i)
       ==> (lh_code k s IN k j <=> s IN oc_small (k j))`;
  lh_check "LH_CODE_INJ" LH_CODE_INJ
    `!k:num->A->bool i j s t.
       oc_sizes k /\ s IN oc_small (k i) /\ t IN oc_small (k j) /\
       lh_code k s = lh_code k t ==> s = t`;
  lh_check "LH_MEM_WF" LH_MEM_WF
    `!k:num->A->bool. oc_sizes k ==> WF (lh_mem k)`;
  lh_check "LH_STAGE_INVERSION" LH_STAGE_INVERSION
    `!k:num->A->bool i y. oc_sizes k /\ y IN lh_stage k i
       ==> lh_elts k y IN oc_small (k i) /\
           lh_elts k y SUBSET lh_stage k i /\ lh_code k (lh_elts k y) = y`;
  lh_check "LH_VALID_EXT" LH_VALID_EXT
    `!k:num->A->bool x y. oc_sizes k /\ lh_valid k x /\ lh_valid k y
       ==> (x = y <=> !z. lh_mem k z x <=> lh_mem k z y)`;
  lh_check "LH_STAGE_EXACT" LH_STAGE_EXACT
    `!k:num->A->bool. oc_sizes k ==> !i. lh_valid k INTER k i = lh_stage k i`;
  lh_check "LH_PACK_IFF" LH_PACK_IFF
    `!k:num->A->bool. oc_sizes k ==> !i s.
       (s SUBSET lh_stage k i /\ s <_c k i <=>
        ?y. y IN lh_stage k i /\ lh_elts k y = s)`;
  lh_check "LH_UNIVERSE_MEMBERS" LH_UNIVERSE_MEMBERS
    `!k:num->A->bool. oc_sizes k ==> !i.
       lh_universe k i IN lh_stage k (SUC i) /\
       (!x. lh_mem k x (lh_universe k i) <=> x IN lh_stage k i)`;
  lh_check "LH_BOUNDED_IMAGE" LH_BOUNDED_IMAGE
    `!k:num->A->bool i d (f:B->A).
       oc_sizes k /\ d <_c k i /\ (!x. x IN d ==> f x IN lh_stage k i)
       ==> lh_code k (IMAGE f d) IN lh_stage k i /\
           (!y. lh_mem k y (lh_code k (IMAGE f d)) <=> y IN IMAGE f d)`;
  lh_check "LH_NO_UNIVERSE_SET" LH_NO_UNIVERSE_SET
    `!k:num->A->bool. oc_sizes k
       ==> (!i. IMAGE (\n. lh_universe k (SUC n)) (:num) <_c k (SUC i)) /\
           ~(?y. lh_valid k y /\
                 lh_elts k y = IMAGE (\n. lh_universe k (SUC n)) (:num))`;;
