(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PAIR_ACTUALS; LH_PAIR_ORIGINAL; LH_PAIR_LIFT;
     LH_PAIR_TSUB; LH_PAIR_UNDER; LH_PAIR_FEEDS;
     LH_PAIR_ITER; LH_PAIR_CTOR; LH_PAIR_PREFIX;
     LH_OWNER_BODY_SCOPE; LH_PAIR_VIEW; LH_STACK_PARALLEL;
     LH_OWNER_STACK; LH_VIEW_TAIL; LH_PAIR_ROW;
     LH_PAIR_COPY; LH_PAIR_WRITTEN] in
  if List.length results <> 17 || List.length (List.sort_uniq compare results) <> 17
  then failwith "stage 14 pair_written inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 pair_written result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PAIR_ACTUALS" LH_PAIR_ACTUALS
    `!us ls. lh_lsub (lh_actuals us) o lh_actuals ls =
    lh_actuals (MAP (lh_lsub (lh_actuals us)) ls)`;
  lh_check "LH_PAIR_ORIGINAL" LH_PAIR_ORIGINAL
    `!us qs.
    MAP (lh_lsub (lh_actuals us)) (lh_formals (LENGTH us)) = us /\
    MAP (lh_open_many qs o lh_inst (lh_actuals us)) (lh_vars (LENGTH qs) 0) = qs`;
  lh_check "LH_PAIR_LIFT" LH_PAIR_LIFT
    `!n s q. (!i. i < n ==> s i = q i)
     ==> !i. i < SUC n ==> lh_lift s i = lh_lift q i`;
  lh_check "LH_PAIR_TSUB" LH_PAIR_TSUB
    `!es n s q. lh_tscope n es /\ (!i. i < n ==> s i = q i)
     ==> lh_tsub s es = lh_tsub q es`;
  lh_check "LH_PAIR_UNDER" LH_PAIR_UNDER
    `!d n t s q. lh_scope (d+n) t /\ (!i. i < n ==> s i = q i) ==>
    lh_sub (ITER d lh_lift s) t = lh_sub (ITER d lh_lift q) t`;
  lh_check "LH_PAIR_FEEDS" LH_PAIR_FEEDS
    `!q v xs i. i < LENGTH xs ==>
    (lh_sub v o (lh_inst q o lh_feed lh_var xs)) i =
    lh_feed lh_var (MAP (lh_sub v o lh_inst q) xs) i`;
  lh_check "LH_PAIR_ITER" LH_PAIR_ITER
    `!d s q v.
    lh_sub (ITER d lh_lift v) o (lh_inst q o ITER d lh_lift s) =
    ITER d lh_lift (lh_sub v o (lh_inst q o s))`;
  lh_check "LH_PAIR_CTOR" LH_PAIR_CTOR
    `!ps us qs pars ls args c.
    lh_tscope (LENGTH args) (lh_fields c) /\
    ALL (lh_scope (LENGTH (lh_fields c) + LENGTH args)) (lh_results c)
    ==> lh_special_ctor ps us qs (lh_special_ctor pars ls args c) =
        lh_special_ctor ps (MAP (lh_lsub (lh_actuals us)) ls)
           (MAP (lh_open_many qs o lh_inst (lh_actuals us)) args) c`;
  lh_check "LH_PAIR_PREFIX" LH_PAIR_PREFIX
    `!e wide vs b vs0 i us qs.
    let a = EL i vs0 and t = EL b vs in
    lh_register e /\ lh_listed e (lh_owner a) /\
    (b < LENGTH wide ==> lh_listed e (lh_owner t)) /\
    lh_catalogue_prefix e wide vs b =
      lh_sub (lh_feed lh_var qs) (lh_inst (lh_actuals us) (lh_catalogue_call vs0 i))
    ==> b < LENGTH wide /\ lh_owner t = lh_owner a /\
        lh_levels t = MAP (lh_lsub (lh_actuals us)) (lh_levels a) /\
        lh_fixed_args t = MAP (lh_open_many qs o lh_inst (lh_actuals us)) (lh_fixed_args a)`;
  lh_check "LH_OWNER_BODY_SCOPE" LH_OWNER_BODY_SCOPE
    `!c e m r cap fs ps h f.
    lh_check_families e m r cap fs ps h /\ MEM f fs /\ MEM c (lh_ctors f)
    ==> lh_tscope (LENGTH (lh_pars f)) (lh_fields c) /\
        ALL (lh_scope (LENGTH (lh_fields c) + LENGTH (lh_pars f))) (lh_results c)`;
  lh_check "LH_PAIR_VIEW" LH_PAIR_VIEW
    `!e a pars ps us qs j.
    let f = lh_owner a and c = EL j (lh_ctors (lh_spec a)) in
    let g = lh_special ps (MAP (lh_lsub (lh_actuals us)) (lh_levels a))
               (MAP (lh_open_many qs o lh_inst (lh_actuals us)) (lh_fixed_args a)) f in
    lh_block_sources e /\ lh_listed e f /\ LENGTH qs = LENGTH pars /\
    (lh_original_view (LENGTH us) pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    j < LENGTH (lh_ctors (lh_spec a))
    ==> j < LENGTH (lh_ctors f) /\ j < LENGTH (lh_ctors g) /\
        lh_binders (lh_fields c) /\ EL j (lh_ctors g) = lh_special_ctor ps us qs c`;
  lh_check "LH_STACK_PARALLEL" LH_STACK_PARALLEL
    `!ds k:num->A->bool w r d u l js.
    lh_binders ds /\ lh_tscope l ds /\ ALL (lh_scope (LENGTH ds + l)) js /\
    (!i. i < l ==> d i = u i)
    ==> lh_parallel k w r d ds w r u ds
          (\y. MAP (lh_eval k w r y) js) (\y. MAP (lh_eval k w r y) js)`;
  lh_check "LH_OWNER_STACK" LH_OWNER_STACK
    `!k:num->A->bool y r e f j d u.
    lh_block_sources e /\ lh_listed e f /\ j < LENGTH (lh_ctors f) /\
    (!i. i < LENGTH (lh_pars f) ==> d i = u i)
    ==> lh_ctor_meaning k y r d (EL j (lh_ctors f)) = lh_ctor_meaning k y r u (EL j (lh_ctors f))`;
  lh_check "LH_VIEW_TAIL" LH_VIEW_TAIL
    `!k:num->A->bool y r e a m pars j d u.
    let f = lh_owner a and c = EL j (lh_ctors (lh_spec a)) in
    lh_block_sources e /\ lh_listed e f /\
    (lh_original_view m pars f a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) f) /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars f) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    j < LENGTH (lh_ctors f) /\ (!i. i < LENGTH pars ==> d i = u i)
    ==> lh_ctor_meaning k y r d c = lh_ctor_meaning k y r u c`;
  lh_check "LH_PAIR_ROW" LH_PAIR_ROW
    `!k:num->A->bool y r d u e vs0 i z j pars us qs ps wide vs b.
    let a = EL i vs0 and t = EL b vs in
    lh_block_sources e /\ lh_register e /\ lh_row_at vs0 i z j /\
    lh_listed e (lh_owner a) /\ LENGTH qs = LENGTH pars /\
    (lh_original_view (LENGTH us) pars (lh_owner a) a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) (lh_owner a)) /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars (lh_owner a)) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    (!n. n < LENGTH qs ==> lh_eval k y r d (lh_feed lh_var qs n) = u n) /\
    lh_catalogue_prefix e wide vs b =
      lh_sub (lh_feed lh_var qs) (lh_inst (lh_actuals us) (lh_catalogue_call vs0 i)) /\
    (b < LENGTH wide ==> b < LENGTH vs /\ lh_listed e (lh_owner t) /\
       lh_spec t = lh_special ps (lh_levels t) (lh_fixed_args t) (lh_owner t))
    ==> b < LENGTH wide /\ lh_owner t = lh_owner a /\
        lh_levels t = MAP (lh_lsub (lh_actuals us)) (lh_levels a) /\
        lh_fixed_args t = MAP (lh_open_many qs o lh_inst (lh_actuals us)) (lh_fixed_args a) /\
        ?z'. lh_row_at vs b z' j /\
            lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
            lh_ctor_meaning k y r d (lh_row_ctor vs z') =
            lh_ctor_meaning k y (lh_leval r o lh_actuals us) u (lh_row_ctor vs0 z)`;
  lh_check "LH_PAIR_COPY" LH_PAIR_COPY
    `!e m r cap fs ps h ks hits wide vs q roots bundles b.
    let t = EL b vs in
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_fresh e (lh_names wide) /\
    LENGTH fs <= b /\ b < LENGTH wide
    ==> b < LENGTH vs /\ lh_listed e (lh_owner t) /\
        lh_spec t = lh_special ps (lh_levels t) (lh_fixed_args t) (lh_owner t)`;
  lh_check "LH_PAIR_WRITTEN" LH_PAIR_WRITTEN
    `!k:num->A->bool y r d u e vs0 z pars us qs ps wide vs b C0 C p ys.
    let i = FST p and j = lh_row_tag vs0 z in
    let a = EL i vs0 and t = EL b vs in
    lh_block_sources e /\ lh_register e /\ z IN lh_row_range vs0 /\
    lh_listed e (lh_owner a) /\ LENGTH qs = LENGTH pars /\
    (lh_original_view (LENGTH us) pars (lh_owner a) a \/
     lh_spec a = lh_special pars (lh_levels a) (lh_fixed_args a) (lh_owner a)) /\
    LENGTH (lh_fixed_args a) = LENGTH (lh_pars (lh_owner a)) /\
    ALL (lh_scope (LENGTH pars)) (lh_fixed_args a) /\
    (!n. n < LENGTH qs ==> lh_eval k y r d (lh_feed lh_var qs n) = u n) /\
    lh_catalogue_prefix e wide vs b =
      lh_sub (lh_feed lh_var qs) (lh_inst (lh_actuals us) (lh_catalogue_call vs0 i)) /\
    (b < LENGTH wide ==> b < LENGTH vs /\ lh_listed e (lh_owner t) /\
       lh_spec t = lh_special ps (lh_levels t) (lh_fixed_args t) (lh_owner t)) /\
    C0 p z ys /\
    (C0 p z ys ==> i = lh_row_index vs0 z /\
      SND (lh_ctor_meaning k y (lh_leval r o lh_actuals us) u (lh_row_ctor vs0 z)) (SND p) ys) /\
    (!z' p' xs. z' IN lh_row_range vs /\ FST p' = lh_row_index vs z' /\
       SND (lh_ctor_meaning k y r d (lh_row_ctor vs z')) (SND p') xs ==> C p' z' xs)
    ==> b < LENGTH wide /\ lh_row_at vs0 i z j /\
        ?z'. z' IN lh_row_range vs /\ lh_row_at vs b z' j /\
            lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
            C (b,SND p) z' ys`;;
