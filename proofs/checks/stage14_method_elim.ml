(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_CLASS_PATH; LH_CLASS_PATH_CONS; LH_N2_PATH;
     LH_PARALLEL_PATH; LH_TREN_PATH; LH_PATH_ELIM;
     LH_PATH_APPEND; LH_NUMBERED_PATH; LH_PATH_PAIR;
     LH_METHOD_ELIM] in
  if List.length results <> 10 || List.length (List.sort_uniq compare results) <> 10
  then failwith "stage 14 method_elim inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 method_elim result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_CLASS_PATH_CONS" LH_CLASS_PATH_CONS
    `!k:num->A->bool w r d a es i js.
    lh_class_path k w r d (CONS (lh_assume a) es) (CONS i js) <=>
    lh_eval k w r d a IN lh_class k i /\
    (!x. x IN lh_el k (lh_eval k w r d a)
         ==> lh_class_path k w r (lh_push x d) es js)`;
  lh_check "LH_N2_PATH" LH_N2_PATH
    `!es k:num->A->bool w e m r cap g.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es
    ==> ?is. !d. lh_fits k w r g d ==> lh_class_path k w r d es is`;
  lh_check "LH_PARALLEL_PATH" LH_PARALLEL_PATH
    `!es k:num->A->bool w r d y rho q zs f:(num->A)->B g is.
    lh_parallel k w r d es y rho q zs f g /\ lh_class_path k w r d es is
    ==> lh_class_path k y rho q zs is`;
  lh_check "LH_TREN_PATH" LH_TREN_PATH
    `!es k:num->A->bool w r d u is.
    lh_class_path k w r (d o u) es is
    ==> lh_class_path k w r d (lh_tren u es) is`;
  lh_check "LH_PATH_ELIM" LH_PATH_ELIM
    `!es k:num->A->bool y rho d is z j.
    oc_sizes k /\ lh_class_path k y rho d es is /\
    (!xs u. lh_walk_fields k y rho d es xs u ==> lh_eval k y rho u z IN lh_class k j)
    ==> lh_eval k y rho d (lh_close es z) IN lh_class k (ITLIST lh_imax is j) /\
        !xs u v. lh_walk_fields k y rho d es xs u /\
                 v IN lh_el k (lh_eval k y rho d (lh_close es z))
                 ==> lh_run_args k v xs IN lh_el k (lh_eval k y rho u z)`;
  lh_check "LH_PATH_APPEND" LH_PATH_APPEND
    `!es k:num->A->bool y rho d is ts js.
    lh_class_path k y rho d es is /\
    (!xs u. lh_walk_fields k y rho d es xs u ==> lh_class_path k y rho u ts js)
    ==> lh_class_path k y rho d (APPEND es ts) (APPEND is js)`;
  lh_check "LH_NUMBERED_PATH" LH_NUMBERED_PATH
    `!n k:num->A->bool y rho d ts j.
    (!l xs. l < n /\ LENGTH xs = l ==>
       lh_eval k y rho (lh_row_values d xs) (ts l) IN lh_class k (j l))
    ==> lh_class_path k y rho d (list_of_seq (\l. lh_assume (ts l)) n)
                                (list_of_seq j n)`;
  lh_check "LH_PATH_PAIR" LH_PATH_PAIR
    `!k:num->A->bool y rho d es is ts js z j.
    oc_sizes k /\ lh_class_path k y rho d es is /\
    (!xs u. lh_walk_fields k y rho d es xs u ==>
       lh_class_path k y rho u ts js /\
       (!ys p. lh_walk_fields k y rho u ts ys p ==> lh_eval k y rho p z IN lh_class k j))
    ==> !xs u ys p v. lh_walk_fields k y rho d es xs u /\
        lh_walk_fields k y rho u ts ys p /\
        v IN lh_el k (lh_eval k y rho d (lh_close es (lh_close ts z)))
        ==> lh_run_args k (lh_run_args k v xs) ys IN lh_el k (lh_eval k y rho p z)`;
  lh_check "LH_METHOD_ELIM" LH_METHOD_ELIM
    `!k:num->A->bool y rho d vs z ls is level j.
    let w = LENGTH ls and es = lh_fields (lh_row_ctor vs z) and ss = lh_row_shapes vs z in
    let cs = lh_children ss in
    let t = \l. lh_ih w (LENGTH ss + l) (EL l cs) (EL (EL l cs) ss) in
    let ts = list_of_seq (\l. lh_assume (t l)) (LENGTH cs) in
    let a = lh_method_result vs z w (LENGTH cs) in
    oc_sizes k /\ LENGTH vs + z = w /\ lh_class_path k y rho d es is /\
    (!ys. lh_walk_fields k y rho d es ys (lh_row_values d ys) ==>
       let q = lh_row_values d (APPEND ls ys) in
       (!l ih. l < LENGTH cs /\ LENGTH ih = l ==>
          lh_eval k y rho (lh_row_values q ih) (t l) IN lh_class k (level l)) /\
       (!ih. LENGTH ih = LENGTH cs ==>
          lh_eval k y rho (lh_row_values q ih) a IN lh_class k j))
    ==> !ys ih v.
        let q = lh_row_values d (APPEND ls ys) in
        lh_walk_fields k y rho d es ys (lh_row_values d ys) /\
        lh_walk_fields k y rho q ts ih (lh_row_values q ih) /\
        v IN lh_el k (lh_eval k y rho (lh_row_values d ls) (lh_method vs z))
        ==> lh_run_args k (lh_run_args k v ys) ih IN
            lh_el k (lh_eval k y rho (lh_row_values q ih) a)`;;
