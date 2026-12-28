(* Extend the finite proof generator of history/example_derivations.ml.
   Only administrative operations reduce in ML. Every returned judgment
   is a kernel theorem built from the source rules. *)
let lh_za_steps =
  [num_CONV `4`;num_CONV `5`;num_CONV `6`;num_CONV `7`;
   LH_ACTUALS; LT_SUC; LT_0; CONJUNCT1 LT; LH_CALL; LH_APPS] @ lh_example_steps;;

let lh_za_norm = rand o concl o REWRITE_CONV lh_za_steps;;

let lh_za_side =
  REWRITE_TAC ([LH_LEVAL; LH_LEQUIV; LH_LLE; LH_IMAX; MAX; LH_SORT_GUARD;
    LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS; LH_LSCOPE; LH_LVARS; LH_COLLECT;
    set_of_list; IMAGE_CLAUSES; UNIONS_INSERT; UNIONS_0; UNION_EMPTY; NOT_IN_EMPTY; IN_SING;
    IN_UNION; FORALL_UNWIND_THM1; FORALL_UNWIND_THM2;
    LH_ARGUMENTS; LH_INSTANCE_OK; ALL; ALL2; MEM; LE_SUC; LE_0;
    ARITH_RULE `~(SUC i <= 0)`; NOT_SUC; SUC_INJ] @ lh_za_steps) THEN
  W(fun (_,w) -> failwith ("Unchecked side condition " ^ string_of_term w));;

let lh_za_signature e c =
  let signature tm =
    match strip_comb tm with
    | Const("lh_sig",_),[d;n;t] -> d = c
    | _ -> false in
  let t = find signature (dest_list e) in rand(rator t),rand t;;

let lh_za_decl (n,t) =
  GEN_REWRITE_TAC I [LH_DECL] THEN CONJ_TAC THENL
   [lh_za_side; MAP_EVERY EXISTS_TAC [n;t] THEN lh_za_side];;

let lh_za_deriver p =
  let e = hd (snd (strip_comb p)) in
  let cache = Hashtbl.create 64 in
  let app f xs = list_mk_comb(f,xs) in
  let norm = lh_za_norm in
  let ext g a = norm (app `lh_ext` [g;a]) in
  let ty = rand o rand o concl in
  let level th = rand (ty th) in
  let sort u = mk_comb(`lh_sort_tm`,u) in
  let goal z = mk_comb(p,z) in
  let support ths = mk_list(map (rand o concl) ths,`:lh_goal`) in
  let premises ths = REWRITE_TAC(ALL::ths) in
  let form th = REWRITE_TAC[LH_FORM;LH_TYPE_EQ] THEN
    EXISTS_TAC(level th) THEN lh_za_side in
  let rec ctx g =
    let z = goal (mk_comb(`lh_ctx`,g)) in
    try Hashtbl.find cache z with Not_found ->
    let th =
      if dest_list g = [] then prove(z,MATCH_ACCEPT_TAC LH_EMPTY_CTX) else
      let entries = rev(dest_list g) in
      let a = rand(hd entries) and h = mk_list(rev(tl entries),`:lh_entry`) in
      let ta = infer h a in
      let ths = [ctx h;ta] in
      prove(z,MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC(support ths) THEN
        CONJ_TAC THENL [premises ths; ALL_TAC] THEN
        GEN_REWRITE_TAC I [LH_RULE] THEN DISJ1_TAC THEN
        GEN_REWRITE_TAC I [LH_CONTEXT_RULE] THEN DISJ2_TAC THEN DISJ1_TAC THEN
        MAP_EVERY EXISTS_TAC [h;a] THEN REPEAT CONJ_TAC THENL
         [lh_za_side; form ta; lh_za_side]) in
    Hashtbl.add cache z th; th
  and eq g x y t deps branch witnesses finish =
    let ths = ctx g :: deps in
    let z = goal (app `lh_eq` [g;x;y;t]) in
    prove(z,MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC(support ths) THEN
      REPEAT CONJ_TAC THENL
       [premises ths; REWRITE_TAC[MEM]; lh_za_side;
        GEN_REWRITE_TAC I [LH_EQUATION] THEN DISJ1_TAC THEN
        GEN_REWRITE_TAC I [LH_CORE] THEN REPLICATE_TAC branch DISJ2_TAC THEN
        DISJ1_TAC THEN MAP_EVERY EXISTS_TAC witnesses THEN finish])
  and infer g x =
    let key = mk_pair(g,x) in
    try Hashtbl.find cache key with Not_found ->
    let th = try match strip_comb x with
    | Const("lh_var",_),[i] ->
        let entry = norm (app `lh_emap`
          [mk_comb(`lh_weaken`,mk_comb(`SUC`,i));
           app `EL:num->lh_entry list->lh_entry` [i;mk_comb(`REVERSE:lh_entry list->lh_entry list`,g)]]) in
        eq g x x (rand entry) [] 0 [i]
          (REWRITE_TAC[LH_LOCAL] THEN lh_za_side)
    | Const("lh_sort_tm",_),[u] -> sorts g u u
    | Const("lh_const_tm",_),[c;us] ->
        let sg = lh_za_signature e c in
        let t = norm(app `lh_inst` [mk_comb(`lh_actuals`,us);snd sg]) in
        eq g x x t [] 2 [c;us;us]
          (REPEAT CONJ_TAC THENL [REFL_TAC;REFL_TAC;lh_za_decl sg;
            lh_za_side; EXISTS_TAC t THEN lh_za_decl sg])
    | Const("lh_pi_tm",_),[a;b] ->
        let ta = infer g a and tb = infer (ext g a) b in
        let u = level ta and v = level tb in
        eq g x x (sort (app `lh_imax_expr` [u;v])) [ta;tb] 3 [a;a;b;b;u;v]
          lh_za_side
    | Const("lh_apply",_),[f;x0] ->
        let tf = infer g f in
        let a,b = rand(rator(ty tf)),rand(ty tf) in
        let ta = infer g a and tb = infer (ext g a) b and tx = check g x0 a in
        eq g x x (norm (app `lh_plug` [x0;b])) [ta;tb;tf;tx] 5 [a;b;f;f;x0;x0]
          (CONJ_TAC THENL [GEN_REWRITE_TAC I [LH_PI_PREM] THEN
            CONJ_TAC THENL [form ta;form tb]; lh_za_side])
    | Const("lh_lam_tm",_),[a;u] ->
        let ta = infer g a and tu = infer (ext g a) u in
        let b = ty tu in
        let tb = infer (ext g a) b in
        eq g x x (app `lh_pi_tm` [a;b]) [ta;tb;tu] 4 [a;a;b;u;u]
          (REPEAT CONJ_TAC THENL [form ta;form tb;lh_za_side;REFL_TAC;REFL_TAC;REFL_TAC])
    | _ -> failwith ("Unsupported term " ^ string_of_term x) with Failure msg ->
        failwith (msg ^ "\n inferring " ^ string_of_term x) in
    Hashtbl.add cache key th; th
  and sorts g u v =
    eq g (sort u) (sort v) (sort (mk_comb(`lh_succ`,u))) [] 1 [u;v] lh_za_side
  and check g x t =
    let th = infer g x in
    if ty th = t then th else
    if fst(strip_comb (ty th)) <> `lh_sort_tm` || fst(strip_comb t) <> `lh_sort_tm`
    then failwith("Conversion needed: " ^ string_of_term (ty th) ^ " to " ^ string_of_term t) else
    let cv = sorts g (rand(ty th)) (rand t) in
    eq g x x t [th;cv] 7 [ty th]
      (CONJ_TAC THENL [lh_za_side; form cv]) in
  ctx,infer,check;;

let lh_za_get =
  let derivations = Hashtbl.create 4 in
  let get p =
    try Hashtbl.find derivations p with Not_found ->
    let v = lh_za_deriver p in Hashtbl.add derivations p v; v in get;;

let lh_za_goals =
  let get = lh_za_get in
  let solve (_,w as gl) =
    let result th = ACCEPT_TAC th gl in
    match strip_comb w with
    | Const("lh_derives",_),_ ->
        let ctx,_,check = get (rator w) in
        (match strip_comb (rand w) with
         | Const("lh_ctx",_),[g] -> result (ctx g)
         | Const("lh_eq",_),[g;x;y;t] when x = y -> result (check g x t)
         | _ -> failwith "expected a reflexive typing judgment")
    | Const("lh_form",_),[_;_;p;g;x]
    | Const("lh_type_eq",_),[_;_;p;g;x;_] ->
        let _,infer,_ = get p in
        let th = infer g x in
        (REWRITE_TAC[LH_FORM; LH_TYPE_EQ] THEN
         EXISTS_TAC(rand(rand(rand(concl th)))) THEN
         CONJ_TAC THENL [lh_za_side; ACCEPT_TAC th]) gl
    | _ -> failwith "expected a context, typing or formation goal" in
  REPEAT CONJ_TAC THEN solve;;

let lh_za_prefix (_,w as gl) =
  let _,args = strip_comb w in
  let e,_,_,_,p,g,c,us,xs,_ = match args with
   | [e;m;r;cap;p;g;c;us;xs;b] -> e,m,r,cap,p,g,c,us,xs,b
   | _ -> failwith "Prefix expected" in
  let sg = lh_za_signature e c in
  let inst = lh_za_norm (list_mk_comb(`lh_inst`,[mk_comb(`lh_actuals`,us);snd sg])) in
  let rec spine t = function
   | [] -> REWRITE_TAC[LH_SPINE; LH_HAS] THEN lh_za_goals
   | x::xs ->
       let a,b = rand(rator t),rand t in
       GEN_REWRITE_TAC I [LH_SPINE] THEN MAP_EVERY EXISTS_TAC [a;b] THEN
       REWRITE_TAC ([LH_PI_PREM; LH_HAS] @ lh_za_steps) THEN
       REPEAT CONJ_TAC THEN
       FIRST [lh_za_goals; spine (lh_za_norm(list_mk_comb(`lh_plug`,[x;b]))) xs] in
  (GEN_REWRITE_TAC I [LH_PREFIX] THEN EXISTS_TAC inst THEN
   CONJ_TAC THENL [lh_za_decl sg; spine inst (dest_list xs)]) gl;;

let lh_za_finish =
  REPEAT CONJ_TAC THEN FIRST [lh_za_goals; lh_za_prefix];;

let lh_za_rules =
  [LH_IDENTITY_FAMILY; LH_ALIGN_IDENTICAL; CONJUNCT1 LH_ALIGN;
   LH_PUBLISH; LH_STORED_SIGS; LH_PEER_NAMES; LH_RUP_ID;
   LH_RENAME_ID; LH_LIFT_CLAUSES; LH_ACTUALS; LH_LEVAL; LH_LSUB;
   LH_LEQUIV; LH_LLE; LH_LSCOPE; LH_LVARS; IN_SING; NOT_IN_EMPTY;
   LT_SUC; LT_0; CONJUNCT1 LT; NOT_SUC; SUC_INJ; LE_SUC; LE_0;
   NOT_CONS_NIL; CONS_11; LH_ENTRY_INJ; distinctness "lh_item"; injectivity "lh_item";
   MEM; PAIRWISE; LH_FRESH; APPEND_NIL] @ lh_za_steps @ lh_nat_rules;;
