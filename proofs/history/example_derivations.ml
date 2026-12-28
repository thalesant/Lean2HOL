(* Build finite derivations for the monomorphic example. Normalize the
   administrative operations only. Do not normalize object-language beta
   redexes or replace a universe expression in a judgment by its value. *)
let lh_example_steps =
 [ARITH_RULE `1 = SUC 0`; ARITH_RULE `2 = SUC(SUC 0)`;
  ARITH_RULE `3 = SUC(SUC(SUC 0))`; ADD_CLAUSES; SUB_SUC; SUB_0;
  LH_EXT; LH_EMAP; LH_WEAKEN; LH_RENAME; LH_RUP; LH_PLUG; LH_SUB;
  LH_LIFT_CLAUSES; LH_PUSH; LH_INST; LH_MAP_LEVELS; LH_LSUB; MAP;
  APPEND; REVERSE; LENGTH; EL; HD; TL];;

let lh_example_reduce = REWRITE_CONV lh_example_steps;;

let lh_example_side =
  REWRITE_TAC ([LH_LEVAL; LH_LEQUIV; LH_LLE; LH_IMAX; MAX; LH_SORT_GUARD;
    LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS; LH_LSCOPE; LH_LVARS; LH_COLLECT;
    set_of_list; IMAGE_CLAUSES; UNIONS_0; UNION_EMPTY; NOT_IN_EMPTY;
    LH_ARGUMENTS; LH_INSTANCE_OK; ALL; ALL2; MEM; LT_SUC; LT_0; CONJUNCT1 LT;
    LE_SUC; LE_0; ARITH_RULE `~(SUC i <= 0)`; NOT_SUC; SUC_INJ] @ lh_example_steps);;

let lh_example_signature e c =
  let sig_for_c tm =
    match strip_comb tm with
    | Const("lh_sig",_),[d;n;t] -> d = c && n = `0`
    | _ -> false in
  rand (find sig_for_c (dest_list e));;

let lh_example_decl t =
  GEN_REWRITE_TAC I [LH_DECL] THEN CONJ_TAC THENL
   [lh_example_side;
    MAP_EVERY EXISTS_TAC [`0`;t] THEN lh_example_side];;

(* Each recursive call returns a theorem, cached within one environment.
   The premise list of an inference contains exactly the supplied proofs.
   The kernel checks all witnesses, scopes, ceilings and local lookups. *)
let lh_example_deriver p =
  let e = hd (snd (strip_comb p)) in
  let cache = Hashtbl.create 64 in
  let app f xs = list_mk_comb(f,xs) in
  let norm = rand o concl o lh_example_reduce in
  let ext g a = norm (app `lh_ext` [g;a]) in
  let ty = rand o rand o concl in
  let level th = rand (ty th) in
  let sort u = mk_comb(`lh_sort_tm`,u) in
  let goal z = mk_comb(p,z) in
  let support ths = mk_list(map (rand o concl) ths,`:lh_goal`) in
  let premises ths = REWRITE_TAC(ALL::ths) in
  let form th = REWRITE_TAC[LH_FORM;LH_TYPE_EQ] THEN
    EXISTS_TAC(level th) THEN lh_example_side in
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
         [lh_example_side; form ta; lh_example_side]) in
    Hashtbl.add cache z th; th
  and eq g x y t deps branch witnesses finish =
    let ths = ctx g :: deps in
    let z = goal (app `lh_eq` [g;x;y;t]) in
    prove(z,MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC(support ths) THEN
      REPEAT CONJ_TAC THENL
       [premises ths; REWRITE_TAC[MEM]; lh_example_side;
        GEN_REWRITE_TAC I [LH_EQUATION] THEN DISJ1_TAC THEN
        GEN_REWRITE_TAC I [LH_CORE] THEN REPLICATE_TAC branch DISJ2_TAC THEN
        DISJ1_TAC THEN MAP_EVERY EXISTS_TAC witnesses THEN finish])
  and infer g x =
    let key = mk_pair(g,x) in
    try Hashtbl.find cache key with Not_found ->
    let th = match strip_comb x with
    | Const("lh_var",_),[i] ->
        let entry = norm (app `lh_emap`
          [mk_comb(`lh_weaken`,mk_comb(`SUC`,i));
           app `EL:num->lh_entry list->lh_entry` [i;mk_comb(`REVERSE:lh_entry list->lh_entry list`,g)]]) in
        eq g x x (rand entry) [] 0 [i]
          (REWRITE_TAC[LH_LOCAL] THEN lh_example_side)
    | Const("lh_sort_tm",_),[u] -> sorts g u u
    | Const("lh_const_tm",_),[c;us] ->
        let t = lh_example_signature e c in
        eq g x x t [] 2 [c;us;us]
          (REPEAT CONJ_TAC THENL [REFL_TAC;REFL_TAC;lh_example_decl t;
            REWRITE_TAC[ALL2]; EXISTS_TAC t THEN lh_example_decl t])
    | Const("lh_pi_tm",_),[a;b] ->
        let ta = infer g a and tb = infer (ext g a) b in
        let u = level ta and v = level tb in
        eq g x x (sort (app `lh_imax_expr` [u;v])) [ta;tb] 3 [a;a;b;b;u;v]
          lh_example_side
    | Const("lh_apply",_),[f;x0] ->
        let tf = infer g f in
        let a,b = rand(rator(ty tf)),rand(ty tf) in
        let ta = infer g a and tb = infer (ext g a) b and tx = check g x0 a in
        eq g x x (norm (app `lh_plug` [x0;b])) [ta;tb;tf;tx] 5 [a;b;f;f;x0;x0]
          (CONJ_TAC THENL [GEN_REWRITE_TAC I [LH_PI_PREM] THEN
            CONJ_TAC THENL [form ta;form tb]; lh_example_side])
    | _ -> failwith "lh_example_deriver: unsupported syntax" in
    Hashtbl.add cache key th; th
  and sorts g u v =
    eq g (sort u) (sort v) (sort (mk_comb(`lh_succ`,u))) [] 1 [u;v] lh_example_side
  and check g x t =
    let th = infer g x in
    if ty th = t then th else
    (* The example needs conversion only between equivalent sorts. *)
    let cv = sorts g (rand(ty th)) (rand t) in
    eq g x x t [th;cv] 7 [ty th]
      (CONJ_TAC THENL [lh_example_side; form cv]) in
  ctx,infer,check;;

let lh_example_goals =
  let derivations = Hashtbl.create 4 in
  let get p =
    try Hashtbl.find derivations p with Not_found ->
    let v = lh_example_deriver p in Hashtbl.add derivations p v; v in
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
         CONJ_TAC THENL [lh_example_side; ACCEPT_TAC th]) gl
    | _ -> failwith "expected a context, typing or formation goal" in
  REPEAT CONJ_TAC THEN solve;;
