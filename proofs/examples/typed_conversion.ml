let LH_ZA_ADD_TY = new_definition
 `lh_za_add_ty = lh_arr_tm (lh_const_tm 0 [])
      (lh_arr_tm (lh_const_tm 0 []) (lh_const_tm 0 []))`;;

(* Generate both endpoints of each conversion. Head reduction is used
   only to choose the next source rule and never rewrites an object term
   without a proof. Cache inference at the full local context and term. *)
let lh_za_compiler p env arithmetic =
  let e = rand(concl env) in
  let decl (n,a) =
    GEN_REWRITE_TAC I [LH_DECL] THEN CONJ_TAC THENL
     [REWRITE_TAC[env] THEN lh_za_side;
      MAP_EVERY EXISTS_TAC [n;a] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[env;MEM];lh_za_side;REWRITE_TAC ([LH_ZA_ADD_TY; LH_ARR_TM] @ lh_za_ir)]] in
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
  and equation g x y t deps finish =
    let ths = ctx g :: deps in
    let z = goal (app `lh_eq` [g;x;y;t]) in
    prove(z,MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC(support ths) THEN
      REPEAT CONJ_TAC THENL
       [premises ths; REWRITE_TAC[MEM]; lh_za_side;
        GEN_REWRITE_TAC I [LH_EQUATION] THEN finish])
  and eq g x y t deps branch witnesses finish =
    equation g x y t deps (DISJ1_TAC THEN
        GEN_REWRITE_TAC I [LH_CORE] THEN REPLICATE_TAC branch DISJ2_TAC THEN
        DISJ1_TAC THEN MAP_EVERY EXISTS_TAC witnesses THEN finish)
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
        let t = rand(concl(REWRITE_CONV ([LH_ZA_ADD_TY; LH_ARR_TM] @ lh_za_ir)
          (app `lh_inst` [mk_comb(`lh_actuals`,us);snd sg]))) in
        eq g x x t [] 2 [c;us;us]
          (REPEAT CONJ_TAC THENL [REFL_TAC;REFL_TAC;decl sg;
            lh_za_side; EXISTS_TAC t THEN decl sg])
    | Const("lh_pi_tm",_),[a;b] -> product g x x a a b b
    | Const("lh_apply",_),[f;v] -> apply_eq g x x f f v v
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
  and convert g th t =
    if ty th = t then th else
    let cv = compare_at g (ty th) t in
    let args = snd(strip_comb(rand(concl th))) in
    eq g (el 1 args) (el 2 args) t [th;cv] 7 [ty th]
      (CONJ_TAC THENL [lh_za_side; form cv])
  and product g x y a c b d =
    let ta = compare_at g a c and tb = compare_at (ext g a) b d in
    let u = level ta and v = level tb in
    eq g x y (sort(app `lh_imax_expr` [u;v])) [ta;tb] 3 [a;c;b;d;u;v] lh_za_side
  and as_function g th =
    if fst(strip_comb(ty th)) = `lh_pi_tm` then th else
    let red = step g (ty th) in
    as_function g (convert g th (rand(rator(rand(concl red)))))
  and apply_eq g x y f h u v =
    let tf = as_function g (compare_at g f h) in
    let a,b = rand(rator(ty tf)),rand(ty tf) in
    let ta = infer g a and tb = infer (ext g a) b and tx = convert g (compare_at g u v) a in
    eq g x y (norm (app `lh_plug` [u;b])) [ta;tb;tf;tx] 5 [a;b;f;h;u;v]
      (CONJ_TAC THENL [GEN_REWRITE_TAC I [LH_PI_PREM] THEN
        CONJ_TAC THENL [form ta;form tb]; lh_za_side])
  and step g x =
    match strip_comb x with
    | Const("lh_apply",_),[f;v] ->
       (match strip_comb f with
        | Const("lh_lam_tm",_),[a;b] ->
            let ta = infer g a and tb = infer (ext g a) b in
            let d = ty tb in
            let td = infer (ext g a) d and tv = convert g (infer g v) a in
            let plug t = norm(app `lh_plug` [v;t]) in
            equation g x (plug b) (plug d) [ta;tb;td;tv]
              (REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN
               REWRITE_TAC[LH_PRINCIPAL] THEN DISJ1_TAC THEN
               GEN_REWRITE_TAC I [LH_UNFOLD] THEN DISJ2_TAC THEN DISJ1_TAC THEN
               MAP_EVERY EXISTS_TAC [a;b;v;d] THEN CONJ_TAC THENL
                [GEN_REWRITE_TAC I [LH_PI_PREM] THEN CONJ_TAC THENL [form ta; form td];
                 REWRITE_TAC[LH_HAS] THEN lh_za_side])
        | _ ->
            try arithmetic infer equation g x with Not_found ->
            let fh = step g f in
            let h = rand(rator(rand(concl fh))) in
            apply_eq g x (app `lh_apply` [h;v]) f h v v)
    | _ -> raise Not_found
  and compare_at g x y =
    if x = y then infer g x else
    let trans a b = MATCH_MP LH_EQ_TRANS (CONJ a (convert g b (ty a))) in
    let sym = MATCH_MP LH_EQ_SYM in
    let rhs th = rand(rator(rand(concl th))) in
    match strip_comb x,strip_comb y with
    | (Const("lh_sort_tm",_),[u]),(Const("lh_sort_tm",_),[v]) -> sorts g u v
    | (Const("lh_pi_tm",_),[a;b]),(Const("lh_pi_tm",_),[c;d]) -> product g x y a c b d
    | _ ->
       (try let th = step g x in
            if rhs th = y then th else trans th (compare_at g (rhs th) y)
        with Not_found ->
        try let th = step g y in
            if rhs th = x then sym th else trans (compare_at g x (rhs th)) (sym th)
        with Not_found ->
        match strip_comb x,strip_comb y with
        | (Const("lh_apply",_),[f;u]),(Const("lh_apply",_),[h;v]) -> apply_eq g x y f h u v
        | _ -> failwith("Cannot compare " ^ string_of_term x ^ " and " ^ string_of_term y)) in
  fun g x t -> convert g (infer g x) t;;
