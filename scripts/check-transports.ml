(* Run after check-paper.ml. Positive elimination into Sort 1.
   Box X has constructor pack. Tree has constructors leaf and node.
   The ordinary field of pack becomes a child in the nested row. *)
let dt_level = `lh_succ lh_zero`;;
let dt_box = nh_families [`lh_sort_tm (lh_succ lh_zero)`] dt_level
  [0,[1,[nh_v 0]]];;
let dt_tree = nh_families [] dt_level
  [3,[4,[];5,[nh_call 0 [nh_call 3 []]]]];;
let dt_first = nh_build_at dt_level nh_empty dt_box [] [2];;
let dt_second = nh_build_at dt_level (nh_next dt_first) dt_tree
  [nh_key dt_box [nh_call 3 []],6] [8;9];;
let dt_env = nh_next dt_second;;
let dt_history = nh_history [nh_step dt_first; nh_step dt_second];;

(* Congruence, conversion and beta on the actual source syntax. *)
let dt_lam_rule = nh_schema 4
  [`a:lh_term`;`b:lh_term`;`x:lh_term`;`u:lh_level`;`v:lh_level`]
  `lh_lam_tm a x` `lh_lam_tm a x` `lh_pi_tm a b`
  [`lh_eq g a a (lh_sort_tm u)`;`lh_eq (lh_ext g a) b b (lh_sort_tm v)`;
   `lh_eq (lh_ext g a) x x b`]
  `lh_leval r u <= cap /\ lh_leval r v <= cap`
  [`a:lh_term`;`a:lh_term`;`b:lh_term`;`x:lh_term`;`x:lh_term`]
  (REWRITE_TAC[MEM] THEN CONJ_TAC THENL [nh_form_tac `u:lh_level`;nh_form_tac `v:lh_level`]);;
let dt_product = nh_schema 3
  [`a:lh_term`;`a':lh_term`;`b:lh_term`;`b':lh_term`;`u:lh_level`;`v:lh_level`]
  `lh_pi_tm a b` `lh_pi_tm a' b'` `lh_sort_tm (lh_imax_expr u v)`
  [`lh_eq g a a' (lh_sort_tm u)`;`lh_eq (lh_ext g a) b b' (lh_sort_tm v)`]
  `lh_leval r u <= cap /\ lh_leval r v <= cap`
  [`a:lh_term`;`a':lh_term`;`b:lh_term`;`b':lh_term`;`u:lh_level`;`v:lh_level`]
  (ASM_REWRITE_TAC[MEM]);;
let dt_convert = nh_schema 7
  [`x:lh_term`;`y:lh_term`;`a:lh_term`;`b:lh_term`;`u:lh_level`]
  `x:lh_term` `y:lh_term` `b:lh_term`
  [`lh_eq g x y a`;`lh_eq g a b (lh_sort_tm u)`]
  `lh_leval r u <= cap` [`a:lh_term`] (REWRITE_TAC[MEM] THEN nh_form_tac `u:lh_level`);;
let dt_apply_rule = nh_schema 5
  [`a:lh_term`;`b:lh_term`;`f:lh_term`;`h:lh_term`;`x:lh_term`;`u:lh_level`;`v:lh_level`]
  `lh_apply f x` `lh_apply h x` `lh_plug x b`
  [`lh_eq g a a (lh_sort_tm u)`;`lh_eq (lh_ext g a) b b (lh_sort_tm v)`;
   `lh_eq g f h (lh_pi_tm a b)`;`lh_eq g x x a`]
  `lh_leval r u <= cap /\ lh_leval r v <= cap`
  [`a:lh_term`;`b:lh_term`;`f:lh_term`;`h:lh_term`;`x:lh_term`;`x:lh_term`]
  (REWRITE_TAC[MEM;LH_PI_PREM] THEN CONJ_TAC THENL
   [nh_form_tac `u:lh_level`;nh_form_tac `v:lh_level`]);;

let dt_ty = rand o rand o concl;;
let dt_rhs = rand o rator o rand o concl;;
let dt_ext g a = nh_fn `lh_ext` [g;a];;
let dt_principal p g x y t deps tac =
  let ps = nh_list `:lh_goal` (map (rand o concl) deps) in
  prove(mk_comb(p,nh_ap `lh_eq` [g;x;y;t]),
    MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC ps THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC(ALL::deps);REWRITE_TAC[MEM];CONV_TAC nh_rw;
     GEN_REWRITE_TAC I [LH_EQUATION] THEN REPLICATE_TAC 3 DISJ2_TAC THEN
     DISJ1_TAC THEN GEN_REWRITE_TAC I [LH_PRINCIPAL] THEN tac]);;

let dt_engine p =
  let e,rc = match nh_args p with [e;_;r;cap] -> e,[r;cap] | _ -> failwith "env" in
  let cache = Nh_cache.create 512 in
  let ty = rand o rand o concl in
  let level = rand o ty in
  let ext g a = nh_fn `lh_ext` [g;a] in
  let declarations = Nh_cache.create 8 in
  let run rule args proofs =
    let v = `env:lh_item list` in
    let th = CONV_RULE nh_rw (SPECL (v::rc @ args) rule) in
    MP (INST [e,v] th) (end_itlist CONJ proofs) in
  let rec ctx g =
    try Nh_cache.find cache g with Not_found ->
    let th = match rev(dest_list g) with
    | [] -> prove(mk_comb(p,`lh_ctx []`),MATCH_ACCEPT_TAC LH_EMPTY_CTX)
    | z::zs ->
        let h = nh_entries(rev zs) and x = rand z in
        let a = infer h x in run nh_ctx_rule [h;x;level a] [ctx h;a] in
    Nh_cache.add cache g th;th
  and sorts g u v = run nh_sort_rule [g;u;v] [ctx g]
  and infer g x =
    let key = mk_pair(g,x) in
    try Nh_cache.find cache key with Not_found ->
    let cg = ctx g in
    let th = match strip_comb x with
    | Const("lh_sort_tm",_),[u] -> sorts g u u
    | Const("lh_var",_),[i] ->
        let z = nh_fn `EL:num->lh_entry list->lh_entry` [i;nh_entries(rev(dest_list g))] in
        let a = nh_fn `lh_weaken` [mk_comb(`SUC`,i);rand z] in
        run nh_var_rule [g;i;a] [cg]
    | Const("lh_const_tm",_),[c;_] ->
        let a = lh_example_signature e c in
        let dec = try Nh_cache.find declarations c with Not_found -> let th = prove(nh_ap `lh_decl` ([e;`0`] @ rc @ [c;`[]:lh_level list`;a]),
          GEN_REWRITE_TAC I [LH_DECL] THEN CONJ_TAC THENL
            [CONV_TAC nh_rw;MAP_EVERY EXISTS_TAC [`0`;a] THEN CONV_TAC nh_rw]) in
        Nh_cache.add declarations c th;th in
        run nh_const_rule [g;c;a] [cg;dec]
    | Const("lh_pi_tm",_),[a;b] -> product g a a b b
    | Const("lh_apply",_),[f;z] -> apply g f f (infer g f) z
    | Const("lh_lam_tm",_),[a;x] ->
        let h = ext g a in
        let ta = infer g a and tx = infer h x in
        let tb = infer h (ty tx) in
        run dt_lam_rule [g;a;ty tx;x;level ta;level tb] [cg;ta;tb;tx]
    | _ -> failwith "unexpected object term" in
    Nh_cache.add cache key th; th
  and product g a c b d =
    let ta = compare g a c and tb = compare (ext g a) b d in
    run dt_product [g;a;c;b;d;level ta;level tb] [ctx g;ta;tb]
  and apply g f h tf z =
    let a = rand(rator(ty tf)) and b = rand(ty tf) in
    let ta = infer g a and tb = infer (ext g a) b in
    run dt_apply_rule [g;a;b;f;h;z;level ta;level tb] [ctx g;ta;tb;tf;convert g (infer g z) a]
  and convert g th t =
    if ty th = t then th else
    let c = compare g (ty th) t and ar = nh_args(rand(concl th)) in
    run dt_convert [g;el 1 ar;el 2 ar;ty th;t;level c] [ctx g;th;c]
  and compare g x y =
    if x=y then infer g x else
    let chain th y = if dt_rhs th = y then th else
      MATCH_MP LH_EQ_TRANS (CONJ th (convert g (compare g (dt_rhs th) y) (ty th))) in
    match strip_comb x,strip_comb y with
    | (Const("lh_pi_tm",_),[a;b]),(Const("lh_pi_tm",_),[c;d]) -> product g a c b d
    | (Const("lh_sort_tm",_),[u]),(Const("lh_sort_tm",_),[v]) -> sorts g u v
    | _ -> try chain (beta g x) y with Not_found -> MATCH_MP LH_EQ_SYM (chain (beta g y) x)
  and beta g x =
    match strip_comb x with
    | Const("lh_apply",_),[f;z] ->
        (match strip_comb f with
        | Const("lh_lam_tm",_),[a;b] ->
          let h = ext g a in
          let ta = infer g a and tb = infer h b in
          let d = ty tb in let td = infer h d in
          let plug v = nh_fn `lh_plug` [z;v] in
          dt_principal p g x (plug b) (plug d) [ctx g;ta;td;convert g (infer g z) a;tb]
            (DISJ1_TAC THEN GEN_REWRITE_TAC I [LH_UNFOLD] THEN DISJ2_TAC THEN DISJ1_TAC THEN
             MAP_EVERY EXISTS_TAC [a;b;z;d] THEN CONJ_TAC THENL
             [GEN_REWRITE_TAC I [LH_PI_PREM] THEN CONJ_TAC THENL
               [nh_form_tac(level ta);nh_form_tac(level td)] THEN CONV_TAC nh_rw;
              REWRITE_TAC[LH_HAS] THEN CONV_TAC nh_rw])
        | _ -> let th = beta g f in apply g f (dt_rhs th) th z)
    | _ -> raise Not_found in
  ctx,infer,convert,compare;;

let dt_derive = nh_ap `lh_derives` [dt_env;`0`;nh_r;nh_num 3];;
let dt_ctx,dt_infer,dt_cast,dt_equal = dt_engine dt_derive;;
let dt_prop = `lh_sort_tm lh_zero`;;
let dt_false = `lh_pi_tm (lh_sort_tm lh_zero) (lh_var 0)`;;
let dt_neg x = nh_ap `lh_pi_tm` [x;dt_false];;
let dt_tree_ty = nh_call 3 [];;
let dt_box_ty = nh_call 0 [dt_tree_ty];;
let dt_lam a b = nh_ap `lh_lam_tm` [a;b];;
let dt_methods =
  [dt_lam dt_tree_ty dt_prop; dt_lam dt_box_ty dt_prop; dt_false;
   dt_lam dt_box_ty (dt_lam dt_prop (dt_neg (nh_v 0)));
   dt_lam dt_tree_ty (dt_lam dt_prop (nh_v 0))];;
let dt_rec i x = nh_call i (dt_methods @ [x]);;

(* Build the complete typed spines, including every formation premise.
   The iota proof below uses the published row, not an assumed equation. *)
let dt_args = `[]:lh_level list`;;
let dt_spine g c xs =
  let rec visit f xs =
    let tf = dt_infer g f in
    match xs with
    | [] -> [tf]
    | x::rest ->
        let a = rand(rator(dt_ty tf)) and b = rand(dt_ty tf) in
        [tf; dt_infer g a; dt_infer (dt_ext g a) b;dt_cast g (dt_infer g x) a]
        @ visit (nh_ap `lh_apply` [f;x]) rest in
  visit (nh_call c []) xs;;
let dt_row_rw = nh_conv ([injectivity "lh_goal"; distinctness "lh_goal"; LH_PEER_AT; LH_ROW_AT; LH_ARG_EQ; LH_RECUR_ARGS;
   LH_PREFIX; LH_DECL; LH_MAJOR_MODE; LH_HAS; LH_ROW_SHAPES; LH_ROW_BODY;
   LH_WIDTH; LH_FORM; LH_TYPE_EQ; LH_SPINE; LH_TINST; LH_OPEN_MANY;
   ALL2; LT_0; LT_SUC; CONJUNCT1 LT] @ nh_rules);;
let dt_row k =
  let i,j,c,f,qs,fields,g,y' = match k with
  | 0 -> 0,0,4,3,[],[],nh_entries [],dt_false
  | 1 -> 0,1,5,3,[],[nh_v 0],nh_entries [nh_assume dt_box_ty],dt_neg (dt_rec 9 (nh_v 0))
  | _ -> 1,0,1,0,[dt_tree_ty],[nh_v 0],nh_entries [nh_assume dt_tree_ty],dt_rec 8 (nh_v 0) in
  let ca = qs @ fields in
  let z = nh_call c ca in
  let ra = dt_methods @ [z] in
  let x = dt_rec (8+i) z in
  let group = find (fun t -> match strip_comb t with
    | Const("lh_group",_),[_;_;_;peers;_] -> length(dest_list peers)=2
    | _ -> false) (dest_list dt_env) in
  let args = nh_args group in
  let vs = el 2 args and rows = el 4 args in
  let a = el i (dest_list vs) in
  let ctor = nh_fn `lh_row_ctor` [vs;nh_num k] in
  let y = rand(concl(dt_row_rw (nh_ap `lh_open_many` [nh_terms (dt_methods @ fields);el k (dest_list rows)]))) in
  let tx = dt_infer g x in
  let t = dt_ty tx in
  let empty = nh_terms [] in
  let deps = [dt_ctx g;tx;dt_cast g (dt_infer g y) t;dt_infer g z] @
    map (dt_infer g) qs @ dt_spine g c ca @ dt_spine g (8+i) ra in
  let witnesses = args @ [nh_num i;nh_num k;nh_num j;dt_args;empty;nh_terms dt_methods;
      empty;z;a;ctor;mk_comb(`lh_actuals`,dt_args);dt_args;nh_terms qs;nh_terms fields;
      z;nh_call f qs;nh_terms ra;nh_terms ca;nh_call f qs;t] in
  let row = dt_principal dt_derive g x y t (setify deps)
    (REPLICATE_TAC 2 DISJ2_TAC THEN DISJ1_TAC THEN GEN_REWRITE_TAC I [LH_IOTA] THEN
     MAP_EVERY EXISTS_TAC witnesses THEN CONV_TAC dt_row_rw) in
  MATCH_MP LH_EQ_TRANS (CONJ (dt_cast g row dt_prop) (dt_cast g (dt_equal g y y') dt_prop));;
let dt_rows = map dt_row [0;1;2];;

(* Interpret the actual equations. In these two unary contexts the
   free semantic value x is respectively a Box Tree and a Tree. *)
let DT_ONE = prove
 (`!k:num->A->bool w r a x d.
   lh_fits k w r [lh_assume a] (lh_push x d) <=>
   x IN lh_el k (lh_eval k w r d a)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
     `[]:lh_entry list`;`lh_assume a`;`d:num->A`;`x:A`] LH_FITS_SNOC) THEN
  REWRITE_TAC[APPEND;LH_FITS_EMPTY;LH_ENTRY_SAT]);;
let DT_EQUATION = prove
 (`!k:num->A->bool e w m r n g x y t.
   lh_interpretation k e w /\ lh_derives e m r n (lh_eq g x y t)
   ==> !d. lh_fits k w r g d ==>
       lh_eval k w r d x = lh_eval k w r d y /\
       lh_eval k w r d x IN lh_el k (lh_eval k w r d t)`,
  REWRITE_TAC[LH_INTERPRETATION] THEN MESON_TAC[]);;
let dt_k = `k:num->A->bool` and dt_w = `w:lh_symbol->A list->A`;;
let dt_assumption = nh_ap `lh_interpretation:(num->A->bool)->lh_item list->(lh_symbol->A list->A)->bool`
   [dt_k;dt_env;dt_w];;
let dt_size = `oc_sizes (k:num->A->bool)`;;
let dt_value th =
  let sem = MATCH_MP DT_EQUATION (CONJ (ASSUME dt_assumption) th) in
  let sized = ASSUME dt_size in
  let value = SPEC `lh_push (x:A) (\i:num. lh_star (k:num->A->bool))` sem in
  REWRITE_RULE[DT_ONE; LH_FITS_EMPTY;MATCH_MP LH_IMPREDICATIVE_FALSE sized;
      LH_EVAL;LH_LEVAL;MAP;LH_PUSH;MATCH_MP LH_EL_POINTS sized] value;;
let dt_leaf,dt_node,dt_pack =
  let [a;b;c] = map dt_value dt_rows in a,b,c;;
let dt_build g t = dt_value(dt_infer g t);;
let dt_leaf_in = dt_build (nh_entries []) (nh_call 4 []);;
let dt_node_in = dt_build (nh_entries[nh_assume dt_box_ty]) (nh_call 5 [nh_v 0]);;
let dt_pack_in = dt_build (nh_entries[nh_assume dt_tree_ty]) (nh_call 1 [dt_tree_ty;nh_v 0]);;

let DT_FLIP = prove
 (`!k:num->A->bool a. oc_sizes k /\ a IN lh_class k 0 ==>
   (lh_code_holds k (lh_pi k a (\x. lh_bot k)) <=> ~lh_code_holds k a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`a:A`] LH_PROP_CODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> GEN_REWRITE_TAC
    (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THEN
  REWRITE_TAC[LH_CODE_HOLDS;LH_PI;LH_COLLAPSES] THEN
  ASM_SIMP_TAC[LH_PRP_LAWS;LH_TRUTHS;IN_INSERT;LH_POINTS_DISTINCT] THEN MESON_TAC[]);;

let dt_box_result =
  let g = nh_entries [nh_assume dt_box_ty] in
  dt_value (dt_cast g (dt_infer g (dt_rec 9 (nh_v 0))) dt_prop);;

let DT_ACTION =
  let x = `x:A` in
  let to_bool = mk_comb(`lh_code_holds:(num->A->bool)->A->bool`,dt_k) in
  let row th = CONJUNCT1(UNDISCH th) in
  let node_eq = row dt_node and pack_eq = row dt_pack in
  let tree a = mk_abs(x,mk_comb(to_bool,list_mk_comb(rator a,[x]))) in
  let tree_f = tree (lhand(concl node_eq)) and box_f = tree (lhand(concl pack_eq)) in
  let node = rator(rand(lhand(concl node_eq))) and pack = rator(rand(lhand(concl pack_eq))) in
  let leaf = rand(rator(concl dt_leaf_in)) and d = rand(concl dt_leaf_in) in
  let e = rand(lhand(concl dt_node_in)) in
  let leaf_eq = AP_TERM to_bool (CONJUNCT1 dt_leaf) in
  let flip = MATCH_MP DT_FLIP (CONJ (ASSUME dt_size) (UNDISCH dt_box_result)) in
  let step = TRANS (AP_TERM to_bool node_eq) flip and same = AP_TERM to_bool pack_eq in
  let goal = `?(D:A->bool) (E:A->bool) (a:A) (n:A->A) (m:A->A) (F:A->bool) (G:A->bool). a IN D /\ ~F a /\
      (!x. x IN D ==> m x IN E /\ (G(m x) <=> F x)) /\
      (!x. x IN E ==> n x IN D /\ (F(n x) <=> ~G x))` in
  let result = prove(mk_imp(mk_conj(dt_size,dt_assumption),goal),
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [d;e;leaf;node;pack;tree_f;box_f] THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC dt_leaf_in;
      REWRITE_TAC[leaf_eq;LH_CODE_HOLDS;MATCH_MP LH_EL_POINTS (ASSUME dt_size);NOT_IN_EMPTY];
      X_GEN_TAC x THEN DISCH_TAC THEN CONJ_TAC THENL
       [ACCEPT_TAC(UNDISCH dt_pack_in);ACCEPT_TAC same];
      X_GEN_TAC x THEN DISCH_TAC THEN CONJ_TAC THENL
       [ACCEPT_TAC(UNDISCH dt_node_in);ACCEPT_TAC step]]) in
  let th = DISCH dt_assumption (MP result (CONJ (ASSUME dt_size) (ASSUME dt_assumption))) in
  let hist = SPEC `\s:lh_symbol. lh_star (k:num->A->bool)`
    (ISPEC dt_k (CONJUNCT2 dt_history)) in
  let model = CONV_RULE (LAND_CONV (nh_conv (LH_WR_RUN::nh_rules)))
      (CONJUNCT1(MP hist (ASSUME dt_size))) in
  GEN dt_k (DISCH dt_size (MP (INST [rand(concl model),dt_w] th) model));;

let DT_PARITY = prove
 (`!k:num->A->bool. oc_sizes k ==>
     ?(a:A) (step:A->A) (bit:A->bool). !j. bit (ITER j step a) <=> ODD j`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DT_ACTION) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [`d:A->bool`;`e:A->bool`;`a:A`;`n:A->A`;`m:A->A`;
                          `f:A->bool`;`g:A->bool`] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`a:A`;`(n:A->A) o (m:A->A)`;`f:A->bool`] THEN
  MATCH_MP_TAC (ISPEC `\j. ITER j ((n:A->A) o m) a IN d` (MESON[] `!P:num->bool. (!j. P j /\ Q j) ==> !j:num. Q j`)) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER;o_THM;ODD] THEN ASM_MESON_TAC[]);;

(* Install Quot.{1} and Quot.mk.{1}. No raw axiom value is used.
   Type the representative bottom : Prop under r : Prop -> Prop -> Prop. *)
let qt_params = `lh_close lh_qparams (lh_sort_tm (lh_param 0))`;;
let qt_intro = `lh_close lh_qparams (lh_arr_tm (lh_var 1)
    (lh_call 0 [lh_param 0] [lh_var 1;lh_var 0]))`;;
let qt_record k c a =
  let v = nh_num c and t = rand(concl(REWRITE_CONV ([LH_QPARAMS;LH_ARR_TM;LH_CLOSE] @ lh_za_steps) a)) in
  let one = nh_num 1 in
  mk_pair(nh_ap `lh_builtin` [k;v;one;t;`lh_postulate`],
    mk_pair(nh_list `:lh_item` [nh_ap `lh_sig` [v;one;t];nh_ap `lh_roleof` [k;v]],
      nh_list `:num->num` [`\i:num. SUC 0`]));;
let qt_list = nh_list `:lh_tx#lh_item list#(num->num)list`
 [qt_record `lh_r_quot` 0 qt_params; qt_record `lh_r_mk` 1 qt_intro];;
let qt_rw = nh_conv ([LH_WR_HISTORY; LH_WR_RUN; LH_ORDINARY_OK; LH_BODY_OK;
   LH_PUBLIC_BODY; LH_PRIM_SCHEME; LH_QUOT_SCHEME; LH_QPARAMS; LH_QAT; LH_ID_OF;
   LH_PRESENT; LH_ARR_TM; LH_CLOSE; LH_FRESH; FORALL_UNWIND_THM1; FORALL_UNWIND_THM2;
   distinctness "lh_role"; distinctness "lh_tx"] @ nh_rules);;
let qt_env = rand(concl(qt_rw(nh_ap `lh_wr_run` [nh_empty;qt_list])));;
let qt_admitted =
  prove(nh_ap `lh_wr_history` [`lh_catalog`;`3`;nh_empty;qt_list],
    CONV_TAC qt_rw THEN REPEAT CONJ_TAC THEN
    W(fun (_,w) -> if fst(strip_comb w) = `lh_form` then lh_za_goals
                    else MESON_TAC[NOT_SUC]));;
let qt_history = MP (SPEC qt_list NH_RESULT)
  (CONJ qt_admitted (prove (rand(lhand(concl(SPEC qt_list NH_RESULT))),
     REWRITE_TAC[ALL;FST;distinctness "lh_tx"])));;
let qt_domain = `lh_pi_tm (lh_sort_tm lh_zero)
                     (lh_pi_tm (lh_sort_tm lh_zero) (lh_sort_tm lh_zero))`;;
let qt_source =
  let _,infer,_ = lh_za_get(nh_ap `lh_derives` [qt_env;`0`;nh_r;nh_num 3]) in
  infer (nh_entries [nh_assume qt_domain])
    (nh_fn `lh_call` [nh_num 1;`[lh_succ lh_zero]`;nh_terms [dt_prop;nh_v 0;dt_false]]);;

let QT_COORDS = prove
 (`!k:num->A->bool. oc_sizes k ==>
    ?enc:(bool->bool->bool)->A.
      (!r. enc r IN lh_el k (lh_reltype k (lh_sort k 0))) /\
      (!r s. enc r = enc s ==> r = s)`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `a = lh_sort (k:num->A->bool) 0` THEN
  SUBGOAL_THEN `a IN lh_class (k:num->A->bool) (SUC 0)` ASSUME_TAC THENL
    [EXPAND_TAC "a" THEN ASM_SIMP_TAC[LH_SORT_CLASS];ALL_TAC] THEN
  ABBREV_TAC `enc = \r:bool->bool->bool.
      lh_lam (k:num->A->bool) a (\x. lh_lam k a (\y.
        lh_prp k (r (lh_code_holds k x) (lh_code_holds k y))))` THEN
  SUBGOAL_THEN `!r:bool->bool->bool.
      enc r IN lh_el (k:num->A->bool) (lh_reltype k a) /\
      (!x y. lh_twice k (enc r) (lh_prp k x) (lh_prp k y) = lh_prp k (r x y))`
  MP_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `lh_delivers (k:num->A->bool) (lh_imax 1 (lh_imax 1 1))
       (lh_reltype k a) (enc r)
       (lh_next_arg k a (\x. lh_next_arg k a (\y z.
         z = lh_prp k (r (lh_code_holds k x) (lh_code_holds k y)))))` MP_TAC THENL
     [EXPAND_TAC "enc" THEN REWRITE_TAC[LH_RELTYPE;LH_ARROW;ONE] THEN
      MATCH_MP_TAC LH_DELIVERS_STEP THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC LH_DELIVERS_STEP THEN ASM_REWRITE_TAC[LH_DELIVERS] THEN
      EXPAND_TAC "a" THEN ASM_SIMP_TAC[LH_EL_POINTS;LH_PRP_LAWS];
      REWRITE_TAC[LH_DELIVERS;LH_NEXT_ARG;LH_TWICE] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`lh_prp (k:num->A->bool) x`] o
        check (is_forall o concl)) THEN
      EXPAND_TAC "a" THEN ASM_SIMP_TAC[LH_EL_POINTS;LH_PRP_LAWS;LH_CODE_TRUTH]];
    DISCH_THEN(fun th ->
      EXISTS_TAC `enc:(bool->bool->bool)->A` THEN CONJ_TAC THENL
       [MESON_TAC[th];ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`r:bool->bool->bool`;`s:bool->bool->bool`] THEN DISCH_TAC THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:bool` THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `y:bool` THEN
      let read f = SPECL [`x:bool`;`y:bool`] (CONJUNCT2 (SPEC f th)) in
      let eq = AP_TERM `\z:A. lh_twice (k:num->A->bool) z (lh_prp k x) (lh_prp k y)`
        (ASSUME `(enc:(bool->bool->bool)->A) r = enc s`) in
      let rr = read `r:bool->bool->bool` and ss = read `s:bool->bool->bool` in
      let rs = TRANS (SYM rr) (TRANS (BETA_RULE eq) ss) in
      MP_TAC(AP_TERM `lh_code_holds (k:num->A->bool)` rs) THEN ASM_SIMP_TAC[LH_CODE_TRUTH])]);;

let qt_assumption = nh_ap `lh_interpretation:(num->A->bool)->lh_item list->(lh_symbol->A list->A)->bool`
   [dt_k;qt_env;dt_w];;
let qt_mk =
  let th = MATCH_MP DT_EQUATION (CONJ (ASSUME qt_assumption) qt_source) in
  let d = `lh_push (r:A) (\i:num. lh_star (k:num->A->bool))` in
  GEN `r:A` (REWRITE_RULE[DT_ONE; MATCH_MP LH_IMPREDICATIVE_FALSE (ASSUME dt_size);
     LH_EVAL;LH_LEVAL;MAP;LH_PUSH; GSYM LH_ARROW;GSYM LH_RELTYPE] (SPEC d th));;
let qt_sep =
  let th = last(CONJUNCTS(REWRITE_RULE [LH_INTERPRETATION] (ASSUME qt_assumption))) in
  let h = SPECL [dt_w;`0`;`SUC 0`;`lh_sort (k:num->A->bool) 0`] th in
  REWRITE_RULE[LET_DEF;LET_END_DEF;LH_AGREES_REFL;MEM;LT; MATCH_MP (SPECL [`k:num->A->bool`;`SUC 0`;`0`] LH_SORT_CLASS) (ASSUME dt_size)] h;;

let QT_TRANSPORT = prove
 (`!k:num->A->bool a b.
     oc_sizes k /\
     (!r. r IN lh_el k (lh_reltype k (lh_sort k 0)) ==>
        lh_app k (lh_app k (lh_app k b (lh_sort k 0)) r) (lh_bot k) IN
        lh_el k (lh_app k (lh_app k a (lh_sort k 0)) r)) /\
     (!r s. r IN lh_el k (lh_reltype k (lh_sort k 0)) /\
            s IN lh_el k (lh_reltype k (lh_sort k 0)) ==>
        ~(r = s) ==> DISJOINT (lh_el k (lh_app k (lh_app k a (lh_sort k 0)) r))
                              (lh_el k (lh_app k (lh_app k a (lh_sort k 0)) s)))
     ==> ?q:(bool->bool->bool)->A->bool.
           (!r. ~(q r = {})) /\ (!r s. ~(r = s) ==> DISJOINT (q r) (q s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP QT_COORDS (ASSUME `oc_sizes (k:num->A->bool)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `enc:(bool->bool->bool)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\r:bool->bool->bool. lh_el (k:num->A->bool)
               (lh_app k (lh_app k a (lh_sort k 0)) ((enc:(bool->bool->bool)->A) r))` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `lh_app (k:num->A->bool) (lh_app k (lh_app k b (lh_sort k 0)) ((enc:(bool->bool->bool)->A) r)) (lh_bot k)`
    THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[]]);;

let QT_RELATIONS =
  let disj = GENL [`r:A`;`s:A`]
    (DISCH (lhand(concl(SPEC_ALL qt_sep))) (CONJUNCT2 (UNDISCH (SPEC_ALL qt_sep)))) in
  let a = `(w:lh_symbol->A list->A) (lh_global 0 [SUC 0]) []` and
      b = `(w:lh_symbol->A list->A) (lh_global (SUC 0) [SUC 0]) []` in
  let th = MP (SPECL [dt_k;a;b] QT_TRANSPORT) (CONJ (ASSUME dt_size) (CONJ qt_mk disj)) in
  let hist = SPEC `\s:lh_symbol. lh_star (k:num->A->bool)`
    (ISPEC dt_k (CONJUNCT2 qt_history)) in
  let model = CONV_RULE (LAND_CONV qt_rw) (CONJUNCT1(MP hist (ASSUME dt_size))) in
  let use = INST [rand(concl model),dt_w] (DISCH qt_assumption th) in
  GEN dt_k (DISCH dt_size (MP use model));;

let () =
  List.iter (fun th -> if hyp th <> [] || frees(concl th) <> [] then
     failwith "Open computation") (dt_history::qt_history::qt_source::dt_rows);
  lh_check "DT_ACTION" DT_ACTION
    `!k:num->A->bool. oc_sizes k ==>
       ?(D:A->bool) (E:A->bool) (a:A) (n:A->A) (m:A->A) (F:A->bool) (G:A->bool).
        a IN D /\ ~F a /\
        (!x. x IN D ==> m x IN E /\ (G(m x) <=> F x)) /\
        (!x. x IN E ==> n x IN D /\ (F(n x) <=> ~G x))`;
  lh_check "DT_PARITY" DT_PARITY
    `!k:num->A->bool. oc_sizes k ==>
       ?(a:A) (step:A->A) (bit:A->bool). !j. bit (ITER j step a) <=> ODD j`;
  lh_check "QT_RELATIONS" QT_RELATIONS
    `!k:num->A->bool. oc_sizes k ==>
       ?q:(bool->bool->bool)->A->bool.
         (!r. ~(q r = {})) /\ (!r s. ~(r = s) ==> DISJOINT (q r) (q s))`;
  lh_check_stock ();
  print_endline "PASS transports | data rows, parity and Boolean quotients | 3 stock axioms";;
