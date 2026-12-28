(* No particular False declaration or raw denotation is needed. *)
let LH_IMPREDICATIVE_FALSE = prove
 (`!k:num->A->bool w r d. oc_sizes k ==>
    lh_eval k w r d (lh_pi_tm (lh_sort_tm lh_zero) (lh_var 0)) = lh_bot k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_EVAL; LH_PUSH; LH_LEVAL; LH_PI; LH_COLLAPSES] THEN
  ASM_SIMP_TAC[LH_EL_POINTS; LH_CLASS_ZERO; LH_PRP] THEN
  REWRITE_TAC[LH_TRUTHS; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[LH_POINTS_DISTINCT]);;

let LH_EMPTY_FIBRE_EXCLUSION = prove
 (`!k:num->A->bool w e m r n t p d.
     lh_interpretation k e w /\
     lh_derives e m r n (lh_eq [] t t p) ==>
     ~(lh_el k (lh_eval k w r d p) = {})`,
  REWRITE_TAC[LH_INTERPRETATION] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`;`r:num->num`;`n:num`;`[]:lh_entry list`;
    `t:lh_term`;`t:lh_term`;`p:lh_term`;`d:num->A`]) THEN
  ASM_REWRITE_TAC[LH_FITS_EMPTY] THEN SET_TAC[]);;

let LH_HISTORY_CONSISTENCY = prove
 (`!k:num->A->bool raw cap l. oc_sizes k /\
     lh_wr_history lh_catalog cap [] l /\ lh_wr_tests k raw l
     ==> ~(?m r n t. lh_derives (lh_wr_run [] l) m r n
              (lh_eq [] t t (lh_pi_tm (lh_sort_tm lh_zero) (lh_var 0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`cap:num`;
    `l:(lh_tx#lh_item list#(num->num)list)list`] LH_FULL_HISTORY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_wr_table (k:num->A->bool) raw l`;
    `lh_wr_run [] l`;`m:num`;`r:num->num`;`n:num`;`t:lh_term`;
    `lh_pi_tm (lh_sort_tm lh_zero) (lh_var 0)`;`\i:num. lh_bot (k:num->A->bool)`]
    LH_EMPTY_FIBRE_EXCLUSION) THEN
  ASM_SIMP_TAC[LH_IMPREDICATIVE_FALSE; LH_EL_POINTS]);;

(* Kernel-checked finite instances for the paper. The OCaml code builds
   syntax and chooses witnesses. Admission is proved by the rules themselves.
   No decision procedure is assumed correct. *)
module Nh_ord = Map.Make(struct
  type t = term
  let compare = Stdlib.compare
end);;
module Nh_cache = struct
  let create n = ref Nh_ord.empty
  let find table k = Nh_ord.find k (!table)
  let add table k v = table := Nh_ord.add k v (!table)
end;;

(* Cache congruence and rewriting of shared subterms in the telescopes. *)
let nh_conv rules =
  let cache = Nh_cache.create 1024 in
  let step = GENERAL_REWRITE_CONV true I (basic_net()) rules in
  let rec walk t =
    try Nh_cache.find cache t with Not_found ->
    let th =
      if is_comb t then MK_COMB(walk (rator t),walk (rand t))
      else if is_abs t then ABS_CONV walk t else REFL t in
    let u = rand(concl th) in
    let ans = try
      let eq = (step ORELSEC (fun x -> if is_exists x then UNWIND_CONV x else failwith "unwind") ORELSEC NUM_EQ_CONV) u in
      let v = rand(concl eq) in
      if v = u then th else TRANS th (TRANS eq (walk v))
    with Failure _ -> th in
    Nh_cache.add cache t ans; ans in
  walk;;

(* Pull the selected family out of the predecessor before reducing
   the choice in lh_visit. Freshness is still checked at every step. *)
let NH_OLDER = prove
 (`(!c fs. lh_older [] c fs <=> F) /\
   (!c fs x e. lh_older (CONS x e) c fs <=>
     ((?m nr. x = lh_block m fs nr) /\ MEM c (MAP lh_name fs)) \/
     lh_older e c fs)`,
  REWRITE_TAC[LH_OLDER; MEM] THEN MESON_TAC[]);;

let NH_UPTO = prove
 (`!n (p:num->bool). (!i. i < SUC n ==> p i) <=> (!i. i < n ==> p i) /\ p n`,
  REWRITE_TAC[LT] THEN MESON_TAC[]);;

let NH_SIG = prove
 (`!ps vs v r cap p i pair.
    pair = (lh_peer_tel ps vs v i,lh_peer_result vs i) /\
    lh_stored_sig ps vs v r cap p i pair ==> lh_wr_sig ps vs v r cap p i pair`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WR_SELF_SIG));;

let NH_MEM = prove
 (`!f fs gs c. CONS f fs = gs /\ MEM c (MAP lh_name gs) <=>
     MEM c (MAP lh_name (CONS f fs)) /\ gs = CONS f fs`, MESON_TAC[]);;
let NH_SEL = prove (`!a:A. (@x. a = x) = a`, MESON_TAC[SELECT_REFL; EQ_SYM_EQ; SELECT_AX]);;

let nh_rules =
  [NH_SEL; NH_MEM; NH_OLDER; MAX;LH_LOCAL;LH_SCOPED;LH_PARAMS;LH_SORT_GUARD; LH_FIRST_N; LH_AFTER; LH_HIT_KEY; LH_ABSTRACT; LH_ANSWER_BODY;
   LH_CHILD_BODY; LH_CHILD_ARGS; LH_IH; LH_RECUR_CALL; LH_INPUTS;
   LH_TARGET; LH_PCOUNT; LH_SPECIAL; LH_SPECIAL_CTOR; LH_BUNDLE;
   LH_TMAP; LH_TINST; LH_TOPEN; LH_FEED; LH_ACTUALS; LH_WALK; LH_SCAN; LH_VISIT;
   LH_PAIR_WALK; LH_FIRSTS; LH_PUBLISH; LH_STORED_SIGS; LH_WR_ITEMS;
   LH_LEVAL; LH_LEQUIV; LH_LLE; LH_IMAX; LH_LSCOPE; LH_LVARS;
   LH_ARGUMENTS; LH_SCOPE; LH_USCOPE; LH_INSTANCE_OK; LH_COLLECT;
   set_of_list; IMAGE_CLAUSES; UNIONS_0; UNION_EMPTY; NOT_IN_EMPTY;
   MEM; PAIRWISE; MAP; NOT_CONS_NIL; CONS_11; PAIR_EQ; ITER;
   LE_SUC; LE_0; ARITH_RULE `~(SUC n <= 0)`; NOT_SUC; SUC_INJ;
   LH_ENTRY_INJ; distinctness "lh_item"; injectivity "lh_item";
   distinctness "lh_shape"; injectivity "lh_shape"; injectivity "lh_view";
   injectivity "lh_family"; injectivity "lh_ctor"; injectivity "lh_instance";
   injectivity "lh_hit"; LH_TERM_INJ; distinctness "lh_term";
   SELECT_REFL; EXISTS_REFL; LH_ALIGN_IDENTICAL; CONJUNCT1 LH_ALIGN;
   LH_PI_PREM; LH_PATH_ZERO; LH_COMPACT_ARGS; LH_ENDPOINT;
   LH_EXPAND_CTOR; LH_EXPAND_FAM; LH_SIBLINGS; LH_ORIGINAL_VIEW;
   LH_COPY_VIEW; LH_K52; LH_N2; LH_N3; LH_Q1; LH_GOOD_HIT;
   LH_FRESH; LH_NAMES; LH_BINDERS; LH_HEADER_OK; LH_CTOR_OK;
   LH_CHECK_FAMILIES; LH_WR_ELIM; LH_PEER_NAMES; LH_WR_ROW;
   LH_WR_PACK; LH_WR_STEP; LH_WR_TRANSACTION; LH_WR_INSTALL;
   LH_POSITIVE; LH_DISCOVERY; LH_SPINE; LH_EXPOSE;
   LH_STORED_SIG; LH_COPY_GUARDS] @ lh_two_generated;;

let nh_rw = nh_conv nh_rules;;
let nh_normal t = rand(concl(nh_rw t));;
let nh_fn f xs = nh_normal(list_mk_comb(f,xs));;
let nh_args t = snd(strip_comb t);;
let nh_list f ts = mk_list(ts,f);;
let rec nh_num i = if i = 0 then `0` else mk_comb(`SUC`,nh_num(i-1));;
let nh_level = `lh_zero` and nh_r = `\i:num. 0`;;
let nh_empty = `[]:lh_item list`;;
let nh_seq f a = nh_fn f [a];;


let nh_ap f xs = list_mk_comb(f,xs);;
let nh_map ty f xs = nh_list ty (map f xs);;
let nh_append xs ys = nh_list (hd (snd(dest_type(type_of xs)))) (dest_list xs @ dest_list ys);;
let nh_fams = nh_list `:lh_family` and nh_views = nh_list `:lh_view`;;
let nh_entries = nh_list `:lh_entry` and nh_terms = nh_list `:lh_term`;;
let nh_index xs t = nh_num (index t xs);;
let nh_assume a = mk_comb(`lh_assume`,a);;
let nh_v i = mk_comb(`lh_var`,nh_num i);;
let nh_call c xs = nh_fn `lh_call` [nh_num c;`[]:lh_level list`;nh_terms xs];;
let nh_key fs xs = nh_ap `lh_nested` [fs;`[]:lh_level list`;nh_terms xs];;
let nh_families ps h specs =
  let env xs = nh_entries(map nh_assume xs) in
  let ctor (c,xs) = nh_ap `lh_con` [nh_num c;env ps;env xs;nh_terms []] in
  nh_fams(map (fun (c,cs) -> nh_ap `lh_fam`
    [nh_num c;env ps;env [];h;nh_map `:lh_ctor` ctor cs]) specs);;

(* Construct the certificate. Positions in the expanded list determine
   child labels. Each key carries its own fresh temporary names. *)
let nh_build_at motive e fs instances names =
  let n = `0` and us = `[]:lh_level list` in
  let name = nh_seq `lh_name` and ctors = nh_seq `lh_ctors` in
  let ps = nh_seq `lh_pars` (hd(dest_list fs)) in
  let p = mk_pair(us,nh_num(length(dest_list ps))) in
  let s = nh_map `:num` name (dest_list fs) in
  let k = `k:lh_instance` and c = `c:num` in
  let q = mk_abs(k,mk_abs(c,itlist (fun (a,offset) b ->
    mk_cond(mk_eq(k,a),nh_ap `(+)` [nh_num offset;c],b)) instances c)) in
  let ks = nh_list `:lh_instance` (map fst instances) in
  let groups = fs :: map (fun (a,_) -> nh_fn `lh_bundle` [ps;a]) instances in
  let flat = itlist (@) (map dest_list groups) [] in
  let hits = nh_fn `lh_scan` [e;s;p;q;nh_fams flat] in
  let rec unzip t = match strip_comb t with
    | Const("lh_sort_tm",_),_ -> []
    | Const("lh_pi_tm",_),[a;b] -> nh_assume a :: unzip b
    | _ -> print_term t; failwith "expected a telescope" in
  let expand j =
    let fresh x = if j=0 then x else nh_fn q [el (j-1) (dest_list ks);x] in
    let ctor a =
      let close = nh_fn `lh_close` [nh_seq `lh_fields` a;`lh_sort_tm lh_zero`] in
      let w = nh_fn `lh_walk` [e;s;p;q;n;nh_terms [];nh_terms [];close] in
      if not(is_pair w) then print_term w;
      let ds = unzip(snd(dest_pair w)) in
      nh_ap `lh_con` [fresh(nh_seq `lh_cname` a);ps;nh_entries ds;nh_terms []] in
    fun f -> nh_ap `lh_fam` [fresh(name f);ps;nh_entries [];nh_seq `lh_height` f;
                             nh_map `:lh_ctor` ctor (dest_list(ctors f))] in
  let bundles = mapi (fun j g -> nh_fams(map (expand j) (dest_list g))) groups in
  let wide = nh_fams(itlist (@) (map dest_list bundles) []) in
  let heads = map name (dest_list wide) in
  let shape z =
    let rec head a = match strip_comb a with
      | Const("lh_apply",_),[b;_] -> head b
      | Const("lh_const_tm",_),[i;_] when mem i heads ->
          nh_ap `lh_child` [nh_index heads i;nh_entries [];nh_terms []]
      | _ -> `lh_plain` in head(rand z) in
  let shapes a = nh_map `:lh_shape` shape (dest_list(nh_seq `lh_fields` a)) in
  let parts = mapi (fun j b ->
    let os,args = if j=0 then fs,nh_fn `lh_vars` [snd(dest_pair p);n]
      else let ar = nh_args(el (j-1) (dest_list ks)) in hd ar,last ar in
    nh_views(mapi (fun i a -> nh_ap `lh_component`
     [el i (dest_list os);us;args;el i (dest_list(el j groups));
      nh_map `:lh_shape list` shapes (dest_list(ctors a))]) (dest_list b))) bundles in
  let vs = nh_views(itlist (@) (map dest_list parts) []) in
  let peers = nh_map `:num` nh_num names in
  let tys = nh_map `:lh_entry list#lh_term` (fun i ->
    mk_pair(nh_fn `lh_peer_tel` [ps;vs;motive;i],nh_fn `lh_peer_result` [vs;i]))
    (dest_list(nh_seq `lh_enum:lh_view list->num list` vs)) in
  let rows = nh_seq `lh_rows` vs in
  let rs = nh_list `:num#num#num#lh_shape list#lh_term`
    (mapi (fun j p -> let i = nh_num j in
      end_itlist (fun a b -> mk_pair(a,b))
        [fst(dest_pair p);nh_seq `lh_cname` (nh_fn `lh_row_ctor` [vs;i]);i;
         nh_fn `lh_row_shapes` [vs;i];nh_fn `lh_row_body` [us;vs;peers;i]]) (dest_list rows)) in
  let pack = nh_ap `lh_peers` [n;motive;peers;tys;rs] in
  let tx = nh_ap `lh_inductives` [n;fs;ks;hits;wide;vs;nh_list `:lh_pack` [pack]] in
  let delta = nh_list `:lh_item` (dest_list(nh_fn `lh_headers` [n;fs]) @
    dest_list(nh_fn `lh_con_sigs` [n;fs]) @ [nh_fn `lh_block` [n;fs;nh_fn `lh_nonrec` [fs;vs]]] @
    dest_list(nh_fn `lh_publish` [vs;pack])) in
  let record = mk_pair(tx,mk_pair(delta,nh_list `:num->num` [nh_r])) in
  (e, record, [q;hd parts;nh_list `:lh_view list` (tl parts);
       hd bundles;nh_list `:lh_family list` (tl bundles)]);;
let nh_build = nh_build_at nh_level;;
let nh_next (e,a,_) = nh_append e (nh_seq `lh_wr_items` a);;

(* As in lh_example_deriver, choose a finite support and specialize
   LH_EQ_INTRO. Prove the schema once per branch to avoid repeatedly
   traversing a large concrete predecessor in the tactic engine. *)
let nh_schema branch vars x y t deps side witnesses finish =
  let p = `lh_derives e 0 r cap` and g = `g:lh_entry list` in
  let supports = mk_comb(`lh_ctx`,g)::deps in
  let premises = map (fun z -> mk_comb(p,z)) supports in
  let scope = nh_ap `lh_scoped 0` [g] in
  let sc = list_mk_comb(`ALL:(lh_term->bool)->lh_term list->bool`,[scope;nh_terms[x;y;t]]) in
  let goal = mk_comb(p,nh_ap `lh_eq` [g;x;y;t]) in
  let ant = list_mk_conj(premises @ [mk_conj(sc,side)]) in
  let th = prove(mk_imp(ant,goal),
    STRIP_TAC THEN MATCH_MP_TAC LH_EQ_INTRO THEN
    EXISTS_TAC(nh_list `:lh_goal` supports) THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[ALL]; REWRITE_TAC[MEM]; ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC I [LH_EQUATION] THEN DISJ1_TAC THEN
      GEN_REWRITE_TAC I [LH_CORE] THEN REPLICATE_TAC branch DISJ2_TAC THEN
      DISJ1_TAC THEN MAP_EVERY EXISTS_TAC witnesses THEN finish]) in
  GENL ([`e:lh_item list`;`r:num->num`;`cap:num`;g] @ vars) th;;

let nh_ctx_rule = prove
 (`!e r cap g a u.
     lh_derives e 0 r cap (lh_ctx g) /\
     lh_derives e 0 r cap (lh_eq g a a (lh_sort_tm u)) /\ lh_leval r u <= cap
     ==> lh_derives e 0 r cap (lh_ctx (lh_ext g a))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_INTRO THEN
  EXISTS_TAC `[lh_ctx g;lh_eq g a a (lh_sort_tm u)]` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [LH_RULE] THEN DISJ1_TAC THEN
  GEN_REWRITE_TAC I [LH_CONTEXT_RULE] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`g:lh_entry list`;`a:lh_term`] THEN
  REWRITE_TAC[MEM; LH_FORM; LH_TYPE_EQ] THEN EXISTS_TAC `u:lh_level` THEN ASM_REWRITE_TAC[]);;

let nh_var_rule = nh_schema 0 [`i:num`;`t:lh_term`]
  `lh_var i` `lh_var i` `t:lh_term` []
  `lh_local g i (lh_assume t)` [`i:num`] (ASM_REWRITE_TAC[]);;
let nh_sort_rule = nh_schema 1 [`u:lh_level`;`v:lh_level`]
  `lh_sort_tm u` `lh_sort_tm v` `lh_sort_tm (lh_succ u)` []
  `lh_sort_guard r cap u v` [`u:lh_level`;`v:lh_level`] (ASM_REWRITE_TAC[]);;
let nh_const_rule = nh_schema 2 [`c:num`;`t:lh_term`]
  `lh_const_tm c []` `lh_const_tm c []` `t:lh_term` []
  `lh_decl e 0 r cap c [] t` [`c:num`;`[]:lh_level list`;`[]:lh_level list`]
  (ASM_REWRITE_TAC[ALL2] THEN EXISTS_TAC `t:lh_term` THEN ASM_REWRITE_TAC[]);;
let nh_pi_rule = nh_schema 3 [`a:lh_term`;`b:lh_term`;`u:lh_level`;`v:lh_level`]
  `lh_pi_tm a b` `lh_pi_tm a b` `lh_sort_tm (lh_imax_expr u v)`
  [`lh_eq g a a (lh_sort_tm u)`;`lh_eq (lh_ext g a) b b (lh_sort_tm v)`]
  `lh_leval r u <= cap /\ lh_leval r v <= cap`
  [`a:lh_term`;`a:lh_term`;`b:lh_term`;`b:lh_term`;`u:lh_level`;`v:lh_level`]
  (ASM_REWRITE_TAC[MEM]);;
let nh_form_tac u = REWRITE_TAC[LH_FORM;LH_TYPE_EQ] THEN
  EXISTS_TAC u THEN ASM_REWRITE_TAC[MEM];;
let nh_app_rule = nh_schema 5
  [`a:lh_term`;`b:lh_term`;`f:lh_term`;`x:lh_term`;`u:lh_level`;`v:lh_level`]
  `lh_apply f x` `lh_apply f x` `lh_plug x b`
  [`lh_eq g a a (lh_sort_tm u)`;`lh_eq (lh_ext g a) b b (lh_sort_tm v)`;
   `lh_eq g f f (lh_pi_tm a b)`;`lh_eq g x x a`]
  `lh_leval r u <= cap /\ lh_leval r v <= cap`
  [`a:lh_term`;`b:lh_term`;`f:lh_term`;`f:lh_term`;`x:lh_term`;`x:lh_term`]
  (REWRITE_TAC[MEM;LH_PI_PREM] THEN CONJ_TAC THENL
   [nh_form_tac `u:lh_level`;nh_form_tac `v:lh_level`]);;
let nh_convert_rule = nh_schema 7
  [`x:lh_term`;`a:lh_term`;`b:lh_term`;`u:lh_level`] `x:lh_term` `x:lh_term` `b:lh_term`
  [`lh_eq g x x a`;`lh_eq g a b (lh_sort_tm u)`]
  `lh_leval r u <= cap` [`a:lh_term`] (REWRITE_TAC[MEM] THEN nh_form_tac `u:lh_level`);;

let nh_deriver p =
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
    | Const("lh_pi_tm",_),[a;b] ->
        let ta = infer g a and tb = infer (ext g a) b in
        run nh_pi_rule [g;a;b;level ta;level tb] [cg;ta;tb]
    | Const("lh_apply",_),[f;z] ->
        let tf = infer g f in
        let a = rand(rator(ty tf)) and b = rand(ty tf) in
        let ta = infer g a and tb = infer (ext g a) b in
        run nh_app_rule [g;a;b;f;z;level ta;level tb] [cg;ta;tb;tf;check g z a]
    | _ -> failwith "unexpected object term" in
    Nh_cache.add cache key th; th
  and check g x t =
    let a = infer g x in
    if ty a = t then a else
    let c = sorts g (level a) (rand t) in
    run nh_convert_rule [g;x;ty a;t;level c] [ctx g;a;c] in
  ctx,infer,check;;

let nh_admit (e,a,witnesses) =
  let derivations = Nh_cache.create 8 in
  let get p =
    try Nh_cache.find derivations p with Not_found ->
      let d = nh_deriver p in Nh_cache.add derivations p d; d in
  let infer p g x = let _,f,_ = get p in f g x in
  let universe p g x = rand(rand(rand(concl(infer p g x)))) in
  let rec solve (asl,w as gl) =
    let next t = (t THEN CONV_TAC nh_rw THEN solve) gl in
    let head,args = strip_comb w in
    match head,args with
    | Const("/\\",_),_ -> (CONJ_TAC THEN solve) gl
    | h,_ when h = `lh_expansion` ->
        next (GEN_REWRITE_TAC I [LH_EXPANSION] THEN MAP_EVERY EXISTS_TAC witnesses)
    | Const("lh_prefix",_),[env;_;_;_;_;_;c;_;_;_] ->
        next (GEN_REWRITE_TAC I [LH_PREFIX] THEN EXISTS_TAC(lh_example_signature env c))
    | Const("lh_decl",_),_ -> lh_example_decl (rand w) gl
    | Const("lh_field_size",_),[p;_;_;_;g;zs] ->
        let witness = match dest_list zs with
        | [] -> ALL_TAC
        | z::_ -> let x = rand z in MAP_EVERY EXISTS_TAC [x;universe p g x] in
        next (GEN_REWRITE_TAC I [LH_FIELD_SIZE] THEN witness)
    | Const("lh_pos_fields",_),[_;_;_;_;_;_;_;_;_;_;_;_;_;_;zs;ss] ->
        let choose = match dest_list zs with
          | [] -> ALL_TAC
          | z::_ -> let sh = dest_list ss in
              MAP_EVERY EXISTS_TAC [rand z;hd sh;nh_list `:lh_shape` (tl sh);nh_entries []] in
        next (GEN_REWRITE_TAC I [LH_POS_FIELDS] THEN choose)
    | Const("lh_wr_domains",_),_ when dest_list(rand w) = [] ->
        (MATCH_MP_TAC LH_WR_FROM_ALIGN THEN REWRITE_TAC[LH_ALIGN]) gl
    | Const("lh_wr_sig",_),_ -> next (MATCH_MP_TAC NH_SIG)
    | h,_ when h = `lh_derives` ->
        let ctx,_,check = get (rator w) in
        (match nh_args(rand w) with
         | [g] -> ACCEPT_TAC(ctx g) gl
         | [g;x;y;t] when x=y -> ACCEPT_TAC(check g x t) gl
         | _ -> failwith "expected typing")
    | Const("lh_form",_),[_;_;p;g;x] | Const("lh_type_eq",_),[_;_;p;g;x;_] ->
        next (REWRITE_TAC[LH_FORM;LH_TYPE_EQ] THEN EXISTS_TAC(universe p g x))
    | Const("?",_),_ ->
        let x,b = dest_exists w in
        if type_of x = `:lh_level` && is_exists b then
          let path = find_term (fun t -> fst(strip_comb t) = `lh_path`) b in
          let ar = nh_args path in
          next (MAP_EVERY EXISTS_TAC [universe (hd ar) (el 1 ar) (el 2 ar);el 2 ar])
        else if type_of x = `:lh_level` then
          let goal = find_term (fun t -> fst(strip_comb t) = `lh_eq`) b in
          let p = rator(find_term (fun t -> is_comb t && rand t = goal) b) in
          let ar = nh_args goal in
          next (EXISTS_TAC(universe p (hd ar) (el 1 ar)))
        else if type_of x = `:lh_term` then
          let term = find_term (fun t -> fst(strip_comb t) = `lh_compact_domain`) b in
          next (EXISTS_TAC(el 8 (nh_args term)) THEN REWRITE_TAC[LH_COMPACT_DOMAIN])
        else failwith "unhandled existential"
    | Const("!",_),_ ->
        next (REWRITE_TAC[NH_UPTO; LT_0; GSYM RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM1; FORALL_UNWIND_THM2;
               TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`; FORALL_AND_THM] THEN
              W(fun (_,s) -> if s=w then REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC else ALL_TAC))
    | _ -> failwith "unhandled" in
  let step = nh_ap `lh_wr_step` [`lh_catalog`;`3`;e;a] in
  prove(step,CONV_TAC nh_rw THEN solve);;

(* Assemble the actual lists, starting with the empty environment.
   All records are inductive transactions. There are no raw tests. *)
let NH_NO_POST = prove
 (`!l:(lh_tx#lh_item list#(num->num)list)list.
    ALL (\a. !c n t. ~(FST a = lh_ordinary c n t lh_postulate)) l ==>
    !k:num->A->bool raw handler e w. lh_ax k raw handler e w (MAP lh_wr_record l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;MAP;LH_AX;LH_WR_POST] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[LH_RAW_TEST]; ASM_SIMP_TAC[]]);;

let NH_RESULT = prove
 (`!l:(lh_tx#lh_item list#(num->num)list)list.
    lh_wr_history lh_catalog 3 [] l /\
    ALL (\a. !c n t. ~(FST a = lh_ordinary c n t lh_postulate)) l ==>
    lh_wr_history lh_catalog 3 [] l /\
    (!k:num->A->bool raw. oc_sizes k ==>
      lh_interpretation k (lh_wr_run [] l) (lh_wr_table k raw l) /\
      ~(?m r n t. lh_derives (lh_wr_run [] l) m r n
        (lh_eq [] t t (lh_pi_tm (lh_sort_tm lh_zero) (lh_var 0)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_wr_tests (k:num->A->bool) raw l` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP LH_WR_POSTULATES th)]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NH_NO_POST) THEN SIMP_TAC[];
    MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`3`;
      `l:(lh_tx#lh_item list#(num->num)list)list`] LH_FULL_HISTORY) THEN
    ASM_SIMP_TAC[LH_HISTORY_CONSISTENCY]]);;

let nh_step x =
  let _,a,_ = x in
  let th = nh_admit x in
  if hyp th <> [] || frees(concl th) <> [] then failwith "open step";
  a,th;;

let nh_history steps =
  let l = nh_list `:lh_tx#lh_item list#(num->num)list` (map fst steps) in
  let result = SPEC l NH_RESULT in
  let hist,clean = dest_conj(lhand(concl result)) in
  let rec replay t = function
    | [] -> EQT_ELIM(GEN_REWRITE_CONV I [LH_WR_HISTORY] t)
    | (_,step)::rest ->
        let eq = (GEN_REWRITE_CONV I [LH_WR_HISTORY] THENC
                  RAND_CONV (LAND_CONV nh_rw)) t in
        EQ_MP (SYM eq) (CONJ step (replay (rand(rand(concl eq))) rest)) in
  let th = MP result (CONJ (replay hist steps)
     (prove(clean,REWRITE_TAC[ALL;FST;distinctness "lh_tx"]))) in
  if hyp th <> [] || frees(concl th) <> [] then failwith "open history";
  th;;

(* Keep the large concrete theorem statements available to OCaml
   without pretty-printing thousands of lines of de Bruijn syntax. *)
let nh_results = ref ([]:(string * thm)list);;
let () =
  let nh_list_f = nh_families [`lh_sort_tm (lh_succ lh_zero)`] `lh_succ lh_zero`
    [0,[1,[];2,[nh_v 0; nh_call 0 [nh_v 1]]]] in
  let nh_rose_f = nh_families [] `lh_succ lh_zero` [4,[5,[nh_call 0 [nh_call 4 []]]]] in
  let nh_list_a = nh_build nh_empty nh_list_f [] [3] in
  let nh_rose_a = nh_build (nh_next nh_list_a) nh_rose_f [nh_key nh_list_f [nh_call 4 []],6] [9;10] in

  (* Predicate examples. The functional parameter is a variable, so that
   substituting Chain or E actually changes the head, without beta. *)
  let nh_prop = `lh_sort_tm lh_zero` in
  let nh_wrap_f = nh_families [`lh_pi_tm (lh_sort_tm lh_zero) (lh_sort_tm lh_zero)`;nh_prop]
  nh_level [0,[1,[nh_ap `lh_apply` [nh_v 1;nh_v 0]]]] in
  let nh_chain_f = nh_families [nh_prop] nh_level [3,[4,[nh_v 0];5,[nh_call 3 [nh_v 0]]]] in
  let nh_unary c x = nh_call c [x] in
  let nh_fixed_f =
  let t = nh_unary 7 (nh_v 0) in
  nh_families [nh_prop] nh_level
   [7,[8,[nh_v 0];9,[nh_call 0 [nh_call 3 [];t]];10,[nh_unary 3 t]]] in
  let nh_wrap_a = nh_build nh_empty nh_wrap_f [] [2] in
  let nh_chain_a = nh_build (nh_next nh_wrap_a) nh_chain_f [] [6] in
  let nh_fixed_a =
  let t = nh_unary 7 (nh_v 0) in
  nh_build (nh_next nh_chain_a) nh_fixed_f
    [nh_key nh_wrap_f [nh_call 3 [];t],11;nh_key nh_chain_f [t],10] [16;17;18] in

  (* Example of a common mutual specialization with three uses.
   Fix u by declaring a nullary predicate with one nullary constructor. *)
  let nh_u_f = nh_families [] nh_level [3,[4,[]]] in
  let nh_ae_f = nh_families [nh_prop] nh_level
  [6,[7,[nh_v 0];8,[nh_unary 9 (nh_v 0)]];
   9,[10,[nh_call 3 [];nh_unary 6 (nh_v 1)]]] in
  let nh_cd_f =
  let p = nh_v 0 in let d = nh_unary 15 p in
  nh_families [nh_prop] nh_level
   [13,[14,[nh_unary 6 d]];
    15,[16,[p];17,[nh_unary 13 p];18,[nh_unary 9 d]]] in
  let nh_shared_f =
  let t = nh_unary 23 (nh_v 0) in let d = nh_unary 15 t in
  nh_families [nh_prop] nh_level
    [23,[24,[nh_v 0];25,[nh_unary 13 t];26,[nh_unary 6 d];
         27,[nh_call 0 [nh_call 9 [];d]]]] in
  let nh_u_a = nh_build (nh_next nh_wrap_a) nh_u_f [] [5] in
  let nh_ae_a = nh_build (nh_next nh_u_a) nh_ae_f [] [11;12] in
  let nh_cd_a = nh_build (nh_next nh_ae_a) nh_cd_f
  [nh_key nh_ae_f [nh_unary 15 (nh_v 0)],13] [19;20;21;22] in
  let nh_shared_a =
  let t = nh_unary 23 (nh_v 0) in let d = nh_unary 15 t in
  nh_build (nh_next nh_cd_a) nh_shared_f
   [nh_key nh_cd_f [t],15; nh_key nh_ae_f [d],28;
    nh_key nh_wrap_f [nh_call 9 [];d],39] [41;42;43;44;45;46] in
  let install name x =
    let step = nh_step x in
    let fields = nh_args(fst(dest_pair(fst step))) in
    let size i = length(dest_list(el i fields)) in
    let rows = length(dest_list(nh_seq `lh_rows` (el 5 fields))) in
    Printf.printf "Installed %s | keys %d hits %d components %d rows %d\n%!"
      name (size 2) (size 3) (size 5) rows;step in
  let register name xs =
    let th = nh_history xs in
    nh_results := (name,th)::(!nh_results);
    print_endline ("PASS nested history | " ^ name); flush_all () in
  let list_a = install "List" nh_list_a in
  register "Rose" [list_a;install "Rose" nh_rose_a];
  let wrap = install "Wrap" nh_wrap_a in
  let chain = install "Chain" nh_chain_a in
  register "Wrap Chain" [wrap;chain;install "T" nh_fixed_a];
  let u = install "u" nh_u_a in
  let ae = install "A, E" nh_ae_a in
  let cd = install "C, D" nh_cd_a in
  register "Shared mutual" [wrap;u;ae;cd;install "T shared" nh_shared_a];
  List.iter (fun th -> if hyp th <> [] || frees(concl th) <> [] then
    failwith "open paper corollary")
    [LH_HISTORY_CONSISTENCY; LH_IMPREDICATIVE_FALSE; LH_EMPTY_FIBRE_EXCLUSION;
     LH_SORT_EQ; LH_SORT_SEPARATION; LH_CHECKED_QUOTIENT];
  lh_check_stock ();
  print_endline "PASS paper | consistency, separation and three nested histories";;
