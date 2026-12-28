(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_MOVING; LH_ACTIVE_NAMES; LH_INERT_CUTS;
     LH_MARKED_STEP; LH_MARKED_PRINCIPALS; LH_DISPATCH_STEPS;
     LH_MOVING_APPLY; LH_MOVING_CALL; LH_NO_LOCAL_DEFINITION;
     LH_TEMPORARY_NAMES; LH_ACTIVE_PEER; LH_ACTIVE_ROLE;
     LH_MOVING_MAJOR; LH_MOVING_BINARY; LH_MOVING_UNFOLD;
     LH_MOVING_IOTA; LH_MOVING_QUOT; LH_MOVING_PRINCIPAL;
     LH_MOVING_FRAME; LH_DIRECTED_INDUCT; LH_MOVING_STEP;
     LH_MOVING_APPS; LH_TEMPORARY_CUTS; LH_HISTORY_NEUTRAL;
     LH_MOVING_PAINT; LH_MOVING_SPINE; LH_MOVING_CONST;
     LH_MOVING_ROLE; LH_MARKED_STEP_REFL; LH_MARKED_STEP_APPLY;
     LH_MARKED_STEP_PROJ; LH_MARKED_STEP_SUCCS; LH_MARKED_STEP_BINARY;
     LH_MARKED_STEP_FRAME; LH_MARKED_DIRECTED; LH_RESIDUAL_PATH;
     LH_MARKED_LIFT; LH_MARKED_MASK; LH_MARKED_FIXED;
     LH_MARKED_LET; LH_MARKED_BETA; LH_MARKED_UNFOLD;
     LH_MARKED_NUMERIC; LH_MARKED_LITERAL; LH_MARKED_CASES;
     LH_TEMPORARY_STEPS] in
  if List.length results <> 46 || List.length (List.sort_uniq compare results) <> 46
  then failwith "stage 14 residual_path inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 residual_path result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_MOVING_APPLY" LH_MOVING_APPLY
    `!e t x. lh_moving e (lh_apply t x) <=> lh_moving e t`;
  lh_check "LH_MOVING_CALL" LH_MOVING_CALL
    `!e c us xs. lh_moving e (lh_call c us xs) <=> lh_named e c`;
  lh_check "LH_NO_LOCAL_DEFINITION" LH_NO_LOCAL_DEFINITION
    `!ctx i t y. lh_binders ctx ==> ~lh_local ctx i (lh_define t y)`;
  lh_check "LH_TEMPORARY_NAMES" LH_TEMPORARY_NAMES
    `!e m r fs. lh_prepared e /\ lh_indexed e
    ==> lh_active_names e (APPEND e (lh_permit r (lh_headers m fs)))`;
  lh_check "LH_ACTIVE_PEER" LH_ACTIVE_PEER
    `!e exp m r cap n v vs peers rows i us ps ls js.
    lh_active_names e exp /\ lh_peer_at exp m r cap n v vs peers rows i us ps ls js
    ==> lh_named e (EL i peers)`;
  lh_check "LH_ACTIVE_ROLE" LH_ACTIVE_ROLE
    `!e exp k ks. lh_active_names e exp /\ lh_present exp (CONS k ks)
    ==> lh_named e (lh_id_of exp k)`;
  lh_check "LH_MOVING_MAJOR" LH_MOVING_MAJOR
    `!e exp m r cap f. lh_active_names e exp /\
     (lh_major_prefix exp m r cap f \/ lh_qmajor exp f)
    ==> lh_moving e f`;
  lh_check "LH_MOVING_BINARY" LH_MOVING_BINARY
    `!e exp k a b. lh_active_names e exp /\ lh_present exp (CONS k lh_nat_roles)
    ==> lh_moving e (lh_binary exp k a b)`;
  lh_check "LH_MOVING_UNFOLD" LH_MOVING_UNFOLD
    `!e exp m r cap p ctx x y t.
    lh_active_names e exp /\ lh_binders ctx /\ lh_unfold exp m r cap p ctx x y t
    ==> lh_moving e x`;
  lh_check "LH_MOVING_IOTA" LH_MOVING_IOTA
    `!e exp m r cap p ctx x y t.
    lh_active_names e exp /\ lh_iota exp m r cap p ctx x y t
    ==> lh_moving e x`;
  lh_check "LH_MOVING_QUOT" LH_MOVING_QUOT
    `!e exp m r cap p ctx x y t.
    lh_active_names e exp /\ lh_quot_beta exp m r cap p ctx x y t
    ==> lh_moving e x`;
  lh_check "LH_MOVING_PRINCIPAL" LH_MOVING_PRINCIPAL
    `!e exp m r cap p ctx x y t.
    lh_active_names e exp /\ lh_binders ctx /\ lh_principal exp m r cap p ctx x y t
    ==> lh_moving e x`;
  lh_check "LH_MOVING_FRAME" LH_MOVING_FRAME
    `!e exp m r cap p ctx u v a x y t.
    lh_active_names e exp /\ lh_moving e u /\ lh_frame exp m r cap p ctx u v a x y t
    ==> lh_moving e x`;
  lh_check "LH_DIRECTED_INDUCT" LH_DIRECTED_INDUCT
    `!exp m r cap ctx R.
    (!p x y t. (!z. p z ==> lh_derives exp m r cap z) /\
       (!u v a. p (lh_wh ctx u v a) ==> R u v a) /\
       lh_directed exp m r cap p ctx x y t ==> R x y t)
    ==> !x y t. lh_derives exp m r cap (lh_wh ctx x y t) ==> R x y t`;
  lh_check "LH_MOVING_STEP" LH_MOVING_STEP
    `!e exp m r cap ctx. lh_active_names e exp /\ lh_binders ctx
    ==> !x y t. lh_derives exp m r cap (lh_wh ctx x y t) ==> lh_moving e x`;
  lh_check "LH_MOVING_APPS" LH_MOVING_APPS
    `!xs e t. lh_moving e (lh_apps t xs) <=> lh_moving e t`;
  lh_check "LH_TEMPORARY_CUTS" LH_TEMPORARY_CUTS
    `!e fs P. lh_fresh e (lh_names fs) /\
    (!p. P p ==> (?i zs. p = lh_apps (lh_var i) zs) \/
       (?c us zs. p = lh_call c us zs /\ MEM c (MAP lh_name fs)))
    ==> lh_inert_cuts e P`;
  lh_check "LH_HISTORY_NEUTRAL" LH_HISTORY_NEUTRAL
    `!e m r cap fs ctx P.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_binders ctx /\ lh_fresh e (lh_names fs) /\
    (!p. P p ==> (?i zs. p = lh_apps (lh_var i) zs) \/
       (?c us zs. p = lh_call c us zs /\ MEM c (MAP lh_name fs)))
    ==> lh_inert_cuts e P /\
        (!p n xs y t. P p ==>
          ~lh_derives exp m r cap (lh_wh ctx (lh_apps (lh_weaken n p) xs) y t))`;
  lh_check "LH_MOVING_PAINT" LH_MOVING_PAINT
    `!e P g n f x t. lh_inert_cuts e P /\ lh_moving e f /\
      lh_painted P g n (lh_apply f x) t
    ==> ?a b. lh_painted P g n f a /\ lh_painted P g n x b /\ t = lh_apply a b`;
  lh_check "LH_MOVING_SPINE" LH_MOVING_SPINE
    `!xs e P g n f t. lh_inert_cuts e P /\ lh_moving e f /\ lh_painted P g n (lh_apps f xs) t
    ==> ?a ys. lh_painted P g n f a /\ ALL2 (lh_painted P g n) xs ys /\ t = lh_apps a ys`;
  lh_check "LH_MOVING_CONST" LH_MOVING_CONST
    `!e f us. lh_moving e (lh_const_tm f us) <=> lh_named e f`;
  lh_check "LH_MOVING_ROLE" LH_MOVING_ROLE
    `!e exp k ks. lh_active_names e exp /\ lh_present exp ks /\ MEM k ks
    ==> lh_moving e (lh_sym exp k)`;
  lh_check "LH_MARKED_STEP_REFL" LH_MARKED_STEP_REFL
    `!k:num->A->bool w r N J G d h P g n a. lh_marked_step k w r N J G d h P g n a a`;
  lh_check "LH_MARKED_STEP_APPLY" LH_MARKED_STEP_APPLY
    `!k:num->A->bool w r N J G d h P g n e a b x y.
    lh_inert_cuts e P /\ lh_moving e a /\
    lh_marked_step k w r N J G d h P g n a b /\ lh_marked_step k w r N J G d h P g n x y
    ==> lh_marked_step k w r N J G d h P g n (lh_apply a x) (lh_apply b y)`;
  lh_check "LH_MARKED_STEP_PROJ" LH_MARKED_STEP_PROJ
    `!k:num->A->bool w r N J G d h P g n f j x y.
    lh_marked_step k w r N J G d h P g n x y
    ==> lh_marked_step k w r N J G d h P g n (lh_proj_tm f j x) (lh_proj_tm f j y)`;
  lh_check "LH_MARKED_STEP_SUCCS" LH_MARKED_STEP_SUCCS
    `!l k:num->A->bool w r N J G d h P g n e exp x y.
    lh_inert_cuts e P /\ lh_moving e (lh_sym exp lh_r_s) /\
    lh_marked_step k w r N J G d h P g n x y
    ==> lh_marked_step k w r N J G d h P g n (lh_succs exp l x) (lh_succs exp l y)`;
  lh_check "LH_MARKED_STEP_BINARY" LH_MARKED_STEP_BINARY
    `!k:num->A->bool w r N J G d h P g n e exp op a b x y.
    lh_inert_cuts e P /\ lh_moving e (lh_sym exp op) /\
    lh_marked_step k w r N J G d h P g n a b /\ lh_marked_step k w r N J G d h P g n x y
    ==> lh_marked_step k w r N J G d h P g n (lh_binary exp op a x) (lh_binary exp op b y)`;
  lh_check "LH_MARKED_STEP_FRAME" LH_MARKED_STEP_FRAME
    `!k:num->A->bool w r N J G d h P g n e exp m cap p ctx u v a x y t.
    lh_active_names e exp /\ lh_inert_cuts e P /\ lh_moving e u /\
    lh_marked_step k w r N J G d h P g n u v /\ lh_frame exp m r cap p ctx u v a x y t
    ==> lh_marked_step k w r N J G d h P g n x y`;
  lh_check "LH_MARKED_DIRECTED" LH_MARKED_DIRECTED
    `!k:num->A->bool w exp m r cap N J G ps base P g e ctx d h.
    lh_active_names e exp /\ lh_inert_cuts e P /\
    lh_marked_principals k w exp m r cap N J G ps base P g /\
    lh_paint_frame k w r N ps base ctx d h
    ==> !x y t. lh_derives exp m r cap (lh_wh ctx x y t)
        ==> lh_marked_step k w r N J G d h P g (LENGTH ctx - LENGTH ps) x y`;
  lh_check "LH_RESIDUAL_PATH" LH_RESIDUAL_PATH
    `!k:num->A->bool w exp m r cap N J G ps base P g e.
    lh_active_names e exp /\ lh_inert_cuts e P /\
    lh_marked_principals k w exp m r cap N J G ps base P g
    ==> lh_residual_steps k w exp m r cap N J G ps base P g`;
  lh_check "LH_MARKED_LIFT" LH_MARKED_LIFT
    `!k:num->A->bool w r N J G d h P g n x y base.
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_eval k w r d x = lh_eval k w r d y /\
    (!t. lh_painted P g n x t ==> ?u. lh_painted P g n y u /\
         lh_notes k w r N J G d h t = lh_notes k w r N J G d h u)
    ==> lh_marked_step k w r N J G d h P g n x y`;
  lh_check "LH_MARKED_MASK" LH_MARKED_MASK
    `!k:num->A->bool w r N J G d h P g n x y base.
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    lh_eval k w r d x = lh_eval k w r d y /\ N (lh_eval k w r d x)
    ==> lh_marked_step k w r N J G d h P g n x y`;
  lh_check "LH_MARKED_FIXED" LH_MARKED_FIXED
    `!k:num->A->bool w r N J G d h P g n x y.
    (!t. lh_painted P g n x t ==> t = x) /\
    lh_eval k w r d x = lh_eval k w r d y /\
    lh_notes k w r N J G d h x = lh_notes k w r N J G d h y
    ==> lh_marked_step k w r N J G d h P g n x y`;
  lh_check "LH_MARKED_LET" LH_MARKED_LET
    `!k:num->A->bool w r N J G d h P g n base a x b.
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_eval k w r d (lh_let a x b) = lh_eval k w r d (lh_plug x b)
    ==> lh_marked_step k w r N J G d h P g n (lh_let a x b) (lh_plug x b)`;
  lh_check "LH_MARKED_BETA" LH_MARKED_BETA
    `!k:num->A->bool w r N J G d h P g n base a x b e.
    lh_inert_cuts e P /\
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    ~(N (lh_eval k w r d (lh_lam_tm a b))) /\
    lh_eval k w r d x IN lh_el k (lh_eval k w r d a) /\
    lh_eval k w r d (lh_apply (lh_lam_tm a b) x) = lh_eval k w r d (lh_plug x b)
    ==> lh_marked_step k w r N J G d h P g n (lh_apply (lh_lam_tm a b) x) (lh_plug x b)`;
  lh_check "LH_MARKED_UNFOLD" LH_MARKED_UNFOLD
    `!k:num->A->bool w exp m r cap ctx N J G d h base P g n e p x y t.
    lh_watch k w exp m r cap ctx N J G d h /\ (!z. p z ==> lh_derives exp m r cap z) /\
    p (lh_eq ctx x y t) /\ lh_unfold exp m r cap p ctx x y t /\
    lh_inert_cuts e P /\ lh_shifted base n d /\
    (!z. P z ==> lh_eval k w r base z = w (lh_global g []) [])
    ==> lh_marked_step k w r N J G d h P g n x y`;
  lh_check "LH_MARKED_NUMERIC" LH_MARKED_NUMERIC
    `!k:num->A->bool w exp m r cap ctx N J G d h base P g n p x y t.
    lh_watch k w exp m r cap ctx N J G d h /\ (!z. p z ==> lh_derives exp m r cap z) /\
    p (lh_eq ctx x y t) /\ lh_numeric exp p ctx x y t /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) [])
    ==> lh_marked_step k w r N J G d h P g n x y`;
  lh_check "LH_MARKED_LITERAL" LH_MARKED_LITERAL
    `!k:num->A->bool w exp m r cap ctx N J G d h P g n p x y t.
    lh_watch k w exp m r cap ctx N J G d h /\ (!z. p z ==> lh_derives exp m r cap z) /\
    p (lh_eq ctx x y t) /\ lh_principal exp m r cap p ctx x y t /\ lh_literal exp x y t
    ==> lh_marked_step k w r N J G d h P g n x y`;
  lh_check "LH_MARKED_CASES" LH_MARKED_CASES
    `!k:num->A->bool w exp m r cap N J G ps base P g e.
    lh_inert_cuts e P /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!ctx d h. lh_paint_frame k w r N ps base ctx d h
       ==> lh_watch k w exp m r cap ctx N J G d h) /\
    lh_dispatch_steps k w exp m r cap N J G ps base P g
    ==> lh_marked_principals k w exp m r cap N J G ps base P g`;
  lh_check "LH_TEMPORARY_STEPS" LH_TEMPORARY_STEPS
    `!k:num->A->bool w e m r cap N J G fs ps base P g.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names fs) /\
    (!p. P p ==> (?i zs. p = lh_apps (lh_var i) zs) \/
       (?c us zs. p = lh_call c us zs /\ MEM c (MAP lh_name fs))) /\
    (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!ctx d h. lh_paint_frame k w r N ps base ctx d h
       ==> lh_watch k w exp m r cap ctx N J G d h) /\
    lh_dispatch_steps k w exp m r cap N J G ps base P g
    ==> lh_residual_steps k w exp m r cap N J G ps base P g`;;
