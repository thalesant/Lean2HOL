(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_MAKE; LH_TWO_RECORD; LH_TWO_ROOTS;
     LH_TWO_FIBRES; LH_TWO_ROOT; LH_READ_HEADER_LABEL;
     LH_RESTORED_LOADED; LH_INVARIANT_PREFIX; LH_TRACK_MAKE;
     LH_LOCAL_MAKE; LH_TWO_CHECK; LH_TWO_GRANTS;
     LH_TWO_SELECTED; LH_TWO_RESTORE; LH_TWO_CASE;
     LH_TWO_FIBRES_AT; LH_TWO_ROOT_FIBRES; LH_TWO_ADVANCE_ROOT] in
  if List.length results <> 18 || List.length (List.sort_uniq compare results) <> 18
  then failwith "stage 14 two_roots inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 two_roots result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_READ_HEADER_LABEL" LH_READ_HEADER_LABEL
    `!k:num->A->bool h r p d s.
    oc_sizes k /\ lh_data k h (lh_tag k 9 [r;p]) d s /\
    lh_ind_carrier k r p s
    ==> SND (lh_view k (EL 1 (SND (lh_view k
          (lh_ty k h (lh_tag k 9 [r;p]) d s))))) = [r;p]`;
  lh_check "LH_RESTORED_LOADED" LH_RESTORED_LOADED
    `!k:num->A->bool w u e m r cap fs ps h xs d c public.
    lh_prepared e /\ lh_agrees (lh_vocab e) w u /\
    lh_check_families e m r cap fs ps h /\
    (!z. lh_index_domain k w r d fs z ==>
         lh_loaded_code k u r m fs xs d c z = public z) /\
    (!z. lh_index_domain k w r d fs z ==> c z = public z)
    ==> lh_loaded_code k u r m fs xs d c = c`;
  lh_check "LH_INVARIANT_PREFIX" LH_INVARIANT_PREFIX
    `!l k:num->A->bool handler raw cap invp xs e w.
    oc_sizes k /\ lh_preserves_history k handler raw cap invp /\ invp xs e w /\
    lh_live k e w /\ lh_indexed e /\ lh_program lh_catalog cap e l /\
    lh_ax k raw handler e w l
    ==> invp (APPEND xs l) (lh_record_run e l) (lh_build k raw handler e w l)`;
  lh_check "LH_TRACK_MAKE" LH_TRACK_MAKE
    `!k:num->A->bool h r d t a.
    oc_sizes k /\ 0 < h /\ lh_track k h r d t a
    ==> a IN lh_class k h /\ lh_valid k r /\ lh_valid k (lh_series k t) /\
        (!j ys. lh_make k h a j ys =
                lh_node k (lh_tuple k [r;lh_series k t;lh_nat k j]) ys)`;
  lh_check "LH_LOCAL_MAKE" LH_LOCAL_MAKE
    `!k:num->A->bool h f us m args js cs a t.
    oc_sizes k /\ 0 < h /\ lh_local_laws k h (lh_family k f us m h) args js cs a t
    ==> a IN lh_class k h /\
        (!x. x IN lh_el k a <=>
             ?j ys. j < LENGTH cs /\ SND (EL j cs) js ys /\ x = lh_make k h a j ys) /\
        (!j ys. ALL (lh_valid k) ys
          ==> lh_public_node k (lh_make k h a j ys) f j ys /\
              (!i. lh_select_field k i (lh_make k h a j ys) = EL i ys))`;
  lh_check "LH_TWO_CHECK" LH_TWO_CHECK
    `!r. lh_step_check lh_catalog 3 [] (lh_two_record r) /\
        lh_record_out [] (lh_two_record r) = lh_permit r lh_two_out`;
  lh_check "LH_TWO_GRANTS" LH_TWO_GRANTS
    `!r. MEM (lh_checked 0 []) (lh_contribution (lh_two_record r)) /\
        MEM (lh_checked 1 []) (lh_contribution (lh_two_record r)) /\
        MEM (lh_checked 2 []) (lh_contribution (lh_two_record r))`;
  lh_check "LH_TWO_SELECTED" LH_TWO_SELECTED
    `!r. let a = lh_two_record r in
       lh_install [] 0 (lh_select_levels [] a []) (lh_select_cap [] a)
         [lh_two_family] [] [] [lh_two_family] lh_two_views [lh_two_pack] lh_two_out`;
  lh_check "LH_TWO_RESTORE" LH_TWO_RESTORE
    `!k:num->A->bool r cap a b.
    let v = lh_two_roots k r cap in
    oc_sizes k /\
    lh_install [] 0 r cap [lh_two_family] [] [] [lh_two_family]
                  lh_two_views [lh_two_pack] lh_two_out /\
    a IN lh_class k 0 /\ b IN lh_class k 0
    ==> ?t. lh_local_laws k (SUC 0) (lh_family k 0 [] 0 (SUC 0)) [] [a;b]
       (lh_ctor_meanings k v r (\i. lh_star k) lh_two_family)
       (lh_run_args k (v (lh_global 0 []) []) [a;b]) t`;
  lh_check "LH_TWO_CASE" LH_TWO_CASE
    `!k:num->A->bool v r d a b j ys.
    let cs = lh_ctor_meanings k v r d lh_two_family in
    oc_sizes k /\ a IN lh_class k 0 /\ b IN lh_class k 0
    ==> (j < LENGTH cs /\ SND (EL j cs) [a;b] ys <=> j = 0 /\ ys = [a;b])`;
  lh_check "LH_TWO_FIBRES_AT" LH_TWO_FIBRES_AT
    `!k:num->A->bool r cap.
    oc_sizes k /\
    lh_install [] 0 r cap [lh_two_family] [] [] [lh_two_family]
                  lh_two_views [lh_two_pack] lh_two_out
    ==> lh_two_fibres k (lh_two_roots k r cap (lh_global 0 []) [])`;
  lh_check "LH_TWO_ROOT_FIBRES" LH_TWO_ROOT_FIBRES
    `!k:num->A->bool r. oc_sizes k ==> lh_two_fibres k (lh_two_root k r)`;
  lh_check "LH_TWO_ADVANCE_ROOT" LH_TWO_ADVANCE_ROOT
    `!k:num->A->bool raw next r.
    lh_advance k raw (lh_with_roots k next) [] (lh_initial k) (lh_two_record r)
      (lh_global 0 []) [] = lh_two_root k r`;;
