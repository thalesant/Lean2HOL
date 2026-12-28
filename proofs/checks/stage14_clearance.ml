(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_NUMERAL_SOURCE; LH_ROLE_MASK; LH_NUMERAL_TRANSACTION;
     LH_NUMERAL_PROGRAM; LH_CLOSED_INSTALL; LH_CLOSED_DATA;
     LH_CLOSED_RECORD; LH_CLOSED_CARRIER; LH_ROLE_NUM_MASK;
     LH_MASKED_CARRIER; LH_HISTORY_CLEARANCE; LH_CLASS_UNMASKED;
     LH_MK_UNMASKED; LH_SPINE_BEFORE_LAST] in
  if List.length results <> 14 || List.length (List.sort_uniq compare results) <> 14
  then failwith "stage 14 clearance inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 clearance result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_NUMERAL_TRANSACTION" LH_NUMERAL_TRANSACTION
    `!tx e r cap items op c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items /\ (op = lh_r_nat \/ op = lh_r_bool)
    ==> lh_numeral_source e c`;
  lh_check "LH_NUMERAL_PROGRAM" LH_NUMERAL_PROGRAM
    `!l cap e. lh_program lh_catalog cap e l /\
    (!op c. MEM (lh_roleof op c) e /\ (op = lh_r_nat \/ op = lh_r_bool)
       ==> lh_numeral_source e c)
    ==> !op c. MEM (lh_roleof op c) (lh_record_run e l) /\
               (op = lh_r_nat \/ op = lh_r_bool)
            ==> lh_numeral_source (lh_record_run e l) c`;
  lh_check "LH_CLOSED_INSTALL" LH_CLOSED_INSTALL
    `!cap e a fs keys hits wide vs packs.
    let b = lh_select_levels e a [] in
    lh_step_check lh_catalog cap e a /\
    FST a = lh_inductives 0 fs keys hits wide vs packs
    ==> lh_install e 0 b (lh_select_cap e a) fs keys hits wide vs packs
           (APPEND e (FST (SND a))) /\
        (!f. MEM f fs ==> MEM (lh_checked (lh_name f) []) (lh_contribution a))`;
  lh_check "LH_CLOSED_DATA" LH_CLOSED_DATA
    `!k:num->A->bool y e b cap c cs wide vs w.
    let f = lh_fam c [] [] (lh_succ lh_zero) cs in
    lh_data_at k y e 0 b cap [f] wide vs /\
    lh_agrees (lh_vocab (APPEND e (lh_permit b (lh_headers 0 [f]))))
      (lh_root_table k y e 0 b cap [f] wide (lh_pars (HD [f])) (lh_height (HD [f])) vs) w
    ==> ?a. lh_local_laws k 1 (lh_family k c [] 0 1) [] []
          (lh_ctor_meanings k w b (\j. lh_star k) f) (w (lh_global c []) []) a`;
  lh_check "LH_CLOSED_RECORD" LH_CLOSED_RECORD
    `!k:num->A->bool raw next cap xs a ys c cs keys hits wide vs packs.
    let f = lh_fam c [] [] (lh_succ lh_zero) cs and handler = lh_with_roots k next in
    let l = APPEND xs (CONS a ys) and old = lh_record_run [] xs in
    let b = lh_select_levels old a [] and w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\
    FST a = lh_inductives 0 [f] keys hits wide vs packs
    ==> ?t. lh_local_laws k 1 (lh_family k c [] 0 1) [] []
          (lh_ctor_meanings k w b (\j. lh_star k) f) (w (lh_global c []) []) t`;
  lh_check "LH_CLOSED_CARRIER" LH_CLOSED_CARRIER
    `!k:num->A->bool raw next cap l c.
    let handler = lh_with_roots k next in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\ lh_numeral_source (lh_record_run [] l) c
    ==> ?p s. lh_ind_carrier k (lh_family k c [] 0 1) p s /\
              lh_el k (w (lh_global c []) []) = lh_elts k s`;
  lh_check "LH_ROLE_NUM_MASK" LH_ROLE_NUM_MASK
    `!k:num->A->bool w e. lh_present e lh_nat_roles
    ==> lh_num_mask k w e (lh_role_mask k w e)`;
  lh_check "LH_MASKED_CARRIER" LH_MASKED_CARRIER
    `!k:num->A->bool raw next cap l x.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\ lh_role_mask k w e x
    ==> ?c p s. ((lh_present e lh_nat_roles /\ c = lh_id_of e lh_r_nat) \/
                 (lh_present e lh_bool_roles /\ c = lh_id_of e lh_r_bool)) /\
                lh_ind_carrier k (lh_family k c [] 0 1) p s /\ x IN lh_elts k s`;
  lh_check "LH_HISTORY_CLEARANCE" LH_HISTORY_CLEARANCE
    `!k:num->A->bool raw next cap l.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let N = lh_role_mask k (lh_prefix_table k raw handler l) e in
    lh_prefix_ready k raw handler cap l
    ==> (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
        (!n us m h p s x.
          lh_ind_carrier k (lh_family k n us m h) p s /\ x IN lh_elts k s /\
          (lh_present e lh_nat_roles ==> ~(n = lh_id_of e lh_r_nat)) /\
          (lh_present e lh_bool_roles ==> ~(n = lh_id_of e lh_r_bool)) ==> ~N x)`;
  lh_check "LH_CLASS_UNMASKED" LH_CLASS_UNMASKED
    `!k:num->A->bool N h z.
    oc_sizes k /\ z IN lh_class k h /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7)
    ==> ~N z`;
  lh_check "LH_MK_UNMASKED" LH_MK_UNMASKED
    `!k:num->A->bool N i a r x.
    oc_sizes k /\ a IN lh_class k i /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7)
    ==> ~N (lh_mk k i a r x)`;
  lh_check "LH_SPINE_BEFORE_LAST" LH_SPINE_BEFORE_LAST
    `!xs k:num->A->bool w e m r cap g N d p f a b z.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!x. p x ==> lh_derives e m r cap x) /\
    lh_spine r cap p g f a (APPEND xs [z]) b
    ==> lh_clear N (lh_eval k w r d) f xs`;;
