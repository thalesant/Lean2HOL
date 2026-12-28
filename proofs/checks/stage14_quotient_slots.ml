(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_Q_ENTRIES; LH_Q_BUILD_SLOT; LH_HISTORY_Q_RESPONSES;
     LH_Q_BANK_PURE; LH_TYPED_PREFIX_VALUES; LH_Q_MAJOR_CLEAR;
     LH_Q_SITES; LH_Q_ENTRY; LH_Q_BEFORE;
     LH_Q_BANK_OBSERVERS] in
  if List.length results <> 10 || List.length (List.sort_uniq compare results) <> 10
  then failwith "stage 14 quotient_slots inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 quotient_slots result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_Q_BUILD_SLOT" LH_Q_BUILD_SLOT
    `!N:A->bool j a r x sa sr sx.
    lh_admissible N a sa /\ lh_admissible N r sr /\ lh_admissible N x sx
    ==> lh_asks [a;r;x] [sa;sr;sx] (lh_q_bank N j 0) =
        lh_build_notes j [x] (IMAGE (\t. 0,t) sx)`;
  lh_check "LH_HISTORY_Q_RESPONSES" LH_HISTORY_Q_RESPONSES
    `!N:A->bool j a r x z out b f h sa sr sx ta tr tb tf th.
    let major = lh_mask N z (lh_asks [a;r;x] [sa;sr;sx] (lh_q_bank N j 0)) in
    ~N z /\ lh_admissible N a sa /\ lh_admissible N r sr /\ lh_admissible N x sx /\
    lh_admissible N a ta /\ lh_admissible N r tr /\
    lh_admissible N b tb /\ lh_admissible N f tf ==>
    lh_mask N out (lh_asks [a;r;b;f;z] [ta;tr;tb;tf;major] (lh_q_bank N j 1)) =
      lh_mask N out (lh_ask tf x sx) /\
    (lh_admissible N h th ==>
     lh_mask N out (lh_asks [a;r;b;f;h;z] [ta;tr;tb;tf;th;major] (lh_q_bank N j 2)) =
      lh_mask N out (lh_ask tf x sx))`;
  lh_check "LH_Q_BANK_PURE" LH_Q_BANK_PURE
    `!N:A->bool j slot. lh_pure (lh_q_bank N j slot)`;
  lh_check "LH_TYPED_PREFIX_VALUES" LH_TYPED_PREFIX_VALUES
    `!k:num->A->bool w e m r cap p g d f us xs t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_prefix e m r cap p g f us xs t
    ==> lh_supplied_prefix k w e m r cap d f us xs t`;
  lh_check "LH_Q_MAJOR_CLEAR" LH_Q_MAJOR_CLEAR
    `!k:num->A->bool w e m r cap p g d N u a rel x q f.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\ lh_q_domains k w e m r cap /\ lh_qmajor e f /\
    lh_prefix e m r cap p g (lh_id_of e lh_r_mk) [u] [a;rel;x] q
    ==> lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_mk) [u]) [a;rel;x]`;
  lh_check "LH_Q_SITES" LH_Q_SITES
    `!e m r cap p g u a rel z f t.
    lh_qmajor e f /\
    ((?b h. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;h] /\
       lh_prefix e m r cap p g (lh_id_of e lh_r_qind) [u] [a;rel;b;h;z] t) \/
     (?v b l h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h] /\
       lh_prefix e m r cap p g (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h;z] t))
    ==> lh_present e [lh_r_mk] /\
        (!b h. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;h] ==>
          lh_present e [lh_r_qind] /\
          lh_prefix e m r cap p g (lh_id_of e lh_r_qind) [u] [a;rel;b;h;z] t) /\
        (!v b l h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h] ==>
          lh_present e [lh_r_qlift] /\
          lh_prefix e m r cap p g (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h;z] t)`;
  lh_check "LH_Q_ENTRY" LH_Q_ENTRY
    `!e m r cap p g N:A->bool G j op us xs t slot.
    ~MEM lh_templates e /\ lh_q_entries e N G j /\
    ((op = lh_r_mk /\ slot = 0) \/ (op = lh_r_qind /\ slot = 1) \/
      (op = lh_r_qlift /\ slot = 2)) /\
    lh_present e [op] /\ lh_prefix e m r cap p g (lh_id_of e op) us xs t
    ==> G (lh_global (lh_id_of e op) (MAP (lh_leval r) us)) = lh_q_bank N j slot`;
  lh_check "LH_Q_BEFORE" LH_Q_BEFORE
    `!k:num->A->bool w e m r cap p g d N G j op us xs z t slot.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!x. p x ==> lh_derives e m r cap x) /\
    ~MEM lh_templates e /\ lh_q_entries e N G j /\
    ((op = lh_r_qind /\ slot = 1) \/ (op = lh_r_qlift /\ slot = 2)) /\
    lh_present e [op] /\
    lh_prefix e m r cap p g (lh_id_of e op) us (APPEND xs [z]) t
    ==> G (lh_global (lh_id_of e op) (MAP (lh_leval r) us)) = lh_q_bank N j slot /\
        lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e op) us) xs`;
  lh_check "LH_Q_BANK_OBSERVERS" LH_Q_BANK_OBSERVERS
    `!k:num->A->bool w e m r cap g d N G j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    lh_q_domains k w e m r cap /\ ~MEM lh_templates e /\ lh_q_entries e N G j
    ==> lh_quot_observers k w e m r cap g N G d`;;
