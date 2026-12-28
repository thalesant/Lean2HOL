(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_PAINTED_CLEAR; LH_PAINTED_ARGS; LH_PAINTED_Q_CALL;
     LH_PAINTED_Q_MAJOR; LH_PAINTED_Q_METHOD; LH_Q_SPLIT_RECORDS;
     LH_PAINTED_QUOTIENT; LH_QUOTIENT_REDEX; LH_MARKED_QUOTIENT;
     LH_ISSUED_Q_AT; LH_OVERLAY_Q; LH_SCOPE_PRIMITIVES;
     LH_SCOPE_QUOTIENTS; LH_SCOPE_DISPATCH; LH_WATCH_SORT;
     LH_WATCH_CLEAR; LH_WATCH_SELECTED; LH_SCOPE_WATCH;
     LH_WATCH_EARLIER] in
  if List.length results <> 19 || List.length (List.sort_uniq compare results) <> 19
  then failwith "stage 14 marked_quotient inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 marked_quotient result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PAINTED_CLEAR" LH_PAINTED_CLEAR
    `!xs ys k:num->A->bool w r d N f u P g n base.
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    lh_eval k w r d u = lh_eval k w r d f /\ ALL2 (lh_painted P g n) xs ys /\
    lh_clear N (lh_eval k w r d) f xs ==> lh_clear N (lh_eval k w r d) u ys`;
  lh_check "LH_PAINTED_ARGS" LH_PAINTED_ARGS
    `(!ys P g n. ALL2 (lh_painted P g n) [] ys <=> ys = []) /\
    (!ys P g n x xs. ALL2 (lh_painted P g n) (CONS x xs) ys <=>
       ?y zs. ys = CONS y zs /\ lh_painted P g n x y /\ ALL2 (lh_painted P g n) xs zs)`;
  lh_check "LH_PAINTED_Q_CALL" LH_PAINTED_Q_CALL
    `!k:num->A->bool w old r d N base P g n c us xs t.
    lh_inert_cuts old P /\ lh_named old c /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    lh_clear N (lh_eval k w r d) (lh_const_tm c us) xs /\
    lh_painted P g n (lh_call c us xs) t
    ==> ?ys. t = lh_call c us ys /\ lh_clear N (lh_eval k w r d) (lh_const_tm c us) ys /\
              ALL2 (lh_painted P g n) xs ys`;
  lh_check "LH_PAINTED_Q_MAJOR" LH_PAINTED_Q_MAJOR
    `!k:num->A->bool w old e r d N G base P g n j u a rel x f t.
    lh_active_names old e /\ lh_qmajor e f /\ lh_inert_cuts old P /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    lh_q_context N (lh_eval k w r d) G e r j u a rel x f /\
    lh_painted P g n (lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x]) t
    ==> ?a1 rel1 x1. t = lh_call (lh_id_of e lh_r_mk) [u] [a1;rel1;x1] /\
         lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_mk) [u]) [a1;rel1;x1] /\
         lh_painted P g n x x1`;
  lh_check "LH_PAINTED_Q_METHOD" LH_PAINTED_Q_METHOD
    `!k:num->A->bool w old e r d N G base P g n j u a rel x f t m.
    lh_moving old f /\ lh_inert_cuts old P /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    lh_q_context N (lh_eval k w r d) G e r j u a rel x f /\ lh_painted P g n f t /\
    ((?b. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;m]) \/
     (?v b h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;m;h]))
    ==> ?a1 rel1 m1. lh_painted P g n m m1 /\
       ((?b. t = lh_call (lh_id_of e lh_r_qind) [u] [a1;rel1;b;m1] /\
         G (lh_global (lh_id_of e lh_r_qind) [lh_leval r u]) = lh_q_bank N j 1 /\
         lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_qind) [u]) [a1;rel1;b;m1]) \/
        (?v b h. t = lh_call (lh_id_of e lh_r_qlift) [u;v] [a1;rel1;b;m1;h] /\
         G (lh_global (lh_id_of e lh_r_qlift) [lh_leval r u;lh_leval r v]) = lh_q_bank N j 2 /\
         lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_qlift) [u;v]) [a1;rel1;b;m1;h]))`;
  lh_check "LH_Q_SPLIT_RECORDS" LH_Q_SPLIT_RECORDS
    `!k:num->A->bool w r d N J G h e j u a rel x f y a1 rel1.
    (!i. lh_admissible N (d i) (h i)) /\
    G (lh_global (lh_id_of e lh_r_mk) [lh_leval r u]) = lh_q_bank N j 0 /\
    lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_mk) [u]) [a;rel;x] /\
    ((?p g. f = lh_call (lh_id_of e lh_r_qind) [u] [a1;rel1;p;g] /\
           G (lh_global (lh_id_of e lh_r_qind) [lh_leval r u]) = lh_q_bank N j 1 /\
           lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_qind) [u]) [a1;rel1;p;g] /\ y = lh_apply g x) \/
     (?v b l z. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a1;rel1;b;l;z] /\
           G (lh_global (lh_id_of e lh_r_qlift) [lh_leval r u;lh_leval r v]) = lh_q_bank N j 2 /\
           lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e lh_r_qlift) [u;v]) [a1;rel1;b;l;z] /\ y = lh_apply l x))
    ==> lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h)
         (lh_apply f (lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x])) y`;
  lh_check "LH_PAINTED_QUOTIENT" LH_PAINTED_QUOTIENT
    `!k:num->A->bool w old e r d N J G h base P g n j u a rel x f m v.
    let z = lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x] in
    lh_active_names old e /\ lh_qmajor e f /\ lh_inert_cuts old P /\ lh_moving old f /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    lh_q_context N (lh_eval k w r d) G e r j u a rel x f /\ lh_painted P g n (lh_apply f z) v /\
    ((?b. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;m]) \/
     (?v b h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;m;h]))
    ==> ?v1. lh_painted P g n (lh_apply m x) v1 /\
             lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h) v v1`;
  lh_check "LH_QUOTIENT_REDEX" LH_QUOTIENT_REDEX
    `!k:num->A->bool w e m r cap ctx N G d p x y t.
    lh_quot_observers k w e m r cap ctx N G d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\ lh_quot_beta e m r cap p ctx x y t
    ==> ?u a rel z f method1 j.
         x = lh_apply f (lh_call (lh_id_of e lh_r_mk) [u] [a;rel;z]) /\
         y = lh_apply method1 z /\ lh_qmajor e f /\
         lh_q_context N (lh_eval k w r d) G e r j u a rel z f /\
         ((?b. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;method1]) \/
          (?v b h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;method1;h]))`;
  lh_check "LH_MARKED_QUOTIENT" LH_MARKED_QUOTIENT
    `!k:num->A->bool w old e m r cap ctx N J G d h base P g n p x y t.
    lh_watch k w e m r cap ctx N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
    p (lh_eq ctx x y t) /\ lh_quot_beta e m r cap p ctx x y t /\
    lh_quot_observers k w e m r cap ctx N G d /\ lh_active_names old e /\ lh_inert_cuts old P /\
    lh_shifted base n d /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) [])
    ==> lh_marked_step k w r N J G d h P g n x y`;
  lh_check "LH_ISSUED_Q_AT" LH_ISSUED_Q_AT
    `!k:num->A->bool w e N J d tag D G old.
    lh_issued_notes k w e N J d tag D G /\ lh_includes old e
    ==> lh_q_entries old N G tag`;
  lh_check "LH_OVERLAY_Q" LH_OVERLAY_Q
    `!old e wide P:lh_symbol->A lh_note->bool N c ns note j.
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prepared old /\ lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_static old e /\ lh_same_keys old e /\ lh_q_entries old N P j
    ==> lh_q_entries e N G j`;
  lh_check "LH_SCOPE_PRIMITIVES" LH_SCOPE_PRIMITIVES
    `!k:num->A->bool y w old m r cap wide.
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    lh_prepared old /\ lh_fresh old (lh_names wide) /\ lh_prior_uses k y old /\
    lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_primitives_ready k w e m r cap /\ lh_q_domains k w e m r cap`;
  lh_check "LH_SCOPE_QUOTIENTS" LH_SCOPE_QUOTIENTS
    `!k:num->A->bool v public N J u j D P y w old m r cap wide c ns note.
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let G = lh_overlay P wide (lh_global c ns) note in
    oc_sizes k /\ (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    lh_issued_notes k v public N J u j D P /\ lh_includes old public /\
    lh_prepared old /\ lh_fresh old (lh_names wide) /\ ~lh_named old c /\
    lh_prior_uses k y old /\ lh_agrees (lh_vocab old) y w /\ lh_live k e w
    ==> lh_primitives_ready k w e m r cap /\ lh_q_entries e N G j /\
        (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d)`;
  lh_check "LH_SCOPE_DISPATCH" LH_SCOPE_DISPATCH
    `!k:num->A->bool w old e m r cap N J G ps base P g.
    lh_inert_cuts old P /\ (!z. P z ==> lh_eval k w r base z = w (lh_global g []) []) /\
    lh_active_names old e /\ lh_projection_calls k w old e m r cap N J G /\
    (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
    (!ctx d h. lh_paint_frame k w r N ps base ctx d h ==> lh_watch k w e m r cap ctx N J G d h) /\
    (!ctx d h p x y t. lh_paint_frame k w r N ps base ctx d h /\
        (!z. p z ==> lh_derives e m r cap z) /\ p (lh_eq ctx x y t) /\ lh_iota e m r cap p ctx x y t
        ==> lh_marked_step k w r N J G d h P g (LENGTH ctx - LENGTH ps) x y)
    ==> lh_dispatch_steps k w e m r cap N J G ps base P g`;
  lh_check "LH_WATCH_SORT" LH_WATCH_SORT
    `!k:num->A->bool w e m r cap ctx N J G d h x y u.
    lh_watch k w e m r cap ctx N J G d h /\ lh_derives e m r cap (lh_eq ctx x y (lh_sort_tm u))
    ==> ~N (lh_eval k w r d y)`;
  lh_check "LH_WATCH_CLEAR" LH_WATCH_CLEAR
    `!k:num->A->bool w e m r cap ctx N J G d h f us xs u.
    lh_watch k w e m r cap ctx N J G d h /\
    lh_prefix e m r cap (lh_derives e m r cap) ctx f us xs (lh_sort_tm u)
    ==> lh_clear N (lh_eval k w r d) (lh_const_tm f us) xs`;
  lh_check "LH_WATCH_SELECTED" LH_WATCH_SELECTED
    `!k:num->A->bool w e m r cap wide ps N J P label i.
    let key = lh_global (lh_name (EL i wide)) (list_of_seq r m) in
    let note = lh_header_mark k N (label i) (w key []) (LENGTH (lh_indices (EL i wide))) (LENGTH ps) in
    let H = lh_overlay P wide key note in
    (!ctx d. lh_binders ctx /\ lh_fits k w r ctx d ==>
        lh_watch k w e m r cap ctx N J H d (\j. {}))
    ==> lh_selected_scope k w e m r cap wide ps N J H label i`;
  lh_check "LH_SCOPE_WATCH" LH_SCOPE_WATCH
    `!k:num->A->bool w old e m r cap ctx N J G d h.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders ctx /\ lh_fits k w r ctx d /\
    lh_primitives_ready k w e m r cap /\ (lh_present e lh_nat_roles ==> lh_num_mask k w e N) /\
    lh_quot_observers k w e m r cap ctx N G d /\
    (lh_present e lh_text_roles ==> lh_string_notes k w e r N J G d h) /\
    (!i. lh_admissible N (d i) (h i)) /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7) /\
    (!c n us b a. lh_decl e m r cap c us a /\ MEM (lh_delta c n b) e
        ==> G (lh_global c (MAP (lh_leval r) us)) =
            lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)) /\
    lh_peer_installed k w e m r cap ctx N J G d h /\
    lh_projection_calls k w old e m r cap N J G
    ==> lh_watch k w e m r cap ctx N J G d h`;
  lh_check "LH_WATCH_EARLIER" LH_WATCH_EARLIER
    `!k:num->A->bool w old m r cap wide ps base g N J P note.
    let e = APPEND old (lh_permit r (lh_headers m wide)) in
    let G = lh_overlay P wide (lh_global g []) note in
    oc_sizes k /\ lh_live k e w /\ ~lh_named e g /\ (!z. lh_pure (P z)) /\
    lh_prepared old /\ lh_indexed old /\ lh_projection_calls k w old e m r cap N J G /\
    (!ctx d. lh_fits k w r ctx d ==> lh_quot_observers k w e m r cap ctx N G d) /\
    (!ctx d h. lh_paint_frame k w r N ps base ctx d h ==> lh_watch k w e m r cap ctx N J G d h) /\
    (!Q ctx d h p x y t. lh_inert_cuts old Q /\
        (!z. Q z ==> lh_eval k w r base z = w (lh_global g []) []) /\
        lh_paint_frame k w r N ps base ctx d h /\
        (!z. p z ==> lh_derives e m r cap z) /\ p (lh_eq ctx x y t) /\ lh_iota e m r cap p ctx x y t
        ==> lh_marked_step k w r N J G d h Q g (LENGTH ctx - LENGTH ps) x y)
    ==> lh_earlier_observer k w old m r cap N J G wide ps base g`;;
