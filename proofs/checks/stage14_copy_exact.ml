(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_EXACT_CALL; LH_RECORD_CTOR_GRANT; LH_COPY_CTOR_DECL;
     LH_ALIGN_REBASE; LH_SITE_PARAMETERS; LH_SITE_EXACT;
     LH_SITE_MEANING; LH_SITE_CALL; LH_KEPT_EXACT;
     LH_COPY_EXACT] in
  if List.length results <> 10 || List.length (List.sort_uniq compare results) <> 10
  then failwith "stage 14 copy_exact inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 copy_exact result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_RECORD_CTOR_GRANT" LH_RECORD_CTOR_GRANT
    `!limit e a m fs ks hits wide vs packs f c ns sigs.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs /\ MEM c (lh_ctors f) /\
    LENGTH ns = m /\ MEM (lh_checked (lh_name f) ns) (lh_contribution a) /\
    lh_same_keys (lh_record_out e a) sigs
    ==> MEM (lh_sig (lh_cname c) m (lh_con_type m f c)) sigs /\
        MEM (lh_checked (lh_cname c) ns) sigs`;
  lh_check "LH_COPY_CTOR_DECL" LH_COPY_CTOR_DECL
    `!l cap sigs m r bound ps h fs us qs f c.
    lh_program lh_catalog cap [] l /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    lh_copy_guards (lh_record_run [] l) sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ MEM c (lh_ctors f)
    ==> lh_decl sigs m r bound (lh_cname c) us
          (lh_inst (lh_actuals us) (lh_con_type (LENGTH us) f c))`;
  lh_check "LH_ALIGN_REBASE" LH_ALIGN_REBASE
    `!ps k:num->A->bool w v e m b cap g qs d xs u.
    lh_prepared e /\ lh_agrees (lh_vocab e) w v /\
    lh_align b cap (lh_derives e m b cap) g ps qs /\
    lh_walk_fields k w b d ps xs u
    ==> lh_walk_fields k v b d ps xs u`;
  lh_check "LH_SITE_PARAMETERS" LH_SITE_PARAMETERS
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js xs u.
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    lh_walk_fields k w b (\i. lh_star k) ps xs u
    ==> lh_walk_fields k v b (\i. lh_star k) qs xs u`;
  lh_check "LH_SITE_EXACT" LH_SITE_EXACT
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js xs u ix ys.
    let key = list_of_seq b m in
    let a = lh_run_args k (y (lh_global (lh_name f) key) []) (APPEND xs ix) in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    y (lh_global c key) [] = lh_constructor k v m b h f j (lh_con c qs ds js) /\
    lh_walk_fields k w b (\i. lh_star k) ps xs u /\
    SND (lh_ctor_meaning k v b u (lh_con c qs ds js)) ix ys
    ==> lh_run_args k (y (lh_global c key) []) (APPEND xs ys) =
          lh_make k (lh_leval b h) a j ys /\
        lh_make k (lh_leval b h) a j ys IN lh_el k a`;
  lh_check "LH_SITE_MEANING" LH_SITE_MEANING
    `!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d u.
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    list_of_seq r m = list_of_seq b m /\
    (!i. i < LENGTH (lh_pars f) ==> d i = u i)
    ==> lh_ctor_meaning k y r d (EL j (lh_ctors f)) =
        lh_ctor_meaning k v b u (lh_con c qs ds js)`;
  lh_check "LH_SITE_CALL" LH_SITE_CALL
    `!k:num->A->bool w v y e b cap fs ps h f j c qs ds js r d us args u.
    let m = LENGTH us in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    list_of_seq b m = MAP (lh_leval r) us /\
    y (lh_global c (list_of_seq b m)) [] = lh_constructor k v m b h f j (lh_con c qs ds js) /\
    lh_walk_fields k w b (\i. lh_star k) ps (MAP (lh_eval k y r d) args) u /\
    (!i. i < LENGTH (lh_pars f) ==> lh_eval k y r d (lh_feed lh_var args i) = u i)
    ==> lh_exact_call k y r d f j us args`;
  lh_check "LH_KEPT_EXACT" LH_KEPT_EXACT
    `!k:num->A->bool y sigs n r bound g d f j us args t.
    ~MEM lh_templates sigs /\ lh_keeps_ctor k y sigs f j /\
    lh_decl sigs n r bound (lh_cname (EL j (lh_ctors f))) us t /\
    lh_k52 sigs n r bound g us args f /\
    lh_realization k y sigs n r bound /\ lh_fits k y r g d
    ==> lh_exact_call k y r d f j us args`;
  lh_check "LH_COPY_EXACT" LH_COPY_EXACT
    `!k:num->A->bool y l cap sigs m r bound ps h fs us qs f j d.
    lh_program lh_catalog cap [] l /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    lh_copy_guards (lh_record_run [] l) sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    lh_keeps_ctor k y sigs f j /\ lh_realization k y sigs m r bound /\
    lh_fits k y r ps d
    ==> lh_exact_call k y r d f j us qs`;;
