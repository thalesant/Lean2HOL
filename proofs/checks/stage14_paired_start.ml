(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_SCAN_OBSERVERS; LH_VISIBLE_AT; LH_PAIRED_TERMS;
     LH_AFTER_SCAN; LH_EARLIER_OBSERVER; LH_VISIBLE_PARTS;
     LH_WRITTEN_COMPARE; LH_EXPANDED_COMPARE; LH_SELECTED_COMPARE;
     LH_ERASED_COMPARE; LH_SPECIAL_NODES; LH_SCAN_CONGRUENCE;
     LH_COMPARE_NODE; LH_COMPARE_VAR; LH_COMPARE_PROJ;
     LH_PAIRED_START; LH_ITER_EMPTY; LH_FIELD_START;
     LH_HISTORY_PAINTED_START; LH_DESCENT_READY; LH_PLACED_DESCENT] in
  if List.length results <> 21 || List.length (List.sort_uniq compare results) <> 21
  then failwith "stage 14 paired_start inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 paired_start result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_VISIBLE_PARTS" LH_VISIBLE_PARTS
    `(!e old p0 q0 hits0 m keys r0 now later p q hits s rho n a z.
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_apply a z)
    ==> lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n a /\
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n z) /\
   (!e old p0 q0 hits0 m keys r0 now later p q hits s rho n a z.
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_lam_tm a z)
    ==> lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n a /\
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho (SUC n) z) /\
   (!e old p0 q0 hits0 m keys r0 now later p q hits s rho n a z.
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_pi_tm a z)
    ==> lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n a /\
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho (SUC n) z) /\
   (!e old p0 q0 hits0 m keys r0 now later p q hits s rho n a z b.
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_let a z b)
    ==> lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n a /\
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n z /\
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho (SUC n) b) /\
   (!e old p0 q0 hits0 m keys r0 now later p q hits s rho n f i a.
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_proj_tm f i a)
    ==> lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n a)`;
  lh_check "LH_WRITTEN_COMPARE" LH_WRITTEN_COMPARE
    `!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n t d h u j.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j
    ==> lh_decorated k w r0 N J G d h t =
        lh_decorated k v r N K H u j (lh_special_term s rho n t)`;
  lh_check "LH_EXPANDED_COMPARE" LH_EXPANDED_COMPARE
    `!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n t d h u j.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j
    ==> lh_decorated k w r0 N J G d h (lh_scanned_term e old p0 q0 n t) =
        lh_decorated k v r N K H u j (lh_special_term s rho n t)`;
  lh_check "LH_SELECTED_COMPARE" LH_SELECTED_COMPARE
    `!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n t d h u j.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j /\
    lh_target_at now later p q hits s rho B n t
    ==> lh_decorated k w r0 N J G d h (lh_const_tm g []) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n t)`;
  lh_check "LH_ERASED_COMPARE" LH_ERASED_COMPARE
    `!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n t d h u j xs ys limit.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j /\
    lh_program lh_catalog limit [] (APPEND xs ys) /\
    e = lh_record_run [] xs /\ now = lh_record_run [] (APPEND xs ys) /\
    ~lh_target_at now later p q hits s rho B n t /\
    ((?C. lh_appears now later p q n (lh_special_term s rho n t) C) \/
     (?C. lh_appears e old p0 q0 n t C))
    ==> lh_decorated k w r0 N J G d h (lh_scanned_term e old p0 q0 n t) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n t)`;
  lh_check "LH_SPECIAL_NODES" LH_SPECIAL_NODES
    `(!s rho n a b. lh_special_term s rho n (lh_apply a b) =
      lh_apply (lh_special_term s rho n a) (lh_special_term s rho n b)) /\
   (!s rho n a b. lh_special_term s rho n (lh_lam_tm a b) =
      lh_lam_tm (lh_special_term s rho n a) (lh_special_term s rho (SUC n) b)) /\
   (!s rho n a b. lh_special_term s rho n (lh_pi_tm a b) =
      lh_pi_tm (lh_special_term s rho n a) (lh_special_term s rho (SUC n) b)) /\
   (!s rho n a z b. lh_special_term s rho n (lh_let a z b) =
      lh_let (lh_special_term s rho n a) (lh_special_term s rho n z) (lh_special_term s rho (SUC n) b)) /\
   (!s rho n f i a. lh_special_term s rho n (lh_proj_tm f i a) =
      lh_proj_tm f i (lh_special_term s rho n a))`;
  lh_check "LH_SCAN_CONGRUENCE" LH_SCAN_CONGRUENCE
    `!k:num->A->bool w v r0 r N J G K H d h u j a a' b b' z z'.
    let L = lh_decorated k w r0 N J G d h and R = lh_decorated k v r N K H u j in
    L a = R a' /\ L z = R z' /\
    (!x s. lh_decorated k w r0 N J G (lh_push x d) (lh_push s h) b =
           lh_decorated k v r N K H (lh_push x u) (lh_push s j) b')
    ==> L (lh_lam_tm a b) = R (lh_lam_tm a' b') /\
        L (lh_pi_tm a b) = R (lh_pi_tm a' b') /\
        L (lh_let a z b) = R (lh_let a' z' b')`;
  lh_check "LH_COMPARE_NODE" LH_COMPARE_NODE
    `!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n d h u j xs ys limit a z.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_apply a z) /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j /\
    lh_program lh_catalog limit [] (APPEND xs ys) /\
    e = lh_record_run [] xs /\ now = lh_record_run [] (APPEND xs ys) /\
    lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n a) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n a) /\
    lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n z) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n z)
    ==> lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n (lh_apply a z)) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n (lh_apply a z))`;
  lh_check "LH_COMPARE_VAR" LH_COMPARE_VAR
    `!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n i d h u j.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_var i) /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j
    ==> lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n (lh_var i)) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n (lh_var i))`;
  lh_check "LH_COMPARE_PROJ" LH_COMPARE_PROJ
    `!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n t d h u j f i.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_proj_tm f i t) /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j /\
    lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n t) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n t)
    ==> lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n (lh_proj_tm f i t)) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n (lh_proj_tm f i t))`;
  lh_check "LH_PAIRED_START" LH_PAIRED_START
    `!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names xs ys limit.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_program lh_catalog limit [] (APPEND xs ys) /\
    e = lh_record_run [] xs /\ now = lh_record_run [] (APPEND xs ys)
    ==> !t n d h u j.
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
        lh_scan_inputs k v r N K H x y s (SND p0) n d h u j
        ==> lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n t) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n t)`;
  lh_check "LH_ITER_EMPTY" LH_ITER_EMPTY
    `!n. ITER n (lh_push ({}:A->bool)) (\i. {}) = (\i. {})`;
  lh_check "LH_FIELD_START" LH_FIELD_START
    `!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names xs ys limit n t h fields.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_program lh_catalog limit [] (APPEND xs ys) /\
    e = lh_record_run [] xs /\ now = lh_record_run [] (APPEND xs ys) /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
    (!i. i < SND p0 ==> x i = lh_eval k v r y (s i) /\
        h i = lh_notes k v r N K H y (\j. {}) (s i))
    ==> lh_notes k w r0 N J G (lh_before_field x fields n) (ITER n (lh_push {}) h)
          (lh_paired_terms e old p0 q0 now later p q hits s rho B g n t) =
        lh_notes k v r N K H (lh_before_field y fields n) (\j. {})
          (lh_after_scan now later p q s rho n t)`;
  lh_check "LH_HISTORY_PAINTED_START" LH_HISTORY_PAINTED_START
    `!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n t g N J G K H h tag count.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let A = lh_target_at now later params ren visits s rho B in
    let U = lh_scanned_term e old (ls,l) q in
    let marked = lh_paired_terms e old (ls,l) q now later params ren visits s rho B g n t in
    let target = lh_after_scan now later params ren s rho n t in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\
    lh_scan_observers k w v r0 r N J G K H x d s rho B g tag count
      e old (ls,l) q hits now later params ren visits m (lh_vocab sigs) names /\
    D n t /\ lh_visits_in now later params ren visits n (lh_special_term s rho n t) /\
    (!i. i < l ==> x i = lh_eval k v r d (s i) /\ h i = lh_notes k v r N K H d (\j. {}) (s i))
    ==> ?S. FINITE S /\ S SUBSET lh_located_sites D A U /\ lh_painted S g n (U n t) marked /\
        lh_cut_addresses S m wide ps (\i. lh_sub s (lh_inst rho (lh_catalogue_call vs i))) B /\
        (!p. S p ==> lh_eval k w r0 x p = w (lh_global g []) [] /\
           ((?j more. p = lh_apps (lh_var j) more) \/
            (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide)))) /\
        (!fields inputs cs b is.
          lh_follow k (lh_notes k v r N K H (lh_before_field d fields n) (\j. {}) target) inputs cs b is
          ==> lh_follow k (lh_notes k w r0 N J G (lh_before_field x fields n)
                (ITER n (lh_push {}) h) marked) inputs cs b is)`;
  lh_check "LH_DESCENT_READY" LH_DESCENT_READY
    `!k:num->A->bool w e m r cap N J G fs ps base g P W B tag count.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared e /\ lh_indexed e /\ lh_fresh e (lh_names fs) /\
    lh_earlier_observer k w e m r cap N J G fs ps base g /\
    lh_cut_addresses P m fs ps W B /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) [] /\
           ((?j more. p = lh_apps (lh_var j) more) \/
            (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name fs)))) /\
    (!j. j < LENGTH fs /\ W j = B ==> count = LENGTH (lh_indices (EL j fs))) /\
    G (lh_global g []) = lh_marker k N tag [] (w (lh_global g []) []) count
    ==> lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count`;
  lh_check "LH_PLACED_DESCENT" LH_PLACED_DESCENT
    `!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n t g N J G K H h tag count.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let A = lh_target_at now later params ren visits s rho B in
    let U = lh_scanned_term e old (ls,l) q in
    let marked = lh_paired_terms e old (ls,l) q now later params ren visits s rho B g n t in
    let exp = APPEND e (lh_permit r0 (lh_headers m wide)) in
    let W = \i. lh_sub s (lh_inst rho (lh_catalogue_call vs i)) in
    let target = lh_after_scan now later params ren s rho n t in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\
    lh_scan_observers k w v r0 r N J G K H x d s rho B g tag count
      e old (ls,l) q hits now later params ren visits m (lh_vocab sigs) names /\
    D n t /\ lh_visits_in now later params ren visits n (lh_special_term s rho n t) /\
    (!i. i < l ==> x i = lh_eval k v r d (s i) /\ h i = lh_notes k v r N K H d (\j. {}) (s i)) /\
    lh_indexed e /\ lh_earlier_observer k w e m r0 cap N J G wide ps x g /\
    (!i. i < LENGTH wide /\ W i = B ==> count = LENGTH (lh_indices (EL i wide)))
    ==> ?S. FINITE S /\ S SUBSET lh_located_sites D A U /\
        lh_descent_data k w exp m r0 cap N J G wide ps x S g W B tag count /\
        lh_painted S g n (U n t) marked /\
        (!fields inputs cs b is.
          lh_follow k (lh_notes k v r N K H (lh_before_field d fields n) (\j. {}) target) inputs cs b is
          ==> lh_follow k (lh_notes k w r0 N J G (lh_before_field x fields n)
                (ITER n (lh_push {}) h) marked) inputs cs b is)`;;
