(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_SCAN_HEADS; LH_NO_TARGET; LH_QUIET_SUBTERM;
     LH_SELECTED_HEADS; LH_SCAN_INPUTS; LH_SCANNED_VALUE;
     LH_ZERO_HEAD; LH_UNSELECTED_HIT; LH_SCAN_UNSELECTED;
     LH_SCAN_APPLICATION_NOTES; LH_SCAN_LAMBDA; LH_QUIET_PARTS;
     LH_QUIET_SCAN; LH_RIGID_ARITY; LH_KEEP_RIGID;
     LH_EARLIER_EXACT; LH_EARLIER_SILENT; LH_OLD_NOTES;
     LH_SUPPLIED_NOTES; LH_SATURATED_TARGET; LH_SHIFTED_MARKER;
     LH_SELECTED_NODE; LH_SCAN_PUSH; LH_SCAN_BASE;
     LH_SCAN_FIELDS; LH_RAW_COMPARE] in
  if List.length results <> 26 || List.length (List.sort_uniq compare results) <> 26
  then failwith "stage 14 scan_observations inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 scan_observations result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SCANNED_VALUE" LH_SCANNED_VALUE
    `!k:num->A->bool w r e s p q hits base n t d.
    ALL (lh_hit_value k w r base p q) hits /\ lh_visits_in e s p q hits n t /\
    lh_shifted base n d
    ==> lh_eval k w r d (lh_scanned_term e s p q n t) = lh_eval k w r d t`;
  lh_check "LH_ZERO_HEAD" LH_ZERO_HEAD
    `!k:num->A->bool w r N J G d h f us xs.
    G (lh_global f (MAP (lh_leval r) us)) = {}
    ==> lh_notes k w r N J G d h (lh_call f us xs) = {}`;
  lh_check "LH_UNSELECTED_HIT" LH_UNSELECTED_HIT
    `!k:num->A->bool w r N J G d h e s p q hits pick n t B.
    lh_scan_heads G r e p q hits pick /\ lh_visits_in e s p q hits n t /\
    lh_appears e s p q n t B /\ ~pick B
    ==> lh_notes k w r N J G d h (lh_scanned_term e s p q n t) = {} /\
        lh_notes k w r N J G d h t = {}`;
  lh_check "LH_SCAN_UNSELECTED" LH_SCAN_UNSELECTED
    `!k:num->A->bool w r N J G d h e s p q hits pick n a x fs ps keys.
    let U = lh_scanned_term e s p q n and R = lh_notes k w r N J G d h in
    lh_discovery e s p q fs ps keys hits /\ lh_scan_heads G r e p q hits pick /\
    lh_visits_in e s p q hits n (lh_apply a x) /\
    (!B. lh_appears e s p q n (lh_apply a x) B ==> ~pick B)
    ==> U (lh_apply a x) = lh_apply (U a) (U x) \/
        R (U (lh_apply a x)) = {} /\ R (lh_apply a x) = {}`;
  lh_check "LH_SCAN_APPLICATION_NOTES" LH_SCAN_APPLICATION_NOTES
    `!k:num->A->bool w r N J G d h e s p q hits pick n a x fs ps keys base.
    let U = lh_scanned_term e s p q n and R = lh_notes k w r N J G d h in
    lh_discovery e s p q fs ps keys hits /\ lh_scan_heads G r e p q hits pick /\
    ALL (lh_hit_value k w r base p q) hits /\ lh_shifted base n d /\
    lh_visits_in e s p q hits n (lh_apply a x) /\ lh_no_target pick n (lh_apply a x) /\
    R (U a) = R a /\ R (U x) = R x
    ==> R (U (lh_apply a x)) = R (lh_apply a x)`;
  lh_check "LH_SCAN_LAMBDA" LH_SCAN_LAMBDA
    `(!e s p q n a b. lh_scanned_term e s p q n (lh_lam_tm a b) =
      lh_lam_tm (lh_scanned_term e s p q n a) (lh_scanned_term e s p q (SUC n) b)) /\
   (!e s p q n a b. lh_scanned_term e s p q n (lh_pi_tm a b) =
      lh_pi_tm (lh_scanned_term e s p q n a) (lh_scanned_term e s p q (SUC n) b)) /\
   (!e s p q n a x b. lh_scanned_term e s p q n (lh_let a x b) =
      lh_let (lh_scanned_term e s p q n a) (lh_scanned_term e s p q n x)
        (lh_scanned_term e s p q (SUC n) b)) /\
   (!e s p q n f i a. lh_scanned_term e s p q n (lh_proj_tm f i a) =
      lh_proj_tm f i (lh_scanned_term e s p q n a))`;
  lh_check "LH_QUIET_PARTS" LH_QUIET_PARTS
    `(!e s p q hits pick n a x.
    lh_quiet_subterm e s p q hits pick n (lh_apply a x)
    ==> lh_quiet_subterm e s p q hits pick n a /\ lh_quiet_subterm e s p q hits pick n x) /\
   (!e s p q hits pick n a b.
    lh_quiet_subterm e s p q hits pick n (lh_lam_tm a b)
    ==> lh_quiet_subterm e s p q hits pick n a /\ lh_quiet_subterm e s p q hits pick (SUC n) b) /\
   (!e s p q hits pick n a b.
    lh_quiet_subterm e s p q hits pick n (lh_pi_tm a b)
    ==> lh_quiet_subterm e s p q hits pick n a /\ lh_quiet_subterm e s p q hits pick (SUC n) b) /\
   (!e s p q hits pick n a x b.
    lh_quiet_subterm e s p q hits pick n (lh_let a x b)
    ==> lh_quiet_subterm e s p q hits pick n a /\ lh_quiet_subterm e s p q hits pick n x /\
        lh_quiet_subterm e s p q hits pick (SUC n) b) /\
   (!e s p q hits pick n f i a.
    lh_quiet_subterm e s p q hits pick n (lh_proj_tm f i a)
    ==> lh_quiet_subterm e s p q hits pick n a)`;
  lh_check "LH_QUIET_SCAN" LH_QUIET_SCAN
    `!k:num->A->bool w r N J G e s p q hits pick fs ps keys base.
    lh_discovery e s p q fs ps keys hits /\ lh_scan_heads G r e p q hits pick /\
    ALL (lh_hit_value k w r base p q) hits
    ==> !t n d h. lh_quiet_subterm e s p q hits pick n t /\ lh_shifted base n d
        ==> lh_notes k w r N J G d h (lh_scanned_term e s p q n t) =
            lh_notes k w r N J G d h t`;
  lh_check "LH_RIGID_ARITY" LH_RIGID_ARITY
    `!e s p q n f us xs ys.
    LENGTH ys = LENGTH xs /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs)))
    ==> SND (lh_visit e s p q n f us xs ys) = lh_call f us ys \/
        ?gs qs. MEM (lh_found (lh_nested gs us qs) f n xs) (FST (lh_visit e s p q n f us xs ys)) /\
          SND (lh_visit e s p q n f us xs ys) = lh_call (q (lh_nested gs us qs) f)
            (FST p) (lh_vars (SND p) n)`;
  lh_check "LH_KEEP_RIGID" LH_KEEP_RIGID
    `!e s p q n f us xs fs ps keys hits.
    let t = lh_call f us xs in
    lh_discovery e s p q fs ps keys hits /\ lh_visits_in e s p q hits n t /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs))) /\
    ~(?B. lh_appears e s p q n t B)
    ==> ?ys. lh_scanned_term e s p q n t = lh_call f us ys`;
  lh_check "LH_EARLIER_EXACT" LH_EARLIER_EXACT
    `!xs ys limit old p0 q0 n t s rho B.
    let e = lh_record_run [] xs and now = lh_record_run [] (APPEND xs ys) in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ lh_appears e old p0 q0 n t B
    ==> ?f us zs gs. lh_special_term s rho n t = lh_call f us zs /\
         lh_older now f gs /\
         (!hs. lh_older now f hs ==> LENGTH zs = LENGTH (lh_pars (HD hs)))`;
  lh_check "LH_EARLIER_SILENT" LH_EARLIER_SILENT
    `!k:num->A->bool w r N J G d h xs ys limit old p0 q0 n t s rho B
       later p q hits pick fs ps keys.
    let e = lh_record_run [] xs and now = lh_record_run [] (APPEND xs ys) in
    let z = lh_special_term s rho n t in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ lh_appears e old p0 q0 n t B /\
    lh_discovery now later p q fs ps keys hits /\ lh_scan_heads G r now p q hits pick /\
    lh_visits_in now later p q hits n z /\ ~(?C. lh_appears now later p q n z C)
    ==> lh_notes k w r N J G d h (lh_scanned_term now later p q n z) = {} /\
        lh_notes k w r N J G d h z = {}`;
  lh_check "LH_OLD_NOTES" LH_OLD_NOTES
    `!k:num->A->bool w r N J G d h e s p q hits fs ps keys base n t.
    lh_discovery e s p q fs ps keys hits /\ lh_scan_heads G r e p q hits (\z. F) /\
    ALL (lh_hit_value k w r base p q) hits /\ lh_visits_in e s p q hits n t /\
    lh_shifted base n d
    ==> lh_notes k w r N J G d h (lh_scanned_term e s p q n t) =
        lh_notes k w r N J G d h t`;
  lh_check "LH_SUPPLIED_NOTES" LH_SUPPLIED_NOTES
    `!k:num->A->bool w r N J G d h e p q hits fs ps keys base n i names s rho later B.
    let t = lh_special_term s rho n (lh_var i) in
    lh_discovery e later p q fs ps keys hits /\ lh_scan_heads G r e p q hits (\z. z = B) /\
    ALL (lh_hit_value k w r base p q) hits /\ lh_visits_in e later p q hits n t /\
    lh_shifted base n d /\ ~lh_from_args names s B
    ==> lh_notes k w r N J G d h (lh_scanned_term e later p q n t) =
        lh_notes k w r N J G d h t`;
  lh_check "LH_SATURATED_TARGET" LH_SATURATED_TARGET
    `!k:num->A->bool w r N J G p q hits base B b count gs us qs f n zs.
    lh_selected_heads k w r N J G p q hits base B b count /\
    MEM (lh_found (lh_nested gs us qs) f n zs) hits /\ lh_call f us qs = B
    ==> lh_notes k w r N J G base (\j. {})
          (lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) 0)) =
        lh_marker k N b [] (lh_eval k w r base
          (lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) 0))) count`;
  lh_check "LH_SHIFTED_MARKER" LH_SHIFTED_MARKER
    `!k:num->A->bool w r N J G base B b count d h n f us l.
    lh_notes k w r N J G base (\j. {}) (lh_call f us (lh_vars l 0)) =
      lh_marker k N b [] (lh_eval k w r base (lh_call f us (lh_vars l 0))) count /\
    lh_shifted base n d /\ lh_shifted (\j. {}) n h /\
    lh_eval k w r d (lh_call f us (lh_vars l n)) = lh_eval k w r d (lh_weaken n B)
    ==> lh_notes k w r N J G d h (lh_call f us (lh_vars l n)) =
        lh_marker k N b [] (lh_eval k w r base B) count`;
  lh_check "LH_SELECTED_NODE" LH_SELECTED_NODE
    `!k:num->A->bool w r N J G e s p q hits base B b count n t d h.
    lh_selected_heads k w r N J G p q hits base B b count /\
    ALL (lh_hit_value k w r base p q) hits /\ lh_visits_in e s p q hits n t /\
    lh_shifted base n d /\ lh_shifted (\j. {}) n h /\ lh_appears e s p q n t B
    ==> lh_notes k w r N J G d h (lh_scanned_term e s p q n t) =
        lh_marker k N b [] (lh_eval k w r base B) count`;
  lh_check "LH_SCAN_PUSH" LH_SCAN_PUSH
    `!k:num->A->bool v r N K H x y s l n d h u j z a.
    lh_scan_inputs k v r N K H x y s l n d h u j ==>
    lh_scan_inputs k v r N K H x y s l (SUC n)
      (lh_push z d) (lh_push a h) (lh_push z u) (lh_push a j)`;
  lh_check "LH_SCAN_BASE" LH_SCAN_BASE
    `!k:num->A->bool v r N K H x y s l h.
    (!i. i < l ==> x i = lh_eval k v r y (s i) /\ h i = lh_notes k v r N K H y (\j. {}) (s i))
    ==> lh_scan_inputs k v r N K H x y s l 0 x h y (\i. {})`;
  lh_check "LH_SCAN_FIELDS" LH_SCAN_FIELDS
    `!m k:num->A->bool v r N K H x y s l n d h u j ys.
    lh_scan_inputs k v r N K H x y s l n d h u j
    ==> lh_scan_inputs k v r N K H x y s l (m+n) (lh_before_field d ys m)
          (ITER m (lh_push {}) h) (lh_before_field u ys m) (ITER m (lh_push {}) j)`;
  lh_check "LH_RAW_COMPARE" LH_RAW_COMPARE
    `!k:num->A->bool w r0 J G v r N K H x y s rho p n d h u j e old q hits m keys t.
    lh_scan_domain e old p q hits m keys r0 n t /\
    lh_scan_inputs k v r N K H x y s (SND p) n d h u j /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    lh_agrees keys w v /\ (!z. z IN keys ==> G z = H z) /\
    (!f i. lh_projection f i IN keys ==> J f = K f)
    ==> lh_eval k w r0 d t = lh_eval k v r u (lh_special_term s rho n t) /\
        lh_notes k w r0 N J G d h t = lh_notes k v r N K H u j (lh_special_term s rho n t)`;;
