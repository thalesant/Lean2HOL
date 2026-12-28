(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_CUT_ORIGINAL; LH_CUT_REGISTER; LH_HISTORY_SPINE;
     LH_FRESH_ABSENT; LH_PRIVATE_ABSENT; LH_INSTALLED_CUT_VALUE;
     LH_SITE_CONTENT; LH_HISTORY_CUT_POLICY; LH_MARKED_BOUNDARY] in
  if List.length results <> 9 || List.length (List.sort_uniq compare results) <> 9
  then failwith "stage 14 cut_policy inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 cut_policy result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_CUT_ORIGINAL" LH_CUT_ORIGINAL
    `!e fs f. lh_prepared e /\ lh_fresh e (lh_names fs) /\ MEM f (MAP lh_name fs)
    ==> ~(?gs. lh_older e f gs)`;
  lh_check "LH_CUT_REGISTER" LH_CUT_REGISTER
    `!xs ys limit fs f gs j t e r m zs.
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\ lh_prepared e /\
    lh_older (lh_record_run [] (APPEND xs ys)) f gs /\
    lh_reads (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) r t /\
    t = lh_call f j zs /\ ~MEM f (MAP lh_name fs)
    ==> lh_older e f gs`;
  lh_check "LH_HISTORY_SPINE" LH_HISTORY_SPINE
    `!xs ys limit e m r fs q ks hits n t s rho f us zs later params ren gs pars keys visits hs args nr.
    let ps = lh_pars (HD fs) and names = MAP lh_name fs in
    let p = (lh_formals m,LENGTH ps) in
    let priv = MAP FST (lh_concat_map (lh_sibling_list q) ks) in
    let a = SND (lh_walk e names p q n [] [] t) and now = lh_record_run [] (APPEND xs ys) in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_fresh e (lh_names fs) /\ MEM (lh_block m fs nr) now /\
    lh_discovery now later params ren gs pars keys visits /\
    MEM (lh_found (lh_nested hs us args) f n zs) visits /\
    lh_sub s (lh_inst rho t) = lh_call f us zs /\ ~lh_absent names t /\
    lh_reads (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) r t /\
    lh_discovery e names p q fs ps ks hits /\
    (!u. MEM u (FST (lh_walk e names p q n [] [] t)) ==> MEM u hits)
    ==> (?i more. a = lh_apps (lh_var i) more) \/
        ?c vs more. a = lh_call c vs more /\ MEM c (APPEND names priv) /\ LENGTH more = LENGTH ps`;
  lh_check "LH_FRESH_ABSENT" LH_FRESH_ABSENT
    `!t e names r.
    lh_prepared e /\ lh_reads (lh_vocab e) r t /\
    (!c. lh_named e c ==> ~MEM c names)
    ==> lh_absent names t`;
  lh_check "LH_PRIVATE_ABSENT" LH_PRIVATE_ABSENT
    `!e m r fs ps ks hits wide q roots bundles t.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared sigs /\ lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ lh_reads (lh_vocab sigs) r t
    ==> lh_absent (MAP FST (lh_concat_map (lh_sibling_list q) ks)) t`;
  lh_check "LH_INSTALLED_CUT_VALUE" LH_INSTALLED_CUT_VALUE
    `!k:num->A->bool w v r0 x r d s rho m l keys e names p q n a u.
    let site = lh_walk e names p q n [] [] (lh_weaken n a) in
    lh_scope l a /\ lh_uscope m a /\ lh_reads keys r0 a /\ lh_agrees keys w v /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i) /\
    ALL (lh_hit_value k w r0 x p q) (FST site) /\ SND site = lh_weaken n u
    ==> lh_eval k w r0 x u = lh_eval k v r d (lh_sub s (lh_inst rho a))`;
  lh_check "LH_SITE_CONTENT" LH_SITE_CONTENT
    `!e m r fs ps ks hits wide q roots bundles n a p.
    let keys = lh_vocab (APPEND e (lh_permit r (lh_headers m fs))) in
    let names = MAP lh_name fs and args = (lh_formals m,LENGTH ps) in
    let site = lh_walk e names args q n [] [] (lh_weaken n a) in
    let priv = MAP FST (lh_concat_map (lh_sibling_list q) ks) in
    lh_prepared e /\ lh_prepared (APPEND e (lh_permit r (lh_headers m fs))) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_fresh e (lh_names wide) /\
    lh_fresh e (lh_names fs) /\ lh_reads keys r (lh_weaken n a) /\
    ~lh_absent names (lh_weaken n a) /\
    (!u. MEM u (FST site) ==> MEM u hits) /\ SND site = lh_weaken n p
    ==> lh_absent priv (lh_weaken n a) /\ ~lh_absent (APPEND names priv) p`;
  lh_check "LH_HISTORY_CUT_POLICY" LH_HISTORY_CUT_POLICY
    `!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits hs us args f n zs a p nr names.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps and priv = MAP FST (lh_concat_map (lh_sibling_list q) ks) in
    let t = lh_weaken n a and B = lh_call f us args in
    let site = lh_walk e old (ls,l) q n [] [] t in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    MEM (lh_found (lh_nested hs us args) f n zs) visits /\
    (!c. lh_named e c ==> ~MEM c names) /\
    lh_scope l a /\ lh_uscope m t /\ lh_reads (lh_vocab sigs) r0 t /\
    ~lh_absent names (lh_inst rho t) /\ lh_sub s (lh_inst rho a) = B /\
    (!u. MEM u (FST site) ==> MEM u hits) /\ SND site = lh_weaken n p /\
    lh_agrees (lh_vocab sigs) w v /\ ALL (lh_hit_value k w r0 x (ls,l) q) hits /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i)
    ==> lh_eval k w r0 x p = lh_eval k v r d B /\
        ~lh_absent (MAP lh_name wide) p /\
        ((?j more. p = lh_apps (lh_var j) more) \/
         (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide) /\ LENGTH more = l)) /\
        (!i h bs js. i < LENGTH wide /\
           lh_call (lh_name (EL i wide)) ls bs = lh_weaken h p /\
           (?tail. APPEND (lh_vars l h) js = APPEND bs tail)
           ==> bs = lh_vars l h /\ a = lh_catalogue_call vs i /\
               lh_sub s (lh_inst rho (lh_catalogue_call vs i)) = B)`;
  lh_check "LH_MARKED_BOUNDARY" LH_MARKED_BOUNDARY
    `!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits hs us args f n zs t tail nr names.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps and B = lh_call f us args in
    let scan = \u. lh_walk e old (ls,l) q n [] [] u in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    MEM (lh_found (lh_nested hs us args) f n zs) visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\
    lh_scope (n+l) t /\ lh_uscope m t /\ lh_reads (lh_vocab sigs) r0 t /\
    (!u. MEM u (FST (scan t)) ==> MEM u hits) /\
    lh_sub (ITER n lh_lift s) (lh_inst rho t) = lh_apps (lh_call f us zs) tail /\
    ~lh_from_args names s B /\
    lh_agrees (lh_vocab sigs) w v /\ ALL (lh_hit_value k w r0 x (ls,l) q) hits /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i)
    ==> ?a p rest.
        t = lh_apps (lh_weaken n a) rest /\
        tail = MAP (lh_sub (ITER n lh_lift s) o lh_inst rho) rest /\
        lh_scope l a /\ lh_scope l p /\ lh_sub s (lh_inst rho a) = B /\
        SND (scan (lh_weaken n a)) = lh_weaken n p /\
        lh_eval k w r0 x p = lh_eval k v r d B /\ ~lh_absent (MAP lh_name wide) p /\
        ((?j more. p = lh_apps (lh_var j) more) \/
         (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide) /\ LENGTH more = l)) /\
        (!i h bs js. i < LENGTH wide /\
           lh_call (lh_name (EL i wide)) ls bs = lh_weaken h p /\
           (?extra. APPEND (lh_vars l h) js = APPEND bs extra)
           ==> bs = lh_vars l h /\ a = lh_catalogue_call vs i /\
               lh_sub s (lh_inst rho (lh_catalogue_call vs i)) = B) /\
        (!P g more. P p /\ ALL2 (lh_painted P g n) (MAP (\u. SND (scan u)) rest) more
           ==> lh_painted P g n (SND (scan t)) (lh_apps (lh_const_tm g []) more))`;;
