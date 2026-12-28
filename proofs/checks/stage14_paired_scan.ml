(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_EXACT_HIT; LH_FINITE_USE; LH_PAINT_SCAN;
     LH_APPEARS; LH_SCANNED_TERM; LH_VISITS_IN;
     LH_SCAN_DOMAIN; LH_SPECIAL_TERM; LH_TARGET_AT;
     LH_LOCATED_SITES; LH_AFTER_MORE; LH_VISIT_PUSH;
     LH_WALK_PUSH; LH_WALK_APPLY_CASES; LH_SCAN_APPLY;
     LH_NO_SUPPLIED_HIT; LH_USE_NONE; LH_USE_ONE;
     LH_USE_BOTH; LH_USE_WEAKEN; LH_USE_AND;
     LH_PAINT_USES; LH_PAINT_FINITE; LH_WALK_CONST;
     LH_SCAN_AT_NODE; LH_VISITS_APPLY; LH_SUPPLIED_NO_TARGET;
     LH_SCAN_APPLICATION; LH_SCAN_BINDERS; LH_PLACE_APPLY;
     LH_PLACE_PAINT; LH_EXACT_SITE; LH_LOCATED_POLICY;
     LH_PAIRED_SCAN] in
  if List.length results <> 34 || List.length (List.sort_uniq compare results) <> 34
  then failwith "stage 14 paired_scan inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 paired_scan result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_AFTER_MORE" LH_AFTER_MORE
    `!n xs ys:A list. n <= LENGTH xs ==>
    lh_after n (APPEND xs ys) = APPEND (lh_after n xs) ys`;
  lh_check "LH_VISIT_PUSH" LH_VISIT_PUSH
    `!e s p q n f us xs ys x y.
    LENGTH ys = LENGTH xs
    ==> SND (lh_visit e s p q n f us (APPEND xs [x]) (APPEND ys [y])) =
          lh_apply (SND (lh_visit e s p q n f us xs ys)) y \/
        ?gs qs.
          MEM (lh_found (lh_nested gs us qs) f n (APPEND xs [x]))
             (FST (lh_visit e s p q n f us (APPEND xs [x]) (APPEND ys [y]))) /\
          SND (lh_visit e s p q n f us (APPEND xs [x]) (APPEND ys [y])) =
            lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) n)`;
  lh_check "LH_WALK_PUSH" LH_WALK_PUSH
    `!t e s p q n xs ys x y.
    LENGTH ys = LENGTH xs
    ==> SND (lh_walk e s p q n (APPEND xs [x]) (APPEND ys [y]) t) =
          lh_apply (SND (lh_walk e s p q n xs ys t)) y \/
        ?gs us qs f zs.
          lh_apps t (APPEND xs [x]) = lh_call f us zs /\
          MEM (lh_found (lh_nested gs us qs) f n zs)
             (FST (lh_walk e s p q n (APPEND xs [x]) (APPEND ys [y]) t)) /\
          SND (lh_walk e s p q n (APPEND xs [x]) (APPEND ys [y]) t) =
            lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) n)`;
  lh_check "LH_WALK_APPLY_CASES" LH_WALK_APPLY_CASES
    `!e s p q n a x.
    let scan = \t. lh_walk e s p q n [] [] t in
    let t = lh_apply a x in
    (!h. MEM h (FST (scan a)) \/ MEM h (FST (scan x)) ==> MEM h (FST (scan t))) /\
    (SND (scan t) = lh_apply (SND (scan a)) (SND (scan x)) \/
     ?gs us qs f zs. t = lh_call f us zs /\
       MEM (lh_found (lh_nested gs us qs) f n zs) (FST (scan t)) /\
       SND (scan t) = lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) n))`;
  lh_check "LH_SCAN_APPLY" LH_SCAN_APPLY
    `!e s p q n a x fs ps keys hits.
    let scan = \t. lh_walk e s p q n [] [] t in
    let t = lh_apply a x in
    lh_discovery e s p q fs ps keys hits /\ (!h. MEM h (FST (scan t)) ==> MEM h hits)
    ==> SND (scan t) = lh_apply (SND (scan a)) (SND (scan x)) \/
        ?gs us qs f. lh_exact_hit scan p q n t gs us qs f`;
  lh_check "LH_NO_SUPPLIED_HIT" LH_NO_SUPPLIED_HIT
    `!names s B n t scan p q gs us qs f.
    ~lh_from_args names s B /\ lh_absent names t /\
    lh_exact_hit scan p q n (lh_sub (ITER n lh_lift s) t) gs us qs f
    ==> ~(lh_call f us qs = B)`;
  lh_check "LH_USE_NONE" LH_USE_NONE
    `!P:A->bool. lh_finite_use P (\Q. T)`;
  lh_check "LH_USE_ONE" LH_USE_ONE
    `!P:A->bool x. P x ==> lh_finite_use P (\Q. Q x)`;
  lh_check "LH_USE_BOTH" LH_USE_BOTH
    `!P:A->bool R S T'. lh_finite_use P R /\ lh_finite_use P S /\
    (!Q. R Q /\ S Q ==> T' Q) ==> lh_finite_use P T'`;
  lh_check "LH_USE_WEAKEN" LH_USE_WEAKEN
    `!P:A->bool R S. lh_finite_use P R /\ (!Q. R Q ==> S Q) ==> lh_finite_use P S`;
  lh_check "LH_USE_AND" LH_USE_AND
    `!P:A->bool R S. lh_finite_use P R /\ lh_finite_use P S
    ==> lh_finite_use P (\Q. R Q /\ S Q)`;
  lh_check "LH_PAINT_USES" LH_PAINT_USES
    `!t P g n u. lh_painted P g n t u ==> lh_finite_use P (\Q. lh_painted Q g n t u)`;
  lh_check "LH_PAINT_FINITE" LH_PAINT_FINITE
    `!t P g n u. lh_painted P g n t u ==>
    ?S. FINITE S /\ S SUBSET P /\ lh_painted S g n t u /\
        !Q. S SUBSET Q ==> lh_painted Q g n t u`;
  lh_check "LH_WALK_CONST" LH_WALK_CONST
    `!e s p q n f us.
    lh_walk e s p q n [] [] (lh_const_tm f us) = ([],lh_const_tm f us)`;
  lh_check "LH_SCAN_AT_NODE" LH_SCAN_AT_NODE
    `!e s p q n a x fs ps keys hits.
    let scan = \t. lh_walk e s p q n [] [] t in
    lh_discovery e s p q fs ps keys hits /\
    (!h. MEM h (FST (scan (lh_apply a x))) ==> MEM h hits) /\
    ~(?B. lh_appears e s p q n (lh_apply a x) B)
    ==> SND (scan (lh_apply a x)) = lh_apply (SND (scan a)) (SND (scan x))`;
  lh_check "LH_VISITS_APPLY" LH_VISITS_APPLY
    `!e s p q hits n a x.
    lh_visits_in e s p q hits n (lh_apply a x)
    ==> lh_visits_in e s p q hits n a /\ lh_visits_in e s p q hits n x`;
  lh_check "LH_SUPPLIED_NO_TARGET" LH_SUPPLIED_NO_TARGET
    `!e s p q n t B. ~lh_under n t B ==> ~lh_appears e s p q n t B`;
  lh_check "LH_SCAN_APPLICATION" LH_SCAN_APPLICATION
    `!e old p q hits m keys r n t x.
    lh_scan_domain e old p q hits m keys r n (lh_apply t x)
    ==> lh_scan_domain e old p q hits m keys r n t /\
        lh_scan_domain e old p q hits m keys r n x`;
  lh_check "LH_SCAN_BINDERS" LH_SCAN_BINDERS
    `(!e old p q hits m keys r n t x.
    lh_scan_domain e old p q hits m keys r n (lh_lam_tm t x)
    ==> lh_scan_domain e old p q hits m keys r n t /\
        lh_scan_domain e old p q hits m keys r (SUC n) x) /\
   (!e old p q hits m keys r n t x.
    lh_scan_domain e old p q hits m keys r n (lh_pi_tm t x)
    ==> lh_scan_domain e old p q hits m keys r n t /\
        lh_scan_domain e old p q hits m keys r (SUC n) x) /\
   (!e old p q hits m keys r n t x b.
    lh_scan_domain e old p q hits m keys r n (lh_let t x b)
    ==> lh_scan_domain e old p q hits m keys r n t /\
        lh_scan_domain e old p q hits m keys r n x /\
        lh_scan_domain e old p q hits m keys r (SUC n) b) /\
   (!e old p q hits m keys r n c i t.
    lh_scan_domain e old p q hits m keys r n (lh_proj_tm c i t)
    ==> lh_scan_domain e old p q hits m keys r n t)`;
  lh_check "LH_PLACE_APPLY" LH_PLACE_APPLY
    `!e old p q hits m keys r A C P g fs ps ks n t x.
    let U = lh_scanned_term e old p q and D = lh_scan_domain e old p q hits m keys r in
    let mask = \j a. C j a \/ ?B. lh_appears e old p q j a B in
    let paint = lh_paint_scan A mask U g in
    lh_discovery e old p q fs ps ks hits /\
    (!j a. D j a /\ A j a ==> lh_painted P g j (U j a) (lh_const_tm g [])) /\
    (D n t ==> lh_painted P g n (U n t) (paint n t)) /\
    (D n x ==> lh_painted P g n (U n x) (paint n x)) /\ D n (lh_apply t x)
    ==> lh_painted P g n (U n (lh_apply t x)) (paint n (lh_apply t x))`;
  lh_check "LH_PLACE_PAINT" LH_PLACE_PAINT
    `!e old p q hits m keys r A C P g fs ps ks.
    let U = lh_scanned_term e old p q and D = lh_scan_domain e old p q hits m keys r in
    let mask = \j a. C j a \/ ?B. lh_appears e old p q j a B in
    lh_discovery e old p q fs ps ks hits /\
    (!j a. D j a /\ A j a ==> lh_painted P g j (U j a) (lh_const_tm g []))
    ==> !t n. D n t ==> lh_painted P g n (U n t) (lh_paint_scan A mask U g n t)`;
  lh_check "LH_EXACT_SITE" LH_EXACT_SITE
    `!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n t.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let A = lh_target_at now later params ren visits s rho B in
    let U = lh_scanned_term e old (ls,l) q in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\ ~lh_from_args names s B /\
    lh_agrees (lh_vocab sigs) w v /\ ALL (lh_hit_value k w r0 x (ls,l) q) hits /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i) /\ D n t /\ A n t
    ==> ?p a. t = lh_weaken n a /\ U n t = lh_weaken n p /\
        lh_scope l a /\ lh_scope l p /\ lh_sub s (lh_inst rho a) = B /\
        lh_eval k w r0 x p = lh_eval k v r d B /\ ~lh_absent (MAP lh_name wide) p /\
        ((?j more. p = lh_apps (lh_var j) more) \/
         (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide) /\ LENGTH more = l)) /\
        (!i h bs js. i < LENGTH wide /\
           lh_call (lh_name (EL i wide)) ls bs = lh_weaken h p /\
           (?extra. APPEND (lh_vars l h) js = APPEND bs extra)
           ==> bs = lh_vars l h /\ a = lh_catalogue_call vs i /\
               lh_sub s (lh_inst rho (lh_catalogue_call vs i)) = B) /\
        (!P g. P p ==> lh_painted P g n (U n t) (lh_const_tm g []))`;
  lh_check "LH_LOCATED_POLICY" LH_LOCATED_POLICY
    `!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B S.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let A = lh_target_at now later params ren visits s rho B in
    let U = lh_scanned_term e old (ls,l) q in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\ ~lh_from_args names s B /\
    lh_agrees (lh_vocab sigs) w v /\ ALL (lh_hit_value k w r0 x (ls,l) q) hits /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i) /\ S SUBSET lh_located_sites D A U
    ==> lh_cut_addresses S m wide ps (\i. lh_sub s (lh_inst rho (lh_catalogue_call vs i))) B /\
        (!p. S p ==> lh_scope l p /\ lh_eval k w r0 x p = lh_eval k v r d B /\
           ((?j more. p = lh_apps (lh_var j) more) \/
            (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide) /\ LENGTH more = l)) /\
           ?n a. lh_scope l a /\ lh_sub s (lh_inst rho a) = B /\
                 D n (lh_weaken n a) /\ A n (lh_weaken n a) /\ U n (lh_weaken n a) = lh_weaken n p)`;
  lh_check "LH_PAIRED_SCAN" LH_PAIRED_SCAN
    `!k:num->A->bool w v x r d s rho xs ys limit e m r0 cap fs ks hits wide vs packs out q roots bundles
       later params ren gs pars keys visits nr names B n t g.
    let now = lh_record_run [] (APPEND xs ys) in
    let ps = lh_pars (HD fs) and old = MAP lh_name fs and ls = lh_formals m in
    let sigs = APPEND e (lh_permit r0 (lh_headers m fs)) in
    let l = LENGTH ps in
    let D = lh_scan_domain e old (ls,l) q hits m (lh_vocab sigs) r0 in
    let A = lh_target_at now later params ren visits s rho B in
    let U = lh_scanned_term e old (ls,l) q in
    let C = \j a. (?T'. lh_appears now later params ren j (lh_special_term s rho j a) T') \/
                     (?T'. lh_appears e old (ls,l) q j a T') in
    let u = lh_paint_scan A C U g n t in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ e = lh_record_run [] xs /\
    lh_prepared e /\ lh_prepared sigs /\ MEM (lh_block m fs nr) now /\
    lh_install e m r0 cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_discovery now later params ren gs pars keys visits /\
    (!c. lh_named e c ==> ~MEM c names) /\ 0 < l /\ ~lh_from_args names s B /\
    lh_agrees (lh_vocab sigs) w v /\ ALL (lh_hit_value k w r0 x (ls,l) q) hits /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i) /\ D n t
    ==> ?S. FINITE S /\ S SUBSET lh_located_sites D A U /\ lh_painted S g n (U n t) u /\
        lh_cut_addresses S m wide ps (\i. lh_sub s (lh_inst rho (lh_catalogue_call vs i))) B /\
        (!p. S p ==> lh_scope l p /\ lh_eval k w r0 x p = lh_eval k v r d B /\
           ((?j more. p = lh_apps (lh_var j) more) \/
            (?c ls' more. p = lh_call c ls' more /\ MEM c (MAP lh_name wide) /\ LENGTH more = l)) /\
           ?j a. lh_scope l a /\ lh_sub s (lh_inst rho a) = B /\
                 D j (lh_weaken j a) /\ A j (lh_weaken j a) /\ U j (lh_weaken j a) = lh_weaken j p)`;;
