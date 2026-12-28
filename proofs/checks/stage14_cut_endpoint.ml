(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_BACK_ADDRESS; LH_BACK_ADDRESS_AT; LH_BACK_ALL;
     LH_WEAKEN_CALL; LH_WEAKEN_VARS; LH_BACK_VARS;
     LH_BACK_COORDINATE; LH_OLDER_REFLECT; LH_RIGID_VISIT;
     LH_OUTER_VISIT; LH_OUTER_PRIVATE; LH_CUT_SPINE;
     LH_VARS_PREFIX; LH_ENDPOINT_CANCEL; LH_LOWER_SPINE;
     LH_ENDPOINT_VARS; LH_CUT_ENDPOINT] in
  if List.length results <> 17 || List.length (List.sort_uniq compare results) <> 17
  then failwith "stage 14 cut_endpoint inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 cut_endpoint result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_BACK_ADDRESS_AT" LH_BACK_ADDRESS_AT
    `!links c us qs f.
    PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\ MEM (c,us,qs,f) links
    ==> MEM c (MAP FST links) /\ lh_back_address links c = (lh_name f,us,qs)`;
  lh_check "LH_BACK_ALL" LH_BACK_ALL
    `!e m fs ps ks hits wide q roots bundles.
    let links = lh_concat_map (lh_sibling_list q) ks in
    let p = (lh_formals m,LENGTH ps) in
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_fresh e (lh_names wide)
    ==> ALL (lh_hit_undo q (lh_back (MAP FST links) (lh_back_address links) (LENGTH ps)) p) hits`;
  lh_check "LH_WEAKEN_CALL" LH_WEAKEN_CALL
    `!n c us xs. lh_weaken n (lh_call c us xs) = lh_call c us (MAP (lh_weaken n) xs)`;
  lh_check "LH_WEAKEN_VARS" LH_WEAKEN_VARS
    `!n l. MAP (lh_weaken n) (lh_vars l 0) = lh_vars l n`;
  lh_check "LH_BACK_VARS" LH_BACK_VARS
    `!links n l c us qs f.
    PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\ MEM (c,us,qs,f) links
    ==> !ls. lh_back (MAP FST links) (lh_back_address links) l n c ls (lh_vars l n) =
             lh_weaken n (lh_call (lh_name f) us qs)`;
  lh_check "LH_BACK_COORDINATE" LH_BACK_COORDINATE
    `!e m r cap fs ps h ks hits wide vs q roots bundles i.
    let links = lh_concat_map (lh_sibling_list q) ks in
    let back = lh_back (MAP FST links) (lh_back_address links) (LENGTH ps) in
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ i < LENGTH wide
    ==> !n. lh_unwrite back n [] (lh_call (lh_name (EL i wide)) (lh_formals m) (lh_vars (LENGTH ps) n)) =
              lh_weaken n (lh_catalogue_call vs i)`;
  lh_check "LH_OLDER_REFLECT" LH_OLDER_REFLECT
    `!l e cap c fs.
    lh_program lh_catalog cap e l /\ lh_named e c /\ lh_older (lh_record_run e l) c fs
    ==> lh_older e c fs`;
  lh_check "LH_RIGID_VISIT" LH_RIGID_VISIT
    `!e s ls l ren n f us xs ys priv.
    LENGTH ys = LENGTH xs /\ ~lh_absent s (lh_call f us xs) /\
    (MEM f s ==> LENGTH xs = l /\ ~(?gs. lh_older e f gs)) /\
    (~MEM f s ==> ?gs. lh_older e f gs) /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs))) /\
    (!key. MEM (lh_found key f n xs) (FST (lh_visit e s (ls,l) ren n f us xs ys)) ==>
       MEM (ren key f) priv)
    ==> ?c vs zs. SND (lh_visit e s (ls,l) ren n f us xs ys) = lh_call c vs zs /\
        MEM c (APPEND s priv) /\ LENGTH zs = l`;
  lh_check "LH_OUTER_VISIT" LH_OUTER_VISIT
    `!zs e s p q n xs ys t h.
    MEM h (FST (lh_walk e s p q n (APPEND zs xs)
      (APPEND (MAP (\x. SND (lh_walk e s p q n [] [] x)) zs) ys) t))
    ==> MEM h (FST (lh_walk e s p q n xs ys (lh_apps t zs)))`;
  lh_check "LH_OUTER_PRIVATE" LH_OUTER_PRIVATE
    `!e s p q n f us xs fs ps keys hits.
    let t = lh_call f us xs in
    let ys = MAP (\x. SND (lh_walk e s p q n [] [] x)) xs in
    lh_discovery e s p q fs ps keys hits /\
    (!u. MEM u (FST (lh_walk e s p q n [] [] t)) ==> MEM u hits)
    ==> !key. MEM (lh_found key f n xs) (FST (lh_visit e s p q n f us xs ys))
        ==> MEM (q key f) (MAP FST (lh_concat_map (lh_sibling_list q) keys))`;
  lh_check "LH_CUT_SPINE" LH_CUT_SPINE
    `!t s q f us xs e fs ls ps ren keys hits n.
    let names = MAP lh_name fs and d = LENGTH (ps:lh_entry list) in
    let p = (ls,d) and priv = MAP FST (lh_concat_map (lh_sibling_list ren) keys) in
    let a = SND (lh_walk e names p ren n [] [] t) in
    lh_sub s (lh_inst q t) = lh_call f us xs /\ ~lh_absent names t /\
    lh_discovery e names p ren fs ps keys hits /\
    (!u. MEM u (FST (lh_walk e names p ren n [] [] t)) ==> MEM u hits) /\
    (MEM f names ==> LENGTH xs = d /\ ~(?gs. lh_older e f gs)) /\
    ((?vs ys. t = lh_call f vs ys) /\ ~MEM f names ==> ?gs. lh_older e f gs) /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs)))
    ==> (?i zs. a = lh_apps (lh_var i) zs) \/
        ?c vs zs. a = lh_call c vs zs /\ MEM c (APPEND names priv) /\ LENGTH zs = d`;
  lh_check "LH_VARS_PREFIX" LH_VARS_PREFIX
    `!bs l d js zs. LENGTH bs = l /\ APPEND (lh_vars l d) js = APPEND bs zs
      ==> bs = lh_vars l d`;
  lh_check "LH_ENDPOINT_CANCEL" LH_ENDPOINT_CANCEL
    `!n d c ls l p a back t.
    lh_weaken d p = lh_call c ls (lh_vars l d) /\
    lh_unwrite back n [] (lh_weaken n p) = lh_weaken n a /\
    lh_unwrite back n [] (lh_call c ls (lh_vars l n)) = lh_weaken n t
    ==> p = lh_call c ls (lh_vars l 0) /\ a = t`;
  lh_check "LH_LOWER_SPINE" LH_LOWER_SPINE
    `!n u names d.
    ((?i zs. lh_weaken n u = lh_apps (lh_var i) zs) \/
     (?c vs zs. lh_weaken n u = lh_call c vs zs /\ MEM c names /\ LENGTH zs = d))
    ==> (?i zs. u = lh_apps (lh_var i) zs) \/
        (?c vs zs. u = lh_call c vs zs /\ MEM c names /\ LENGTH zs = d)`;
  lh_check "LH_ENDPOINT_VARS" LH_ENDPOINT_VARS
    `!n u names l c ls bs js.
    ((?i zs. u = lh_apps (lh_var i) zs) \/
     (?f us zs. u = lh_call f us zs /\ MEM f names /\ LENGTH zs = l)) /\
    lh_call c ls bs = lh_weaken n u /\
    (?zs. APPEND (lh_vars l n) js = APPEND bs zs)
    ==> bs = lh_vars l n`;
  lh_check "LH_CUT_ENDPOINT" LH_CUT_ENDPOINT
    `!e m r cap fs ps h ks hits wide vs q roots bundles i n a p d bs js.
    let links = lh_concat_map (lh_sibling_list q) ks in
    let priv = MAP FST links and l = LENGTH ps and ls = lh_formals m in
    let names = APPEND (MAP lh_name fs) priv and c = lh_name (EL i wide) in
    let site = lh_walk e (MAP lh_name fs) (ls,l) q n [] [] (lh_weaken n a) in
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ i < LENGTH wide /\
    lh_absent priv (lh_weaken n a) /\ (!u. MEM u (FST site) ==> MEM u hits) /\
    SND site = lh_weaken n p /\
    ((?j zs. p = lh_apps (lh_var j) zs) \/
     (?f us zs. p = lh_call f us zs /\ MEM f names /\ LENGTH zs = l)) /\
    lh_call c ls bs = lh_weaken d p /\
    (?zs. APPEND (lh_vars l d) js = APPEND bs zs)
    ==> bs = lh_vars l d /\ p = lh_call c ls (lh_vars l 0) /\ a = lh_catalogue_call vs i`;;
