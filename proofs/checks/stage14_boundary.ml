(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_OLDER_AT_RANK; LH_OLDER_UNIQUE; LH_OLDER_RUN;
     LH_VISIT_ARITY; LH_WALK_ARITY; LH_HIT_ARITY;
     LH_PAST_ARITY; LH_RECORDED_BOUNDARY; LH_UNDER_SPINE;
     LH_SUPPLIED_SPINE; LH_SPLIT_UNSUPPLIED; LH_WRITTEN_BOUNDARY;
     LH_BOUNDARY_HEAD; LH_WALK_SPINE; LH_TAKE_PREFIX;
     LH_VISIT_SUFFIX; LH_WALK_SUFFIX; LH_SCAN_BOUNDARY;
     LH_APPS_NONEMPTY; LH_VISIT_APPLIED; LH_WALK_APPLIED;
     LH_INHERITED_APPLICATION; LH_PAINT_ARGUMENTS; LH_APPLICATION_REMAINS;
     LH_PAINT_BOUNDARY; LH_DISCOVERY_CUT] in
  if List.length results <> 26 || List.length (List.sort_uniq compare results) <> 26
  then failwith "Stage 14 boundary inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 boundary result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_OLDER_AT_RANK" LH_OLDER_AT_RANK
    `!l cap c fs.
    lh_program lh_catalog cap [] l /\ lh_older (lh_record_run [] l) c fs
    ==> ?m ks hits wide vs packs.
      FST (EL (lh_record_rank l c - 1) l) = lh_inductives m fs ks hits wide vs packs`;
  lh_check "LH_OLDER_UNIQUE" LH_OLDER_UNIQUE
    `!l cap c fs gs.
    lh_program lh_catalog cap [] l /\ lh_older (lh_record_run [] l) c fs /\
    lh_older (lh_record_run [] l) c gs ==> fs = gs`;
  lh_check "LH_OLDER_RUN" LH_OLDER_RUN
    `!l e c fs. lh_older e c fs ==> lh_older (lh_record_run e l) c fs`;
  lh_check "LH_VISIT_ARITY" LH_VISIT_ARITY
    `!e s p q d f us xs ys gs ts qs c j zs.
    MEM (lh_found (lh_nested gs ts qs) c j zs) (FST (lh_visit e s p q d f us xs ys))
    ==> lh_older e c gs /\ LENGTH zs = LENGTH (lh_pars (HD gs))`;
  lh_check "LH_WALK_ARITY" LH_WALK_ARITY
    `!t e s p q d xs ys gs us qs c j zs.
    MEM (lh_found (lh_nested gs us qs) c j zs) (FST (lh_walk e s p q d xs ys t))
    ==> lh_older e c gs /\ LENGTH zs = LENGTH (lh_pars (HD gs))`;
  lh_check "LH_HIT_ARITY" LH_HIT_ARITY
    `!e s p q fs ps keys hits gs us qs c j zs.
    lh_discovery e s p q fs ps keys hits /\
    MEM (lh_found (lh_nested gs us qs) c j zs) hits
    ==> lh_older e c gs /\ LENGTH zs = LENGTH (lh_pars (HD gs))`;
  lh_check "LH_PAST_ARITY" LH_PAST_ARITY
    `!xs ys cap s p q fs ps keys hits gs us qs c j zs.
    let e = lh_record_run [] (APPEND xs ys) in
    lh_program lh_catalog cap [] (APPEND xs ys) /\
    lh_discovery e s p q fs ps keys hits /\ MEM (lh_found (lh_nested gs us qs) c j zs) hits
    ==> !hs. lh_older (lh_record_run [] xs) c hs ==> LENGTH zs = LENGTH (lh_pars (HD hs))`;
  lh_check "LH_RECORDED_BOUNDARY" LH_RECORDED_BOUNDARY
    `!xs ys cap later params q fs ps keys hits gs us qs f n zs.
    lh_program lh_catalog cap [] (APPEND xs ys) /\
    lh_discovery (lh_record_run [] (APPEND xs ys)) later params q fs ps keys hits /\
    MEM (lh_found (lh_nested gs us qs) f n zs) hits
    ==> lh_good_hit ps (lh_found (lh_nested gs us qs) f n zs) /\ ~(zs = []) /\
        (!hs. lh_older (lh_record_run [] xs) f hs ==> LENGTH zs = LENGTH (lh_pars (HD hs)))`;
  lh_check "LH_UNDER_SPINE" LH_UNDER_SPINE
    `!xs t n b. lh_under n t b ==> lh_under n (lh_apps t xs) b`;
  lh_check "LH_SUPPLIED_SPINE" LH_SUPPLIED_SPINE
    `!n s i b xs names.
    ITER n lh_lift s i = lh_apps (lh_weaken n b) xs
    ==> lh_from_args names s b`;
  lh_check "LH_SPLIT_UNSUPPLIED" LH_SPLIT_UNSUPPLIED
    `!t n s q b xs x names.
    ~lh_from_args names s b /\
    lh_sub (ITER n lh_lift s) (lh_inst q t) =
       lh_apply (lh_apps (lh_weaken n b) xs) x
    ==> ?f a. t = lh_apply f a /\
          lh_sub (ITER n lh_lift s) (lh_inst q f) = lh_apps (lh_weaken n b) xs /\
          lh_sub (ITER n lh_lift s) (lh_inst q a) = x`;
  lh_check "LH_WRITTEN_BOUNDARY" LH_WRITTEN_BOUNDARY
    `!xs t n s q b names.
    ~lh_from_args names s b /\
    lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_apps (lh_weaken n b) xs
    ==> ?p ys. t = lh_apps p ys /\
        lh_sub (ITER n lh_lift s) (lh_inst q p) = lh_weaken n b /\
        xs = MAP (lh_sub (ITER n lh_lift s) o lh_inst q) ys`;
  lh_check "LH_BOUNDARY_HEAD" LH_BOUNDARY_HEAD
    `!t args s q f us xs.
    lh_tip (lh_sub s (lh_inst q t)) (MAP (lh_sub s o lh_inst q) args) =
      (lh_const_tm f us,xs)
    ==> (?ys vs. lh_apps t args = lh_call f vs ys /\ LENGTH ys = LENGTH xs) \/
        (?ys i. lh_apps t args = lh_apps (lh_var i) ys)`;
  lh_check "LH_WALK_SPINE" LH_WALK_SPINE
    `!zs e s p q n xs ys t.
    SND (lh_walk e s p q n xs ys (lh_apps t zs)) =
    SND (lh_walk e s p q n (APPEND zs xs)
      (APPEND (MAP (\x. SND (lh_walk e s p q n [] [] x)) zs) ys) t)`;
  lh_check "LH_TAKE_PREFIX" LH_TAKE_PREFIX
    `!xs ys:A list. lh_first_n (LENGTH xs) (APPEND xs ys) = xs`;
  lh_check "LH_VISIT_SUFFIX" LH_VISIT_SUFFIX
    `!e s p q n f us xs ys zs ws.
    LENGTH ys = LENGTH xs /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs)))
    ==> SND (lh_visit e s p q n f us (APPEND xs zs) (APPEND ys ws)) =
        lh_apps (SND (lh_visit e s p q n f us xs ys)) ws`;
  lh_check "LH_WALK_SUFFIX" LH_WALK_SUFFIX
    `!t s q f us xs e names p ren n zs.
    lh_sub s (lh_inst q t) = lh_call f us xs /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs)))
    ==> SND (lh_walk e names p ren n [] [] (lh_apps t zs)) =
        lh_apps (SND (lh_walk e names p ren n [] [] t))
          (MAP (\x. SND (lh_walk e names p ren n [] [] x)) zs)`;
  lh_check "LH_SCAN_BOUNDARY" LH_SCAN_BOUNDARY
    `!t n m s q f us xs qs names ps fs e old ls ren tail.
    lh_good_hit ps (lh_found (lh_nested fs us qs) f n xs) /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs))) /\
    lh_scope (n + m) t /\
    lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_apps (lh_call f us xs) tail /\
    ~lh_from_args names s (lh_call f us qs)
    ==> ?p ys a u.
        t = lh_apps p ys /\
        tail = MAP (lh_sub (ITER n lh_lift s) o lh_inst q) ys /\
        lh_sub (ITER n lh_lift s) (lh_inst q p) = lh_call f us xs /\
        ~lh_absent names (lh_inst q p) /\
        lh_scope m a /\ p = lh_weaken n a /\ lh_sub s (lh_inst q a) = lh_call f us qs /\
        lh_scope m u /\ SND (lh_walk e old (ls,m) ren n [] [] p) = lh_weaken n u /\
        SND (lh_walk e old (ls,m) ren n [] [] t) =
          lh_apps (lh_weaken n u) (MAP (\x. SND (lh_walk e old (ls,m) ren n [] [] x)) ys)`;
  lh_check "LH_APPS_NONEMPTY" LH_APPS_NONEMPTY
    `!xs t. ~(xs = []) ==> ?a b. lh_apps t xs = lh_apply a b`;
  lh_check "LH_VISIT_APPLIED" LH_VISIT_APPLIED
    `!e s ls m ren d c us xs ys. 0 < m /\ ~(ys = [])
    ==> ?a b. SND (lh_visit e s (ls,m) ren d c us xs ys) = lh_apply a b`;
  lh_check "LH_WALK_APPLIED" LH_WALK_APPLIED
    `!t e s ls m ren d xs ys. 0 < m /\ ~(ys = [])
    ==> ?a b. SND (lh_walk e s (ls,m) ren d xs ys t) = lh_apply a b`;
  lh_check "LH_INHERITED_APPLICATION" LH_INHERITED_APPLICATION
    `!p n s q f us xs names.
    ~(xs = []) /\ lh_sub (ITER n lh_lift s) (lh_inst q p) = lh_call f us xs /\
    ~lh_absent names (lh_inst q p)
    ==> ?a b. p = lh_apply a b`;
  lh_check "LH_PAINT_ARGUMENTS" LH_PAINT_ARGUMENTS
    `!xs ys f h P g n.
    lh_painted P g n f h /\ ALL2 (lh_painted P g n) xs ys
    ==> lh_painted P g n (lh_apps f xs) (lh_apps h ys)`;
  lh_check "LH_APPLICATION_REMAINS" LH_APPLICATION_REMAINS
    `!p e old ls m ren n.
    0 < m /\ (?a b. p = lh_apply a b)
    ==> ?h x. SND (lh_walk e old (ls,m) ren n [] [] p) = lh_apply h x`;
  lh_check "LH_PAINT_BOUNDARY" LH_PAINT_BOUNDARY
    `!u n xs. (?h x. lh_weaken n u = lh_apply h x)
    ==> !P g ys. P u /\ ALL2 (lh_painted P g n) xs ys
      ==> lh_painted P g n (lh_apps (lh_weaken n u) xs) (lh_apps (lh_const_tm g []) ys)`;
  lh_check "LH_DISCOVERY_CUT" LH_DISCOVERY_CUT
    `!xs ys cap later params r fs ps keys hits gs us qs f n zs t m s q names old ls ren tail.
    let e = lh_record_run [] xs in
    (lh_program lh_catalog cap [] (APPEND xs ys) /\
     lh_discovery (lh_record_run [] (APPEND xs ys)) later params r fs ps keys hits /\
     MEM (lh_found (lh_nested gs us qs) f n zs) hits) /\
    0 < m /\ lh_scope (n + m) t /\
    lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_apps (lh_call f us zs) tail /\
    ~lh_from_args names s (lh_call f us qs)
    ==> ?p args a u.
        t = lh_apps p args /\ tail = MAP (lh_sub (ITER n lh_lift s) o lh_inst q) args /\
        ~lh_absent names (lh_inst q p) /\
        lh_scope m a /\ p = lh_weaken n a /\ lh_sub s (lh_inst q a) = lh_call f us qs /\
        lh_scope m u /\ SND (lh_walk e old (ls,m) ren n [] [] p) = lh_weaken n u /\
        (!P g more.
          P u /\ ALL2 (lh_painted P g n) (MAP (\x. SND (lh_walk e old (ls,m) ren n [] [] x)) args) more
          ==> lh_painted P g n (SND (lh_walk e old (ls,m) ren n [] [] t))
                (lh_apps (lh_const_tm g []) more))`;;
