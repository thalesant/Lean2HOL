(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_TAKE_MORE; LH_VISIT_MORE; LH_WALK_MORE;
     LH_WALK_PREFIX_HITS; LH_WALK_PREFIX_ALL; LH_READS_APPS;
     LH_CUT_EVAL; LH_CUT_VALUE; LH_VOCAB_NAMED;
     LH_HEADER_ONLY; LH_WRITTEN_NAMES; LH_INST_ABSENT;
     LH_UNWRITE_ABSENT; LH_ABSENT_APPEND; LH_CUT_CONTENT;
     LH_WRAPPER_TRACE] in
  if List.length results <> 16 || List.length (List.sort_uniq compare results) <> 16
  then failwith "Stage 14 evidence inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 evidence result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_TAKE_MORE" LH_TAKE_MORE
    `!n xs ys:A list. n <= LENGTH xs ==>
    lh_first_n n (APPEND xs ys) = lh_first_n n xs`;
  lh_check "LH_VISIT_MORE" LH_VISIT_MORE
    `!e s p q n f us xs ys zs ws h.
    MEM h (FST (lh_visit e s p q n f us xs ys))
    ==> MEM h (FST (lh_visit e s p q n f us (APPEND xs zs) ws))`;
  lh_check "LH_WALK_MORE" LH_WALK_MORE
    `!t e s p q n xs ys zs ws h.
    MEM h (FST (lh_walk e s p q n xs ys t))
    ==> MEM h (FST (lh_walk e s p q n (APPEND xs zs) ws t))`;
  lh_check "LH_WALK_PREFIX_HITS" LH_WALK_PREFIX_HITS
    `!zs e s p q n t h.
    MEM h (FST (lh_walk e s p q n [] [] t))
    ==> MEM h (FST (lh_walk e s p q n [] [] (lh_apps t zs)))`;
  lh_check "LH_WALK_PREFIX_ALL" LH_WALK_PREFIX_ALL
    `!P e s p q n t args.
    ALL P (FST (lh_walk e s p q n [] [] (lh_apps t args)))
    ==> ALL P (FST (lh_walk e s p q n [] [] t))`;
  lh_check "LH_READS_APPS" LH_READS_APPS
    `!xs keys r t. lh_reads keys r (lh_apps t xs) <=>
    lh_reads keys r t /\ ALL (lh_reads keys r) xs`;
  lh_check "LH_CUT_EVAL" LH_CUT_EVAL
    `!k:num->A->bool w r d e names p ren n t args a u.
    ALL (lh_hit_value k w r d p ren) (FST (lh_walk e names p ren n [] [] (lh_apps t args))) /\
    t = lh_weaken n a /\ SND (lh_walk e names p ren n [] [] t) = lh_weaken n u
    ==> lh_eval k w r d u = lh_eval k w r d a`;
  lh_check "LH_CUT_VALUE" LH_CUT_VALUE
    `!k:num->A->bool w v r d q s keys e names p ren n t args a u b.
    let level = lh_leval r o q and base = lh_eval k v r d o s in
    lh_agrees keys w v /\ lh_reads keys level (lh_apps t args) /\
    ALL (lh_hit_value k w level base p ren)
        (FST (lh_walk e names p ren n [] [] (lh_apps t args))) /\
    t = lh_weaken n a /\ SND (lh_walk e names p ren n [] [] t) = lh_weaken n u /\
    lh_sub s (lh_inst q a) = b
    ==> lh_eval k w level base u = lh_eval k v r d b`;
  lh_check "LH_VOCAB_NAMED" LH_VOCAB_NAMED
    `!e c. lh_prepared e /\
     ((?ns. lh_global c ns IN lh_vocab e) \/ (?j. lh_projection c j IN lh_vocab e))
    ==> lh_named e c`;
  lh_check "LH_HEADER_ONLY" LH_HEADER_ONLY
    `!e b m fs c.
    let keys = lh_vocab (APPEND e (lh_permit b (lh_headers m fs))) in
    lh_prepared e /\ ((?ns. lh_global c ns IN keys) \/ (?j. lh_projection c j IN keys))
    ==> lh_named e c \/ MEM c (MAP lh_name fs)`;
  lh_check "LH_WRITTEN_NAMES" LH_WRITTEN_NAMES
    `!t e b m fs r names.
    lh_prepared e /\ (!c. lh_named e c ==> ~MEM c names) /\
    lh_reads (lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))) r t /\
    lh_absent (MAP lh_name fs) t ==> lh_absent names t`;
  lh_check "LH_INST_ABSENT" LH_INST_ABSENT
    `!t names q. lh_absent names (lh_inst q t) <=> lh_absent names t`;
  lh_check "LH_UNWRITE_ABSENT" LH_UNWRITE_ABSENT
    `!t priv back m n ys.
    lh_absent priv t ==> lh_unwrite (lh_back priv back m) n ys t = lh_apps t ys`;
  lh_check "LH_ABSENT_APPEND" LH_ABSENT_APPEND
    `!t xs ys. lh_absent (APPEND xs ys) t <=> lh_absent xs t /\ lh_absent ys t`;
  lh_check "LH_CUT_CONTENT" LH_CUT_CONTENT
    `!e b m fs r names t args priv back p ren n q u.
    lh_prepared e /\ (!c. lh_named e c ==> ~MEM c names) /\
    lh_reads (lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))) r (lh_apps t args) /\
    lh_absent priv (lh_apps t args) /\
    ALL (lh_hit_undo ren (lh_back priv back (SND p)) p)
        (FST (lh_walk e (MAP lh_name fs) p ren n [] [] (lh_apps t args))) /\
    ~lh_absent names (lh_inst q t) /\
    SND (lh_walk e (MAP lh_name fs) p ren n [] [] t) = lh_weaken n u
    ==> ~lh_absent (APPEND (MAP lh_name fs) priv) u`;
  lh_check "LH_WRAPPER_TRACE" LH_WRAPPER_TRACE
    `let a = lh_assume (lh_sort_tm lh_zero) in
    let fs = [lh_fam 1 [a] [a] lh_zero []] in
    let e = [lh_block 0 fs []] in
    let j = lh_const_tm 0 [] in
    let inner = lh_call 1 [] [j] in
    let first = lh_nested fs [] [j] and outer = lh_nested fs [] [inner] in
    let ren = \key f. if key = first then 3 else 4 in
    let run = lh_walk e [0] ([],1) ren 0 [] [] in
    run (lh_call 1 [] [inner;inner]) =
      ([lh_found outer 1 0 [inner]; lh_found first 1 0 [j]; lh_found first 1 0 [j]],
       lh_call 4 [] [lh_var 0;lh_call 3 [] [lh_var 0]]) /\
    run (lh_call 1 [] [inner]) =
      ([lh_found outer 1 0 [inner]; lh_found first 1 0 [j]],
       lh_call 4 [] [lh_var 0])`;;
