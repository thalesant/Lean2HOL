(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_PAINTED; LH_PAINT_ID; LH_ABSENCE_RENAME; LH_PAINT_ABSENT; LH_PAINT_RENAME;
     LH_PAINT_LIFT; LH_PAINT_SUB; LH_PAINT_PLUG; LH_PAINT_VALUE; LH_PAINT_SPINE;
     LH_EMPTY_SPINE; LH_PAINT_FREE_ARGS; LH_SPINE_CLEAR; LH_PAINT_HEAD;
     LH_PAINT_ENDPOINT; LH_PAINT_CLEAN; LH_PAINT_BETA; LH_PAINT_MIXED] in
  if List.length results <> 18 || List.length (List.sort_uniq compare results) <> 18
  then failwith "Stage 14 paint inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 paint result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PAINT_ID" LH_PAINT_ID
    `!t P g n. lh_painted P g n t t`;
  lh_check "LH_ABSENCE_RENAME" LH_ABSENCE_RENAME
    `!t r cs. lh_absent cs (lh_rename r t) <=> lh_absent cs t`;
  lh_check "LH_PAINT_ABSENT" LH_PAINT_ABSENT
    `!t P g n u cs.
    lh_painted P g n t u /\ lh_absent cs t /\ (!p. P p ==> ~lh_absent cs p)
    ==> u = t`;
  lh_check "LH_PAINT_RENAME" LH_PAINT_RENAME
    `!t P g n u r m.
    lh_painted P g n t u /\ (!i. r (n + i) = m + i)
    ==> lh_painted P g m (lh_rename r t) (lh_rename r u)`;
  lh_check "LH_PAINT_LIFT" LH_PAINT_LIFT
    `!P g n s t m.
     (!i. lh_painted P g m (s i) (t i)) /\ (!i. s (n+i) = lh_var (m+i))
     ==> (!i. lh_painted P g (SUC m) (lh_lift s i) (lh_lift t i)) /\
         (!i. lh_lift s (SUC n+i) = lh_var (SUC m+i))`;
  lh_check "LH_PAINT_SUB" LH_PAINT_SUB
    `!a P g n b s t m.
    lh_painted P g n a b /\ (!i. lh_painted P g m (s i) (t i)) /\
    (!i. s (n+i) = lh_var (m+i))
    ==> lh_painted P g m (lh_sub s a) (lh_sub t b)`;
  lh_check "LH_PAINT_PLUG" LH_PAINT_PLUG
    `!P g n b b' a a'.
     lh_painted P g (SUC n) b b' /\ lh_painted P g n a a'
     ==> lh_painted P g n (lh_plug a b) (lh_plug a' b')`;
  lh_check "LH_PAINT_VALUE" LH_PAINT_VALUE
    `!a P g n b k:num->A->bool w r base d.
    lh_painted P g n a b /\ lh_shifted base n d /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) [])
    ==> lh_eval k w r d b = lh_eval k w r d a`;
  lh_check "LH_PAINT_SPINE" LH_PAINT_SPINE
    `!xs P g n f u.
    lh_painted P g n (lh_apps f xs) u ==>
    (?a ys. lh_painted P g n f a /\ ALL2 (lh_painted P g n) xs ys /\ u = lh_apps a ys) \/
    (?p bs cs ys. P p /\ xs = APPEND bs cs /\
         lh_apps f bs = lh_weaken n p /\ ALL2 (lh_painted P g n) cs ys /\
         u = lh_apps (lh_const_tm g []) ys)`;
  lh_check "LH_EMPTY_SPINE" LH_EMPTY_SPINE
    `!xs k:num->A->bool w r N J G d h f.
     lh_notes k w r N J G d h f = {}
     ==> lh_notes k w r N J G d h (lh_apps f xs) = {}`;
  lh_check "LH_PAINT_FREE_ARGS" LH_PAINT_FREE_ARGS
    `!xs ys P g n cs. ALL2 (lh_painted P g n) xs ys /\
    ALL (lh_absent cs) xs /\ (!p. P p ==> ~lh_absent cs p)
    ==> ys = xs`;
  lh_check "LH_SPINE_CLEAR" LH_SPINE_CLEAR
    `!xs k:num->A->bool w r N J G d h f.
    (!i. lh_admissible N (d i) (h i)) /\
    ~(lh_notes k w r N J G d h (lh_apps f xs) = {})
    ==> lh_clear N (lh_eval k w r d) f xs`;
  lh_check "LH_PAINT_HEAD" LH_PAINT_HEAD
    `!P g n c us as0 u k:num->A->bool w r N J G d h.
    lh_painted P g n (lh_call c us as0) u /\
    lh_notes k w r N J G d h (lh_const_tm c us) = {} /\
    ~(lh_notes k w r N J G d h u = {})
    ==> ?p bs cs ys. P p /\ as0 = APPEND bs cs /\ lh_call c us bs = lh_weaken n p /\
           ALL2 (lh_painted P g n) cs ys /\ u = lh_apps (lh_const_tm g []) ys`;
  lh_check "LH_PAINT_ENDPOINT" LH_PAINT_ENDPOINT
    `!k:num->A->bool w r N J G d h P g n names c us ps js u xs ds b is tag Q.
    lh_painted P g n (lh_call c us (APPEND ps js)) u /\
    (!p. P p ==> ~lh_absent names p) /\ ALL (lh_absent names) js /\
    (!p bs. P p /\ lh_call c us bs = lh_weaken n p /\
            (?zs. APPEND ps js = APPEND bs zs)
            ==> bs = ps /\ Q p /\
                lh_notes k w r N J G d h (lh_const_tm g []) =
                lh_marker k N tag [] (lh_eval k w r d (lh_const_tm g [])) (LENGTH js)) /\
    (!i. lh_admissible N (d i) (h i)) /\
    lh_notes k w r N J G d h (lh_const_tm c us) = {} /\
    lh_follow k (lh_notes k w r N J G d h u) xs ds b is
    ==> (?p. P p /\ Q p /\ lh_call c us ps = lh_weaken n p) /\
        xs = [] /\ ds = [] /\ b = tag /\ is = MAP (lh_eval k w r d) js`;
  lh_check "LH_PAINT_CLEAN" LH_PAINT_CLEAN
    `!k:num->A->bool w r N J G d h names P g n t u xs ds b js.
    lh_painted P g n t u /\ lh_absent names t /\
    (!p. P p ==> ~lh_absent names p) /\
    (!i ns. ~MEM i names ==> lh_pure (G (lh_global i ns))) /\
    (!bs. lh_pure (G (lh_bytes bs))) /\ (!i. lh_pure (h i))
    ==> ~lh_follow k (lh_notes k w r N J G d h u) xs ds b js`;
  lh_check "LH_PAINT_BETA" LH_PAINT_BETA
    `!k:num->A->bool w r N J G d h base P g n a b x a' b' x'.
    lh_painted P g n a a' /\ lh_painted P g (SUC n) b b' /\
    lh_painted P g n x x' /\ lh_shifted base n d /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    (!i. lh_admissible N (d i) (h i)) /\
    ~(N (lh_eval k w r d (lh_lam_tm a b))) /\
    lh_eval k w r d x IN lh_el k (lh_eval k w r d a) /\
    lh_eval k w r d (lh_apply (lh_lam_tm a b) x) = lh_eval k w r d (lh_plug x b)
    ==> lh_painted P g n (lh_plug x b) (lh_plug x' b') /\
        lh_notes k w r N J G d h (lh_apply (lh_lam_tm a' b') x') =
        lh_notes k w r N J G d h (lh_plug x' b')`;
  lh_check "LH_PAINT_MIXED" LH_PAINT_MIXED
    `!k:num->A->bool w r N J G d h i t g tag.
    h i = {} /\ G (lh_global g []) = {lh_stop tag []} /\
    ~N (w (lh_global g []) [])
    ==> lh_painted (\p. p = lh_apply (lh_var i) t) g 0
          (lh_apply (lh_var i) t) (lh_const_tm g []) /\
        lh_notes k w r N J G d h (lh_apply (lh_var i) t) = {} /\
        lh_follow k (lh_notes k w r N J G d h (lh_const_tm g [])) [] [] tag [] /\
        (!z. lh_painted (\p. p = lh_apply (lh_var i) t) g 0 (lh_var i) z ==> z = lh_var i)`;;
