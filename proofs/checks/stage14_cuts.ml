(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_WEAKEN_CANCEL; LH_DROP_BINDERS; LH_CUT_REFLECT;
     LH_CUT_SCOPE; LH_CUT_INHERITED; LH_CUT_REJECT_BOUND;
     LH_LOWER_SCOPED; LH_SPINE_USES; LH_AFTER_MEMBER;
     LH_MEM_REVERSE; LH_VARS_BELOW; LH_VISIT_BELOW;
     LH_WALK_BELOW; LH_VARS_SCOPE; LH_VISIT_SCOPE;
     LH_WALK_SCOPE; LH_EXPANDED_CUT; LH_HIT_WEAKEN;
     LH_ALIGNED_CUT] in
  if List.length results <> 19 || List.length (List.sort_uniq compare results) <> 19
  then failwith "Stage 14 cuts inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 cuts result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_WEAKEN_CANCEL" LH_WEAKEN_CANCEL
    `!d t. lh_rename (\i. i - d) (lh_weaken d t) = t`;
  lh_check "LH_DROP_BINDERS" LH_DROP_BINDERS
    `!n t. (!i. lh_uses i t ==> n <= i) ==>
         t = lh_weaken n (lh_rename (\i. i - n) t)`;
  lh_check "LH_CUT_REFLECT" LH_CUT_REFLECT
    `!n s q t b.
    lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_weaken n b
    ==> (!i. lh_uses i t ==> n <= i)`;
  lh_check "LH_CUT_SCOPE" LH_CUT_SCOPE
    `!n m s q t b.
    lh_scope (n + m) t /\ lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_weaken n b
    ==> ?p. lh_scope m p /\ t = lh_weaken n p /\ lh_sub s (lh_inst q p) = b`;
  lh_check "LH_CUT_INHERITED" LH_CUT_INHERITED
    `!names n s q t b.
    ~lh_from_args names s b /\ lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_weaken n b
    ==> ~lh_absent names (lh_inst q t)`;
  lh_check "LH_CUT_REJECT_BOUND" LH_CUT_REJECT_BOUND
    `!n s q t b.
    ~(lh_sub (ITER (SUC n) lh_lift s) (lh_inst q (lh_apply t (lh_var n))) =
      lh_weaken (SUC n) b)`;
  lh_check "LH_LOWER_SCOPED" LH_LOWER_SCOPED
    `!n m t. lh_scope (n + m) t /\ (!i. lh_uses i t ==> n <= i)
           ==> ?p. lh_scope m p /\ t = lh_weaken n p`;
  lh_check "LH_SPINE_USES" LH_SPINE_USES
    `!xs t i. lh_uses i (lh_apps t xs) <=> lh_uses i t \/ ?x. MEM x xs /\ lh_uses i x`;
  lh_check "LH_AFTER_MEMBER" LH_AFTER_MEMBER
    `!xs:A list n t. MEM t (lh_after n xs) ==> MEM t xs`;
  lh_check "LH_MEM_REVERSE" LH_MEM_REVERSE
    `!xs:A list x. MEM x (REVERSE xs) <=> MEM x xs`;
  lh_check "LH_VARS_BELOW" LH_VARS_BELOW
    `!n d i t. i < d /\ MEM t (lh_vars n d) ==> ~lh_uses i t`;
  lh_check "LH_VISIT_BELOW" LH_VISIT_BELOW
    `!e s p q d f us xs ys i.
    i < d /\ lh_uses i (SND (lh_visit e s p q d f us xs ys)) ==>
    ?t. MEM t ys /\ lh_uses i t`;
  lh_check "LH_WALK_BELOW" LH_WALK_BELOW
    `!a e s p q d xs ys i.
    i < d /\ lh_uses i (SND (lh_walk e s p q d xs ys a))
    ==> lh_uses i a \/ ?t. MEM t ys /\ lh_uses i t`;
  lh_check "LH_VARS_SCOPE" LH_VARS_SCOPE
    `!n d. ALL (lh_scope (d + n)) (lh_vars n d)`;
  lh_check "LH_VISIT_SCOPE" LH_VISIT_SCOPE
    `!e s ls m q d f us xs ys.
    ALL (lh_scope (d + m)) ys ==>
    lh_scope (d + m) (SND (lh_visit e s (ls,m) q d f us xs ys))`;
  lh_check "LH_WALK_SCOPE" LH_WALK_SCOPE
    `!a e s ls m q d xs ys.
    lh_scope (d + m) a /\ ALL (lh_scope (d + m)) ys ==>
    lh_scope (d + m) (SND (lh_walk e s (ls,m) q d xs ys a))`;
  lh_check "LH_EXPANDED_CUT" LH_EXPANDED_CUT
    `!n m s q t b e names ls ren.
    lh_scope (n + m) t /\ lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_weaken n b
    ==> ?p. lh_scope m p /\
            SND (lh_walk e names (ls,m) ren n [] [] t) = lh_weaken n p`;
  lh_check "LH_HIT_WEAKEN" LH_HIT_WEAKEN
    `!ps fs us qs f n xs.
    lh_good_hit ps (lh_found (lh_nested fs us qs) f n xs)
    ==> lh_call f us xs = lh_weaken n (lh_call f us qs)`;
  lh_check "LH_ALIGNED_CUT" LH_ALIGNED_CUT
    `!ps fs us qs f n xs t m s q names e old ls ren.
    lh_good_hit ps (lh_found (lh_nested fs us qs) f n xs) /\
    lh_scope (n + m) t /\
    lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_call f us xs /\
    ~lh_from_args names s (lh_call f us qs)
    ==> ~lh_absent names (lh_inst q t) /\
        (?p. lh_scope m p /\ t = lh_weaken n p /\
             lh_sub s (lh_inst q p) = lh_call f us qs) /\
        (?u. lh_scope m u /\
             SND (lh_walk e old (ls,m) ren n [] [] t) = lh_weaken n u)`;;
