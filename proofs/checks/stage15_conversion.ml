(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_REBASE; LH_RETAG; LH_CONTEXT_CHANGE;
     LH_REBASE_AT; LH_REBASE_MAP; LH_REBASE_SPINE;
     LH_REBASE_ARG_EQ; LH_REBASE_RULES; LH_REBASE_SNOC;
     LH_REBASE_IMAGES; LH_REBASE_CONTEXT; LH_REBASE_STEP;
     LH_CONTEXT_CONVERSION; LH_REBASE_LOCAL; LH_REBASE_VAR;
     LH_REBASE_BINDER; LH_REBASE_CLOSED; LH_REBASE_FORM;
     LH_DELTA_ANY_CONTEXT; LH_CLOSED_BINDER; LH_TRANSPARENT_CONTEXT] in
  if List.length results <> 21 || List.length (List.sort_uniq compare results) <> 21
  then failwith "stage 15 conversion inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 15 conversion result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_REBASE_AT" LH_REBASE_AT
    `!qs ps ds. lh_rebase qs ps (APPEND qs ds) = APPEND ps ds`;
  lh_check "LH_REBASE_MAP" LH_REBASE_MAP
    `!qs ps l g.
    (?ds. g = APPEND qs ds) ==>
    let j = lh_rebase qs ps g and l' = MAP (lh_retag (lh_rebase qs ps)) l in
    (!x y a. MEM (lh_eq g x y a) l ==> MEM (lh_eq j x y a) l') /\
    (!x y a. MEM (lh_wh g x y a) l ==> MEM (lh_wh j x y a) l') /\
    (!c x h i a. MEM (lh_field g c x h i a) l ==> MEM (lh_field j c x h i a) l') /\
    (!b x y a. MEM (lh_eq (APPEND g [b]) x y a) l ==>
               MEM (lh_eq (APPEND j [b]) x y a) l') /\
    (MEM (lh_ctx g) l ==> MEM (lh_ctx j) l')`;
  lh_check "LH_REBASE_SPINE" LH_REBASE_SPINE
    `!p q g j.
    (!x y a. p (lh_eq g x y a) ==> q (lh_eq j x y a)) /\
    (!b x y a. p (lh_eq (APPEND g [b]) x y a) ==> q (lh_eq (APPEND j [b]) x y a))
    ==> !xs r cap f a t. lh_spine r cap p g f a xs t ==> lh_spine r cap q j f a xs t`;
  lh_check "LH_REBASE_ARG_EQ" LH_REBASE_ARG_EQ
    `!p q g j. (!x y a. p (lh_eq g x y a) ==> q (lh_eq j x y a))
    ==> !ds acc xs ys. lh_arg_eq p g acc ds xs ys ==> lh_arg_eq q j acc ds xs ys`;
  lh_check "LH_REBASE_RULES" LH_REBASE_RULES
    `!p q g j.
    (!x y a. p (lh_eq g x y a) ==> q (lh_eq j x y a)) /\
    (!x y a. p (lh_wh g x y a) ==> q (lh_wh j x y a)) /\
    (!c x h i a. p (lh_field g c x h i a) ==> q (lh_field j c x h i a)) /\
    (!b x y a. p (lh_eq (APPEND g [b]) x y a) ==> q (lh_eq (APPEND j [b]) x y a)) /\
    (!i t v. lh_local g i (lh_define t v) ==> lh_local j i (lh_define t v))
    ==> !e m r cap x y t.
        (lh_directed e m r cap p g x y t ==> lh_directed e m r cap q j x y t) /\
        (!f h i. lh_traverse e m r cap p g f x h i t ==>
                 lh_traverse e m r cap q j f x h i t) /\
        (~(?i. x = lh_var i /\ y = x /\ lh_local g i (lh_assume t)) ==>
         lh_equation e m r cap p g x y t ==> lh_equation e m r cap q j x y t)`;
  lh_check "LH_REBASE_SNOC" LH_REBASE_SNOC
    `!qs ps g b. lh_rebase qs ps (APPEND g [b]) = ps \/
               lh_rebase qs ps (APPEND g [b]) = APPEND (lh_rebase qs ps g) [b]`;
  lh_check "LH_REBASE_IMAGES" LH_REBASE_IMAGES
    `!qs ps l.
    let j = lh_rebase qs ps and l' = MAP (lh_retag (lh_rebase qs ps)) l in
    (!g x y a. MEM (lh_eq g x y a) l ==> MEM (lh_eq (j g) x y a) l') /\
    (!g. MEM (lh_ctx g) l ==> MEM (lh_ctx (j g)) l')`;
  lh_check "LH_REBASE_CONTEXT" LH_REBASE_CONTEXT
    `!qs ps e m r cap l z.
    LENGTH qs = LENGTH ps /\ lh_derives e m r cap (lh_ctx ps) /\
    ALL (lh_derives e m r cap) (MAP (lh_retag (lh_rebase qs ps)) l) /\
    lh_context_rule r cap (\u. MEM u l) z
    ==> lh_derives e m r cap (lh_retag (lh_rebase qs ps) z)`;
  lh_check "LH_REBASE_STEP" LH_REBASE_STEP
    `!e m r cap qs ps l z.
    lh_context_change e m r cap qs ps /\
    ALL (lh_derives e m r cap) (MAP (lh_retag (lh_rebase qs ps)) l) /\
    lh_derives e m r cap z /\ lh_rule e m r cap (\u. MEM u l) z
    ==> lh_derives e m r cap (lh_retag (lh_rebase qs ps) z)`;
  lh_check "LH_CONTEXT_CONVERSION" LH_CONTEXT_CONVERSION
    `!e m r cap qs ps. lh_context_change e m r cap qs ps ==>
      !z. lh_derives e m r cap z ==>
          lh_derives e m r cap (lh_retag (lh_rebase qs ps) z)`;
  lh_check "LH_REBASE_LOCAL" LH_REBASE_LOCAL
    `!g ds a b i z. lh_local (APPEND (lh_ext g a) ds) i z ==>
     lh_local (APPEND (lh_ext g b) ds) i z \/
     i = LENGTH ds /\ z = lh_assume (lh_weaken (SUC i) a) /\
     lh_local (APPEND (lh_ext g b) ds) i (lh_assume (lh_weaken (SUC i) b))`;
  lh_check "LH_REBASE_VAR" LH_REBASE_VAR
    `!e m r cap j i t.
    lh_local j i (lh_assume t) /\ lh_scoped m j t /\ lh_derives e m r cap (lh_ctx j)
    ==> lh_has (lh_derives e m r cap) j (lh_var i) t`;
  lh_check "LH_REBASE_BINDER" LH_REBASE_BINDER
    `!e m r cap g a b.
    lh_derives e m r cap (lh_ctx (lh_ext g b)) /\
    (!ds. lh_derives e m r cap (lh_ctx (APPEND (lh_ext g b) ds)) ==>
            lh_type_eq r cap (lh_derives e m r cap) (APPEND (lh_ext g b) ds)
                  (lh_weaken (SUC (LENGTH ds)) b) (lh_weaken (SUC (LENGTH ds)) a))
    ==> lh_context_change e m r cap (lh_ext g a) (lh_ext g b)`;
  lh_check "LH_REBASE_CLOSED" LH_REBASE_CLOSED
    `!a d. lh_scope 0 a ==> lh_weaken d a = a`;
  lh_check "LH_REBASE_FORM" LH_REBASE_FORM
    `!e m r cap g a b.
    lh_type_eq r cap (lh_derives e m r cap) g a b
    ==> lh_derives e m r cap (lh_ctx (lh_ext g a))`;
  lh_check "LH_DELTA_ANY_CONTEXT" LH_DELTA_ANY_CONTEXT
    `!e m r cap c us u n d a.
    lh_decl e m r cap c us (lh_sort_tm u) /\ MEM (lh_delta c n d) e /\
    a = lh_inst (lh_actuals us) d /\ lh_leval r u <= cap /\
    lh_scoped m [] (lh_const_tm c us) /\ lh_scoped m [] a /\
    lh_scoped m [] (lh_sort_tm u)
    ==> !g. lh_derives e m r cap (lh_ctx g) ==>
      lh_type_eq r cap (lh_derives e m r cap) g (lh_const_tm c us) a /\
      lh_type_eq r cap (lh_derives e m r cap) g a (lh_const_tm c us)`;
  lh_check "LH_CLOSED_BINDER" LH_CLOSED_BINDER
    `!e m r cap g a b.
    lh_derives e m r cap (lh_ctx g) /\ lh_scope 0 a /\ lh_scope 0 b /\
    (!j. lh_derives e m r cap (lh_ctx j) ==>
         lh_type_eq r cap (lh_derives e m r cap) j b a)
    ==> !z. lh_derives e m r cap z ==>
         lh_derives e m r cap (lh_retag (lh_rebase (lh_ext g a) (lh_ext g b)) z)`;
  lh_check "LH_TRANSPARENT_CONTEXT" LH_TRANSPARENT_CONTEXT
    `!e m r cap c us u n d a g.
    lh_decl e m r cap c us (lh_sort_tm u) /\ MEM (lh_delta c n d) e /\
    a = lh_inst (lh_actuals us) d /\ lh_leval r u <= cap /\
    lh_scoped m [] (lh_const_tm c us) /\ lh_scoped m [] a /\
    lh_scoped m [] (lh_sort_tm u) /\ lh_derives e m r cap (lh_ctx g)
    ==> !ds. let q = APPEND (lh_ext g (lh_const_tm c us)) ds
             and p = APPEND (lh_ext g a) ds
             and check = lh_derives e m r cap in
       (check (lh_ctx q) <=> check (lh_ctx p)) /\
       (!x y t. check (lh_eq q x y t) <=> check (lh_eq p x y t)) /\
       (!x y t. check (lh_wh q x y t) <=> check (lh_wh p x y t)) /\
       (!f x h i t. check (lh_field q f x h i t) <=> check (lh_field p f x h i t))`;;
