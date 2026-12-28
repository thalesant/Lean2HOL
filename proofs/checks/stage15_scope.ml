(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_AGREE_BELOW; LH_SCOPED_PREMISES; LH_BELOW_LEVEL;
     LH_BELOW_LEVELS; LH_BELOW_ARGUMENTS; LH_BELOW_DECL;
     LH_BELOW_SUBSTITUTED; LH_DERIVED_PREMISES; LH_BELOW_TYPE_EQ;
     LH_BELOW_LEGAL; LH_BELOW_SPINE; LH_BELOW_PEER;
     LH_BELOW_MAJOR; LH_BELOW_CORE_GUARDS; LH_BELOW_EQUATION;
     LH_BELOW_RULE; LH_BELOW_DERIVES; LH_BELOW_EQUAL;
     LH_BELOW_FINITE; LH_BELOW_SEQ; LH_BELOW_TAG;
     LH_BELOW_AT; LH_BELOW_LAYERS; LH_BELOW_STATUS;
     LH_BELOW_FIELDS; LH_FINITE_STATUS; LH_SCOPED_CLAIM] in
  if List.length results <> 27 || List.length (List.sort_uniq compare results) <> 27
  then failwith "stage 15 scope inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 15 scope result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_BELOW_LEVEL" LH_BELOW_LEVEL
    `!m r s. lh_agree_below m r s
    ==> !u. lh_lscope m u ==> lh_leval r u = lh_leval s u`;
  lh_check "LH_BELOW_LEVELS" LH_BELOW_LEVELS
    `!m r s. lh_agree_below m r s ==> !us. ALL (lh_lscope m) us ==>
    MAP (lh_leval r) us = MAP (lh_leval s) us`;
  lh_check "LH_BELOW_ARGUMENTS" LH_BELOW_ARGUMENTS
    `!m r s. lh_agree_below m r s ==>
    !n cap us. lh_arguments n m r cap us <=> lh_arguments n m s cap us`;
  lh_check "LH_BELOW_DECL" LH_BELOW_DECL
    `!m r s. lh_agree_below m r s ==>
    !e cap c us a. lh_decl e m r cap c us a <=> lh_decl e m s cap c us a`;
  lh_check "LH_BELOW_SUBSTITUTED" LH_BELOW_SUBSTITUTED
    `!m r s us. lh_agree_below m r s /\ ALL (lh_lscope m) us
    ==> !v. lh_leval r (lh_lsub (lh_actuals us) v) =
            lh_leval s (lh_lsub (lh_actuals us) v)`;
  lh_check "LH_DERIVED_PREMISES" LH_DERIVED_PREMISES
    `!e m r cap p. (!z. p z ==> lh_derives e m r cap z)
                  ==> lh_scoped_premises m p`;
  lh_check "LH_BELOW_TYPE_EQ" LH_BELOW_TYPE_EQ
    `!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !cap g a b. lh_type_eq r cap p g a b <=> lh_type_eq s cap p g a b`;
  lh_check "LH_BELOW_LEGAL" LH_BELOW_LEGAL
    `!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !cap g f x h i a. lh_legal r cap p g f x h i a <=> lh_legal s cap p g f x h i a`;
  lh_check "LH_BELOW_SPINE" LH_BELOW_SPINE
    `!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !xs cap g f a b. lh_spine r cap p g f a xs b <=> lh_spine s cap p g f a xs b`;
  lh_check "LH_BELOW_PEER" LH_BELOW_PEER
    `!m r s. lh_agree_below m r s ==>
    !e cap n v vs peers rows i us ps ls js.
     lh_peer_at e m r cap n v vs peers rows i us ps ls js <=>
     lh_peer_at e m s cap n v vs peers rows i us ps ls js`;
  lh_check "LH_BELOW_MAJOR" LH_BELOW_MAJOR
    `!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !e cap g vs a c ss us qs xs z zz ty.
     lh_major_mode e m r cap p g vs a c ss us qs xs z zz ty <=>
     lh_major_mode e m s cap p g vs a c ss us qs xs z zz ty`;
  lh_check "LH_BELOW_CORE_GUARDS" LH_BELOW_CORE_GUARDS
    `!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !cap g x. lh_scoped m g x ==>
     (!u v q. (lh_sort_guard r cap u v /\ x = lh_sort_tm u /\ q <=>
                lh_sort_guard s cap u v /\ x = lh_sort_tm u /\ q)) /\
     (!a b c d u v q. (lh_leval r u <= cap /\ lh_leval r v <= cap /\
       p (lh_eq g a b (lh_sort_tm u)) /\
       p (lh_eq (lh_ext g a) c d (lh_sort_tm v)) /\ q <=>
       lh_leval s u <= cap /\ lh_leval s v <= cap /\
       p (lh_eq g a b (lh_sort_tm u)) /\
       p (lh_eq (lh_ext g a) c d (lh_sort_tm v)) /\ q))`;
  lh_check "LH_BELOW_EQUATION" LH_BELOW_EQUATION
    `!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !e cap g x y t. lh_scoped m g x ==>
    (lh_equation e m r cap p g x y t <=> lh_equation e m s cap p g x y t) /\
    (lh_directed e m r cap p g x y t <=> lh_directed e m s cap p g x y t)`;
  lh_check "LH_BELOW_RULE" LH_BELOW_RULE
    `!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !e cap z. lh_rule e m r cap p z <=> lh_rule e m s cap p z`;
  lh_check "LH_BELOW_DERIVES" LH_BELOW_DERIVES
    `!m r s. lh_agree_below m r s ==>
    !e cap z. lh_derives e m r cap z ==> lh_derives e m s cap z`;
  lh_check "LH_BELOW_EQUAL" LH_BELOW_EQUAL
    `!m r s. lh_agree_below m r s ==> !e cap. lh_derives e m r cap = lh_derives e m s cap`;
  lh_check "LH_BELOW_FINITE" LH_BELOW_FINITE
    `!m r. ?s. lh_fs s /\ lh_agree_below m r s`;
  lh_check "LH_BELOW_SEQ" LH_BELOW_SEQ
    `!m r s. lh_agree_below m r s ==> list_of_seq r m = list_of_seq s m`;
  lh_check "LH_BELOW_TAG" LH_BELOW_TAG
    `!m r s. lh_agree_below m r s ==>
     !e cap g a u. lh_has (lh_derives e m s cap) g a (lh_sort_tm u)
        ==> lh_leval r u = lh_leval s u`;
  lh_check "LH_BELOW_AT" LH_BELOW_AT
    `!m r s. lh_agree_below m r s ==> !e cap.
     lh_type_eq r cap (lh_derives e m s cap) = lh_type_eq s cap (lh_derives e m s cap) /\
     lh_spine r cap (lh_derives e m s cap) = lh_spine s cap (lh_derives e m s cap)`;
  lh_check "LH_BELOW_LAYERS" LH_BELOW_LAYERS
    `!m r s. lh_agree_below m r s ==>
    (!fs. lh_permit r (lh_headers m fs) = lh_permit s (lh_headers m fs)) /\
    (!fs. lh_grants r (APPEND (lh_headers m fs) (lh_con_sigs m fs)) =
           lh_grants s (APPEND (lh_headers m fs) (lh_con_sigs m fs))) /\
    (!ps vs v peers. lh_permit r (lh_generated_sigs m ps vs v peers) =
                     lh_permit s (lh_generated_sigs m ps vs v peers))`;
  lh_check "LH_BELOW_STATUS" LH_BELOW_STATUS
    `!m r s. lh_agree_below m r s ==> !e g a.
    lh_wr_status e m r g a ==> lh_wr_status e m s g a`;
  lh_check "LH_BELOW_FIELDS" LH_BELOW_FIELDS
    `!m r s. lh_agree_below m r s ==> !zs e g js.
    lh_wr_fields e m r g js zs <=> lh_wr_fields e m s g js zs`;
  lh_check "LH_FINITE_STATUS" LH_FINITE_STATUS
    `!m e r g a. lh_fs r ==>
    (lh_wr_status e m r g a <=>
      !s. lh_fs s ==> ?xs b. (s = r ==> ALL (\i. MEM i e) (lh_wr_keys xs)) /\
         !n. b <= n ==> lh_has (lh_derives (APPEND (lh_wr_keys xs) e) m s n)
                                  g a (lh_sort_tm lh_zero))`;
  lh_check "LH_SCOPED_CLAIM" LH_SCOPED_CLAIM
    `!m r. ?s. lh_fs s /\ lh_agree_below m r s /\
     list_of_seq r m = list_of_seq s m /\
     (!e cap. lh_derives e m r cap = lh_derives e m s cap) /\
     (!e g a. lh_wr_status e m r g a <=> lh_wr_status e m s g a) /\
     (!fs. lh_permit r (lh_headers m fs) = lh_permit s (lh_headers m fs)) /\
     (!ps vs v peers. lh_permit r (lh_generated_sigs m ps vs v peers) =
                      lh_permit s (lh_generated_sigs m ps vs v peers))`;;
