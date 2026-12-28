(* Semantic hypotheses for a use. q is the traversal invariant supplied
   by the realization of a block. Its two obligations are closure under
   the actual field rules and membership at each legal selection. *)
let LH_MEANING = new_recursive_definition LH_GOAL_RECURSION
 `(!k:num->A->bool w r q g. lh_meaning k w r q (lh_ctx g) <=> T) /\
  (!k w r q g x y a. lh_meaning k w r q (lh_eq g x y a) <=> lh_holds k w r g x y a) /\
  (!k w r q g f x h i t. lh_meaning k w r q (lh_field g f x h i t) <=> q g f x h i t) /\
  (!k w r q g x y a. lh_meaning k w r q (lh_wh g x y a) <=> lh_holds k w r g x y a)`;;

let LH_PREMISES = new_definition
 `lh_premises (k:num->A->bool) w r q p <=>
    !z. p z ==> lh_meaning k w r q z`;;

let LH_PREM_EQ = prove
 (`!k:num->A->bool w r q p g x y a.
     lh_premises k w r q p /\ p (lh_eq g x y a) ==> lh_holds k w r g x y a`,
  REWRITE_TAC[LH_PREMISES] THEN MESON_TAC[LH_MEANING]);;

let LH_PREM_HAS = prove
 (`!k:num->A->bool w r q p g x a.
     lh_premises k w r q p /\ lh_has p g x a ==> lh_holds k w r g x x a`,
  REWRITE_TAC[LH_HAS] THEN MESON_TAC[LH_PREM_EQ]);;

(* Keep the pattern and its operands. Only membership of the selected
   projection is a scheme. Congruence will follow from the evaluator. *)
let LH_FIELD_CONTRACT = new_definition
 `lh_field_contract (k:num->A->bool) w e m r cap q <=>
    (!p g f x h i t. lh_premises k w r q p /\
       lh_traverse e m r cap p g f x h i t ==> q g f x h i t) /\
    (!p g f x h i t. lh_premises k w r q p /\ lh_legal r cap p g f x h i t
       ==> lh_holds k w r g (lh_proj_tm f i x) (lh_proj_tm f i x) t)`;;

let LH_BLOCK_LAWS = new_definition
 `lh_block_laws (k:num->A->bool) w e m r cap q <=>
    !p g x y a. lh_premises k w r q p /\
      (lh_proj_beta e m r cap p g x y a \/ lh_struct_eta e m r cap p g x y a \/
       lh_iota e m r cap p g x y a)
      ==> lh_holds k w r g x y a`;;

let LH_PRIMITIVE_LAWS = new_definition
 `lh_primitive_laws (k:num->A->bool) w e m r cap q <=>
    (!g x y a. lh_literal e x y a ==> lh_holds k w r g x y a) /\
    (!p g x y a. lh_premises k w r q p /\ lh_has p g x a /\ lh_has p g y a /\
       (lh_numeric e p g x y a \/ lh_quot_beta e m r cap p g x y a)
       ==> lh_holds k w r g x y a)`;;

let LH_SCHEMES = new_definition
 `lh_schemes (k:num->A->bool) w e m r cap q <=>
    lh_field_contract k w e m r cap q /\ lh_block_laws k w e m r cap q /\
    lh_primitive_laws k w e m r cap q`;;

(* Stability is required even when a later use supplies terms built
   from new symbols. Only the values of old symbols may be fixed. *)
let LH_STABLE = new_definition
 `lh_stable (k:num->A->bool) w s e m r cap <=>
    !v. lh_agrees s w v ==> ?q. lh_schemes k v e m r cap q`;;

let LH_STABLE_AGREE = prove
 (`!k:num->A->bool s w v e m r cap.
    lh_agrees s w v /\ lh_stable k w s e m r cap ==> lh_stable k v s e m r cap`,
  REWRITE_TAC[LH_STABLE] THEN MESON_TAC[LH_AGREES_TRANS]);;

let LH_SELECT_SOUND = prove
 (`!k:num->A->bool w e m r cap q p g x y a.
     lh_field_contract k w e m r cap q /\ lh_premises k w r q p /\
     lh_project r cap p g x y a ==> lh_holds k w r g x y a`,
  REWRITE_TAC[LH_FIELD_CONTRACT; LH_PROJECT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[];
    SUBGOAL_THEN
     `lh_holds (k:num->A->bool) w r g (lh_proj_tm f i u) (lh_proj_tm f i u) a`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_holds (k:num->A->bool) w r g u v a'` MP_TAC THENL
     [ASM_MESON_TAC[LH_PREM_EQ]; REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL] THEN MESON_TAC[]]]);;
