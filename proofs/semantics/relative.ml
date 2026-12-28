(* Fixed rules. None of these lemmas assumes the existence of a
   realization or an inhabitant of an arbitrary local context. *)
let LH_HOLDS_VAR = prove
 (`!k:num->A->bool w r g i a.
    lh_local g i (lh_assume a) \/ (?v. lh_local g i (lh_define a v))
    ==> lh_holds k w r g (lh_var i) (lh_var i) a`,
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_FITS] THEN
  MESON_TAC[LH_ENTRY_SAT]);;

let LH_HOLDS_LOCAL = prove
 (`!k:num->A->bool w r g i a v.
    lh_local g i (lh_define a v) ==> lh_holds k w r g (lh_var i) v a`,
  REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_FITS] THEN
  MESON_TAC[LH_ENTRY_SAT]);;

let LH_HOLDS_SORT = prove
 (`!k:num->A->bool w r g u v. oc_sizes k /\ lh_lequiv u v
    ==> lh_holds k w r g (lh_sort_tm u) (lh_sort_tm v) (lh_sort_tm (lh_succ u))`,
  SIMP_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_LEVAL; LH_LEQUIV; LH_EL_POINTS; LH_SORT_CLASS]);;

let LH_HOLDS_CONV = prove
 (`!k:num->A->bool w r g x y a b u.
    lh_holds k w r g x y a /\ lh_holds k w r g a b (lh_sort_tm u)
    ==> lh_holds k w r g x y b`,
  REWRITE_TAC[LH_HOLDS; LH_SAT] THEN MESON_TAC[]);;

let LH_HOLDS_SYM = prove
 (`!k:num->A->bool w r g x y a.
    lh_holds k w r g x y a ==> lh_holds k w r g y x a`,
  REWRITE_TAC[LH_HOLDS; LH_SAT] THEN MESON_TAC[]);;

let LH_HOLDS_TRANS = prove
 (`!k:num->A->bool w r g x y z a.
    lh_holds k w r g x y a /\ lh_holds k w r g y z a ==> lh_holds k w r g x z a`,
  REWRITE_TAC[LH_HOLDS; LH_SAT] THEN MESON_TAC[]);;

let LH_HOLDS_LEFT = prove
 (`!k:num->A->bool w r g x y a.
    lh_holds k w r g x y a ==> lh_holds k w r g x x a`,
  REWRITE_TAC[LH_HOLDS; LH_SAT] THEN MESON_TAC[]);;

let LH_CORE_SOUND = prove
 (`!k:num->A->bool w e m r cap q p g x y a.
    oc_sizes k /\ lh_values k w r e /\ lh_premises k w r q p /\
    lh_core e m r cap p g x y a ==> lh_holds k w r g x y a`,
  REWRITE_TAC[LH_CORE; LH_PI_PREM; LH_LET_PREM; LH_FORM; LH_TYPE_EQ;
              LH_HAS; LH_SORT_GUARD] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[LH_HOLDS_VAR];
    ASM_MESON_TAC[LH_HOLDS_VAR];
    ASM_MESON_TAC[LH_HOLDS_SORT];
    ASM_MESON_TAC[LH_DECL_SOUND];
    ASM_MESON_TAC[LH_HOLDS_PI; LH_PREM_EQ];
    ASM_MESON_TAC[LH_HOLDS_LAM; LH_PREM_EQ];
    ASM_MESON_TAC[LH_HOLDS_APP; LH_PREM_EQ];
    ASM_MESON_TAC[LH_HOLDS_LET; LH_PREM_EQ];
    ASM_MESON_TAC[LH_HOLDS_CONV; LH_PREM_EQ];
    ASM_MESON_TAC[LH_HOLDS_SYM; LH_PREM_EQ];
    ASM_MESON_TAC[LH_HOLDS_TRANS; LH_PREM_EQ];
    ASM_MESON_TAC[LH_HOLDS_ETA; LH_PREM_EQ];
    ASM_MESON_TAC[LH_HOLDS_IRREL; LH_PREM_EQ]]);;

let LH_UNFOLD_SOUND = prove
 (`!k:num->A->bool w e m r cap q p g x y a.
    oc_sizes k /\ lh_values k w r e /\ lh_premises k w r q p /\
    lh_unfold e m r cap p g x y a ==> lh_holds k w r g x y a`,
  REWRITE_TAC[LH_UNFOLD; LH_PI_PREM; LH_LET_PREM; LH_FORM; LH_TYPE_EQ; LH_HAS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[LH_HOLDS_LET; LH_PREM_EQ];
    ASM_MESON_TAC[LH_HOLDS_BETA; LH_PREM_EQ];
    ASM_MESON_TAC[LH_HOLDS_LOCAL];
    ASM_MESON_TAC[LH_DELTA_SOUND]]);;

let LH_EQUATION_SOUND = prove
 (`!k:num->A->bool w e m r cap q p g x y a.
    oc_sizes k /\ lh_values k w r e /\ lh_schemes k w e m r cap q /\
    lh_premises k w r q p /\ lh_equation e m r cap p g x y a
    ==> lh_holds k w r g x y a`,
  REWRITE_TAC[LH_EQUATION; LH_SCHEMES; LH_PRINCIPAL; LH_BLOCK_LAWS;
              LH_PRIMITIVE_LAWS] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[LH_CORE_SOUND];
    ASM_MESON_TAC[LH_SELECT_SOUND];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[LH_UNFOLD_SOUND];
    ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
    ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[LH_HOLDS_LEFT]]);;

let LH_RULE_SOUND = prove
 (`!k:num->A->bool w e m r cap q p z.
    oc_sizes k /\ lh_values k w r e /\ lh_schemes k w e m r cap q /\
    lh_premises k w r q p /\ lh_rule e m r cap p z ==> lh_meaning k w r q z`,
  REWRITE_TAC[LH_RULE; LH_CONTEXT_RULE] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_MEANING] THENL
   [ASM_MESON_TAC[LH_SCHEMES; LH_FIELD_CONTRACT];
    ASM_MESON_TAC[LH_EQUATION_SOUND];
    ASM_MESON_TAC[LH_DIRECTED; LH_PREM_EQ]]);;

let LH_DERIVATION_SOUND = prove
 (`!k:num->A->bool w e m r cap q.
    oc_sizes k /\ lh_values k w r e /\ lh_schemes k w e m r cap q
    ==> lh_derives e m r cap SUBSET lh_meaning k w r q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_DERIVES_INDUCT THEN
  REWRITE_TAC[SUBSET; IN; LH_INFER; GSYM ALL_MEM; IN_INTER] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_RULE_SOUND THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`\z:lh_goal. MEM z ps`] THEN
  ASM_REWRITE_TAC[LH_PREMISES] THEN ASM_MESON_TAC[IN_INTER; IN]);;

let LH_RELATIVE = prove
 (`!k:num->A->bool w e m r cap g x y a.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_derives e m r cap (lh_eq g x y a) ==> lh_holds k w r g x y a`,
  REWRITE_TAC[LH_REALIZATION; LH_MEETS; LH_STABLE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:lh_symbol->A list->A`) THEN
  REWRITE_TAC[LH_AGREES_REFL] THEN
  ASM_MESON_TAC[REWRITE_RULE[SUBSET; IN] LH_DERIVATION_SOUND; LH_MEANING]);;

let LH_SOURCE_SOUND = prove
 (`!k:num->A->bool w catalog ds e m r cap g x y a d.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_source catalog ds e m r cap (lh_eq g x y a) /\ lh_fits k w r g d
    ==> lh_eval k w r d x = lh_eval k w r d y /\
        lh_eval k w r d x IN lh_el k (lh_eval k w r d a)`,
  REWRITE_TAC[LH_SOURCE] THEN MESON_TAC[LH_RELATIVE; LH_AT_VALUE]);;

let LH_PATH_SOUND = prove
 (`!k:num->A->bool w e m r cap g x y a.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_path (lh_derives e m r cap) g x y a ==> lh_holds k w r g x y a`,
  MESON_TAC[LH_PATH_EQ; LH_RELATIVE]);;

let LH_SORT_SEPARATION = prove
 (`!k:num->A->bool w e m r cap g u v a d.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_derives e m r cap (lh_eq g (lh_sort_tm u) (lh_sort_tm v) a) /\
    lh_fits k w r g d ==> lh_leval r u = lh_leval r v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lh_holds (k:num->A->bool) w r g (lh_sort_tm u) (lh_sort_tm v) a`
    MP_TAC THENL [ASM_MESON_TAC[LH_RELATIVE];
      REWRITE_TAC[LH_HOLDS; LH_SAT; LH_EVAL] THEN ASM_MESON_TAC[LH_SORT_EQ]]);;

let LH_SIGNATURE_SOUND = prove
 (`!k:num->A->bool w js e m r cap g x y a d.
    oc_sizes k /\ lh_covers e m cap js /\ lh_signature k w r js /\
    lh_derives e m r cap (lh_eq g x y a) /\ lh_fits k w r g d
    ==> lh_sat k w r d x y a`,
  MESON_TAC[LH_SIGNATURE_REALIZATION; REWRITE_RULE[LH_HOLDS] LH_RELATIVE]);;
