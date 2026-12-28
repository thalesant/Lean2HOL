(* Two sorts of coordinates can have different HOL types. A whole
   vector of predicates is a single predicate on tagged coordinates. *)
let LH_LFP_COMPARE = prove
 (`!f g:(A->bool)->A->bool.
    (!x. f x SUBSET g x) ==> lh_lfp f SUBSET lh_lfp g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_LFP_LE] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_LFP_LEAST THEN
  ASM_MESON_TAC[SUBSET_TRANS]);;

let LH_LFP_PARAMETER = prove
 (`!g:(A->bool)->(B->bool)->B->bool.
     (!x u y. x SUBSET u ==> g x y SUBSET g u y)
     ==> !x u. x SUBSET u ==> lh_lfp (g x) SUBSET lh_lfp (g u)`,
  MESON_TAC[LH_LFP_COMPARE]);;

let LH_JOINT = new_definition
 `lh_joint (f:(A->bool)->(B->bool)->A->bool) (g:(A->bool)->(B->bool)->B->bool) <=>
    !x y u v. x SUBSET u /\ y SUBSET v
      ==> f x y SUBSET f u v /\ g x y SUBSET g u v`;;

(* Simultaneous leastness is specified against every closed pair.
   This interface also works for a pair obtained by a different construction. *)
let LH_LEAST_PAIR = new_definition
 `lh_least_pair f g (x:A->bool) (y:B->bool) <=>
    f x y = x /\ g x y = y /\
    (!u v. f u v SUBSET u /\ g u v SUBSET v ==> x SUBSET u /\ y SUBSET v)`;;

let LH_PAIR_UNIQUE = prove
 (`!f g x:A->bool y:B->bool u v.
     lh_least_pair f g x y /\ lh_least_pair f g u v ==> x = u /\ y = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_LEAST_PAIR] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`x:A->bool`;`y:B->bool`] th)) THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`u:A->bool`;`v:B->bool`] th)) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN MESON_TAC[SUBSET_ANTISYM]);;

let LH_INNER_MONO = prove
 (`!f g:(A->bool)->(B->bool)->B->bool.
     lh_joint f g ==> !x y v. y SUBSET v ==> g x y SUBSET g x v`,
  REWRITE_TAC[LH_JOINT] THEN MESON_TAC[SUBSET_REFL]);;

let LH_INNER_PARAMETER = prove
 (`!f g:(A->bool)->(B->bool)->B->bool.
     lh_joint f g ==> !x u. x SUBSET u ==> lh_lfp (g x) SUBSET lh_lfp (g u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_LFP_PARAMETER THEN
  ASM_MESON_TAC[LH_JOINT; SUBSET_REFL]);;

let LH_INNER_FIXED = prove
 (`!f g:(A->bool)->(B->bool)->B->bool x.
     lh_joint f g ==> g x (lh_lfp (g x)) = lh_lfp (g x)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_LFP_FIXED THEN
  ASM_MESON_TAC[LH_INNER_MONO]);;

let LH_OUTER = new_definition
 `lh_outer f (g:(A->bool)->(B->bool)->B->bool) x = (f x (lh_lfp (g x)):A->bool)`;;

let LH_OUTER_MONO = prove
 (`!f g:(A->bool)->(B->bool)->B->bool.
    lh_joint f g ==> !x u. x SUBSET u ==> lh_outer f g x SUBSET lh_outer f g u`,
  REWRITE_TAC[LH_OUTER] THEN MESON_TAC[LH_JOINT; LH_INNER_PARAMETER]);;

let LH_BEKIC_BOUND = prove
 (`!f g:(A->bool)->(B->bool)->B->bool u v.
     lh_joint f g /\ f u v SUBSET u /\ g u v SUBSET v
     ==> lh_lfp (lh_outer f g) SUBSET u /\
         lh_lfp (g (lh_lfp (lh_outer f g))) SUBSET v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_lfp (g (u:A->bool)) SUBSET (v:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_LFP_LEAST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_lfp (lh_outer f (g:(A->bool)->(B->bool)->B->bool)) SUBSET u`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_LFP_LEAST THEN REWRITE_TAC[LH_OUTER] THEN
    TRANS_TAC SUBSET_TRANS `(f:(A->bool)->(B->bool)->A->bool) u v` THEN
    ASM_MESON_TAC[LH_JOINT; SUBSET_REFL];
    ASM_REWRITE_TAC[] THEN TRANS_TAC SUBSET_TRANS `lh_lfp (g (u:A->bool)):B->bool` THEN
    ASM_MESON_TAC[LH_INNER_PARAMETER]]);;

let LH_BEKIC = prove
 (`!f g:(A->bool)->(B->bool)->B->bool.
    lh_joint f g ==>
    lh_least_pair f g (lh_lfp (lh_outer f g)) (lh_lfp (g (lh_lfp (lh_outer f g))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_LEAST_PAIR] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM LH_OUTER] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LH_LFP_FIXED THEN ASM_SIMP_TAC[LH_OUTER_MONO];
    ASM_MESON_TAC[LH_INNER_FIXED];
    ASM_MESON_TAC[LH_BEKIC_BOUND]]);;

let LH_FREEZE_RIGHT = prove
 (`!f g:(A->bool)->(B->bool)->B->bool x y.
     lh_joint f g /\ lh_least_pair f g x y ==> y = lh_lfp (g x)`,
  MESON_TAC[LH_BEKIC; LH_PAIR_UNIQUE]);;

let LH_FREEZE_LEFT = prove
 (`!f g:(A->bool)->(B->bool)->B->bool x y.
     lh_joint f g /\ lh_least_pair f g x y ==> x = lh_lfp (\u. f u y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`\v u. (g:(A->bool)->(B->bool)->B->bool) u v`;
    `\v u. (f:(A->bool)->(B->bool)->A->bool) u v`;`y:B->bool`;`x:A->bool`]
    LH_FREEZE_RIGHT)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_JOINT; LH_LEAST_PAIR]) THEN
  REWRITE_TAC[LH_JOINT; LH_LEAST_PAIR] THEN ASM_MESON_TAC[]);;

let LH_BEKIC_EQ = prove
 (`!f g:(A->bool)->(B->bool)->B->bool x y.
    lh_joint f g ==>
    (lh_least_pair f g x y <=>
     x = lh_lfp (lh_outer f g) /\ y = lh_lfp (g (lh_lfp (lh_outer f g))))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[LH_PAIR_UNIQUE; LH_BEKIC];
    STRIP_TAC THEN ASM_SIMP_TAC[LH_BEKIC]]);;
