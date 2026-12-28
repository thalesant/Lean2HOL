(* Law witnesses and one-hole frames. The tag lh_wh is separate from
   equality. In particular symmetry and transitivity are never frames. *)
let LH_PRINCIPAL = new_definition
 `lh_principal e m r cap p g x y t <=>
    lh_unfold e m r cap p g x y t \/ lh_proj_beta e m r cap p g x y t \/
    lh_iota e m r cap p g x y t \/
    (lh_has p g x t /\ lh_has p g y t /\
      (lh_literal e x y t \/ lh_numeric e p g x y t \/
       lh_quot_beta e m r cap p g x y t))`;;

let LH_FRAME = new_definition
 `lh_frame e m r cap p g u v a x y t <=>
    (?d b z. x = lh_apply u z /\ y = lh_apply v z /\
       a = lh_pi_tm d b /\ lh_pi_prem r cap p g d b /\
       lh_has p g z d /\ t = lh_plug z b) \/
    (?f i. x = lh_proj_tm f i u /\ y = lh_proj_tm f i v /\
           lh_project r cap p g x y t) \/
    (?f b. (lh_major_prefix e m r cap f \/ lh_qmajor e f) /\
           lh_pi_prem r cap p g a b /\ lh_has p g f (lh_pi_tm a b) /\
           x = lh_apply f u /\ y = lh_apply f v /\ t = lh_plug u b) \/
    (?k n z. MEM k lh_ops /\ lh_present e (CONS k lh_nat_roles) /\
       (lh_compare k ==> lh_present e lh_bool_roles) /\
       a = lh_sym e lh_r_nat /\ lh_has p g z a /\
       t = lh_sym e (if lh_compare k then lh_r_bool else lh_r_nat) /\
       p (lh_eq g (lh_succs e n u) (lh_succs e n v) a) /\
       ((x = lh_binary e k (lh_succs e n u) z /\ y = lh_binary e k (lh_succs e n v) z) \/
        (x = lh_binary e k z (lh_succs e n u) /\ y = lh_binary e k z (lh_succs e n v))))`;;

let LH_DIRECTED = new_definition
 `lh_directed e m r cap p g x y t <=>
    p (lh_eq g x y t) /\
    (lh_principal e m r cap p g x y t \/
     (?a. p (lh_wh g x y a) /\ lh_type_eq r cap p g a t) \/
     (?u v a. p (lh_wh g u v a) /\ lh_frame e m r cap p g u v a x y t))`;;

let LH_SCOPED = new_definition
 `lh_scoped m g t <=> lh_scope (LENGTH (g:lh_entry list)) t /\ lh_uscope m t`;;

let LH_EQUATION = new_definition
 `lh_equation e m r cap p g x y t <=>
    lh_core e m r cap p g x y t \/ lh_project r cap p g x y t \/
    lh_struct_eta e m r cap p g x y t \/ lh_principal e m r cap p g x y t \/
    (x = y /\ ?b. lh_literal e x b t)`;;

let LH_RULE = new_definition
 `lh_rule e m r cap p z <=>
    lh_context_rule r cap p z \/
    (?g f x h i a. z = lh_field g f x h i a /\ p (lh_ctx g) /\
         lh_scoped m g x /\ lh_scoped m g a /\ lh_lscope m h /\
         lh_traverse e m r cap p g f x h i a) \/
    (?g x y t. p (lh_ctx g) /\ ALL (lh_scoped m g) [x;y;t] /\
       ((z = lh_eq g x y t /\ lh_equation e m r cap p g x y t) \/
        (z = lh_wh g x y t /\ lh_directed e m r cap p g x y t)))`;;

(* Finite support supplies the premise predicate of a rule. Inversion
   returns the complete support, even for lists of unbounded length. *)
let LH_INFER = new_definition
 `lh_infer e m r cap p z <=>
    ?ps. ALL p ps /\ lh_rule e m r cap (\x. MEM x ps) z`;;

let LH_DERIVES = new_definition
 `lh_derives e m r cap = lh_lfp (lh_infer e m r cap)`;;

let LH_INFER_MONO = prove
 (`!e m r cap p q. p SUBSET q ==> lh_infer e m r cap p SUBSET lh_infer e m r cap q`,
  REWRITE_TAC[SUBSET; IN; LH_INFER; GSYM ALL_MEM] THEN MESON_TAC[]);;

let LH_DERIVES_CASES = prove
 (`!e m r cap z. lh_derives e m r cap z <=>
       ?ps. ALL (lh_derives e m r cap) ps /\ lh_rule e m r cap (\x. MEM x ps) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_DERIVES] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [REWRITE_RULE[ETA_AX] (MATCH_MP LH_LFP_FIXED (SPECL [`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`] LH_INFER_MONO))] THEN
  REWRITE_TAC[LH_INFER]);;

let LH_DERIVES_INDUCT = prove
 (`!e m r cap p.
      lh_infer e m r cap (lh_derives e m r cap INTER p) SUBSET p
      ==> lh_derives e m r cap SUBSET p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_DERIVES] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_LFP_INDUCT THEN ASM_REWRITE_TAC[LH_INFER_MONO]);;

let LH_DERIVES_LEAST = prove
 (`!e m r cap p. lh_infer e m r cap p SUBSET p ==> lh_derives e m r cap SUBSET p`,
  REWRITE_TAC[LH_DERIVES; LH_LFP_LEAST]);;

let LH_INTRO = prove
 (`!e m r cap ps z. ALL (lh_derives e m r cap) ps /\
                    lh_rule e m r cap (\x. MEM x ps) z ==> lh_derives e m r cap z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[LH_DERIVES_CASES] THEN EXISTS_TAC `ps:lh_goal list` THEN
  ASM_REWRITE_TAC[]);;

let LH_GOAL_INJ = injectivity "lh_goal";;
let LH_GOAL_DISTINCT = distinctness "lh_goal";;

let LH_EQ_SUPPORT = prove
 (`!e m r cap g x y a. lh_derives e m r cap (lh_eq g x y a)
    ==> lh_derives e m r cap (lh_ctx g) /\ ALL (lh_scoped m g) [x;y;a]`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_DERIVES_CASES] THEN
  REWRITE_TAC[LH_RULE; LH_CONTEXT_RULE; LH_GOAL_DISTINCT; LH_GOAL_INJ;
              GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_WH_EQ = prove
 (`!e m r cap g x y a. lh_derives e m r cap (lh_wh g x y a)
    ==> lh_derives e m r cap (lh_eq g x y a)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_DERIVES_CASES] THEN
  REWRITE_TAC[LH_RULE; LH_CONTEXT_RULE; LH_GOAL_DISTINCT; LH_GOAL_INJ;
              GSYM ALL_MEM; LH_DIRECTED] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_EQ_INTRO = prove
 (`!e m r cap g x y a ps.
    ALL (lh_derives e m r cap) ps /\ MEM (lh_ctx g) ps /\
    ALL (lh_scoped m g) [x;y;a] /\ lh_equation e m r cap (\z. MEM z ps) g x y a
    ==> lh_derives e m r cap (lh_eq g x y a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC `ps:lh_goal list` THEN
  ASM_REWRITE_TAC[LH_RULE] THEN DISJ2_TAC THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`g:lh_entry list`;`x:lh_term`;`y:lh_term`;`a:lh_term`] THEN
  ASM_REWRITE_TAC[]);;

let LH_EQ_TRANS = prove
 (`!e m r cap g x y z a.
    lh_derives e m r cap (lh_eq g x y a) /\ lh_derives e m r cap (lh_eq g y z a)
    ==> lh_derives e m r cap (lh_eq g x z a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ALL] (MATCH_MP LH_EQ_SUPPORT (CONJUNCT1 th))) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ALL] (MATCH_MP LH_EQ_SUPPORT (CONJUNCT2 th)))) THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx g;lh_eq g x y a;lh_eq g y z a]` THEN
  ASM_REWRITE_TAC[MEM; ALL; LH_EQUATION] THEN DISJ1_TAC THEN
  REWRITE_TAC[LH_CORE] THEN REPLICATE_TAC 9 DISJ2_TAC THEN DISJ1_TAC THEN
  EXISTS_TAC `y:lh_term` THEN REWRITE_TAC[MEM]);;

let LH_EQ_SYM = prove
 (`!e m r cap g x y a.
    lh_derives e m r cap (lh_eq g x y a) ==> lh_derives e m r cap (lh_eq g y x a)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ALL] (MATCH_MP LH_EQ_SUPPORT th))) THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx g;lh_eq g x y a]` THEN
  ASM_REWRITE_TAC[MEM; ALL; LH_EQUATION; LH_CORE]);;

let LH_ENDPOINTS = prove
 (`!e m r cap g x y a. lh_derives e m r cap (lh_eq g x y a)
     ==> lh_has (lh_derives e m r cap) g x a /\ lh_has (lh_derives e m r cap) g y a`,
  REWRITE_TAC[LH_HAS] THEN MESON_TAC[LH_EQ_SYM; LH_EQ_TRANS]);;

let LH_PATH = new_definition
 `lh_path p g x y a <=>
    lh_has p g x a /\ RTC (\u v. p (lh_wh g u v a)) x y`;;

let LH_PATH_ZERO = prove
 (`!p g x a. lh_path p g x x a <=> lh_has p g x a`,
  REWRITE_TAC[LH_PATH; RTC_REFL]);;

let LH_PATH_EQ = prove
 (`!e m r cap g a x y. lh_path (lh_derives e m r cap) g x y a
      ==> lh_derives e m r cap (lh_eq g x y a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_PATH; LH_HAS] THEN
  MP_TAC(ISPECL [`\u v. lh_derives e m r cap (lh_wh g u v a)`;
    `\u v. lh_derives e m r cap (lh_eq g u u a) ==> lh_derives e m r cap (lh_eq g u v a)`]
    RTC_INDUCT_L) THEN BETA_TAC THEN
  ANTS_TAC THENL [MESON_TAC[LH_EQ_TRANS; LH_WH_EQ]; MESON_TAC[]]);;
