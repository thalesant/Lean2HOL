(* Conditions stable under a typed product input. At a marked site the
   base valuation is fixed, while the context and current stack grow. *)
let LH_PAINT_FRAME = new_definition
 `lh_paint_frame (k:num->A->bool) w r N (ps:lh_entry list) base ctx d h <=>
    lh_binders ctx /\ LENGTH ps <= LENGTH ctx /\ lh_fits k w r ctx d /\
    lh_shifted base (LENGTH ctx - LENGTH ps) d /\
    (!i. lh_pure (h i)) /\ (!i. lh_admissible N (d i) (h i))`;;

let LH_PAINT_EXTEND = prove
 (`!k:num->A->bool w r N ps base ctx d h a x.
    lh_paint_frame k w r N ps base ctx d h /\ x IN lh_el k (lh_eval k w r d a)
    ==> lh_paint_frame k w r N ps base (lh_ext ctx a) (lh_push x d) (lh_push {} h) /\
        LENGTH (lh_ext ctx a) - LENGTH ps = SUC (LENGTH ctx - LENGTH ps)`,
  REWRITE_TAC[LH_PAINT_FRAME; LH_FITS_EXT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (lh_ext ctx a) = SUC (LENGTH (ctx:lh_entry list))` ASSUME_TAC THENL
   [REWRITE_TAC[LH_EXT; LENGTH_APPEND; LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (lh_ext ctx a) - LENGTH (ps:lh_entry list) = SUC (LENGTH ctx - LENGTH ps)`
    ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_BINDERS]) THEN
    ASM_REWRITE_TAC[LH_BINDERS; LH_EXT; ALL_APPEND; ALL] THEN MESON_TAC[];
    ASM_ARITH_TAC;
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_SHIFTED_PUSH) THEN ASM_SIMP_TAC[ARITH_RULE
     `p <= c ==> SUC c - p = SUC (c - p)`];
    ASM_MESON_TAC[LH_PURE_PUSH; LH_PURE_EMPTY];
    MATCH_MP_TAC LH_ADMISSIBLE_PUSH THEN ASM_REWRITE_TAC[LH_ADMISSIBLE]]);;

(* The instruction proof owes one residual for a single raw step.
   The relation includes no typing judgment on the second term. *)
let LH_RESIDUAL_STEPS = new_definition
 `lh_residual_steps (k:num->A->bool) w exp m r cap N J G ps base P g <=>
    !ctx d h a b c t.
       lh_paint_frame k w r N ps base ctx d h /\
       lh_derives exp m r cap (lh_wh ctx a b c) /\
       lh_painted P g (LENGTH ctx - LENGTH ps) a t
       ==> ?u. lh_painted P g (LENGTH ctx - LENGTH ps) b u /\
               lh_notes k w r N J G d h t = lh_notes k w r N J G d h u`;;

let LH_RESIDUAL_CHAIN = prove
 (`!k:num->A->bool w exp m r cap N J G ps base P g ctx d h c.
    lh_residual_steps k w exp m r cap N J G ps base P g /\
    lh_paint_frame k w r N ps base ctx d h
    ==> !a b. RTC (\x y. lh_derives exp m r cap (lh_wh ctx x y c)) a b
         ==> !t. lh_painted P g (LENGTH ctx - LENGTH ps) a t
             ==> ?u. lh_painted P g (LENGTH ctx - LENGTH ps) b u /\
                     lh_notes k w r N J G d h t = lh_notes k w r N J G d h u`,
  REWRITE_TAC[LH_RESIDUAL_STEPS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RTC_INDUCT_R THEN BETA_TAC THEN CONJ_TAC THENL
   [MESON_TAC[]; REPEAT STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ctx:lh_entry list`;`d:num->A`;`h:num->A lh_note->bool`;
    `x:lh_term`;`y:lh_term`;`c:lh_term`;`t:lh_term`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_CARRIES = new_definition
 `lh_carries (k:num->A->bool) w r N J G (ps:lh_entry list) P g (ctx:lh_entry list) d h a xs ds b is <=>
    ?t. lh_painted P g (LENGTH ctx - LENGTH ps) a t /\
        lh_follow k (lh_notes k w r N J G d h t) xs ds b is`;;

let LH_CARRY_PATH = prove
 (`!k:num->A->bool w exp m r cap N J G ps base P g ctx d h a y c xs ds b is.
    lh_residual_steps k w exp m r cap N J G ps base P g /\
    lh_paint_frame k w r N ps base ctx d h /\
    lh_path (lh_derives exp m r cap) ctx a y c /\
    lh_carries k w r N J G ps P g ctx d h a xs ds b is
    ==> lh_carries k w r N J G ps P g ctx d h y xs ds b is`,
  REWRITE_TAC[LH_PATH; LH_CARRIES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LH_RESIDUAL_CHAIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:lh_term`;`y:lh_term`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:lh_term`) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
