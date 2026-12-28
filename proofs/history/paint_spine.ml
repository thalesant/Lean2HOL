(* Split the spine at the replacement, if any. A mark in an argument
   cannot become the head. No comparison of index syntax is assumed. *)
let LH_PAINT_SPINE = prove
 (`!xs P g n f u.
    lh_painted P g n (lh_apps f xs) u ==>
    (?a ys. lh_painted P g n f a /\ ALL2 (lh_painted P g n) xs ys /\ u = lh_apps a ys) \/
    (?p bs cs ys. P p /\ xs = APPEND bs cs /\
         lh_apps f bs = lh_weaken n p /\ ALL2 (lh_painted P g n) cs ys /\
         u = lh_apps (lh_const_tm g []) ys)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_APPS] THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`u:lh_term`;`[]:lh_term list`] THEN
    ASM_REWRITE_TAC[ALL2; LH_APPS]; ALL_TAC] THEN
  POP_ASSUM(fun hit -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP hit)) THEN
  REWRITE_TAC[LH_PAINTED] THEN STRIP_TAC THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
     [`p:lh_term`;`[h:lh_term]`;`t:lh_term list`;`ys:lh_term list`] THEN
    ASM_REWRITE_TAC[APPEND; LH_APPS];
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`a':lh_term`;`CONS (b:lh_term) ys`] THEN
    ASM_REWRITE_TAC[ALL2; LH_APPS];
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
     [`p:lh_term`;`CONS (h:lh_term) bs`;`cs:lh_term list`;`ys:lh_term list`] THEN
    ASM_REWRITE_TAC[APPEND; LH_APPS]]);;

let LH_EMPTY_SPINE = prove
 (`!xs k:num->A->bool w r N J G d h f.
     lh_notes k w r N J G d h f = {}
     ==> lh_notes k w r N J G d h (lh_apps f xs) = {}`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_APPS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LH_NOTES; LH_ASK; LH_MASK; NOT_IN_EMPTY;
    EMPTY_GSPEC] THEN SET_TAC[]);;
