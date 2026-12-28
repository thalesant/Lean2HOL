(* Preserve choices independently at every argument position. *)
let LH_PAINT_FEED = prove
 (`!xs ys P g n s t.
    ALL2 (lh_painted P g n) xs ys /\ (!i. lh_painted P g n (s i) (t i))
    ==> LENGTH xs = LENGTH ys /\
        (!i. lh_painted P g n (lh_feed s xs i) (lh_feed t ys i))`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL2; LENGTH; SUC_INJ; LH_FEED] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH]);;

let LH_PAINT_CLOSED = prove
 (`!xs t s. lh_scope (LENGTH xs) t ==> lh_sub (lh_feed s xs) t = lh_open_many xs t`,
  REWRITE_TAC[LH_SCOPE_USES; LH_OPEN_MANY] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_SUB_AGREE THEN
  ASM_MESON_TAC[LH_FEED_AT]);;

let LH_PAINT_OPEN = prove
 (`!xs ys P g n t.
    ALL2 (lh_painted P g n) xs ys /\ lh_scope (LENGTH xs) t
    ==> lh_painted P g n (lh_open_many xs t) (lh_open_many ys t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`xs:lh_term list`; `ys:lh_term list`; `P:lh_term->bool`; `g:num`; `n:num`;
    `\i. lh_var (n+i)`; `\i. lh_var (n+i)`] LH_PAINT_FEED) THEN
  ASM_REWRITE_TAC[LH_PAINT_ID] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:lh_term`; `P:lh_term->bool`; `g:num`; `LENGTH (xs:lh_term list)`;
    `t:lh_term`; `lh_feed (\i. lh_var (n+i)) xs`; `lh_feed (\i. lh_var (n+i)) ys`;
    `n:num`] LH_PAINT_SUB) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL [REWRITE_TAC[LH_PAINT_ID]; FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[LH_FEED_TAIL]];
    DISCH_TAC THEN ASM_MESON_TAC[LH_PAINT_CLOSED]]);;
