(* Increase a bound or relax only the instance lookup. Role choice,
   signatures and all equations retain their original witnesses. *)
let LH_WR_SCOPE = new_definition
 `lh_wr_scope e f <=>
    (!c n a. MEM (lh_sig c n a) e <=> MEM (lh_sig c n a) f) /\
    (!c n a. MEM (lh_delta c n a) e <=> MEM (lh_delta c n a) f) /\
    (!n fs nr. MEM (lh_block n fs nr) e <=> MEM (lh_block n fs nr) f) /\
    (!n v vs ps rs. MEM (lh_group n v vs ps rs) e <=> MEM (lh_group n v vs ps rs) f) /\
    (!k c. MEM (lh_roleof k c) e <=> MEM (lh_roleof k c) f) /\
    (!r c us. lh_instance_ok e r c us ==> lh_instance_ok f r c us)`;;

let LH_WR_ALL = prove
 (`!p q:A->bool. (!z. p z ==> q z) ==> !xs. ALL p xs ==> ALL q xs`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let LH_WR_ALL2 = prove
 (`!p q:A->B->bool. (!x y. p x y ==> q x y)
    ==> !xs ys. ALL2 p xs ys ==> ALL2 q xs ys`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list` list_CASES) THEN
  REWRITE_TAC[ALL2] THEN ASM_MESON_TAC[]);;

let LH_WR_LIMITS = prove
 (`!cap top. cap <= top ==>
    (!x. x <= cap ==> x <= top) /\ (!x. x < cap ==> x < top)`,
  MESON_TAC[LE_TRANS; LTE_TRANS]);;

let lh_wr_mono ths =
  let step = FIRST (map MATCH_MP_TAC
       (ths @ map (REWRITE_RULE[RIGHT_IMP_FORALL_THM]) [LH_WR_ALL; LH_WR_ALL2; RTC_MONO] @
        [MONO_EXISTS; MONO_FORALL; MONO_OR; MONO_AND; MONO_IMP])) in
  REPEAT(FIRST [GEN_TAC; CONJ_TAC; CHANGED_TAC BETA_TAC; DISCH_THEN ACCEPT_TAC;
                FIRST_ASSUM MATCH_ACCEPT_TAC; step]);;

let LH_WR_SPINE = prove
 (`!xs cap top p q. cap <= top /\ (!z. p z ==> q z)
    ==> !r g f a b. lh_spine r cap p g f a xs b ==> lh_spine r top q g f a xs b`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WR_LIMITS) THEN
  REWRITE_TAC[LH_SPINE; LH_PI_PREM; LH_FORM; LH_TYPE_EQ; LH_HAS] THEN
  lh_wr_mono [] THEN ASM_MESON_TAC[]);;

let LH_WR_FIXED = prove
 (`!xs cap top p r g f a b. cap <= top
    ==> lh_spine r cap p g f a xs b ==> lh_spine r top p g f a xs b`,
  MESON_TAC[LH_WR_SPINE]);;

let LH_WR_RULE = prove
 (`!e env cap top. lh_wr_scope e env /\ cap <= top ==>
     !m r p z. lh_rule e m r cap p z ==> lh_rule env m r top p z`,
  REWRITE_TAC[LH_WR_SCOPE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WR_LIMITS) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[LH_RULE; LH_CONTEXT_RULE; LH_TRAVERSE; LH_EQUATION; LH_DIRECTED;
    LH_CORE; LH_STRUCT_ETA; LH_PRINCIPAL; LH_FRAME; LH_PROJECT; LH_UNFOLD;
    LH_PROJ_BETA; LH_IOTA; LH_MAJOR_MODE; LH_MAJOR_PREFIX; LH_PEER_AT;
    LH_REBUILD; LH_LEGAL; LH_SINGLE; LH_QUOT_BETA; LH_QMAJOR; LH_LITERAL;
    LH_NUMERIC; LH_OPEN_EQ; LH_ZERO_PAT; LH_SUC_PAT; LH_ARITH; LH_DIGITS;
    LH_BINARY; LH_SUCCS; LH_CHARS; LH_TRUTH; LH_SYM; LH_PRESENT; LH_ID_OF;
    LH_SORT_GUARD; LH_LET_PREM; LH_PI_PREM; LH_FORM; LH_TYPE_EQ;
    LH_PREFIX; LH_DECL; LH_ARGUMENTS; LET_DEF; LET_END_DEF] THEN
  lh_wr_mono [LH_WR_FIXED]);;

let LH_WR_DERIVATION = prove
 (`!e env m r cap top. lh_wr_scope e env /\ cap <= top
    ==> !z. lh_derives e m r cap z ==> lh_derives env m r top z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [GSYM (REWRITE_RULE[IN] (ISPECL
     [`lh_derives e m r cap`; `lh_derives env m r top`] SUBSET))] THEN
  MATCH_MP_TAC LH_DERIVES_LEAST THEN REWRITE_TAC[SUBSET; IN; LH_INFER] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_INTRO THEN
  EXISTS_TAC `ps:lh_goal list` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC (MATCH_MP LH_WR_RULE th)) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let LH_WR_LIFT = prove
 (`!cap top e m r z. cap <= top ==> lh_derives e m r cap z ==> lh_derives e m r top z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC
    (REWRITE_RULE[RIGHT_IMP_FORALL_THM] LH_WR_DERIVATION) THEN
  ASM_REWRITE_TAC[LH_WR_SCOPE]);;
