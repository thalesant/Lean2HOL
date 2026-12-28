(* The classifier depends on the field position and motive level.
   Choose it before any full field values or hypothesis values. *)
let LH_BRANCH_LEVEL = prove
 (`!zs k:num->A->bool w e exp m r cap p fs ps h g c u own js ss slots rs j.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_field_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u own js zs ss slots rs
    ==> !n. ?l. !d x a b z i ds ts t.
      lh_fits k w r c d /\ lh_wired k (lh_eval k w r) d slots a x b /\
      lh_branch_at k d slots x n z i ds ts /\
      (!s. s IN lh_samples k (lh_eval k w r) z ds ==> t s IN lh_class k j)
      ==> lh_input_types k (lh_eval k w r) z ds t /\
          lh_input_product k (lh_eval k w r) z ds t IN lh_class k l`,
  let next c u = FIRST_X_ASSUM(MP_TAC o SPECL
    [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`exp:lh_item list`;`m:num`;
     `r:num->num`;`cap:num`;`p:lh_goal->bool`;`fs:lh_family list`;`ps:lh_entry list`;
     `h':lh_level`;`lh_ext g a`;c;u;`own:num`;`js:lh_term list`;`rest:lh_shape list`;
     `tail:lh_slot list`;`rs:lh_term list`;`j:num`]) THEN ASM_REWRITE_TAC[] in
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LH_FIELD_TRACE] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_BRANCH_AT]; next `lh_ext c b` `lh_rup u`;
    next `c:lh_entry list` `SUC o (u:num->num)`] THEN
  DISCH_THEN(LABEL_TAC "tail") THEN GEN_REWRITE_TAC I [LH_FORALL_INDEX] THEN
  ASM_REWRITE_TAC[LH_BRANCH_AT; LH_WIRED; LET_DEF; LET_END_DEF; LH_SLOT_CASE;
    NOT_SUC; GSYM NOT_SUC; SUC_INJ] THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THENL
   [ALL_TAC; CONJ_TAC THENL
     [MP_TAC(ISPECL [`bs:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
       `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`p:lh_goal->bool`;
       `fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`g:lh_entry list`;`c:lh_entry list`;
       `u:num->num`;`a:lh_term`;`j':num`;`us:lh_term list`;`ds:lh_term list`;
       `vs:lh_term list`;`j:num`] LH_TRACE_INPUT_TYPES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:num`) THEN
      EXISTS_TAC `l:num` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPECL [`d:num->A`;`t':A->A`]) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC]] THEN
  X_GEN_TAC `n:num` THEN REMOVE_THEN "tail" (MP_TAC o SPEC `n:num`) THEN
  DISCH_THEN(X_CHOOSE_TAC `l:num`) THEN EXISTS_TAC `l:num` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[LH_U4_PUSH]);;

let LH_BRANCH_MOTIVE = prove
 (`!k:num->A->bool w r d slots x n u i es ts ys ls f l j.
    let v = lh_eval k w r in
    let b = lh_child_code k w r u es ts (EL i ls) (EL n ys) in
    oc_sizes k /\ lh_branch_at k d slots x n u i es ts /\ n < LENGTH ys /\
    lh_bounded k v l u es /\
    (!y. y IN lh_ports k v d slots 0 x ==>
         lh_child_at k slots 0 ys y = f y /\
         lh_motive_code k ls (lh_port_target k v d slots 0 x y) (f y) IN lh_class k j)
    ==> !t. t IN lh_samples k v u es ==>
        b t IN lh_class k j`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `slots:lh_slot list`;`x:A`;`n:num`;`u:num->A`;`i:num`;`es:lh_term list`;`ts:lh_term list`;
    `ys:A list`;`ls:A list`;`f:A->A`;`l:num`;`\y:A z:A. z IN lh_class (k:num->A->bool) j`] LH_BRANCH_TEST) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; o_THM] THEN ASM_SIMP_TAC[]);;

let LH_POSITION_PRODUCT = prove
 (`!k:num->A->bool w y e m r cap fs rho ps h g c u f es ts d ls ys n ih s.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let p = lh_before_field d ys n in
    let q = lh_row_values d (APPEND (APPEND ls ys) ih) in
    let b = lh_child_code k w r (p o u) es ts (EL (lh_target s) ls) (EL n ys) in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_fits k w r g p /\ lh_fits k w r c (p o u) /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
       fs ps h g c u f (lh_inputs s) (lh_target s) (lh_child_args s) es ts /\
    n < LENGTH ys /\ LENGTH fs <= LENGTH ls /\
    lh_input_types k (lh_eval k w r) (p o u) es b
    ==> lh_eval k y rho q (lh_ih (LENGTH ls) (LENGTH ys + LENGTH ih) n s) =
        lh_input_product k (lh_eval k w r) (p o u) es b`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ys:A list`;`d:num->A`;`n:num`] LH_FIELD_POSITION) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_INPUT_TARGET) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `lh_before_field (d:num->A) ys n o (u:num->num)`;`es:lh_term list`;`ts:lh_term list`;
    `y:lh_symbol->A list->A`;`rho:num->num`;`d:num->A`;`ls:A list`;`xs:A list`;
    `EL n (ys:A list)`;`APPEND (tail:A list) ih`;`s:lh_shape`] LH_CHILD_PRODUCT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `APPEND (APPEND (ls:A list) xs) (CONS (EL n ys) (APPEND tail ih)) =
       APPEND (APPEND ls ys) ih /\
       LENGTH (xs:A list) + LENGTH (CONS (EL n ys) (APPEND tail ih)) = LENGTH ys + LENGTH ih`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ys = APPEND (xs:A list) (CONS (EL n ys) tail)` THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th]) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND; LENGTH_APPEND; LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[ASSUME `lh_before_field (d:num->A) ys n = lh_row_values d xs`] THEN
      MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BRANCH_PARALLEL) THEN
      MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`fs:lh_family list`;
        `lh_derives e m r cap`;`ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;
        `c:lh_entry list`;`f:lh_term`;`lh_target s`] THEN ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;
