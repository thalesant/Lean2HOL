let LH_MOTIVE_CODE = new_definition
 `lh_motive_code (k:num->A->bool) ls q x =
    lh_app k (lh_run_args k (EL (FST q) ls) (SND q)) x`;;

let LH_BRANCH_TEST = prove
 (`!k:num->A->bool w r d slots x n u i es ts ys ls f l (P:A->A->bool).
    let v = lh_eval k w r in
    let b = lh_child_code k w r u es ts (EL i ls) (EL n ys) in
    oc_sizes k /\ lh_branch_at k d slots x n u i es ts /\ n < LENGTH ys /\
    lh_bounded k v l u es /\
    (!y. y IN lh_ports k v d slots 0 x ==>
         lh_child_at k slots 0 ys y = f y /\
         P y (lh_motive_code k ls (lh_port_target k v d slots 0 x y) (f y)))
    ==> !t. t IN lh_samples k v u es ==> P (lh_pair k (lh_nat k n) t) (b t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `t:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) t` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_BOUNDED_SAMPLE_VALID]; ALL_TAC] THEN
  let data = [`d:num->A`;`x:A`;`n:num`;`u:num->A`;`i:num`;`es:lh_term list`;
    `ts:lh_term list`;`t:A`;`0`] in
  MP_TAC(ISPECL ([`slots:lh_slot list`;`k:num->A->bool`;`lh_eval (k:num->A->bool) w r`] @
    data) LH_SLOT_PORT) THEN
  MP_TAC(ISPECL ([`slots:lh_slot list`;`k:num->A->bool`] @ data @ [`ys:A list`]) LH_BRANCH_READ) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_pair (k:num->A->bool) (lh_nat k n) t`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[LH_MOTIVE_CODE; LH_CHILD_CODE; o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC) THEN ASM_REWRITE_TAC[]);;

let LH_BRANCH_ANSWERS = prove
 (`!k:num->A->bool w r d slots x n u i es ts ys ls f a l j.
    let v = lh_eval k w r in
    let b = lh_child_code k w r u es ts (EL i ls) (EL n ys) in
    oc_sizes k /\ lh_branch_at k d slots x n u i es ts /\ n < LENGTH ys /\
    lh_bounded k v l u es /\
    (!y. y IN lh_ports k v d slots 0 x ==>
         lh_child_at k slots 0 ys y = f y /\
         lh_motive_code k ls (lh_port_target k v d slots 0 x y) (f y) IN lh_class k j /\
         a y IN lh_el k (lh_motive_code k ls (lh_port_target k v d slots 0 x y) (f y)))
    ==> !t. t IN lh_samples k v u es ==>
        b t IN lh_class k j /\ (a o lh_pair k (lh_nat k n)) t IN lh_el k (b t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `slots:lh_slot list`;`x:A`;`n:num`;`u:num->A`;`i:num`;`es:lh_term list`;`ts:lh_term list`;
    `ys:A list`;`ls:A list`;`f:A->A`;`l:num`;`\y:A z:A. z IN lh_class (k:num->A->bool) j /\ a y IN lh_el k z`] LH_BRANCH_TEST) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; o_THM] THEN ASM_SIMP_TAC[]);;

let LH_FIELD_POSITION = prove
 (`!ys:A list d n. n < LENGTH ys ==>
    ?xs tail. ys = APPEND xs (CONS (EL n ys) tail) /\ LENGTH xs = n /\
              lh_before_field d ys n = lh_row_values d xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; ARITH_RULE `~(n < 0)`] THEN
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`[]:A list`;`t:A list`] THEN
    REWRITE_TAC[LH_BEFORE_FIELD; EL; HD; APPEND; LENGTH; FUN_EQ_THM; LH_ROW_VALUES; LT; SUB_0];
    REWRITE_TAC[LT_SUC; LH_BEFORE_FIELD; EL; HD; TL] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`lh_push (h:A) d`;`n:num`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC [`CONS (h:A) xs`;`tail:A list`] THEN
    REWRITE_TAC[APPEND; CONS_11; LH_STACK_CONS; LENGTH] THEN ASM_MESON_TAC[]]);;

let LH_INPUT_TARGET = prove
 (`!bs e m r cap p q fs ps h g c u f i js ds ts.
    lh_input_trace e m r cap p q fs ps h g c u f bs i js ds ts
    ==> i < LENGTH fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_ENDPOINT_TRACE; LH_ENDPOINT]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let LH_FIELD_COUNT = prove
 (`!zs e m r cap p q fs ps h g c u i js ss slots rs.
    lh_field_trace e m r cap p q fs ps h g c u i js zs ss slots rs
    ==> LENGTH ss = LENGTH zs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ASM_MESON_TAC[]);;

(* Add exactly one hypothesis to a row with an arbitrary preceding
   vector of hypotheses. The prefix of fields is fixed by n. *)
let LH_POSITION_SECTION = prove
 (`!k:num->A->bool w y e m r cap fs rho ps h g c u f es ts d ls ys n ih s j a.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let p = lh_before_field d ys n in
    let q = lh_row_values d (APPEND (APPEND ls ys) ih) in
    let b = lh_child_code k w r (p o u) es ts (EL (lh_target s) ls) (EL n ys) in
    let samples = lh_samples k (lh_eval k w r) (p o u) es in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_fits k w r g p /\ lh_fits k w r c (p o u) /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
       fs ps h g c u f (lh_inputs s) (lh_target s) (lh_child_args s) es ts /\
    n < LENGTH ys /\ LENGTH fs <= LENGTH ls /\
    (!t. t IN samples ==> b t IN lh_class k j /\ a t IN lh_el k (b t))
    ==> lh_curry_inputs k (lh_eval k w r) (p o u) es a IN
        lh_el k (lh_eval k y rho q (lh_ih (LENGTH ls) (LENGTH ys + LENGTH ih) n s))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ys:A list`;`d:num->A`;`n:num`] LH_FIELD_POSITION) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_INPUT_TARGET) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`rho:num->num`;
    `ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;`c:lh_entry list`;`u:num->num`;
    `f:lh_term`;`es:lh_term list`;`ts:lh_term list`;`d:num->A`;`ls:A list`;`xs:A list`;
    `EL n (ys:A list)`;`APPEND (tail:A list) ih`;`s:lh_shape`;`j:num`;`a:A->A`] LH_BRANCH_SECTION) THEN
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
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_ARITH_TAC; ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_MESON_TAC[]]);;
