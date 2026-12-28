let LH_PEER_CALL_AT = new_definition
 `lh_peer_call_at (k:num->A->bool) (y:lh_symbol->A list->A) rho peers us prefix (q:num#A list) x =
    lh_app k (lh_run_args k
      (lh_run_args k (y (lh_global (EL (FST q) peers) (MAP (lh_leval rho) us)) []) prefix)
      (SND q)) x`;;

let LH_RECUR_PORT = prove
 (`!k:num->A->bool w r d slots x n z i es ts ys a y rho peers us prefix l p bs js.
    let v = lh_eval k w r in
    oc_sizes k /\ lh_branch_at k d slots x n z i es ts /\ n < LENGTH ys /\
    lh_bounded k v l z es /\
    lh_parallel k w r z (MAP lh_assume es) y rho p bs
      (\u. MAP (v u) ts) (\u. MAP (lh_eval k y rho u) js) /\
    (!t. t IN lh_ports k v d slots 0 x ==>
       a t = lh_peer_call_at k y rho peers us prefix (lh_port_target k v d slots 0 x t)
               (lh_child_at k slots 0 ys t))
    ==> !zs. lh_walk_fields k y rho p bs zs (lh_row_values p zs) ==>
          (a o lh_pair k (lh_nat k n)) (lh_tuple k zs) =
          lh_peer_call_at k y rho peers us prefix (i,MAP (lh_eval k y rho (lh_row_values p zs)) js)
            (lh_run_args k (EL n ys) zs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`es:lh_term list`;`k:num->A->bool`;`lh_eval (k:num->A->bool) w r`;`l:num`;
    `z:num->A`;`\t:A. lh_top (k:num->A->bool)`;`0`] LH_INPUT_FORM) THEN
  ASM_REWRITE_TAC[LH_TOP_CLASS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`z:num->A`;
    `es:lh_term list`;`y:lh_symbol->A list->A`;`rho:num->num`;`p:num->A`;`bs:lh_entry list`;
    `ts:lh_term list`;`js:lh_term list`;`\t:A. lh_top (k:num->A->bool)`;`zs:A list`;
    `lh_row_values (p:num->A) zs`] LH_SECTION_SAMPLE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) (lh_tuple k zs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_BOUNDED_SAMPLE_VALID]; ALL_TAC] THEN
  let data = [`d:num->A`;`x:A`;`n:num`;`z:num->A`;`i:num`;`es:lh_term list`;
    `ts:lh_term list`;`lh_tuple (k:num->A->bool) zs`;`0`] in
  MP_TAC(ISPECL ([`slots:lh_slot list`;`k:num->A->bool`;`lh_eval (k:num->A->bool) w r`] @
    data) LH_SLOT_PORT) THEN
  MP_TAC(ISPECL ([`slots:lh_slot list`;`k:num->A->bool`] @ data @ [`ys:A list`]) LH_BRANCH_READ) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[o_THM]);;

let LH_RECUR_POSITION = prove
 (`!k:num->A->bool w r d slots x n z es ts ys a y rho peers us l base pars ls s vs.
    let v = lh_eval k w r and q = lh_row_values base pars in
    let p = lh_before_field q ys n in
    oc_sizes k /\ lh_branch_at k d slots x n z (lh_target s) es ts /\ n < LENGTH ys /\
    lh_bounded k v l z es /\ lh_pcount vs = LENGTH pars /\ lh_width vs = LENGTH ls /\
    lh_parallel k w r z (MAP lh_assume es) y rho p (lh_inputs s)
      (\u. MAP (v u) ts) (\u. MAP (lh_eval k y rho u) (lh_child_args s)) /\
    (!t. t IN lh_ports k v d slots 0 x ==>
       a t = lh_peer_call_at k y rho peers us (APPEND pars ls) (lh_port_target k v d slots 0 x t)
               (lh_child_at k slots 0 ys t))
    ==> lh_eval k y rho (lh_row_values q (APPEND ls ys))
          (lh_recur_call us vs peers (LENGTH ys) n s) =
        lh_curry_inputs k v z es (a o lh_pair k (lh_nat k n))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let p = `lh_before_field (lh_row_values (base:num->A) pars) ys n` in
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `slots:lh_slot list`;`x:A`;`n:num`;`z:num->A`;`lh_target s`;`es:lh_term list`;
    `ts:lh_term list`;`ys:A list`;`a:A->A`;`y:lh_symbol->A list->A`;`rho:num->num`;
    `peers:num list`;`us:lh_level list`;`APPEND (pars:A list) ls`;`l:num`;p;
    `lh_inputs s`;`lh_child_args s`] LH_RECUR_PORT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[LH_PEER_CALL_AT] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`ys:A list`;`lh_row_values (base:num->A) pars`;`n:num`] LH_FIELD_POSITION) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`z:num->A`;
    `es:lh_term list`;`y:lh_symbol->A list->A`;`rho:num->num`;`base:num->A`;
    `pars:A list`;`ls:A list`;`xs:A list`;`EL n (ys:A list)`;`tail:A list`;`s:lh_shape`;
    `\u. MAP (lh_eval (k:num->A->bool) w r u) ts`;
    `\u. MAP (lh_eval (k:num->A->bool) y rho u) (lh_child_args s)`;
    `(a:A->A) o lh_pair k (lh_nat k n)`;`us:lh_level list`;`vs:lh_view list`;`peers:num list`]
      LH_RECUR_SECTION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    UNDISCH_TAC `ys = APPEND (xs:A list) (CONS (EL n ys) tail)` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th]) THEN
    REWRITE_TAC[APPEND_ASSOC; LENGTH_APPEND; ASSUME `LENGTH (xs:A list) = n`]]);;
