(* A saturated call stores the major, the indices, then the shared
   arguments, all in reverse order. The two stacks are independent. *)
let LH_STACK_TAIL = prove
 (`!ys xs:A list d i.
    lh_row_values d (APPEND xs ys) (LENGTH ys + i) = lh_row_values d xs i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_ROW_VALUES; LENGTH_APPEND;
    ARITH_RULE `m+i < n+m <=> i < n`;
    ARITH_RULE `(n+m)-SUC(m+i) = n-SUC i`;
    ARITH_RULE `(m+i)-(n+m) = i-n`] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[EL_APPEND; ARITH_RULE `i < n ==> n-SUC i < n`]);;

let LH_STACK_MAJOR = prove
 (`!d xs:A list z. lh_row_values d (APPEND xs [z]) 0 = z`,
  REWRITE_TAC[LH_ROW_VALUES; LENGTH_APPEND; LENGTH; ADD_CLAUSES; LT_0;
    SUB_SUC; SUB_0; EL_APPEND; LT_REFL; SUB_REFL; EL; HD]);;

let LH_STACK_DROP = prove
 (`!args ix z d:num->A.
    (\i. lh_row_values d (APPEND args (APPEND ix [z])) (SUC (LENGTH ix) + i)) =
    lh_row_values d args`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  MP_TAC(ISPECL [`APPEND (ix:A list) [z]`;`args:A list`;`d:num->A`;`i:num`] LH_STACK_TAIL) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES]);;

let LH_STACK_READ = new_definition
 `lh_stack_read (k:num->A->bool) w r N J G h j t (X:num->A) p0 =
    lh_read_notes j (p0 0)
      (lh_row_notes k w r N J G (lh_row_values (\i. X (SUC h + i)))
        (\i. p0 (SUC h + i)) t)`;;

let LH_STACK_RESPONSE = prove
 (`!k:num->A->bool w r N J G j t d p args notes ix obs z xs u.
    LENGTH obs = LENGTH ix ==>
    lh_stack_read k w r N J G (LENGTH ix) j t
      (lh_row_values d (APPEND args (APPEND ix [z])))
      (lh_row_values p (APPEND notes (APPEND obs [lh_build_notes j xs u]))) =
    lh_row_notes k w r N J G (lh_row_values (lh_row_values d args))
        (lh_row_values p notes) t xs u`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`notes:(A lh_note->bool)list`; `obs:(A lh_note->bool)list`;
    `lh_build_notes j (xs:A list) u`; `p:num->A lh_note->bool`] LH_STACK_DROP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[LH_STACK_READ; LH_STACK_DROP] THEN
  SIMP_TAC[APPEND_ASSOC; LH_STACK_MAJOR; LH_READ_BUILD; LH_ROW_FLOW]);;

let LH_STACK_PAINT = prove
 (`!k:num->A->bool w r N J G d h base P g n args args' xs xs' t j ix obs z.
    let E = lh_eval k w r d and R = lh_notes k w r N J G d h in
    lh_shifted base n d /\ (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_scope (LENGTH (APPEND args xs)) t /\ LENGTH obs = LENGTH ix /\
    ALL2 (lh_painted P g n) args args' /\ ALL2 (lh_painted P g n) xs xs'
    ==> lh_painted P g n (lh_open_many (APPEND args xs) t)
                         (lh_open_many (APPEND args' xs') t) /\
        lh_stack_read k w r N J G (LENGTH ix) j t
          (lh_row_values (E o lh_var) (APPEND (MAP E args) (APPEND ix [z])))
          (lh_row_values (R o lh_var)
            (APPEND (MAP R args') (APPEND obs [lh_build_notes j (MAP E xs) (lh_vector_notes R xs')]))) =
        R (lh_open_many (APPEND args' xs') t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
     `N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;
     `h:num->A lh_note->bool`;`base:num->A`;`P:lh_term->bool`;`g:num`;`n:num`;
     `args:lh_term list`;`args':lh_term list`;`xs:lh_term list`;`xs':lh_term list`;
     `t:lh_term`;`j:num`] LH_PAINT_READ) THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF; LH_STACK_RESPONSE; LH_FEED_VALUES;
    LH_READ_BUILD; LH_ROW_FLOW]);;

(* Global method j follows all motives. This assertion holds for the
   ordinary value stack and independently for the stack of records. *)
let LH_STACK_METHOD = prove
 (`!vs i j q ps ls ix z d:num->A.
    lh_row_at vs i j q /\ LENGTH ls = lh_width vs ==>
    lh_row_values d (APPEND (APPEND ps ls) (APPEND ix [z]))
      (SUC (LENGTH ix) + (LENGTH (lh_rows vs) - SUC j)) =
    EL (LENGTH vs + j) ls`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND (ps:A list) ls`;`ix:A list`;`z:A`;`d:num->A`] LH_STACK_DROP) THEN
  DISCH_THEN(MP_TAC o C AP_THM `LENGTH (lh_rows vs) - SUC j`) THEN
  BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`vs:lh_view list`;`i:num`;`j:num`;`q:num`] LH_METHOD_SLOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (vs:lh_view list) + j < LENGTH (ls:A list)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_ROW_AT; LH_WIDTH]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (lh_rows vs) - SUC j = LENGTH (ls:A list) - SUC (LENGTH vs+j)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_ROW_VALUES; LENGTH_APPEND] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < l ==> l - SUC i < p + l`;
    ARITH_RULE `i < l ==> (p+l) - SUC (l - SUC i) = p+i`;
    EL_APPEND; ARITH_RULE `~(p+i < p)`; ADD_SUB2]);;

(* Fieldless methods are values. The last mask can erase a response even
   if the stack and constructor evidence themselves are nonempty. *)
let LH_STACK_EMPTY = prove
 (`!k:num->A->bool w r N J G j d p z a u.
    lh_stack_read k w r N J G 0 j (lh_var 0)
      (lh_row_values d [a;z]) (lh_row_values p [u;lh_build_notes j [] {}]) = u /\
    (N a ==> lh_mask N a (lh_stack_read k w r N J G 0 j (lh_var 0)
      (lh_row_values d [a;z]) (lh_row_values p [u;lh_build_notes j [] {}])) = {})`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[LH_STACK_READ; LH_ROW_VALUES; LENGTH; LH_READ_BUILD; LH_ROW_FLOW;
    LH_ROW_NOTES; LH_FIELD_NOTES; LH_NOTES; LT_SUC; LT_0; CONJUNCT1 LT; SUB_SUC; SUB_0;
    SUB_REFL; ADD_CLAUSES; EL; HD; TL; LH_MASK]);;
