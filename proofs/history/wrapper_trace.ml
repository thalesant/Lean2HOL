(* A scanner test. K takes one parameter. Both visits to K J have
   the same key. Only the one after the parameter boundary survives.
   This exercises the written scanner, not admission of a declaration. *)
let LH_WRAPPER_TRACE = prove
 (`let a = lh_assume (lh_sort_tm lh_zero) in
    let fs = [lh_fam 1 [a] [a] lh_zero []] in
    let e = [lh_block 0 fs []] in
    let j = lh_const_tm 0 [] in
    let inner = lh_call 1 [] [j] in
    let first = lh_nested fs [] [j] and outer = lh_nested fs [] [inner] in
    let ren = \key f. if key = first then 3 else 4 in
    let run = lh_walk e [0] ([],1) ren 0 [] [] in
    run (lh_call 1 [] [inner;inner]) =
      ([lh_found outer 1 0 [inner]; lh_found first 1 0 [j]; lh_found first 1 0 [j]],
       lh_call 4 [] [lh_var 0;lh_call 3 [] [lh_var 0]]) /\
    run (lh_call 1 [] [inner]) =
      ([lh_found outer 1 0 [inner]; lh_found first 1 0 [j]],
       lh_call 4 [] [lh_var 0])`,
  SUBGOAL_THEN `!c fs gs. lh_older [lh_block 0 fs []] c gs <=>
      gs = fs /\ MEM c (MAP lh_name fs)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_OLDER; MEM; injectivity "lh_item"] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CALL; LH_APPS; LH_WALK; LH_VISIT;
    MEM; MAP; LH_NAME; ARITH_EQ; SELECT_REFL] THEN
  REWRITE_TAC[UNWIND_THM2; UNWIND_THM1; SELECT_REFL; EL; HD; LH_PARS; LENGTH;
    ARITH_RULE `1 = SUC 0`; LH_FIRST_N; LH_AFTER; LH_VARS; list_of_seq; REVERSE;
    ADD_CLAUSES; SUB_SUC; SUB_0; SUB_REFL; LE_SUC; LE_0; APPEND; TL; LH_APPS; LH_ABSENT; MEM; ALL; MAP; LH_RENAME; injectivity "lh_instance";
    CONS_11; LH_TERM_DISTINCT; FST; SND]);;
