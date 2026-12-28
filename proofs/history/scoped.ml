(* The free parameter moves out by one place. Raw containment
   misses the intended occurrence and accepts the captured one. *)
let LH_BOUND_PREFIX = prove
 (`!f us a.
    let p = lh_apply (lh_const_tm f us) (lh_var 0) in
    let t = lh_pi_tm (lh_sort_tm a) (lh_apply (lh_const_tm f us) (lh_var 1)) in
    let u = lh_pi_tm (lh_sort_tm a) p in
    lh_under 0 t p /\ ~lh_piece p t /\ ~lh_under 0 u p /\ lh_piece p u`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_UNDER; LH_PIECE; LH_WEAKEN_ZERO;
    GSYM ONE; LH_WEAKEN_ONE; LH_RENAME; LH_TERM_INJ; distinctness "lh_term"] THEN
  REWRITE_TAC[ONE; NOT_SUC; LH_WEAKEN_ONE; LH_RENAME; LH_TERM_INJ; distinctness "lh_term"]);;
