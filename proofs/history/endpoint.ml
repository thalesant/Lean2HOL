(* Interpret every completed branch in the expanded table. The
   two assignments may have different numbers of ordinary fields. *)
let LH_FULL_PARAMS = new_definition
 `lh_full_params (ps:lh_entry list) (base:num->A) n u <=>
    LENGTH ps <= n /\ lh_shifted base (n - LENGTH ps) u`;;

let LH_FULL_PUSH = prove
 (`!ps base:num->A n u x. lh_full_params ps base n u ==>
    lh_full_params ps base (SUC n) (lh_push x u)`,
  REWRITE_TAC[LH_FULL_PARAMS] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `a <= b ==> SUC b - a = SUC (b - a)`; LH_SHIFTED_PUSH] THEN
  ASM_ARITH_TAC);;

let LH_FULL_TUPLE = prove
 (`!xs k:num->A->bool ps base n u. oc_sizes k /\ lh_full_params ps base n u /\
   ALL (lh_valid k) xs ==> lh_full_params ps base (n + LENGTH xs) (lh_extend_tuple k u (lh_tuple k xs))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LENGTH; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LH_EXTEND_NIL; LH_EXTEND_TUPLE_CONS] THEN
  REWRITE_TAC[ARITH_RULE `SUC(n + m) = SUC n + m`] THEN ASM_MESON_TAC[LH_FULL_PUSH]);;

let LH_COMPLETES = new_definition
 `lh_completes (k:num->A->bool) v r m fs ps base code <=>
    !i ys. lh_index_domain k v r base fs (i,ys) ==>
       lh_run_args k (v (lh_global (lh_name (EL i fs)) (list_of_seq r m)) [])
          (APPEND (MAP (lh_eval k v r base) (lh_vars (LENGTH (ps:lh_entry list)) 0)) ys) =
          code (i,ys)`;;

let LH_COMPLETE_INPUT = prove
 (`!k:num->A->bool v e exp m r cap fs ps h g c u a bs i js ds ts d base n z code p.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k v r c d /\ lh_track_params ps base c d /\ lh_full_params ps base n z /\
    lh_completes k v r m fs ps base code /\
    lh_input_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts
    ==> !xs. ALL (lh_valid k) xs /\ lh_tuple k xs IN lh_samples k (lh_eval k v r) d ds ==>
       code (lh_index_at (lh_eval k v r) (lh_extend_tuple k d (lh_tuple k xs)) i ts) =
       lh_header_at k v r m fs ps (n + LENGTH xs) i
           (lh_extend_tuple k z (lh_tuple k xs)) (lh_extend_tuple k d (lh_tuple k xs)) ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_index_domain (k:num->A->bool) v r base fs
       (lh_index_at (lh_eval k v r) (lh_extend_tuple k d (lh_tuple k xs)) i ts)` MP_TAC THENL
   [MATCH_MP_TAC LH_INPUT_LEGAL THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_full_params ps base (n + LENGTH xs)
       (lh_extend_tuple (k:num->A->bool) z (lh_tuple k xs))` MP_TAC THENL
   [ASM_MESON_TAC[LH_FULL_TUPLE]; ALL_TAC] THEN
  REWRITE_TAC[LH_FULL_PARAMS; LH_HEADER_AT; LH_FORMAL_KEY; LH_INDEX_AT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_SHIFTED_VARS] THEN ASM_MESON_TAC[LH_COMPLETES]);;
