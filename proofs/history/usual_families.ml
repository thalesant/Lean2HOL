let LH_MONO_FIBRE = prove
 (`!k:num->A->bool y e f j.
    lh_ctor_data k y e /\ lh_listed e f /\ j < LENGTH (lh_ctors f) /\
    MEM (lh_checked (lh_cname (EL j (lh_ctors f))) []) e
    ==> ?w v r. oc_sizes k /\
        v (lh_global (lh_name f) []) = y (lh_global (lh_name f) []) /\
        !xs d js. lh_walk_fields k w r (\p. lh_star k) (lh_pars f) xs d /\
          lh_index_spine k (lh_eval k w r) d (lh_indices f) js
          ==> lh_restored_fibre k (lh_leval r (lh_height f)) (lh_name f) [] xs js
              (lh_ctor_meanings k v r d f)
              (lh_run_args k (y (lh_global (lh_name f) []) []) (APPEND xs js))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:lh_family` o GEN_REWRITE_RULE I [LH_CTOR_DATA]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[LH_KEEPS_CTOR] THEN DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CTOR_SITE]) THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;`b:num->num`] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LH_SITE_HEADER_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> FIRST_ASSUM(fun s ->
     MP_TAC(MATCH_MP LH_HEADER_FIBRE (CONJ p (CONJ q s)))))) THEN ASM_REWRITE_TAC[]);;

let LH_NONEMPTY_FAMILY = new_definition
 `lh_nonempty_family c d =
    let ps = [lh_assume (lh_sort_tm (lh_param 0))] in
    lh_fam c ps [] lh_zero [lh_con d ps [lh_assume (lh_var 0)] []]`;;

let LH_IFF_FAMILY = new_definition
 `lh_iff_family c d =
    let ps = [lh_assume (lh_sort_tm lh_zero);lh_assume (lh_sort_tm lh_zero)] in
    lh_fam c ps [] lh_zero [lh_con d ps
      [lh_assume (lh_pi_tm (lh_var 1) (lh_var 1));
       lh_assume (lh_pi_tm (lh_var 1) (lh_var 3))] []]`;;

let LH_NONEMPTY_PREFIX = prove
 (`!k:num->A->bool y e c d i.
    lh_ctor_data k y e /\ lh_listed e (lh_nonempty_family c d) /\ MEM (lh_checked d [i]) e
    ==> lh_inhabited_cases k i (\a. lh_app k (y (lh_global c [i]) []) a)`,
  REWRITE_TAC[LH_INHABITED_CASES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
     `lh_nonempty_family c d`;`0`;`i:num`] LH_ISSUED_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[LH_NONEMPTY_FAMILY;LET_DEF;LET_END_DEF;LH_NAME;LH_PARS;LH_INDICES;
    LH_CTORS;LH_HEIGHT;LENGTH;LT;EL;HD;LH_CNAME;LH_LEVAL] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun p -> STRIP_ASSUME_TAC p THEN
    MP_TAC(SPECL [`[a:A]`;`lh_push (a:A) (\p:num. lh_star (k:num->A->bool))`;`[]:A list`]
      (last(CONJUNCTS p))))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LH_WALK_FIELDS;LH_INDEX_SPINE] THEN
    MAP_EVERY EXISTS_TAC [`lh_sort_tm (lh_param 0)`;`a:A`;`[]:A list`] THEN
    ASM_SIMP_TAC[LH_EVAL;LH_EL_POINTS;LH_LEVAL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_RESTORED_CASES o CONJ (ASSUME `oc_sizes (k:num->A->bool)`)) THEN
  REWRITE_TAC[LH_CTOR_MEANINGS;LH_CTORS;MAP;LH_RUN_ARGS;APPEND;APPEND_NIL;LENGTH;LT;
    LH_CTOR_MEANING;LH_FIELDS;LH_RESULTS;LH_MAKE;SND;LH_WALK_FIELDS;LH_EVAL;LH_PUSH] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[EL;HD;SND] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2;
    EL;HD;SND;LH_WALK_FIELDS;LH_EVAL;LH_PUSH;injectivity "lh_entry"] THEN MESON_TAC[]);;

let LH_IFF_PREFIX = prove
 (`!k:num->A->bool y e c d.
    lh_ctor_data k y e /\ lh_listed e (lh_iff_family c d) /\ MEM (lh_checked d []) e
    ==> lh_iff_cases k (\p q. lh_app k (lh_app k (y (lh_global c []) []) p) q)`,
  REWRITE_TAC[LH_IFF_CASES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
     `lh_iff_family c d`;`0`] LH_MONO_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[LH_IFF_FAMILY;LET_DEF;LET_END_DEF;LH_NAME;LH_PARS;LH_INDICES;
    LH_CTORS;LH_HEIGHT;LENGTH;LT;EL;HD;LH_CNAME;LH_LEVAL] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun p -> STRIP_ASSUME_TAC p THEN
    MP_TAC(SPECL [`[p:A;q]`;`lh_push (q:A) (lh_push p (\n:num. lh_star (k:num->A->bool)))`;`[]:A list`]
      (last(CONJUNCTS p))))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LH_WALK_FIELDS;LH_INDEX_SPINE] THEN
    MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`p:A`;`[q:A]`] THEN
    ASM_SIMP_TAC[LH_EVAL;LH_EL_POINTS;LH_LEVAL] THEN
    MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`q:A`;`[]:A list`] THEN
    ASM_SIMP_TAC[LH_EVAL;LH_EL_POINTS;LH_LEVAL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_RESTORED_CASES o CONJ (ASSUME `oc_sizes (k:num->A->bool)`)) THEN
  REWRITE_TAC[LH_CTOR_MEANINGS;LH_CTORS;MAP;LH_RUN_ARGS;APPEND;APPEND_NIL;LENGTH;LT;
    LH_CTOR_MEANING;LH_FIELDS;LH_RESULTS;LH_MAKE;SND;LH_WALK_FIELDS;LH_EVAL;LH_PUSH] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[EL;HD;SND] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2;
    EL;HD;SND;LH_WALK_FIELDS;LH_EVAL;LH_PUSH;LH_ARROW;num_CONV `3`;num_CONV `2`;num_CONV `1`;injectivity "lh_entry"] THEN MESON_TAC[]);;
