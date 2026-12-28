(* Peer and constructor application share the source order of arguments. *)
let LH_RUN_ARGS = new_recursive_definition list_RECURSION
 `(!k:num->A->bool z:A. lh_run_args k z [] = z) /\
  (!k z x xs. lh_run_args k z (CONS x xs) = lh_run_args k (lh_app k z x) xs)`;;

let LH_RUN_APPEND = prove
 (`!xs k:num->A->bool z ys.
     lh_run_args k z (APPEND xs ys) = lh_run_args k (lh_run_args k z xs) ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_RUN_ARGS; APPEND]);;

let LH_RUN_APPS = prove
 (`!xs k:num->A->bool w r d f.
     lh_eval k w r d (lh_apps f xs) =
     lh_run_args k (lh_eval k w r d f) (MAP (lh_eval k w r d) xs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_EVAL; LH_RUN_ARGS; MAP]);;

let LH_RUN_CALL = prove
 (`!k:num->A->bool w r d f us xs.
     lh_eval k w r d (lh_call f us xs) =
     lh_run_args k (w (lh_global f (MAP (lh_leval r) us)) []) (MAP (lh_eval k w r d) xs)`,
  REWRITE_TAC[LH_CALL; LH_RUN_APPS; LH_EVAL]);;

let LH_RUN_METHOD = new_definition
 `lh_run_method (k:num->A->bool) v d rows m w a =
    lh_run_args k (m (lh_row_number k (FST w)))
     (APPEND (lh_stored k v d rows (FST w) (SND w) F)
             (lh_stored k v d rows (FST w) a T))`;;

let LH_METHOD_EXT = prove
 (`!k:num->A->bool v d rows m s f a b.
    (!x. x IN lh_shape_ports k v d rows s ==> a x = b x)
    ==> lh_run_method k v d rows m (s,f) a = lh_run_method k v d rows m (s,f) b`,
  REWRITE_TAC[LH_RUN_METHOD; LH_STORED; LH_SHAPE_PORTS] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC LH_ASSEMBLE_CONG THEN ASM_REWRITE_TAC[]);;

let LH_COMPACT_METHODS = prove
 (`!k:num->A->bool v d cs rows owner result n m p.
    (!s f a. lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f) /\
             (!x. x IN lh_shape_ports k v d rows s ==>
                a x IN p (lh_shape_target k v d rows s x,f x))
             ==> lh_run_method k v d rows m (s,f) a IN
                 p (lh_shape_index k v d owner result s,n s f))
    ==> lh_methods (lh_compact_rules k v d cs rows owner result n) p
                   (lh_run_method k v d rows m)`,
  REWRITE_TAC[LH_METHODS; LH_LEGAL_ANSWERS; FORALL_PAIR_THM; LH_COMPACT_RULES;
     LH_SHAPE_RULES; LH_INPUT_AT; LH_POSITIONS; LH_OUT] THEN
  MESON_TAC[LH_METHOD_EXT]);;

(* The criterion concerns the fields and row only. Total representatives
   need not be equal, and different ports may have the same child. *)
let LH_DISTINGUISHES = new_definition
 `lh_distinguishes (k:num->A->bool) v d rows (r:(num#A list,A,A,A#(A->A))lh_system) <=>
    !s f t g. lh_applicable r (s,f) /\ lh_applicable r (t,g) /\
              lh_out r (s,f) = lh_out r (t,g)
       ==> lh_row_number k s = lh_row_number k t /\
           lh_stored k v d rows s f F = lh_stored k v d rows t g F`;;

let LH_COMPACT_RECOVER = prove
 (`!k:num->A->bool v d cs rows owner result n c s f t g.
    oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
    lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f) /\
    lh_applicable (lh_compact_rules k v d cs rows owner result n) (t,g) /\
    lh_row_number k s = lh_row_number k t /\
    lh_stored k v d rows s f F = lh_stored k v d rows t g F
    ==> s = t /\ (!x. x IN lh_shape_ports k v d rows s ==> f x = g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let th = ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;`cs:num->bool`;
    `rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
    `n:A->(A->A)->A`;`c:num#A list->A`] LH_COMPACT_FIELDS in
  MP_TAC(SPECL [`s:A`;`f:A->A`] th) THEN MP_TAC(SPECL [`t:A`;`g:A->A`] th) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LH_METHOD_COMPATIBLE = prove
 (`!k:num->A->bool v d cs rows owner result n c p m.
    oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
    lh_distinguishes k v d rows (lh_compact_rules k v d cs rows owner result n)
    ==> lh_compatible (lh_compact_rules k v d cs rows owner result n) p
                      (lh_run_method k v d rows m)`,
  REWRITE_TAC[LH_DISTINGUISHES; LH_COMPATIBLE; FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`s:A`;`f:A->A`;`t:A`;`g:A->A`;`a:A->A`;`b:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
    `lh_row_number k (s:A) = lh_row_number k t /\
     lh_stored k v d rows s f F = lh_stored k v d rows t g F` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s = t /\ (!x. x IN lh_shape_ports (k:num->A->bool) v d rows s
                             ==> (f:A->A) x = g x)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC LH_COMPACT_RECOVER THEN
    MAP_EVERY EXISTS_TAC [`cs:num->bool`;`owner:num->num`;`result:num->lh_term list`;
                          `n:A->(A->A)->A`;`c:num#A list->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN lh_shape_ports (k:num->A->bool) v d rows s
                     ==> (a:A->A) x = b x` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_COMPACT_RULES; LH_SHAPE_RULES; LH_POSITIONS; LH_INPUT_AT]) THEN
    ASM_MESON_TAC[];
    SUBST_ALL_TAC(ASSUME `s:A = t`) THEN ASM_REWRITE_TAC[LH_RUN_METHOD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[LH_STORED] THEN
    MATCH_MP_TAC LH_ASSEMBLE_CONG THEN ASM_REWRITE_TAC[GSYM LH_SHAPE_PORTS]]);;

let LH_ORIGINAL_TAG = prove
 (`!k:num->A->bool r p i j xs ys.
    oc_sizes k /\ lh_valid k r /\ lh_valid k p /\
    ALL (lh_valid k) xs /\ ALL (lh_valid k) ys
    ==> (lh_node k (lh_tuple k [r;p;lh_nat k i]) xs =
         lh_node k (lh_tuple k [r;p;lh_nat k j]) ys <=> i = j /\ xs = ys)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_NODE_EQ; LH_TUPLE_VALID; ALL;
    LH_NAT_VALID; LH_TUPLE_EQ; CONS_11; LH_NAT_EQ]);;

let LH_DIRECT_DISTINGUISHES = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag.
    lh_direct_ready k h v d b tab cs rows /\
    (!i j. i IN cs /\ j IN cs /\ owner i = owner j /\ tag i = tag j ==> i = j)
    ==> lh_distinguishes k v d rows
          (lh_direct_rules k h v d b tab cs rows owner result tag)`,
  REWRITE_TAC[LH_DISTINGUISHES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ALL (lh_valid (k:num->A->bool)) (lh_stored k v d rows s f F) /\
    ALL (lh_valid k) (lh_stored k v d rows t g F)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DIRECT_FIELDS]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_DIRECT_READY; LH_DIRECT_RULES; LH_COMPACT_APPLICABLE]) THEN
  SUBGOAL_THEN
    `lh_row_number k (s:A) IN (cs:num->bool) /\ lh_row_number k t IN cs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SHAPE_LAYOUT]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_COMPACT_RULES; LH_SHAPE_RULES; LH_OUT; PAIR_EQ]) THEN
  FIRST_X_ASSUM(fun th -> if is_conj (concl th) && is_eq (lhand (concl th)) then
    CONJUNCTS_THEN2 ASSUME_TAC MP_TAC th else failwith "conclusion") THEN
  SUBGOAL_THEN `!q:num#A list. lh_valid k (b (FST q):A) /\
      lh_valid k (lh_sequence k h v d b tab q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PRESENTS; LH_SEQUENCE_PACK; LH_STAGE_VALID]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_DIRECT_NODE; LH_KIND_PAIR; APPEND; LH_ORIGINAL_TAG] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_SHAPE_INDEX; LET_DEF; LET_END_DEF; LH_INDEX_AT; PAIR_EQ]) THEN
  ASM_MESON_TAC[]);;

let LH_WALK_FIELDS = new_recursive_definition list_RECURSION
 `(!k:num->A->bool w r d ys:A list u. lh_walk_fields k w r d [] ys u <=> ys = [] /\ u = d) /\
  (!k w r d z zs ys u. lh_walk_fields k w r d (CONS z zs) ys u <=>
    ?a x xs. z = lh_assume a /\ ys = CONS x xs /\ x IN lh_el k (lh_eval k w r d a) /\
             lh_walk_fields k w r (lh_push x d) zs xs u)`;;

let LH_WALK_FIELDS_OFFSET = prove
 (`!zs k:num->A->bool w r d ys u i.
    lh_walk_fields k w r d zs ys u ==> u (LENGTH zs + i) = d i`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WALK_FIELDS; LENGTH; ADD_CLAUSES] THEN
  REPEAT STRIP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC(n+i) = n + SUC i`] THEN ASM_MESON_TAC[LH_PUSH]);;

let LH_MAP_COORDINATE = prove
 (`!js f:lh_term->A g t. MAP f js = MAP g js /\ MEM t js ==> f t = g t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; MAP; CONS_11] THEN ASM_MESON_TAC[]);;

let LH_WHOLE_INDEX = prove
 (`!zs k:num->A->bool w r d x y xs ys u v js.
    lh_walk_fields k w r (lh_push x d) zs xs u /\ lh_walk_fields k w r (lh_push y d) zs ys v /\
    MAP (lh_eval k w r u) js = MAP (lh_eval k w r v) js /\ MEM (lh_var (LENGTH zs)) js
    ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`js:lh_term list`;`lh_eval (k:num->A->bool) w r u`;
    `lh_eval (k:num->A->bool) w r v`;`lh_var (LENGTH (zs:lh_entry list))`] LH_MAP_COORDINATE) THEN
  ASM_REWRITE_TAC[LH_EVAL] THEN
  ASM_MESON_TAC[REWRITE_RULE[ADD_CLAUSES] (SPEC_ALL LH_WALK_FIELDS_OFFSET |> INST [`0`,`i:num`]);
                LH_PUSH]);;

let LH_PROOF_FIELD_VALUE = prove
 (`!k:num->A->bool w e m r cap g d a.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_proof_field e m r cap g a ==> lh_eval k w r d a IN lh_class k 0`,
  REWRITE_TAC[LH_PROOF_FIELD; LH_HAS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_holds (k:num->A->bool) w r g a a (lh_sort_tm lh_zero)` MP_TAC THENL
   [ASM_MESON_TAC[LH_RELATIVE];
    ASM_SIMP_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_LEVAL; LH_EL_POINTS] THEN ASM_MESON_TAC[]]);;

let LH_SINGLETON_RECOVER = prove
 (`!zs k:num->A->bool w e m r cap g js d xs ys u v.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_singleton_fields e m r cap g js zs /\
    lh_walk_fields k w r d zs xs u /\ lh_walk_fields k w r d zs ys v /\
    MAP (lh_eval k w r u) js = MAP (lh_eval k w r v) js
    ==> xs = ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_SINGLETON_FIELDS; LH_WALK_FIELDS] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `a:lh_term` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))
      MP_TAC)))) THEN
  ASM_REWRITE_TAC[LH_ENTRY_INJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `a' = (a:lh_term) /\ a'' = a` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `x:A = x'` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [ASM_MESON_TAC[LH_WHOLE_INDEX];
      MATCH_MP_TAC LH_PROOF_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`lh_eval (k:num->A->bool) w r d a`] THEN
      ASM_MESON_TAC[LH_PROOF_FIELD_VALUE]];
    ASM_REWRITE_TAC[CONS_11] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
      `m:num`;`r:num->num`;`cap:num`;`lh_ext g a`;`js:lh_term list`;
      `lh_push x' (d:num->A)`;`u:num->A`;`v:num->A`] THEN
    ASM_REWRITE_TAC[LH_FITS_EXT]]);;

let LH_EMPTY_DISTINGUISHES = prove
 (`!k:num->A->bool v d rows owner result n.
    lh_distinguishes k v d rows (lh_compact_rules k v d {} rows owner result n)`,
  REWRITE_TAC[LH_DISTINGUISHES; LH_COMPACT_APPLICABLE; LH_SHAPE_SET;
     IN_ELIM_THM; NOT_IN_EMPTY]);;

let LH_SINGLETON_DISTINGUISHES = prove
 (`!k:num->A->bool w e m r cap g js u zs v d rows owner result j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g u /\
    lh_singleton_fields e m r cap g js zs /\
    (!s f. lh_applicable (lh_pred_rules k v d {j} rows owner result) (s,f)
       ==> lh_row_number k s = j /\
           ?t. lh_walk_fields k w r u zs (lh_stored k v d rows s f F) t /\
               MAP (lh_eval k w r t) js = SND (lh_shape_index k v d owner result s))
    ==> lh_distinguishes k v d rows (lh_pred_rules k v d {j} rows owner result)`,
  REWRITE_TAC[LH_DISTINGUISHES; LH_PRED_RULES; LH_COMPACT_RULES; LH_SHAPE_RULES;
    LH_OUT; PAIR_EQ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`s:A`;`f:A->A`]) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`t:A`;`g':A->A`]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_SINGLETON_RECOVER]);;

let LH_METHOD_ROW = prove
 (`!k:num->A->bool v d cs rows owner result n c p m s f.
    let sys = lh_compact_rules k v d cs rows owner result n in
    let act = lh_run_method k v d rows m in
    let ans = lh_answer sys p act in
    oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
    lh_methods sys p act /\ lh_distinguishes k v d rows sys /\ lh_applicable sys (s,f)
    ==> ans (lh_shape_index k v d owner result s,n s f) =
        lh_run_args k (lh_run_args k (m (lh_row_number k s)) (lh_stored k v d rows s f F))
          (lh_stored k v d rows s (\x. ans (lh_shape_target k v d rows s x,f x)) T)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lh_compact_rules (k:num->A->bool) v d cs rows owner result n`;
    `p:(num#A list)#A->A->bool`;`lh_run_method (k:num->A->bool) v d rows m`;
    `(s:A,f:A->A)`] LH_ANSWER_ROW) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_METHOD_COMPATIBLE]; ALL_TAC] THEN
  REWRITE_TAC[LH_COMPACT_RULES; LH_SHAPE_RULES; LH_OUT; LH_INPUT_AT; o_DEF;
              LH_RUN_METHOD; LH_RUN_APPEND]);;

let LH_PROOF_METHOD_ROW = prove
 (`!k:num->A->bool v d cs rows owner result n c m w.
    let sys = lh_compact_rules k v d cs rows owner result n in
    let act = lh_run_method k v d rows m in
    let p = \q. lh_el k (c q) in
    oc_sizes k /\ (!q. q IN lh_generated sys ==> c q IN lh_class k 0) /\
    lh_methods sys p act /\ lh_applicable sys w
    ==> lh_answer sys p act (lh_out sys w) = act w (lh_answer sys p act o lh_input_at sys w)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN MESON_TAC[LH_ANSWER_ROW; LH_PROOF_COMPATIBLE]);;
