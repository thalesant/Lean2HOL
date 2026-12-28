(* The endpoint type at a port is supplied only after forming headers.
   A wire records the ordinary tuple and the well-formed products, without
   presuming that any of the recursive arguments actually exist. *)
let LH_WIRED = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d j:num x:A b:A->A.
      lh_wired k v d [] j x b <=> x = lh_tuple k []) /\
  (!k v d z zs j x b. lh_wired k v d (CONS z zs) j x b <=>
     lh_slot_case
       (\a. let y = FST (lh_unpair k x) in
            let u = SND (lh_unpair k x) in
            x = lh_pair k y u /\ y IN lh_el k (v d a) /\
            lh_wired k v (lh_push y d) zs (SUC j) u b)
       (\i es ts. lh_input_types k v d es (b o lh_pair k (lh_nat k j)) /\
                  lh_wired k v d zs (SUC j) x b) z)`;;

let LH_ACTUAL_FIELDS = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d j:num x:A b:A->A ys:A list.
      lh_actual_fields k v d [] j x b ys <=> ys = []) /\
  (!k v d z zs j x b ys. lh_actual_fields k v d (CONS z zs) j x b ys <=>
     ~(ys = []) /\
     lh_slot_case
       (\a. HD ys = FST (lh_unpair k x) /\
            lh_actual_fields k v (lh_push (HD ys) d) zs (SUC j) (SND (lh_unpair k x)) b (TL ys))
       (\i es ts. HD ys IN lh_el k (lh_input_product k v d es (b o lh_pair k (lh_nat k j))) /\
                  lh_actual_fields k v d zs (SUC j) x b (TL ys)) z)`;;

let LH_FIELD_TUPLE = new_recursive_definition list_RECURSION
 `(!k:num->A->bool ys:A list. lh_field_tuple k [] ys = lh_tuple k []) /\
  (!k z zs ys. lh_field_tuple k (CONS z zs) ys =
    lh_slot_case (\a. lh_pair k (HD ys) (lh_field_tuple k zs (TL ys)))
                 (\i es ts. lh_field_tuple k zs (TL ys)) z)`;;

let LH_CHILD_AT = new_recursive_definition list_RECURSION
 `(!k:num->A->bool j:num ys:A list y:A. lh_child_at k [] j ys y = lh_star k) /\
  (!k z zs j ys y. lh_child_at k (CONS z zs) j ys y =
    lh_slot_case (\a. lh_child_at k zs (SUC j) (TL ys) y)
      (\i es ts. if lh_row_number k y = j then
           lh_read_inputs k es (HD ys) (SND (lh_unpair k y))
         else lh_child_at k zs (SUC j) (TL ys) y) z)`;;

let LH_WIRED_CHOICE = prove
 (`!zs k:num->A->bool v d j x b.
    lh_wired k v d zs j x b ==> x IN lh_choices k v d zs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_WIRED; LH_CHOICES; IN_SING]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_WIRED; LH_CHOICES; LH_SLOT_CASE; LET_DEF; LET_END_DEF; LH_IN_SIGMA] THEN
  REPEAT STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`FST (lh_unpair k (x:A))`;`SND (lh_unpair k (x:A))`] THEN
    ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

let LH_CHOICE_WIRED = prove
 (`!zs k:num->A->bool v d j x b i l.
    oc_sizes k /\ 0 < i /\ lh_layout k v i d zs /\ x IN lh_choices k v d zs /\
    (l = 0 \/ i <= l) /\ (!y. y IN lh_ports k v d zs j x ==> b y IN lh_class k l)
    ==> lh_wired k v d zs j x b`,
  LIST_INDUCT_TAC THENL [SIMP_TAC[LH_WIRED; LH_CHOICES; IN_SING]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_WIRED; LH_CHOICES; LH_LAYOUT; LH_SLOT_CASE; LET_DEF; LET_END_DEF;
              LH_IN_SIGMA; LH_PORTS; IN_UNION; IN_IMAGE] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) MP_TAC) THENL
   [SUBGOAL_THEN `lh_valid (k:num->A->bool) x' /\ lh_valid k y` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_VISIBLE_SIZE; LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID];
      ASM_SIMP_TAC[LH_UNPAIR_PAIR] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`i:num`;`l:num`] THEN ASM_SIMP_TAC[]];
    DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`a1:lh_term list`;`k:num->A->bool`;`v:(num->A)->lh_term->A`;
       `i:num`;`d:num->A`;`(b:A->A) o lh_pair k (lh_nat k j)`;`l:num`] LH_INPUT_FORM) THEN
      ASM_REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`;`l:num`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]);;

let LH_WIRED_LATER = prove
 (`!zs k:num->A->bool v d j x b y.
    oc_sizes k /\ lh_wired k v d zs j x b /\ y IN lh_ports k v d zs j x
    ==> j <= lh_row_number k y`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_PORTS; NOT_IN_EMPTY]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_WIRED; LH_PORTS; LH_SLOT_CASE; LET_DEF; LET_END_DEF; IN_UNION; IN_IMAGE] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `SUC j <= m ==> j <= m`];
    SUBGOAL_THEN `lh_valid (k:num->A->bool) x'` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_SAMPLE_VALID]; ASM_SIMP_TAC[LH_NUMBERED_PAIR; LE_REFL]];
    ASM_MESON_TAC[ARITH_RULE `SUC j <= m ==> j <= m`]]);;

let LH_FIELD_UNPACK = prove
 (`!zs k:num->A->bool v d j x b f.
    oc_sizes k /\ lh_wired k v d zs j x b /\
    (!y. y IN lh_ports k v d zs j x ==> f y IN lh_el k (b y))
    ==> lh_actual_fields k v d zs j x b (lh_assemble k v d zs j x f F) /\
        lh_field_tuple k zs (lh_assemble k v d zs j x f F) = x /\
        (!y. y IN lh_ports k v d zs j x ==>
             lh_child_at k zs j (lh_assemble k v d zs j x f F) y = f y)`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[LH_WIRED; LH_PORTS; NOT_IN_EMPTY; LH_ASSEMBLE; LH_ACTUAL_FIELDS; LH_FIELD_TUPLE];
    ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_WIRED; LH_PORTS; LH_SLOT_CASE; LET_DEF; LET_END_DEF; IN_UNION; IN_IMAGE;
    LH_ASSEMBLE; LH_ACTUAL_FIELDS; LH_FIELD_TUPLE; LH_CHILD_AT; NOT_CONS_NIL; HD; TL] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`; `v:(num->A)->lh_term->A`;
     `lh_push (FST (lh_unpair k (x:A))) d`;`SUC j`;`SND (lh_unpair k (x:A))`;`b:A->A`;`f:A->A`]) THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`; `v:(num->A)->lh_term->A`;
      `d:num->A`;`SUC j`;`x:A`;`b:A->A`;`f:A->A`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`a1:lh_term list`;`k:num->A->bool`;`v:(num->A)->lh_term->A`;
       `d:num->A`;`(b:A->A) o lh_pair k (lh_nat k j)`;
       `(f:A->A) o lh_pair k (lh_nat k j)`] LH_INPUT_BETA) THEN
    ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `lh_valid (k:num->A->bool) x'` ASSUME_TAC THENL
       [ASM_MESON_TAC[LH_SAMPLE_VALID]; ASM_SIMP_TAC[LH_NUMBERED_PAIR]];
      SUBGOAL_THEN `~(lh_row_number k (y:A) = j)` ASSUME_TAC THENL
       [ASM_MESON_TAC[LH_WIRED_LATER; ARITH_RULE `~(SUC j <= j)`]; ASM_SIMP_TAC[]]]]);;

let LH_FIELD_REPACK = prove
 (`!zs k:num->A->bool v d j x b ys.
    oc_sizes k /\ lh_wired k v d zs j x b /\ lh_actual_fields k v d zs j x b ys
    ==> (!y. y IN lh_ports k v d zs j x ==>
             lh_child_at k zs j ys y IN lh_el k (b y)) /\
        lh_assemble k v d zs j x (lh_child_at k zs j ys) F = ys`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[LH_PORTS; NOT_IN_EMPTY; LH_ASSEMBLE; LH_ACTUAL_FIELDS]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_WIRED; LH_PORTS; LH_SLOT_CASE; LET_DEF; LET_END_DEF; IN_UNION; IN_IMAGE;
    LH_ASSEMBLE; LH_ACTUAL_FIELDS] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `CONS (HD ys) (TL ys) = (ys:A list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CONS_HD_TL]; ALL_TAC; ASM_MESON_TAC[CONS_HD_TL]; ALL_TAC] THENL
   [SUBGOAL_THEN
     `lh_child_at k (CONS (lh_given a) t) j (ys:A list) = lh_child_at k t (SUC j) (TL ys)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; LH_CHILD_AT; LH_SLOT_CASE]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`; `v:(num->A)->lh_term->A`;
     `lh_push (HD (ys:A list)) d`;`SUC j`;`SND (lh_unpair k (x:A))`;`b:A->A`;`TL (ys:A list)`]) THEN
    (let th = ASSUME `HD (ys:A list) = FST (lh_unpair k x)` in
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`; `v:(num->A)->lh_term->A`;
      `d:num->A`;`SUC j`;`x:A`;`b:A->A`;`TL (ys:A list)`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`a1:lh_term list`;`k:num->A->bool`;`v:(num->A)->lh_term->A`;
       `d:num->A`;`(b:A->A) o lh_pair k (lh_nat k j)`;`HD (ys:A list)`] LH_INPUT_ETA) THEN
    ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:A. y IN lh_ports k v d t (SUC j) x ==>
       lh_child_at k (CONS (lh_branch a0 a1 a2) t) j ys y = lh_child_at k t (SUC j) (TL ys) y`
      ASSUME_TAC THENL
     [REWRITE_TAC[LH_CHILD_AT; LH_SLOT_CASE] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_WIRED_LATER; ARITH_RULE `~(SUC j <= j)`]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:A. u IN lh_samples k v d a1 ==>
       lh_child_at k (CONS (lh_branch a0 a1 a2) t) j ys (lh_pair k (lh_nat k j) u) =
       lh_read_inputs k a1 (HD ys) u` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN SUBGOAL_THEN `lh_valid (k:num->A->bool) u` ASSUME_TAC THENL
       [ASM_MESON_TAC[LH_SAMPLE_VALID]; ASM_SIMP_TAC[LH_NUMBERED_PAIR; LH_CHILD_AT; LH_SLOT_CASE]];
      ALL_TAC] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `CONS (HD ys) (TL (ys:A list))` THEN CONJ_TAC THENL
     [REWRITE_TAC[CONS_11]; ASM_REWRITE_TAC[]] THEN CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `lh_curry_inputs k v d a1 (lh_read_inputs k a1 (HD (ys:A list)))` THEN
      CONJ_TAC THENL [MATCH_MP_TAC LH_CURRY_CONG THEN ASM_SIMP_TAC[o_THM]; ASM_REWRITE_TAC[]];
      TRANS_TAC EQ_TRANS
       `lh_assemble k v d t (SUC j) x (lh_child_at k t (SUC j) (TL (ys:A list))) F` THEN
      CONJ_TAC THENL [MATCH_MP_TAC LH_ASSEMBLE_CONG THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]]]);;

let LH_COMPACT_APPLICABLE = prove
 (`!k:num->A->bool v d cs rows owner result n s f.
    lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f) <=>
    s IN lh_shape_set k v d cs rows /\
    (!y. y IN lh_shape_ports k v d rows s ==>
       f y IN lh_fiber (lh_compact_rules k v d cs rows owner result n)
                       (lh_shape_target k v d rows s y))`,
  REWRITE_TAC[LH_COMPACT_RULES; LH_SHAPE_APPLICABLE]);;

let LH_CONNECTED = new_definition
 `lh_connected (k:num->A->bool) v d cs rows owner result n c <=>
    !s. s IN lh_shape_set k v d cs rows ==>
     lh_wired k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
       (c o lh_shape_target k v d rows s) /\
     s = lh_pair k (lh_nat k (lh_row_number k s)) (SND (lh_unpair k s)) /\
     (!y. y IN lh_shape_ports k v d rows s ==>
        lh_el k (c (lh_shape_target k v d rows s y)) =
         lh_fiber (lh_compact_rules k v d cs rows owner result n)
                  (lh_shape_target k v d rows s y))`;;

let LH_CONNECT = prove
 (`!k:num->A->bool v d cs rows owner result n c i l.
    oc_sizes k /\ 0 < i /\ (!j. j IN cs ==> lh_layout k v i d (rows j)) /\
    (l = 0 \/ i <= l) /\
    (!s y. s IN lh_shape_set k v d cs rows /\ y IN lh_shape_ports k v d rows s ==>
      c (lh_shape_target k v d rows s y) IN lh_class k l /\
      lh_el k (c (lh_shape_target k v d rows s y)) =
        lh_fiber (lh_compact_rules k v d cs rows owner result n)
                 (lh_shape_target k v d rows s y))
    ==> lh_connected k v d cs rows owner result n c`,
  REWRITE_TAC[LH_CONNECTED] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))) THEN
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_CHOICE_WIRED THEN MAP_EVERY EXISTS_TAC [`i:num`;`l:num`] THEN
    ASM_REWRITE_TAC[o_THM; GSYM LH_SHAPE_PORTS] THEN ASM_MESON_TAC[LH_SHAPE_LAYOUT];
    UNDISCH_TAC `s IN lh_shape_set (k:num->A->bool) v d cs rows` THEN
    REWRITE_TAC[LH_SHAPE_SET; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `lh_valid (k:num->A->bool) x` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID];
      ASM_SIMP_TAC[LH_NUMBERED_PAIR]];
    ASM_MESON_TAC[]]);;

let LH_COMPACT_FIELDS = prove
 (`!k:num->A->bool v d cs rows owner result n c s f.
    oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
    lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f)
    ==> lh_actual_fields k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
          (c o lh_shape_target k v d rows s) (lh_stored k v d rows s f F) /\
        s = lh_pair k (lh_nat k (lh_row_number k s))
          (lh_field_tuple k (rows (lh_row_number k s)) (lh_stored k v d rows s f F)) /\
        (!y. y IN lh_shape_ports k v d rows s ==>
         lh_child_at k (rows (lh_row_number k s)) 0 (lh_stored k v d rows s f F) y = f y)`,
  REWRITE_TAC[LH_CONNECTED; LH_COMPACT_APPLICABLE; LH_STORED; LH_SHAPE_PORTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> let u = SPEC `s:A` th in
    if is_conj (rand (concl u)) then MP_TAC u else failwith "port") THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(rows:num->lh_slot list) (lh_row_number k (s:A))`; `k:num->A->bool`;
    `v:(num->A)->lh_term->A`;`d:num->A`;`0`;`SND (lh_unpair k (s:A))`;
    `(c:num#A list->A) o lh_shape_target k v d rows s`;`f:A->A`] LH_FIELD_UNPACK) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let LH_COMPACT_CONSTRUCT = prove
 (`!k:num->A->bool v d cs rows owner result n c s ys.
    oc_sizes k /\ lh_connected k v d cs rows owner result n c /\
    s IN lh_shape_set k v d cs rows /\
    lh_actual_fields k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
          (c o lh_shape_target k v d rows s) ys
    ==> ?f. lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f) /\
            lh_stored k v d rows s f F = ys /\
            n s f IN lh_fiber (lh_compact_rules k v d cs rows owner result n)
                               (lh_shape_index k v d owner result s)`,
  REWRITE_TAC[LH_CONNECTED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `lh_child_at k ((rows:num->lh_slot list) (lh_row_number k (s:A))) 0 ys` THEN
  MP_TAC(ISPECL [`(rows:num->lh_slot list) (lh_row_number k (s:A))`; `k:num->A->bool`;
    `v:(num->A)->lh_term->A`;`d:num->A`;`0`;`SND (lh_unpair k (s:A))`;
    `(c:num#A list->A) o lh_shape_target k v d rows s`;`ys:A list`] LH_FIELD_REPACK) THEN
  ASM_SIMP_TAC[o_THM; GSYM LH_SHAPE_PORTS; LH_STORED; LH_COMPACT_APPLICABLE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [LH_COMPACT_CASES] THEN
  ASM_MESON_TAC[]);;
