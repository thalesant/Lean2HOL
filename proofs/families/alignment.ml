(* A legal ordinary tuple fixes the later compact environment. At a
   recursive slot the only extra comparison is the header at a complete
   input. Earlier recursive fields are absent from the compact assignment. *)
let LH_ALIGNED = new_recursive_definition list_RECURSION
 `(!k:num->A->bool w:lh_symbol->A list->A r:num->num m:num fs:lh_family list
    ps:lh_entry list n:num d:num->A e:num->A j:num x:A b:A->A.
    lh_aligned k w r m fs ps n d e [] j x b <=> T) /\
  (!k w r m fs ps n d e z zs j x b.
    lh_aligned k w r m fs ps n d e (CONS z zs) j x b <=>
    lh_slot_case
     (\a. let y = FST (lh_unpair k x) in
          lh_aligned k w r m fs ps (SUC n) (lh_push y d) (lh_push y e) zs (SUC j)
                     (SND (lh_unpair k x)) b)
     (\i ds ts.
       (!xs. ALL (lh_valid k) xs /\
             lh_tuple k xs IN lh_samples k (lh_eval k w r) e ds ==>
         b (lh_pair k (lh_nat k j) (lh_tuple k xs)) =
           lh_header_at k w r m fs ps (n + LENGTH xs) i
             (lh_extend_tuple k d (lh_tuple k xs)) (lh_extend_tuple k e (lh_tuple k xs)) ts) /\
       (!y. y IN lh_el k (lh_input_product k (lh_eval k w r) e ds (b o lh_pair k (lh_nat k j)))
            ==> lh_aligned k w r m fs ps (SUC n) (lh_push y d) e zs (SUC j) x b)) z)`;;

let LH_MATCH_GIVEN = new_recursive_definition list_RECURSION
 `(!k:num->A->bool x:A ys:A list. lh_match_given k [] x ys <=> ys = []) /\
  (!k z zs x ys. lh_match_given k (CONS z zs) x ys <=>
     ~(ys = []) /\
     lh_slot_case
      (\a. HD ys = FST (lh_unpair k x) /\
           lh_match_given k zs (SND (lh_unpair k x)) (TL ys))
      (\i ds ts. lh_match_given k zs x (TL ys)) z)`;;

let LH_WALK_STEP = prove
 (`!k:num->A->bool w r d a zs ys.
    (?u. lh_walk_fields k w r d (CONS (lh_assume a) zs) ys u) <=>
     ~(ys = []) /\ HD ys IN lh_el k (lh_eval k w r d a) /\
     (?u. lh_walk_fields k w r (lh_push (HD ys) d) zs (TL ys) u)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`ys:A list`,`ys:A list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WALK_FIELDS; LH_ENTRY_INJ; NOT_CONS_NIL;
    CONS_11; HD; TL] THEN MESON_TAC[]);;

let LH_PUSH_OMIT = prove
 (`!x:A d u:num->num. lh_push x d o (SUC o u) = d o u`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_PUSH]);;

let LH_WRITTEN_ROW = prove
 (`!zs k:num->A->bool w exp m r cap q fs ps h g c u i js ss slots ts d j x b ys.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u i js zs ss slots ts /\
    lh_wired k (lh_eval k w r) (d o u) slots j x b /\
    lh_aligned k w r m fs ps (LENGTH g) d (d o u) slots j x b
    ==> (lh_actual_fields k (lh_eval k w r) (d o u) slots j x b ys <=>
         lh_match_given k slots x ys /\ ?e. lh_walk_fields k w r d zs ys e)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_ACTUAL_FIELDS; LH_WALK_FIELDS;
      LH_MATCH_GIVEN] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)))) THEN
  ASM_REWRITE_TAC[LH_WIRED; LH_ALIGNED; LH_SLOT_CASE; LET_DEF; LET_END_DEF;
      LH_ACTUAL_FIELDS; LH_MATCH_GIVEN; LH_WALK_STEP] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d a = lh_eval k w r (d o u) b'`
      ASSUME_TAC THENL [ASM_MESON_TAC[LH_DOMAIN_VALUE]; ALL_TAC] THEN
    ASM_CASES_TAC `HD (ys:A list) = FST (lh_unpair k x)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`q:lh_goal->bool`;
      `fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`lh_ext g a`;`lh_ext c b'`;
      `lh_rup u`;`i:num`;`js:lh_term list`;`rest:lh_shape list`;`tail:lh_slot list`;
      `ts:lh_term list`;`lh_push (FST (lh_unpair k (x:A))) d`;`SUC j`;
      `SND (lh_unpair k (x:A))`;`b:A->A`;`TL (ys:A list)`]) THEN
    ASM_REWRITE_TAC[LH_FITS_EXT; LH_TRACE_PUSH; LH_EXT; LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_EXT]) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    SUBGOAL_THEN
      `lh_eval (k:num->A->bool) w r d a =
       lh_input_product k (lh_eval k w r) (d o u) ds (b o lh_pair k (lh_nat k j))` ASSUME_TAC THENL
     [MATCH_MP_TAC LH_TRACE_PRODUCT THEN
      MAP_EVERY EXISTS_TAC [`bs:lh_entry list`;`exp:lh_item list`;`m:num`;`cap:num`;
        `q:lh_goal->bool`;`fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`g:lh_entry list`;
        `c:lh_entry list`;`j':num`;`us:lh_term list`;`vs:lh_term list`] THEN
      ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
    ASM_CASES_TAC `HD (ys:A list) IN lh_el k
      (lh_input_product k (lh_eval k w r) ((d:num->A) o u) ds (b o lh_pair k (lh_nat k j)))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`q:lh_goal->bool`;
      `fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`lh_ext g a`;`c:lh_entry list`;
      `SUC o (u:num->num)`;`i:num`;`js:lh_term list`;`rest:lh_shape list`;`tail:lh_slot list`;
      `ts:lh_term list`;`lh_push (HD (ys:A list)) d`;`SUC j`;
      `x:A`;`b:A->A`;`TL (ys:A list)`]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_EXT]) THEN
    ASM_SIMP_TAC[LH_PUSH_OMIT; LH_EXT; LH_FITS_SNOC; LH_ENTRY_SAT;
                 LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN MESON_TAC[]]);;

let LH_WRITTEN_INDICES = prove
 (`!zs k:num->A->bool w exp m r cap q fs ps h g c u i js ss slots ts d ys e.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u i js zs ss slots ts /\
    lh_walk_fields k w r d zs ys e
    ==> ?xs. lh_field_tuple k slots ys = lh_tuple k xs /\ ALL (lh_valid k) xs /\
      MAP (lh_eval k w r e) js =
      MAP (lh_eval k w r (lh_extend_tuple k (d o u) (lh_tuple k xs))) ts`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE; LH_WALK_FIELDS] THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `[]:A list` THEN
    ASM_SIMP_TAC[LH_FIELD_TUPLE; LH_EXTEND_TUPLE; LH_UNTUPLE_TUPLE; ALL; REVERSE; ITLIST] THEN
    ASM_MESON_TAC[LH_ENDPOINT_TRACE; LH_TRACE_INDICES]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)))) THEN
  ASM_REWRITE_TAC[LH_ENTRY_INJ; LH_FIELD_TUPLE; LH_SLOT_CASE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':lh_term` (X_CHOOSE_THEN `x:A`
    (X_CHOOSE_THEN `xs:A list` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))))) THEN
  SUBST_ALL_TAC(SYM(ASSUME `a:lh_term = a'`)) THEN REWRITE_TAC[HD; TL] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`q:lh_goal->bool`;
      `fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`lh_ext g a`;`lh_ext c b`;
      `lh_rup u`;`i:num`;`js:lh_term list`;`rest:lh_shape list`;`tail:lh_slot list`;
      `ts:lh_term list`;`lh_push (x:A) d`;`xs:A list`;`e:num->A`]) THEN
    ASM_REWRITE_TAC[LH_FITS_EXT; LH_TRACE_PUSH] THEN
    DISCH_THEN(X_CHOOSE_THEN `zs:A list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `CONS (x:A) zs` THEN SUBGOAL_THEN `lh_valid (k:num->A->bool) x` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DOMAIN_VALUE; LH_VISIBLE; LH_ELEMENT_VALID];
      ASM_SIMP_TAC[ALL; LH_EXTEND_TUPLE_CONS] THEN REWRITE_TAC[LH_TUPLE]];
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`q:lh_goal->bool`;
      `fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`lh_ext g a`;`c:lh_entry list`;
      `SUC o (u:num->num)`;`i:num`;`js:lh_term list`;`rest:lh_shape list`;`tail:lh_slot list`;
      `ts:lh_term list`;`lh_push (x:A) d`;`xs:A list`;`e:num->A`]) THEN
    ASM_REWRITE_TAC[LH_FITS_EXT; LH_PUSH_OMIT]]);;

let LH_MATCH_TUPLE = prove
 (`!slots k:num->A->bool v d j x b ys.
    lh_wired k v d slots j x b /\ lh_match_given k slots x ys
    ==> lh_field_tuple k slots ys = x`,
  LIST_INDUCT_TAC THENL [SIMP_TAC[LH_WIRED; LH_FIELD_TUPLE]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_WIRED; LH_FIELD_TUPLE; LH_MATCH_GIVEN; LH_SLOT_CASE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_WRITTEN_INSTANCE = prove
 (`!k:num->A->bool w exp m r cap q fs ps h g c u i js zs ss slots ts d j x b ys.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u i js zs ss slots ts /\
    lh_wired k (lh_eval k w r) (d o u) slots j x b /\
    lh_aligned k w r m fs ps (LENGTH g) d (d o u) slots j x b /\
    lh_actual_fields k (lh_eval k w r) (d o u) slots j x b ys
    ==> ?e. lh_walk_fields k w r d zs ys e /\
            lh_field_tuple k slots ys = x /\
            lh_index_at (lh_eval k w r) e i js =
            lh_index_at (lh_eval k w r) (lh_extend_tuple k (d o u) x) i ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_match_given (k:num->A->bool) slots x ys /\
                ?e. lh_walk_fields k w r d zs ys e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WRITTEN_ROW]; ALL_TAC] THEN
  EXISTS_TAC `e:num->A` THEN ASM_REWRITE_TAC[LH_INDEX_AT; PAIR_EQ] THEN
  SUBGOAL_THEN `lh_field_tuple (k:num->A->bool) slots ys = x` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_MATCH_TUPLE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`q:lh_goal->bool`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;`c:lh_entry list`;`u:num->num`;
    `i:num`;`js:lh_term list`;`ss:lh_shape list`;`slots:lh_slot list`;`ts:lh_term list`;
    `d:num->A`;`ys:A list`;`e:num->A`] LH_WRITTEN_INDICES) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LH_DATA_METHODS = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag p m.
    lh_direct_ready k h v d b tab cs rows /\
    (!i j. i IN cs /\ j IN cs /\ owner i = owner j /\ tag i = tag j ==> i = j)
    ==> lh_compatible (lh_direct_rules k h v d b tab cs rows owner result tag)
                      p (lh_run_method k v d rows m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `oc_sizes (k:num->A->bool) /\ 0 < h` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DIRECT_READY]; ALL_TAC] THEN
  REWRITE_TAC[LH_DIRECT_RULES] THEN MATCH_MP_TAC LH_METHOD_COMPATIBLE THEN
  EXISTS_TAC `lh_direct_header (k:num->A->bool) h v d b tab cs rows owner result tag
                (\q. lh_tuple k [])` THEN
  ASM_REWRITE_TAC[GSYM LH_DIRECT_RULES] THEN
  ASM_SIMP_TAC[LH_DIRECT_CONNECTED; LH_TUPLE_STAGE; ALL] THEN
  MATCH_MP_TAC LH_DIRECT_DISTINGUISHES THEN ASM_REWRITE_TAC[]);;
