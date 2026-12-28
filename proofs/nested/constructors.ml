(* The two local inputs to restoration come from the preceding block.
   The old layer table can also be read using LH_OBSERVE_STEP. *)
let LH_DIRECT_TRACK = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag desc q.
    lh_direct_ready k h v d b tab cs rows /\ desc q IN lh_stage k h
    ==> lh_track k h (b (FST q)) (desc q) (\n. lh_level_view k h v d b tab n q)
          (lh_direct_header k h v d b tab cs rows owner result tag desc q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `lh_direct_ready (k:num->A->bool) h v d b tab (cs:num->bool) rows`) THEN
  REWRITE_TAC[LH_DIRECT_READY] THEN STRIP_TAC THEN
  REWRITE_TAC[LH_TRACK; GSYM LH_SEQUENCE; LH_DIRECT_HEADER; LH_KIND_PAIR] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_LEVEL_STAGE]; ALL_TAC] THEN
  EXISTS_TAC `lh_fiber (lh_direct_rules (k:num->A->bool) h v d b tab cs rows owner result tag) q` THEN
  SUBGOAL_THEN `(b:num->A) (FST (q:num#A list)) IN lh_stage k h` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PRESENTS]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_DIRECT_SMALL; LH_DIRECT_CARRIER; LH_DATA; LH_DIRECT_PACK;
    LH_TAG_STAGE; ALL; LH_SEQUENCE_PACK] THEN
  DISJ1_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `FST (q:num#A list)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `us:num list`
    (X_CHOOSE_THEN `m:num` ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`us:num list`;`m:num`;`(b:num->A) (FST (q:num#A list))`;
    `lh_sequence (k:num->A->bool) h v d b tab q`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[LH_SEQUENCE_PACK]; REFL_TAC;
    MATCH_MP_TAC LH_DIRECT_CARRIER THEN ASM_REWRITE_TAC[]]);;

let LH_GEN_DECODED = prove
 (`!k:num->A->bool s:(I,A,A,W)lh_system c.
    (!i. lh_el k (c i) = lh_fiber s i) ==>
    !i z. lh_gen_step s (lh_decoded k c) (i,z) <=> z IN lh_el k (c i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_decoded (k:num->A->bool) c = lh_generated (s:(I,A,A,W)lh_system)`
    SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; LH_DECODED; IN_ELIM_THM; LH_FIBER];
    ASM_REWRITE_TAC[LH_FIBER; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [LH_GENERATED_CASES] THEN REWRITE_TAC[LH_APPLICABLE; LH_GEN_STEP] THEN
    MESON_TAC[]]);;

let LH_OLD_ROWS = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag desc c.
    lh_direct_ready k h v d b tab cs rows /\ (!q. desc q IN lh_stage k h) /\
    c = lh_direct_header k h v d b tab cs rows owner result tag desc
    ==> !q z. z IN lh_el k (c q) <=>
        lh_from_rows k v d b cs rows owner result tag (lh_sequence k h v d b tab)
           (lh_row_fields k v d rows c) q z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`v:(num->A)->lh_term->A`;`d:num->A`;`b:num->A`;
    `tab:num->(lh_slot list)list`;`cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;
    `result:num->lh_term list`;`tag:num->num`;`\q:num#A list. T`;`c:num#A list->A`;
    `q:num#A list`;`z:A`] LH_PUBLIC_STEP) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;
     `lh_direct_rules (k:num->A->bool) h v d b tab cs rows owner result tag`;
     `c:num#A list->A`] LH_GEN_DECODED) THEN
  ASM_SIMP_TAC[LH_TARGETS; LH_DIRECT_REALIZE] THEN MESON_TAC[]);;

(* Read lists of actual fields and their terminal index together. *)
let LH_PRIOR_FIELDS = prove
 (`!zs k:num->A->bool w r d bs w' r' u f:(num->A)->B g ys.
    lh_parallel k w r d zs w' r' u bs f g ==>
      ((?e. lh_walk_fields k w r d zs ys e) <=> (?e. lh_walk_fields k w' r' u bs ys e))`,
  MESON_TAC[LH_PARALLEL_WALK]);;

let LH_CURRIED_NODE = new_recursive_definition list_RECURSION
 `(!k:num->A->bool w r d xs:A list js:(num->A)->B label:B->A.
     lh_curried_node k w r d [] xs js label = lh_node k (label (js d)) xs) /\
  (!k w r d z zs xs js label.
     lh_curried_node k w r d (CONS z zs) xs js label =
       lh_lam k (lh_eval k w r d (@a. z = lh_assume a))
         (\x. lh_curried_node k w r (lh_push x d) zs (APPEND xs [x]) js label))`;;

let LH_RESTORE_CONSTRUCTOR = prove
 (`!zs k:num->A->bool w r d bs w' r' u f:(num->A)->B g l l' xs.
    lh_parallel k w r d zs w' r' u bs f g /\
    (!ys e. lh_walk_fields k w r d zs ys e ==> l (f e) = l' (f e))
    ==> lh_curried_node k w r d zs xs f l = lh_curried_node k w' r' u bs xs g l'`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PARALLEL] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_CURRIED_NODE] THEN ASM_MESON_TAC[LH_WALK_FIELDS];
    ASM_REWRITE_TAC[LH_CURRIED_NODE; LH_ENTRY_INJ; MESON[SELECT_REFL] `!x:A. (@y. x = y) = x`] THEN
    MATCH_MP_TAC LH_LAM_CONG THEN CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (x:A) ys`;`e:num->A`]) THEN
    ASM_REWRITE_TAC[LH_WALK_FIELDS; CONS_11; LH_ENTRY_INJ] THEN ASM_MESON_TAC[]]);;

let LH_COPIED_ROW = prove
 (`!zs k:num->A->bool w exp m r cap q fs ps h g c u i js ss slots ts d j x b ys
     w' r' d' prior f:(num->A)->B l.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u i js zs ss slots ts /\
    lh_wired k (lh_eval k w r) (d o u) slots j x b /\
    lh_aligned k w r m fs ps (LENGTH g) d (d o u) slots j x b /\
    lh_parallel k w' r' d' prior w r d zs f l
    ==> (lh_actual_fields k (lh_eval k w r) (d o u) slots j x b ys <=>
         lh_match_given k slots x ys /\ ?e. lh_walk_fields k w' r' d' prior ys e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`prior:lh_entry list`;`k:num->A->bool`;`w':lh_symbol->A list->A`;
    `r':num->num`;`d':num->A`;`zs:lh_entry list`;`w:lh_symbol->A list->A`;`r:num->num`;
    `d:num->A`;`f:(num->A)->B`;`l:(num->A)->B`;`ys:A list`] LH_PRIOR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[LH_WRITTEN_ROW]);;

(* Recover a compact witness from a legal written row, even when an
   ordinary field of the old row is now a recursive function field. *)
let LH_WRITTEN_CHOICES = prove
 (`!zs k:num->A->bool w exp m r cap q fs ps h g c u i js ss slots ts d ys e.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u i js zs ss slots ts /\
    lh_walk_fields k w r d zs ys e
    ==> lh_field_tuple k slots ys IN lh_choices k (lh_eval k w r) (d o u) slots /\
        lh_valid k (lh_field_tuple k slots ys) /\
        lh_match_given k slots (lh_field_tuple k slots ys) ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE; LH_WALK_FIELDS] THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_FIELD_TUPLE; LH_CHOICES; LH_MATCH_GIVEN;
      IN_SING; LH_TUPLE_VALID; ALL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)))) THEN
  ASM_REWRITE_TAC[LH_ENTRY_INJ; LH_FIELD_TUPLE; LH_SLOT_CASE; LH_CHOICES; LH_MATCH_GIVEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':lh_term` (X_CHOOSE_THEN `x:A`
    (X_CHOOSE_THEN `xs:A list` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))))) THEN
  SUBST_ALL_TAC(SYM(ASSUME `a:lh_term = a'`)) THEN REWRITE_TAC[HD; TL; NOT_CONS_NIL] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`q:lh_goal->bool`;
      `fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`lh_ext g a`;`lh_ext c b`;
      `lh_rup u`;`i:num`;`js:lh_term list`;`rest:lh_shape list`;`tail:lh_slot list`;
      `ts:lh_term list`;`lh_push (x:A) d`;`xs:A list`;`e:num->A`]) THEN
    ASM_REWRITE_TAC[LH_FITS_EXT; LH_TRACE_PUSH] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `lh_valid (k:num->A->bool) x /\
       x IN lh_el k (lh_eval k w r ((d:num->A) o u) b)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DOMAIN_VALUE; LH_VISIBLE; LH_ELEMENT_VALID];
      ASM_SIMP_TAC[LH_PAIR_VALID; LH_UNPAIR_PAIR; LH_IN_SIGMA] THEN ASM_MESON_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`q:lh_goal->bool`;
      `fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`lh_ext g a`;`c:lh_entry list`;
      `SUC o (u:num->num)`;`i:num`;`js:lh_term list`;`rest:lh_shape list`;`tail:lh_slot list`;
      `ts:lh_term list`;`lh_push (x:A) d`;`xs:A list`;`e:num->A`]) THEN
    ASM_REWRITE_TAC[LH_FITS_EXT; LH_PUSH_OMIT]]);;

(* Reindex an earlier cases law on written constructors. No compact
   shape or child function of the earlier block has to survive. *)
let LH_PRIOR_PRESENTATION = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag D C c t prior.
    lh_direct_ready k h v d b tab cs rows /\
    (!q z. D q /\ C q ==> (z IN lh_el k (c q) <=>
      ?j ys. j IN cs /\ prior q j ys /\
        z = lh_node k (lh_tuple k [b (FST q);lh_series k (\n. t n q);lh_nat k (tag j)]) ys)) /\
    (!q j ys. D q /\ C q /\ j IN cs /\ prior q j ys ==>
      lh_field_tuple k (rows j) ys IN lh_choices k v d (rows j) /\
      lh_match_given k (rows j) (lh_field_tuple k (rows j) ys) ys /\
      q = lh_index_at v (lh_extend_tuple k d (lh_field_tuple k (rows j) ys)) (owner j) (result j)) /\
    (!s ys. s IN lh_shape_set k v d cs rows /\ D (lh_shape_index k v d owner result s) /\
           C (lh_shape_index k v d owner result s) ==>
       (lh_row_fields k v d rows c s ys <=>
        lh_match_given k (rows (lh_row_number k s)) (SND (lh_unpair k s)) ys /\
        prior (lh_shape_index k v d owner result s) (lh_row_number k s) ys))
    ==> ?fields. lh_prior_rows k v d b cs rows owner result tag D C c t fields`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `\s:A ys:A list.
     lh_match_given k (rows (lh_row_number k s)) (SND (lh_unpair k s)) ys /\
     (prior:num#A list->num->A list->bool) (lh_shape_index k v d owner result s)
        (lh_row_number k s) ys` THEN
  REWRITE_TAC[LH_PRIOR_ROWS] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LH_FROM_ROWS] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `ys:A list` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `lh_field_tuple k (rows (j:num)) ys IN lh_choices (k:num->A->bool) v d (rows j) /\
      lh_match_given k (rows j) (lh_field_tuple k (rows j) ys) ys /\
      q = lh_index_at v (lh_extend_tuple k d (lh_field_tuple k (rows j) ys)) (owner j) (result j)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`lh_pair (k:num->A->bool) (lh_nat k j) (lh_field_tuple k (rows j) ys)`;
      `ys:A list`] THEN
    SUBGOAL_THEN `oc_sizes (k:num->A->bool) /\ lh_valid k (lh_field_tuple k (rows (j:num)) ys)`
      STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DIRECT_READY; LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LH_SHAPE_SET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      REWRITE_TAC[LH_SHAPE_INDEX; LET_DEF; LET_END_DEF] THEN
      ASM_SIMP_TAC[LH_NUMBERED_PAIR] THEN ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `ys:A list` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`lh_row_number (k:num->A->bool) s`;`ys:A list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_DIRECT_READY; LH_SHAPE_LAYOUT]]);;
