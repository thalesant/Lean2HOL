(* Use the full-context comparisons only in a realization of exp, which
   includes the temporary headers. The predecessor judgments remain
   parameters here. No assumption about the recursor equations is used. *)

let LH_DOMAIN_VALUE = prove
 (`!k:num->A->bool w exp m r cap q h g c u a b d.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
    lh_compact_domain (lh_derives exp m r cap) q r cap h g c u a b
    ==> lh_eval k w r d a = lh_eval k w r (d o u) b /\
        lh_visible k cap (lh_eval k w r d a)`,
  REWRITE_TAC[LH_COMPACT_DOMAIN] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_holds (k:num->A->bool) w r g a (lh_rename u b) (lh_sort_tm u')` MP_TAC THENL
   [ASM_MESON_TAC[LH_RELATIVE]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_HOLDS; LH_SAT; LH_EVAL_RENAME; LH_EVAL; LH_EL_POINTS; LH_VISIBLE] THEN
  ASM_MESON_TAC[]);;

let LH_TRACE_INDICES = prove
 (`!es k:num->A->bool w exp m r cap q g c u xs ys js ts d.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
    lh_arg_trace (lh_derives exp m r cap) q g c u xs ys es js ts
    ==> MAP (lh_eval k w r d) js = MAP (lh_eval k w r (d o u)) ts`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ARG_TRACE] THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MAP]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MAP; CONS_11] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM LH_EVAL_RENAME] THEN ASM_MESON_TAC[LH_RELATIVE; LH_AT_VALUE];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let LH_TRACE_PUSH = prove
 (`!d:num->A x u. lh_push x d o lh_rup u = lh_push x (d o u)`,
  REWRITE_TAC[LH_NUM_EXT; LH_RUP; o_THM; LH_PUSH]);;

let LH_HEADER_AT = new_definition
 `lh_header_at (k:num->A->bool) w r m fs ps n i d e ts =
    lh_run_args k (w (lh_global (lh_name (EL i fs))
       (MAP (lh_leval r) (lh_formals m))) [])
       (APPEND (MAP (lh_eval k w r d) (lh_vars (LENGTH (ps:lh_entry list)) (n - LENGTH ps)))
               (MAP (lh_eval k w r e) ts))`;;

let LH_ENDPOINT_VALUE = prove
 (`!k:num->A->bool w exp m r cap q fs ps g c u i js a ts d.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
    lh_endpoint_trace exp m r cap (lh_derives exp m r cap) q fs ps g c u i js a ts
    ==> lh_eval k w r d a = lh_header_at k w r m fs ps (LENGTH g) i d (d o u) ts`,
  REWRITE_TAC[LH_ENDPOINT_TRACE; LH_ENDPOINT; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_RUN_CALL; MAP_APPEND; LH_HEADER_AT] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[LH_TRACE_INDICES]);;

let LH_TRACE_PRODUCT = prove
 (`!bs k:num->A->bool w exp m r cap q fs ps h g c u a i js ds ts d b.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r g d /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) q fs ps h g c u a bs i js ds ts /\
    (!xs. ALL (lh_valid k) xs /\
           lh_tuple k xs IN lh_samples k (lh_eval k w r) (d o u) ds ==>
     b (lh_tuple k xs) =
       lh_header_at k w r m fs ps (LENGTH g + LENGTH xs) i
         (lh_extend_tuple k d (lh_tuple k xs))
         (lh_extend_tuple k (d o u) (lh_tuple k xs)) ts)
    ==> lh_eval k w r d a = lh_input_product k (lh_eval k w r) (d o u) ds b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `[]:A list`) THEN
    ASM_SIMP_TAC[LH_EXTEND_TUPLE; LH_UNTUPLE_TUPLE; ALL; REVERSE; ITLIST; LENGTH;
                 ADD_CLAUSES; LH_INPUT_PRODUCT; LH_SAMPLES; IN_SING] THEN
    ASM_MESON_TAC[LH_PATH_SOUND; LH_AT_VALUE; LH_ENDPOINT_VALUE];
    SUBGOAL_THEN
     `lh_eval (k:num->A->bool) w r d a = lh_eval k w r d (lh_pi_tm b' c')`
      SUBST1_TAC THENL [ASM_MESON_TAC[LH_PATH_SOUND; LH_AT_VALUE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[LH_EVAL; LH_INPUT_PRODUCT] THEN MATCH_MP_TAC LH_PI_CONG THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LH_DOMAIN_VALUE]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`q:lh_goal->bool`;
      `fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`lh_ext g b'`;`lh_ext c d'`;
      `lh_rup u`;`c':lh_term`;`i:num`;`js:lh_term list`;`rest:lh_term list`;`ts:lh_term list`;
      `lh_push (x:A) d`;`(b:A->A) o lh_pair k x`]) THEN
    ASM_REWRITE_TAC[LH_FITS_EXT; LH_TRACE_PUSH] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `xs:A list` THEN STRIP_TAC THEN
    SUBGOAL_THEN `lh_valid (k:num->A->bool) x` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_DOMAIN_VALUE; LH_VISIBLE; LH_ELEMENT_VALID]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `CONS (x:A) xs`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL; LH_SAMPLES; LH_IN_SIGMA; LH_TUPLE] THEN
      MAP_EVERY EXISTS_TAC [`x:A`;`lh_tuple k (xs:A list)`] THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[LH_DOMAIN_VALUE]; ALL_TAC] THEN
    ASM_SIMP_TAC[LH_TRACE_PUSH; o_THM; LENGTH; ALL; LH_EXTEND_TUPLE_CONS;
                 LH_EXT; LENGTH_APPEND; ADD_CLAUSES] THEN REWRITE_TAC[LH_TUPLE]]);;

(* Predicates need no bound at the result height. The ambient cap suffices
   for decoding finite input tuples and for typing products into Prop. *)
let LH_U4_CAP = prove
 (`!k:num->A->bool w e m r cap p h g c u a b d.
     oc_sizes k /\ lh_realization k w e m r cap /\
     lh_compact_domain p (lh_derives e m r cap) r cap h g c u a b /\
     lh_fits k w r c d
     ==> lh_visible k (SUC cap) (lh_eval k w r d b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_COMPACT_DOMAIN; LH_HAS; LH_VISIBLE] THEN
  STRIP_TAC THEN EXISTS_TAC `lh_leval r u'` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `lh_holds (k:num->A->bool) w r c b b (lh_sort_tm u')` MP_TAC THENL
   [ASM_MESON_TAC[LH_RELATIVE];
    ASM_SIMP_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_EL_POINTS] THEN ASM_MESON_TAC[]]);;

let LH_INPUT_CAP = prove
 (`!bs k:num->A->bool w e e' m r cap p fs ps h g c u a i js ds ts d.
     oc_sizes k /\ lh_realization k w e m r cap /\
     lh_input_trace e' m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts /\
     lh_fits k w r c d
     ==> lh_bounded k (lh_eval k w r) (SUC cap) d ds`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LH_INPUT_TRACE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_BOUNDED] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_U4_CAP]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[LH_U4_PUSH]);;

let LH_FIELD_CAP = prove
 (`!zs k:num->A->bool w e e' m r cap p fs ps h g c u i js ss slots ts d.
     oc_sizes k /\ lh_realization k w e m r cap /\
     lh_field_trace e' m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss slots ts /\
     lh_fits k w r c d
     ==> lh_layout k (lh_eval k w r) (SUC cap) d slots`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LH_FIELD_TRACE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_LAYOUT; LH_SLOT_CASE] THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LH_U4_CAP]; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[LH_U4_PUSH];
    CONJ_TAC THENL
     [ASM_MESON_TAC[LH_INPUT_CAP]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]]);;


let LH_LAYOUT_HEIGHT = new_definition
 `lh_layout_height r cap h = if lh_leval r h = 0 then SUC cap else lh_leval r h`;;

let LH_ORDERED_AT = prove
 (`!xs:A list ys:B list p. ALL2 p xs ys ==>
    LENGTH xs = LENGTH ys /\ (!j. j < LENGTH xs ==> p (EL j xs) (EL j ys))`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN SPEC_TAC(`ys:B list`,`ys:B list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; LENGTH; NOT_CONS_NIL; CONJUNCT1 LT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; GEN_REWRITE_TAC I [LH_FORALL_INDEX] THEN
    REWRITE_TAC[LT_SUC; LT_0; EL; HD; TL] THEN ASM_MESON_TAC[]]);;

let LH_ORDERED_ROWS = prove
 (`!k:num->A->bool w e exp m r cap fs ps h vs.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_positive e exp m r cap fs ps h vs
    ==> ?pick. !i j. i < LENGTH fs /\ j < LENGTH (lh_ctors (EL i fs)) ==>
        let a = EL j (lh_ctors (EL i fs)) in
        lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
          fs ps h ps ps I i (lh_results a) (lh_fields a) (EL j (lh_shapes (EL i vs)))
          (FST (pick i j)) (SND (pick i j)) /\
        (!d. lh_fits k w r ps d ==>
          lh_layout k (lh_eval k w r) (lh_layout_height r cap h) d (FST (pick i j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `!i. i < LENGTH fs ==>
       ALL2 (\c ss. ?slots ts.
          lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
            fs ps h ps ps I i (lh_results c) (lh_fields c) ss slots ts /\
          (!d. lh_fits (k:num->A->bool) w r ps d ==>
              lh_layout k (lh_eval k w r) (lh_layout_height r cap h) d slots))
         (lh_ctors (EL i fs)) (lh_shapes (EL i vs))` MP_TAC THENL
   [REWRITE_TAC[LH_LAYOUT_HEIGHT] THEN COND_CASES_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LH_POSITIVE; LH_FIELD_RECOVER]) THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_ALL2 THEN BETA_TAC THEN
      REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`slots:lh_slot list`;`ts:lh_term list`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_FIELD_CAP];
      MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
        `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
        `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`] LH_BLOCK_LAYOUT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_TAC] THEN
  REWRITE_TAC[GSYM SKOLEM_THM; EXISTS_PAIR_THM; RIGHT_EXISTS_IMP_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_ORDERED_AT) THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

let LH_ORDERED_TABLE = new_definition
 `lh_ordered_table (fs:lh_family list) (slots:num->num->lh_slot list) i =
    if i < LENGTH fs then list_of_seq (slots i) (LENGTH (lh_ctors (EL i fs))) else []`;;

let LH_ORDERED_PRESENTS = prove
 (`!k:num->A->bool h v d b fs slots.
    (!i. b i IN lh_stage k h) /\
    (!i j. i < LENGTH fs /\ j < LENGTH (lh_ctors (EL i fs)) ==>
           lh_layout k v h d (slots i j))
    ==> lh_presents k h v d b (lh_ordered_table fs slots)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_PRESENTS; LH_ORDERED_TABLE] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  REWRITE_TAC[GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ]);;

let LH_DIRECT_CONNECTED = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag desc.
    lh_direct_ready k h v d b tab cs rows /\ (!q. desc q IN lh_stage k h)
    ==> lh_connected k v d cs rows owner result
          (lh_direct_node k h v d b tab rows owner result tag)
          (lh_direct_header k h v d b tab cs rows owner result tag desc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_CONNECT THEN
  MAP_EVERY EXISTS_TAC [`h:num`;`h:num`] THEN
  REWRITE_TAC[GSYM LH_DIRECT_RULES; LE_REFL] THEN
  ASM_MESON_TAC[LH_DIRECT_READY; LH_DIRECT_REALIZE]);;

let LH_PRED_CONNECTED = prove
 (`!k:num->A->bool v d cs rows owner result i.
    oc_sizes k /\ 0 < i /\ (!j. j IN cs ==> lh_layout k v i d (rows j))
    ==> lh_connected k v d cs rows owner result (\s f. lh_star k)
          (lh_pred_header k v d cs rows owner result)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_CONNECT THEN MAP_EVERY EXISTS_TAC [`i:num`;`0`] THEN
  ASM_SIMP_TAC[GSYM LH_PRED_RULES; LH_PRED_REALIZE]);;

let LH_DIRECT_CASES = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag q z.
    z IN lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q <=>
    ?s f. lh_applicable (lh_direct_rules k h v d b tab cs rows owner result tag) (s,f) /\
          q = lh_shape_index k v d owner result s /\
          z = lh_node k (lh_tuple k [b (FST q);lh_sequence k h v d b tab q;
                                    lh_nat k (tag (lh_row_number k s))])
                        (lh_stored k v d rows s f F)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_DIRECT_RULES; LH_COMPACT_APPLICABLE] THEN
  GEN_REWRITE_TAC LAND_CONV [LH_COMPACT_CASES] THEN
  REWRITE_TAC[LH_DIRECT_NODE; LH_KIND_PAIR; APPEND] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN MESON_TAC[]);;

let LH_COMPACT_INDUCTION = prove
 (`!k:num->A->bool v d cs rows owner result n p.
    (!s f. lh_applicable (lh_compact_rules k v d cs rows owner result n) (s,f) /\
           (!x. x IN lh_shape_ports k v d rows s ==> p (lh_shape_target k v d rows s x) (f x))
           ==> p (lh_shape_index k v d owner result s) (n s f))
    ==> !q z. z IN lh_fiber (lh_compact_rules k v d cs rows owner result n) q ==> p q z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_COMPACT_APPLICABLE; LH_COMPACT_RULES; CONJ_ASSOC] THEN
  DISCH_TAC THEN MATCH_MP_TAC LH_SHAPE_INDUCTION THEN ASM_REWRITE_TAC[CONJ_ASSOC]);;

let LH_COMPLETE_PEER = prove
 (`!k:num->A->bool v d es b f xs.
    oc_sizes k /\ lh_input_types k v d es b /\
    (!t. t IN lh_samples k v d es ==> f t IN lh_el k (b t)) /\
    lh_tuple k xs IN lh_samples k v d es /\ LENGTH xs = LENGTH es /\ ALL (lh_valid k) xs
    ==> lh_run_args k (lh_curry_inputs k v d es f) xs = f (lh_tuple k xs)`,
  SUBGOAL_THEN
    `!xs k:num->A->bool es z. oc_sizes k /\ ALL (lh_valid k) xs /\ LENGTH xs = LENGTH es
      ==> lh_read_inputs k es z (lh_tuple k xs) = lh_run_args k z xs` MP_TAC THENL
   [LIST_INDUCT_TAC THEN GEN_TAC THEN GEN_TAC THEN
    SPEC_TAC(`es:lh_term list`,`es:lh_term list`) THEN LIST_INDUCT_TAC THEN
    SIMP_TAC[LENGTH; NOT_SUC; SUC_INJ; LH_READ_INPUTS; LH_RUN_ARGS; ALL;
             LH_TUPLE; LH_UNPAIR_PAIR; LH_TUPLE_VALID] THEN ASM_SIMP_TAC[];
    MESON_TAC[LH_INPUT_BETA]]);;
