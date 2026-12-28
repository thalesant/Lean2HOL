(* v is predecessor evaluation with the interpretation and levels fixed.
   d gives the parameters and the preceding ordinary fields. *)
let LH_BOUNDED = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A h d. lh_bounded k v h d [] <=> T) /\
  (!k v h d a es. lh_bounded k v h d (CONS a es) <=>
     lh_visible k h (v d a) /\
     (!x. x IN lh_el k (v d a) ==> lh_bounded k v h (lh_push x d) es))`;;

let LH_SLOT_CASE = new_recursive_definition LH_SLOT_RECURSION
 `(!f:lh_term->B g a. lh_slot_case f g (lh_given a) = f a) /\
  (!f g i es ts. lh_slot_case f g (lh_branch i es ts) = g i es ts)`;;

let LH_LAYOUT = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A h d. lh_layout k v h d [] <=> T) /\
  (!k v h d z zs. lh_layout k v h d (CONS z zs) <=>
     lh_slot_case
      (\a. lh_visible k h (v d a) /\
           (!x. x IN lh_el k (v d a) ==> lh_layout k v h (lh_push x d) zs))
      (\i es ts. lh_bounded k v h d es /\ lh_layout k v h d zs) z)`;;

let LH_U4_VISIBLE = prove
 (`!k:num->A->bool w e m r cap p h g c u a b d.
     oc_sizes k /\ lh_realization k w e m r cap /\ 0 < lh_leval r h /\
     lh_compact_domain p (lh_derives e m r cap) r cap h g c u a b /\
     lh_fits k w r c d
     ==> lh_visible k (lh_leval r h) (lh_eval k w r d b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_COMPACT_DOMAIN; LH_HAS; LH_VISIBLE] THEN
  STRIP_TAC THEN EXISTS_TAC `lh_leval r u'` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `lh_holds (k:num->A->bool) w r c b b (lh_sort_tm u')` MP_TAC THENL
   [ASM_MESON_TAC[LH_RELATIVE];
    ASM_SIMP_TAC[LH_HOLDS; LH_SAT; LH_EVAL; LH_EL_POINTS] THEN ASM_MESON_TAC[]]);;

let LH_U4_PUSH = prove
 (`!k:num->A->bool w r c d b x.
     lh_fits k w r c d /\ x IN lh_el k (lh_eval k w r d b)
     ==> lh_fits k w r (lh_ext c b) (lh_push x d)`,
  REWRITE_TAC[LH_EXT; LH_FITS_SNOC; LH_ENTRY_SAT]);;

let LH_INPUT_BOUNDS = prove
 (`!bs k:num->A->bool w e e' m r cap p fs ps h g c u a i js ds ts d.
     oc_sizes k /\ lh_realization k w e m r cap /\ 0 < lh_leval r h /\
     lh_input_trace e' m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts /\
     lh_fits k w r c d
     ==> lh_bounded k (lh_eval k w r) (lh_leval r h) d ds`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LH_INPUT_TRACE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_BOUNDED] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_U4_VISIBLE]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[LH_U4_PUSH]);;

let LH_FIELD_BOUNDS = prove
 (`!zs k:num->A->bool w e e' m r cap p fs ps h g c u i js ss slots ts d.
     oc_sizes k /\ lh_realization k w e m r cap /\ 0 < lh_leval r h /\
     lh_field_trace e' m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss slots ts /\
     lh_fits k w r c d
     ==> lh_layout k (lh_eval k w r) (lh_leval r h) d slots`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LH_FIELD_TRACE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_LAYOUT; LH_SLOT_CASE] THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LH_U4_VISIBLE]; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[LH_U4_PUSH];
    CONJ_TAC THENL
     [ASM_MESON_TAC[LH_INPUT_BOUNDS]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]]);;

let LH_U4_RECOVER = prove
 (`!k:num->A->bool w e e' m r cap p fs ps h g c u i js zs ss.
    oc_sizes k /\ lh_realization k w e m r cap /\ 0 < lh_leval r h /\
    lh_pos_fields e' m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss
    ==> ?slots ts.
          lh_field_trace e' m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss slots ts /\
          (!d. lh_fits k w r c d
               ==> lh_layout k (lh_eval k w r) (lh_leval r h) d slots)`,
  REWRITE_TAC[LH_FIELD_RECOVER] THEN MESON_TAC[LH_FIELD_BOUNDS]);;

(* Coded dependent tuples. Empty telescope and empty domain differ. *)
let LH_SAMPLES = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d. lh_samples k v d [] = {lh_tuple k []}) /\
  (!k v d a es. lh_samples k v d (CONS a es) =
     lh_sigma k (lh_el k (v d a)) (\x. lh_samples k v (lh_push x d) es))`;;

let LH_NO_SAMPLE = prove
 (`!k:num->A->bool v d a es.
   lh_samples k v d (CONS a es) = {} <=>
   !x. x IN lh_el k (v d a) ==> lh_samples k v (lh_push x d) es = {}`,
  REWRITE_TAC[LH_SAMPLES; EXTENSION; LH_IN_SIGMA; NOT_IN_EMPTY] THEN MESON_TAC[]);;

let LH_ONE_TUPLE = prove
 (`!k:num->A->bool h.
    oc_sizes k /\ 0 < h ==> lh_small k h {lh_tuple k []}`,
  SIMP_TAC[LH_FINITE_SMALL; FINITE_SING; SING_SUBSET; LH_TUPLE_STAGE; ALL]);;

let LH_SAMPLES_SMALL = prove
 (`!es k:num->A->bool v h d.
    oc_sizes k /\ 0 < h /\ lh_bounded k v h d es ==> lh_small k h (lh_samples k v d es)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LH_BOUNDED; LH_SAMPLES] THEN
  STRIP_TAC THENL
   [ASM_SIMP_TAC[LH_ONE_TUPLE];
    MATCH_MP_TAC LH_SIGMA_SMALL THEN ASM_SIMP_TAC[LH_VISIBLE_SIZE]]);;

let LH_CHOICES = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d. lh_choices k v d [] = {lh_tuple k []}) /\
  (!k v d z zs. lh_choices k v d (CONS z zs) =
     lh_slot_case
       (\a. lh_sigma k (lh_el k (v d a)) (\x. lh_choices k v (lh_push x d) zs))
       (\i es ts. lh_choices k v d zs) z)`;;

(* Tag by field number. Two fields with the same target keep distinct
   positions. Only ordinary fields extend the compact assignment. *)
let LH_PORTS = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d j x:A. lh_ports k v d [] j x = {}) /\
  (!k v d z zs j x. lh_ports k v d (CONS z zs) j x =
     lh_slot_case
       (\a. lh_ports k v (lh_push (FST (lh_unpair k x)) d) zs (SUC j) (SND (lh_unpair k x)))
       (\i es ts. IMAGE (lh_pair k (lh_nat k j)) (lh_samples k v d es) UNION
                  lh_ports k v d zs (SUC j) x) z)`;;

let LH_CHOICES_SMALL = prove
 (`!zs k:num->A->bool v h d.
    oc_sizes k /\ 0 < h /\ lh_layout k v h d zs ==> lh_small k h (lh_choices k v d zs)`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[LH_CHOICES; LH_ONE_TUPLE];
    SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
    REWRITE_TAC[LH_LAYOUT; LH_CHOICES; LH_SLOT_CASE] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC LH_SIGMA_SMALL THEN ASM_SIMP_TAC[LH_VISIBLE_SIZE];
      ASM_MESON_TAC[]]]);;

let LH_PORTS_SMALL = prove
 (`!zs k:num->A->bool v h d j x.
    oc_sizes k /\ 0 < h /\ lh_layout k v h d zs /\ x IN lh_choices k v d zs
    ==> lh_small k h (lh_ports k v d zs j x)`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[LH_PORTS; LH_EMPTY_SMALL]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_LAYOUT; LH_CHOICES; LH_SLOT_CASE; LH_PORTS; LH_IN_SIGMA] THEN
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `lh_valid (k:num->A->bool) x' /\ lh_valid k y` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_VISIBLE_SIZE; LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID];
      ASM_SIMP_TAC[LH_UNPAIR_PAIR]];
    MATCH_MP_TAC LH_UNION_SMALL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC LH_MAP_SMALL THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LH_SAMPLES_SMALL];
      ASM_MESON_TAC[LH_PAIR_STAGE; LH_NAT_STAGE; LH_SMALL_IN; LH_SAMPLES_SMALL]]]);;

let LH_ROW_NUMBER = new_definition
 `lh_row_number (k:num->A->bool) s = @j. FST (lh_unpair k s) = lh_nat k j`;;

let LH_NUMBERED_PAIR = prove
 (`!k:num->A->bool j x. oc_sizes k /\ lh_valid k x ==>
    lh_row_number k (lh_pair k (lh_nat k j) x) = j /\
    SND (lh_unpair k (lh_pair k (lh_nat k j) x)) = x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_ROW_NUMBER; LH_UNPAIR_PAIR; LH_NAT_VALID] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SIMP_TAC[LH_NAT_EQ] THEN MESON_TAC[]);;

let LH_SHAPE_SET = new_definition
 `lh_shape_set (k:num->A->bool) v d cs rows =
    {s | ?j x. j IN cs /\ x IN lh_choices k v d (rows j) /\
               s = lh_pair k (lh_nat k j) x}`;;

let LH_SHAPE_PORTS = new_definition
 `lh_shape_ports (k:num->A->bool) v d rows s =
     lh_ports k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))`;;

let LH_SHAPE_SET_SMALL = prove
 (`!k:num->A->bool v h d cs rows.
     oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j))
     ==> lh_small k h (lh_shape_set k v d cs rows) /\
         (!s. s IN lh_shape_set k v d cs rows ==> lh_small k h (lh_shape_ports k v d rows s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_SUBSET_SMALL THEN
    EXISTS_TAC `lh_sigma (k:num->A->bool) (IMAGE (lh_nat k) cs)
      (\z. lh_choices k v d (rows (@j. z = lh_nat k j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LH_SIGMA_SMALL THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC LH_IMAGE_SMALL THEN ASM_SIMP_TAC[LH_NAT_STAGE] THEN
        TRANS_TAC CARD_LET_TRANS `(:num)` THEN ASM_SIMP_TAC[LH_NUM_LT; CARD_LE_SUBSET; SUBSET_UNIV];
        SUBGOAL_THEN `!j. (@i. lh_nat (k:num->A->bool) j = lh_nat k i) = j`
         (fun th -> ASM_SIMP_TAC[th; LH_CHOICES_SMALL]) THEN
        GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SIMP_TAC[LH_NAT_EQ] THEN MESON_TAC[]];
      REWRITE_TAC[SUBSET; LH_SHAPE_SET; IN_ELIM_THM; LH_IN_SIGMA] THEN REPEAT STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`lh_nat (k:num->A->bool) j`;`x':A`] THEN
      ASM_SIMP_TAC[IN_IMAGE; LH_NAT_EQ] THEN
      SUBGOAL_THEN `(@i. j = i) = (j:num)` SUBST1_TAC THENL
       [MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]; ASM_MESON_TAC[]]];
    REWRITE_TAC[LH_SHAPE_SET; LH_SHAPE_PORTS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `lh_valid (k:num->A->bool) x` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID];
      ASM_SIMP_TAC[LH_NUMBERED_PAIR; LH_PORTS_SMALL]]]);;

(* Tags select original row and field numbers. A target includes the
   component of the expanded block and the evaluated index tuple. *)
let LH_INDEX_AT = new_definition
 `lh_index_at (v:(num->A)->lh_term->A) d (i:num) ts = (i,MAP (v d) ts)`;;

let LH_EXTEND_TUPLE = new_definition
 `lh_extend_tuple (k:num->A->bool) d x =
    ITLIST lh_push (REVERSE (lh_untuple k x)) d`;;

let LH_EXTEND_TUPLE_CONS = prove
 (`!k:num->A->bool d x xs. oc_sizes k /\ lh_valid k x /\ ALL (lh_valid k) xs
    ==> lh_extend_tuple k d (lh_tuple k (CONS x xs)) =
        lh_extend_tuple k (lh_push x d) (lh_tuple k xs)`,
  SIMP_TAC[LH_EXTEND_TUPLE; LH_UNTUPLE_TUPLE; ALL; REVERSE; ITLIST_APPEND; ITLIST]);;

let LH_SHAPE_INDEX = new_definition
 `lh_shape_index (k:num->A->bool) v d owner result s =
     let j = lh_row_number k s in
     lh_index_at v (lh_extend_tuple k d (SND (lh_unpair k s))) (owner j) (result j)`;;

let LH_PORT_TARGET = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d j:num x:A y:A.
      lh_port_target k v d [] j x y = (0,[]:A list)) /\
  (!k v d z zs j x y. lh_port_target k v d (CONS z zs) j x y =
     lh_slot_case
       (\a. lh_port_target k v (lh_push (FST (lh_unpair k x)) d)
             zs (SUC j) (SND (lh_unpair k x)) y)
       (\i es ts. if lh_row_number k y = j then
           lh_index_at v (lh_extend_tuple k d (SND (lh_unpair k y))) i ts
         else lh_port_target k v d zs (SUC j) x y) z)`;;

let LH_SHAPE_TARGET = new_definition
 `lh_shape_target (k:num->A->bool) v d rows s =
    lh_port_target k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))`;;

let LH_BRANCH_TARGET = prove
 (`!k:num->A->bool v d i es ts zs j x y.
     oc_sizes k /\ lh_valid k y /\ y IN lh_samples k v d es
     ==> lh_pair k (lh_nat k j) y IN lh_ports k v d (CONS (lh_branch i es ts) zs) j x /\
         lh_port_target k v d (CONS (lh_branch i es ts) zs) j x (lh_pair k (lh_nat k j) y) =
         lh_index_at v (lh_extend_tuple k d y) i ts`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_PORTS; LH_PORT_TARGET; LH_SLOT_CASE;
    LH_NUMBERED_PAIR; IN_UNION; IN_IMAGE] THEN ASM_MESON_TAC[]);;

let LH_DIRECT_PORT = prove
 (`!k:num->A->bool v d i ts j x.
     lh_ports k v d [lh_branch i [] ts] j x = {lh_pair k (lh_nat k j) (lh_tuple k [])}`,
  REWRITE_TAC[LH_PORTS; LH_SLOT_CASE; LH_SAMPLES; IMAGE_CLAUSES; UNION_EMPTY]);;

let LH_EMPTY_PORTS = prove
 (`!k:num->A->bool v d i ts j x a es.
    lh_el k (v d a) = {} ==> lh_ports k v d [lh_branch i (CONS a es) ts] j x = {}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_PORTS; LH_SLOT_CASE; UNION_EMPTY; IMAGE_EQ_EMPTY] THEN
  ASM_REWRITE_TAC[LH_NO_SAMPLE; NOT_IN_EMPTY]);;

let LH_COMPACT_RULES = new_definition
 `lh_compact_rules (k:num->A->bool) v d cs rows owner result n =
    lh_shape_rules (lh_shape_set k v d cs rows) (lh_shape_ports k v d rows)
      (lh_shape_index k v d owner result) (lh_shape_target k v d rows) n`;;

let LH_COMPACT_BOUND = prove
 (`!k:num->A->bool v h d cs rows owner result n u.
    oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    (!s f g. s IN lh_shape_set k v d cs rows /\
              (!x. x IN lh_shape_ports k v d rows s ==> f x = g x)
              ==> n s f = n s g) /\
    (!s f. s IN lh_shape_set k v d cs rows /\
            (!x. x IN lh_shape_ports k v d rows s ==> f x IN lh_stage k h)
            ==> n s f IN lh_stage k h)
    ==> lh_small k h (lh_fiber (lh_compact_rules k v d cs rows owner result n) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_COMPACT_RULES] THEN
  MATCH_MP_TAC LH_SHAPE_BOUND THEN ASM_REWRITE_TAC[LH_SHAPE_BOUNDS] THEN
  ASM_MESON_TAC[LH_SHAPE_SET_SMALL]);;

(* Evaluate the retained index arguments in the predecessor. Each
   classifier is opened at the previously evaluated arguments. *)
let LH_INDEX_SPINE = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d xs.
    lh_index_spine k v d [] xs <=> xs = []) /\
  (!k v d e es xs. lh_index_spine k v d (CONS e es) xs <=>
     ?a x rest. e = lh_assume a /\ xs = CONS x rest /\ x IN lh_el k (v d a) /\
                lh_index_spine k v (lh_push x d) es rest)`;;

let LH_OPEN_ENV = prove
 (`!k:num->A->bool w r d ys b.
    lh_eval k w r d o lh_feed lh_var (APPEND ys [b]) =
    lh_push (lh_eval k w r d b) (lh_eval k w r d o lh_feed lh_var ys)`,
  REWRITE_TAC[LH_FEED_APPEND; LH_FEED; FUN_EQ_THM; o_THM; LH_PUSH] THEN
  REPLICATE_TAC 6 GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LH_PUSH; o_THM]);;

let LH_ARG_SOUND = prove
 (`!es k:num->A->bool w e m r cap p g c u xs ys js ts d.
     oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r c d /\
     lh_arg_trace p (lh_derives e m r cap) g c u xs ys es js ts
     ==> lh_index_spine k (lh_eval k w r) (lh_eval k w r d o lh_feed lh_var ys)
                       es (MAP (lh_eval k w r d) ts)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LH_ARG_TRACE; LH_HAS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_INDEX_SPINE; MAP] THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`; `lh_eval (k:num->A->bool) w r d b`;
                       `MAP (lh_eval (k:num->A->bool) w r d) tail`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `lh_holds (k:num->A->bool) w r c b b (lh_open_many ys a)` MP_TAC THENL
     [ASM_MESON_TAC[LH_RELATIVE];
      ASM_MESON_TAC[LH_AT_VALUE; LH_OPEN_MANY; LH_EVAL_SUB]];
    REWRITE_TAC[GSYM LH_OPEN_ENV] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[]]);;

let LH_BLOCK_LAYOUT = prove
 (`!k:num->A->bool w e exp m r cap fs ps h vs.
     oc_sizes k /\ lh_realization k w e m r cap /\ 0 < lh_leval r h /\
     lh_positive e exp m r cap fs ps h vs
     ==> !i. i < LENGTH fs ==>
       ALL2 (\c ss. ?slots ts.
          lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
            fs ps h ps ps I i (lh_results c) (lh_fields c) ss slots ts /\
          (!d. lh_fits k w r ps d ==> lh_layout k (lh_eval k w r) (lh_leval r h) d slots))
          (lh_ctors (EL i fs)) (lh_shapes (EL i vs))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_POSITIVE] THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_ALL2 THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_U4_RECOVER THEN ASM_REWRITE_TAC[]);;
