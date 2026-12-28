(* A false flag retains ordinary fields. A true flag gives just the
   hypotheses, in the same order as the recursive fields. *)
let LH_ASSEMBLE = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d j:num x:A f:A->A p:bool.
      lh_assemble k v d [] j x f p = ([]:A list)) /\
  (!k v d z zs j x f p. lh_assemble k v d (CONS z zs) j x f p =
     lh_slot_case
       (\a. let y = FST (lh_unpair k x) in
            let ys = lh_assemble k v (lh_push y d) zs (SUC j) (SND (lh_unpair k x)) f p in
            if p then ys else CONS y ys)
       (\i es ts. CONS (lh_curry_inputs k v d es (f o lh_pair k (lh_nat k j)))
                       (lh_assemble k v d zs (SUC j) x f p)) z)`;;

let LH_ASSEMBLE_CONG = prove
 (`!zs k:num->A->bool v d j x f g p.
    (!y. y IN lh_ports k v d zs j x ==> f y = g y)
    ==> lh_assemble k v d zs j x f p = lh_assemble k v d zs j x g p`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_ASSEMBLE]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_ASSEMBLE; LH_PORTS; LH_SLOT_CASE; LET_DEF; LET_END_DEF;
    IN_UNION; IN_IMAGE; CONS_11] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[CONS_11] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    CONJ_TAC THENL
     [MATCH_MP_TAC LH_CURRY_CONG THEN REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]]);;

let LH_ASSEMBLE_STAGE = prove
 (`!zs k:num->A->bool v i d j x f p.
    oc_sizes k /\ 0 < i /\ lh_layout k v i d zs /\ x IN lh_choices k v d zs /\
    (!y. y IN lh_ports k v d zs j x ==> f y IN lh_stage k i)
    ==> ALL (\y. y IN lh_stage k i) (lh_assemble k v d zs j x f p)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_ASSEMBLE; ALL]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_ASSEMBLE; LH_PORTS; LH_LAYOUT; LH_CHOICES; LH_IN_SIGMA;
    LH_SLOT_CASE; LET_DEF; LET_END_DEF; ALL; IN_UNION; IN_IMAGE] THEN
  REPEAT STRIP_TAC THENL
   [POP_ASSUM MP_TAC THEN SUBGOAL_THEN `(x':A) IN lh_stage k i /\ lh_valid k x' /\ lh_valid k y`
     STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_VISIBLE_SIZE; LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID];
      ASM_SIMP_TAC[LH_UNPAIR_PAIR] THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[ALL]];
    MATCH_MP_TAC LH_CURRY_STAGE THEN ASM_REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let LH_SHAPE_LAYOUT = prove
 (`!k:num->A->bool v h d cs rows s.
    oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    s IN lh_shape_set k v d cs rows
    ==> lh_row_number k s IN cs /\
        SND (lh_unpair k s) IN lh_choices k v d (rows (lh_row_number k s))`,
  REWRITE_TAC[LH_SHAPE_SET; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) x` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID];
    ASM_SIMP_TAC[LH_NUMBERED_PAIR]]);;

let LH_STORED = new_definition
 `lh_stored (k:num->A->bool) v d rows s f p =
    lh_assemble k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s)) f p`;;

let LH_KIND_PAIR = new_definition
 `lh_kind_pair (k:num->A->bool) h v d b tab q =
    [b (FST q); lh_sequence k h v d b tab q]`;;

let LH_DIRECT_NODE = new_definition
 `lh_direct_node (k:num->A->bool) h v d b tab rows owner result tag s f =
    lh_node k (lh_tuple k (APPEND
      (lh_kind_pair k h v d b tab (lh_shape_index k v d owner result s))
      [lh_nat k (tag (lh_row_number k s))]))
      (lh_stored k v d rows s f F)`;;

let LH_KIND_STAGE = prove
 (`!k:num->A->bool h v d b tab q.
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab
    ==> ALL (\x. x IN lh_stage k h) (lh_kind_pair k h v d b tab q)`,
  REWRITE_TAC[LH_KIND_PAIR; ALL] THEN MESON_TAC[LH_PRESENTS; LH_SEQUENCE_PACK]);;

let LH_STORED_STAGE = prove
 (`!k:num->A->bool h v d cs rows s f p.
    oc_sizes k /\ 0 < h /\ (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    s IN lh_shape_set k v d cs rows /\
    (!x. x IN lh_shape_ports k v d rows s ==> f x IN lh_stage k h)
    ==> ALL (\x. x IN lh_stage k h) (lh_stored k v d rows s f p)`,
  REWRITE_TAC[LH_STORED; LH_SHAPE_PORTS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_ASSEMBLE_STAGE THEN ASM_MESON_TAC[LH_SHAPE_LAYOUT]);;

let LH_DIRECT_RULES = new_definition
 `lh_direct_rules (k:num->A->bool) h v d b tab cs rows owner result tag =
    lh_compact_rules k v d cs rows owner result
      (lh_direct_node k h v d b tab rows owner result tag)`;;

let LH_DIRECT_SMALL = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag q.
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
    (!j. j IN cs ==> lh_layout k v h d (rows j))
    ==> lh_small k h
         (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q)`,
  REWRITE_TAC[LH_DIRECT_RULES] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_COMPACT_BOUND THEN ASM_REWRITE_TAC[LH_DIRECT_NODE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_STORED; LH_SHAPE_PORTS] THEN REPEAT STRIP_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC LH_ASSEMBLE_CONG THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[LH_NODE] THEN
    MATCH_MP_TAC LH_TAG_STAGE THEN ASM_REWRITE_TAC[ALL] THEN
    CONJ_TAC THEN MATCH_MP_TAC (MATCH_MP (ISPECL [`k:num->A->bool`;`h:num`] LH_TUPLE_STAGE)
      (CONJ (ASSUME `oc_sizes (k:num->A->bool)`) (ASSUME `0 < h`)))
    THENL [ASM_SIMP_TAC[ALL_APPEND; ALL; LH_NAT_STAGE; LH_KIND_STAGE];
           ASM_MESON_TAC[LH_STORED_STAGE]]]);;

(* This interface works unchanged for constant (erased) conclusions. *)
let LH_SHAPE_APPLICABLE = prove
 (`!s:A->bool b i:A->I j n a f.
     lh_applicable (lh_shape_rules s b i j n) (a,f) <=>
     a IN s /\ (!x. x IN b a ==> f x IN lh_fiber (lh_shape_rules s b i j n) (j a x))`,
  REWRITE_TAC[LH_APPLICABLE; LH_SHAPE_RULES; LH_ENABLED; LH_POSITIONS;
              LH_INPUT_AT; LH_FIBER; IN_ELIM_THM]);;

let LH_SHAPE_CASES = prove
 (`!s:A->bool b i:A->I j n q z.
     z IN lh_fiber (lh_shape_rules s b i j n) q <=>
     ?a f. a IN s /\
           (!x. x IN b a ==> f x IN lh_fiber (lh_shape_rules s b i j n) (j a x)) /\
           q = i a /\ z = n a f`,
  REWRITE_TAC[LH_FIBER; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [LH_GENERATED_CASES] THEN
  REWRITE_TAC[EXISTS_PAIR_THM; LH_SHAPE_RULES; LH_APPLICABLE; LH_ENABLED;
              LH_POSITIONS; LH_INPUT_AT; LH_OUT; PAIR_EQ; CONJ_ASSOC]);;

let LH_SHAPE_INDUCTION = prove
 (`!s:A->bool b i:A->I j n p.
    (!a f. a IN s /\
           (!x. x IN b a ==> f x IN lh_fiber (lh_shape_rules s b i j n) (j a x)) /\
           (!x. x IN b a ==> p (j a x) (f x))
           ==> p (i a) (n a f))
    ==> !q z. z IN lh_fiber (lh_shape_rules s b i j n) q ==> p q z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_FIBER; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`lh_shape_rules s b (i:A->I) j n`;`\u:I#A. p (FST u) (SND u):bool`]
    LH_GENERATED_INDUCT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; LH_SHAPE_APPLICABLE; LH_SHAPE_RULES;
                LH_POSITIONS; LH_INPUT_AT; LH_OUT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_SHAPE_RULES]) THEN ASM_MESON_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM]]);;

let LH_COMPACT_CASES = prove
 (`!k:num->A->bool v d cs rows owner result n q z.
    z IN lh_fiber (lh_compact_rules k v d cs rows owner result n) q <=>
    ?s f. s IN lh_shape_set k v d cs rows /\
          (!x. x IN lh_shape_ports k v d rows s ==>
              f x IN lh_fiber (lh_compact_rules k v d cs rows owner result n)
                              (lh_shape_target k v d rows s x)) /\
          q = lh_shape_index k v d owner result s /\ z = n s f`,
  REWRITE_TAC[LH_COMPACT_RULES] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [LH_SHAPE_CASES] THEN REFL_TAC);;

let LH_PRED_RULES = new_definition
 `lh_pred_rules (k:num->A->bool) v d cs rows owner result =
    lh_compact_rules k v d cs rows owner result (\s f. lh_star k)`;;

let LH_PRED_HEADER = new_definition
 `lh_pred_header (k:num->A->bool) v d cs rows owner result q =
    lh_prp k (lh_star k IN lh_fiber (lh_pred_rules k v d cs rows owner result) q)`;;

let LH_PRED_ERASE = prove
 (`!k:num->A->bool v d cs rows owner result q z.
    z IN lh_fiber (lh_pred_rules k v d cs rows owner result) q ==> z = lh_star k`,
  REWRITE_TAC[LH_PRED_RULES] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [LH_COMPACT_CASES] THEN MESON_TAC[]);;

let LH_PRED_REALIZE = prove
 (`!k:num->A->bool v d cs rows owner result q.
    oc_sizes k ==>
    lh_pred_header k v d cs rows owner result q IN lh_class k 0 /\
    lh_el k (lh_pred_header k v d cs rows owner result q) =
      lh_fiber (lh_pred_rules k v d cs rows owner result) q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_PRED_HEADER; LH_PRP] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[LH_EL_POINTS; LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT;
      EXTENSION; NOT_IN_EMPTY] THEN ASM_MESON_TAC[LH_PRED_ERASE]);;

let LH_PRED_INTRO_CASES = prove
 (`!k:num->A->bool v d cs rows owner result q.
    lh_star k IN lh_fiber (lh_pred_rules k v d cs rows owner result) q <=>
    ?s. s IN lh_shape_set k v d cs rows /\
        q = lh_shape_index k v d owner result s /\
        (!x. x IN lh_shape_ports k v d rows s ==>
             lh_star k IN lh_fiber (lh_pred_rules k v d cs rows owner result)
                                  (lh_shape_target k v d rows s x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_PRED_RULES] THEN
  GEN_REWRITE_TAC LAND_CONV [LH_COMPACT_CASES] THEN
  REWRITE_TAC[GSYM LH_PRED_RULES] THEN EQ_TAC THENL
   [MESON_TAC[LH_PRED_ERASE]; STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`s:A`; `\x:A. lh_star k:A`] THEN ASM_REWRITE_TAC[]]);;

let LH_DIRECT_HEADER = new_definition
 `lh_direct_header (k:num->A->bool) h v d b tab cs rows owner result tag desc q =
    lh_ty k h (lh_tag k 9 (lh_kind_pair k h v d b tab q)) (desc q)
      (lh_code k (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q))`;;

let LH_DIRECT_READY = new_definition
 `lh_direct_ready (k:num->A->bool) h v d b tab cs rows <=>
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
    (!j. j IN cs ==> lh_layout k v h d (rows j)) /\
    (!i. ?n us m. b i = lh_family k n us m h)`;;

let LH_DIRECT_PACK = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag q.
    lh_direct_ready k h v d b tab cs rows ==>
    lh_code k (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q)
      IN lh_stage k h /\
    lh_elts k (lh_code k (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q)) =
      lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q`,
  REWRITE_TAC[LH_DIRECT_READY] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_SMALL_PACK THEN ASM_SIMP_TAC[LH_DIRECT_SMALL]);;

let LH_DIRECT_FIELDS = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag s f.
    lh_direct_ready k h v d b tab cs rows /\
    lh_applicable (lh_direct_rules k h v d b tab cs rows owner result tag) (s,f)
    ==> ALL (lh_valid k) (lh_stored k v d rows s f F)`,
  REWRITE_TAC[LH_DIRECT_READY; LH_DIRECT_RULES; LH_COMPACT_RULES; LH_SHAPE_APPLICABLE] THEN
  REWRITE_TAC[GSYM LH_COMPACT_RULES] THEN REWRITE_TAC[GSYM LH_DIRECT_RULES] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (ISPECL [`\x:A. x IN lh_stage k h`; `lh_valid (k:num->A->bool)`]
     ALL_IMP) THEN CONJ_TAC THENL
   [MESON_TAC[LH_STAGE_VALID]; ALL_TAC] THEN
  MATCH_MP_TAC LH_STORED_STAGE THEN EXISTS_TAC `cs:num->bool` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_DIRECT_SMALL; LH_SMALL_IN]);;

let LH_DIRECT_CARRIER = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag q.
    lh_direct_ready k h v d b tab cs rows ==>
    lh_ind_carrier k (b (FST q)) (lh_sequence k h v d b tab q)
      (lh_code k (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LH_IND_CARRIER; LH_DIRECT_PACK] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[LH_DIRECT_READY]) THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PRESENTS; LH_STAGE_VALID];
    ASM_MESON_TAC[LH_SEQUENCE_PACK; LH_STAGE_VALID]; ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[LH_DIRECT_RULES] THEN
  GEN_REWRITE_TAC LAND_CONV [LH_COMPACT_CASES] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(tag:num->num) (lh_row_number (k:num->A->bool) s)`;
    `lh_stored (k:num->A->bool) v d rows s f F`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_DIRECT_FIELDS THEN
    MAP_EVERY EXISTS_TAC [`h:num`;`b:num->A`;`tab:num->(lh_slot list)list`;`cs:num->bool`;
      `owner:num->num`;`result:num->lh_term list`;`tag:num->num`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_COMPACT_RULES]) THEN
    ASM_REWRITE_TAC[LH_DIRECT_RULES; LH_COMPACT_RULES; LH_SHAPE_APPLICABLE];
    ASM_REWRITE_TAC[LH_DIRECT_NODE; LH_KIND_PAIR; APPEND]]);;

let LH_DIRECT_REALIZE = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag desc q.
    lh_direct_ready k h v d b tab cs rows /\ desc q IN lh_stage k h
    ==> lh_direct_header k h v d b tab cs rows owner result tag desc q IN lh_class k h /\
        lh_el k (lh_direct_header k h v d b tab cs rows owner result tag desc q) =
           lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(ASSUME `lh_direct_ready (k:num->A->bool) h v d b tab (cs:num->bool) rows`) THEN
  REWRITE_TAC[LH_DIRECT_READY] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `lh_data k h (lh_tag k 9 (lh_kind_pair k h v d b tab q)) ((desc:num#A list->A) q)
       (lh_code k (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_DATA; LH_DIRECT_PACK; LH_TAG_STAGE; LH_KIND_STAGE] THEN
    DISJ1_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `FST (q:num#A list)`) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `us:num list`
      (X_CHOOSE_THEN `m:num` ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`n:num`;`us:num list`;`m:num`;`(b:num->A) (FST (q:num#A list))`;
      `lh_sequence (k:num->A->bool) h v d b tab q`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[LH_SEQUENCE_PACK]; REWRITE_TAC[LH_KIND_PAIR];
      MATCH_MP_TAC LH_DIRECT_CARRIER THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[LH_DIRECT_HEADER; LH_DATA_CLASS; LH_DATA_EL; LH_DIRECT_PACK]]);;
