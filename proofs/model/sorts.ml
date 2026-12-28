(* Section 2.3. At a positive level h, t holds the earlier classes.
   A premise at h uses the candidate p. Decoding never consults p. *)
let LH_TRUTHS = new_definition
 `lh_truths (k:num->A->bool) = {lh_bot k,lh_top k}`;;

let LH_PREMISE = new_definition
 `lh_premise (k:num->A->bool) h t p i a e <=>
    ((i = h /\ a IN p) \/ (i < h /\ a IN t i)) /\ e = lh_decode k t a`;;

let LH_SORT_STEP = new_definition
 `lh_sort_step (k:num->A->bool) h t p =
    {z | z = lh_top k \/ z = lh_sort k (h-1) \/
         (?b d s. lh_data k h b d s /\ z = lh_ty k h b d s) \/
         (?i j a d b e. 0 < j /\ MAX i j = h /\
             lh_premise k h t p i a d /\
             (!x. x IN d ==> lh_premise k h t p j (b x) (e x)) /\
             ~(!x. x IN d ==> b x IN lh_truths k) /\
             lh_ready k h a d b e /\ z = lh_raw k a d b e)}`;;

let LH_PREMISE_MONO = prove
 (`!k:num->A->bool h t p q i a e.
     p SUBSET q /\ lh_premise k h t p i a e ==> lh_premise k h t q i a e`,
  REWRITE_TAC[LH_PREMISE; SUBSET] THEN MESON_TAC[]);;

let LH_SORT_MONO = prove
 (`!k:num->A->bool h t p q.
     p SUBSET q ==> lh_sort_step k h t p SUBSET lh_sort_step k h t q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; LH_SORT_STEP; IN_ELIM_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `z:A` THEN
  REPEAT(MATCH_MP_TAC MONO_OR THEN CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC]) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_PREMISE_MONO; SUBSET]);;

let LH_SORT_FIXED = prove
 (`!k:num->A->bool h t.
     lh_lfp (lh_sort_step k h t) =
     lh_sort_step k h t (lh_lfp (lh_sort_step k h t))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LH_LFP_FIXED THEN SIMP_TAC[LH_SORT_MONO]);;

(* Future entries are empty. Every update preserves all earlier entries. *)
let LH_TABLE = new_recursive_definition num_RECURSION
 `(!k:num->A->bool. lh_table k 0 = (\i. if i = 0 then lh_truths k else {})) /\
  (!k:num->A->bool n. lh_table k (SUC n) =
     (\i. if i = SUC n then lh_lfp (lh_sort_step k (SUC n) (lh_table k n))
          else lh_table k n i))`;;

let LH_CLASS = new_definition
 `lh_class (k:num->A->bool) i = lh_table k i i`;;

let LH_EL = new_definition
 `lh_el (k:num->A->bool) = lh_decode k (lh_class k)`;;

let LH_TABLE_PREFIX = prove
 (`!k:num->A->bool n i.
     lh_table k n i = if i <= n then lh_class k i else {}`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[LH_CLASS; LH_TABLE; LE] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LH_TABLE];
    ASM_CASES_TAC `i = SUC n` THENL
     [ASM_REWRITE_TAC[LH_CLASS; LE_REFL];
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [LH_TABLE] THEN ASM_REWRITE_TAC[LE]]]);;

let LH_CLASS_ZERO = prove
 (`!k:num->A->bool. lh_class k 0 = lh_truths k`,
  REWRITE_TAC[LH_CLASS; LH_TABLE]);;

let LH_CLASS_LFP = prove
 (`!k:num->A->bool h. 0 < h ==>
     lh_class k h = lh_lfp (lh_sort_step k h (lh_table k (h-1)))`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `h:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `n:num` SUBST1_TAC)) THEN
  REWRITE_TAC[LT_REFL; LH_CLASS; LH_TABLE; SUC_SUB1]);;

let LH_CLASS_FIXED = prove
 (`!k:num->A->bool h. 0 < h ==>
     lh_class k h = lh_sort_step k h (lh_table k (h-1)) (lh_class k h)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_CLASS_LFP] THEN MATCH_ACCEPT_TAC
    (SPECL [`k:num->A->bool`; `h:num`; `lh_table (k:num->A->bool) (h-1)`]
           LH_SORT_FIXED));;

let LH_CLASS_INDUCT = prove
 (`!k:num->A->bool h p.
     0 < h /\ lh_sort_step k h (lh_table k (h-1)) (lh_class k h INTER p) SUBSET p
     ==> lh_class k h SUBSET p`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[LH_CLASS_LFP] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_LFP_INDUCT THEN ASM_SIMP_TAC[LH_SORT_MONO]);;

(* First forget the premises of a product. This weaker inversion is enough
   to exclude future sort tags before proving decoder agreement. *)
let LH_CLASS_SHAPE = prove
 (`!k:num->A->bool h z.
     0 < h /\ z IN lh_class k h
     ==> z = lh_top k \/ z = lh_sort k (h-1) \/
         (?b d s. lh_data k h b d s /\ z = lh_ty k h b d s) \/
         (?a d b e. lh_ready k h a d b e /\ z = lh_raw k a d b e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [MATCH_MP (SPEC_ALL LH_CLASS_FIXED) (ASSUME `0 < h`)] THEN
  REWRITE_TAC[LH_SORT_STEP; IN_ELIM_THM] THEN MESON_TAC[]);;

let LH_BASIC_LABELS = prove
 (`!k:num->A->bool. oc_sizes k
     ==> lh_label k (lh_bot k) = 0 /\ lh_label k (lh_top k) = 1 /\
         lh_label k (lh_star k) = 4 /\ (!i. lh_label k (lh_sort k i) = 2)`,
  SIMP_TAC[LH_BOT; LH_TOP; LH_STAR; LH_SORT; LH_LABEL_TAG; ALL; LH_NAT_VALID]);;

let LH_DATA_FIELDS = prove
 (`!k:num->A->bool h b d s.
     lh_data k h b d s ==> lh_valid k b /\ lh_valid k d /\ lh_valid k s`,
  REWRITE_TAC[LH_DATA] THEN MESON_TAC[LH_STAGE_VALID]);;

let LH_DATA_LABEL = prove
 (`!k:num->A->bool h b d s.
     oc_sizes k /\ lh_data k h b d s ==> lh_label k (lh_ty k h b d s) = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_DATA_FIELDS) THEN
  ASM_SIMP_TAC[LH_TY; LH_LABEL_TAG; ALL; LH_NAT_VALID]);;

let LH_RAW_LABEL = prove
 (`!k:num->A->bool h a d b e.
     oc_sizes k /\ lh_ready k h a d b e ==> lh_label k (lh_raw k a d b e) = 5`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_RAW_FIELDS) THEN
  ASM_SIMP_TAC[LH_RAW; LH_PROD; LH_LABEL_TAG; ALL]);;

let LH_CLASS_LABEL = prove
 (`!k:num->A->bool h z.
     oc_sizes k /\ z IN lh_class k h
     ==> (z = lh_bot k /\ h = 0) \/ z = lh_top k \/
         (0 < h /\ z = lh_sort k (h-1)) \/
         lh_label k z = 3 \/ lh_label k z = 5`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `h = 0` THENL
   [UNDISCH_TAC `z IN lh_class (k:num->A->bool) h` THEN
    ASM_REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
    SUBGOAL_THEN `0 < h` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`k:num->A->bool`; `h:num`; `z:A`] LH_CLASS_SHAPE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_DATA_LABEL; LH_RAW_LABEL]]);;

let LH_TOP_CLASS = prove
 (`!k:num->A->bool h. lh_top k IN lh_class k h`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `0 < h` THENL
   [GEN_REWRITE_TAC RAND_CONV [MATCH_MP (SPEC_ALL LH_CLASS_FIXED) (ASSUME `0 < h`)] THEN
    REWRITE_TAC[LH_SORT_STEP; IN_ELIM_THM];
    SUBGOAL_THEN `h = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT]]);;

let LH_SORT_CLASS = prove
 (`!k:num->A->bool h i.
     oc_sizes k ==> (lh_sort k i IN lh_class k h <=> h = SUC i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`k:num->A->bool`; `h:num`; `lh_sort (k:num->A->bool) i`]
                 LH_CLASS_LABEL) THEN
    ASM_SIMP_TAC[LH_SORT_EQ; LH_BASIC_LABELS; LH_SORT; LH_BOT; LH_TOP;
                 LH_TAG_EQ; ALL; LH_NAT_VALID; LH_LABEL_TAG; CONS_11; LH_NAT_EQ] THEN
    ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC RAND_CONV
      [MATCH_MP (SPECL [`k:num->A->bool`; `SUC i`] LH_CLASS_FIXED) (SPEC `i:num` LT_0)] THEN
    REWRITE_TAC[LH_SORT_STEP; IN_ELIM_THM; SUC_SUB1]]);;

let LH_CLASS_EQ = prove
 (`!k:num->A->bool i j.
     oc_sizes k ==> (lh_class k i = lh_class k j <=> i = j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `!r. i = SUC r <=> j = SUC r` MP_TAC THENL
     [ASM_MESON_TAC[LH_SORT_CLASS];
      DISCH_TAC THEN MP_TAC(SPEC `i:num` num_CASES) THEN
      MP_TAC(SPEC `j:num` num_CASES) THEN ASM_MESON_TAC[]];
    SIMP_TAC[]]);;

let LH_DECODER_AGREES = prove
 (`!k:num->A->bool h i a.
     oc_sizes k /\ i <= h /\ a IN lh_class k i
     ==> lh_decode k (lh_table k (h-1)) a = lh_el k a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_EL] THEN
  MATCH_MP_TAC LH_DECODE_AGREE THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  REWRITE_TAC[LH_TABLE_PREFIX] THEN
  SUBGOAL_THEN `i = SUC r` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SORT_CLASS]; ASM_SIMP_TAC[ARITH_RULE `i = SUC r /\ i <= h ==> r <= h-1`]]);;

let LH_PREMISE_FINAL = prove
 (`!k:num->A->bool h i a e.
     oc_sizes k /\ 0 < h
     ==> (lh_premise k h (lh_table k (h-1)) (lh_class k h) i a e <=>
          i <= h /\ a IN lh_class k i /\ e = lh_el k a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_PREMISE; LH_TABLE_PREFIX] THEN
  ASM_CASES_TAC `i:num = h` THENL
   [ASM_SIMP_TAC[LT_REFL; LE_REFL] THEN ASM_MESON_TAC[LH_DECODER_AGREES; LE_REFL];
    ASM_CASES_TAC `i < h` THENL
     [SUBGOAL_THEN `i <= h-1 /\ i <= h` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_DECODER_AGREES]];
      SUBGOAL_THEN `~(i <= h)` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]]]);;

let LH_CLASS_RULE = prove
 (`!k:num->A->bool h z.
     oc_sizes k /\ 0 < h
     ==> (z IN lh_class k h <=>
          z = lh_top k \/ z = lh_sort k (h-1) \/
          (?b d s. lh_data k h b d s /\ z = lh_ty k h b d s) \/
          (?i j a d b e. 0 < j /\ MAX i j = h /\
              (i <= h /\ a IN lh_class k i /\ d = lh_el k a) /\
              (!x. x IN d ==> j <= h /\ b x IN lh_class k j /\ e x = lh_el k (b x)) /\
              ~(!x. x IN d ==> b x IN lh_truths k) /\
              lh_ready k h a d b e /\ z = lh_raw k a d b e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [MATCH_MP (SPEC_ALL LH_CLASS_FIXED) (ASSUME `0 < h`)] THEN
  ASM_SIMP_TAC[LH_SORT_STEP; IN_ELIM_THM; LH_PREMISE_FINAL]);;
