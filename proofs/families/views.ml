(* Section 6.3. Retain only entries of this particular index that fit
   at the family height. The family labels come from the original block. *)
let LH_RETAIN = new_definition
 `lh_retain (k:num->A->bool) h x =
    if x IN lh_stage k h then lh_tag k 15 [x] else lh_tag k 16 []`;;

let LH_SEED = new_definition
 `lh_seed (k:num->A->bool) h (b:num->A) (q:num#A list) =
    lh_tuple k [b (FST q);lh_tuple k (MAP (lh_retain k h) (SND q))]`;;

let LH_ALONG_ALL = prove
 (`!es k:num->A->bool v d p. (!u. p u) ==> lh_along k v d es p`,
  LIST_INDUCT_TAC THEN SIMP_TAC[LH_ALONG] THEN ASM_MESON_TAC[]);;

let LH_FIRST_VIEW = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d b:num->A n t:num->num#A list->A.
     lh_first_view k v d b n t [] = lh_tag k 17 []) /\
  (!k v d b n t z zs. lh_first_view k v d b n t (CONS z zs) =
    lh_slot_case
      (\a. lh_shade k n (v d a))
      (\i es ts. lh_preview k v d es n
        (\m u. lh_tag k 12 [b i;t m (lh_index_at v u i ts)])) z)`;;

let LH_PRESENTS = new_definition
 `lh_presents (k:num->A->bool) h v d b rows <=>
    !i:num. b i IN lh_stage k h /\ ALL (lh_layout k v h d) (rows i)`;;

let LH_FAMILY_STAGE = prove
 (`!k:num->A->bool h n us i.
     oc_sizes k /\ 0 < h ==> lh_family k n us i h IN lh_stage k h`,
  SIMP_TAC[LH_FAMILY; LH_TUPLE_STAGE; LH_NAT_STAGE; ALL; ALL_MAP; o_DEF; ALL_T]);;

let LH_RETAIN_STAGE = prove
 (`!k:num->A->bool h x.
    oc_sizes k /\ 0 < h ==> lh_retain k h x IN lh_stage k h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_RETAIN] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[LH_TAG_STAGE; ALL]);;

let LH_SEED_STAGE = prove
 (`!k:num->A->bool h b q.
    oc_sizes k /\ 0 < h /\ (!i. b i IN lh_stage k h)
    ==> lh_seed k h b q IN lh_stage k h`,
  SIMP_TAC[LH_SEED; LH_TUPLE_STAGE; ALL; ALL_MAP; o_DEF; LH_RETAIN_STAGE; ALL_T]);;

let LH_FIRST_STAGE = prove
 (`!k:num->A->bool h v d b n t zs.
    oc_sizes k /\ 0 < h /\ (!i. b i IN lh_stage k h) /\
    (!m q. m <= n ==> t m q IN lh_stage k h) /\ lh_layout k v h d zs
    ==> lh_first_view k v d b n t zs IN lh_stage k h`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `zs:lh_slot list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `z:lh_slot` (X_CHOOSE_THEN `rest:lh_slot list` SUBST1_TAC))) THENL
   [SIMP_TAC[LH_FIRST_VIEW; LH_TAG_STAGE; ALL]; ALL_TAC] THEN
  SPEC_TAC(`z:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_LAYOUT; LH_FIRST_VIEW; LH_SLOT_CASE] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[LH_SHADE_SMALL];
    MATCH_MP_TAC LH_PREVIEW_SMALL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_ALONG_ALL THEN ASM_SIMP_TAC[LH_TAG_STAGE; ALL]]);;

(* Stage n retains all queries at depth m <= n. A new stage reads
   only its predecessor. There is no simultaneous recursion on codes. *)
let LH_LAYERS = new_recursive_definition num_RECURSION
 `(!k:num->A->bool h v:(num->A)->lh_term->A d:num->A b rows:num->(lh_slot list)list m:num q.
     lh_layers k h v d b rows 0 m q = lh_seed k h b q) /\
  (!k h v d b rows n m q.
     lh_layers k h v d b rows (SUC n) m q =
       if m <= n then lh_layers k h v d b rows n m q
       else lh_tuple k [lh_seed k h b q;
               lh_tuple k (MAP (lh_first_view k v d b n (lh_layers k h v d b rows n))
                                (rows (FST q)))])`;;

let LH_LEVEL_VIEW = new_definition
 `lh_level_view (k:num->A->bool) h v d b rows n q = lh_layers k h v d b rows n n q`;;

let LH_LAYERS_STABLE = prove
 (`!k:num->A->bool h v d b rows n m q.
    m <= n ==> lh_layers k h v d b rows n m q = lh_level_view k h v d b rows m q`,
  REPLICATE_TAC 6 GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `m = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[LH_LEVEL_VIEW]];
    ASM_CASES_TAC `m:num <= n` THENL
     [ASM_SIMP_TAC[LH_LAYERS];
      SUBGOAL_THEN `m = SUC n` SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[LH_LEVEL_VIEW]]]]);;

let LH_PREVIEW_AGREE = prove
 (`!es k:num->A->bool v d n f g.
     (!m u. m <= n ==> f m u = g m u)
     ==> lh_preview k v d es n f = lh_preview k v d es n g`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PREVIEW] THENL [SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[CONS_11] THEN MATCH_MP_TAC LH_GRAPH_CONG THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[ARITH_RULE `!m n. m <= PRE n ==> m <= n`]);;

let LH_FIRST_AGREE = prove
 (`!zs k:num->A->bool v d b n f g.
    (!m q. m <= n ==> f m q = g m q)
    ==> lh_first_view k v d b n f zs = lh_first_view k v d b n g zs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIRST_VIEW] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_SLOT_CASE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_PREVIEW_AGREE THEN ASM_SIMP_TAC[]);;

let LH_VIEW_STEP = prove
 (`!k:num->A->bool h v d b rows q.
    lh_level_view k h v d b rows 0 q = lh_seed k h b q /\
    (!n. lh_level_view k h v d b rows (SUC n) q =
       lh_tuple k [lh_seed k h b q;
         lh_tuple k (MAP (lh_first_view k v d b n (lh_level_view k h v d b rows))
                         (rows (FST q)))])`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL [REWRITE_TAC[LH_LEVEL_VIEW; LH_LAYERS]; ALL_TAC] THEN
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_LEVEL_VIEW] THEN
  REWRITE_TAC[LH_LAYERS; ARITH_RULE `~(SUC n <= n)`] THEN
  AP_TERM_TAC THEN REWRITE_TAC[CONS_11] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_FIRST_AGREE THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_LAYERS_STABLE]);;

let LH_LAYERS_STAGE = prove
 (`!k:num->A->bool h v d b rows.
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b rows ==>
    !n m q. lh_layers k h v d b rows n m q IN lh_stage k h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_PRESENTS; FORALL_AND_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN ASM_SIMP_TAC[LH_LAYERS; LH_SEED_STAGE] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[LH_TUPLE_STAGE; LH_SEED_STAGE; ALL] THEN
  let tuple = REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] LH_TUPLE_STAGE in
  MATCH_MP_TAC tuple THEN ASM_SIMP_TAC[ALL; LH_SEED_STAGE] THEN
  MATCH_MP_TAC tuple THEN ASM_REWRITE_TAC[ALL_MAP; GSYM ALL_MEM; o_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_FIRST_STAGE THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[ALL_MEM]);;

let LH_LEVEL_STAGE = prove
 (`!k:num->A->bool h v d b rows n q.
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b rows
    ==> lh_level_view k h v d b rows n q IN lh_stage k h`,
  SIMP_TAC[LH_LEVEL_VIEW; LH_LAYERS_STAGE]);;

let LH_SERIES = new_definition
 `lh_series (k:num->A->bool) (f:num->A) =
    lh_graph k (IMAGE (lh_nat k) (:num)) (\x. f (@j. x = lh_nat k j))`;;

let LH_SERIES_PACK = prove
 (`!k:num->A->bool h f.
    oc_sizes k /\ 0 < h /\ (!n. f n IN lh_stage k h)
    ==> lh_series k f IN lh_stage k h /\ lh_profile k h (lh_series k f) /\
        (!n. lh_get k (lh_series k f) (lh_nat k n) = f n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_SERIES] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_GRAPH_STAGE THEN ASM_SIMP_TAC[LH_NATS_SMALL];
    REWRITE_TAC[LH_PROFILE] THEN
    EXISTS_TAC `\x:A. (f:num->A) (@j. x = lh_nat k j)` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN TRANS_TAC EQ_TRANS `(f:num->A) (@j. lh_nat (k:num->A->bool) n = lh_nat k j)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`IMAGE (lh_nat (k:num->A->bool)) (:num)`;
                     `\x:A. (f:num->A) (@j. x = lh_nat k j)`; `lh_nat (k:num->A->bool) n`] LH_GET_GRAPH) THEN
      ASM_SIMP_TAC[LH_NATS_SMALL; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SIMP_TAC[LH_NAT_EQ] THEN MESON_TAC[]]]);;

let LH_SEQUENCE = new_definition
 `lh_sequence (k:num->A->bool) h v d b rows q =
    lh_series k (\n. lh_level_view k h v d b rows n q)`;;

let LH_SEQUENCE_PACK = prove
 (`!k:num->A->bool h v d b rows q.
     oc_sizes k /\ 0 < h /\ lh_presents k h v d b rows
     ==> lh_sequence k h v d b rows q IN lh_stage k h /\
         lh_profile k h (lh_sequence k h v d b rows q) /\
         (!n. lh_get k (lh_sequence k h v d b rows q) (lh_nat k n) =
              lh_level_view k h v d b rows n q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_SEQUENCE] THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `h:num`;
    `\n. lh_level_view (k:num->A->bool) h v d b rows n q`] LH_SERIES_PACK) THEN
  ASM_SIMP_TAC[LH_LEVEL_STAGE]);;

(* A restored endpoint need only agree up to the requested depth.
   Its descriptor and its carrier do not enter the observation. *)
let LH_SHOWS = new_definition
 `lh_shows (k:num->A->bool) h r n t z <=>
    ?p d s. z = lh_ty k h (lh_tag k 9 [r;p]) d s /\
            lh_data k h (lh_tag k 9 [r;p]) d s /\ lh_ind_carrier k r p s /\
            (!m. m <= n ==> lh_get k p (lh_nat k m) = t m)`;;

let LH_SHOWS_READ = prove
 (`!k:num->A->bool h r n t z.
    oc_sizes k /\ lh_shows k h r n t z ==>
    (z IN lh_class k h /\ ~(z IN lh_truths k)) /\
    (!m. m <= n ==> lh_tag k 12 [r;t m] = lh_shade k m z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_SHOWS] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_DATA_FIELDS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_IND_CARRIER]) THEN
  ASM_SIMP_TAC[LH_DATA_CLASS; LH_SHADE_IND; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_MESON_TAC[LH_DATA_LABEL; LH_BASIC_LABELS; ARITH_RULE `~(3 = 0) /\ ~(3 = 1)`]);;

let LH_SEQUENCE_SHOWS = prove
 (`!k:num->A->bool h v d b rows i js a s n.
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b rows /\
    lh_data k h (lh_tag k 9 [b i;lh_sequence k h v d b rows (i,js)]) a s /\
    lh_ind_carrier k (b i) (lh_sequence k h v d b rows (i,js)) s
    ==> lh_shows k h (b i) n (\m. lh_level_view k h v d b rows m (i,js))
         (lh_ty k h (lh_tag k 9 [b i;lh_sequence k h v d b rows (i,js)]) a s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_SHOWS] THEN
  MAP_EVERY EXISTS_TAC [`lh_sequence (k:num->A->bool) h v d b rows (i,js)`;`a:A`;`s:A`] THEN
  ASM_SIMP_TAC[LH_SEQUENCE_PACK]);;

let LH_FIRST_READBACK = prove
 (`!k:num->A->bool v h d b n t i es ts rest f.
    oc_sizes k /\ 0 < h /\ lh_bounded k v h d es /\
    lh_along k v d es
      (\u. lh_shows k h (b i) n (\m. t m (lh_index_at v u i ts)) (f u))
    ==> lh_first_view k v d b n t (CONS (lh_branch i es ts) rest) =
        lh_shade k n (lh_branch_pi k v d es f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_FIRST_VIEW; LH_SLOT_CASE] THEN
  MATCH_MP_TAC LH_PREVIEW_READBACK THEN EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC LH_ALONG_MONO THEN
  EXISTS_TAC `\u:num->A. lh_shows (k:num->A->bool) h (b i) n
       (\m. t m (lh_index_at v u i ts)) (f u)` THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP LH_SHOWS_READ (CONJ (ASSUME `oc_sizes (k:num->A->bool)`) th))) THEN
  SIMP_TAC[]);;

let LH_NO_SELF_NODE = prove
 (`!k:num->A->bool h b d s z.
    oc_sizes k /\ lh_data k h b d s /\ z IN lh_el k (lh_ty k h b d s)
    ==> ~TC (lh_mem k) (lh_ty k h b d s) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `TC (lh_mem (k:num->A->bool)) z s` ASSUME_TAC THENL
   [MATCH_MP_TAC TC_INC THEN ASM_MESON_TAC[LH_DATA_EL; LH_IN_ELTS]; ALL_TAC] THEN
  SUBGOAL_THEN `TC (lh_mem (k:num->A->bool)) s (lh_ty k h b d s)` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_DATA_FIELDS) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`3`;`[lh_nat (k:num->A->bool) h;b;d;s]`] LH_TAG_BELOW) THEN
    ASM_SIMP_TAC[LH_TY; ALL; LH_NAT_VALID; MEM] THEN MESON_TAC[];
    MP_TAC(ISPECL [`TC (lh_mem (k:num->A->bool))`; `z:A`] (GEN_ALL WF_REFL)) THEN
    ASM_MESON_TAC[TC_TRANS; LH_TC_WF]]);;
