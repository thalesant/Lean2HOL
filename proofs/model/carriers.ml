(* Data carriers must carry their provenance even in a temporary copy.
   The four entries record declaration, numerical instance, member, level. *)
let LH_FAMILY = new_definition
 `lh_family (k:num->A->bool) n us m h =
    lh_tuple k [lh_nat k n; lh_tuple k (MAP (lh_nat k) us);
                lh_nat k m; lh_nat k h]`;;

let LH_FAMILY_VALID = prove
 (`!k:num->A->bool n us m h.
     oc_sizes k ==> lh_valid k (lh_family k n us m h)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LH_FAMILY; LH_TUPLE_VALID; ALL; LH_NAT_VALID; ALL_MAP; o_DEF;
               ALL_T]);;

let LH_PROFILE = new_definition
 `lh_profile (k:num->A->bool) h p <=>
    ?f. (!x. x IN IMAGE (lh_nat k) (:num) ==> f x IN lh_stage k h) /\
        p = lh_graph k (IMAGE (lh_nat k) (:num)) f`;;

let LH_IND_CARRIER = new_definition
 `lh_ind_carrier (k:num->A->bool) r p s <=>
    lh_valid k r /\ lh_valid k p /\
    !v. v IN lh_elts k s
        ==> ?c xs. ALL (lh_valid k) xs /\
                   v = lh_node k (lh_tuple k [r;p;lh_nat k c]) xs`;;

let LH_QUO_CARRIER = new_definition
 `lh_quo_carrier (k:num->A->bool) h a r s <=>
    lh_valid k a /\ lh_valid k r /\
    !v. v IN lh_elts k s
        ==> ?l. lh_valid k l /\ v = lh_qclass k h a r l`;;

let LH_DATA = new_definition
 `lh_data (k:num->A->bool) h b d s <=>
    b IN lh_stage k h /\ d IN lh_stage k h /\ s IN lh_stage k h /\
    ((?n us m r p. r = lh_family k n us m h /\ lh_profile k h p /\
                   b = lh_tag k 9 [r;p] /\ lh_ind_carrier k r p s) \/
     (?a r. b = lh_tag k 10 [] /\ d = lh_pair k a r /\
            lh_quo_carrier k h a r s))`;;

let LH_IND_LABEL = prove
 (`!k:num->A->bool r p s v.
     oc_sizes k /\ lh_ind_carrier k r p s /\ v IN lh_elts k s
     ==> lh_label k v = 7`,
  REWRITE_TAC[LH_IND_CARRIER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `xs:A list` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[LH_NODE; LH_LABEL_TAG; ALL; LH_TUPLE_VALID; LH_NAT_VALID]);;

let LH_QUO_LABEL = prove
 (`!k:num->A->bool h a r s v.
     oc_sizes k /\ lh_quo_carrier k h a r s /\ v IN lh_elts k s
     ==> lh_label k v = 8`,
  REWRITE_TAC[LH_QUO_CARRIER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[LH_QCLASS; LH_LABEL_TAG; ALL; LH_NAT_VALID]);;

(* Only the noncollapsed product branch is used by the positive sort rule.
   Give its set of outputs a name before constructing the sort table. *)
let LH_READY = new_definition
 `lh_ready (k:num->A->bool) h a d b e <=>
    a IN lh_stage k h /\ lh_small k h d /\
    (!x. x IN d ==> b x IN lh_stage k h /\ lh_small k h (e x))`;;

let LH_FUNCTIONS = new_definition
 `lh_functions (k:num->A->bool) a d e =
    IMAGE (lh_fn k a) (lh_sections k d e)`;;

let LH_RAW = new_definition
 `lh_raw (k:num->A->bool) a d b e =
    lh_prod k a (lh_graph k d b) (lh_code k (lh_functions k a d e))`;;

let LH_FN_STAGE = prove
 (`!k:num->A->bool h a g.
     oc_sizes k /\ a IN lh_stage k h /\ g IN lh_stage k h
     ==> lh_fn k a g IN lh_stage k h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_FN] THEN
  MATCH_MP_TAC LH_TAG_STAGE THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[LH_STAGE_POS]);;

let LH_READY_BOUNDS = prove
 (`!k:num->A->bool h a d b e.
     oc_sizes k /\ lh_ready k h a d b e
     ==> a IN lh_stage k h /\ lh_graph k d b IN lh_stage k h /\
         lh_small k h (lh_sections k d e) /\ lh_small k h (lh_functions k a d e)`,
  REWRITE_TAC[LH_READY] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_small (k:num->A->bool) h (lh_sections k d e)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SECTIONS_SMALL THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_FUNCTIONS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_GRAPH_PACK];
    MATCH_MP_TAC LH_MAP_SMALL THEN ASM_MESON_TAC[LH_FN_STAGE; LH_SMALL_IN]]);;

let LH_RAW_FIELDS = prove
 (`!k:num->A->bool h a d b e.
     oc_sizes k /\ lh_ready k h a d b e
     ==> lh_valid k a /\ lh_valid k (lh_graph k d b) /\
         lh_valid k (lh_code k (lh_functions k a d e)) /\
         lh_elts k (lh_code k (lh_functions k a d e)) = lh_functions k a d e`,
  MESON_TAC[LH_READY_BOUNDS; LH_SMALL_PACK; LH_STAGE_VALID]);;

let LH_RAW_STAGE = prove
 (`!k:num->A->bool h a d b e.
     oc_sizes k /\ lh_ready k h a d b e ==> lh_raw k a d b e IN lh_stage k h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_RAW; LH_PROD] THEN
  MATCH_MP_TAC LH_TAG_STAGE THEN REWRITE_TAC[ALL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_BOUNDS) THEN
  ASM_MESON_TAC[LH_SMALL_PACK; LH_STAGE_POS]);;

let LH_DECODE_RAW = prove
 (`!k:num->A->bool h a d b e t.
     oc_sizes k /\ lh_ready k h a d b e
     ==> lh_decode k t (lh_raw k a d b e) = lh_functions k a d e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_RAW_FIELDS) THEN
  ASM_SIMP_TAC[LH_RAW; LH_DECODE_PROD]);;

let LH_FUNCTIONS_LABEL = prove
 (`!k:num->A->bool h a d b e v.
     oc_sizes k /\ lh_ready k h a d b e /\ v IN lh_functions k a d e
     ==> lh_label k v = 6`,
  REWRITE_TAC[LH_FUNCTIONS; IN_IMAGE] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> STRIP_ASSUME_TAC(MATCH_MP LH_READY_BOUNDS th) THEN
                                         STRIP_ASSUME_TAC th)
    (X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) g /\ lh_valid k a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SMALL_IN; LH_STAGE_VALID];
    ASM_SIMP_TAC[LH_FN; LH_LABEL_TAG; ALL]]);;
