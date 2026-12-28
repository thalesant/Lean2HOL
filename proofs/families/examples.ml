(* An arbitrary legal carrier and descriptor can be used in these
   tests. The separation argument reads only the label and sequence. *)
let LH_MARKED_DATA = new_definition
 `lh_marked_data (k:num->A->bool) h r p z <=>
    lh_profile k h p /\ ?d s.
      z = lh_ty k h (lh_tag k 9 [r;p]) d s /\
      lh_data k h (lh_tag k 9 [r;p]) d s /\ lh_ind_carrier k r p s`;;

let LH_MARKED_READ = prove
 (`!k:num->A->bool h r p z n.
     oc_sizes k /\ 0 < h /\ lh_marked_data k h r p z
     ==> lh_visible k h z /\ lh_valid k r /\ lh_valid k (lh_get k p (lh_nat k n)) /\
         lh_shade k n z = lh_tag k 12 [r;lh_get k p (lh_nat k n)]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_MARKED_DATA] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_DATA_FIELDS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_IND_CARRIER]) THEN ASM_SIMP_TAC[LH_SHADE_IND] THEN
  REWRITE_TAC[LH_VISIBLE] THEN ASM_MESON_TAC[LH_DATA_CLASS; LE_REFL; LH_PROFILE_ENTRY;
                                             LH_STAGE_VALID]);;

let LH_MARKED_EQUAL = prove
 (`!k:num->A->bool h r p a u q b n.
     oc_sizes k /\ 0 < h /\ lh_marked_data k h r p a /\ lh_marked_data k h u q b /\
     lh_shade k n a = lh_shade k n b
     ==> r = u /\ lh_get k p (lh_nat k n) = lh_get k q (lh_nat k n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun args -> MP_TAC(ISPECL args LH_MARKED_READ))
   [[`k:num->A->bool`;`h:num`;`r:A`;`p:A`;`a:A`;`n:num`];
    [`k:num->A->bool`;`h:num`;`u:A`;`q:A`;`b:A`;`n:num`]] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `lh_tag (k:num->A->bool) 12 [r;lh_get k p (lh_nat k n)] =
                lh_tag k 12 [u;lh_get k q (lh_nat k n)]` MP_TAC THENL
   [ASM_MESON_TAC[]; ASM_SIMP_TAC[LH_TAG_EQ; ALL; CONS_11]]);;

let LH_MARKED_SHARED = prove
 (`!k:num->A->bool h r p a u q b x.
     oc_sizes k /\ lh_marked_data k h r p a /\ lh_marked_data k h u q b /\
     x IN lh_el k a /\ x IN lh_el k b ==> r = u /\ p = q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_MARKED_DATA] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN ASM_MESON_TAC[LH_IND_SHARED; LH_DATA_EL]);;

(* The head of cons reads the element type. Its tail is recursive. *)
let LH_LIST_PROFILE = new_definition
 `lh_list_profile (k:num->A->bool) h r a =
    lh_sequence k h (\d t. a) (\i. a) (\i. r)
      (\i. [[];[lh_given (lh_var 0);lh_branch 0 [] []]]) (0,[])`;;

let LH_LIST_OBSERVATION = prove
 (`!k:num->A->bool h r a n.
     oc_sizes k /\ 0 < h /\ r IN lh_stage k h /\ lh_visible k h a
     ==> lh_get k (lh_list_profile k h r a) (lh_nat k (SUC n)) =
         lh_tuple k [lh_tuple k [r;lh_tuple k []];
                     lh_tuple k [lh_tag k 17 [];lh_shade k n a]]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`\d:num->A t:lh_term. a:A`;
                 `\i:num. a:A`;`\i:num. r:A`;
                 `\i:num. [[];[lh_given (lh_var 0);lh_branch 0 [] []]]`;
                 `(0,[]:A list)`] LH_SEQUENCE_PACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_PRESENTS; ALL; LH_LAYOUT; LH_SLOT_CASE; LH_BOUNDED];
    DISCH_THEN(MP_TAC o SPEC `SUC n` o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[LH_LIST_PROFILE; LH_VIEW_STEP; LH_FIRST_VIEW; LH_SLOT_CASE;
                LH_SEED; FST; SND; MAP]]);;

let LH_LIST_DISTINCT = prove
 (`!k:num->A->bool h r a b n.
    oc_sizes k /\ 0 < h /\ r IN lh_stage k h /\ lh_visible k h a /\ lh_visible k h b /\
    ~(lh_shade k n a = lh_shade k n b)
    ==> ~(lh_get k (lh_list_profile k h r a) (lh_nat k (SUC n)) =
          lh_get k (lh_list_profile k h r b) (lh_nat k (SUC n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) r /\ lh_valid k (lh_shade k n a) /\
                lh_valid k (lh_shade k n b)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SHADE_SMALL; LH_STAGE_VALID];
    ASM_SIMP_TAC[LH_LIST_OBSERVATION; LH_TUPLE_EQ; LH_TUPLE_VALID;
                 LH_TAG_VALID; ALL; CONS_11]]);;

let LH_LIST_LIFT = prove
 (`!k:num->A->bool h r a b x y n.
    oc_sizes k /\ 0 < h /\ r IN lh_stage k h /\ lh_visible k h a /\ lh_visible k h b /\
    ~(lh_shade k n a = lh_shade k n b) /\
    lh_marked_data k h r (lh_list_profile k h r a) x /\
    lh_marked_data k h r (lh_list_profile k h r b) y
    ==> lh_visible k h x /\ lh_visible k h y /\
        ~(lh_shade k (SUC n) x = lh_shade k (SUC n) y) /\
        DISJOINT (lh_el k x) (lh_el k y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(lh_get (k:num->A->bool) (lh_list_profile k h r a) (lh_nat k (SUC n)) =
                   lh_get k (lh_list_profile k h r b) (lh_nat k (SUC n)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LH_LIST_DISTINCT]; ALL_TAC] THEN
  REWRITE_TAC[IN_DISJOINT] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_MARKED_READ]; ASM_MESON_TAC[LH_MARKED_READ];
    ASM_MESON_TAC[LH_MARKED_EQUAL]; ASM_MESON_TAC[LH_MARKED_SHARED]]);;

(* f n and g n are the types at nesting depth n. Descriptor and
   carrier choices can vary at every step. *)
let LH_NESTED_LISTS = prove
 (`!k:num->A->bool h r u p v q f g.
    oc_sizes k /\ 0 < h /\ r IN lh_stage k h /\ ~(u = v) /\
    lh_marked_data k h u p (f 0) /\ lh_marked_data k h v q (g 0) /\
    (!n. lh_marked_data k h r (lh_list_profile k h r (f n)) (f (SUC n))) /\
    (!n. lh_marked_data k h r (lh_list_profile k h r (g n)) (g (SUC n)))
    ==> !n. lh_visible k h (f n) /\ lh_visible k h (g n) /\
            ~(lh_shade k n (f n) = lh_shade k n (g n)) /\
            DISJOINT (lh_el k (f n)) (lh_el k (g n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[IN_DISJOINT] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[LH_MARKED_READ]; ASM_MESON_TAC[LH_MARKED_READ];
      ASM_MESON_TAC[LH_MARKED_EQUAL]; ASM_MESON_TAC[LH_MARKED_SHARED]];
    MATCH_MP_TAC LH_LIST_LIFT THEN
    MAP_EVERY EXISTS_TAC [`r:A`;`(f:num->A) n`;`(g:num->A) n`] THEN
    ASM_REWRITE_TAC[]]);;

(* A phantom parameter contributes no observations to a nullary
   constructor. It is safe for both parameter choices to have this node. *)
let LH_UNUSED_PARAMETER = prove
 (`!k:num->A->bool h r a b.
    let p = \x:A. lh_sequence k h (\d t. x) (\i. x) (\i. r) (\i. [[]]) (0,[]) in
    p a = p b /\
    lh_node k (lh_tuple k [r;p a;lh_nat k 0]) [] =
    lh_node k (lh_tuple k [r;p b;lh_nat k 0]) []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC (TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_SEQUENCE] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    INDUCT_TAC THEN REWRITE_TAC[LH_VIEW_STEP; MAP; LH_FIRST_VIEW];
    SIMP_TAC[]]);;

(* The first argument can be supplied, but the second cannot. Testing
   only the first domain would wrongly return a tag-13 product view. *)
let LH_TWO_INPUTS_BLOCKED = prove
 (`!k:num->A->bool v d a b n t.
    oc_sizes k /\ v d a = lh_top k /\ v (lh_push (lh_star k) d) b = lh_bot k
    ==> ~(lh_el k (v d a) = {}) /\ lh_samples k v d [a;b] = {} /\
        lh_preview k v d [a;b] n t = lh_top k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_samples (k:num->A->bool) v d [a;b] = {}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_NO_SAMPLE; LH_EL_POINTS; IN_SING; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[LH_EL_POINTS; NOT_IN_EMPTY];
    ASM_SIMP_TAC[LH_EL_POINTS; NOT_INSERT_EMPTY; LH_PREVIEW]]);;

let LH_RETAIN_EQ = prove
 (`!k:num->A->bool h x y. oc_sizes k ==>
    (lh_retain k h x = lh_retain k h y <=>
     x = y \/ ~(x IN lh_stage k h) /\ ~(y IN lh_stage k h))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_RETAIN] THEN
  ASM_CASES_TAC `x IN lh_stage (k:num->A->bool) h` THEN
  ASM_CASES_TAC `y IN lh_stage (k:num->A->bool) h` THEN
  ASM_SIMP_TAC[LH_TAG_EQ; ALL; CONS_11; NOT_CONS_NIL;
               ISPECL [`k:num->A->bool`; `h:num`] LH_STAGE_VALID] THEN ASM_MESON_TAC[]);;
