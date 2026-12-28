(* Local information available from an installed public header. No mention
   of the generated carrier or of the new depth sequence occurs here. *)
let LH_TRACK = new_definition
 `lh_track (k:num->A->bool) h r a t z <=>
    (!n. t n IN lh_stage k h) /\
    ?X. lh_small k h X /\
        z = lh_ty k h (lh_tag k 9 [r;lh_series k t]) a (lh_code k X) /\
        lh_data k h (lh_tag k 9 [r;lh_series k t]) a (lh_code k X) /\
        lh_ind_carrier k r (lh_series k t) (lh_code k X)`;;

let LH_TRACK_SHOWS = prove
 (`!k:num->A->bool h r a t z n u.
    oc_sizes k /\ 0 < h /\ lh_track k h r a t z /\ (!m. m <= n ==> u m = t m)
    ==> lh_shows k h r n u z`,
  REWRITE_TAC[LH_TRACK; LH_SHOWS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_series (k:num->A->bool) t`; `a:A`; `lh_code (k:num->A->bool) X`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`t:num->A`] LH_SERIES_PACK) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_TRACK_DATA = prove
 (`!k:num->A->bool h r a t z.
    oc_sizes k /\ lh_track k h r a t z ==>
    z IN lh_class k h /\
    z = lh_ty k h (lh_tag k 9 [r;lh_series k t]) a (lh_code k (lh_el k z)) /\
    (!x. x IN lh_el k z ==> x IN lh_stage k h /\ ~(x = lh_star k))`,
  REWRITE_TAC[LH_TRACK] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_DATA_CLASS; LH_DATA_EL; LH_SMALL_PACK] THEN
  ASM_MESON_TAC[LH_SMALL_PACK; LH_CARRIER_VALUES]);;

let LH_SEEN = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d c:num#A list->A n.
     lh_seen k v d c n [] = lh_tag k 17 []) /\
  (!k v d c n z zs. lh_seen k v d c n (CONS z zs) =
     lh_slot_case (\a. lh_shade k n (v d a))
      (\i es ts. lh_shade k n
        (lh_branch_pi k v d es (\u. c (lh_index_at v u i ts)))) z)`;;

let LH_FIRST_LEGAL = new_recursive_definition list_RECURSION
 `(!k:num->A->bool v:(num->A)->lh_term->A d D:num#A list->bool.
     lh_first_legal k v d D [] <=> T) /\
  (!k v d D z zs. lh_first_legal k v d D (CONS z zs) <=>
     lh_slot_case (\a. T)
       (\i es ts. lh_along k v d es (\u. D (lh_index_at v u i ts))) z)`;;

let LH_SEEN_FIRST = prove
 (`!zs k:num->A->bool h v d b c D n t.
    oc_sizes k /\ 0 < h /\ lh_layout k v h d zs /\ lh_first_legal k v d D zs /\
    (!q. D q ==> lh_shows k h (b (FST q)) n (\m. t m q) (c q))
    ==> lh_first_view k v d b n t zs = lh_seen k v d c n zs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_FIRST_VIEW; LH_SEEN]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_SEEN; LH_FIRST_LEGAL; LH_SLOT_CASE; LH_LAYOUT] THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_FIRST_VIEW; LH_SLOT_CASE]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_FIRST_READBACK THEN EXISTS_TAC `h:num` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_ALONG_MONO THEN
  EXISTS_TAC `\u:num->A. (D:num#A list->bool) (lh_index_at v u a0 a2)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lh_index_at (v:(num->A)->lh_term->A) u a0 a2`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_INDEX_AT]);;

let LH_OBSERVE_STEP = prove
 (`!k:num->A->bool h v d b tab c D n q.
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
    ALL (lh_first_legal k v d D) (tab (FST q)) /\
    (!i. D i ==> lh_shows k h (b (FST i)) n
                    (\m. lh_level_view k h v d b tab m i) (c i))
    ==> lh_level_view k h v d b tab (SUC n) q =
        lh_tuple k [lh_seed k h b q; lh_tuple k (MAP (lh_seen k v d c n) (tab (FST q)))]`,
  REWRITE_TAC[LH_PRESENTS; GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_VIEW_STEP] THEN AP_TERM_TAC THEN REWRITE_TAC[CONS_11] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_SEEN_FIRST THEN
  MAP_EVERY EXISTS_TAC [`h:num`;`D:num#A list->bool`] THEN ASM_MESON_TAC[]);;

(* The first disjunct handles original coordinates. For each copy use
   the old seed and the shades of the actual restored first fields. *)
let LH_OBSERVATIONS = new_definition
 `lh_observations (k:num->A->bool) h v d b tab D c t <=>
    !q. D q ==>
      ((!n. t n q = lh_level_view k h v d b tab n q) \/
       (ALL (lh_first_legal k v d D) (tab (FST q)) /\
        t 0 q = lh_seed k h b q /\
        (!n. t (SUC n) q =
          lh_tuple k [lh_seed k h b q; lh_tuple k (MAP (lh_seen k v d c n) (tab (FST q)))])))`;;

let LH_DEPTH_RESTORE = prove
 (`!k:num->A->bool h v d b tab D c t desc.
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
    (!q. D q ==> lh_track k h (b (FST q)) (desc q) (\n. t n q) (c q)) /\
    lh_observations k h v d b tab D c t
    ==> !n q. D q ==> lh_level_view k h v d b tab n q = t n q`,
  REWRITE_TAC[LH_OBSERVATIONS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN INDUCT_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `q:num#A list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num#A list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[LH_VIEW_STEP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_OBSERVE_STEP THEN
  EXISTS_TAC `D:num#A list->bool` THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_TRACK_SHOWS THEN
  MAP_EVERY EXISTS_TAC [`(desc:num#A list->A) i`;`\n. (t:num->num#A list->A) n i`] THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[ARITH_RULE `m <= n ==> m < SUC n`]);;

let LH_SEQUENCE_RESTORE = prove
 (`!k:num->A->bool h v d b tab D c t desc.
    oc_sizes k /\ 0 < h /\ lh_presents k h v d b tab /\
    (!q. D q ==> lh_track k h (b (FST q)) (desc q) (\n. t n q) (c q)) /\
    lh_observations k h v d b tab D c t
    ==> !q. D q ==> lh_sequence k h v d b tab q = lh_series k (\n. t n q)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_DEPTH_RESTORE) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_SEQUENCE] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[FUN_EQ_THM]);;
