(* Run one step with an arbitrary table of public codes. In particular this
   table need not have been constructed by the current least fixed point. *)
let LH_DECODED = new_definition
 `lh_decoded (k:num->A->bool) (c:I->A) = {q | SND q IN lh_el k (c (FST q))}`;;

let LH_ROW_FIELDS = new_definition
 `lh_row_fields (k:num->A->bool) v d rows c s =
    lh_actual_fields k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
      (c o lh_shape_target k v d rows s)`;;

let LH_FROM_ROWS = new_definition
 `lh_from_rows (k:num->A->bool) v d b cs rows owner result tag profile fields q z <=>
    ?s ys. s IN lh_shape_set k v d cs rows /\ q = lh_shape_index k v d owner result s /\
           fields s ys /\
           z = lh_node k (lh_tuple k [b (FST q);profile q;lh_nat k (tag (lh_row_number k s))]) ys`;;

let LH_ROW_WIRING = prove
 (`!k:num->A->bool h v d b tab cs rows owner result D c s.
    lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D /\
    (!q. D q ==> c q IN lh_class k h) /\
    s IN lh_shape_set k v d cs rows /\ D (lh_shape_index k v d owner result s)
    ==> lh_wired k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
                 (c o lh_shape_target k v d rows s)`,
  REWRITE_TAC[LH_DIRECT_READY; LH_TARGETS; LH_SHAPE_PORTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_CHOICE_WIRED THEN
  MAP_EVERY EXISTS_TAC [`h:num`;`h:num`] THEN ASM_REWRITE_TAC[LE_REFL; o_THM] THEN
  ASM_MESON_TAC[LH_SHAPE_LAYOUT]);;

let LH_PUBLIC_STEP = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag D c q z.
    lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D /\
    (!i. D i ==> c i IN lh_class k h) /\ D q
    ==> (lh_gen_step (lh_direct_rules k h v d b tab cs rows owner result tag)
                     (lh_decoded k c) (q,z) <=>
         lh_from_rows k v d b cs rows owner result tag (lh_sequence k h v d b tab)
                      (lh_row_fields k v d rows c) q z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `oc_sizes (k:num->A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DIRECT_READY]; ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN lh_shape_set (k:num->A->bool) v d cs rows /\
                     q = lh_shape_index k v d owner result s ==>
      lh_wired k v d (rows (lh_row_number k s)) 0 (SND (lh_unpair k s))
               (c o lh_shape_target k v d rows s)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_ROW_WIRING THEN
    MAP_EVERY EXISTS_TAC [`h:num`;`b:num->A`;`tab:num->(lh_slot list)list`;`cs:num->bool`;
      `owner:num->num`;`result:num->lh_term list`;`D:num#A list->bool`] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_GEN_STEP; LH_DIRECT_RULES; LH_COMPACT_RULES; LH_SHAPE_RULES; LH_ENABLED;
    LH_POSITIONS; LH_INPUT_AT; LH_OUT; EXISTS_PAIR_THM;
    LH_FROM_ROWS; PAIR_EQ; LH_DIRECT_NODE; LH_KIND_PAIR; APPEND; LH_ROW_FIELDS] THEN
  REWRITE_TAC[LH_DECODED; IN_ELIM_THM] THEN EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `s:A` MP_TAC) THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`s:A`;`lh_stored (k:num->A->bool) v d rows s f F`] THEN
    ASM_REWRITE_TAC[LH_STORED] THEN
    MP_TAC(ISPECL [`(rows:num->lh_slot list) (lh_row_number (k:num->A->bool) s)`;
      `k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;`0`;
      `SND (lh_unpair (k:num->A->bool) s)`;`(c:num#A list->A) o lh_shape_target k v d rows s`;
      `f:A->A`] LH_FIELD_UNPACK) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_SHAPE_PORTS]) THEN ASM_SIMP_TAC[o_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `ys:A list` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`s:A`;`lh_child_at (k:num->A->bool) (rows (lh_row_number k s)) 0 ys`] THEN
    ASM_REWRITE_TAC[LH_STORED; LH_SHAPE_PORTS] THEN
    MP_TAC(ISPECL [`(rows:num->lh_slot list) (lh_row_number (k:num->A->bool) s)`;
      `k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;`0`;
      `SND (lh_unpair (k:num->A->bool) s)`;`(c:num#A list->A) o lh_shape_target k v d rows s`;
      `ys:A list`] LH_FIELD_REPACK) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[o_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]]);;

let LH_GENERATED_FALLS = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag D.
    lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D
    ==> lh_falls k (lh_direct_rules k h v d b tab cs rows owner result tag) D
             (lh_generated (lh_direct_rules k h v d b tab cs rows owner result tag))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_DIRECT_FALLS THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`(b:num->A) (FST (q:num#A list))`;
     `lh_sequence (k:num->A->bool) h v d b tab q`;
     `lh_code k (lh_fiber (lh_direct_rules (k:num->A->bool) h v d b tab cs rows owner result tag) q)`;
     `z:A`] LH_CARRIER_VALUES) THEN
  ASM_SIMP_TAC[LH_DIRECT_PACK; LH_DIRECT_CARRIER] THEN REWRITE_TAC[LH_FIBER; IN_ELIM_THM] THEN
  ASM_MESON_TAC[LH_DIRECT_READY]);;

let LH_DECODED_FIBERS = prove
 (`!k:num->A->bool s:(I,A,A,W)lh_system D C c.
    oc_sizes k /\ lh_falls k s D (lh_decoded k c) /\ lh_falls k s D (lh_generated s) /\
    (!q z. D q ==> (z IN lh_el k (c q) <=>
      if C q then lh_gen_step s (lh_decoded k c) (q,z) else z IN lh_fiber s q))
    ==> !q. D q ==> lh_el k (c q) = lh_fiber s q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`s:(I,A,A,W)lh_system`;`D:I->bool`;`C:I->bool`;
    `lh_decoded (k:num->A->bool) (c:I->A)`] LH_UNIQUE_DATA) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; LH_DECODED; IN_ELIM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_FIBER; LH_DECODED; IN_ELIM_THM]) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; LH_DECODED; IN_ELIM_THM; LH_FIBER; EXTENSION] THEN
    MESON_TAC[]]);;

(* The old cases are expressed with their own list of permissible fields.
   Relate those lists by the written-row theorem and telescope transport,
   independently of any assumption about membership in the new fibers. *)
let LH_PRIOR_ROWS = new_definition
 `lh_prior_rows (k:num->A->bool) v d b cs rows owner result tag D C c t fields <=>
    (!s. s IN lh_shape_set k v d cs rows /\ D (lh_shape_index k v d owner result s) /\
         C (lh_shape_index k v d owner result s)
         ==> !ys. fields s ys <=> lh_row_fields k v d rows c s ys) /\
    (!q z. D q /\ C q ==> (z IN lh_el k (c q) <=>
      lh_from_rows k v d b cs rows owner result tag (\i. lh_series k (\n. t n i)) fields q z))`;;

let LH_COPY_EQUATION = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag D C c t fields.
    lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D /\
    (!i. D i ==> c i IN lh_class k h) /\
    (!q. D q ==> lh_sequence k h v d b tab q = lh_series k (\n. t n q)) /\
    lh_prior_rows k v d b cs rows owner result tag D C c t fields
    ==> !q z. D q /\ C q ==> (z IN lh_el k (c q) <=>
         lh_gen_step (lh_direct_rules k h v d b tab cs rows owner result tag)
                     (lh_decoded k c) (q,z))`,
  REWRITE_TAC[LH_PRIOR_ROWS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`v:(num->A)->lh_term->A`;`d:num->A`;`b:num->A`;
    `tab:num->(lh_slot list)list`;`cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;
    `result:num->lh_term list`;`tag:num->num`;`D:num#A list->bool`;`c:num#A list->A`;
    `q:num#A list`;`z:A`] LH_PUBLIC_STEP) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LH_FROM_ROWS] THEN ASM_SIMP_TAC[] THEN
  REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN ASM_MESON_TAC[]);;

let LH_RESTORE_DATA = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag D C c t desc fields.
    lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D /\
    (!q. D q ==> lh_track k h (b (FST q)) (desc q) (\n. t n q) (c q)) /\
    lh_observations k h v d b tab D c t /\
    lh_prior_rows k v d b cs rows owner result tag D C c t fields /\
    (!q. D q /\ ~C q ==> lh_el k (c q) =
       lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q)
    ==> !q. D q ==>
       lh_sequence k h v d b tab q = lh_series k (\n. t n q) /\
       lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q = lh_el k (c q) /\
       lh_direct_header k h v d b tab cs rows owner result tag desc q = c q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `oc_sizes (k:num->A->bool) /\ 0 < h /\ lh_presents k h v d b tab`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_DIRECT_READY]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. (D:num#A list->bool) q ==>
    lh_sequence (k:num->A->bool) h v d b tab q = lh_series k (\n. t n q)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SEQUENCE_RESTORE THEN
    MAP_EVERY EXISTS_TAC [`c:num#A list->A`; `desc:num#A list->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. (D:num#A list->bool) q ==> lh_el k (c q) =
    lh_fiber (lh_direct_rules (k:num->A->bool) h v d b tab cs rows owner result tag) q`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_DECODED_FIBERS THEN EXISTS_TAC `C:num#A list->bool` THEN
    ASM_SIMP_TAC[LH_GENERATED_FALLS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LH_DIRECT_FALLS THEN ASM_REWRITE_TAC[LH_DECODED; IN_ELIM_THM] THEN
      ASM_MESON_TAC[LH_TRACK_DATA]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`v:(num->A)->lh_term->A`;`d:num->A`;
        `b:num->A`;`tab:num->(lh_slot list)list`;`cs:num->bool`;`rows:num->lh_slot list`;
        `owner:num->num`;`result:num->lh_term list`;`tag:num->num`;`D:num#A list->bool`;
        `C:num#A list->bool`;`c:num#A list->A`;`t:num->num#A list->A`;
        `fields:A->A list->bool`] LH_COPY_EQUATION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_TRACK_DATA]; ASM_MESON_TAC[]]; ASM_SIMP_TAC[]];
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LH_DIRECT_HEADER; LH_KIND_PAIR] THEN
    ASM_MESON_TAC[LH_TRACK_DATA]]);;
