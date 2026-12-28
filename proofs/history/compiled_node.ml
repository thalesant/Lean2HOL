(* The descriptor fixes the entire label at the output coordinate.
   This calculation is independent of the existence of any filling. *)
let LH_DIRECT_MAKE = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag desc s f.
    let q = lh_shape_index k v d owner result s in
    lh_direct_ready k h v d b tab cs rows /\ desc q IN lh_stage k h
    ==> lh_make k h (lh_direct_header k h v d b tab cs rows owner result tag desc q)
          (tag (lh_row_number k s)) (lh_stored k v d rows s f F) =
        lh_direct_node k h v d b tab rows owner result tag s f`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `q = lh_shape_index (k:num->A->bool) v d owner result s` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_DIRECT_READY]) THEN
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
      MATCH_MP_TAC LH_DIRECT_CARRIER THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`(b:num->A) (FST (q:num#A list))`;
    `lh_sequence (k:num->A->bool) h v d b tab q`;`(desc:num#A list->A) q`;
    `lh_code (k:num->A->bool) (lh_fiber (lh_direct_rules k h v d b tab cs rows owner result tag) q)`]
    LH_READ_HEADER_LABEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LH_DIRECT_CARRIER] THEN ASM_MESON_TAC[LH_KIND_PAIR];
    DISCH_TAC THEN ASM_SIMP_TAC[LH_DIRECT_HEADER; LH_MAKE; LH_DIRECT_NODE; LH_KIND_PAIR;
      ARITH_RULE `0 < h ==> ~(h = 0)`]]);;

let LH_COMPILED_NODE = new_definition
 `lh_compiled_node (k:num->A->bool) w e m r cap wide ps h vs d =
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let l = lh_leval r h and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    if l = 0 then (\s f. lh_star k)
    else lh_direct_node k l ev d (lh_original_label k l r vs)
           (lh_ordered_table wide (\i j. FST (pick i j))) rows
           (lh_row_index vs) result (lh_row_tag vs)`;;

let LH_DESCRIPTOR_CONNECTED = prove
 (`!k:num->A->bool w v e m r cap wide ps h vs d.
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> lh_connected k ev d (lh_row_range vs) rows (lh_row_index vs) result node c /\
        (!q. c q IN lh_class k (lh_leval r h) /\ lh_el k (c q) = lh_fiber sys q) /\
        (0 < lh_leval r h ==> lh_distinguishes k ev d rows sys) /\
        (!s f. lh_make k (lh_leval r h) (c (lh_shape_index k ev d (lh_row_index vs) result s))
            (lh_row_tag vs (lh_row_number k s)) (lh_stored k ev d rows s f F) = node s f)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;`r:num->num`;`cap:num`;
    `wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`d:num->A`] in
  REWRITE_TAC[LH_DESCRIPTOR_CODE; LH_COMPILED_NODE; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL args LH_COMPILED_PREDICATE) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PRED_RULES; LH_MAKE; LT];
    SUBGOAL_THEN `0 < lh_leval r h` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL (args @ [`\i:num. MAP (lh_eval (k:num->A->bool) v r d) (lh_fixed_args (EL i vs))`])
        LH_COMPILED_POSITIVE) THEN
    MP_TAC(ISPECL args LH_COMPILED_READY) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_DIRECT_RULES] THEN
    STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DIRECT_MAKE) THEN
    ASM_SIMP_TAC[LH_ORIGINAL_SMALL]]);;

(* Keep connectedness at c. Compare with the public code only at outputs
   and actual ports, without changing the function used by lh_wired. *)
let LH_CONNECTED_BOUNDARY = prove
 (`!k:num->A->bool ev d cs rows owner result tag node c public D h.
    let sys = lh_compact_rules k ev d cs rows owner result node in
    (!q. lh_el k (c q) = lh_fiber sys q) /\
    (!q. D q ==> c q = public q) /\
    (!s. s IN lh_shape_set k ev d cs rows ==>
       D (lh_shape_index k ev d owner result s) /\
       !x. x IN lh_shape_ports k ev d rows s ==> D (lh_shape_target k ev d rows s x)) /\
    (!s f. lh_make k h (c (lh_shape_index k ev d owner result s))
         (tag (lh_row_number k s)) (lh_stored k ev d rows s f F) = node s f)
    ==> !s. s IN lh_shape_set k ev d cs rows ==>
       let q = lh_shape_index k ev d owner result s in
       D q /\ c q = public q /\ lh_el k (public q) = lh_fiber sys q /\
       (!f. lh_make k h (public q) (tag (lh_row_number k s)) (lh_stored k ev d rows s f F) =
            node s f) /\
       (!x. x IN lh_shape_ports k ev d rows s ==>
           let z = lh_shape_target k ev d rows s x in
           D z /\ c z = public z /\ lh_el k (public z) = lh_fiber sys z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o check (is_imp o concl) o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;
