(* Pick compact syntax from source evidence before evaluating a
   parameter tuple. No semantic property enters the choice predicate. *)
let LH_PICK_ROW = new_definition
 `lh_pick_row e exp m r cap wide ps h vs i j =
    @u. lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
         wide ps h ps ps I i (lh_results (EL j (lh_ctors (EL i wide))))
         (lh_fields (EL j (lh_ctors (EL i wide)))) (EL j (lh_shapes (EL i vs)))
         (FST u) (SND u)`;;

let LH_PICK_TRACE = prove
 (`!e exp m r cap wide ps h vs i j.
    lh_positive e exp m r cap wide ps h vs /\ i < LENGTH wide /\
    j < LENGTH (lh_ctors (EL i wide))
    ==> let u = lh_pick_row e exp m r cap wide ps h vs i j in
        lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
          wide ps h ps ps I i (lh_results (EL j (lh_ctors (EL i wide))))
          (lh_fields (EL j (lh_ctors (EL i wide)))) (EL j (lh_shapes (EL i vs)))
          (FST u) (SND u)`,
  REWRITE_TAC[LH_POSITIVE; LET_DEF; LET_END_DEF; LH_PICK_ROW] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC SELECT_CONV THEN
  REWRITE_TAC[EXISTS_PAIR_THM; FST; SND; GSYM LH_FIELD_RECOVER] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_ORDERED_AT) THEN ASM_MESON_TAC[]);;

let LH_PICK_LAYOUT = prove
 (`!k:num->A->bool w e exp m r cap wide ps h vs d i j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\ i < LENGTH wide /\
    j < LENGTH (lh_ctors (EL i wide))
    ==> lh_layout k (lh_eval k w r) (lh_layout_height r cap h) d
          (FST (lh_pick_row e exp m r cap wide ps h vs i j))`,
  REWRITE_TAC[LH_LAYOUT_HEIGHT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;
    `cap:num`;`wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;
    `i:num`;`j:num`] LH_PICK_TRACE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[LH_FIELD_CAP];
    ASM_MESON_TAC[LH_FIELD_BOUNDS; ARITH_RULE `~(h = 0) ==> 0 < h`]]);;

let LH_ROW_RANGE = new_definition
 `lh_row_range vs = {z | z < LENGTH (lh_rows vs)}`;;

let LH_ROW_INDEX = new_definition
 `lh_row_index vs z = FST (EL z (lh_rows vs))`;;

let LH_ROW_TAG = new_definition
 `lh_row_tag vs z = SND (EL z (lh_rows vs))`;;

let LH_AT_ROW = new_definition
 `lh_at_row vs (pick:num->num->lh_slot list#lh_term list) z =
    pick (lh_row_index vs z) (lh_row_tag vs z)`;;

let LH_ROW_RANGE_AT = prove
 (`!vs z. z IN lh_row_range vs ==> lh_row_at vs (lh_row_index vs z) z (lh_row_tag vs z)`,
  REWRITE_TAC[LH_ROW_RANGE; IN_ELIM_THM; LH_ROW_INDEX; LH_ROW_TAG; LH_ROW_AT; PAIR]);;

let LH_CHOSEN_TRACE = prove
 (`!e exp m r cap wide ps h vs z.
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ z IN lh_row_range vs
    ==> let u = lh_at_row vs (lh_pick_row e exp m r cap wide ps h vs) z in
        let i = lh_row_index vs z and j = lh_row_tag vs z in
        lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
          wide ps h ps ps I i (lh_results (lh_row_ctor vs z))
          (lh_fields (EL j (lh_ctors (EL i wide)))) (lh_row_shapes vs z)
          (FST u) (SND u)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_AT_ROW] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`wide:lh_family list`;`vs:lh_view list`;`lh_row_index vs z`;`z:num`;
                   `lh_row_tag vs z`] LH_WIDE_ROW) THEN
  ASM_SIMP_TAC[LH_ROW_RANGE_AT] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;
    `cap:num`;`wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;
    `lh_row_index vs z`;`lh_row_tag vs z`] LH_PICK_TRACE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]);;
