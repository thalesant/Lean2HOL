(* The endpoint at every recursive field now comes from the same
   installed temporary group. There is no alignment assumption. *)
let LH_BLOCK_WIRES = prove
 (`!zs k:num->A->bool v e exp m r cap fs ps h g u i js ss slots ts d x code.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
        fs ps h g ps u i js zs ss slots ts /\
    x IN lh_choices k (lh_eval k v r) d slots
    ==> let b = code o lh_port_target k (lh_eval k v r) d slots 0 x in
        lh_wired k (lh_eval k v r) d slots 0 x b /\
        lh_aligned k v r m fs ps (LENGTH ps) d d slots 0 x b`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `b = (code:num#A list->A) o lh_port_target (k:num->A->bool) (lh_eval k v r) d slots 0 x` THEN
  SUBGOAL_THEN `lh_wired (k:num->A->bool) (lh_eval k v r) d slots 0 x b` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_CHOICE_WIRED THEN MAP_EVERY EXISTS_TAC [`lh_layout_height r cap h`;`lh_leval r h`] THEN
    EXPAND_TAC "b" THEN ASM_REWRITE_TAC[o_THM; LH_LAYOUT_HEIGHT] THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[LT_0] THEN ASM_MESON_TAC[LH_FIELD_CAP];
      ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[LH_FIELD_BOUNDS; ARITH_RULE `~(h = 0) ==> 0 < h`]];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC LH_WIRE_ALIGNED THEN
  MAP_EVERY EXISTS_TAC [`zs:lh_entry list`;`e:lh_item list`;`exp:lh_item list`;`cap:num`;
    `lh_derives exp m r cap`;`h:lh_level`;`g:lh_entry list`;`ps:lh_entry list`;`u:num->num`;
    `i:num`;`js:lh_term list`;`ss:lh_shape list`;`ts:lh_term list`;`d:num->A`;`code:num#A list->A`] THEN
  ASM_REWRITE_TAC[LH_TRACK_START; LH_FULL_PARAMS; LE_REFL; SUB_REFL] THEN
  EXPAND_TAC "b" THEN REWRITE_TAC[LH_SHIFTED; FUN_EQ_THM; o_THM; ADD_CLAUSES; LH_LINKS]);;

let LH_ROW_REALIZED = prove
 (`!zs k:num->A->bool v e exp m r cap fs ps h i js ss slots ts d x code.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap fs ps h /\
    lh_fits k v r ps d /\ lh_completes k v r m fs ps d code /\
    (!q. code q IN lh_class k (lh_leval r h)) /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
        fs ps h ps ps I i js zs ss slots ts /\
    x IN lh_choices k (lh_eval k v r) d slots
    ==> let b = code o lh_port_target k (lh_eval k v r) d slots 0 x in
        lh_wired k (lh_eval k v r) d slots 0 x b /\
        (!ys. lh_actual_fields k (lh_eval k v r) d slots 0 x b ys <=>
        lh_match_given k slots x ys /\ ?u. lh_walk_fields k v r d zs ys u)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`ps:lh_entry list`;`I:num->num`;`i:num`;`js:lh_term list`;`ss:lh_shape list`;
    `slots:lh_slot list`;`ts:lh_term list`;`d:num->A`;`x:A`;`code:num#A list->A`] LH_BLOCK_WIRES) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN MATCH_MP_TAC (REWRITE_RULE[I_O_ID] (ISPECL
    [`zs:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;`exp:lh_item list`;
     `m:num`;`r:num->num`;`cap:num`;`lh_derives e m r cap`;`fs:lh_family list`;
     `ps:lh_entry list`;`h:lh_level`;`ps:lh_entry list`;`ps:lh_entry list`;`I:num->num`;
     `i:num`;`js:lh_term list`;`ss:lh_shape list`;`slots:lh_slot list`;`ts:lh_term list`]
     LH_WRITTEN_ROW)) THEN ASM_REWRITE_TAC[]);;
