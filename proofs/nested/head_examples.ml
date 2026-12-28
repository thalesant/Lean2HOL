(* Tag.mk and opaque wrap have the same erased value. The method
   returns field zero. Only a visible constructor can supply that field. *)
let LH_TAG_OBSERVATION = prove
 (`!k:num->A->bool w r N J G d p j a b js.
    let mk = (lh_star k,lh_build_notes j [a] {(0,lh_stop b js)}) in
    let opaque = (lh_star k,{}:A lh_note->bool) in
    let reader = lh_row_notes k w r N J G d p (lh_var 0) in
    FST mk = FST opaque /\
    lh_read_notes j (SND mk) reader = {lh_stop b js} /\
    lh_read_notes j (SND opaque) reader = {} /\
    ~(lh_stop b js IN lh_read_notes j (SND opaque) reader)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND] THEN
  SIMP_TAC[LH_READ_BUILD; LH_ROW_FLOW] THEN
  REWRITE_TAC[LH_ROW_NOTES; LH_NOTES; LH_FIELD_NOTES; LENGTH; LH_SLICE;
    LH_READ_NOTES; EXTENSION; IN_ELIM_THM; IN_SING; PAIR_EQ; NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[IN_ELIM_THM; IN_SING; PAIR_EQ]);;

(* The extra instructions can return a mark from a method even on
   an opaque subject. On a constructed Pack, projection returns the
   first field when the method asks for it. *)
let LH_FLAG_AND_PACK = prove
 (`!k:num->A->bool w r N J G d p a b i js s j.
    p 0 = {lh_stop i js} ==>
      lh_row_notes k w r N J G d p (lh_var 0) [] {} = {lh_stop i js} /\
      lh_row_notes k w r N J G d p (lh_var 2) [a;b] s = {lh_stop i js} /\
      lh_row_notes k w r N J G d p (lh_var 1) [a;b] s =
        lh_select_notes j 0 (lh_build_notes j [a;b] s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LH_ROW_NOTES; LH_NOTES; LH_FIELD_NOTES; LENGTH; LH_SELECT_BUILD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let LH_NO_STRUCTURE_SHORTCUT = prove
 (`!f c t e m r cap p g us qs xs z z' carrier.
    let a = lh_special_pair f c t in
    ~(z = z') ==>
    ~lh_major_mode e m r cap p g [a] a (lh_row_ctor [a] 0) (lh_row_shapes [a] 0)
      us qs xs z z' carrier`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SPECIAL_MAJOR]);;

let LH_DEPENDENT_BRANCH = prove
 (`!k:num->A->bool a B i I x y ds b js.
    lh_follow k (lh_product_notes a (lh_el k a)
        (\u. lh_product_notes (B u) (lh_el k (B u)) (\v. {lh_stop i (I u v)})))
      [x;y] ds b js <=>
    x IN lh_el k a /\ y IN lh_el k (B x) /\ ds = [a;B x] /\ b = i /\ js = I x y`,
  REWRITE_TAC[LH_FOLLOW_PRODUCT; LH_FOLLOW_END] THEN MESON_TAC[]);;

let LH_MISSING_INPUT = prove
 (`!k:num->A->bool a B i I x. lh_el k (B x) = {} ==>
    ~(?y ds b js. lh_follow k (lh_product_notes a (lh_el k a)
          (\u. lh_product_notes (B u) (lh_el k (B u)) (\v. {lh_stop i (I u v)})))
        [x;y] ds b js)`,
  SIMP_TAC[LH_DEPENDENT_BRANCH; NOT_IN_EMPTY]);;

let LH_STRADDLING_HEAD = prove
 (`!s f us ys j vs. s 0 = lh_call f us ys ==>
    lh_sub s (lh_apply (lh_var 0) (lh_const_tm j vs)) =
      lh_call f us (APPEND ys [lh_const_tm j vs]) /\
    lh_inherited [j] s (lh_apply (lh_var 0) (lh_const_tm j vs))
       f us (APPEND ys [lh_const_tm j vs])`,
  REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_SUB; LH_CALL; LH_APPS_APPEND; LH_APPS];
    REWRITE_TAC[LH_INHERITED] THEN MAP_EVERY EXISTS_TAC [`0`;
      `lh_apply (lh_var 0) (lh_const_tm j vs)`] THEN
    REWRITE_TAC[LH_PIECE_REFL; LH_ABSENT; MEM] THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`;`[lh_const_tm j vs]`;`ys:lh_term list`] THEN
    ASM_REWRITE_TAC[LH_APPS; NOT_CONS_NIL; ITER; MAP; LH_SUB]]);;
