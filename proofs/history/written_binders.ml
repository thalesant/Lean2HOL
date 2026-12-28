(* The source checks binder domains at every split of the telescope. *)
let LH_WR_DOMAINS = new_definition
 `lh_wr_domains r cap p g es <=>
    !xs z ys. es = APPEND xs (CONS z ys)
      ==> ?a. z = lh_assume a /\ lh_form r cap p (APPEND g xs) a`;;

let LH_WR_DOMAIN_STEP = prove
 (`!z zs r cap p g. lh_wr_domains r cap p g (CONS z zs) ==>
     ?a. z = lh_assume a /\ lh_form r cap p g a /\
         lh_wr_domains r cap p (lh_ext g a) zs`,
  REWRITE_TAC[LH_WR_DOMAINS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`[]:lh_entry list`; `z:lh_entry`; `zs:lh_entry list`]) THEN
  REWRITE_TAC[APPEND; APPEND_NIL] THEN STRIP_TAC THEN EXISTS_TAC `a:lh_term` THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC
    [`xs:lh_entry list`; `u:lh_entry`; `ys:lh_entry list`] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
    [`CONS z (xs:lh_entry list)`; `u:lh_entry`; `ys:lh_entry list`]) THEN
  ASM_REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND]);;

let LH_WR_CONTEXT = prove
 (`!es e m r cap g. lh_derives e m r cap (lh_ctx g) /\
      lh_wr_domains r cap (lh_derives e m r cap) g es
    ==> lh_derives e m r cap (lh_ctx (APPEND g es)) /\
        lh_align r cap (lh_derives e m r cap) g es es`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND_NIL; CONJUNCT1 LH_ALIGN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_WR_DOMAIN_STEP) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:lh_term` (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `lh_derives e m r cap (lh_ctx (lh_ext g a))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ADD_ASSUMPTION; LH_FORM; LH_TYPE_EQ]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`e:lh_item list`; `m:num`; `r:num->num`; `cap:num`; `lh_ext g a`]) THEN
  ASM_REWRITE_TAC[LH_ALIGN_IDENTICAL] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND]);;

let LH_WR_PAIRS = new_definition
 `lh_wr_pairs r cap p g es ds <=>
    LENGTH es = LENGTH ds /\
    !xs z ys us w vs. es = APPEND xs (CONS z ys) /\ ds = APPEND us (CONS w vs) /\
      LENGTH xs = LENGTH us ==> ?a b. z = lh_assume a /\ w = lh_assume b /\
         lh_type_eq r cap p (APPEND g xs) a b`;;

let LH_WR_ALIGNMENT = prove
 (`!es ds r cap p g. lh_wr_pairs r cap p g es ds ==> lh_align r cap p g es ds`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ds:lh_entry list` list_CASES) THEN
  REWRITE_TAC[LH_WR_PAIRS; LH_ALIGN; LENGTH; NOT_SUC; SUC_INJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`[]:lh_entry list`; `h:lh_entry`; `t:lh_entry list`;
                              `[]:lh_entry list`; `h':lh_entry`; `t':lh_entry list`]) THEN
  REWRITE_TAC[APPEND; APPEND_NIL] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`; `b:lh_term`; `t':lh_entry list`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LH_WR_PAIRS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`CONS h (xs:lh_entry list)`; `z:lh_entry`; `ys:lh_entry list`;
                               `CONS h' (us:lh_entry list)`; `w:lh_entry`; `vs:lh_entry list`]) THEN
  ASM_REWRITE_TAC[LENGTH; LH_EXT; GSYM APPEND_ASSOC; APPEND]);;

let LH_WR_SIG = new_definition
 `lh_wr_sig ps vs v r cap p i pair <=>
    let es = lh_peer_tel ps vs v i and ds = FST pair in
    lh_wr_domains r cap p [] es /\ lh_wr_domains r cap p [] ds /\
    lh_wr_pairs r cap p [] es ds /\
    lh_type_eq r cap p [] (lh_peer_type ps vs v i) (lh_close ds (SND pair))`;;

let LH_WR_SIG_CHECK = prove
 (`!ps vs v r cap e n i pair.
    lh_wr_sig ps vs v r cap (lh_derives e n r cap) i pair
    ==> lh_stored_sig ps vs v r cap (lh_derives e n r cap) i pair`,
  REWRITE_TAC[LH_WR_SIG; LH_STORED_SIG; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LH_WR_ALIGNMENT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[REWRITE_RULE[APPEND; LH_EMPTY_CTX]
      (ISPECL [`lh_peer_tel ps vs v i`; `e:lh_item list`; `n:num`;
               `r:num->num`; `cap:num`; `[]:lh_entry list`] LH_WR_CONTEXT)];
    ASM_MESON_TAC[REWRITE_RULE[APPEND; LH_EMPTY_CTX]
      (ISPECL [`FST (pair:lh_entry list#lh_term)`; `e:lh_item list`; `n:num`;
               `r:num->num`; `cap:num`; `[]:lh_entry list`] LH_WR_CONTEXT)];
    ASM_MESON_TAC[LH_FORM; LH_TYPE_EQ; LH_ENDPOINTS; LH_HAS];
    ASM_MESON_TAC[LH_FORM; LH_TYPE_EQ; LH_ENDPOINTS; LH_HAS]]);;

let LH_WR_UNDER = prove
 (`!es r peers. lh_absent peers (lh_close (lh_tren r es) (lh_sort_tm lh_zero)) <=>
                lh_absent peers (lh_close es (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL
   [`lh_close es (lh_sort_tm lh_zero)`; `r:num->num`; `peers:num list`] LH_ABSENCE_RENAME) THEN
  REWRITE_TAC[LH_RENAME_AS_SUB; LH_CLOSE_SUB; LH_TREN; LH_SUB]);;
