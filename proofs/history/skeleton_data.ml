let LH_SKELETON_SIGNATURES = prove
 (`!e m b fs vs f c.
    let out = APPEND e (lh_permit b (lh_skeleton m fs vs)) in
    lh_prepared e /\ lh_fresh e (lh_names fs) /\ MEM f fs /\ MEM c (lh_ctors f)
    ==> (!i t. MEM (lh_sig (lh_cname c) i t) out <=> i = m /\ t = lh_con_type m f c) /\
        (!i t. MEM (lh_sig (lh_name f) i t) out <=> i = m /\ t = lh_header f) /\
        (!ns. MEM (lh_checked (lh_cname c) ns) out ==> list_of_seq b m = ns)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`e:lh_item list`;`m:num`;`fs:lh_family list`;`vs:lh_view list`;
    `[]:lh_pack list`;`f:lh_family`] in
  MP_TAC(GENL [`i:num`;`t:lh_term`]
    (SPECL (args @ [`c:lh_ctor`;`i:num`;`t:lh_term`]) LH_BLOCK_CTOR_SIGNATURE)) THEN
  MP_TAC(GENL [`i:num`;`t:lh_term`] (SPECL (args @ [`i:num`;`t:lh_term`]) LH_BLOCK_SIGNATURE)) THEN
  ASM_REWRITE_TAC[LH_BLOCK_ITEMS; LH_CONCAT_MAP; ITLIST; APPEND_NIL; LH_FRESH; PAIRWISE;
    MEM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_FRESH]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_fresh e [lh_cname c] /\ lh_fresh e [lh_name f]` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`e:lh_item list`;`m:num`;`fs:lh_family list`;`vs:lh_view list`]
     LH_SKELETON_FRESH) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LH_FRESH]; ALL_TAC] THEN
    REWRITE_TAC[LH_FRESH_BATCH] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!ns. ~MEM (lh_checked (lh_cname c) ns) e` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER; LH_FRESH_KEY]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM; distinctness "lh_item";
     injectivity "lh_item"] THEN
  ASM_MESON_TAC[LH_FRESH_ONE; LH_SKELETON_ITEMS; distinctness "lh_item"]);;

let LH_SKELETON_SUPPORT = prove
 (`!e m b fs vs. lh_vocab (APPEND e (lh_permit b (lh_headers m fs))) SUBSET
        lh_vocab (APPEND e (lh_permit b (lh_skeleton m fs vs)))`,
  REWRITE_TAC[SUBSET] THEN REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_HEADER_VOCAB) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [MP_TAC(SPECL [`e:lh_item list`;`lh_permit b (lh_skeleton m fs vs)`] LH_VOCAB_APPEND) THEN
    ASM_MESON_TAC[SUBSET];
    REWRITE_TAC[LH_VOCAB; IN_ELIM_THM; MEM_APPEND; LH_PERMIT; LH_GRANT_ITEM] THEN
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`lh_name f`;`list_of_seq (b:num->num) m`] THEN
    ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`lh_name f`;`m:num`;`lh_header f`] THEN
    REWRITE_TAC[LH_SKELETON_ITEMS] THEN ASM_MESON_TAC[]]);;

let LH_SKELETON_DATA = prove
 (`!k:num->A->bool e m b cap fs ps h vs w v y.
    let root = APPEND e (lh_permit b (lh_headers m fs)) in
    let out = APPEND e (lh_permit b (lh_skeleton m fs vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_check_families e m b cap fs ps h /\ lh_live k root v /\
    lh_agrees (lh_vocab e) w v /\ lh_agrees (lh_vocab e) w y /\ lh_agrees (lh_vocab root) v y /\
    (!f. MEM f fs ==>
       lh_owner_laws k w v m b ps h f /\
       (!j. j < LENGTH (lh_ctors f) ==>
            y (lh_global (lh_cname (EL j (lh_ctors f))) (list_of_seq b m)) [] =
              lh_constructor k v m b h f j (EL j (lh_ctors f))) /\
       (!i x. y (lh_projection (lh_name f) i) [x] = lh_select_field k i x))
    ==> lh_ctor_data k y out`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared e /\ lh_fresh e (lh_names fs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_CHECK_FAMILIES]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`b:num->num`;`fs:lh_family list`;`vs:lh_view list`]
    LH_SKELETON_KEYS) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_CTOR_DATA] THEN GEN_TAC THEN DISCH_THEN DISJ_CASES_TAC THENL
   [MATCH_MP_TAC LH_EARLIER_CTOR THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`] THEN
    ASM_REWRITE_TAC[LH_VOCAB_APPEND]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o check (is_imp o concl) o SPEC `f:lh_family`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`b:num->num`;`fs:lh_family list`;`vs:lh_view list`;
     `f:lh_family`;`EL j (lh_ctors f)`] LH_SKELETON_SIGNATURES) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_SIMP_TAC[MEM_EL]; STRIP_TAC] THEN
  MP_TAC(ISPEC `EL j (lh_ctors f)` (cases "lh_ctor")) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `qs:lh_entry list`
    (X_CHOOSE_THEN `ds:lh_entry list` (X_CHOOSE_THEN `js:lh_term list` ASSUME_TAC)))) THEN
  REWRITE_TAC[LH_KEEPS_CTOR] THEN GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`c:num`;`qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`] THEN
  SUBGOAL_THEN `list_of_seq (b:num->num) m = ns` (SUBST_ALL_TAC o SYM) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_CTOR_SITE; LET_DEF; LET_END_DEF; LH_SKELETON_SUPPORT] THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:num`) THEN
  ASM_REWRITE_TAC[LH_CNAME] THEN ASM_MESON_TAC[LH_CNAME]);;
