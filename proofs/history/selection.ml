(* The selection sees only data available to a nonordinary handler.
   Neither a surrounding claim nor the caller's ceiling indexes it. *)
let LH_SELECT_CAP = new_definition
 `lh_select_cap e a = @b. lh_step_check lh_catalog b e a`;;

let LH_BACKS = new_definition
 `lh_backs e a s <=>
    lh_transaction lh_catalog e s (lh_select_cap e a) (FST a) (APPEND e (FST (SND a))) /\
    MEM (lh_grants s (FST (SND a))) (SND (SND a))`;;

let LH_SELECT_LEVELS = new_definition
 `lh_select_levels e a ns =
    @s. lh_backs e a s /\ list_of_seq s (LENGTH ns) = ns`;;

let LH_CAP_CHECK = prove
 (`!cap e a. lh_step_check lh_catalog cap e a
    ==> lh_step_check lh_catalog (lh_select_cap e a) e a`,
  REWRITE_TAC[LH_SELECT_CAP] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]);;

let LH_ROW_BACKING = prove
 (`!cap e a gs. lh_step_check lh_catalog cap e a /\ MEM gs (SND (SND a))
    ==> ?s. lh_backs e a s /\ gs = lh_grants s (FST (SND a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_CAP_CHECK) THEN
  REWRITE_TAC[LH_STEP_CHECK; GSYM ALL_MEM; LH_PAYLOAD; LH_BACKS] THEN
  ASM_MESON_TAC[]);;

let LH_BACKING_EXISTS = prove
 (`!cap e a. lh_step_check lh_catalog cap e a ==> ?s. lh_backs e a s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?gs. MEM gs (SND(SND (a:lh_tx#lh_item list#(lh_item list)list)))`
    STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_STEP_CHECK]) THEN ASM_MESON_TAC[MEM; list_CASES];
    ASM_MESON_TAC[LH_ROW_BACKING]]);;

let LH_BACKING_KEY = prove
 (`!cap e a c ns. lh_prepared e /\ lh_indexed e /\
    lh_step_check lh_catalog cap e a /\ MEM (lh_checked c ns) (lh_contribution a)
    ==> ?s t. lh_backs e a s /\ MEM (lh_sig c (LENGTH ns) t) (FST (SND a)) /\
              list_of_seq s (LENGTH ns) = ns`,
  REWRITE_TAC[LH_CONTRIBUTION; MEM_APPEND; LH_MEM_FLAT; I_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_ASSUM(CHOOSE_THEN (MP_TAC o CONJUNCT1 o REWRITE_RULE[LH_BACKS]) o
       MATCH_MP LH_BACKING_EXISTS) THEN
    ASM_MESON_TAC[LH_TX_SUPPORT; LH_FRESH_BATCH];
    MP_TAC(SPECL [`cap:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
      `x:lh_item list`] LH_ROW_BACKING) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `MEM (lh_checked c ns) (lh_grants s (FST(SND (a:lh_tx#lh_item list#(lh_item list)list))))` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LH_GRANT_ITEM; injectivity "lh_item"] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN ASM_MESON_TAC[]]);;

(* Keying the choice by the numerical list alone within a transaction
   makes repetitions and requests for different siblings identical. *)
let LH_SELECT_SUPPORTED = prove
 (`!e a ns. (?s. lh_backs e a s /\ list_of_seq s (LENGTH ns) = ns)
    ==> lh_backs e a (lh_select_levels e a ns) /\
        list_of_seq (lh_select_levels e a ns) (LENGTH ns) = ns`,
  REWRITE_TAC[LH_SELECT_LEVELS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[]);;

let LH_BACKS_ISSUE = prove
 (`!e a s c n t. lh_backs e a s /\ MEM (lh_sig c n t) (FST (SND a))
    ==> MEM (lh_checked c (list_of_seq s n)) (lh_contribution a)`,
  REWRITE_TAC[LH_BACKS; LH_CONTRIBUTION; MEM_APPEND; LH_MEM_FLAT; I_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISJ2_TAC THEN
  EXISTS_TAC `lh_grants s (FST(SND (a:lh_tx#lh_item list#(lh_item list)list)))` THEN
  ASM_REWRITE_TAC[LH_GRANT_ITEM] THEN ASM_MESON_TAC[]);;

let LH_HISTORY_SELECTION = prove
 (`!cap e a c ns. lh_prepared e /\ lh_indexed e /\
    lh_step_check lh_catalog cap e a /\ MEM (lh_checked c ns) (lh_contribution a)
    ==> let r = lh_select_levels e a ns in
        lh_backs e a r /\ list_of_seq r (LENGTH ns) = ns /\
        (?t. MEM (lh_sig c (LENGTH ns) t) (FST (SND a))) /\
        (!d t. MEM (lh_sig d (LENGTH ns) t) (FST (SND a))
               ==> MEM (lh_checked d ns) (lh_contribution a))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_BACKING_KEY) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `ns:num list`] LH_SELECT_SUPPORTED) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[LH_BACKS_ISSUE]]);;

let LH_SHORT_KEY = prove
 (`!r s:num->num m n. m <= n /\ list_of_seq r n = list_of_seq s n
    ==> list_of_seq r m = list_of_seq s m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_REWRITE_TAC I [LIST_EQ] THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `list_of_seq (r:num->num) n = list_of_seq s n` THEN
  DISCH_THEN(MP_TAC o AP_TERM `EL i:num list->num`) THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ]);;

let LH_SELECT_RESTRICT = prove
 (`!e a s m n. lh_backs e a s /\ m <= n
    ==> let r = lh_select_levels e a (list_of_seq s n) in
        let b = lh_select_levels e a (list_of_seq r m) in
        lh_backs e a r /\ lh_backs e a b /\
        b = lh_select_levels e a (list_of_seq s m) /\
        list_of_seq r n = list_of_seq s n /\
        list_of_seq b m = list_of_seq r m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. lh_backs e a (lh_select_levels e a (list_of_seq s j)) /\
    list_of_seq (lh_select_levels e a (list_of_seq s j)) j = list_of_seq s j`
    ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL [`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
       `list_of_seq (s:num->num) j`] LH_SELECT_SUPPORTED) THEN
    REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `list_of_seq (lh_select_levels e a (list_of_seq s n)) m = list_of_seq s m`
    (fun th -> ASM_REWRITE_TAC[th]) THEN ASM_MESON_TAC[LH_SHORT_KEY]);;

let LH_SELECT_SCOPED = prove
 (`!e a s k:num->A->bool w d m n t.
    lh_backs e a s /\ m <= n /\ lh_uscope m t
    ==> let r = lh_select_levels e a (list_of_seq s n) in
        let b = lh_select_levels e a (list_of_seq r m) in
        lh_eval k w b d t = lh_eval k w r d t /\
        lh_eval k w r d t = lh_eval k w s d t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u v:num->num. list_of_seq u m = list_of_seq v m ==>
      lh_eval (k:num->A->bool) w u d t = lh_eval k w v d t` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`u:num->num`;
       `d:num->A`;`m:num`;`t:lh_term`] LH_KEY_EVAL) THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:num->num`;
       `d:num->A`;`m:num`;`t:lh_term`] LH_KEY_EVAL) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
     `s:num->num`;`m:num`;`n:num`] LH_SELECT_RESTRICT) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LH_SHORT_KEY]);;

let LH_BACKED_INSTALL = prove
 (`!e a s m fs ks hits wide vs packs.
    lh_backs e a s /\ FST a = lh_inductives m fs ks hits wide vs packs
    ==> lh_install e m s (lh_select_cap e a) fs ks hits wide vs packs
          (APPEND e (FST (SND a)))`,
  REWRITE_TAC[LH_BACKS] THEN MESON_TAC[LH_TRANSACTION]);;

let LH_PEER_BASE = prove
 (`!e a s m fs ks hits wide vs packs n v peers tys rows.
    lh_backs e a s /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n v peers tys rows) packs
    ==> let r = lh_select_levels e a (list_of_seq s n) in
        let b = lh_select_levels e a (list_of_seq r m) in
        m <= n /\ b = lh_select_levels e a (list_of_seq s m) /\
        list_of_seq b m = list_of_seq r m /\
        lh_install e m b (lh_select_cap e a) fs ks hits wide vs packs
          (APPEND e (FST (SND a))) /\
        lh_pack_ok (APPEND e (lh_permit r (lh_skeleton m fs vs)))
          (APPEND e (lh_permit r (lh_headers m wide))) m r (lh_select_cap e a)
          (lh_pars (HD fs)) (lh_height (HD fs)) wide vs (lh_peers n v peers tys rows)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u. lh_backs e a u ==>
    lh_pack_ok (APPEND e (lh_permit u (lh_skeleton m fs vs)))
      (APPEND e (lh_permit u (lh_headers m wide))) m u (lh_select_cap e a)
      (lh_pars (HD fs)) (lh_height (HD fs)) wide vs (lh_peers n v peers tys rows)`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
      `u:num->num`;`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
      `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] LH_BACKED_INSTALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP LH_INSTALL_SPLIT) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `m <= n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s:num->num`) THEN ASM_REWRITE_TAC[LH_PACK_OK] THEN
    MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `s:num->num`;`m:num`;`n:num`] LH_SELECT_RESTRICT) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_MESON_TAC[LH_BACKED_INSTALL]);;

(* The foreign example has no archive at a caller with parameter one.
   Selection recovers the actual formal zero from its grant instead. *)
let LH_SELECT_FOREIGN = prove
 (`lh_backs [] lh_level_record (lh_select_levels [] lh_level_record [0]) /\
   lh_select_levels [] lh_level_record [0] 0 = 0`,
  MP_TAC(SPECL [`1`;`[]:lh_item list`;`lh_level_record`;`4`;`[0]`] LH_HISTORY_SELECTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LH_PREPARED; LH_INDEXED; LH_REGISTER; LH_LISTED; LH_BOUND_NAMES;
       LH_ENV_SUPPORT; LH_EXPORT; MEM] THEN
    MP_TAC(SPEC `lh_catalog` LH_LEVEL_ADMIT) THEN
    REWRITE_TAC[LH_PROGRAM; LH_LEVEL_RECORD; LH_CONTRIBUTION; FST; SND;
      LH_CONCAT_MAP; ITLIST; I_THM; APPEND; MEM] THEN MESON_TAC[];
    REWRITE_TAC[LET_DEF; LET_END_DEF; LENGTH; list_of_seq; CONS_11; APPEND] THEN
    MESON_TAC[]]);;
