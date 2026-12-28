let LH_WRITTEN_COMPARE = prove
 (`!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n t d h u j.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j
    ==> lh_decorated k w r0 N J G d h t =
        lh_decorated k v r N K H u j (lh_special_term s rho n t)`,
  REWRITE_TAC[LH_DECORATED; PAIR_EQ; LH_SCAN_OBSERVERS; LH_VISIBLE_AT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_RAW_COMPARE THEN
  MAP_EVERY EXISTS_TAC [`x:num->A`;`y:num->A`;`p0:lh_level list#num`;`e:lh_item list`;
    `old:num list`;`q0:lh_instance->num->num`;`hits0:lh_hit list`;`m:num`;
    `keys:lh_symbol->bool`] THEN ASM_REWRITE_TAC[]);;

let LH_EXPANDED_COMPARE = prove
 (`!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n t d h u j.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j
    ==> lh_decorated k w r0 N J G d h (lh_scanned_term e old p0 q0 n t) =
        lh_decorated k v r N K H u j (lh_special_term s rho n t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL LH_WRITTEN_COMPARE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_OBSERVERS]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_VISIBLE_AT]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_DOMAIN]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_INPUTS]) THEN
  REWRITE_TAC[LH_DECORATED; PAIR_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_SCANNED_VALUE THEN
    MAP_EVERY EXISTS_TAC [`hits0:lh_hit list`;`x:num->A`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_OLD_NOTES THEN
    MAP_EVERY EXISTS_TAC [`hits0:lh_hit list`;`fs:lh_family list`;`ps:lh_entry list`;
      `ks:lh_instance list`;`x:num->A`] THEN ASM_REWRITE_TAC[]]);;

let LH_SELECTED_COMPARE = prove
 (`!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n t d h u j.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j /\
    lh_target_at now later p q hits s rho B n t
    ==> lh_decorated k w r0 N J G d h (lh_const_tm g []) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n t)`,
  REWRITE_TAC[LH_DECORATED; PAIR_EQ; LH_AFTER_SCAN; LH_TARGET_AT; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_OBSERVERS]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_INPUTS]) THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) v r u (lh_special_term s rho n t)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `lh_special_term s rho n t = lh_weaken n B` SUBST1_TAC THENL
       [ASM_MESON_TAC[REWRITE_RULE[LH_EXACT_HIT; LET_DEF; LET_END_DEF] LH_APPEARS];
        RULE_ASSUM_TAC(REWRITE_RULE[LH_SHIFTED]) THEN
        ASM_REWRITE_TAC[LH_EVAL; MAP; LH_WEAKEN; LH_EVAL_RENAME]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_SCANNED_VALUE THEN
      MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`y:num->A`] THEN ASM_REWRITE_TAC[]];
    TRANS_TAC EQ_TRANS `lh_marker (k:num->A->bool) N tag [] ((w:lh_symbol->A list->A) (lh_global g []) []) count` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r0:num->num`;`N:A->bool`;
       `J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;
       `g:num`;`tag:num`;`count:num`] LH_GHOST_MARK) THEN ASM_REWRITE_TAC[LH_EVAL; MAP];
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_SELECTED_NODE THEN
      EXISTS_TAC `hits:lh_hit list` THEN ASM_REWRITE_TAC[]]]);;

let LH_ERASED_COMPARE = prove
 (`!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n t d h u j xs ys limit.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j /\
    lh_program lh_catalog limit [] (APPEND xs ys) /\
    e = lh_record_run [] xs /\ now = lh_record_run [] (APPEND xs ys) /\
    ~lh_target_at now later p q hits s rho B n t /\
    ((?C. lh_appears now later p q n (lh_special_term s rho n t) C) \/
     (?C. lh_appears e old p0 q0 n t C))
    ==> lh_decorated k w r0 N J G d h (lh_scanned_term e old p0 q0 n t) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n t)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL LH_EXPANDED_COMPARE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_OBSERVERS]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_VISIBLE_AT]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_INPUTS]) THEN
  REWRITE_TAC[LH_AFTER_SCAN] THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[LH_DECORATED; PAIR_EQ] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_SCANNED_VALUE THEN MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`y:num->A`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC (MESON[] `a = ({}:A lh_note->bool) /\ b = {} ==> a = b`) THEN
  ASM_CASES_TAC `?C. lh_appears now later p q n (lh_special_term s rho n t) C` THEN
  ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TARGET_AT; LH_UNSELECTED_HIT;
                REWRITE_RULE[LET_DEF; LET_END_DEF] LH_EARLIER_SILENT]);;
