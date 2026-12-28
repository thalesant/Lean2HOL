let LH_SPECIAL_NODES = prove
 (`(!s rho n a b. lh_special_term s rho n (lh_apply a b) =
      lh_apply (lh_special_term s rho n a) (lh_special_term s rho n b)) /\
   (!s rho n a b. lh_special_term s rho n (lh_lam_tm a b) =
      lh_lam_tm (lh_special_term s rho n a) (lh_special_term s rho (SUC n) b)) /\
   (!s rho n a b. lh_special_term s rho n (lh_pi_tm a b) =
      lh_pi_tm (lh_special_term s rho n a) (lh_special_term s rho (SUC n) b)) /\
   (!s rho n a z b. lh_special_term s rho n (lh_let a z b) =
      lh_let (lh_special_term s rho n a) (lh_special_term s rho n z) (lh_special_term s rho (SUC n) b)) /\
   (!s rho n f i a. lh_special_term s rho n (lh_proj_tm f i a) =
      lh_proj_tm f i (lh_special_term s rho n a))`,
  REWRITE_TAC[LH_SPECIAL_TERM; LH_INST; LH_MAP_LEVELS; LH_SUB; ITER]);;

let LH_SCAN_CONGRUENCE = prove
 (`!k:num->A->bool w v r0 r N J G K H d h u j a a' b b' z z'.
    let L = lh_decorated k w r0 N J G d h and R = lh_decorated k v r N K H u j in
    L a = R a' /\ L z = R z' /\
    (!x s. lh_decorated k w r0 N J G (lh_push x d) (lh_push s h) b =
           lh_decorated k v r N K H (lh_push x u) (lh_push s j) b')
    ==> L (lh_lam_tm a b) = R (lh_lam_tm a' b') /\
        L (lh_pi_tm a b) = R (lh_pi_tm a' b') /\
        L (lh_let a z b) = R (lh_let a' z' b')`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_DECORATED; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LH_NOTES; LH_EVAL]);;

let LH_COMPARE_NODE = prove
 (`!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n d h u j xs ys limit a z.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_apply a z) /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j /\
    lh_program lh_catalog limit [] (APPEND xs ys) /\
    e = lh_record_run [] xs /\ now = lh_record_run [] (APPEND xs ys) /\
    lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n a) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n a) /\
    lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n z) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n z)
    ==> lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n (lh_apply a z)) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n (lh_apply a z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_PAIRED_TERMS; LH_PAINT_SCAN] THEN BETA_TAC THEN
  COND_CASES_TAC THENL
   [MP_TAC(INST [`lh_apply a z`,`t:lh_term`] (SPEC_ALL LH_SELECTED_COMPARE)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MP_TAC(INST [`lh_apply a z`,`t:lh_term`] (SPEC_ALL LH_ERASED_COMPARE)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `lh_after_scan now later p q s rho n (lh_apply a z) =
    lh_apply (lh_after_scan now later p q s rho n a) (lh_after_scan now later p q s rho n z)`
   SUBST1_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_OBSERVERS]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_VISIBLE_AT]) THEN
    REWRITE_TAC[LH_AFTER_SCAN; LH_SPECIAL_NODES; LH_SCANNED_TERM] THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SCAN_AT_NODE) THEN
    MAP_EVERY EXISTS_TAC [`fs':lh_family list`;`ps':lh_entry list`;`ks':lh_instance list`;
      `hits:lh_hit list`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_SPECIAL_NODES; LH_VISITS_IN]) THEN ASM_MESON_TAC[];
    REWRITE_TAC[GSYM LH_PAIRED_TERMS] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_DECORATED; PAIR_EQ]) THEN
    ASM_REWRITE_TAC[LH_DECORATED; LH_NOTES; LH_EVAL]]);;

let LH_COMPARE_VAR = prove
 (`!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n i d h u j.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_var i) /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j
    ==> lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n (lh_var i)) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n (lh_var i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_PAIRED_TERMS; LH_PAINT_SCAN; LH_AFTER_SCAN] THEN
  MP_TAC(INST [`lh_var i`,`t:lh_term`] (SPEC_ALL LH_WRITTEN_COMPARE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_OBSERVERS]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_VISIBLE_AT]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SCAN_INPUTS]) THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[LH_DECORATED; PAIR_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_SCANNED_VALUE THEN MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`y:num->A`];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SUPPLIED_NOTES) THEN
    MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`fs':lh_family list`;`ps':lh_entry list`;
      `ks':lh_instance list`;`y:num->A`;`names:num list`;`B:lh_term`]] THEN
  ASM_MESON_TAC[]);;

let LH_COMPARE_PROJ = prove
 (`!k:num->A->bool w v r0 r N J G K H x y s rho B g tag count e old p0 q0 hits0 now later p q hits m keys names n t d h u j f i.
    lh_scan_observers k w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names /\
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_proj_tm f i t) /\
    lh_scan_inputs k v r N K H x y s (SND p0) n d h u j /\
    lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n t) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n t)
    ==> lh_decorated k w r0 N J G d h (lh_paired_terms e old p0 q0 now later p q hits s rho B g n (lh_proj_tm f i t)) =
        lh_decorated k v r N K H u j (lh_after_scan now later p q s rho n (lh_proj_tm f i t))`,
  REWRITE_TAC[LH_VISIBLE_AT; LH_SCAN_DOMAIN; LH_READS; LH_SCAN_OBSERVERS; LH_AGREES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_PAIRED_TERMS; LH_PAINT_SCAN; LH_AFTER_SCAN; LH_SPECIAL_NODES; LH_SCAN_LAMBDA] THEN
  REWRITE_TAC[GSYM LH_PAIRED_TERMS; GSYM LH_AFTER_SCAN] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_DECORATED; PAIR_EQ]) THEN
  ASM_SIMP_TAC[LH_DECORATED; LH_EVAL; LH_NOTES]);;
