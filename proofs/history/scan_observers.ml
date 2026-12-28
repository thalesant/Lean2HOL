(* Keep the two temporary lookups separate. The first table contains
   the ghost and the second contains the selected private headers. *)
let LH_SCAN_OBSERVERS = new_definition
 `lh_scan_observers (k:num->A->bool) w v r0 r N J G K H x y s rho B g tag count
      e old p0 q0 hits0 now later p q hits m keys names <=>
    (?fs ps ks. lh_discovery e old p0 q0 fs ps ks hits0) /\
    (?fs ps ks. lh_discovery now later p q fs ps ks hits) /\
    lh_scan_heads G r0 e p0 q0 hits0 (\z. F) /\
    lh_scan_heads H r now p q hits (\z. z = B) /\
    ALL (lh_hit_value k w r0 x p0 q0) hits0 /\ ALL (lh_hit_value k v r y p q) hits /\
    lh_selected_heads k v r N K H p q hits y B tag count /\
    w (lh_global g []) [] = lh_eval k v r y B /\
    G (lh_global g []) = lh_marker k N tag [] (w (lh_global g []) []) count /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    lh_agrees keys w v /\ (!z. z IN keys ==> G z = H z) /\
    (!f i. lh_projection f i IN keys ==> J f = K f) /\
    ~lh_from_args names s B`;;

let LH_VISIBLE_AT = new_definition
 `lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n t <=>
    lh_scan_domain e old p0 q0 hits0 m keys r0 n t /\
    lh_visits_in now later p q hits n (lh_special_term s rho n t)`;;

let LH_PAIRED_TERMS = new_definition
 `lh_paired_terms e old p0 q0 now later p q hits s rho B g =
    lh_paint_scan (lh_target_at now later p q hits s rho B)
      (\n t. (?C. lh_appears now later p q n (lh_special_term s rho n t) C) \/
             (?C. lh_appears e old p0 q0 n t C))
      (lh_scanned_term e old p0 q0) g`;;

let LH_AFTER_SCAN = new_definition
 `lh_after_scan now later p q s rho n t =
    lh_scanned_term now later p q n (lh_special_term s rho n t)`;;

let LH_VISIBLE_PARTS = prove
 (`(!e old p0 q0 hits0 m keys r0 now later p q hits s rho n a z.
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_apply a z)
    ==> lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n a /\
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n z) /\
   (!e old p0 q0 hits0 m keys r0 now later p q hits s rho n a z.
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_lam_tm a z)
    ==> lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n a /\
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho (SUC n) z) /\
   (!e old p0 q0 hits0 m keys r0 now later p q hits s rho n a z.
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_pi_tm a z)
    ==> lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n a /\
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho (SUC n) z) /\
   (!e old p0 q0 hits0 m keys r0 now later p q hits s rho n a z b.
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_let a z b)
    ==> lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n a /\
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n z /\
        lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho (SUC n) b) /\
   (!e old p0 q0 hits0 m keys r0 now later p q hits s rho n f i a.
    lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n (lh_proj_tm f i a)
    ==> lh_visible_at e old p0 q0 hits0 m keys r0 now later p q hits s rho n a)`,
  REWRITE_TAC[LH_VISIBLE_AT; LH_SPECIAL_TERM; LH_INST; LH_MAP_LEVELS; LH_SUB; ITER] THEN
  CONJ_TAC THENL
   [MESON_TAC[LH_SCAN_APPLICATION; LH_VISITS_APPLY];
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST (map (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) (CONJUNCTS LH_SCAN_BINDERS)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_VISITS_IN]) THEN
    REWRITE_TAC[LH_VISITS_IN; LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; FST; MEM_APPEND] THEN
    MESON_TAC[]]);;
