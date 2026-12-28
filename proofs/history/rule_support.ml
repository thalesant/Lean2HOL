let LH_LITERAL_SUPPORT = prove
 (`!e r x y a. lh_literal e x y a ==> lh_reads (lh_vocab e) r x /\ lh_reads (lh_vocab e) r a`,
  REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[LH_PRIM_SUPPORT; LH_TEXT_ROLES] (SPEC `e:lh_item list` LH_PRIM_VOCAB)) THEN
  REWRITE_TAC[LH_LITERAL; LH_SYM; LH_NAT_ROLES; LH_PRESENT; ALL] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_READS; MAP] THEN ASM_MESON_TAC[]);;

let LH_FIELD_SUPPORT = prove
 (`!e m r cap p g f x u i a. lh_known e r p /\ lh_traverse e m r cap p g f x u i a
    ==> lh_footprint (lh_vocab e) r (lh_field g f x u i a)`,
  SUBGOAL_THEN `!e m r cap f us a c. lh_single e m r cap f us a c ==>
     !j. lh_projection f j IN lh_vocab e` ASSUME_TAC THENL
   [REWRITE_TAC[LH_SINGLE; LH_VOCAB; MEM_MAP; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[LH_FOOTPRINT; LH_TRAVERSE; LH_HAS] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[LH_KNOWN_EQ; LH_KNOWN_FIELD]]);;

let LH_UNFOLD_SUPPORT = prove
 (`!e m r cap p g x y t. ~MEM lh_templates e /\ lh_env_support e /\ lh_known e r p /\
     p (lh_ctx g) /\ lh_unfold e m r cap p g x y t
     ==> lh_footprint (lh_vocab e) r (lh_eq g x y t)`,
  REWRITE_TAC[LH_UNFOLD; LH_LET_PREM; LH_HAS; LH_PI_PREM; LH_FORM; LH_TYPE_EQ; LH_FOOTPRINT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_READS] THEN
  ASM_MESON_TAC[LH_KNOWN_LOCAL; LH_ENTRY_READS; LH_KNOWN_EQ; LH_READS_PLUG;
                REWRITE_RULE[LH_READS] LH_READS_DECL]);;

let LH_ETA_REFERENCE = prove
 (`!e m r cap p g x y t. lh_unique_single e m r cap /\ lh_struct_eta e m r cap p g x y t
     ==> lh_has p g x t /\ ?c us xs. y = lh_call c us xs /\ lh_prefix e m r cap p g c us xs t`,
  REWRITE_TAC[LH_STRUCT_ETA] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_REBUILD]) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`lh_cname c`;`us:lh_level list`;`APPEND ps xs:lh_term list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_UNIQUE_SINGLE]);;

let LH_EQ_READS = prove
 (`!e m r cap p g x y t. ~MEM lh_templates e /\ lh_env_support e /\ lh_known e r p /\
     lh_unique_single e m r cap /\ p (lh_ctx g) /\ lh_equation e m r cap p g x y t
     ==> lh_footprint (lh_vocab e) r (lh_eq g x y t)`,
  REWRITE_TAC[LH_EQUATION; LH_PRINCIPAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_CORE_SUPPORT];
    UNDISCH_TAC `lh_project r cap p g x y t` THEN
    REWRITE_TAC[LH_PROJECT; LH_LEGAL; LH_FORM; LH_TYPE_EQ; LH_FOOTPRINT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LH_READS] THEN ASM_MESON_TAC[LH_KNOWN_EQ; LH_KNOWN_FIELD];
    REWRITE_TAC[LH_FOOTPRINT] THEN
    ASM_MESON_TAC[REWRITE_RULE[LH_HAS] LH_ETA_REFERENCE; LH_KNOWN_PREFIX; LH_KNOWN_EQ];
    ASM_MESON_TAC[LH_UNFOLD_SUPPORT];
    UNDISCH_TAC `lh_proj_beta e m r cap p g x y t` THEN
    REWRITE_TAC[LH_PROJ_BETA; LH_HAS] THEN STRIP_TAC THEN
    REWRITE_TAC[LH_FOOTPRINT] THEN ASM_MESON_TAC[LH_KNOWN_EQ];
    UNDISCH_TAC `lh_iota e m r cap p g x y t` THEN
    REWRITE_TAC[LH_IOTA; LH_HAS] THEN STRIP_TAC THEN
    REWRITE_TAC[LH_FOOTPRINT] THEN ASM_MESON_TAC[LH_KNOWN_EQ];
    ALL_TAC;ALL_TAC;ALL_TAC;
    REWRITE_TAC[LH_FOOTPRINT] THEN ASM_MESON_TAC[LH_LITERAL_SUPPORT]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_HAS]) THEN REWRITE_TAC[LH_FOOTPRINT] THEN
  ASM_MESON_TAC[LH_KNOWN_EQ]);;
