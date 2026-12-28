let LH_FOOTPRINT = new_recursive_definition LH_GOAL_RECURSION
 `(!s r g. lh_footprint s r (lh_ctx g) <=> lh_treads s r g) /\
  (!s r g x y a. lh_footprint s r (lh_eq g x y a) <=>
     lh_reads s r x /\ lh_reads s r y /\ lh_reads s r a) /\
  (!s r g f x u i a. lh_footprint s r (lh_field g f x u i a) <=>
     lh_reads s r x /\ (!j. lh_projection f j IN s)) /\
  (!s r g x y a. lh_footprint s r (lh_wh g x y a) <=>
     lh_reads s r x /\ lh_reads s r y /\ lh_reads s r a)`;;

let LH_KNOWN = new_definition
 `lh_known e r p <=> !z. p z ==> lh_footprint (lh_vocab e) r z`;;

let LH_KNOWN_EQ = prove
 (`!e r p g x y a. lh_known e r p /\ p (lh_eq g x y a)
    ==> lh_reads (lh_vocab e) r x /\ lh_reads (lh_vocab e) r y /\ lh_reads (lh_vocab e) r a`,
  REWRITE_TAC[LH_KNOWN] THEN MESON_TAC[LH_FOOTPRINT]);;

let LH_KNOWN_CTX = prove
 (`!e r p g. lh_known e r p /\ p (lh_ctx g) ==> lh_treads (lh_vocab e) r g`,
  REWRITE_TAC[LH_KNOWN] THEN MESON_TAC[LH_FOOTPRINT]);;

let LH_KNOWN_FIELD = prove
 (`!e r p g f x u i a. lh_known e r p /\ p (lh_field g f x u i a)
    ==> lh_reads (lh_vocab e) r x /\ (!j. lh_projection f j IN lh_vocab e)`,
  REWRITE_TAC[LH_KNOWN] THEN MESON_TAC[LH_FOOTPRINT]);;

let LH_KNOWN_LOCAL = prove
 (`!e r p g i a. lh_known e r p /\ p (lh_ctx g) /\ lh_local g i a
    ==> lh_entry_reads (lh_vocab e) r a`,
  MESON_TAC[LH_KNOWN_CTX; LH_TREADS]);;

let LH_READS_DECL = prove
 (`!e m r cap c us a. ~MEM lh_templates e /\ lh_env_support e /\
     lh_decl e m r cap c us a ==>
     lh_reads (lh_vocab e) r (lh_const_tm c us) /\ lh_reads (lh_vocab e) r a /\
     (!j b. MEM (lh_delta c j b) e ==> lh_reads (lh_vocab e) r (lh_inst (lh_actuals us) b))`,
  REWRITE_TAC[LH_DECL; LH_INSTANCE_OK; LH_ARGUMENTS; LH_ENV_SUPPORT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_supported (lh_vocab e) r (lh_value_req c (MAP (lh_leval r) us) b) /\
    (!j u. MEM (lh_delta c j u) e ==>
       lh_supported (lh_vocab e) r (lh_delta_req c (MAP (lh_leval r) us) b u))` MP_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LH_EXPORT] THEN MAP_EVERY EXISTS_TAC
      [`c:num`;`n:num`;`b:lh_term`;`MAP (lh_leval r) us`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[LH_SUPPORTED; LH_READS; LH_READS_INST; LH_RESOLVE_LEVELS] THEN MESON_TAC[]]);;

let LH_KNOWN_SPINE = prove
 (`!xs e r cap p g f a b. lh_known e r p /\ lh_spine r cap p g f a xs b
    ==> lh_reads (lh_vocab e) r (lh_apps f xs) /\ lh_reads (lh_vocab e) r b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_SPINE; LH_APPS; LH_HAS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[LH_KNOWN_EQ]);;

let LH_KNOWN_PREFIX = prove
 (`!e m r cap p g c us xs b. lh_known e r p /\ lh_prefix e m r cap p g c us xs b
    ==> lh_reads (lh_vocab e) r (lh_call c us xs) /\ lh_reads (lh_vocab e) r b`,
  REWRITE_TAC[LH_PREFIX; LH_CALL] THEN MESON_TAC[LH_KNOWN_SPINE]);;

let LH_CORE_SUPPORT = prove
 (`!e m r cap p g x y t. ~MEM lh_templates e /\ lh_env_support e /\
   lh_known e r p /\ p (lh_ctx g) /\ lh_core e m r cap p g x y t
   ==> lh_footprint (lh_vocab e) r (lh_eq g x y t)`,
  REWRITE_TAC[LH_CORE; LH_PI_PREM; LH_LET_PREM; LH_FORM; LH_TYPE_EQ; LH_HAS;
              LH_FOOTPRINT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_READS; LH_WEAKEN; LH_READS_RENAME] THEN
  ASM_MESON_TAC[LH_KNOWN_EQ; LH_KNOWN_LOCAL; LH_ENTRY_READS;
                REWRITE_RULE[LH_READS] LH_READS_DECL; LH_READS_PLUG]);;
