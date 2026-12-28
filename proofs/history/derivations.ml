let LH_RULE_READS = prove
 (`!e m r cap p z. ~MEM lh_templates e /\ lh_env_support e /\ lh_unique_single e m r cap /\
     lh_known e r p /\ lh_rule e m r cap p z ==> lh_footprint (lh_vocab e) r z`,
  REWRITE_TAC[LH_RULE; LH_CONTEXT_RULE; LH_FORM; LH_TYPE_EQ; LH_HAS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_FOOTPRINT; LH_TREADS; LH_LOCAL; LENGTH; LT];
    ASM_REWRITE_TAC[LH_FOOTPRINT; LH_EXT; LH_READS_SNOC; LH_ENTRY_READS] THEN
    ASM_MESON_TAC[LH_KNOWN_EQ; LH_KNOWN_CTX];
    ASM_REWRITE_TAC[LH_FOOTPRINT; LH_READS_SNOC; LH_ENTRY_READS] THEN
    ASM_MESON_TAC[LH_KNOWN_EQ; LH_KNOWN_CTX];
    ASM_MESON_TAC[LH_FIELD_SUPPORT];
    ASM_MESON_TAC[LH_EQ_READS];
    ASM_REWRITE_TAC[LH_FOOTPRINT] THEN ASM_MESON_TAC[LH_DIRECTED; LH_KNOWN_EQ]]);;

let LH_DERIVATION_SUPPORT = prove
 (`!e m r cap. ~MEM lh_templates e /\ lh_env_support e /\ lh_unique_single e m r cap
    ==> lh_known e r (lh_derives e m r cap)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_KNOWN] THEN
  MATCH_MP_TAC (REWRITE_RULE[SUBSET; IN] (ISPECL
    [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`lh_footprint (lh_vocab e) r`]
    LH_DERIVES_LEAST)) THEN
  REWRITE_TAC[LH_INFER; GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_RULE_READS THEN
  MAP_EVERY EXISTS_TAC [`m:num`;`cap:num`;`\u:lh_goal. MEM u ps`] THEN
  ASM_REWRITE_TAC[LH_KNOWN]);;

let LH_SUPPORTED_LAW = prove
 (`!e m r cap g x y a. ~MEM lh_templates e /\ lh_env_support e /\ lh_unique_single e m r cap /\
     lh_derives e m r cap (lh_eq g x y a)
     ==> lh_supported (lh_vocab e) r (lh_law_req g x y a)`,
  REWRITE_TAC[LH_SUPPORTED] THEN MESON_TAC[LH_DERIVATION_SUPPORT; LH_KNOWN_EQ;
     LH_KNOWN_CTX; LH_EQ_SUPPORT]);;
