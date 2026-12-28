(* One grant for the family header selects every constructor of the family.
   Keep its actual signature as well as its level tuple. *)
let LH_RECORD_CTOR_GRANT = prove
 (`!limit e a m fs ks hits wide vs packs f c ns sigs.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs /\ MEM c (lh_ctors f) /\
    LENGTH ns = m /\ MEM (lh_checked (lh_name f) ns) (lh_contribution a) /\
    lh_same_keys (lh_record_out e a) sigs
    ==> MEM (lh_sig (lh_cname c) m (lh_con_type m f c)) sigs /\
        MEM (lh_checked (lh_cname c) ns) sigs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`f:lh_family`;`c:lh_ctor`] LH_ISSUED_CTOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_sig (lh_cname c) m (lh_con_type m f c)) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_RECORD_ITEMS THEN MAP_EVERY EXISTS_TAC [`limit:num`;`e:lh_item list`] THEN
    ASM_REWRITE_TAC[distinctness "lh_item"]; ALL_TAC] THEN
  MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `lh_name f`;`ns:num list`] LH_HISTORY_SELECTION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(ASSUME_TAC o SPECL [`lh_cname c`;`lh_con_type m f c`] o last o CONJUNCTS) THEN
  SUBGOAL_THEN `lh_named (lh_record_out e a) (lh_cname c)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_NAMED; LH_OUT_CONTRIBUTION; MEM_APPEND] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_cname c` o GEN_REWRITE_RULE I [LH_SAME_KEYS]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN ASM_MESON_TAC[]);;

let LH_COPY_CTOR_DECL = prove
 (`!l cap sigs m r bound ps h fs us qs f c.
    lh_program lh_catalog cap [] l /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    lh_copy_guards (lh_record_run [] l) sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ MEM c (lh_ctors f)
    ==> lh_decl sigs m r bound (lh_cname c) us
          (lh_inst (lh_actuals us) (lh_con_type (LENGTH us) f c))`,
  REWRITE_TAC[LH_COPY_GUARDS; GSYM ALL_MEM; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[MEM] o MATCH_MP LH_LOCATE_BLOCK) THEN STRIP_TAC THEN
  SUBST_ALL_TAC(ASSUME `l = APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys)`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    STRIP_ASSUME_TAC(MATCH_MP LH_RECORD_BLOCK (CONJ p q)))) THEN
  SUBGOAL_THEN `lh_same_keys (lh_record_out (lh_record_run [] xs) a) sigs`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_KEYS_TRANS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_ARGUMENTS]) THEN
  let args = [`cap:num`;`lh_record_run [] xs`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `n:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`] in
  MP_TAC(SPECL (args @ [`sigs:lh_item list`;`m:num`;`r:num->num`;
    `bound:num`;`ps:lh_entry list`;`us:lh_level list`;`qs:lh_term list`]) LH_RECORD_REQUESTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `MEM (f:lh_family) fs`) o SPEC `f:lh_family`) THEN
  MP_TAC(SPECL (args @ [`f:lh_family`;`c:lh_ctor`;`MAP (lh_leval r) us`;`sigs:lh_item list`])
    LH_RECORD_CTOR_GRANT) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_DECL; LH_INSTANCE_OK] THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`lh_con_type n f c`] THEN ASM_REWRITE_TAC[]);;
