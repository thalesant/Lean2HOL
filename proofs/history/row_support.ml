let LH_PACK_ROW_READS = prove
 (`!e exp m r cap ps h wide vs n v peers tys rows z.
    lh_prepared e /\ lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys rows) /\
    z < LENGTH (lh_rows vs) ==>
    lh_reads (lh_vocab (APPEND e (lh_permit r (lh_publish vs (lh_peers n v peers tys rows)))))
       (lh_from_list (list_of_seq r n)) (lh_row_body (lh_formals n) vs peers z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_PACK_ORDER) THEN
  MATCH_MP_TAC LH_READS_MONO THEN
  EXISTS_TAC `lh_vocab (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))` THEN
  ASM_SIMP_TAC[LH_GENERATED_PUBLISHED] THEN
  MATCH_MP_TAC LH_CHECKED_ROW_READS THEN
  MAP_EVERY EXISTS_TAC [`cap:num`;`ps:lh_entry list`;`v:lh_level`;
                        `EL z (rows:(num#num#num#lh_shape list#lh_term)list)`] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC LH_GENERATED_LAYER THEN
  MAP_EVERY EXISTS_TAC [`exp:lh_item list`;`m:num`;`cap:num`;`h:lh_level`;
    `wide:lh_family list`;`tys:(lh_entry list#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] THEN ASM_REWRITE_TAC[]);;

let LH_PACK_INCLUDES = prove
 (`!e m fs vs packs p r. MEM p packs ==>
    lh_includes
      (APPEND (APPEND e (lh_permit r (lh_skeleton m fs vs)))
              (lh_permit r (lh_publish vs p)))
      (APPEND e (lh_permit r (lh_block_items m fs vs packs)))`,
  REWRITE_TAC[LH_INCLUDES; LH_BLOCK_ITEMS; LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM;
    LH_MEM_FLAT] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_BACKS_INCLUDES = prove
 (`!e a r. lh_backs e a r ==>
    lh_includes (APPEND e (lh_permit r (FST (SND a)))) (lh_record_out e a)`,
  REWRITE_TAC[LH_BACKS; LH_INCLUDES; LH_OUT_CONTRIBUTION; LH_CONTRIBUTION; LH_PERMIT;
    MEM_APPEND; LH_MEM_FLAT; I_THM] THEN MESON_TAC[]);;

(* Both the scope and the reads come from the installation selected
   at this tuple. The temporary expanded family environment is absent. *)
let LH_EXPANSION_PCOUNT = prove
 (`!e m r cap fs ps h ks hits wide vs.
    ~(fs = []) /\ lh_expansion e m r cap fs ps h ks hits wide vs ==>
    lh_pcount vs = LENGTH ps`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!fs orig cs. ~(fs = []) /\ ALL2 (lh_original_view m ps) fs orig
    ==> lh_pcount (APPEND orig cs) = LENGTH ps` MP_TAC THENL
   [LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; LH_ORIGINAL_VIEW] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_PCOUNT; APPEND; HD; LH_FIXED_ARGS;
      LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ];
    ASM_MESON_TAC[]]);;

let LH_BACKED_ROW_SUPPORT = prove
 (`!e a r m fs ks hits wide vs packs n v peers tys rows z.
    lh_prepared e /\ lh_backs e a r /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n v peers tys rows) packs /\ z < LENGTH (lh_rows vs)
    ==> let t = lh_row_body (lh_formals n) vs peers z in
        lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z))) t /\
        lh_uscope n t /\
        lh_reads (lh_vocab (lh_record_out e a)) (lh_from_list (list_of_seq r n)) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_BACKED_INSTALL o CONJ th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) THEN
  FIRST_ASSUM(ASSUME_TAC o C MATCH_MP
    (ASSUME `MEM (lh_peers n v peers tys rows) packs`) o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_PACK_ORDER) THEN
  SUBGOAL_THEN `lh_pcount vs = LENGTH (lh_pars (HD fs))` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_EXPANSION_PCOUNT THEN MAP_EVERY EXISTS_TAC
     [`e:lh_item list`;`m:num`;`r:num->num`;`lh_select_cap e a`;
      `fs:lh_family list`;`lh_height (HD fs)`;`ks:lh_instance list`;`hits:lh_hit list`;
      `wide:lh_family list`] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_INSTALL]) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;LH_CHECK_FAMILIES] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_ROW_INPUT_SCOPE o
     C MATCH_MP (ASSUME `z < LENGTH (lh_rows vs)`) o SPEC `z:num`) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_READS_MONO THEN
  EXISTS_TAC `lh_vocab (APPEND e (lh_permit r (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_VOCAB_INCLUDES THEN ASM_SIMP_TAC[LH_BACKS_INCLUDES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_READS_MONO THEN
  EXISTS_TAC `lh_vocab (APPEND (APPEND e (lh_permit r (lh_skeleton m fs vs)))
       (lh_permit r (lh_publish vs (lh_peers n v peers tys rows))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_VOCAB_INCLUDES THEN ASM_SIMP_TAC[LH_PACK_INCLUDES]; ALL_TAC] THEN
  MATCH_MP_TAC LH_PACK_ROW_READS THEN
  MAP_EVERY EXISTS_TAC [`APPEND e (lh_permit r (lh_headers m wide))`;`m:num`;
    `lh_select_cap e a`;`lh_pars (HD fs)`;`lh_height (HD fs)`;`wide:lh_family list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_SKELETON_SCOPE THEN
  MAP_EVERY EXISTS_TAC [`lh_select_cap e a`;`lh_pars (HD fs)`;`lh_height (HD fs)`] THEN
  ASM_REWRITE_TAC[]);;
