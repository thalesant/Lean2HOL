(* Temporary headers add no projection entries. A written reference
   to a name of this or any later rank must name an original header. *)
let LH_VOCAB_NAMED = prove
 (`!e c. lh_prepared e /\
     ((?ns. lh_global c ns IN lh_vocab e) \/ (?j. lh_projection c j IN lh_vocab e))
    ==> lh_named e c`,
  REWRITE_TAC[LH_PREPARED; LH_REGISTER; LH_BOUND_NAMES; LH_NAMED; LH_LISTED;
    LH_VOCAB; IN_ELIM_THM; distinctness "lh_symbol"; injectivity "lh_symbol"; MEM_MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_HEADER_ONLY = prove
 (`!e b m fs c.
    let keys = lh_vocab (APPEND e (lh_permit b (lh_headers m fs))) in
    lh_prepared e /\ ((?ns. lh_global c ns IN keys) \/ (?j. lh_projection c j IN keys))
    ==> lh_named e c \/ MEM c (MAP lh_name fs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; MEM_MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_HEADER_VOCAB) THEN
  REWRITE_TAC[distinctness "lh_symbol"; injectivity "lh_symbol"] THEN ASM_MESON_TAC[LH_VOCAB_NAMED]);;

let LH_WRITTEN_NAMES = prove
 (`!t e b m fs r names.
    lh_prepared e /\ (!c. lh_named e c ==> ~MEM c names) /\
    lh_reads (lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))) r t /\
    lh_absent (MAP lh_name fs) t ==> lh_absent names t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_READS; LH_ABSENT] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_ONLY]);;

let LH_INST_ABSENT = prove
 (`!t names q. lh_absent names (lh_inst q t) <=> lh_absent names t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_INST; LH_MAP_LEVELS; LH_ABSENT]);;

let LH_UNWRITE_ABSENT = prove
 (`!t priv back m n ys.
    lh_absent priv t ==> lh_unwrite (lh_back priv back m) n ys t = lh_apps t ys`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  SIMP_TAC[LH_ABSENT; LH_UNWRITE; LH_APPS; LH_BACK; LH_CALL]);;

let LH_ABSENT_APPEND = prove
 (`!t xs ys. lh_absent (APPEND xs ys) t <=> lh_absent xs t /\ lh_absent ys t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_ABSENT; MEM_APPEND] THEN MESON_TAC[]);;

let LH_CUT_CONTENT = prove
 (`!e b m fs r names t args priv back p ren n q u.
    lh_prepared e /\ (!c. lh_named e c ==> ~MEM c names) /\
    lh_reads (lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))) r (lh_apps t args) /\
    lh_absent priv (lh_apps t args) /\
    ALL (lh_hit_undo ren (lh_back priv back (SND p)) p)
        (FST (lh_walk e (MAP lh_name fs) p ren n [] [] (lh_apps t args))) /\
    ~lh_absent names (lh_inst q t) /\
    SND (lh_walk e (MAP lh_name fs) p ren n [] [] t) = lh_weaken n u
    ==> ~lh_absent (APPEND (MAP lh_name fs) priv) u`,
  REWRITE_TAC[LH_ABSENT_APPS; LH_READS_APPS; LH_ABSENT_APPEND; LH_INST_ABSENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_WALK_PREFIX_ALL) THEN
  MP_TAC(SPECL [`t:lh_term`; `e:lh_item list`; `MAP lh_name fs`; `p:lh_level list#num`;
    `ren:lh_instance->num->num`; `priv:num list`; `back:num->num#lh_level list#lh_term list`;
    `n:num`; `[]:lh_term list`; `[]:lh_term list`] LH_UNWALK) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; MAP; LH_APPS; LH_WEAKEN] THEN
  ASM_SIMP_TAC[LH_UNWRITE_ABSENT; LH_ABSENCE_RENAME; LH_APPS] THEN
  SUBGOAL_THEN `~lh_absent (MAP lh_name fs) t` MP_TAC THENL
   [ASM_MESON_TAC[LH_WRITTEN_NAMES]; ASM_MESON_TAC[LH_ABSENCE_RENAME]]);;
