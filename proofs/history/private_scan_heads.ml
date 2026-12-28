let LH_PRIVATE_HIT = prove
 (`!e m fs ps ks hits wide q roots bundles gs us qs f n zs.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    MEM (lh_found (lh_nested gs us qs) f n zs) hits
    ==> MEM (q (lh_nested gs us qs) f) (MAP FST (lh_concat_map (lh_sibling_list q) ks)) /\
        ?j. j < LENGTH wide /\ q (lh_nested gs us qs) f = lh_name (EL j wide)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_FRONT_NAMES o MATCH_MP LH_RENAMING_ORDER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a ->
    STRIP_ASSUME_TAC(MATCH_MP LH_HIT_OWNER (CONJ th a)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[LH_HIT_KEY] (MATCH_MP LH_DISCOVERED (CONJ th a))))) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN
    EXISTS_TAC `((q:lh_instance->num->num) (lh_nested gs us qs) f,us,qs,f':lh_family)` THEN
    ASM_REWRITE_TAC[FST; LH_PRIVATE_AT] THEN ASM_MESON_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `MEM ((q:lh_instance->num->num) (lh_nested gs us qs) f) (MAP lh_name wide)` MP_TAC THENL
     [ASM_MESON_TAC[MEM_APPEND]; REWRITE_TAC[MEM_MAP] THEN MESON_TAC[MEM_EXISTS_EL]]]);;

let LH_PRIVATE_SCAN_HEADS = prove
 (`!G:lh_symbol->A lh_note->bool e m r fs ps ks hits wide q roots bundles pick.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!f gs us. lh_older e f gs ==> G (lh_global f (MAP (lh_leval r) us)) = {}) /\
    (!gs us qs f n zs j.
       MEM (lh_found (lh_nested gs us qs) f n zs) hits /\ ~pick (lh_call f us qs) /\
       j < LENGTH wide /\ q (lh_nested gs us qs) f = lh_name (EL j wide)
       ==> G (lh_global (lh_name (EL j wide)) (list_of_seq r m)) = {})
    ==> lh_scan_heads G r e (lh_formals m,LENGTH ps) q hits pick`,
  REWRITE_TAC[LH_SCAN_HEADS; FST; LH_FORMAL_KEY] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REPEAT GEN_TAC THEN STRIP_TAC] THEN
  MP_TAC(SPEC_ALL LH_PRIVATE_HIT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;
    `f:num`;`n:num`;`zs:lh_term list`;`j:num`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]);;

let LH_EARLIER_SCAN_HEADS = prove
 (`!G:lh_symbol->A lh_note->bool e m r fs ps ks hits wide q roots bundles.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!f gs us. lh_older e f gs ==> G (lh_global f (MAP (lh_leval r) us)) = {}) /\
    (!j. j < LENGTH wide ==> G (lh_global (lh_name (EL j wide)) (list_of_seq r m)) = {})
    ==> lh_scan_heads G r e (lh_formals m,LENGTH ps) q hits (\z. F)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PRIVATE_SCAN_HEADS THEN
  MAP_EVERY EXISTS_TAC [`fs:lh_family list`;`ks:lh_instance list`;`wide:lh_family list`;
    `roots:lh_family list`;`bundles:(lh_family list)list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_LATER_SCAN_HEADS = prove
 (`!G:lh_symbol->A lh_note->bool l limit e m r cap fs ks hits wide vs packs out q roots bundles i.
    let ps = lh_pars (HD fs) in
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ i < LENGTH wide /\ ~(i < LENGTH fs) /\
    (!f gs us. lh_older e f gs ==> G (lh_global f (MAP (lh_leval r) us)) = {}) /\
    (!j. j < LENGTH wide /\ ~(j = i) ==> G (lh_global (lh_name (EL j wide)) (list_of_seq r m)) = {})
    ==> lh_scan_heads G r e (lh_formals m,LENGTH ps) q hits
          (\z. z = lh_catalogue_prefix e wide vs i)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LH_HIT_SELECTED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "hit")] THEN
  MATCH_MP_TAC LH_PRIVATE_SCAN_HEADS THEN
  MAP_EVERY EXISTS_TAC [`fs:lh_family list`;`ks:lh_instance list`;`wide:lh_family list`;
    `roots:lh_family list`;`bundles:(lh_family list)list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "hit" (MP_TAC o ISPECL [`gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;
    `f:num`;`n:num`;`zs:lh_term list`]) THEN ASM_MESON_TAC[]);;
