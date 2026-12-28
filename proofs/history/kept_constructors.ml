(* Keep the exact constructor, the header support and both signatures
   at each issued key. No supplied terms are stored here. *)
let LH_KEEPS_CTOR = new_definition
 `lh_keeps_ctor (k:num->A->bool) y public f j <=>
    !ns. MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) public ==>
      ?w v e m b cap fs ps h c qs ds js.
        EL j (lh_ctors f) = lh_con c qs ds js /\
        lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
        lh_vocab (APPEND e (lh_permit b (lh_headers m fs))) SUBSET lh_vocab public /\
        list_of_seq b m = ns /\
        y (lh_global c ns) [] = lh_constructor k v m b h f j (lh_con c qs ds js) /\
        (!i a. MEM (lh_sig c i a) public ==> i = m /\ a = lh_con_type m f (lh_con c qs ds js)) /\
        (!i a. MEM (lh_sig (lh_name f) i a) public ==> i = m /\ a = lh_header f)`;;

let LH_KEPT_CALL = prove
 (`!k:num->A->bool y public f j n r l us a.
    ~MEM lh_templates public /\ lh_keeps_ctor k y public f j /\
    lh_decl public n r l (lh_cname (EL j (lh_ctors f))) us a
    ==> ?w v e m b cap fs ps h c qs ds js.
        EL j (lh_ctors f) = lh_con c qs ds js /\
        lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
        LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
        a = lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)) /\
        y (lh_global c (list_of_seq b m)) [] =
          lh_constructor k v m b h f j (lh_con c qs ds js) /\
        (!t. lh_decl public n r l (lh_name f) us t ==>
             t = lh_inst (lh_actuals us) (lh_header f))`,
  REWRITE_TAC[LH_KEEPS_CTOR] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_DECL]) THEN
  ASM_REWRITE_TAC[LH_INSTANCE_OK; LH_ARGUMENTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `i:num`
    (X_CHOOSE_THEN `t:lh_term` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `MAP (lh_leval r) us`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;
    `c:num`;`qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`] THEN
  UNDISCH_TAC `MEM (lh_sig (lh_cname (EL j (lh_ctors f))) i t) public` THEN
  ASM_REWRITE_TAC[LH_CNAME; LH_DECL] THEN
  ASM_MESON_TAC[]);;

let LH_KEPT_NODES = prove
 (`!k:num->A->bool y public m r cap.
    ~MEM lh_templates public /\
    (!f j. lh_listed public f /\ j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k y public f j)
    ==> lh_installed_nodes k y public public m r cap`,
  REWRITE_TAC[LH_INSTALLED_NODES; LET_DEF; LET_END_DEF; LH_SUPPLIED_PREFIX] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:lh_family`;`j:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_KEPT_CALL o
    CONJ (ASSUME `~MEM lh_templates public`) o
    CONJ (ASSUME `lh_keeps_ctor (k:num->A->bool) y public f j`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_CNAME] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_PUBLIC) THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `m':num`;`b':num->num`;`cap':num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;
    `qs':lh_entry list`;`ds:lh_entry list`;`js:lh_term list`;`b:lh_term`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_FIELDS]);;

let LH_KEPT_SINGLE = prove
 (`!k:num->A->bool y public f n r l us a i g.
    ~MEM lh_templates public /\
    (!p j. lh_listed public p /\ j < LENGTH (lh_ctors p) ==> lh_keeps_ctor k y public p j) /\
    lh_single public n r l i us f g /\ lh_decl public n r l (lh_cname g) us a
    ==> i = lh_name f /\
        ?w v e m b cap fs ps h c qs ds js.
        g = lh_con c qs ds js /\ lh_ctors f = [lh_con c qs ds js] /\
        lh_ctor_site k w v y e m b cap fs ps h f 0 c qs ds js /\
        LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
        a = lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)) /\
        y (lh_global c (list_of_seq b m)) [] =
          lh_constructor k v m b h f 0 (lh_con c qs ds js) /\
        (!t. lh_decl public n r l (lh_name f) us t ==>
             t = lh_inst (lh_actuals us) (lh_header f))`,
  REWRITE_TAC[LH_SINGLE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:lh_family`;`0`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH; LT_0; LH_LISTED] THEN ASM_MESON_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`public:lh_item list`;
    `f:lh_family`;`0`;`n:num`;`r:num->num`;`l:num`;`us:lh_level list`;`a:lh_term`]
    LH_KEPT_CALL) THEN
  ASM_REWRITE_TAC[EL; HD] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`fs':lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`c:num`;`qs:lh_entry list`;`ds:lh_entry list`;
    `js:lh_term list`] THEN ASM_REWRITE_TAC[]);;

let LH_KEPT_BUILDS = prove
 (`!k:num->A->bool y public m r cap.
    ~MEM lh_templates public /\
    (!f j. lh_listed public f /\ j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k y public f j)
    ==> lh_builds k y public m r cap`,
  REWRITE_TAC[LH_BUILDS; LET_DEF; LET_END_DEF; LH_SUPPLIED_PREFIX] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "plain") (LABEL_TAC "kept")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "plain" (fun p -> USE_THEN "kept" (fun q ->
    FIRST_ASSUM(fun t -> FIRST_ASSUM(fun u -> STRIP_ASSUME_TAC
      (MATCH_MP LH_KEPT_SINGLE (CONJ p (CONJ q (CONJ t u)))))))) THEN
  ASM_REWRITE_TAC[LH_CNAME; LH_FIELDS] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_BUILDS) THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `m':num`;`b:num->num`;`cap':num`;`fs:lh_family list`;`ps':lh_entry list`;`h:lh_level`;
    `qs:lh_entry list`;`js:lh_term list`;`out:lh_term`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_FIELDS]);;

let LH_KEPT_CASES = prove
 (`!k:num->A->bool y public m r cap.
    ~MEM lh_templates public /\
    (!f j. lh_listed public f /\ j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k y public f j)
    ==> lh_record_cases k y public m r cap`,
  REWRITE_TAC[LH_RECORD_CASES; LET_DEF; LET_END_DEF; LH_SUPPLIED_PREFIX] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "plain") (LABEL_TAC "kept")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "plain" (fun p -> USE_THEN "kept" (fun q ->
    FIRST_ASSUM(fun t -> FIRST_ASSUM(fun u -> STRIP_ASSUME_TAC
      (MATCH_MP LH_KEPT_SINGLE (CONJ p (CONJ q (CONJ t u)))))))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_RECORD_CASES) THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `m':num`;`b:num->num`;`cap':num`;`fs:lh_family list`;`ps':lh_entry list`;`h:lh_level`;
    `c':num`;`qs:lh_entry list`;`ds:lh_entry list`;`js':lh_term list`;`ps:lh_term list`;`js:lh_term list`;`out:lh_term`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* The same witnesses work later. The new table can extend the
   vocabulary and change its values outside the old support. *)
let LH_KEPT_LATER = prove
 (`!k:num->A->bool y z public out f j.
    lh_keeps_ctor k y public f j /\ lh_same_keys public out /\
    lh_named public (lh_name f) /\ lh_named public (lh_cname (EL j (lh_ctors f))) /\
    lh_vocab public SUBSET lh_vocab out /\ lh_agrees (lh_vocab public) y z
    ==> lh_keeps_ctor k z out f j`,
  REWRITE_TAC[LH_KEEPS_CTOR; LH_SAME_KEYS; LH_AGREES] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "earlier") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `ns:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) public`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "earlier" (MP_TAC o SPEC `ns:num list`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC
   [`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;
    `c:num`;`qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`] THEN
  SUBGOAL_THEN `lh_named public c /\ MEM (lh_checked c ns) public`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_CNAME]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:lh_symbol->A list->A) (lh_global c ns) = z (lh_global c ns)`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN
    DISJ1_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_CTOR_SITE]) THEN
    REWRITE_TAC[LH_CTOR_SITE; LET_DEF; LET_END_DEF; LH_AGREES] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET];
    ASM_MESON_TAC[SUBSET_TRANS];
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;
