let LH_STATIC_PREFIX = prove
 (`!e out m r cap p g c us xs a. lh_static e out /\ lh_named e c /\
   lh_prefix out m r cap p g c us xs a ==> lh_prefix e m r cap p g c us xs a`,
  REWRITE_TAC[LH_PREFIX; LH_STATIC] THEN MESON_TAC[]);;

let LH_STATIC_SINGLE = prove
 (`!e out m r cap f us a c. lh_static e out ==>
    (lh_single out m r cap f us a c <=> lh_single e m r cap f us a c)`,
  REWRITE_TAC[LH_STATIC; LH_SINGLE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let LH_STATIC_REBUILD = prove
 (`!e out m r cap p g f us ps z xs t. lh_static e out /\ lh_indexed e /\
    lh_rebuild out m r cap p g f us ps z xs t ==> lh_rebuild e m r cap p g f us ps z xs t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_REBUILD] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`fs:lh_family list`;`nr:num list`;`a:lh_family`;`c:lh_ctor`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_STATIC]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_STATIC_SINGLE; LH_STATIC_PREFIX; LH_SINGLE_NAMES]);;

let LH_STATIC_FIELD = prove
 (`!e out m r cap p g f x u i a. lh_static e out /\ lh_indexed e /\
     lh_traverse out m r cap p g f x u i a ==> lh_traverse e m r cap p g f x u i a`,
  REWRITE_TAC[LH_TRAVERSE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))) THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`us:lh_level list`;`a':lh_family`;`c:lh_ctor`;`ps:lh_term list`;
        `js:lh_term list`;`out':lh_term`] THEN
    ASM_MESON_TAC[LH_STATIC_SINGLE; LH_STATIC_PREFIX; LH_SINGLE_NAMES];
    ASM_REWRITE_TAC[]]);;

let LH_STATIC_BETA = prove
 (`!e out m r cap p g x y t. lh_static e out /\ lh_indexed e /\
    lh_proj_beta out m r cap p g x y t ==> lh_proj_beta e m r cap p g x y t`,
  REWRITE_TAC[LH_PROJ_BETA] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`f:num`;`us:lh_level list`;`a:lh_family`;`c:lh_ctor`;
      `ps:lh_term list`;`xs:lh_term list`;`i:num`;`z:lh_term`;`h:lh_level`;`out':lh_term`] THEN
  ASM_MESON_TAC[LH_STATIC_SINGLE; LH_STATIC_PREFIX; LH_SINGLE_NAMES]);;

let LH_STATIC_ETA = prove
 (`!e out m r cap p g x y t. lh_static e out /\ lh_indexed e /\
    lh_struct_eta out m r cap p g x y t ==> lh_struct_eta e m r cap p g x y t`,
  REWRITE_TAC[LH_STRUCT_ETA] THEN MESON_TAC[LH_STATIC_SINGLE; LH_STATIC_REBUILD]);;

let LH_STATIC_PEER = prove
 (`!e out m r cap n v vs peers rs i us ps ls js. lh_static e out /\
    lh_peer_at out m r cap n v vs peers rs i us ps ls js
    ==> lh_peer_at e m r cap n v vs peers rs i us ps ls js`,
  REWRITE_TAC[LH_PEER_AT; LH_STATIC] THEN MESON_TAC[]);;

let LH_STATIC_IOTA = prove
 (`!e out m r cap p g x y t. lh_static e out /\ lh_indexed e /\ lh_register e /\
    lh_iota out m r cap p g x y t ==> lh_iota e m r cap p g x y t`,
  REWRITE_TAC[LH_IOTA] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;`rows:lh_term list`;
    `i:num`;`k:num`;`j:num`;`us:lh_level list`;`ps:lh_term list`;`ls:lh_term list`;
    `js:lh_term list`;`z:lh_term`;`a:lh_view`;`c:lh_ctor`;`s:num->lh_level`;
    `vs':lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`z':lh_term`;`carrier:lh_term`;
    `ra:lh_term list`;`ca:lh_term list`;`b:lh_term`;`d:lh_term`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[LH_STATIC_PEER];
    MATCH_MP_TAC LH_STATIC_PREFIX THEN EXISTS_TAC `out:lh_item list` THEN
    ASM_MESON_TAC[LH_STATIC_PEER; LH_ROW_NAMED; LH_PEER_AT];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_MAJOR_MODE]) THEN
    REWRITE_TAC[LH_MAJOR_MODE] THEN ASM_MESON_TAC[LH_STATIC_REBUILD];
    MATCH_MP_TAC LH_STATIC_PREFIX THEN EXISTS_TAC `out:lh_item list` THEN
    ASM_MESON_TAC[LH_STATIC_PEER; LH_PEER_NAMES_AT]]);;
