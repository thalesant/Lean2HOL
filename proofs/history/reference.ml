let LH_SINGLE_NAMES = prove
 (`!e m r cap f us a c. lh_indexed e /\ lh_single e m r cap f us a c
    ==> lh_named e f /\ lh_named e (lh_cname c)`,
  REWRITE_TAC[LH_SINGLE; LH_INDEXED; LH_NAMES; MEM_APPEND; LH_MEM_FLAT; MEM_MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[MEM]);;

let LH_PEER_NAMES_AT = prove
 (`!e m r cap n v vs peers rows i us ps ls js.
   lh_indexed e /\ lh_peer_at e m r cap n v vs peers rows i us ps ls js
   ==> lh_named e (EL i peers)`,
  REWRITE_TAC[LH_PEER_AT; LH_INDEXED] THEN MESON_TAC[MEM_EL]);;

let LH_ROW_NAMED = prove
 (`!e n v vs peers rows i k j.
    lh_register e /\ lh_indexed e /\ MEM (lh_group n v vs peers rows) e /\ lh_row_at vs i k j
    ==> lh_named e (lh_cname (lh_row_ctor vs k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_ROW_BOUNDS) THEN
  SUBGOAL_THEN `lh_nominal e (EL i vs)` MP_TAC THENL
   [ASM_MESON_TAC[LH_REGISTER; ALL_MEM; MEM_EL]; ALL_TAC] THEN
  REWRITE_TAC[LH_NOMINAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_cname (lh_row_ctor vs k)) (MAP lh_cname (lh_ctors (lh_owner (EL i vs))))`
  MP_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) then ONCE_REWRITE_TAC[GSYM th] else failwith "map") THEN
    REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `lh_row_ctor vs k` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_ROW_AT]) THEN ASM_SIMP_TAC[LH_ROW_CTOR; FST; SND; MEM_EL];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_INDEXED; LH_LISTED; LH_NAMES; MEM_APPEND; LH_MEM_FLAT]) THEN
    ASM_MESON_TAC[]]);;

let LH_QUOT_NAMES = prove
 (`!e f. lh_bound_names e /\ lh_qmajor e f ==>
    lh_named e (lh_id_of e lh_r_mk) /\
    (!u a d b h. f = lh_call (lh_id_of e lh_r_qind) [u] [a;d;b;h]
           ==> lh_named e (lh_id_of e lh_r_qind)) /\
    (!u v a d b l h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;d;b;l;h]
           ==> lh_named e (lh_id_of e lh_r_qlift))`,
  REWRITE_TAC[LH_BOUND_NAMES; LH_NAMED; LH_QMAJOR; LH_PRESENT; ALL; LH_CALL; LH_APPS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_TERM_INJ; LH_TERM_DISTINCT] THEN
  ASM_MESON_TAC[]);;

(* Fresh ordinary entries cannot add an instance, a role, a block or
   a row at a previously known name. *)
let LH_STATIC = new_definition
 `lh_static e out <=>
    (!n fs nr. MEM (lh_block n fs nr) out <=> MEM (lh_block n fs nr) e) /\
    (!n v vs peers rows. MEM (lh_group n v vs peers rows) out <=> MEM (lh_group n v vs peers rows) e) /\
    (!k c. MEM (lh_roleof k c) out <=> MEM (lh_roleof k c) e) /\
    (!m r cap c us a. lh_named e c ==> (lh_decl out m r cap c us a <=> lh_decl e m r cap c us a))`;;

let LH_PAGES_STATIC = prove
 (`!e c n a b ss. lh_fresh e [c] ==> lh_static e (APPEND e (lh_pages c n a b ss))`,
  REPEAT GEN_TAC THEN
  MP_TAC(last(CONJUNCTS (SPECL [`c:num`;`n:num`;`a:lh_term`;`b:lh_body`;
      `ss:(num->num)list`] LH_PAGES_INFO))) THEN
  REWRITE_TAC[LH_ORDINARY_ENV] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_STATIC; LH_NAMED; LH_FRESH_ONE; LH_DECL; LH_INSTANCE_OK; MEM_APPEND; LH_PAGES_INFO]
  THEN MESON_TAC[]);;
