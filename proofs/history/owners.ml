(* Keep the nominal constructor list. Fields of a copied constructor
   are checked at the specialized parameters and need not be identical. *)
let LH_LISTED = new_definition
 `lh_listed e f <=> ?m fs nr. MEM (lh_block m fs nr) e /\ MEM f fs`;;

let LH_NOMINAL = new_definition
 `lh_nominal e v <=>
   lh_listed e (lh_owner v) /\
   MAP lh_cname (lh_ctors (lh_spec v)) = MAP lh_cname (lh_ctors (lh_owner v))`;;

let LH_REGISTER = new_definition
 `lh_register e <=>
   ~MEM lh_templates e /\
   (!f. lh_listed e f ==> ?n t. MEM (lh_sig (lh_name f) n t) e) /\
   (!f g. lh_listed e f /\ lh_listed e g /\ lh_name f = lh_name g ==> f = g) /\
   (!n h vs cs rs. MEM (lh_group n h vs cs rs) e ==> ALL (lh_nominal e) vs)`;;

let LH_REGISTER_LAWS = prove
 (`!e m r cap. lh_register e ==> lh_unique_single e m r cap /\ lh_row_owner e m r cap`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_UNIQUE_SINGLE; LH_SINGLE] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_REGISTER]) THEN
    REWRITE_TAC[LH_LISTED] THEN MESON_TAC[CONS_11];
    REWRITE_TAC[LH_ROW_OWNER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `lh_nominal e (EL i vs)` MP_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LH_REGISTER; LH_PEER_AT; GSYM ALL_MEM]) THEN
      ASM_MESON_TAC[MEM_EL]; ALL_TAC] THEN
    REWRITE_TAC[LH_NOMINAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `lh_ctors (lh_owner (EL i vs)) = [c]` ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LH_REGISTER; LH_SINGLE; LH_LISTED]) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `MEM (lh_cname (lh_row_ctor vs j)) (MAP lh_cname (lh_ctors (lh_spec (EL i vs))))` MP_TAC THENL
     [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `lh_row_ctor vs j` THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP LH_ROW_BOUNDS) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LH_ROW_AT]) THEN
      ASM_SIMP_TAC[LH_ROW_CTOR; FST; SND; MEM_EL];
      ASM_REWRITE_TAC[MAP; MEM] THEN MESON_TAC[]]]);;

let LH_SPECIAL_NAMES = prove
 (`!ps us qs f. MAP lh_cname (lh_ctors (lh_special ps us qs f)) = MAP lh_cname (lh_ctors f)`,
  REWRITE_TAC[LH_SPECIAL; LH_CTORS; GSYM MAP_o; o_DEF; LH_SPECIAL_CTOR;
              LET_DEF; LET_END_DEF; LH_CNAME; ETA_AX]);;

let LH_COPY_NAMES = prove
 (`!key e sigs m r cap ps h vs out.
    lh_copy_guards e sigs m r cap ps h key /\ lh_copy_view ps key vs /\
    (!a. lh_listed e a ==> lh_listed out a) ==> ALL (lh_nominal out) vs`,
  MATCH_MP_TAC LH_KEY5_INDUCT THEN REWRITE_TAC[LH_COPY_GUARDS; LH_COPY_VIEW; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:lh_view` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (y:lh_view) vs`)) THEN
  REWRITE_TAC[LH_NOMINAL] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_OWNER; LH_SPEC; LH_SPECIAL_NAMES] THEN ASM_MESON_TAC[LH_LISTED]);;

let LH_EXPANSION_NAMES = prove
 (`!e m r cap fs ps h keys hits wide vs out.
   lh_expansion e m r cap fs ps h keys hits wide vs /\
   (!a. lh_listed e a \/ MEM a fs ==> lh_listed out a)
   ==> ALL (lh_nominal out) vs`,
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MEM_APPEND; LH_MEM_FLAT; I_THM] THEN
  X_GEN_TAC `v:lh_view` THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (v:lh_view) orig`)) THEN
    REWRITE_TAC[LH_ORIGINAL_VIEW; LH_NOMINAL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_OWNER; LH_SPEC] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP LH_PAIR_RIGHT o C CONJ (ASSUME `MEM (x:lh_view list) copies`)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    ASM_MESON_TAC[REWRITE_RULE[GSYM ALL_MEM] LH_COPY_NAMES]]);;
