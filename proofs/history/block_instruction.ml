(* Choose a peer by public name, and prove that the ordinal in a
   supplied call is the one recovered from the declaration. *)
let LH_PUBLIC_INDEX = new_definition
 `lh_public_index (peers:num list) c = @i. i < LENGTH peers /\ EL i peers = c`;;

let LH_PUBLIC_INDEX_AT = prove
 (`!e n v vs peers rows i.
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e) /\
    MEM (lh_group n v vs peers rows) e /\ i < LENGTH peers
    ==> lh_public_index peers (EL i peers) = i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PAIRWISE (\x y. ~(x = y)) (peers:num list)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `lh_group n v vs peers rows` o MATCH_MP LH_FLAT_PIECE) THEN
    ASM_REWRITE_TAC[LH_ENTRY_NAMES];
    SUBGOAL_THEN `?j. j < LENGTH (peers:num list) /\ EL j peers = EL i peers`
      (STRIP_ASSUME_TAC o SELECT_RULE) THENL
     [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[LH_PUBLIC_INDEX] THEN ASM_MESON_TAC[LH_DISTINCT_EL]]]);;

let LH_CONSTRUCTOR_AT = new_definition
 `lh_constructor_at fs c f t <=>
   MEM f fs /\ MEM t (lh_ctors f) /\ lh_cname t = c`;;

let LH_NAMED_ELEMENT = prove
 (`!xs:A list f:A->B x y.
    PAIRWISE (\a b. ~(a = b)) (MAP f xs) /\ MEM x xs /\ MEM y xs /\ f x = f y ==> x = y`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MEM; PAIRWISE; GSYM ALL_MEM; MEM_MAP] THEN
  ASM_MESON_TAC[]);;

let LH_CONSTRUCTOR_UNIQUE = prove
 (`!fs c f t g u. PAIRWISE (\x y. ~(x = y)) (lh_names fs) /\
    lh_constructor_at fs c f t /\ lh_constructor_at fs c g u
    ==> f = g /\ t = u`,
  REWRITE_TAC[LH_NAMES; PAIRWISE_APPEND; LH_CONSTRUCTOR_AT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `f:lh_family = g` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`f:lh_family`; `g:lh_family`; `c:num`] o
       MATCH_MP LH_FLAT_UNIQUE) THEN
    REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[]; REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:lh_family` o MATCH_MP LH_FLAT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LH_NAMED_ELEMENT]);;

let LH_CTOR_INSTRUCTION = new_definition
 `lh_ctor_instruction (N:A->bool) c f t =
   (\G:lh_symbol->A lh_note->bool.
     lh_curry_notes N (lh_slot_build c (LENGTH (lh_pars f))) [] (\i. {})
        (LENGTH (lh_pars f) + LENGTH (lh_fields t)))`;;

let LH_BLOCK_INSTRUCTION = new_definition
 `lh_block_instruction (N:A->bool) fs c =
    if ?f t. lh_constructor_at fs c f t
    then @b. ?f t. lh_constructor_at fs c f t /\ b = lh_ctor_instruction N c f t
    else (\G. {})`;;

let LH_BLOCK_INSTRUCTION_AT = prove
 (`!N:A->bool fs c.
    lh_instruction (lh_block_instruction N fs c) /\
    (PAIRWISE (\x y. ~(x = y)) (lh_names fs) ==>
      !f t. lh_constructor_at fs c f t ==>
           lh_block_instruction N fs c = lh_ctor_instruction N c f t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_BLOCK_INSTRUCTION] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `?b. ?f t. lh_constructor_at fs c f t /\
                b = lh_ctor_instruction (N:A->bool) c f t`
      (STRIP_ASSUME_TAC o SELECT_RULE) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[LH_CTOR_INSTRUCTION] THEN MATCH_ACCEPT_TAC LH_BUILD_INSTRUCTION;
      ASM_MESON_TAC[LH_CONSTRUCTOR_UNIQUE]];
    SIMP_TAC[LH_CONSTANT_INSTRUCTION; LH_PURE_EMPTY] THEN ASM_MESON_TAC[]]);;

let LH_BLOCK_HEADER_EMPTY = prove
 (`!N:A->bool fs f. PAIRWISE (\x y. ~(x = y)) (lh_names fs) /\ MEM f fs ==>
    lh_block_instruction N fs (lh_name f) = (\G. {})`,
  REWRITE_TAC[LH_BLOCK_INSTRUCTION; LH_NAMES; PAIRWISE_APPEND; LH_CONSTRUCTOR_AT;
    LH_MEM_FLAT; MEM_MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;
