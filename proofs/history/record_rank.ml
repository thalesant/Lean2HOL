(* The position of the first record issuing a name, starting at one.
   Unused numbers have rank zero. Siblings have the same rank. *)
let LH_RECORD_RANK = new_recursive_definition list_RECURSION
 `(!c. lh_record_rank [] c = 0) /\
  (!a l c. lh_record_rank (CONS a l) c =
     if lh_named (lh_contribution a) c then 1
     else if lh_record_rank l c = 0 then 0 else SUC (lh_record_rank l c))`;;

let LH_RANK_ZERO = prove
 (`!l e c. lh_named (lh_record_run e l) c <=>
            lh_named e c \/ ~(lh_record_rank l c = 0)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_RECORD_RUN; LH_RECORD_RANK;
    LH_OUT_CONTRIBUTION] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH; NOT_SUC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_NAMED]) THEN
  REWRITE_TAC[LH_NAMED; MEM_APPEND] THEN ASM_MESON_TAC[]);;

let LH_NAMED_CONS = prove
 (`!h t c. lh_named (lh_record_run [] (CONS h t)) c <=>
    lh_named (lh_contribution h) c \/ lh_named (lh_record_run [] t) c`,
  REWRITE_TAC[LH_RECORD_RUN; LH_OUT_CONTRIBUTION; APPEND] THEN REWRITE_TAC[LH_RANK_ZERO; LH_NAMED; MEM]);;

let LH_RANK_POSITION = prove
 (`!xs a ys c.
    ~lh_named (lh_record_run [] xs) c /\ lh_named (lh_contribution a) c
    ==> lh_record_rank (APPEND xs (CONS a ys)) c = SUC (LENGTH xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_NAMED_CONS; APPEND; LENGTH; DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_RECORD_RANK; ARITH]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:lh_tx#lh_item list#(lh_item list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`;`c:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_RECORD_RANK] THEN
  ASM_REWRITE_TAC[NOT_SUC]);;

let LH_RANK_PAST = prove
 (`!xs ys c. lh_named (lh_record_run [] xs) c ==>
       lh_record_rank (APPEND xs ys) c <= LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_NAMED_CONS; APPEND; LENGTH] THENL
   [REWRITE_TAC[LH_RECORD_RUN; LH_NAMED; MEM]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_RECORD_RANK] THEN
  COND_CASES_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL [ARITH_TAC; REWRITE_TAC[LE_SUC]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let LH_RANK_BLOCK = prove
 (`!xs a ys cap n fs ks hits wide vs packs f.
    lh_program lh_catalog cap [] (APPEND xs (CONS a ys)) /\
    FST a = lh_inductives n fs ks hits wide vs packs /\ MEM f fs
    ==> lh_record_rank (APPEND xs (CONS a ys)) (lh_name f) = SUC (LENGTH xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  MATCH_MP_TAC LH_RANK_POSITION THEN REWRITE_TAC[LH_NAMED] THEN
  ASM_MESON_TAC[LH_ISSUED_HEADER; LH_FRESH_ONE]);;

(* Finite set of names of this or any later record. A spare head for
   the unused catalogue tail need only avoid actual signature heads. *)
let LH_SPARE = new_definition
 `lh_spare e = @m. !c. lh_named e c ==> c < m`;;

let LH_SPARE_BOUND = prove
 (`!e c. lh_named e c ==> c < lh_spare e`,
  GEN_TAC THEN REWRITE_TAC[LH_SPARE] THEN CONV_TAC SELECT_CONV THEN
  SPEC_TAC(`e:lh_item list`,`e:lh_item list`) THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_NAMED; MEM]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `m:num`) THEN
  ASM_CASES_TAC `?c n a. h = lh_sig c n a` THENL
   [FIRST_X_ASSUM STRIP_ASSUME_TAC THEN EXISTS_TAC `SUC (MAX c m)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_NAMED]) THEN
    ASM_REWRITE_TAC[LH_NAMED; MEM; injectivity "lh_item"] THEN
    ASM_MESON_TAC[ARITH_RULE `c < SUC(MAX c m)`; ARITH_RULE `x < m ==> x < SUC(MAX c m)`];
    EXISTS_TAC `m:num` THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_NAMED]) THEN
    REWRITE_TAC[LH_NAMED; MEM] THEN ASM_MESON_TAC[]]);;

let LH_RANK_NAMES = new_definition
 `lh_rank_names l j = list_of_set
    {c | lh_named (lh_record_run [] l) c /\ lh_record_rank l j <= lh_record_rank l c}`;;

let LH_IN_RANK_NAMES = prove
 (`!l j c. MEM c (lh_rank_names l j) <=>
        lh_named (lh_record_run [] l) c /\ lh_record_rank l j <= lh_record_rank l c`,
  REWRITE_TAC[LH_RANK_NAMES] THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `FINITE {c | lh_named (lh_record_run [] l) c /\
                        lh_record_rank l j <= lh_record_rank l c}` MP_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{c | c < lh_spare (lh_record_run [] l)}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[LH_SPARE_BOUND];
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP MEM_LIST_OF_SET th; IN_ELIM_THM])]);;

let LH_RANK_CUT = prove
 (`!xs a ys cap n fs ks hits wide vs packs f.
    let l = APPEND xs (CONS a ys) in
    lh_program lh_catalog cap [] l /\
    FST a = lh_inductives n fs ks hits wide vs packs /\ MEM f fs
    ==> (!c. ~MEM c (lh_rank_names l (lh_name f)) ==> lh_record_rank l c < lh_record_rank l (lh_name f)) /\
        (!c. lh_named (lh_record_run [] xs) c ==> ~MEM c (lh_rank_names l (lh_name f))) /\
        (!g. MEM g fs ==> MEM (lh_name g) (lh_rank_names l (lh_name f)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_IN_RANK_NAMES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g. MEM g fs ==> lh_record_rank (APPEND xs (CONS a ys)) (lh_name g) =
                   SUC (LENGTH xs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_RANK_BLOCK]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LH_RANK_ZERO] THEN ARITH_TAC;
    ASM_MESON_TAC[LH_RANK_PAST; ARITH_RULE `x <= n ==> ~(SUC n <= x)`];
    REWRITE_TAC[LH_RANK_ZERO] THEN ASM_MESON_TAC[NOT_SUC; LE_REFL]]);;

(* Include the current public names, since caller arguments can mention
   them before the installation has become a record in the prefix. *)
let LH_CALL_RANK = new_definition
 `lh_call_rank l gs c =
    if MEM c (lh_names gs) then SUC (LENGTH l) else lh_record_rank l c`;;

let LH_CALL_MASK = new_definition
 `lh_call_mask l gs j = APPEND (lh_names gs) (lh_rank_names l j)`;;

let LH_CALL_RANK_CUT = prove
 (`!xs a ys cap n fs ks hits wide vs packs f gs.
    let l = APPEND xs (CONS a ys) in
    let rank = lh_call_rank l gs and names = lh_call_mask l gs (lh_name f) in
    lh_program lh_catalog cap [] l /\ lh_fresh (lh_record_run [] l) (lh_names gs) /\
    FST a = lh_inductives n fs ks hits wide vs packs /\ MEM f fs
    ==> (!c. ~MEM c names ==> rank c < rank (lh_name f)) /\
        (!c. lh_named (lh_record_run [] xs) c ==> ~MEM c names) /\
        (!g. MEM g fs ==> MEM (lh_name g) names) /\
        (!c. MEM c (lh_names gs) ==> MEM c names)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`ys:(lh_tx#lh_item list#(lh_item list)list)list`;
    `cap:num`;`n:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`f:lh_family`] LH_RANK_CUT) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. lh_named (lh_record_run [] (APPEND xs (CONS a ys))) c ==>
                ~MEM c (lh_names gs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_FRESH; LH_NAMED]; ALL_TAC] THEN
  SUBGOAL_THEN `~MEM (lh_name f) (lh_names gs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_IN_RANK_NAMES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_CALL_RANK; LH_CALL_MASK; MEM_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE (BINDER_CONV o LAND_CONV o LAND_CONV)
        [CONJUNCT1(SPEC_ALL LH_PROGRAM_APPEND)]) THEN ASM_MESON_TAC[LH_RANK_ZERO];
    ASM_MESON_TAC[]; MESON_TAC[]]);;
