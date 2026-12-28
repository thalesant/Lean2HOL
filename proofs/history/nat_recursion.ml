let LH_BLOCK_GRANT_SIGNATURE = prove
 (`!l limit m fs nr f c ns.
    let out = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_block m fs nr) out /\ MEM f fs /\
    MEM c (lh_ctors f) /\ MEM (lh_checked (lh_name f) ns) out /\ LENGTH ns = m
    ==> MEM (lh_sig (lh_cname c) m (lh_con_type m f c)) out /\
        MEM (lh_checked (lh_cname c) ns) out`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[MEM] o MATCH_MP LH_LOCATE_BLOCK) THEN
  DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    STRIP_ASSUME_TAC(MATCH_MP LH_RECORD_BLOCK (CONJ p q)))) THEN
  let args = [`limit:num`;`lh_record_run [] xs`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`f:lh_family`] in
  MP_TAC(SPECL (args @ [`c:lh_ctor`;`ns:num list`;
    `lh_record_run [] (APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys))`])
    LH_RECORD_CTOR_GRANT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC); REWRITE_TAC[]] THEN
  MP_TAC(SPECL args LH_ISSUED_HEADER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_name f` o GEN_REWRITE_RULE I [LH_SAME_KEYS]) THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; LH_NAMED; MEM_APPEND] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~lh_named (lh_record_run [] xs) (lh_name f)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_FRESH;LH_NAMED;MEM]; ASM_MESON_TAC[LH_BOUND_NAMES; LH_PREPARED; LH_NAMED]]);;

let LH_NAT_DECLARATIONS = prove
 (`!l limit a z s nr r.
    let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_block 0 [lh_nat_family a z s] nr) e
    ==> lh_decl e 0 r 2 z [] (lh_const_tm a []) /\
        lh_decl e 0 r 2 s [] (lh_pi_tm (lh_const_tm a []) (lh_const_tm a []))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`]
  and fam = [`[lh_nat_family a z s]`;`nr:num list`;`lh_nat_family a z s`] in
  let z = `lh_con z [] [] []` and s = `lh_con s [] [lh_assume (lh_const_tm a [])] []` in
  MP_TAC(SPECL (args @ fam @ [z]) (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_ZERO_BLOCK_KEYS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MEM] THEN REWRITE_TAC[LH_NAT_FAMILY; LH_CTORS; MEM]; STRIP_TAC] THEN
  MAP_EVERY (fun c ->
    MP_TAC(SPECL (args @ [`0`] @ fam @ [c;`[]:num list`])
      (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BLOCK_GRANT_SIGNATURE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MEM;LENGTH] THEN REWRITE_TAC[LH_NAT_FAMILY; LH_CTORS; MEM];
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE lh_nat_rules)]) [z;s] THEN
  ASM_REWRITE_TAC[LH_DECL; LH_INSTANCE_OK; MAP; LH_ARGUMENTS; ALL; LENGTH] THEN
  CONJ_TAC THENL [EXISTS_TAC `0` THEN EXISTS_TAC `lh_const_tm a []`; EXISTS_TAC `0` THEN EXISTS_TAC `lh_pi_tm (lh_const_tm a []) (lh_const_tm a [])`] THEN
  ASM_REWRITE_TAC[LH_INST;LH_MAP_LEVELS; MAP]);;

let LH_HISTORY_NUM_REC = prove
 (`!k:num->A->bool raw next limit l en c.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    lh_present e lh_nat_roles /\ lh_numbers k w e en /\ lh_nat_peer e c
    ==> lh_num_rows k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
        lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) [])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[LH_PREFIX_READY] o
    CONJUNCT1 o GEN_REWRITE_RULE I [LH_REALIZED_PREFIX]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_HERE)) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> CHOOSE_TAC(MATCH_MP
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_NAT_REGISTRATION) (CONJ p q)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_VAL] o GEN_REWRITE_RULE I [LH_NUMBERS]) THEN
  let e = `lh_record_run [] l` and r = `\i:num. 0` in
  let id op = mk_comb(mk_comb(`lh_id_of`,e),op) in
  let ids = map id [`lh_r_nat`;`lh_r_z`;`lh_r_s`] in
  MP_TAC(SPECL ([`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] @
    ids @ [`nr:num list`;r]) (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_NAT_DECLARATIONS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[LH_VAL] THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_NAT_SIGNATURE_ROWS) THEN
  MAP_EVERY EXISTS_TAC ([e;r] @ tl ids) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o SPECL [`0`;r;`2`] o GEN_REWRITE_RULE I [LH_PRIOR_USES]) THEN
    MESON_TAC[LH_AGREES_REFL];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_NAT_SIGNATURE) THEN
    EXISTS_TAC `limit:num` THEN ASM_REWRITE_TAC[]]);;

let LH_HISTORY_CATALOG_COMPATIBLE = prove
 (`!k:num->A->bool raw next limit l en bt op name t.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    lh_operations k w e en bt /\ lh_catalog e op name t
    ==> !r d. lh_eval k w r d t = lh_operation_value k w e en bt op /\
              (!m n. lh_twice k (lh_eval k w r d t) (en m) (en n) = lh_result en bt op m n)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REALIZED_HERE)) THEN
  SUBGOAL_THEN `!c. lh_nat_peer (lh_record_run [] l) c ==>
    lh_num_rec k (lh_val (lh_prefix_table (k:num->A->bool) raw (lh_block_handler k next) l)
    (lh_record_run [] l) lh_r_nat) en
    (lh_prefix_table k raw (lh_block_handler k next) l (lh_global c [1]) [])` ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_OPERATIONS]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_CATALOG]) THEN
    ASM_MESON_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_NUM_REC];
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP
      (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_REALIZED_HERE)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_LIVE]) THEN
    ASM_MESON_TAC[LH_CATALOG_COMPATIBLE; LH_RELATIVE]]);;
