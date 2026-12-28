(* The source decoder is the graph of canonical encoding. Equal prefixes
   consume the same number of bytes, even with different suffixes. *)
let LH_UTF8_PREFIX = prove
 (`!m n xs ys. lh_scalar m /\ lh_scalar n /\
    APPEND (lh_utf8 m) xs = APPEND (lh_utf8 n) ys ==> m = n /\ xs = ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_UTF8;
    ARITH_RULE `262144 = 4096 * 64`; ARITH_RULE `4096 = 64 * 64`; GSYM DIV_DIV] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[APPEND; CONS_11] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let LH_UTF8_BYTES = prove
 (`!n. lh_scalar n ==> ALL (\b. b < 256) (lh_utf8 n)`,
  REWRITE_TAC[LH_SCALAR; LH_UTF8] THEN GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[ALL] THEN ASM_ARITH_TAC);;

let LH_UTF8_NONEMPTY = prove
 (`!n xs. ~(APPEND (lh_utf8 n) xs = [])`,
  REWRITE_TAC[LH_UTF8] THEN REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[APPEND; NOT_CONS_NIL]);;

let LH_BYTES_UNIQUE = prove
 (`!ns ms. ALL lh_scalar ns /\ ALL lh_scalar ms /\
    lh_concat_map lh_utf8 ns = lh_concat_map lh_utf8 ms ==> ns = ms`,
  LIST_INDUCT_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[LH_CONCAT_MAP; ITLIST; ALL; CONS_11; LH_UTF8_NONEMPTY] THEN REWRITE_TAC[GSYM LH_CONCAT_MAP] THEN ASM_MESON_TAC[LH_UTF8_NONEMPTY; LH_UTF8_PREFIX]);;

let LH_SCALARS = new_definition
 `lh_scalars bs = @ns. lh_decode_bytes bs ns`;;

let LH_DECODE_UNIQUE = prove
 (`!bs ns. lh_decode_bytes bs ns ==> lh_scalars bs = ns`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_SCALARS] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[LH_DECODE_BYTES; LH_BYTES_UNIQUE]);;

let LH_BAD_UTF8 = prove
 (`~(?ns. lh_decode_bytes [192;128] ns) /\
    ~lh_scalar 55296 /\ ~lh_scalar 57343 /\ ~lh_scalar 1114112 /\
    lh_decode_bytes [65;226;130;172;240;159;152;128] [65;8364;128512]`,
  REWRITE_TAC[NOT_EXISTS_THM; LH_DECODE_BYTES; LH_CONCAT_MAP; ALL; ITLIST;
              LH_SCALAR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ITLIST; NOT_CONS_NIL] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[LH_UTF8] THEN REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[APPEND; CONS_11; NOT_CONS_NIL] THEN ASM_ARITH_TAC;
    REWRITE_TAC[LH_UTF8] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[APPEND]]);;
