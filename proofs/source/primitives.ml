(* Primitive names come from the history, never from their spelling. *)
let LH_ID_OF = new_definition
 `lh_id_of e k = @c. MEM (lh_roleof k c) e`;;

let LH_PRESENT = new_definition
 `lh_present e ks <=> ALL (\k. MEM (lh_roleof k (lh_id_of e k)) e) ks`;;

let LH_SYM = new_definition
 `lh_sym e k = lh_const_tm (lh_id_of e k) []`;;

let LH_NAT_ROLES = new_definition
 `lh_nat_roles = [lh_r_nat;lh_r_z;lh_r_s]`;;

let LH_BOOL_ROLES = new_definition
 `lh_bool_roles = [lh_r_bool;lh_r_false;lh_r_true]`;;

let LH_OPS = new_definition
 `lh_ops = [lh_r_add;lh_r_subtract;lh_r_mul;lh_r_pow;lh_r_div;lh_r_mod;
            lh_r_gcd;lh_r_land;lh_r_lor;lh_r_xor;lh_r_shl;lh_r_shr;lh_r_beq;lh_r_ble]`;;

let LH_COMPARE = new_definition
 `lh_compare k <=> k = lh_r_beq \/ k = lh_r_ble`;;

let LH_TRUTH = new_definition
 `lh_truth e b = lh_sym e (if b then lh_r_true else lh_r_false)`;;

let LH_ARITH = new_definition
 `lh_arith e k m n =
    if k = lh_r_beq then lh_truth e (m = n) else
    if k = lh_r_ble then lh_truth e (m <= n) else
    lh_numeral
      (if k = lh_r_add then m+n else if k = lh_r_subtract then m-n else
       if k = lh_r_mul then m*n else if k = lh_r_pow then m EXP n else
       if k = lh_r_div then m DIV n else if k = lh_r_mod then m MOD n else
       if k = lh_r_gcd then gcd(m,n) else
       if k = lh_r_land then binarysum (bitset m INTER bitset n) else
       if k = lh_r_lor then binarysum (bitset m UNION bitset n) else
       if k = lh_r_xor then binarysum ((bitset m DIFF bitset n) UNION
                                       (bitset n DIFF bitset m)) else
       if k = lh_r_shl then m * 2 EXP n else m DIV (2 EXP n))`;;

let LH_SUCCS = new_definition
 `lh_succs e n = ITER n (lh_apply (lh_sym e lh_r_s))`;;

let LH_DIGITS = new_definition
 `lh_digits e t n <=>
    t = lh_succs e n (lh_sym e lh_r_z) \/
    ?i j. n = i+j /\ t = lh_succs e i (lh_numeral j)`;;

let LH_ZERO_PAT = new_definition
 `lh_zero_pat e t <=> t = lh_sym e lh_r_z \/ t = lh_numeral 0`;;

(* The variables of an open scheme in source Section 5 range over Nat.
   In the literal alternative the numeral scheme provides that typing. *)
let LH_SUC_PAT = new_definition
 `lh_suc_pat e p g t x <=>
    (t = lh_apply (lh_sym e lh_r_s) x /\ lh_has p g x (lh_sym e lh_r_nat)) \/
    ?n. t = lh_numeral (SUC n) /\ x = lh_numeral n`;;

let LH_BINARY = new_definition
 `lh_binary e k x y = lh_apps (lh_sym e k) [x;y]`;;

let LH_OPEN_EQ = new_definition
 `lh_open_eq e p g k a b y <=>
    (lh_zero_pat e b /\
     (((k = lh_r_add \/ k = lh_r_subtract) /\ y = a) \/
      (k = lh_r_mul /\ y = lh_numeral 0) \/
      (k = lh_r_pow /\ y = lh_numeral 1) \/
      (lh_compare k /\ (?u. lh_suc_pat e p g a u) /\ y = lh_truth e F))) \/
    (k = lh_r_ble /\ lh_zero_pat e a /\ y = lh_truth e T) \/
    (?v. lh_suc_pat e p g b v /\
      ((k = lh_r_add /\ y = lh_apply (lh_sym e lh_r_s) (lh_binary e k a v)) \/
       (k = lh_r_mul /\ lh_present e [lh_r_add] /\
        y = lh_binary e lh_r_add (lh_binary e k a v) a) \/
       (k = lh_r_pow /\ lh_present e [lh_r_mul] /\
        y = lh_binary e lh_r_mul (lh_binary e k a v) a) \/
       (k = lh_r_beq /\ lh_zero_pat e a /\ y = lh_truth e F) \/
       (lh_compare k /\ ?u. lh_suc_pat e p g a u /\ y = lh_binary e k u v)))`;;

let LH_NUMERIC = new_definition
 `lh_numeric e p g x y t <=>
    ?k a b. MEM k lh_ops /\ lh_present e (CONS k lh_nat_roles) /\
       (lh_compare k ==> lh_present e lh_bool_roles) /\
       x = lh_binary e k a b /\
       t = lh_sym e (if lh_compare k then lh_r_bool else lh_r_nat) /\
       lh_has p g a (lh_sym e lh_r_nat) /\ lh_has p g b (lh_sym e lh_r_nat) /\
       (lh_open_eq e p g k a b y \/
        ?i j. lh_digits e a i /\ lh_digits e b j /\ y = lh_arith e k i j)`;;

(* Decoding by the graph of canonical encoding excludes overlong forms,
   truncated sequences, surrogates and values above U+10FFFF. *)
let LH_SCALAR = new_definition
 `lh_scalar n <=> n < 55296 \/ (57344 <= n /\ n < 1114112)`;;

let LH_UTF8 = new_definition
 `lh_utf8 n =
    if n < 128 then [n] else
    if n < 2048 then [192+n DIV 64;128+n MOD 64] else
    if n < 65536 then [224+n DIV 4096;128+(n DIV 64) MOD 64;128+n MOD 64]
    else [240+n DIV 262144;128+(n DIV 4096) MOD 64;
          128+(n DIV 64) MOD 64;128+n MOD 64]`;;

let LH_CONCAT_MAP = new_definition
 `lh_concat_map (f:A->B list) xs = ITLIST (\x ys. APPEND (f x) ys) xs []`;;

let LH_DECODE_BYTES = new_definition
 `lh_decode_bytes bs ns <=> ALL lh_scalar ns /\ bs = lh_concat_map lh_utf8 ns`;;

let LH_CHARS = new_definition
 `lh_chars e ns =
    ITLIST (\n xs. lh_call (lh_id_of e lh_r_cons) [lh_zero]
                     [lh_sym e lh_r_char;lh_apply (lh_sym e lh_r_ofnat) (lh_numeral n);xs])
           ns (lh_call (lh_id_of e lh_r_nil) [lh_zero] [lh_sym e lh_r_char])`;;

let LH_LITERAL = new_definition
 `lh_literal e x y t <=>
    lh_present e lh_nat_roles /\
    ((t = lh_sym e lh_r_nat /\
       ((x = lh_numeral 0 /\ y = lh_sym e lh_r_z) \/
        (?i. x = lh_numeral (SUC i) /\ y = lh_apply (lh_sym e lh_r_s) (lh_numeral i)))) \/
     (lh_present e [lh_r_str;lh_r_oflist;lh_r_list;lh_r_nil;lh_r_cons;lh_r_char;lh_r_ofnat] /\
      t = lh_sym e lh_r_str /\
      ?bs ns. x = lh_string bs /\ lh_decode_bytes bs ns /\
              y = lh_apply (lh_sym e lh_r_oflist) (lh_chars e ns)))`;;

let LH_QMAJOR = new_definition
 `lh_qmajor e f <=>
    lh_present e [lh_r_quot;lh_r_mk] /\
    ?u a d b h.
      (lh_present e [lh_r_qind] /\
       f = lh_call (lh_id_of e lh_r_qind) [u] [a;d;b;h]) \/
      (lh_present e [lh_r_qlift] /\
       ?v l. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;d;b;l;h])`;;

let LH_QUOT_BETA = new_definition
 `lh_quot_beta e m r cap p g x y t <=>
    ?u a d b h z w f q.
       lh_qmajor e f /\ x = lh_apply f z /\
       z = lh_call (lh_id_of e lh_r_mk) [u] [a;d;w] /\
       lh_prefix e m r cap p g (lh_id_of e lh_r_mk) [u] [a;d;w] q /\
       ((f = lh_call (lh_id_of e lh_r_qind) [u] [a;d;b;h] /\ y = lh_apply h w /\
         lh_prefix e m r cap p g (lh_id_of e lh_r_qind) [u] [a;d;b;h;z] t) \/
        ?v l. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;d;b;l;h] /\
              y = lh_apply l w /\
              lh_prefix e m r cap p g (lh_id_of e lh_r_qlift) [u;v] [a;d;b;l;h;z] t)`;;
