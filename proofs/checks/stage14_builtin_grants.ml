(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_LIST_FAMILY; LH_IDENTITY_FAMILY; LH_BASE_ROLE;
     LH_QUOTIENT_ROLES; LH_LIST_ROLE_TX; LH_LIST_REGISTRATION;
     LH_ROLE_PAIR; LH_IDENTITY_ROLE_TX; LH_IDENTITY_REGISTRATION;
     LH_BUILTIN_ROLE_TX; LH_BUILTIN_ORIGIN; LH_BUILTIN_READS;
     LH_SINGLE_VOCAB; LH_OFLIST_READ; LH_OFLIST_KEY;
     LH_OFLIST_GRANT; LH_ONE_SIBLING; LH_LIST_GRANTS;
     LH_IDENTITY_GRANTS; LH_TEXT_KEYS; LH_TX_ROLE_UNIQUE;
     LH_RECORD_ROLE_UNIQUE; LH_ROLE_CANONICAL; LH_VOCAB_GRANTED;
     LH_QUOTIENT_READS; LH_QUOTIENT_KEYS; LH_BUILTIN_ISSUE;
     LH_BUILTIN_WITNESS; LH_QUOTIENT_SCHEME_AT; LH_PROGRAM_READS_KEY;
     LH_QUOTIENT_SIGNATURE; LH_HISTORY_QUOTIENT_KEYS] in
  if List.length results <> 32 || List.length (List.sort_uniq compare results) <> 32
  then failwith "stage 14 builtin_grants inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 builtin_grants result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_LIST_ROLE_TX" LH_LIST_ROLE_TX
    `!tx e r cap items c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof lh_r_list c) items ==> ?cs. tx = lh_designation [lh_r_list;lh_r_nil;lh_r_cons] cs`;
  lh_check "LH_LIST_REGISTRATION" LH_LIST_REGISTRATION
    `!l limit. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_present e [lh_r_list;lh_r_nil;lh_r_cons]
    ==> ?nr. MEM (lh_block 1 [lh_list_family (lh_id_of e lh_r_list)
          (lh_id_of e lh_r_nil) (lh_id_of e lh_r_cons)] nr) e`;
  lh_check "LH_ROLE_PAIR" LH_ROLE_PAIR
    `!e out i j a b.
    out = APPEND e (MAP2 lh_roleof [i;j] [a;b]) /\
    (!op d. MEM op [i;j] ==> ~MEM (lh_roleof op d) e) /\ ~(i = j)
    ==> ~lh_present e [i;j] /\ lh_present out [i;j] /\
        lh_id_of out i = a /\ lh_id_of out j = b`;
  lh_check "LH_IDENTITY_ROLE_TX" LH_IDENTITY_ROLE_TX
    `!tx e r cap items c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof lh_r_identity c) items ==> ?cs. tx = lh_designation [lh_r_identity;lh_r_refl] cs`;
  lh_check "LH_IDENTITY_REGISTRATION" LH_IDENTITY_REGISTRATION
    `!l limit. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_present e [lh_r_identity;lh_r_refl]
    ==> ?nr. MEM (lh_block 1 [lh_identity_family (lh_id_of e lh_r_identity)
          (lh_id_of e lh_r_refl)] nr) e`;
  lh_check "LH_BUILTIN_ROLE_TX" LH_BUILTIN_ROLE_TX
    `!tx e r cap items op c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items /\ ~lh_base_role op
    ==> ?n t b. tx = lh_builtin op c n t b`;
  lh_check "LH_BUILTIN_ORIGIN" LH_BUILTIN_ORIGIN
    `!l limit op c.
    lh_program lh_catalog limit [] l /\ MEM (lh_roleof op c) (lh_record_run [] l) /\
    ~lh_base_role op
    ==> ?xs a ys n t b. l = APPEND xs (CONS a ys) /\
        FST a = lh_builtin op c n t b /\ lh_step_check lh_catalog limit (lh_record_run [] xs) a`;
  lh_check "LH_BUILTIN_READS" LH_BUILTIN_READS
    `!xs limit a op c n t b s.
    let e = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_prepared e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_builtin op c n t b /\ lh_backs e a s
    ==> lh_prim_scheme e op n t /\ (!i. ~MEM (lh_roleof op i) e) /\
        lh_reads (lh_vocab e) s t`;
  lh_check "LH_SINGLE_VOCAB" LH_SINGLE_VOCAB
    `!e c i. ~MEM lh_templates e /\ lh_global c [i] IN lh_vocab e
    ==> MEM (lh_checked c [i]) e \/
        (i = 0 /\ lh_present e lh_text_roles /\
         ?op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] /\ MEM (lh_roleof op c) e)`;
  lh_check "LH_OFLIST_READ" LH_OFLIST_READ
    `!e n t s. lh_prepared e /\ lh_prim_scheme e lh_r_oflist n t /\
    (!i. ~MEM (lh_roleof lh_r_oflist i) e) /\ lh_reads (lh_vocab e) s t
    ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
        MEM (lh_checked (lh_id_of e lh_r_list) [0]) e`;
  lh_check "LH_OFLIST_KEY" LH_OFLIST_KEY
    `!xs limit a c n t b.
    let e = lh_record_run [] xs in
    lh_program lh_catalog limit [] xs /\ lh_prepared e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_builtin lh_r_oflist c n t b
    ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
        MEM (lh_checked (lh_id_of e lh_r_list) [0]) e`;
  lh_check "LH_OFLIST_GRANT" LH_OFLIST_GRANT
    `!l limit c. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_roleof lh_r_oflist c) e
    ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
        MEM (lh_checked (lh_id_of e lh_r_list) [0]) e`;
  lh_check "LH_ONE_SIBLING" LH_ONE_SIBLING
    `!l limit f nr c i. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_block 1 [f] nr) e /\
    MEM (lh_checked (lh_name f) [i]) e /\ MEM c (lh_ctors f)
    ==> MEM (lh_sig (lh_cname c) 1 (lh_con_type 1 f c)) e /\
        MEM (lh_checked (lh_cname c) [i]) e`;
  lh_check "LH_LIST_GRANTS" LH_LIST_GRANTS
    `!l limit i. let e = lh_record_run [] l in
    let f = lh_list_family (lh_id_of e lh_r_list) (lh_id_of e lh_r_nil) (lh_id_of e lh_r_cons) in
    lh_program lh_catalog limit [] l /\ lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
    MEM (lh_checked (lh_id_of e lh_r_list) [i]) e
    ==> (!c. MEM c (lh_ctors f) ==>
          MEM (lh_sig (lh_cname c) 1 (lh_con_type 1 f c)) e /\
          MEM (lh_checked (lh_cname c) [i]) e) /\
        MEM (lh_checked (lh_id_of e lh_r_nil) [i]) e /\
        MEM (lh_checked (lh_id_of e lh_r_cons) [i]) e`;
  lh_check "LH_IDENTITY_GRANTS" LH_IDENTITY_GRANTS
    `!l limit i. let e = lh_record_run [] l in
    let f = lh_identity_family (lh_id_of e lh_r_identity) (lh_id_of e lh_r_refl) in
    lh_program lh_catalog limit [] l /\ lh_present e [lh_r_identity;lh_r_refl] /\
    MEM (lh_checked (lh_id_of e lh_r_identity) [i]) e
    ==> (!c. MEM c (lh_ctors f) ==>
          MEM (lh_sig (lh_cname c) 1 (lh_con_type 1 f c)) e /\
          MEM (lh_checked (lh_cname c) [i]) e) /\
        MEM (lh_checked (lh_id_of e lh_r_refl) [i]) e`;
  lh_check "LH_TEXT_KEYS" LH_TEXT_KEYS
    `!l limit c. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_roleof lh_r_oflist c) e
    ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
        (!op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] ==>
              MEM (lh_checked (lh_id_of e op) [0]) e)`;
  lh_check "LH_TX_ROLE_UNIQUE" LH_TX_ROLE_UNIQUE
    `!tx e r cap items op c i.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof op c) items /\ MEM (lh_roleof op i) items ==> i = c`;
  lh_check "LH_RECORD_ROLE_UNIQUE" LH_RECORD_ROLE_UNIQUE
    `!e limit a op c i. lh_step_check lh_catalog limit e a /\
    MEM (lh_roleof op c) (lh_contribution a) /\ MEM (lh_roleof op i) (lh_record_out e a)
    ==> i = c`;
  lh_check "LH_ROLE_CANONICAL" LH_ROLE_CANONICAL
    `!l limit op c. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_roleof op c) e
    ==> lh_id_of e op = c`;
  lh_check "LH_VOCAB_GRANTED" LH_VOCAB_GRANTED
    `!l limit c i. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_global c [i] IN lh_vocab e
    ==> MEM (lh_checked c [i]) e`;
  lh_check "LH_QUOTIENT_READS" LH_QUOTIENT_READS
    `!e op n t s.
    lh_quot_scheme e op n t /\ lh_reads (lh_vocab e) s t
    ==> (op = lh_r_quot /\ n = 1) \/
        (op = lh_r_mk /\ n = 1 /\ lh_global (lh_id_of e lh_r_quot) [s 0] IN lh_vocab e) \/
        (op = lh_r_qlift /\ n = 2 /\ lh_global (lh_id_of e lh_r_quot) [s 0] IN lh_vocab e /\
            lh_global (lh_id_of e lh_r_identity) [s 1] IN lh_vocab e) \/
        (op = lh_r_qind /\ n = 1 /\ lh_global (lh_id_of e lh_r_quot) [s 0] IN lh_vocab e /\
            lh_global (lh_id_of e lh_r_mk) [s 0] IN lh_vocab e)`;
  lh_check "LH_QUOTIENT_KEYS" LH_QUOTIENT_KEYS
    `!l limit op n t s. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ lh_quot_scheme e op n t /\ lh_reads (lh_vocab e) s t
    ==> (~(op = lh_r_quot) ==> MEM (lh_checked (lh_id_of e lh_r_quot) [s 0]) e) /\
        (op = lh_r_qind ==> MEM (lh_checked (lh_id_of e lh_r_mk) [s 0]) e) /\
        (op = lh_r_qlift ==>
            MEM (lh_checked (lh_id_of e lh_r_identity) [s 1]) e /\
            MEM (lh_checked (lh_id_of e lh_r_refl) [s 1]) e)`;
  lh_check "LH_BUILTIN_ISSUE" LH_BUILTIN_ISSUE
    `!e a op c n t b limit out ns.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_builtin op c n t b /\ lh_same_keys (lh_record_out e a) out /\
    MEM (lh_checked c ns) out
    ==> MEM (lh_checked c ns) (lh_contribution a) /\
        LENGTH ns = n /\ (!j u. MEM (lh_sig c j u) out <=> j = n /\ u = t)`;
  lh_check "LH_BUILTIN_WITNESS" LH_BUILTIN_WITNESS
    `!l limit op c ns.
    let out = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ ~lh_base_role op /\
    MEM (lh_roleof op c) out /\ MEM (lh_checked c ns) out
    ==> ?xs a ys t b.
        let e = lh_record_run [] xs in
        let s = lh_select_levels e a ns in
        l = APPEND xs (CONS a ys) /\ FST a = lh_builtin op c (LENGTH ns) t b /\
        lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
        lh_backs e a s /\ list_of_seq s (LENGTH ns) = ns /\
        lh_prim_scheme e op (LENGTH ns) t /\ lh_reads (lh_vocab e) s t /\
        (!j u. MEM (lh_sig c j u) out <=> j = LENGTH ns /\ u = t)`;
  lh_check "LH_QUOTIENT_SCHEME_AT" LH_QUOTIENT_SCHEME_AT
    `!e out op n t. lh_stable_roles e out /\ MEM op lh_quotient_roles /\ lh_prim_scheme e op n t
    ==> lh_quot_scheme out op n t`;
  lh_check "LH_PROGRAM_READS_KEY" LH_PROGRAM_READS_KEY
    `!l limit c ns t. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_sig c (LENGTH ns) t) e /\
    MEM (lh_checked c ns) e
    ==> lh_reads (lh_vocab e) (lh_from_list ns) t`;
  lh_check "LH_QUOTIENT_SIGNATURE" LH_QUOTIENT_SIGNATURE
    `!l limit op c ns. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM op lh_quotient_roles /\
    MEM (lh_roleof op c) e /\ MEM (lh_checked c ns) e
    ==> ?t. (!j u. MEM (lh_sig c j u) e <=> j = LENGTH ns /\ u = t) /\
            lh_quot_scheme e op (LENGTH ns) t /\ lh_reads (lh_vocab e) (lh_from_list ns) t`;
  lh_check "LH_HISTORY_QUOTIENT_KEYS" LH_HISTORY_QUOTIENT_KEYS
    `!l limit op c ns. let e = lh_record_run [] l and s = lh_from_list ns in
    lh_program lh_catalog limit [] l /\ MEM op lh_quotient_roles /\
    MEM (lh_roleof op c) e /\ MEM (lh_checked c ns) e
    ==> (~(op = lh_r_quot) ==> MEM (lh_checked (lh_id_of e lh_r_quot) [s 0]) e) /\
        (op = lh_r_qind ==> MEM (lh_checked (lh_id_of e lh_r_mk) [s 0]) e) /\
        (op = lh_r_qlift ==>
            MEM (lh_checked (lh_id_of e lh_r_identity) [s 1]) e /\
            MEM (lh_checked (lh_id_of e lh_r_refl) [s 1]) e)`;;
