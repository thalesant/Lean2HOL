(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_GENERATED_MEMBER; LH_GENERATED_LAYER; LH_CHECKED_ROW_READS;
     LH_GENERATED_VOCAB; LH_GENERATED_PUBLISHED; LH_PACK_ROW_READS;
     LH_PACK_INCLUDES; LH_BACKS_INCLUDES; LH_EXPANSION_PCOUNT;
     LH_BACKED_ROW_SUPPORT; LH_OFNAT_TRANSACTION; LH_OFNAT_PROGRAM;
     LH_TEXT_NAT; LH_CHARS_SUPPORT; LH_BYTE_SUPPORT;
     LH_PUBLIC_SCOPE; LH_DELTA_TX_SCOPE; LH_DELTA_PROGRAM_SCOPE;
     LH_DELTA_READS; LH_DELTA_SUPPORT; LH_RUN_VOCAB;
     LH_HISTORY_NOTE_SUPPORT] in
  if List.length results <> 22 || List.length (List.sort_uniq compare results) <> 22
  then failwith "stage 14 note_support inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 note_support result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_GENERATED_MEMBER" LH_GENERATED_MEMBER
    `!n ps vs v peers t. MEM t (lh_generated_sigs n ps vs v peers) <=>
    ?i. i < LENGTH vs /\ t = lh_sig (EL i peers) n (lh_peer_type ps vs v i)`;
  lh_check "LH_GENERATED_LAYER" LH_GENERATED_LAYER
    `!e exp m r cap ps h wide vs n v peers tys rows.
    lh_prepared e /\ lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys rows)
    ==> lh_prepared (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))`;
  lh_check "LH_CHECKED_ROW_READS" LH_CHECKED_ROW_READS
    `!e n r cap ps vs v peers z row.
    lh_prepared e /\ lh_row_check e n r cap ps vs v peers z row ==>
    lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n))
      (lh_row_body (lh_formals n) vs peers z)`;
  lh_check "LH_GENERATED_VOCAB" LH_GENERATED_VOCAB
    `!e r n ps vs v peers z.
    z IN lh_vocab (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
    ==> z IN lh_vocab e \/
        ?i. i < LENGTH vs /\ z = lh_global (EL i peers) (list_of_seq r n)`;
  lh_check "LH_GENERATED_PUBLISHED" LH_GENERATED_PUBLISHED
    `!e r n ps vs v peers tys rows.
    LENGTH peers = LENGTH vs ==>
    lh_vocab (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers))) SUBSET
    lh_vocab (APPEND e (lh_permit r (lh_publish vs (lh_peers n v peers tys rows))))`;
  lh_check "LH_PACK_ROW_READS" LH_PACK_ROW_READS
    `!e exp m r cap ps h wide vs n v peers tys rows z.
    lh_prepared e /\ lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys rows) /\
    z < LENGTH (lh_rows vs) ==>
    lh_reads (lh_vocab (APPEND e (lh_permit r (lh_publish vs (lh_peers n v peers tys rows)))))
       (lh_from_list (list_of_seq r n)) (lh_row_body (lh_formals n) vs peers z)`;
  lh_check "LH_PACK_INCLUDES" LH_PACK_INCLUDES
    `!e m fs vs packs p r. MEM p packs ==>
    lh_includes
      (APPEND (APPEND e (lh_permit r (lh_skeleton m fs vs)))
              (lh_permit r (lh_publish vs p)))
      (APPEND e (lh_permit r (lh_block_items m fs vs packs)))`;
  lh_check "LH_BACKS_INCLUDES" LH_BACKS_INCLUDES
    `!e a r. lh_backs e a r ==>
    lh_includes (APPEND e (lh_permit r (FST (SND a)))) (lh_record_out e a)`;
  lh_check "LH_EXPANSION_PCOUNT" LH_EXPANSION_PCOUNT
    `!e m r cap fs ps h ks hits wide vs.
    ~(fs = []) /\ lh_expansion e m r cap fs ps h ks hits wide vs ==>
    lh_pcount vs = LENGTH ps`;
  lh_check "LH_BACKED_ROW_SUPPORT" LH_BACKED_ROW_SUPPORT
    `!e a r m fs ks hits wide vs packs n v peers tys rows z.
    lh_prepared e /\ lh_backs e a r /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n v peers tys rows) packs /\ z < LENGTH (lh_rows vs)
    ==> let t = lh_row_body (lh_formals n) vs peers z in
        lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z))) t /\
        lh_uscope n t /\
        lh_reads (lh_vocab (lh_record_out e a)) (lh_from_list (list_of_seq r n)) t`;
  lh_check "LH_OFNAT_TRANSACTION" LH_OFNAT_TRANSACTION
    `!tx e r cap items c.
    lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_roleof lh_r_ofnat c) items ==> lh_present e lh_nat_roles`;
  lh_check "LH_OFNAT_PROGRAM" LH_OFNAT_PROGRAM
    `!l cap e. lh_program lh_catalog cap e l /\
    (!c. MEM (lh_roleof lh_r_ofnat c) e ==> lh_present e lh_nat_roles)
    ==> !c. MEM (lh_roleof lh_r_ofnat c) (lh_record_run e l)
            ==> lh_present (lh_record_run e l) lh_nat_roles`;
  lh_check "LH_TEXT_NAT" LH_TEXT_NAT
    `!l cap. lh_program lh_catalog cap [] l /\
    lh_present (lh_record_run [] l) lh_text_roles ==>
    lh_present (lh_record_run [] l) lh_nat_roles`;
  lh_check "LH_CHARS_SUPPORT" LH_CHARS_SUPPORT
    `!e r. lh_present e lh_nat_roles /\ lh_present e lh_text_roles ==>
    !ns. lh_reads (lh_vocab e) r (lh_chars e ns) /\
         lh_scope 0 (lh_chars e ns) /\ lh_params (lh_chars e ns) = {}`;
  lh_check "LH_BYTE_SUPPORT" LH_BYTE_SUPPORT
    `!l cap r bs.
    let e = lh_record_run [] l in
    let t = lh_apply (lh_sym e lh_r_oflist) (lh_chars e (lh_scalars bs)) in
    lh_program lh_catalog cap [] l /\ lh_present e lh_text_roles ==>
    lh_reads (lh_vocab e) r t /\ lh_scope 0 t /\ lh_uscope 0 t`;
  lh_check "LH_PUBLIC_SCOPE" LH_PUBLIC_SCOPE
    `!b e r cap c n a j t. lh_ordinary_ok e r cap c n a b /\
    MEM (lh_delta c j t) (lh_public_body c n b) ==> lh_scope 0 t /\ lh_uscope j t`;
  lh_check "LH_DELTA_TX_SCOPE" LH_DELTA_TX_SCOPE
    `!tx e r cap items c j t. lh_transaction lh_catalog e r cap tx (APPEND e items) /\
    MEM (lh_delta c j t) items ==> lh_scope 0 t /\ lh_uscope j t`;
  lh_check "LH_DELTA_PROGRAM_SCOPE" LH_DELTA_PROGRAM_SCOPE
    `!l cap e. lh_program lh_catalog cap e l /\
    (!c j t. MEM (lh_delta c j t) e ==> lh_scope 0 t /\ lh_uscope j t)
    ==> !c j t. MEM (lh_delta c j t) (lh_record_run e l) ==> lh_scope 0 t /\ lh_uscope j t`;
  lh_check "LH_DELTA_READS" LH_DELTA_READS
    `!e m r cap c us a j b.
    lh_prepared e /\ lh_decl e m r cap c us a /\ MEM (lh_delta c j b) e ==>
    lh_reads (lh_vocab e) (lh_from_list (MAP (lh_leval r) us)) b`;
  lh_check "LH_DELTA_SUPPORT" LH_DELTA_SUPPORT
    `!l bound m r cap c us a j b.
    let e = lh_record_run [] l in
    lh_program lh_catalog bound [] l /\ lh_decl e m r cap c us a /\
    MEM (lh_delta c j b) e ==>
    lh_scope 0 b /\ lh_uscope j b /\
    lh_reads (lh_vocab e) (lh_from_list (MAP (lh_leval r) us)) b`;
  lh_check "LH_RUN_VOCAB" LH_RUN_VOCAB
    `!l e. lh_vocab e SUBSET lh_vocab (lh_record_run e l)`;
  lh_check "LH_HISTORY_NOTE_SUPPORT" LH_HISTORY_NOTE_SUPPORT
    `!l cap. lh_program lh_catalog cap [] l ==>
    let out = lh_record_run [] l in
    (!m r bound c us a j b.
       lh_decl out m r bound c us a /\ MEM (lh_delta c j b) out ==>
       lh_scope 0 b /\ lh_uscope j b /\
       lh_reads (lh_vocab out) (lh_from_list (MAP (lh_leval r) us)) b) /\
    (!r bs. lh_present out lh_text_roles ==>
       let t = lh_apply (lh_sym out lh_r_oflist) (lh_chars out (lh_scalars bs)) in
       lh_reads (lh_vocab out) r t /\ lh_scope 0 t /\ lh_uscope 0 t) /\
    (!pre a post r m fs ks hits wide vs packs n v peers tys rows z.
       let e = lh_record_run [] pre in
       l = APPEND pre (CONS a post) /\ lh_backs e a r /\
       FST a = lh_inductives m fs ks hits wide vs packs /\
       MEM (lh_peers n v peers tys rows) packs /\ z < LENGTH (lh_rows vs)
       ==> let t = lh_row_body (lh_formals n) vs peers z in
           let b = lh_from_list (list_of_seq r n) in
           lh_scope ((lh_pcount vs + lh_width vs) + LENGTH (lh_fields (lh_row_ctor vs z))) t /\
           lh_uscope n t /\ lh_reads (lh_vocab (lh_record_out e a)) b t /\
           lh_reads (lh_vocab out) b t)`;;
