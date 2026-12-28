(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ENTRY_NAMES; LH_TABLE_ROUTES; LH_PUBLIC_INDEX;
     LH_CONSTRUCTOR_AT; LH_CTOR_INSTRUCTION; LH_BLOCK_INSTRUCTION;
     LH_ITEM_INSTRUCTION; LH_ISSUED_NOTES; LH_GROUP_INSTRUCTION;
     LH_FLAT_APPEND; LH_FLAT_VOID; LH_FLAT_CONS;
     LH_FLAT_UNIQUE; LH_FLAT_PIECE; LH_FLAT_PUBLISH;
     LH_FLAT_SKELETON; LH_BLOCK_ENTRY_NAMES; LH_FLAT_BODY;
     LH_TX_ENTRY_NAMES; LH_STEP_ENTRY_NAMES; LH_ENTRY_NAMED;
     LH_ENTRY_DISTINCT_STEP; LH_ENTRY_DISTINCT_RUN; LH_HISTORY_ENTRY_NAMES;
     LH_ROUTES_UNIQUE; LH_HISTORY_TABLE; LH_PUBLIC_INDEX_AT;
     LH_NAMED_ELEMENT; LH_CONSTRUCTOR_UNIQUE; LH_BLOCK_INSTRUCTION_AT;
     LH_BLOCK_HEADER_EMPTY; LH_ITEM_RULES; LH_ISSUED_NOTES_EXISTS;
     LH_ISSUED_Q; LH_ISSUED_GROUP; LH_ISSUED_BLOCK;
     LH_ISSUED_DELTA; LH_ISSUED_BYTES; LH_GROUP_RULES;
     LH_HISTORY_NOTE_BANK] in
  if List.length results <> 40 || List.length (List.sort_uniq compare results) <> 40
  then failwith "stage 14 public_bank inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 public_bank result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_FLAT_APPEND" LH_FLAT_APPEND
    `!xs:A list ys f:A->B list. lh_concat_map f (APPEND xs ys) =
    APPEND (lh_concat_map f xs) (lh_concat_map f ys)`;
  lh_check "LH_FLAT_VOID" LH_FLAT_VOID
    `!xs:A list f:A->B list.
    (!x. MEM x xs ==> f x = []) ==> lh_concat_map f xs = []`;
  lh_check "LH_FLAT_CONS" LH_FLAT_CONS
    `!h:A t f:A->B list.
    lh_concat_map f (CONS h t) = APPEND (f h) (lh_concat_map f t)`;
  lh_check "LH_FLAT_UNIQUE" LH_FLAT_UNIQUE
    `!xs:A list f:A->B list.
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map f xs)
    ==> !a b c. MEM a xs /\ MEM b xs /\ MEM c (f a) /\ MEM c (f b) ==> a = b`;
  lh_check "LH_FLAT_PIECE" LH_FLAT_PIECE
    `!xs:A list f:A->B list.
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map f xs)
    ==> !a. MEM a xs ==> PAIRWISE (\x y. ~(x = y)) (f a)`;
  lh_check "LH_FLAT_PUBLISH" LH_FLAT_PUBLISH
    `!vs packs.
    lh_concat_map lh_entry_names (lh_concat_map (lh_publish vs) packs) =
    lh_concat_map lh_peer_names packs`;
  lh_check "LH_FLAT_SKELETON" LH_FLAT_SKELETON
    `!m fs vs. lh_concat_map lh_entry_names (lh_skeleton m fs vs) = lh_names fs`;
  lh_check "LH_BLOCK_ENTRY_NAMES" LH_BLOCK_ENTRY_NAMES
    `!e m r cap fs ks hits wide vs packs items.
    lh_install e m r cap fs ks hits wide vs packs (APPEND e items) ==>
    lh_fresh e (lh_concat_map lh_entry_names items)`;
  lh_check "LH_FLAT_BODY" LH_FLAT_BODY
    `!b c n. lh_concat_map lh_entry_names (lh_public_body c n b) = [] \/
           lh_concat_map lh_entry_names (lh_public_body c n b) = [c]`;
  lh_check "LH_TX_ENTRY_NAMES" LH_TX_ENTRY_NAMES
    `!tx e s cap items.
    lh_transaction lh_catalog e s cap tx (APPEND e items)
    ==> lh_fresh e (lh_concat_map lh_entry_names items)`;
  lh_check "LH_STEP_ENTRY_NAMES" LH_STEP_ENTRY_NAMES
    `!e a cap. lh_step_check lh_catalog cap e a ==>
    lh_fresh e (lh_concat_map lh_entry_names (lh_contribution a))`;
  lh_check "LH_ENTRY_NAMED" LH_ENTRY_NAMED
    `!e c. lh_prepared e /\ lh_indexed e /\ MEM c (lh_concat_map lh_entry_names e)
         ==> lh_named e c`;
  lh_check "LH_ENTRY_DISTINCT_STEP" LH_ENTRY_DISTINCT_STEP
    `!e a cap. lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog cap e a /\
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e)
    ==> PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names (lh_record_out e a))`;
  lh_check "LH_ENTRY_DISTINCT_RUN" LH_ENTRY_DISTINCT_RUN
    `!l cap e. lh_prepared e /\ lh_indexed e /\ lh_program lh_catalog cap e l /\
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e)
    ==> PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names (lh_record_run e l))`;
  lh_check "LH_HISTORY_ENTRY_NAMES" LH_HISTORY_ENTRY_NAMES
    `!l cap. lh_program lh_catalog cap [] l
    ==> PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names (lh_record_run [] l))`;
  lh_check "LH_ROUTES_UNIQUE" LH_ROUTES_UNIQUE
    `!e B bytes z a b:(lh_symbol->A lh_note->bool)->A lh_note->bool.
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e) /\
    lh_table_routes e B bytes z a /\ lh_table_routes e B bytes z b ==> a = b`;
  lh_check "LH_HISTORY_TABLE" LH_HISTORY_TABLE
    `!l cap B bytes:num list->(lh_symbol->A lh_note->bool)->A lh_note->bool.
    let e = lh_record_run [] l in
    lh_program lh_catalog cap [] l /\
    (!t c ns. MEM t e /\ MEM c (lh_entry_names t) ==> lh_instruction (B t c ns)) /\
    (!bs. lh_instruction (bytes bs))
    ==> ?G. (!z. lh_pure (G z)) /\
            (!t c ns. MEM t e /\ MEM c (lh_entry_names t)
                  ==> G (lh_global c ns) = B t c ns G) /\
            (!bs. G (lh_bytes bs) = bytes bs G)`;
  lh_check "LH_PUBLIC_INDEX_AT" LH_PUBLIC_INDEX_AT
    `!e n v vs peers rows i.
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e) /\
    MEM (lh_group n v vs peers rows) e /\ i < LENGTH peers
    ==> lh_public_index peers (EL i peers) = i`;
  lh_check "LH_NAMED_ELEMENT" LH_NAMED_ELEMENT
    `!xs:A list f:A->B x y.
    PAIRWISE (\a b. ~(a = b)) (MAP f xs) /\ MEM x xs /\ MEM y xs /\ f x = f y ==> x = y`;
  lh_check "LH_CONSTRUCTOR_UNIQUE" LH_CONSTRUCTOR_UNIQUE
    `!fs c f t g u. PAIRWISE (\x y. ~(x = y)) (lh_names fs) /\
    lh_constructor_at fs c f t /\ lh_constructor_at fs c g u
    ==> f = g /\ t = u`;
  lh_check "LH_BLOCK_INSTRUCTION_AT" LH_BLOCK_INSTRUCTION_AT
    `!N:A->bool fs c.
    lh_instruction (lh_block_instruction N fs c) /\
    (PAIRWISE (\x y. ~(x = y)) (lh_names fs) ==>
      !f t. lh_constructor_at fs c f t ==>
           lh_block_instruction N fs c = lh_ctor_instruction N c f t)`;
  lh_check "LH_BLOCK_HEADER_EMPTY" LH_BLOCK_HEADER_EMPTY
    `!N:A->bool fs f. PAIRWISE (\x y. ~(x = y)) (lh_names fs) /\ MEM f fs ==>
    lh_block_instruction N fs (lh_name f) = (\G. {})`;
  lh_check "LH_ITEM_RULES" LH_ITEM_RULES
    `!t k:num->A->bool w N J d tag D c ns.
    (!n v vs peers i us. lh_instruction (D n v vs peers i us))
    ==> lh_instruction (lh_item_instruction t k w N J d tag D c ns)`;
  lh_check "LH_ISSUED_NOTES_EXISTS" LH_ISSUED_NOTES_EXISTS
    `!k:num->A->bool w l cap N J d tag D.
    lh_program lh_catalog cap [] l /\
    (!n v vs peers i ns. lh_instruction (D n v vs peers i ns))
    ==> ?G. lh_issued_notes k w (lh_record_run [] l) N J d tag D G`;
  lh_check "LH_ISSUED_Q" LH_ISSUED_Q
    `!k:num->A->bool w e N J d tag D G.
    lh_issued_notes k w e N J d tag D G ==> lh_q_entries e N G tag`;
  lh_check "LH_ISSUED_GROUP" LH_ISSUED_GROUP
    `!k:num->A->bool w e N J d tag D G n v vs peers rows i ns.
    lh_issued_notes k w e N J d tag D G /\
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e) /\
    MEM (lh_group n v vs peers rows) e /\ i < LENGTH peers ==>
    G (lh_global (EL i peers) ns) = D n v vs peers i ns G`;
  lh_check "LH_ISSUED_BLOCK" LH_ISSUED_BLOCK
    `!k:num->A->bool w e N J d tag D G n fs nr f ns.
    lh_issued_notes k w e N J d tag D G /\
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e) /\
    MEM (lh_block n fs nr) e /\ MEM f fs ==>
    G (lh_global (lh_name f) ns) = {} /\
    (!t. MEM t (lh_ctors f) ==>
       G (lh_global (lh_cname t) ns) = lh_ctor_instruction N (lh_cname t) f t G)`;
  lh_check "LH_ISSUED_DELTA" LH_ISSUED_DELTA
    `!k:num->A->bool w l bound N J u tag D G m r cap d h c us a j b.
    let e = lh_record_run [] l in
    lh_program lh_catalog bound [] l /\ lh_issued_notes k w e N J u tag D G /\
    lh_decl e m r cap c us a /\ MEM (lh_delta c j b) e ==>
    G (lh_global c (MAP (lh_leval r) us)) =
       lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)`;
  lh_check "LH_ISSUED_BYTES" LH_ISSUED_BYTES
    `!k:num->A->bool w l bound N J u tag D G r d h.
    let e = lh_record_run [] l in
    lh_program lh_catalog bound [] l /\ lh_issued_notes k w e N J u tag D G /\
    lh_present e lh_text_roles ==> lh_string_notes k w e r N J G d h`;
  lh_check "LH_GROUP_RULES" LH_GROUP_RULES
    `!k:num->A->bool w N J d policy n v vs peers i ns.
    lh_instruction (lh_group_instruction k w N J d policy n v vs peers i ns)`;
  lh_check "LH_HISTORY_NOTE_BANK" LH_HISTORY_NOTE_BANK
    `!k:num->A->bool w l bound N J u tag policy.
    let e = lh_record_run [] l and D = lh_group_instruction k w N J u policy in
    lh_program lh_catalog bound [] l ==>
    ?G. lh_issued_notes k w e N J u tag D G /\ lh_q_entries e N G tag /\
        (!m r cap d h c us a j b. lh_decl e m r cap c us a /\ MEM (lh_delta c j b) e ==>
          G (lh_global c (MAP (lh_leval r) us)) =
            lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)) /\
        (!r d h. lh_present e lh_text_roles ==> lh_string_notes k w e r N J G d h) /\
        (!n fs nr f ns. MEM (lh_block n fs nr) e /\ MEM f fs ==>
           G (lh_global (lh_name f) ns) = {} /\
           (!t. MEM t (lh_ctors f) ==>
             G (lh_global (lh_cname t) ns) = lh_ctor_instruction N (lh_cname t) f t G)) /\
        (!n v vs peers rows i ns. MEM (lh_group n v vs peers rows) e /\ i < LENGTH peers ==>
           G (lh_global (EL i peers) ns) = D n v vs peers i ns G)`;;
