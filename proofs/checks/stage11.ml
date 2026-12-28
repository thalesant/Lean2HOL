(* Every theorem returned by the stage, including datatype packages. *)
let () =
  let results =
    [LH_NOTE_INDUCT; LH_NOTE_RECURSION; LH_CLEAN; LH_UNPACK_NOTES; LH_LIST_NOTES;
     LH_PACK_NOTES; LH_NOTES_LIST; LH_NOTES_FINITE; LH_PACK_NOTES_EQ; LH_PURE; LH_INPUT_NOTES;
     LH_INPUT_CLEAN; LH_INPUT_NOTES_EQ; LH_MASK; LH_ADMISSIBLE; LH_MASK_LAWS; LH_ASK;
     LH_TABULATE; LH_PRODUCT_NOTES; LH_SLICE; LH_BUILD_NOTES; LH_SELECT_NOTES; LH_READ_NOTES;
     LH_NEED; LH_FLOW; LH_NEED_CONST; LH_NEED_IN; LH_NEED_AND; LH_NEED_OR; LH_NEED_EXISTS;
     LH_NEED_FINITE; LH_FLOW_MONO; LH_FLOW_FINITE; LH_FLOW_UNION; LH_FLOW_COMPOSE;
     LH_FLOW_BASE; LH_TABLES; LH_TABLE_CHAIN; LH_TABLES_FIXED; LH_TABLES_INDUCT;
     LH_NEED_GUARD; LH_FLOW_ASK; LH_FLOW_MASK; LH_FLOW_TABULATE; LH_FLOW_PRODUCT;
     LH_FLOW_SELECT; LH_FLOW_READ; LH_FLOW_BUILD;
     LH_IN_TABULATE; LH_ASK_TABULATE; LH_IN_BUILD; LH_SELECT_BUILD; LH_READ_BUILD;
     LH_CLEAN_ASK; LH_CLEAN_TABULATE; LH_CLEAN_PRODUCT; LH_CLEAN_BUILD; LH_CLEAN_READ;
     LH_CLEAN_SELECT;
     LH_NOTES; LH_DECORATED; LH_ERASE; LH_NOTES_RENAME; LH_NOTES_LIFT; LH_NOTES_SUB;
     LH_NOTES_INST; LH_NOTES_PLUG; LH_FLOW_PUSH; LH_NOTES_FLOW; LH_BODY_FLOW; LH_PURE_PUSH;
     LH_PURE_EMPTY; LH_CLEAN_NOTES; LH_ADMISSIBLE_PUSH; LH_NOTES_ADMISSIBLE; LH_NOTES_BETA;
     LH_BANK; LH_SIMULTANEOUS; LH_BANK_FLOW; LH_PEER_TABLES; LH_FIELD_NOTES; LH_ROW_NOTES;
     LH_ROW_FLOW; LH_ROW_INSTRUCTION; LH_ROW_CLEAN; LH_GENERATED_ROW;
     LH_VECTOR_NOTES; LH_SLICE_VECTOR; LH_REVERSE_AT; LH_ROW_VALUES; LH_FEED_VALUES;
     LH_FEED_NOTES; LH_OPEN_ROW; LH_PROJECTION_RECORDS; LH_PROJECTION_VECTOR;
     LH_STRUCTURE_ROW; LH_FIELDLESS_ROW; LH_QUOTIENT_ROW;
     LH_CURRY_NOTES; LH_CURRY_NOTES_FLOW; LH_CURRY_NOTES_CLEAN; LH_DISPATCH; LH_DISPATCH_FLOW;
     LH_PURE_TAGS; LH_DISPATCH_CLEAN; LH_DISPATCH_CALL; LH_PEER_STEP; LH_SIMULTANEOUS_PEERS;
     LH_SITE; LH_SITE_CASES; LH_ACTION; LH_ERASE_VECTOR; LH_REBUILT_LIST; LH_ACTION_FIRES;
     LH_PEER_PROGRAM; LH_PEER_PROGRAM_EQ; LH_PEER_INSTALLED; LH_IOTA_NOTES;
     LH_SECTION_UNMASKED; LH_BETA_UNMASKED;
     LH_PROJ_TABLE; LH_QUOT_TABLE; LH_WATCH; LH_WATCH_VALUE; LH_UNFOLD_NOTES;
     LH_PROJECT_TABLE_EQ; LH_QUOT_TABLE_EQ; LH_NUMERIC_NOTES; LH_PRINCIPAL_NOTES;
     LH_SUCC_NOTES; LH_FRAME_NOTES; LH_DIRECTED_NOTES; LH_WH_NOTES; LH_PATH_NOTES;
     LH_MARKER; LH_CLEAR; LH_MARKER_STEP; LH_SATURATE; LH_FOLLOW; LH_PURE_RESPONSE;
     LH_PURE_NO_END; LH_FOLLOW_END; LH_PRODUCT_READ; LH_FOLLOW_PRODUCT;
     LH_TRAIL; LH_TRAIL_PATH; LH_TRAIL_SOUND; LH_EXPOSURE; LH_EXPOSE_END;
     LH_OBSERVATION_STABILITY; LH_COMPARE_EXPOSURES; LH_CLEAN_SPECIAL;
     LH_TIP; LH_TIP_APPS; LH_TIP_APPEND; LH_TIP_INVERSE; LH_SHORTER_CALL; LH_SUPPLIED_HEAD;
     LH_SPINE_SOURCE; LH_FORMAL_HEAD; LH_RIGID_HEAD;
     LH_PIECE; LH_PIECE_REFL; LH_PIECE_SOURCE; LH_EXTERNAL; LH_INHERITED; LH_CLASSIFY_PIECE;
     LH_RETRACED; LH_RETRACED_EQ; LH_RESTORED_PAIR; LH_PAST; LH_PAST_END; LH_PAST_PREMISE;
     LH_ORIGIN;
     LH_TAG_OBSERVATION; LH_FLAG_AND_PACK; LH_NO_STRUCTURE_SHORTCUT; LH_DEPENDENT_BRANCH;
     LH_MISSING_INPUT; LH_STRADDLING_HEAD] in
  if List.length results <> 180 || List.length (List.sort_uniq compare results) <> 180
  then failwith "Stage 11 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 11 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_NOTES_LIST" LH_NOTES_LIST
    `!xs:(num#A lh_note)list.
        lh_unpack_notes (lh_list_notes xs) = set_of_list xs /\
        (lh_clean (lh_list_notes xs) <=> !p. p IN set_of_list xs ==> lh_clean (SND p))`;
  lh_check "LH_NOTES_FINITE" LH_NOTES_FINITE
    `!u:num#A lh_note->bool. FINITE u ==>
       lh_unpack_notes (lh_pack_notes u) = u /\
       (lh_clean (lh_pack_notes u) <=> !p. p IN u ==> lh_clean (SND p))`;
  lh_check "LH_PACK_NOTES_EQ" LH_PACK_NOTES_EQ
    `!u v:num#A lh_note->bool.
       FINITE u /\ FINITE v ==> (lh_pack_notes u = lh_pack_notes v <=> u = v)`;
  lh_check "LH_INPUT_CLEAN" LH_INPUT_CLEAN
    `!u:A lh_note->bool. FINITE u ==> (lh_clean (lh_input_notes u) <=> lh_pure u)`;
  lh_check "LH_INPUT_NOTES_EQ" LH_INPUT_NOTES_EQ
    `!u v:A lh_note->bool.
       FINITE u /\ FINITE v ==> (lh_input_notes u = lh_input_notes v <=> u = v)`;
  lh_check "LH_MASK_LAWS" LH_MASK_LAWS
    `!N:A->bool x s. lh_admissible N x (lh_mask N x s) /\
       (lh_admissible N x s ==> lh_mask N x s = s) /\
       (lh_pure s ==> lh_pure (lh_mask N x s))`;
  lh_check "LH_NEED_CONST" LH_NEED_CONST
    `!p. lh_need (\s:X->bool. p)`;
  lh_check "LH_NEED_IN" LH_NEED_IN
    `!x:X. lh_need (\s. x IN s)`;
  lh_check "LH_NEED_AND" LH_NEED_AND
    `!p q:(X->bool)->bool. lh_need p /\ lh_need q ==> lh_need (\s. p s /\ q s)`;
  lh_check "LH_NEED_OR" LH_NEED_OR
    `!p q:(X->bool)->bool. lh_need p /\ lh_need q ==> lh_need (\s. p s \/ q s)`;
  lh_check "LH_NEED_EXISTS" LH_NEED_EXISTS
    `!p:Y->(X->bool)->bool. (!x. lh_need (p x)) ==> lh_need (\s. ?x. p x s)`;
  lh_check "LH_NEED_FINITE" LH_NEED_FINITE
    `!u:Y->bool f:(X->bool)->Y->bool.
       FINITE u /\ lh_flow f ==> lh_need (\s. u SUBSET f s)`;
  lh_check "LH_FLOW_MONO" LH_FLOW_MONO
    `!f:(X->bool)->Y->bool. lh_flow f ==> !s t. s SUBSET t ==> f s SUBSET f t`;
  lh_check "LH_FLOW_FINITE" LH_FLOW_FINITE
    `!f:(X->bool)->Y->bool s y.
       lh_flow f ==> (y IN f s <=> ?u. FINITE u /\ u SUBSET s /\ y IN f u)`;
  lh_check "LH_FLOW_UNION" LH_FLOW_UNION
    `!f:(X->bool)->Y->bool d.
       lh_flow f /\ ~(d = {}) /\
       (!s t. s IN d /\ t IN d ==> ?u. u IN d /\ s SUBSET u /\ t SUBSET u)
       ==> f (UNIONS d) = UNIONS (IMAGE f d)`;
  lh_check "LH_FLOW_COMPOSE" LH_FLOW_COMPOSE
    `!f:(Y->bool)->Z->bool g:(X->bool)->Y->bool.
       lh_flow f /\ lh_flow g ==> lh_flow (\s. f (g s))`;
  lh_check "LH_FLOW_BASE" LH_FLOW_BASE
    `(!u:Y->bool. lh_flow (\s:X->bool. u)) /\ lh_flow (\s:X->bool. s) /\
      (!i:num. lh_flow (\s:num#X->bool. lh_slice s i))`;
  lh_check "LH_TABLE_CHAIN" LH_TABLE_CHAIN
    `!f:(X->bool)->X->bool. lh_flow f ==>
       !m n. m <= n ==> ITER m f {} SUBSET ITER n f {}`;
  lh_check "LH_TABLES_FIXED" LH_TABLES_FIXED
    `!f:(X->bool)->X->bool. lh_flow f ==> f (lh_tables f) = lh_tables f`;
  lh_check "LH_TABLES_INDUCT" LH_TABLES_INDUCT
    `!f:(X->bool)->X->bool p.
       p {} /\ (!s. p s ==> p (f s))
       ==> !x. x IN lh_tables f ==> ?s. p s /\ x IN s`;
  lh_check "LH_NEED_GUARD" LH_NEED_GUARD
    `!a p:(X->bool)->bool. (a ==> lh_need p) ==> lh_need (\s. a /\ p s)`;
  lh_check "LH_FLOW_ASK" LH_FLOW_ASK
    `!s u:(X->bool)->A lh_note->bool x.
       lh_flow s /\ lh_flow u ==> lh_flow (\v. lh_ask (s v) x (u v))`;
  lh_check "LH_FLOW_MASK" LH_FLOW_MASK
    `!N:A->bool x s:(X->bool)->A lh_note->bool.
       lh_flow s ==> lh_flow (\v. lh_mask N x (s v))`;
  lh_check "LH_FLOW_TABULATE" LH_FLOW_TABULATE
    `!N:A->bool d b:(X->bool)->A->(A lh_note->bool)->A lh_note->bool.
       (!x f. lh_flow (\v. b v x f)) ==> lh_flow (\v. lh_tabulate N d (b v))`;
  lh_check "LH_FLOW_PRODUCT" LH_FLOW_PRODUCT
    `!a:A d b:(X->bool)->A->A lh_note->bool.
       (!x. lh_flow (\v. b v x)) ==> lh_flow (\v. lh_product_notes a d (b v))`;
  lh_check "LH_FLOW_SELECT" LH_FLOW_SELECT
    `!s:(X->bool)->A lh_note->bool j i.
       lh_flow s ==> lh_flow (\v. lh_select_notes j i (s v))`;
  lh_check "LH_FLOW_READ" LH_FLOW_READ
    `!s:(X->bool)->A lh_note->bool j b.
       lh_flow s /\ (!xs u. lh_flow (\v. b v xs u))
       ==> lh_flow (\v. lh_read_notes j (s v) (b v))`;
  lh_check "LH_FLOW_BUILD" LH_FLOW_BUILD
    `!s:(X->bool)->num#A lh_note->bool j xs.
       lh_flow s ==> lh_flow (\v. lh_build_notes j xs (s v))`;
  lh_check "LH_IN_TABULATE" LH_IN_TABULATE
    `!N:A->bool d b x f t. FINITE f ==>
       (lh_request x (lh_input_notes f) t IN lh_tabulate N d b <=>
        x IN d /\ lh_admissible N x f /\ t IN b x f)`;
  lh_check "LH_ASK_TABULATE" LH_ASK_TABULATE
    `!N:A->bool d b x s.
       x IN d /\ lh_admissible N x s /\ lh_flow (b x) ==>
       lh_ask (lh_tabulate N d b) x s = b x s`;
  lh_check "LH_IN_BUILD" LH_IN_BUILD
    `!j i xs ys:A list u s.
       FINITE u ==> (lh_built i ys (lh_pack_notes u) IN lh_build_notes j xs s <=>
                     i = j /\ ys = xs /\ u SUBSET s)`;
  lh_check "LH_SELECT_BUILD" LH_SELECT_BUILD
    `!j i xs:A list s. lh_select_notes j i (lh_build_notes j xs s) = lh_slice s i`;
  lh_check "LH_READ_BUILD" LH_READ_BUILD
    `!j xs:A list s b.
       lh_flow (b xs) ==> lh_read_notes j (lh_build_notes j xs s) b = b xs s`;
  lh_check "LH_CLEAN_ASK" LH_CLEAN_ASK
    `!s:A lh_note->bool x u. lh_pure s /\ lh_pure u ==> lh_pure (lh_ask s x u)`;
  lh_check "LH_CLEAN_TABULATE" LH_CLEAN_TABULATE
    `!N:A->bool d b.
       (!x f. x IN d /\ FINITE f /\ lh_admissible N x f /\ lh_pure f ==> lh_pure (b x f))
       ==> lh_pure (lh_tabulate N d b)`;
  lh_check "LH_CLEAN_PRODUCT" LH_CLEAN_PRODUCT
    `!a:A d b. (!x. x IN d ==> lh_pure (b x)) ==> lh_pure (lh_product_notes a d b)`;
  lh_check "LH_CLEAN_BUILD" LH_CLEAN_BUILD
    `!j xs:A list s. (!p. p IN s ==> lh_clean (SND p)) ==> lh_pure (lh_build_notes j xs s)`;
  lh_check "LH_CLEAN_READ" LH_CLEAN_READ
    `!j s:A lh_note->bool b. lh_pure s /\
       (!xs u. FINITE u /\ (!p. p IN u ==> lh_clean (SND p)) ==> lh_pure (b xs u))
       ==> lh_pure (lh_read_notes j s b)`;
  lh_check "LH_CLEAN_SELECT" LH_CLEAN_SELECT
    `!j i s:A lh_note->bool. lh_pure s ==> lh_pure (lh_select_notes j i s)`;
  lh_check "LH_ERASE" LH_ERASE
    `!k:num->A->bool w r N J G d p t.
       FST (lh_decorated k w r N J G d p t) = lh_eval k w r d t`;
  lh_check "LH_NOTES_RENAME" LH_NOTES_RENAME
    `!t k:num->A->bool w r N J G d p f.
       lh_notes k w r N J G d p (lh_rename f t) = lh_notes k w r N J G (d o f) (p o f) t`;
  lh_check "LH_NOTES_LIFT" LH_NOTES_LIFT
    `!k:num->A->bool w r N J G d p s x h.
       lh_notes k w r N J G (lh_push x d) (lh_push h p) o lh_lift s =
       lh_push h (lh_notes k w r N J G d p o s)`;
  lh_check "LH_NOTES_SUB" LH_NOTES_SUB
    `!t k:num->A->bool w r N J G d p s.
       lh_notes k w r N J G d p (lh_sub s t) =
       lh_notes k w r N J G (lh_eval k w r d o s) (lh_notes k w r N J G d p o s) t`;
  lh_check "LH_NOTES_INST" LH_NOTES_INST
    `!t k:num->A->bool w r N J G d p s.
       lh_notes k w r N J G d p (lh_inst s t) =
       lh_notes k w (lh_leval r o s) N J G d p t`;
  lh_check "LH_NOTES_PLUG" LH_NOTES_PLUG
    `!k:num->A->bool w r N J G d p x b.
       lh_notes k w r N J G d p (lh_plug x b) =
       lh_notes k w r N J G (lh_push (lh_eval k w r d x) d)
         (lh_push (lh_notes k w r N J G d p x) p) b`;
  lh_check "LH_FLOW_PUSH" LH_FLOW_PUSH
    `!p:(X->bool)->num->Y->bool h.
       lh_flow h /\ (!i. lh_flow (\s. p s i))
       ==> !i. lh_flow (\s. lh_push (h s) (p s) i)`;
  lh_check "LH_NOTES_FLOW" LH_NOTES_FLOW
    `!t k:num->A->bool w r N J G d p:(X->bool)->num->A lh_note->bool.
       (!z. lh_flow (\s. G s z)) /\ (!i. lh_flow (\s. p s i)) ==>
       lh_flow (\s. lh_notes k w r N J (G s) d (p s) t)`;
  lh_check "LH_BODY_FLOW" LH_BODY_FLOW
    `!b k:num->A->bool w r N J G d p x.
       lh_flow (\u. lh_notes k w r N J G (lh_push x d) (lh_push u p) b)`;
  lh_check "LH_PURE_PUSH" LH_PURE_PUSH
    `!p:num->A lh_note->bool h.
       lh_pure h /\ (!i. lh_pure (p i)) ==> !i. lh_pure (lh_push h p i)`;
  lh_check "LH_PURE_EMPTY" LH_PURE_EMPTY
    `lh_pure ({}:A lh_note->bool)`;
  lh_check "LH_CLEAN_NOTES" LH_CLEAN_NOTES
    `!names t k:num->A->bool w r N J G d p.
       lh_absent names t /\ (!i ns. ~MEM i names ==> lh_pure (G (lh_global i ns))) /\
       (!bs. lh_pure (G (lh_bytes bs))) /\ (!i. lh_pure (p i))
       ==> lh_pure (lh_notes k w r N J G d p t)`;
  lh_check "LH_ADMISSIBLE_PUSH" LH_ADMISSIBLE_PUSH
    `!N:A->bool d p x s.
       lh_admissible N x s /\ (!i. lh_admissible N (d i) (p i))
       ==> !i. lh_admissible N (lh_push x d i) (lh_push s p i)`;
  lh_check "LH_NOTES_ADMISSIBLE" LH_NOTES_ADMISSIBLE
    `!t k:num->A->bool w r N J G d p.
       (!i. lh_admissible N (d i) (p i))
       ==> lh_admissible N (lh_eval k w r d t) (lh_notes k w r N J G d p t)`;
  lh_check "LH_NOTES_BETA" LH_NOTES_BETA
    `!k:num->A->bool w r N J G d p a b x.
       (!i. lh_admissible N (d i) (p i)) /\
       ~(N (lh_eval k w r d (lh_lam_tm a b))) /\
       lh_eval k w r d x IN lh_el k (lh_eval k w r d a) /\
       lh_eval k w r d (lh_apply (lh_lam_tm a b) x) = lh_eval k w r d (lh_plug x b)
       ==> lh_notes k w r N J G d p (lh_apply (lh_lam_tm a b) x) =
           lh_notes k w r N J G d p (lh_plug x b)`;
  lh_check "LH_BANK_FLOW" LH_BANK_FLOW
    `!z. lh_flow (\s:lh_symbol#A lh_note->bool. lh_bank s z)`;
  lh_check "LH_PEER_TABLES" LH_PEER_TABLES
    `!b:(lh_symbol->A lh_note->bool)->lh_symbol->A lh_note->bool.
       (!z. lh_flow (\s. b (lh_bank s) z)) /\
       (!g. (!z. lh_pure (g z)) ==> !z. lh_pure (b g z))
       ==> let g = lh_bank (lh_tables (lh_simultaneous b)) in
           g = b g /\ (!z. lh_pure (g z))`;
  lh_check "LH_ROW_FLOW" LH_ROW_FLOW
    `!k:num->A->bool w r N J G d p row xs:A list.
       lh_flow (lh_row_notes k w r N J G d p row xs)`;
  lh_check "LH_ROW_INSTRUCTION" LH_ROW_INSTRUCTION
    `!k:num->A->bool w r N J G:(X->bool)->lh_symbol->A lh_note->bool d p row j s.
       (!z. lh_flow (\v. G v z)) /\ (!i. lh_flow (\v. p v i)) /\ lh_flow s ==>
       lh_flow (\v. lh_read_notes j (s v) (lh_row_notes k w r N J (G v) d (p v) row))`;
  lh_check "LH_ROW_CLEAN" LH_ROW_CLEAN
    `!k:num->A->bool w r N J G d p row j s.
       (!z. lh_pure (G z)) /\ (!i. lh_pure (p i)) /\ lh_pure s
       ==> lh_pure (lh_read_notes j s (lh_row_notes k w r N J G d p row))`;
  lh_check "LH_GENERATED_ROW" LH_GENERATED_ROW
    `!k:num->A->bool w r N J G d p us vs peers rows i j xs s.
       EL i rows = lh_row_body us vs peers i ==>
       lh_read_notes j (lh_build_notes j xs s)
          (lh_row_notes k w r N J G d p (EL i rows)) =
       lh_notes k w r N J G (d xs) (lh_field_notes p (LENGTH xs) s)
          (lh_row_body us vs peers i)`;
  lh_check "LH_SLICE_VECTOR" LH_SLICE_VECTOR
    `!p:lh_term->A lh_note->bool xs i. i < LENGTH xs ==>
       lh_slice (lh_vector_notes p xs) i = p (EL i xs)`;
  lh_check "LH_REVERSE_AT" LH_REVERSE_AT
    `!xs:A list i. i < LENGTH xs ==> EL i (REVERSE xs) = EL (LENGTH xs - SUC i) xs`;
  lh_check "LH_FEED_VALUES" LH_FEED_VALUES
    `!xs g f:lh_term->A.
       lh_row_values (f o g) (MAP f xs) = f o lh_feed g xs`;
  lh_check "LH_FEED_NOTES" LH_FEED_NOTES
    `!xs g p:lh_term->A lh_note->bool.
       lh_field_notes (p o g) (LENGTH xs) (lh_vector_notes p xs) = p o lh_feed g xs`;
  lh_check "LH_OPEN_ROW" LH_OPEN_ROW
    `!k:num->A->bool w r N J G d p args xs row.
       lh_row_notes k w r N J G
          (lh_row_values (lh_eval k w r d o lh_feed lh_var args))
          (lh_notes k w r N J G d p o lh_feed lh_var args) row
          (MAP (lh_eval k w r d) xs) (lh_vector_notes (lh_notes k w r N J G d p) xs) =
       lh_notes k w r N J G d p (lh_open_many (APPEND args xs) row)`;
  lh_check "LH_PROJECTION_RECORDS" LH_PROJECTION_RECORDS
    `!j i f:lh_term->A xs p.
       i < LENGTH xs ==>
       lh_select_notes j i (lh_build_notes j (MAP f xs) (lh_vector_notes p xs)) = p (EL i xs)`;
  lh_check "LH_PROJECTION_VECTOR" LH_PROJECTION_VECTOR
    `!j xs:A list s.
       (!q. q IN s ==> FST q < LENGTH xs) ==>
       {q | FST q < LENGTH xs /\
            SND q IN lh_select_notes j (FST q) (lh_build_notes j xs s)} = s`;
  lh_check "LH_STRUCTURE_ROW" LH_STRUCTURE_ROW
    `!k:num->A->bool w r N J G d p t j xs s.
       (!q. q IN s ==> FST q < LENGTH xs) ==>
       lh_row_notes k w r N J G d p t xs
         {q | FST q < LENGTH xs /\ SND q IN lh_select_notes j (FST q) (lh_build_notes j xs s)} =
       lh_read_notes j (lh_build_notes j xs s) (lh_row_notes k w r N J G d p t)`;
  lh_check "LH_FIELDLESS_ROW" LH_FIELDLESS_ROW
    `!k:num->A->bool w r N J G d p t j.
       lh_read_notes j (lh_build_notes j [] {}) (lh_row_notes k w r N J G d p t) =
       lh_notes k w r N J G (d []) p t`;
  lh_check "LH_QUOTIENT_ROW" LH_QUOTIENT_ROW
    `!j x:A u a.
       lh_read_notes j (lh_build_notes j [x] (IMAGE (\t. 0,t) u))
         (\xs s. lh_ask a (HD xs) (lh_slice s 0)) = lh_ask a x u`;
  lh_check "LH_CURRY_NOTES_FLOW" LH_CURRY_NOTES_FLOW
    `!n N:A->bool body xs p:(X->bool)->num->A lh_note->bool.
       (!ys v:(X->bool)->num->A lh_note->bool.
          (!i. lh_flow (\s. v s i)) ==> lh_flow (\s. body s ys (v s))) /\
       (!i. lh_flow (\s. p s i))
       ==> lh_flow (\s. lh_curry_notes N (body s) xs (p s) n)`;
  lh_check "LH_CURRY_NOTES_CLEAN" LH_CURRY_NOTES_CLEAN
    `!n N:A->bool body xs p.
       (!ys v. (!i. lh_pure (v i)) ==> lh_pure (body ys v)) /\
       (!i. lh_pure (p i))
       ==> lh_pure (lh_curry_notes N body xs p n)`;
  lh_check "LH_DISPATCH_FLOW" LH_DISPATCH_FLOW
    `!k:num->A->bool w r N J direct expr state slot tags row G xs
        p:(X->bool)->num->A lh_note->bool.
       (!z. lh_flow (\s. G s z)) /\ (!i. lh_flow (\s. p s i)) ==>
       lh_flow (\s. lh_dispatch k w r N J direct expr state slot tags row (G s) xs (p s))`;
  lh_check "LH_PURE_TAGS" LH_PURE_TAGS
    `!tags:num->bool f:num->A lh_note->bool.
       (!j. lh_pure (f j)) ==> lh_pure {t | ?j. tags j /\ t IN f j}`;
  lh_check "LH_DISPATCH_CLEAN" LH_DISPATCH_CLEAN
    `!k:num->A->bool w r N J direct expr state slot tags row G xs p.
       (!z. lh_pure (G z)) /\ (!i. lh_pure (p i)) ==>
       lh_pure (lh_dispatch k w r N J direct expr state slot tags row G xs p)`;
  lh_check "LH_DISPATCH_CALL" LH_DISPATCH_CALL
    `!k:num->A->bool w r N J direct expr state slot tags row G xs p n x u.
       lh_admissible N x u ==>
       lh_ask (lh_curry_notes N
         (lh_dispatch k w r N J direct expr state slot tags row G) xs p (SUC n)) x u =
       lh_curry_notes N (lh_dispatch k w r N J direct expr state slot tags row G)
          (CONS x xs) (lh_push u p) n`;
  lh_check "LH_SIMULTANEOUS_PEERS" LH_SIMULTANEOUS_PEERS
    `!k:num->A->bool w r N J active base arity direct expr state slot tags row.
       (!z:lh_symbol. lh_pure (base z)) ==>
       let step = lh_peer_step k w r N J active base arity direct expr state slot tags row in
       let G = lh_bank (lh_tables (lh_simultaneous step)) in
       G = step G /\ (!z. lh_pure (G z))`;
  lh_check "LH_SITE_CASES" LH_SITE_CASES
    `!e m r cap p g x y t. lh_iota e m r cap p g x y t <=>
        ?n v vs peers rows i k j us ps ls js z a c s vs' qs xs z' carrier ra ca b d.
          lh_site e m r cap p g x y t
         n v vs peers rows i k j us ps ls js z a c s vs' qs xs z' carrier ra ca b d`;
  lh_check "LH_ERASE_VECTOR" LH_ERASE_VECTOR
    `!N:A->bool E P xs.
       (!x. lh_admissible N (E x) (P x)) /\ ALL (\x. N (E x)) xs ==>
       lh_vector_notes P xs = {}`;
  lh_check "LH_REBUILT_LIST" LH_REBUILT_LIST
    `!e m r cap p g f us qs z xs carrier.
       lh_rebuild e m r cap p g f us qs z xs carrier
       ==> xs = list_of_seq (\i. lh_proj_tm f i z) (LENGTH xs)`;
  lh_check "LH_ACTION_FIRES" LH_ACTION_FIRES
    `!e m r cap p g vs a c ss us qs xs z z' carrier N:A->bool E P R out.
       LENGTH xs = LENGTH (lh_fields c) /\ (!x. lh_admissible N (E x) (P x)) /\
       (!ys. lh_flow (R ys)) /\
       lh_action e m r cap p g vs a c ss us qs xs z z' carrier N E P R out
       ==> out = R (MAP E xs) (lh_vector_notes P xs)`;
  lh_check "LH_PEER_PROGRAM_EQ" LH_PEER_PROGRAM_EQ
    `!k:num->A->bool w r N J G d h ps ls s n vs peers i rows xs.
       EL i rows = lh_row_body (lh_formals n) vs peers i ==>
       lh_peer_program k w r N J G d h (APPEND ps ls) s n vs peers i
          (MAP (lh_eval k w r d) xs) (lh_vector_notes (lh_notes k w r N J G d h) xs) =
       lh_notes k w r N J G d h (lh_open_many (APPEND ps (APPEND ls xs)) (lh_inst s (EL i rows)))`;
  lh_check "LH_IOTA_NOTES" LH_IOTA_NOTES
    `!k:num->A->bool w e m r cap g N J G d h p x y t.
       lh_peer_installed k w e m r cap g N J G d h /\
       (!i. lh_admissible N (d i) (h i)) /\
       (!goal. p goal ==> lh_derives e m r cap goal) /\
       lh_iota e m r cap p g x y t
       ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`;
  lh_check "LH_SECTION_UNMASKED" LH_SECTION_UNMASKED
    `!k:num->A->bool i j a b f N.
    oc_sizes k /\ lh_typed k i j a b /\ lh_section k a b f /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7)
    ==> ~N (lh_lam k a f)`;
  lh_check "LH_BETA_UNMASKED" LH_BETA_UNMASKED
    `!k:num->A->bool w e m r cap g N d p a b t.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7) /\
    (!z. p z ==> lh_derives e m r cap z) /\
    lh_pi_prem r cap p g a t /\ p (lh_eq (lh_ext g a) b b t)
    ==> ~N (lh_eval k w r d (lh_lam_tm a b))`;
  lh_check "LH_WATCH_VALUE" LH_WATCH_VALUE
    `!k:num->A->bool w e m r cap g N J G d h p x y t.
       lh_watch k w e m r cap g N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
       p (lh_eq g x y t)
       ==> lh_eval k w r d x = lh_eval k w r d y /\
           lh_eval k w r d x IN lh_el k (lh_eval k w r d t)`;
  lh_check "LH_UNFOLD_NOTES" LH_UNFOLD_NOTES
    `!k:num->A->bool w e m r cap g N J G d h p x y t.
       lh_watch k w e m r cap g N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
       p (lh_eq g x y t) /\ lh_unfold e m r cap p g x y t
       ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`;
  lh_check "LH_PROJECT_TABLE_EQ" LH_PROJECT_TABLE_EQ
    `!k:num->A->bool w r N J G d h x y.
       (!i. lh_admissible N (d i) (h i)) /\
       lh_proj_table J (lh_eval k w r d) (lh_notes k w r N J G d h) x y /\
       lh_eval k w r d x = lh_eval k w r d y
       ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`;
  lh_check "LH_QUOT_TABLE_EQ" LH_QUOT_TABLE_EQ
    `!k:num->A->bool w r N J G d h x y.
       lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h) x y /\
       lh_eval k w r d x = lh_eval k w r d y
       ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`;
  lh_check "LH_NUMERIC_NOTES" LH_NUMERIC_NOTES
    `!k:num->A->bool w r N J G d h x y.
       (!i. lh_admissible N (d i) (h i)) /\ N (lh_eval k w r d x) /\
       lh_eval k w r d x = lh_eval k w r d y
       ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`;
  lh_check "LH_PRINCIPAL_NOTES" LH_PRINCIPAL_NOTES
    `!k:num->A->bool w e m r cap g N J G d h p x y t.
       lh_watch k w e m r cap g N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
       p (lh_eq g x y t) /\ lh_principal e m r cap p g x y t
       ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`;
  lh_check "LH_SUCC_NOTES" LH_SUCC_NOTES
    `!k:num->A->bool w r N J G d h e u v n.
       lh_decorated k w r N J G d h u = lh_decorated k w r N J G d h v ==>
       lh_decorated k w r N J G d h (lh_succs e n u) =
       lh_decorated k w r N J G d h (lh_succs e n v)`;
  lh_check "LH_FRAME_NOTES" LH_FRAME_NOTES
    `!k:num->A->bool w e m r cap g N J G d h p u v a x y t.
       lh_decorated k w r N J G d h u = lh_decorated k w r N J G d h v /\
       lh_frame e m r cap p g u v a x y t
       ==> lh_decorated k w r N J G d h x = lh_decorated k w r N J G d h y`;
  lh_check "LH_DIRECTED_NOTES" LH_DIRECTED_NOTES
    `!k:num->A->bool w e m r cap g N J G d h p x y t.
       lh_watch k w e m r cap g N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
       (!u v a. p (lh_wh g u v a) ==>
         lh_decorated k w r N J G d h u = lh_decorated k w r N J G d h v) /\
       lh_directed e m r cap p g x y t
       ==> lh_decorated k w r N J G d h x = lh_decorated k w r N J G d h y`;
  lh_check "LH_WH_NOTES" LH_WH_NOTES
    `!k:num->A->bool w e m r cap g N J G d h x y t.
       lh_watch k w e m r cap g N J G d h /\ lh_derives e m r cap (lh_wh g x y t)
       ==> lh_decorated k w r N J G d h x = lh_decorated k w r N J G d h y`;
  lh_check "LH_PATH_NOTES" LH_PATH_NOTES
    `!k:num->A->bool w e m r cap g N J G d h x y t.
       lh_watch k w e m r cap g N J G d h /\
       lh_path (lh_derives e m r cap) g x y t
       ==> lh_decorated k w r N J G d h x = lh_decorated k w r N J G d h y`;
  lh_check "LH_MARKER_STEP" LH_MARKER_STEP
    `!k:num->A->bool N b js a n x s.
       ~N a /\ lh_admissible N x s ==>
       lh_ask (lh_marker k N b js a (SUC n)) x s =
       lh_marker k N b (APPEND js [x]) (lh_app k a x) n`;
  lh_check "LH_SATURATE" LH_SATURATE
    `!xs k:num->A->bool w r N J G d h f b js.
       (!i. lh_admissible N (d i) (h i)) /\ lh_clear N (lh_eval k w r d) f xs /\
       lh_notes k w r N J G d h f = lh_marker k N b js (lh_eval k w r d f) (LENGTH xs)
       ==> lh_notes k w r N J G d h (lh_apps f xs) =
           {lh_stop b (APPEND js (MAP (lh_eval k w r d) xs))}`;
  lh_check "LH_PURE_RESPONSE" LH_PURE_RESPONSE
    `!s x:A. lh_pure s ==> lh_pure {t | lh_response x t IN s}`;
  lh_check "LH_PURE_NO_END" LH_PURE_NO_END
    `!xs k:num->A->bool s ds b js.
       lh_pure s ==> ~lh_follow k s xs ds b js`;
  lh_check "LH_FOLLOW_END" LH_FOLLOW_END
    `!xs k:num->A->bool i ys ds b js.
       lh_follow k {lh_stop i ys} xs ds b js <=>
         xs = [] /\ ds = [] /\ b = i /\ js = ys`;
  lh_check "LH_PRODUCT_READ" LH_PRODUCT_READ
    `!a:A d h.
       (!c. lh_domain c IN lh_product_notes a d h <=> c = a) /\
       (!x. x IN d ==> {t | lh_response x t IN lh_product_notes a d h} = h x) /\
       (!b js. ~(lh_stop b js IN lh_product_notes a d h))`;
  lh_check "LH_FOLLOW_PRODUCT" LH_FOLLOW_PRODUCT
    `!k:num->A->bool a h x xs ds b js.
       lh_follow k (lh_product_notes a (lh_el k a) h) (CONS x xs) ds b js <=>
       x IN lh_el k a /\
       ?rest. ds = CONS a rest /\ lh_follow k (h x) xs rest b js`;
  lh_check "LH_TRAIL_PATH" LH_TRAIL_PATH
    `!k:num->A->bool w e m r cap g N J G d h x y a.
        lh_watch k w e m r cap g N J G d h /\
        lh_path (lh_derives e m r cap) g x y a
        ==> lh_trail k w r N J G d h x y`;
  lh_check "LH_TRAIL_SOUND" LH_TRAIL_SOUND
    `!k:num->A->bool w r N J G d h t u.
       lh_trail k w r N J G d h t u ==>
       lh_eval k w r d t = lh_eval k w r d u /\
       lh_notes k w r N J G d h t = lh_notes k w r N J G d h u`;
  lh_check "LH_EXPOSE_END" LH_EXPOSE_END
    `!k:num->A->bool w r N J G d h t R.
       lh_exposure k w r N J G d h t R 0 ==>
       !xs ds b js. lh_follow k (lh_notes k w r N J G d h t) xs ds b js <=> R xs ds b js`;
  lh_check "LH_OBSERVATION_STABILITY" LH_OBSERVATION_STABILITY
    `!n k:num->A->bool w r N J G d h t R.
       lh_exposure k w r N J G d h t R n ==>
       !xs ds b js. lh_follow k (lh_notes k w r N J G d h t) xs ds b js <=> R xs ds b js`;
  lh_check "LH_COMPARE_EXPOSURES" LH_COMPARE_EXPOSURES
    `!k:num->A->bool w r N J G d h t R n w' r' N' J' G' d' h' t' Q m.
       lh_exposure k w r N J G d h t R n /\
       lh_exposure k w' r' N' J' G' d' h' t' Q m /\
       lh_notes k w r N J G d h t = lh_notes k w' r' N' J' G' d' h' t'
       ==> R = Q`;
  lh_check "LH_CLEAN_SPECIAL" LH_CLEAN_SPECIAL
    `!k:num->A->bool w r N J G d h names s q t y.
       lh_absent names t /\
       (!i ns. ~MEM i names ==> lh_pure (G (lh_global i ns))) /\
       (!bs. lh_pure (G (lh_bytes bs))) /\
       (!i. lh_pure (lh_notes k w r N J G d h (s i))) /\
       lh_trail k w r N J G d h (lh_sub s (lh_inst q t)) y
       ==> lh_pure (lh_notes k w r N J G d h y) /\
           !xs ds b js. ~lh_follow k (lh_notes k w r N J G d h y) xs ds b js`;
  lh_check "LH_TIP_APPS" LH_TIP_APPS
    `!xs f ys. lh_tip (lh_apps f xs) ys = lh_tip f (APPEND xs ys)`;
  lh_check "LH_TIP_APPEND" LH_TIP_APPEND
    `!t xs ys. lh_tip t (APPEND xs ys) =
        (FST (lh_tip t xs),APPEND (SND (lh_tip t xs)) ys)`;
  lh_check "LH_TIP_INVERSE" LH_TIP_INVERSE
    `!t xs. lh_apps (FST (lh_tip t xs)) (SND (lh_tip t xs)) = lh_apps t xs`;
  lh_check "LH_SHORTER_CALL" LH_SHORTER_CALL
    `!t ys f us xs. lh_apps t ys = lh_call f us xs ==>
       ?zs. t = lh_call f us zs /\ xs = APPEND zs ys`;
  lh_check "LH_SUPPLIED_HEAD" LH_SUPPLIED_HEAD
    `!t ys f us xs. lh_tip t ys = (lh_const_tm f us,xs) ==>
       ?zs. t = lh_call f us zs /\ xs = APPEND zs ys`;
  lh_check "LH_SPINE_SOURCE" LH_SPINE_SOURCE
    `!t args s f us xs.
       lh_tip (lh_sub s t) (MAP (lh_sub s) args) = (lh_const_tm f us,xs) ==>
         (?ys. lh_apps t args = lh_call f us ys /\ xs = MAP (lh_sub s) ys) \/
         (?i ys zs. lh_apps t args = lh_apps (lh_var i) ys /\
              s i = lh_call f us zs /\ xs = APPEND zs (MAP (lh_sub s) ys))`;
  lh_check "LH_FORMAL_HEAD" LH_FORMAL_HEAD
    `!t s f us xs. lh_sub s t = lh_call f us xs ==>
         (?ys. t = lh_call f us ys /\ xs = MAP (lh_sub s) ys) \/
         (?i ys zs. t = lh_apps (lh_var i) ys /\
             s i = lh_call f us zs /\ xs = APPEND zs (MAP (lh_sub s) ys))`;
  lh_check "LH_RIGID_HEAD" LH_RIGID_HEAD
    `!xs k:num->A->bool w r N J G d h f.
       lh_notes k w r N J G d h f = {} ==> lh_notes k w r N J G d h (lh_apps f xs) = {}`;
  lh_check "LH_PIECE_REFL" LH_PIECE_REFL
    `!t. lh_piece t t`;
  lh_check "LH_PIECE_SOURCE" LH_PIECE_SOURCE
    `!t z s n. lh_piece z (lh_sub (ITER n lh_lift s) t) ==>
        (?m i. lh_piece z (ITER m lh_lift s i)) \/
        (?m u. lh_piece u t /\ lh_sub (ITER m lh_lift s) u = z)`;
  lh_check "LH_CLASSIFY_PIECE" LH_CLASSIFY_PIECE
    `!names s t f us xs. lh_piece (lh_call f us xs) (lh_sub s t)
       ==> lh_external names s (lh_call f us xs) \/ lh_inherited names s t f us xs`;
  lh_check "LH_RETRACED_EQ" LH_RETRACED_EQ
    `!t u. lh_retraced t u ==> u = t`;
  lh_check "LH_RESTORED_PAIR" LH_RESTORED_PAIR
    `!t u v r q a b.
       lh_retraced (lh_sub u (lh_inst r t)) a /\
       lh_retraced (lh_sub (lh_sub v o (lh_inst q o u)) (lh_inst (lh_lsub q o r) t)) b
       ==> lh_sub v (lh_inst q a) = b`;
  lh_check "LH_PAST_END" LH_PAST_END
    `!k:num->A->bool w r N J G d h t C P.
       lh_past k w r N J G d h t C P 0 ==>
       !xs ds b js. lh_follow k (lh_notes k w r N J G d h t) xs ds b js
         ==> ?i. C i b /\ P i xs ds js`;
  lh_check "LH_PAST_PREMISE" LH_PAST_PREMISE
    `!n k:num->A->bool w r N J G d h t C P.
       lh_past k w r N J G d h t C P n ==>
       !xs ds b js. lh_follow k (lh_notes k w r N J G d h t) xs ds b js
         ==> ?i. C i b /\ P i xs ds js`;
  lh_check "LH_ORIGIN" LH_ORIGIN
    `!k:num->A->bool w r N J G d h names t s earlier later paint
         C P n Q m public W X f us args xs ds b js.
       lh_retraced t earlier /\ lh_retraced (lh_sub s t) later /\
       lh_past k w r N J G d h (paint (lh_sub s earlier)) C P n /\
       lh_exposure k w r N J G d h (paint later) Q m /\
       (!i j. C i j ==> public j = lh_sub s (W i)) /\
       (X (public b) js \/
         (public b = lh_call f us args /\ lh_piece (lh_call f us args) (lh_sub s t) /\
          (lh_inherited names s t f us args ==> Q xs ds b js)))
       ==> X (public b) js \/ lh_external names s (public b) \/
           ?i. public b = lh_sub s (W i) /\ P i xs ds js`;
  lh_check "LH_TAG_OBSERVATION" LH_TAG_OBSERVATION
    `!k:num->A->bool w r N J G d p j a b js.
       let mk = (lh_star k,lh_build_notes j [a] {(0,lh_stop b js)}) in
       let opaque = (lh_star k,{}:A lh_note->bool) in
       let reader = lh_row_notes k w r N J G d p (lh_var 0) in
       FST mk = FST opaque /\
       lh_read_notes j (SND mk) reader = {lh_stop b js} /\
       lh_read_notes j (SND opaque) reader = {} /\
       ~(lh_stop b js IN lh_read_notes j (SND opaque) reader)`;
  lh_check "LH_FLAG_AND_PACK" LH_FLAG_AND_PACK
    `!k:num->A->bool w r N J G d p a b i js s j.
       p 0 = {lh_stop i js} ==>
         lh_row_notes k w r N J G d p (lh_var 0) [] {} = {lh_stop i js} /\
         lh_row_notes k w r N J G d p (lh_var 2) [a;b] s = {lh_stop i js} /\
         lh_row_notes k w r N J G d p (lh_var 1) [a;b] s =
           lh_select_notes j 0 (lh_build_notes j [a;b] s)`;
  lh_check "LH_NO_STRUCTURE_SHORTCUT" LH_NO_STRUCTURE_SHORTCUT
    `!f c t e m r cap p g us qs xs z z' carrier.
       let a = lh_special_pair f c t in
       ~(z = z') ==>
       ~lh_major_mode e m r cap p g [a] a (lh_row_ctor [a] 0) (lh_row_shapes [a] 0)
         us qs xs z z' carrier`;
  lh_check "LH_DEPENDENT_BRANCH" LH_DEPENDENT_BRANCH
    `!k:num->A->bool a B i I x y ds b js.
       lh_follow k (lh_product_notes a (lh_el k a)
           (\u. lh_product_notes (B u) (lh_el k (B u)) (\v. {lh_stop i (I u v)})))
         [x;y] ds b js <=>
       x IN lh_el k a /\ y IN lh_el k (B x) /\ ds = [a;B x] /\ b = i /\ js = I x y`;
  lh_check "LH_MISSING_INPUT" LH_MISSING_INPUT
    `!k:num->A->bool a B i I x. lh_el k (B x) = {} ==>
       ~(?y ds b js. lh_follow k (lh_product_notes a (lh_el k a)
             (\u. lh_product_notes (B u) (lh_el k (B u)) (\v. {lh_stop i (I u v)})))
           [x;y] ds b js)`;
  lh_check "LH_STRADDLING_HEAD" LH_STRADDLING_HEAD
    `!s f us ys j vs. s 0 = lh_call f us ys ==>
       lh_sub s (lh_apply (lh_var 0) (lh_const_tm j vs)) =
         lh_call f us (APPEND ys [lh_const_tm j vs]) /\
       lh_inherited [j] s (lh_apply (lh_var 0) (lh_const_tm j vs))
          f us (APPEND ys [lh_const_tm j vs])`;;
