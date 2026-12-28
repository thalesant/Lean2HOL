(* Audit all results and compare every lemma with its expected conclusion. *)
let () =
  let results =
    [LH_SCOPE_EVAL_AT; LH_SPINE_USCOPE; LH_SCOPE_PARALLEL;
     LH_ALIGN_ARITY; LH_CTOR_AT; LH_MEANINGS_AT;
     LH_K52_ARGUMENTS; LH_OWNER_HEIGHT; LH_OWNER_CTORS;
     LH_DATA_AT; LH_DATA_CALL; LH_PREFIX_READY;
     LH_PREFIX_TABLE; LH_READY_PREFIX; LH_SOURCES_PROGRAM;
     LH_READY_LIVE; LH_AFTER_RECORD; LH_ROOT_ENTRY;
     LH_WITH_ROOTS; LH_ADVANCE_ROOT; LH_HEADER_VOCAB;
     LH_ISSUED_ROOT; LH_RECORDED_ROOT; LH_HISTORY_ROOT] in
  if List.length results <> 24 || List.length (List.sort_uniq compare results) <> 24
  then failwith "Stage 14 issued inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 issued result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SCOPE_EVAL_AT" LH_SCOPE_EVAL_AT
    `!k:num->A->bool w r b d u n l t.
    lh_scope l t /\ lh_uscope n t /\ list_of_seq r n = list_of_seq b n /\
    (!i. i < l ==> d i = u i)
    ==> lh_eval k w r d t = lh_eval k w b u t`;
  lh_check "LH_SPINE_USCOPE" LH_SPINE_USCOPE
    `!js n t. lh_uscope n (lh_apps t js) <=> lh_uscope n t /\ ALL (lh_uscope n) js`;
  lh_check "LH_SCOPE_PARALLEL" LH_SCOPE_PARALLEL
    `!ds k:num->A->bool w r b d u n l t js.
    lh_binders ds /\ lh_scope l (lh_close ds (lh_apps t js)) /\
    lh_uscope n (lh_close ds (lh_apps t js)) /\
    list_of_seq r n = list_of_seq b n /\ (!i. i < l ==> d i = u i)
    ==> lh_parallel k w r d ds w b u ds
          (\y. MAP (lh_eval k w r y) js) (\y. MAP (lh_eval k w b y) js)`;
  lh_check "LH_ALIGN_ARITY" LH_ALIGN_ARITY
    `!ps r cap p g qs. lh_align r cap p g ps qs ==> LENGTH ps = LENGTH qs`;
  lh_check "LH_CTOR_AT" LH_CTOR_AT
    `!a k:num->A->bool w e m r b cap fs ps h f d u.
    lh_ctor_ok e m b cap fs ps h f a /\ lh_binders (lh_fields a) /\
    list_of_seq r m = list_of_seq b m /\ (!i. i < LENGTH ps ==> d i = u i)
    ==> lh_ctor_meaning k w r d a = lh_ctor_meaning k w b u a`;
  lh_check "LH_MEANINGS_AT" LH_MEANINGS_AT
    `!k:num->A->bool w e m r b cap fs ps h f d u.
    lh_check_families e m b cap fs ps h /\ MEM f fs /\
    list_of_seq r m = list_of_seq b m /\ (!i. i < LENGTH (lh_pars f) ==> d i = u i)
    ==> lh_ctor_meanings k w r d f = lh_ctor_meanings k w b u f`;
  lh_check "LH_K52_ARGUMENTS" LH_K52_ARGUMENTS
    `!k:num->A->bool v u sigs m r cap ps us qs f d.
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v u /\ lh_k52 sigs m r cap ps us qs f
    ==> MAP (lh_eval k v r d) qs = MAP (lh_eval k u r d) qs`;
  lh_check "LH_OWNER_HEIGHT" LH_OWNER_HEIGHT
    `!old b bound fs ps h f r g us qs l.
    lh_check_families old (LENGTH us) b bound fs ps h /\ MEM f fs /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\ lh_q1 r l (lh_special g us qs f)
    ==> lh_leval b h = lh_leval r l`;
  lh_check "LH_OWNER_CTORS" LH_OWNER_CTORS
    `!k:num->A->bool w v y old b bound fs ps h f r us qs d u.
    lh_check_families old (LENGTH us) b bound fs ps h /\ MEM f fs /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    LENGTH qs = LENGTH (lh_pars f) /\ MAP (lh_eval k v r d) qs = MAP (lh_eval k w r d) qs /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars f) (MAP (lh_eval k v r d) qs) u
    ==> lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f =
        lh_ctor_meanings k w b u f`;
  lh_check "LH_DATA_CALL" LH_DATA_CALL
    `!k:num->A->bool y old b bound fs wide vs v w sigs m r cap ps h d us qs u f js.
    let xs = MAP (lh_eval k v r d) qs and l = lh_leval r h in
    lh_data_at k y old (LENGTH us) b bound fs wide vs /\
    lh_check_families old (LENGTH us) b bound fs (lh_pars (HD fs)) (lh_height (HD fs)) /\
    lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers (LENGTH us) fs))))
      (lh_root_table k y old (LENGTH us) b bound fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs) w /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars (HD fs)) xs u /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars f) xs u /\
    MEM f fs /\ lh_index_spine k (lh_eval k y b) u (lh_indices f) js /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\ 0 < l /\
    lh_prepared sigs /\ lh_agrees (lh_vocab sigs) v w /\
    lh_k52 sigs m r cap ps us qs f /\ lh_q1 r h (lh_special ps us qs f)
    ==> ?a. lh_local_laws k l (lh_family k (lh_name f) (MAP (lh_leval r) us) 0 l) xs js
          (lh_ctor_meanings k w (lh_leval r o lh_actuals us) (lh_eval k w r d o lh_feed lh_var qs) f)
          (lh_run_args k (lh_eval k w r d (lh_call (lh_name f) us qs)) js) a`;
  lh_check "LH_READY_PREFIX" LH_READY_PREFIX
    `!k:num->A->bool raw handler cap xs ys.
    lh_prefix_ready k raw handler cap (APPEND xs ys)
    ==> lh_prefix_ready k raw handler cap xs /\
        lh_agrees (lh_vocab (lh_record_run [] xs)) (lh_prefix_table k raw handler xs)
          (lh_prefix_table k raw handler (APPEND xs ys))`;
  lh_check "LH_SOURCES_PROGRAM" LH_SOURCES_PROGRAM
    `!l cap e. lh_program lh_catalog cap e l /\ lh_block_sources e ==>
              lh_block_sources (lh_record_run e l)`;
  lh_check "LH_READY_LIVE" LH_READY_LIVE
    `!k:num->A->bool raw handler cap l.
    lh_prefix_ready k raw handler cap l
    ==> lh_live k (lh_record_run [] l) (lh_prefix_table k raw handler l) /\
        lh_indexed (lh_record_run [] l) /\ lh_block_sources (lh_record_run [] l)`;
  lh_check "LH_AFTER_RECORD" LH_AFTER_RECORD
    `!k:num->A->bool raw handler cap xs a ys w.
    let l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w
    ==> lh_agrees (lh_vocab (lh_record_out old a)) (lh_advance k raw handler old y a) w`;
  lh_check "LH_ADVANCE_ROOT" LH_ADVANCE_ROOT
    `!k:num->A->bool raw next e y a n fs keys hits wide vs packs f ns.
    FST a = lh_inductives n fs keys hits wide vs packs /\ MEM f fs /\
    MEM (lh_checked (lh_name f) ns) (lh_contribution a)
    ==> lh_advance k raw (lh_with_roots k next) e y a (lh_global (lh_name f) ns) =
        lh_root_table k y e n (lh_select_levels e a ns) (lh_select_cap e a) fs wide
           (lh_pars (HD fs)) (lh_height (HD fs)) vs (lh_global (lh_name f) ns)`;
  lh_check "LH_HEADER_VOCAB" LH_HEADER_VOCAB
    `!e b n fs z. z IN lh_vocab (APPEND e (lh_permit b (lh_headers n fs)))
    ==> z IN lh_vocab e \/ ?f. MEM f fs /\ z = lh_global (lh_name f) (list_of_seq b n)`;
  lh_check "LH_ISSUED_ROOT" LH_ISSUED_ROOT
    `!k:num->A->bool raw next old y a n fs keys hits wide vs packs ns w.
    let b = lh_select_levels old a ns in
    let v = lh_root_table k y old n b (lh_select_cap old a) fs wide
              (lh_pars (HD fs)) (lh_height (HD fs)) vs in
    FST a = lh_inductives n fs keys hits wide vs packs /\ list_of_seq b n = ns /\
    (!f. MEM f fs ==> MEM (lh_checked (lh_name f) ns) (lh_contribution a)) /\
    lh_agrees (lh_vocab old) y v /\ lh_agrees (lh_vocab old) y w /\
    lh_agrees (lh_vocab (lh_record_out old a))
      (lh_advance k raw (lh_with_roots k next) old y a) w
    ==> lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers n fs)))) v w`;
  lh_check "LH_RECORDED_ROOT" LH_RECORDED_ROOT
    `!k:num->A->bool raw next old y a n fs keys hits wide vs packs ns w.
    let b = lh_select_levels old a ns in
    lh_live k old y /\ lh_indexed old /\ oc_sizes k /\
    FST a = lh_inductives n fs keys hits wide vs packs /\ list_of_seq b n = ns /\
    lh_install old n b (lh_select_cap old a) fs keys hits wide vs packs (APPEND old (FST (SND a))) /\
    (!f. MEM f fs ==> MEM (lh_checked (lh_name f) ns) (lh_contribution a)) /\
    lh_agrees (lh_vocab old) y w /\
    lh_agrees (lh_vocab (lh_record_out old a))
      (lh_advance k raw (lh_with_roots k next) old y a) w
    ==> lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers n fs))))
          (lh_root_table k y old n b (lh_select_cap old a) fs wide
            (lh_pars (HD fs)) (lh_height (HD fs)) vs) w`;
  lh_check "LH_HISTORY_ROOT" LH_HISTORY_ROOT
    `!k:num->A->bool raw next cap xs a ys fs keys hits wide vs packs w sigs m r bound ps us qs.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let b = lh_select_levels old a (MAP (lh_leval r) us) in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    (!f. MEM f fs ==> lh_k52 sigs m r bound ps us qs f) /\
    FST a = lh_inductives (LENGTH us) fs keys hits wide vs packs /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_install old (LENGTH us) b (lh_select_cap old a) fs keys hits wide vs packs
               (APPEND old (FST (SND a)))
    ==> lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers (LENGTH us) fs))))
          (lh_root_table k y old (LENGTH us) b (lh_select_cap old a) fs wide
              (lh_pars (HD fs)) (lh_height (HD fs)) vs) w`;;
