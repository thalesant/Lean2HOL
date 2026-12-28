(* Audit the closed statements and the complete checkpoint inventory. *)
let () =
  let results =
    [LH_ARITY_OF_PEERS; LH_FS_AT; LH_FS_RECORD;
     LH_BELOW_BOUNDS; LH_BELOW_ALIGN; LH_BELOW_FIELD_SIZE;
     LH_BELOW_HEADER_OK; LH_BELOW_CTOR_OK; LH_BELOW_CHECK_FAMILIES;
     LH_BELOW_COPY_GUARDS; LH_BELOW_EXPANSION; LH_BELOW_COMPACT;
     LH_BELOW_EXPOSE; LH_BELOW_POS_FIELDS; LH_BELOW_POSITIVE;
     LH_BELOW_HEIGHT; LH_BELOW_COMPARISONS; LH_PACK_LEVEL_COUNT;
     LH_BELOW_PACK; LH_BELOW_PACKS; LH_BELOW_INSTALL;
     LH_BELOW_ORDINARY; LH_BELOW_RESTRICT; LH_ARITIES;
     LH_VALIDATION_SUPPORT; LH_ISSUE_SUPPORT; LH_FINITE_VALIDATION;
     LH_FS_AT_SPEC; LH_FINITE_RECORD; LH_FS_STEP;
     LH_FINITE_WITNESSES] in
  if List.length results <> 31 || List.length (List.sort_uniq compare results) <> 31
  then failwith "stage 15 valuations inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 15 valuations result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_BELOW_BOUNDS" LH_BELOW_BOUNDS
    `!m r s. lh_agree_below m r s ==>
    !e cap g a u q.
    (lh_leval r u <= cap /\ lh_has (lh_derives e m s cap) g a (lh_sort_tm u) /\ q <=>
     lh_leval s u <= cap /\ lh_has (lh_derives e m s cap) g a (lh_sort_tm u) /\ q) /\
    (!b. lh_leval r u <= cap /\ lh_path (lh_derives e m s cap) g a b (lh_sort_tm u) /\ q <=>
         lh_leval s u <= cap /\ lh_path (lh_derives e m s cap) g a b (lh_sort_tm u) /\ q) /\
    (!b w. lh_leval r u <= cap /\ w /\ lh_path (lh_derives e m s cap) g a b (lh_sort_tm u) /\ q <=>
           lh_leval s u <= cap /\ w /\ lh_path (lh_derives e m s cap) g a b (lh_sort_tm u) /\ q)`;
  lh_check "LH_BELOW_ALIGN" LH_BELOW_ALIGN
    `!m r s. lh_agree_below m r s ==> !xs e cap g ys.
    lh_align r cap (lh_derives e m r cap) g xs ys <=>
    lh_align s cap (lh_derives e m s cap) g xs ys`;
  lh_check "LH_BELOW_FIELD_SIZE" LH_BELOW_FIELD_SIZE
    `!m r s. lh_agree_below m r s ==> !xs e cap h g.
    lh_field_size (lh_derives e m r cap) r cap h g xs <=>
    lh_field_size (lh_derives e m s cap) s cap h g xs`;
  lh_check "LH_BELOW_HEADER_OK" LH_BELOW_HEADER_OK
    `!m r s. lh_agree_below m r s ==> !e cap ps h f.
    lh_header_ok e m r cap ps h f <=>
    lh_header_ok e m s cap ps h f`;
  lh_check "LH_BELOW_CTOR_OK" LH_BELOW_CTOR_OK
    `!m r s. lh_agree_below m r s ==> !c e cap fs ps h f.
    lh_ctor_ok e m r cap fs ps h f c <=>
    lh_ctor_ok e m s cap fs ps h f c`;
  lh_check "LH_BELOW_CHECK_FAMILIES" LH_BELOW_CHECK_FAMILIES
    `!m r s. lh_agree_below m r s ==> !e cap fs ps h.
    lh_check_families e m r cap fs ps h <=>
    lh_check_families e m s cap fs ps h`;
  lh_check "LH_BELOW_COPY_GUARDS" LH_BELOW_COPY_GUARDS
    `!m r s. lh_agree_below m r s ==> !k e sigs cap ps h.
    lh_copy_guards e sigs m r cap ps h k <=>
    lh_copy_guards e sigs m s cap ps h k`;
  lh_check "LH_BELOW_EXPANSION" LH_BELOW_EXPANSION
    `!m r s. lh_agree_below m r s ==> !e cap fs ps h keys hits wide vs.
    lh_expansion e m r cap fs ps h keys hits wide vs <=>
    lh_expansion e m s cap fs ps h keys hits wide vs`;
  lh_check "LH_BELOW_COMPACT" LH_BELOW_COMPACT
    `!m r s. lh_agree_below m r s ==> !e env cap h g k w a b.
    lh_leval r h = lh_leval s h ==>
    (lh_compact_domain (lh_derives e m r cap) (lh_derives env m r cap) r cap h g k w a b <=>
     lh_compact_domain (lh_derives e m s cap) (lh_derives env m s cap) s cap h g k w a b)`;
  lh_check "LH_BELOW_EXPOSE" LH_BELOW_EXPOSE
    `!m r s. lh_agree_below m r s ==>
    !bs e env cap fs ps h g k w a sh. lh_leval r h = lh_leval s h ==>
     (lh_expose e m r cap (lh_derives e m r cap) (lh_derives env m r cap)
          fs ps h g k w a bs sh <=>
      lh_expose e m s cap (lh_derives e m s cap) (lh_derives env m s cap)
          fs ps h g k w a bs sh)`;
  lh_check "LH_BELOW_POS_FIELDS" LH_BELOW_POS_FIELDS
    `!m r s. lh_agree_below m r s ==>
    !zs e env cap fs ps h g k w i js ss. lh_leval r h = lh_leval s h ==>
     (lh_pos_fields e m r cap (lh_derives e m r cap) (lh_derives env m r cap)
          fs ps h g k w i js zs ss <=>
      lh_pos_fields e m s cap (lh_derives e m s cap) (lh_derives env m s cap)
          fs ps h g k w i js zs ss)`;
  lh_check "LH_BELOW_POSITIVE" LH_BELOW_POSITIVE
    `!m r s. lh_agree_below m r s ==> !e exp cap fs ps h vs.
    lh_leval r h = lh_leval s h ==>
     (lh_positive e exp m r cap fs ps h vs <=> lh_positive e exp m s cap fs ps h vs)`;
  lh_check "LH_BELOW_HEIGHT" LH_BELOW_HEIGHT
    `!m r s. lh_agree_below m r s ==>
     !e cap fs ps h. lh_check_families e m r cap fs ps h ==> lh_leval r h = lh_leval s h`;
  lh_check "LH_BELOW_COMPARISONS" LH_BELOW_COMPARISONS
    `!n r s. lh_agree_below n r s ==> !e cap ps vs v peers.
     lh_wr_sig ps vs v r cap (lh_derives e n r cap) =
     lh_wr_sig ps vs v s cap (lh_derives e n s cap) /\
     lh_wr_row e n r cap ps vs v peers = lh_wr_row e n s cap ps vs v peers`;
  lh_check "LH_PACK_LEVEL_COUNT" LH_PACK_LEVEL_COUNT
    `!n v ps ts rs. lh_peer_arity (lh_peers n v ps ts rs) = n`;
  lh_check "LH_BELOW_PACK" LH_BELOW_PACK
    `!a m r s. lh_agree_below m r s /\ lh_agree_below (lh_peer_arity a) r s ==>
    !e exp cap ps h wide vs.
    (lh_submitted_pack e exp m r cap ps h wide vs a <=>
     lh_submitted_pack e exp m s cap ps h wide vs a)`;
  lh_check "LH_BELOW_PACKS" LH_BELOW_PACKS
    `!packs m r s. lh_agree_below m r s /\
    ALL (\a. lh_agree_below (lh_peer_arity a) r s) packs ==>
    !e exp cap ps h wide vs.
    (ALL (lh_submitted_pack e exp m r cap ps h wide vs) packs <=>
     ALL (lh_submitted_pack e exp m s cap ps h wide vs) packs)`;
  lh_check "LH_BELOW_INSTALL" LH_BELOW_INSTALL
    `!m r s packs. lh_agree_below m r s /\
    ALL (\a. lh_agree_below (lh_peer_arity a) r s) packs ==>
    !e cap fs keys hits wide vs out.
    lh_submitted_install e m r cap fs keys hits wide vs packs out ==>
    lh_submitted_install e m s cap fs keys hits wide vs packs out`;
  lh_check "LH_BELOW_ORDINARY" LH_BELOW_ORDINARY
    `!n r s. lh_agree_below n r s ==> !e cap c a b.
    lh_ordinary_ok e r cap c n a b <=> lh_ordinary_ok e s cap c n a b`;
  lh_check "LH_BELOW_RESTRICT" LH_BELOW_RESTRICT
    `!n b r s. n <= b /\ lh_agree_below b r s ==> lh_agree_below n r s`;
  lh_check "LH_ARITIES" LH_ARITIES
    `!xs:A list f:A->num. ?b. !r s. lh_agree_below b r s ==>
                          ALL (\x. lh_agree_below (f x) r s) xs`;
  lh_check "LH_VALIDATION_SUPPORT" LH_VALIDATION_SUPPORT
    `!tx. ?b. !r s. lh_agree_below b r s ==> !catalog e cap out.
    lh_submitted_tx catalog e r cap tx out ==> lh_submitted_tx catalog e s cap tx out`;
  lh_check "LH_ISSUE_SUPPORT" LH_ISSUE_SUPPORT
    `!items. ?b. !r s. lh_agree_below b r s ==> lh_grants r items = lh_grants s items`;
  lh_check "LH_FINITE_VALIDATION" LH_FINITE_VALIDATION
    `!tx items r. ?s. lh_fs s /\ lh_grants r items = lh_grants s items /\
     !catalog e cap out. lh_submitted_tx catalog e r cap tx out ==>
                          lh_submitted_tx catalog e s cap tx out`;
  lh_check "LH_FS_AT_SPEC" LH_FS_AT_SPEC
    `!tx items r. lh_fs (lh_fs_at tx items r) /\
     lh_grants r items = lh_grants (lh_fs_at tx items r) items /\
     !catalog e cap out. lh_submitted_tx catalog e r cap tx out ==>
                          lh_submitted_tx catalog e (lh_fs_at tx items r) cap tx out`;
  lh_check "LH_FINITE_RECORD" LH_FINITE_RECORD
    `!a. lh_wr_record (lh_fs_record a) = lh_wr_record a`;
  lh_check "LH_FS_STEP" LH_FS_STEP
    `!a. ALL lh_fs (SND(SND(lh_fs_record a))) /\
       (!catalog cap e. lh_wr_step catalog cap e a ==>
                        lh_wr_step catalog cap e (lh_fs_record a))`;
  lh_check "LH_FINITE_WITNESSES" LH_FINITE_WITNESSES
    `!l. ALL (\a. ALL lh_fs (SND(SND a))) (MAP lh_fs_record l) /\
       MAP lh_wr_record (MAP lh_fs_record l) = MAP lh_wr_record l /\
       MAP FST (MAP lh_fs_record l) = MAP FST l /\
       !catalog cap e. lh_wr_history catalog cap e l ==>
                       lh_wr_history catalog cap e (MAP lh_fs_record l)`;;
