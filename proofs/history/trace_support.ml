(* The compact domains and index expressions are all checked in the
   preceding scope. This also covers components with no legal inputs. *)
let LH_SLOT_READS = new_recursive_definition LH_SLOT_RECURSION
 `(!s r a. lh_slot_reads s r (lh_given a) <=> lh_reads s r a) /\
  (!s r i es ts. lh_slot_reads s r (lh_branch i es ts) <=>
       ALL (lh_reads s r) es /\ ALL (lh_reads s r) ts)`;;

let LH_DOMAIN_READS = prove
 (`!p e q r cap h g c u a b.
   lh_known e r q /\ lh_compact_domain p q r cap h g c u a b
   ==> lh_reads (lh_vocab e) r b`,
  REWRITE_TAC[LH_COMPACT_DOMAIN; LH_HAS] THEN MESON_TAC[LH_KNOWN_EQ]);;

let LH_ARGUMENT_READS = prove
 (`!es e r p q g c u xs ys js ts.
   lh_known e r q /\ lh_arg_trace p q g c u xs ys es js ts
   ==> ALL (lh_reads (lh_vocab e) r) ts`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ARG_TRACE; LH_HAS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[LH_KNOWN_EQ]);;

let LH_ENDPOINT_READS = prove
 (`!e exp m r cap p q fs ps g c u i js a ts.
    lh_known e r q /\ lh_endpoint_trace exp m r cap p q fs ps g c u i js a ts
    ==> ALL (lh_reads (lh_vocab e) r) ts`,
  REWRITE_TAC[LH_ENDPOINT_TRACE] THEN MESON_TAC[LH_ARGUMENT_READS]);;

let LH_INPUT_READS = prove
 (`!bs e exp m r cap p q fs ps h g c u a i js ds ts.
    lh_known e r q /\ lh_input_trace exp m r cap p q fs ps h g c u a bs i js ds ts
    ==> ALL (lh_reads (lh_vocab e) r) ds /\ ALL (lh_reads (lh_vocab e) r) ts`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_TRACE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ALL] THENL
   [ASM_MESON_TAC[LH_ENDPOINT_READS]; ASM_MESON_TAC[LH_DOMAIN_READS]]);;

let LH_TRACE_READS = prove
 (`!zs e exp m r cap p q fs ps h g c u i js ss slots ts.
    lh_known e r q /\ lh_field_trace exp m r cap p q fs ps h g c u i js zs ss slots ts
    ==> ALL (lh_slot_reads (lh_vocab e) r) slots /\ ALL (lh_reads (lh_vocab e) r) ts`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL; LH_SLOT_READS] THENL
   [ASM_MESON_TAC[LH_ENDPOINT_READS]; ASM_MESON_TAC[LH_DOMAIN_READS]; ASM_MESON_TAC[LH_INPUT_READS]]);;
