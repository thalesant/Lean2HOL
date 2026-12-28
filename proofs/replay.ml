(* Load once after the handoff's session.ml, with the stock axiom policy. *)
let lh_load name =
  loadt (Filename.concat (Filename.dirname project_root) ("proofs/" ^ name));;

let lh_check_stock () =
  check_coherence ();
  check_axioms ();
  if not (List.length (axioms ()) = 3 &&
          List.for_all (fun th -> List.mem th (axioms ()))
                       [ETA_AX; SELECT_AX; INFINITY_AX])
  then failwith "Unexpected HOL axioms";;

let lh_check name th expected =
  if hyp th <> [] then failwith (name ^ ": open hypotheses");
  if not (aconv (concl th) expected) then failwith (name ^ ": wrong statement");
  Printf.printf "Checked %s\n%!" name;;

(* Keep the dependency order explicit. A failing load must abort this file. *)
let () =
  if not !use_file_raise_failure then failwith "Use the handoff launcher";
  lh_check_stock ();
  Printf.printf "PASS stage 0 | 13 handoff theorems | 3 stock axioms | %s\n%!"
    project_root;;

let () =
  List.iter lh_load
    ["rules/least.ml"; "sets/generation.ml"; "sets/coding.ml";
     "sets/stages.ml"; "sets/packing.ml"; "sets/bounds.ml";
     "checks/stage1.ml"];
  lh_check_stock ();
  print_endline "PASS stage 1 | 50 lemmas | 9 definitions | 3 stock axioms";;

let () =
  needs "Library/rstc.ml";
  List.iter lh_load
    ["sets/closure.ml"; "sets/pairs.ml"; "sets/graphs.ml";
     "sets/sequences.ml"; "model/tags.ml"; "checks/stage2.ml"];
  lh_check_stock ();
  print_endline "PASS stage 2 | 79 lemmas | 23 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["rules/imax.ml"; "model/decode.ml"; "model/carriers.ml"; "model/sorts.ml";
     "model/size.ml"; "model/binders.ml"; "model/sections.ml";
     "model/products.ml"; "model/separation.ml"; "model/examples.ml";
     "checks/stage3.ml"];
  lh_check_stock ();
  print_endline "PASS stage 3 | 118 lemmas | 34 definitions | 3 stock axioms";;

let () =
  needs "Library/iter.ml";
  List.iter lh_load
    ["syntax/levels.ml"; "syntax/parameters.ml"; "syntax/terms.ml";
     "syntax/instances.ml"; "syntax/renaming.ml"; "syntax/substitution.ml";
     "syntax/scope.ml"; "syntax/entries.ml"; "syntax/telescopes.ml";
     "syntax/arguments.ml"; "syntax/dependencies.ml"; "syntax/examples.ml";
     "checks/stage4.ml"];
  lh_check_stock ();
  print_endline "PASS stage 4 | 186 lemmas | 46 definitions | 3 datatypes | 3 stock axioms";;

let () =
  needs "Library/binary.ml";
  List.iter lh_load
    ["source/judgments.ml"; "source/primitives.ml"; "source/recursors.ml";
     "source/head.ml"; "source/expansion.ml"; "source/positivity.ml";
     "source/blocks.ml"; "source/schemes.ml"; "source/history.ml";
     "source/presentation.ml"; "source/examples.ml"; "checks/stage5.ml"];
  lh_check_stock ();
  print_endline "PASS stage 5 | 46 lemmas | 199 definitions | 12 datatypes | 3 stock axioms";;

let () =
  List.iter lh_load
    ["semantics/eval.ml"; "semantics/fitting.ml"; "semantics/agreement.ml";
     "semantics/binders.ml"; "semantics/schemes.ml"; "semantics/signature.ml";
     "semantics/relative.ml"; "semantics/ordinary.ml"; "semantics/instances.ml";
     "semantics/examples.ml"; "semantics/history.ml"; "semantics/observations.ml";
     "checks/stage6.ml"];
  lh_check_stock ();
  print_endline "PASS stage 6 | 120 lemmas | 38 definitions | 2 datatypes | 3 stock axioms";;

let () =
  List.iter lh_load
    ["rules/coordinates.ml"; "rules/generation.ml"; "rules/answers.ml";
     "rules/examples.ml"; "checks/stage7.ml"];
  lh_check_stock ();
  print_endline "PASS stage 7 | 47 lemmas | 23 definitions | 1 datatype | 3 stock axioms";;

let () =
  List.iter lh_load
    ["families/paths.ml"; "families/shade.ml"; "families/compact.ml";
     "families/shapes.ml"; "families/readback.ml"; "families/views.ml";
     "families/examples.ml"; "families/infinite.ml"; "checks/stage8.ml"];
  lh_check_stock ();
  print_endline "PASS stage 8 | 96 lemmas | 50 definitions | 1 datatype | 3 stock axioms";;

let () =
  List.iter lh_load
    ["families/branches.ml"; "families/direct.ml"; "families/fields.ml";
     "families/methods.ml"; "families/public.ml"; "families/laws.ml";
     "families/peers.ml"; "families/comparison.ml"; "families/alignment.ml";
     "families/direct_examples.ml"; "checks/stage9.ml"];
  lh_check_stock ();
  print_endline "PASS stage 9 | 128 lemmas | 47 definitions | 0 datatypes | 3 stock axioms";;

let () =
  List.iter lh_load
    ["nested/replacement.ml"; "nested/prefixes.ml"; "nested/transport.ml";
     "nested/split.ml"; "nested/descent.ml"; "nested/profiles.ml";
     "nested/data.ml"; "nested/constructors.ml"; "nested/examples.ml";
     "checks/stage10.ml"];
  lh_check_stock ();
  print_endline "PASS stage 10 | 89 lemmas | 22 definitions | 0 datatypes | 3 stock axioms";;

let () =
  List.iter lh_load
    ["nested/records.ml"; "nested/continuity.ml"; "nested/tables.ml";
     "nested/decorated.ml"; "nested/peertables.ml"; "nested/rows.ml";
     "nested/dispatch.ml"; "nested/instructions.ml"; "nested/mask.ml"; "nested/head.ml";
     "nested/observations.ml"; "nested/exposure.ml"; "nested/spines.ml";
     "nested/occurrences.ml"; "nested/origin.ml"; "nested/head_examples.ml";
     "checks/stage11.ml"];
  lh_check_stock ();
  print_endline "PASS stage 11 | 131 lemmas | 47 definitions | 1 datatype | 3 stock axioms";;

let () =
  List.iter lh_load
    ["nested/completion.ml"; "nested/under.ml"; "nested/good.ml";
     "nested/formation.ml"; "nested/truth.ml"; "nested/transfer.ml";
     "nested/lineage.ml"; "nested/earlier.ml"; "nested/origins.ml";
     "nested/declarations.ml";
     "nested/predicates.ml"; "nested/predicate_headers.ml"; "nested/public_truth.ml";
     "nested/argument_examples.ml"; "nested/shared_predicates.ml"; "checks/stage12.ml"];
  lh_check_stock ();
  print_endline "PASS stage 12 | 82 lemmas | 32 definitions | 1 datatype | 3 stock axioms";;

let () =
  List.iter lh_load
    ["primitives/identity.ml"; "primitives/relations.ml"; "primitives/quotient.ml";
     "primitives/recovery.ml"; "primitives/eliminators.ml"; "primitives/currying.ml";
     "primitives/qvalues.ml"; "primitives/axioms.ml"; "primitives/coordinates.ml";
     "primitives/arithmetic.ml"; "primitives/open.ml"; "primitives/utf8.ml";
     "primitives/literals.ml"; "primitives/qapplications.ml"; "primitives/schemes.ml";
     "primitives/tables.ml"; "primitives/recursion.ml"; "primitives/instructions.ml";
     "primitives/elementary.ml"; "primitives/measured.ml"; "primitives/evaluation.ml";
     "primitives/measure.ml"; "primitives/digits.ml"; "primitives/catalog.ml";
     "primitives/bodies.ml"; "primitives/records.ml"; "primitives/watch.ml";
     "primitives/agreement.ml"; "primitives/installation.ml"; "primitives/examples.ml";
     "primitives/predecessor.ml"; "checks/stage13.ml"];
  lh_check_stock ();
  print_endline "PASS stage 13 | 158 lemmas | 93 definitions | 1 distinctness theorem | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/extract.ml"; "history/ground.ml"; "history/schedule.ml";
     "history/lists.ml"; "history/owners.ml"; "history/publication.ml";
     "history/registry.ml"; "history/vocabulary.ml"; "history/reads.ml";
     "history/requests.ml"; "history/support.ml"; "history/rule_support.ml";
     "history/derivations.ml"; "history/ordinary.ml"; "history/records.ml";
     "history/build.ml"; "history/instance.ml"; "history/invariant.ml";
     "history/fold.ml"; "history/prefix.ml"; "history/examples.ml";
     "history/layers.ml"; "history/temporary.ml"; "history/headers.ml";
     "history/packs.ml"; "history/block.ml"; "history/names.ml";
     "history/transaction.ml"; "history/reference.ml"; "history/transport.ml";
     "history/use.ml"; "history/order.ml"; "history/align.ml";
     "history/numbering.ml"; "history/select.ml"; "history/families.ml";
     "history/tests.ml"; "history/extension.ml"; "history/mixed.ml";
     "history/consequences.ml"; "history/certificate.ml"; "history/preservation.ml";
     "history/source.ml"; "history/persistence.ml"; "history/demo.ml";
     "history/indices.ml"; "history/tuples.ml"; "history/inputs.ml";
     "history/targets.ml"; "history/legal.ml"; "checks/stage14.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14a | 241 lemmas | 60 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/abstraction.ml"; "history/aligned.ml"; "history/header_value.ml";
     "history/curried.ml"; "history/local.ml"; "history/layer_live.ml";
     "history/heads.ml"; "history/temporary_value.ml"; "history/expanded.ml";
     "history/rebase.ml"; "history/endpoint.ml"; "history/wiring.ml";
     "history/installed.ml"; "history/field_values.ml"; "history/block_row.ml";
     "history/trace_support.ml"; "history/compact_eval.ml"; "history/written.ml";
     "history/direct_comparison.ml"; "checks/stage14_headers.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 headers | 46 lemmas | 10 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/private_names.ml"; "history/origins.ml"; "history/originals.ml";
     "history/prefix_value.ml"; "history/fronts.ml"; "history/aliases.ml";
     "history/hit_names.ml"; "history/specialized.ml"; "history/alias_live.ml";
     "history/comparison_table.ml"; "history/apply_header.ml"; "history/loaded.ml";
     "history/descriptors.ml"; "history/comparison_inputs.ml"; "history/comparison_row.ml";
     "history/addresses.ml"; "history/public_calls.ml"; "history/root_equation.ml";
     "history/specialized_fields.ml"; "history/restored_fields.ml"; "checks/stage14_specialization.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 specialization | 48 lemmas | 11 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/first_input.ml"; "history/first_field.ml"; "history/written_profiles.ml";
     "history/repacked.ml"; "history/written_cases.ml"; "history/positive_copies.ml";
     "history/restore_public.ml"; "checks/stage14_restoration.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 restoration | 12 lemmas | 6 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/frozen.ml"; "history/scoped.ml"; "history/predicate_fields.ml";
     "history/predicate_copies.ml"; "history/public_truths.ml";
     "history/restore_predicate.ml"; "checks/stage14_predicates.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 predicates | 8 lemmas | 1 definition | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/direct_cases.ml"; "history/retain_rows.ml"; "history/retain_steps.ml";
     "history/retain_positive.ml"; "history/retain_public.ml"; "history/no_copies.ml";
     "checks/stage14_retention.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 retention | 8 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/meaning.ml"; "history/local_cases.ml"; "history/local_laws.ml";
     "history/paired_blocks.ml"; "history/block_sources.ml";
     "history/earlier_binders.ml"; "history/copy_meanings.ml";
     "history/root_meanings.ml"; "history/transfer.ml"; "history/stable_meanings.ml";
     "history/later_meanings.ml"; "history/later_calls.ml"; "history/between_blocks.ml";
     "checks/stage14_transfer.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 transfer | 34 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/header_mark.ml"; "history/parameter_marks.ml"; "history/marked_scope.ml";
     "history/marked_end.ml"; "history/marked_inputs.ml"; "history/route_samples.ml";
     "history/exposure_past.ml"; "history/retrace_discovery.ml"; "history/route_past.ml";
     "history/marked_child.ml"; "history/input_slot.ml"; "history/slot_port.ml";
     "history/port_slot.ml"; "history/branch_bound.ml"; "history/prior_branch.ml";
     "history/route_match.ml"; "history/matched_input.ml"; "history/predicate_paths.ml";
     "checks/stage14_paths.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 paths | 22 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/route_agreement.ml"; "history/before_field.ml"; "history/branch_trace.ml";
     "history/marked_row.ml"; "history/installed_branch.ml";
     "history/predicate_presentation.ml"; "history/present_written.ml";
     "history/applied_fields.ml"; "history/fields_apply.ml"; "history/matched_replay.ml";
     "history/installed_presentation.ml"; "checks/stage14_repacking.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 repacking | 10 lemmas | 2 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/predicate_cases.ml"; "history/no_true_copies.ml"; "history/retain_predicate.ml";
     "history/predicate_unnested.ml"; "history/local_predicate.ml";
     "history/predicate_rows.ml"; "history/predicate_export.ml";
     "history/predicate_intros.ml"; "history/predicate_transfer.ml";
     "checks/stage14_publication.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 publication | 9 lemmas | 1 definition | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/residual.ml"; "history/paint_scope.ml"; "history/paint_sub.ml";
     "history/paint_value.ml"; "history/paint_spine.ml"; "history/paint_read.ml";
     "history/paint_endpoint.ml"; "history/paint_cases.ml"; "checks/stage14_paint.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 paint | 17 lemmas | 1 definition | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/position_origin.ml"; "history/matched_origins.ml"; "history/catalogue_tail.ml";
     "checks/stage14_origins.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 origins | 4 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/prefix_invariant.ml"; "history/interface.ml"; "checks/stage14_interface.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 interface | 4 lemmas | 1 definition | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/selection.ml";
     "checks/stage14_selection.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 selection | 13 lemmas | 3 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/supplied_walk.ml";
     "history/k52_walk.ml";
     "checks/stage14_supply.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 supply | 12 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/locate_block.ml";
     "history/block_signature.ml";
     "history/owner_origin.ml";
     "history/owner_walks.ml";
     "history/specialized_owner.ml";
     "checks/stage14_owner.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 owner | 22 lemmas | 1 definition | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/scoped_meanings.ml";
     "history/owner_coordinates.ml";
     "history/data_call.ml";
     "history/prefix_ready.ml";
     "history/publish_roots.ml";
     "checks/stage14_issued.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 issued | 19 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/earlier_data.ml";
     "history/history_copy_laws.ml";
     "history/history_positive.ml";
     "checks/stage14_positive_history.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 positive_history | 8 lemmas | 1 definition | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/discovered_prefix.ml";
     "history/record_rank.ml";
     "history/header_to_prop.ml";
     "history/earlier_path.ml";
     "history/history_catalogue.ml";
     "checks/stage14_catalogue.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 catalogue | 24 lemmas | 8 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/selected_sample.ml";
     "checks/stage14_selected.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 selected | 6 lemmas | 1 definition | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/cut_scope.ml";
     "history/scan_scope.ml";
     "checks/stage14_cuts.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 cuts | 19 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/registered_arity.ml";
     "history/written_boundary.ml";
     "history/scan_boundary.ml";
     "history/discovery_cut.ml";
     "checks/stage14_boundary.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 boundary | 26 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/prefix_hits.ml";
     "history/cut_value.ml";
     "history/cut_content.ml";
     "history/wrapper_trace.ml";
     "checks/stage14_evidence.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 evidence | 16 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/paint_duplicate.ml";
     "history/paint_open.ml";
     "history/paint_row.ml";
     "history/paint_instructions.ml";
     "checks/stage14_positions.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 positions | 16 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/stack_read.ml";
     "history/two_indices.ml";
     "checks/stage14_slots.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 slots | 15 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/example_derivations.ml";
     "history/two_families.ml";
     "history/two_admission.ml";
     "checks/stage14_admission.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 admission | 9 lemmas | 4 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/curry_asks.ml";
     "history/slot_build.ml";
     "history/slot_peer.ml";
     "history/two_calls.ml";
     "checks/stage14_calls.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 calls | 22 lemmas | 7 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/observer_support.ml";
     "history/row_defaults.ml";
     "history/component_tags.ml";
     "history/ordinary_entry.ml";
     "checks/stage14_row_stack.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 row_stack | 18 lemmas | 4 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/generated_layer.ml";
     "history/row_support.ml";
     "history/byte_support.ml";
     "history/delta_support.ml";
     "history/note_support.ml";
     "checks/stage14_note_support.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 note_support | 22 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/spine_masks.ml";
     "history/ordinary_calls.ml";
     "history/ordinary_action.ml";
     "checks/stage14_ordinary_action.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 ordinary_action | 11 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/numeral_source.ml";
     "history/closed_carrier.ml";
     "history/role_mask.ml";
     "history/terminal_clear.ml";
     "checks/stage14_clearance.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 clearance | 12 lemmas | 2 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/quotient_slots.ml";
     "history/quotient_clear.ml";
     "history/quotient_observer.ml";
     "checks/stage14_quotient_slots.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 quotient_slots | 9 lemmas | 1 definition | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/direct_records.ml";
     "history/direct_entry.ml";
     "history/instructions.ml";
     "history/mixed_bank.ml";
     "checks/stage14_mixed_bank.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 mixed_bank | 18 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/entry_names.ml";
     "history/entry_freshness.ml";
     "history/table_routes.ml";
     "history/block_instruction.ml";
     "history/issued_notes.ml";
     "history/public_bank.ml";
     "checks/stage14_public_bank.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 public_bank | 31 lemmas | 9 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/public_node.ml";
     "history/dispatch_height.ml";
     "history/public_policy.ml";
     "history/base_shape.ml";
     "history/masked_fields.ml";
     "checks/stage14_dispatch_policy.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 dispatch_policy | 26 lemmas | 11 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/source_dimensions.ml";
     "history/represented_rows.ml";
     "history/transport_nodes.ml";
     "checks/stage14_represented_rows.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 represented_rows | 15 lemmas | 2 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/retained_facts.ml";
     "history/constructor_values.ml";
     "history/two_roots.ml";
     "checks/stage14_two_roots.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 two_roots | 13 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/two_binders.ml";
     "history/two_constructor.ml";
     "history/two_recursor.ml";
     "history/two_values.ml";
     "history/two_accept.ml";
     "checks/stage14_two_accept.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 two_accept | 19 lemmas | 19 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/two_exports.ml";
     "history/two_records.ml";
     "history/two_system.ml";
     "history/two_supply.ml";
     "history/two_installed.ml";
     "history/two_live.ml";
     "checks/stage14_two_live.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 two_live | 25 lemmas | 6 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/result_walk.ml";
     "history/owner_laws.ml";
     "history/constructor_terminal.ml";
     "history/simple_constructor.ml";
     "checks/stage14_constructor_terminal.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 constructor_terminal | 14 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/supply_values.ml";
     "history/constructor_sites.ml";
     "checks/stage14_constructor_sites.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 constructor_sites | 11 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/singleton_sites.ml";
     "history/kept_constructors.ml";
     "checks/stage14_constructor_uses.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 constructor_uses | 14 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/constructor_keys.ml";
     "history/publish_constructors.ml";
     "history/constructor_data.ml";
     "checks/stage14_constructor_data.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 constructor_data | 15 lemmas | 4 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/prior_uses.ml";
     "history/skeleton_values.ml";
     "history/skeleton_data.ml";
     "history/pack_skeleton.ml";
     "checks/stage14_pack_skeleton.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 pack_skeleton | 21 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/method_insertion.ml";
     "history/method_targets.ml";
     "checks/stage14_method_insertion.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 method_insertion | 16 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/compiled_node.ml";
     "history/restored_connected.ml";
     "history/restored_output.ml";
     "checks/stage14_restored_output.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 restored_output | 8 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/copy_grant.ml";
     "history/site_exact.ml";
     "history/copy_exact.ml";
     "checks/stage14_copy_exact.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 copy_exact | 9 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/copied_call.ml";
     "history/original_call.ml";
     "history/written_call.ml";
     "history/constructor_output.ml";
     "checks/stage14_constructor_output.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 constructor_output | 8 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/pack_fixed.ml";
     "history/pack_copy.ml";
     "history/pack_meanings.ml";
     "history/pack_output.ml";
     "checks/stage14_pack_output.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 pack_output | 15 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/trace_types.ml";
     "history/section_domains.ml";
     "history/input_sections.ml";
     "checks/stage14_input_sections.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 input_sections | 8 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/branch_parallel.ml";
     "history/input_vector.ml";
     "history/branch_section.ml";
     "checks/stage14_branch_sections.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 branch_sections | 9 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/child_order.ml";
     "history/branch_answers.ml";
     "history/ordered_sections.ml";
     "checks/stage14_ordered_sections.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 ordered_sections | 12 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/class_path.ml";
     "history/method_elim.ml";
     "checks/stage14_method_elim.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 method_elim | 9 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/branch_levels.ml";
     "history/hypothesis_levels.ml";
     "checks/stage14_hypothesis_levels.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 hypothesis_levels | 7 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/shared_walk.ml";
     "history/stored_shared.ml";
     "history/pack_shared.ml";
     "checks/stage14_pack_shared.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 pack_shared | 11 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/motive_elim.ml";
     "history/pack_indices.ml";
     "history/pack_motives.ml";
     "history/selected_shared.ml";
     "checks/stage14_selected_shared.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 selected_shared | 11 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/field_classifiers.ml";
     "history/pack_fields.ml";
     "checks/stage14_pack_recover.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 pack_recover | 9 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/port_data.ml";
     "history/pack_sections.ml";
     "checks/stage14_pack_sections.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 pack_sections | 5 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/rule_elim.ml";
     "history/pack_methods.ml";
     "history/large_recovery.ml";
     "history/pack_solution.ml";
     "checks/stage14_pack_solution.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 pack_solution | 11 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/peer_end.ml";
     "history/major_walk.ml";
     "history/peer_curry.ml";
     "history/shared_solution.ml";
     "history/selected_peer.ml";
     "checks/stage14_selected_peer.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 selected_peer | 14 lemmas | 4 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/peer_dispatch.ml";
     "history/peer_publication.ml";
     "history/generated_live.ml";
     "history/published_pack.ml";
     "checks/stage14_published_pack.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 published_pack | 14 lemmas | 4 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/recur_ports.ml";
     "history/recur_vector.ml";
     "history/pack_recursion.ml";
     "history/compact_calls.ml";
     "history/compact_rows.ml";
     "history/published_rows.ml";
     "checks/stage14_published_rows.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 published_rows | 13 lemmas | 2 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/supplied_peers.ml";
     "history/supplied_meaning.ml";
     "history/supplied_view.ml";
     "history/supplied_recursion.ml";
     "checks/stage14_supplied_peers.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 supplied_peers | 14 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/view_stack.ml";
     "history/supply_layout.ml";
     "history/pack_realize.ml";
     "history/supplied_rule.ml";
     "history/pack_supplied.ml";
     "checks/stage14_supplied_rule.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 supplied_rule | 8 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/peer_instance.ml";
     "history/peer_backing.ml";
     "history/pack_agreement.ml";
     "history/record_call.ml";
     "checks/stage14_peer_instance.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 peer_instance | 7 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/selected_instance.ml";
     "history/prior_instance.ml";
     "history/block_restored.ml";
     "history/restored_peers.ml";
     "history/restored_uses.ml";
     "checks/stage14_restored_peers.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 restored_peers | 11 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/block_export.ml";
     "history/publish_restored.ml";
     "history/restored_rows.ml";
     "checks/stage14_publish_restored.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 publish_restored | 5 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/simple_restored.ml";
     "history/simple_block.ml";
     "history/two_general.ml";
     "checks/stage14_simple_block.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 simple_block | 7 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/pair_substitution.ml";
     "history/pair_view.ml";
     "history/view_tail.ml";
     "history/pair_written.ml";
     "checks/stage14_pair_written.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 pair_written | 17 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/pair_installations.ml";
     "history/past_reading.ml";
     "history/history_written.ml";
     "history/mixed_copy_rows.ml";
     "checks/stage14_mixed_copy_rows.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 mixed_copy_rows | 10 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/row_scan.ml";
     "history/pair_visits.ml";
     "history/field_access.ml";
     "history/scanned_access.ml";
     "history/paired_fields.ml";
     "checks/stage14_paired_fields.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 paired_fields | 18 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/back_address.ml";
     "history/rigid_visit.ml";
     "history/cut_endpoint.ml";
     "checks/stage14_cut_endpoint.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 cut_endpoint | 16 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/history_spine.ml";
     "history/site_content.ml";
     "history/cut_policy.ml";
     "checks/stage14_cut_policy.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 cut_policy | 9 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/matched_indices.ml";
     "history/compact_stop.ml";
     "history/paint_chain.ml";
     "history/paint_product.ml";
     "history/descent_data.ml";
     "history/descent_route.ml";
     "history/field_route.ml";
     "history/sample_descent.ml";
     "checks/stage14_sample_descent.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 sample_descent | 22 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/active_names.ml";
     "history/moving_step.ml";
     "history/history_neutral.ml";
     "history/marked_frames.ml";
     "history/residual_path.ml";
     "history/marked_unfold.ml";
     "history/marked_cases.ml";
     "checks/stage14_residual_path.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 residual_path | 40 lemmas | 6 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/walk_push.ml";
     "history/finite_paint.ml";
     "history/paint_scan.ml";
     "history/place_paint.ml";
     "history/exact_site.ml";
     "history/paired_scan.ml";
     "checks/stage14_paired_scan.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 paired_scan | 24 lemmas | 10 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/scan_heads.ml";
     "history/quiet_scan.ml";
     "history/earlier_silent.ml";
     "history/scan_targets.ml";
     "history/scan_inputs.ml";
     "checks/stage14_scan_observations.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 scan_observations | 21 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/scan_observers.ml";
     "history/selected_compare.ml";
     "history/compare_node.ml";
     "history/paired_start.ml";
     "history/history_painted_start.ml";
     "history/placed_descent.ml";
     "checks/stage14_paired_start.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 paired_start | 16 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/return_input.ml";
     "history/observed_origin.ml";
     "history/installed_return.ml";
     "history/twin_fields.ml";
     "history/history_origin.ml";
     "checks/stage14_history_origin.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 history_origin | 9 lemmas | 4 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/installed_target.ml";
     "history/row_origins.ml";
     "history/expanded_origins.ml";
     "history/origin_access.ml";
     "history/history_replay_origins.ml";
     "checks/stage14_replay_origins.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 replay_origins | 9 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/prior_coordinate.ml";
     "history/link_prior.ml";
     "history/history_prior.ml";
     "history/predicate_at.ml";
     "history/prior_owner.ml";
     "history/history_copy_data.ml";
     "checks/stage14_history_copy_data.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 history_copy_data | 10 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/predicate_call.ml";
     "history/earlier_predicate.ml";
     "history/history_predicate.ml";
     "history/predicate_advance.ml";
     "history/history_restored.ml";
     "history/history_block.ml";
     "checks/stage14_history_block.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 history_block | 13 lemmas | 2 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/hit_selected.ml";
     "history/clear_parameters.ml";
     "history/installed_selected_heads.ml";
     "history/private_scan_heads.ml";
     "history/origin_parameters.ml";
     "history/alias_rebase.ml";
     "checks/stage14_selected_headers.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 selected_headers | 20 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/joint_watch.ml";
     "history/origin_setup.ml";
     "history/ghost_extension.ml";
     "history/public_notes.ml";
     "history/joint_overlays.ml";
     "history/comparison_pair.ml";
     "history/observed_target.ml";
     "history/watched_origins.ml";
     "checks/stage14_watched_origins.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 watched_origins | 16 lemmas | 7 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/painted_asks.ml";
     "history/painted_build.ml";
     "history/single_unmasked.ml";
     "history/projection_tag.ml";
     "history/projection_calls.ml";
     "history/projected_record.ml";
     "history/marked_projection.ml";
     "history/scope_projections.ml";
     "checks/stage14_marked_projection.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 marked_projection | 19 lemmas | 3 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/quotient_paint.ml";
     "history/quotient_method.ml";
     "history/quotient_records.ml";
     "history/marked_quotient.ml";
     "history/scope_quotients.ml";
     "history/scope_dispatch.ml";
     "history/scope_watch.ml";
     "history/watch_earlier.ml";
     "checks/stage14_marked_quotient.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 marked_quotient | 19 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/stable_roles.ml";
     "history/stable_values.ml";
     "history/scope_bytes.ml";
     "history/scope_delta.ml";
     "history/frozen_bank.ml";
     "history/frozen_scope.ml";
     "history/frozen_instructions.ml";
     "checks/stage14_frozen_instructions.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 frozen_instructions | 15 lemmas | 3 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/numeric_key.ml";
     "history/numeric_row.ml";
     "history/structure_values.ml";
     "history/row_modes.ml";
     "history/history_dispatch.ml";
     "checks/stage14_history_dispatch.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 history_dispatch | 13 lemmas | 2 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/policy_response.ml";
     "history/supplied_row_reads.ml";
     "history/slot_responses.ml";
     "history/position_response.ml";
     "history/paint_major.ml";
     "history/site_responses.ml";
     "history/marked_recursor.ml";
     "history/response_peers.ml";
     "history/residual_actions.ml";
     "checks/stage14_recursor_responses.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 recursor_responses | 26 lemmas | 3 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/comparison_access.ml";
     "history/prefix_observers.ml";
     "history/prefix_facts.ml";
     "history/observed_history.ml";
     "history/block_from_prefixes.ml";
     "history/handler_raw.ml";
     "history/static_facts.ml";
     "history/realized_prefix.ml";
     "history/block_handler.ml";
     "history/core_history.ml";
     "checks/stage14_core_history.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 core_history | 29 lemmas | 6 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/counting_nodes.ml";
     "history/closed_constructors.ml";
     "history/numeric_designations.ml";
     "history/role_extensions.ml";
     "history/role_dependencies.ml";
     "history/designation_operations.ml";
     "history/designation_steps.ml";
     "history/role_history.ml";
     "checks/stage14_role_history.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 role_history | 41 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/semantic_computation.ml";
     "history/nat_view.ml";
     "history/nat_supply.ml";
     "history/nat_registration.ml";
     "history/successor_shape.ml";
     "history/nat_record.ml";
     "history/retained_peer.ml";
     "history/nat_signature.ml";
     "history/nat_recursion.ml";
     "checks/stage14_nat_recursion.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 nat_recursion | 32 lemmas | 3 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/builtin_pages.ml";
     "history/builtin_extension.ml";
     "history/arithmetic_install.ml";
     "history/arithmetic_update.ml";
     "history/primitive_update.ml";
     "history/arithmetic_history.ml";
     "checks/stage14_arithmetic_history.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 arithmetic_history | 18 lemmas | 3 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/raw_prefix.ml";
     "history/choose_raw.ml";
     "history/choice_position.ml";
     "history/selective_test.ml";
     "checks/stage14_raw_prefix.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 raw_prefix | 18 lemmas | 7 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/list_registration.ml";
     "history/identity_registration.ml";
     "history/builtin_origin.ml";
     "history/oflist_grant.ml";
     "history/text_keys.ml";
     "history/role_uniqueness.ml";
     "history/quotient_keys.ml";
     "history/builtin_witness.ml";
     "history/quotient_signature.ml";
     "checks/stage14_builtin_grants.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 builtin_grants | 28 lemmas | 4 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/granted_fibres.ml";
     "history/identity_fibre.ml";
     "history/granted_constructor.ml";
     "history/list_constructors.ml";
     "history/list_model.ml";
     "checks/stage14_designated_fibres.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 designated_fibres | 15 lemmas | 2 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/text_carriers.ml";
     "history/text_types.ml";
     "history/text_encoding.ml";
     "history/text_functions.ml";
     "history/text_expansion.ml";
     "checks/stage14_text_carriers.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 text_carriers | 24 lemmas | 15 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/table_history.ml";
     "history/text_table.ml";
     "history/text_update.ml";
     "history/keep_operations.ml";
     "history/text_entries.ml";
     "history/text_export.ml";
     "history/text_history.ml";
     "checks/stage14_text_history.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 text_history | 23 lemmas | 7 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/quotient_inputs.ml";
     "history/quotient_typed.ml";
     "history/quotient_binders.ml";
     "history/quotient_entries.ml";
     "history/quotient_domains.ml";
     "history/quotient_update.ml";
     "history/quotient_export.ml";
     "history/quotient_history.ml";
     "history/combined_history.ml";
     "checks/stage14_combined_history.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 combined_history | 31 lemmas | 6 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/concrete_invariant.ml";
     "history/history_callers.ml";
     "history/history_publication.ml";
     "history/history_pack.ml";
     "history/history_equations.ml";
     "checks/stage14_history_interface.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 history_interface | 25 lemmas | 3 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/usual_families.ml";
     "history/usual_types.ml";
     "history/usual_keys.ml";
     "history/usual_instances.ml";
     "history/separation.ml";
     "history/interpretation.ml";
     "checks/stage14_usual_interpretation.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 usual_interpretation | 19 lemmas | 15 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/grant_cover.ml";
     "history/singleton_support.ml";
     "history/template_gap.ml";
     "history/row_projection.ml";
     "history/original_row.ml";
     "checks/stage14_source_tests.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 source_tests | 23 lemmas | 6 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/ceiling_rules.ml";
     "history/status_bound.ml";
     "history/ceiling_checks.ml";
     "checks/stage14_scope_bound.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 scope_bound | 30 lemmas | 6 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/written_binders.ml";
     "history/written_rows.ml";
     "history/written_block.ml";
     "checks/stage14_stored_block.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 stored_block | 14 lemmas | 9 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/written_grants.ml";
     "history/written_postulates.ml";
     "history/full_history.ml";
     "checks/stage14_full_history.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 full_history | 18 lemmas | 8 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/valuation_family.ml";
     "history/independent_nodes.ml";
     "history/coverage_examples.ml";
     "checks/stage14_validation_nodes.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 validation_nodes | 24 lemmas | 6 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/constructor_scope.ml";
     "history/varying_status.ml";
     "checks/stage14_constructor_scope.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 constructor_scope | 7 lemmas | 2 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["history/parameter_checks.ml";
     "checks/stage14_parameter_checks.ml"];
  lh_check_stock ();
  print_endline "PASS stage 14 parameter_checks | 4 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["uniform/assignment_rules.ml";
     "uniform/assignment_layers.ml";
     "checks/stage15_scope.ml"];
  lh_check_stock ();
  print_endline "PASS stage 15 scope | 25 lemmas | 2 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["uniform/raise_packs.ml";
     "uniform/raise_history.ml";
     "checks/stage15_ceiling.ml"];
  lh_check_stock ();
  print_endline "PASS stage 15 ceiling | 20 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["uniform/transparent.ml";
     "checks/stage15_transparent.ml"];
  lh_check_stock ();
  print_endline "PASS stage 15 transparent | 6 lemmas | 2 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["uniform/assignment_blocks.ml";
     "uniform/assignment_transactions.ml";
     "uniform/finite_validations.ml";
     "checks/stage15_valuations.ml"];
  lh_check_stock ();
  print_endline "PASS stage 15 valuations | 28 lemmas | 3 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["uniform/context_change.ml";
     "uniform/alias_context.ml";
     "checks/stage15_conversion.ml"];
  lh_check_stock ();
  print_endline "PASS stage 15 conversion | 18 lemmas | 3 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["uniform/claims.ml";
     "uniform/soundness.ml";
     "checks/stage15_uniform.ml"];
  lh_check_stock ();
  print_endline "PASS stage 15 uniform | 6 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["compile/holds.ml";
     "checks/stage16_truth.ml"];
  lh_check_stock ();
  print_endline "PASS stage 16 truth | 6 lemmas | 1 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["examples/source_derivations.ml";
     "examples/natural_history.ml";
     "checks/stage16_naturals.ml"];
  lh_check_stock ();
  print_endline "PASS stage 16 naturals | 7 lemmas | 6 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["examples/identity_history.ml";
     "checks/stage16_identity.ml"];
  lh_check_stock ();
  print_endline "PASS stage 16 identity | 7 lemmas | 8 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["examples/typed_conversion.ml";
     "examples/addition_history.ml";
     "checks/stage16_addition.ml"];
  lh_check_stock ();
  print_endline "PASS stage 16 addition | 8 lemmas | 5 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["examples/zero_add.ml";
     "checks/stage16_source.ml"];
  lh_check_stock ();
  print_endline "PASS stage 16 source | 5 lemmas | 9 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["compile/transport.ml";
     "checks/stage16_transport.ml"];
  lh_check_stock ();
  print_endline "PASS stage 16 transport | 8 lemmas | 0 definitions | 3 stock axioms";;

let () =
  List.iter lh_load
    ["compile/validated_claims.ml";
     "checks/stage16_claims.ml"];
  lh_check_stock ();
  print_endline "PASS stage 16 claims | 6 lemmas | 2 definitions | 3 stock axioms";;

let () =
  lh_check_stock ();
  print_endline "GENERIC | ETA_AX SELECT_AX INFINITY_AX | oc_sizes k is a premise";;
