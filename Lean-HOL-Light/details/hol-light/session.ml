(* The OCaml init file starts in ordinary syntax. Use the HOL parser for
   theorem names by loading the health check after HOL Light starts. *)
#use "hol.ml";;
use_file_raise_failure := true;;
set_color_printer false;;
let project_root = Sys.getenv "LEAN_HOL_ROOT";;
let proof_dir = Filename.dirname (Sys.getenv "HOL_ML_PATH");;
let coherence_file = Filename.concat proof_dir "coherence.ml";;
let initial_digest = Digest.file coherence_file;;
needs "Library/card.ml";;
loadt coherence_file;;
let initial_coherence : thm list option ref = ref None;;
let check_coherence () = loadt (Filename.concat proof_dir "health.ml");;
check_coherence ();;
