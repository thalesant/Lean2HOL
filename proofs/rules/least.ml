(* Least predicates for monotone operations. The definition needs neither
   continuity nor a bound on the number of premises of a generating rule. *)

let LH_LFP = new_definition
 `lh_lfp (f:(A->bool)->A->bool) = INTERS {p | f p SUBSET p}`;;

let LH_LFP_LE = prove
 (`!f:(A->bool)->A->bool p.
     p SUBSET lh_lfp f <=> !q. f q SUBSET q ==> p SUBSET q`,
  REWRITE_TAC[LH_LFP; SUBSET_INTERS; IN_ELIM_THM]);;

let LH_LFP_LEAST = prove
 (`!f:(A->bool)->A->bool p. f p SUBSET p ==> lh_lfp f SUBSET p`,
  REWRITE_TAC[LH_LFP; SUBSET; IN_INTERS; IN_ELIM_THM] THEN MESON_TAC[]);;

let LH_LFP_CLOSED = prove
 (`!f:(A->bool)->A->bool.
     (!p q. p SUBSET q ==> f p SUBSET f q)
     ==> f (lh_lfp f) SUBSET lh_lfp f`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[LH_LFP_LE] THEN
  X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
  TRANS_TAC SUBSET_TRANS `(f:(A->bool)->A->bool) q` THEN
  ASM_SIMP_TAC[LH_LFP_LEAST]);;

let LH_LFP_INVERSION = prove
 (`!f:(A->bool)->A->bool.
     (!p q. p SUBSET q ==> f p SUBSET f q)
     ==> lh_lfp f SUBSET f (lh_lfp f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_LFP_LEAST THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LH_LFP_CLOSED]);;

let LH_LFP_FIXED = prove
 (`!f:(A->bool)->A->bool.
     (!p q. p SUBSET q ==> f p SUBSET f q)
     ==> lh_lfp f = f (lh_lfp f)`,
  MESON_TAC[SUBSET_ANTISYM; LH_LFP_INVERSION; LH_LFP_CLOSED]);;

(* The property at each premise may be used together with its membership. *)
let LH_LFP_INDUCT = prove
 (`!f:(A->bool)->A->bool p.
     (!u v. u SUBSET v ==> f u SUBSET f v) /\
     f (lh_lfp f INTER p) SUBSET p
     ==> lh_lfp f SUBSET p`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC SUBSET_TRANS `lh_lfp (f:(A->bool)->A->bool) INTER p` THEN
  REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC LH_LFP_LEAST THEN
  ASM_REWRITE_TAC[SUBSET_INTER] THEN
  TRANS_TAC SUBSET_TRANS `(f:(A->bool)->A->bool) (lh_lfp f)` THEN
  ASM_SIMP_TAC[INTER_SUBSET; LH_LFP_CLOSED]);;
