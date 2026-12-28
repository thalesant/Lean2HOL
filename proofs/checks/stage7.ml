(* Every theorem returned by the stage, including datatype packages. *)
let () =
  let results =
    [LH_LFP_COMPARE; LH_LFP_PARAMETER; LH_JOINT; LH_LEAST_PAIR; LH_PAIR_UNIQUE;
     LH_INNER_MONO; LH_INNER_PARAMETER; LH_INNER_FIXED; LH_OUTER; LH_OUTER_MONO;
     LH_BEKIC_BOUND; LH_BEKIC; LH_FREEZE_RIGHT; LH_FREEZE_LEFT; LH_BEKIC_EQ;
     LH_SYSTEM_INDUCT; LH_SYSTEM_RECURSION; LH_ENABLED; LH_OUT; LH_POSITIONS;
     LH_INPUT_AT; LH_GEN_STEP; LH_GENERATED; LH_APPLICABLE; LH_GEN_MONO;
     LH_GENERATED_CASES; LH_GENERATED_INTRO; LH_GENERATED_INDUCT;
     LH_GENERATED_LEAST;
     LH_LEGAL_ANSWERS; LH_METHODS; LH_COMPATIBLE; LH_ANSWER_STEP; LH_ANSWERS;
     LH_ANSWER_MONO; LH_ANSWER_CASES; LH_ANSWER_INTRO; LH_ANSWER_TYPED;
     LH_ANSWER_INDUCT; LH_ANSWER_EXISTS; LH_ANSWER_FUNCTIONAL; LH_ANSWER;
     LH_ANSWER_GRAPH; LH_ANSWER_IN; LH_ANSWER_EQ; LH_ANSWER_ROW; LH_SOLVES;
     LH_ANSWER_SOLVES; LH_SOLVES_UNIQUE; LH_RESTRICT_SOLUTION;
     LH_DEPENDENT_RECURSION; LH_INJECTIVE_COMPATIBLE; LH_PROOF_COMPATIBLE;
     LH_OMEGA_RULES; LH_OMEGA_ROWS; LH_OMEGA_NAT; LH_OMEGA_ROOT; LH_OMEGA_MOTIVE;
     LH_OMEGA_METHOD; LH_OMEGA_METHODS; LH_OMEGA_COMPATIBLE; LH_OMEGA_ANSWER;
     LH_OMEGA_EQUATIONS; LH_OMEGA_COMPUTATION; LH_ERASED; LH_ERASED_ROWS;
     LH_ERASED_APPLIES; LH_ERASED_METHOD; LH_ERASED_METHODS; LH_ERASED_COMPATIBLE;
     LH_ERASED_EQUATIONS; LH_CONFLICT] in
  if List.length results <> 72 || List.length (List.sort_uniq compare results) <> 72
  then failwith "Stage 7 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 7 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_LFP_COMPARE" LH_LFP_COMPARE
    `!f g:(A->bool)->A->bool.
       (!x. f x SUBSET g x) ==> lh_lfp f SUBSET lh_lfp g`;
  lh_check "LH_LFP_PARAMETER" LH_LFP_PARAMETER
    `!g:(A->bool)->(B->bool)->B->bool.
        (!x u y. x SUBSET u ==> g x y SUBSET g u y)
        ==> !x u. x SUBSET u ==> lh_lfp (g x) SUBSET lh_lfp (g u)`;
  lh_check "LH_PAIR_UNIQUE" LH_PAIR_UNIQUE
    `!f g x:A->bool y:B->bool u v.
        lh_least_pair f g x y /\ lh_least_pair f g u v ==> x = u /\ y = v`;
  lh_check "LH_INNER_MONO" LH_INNER_MONO
    `!f g:(A->bool)->(B->bool)->B->bool.
        lh_joint f g ==> !x y v. y SUBSET v ==> g x y SUBSET g x v`;
  lh_check "LH_INNER_PARAMETER" LH_INNER_PARAMETER
    `!f g:(A->bool)->(B->bool)->B->bool.
        lh_joint f g ==> !x u. x SUBSET u ==> lh_lfp (g x) SUBSET lh_lfp (g u)`;
  lh_check "LH_INNER_FIXED" LH_INNER_FIXED
    `!f g:(A->bool)->(B->bool)->B->bool x.
        lh_joint f g ==> g x (lh_lfp (g x)) = lh_lfp (g x)`;
  lh_check "LH_OUTER_MONO" LH_OUTER_MONO
    `!f g:(A->bool)->(B->bool)->B->bool.
       lh_joint f g ==> !x u. x SUBSET u ==> lh_outer f g x SUBSET lh_outer f g u`;
  lh_check "LH_BEKIC_BOUND" LH_BEKIC_BOUND
    `!f g:(A->bool)->(B->bool)->B->bool u v.
        lh_joint f g /\ f u v SUBSET u /\ g u v SUBSET v
        ==> lh_lfp (lh_outer f g) SUBSET u /\
            lh_lfp (g (lh_lfp (lh_outer f g))) SUBSET v`;
  lh_check "LH_BEKIC" LH_BEKIC
    `!f g:(A->bool)->(B->bool)->B->bool.
       lh_joint f g ==>
       lh_least_pair f g (lh_lfp (lh_outer f g)) (lh_lfp (g (lh_lfp (lh_outer f g))))`;
  lh_check "LH_FREEZE_RIGHT" LH_FREEZE_RIGHT
    `!f g:(A->bool)->(B->bool)->B->bool x y.
        lh_joint f g /\ lh_least_pair f g x y ==> y = lh_lfp (g x)`;
  lh_check "LH_FREEZE_LEFT" LH_FREEZE_LEFT
    `!f g:(A->bool)->(B->bool)->B->bool x y.
        lh_joint f g /\ lh_least_pair f g x y ==> x = lh_lfp (\u. f u y)`;
  lh_check "LH_BEKIC_EQ" LH_BEKIC_EQ
    `!f g:(A->bool)->(B->bool)->B->bool x y.
       lh_joint f g ==>
       (lh_least_pair f g x y <=>
        x = lh_lfp (lh_outer f g) /\ y = lh_lfp (g (lh_lfp (lh_outer f g))))`;
  lh_check "LH_GEN_MONO" LH_GEN_MONO
    `!s:(I,P,V,W)lh_system x y.
        x SUBSET y ==> lh_gen_step s x SUBSET lh_gen_step s y`;
  lh_check "LH_GENERATED_CASES" LH_GENERATED_CASES
    `!s:(I,P,V,W)lh_system q.
        q IN lh_generated s <=> ?w. lh_applicable s w /\ q = lh_out s w`;
  lh_check "LH_GENERATED_INTRO" LH_GENERATED_INTRO
    `!s:(I,P,V,W)lh_system w.
        lh_applicable s w ==> lh_out s w IN lh_generated s`;
  lh_check "LH_GENERATED_INDUCT" LH_GENERATED_INDUCT
    `!s:(I,P,V,W)lh_system t.
        (!w. lh_applicable s w /\
             (!p. p IN lh_positions s w ==> t (lh_input_at s w p))
             ==> t (lh_out s w))
        ==> !q. q IN lh_generated s ==> t q`;
  lh_check "LH_GENERATED_LEAST" LH_GENERATED_LEAST
    `!s:(I,P,V,W)lh_system x.
        (!w. lh_enabled s w /\
             (!p. p IN lh_positions s w ==> lh_input_at s w p IN x)
             ==> lh_out s w IN x)
        ==> lh_generated s SUBSET x`;
  lh_check "LH_METHODS" LH_METHODS
    `!m:I#V->A->bool s:(I,P,V,W)lh_system h.
       lh_methods s m h <=>
       (!w a. lh_applicable s w /\ lh_legal_answers s m w a
              ==> h w a IN m (lh_out s w)) /\
       (!w a b. lh_applicable s w /\ lh_legal_answers s m w a /\
                lh_legal_answers s m w b /\
                (!p. p IN lh_positions s w ==> a p = b p)
                ==> h w a = h w b)`;
  lh_check "LH_COMPATIBLE" LH_COMPATIBLE
    `!m:I#V->A->bool s:(I,P,V,W)lh_system h:W->(P->A)->A.
       lh_compatible s m h <=>
       !w u a b. lh_applicable s w /\ lh_applicable s u /\
                 lh_out s w = lh_out s u /\
                 lh_legal_answers s m w a /\ lh_legal_answers s m u b /\
                 (!p r. p IN lh_positions s w /\ r IN lh_positions s u /\
                        lh_input_at s w p = lh_input_at s u r ==> a p = b r)
                 ==> h w a = h u b`;
  lh_check "LH_ANSWER_MONO" LH_ANSWER_MONO
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h x y.
        x SUBSET y ==> lh_answer_step s m h x SUBSET lh_answer_step s m h y`;
  lh_check "LH_ANSWER_CASES" LH_ANSWER_CASES
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h q y.
        (q,y) IN lh_answers s m h <=>
        ?w a. lh_applicable s w /\ lh_legal_answers s m w a /\
              (!p. p IN lh_positions s w ==> (lh_input_at s w p,a p) IN lh_answers s m h) /\
              q = lh_out s w /\ y = h w a`;
  lh_check "LH_ANSWER_INTRO" LH_ANSWER_INTRO
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h w a.
        lh_applicable s w /\ lh_legal_answers s m w a /\
        (!p. p IN lh_positions s w ==> (lh_input_at s w p,a p) IN lh_answers s m h)
        ==> (lh_out s w,h w a) IN lh_answers s m h`;
  lh_check "LH_ANSWER_TYPED" LH_ANSWER_TYPED
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h q y.
        lh_methods s m h /\ (q,y) IN lh_answers s m h
        ==> q IN lh_generated s /\ y IN m q`;
  lh_check "LH_ANSWER_INDUCT" LH_ANSWER_INDUCT
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h t.
        (!w a. lh_applicable s w /\ lh_legal_answers s m w a /\
               (!p. p IN lh_positions s w ==>
                    (lh_input_at s w p,a p) IN lh_answers s m h /\ t (lh_input_at s w p) (a p))
               ==> t (lh_out s w) (h w a))
        ==> !q y. (q,y) IN lh_answers s m h ==> t q y`;
  lh_check "LH_ANSWER_EXISTS" LH_ANSWER_EXISTS
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h.
        lh_methods s m h ==> !q. q IN lh_generated s ==> ?y. (q,y) IN lh_answers s m h`;
  lh_check "LH_ANSWER_FUNCTIONAL" LH_ANSWER_FUNCTIONAL
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h.
        lh_compatible s m h ==>
        !q y. (q,y) IN lh_answers s m h ==> !z. (q,z) IN lh_answers s m h ==> y = z`;
  lh_check "LH_ANSWER_GRAPH" LH_ANSWER_GRAPH
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h q.
        lh_methods s m h /\ q IN lh_generated s
        ==> (q,lh_answer s m h q) IN lh_answers s m h`;
  lh_check "LH_ANSWER_IN" LH_ANSWER_IN
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h q.
        lh_methods s m h /\ q IN lh_generated s ==> lh_answer s m h q IN m q`;
  lh_check "LH_ANSWER_EQ" LH_ANSWER_EQ
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h q y.
        lh_methods s m h /\ lh_compatible s m h /\ q IN lh_generated s /\
        (q,y) IN lh_answers s m h ==> lh_answer s m h q = y`;
  lh_check "LH_ANSWER_ROW" LH_ANSWER_ROW
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h w.
        lh_methods s m h /\ lh_compatible s m h /\ lh_applicable s w
        ==> lh_answer s m h (lh_out s w) = h w (lh_answer s m h o lh_input_at s w)`;
  lh_check "LH_ANSWER_SOLVES" LH_ANSWER_SOLVES
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h.
        lh_methods s m h /\ lh_compatible s m h ==> lh_solves s m h (lh_answer s m h)`;
  lh_check "LH_SOLVES_UNIQUE" LH_SOLVES_UNIQUE
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h f g.
        lh_methods s m h /\ lh_solves s m h f /\ lh_solves s m h g
        ==> !q. q IN lh_generated s ==> f q = g q`;
  lh_check "LH_RESTRICT_SOLUTION" LH_RESTRICT_SOLUTION
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h f.
        lh_methods s m h /\ lh_solves s m h f
        ==> lh_solves s m h (RESTRICTION (lh_generated s) f)`;
  lh_check "LH_DEPENDENT_RECURSION" LH_DEPENDENT_RECURSION
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h.
        lh_methods s m h /\ lh_compatible s m h
        ==> ?!f. f IN cartesian_product (lh_generated s) m /\
                 (!w. lh_applicable s w ==> f (lh_out s w) = h w (f o lh_input_at s w))`;
  lh_check "LH_INJECTIVE_COMPATIBLE" LH_INJECTIVE_COMPATIBLE
    `!s:(I,P,V,W)lh_system m:I#V->A->bool h.
       lh_methods s m h /\
       (!w u. lh_applicable s w /\ lh_applicable s u /\ lh_out s w = lh_out s u
              ==> w = u)
       ==> lh_compatible s m h`;
  lh_check "LH_PROOF_COMPATIBLE" LH_PROOF_COMPATIBLE
    `!k:num->A->bool s:(I,P,V,W)lh_system c h.
        oc_sizes k /\ (!q. q IN lh_generated s ==> c q IN lh_class k 0) /\
        lh_methods s (\q. lh_el k (c q)) h
        ==> lh_compatible s (\q. lh_el k (c q)) h`;
  lh_check "LH_OMEGA_ROWS" LH_OMEGA_ROWS
    `lh_out lh_omega_rules 0 = (1,0) /\
      lh_positions lh_omega_rules 0 = (:num) /\
      (!p. lh_input_at lh_omega_rules 0 p = (0,p)) /\
      (!n. lh_out lh_omega_rules (SUC n) = (0,n)) /\
      lh_positions lh_omega_rules (SUC 0) = {} /\
      (!n. lh_positions lh_omega_rules (SUC (SUC n)) = {0}) /\
      (!n p. lh_input_at lh_omega_rules (SUC (SUC n)) p = (0,n)) /\
      (!w. lh_enabled lh_omega_rules w)`;
  lh_check "LH_OMEGA_NAT" LH_OMEGA_NAT
    `!n. lh_applicable lh_omega_rules (SUC n) /\ (0,n) IN lh_generated lh_omega_rules`;
  lh_check "LH_OMEGA_ROOT" LH_OMEGA_ROOT
    `lh_applicable lh_omega_rules 0 /\
      INFINITE (lh_positions lh_omega_rules 0) /\ (1,0) IN lh_generated lh_omega_rules`;
  lh_check "LH_OMEGA_METHODS" LH_OMEGA_METHODS
    `lh_methods lh_omega_rules lh_omega_motive lh_omega_method`;
  lh_check "LH_OMEGA_COMPATIBLE" LH_OMEGA_COMPATIBLE
    `lh_compatible lh_omega_rules lh_omega_motive lh_omega_method`;
  lh_check "LH_OMEGA_EQUATIONS" LH_OMEGA_EQUATIONS
    `lh_omega_answer (0,0) = 0 /\
      (!n. lh_omega_answer (0,SUC n) = SUC (lh_omega_answer (0,n))) /\
      lh_omega_answer (1,0) = (if !p. lh_omega_answer (0,p) = p then 7 else 0)`;
  lh_check "LH_OMEGA_COMPUTATION" LH_OMEGA_COMPUTATION
    `(!n. lh_omega_answer (0,n) = n) /\ lh_omega_answer (1,0) = 7`;
  lh_check "LH_ERASED_ROWS" LH_ERASED_ROWS
    `!k:num->A->bool.
       (!w. lh_out (lh_erased k) w = (0,lh_star k)) /\
       (!w p. lh_input_at (lh_erased k) w p = (0,lh_star k)) /\
       lh_positions (lh_erased k) F = {} /\ lh_positions (lh_erased k) T = (:bool) /\
       (!w. lh_enabled (lh_erased k) w)`;
  lh_check "LH_ERASED_APPLIES" LH_ERASED_APPLIES
    `!k:num->A->bool. (0,lh_star k) IN lh_generated (lh_erased k) /\
                       (!w. lh_applicable (lh_erased k) w)`;
  lh_check "LH_ERASED_METHODS" LH_ERASED_METHODS
    `!k:num->A->bool. oc_sizes k ==>
       lh_methods (lh_erased k) (\q. lh_el k (lh_top k)) (lh_erased_method k)`;
  lh_check "LH_ERASED_COMPATIBLE" LH_ERASED_COMPATIBLE
    `!k:num->A->bool. oc_sizes k ==>
       lh_compatible (lh_erased k) (\q. lh_el k (lh_top k)) (lh_erased_method k)`;
  lh_check "LH_ERASED_EQUATIONS" LH_ERASED_EQUATIONS
    `!k:num->A->bool. oc_sizes k ==>
       let f = lh_answer (lh_erased k) (\q. lh_el k (lh_top k)) (lh_erased_method k) in
       f (0,lh_star k) = lh_star k /\
       (!w. f (0,lh_star k) = lh_erased_method k w (f o lh_input_at (lh_erased k) w)) /\
       (f o lh_input_at (lh_erased k) T) F = (f o lh_input_at (lh_erased k) T) T`;
  lh_check "LH_CONFLICT" LH_CONFLICT
    `!k:num->A->bool.
       lh_methods (lh_erased k) (\q. (:bool)) (\w a. w) /\
       ~lh_compatible (lh_erased k) (\q. (:bool)) (\w a. w) /\
       ~(?f. lh_solves (lh_erased k) (\q. (:bool)) (\w a. w) f)`;;
