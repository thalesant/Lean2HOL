(* Scan ordinary choices only. Keep the actual position among ALL fields,
   since that is the tag used by lh_port_target. *)
let LH_BRANCH_AT = new_recursive_definition list_RECURSION
 `(!k:num->A->bool d:num->A x:A n:num u:num->A i:num es:lh_term list ts:lh_term list.
      lh_branch_at k d [] x n u i es ts <=> F) /\
  (!k d z zs x n u i es ts.
      lh_branch_at k d (CONS z zs) x n u i es ts <=>
      lh_slot_case
        (\a. ?p. n = SUC p /\
            lh_branch_at k (lh_push (FST (lh_unpair k x)) d) zs
                           (SND (lh_unpair k x)) p u i es ts)
        (\j bs rs. (n = 0 /\ u = d /\ i = j /\ es = bs /\ ts = rs) \/
                    (?p. n = SUC p /\ lh_branch_at k d zs x p u i es ts)) z)`;;
