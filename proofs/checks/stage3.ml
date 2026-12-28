(* Check the final bindings, including every definition, then pin the
   principal statements. The last tests use only closed model examples. *)
let () =
  let results =
    [LH_VIEW; LH_VIEW_TAG; LH_LABEL; LH_LABEL_TAG; LH_SORT_EQ; LH_DECODE;
     LH_DECODE_POINTS; LH_DECODE_TY; LH_DECODE_PROD; LH_DECODE_AGREE;
     LH_VIEW_RECOVER; LH_DECODE_OFF;
     LH_FAMILY; LH_FAMILY_VALID; LH_PROFILE; LH_IND_CARRIER; LH_QUO_CARRIER;
     LH_DATA; LH_IND_LABEL; LH_QUO_LABEL; LH_READY; LH_FUNCTIONS; LH_RAW;
     LH_FN_STAGE; LH_READY_BOUNDS; LH_RAW_FIELDS; LH_RAW_STAGE;
     LH_DECODE_RAW; LH_FUNCTIONS_LABEL;
     LH_TRUTHS; LH_PREMISE; LH_SORT_STEP; LH_PREMISE_MONO; LH_SORT_MONO;
     LH_SORT_FIXED; LH_TABLE; LH_CLASS; LH_EL; LH_TABLE_PREFIX;
     LH_CLASS_ZERO; LH_CLASS_LFP; LH_CLASS_FIXED; LH_CLASS_INDUCT;
     LH_CLASS_SHAPE; LH_BASIC_LABELS; LH_DATA_FIELDS; LH_DATA_LABEL;
     LH_RAW_LABEL; LH_CLASS_LABEL; LH_TOP_CLASS; LH_SORT_CLASS;
     LH_CLASS_EQ; LH_DECODER_AGREES; LH_PREMISE_FINAL; LH_CLASS_RULE;
     LH_EL_POINTS; LH_BASIC_STAGE; LH_DATA_STAGE; LH_DATA_EL; LH_RAW_EL;
     LH_CLASS_BOUND; LH_CLASS_SMALL; LH_CLASS_CODE; LH_CLASS_PACK;
     LH_EL_SMALL; LH_SIZE; LH_TYPE_VALID; LH_HF; LH_HF_PACK; LH_HF_PAIR;
     LH_HF_NAT; LH_ZERO_FINITE; LH_TRUTH_POS; LH_KIND; LH_TYPE_KIND;
     LH_STAR_KIND; LH_STAR_NOT_TYPE; LH_OTHER_KIND; LH_DATA_KIND;
     LH_CARRIER_KIND; LH_PROOF_POINT;
     LH_IMAX; LH_PRP; LH_TYPED; LH_SECTION; LH_LAM; LH_APP; LH_COLLAPSES;
     LH_PI; LH_APP_STAR; LH_FN_NOT_STAR; LH_APP_FN; LH_SECTIONS_CONG;
     LH_LAM_CONG; LH_APP_CONG; LH_PI_CONG; LH_TYPED_READY;
     LH_TYPED_BOUND; LH_NONPROP_POS; LH_PI_RAW_FORM; LH_PI_FORM;
     LH_SECTION_MAP; LH_SECTION_BOUND; LH_BETA; LH_SECTION_FN;
     LH_COLLAPSE_SECTION; LH_COLLAPSE_MEMBER; LH_PI_EL; LH_PI_MEMBER;
     LH_LAM_IN; LH_ETA; LH_APP_IN; LH_FUN_EXT; LH_SPACE;
     LH_SECTION_INVERSES; LH_SECTION_BIJ;
     LH_PROPER; LH_PI_VIEW; LH_PI_LABEL; LH_FAMILY_READ; LH_PI_EQ;
     LH_MEMBER_DOMAIN; LH_PI_SHARED; LH_RAW_PI; LH_PRODUCT_LEVEL;
     LH_PI_LEVELS; LH_DATA_CLASS; LH_CLASS_POS;
     LH_INSTANCE_EQ; LH_FAMILY_EQ; LH_IND_SHARED; LH_FAMILY_SHARED;
     LH_QUO_SHARED; LH_INDEX; LH_INDEX_TAG; LH_HOME; LH_UNIQUE_HOME;
     LH_SORT_SHARED;
     LH_EMPTY_DOMAIN; LH_FALSE_FIBER; LH_ARROW; LH_CONST; LH_ARROW_FORM;
     LH_CONST_MAP; LH_ARROW_OUT; LH_PROP_RETURN; LH_SORT_OVERLAP;
     LH_CONST_SORT; LH_OVERLAP; LH_CLOSED_OVERLAP; LH_EMPTY_TARGET;
     LH_TWO_EMPTY_PRODUCTS] in
  if List.length results <> 152 || List.length (List.sort_uniq compare results) <> 152
  then failwith "Stage 3 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 3 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_SORT_EQ" LH_SORT_EQ
    `!k:num->A->bool. oc_sizes k ==> !i j. lh_sort k i = lh_sort k j <=> i = j`;
  lh_check "LH_DECODE_OFF" LH_DECODE_OFF
    `!k:num->A->bool t a.
       ~(a = lh_top k) /\ (!i. ~(a = lh_sort k i)) /\
       (!i b d s. ~(a = lh_ty k i b d s)) /\ (!u g s. ~(a = lh_prod k u g s))
       ==> lh_decode k t a = {}`;
  lh_check "LH_TABLE_PREFIX" LH_TABLE_PREFIX
    `!k:num->A->bool n i.
       lh_table k n i = if i <= n then lh_class k i else {}`;
  lh_check "LH_CLASS_LFP" LH_CLASS_LFP
    `!k:num->A->bool h. 0 < h ==>
       lh_class k h = lh_lfp (lh_sort_step k h (lh_table k (h-1)))`;
  lh_check "LH_CLASS_INDUCT" LH_CLASS_INDUCT
    `!k:num->A->bool h p.
       0 < h /\ lh_sort_step k h (lh_table k (h-1)) (lh_class k h INTER p) SUBSET p
       ==> lh_class k h SUBSET p`;
  lh_check "LH_SORT_CLASS" LH_SORT_CLASS
    `!k:num->A->bool h i.
       oc_sizes k ==> (lh_sort k i IN lh_class k h <=> h = SUC i)`;
  lh_check "LH_CLASS_EQ" LH_CLASS_EQ
    `!k:num->A->bool i j.
       oc_sizes k ==> (lh_class k i = lh_class k j <=> i = j)`;
  lh_check "LH_DECODER_AGREES" LH_DECODER_AGREES
    `!k:num->A->bool h i a.
       oc_sizes k /\ i <= h /\ a IN lh_class k i
       ==> lh_decode k (lh_table k (h-1)) a = lh_el k a`;
  lh_check "LH_EL_POINTS" LH_EL_POINTS
    `!k:num->A->bool. oc_sizes k
       ==> lh_el k (lh_bot k) = {} /\ lh_el k (lh_top k) = {lh_star k} /\
           (!i. lh_el k (lh_sort k i) = lh_class k i)`;
  lh_check "LH_CLASS_PACK" LH_CLASS_PACK
    `!k:num->A->bool i. oc_sizes k
       ==> lh_class_code k i IN lh_stage k (SUC i) /\
           lh_elts k (lh_class_code k i) = lh_class k i`;
  lh_check "LH_SIZE" LH_SIZE
    `!k:num->A->bool i h a.
       oc_sizes k /\ 0 < h /\ i <= h /\ a IN lh_class k i
       ==> a IN lh_stage k h /\ lh_small k h (lh_el k a)`;
  lh_check "LH_ZERO_FINITE" LH_ZERO_FINITE
    `!k:num->A->bool a. oc_sizes k /\ a IN lh_class k 0
       ==> lh_hf k a /\ FINITE (lh_el k a) /\
           (!v. v IN lh_el k a ==> lh_hf k v) /\ lh_hf k (lh_code k (lh_el k a))`;
  lh_check "LH_STAR_NOT_TYPE" LH_STAR_NOT_TYPE
    `!k:num->A->bool. oc_sizes k ==> !i. ~(lh_star k IN lh_class k i)`;
  lh_check "LH_CARRIER_KIND" LH_CARRIER_KIND
    `!k:num->A->bool i a.
       oc_sizes k /\ a IN lh_class k i
       ==> a = lh_top k \/
           ?j. j IN {2,6,7,8} /\ !v. v IN lh_el k a ==> lh_kind k v = j`;
  lh_check "LH_PROOF_POINT" LH_PROOF_POINT
    `!k:num->A->bool i a.
       oc_sizes k /\ a IN lh_class k i ==> (lh_star k IN lh_el k a <=> a = lh_top k)`;
  lh_check "LH_LAM_CONG" LH_LAM_CONG
    `!k:num->A->bool a u f g.
       a = u /\ (!x. x IN lh_el k a ==> f x = g x) ==> lh_lam k a f = lh_lam k u g`;
  lh_check "LH_APP_CONG" LH_APP_CONG
    `!k:num->A->bool z w x y.
       z = w /\ x = y ==> lh_app k z x = lh_app k w y`;
  lh_check "LH_PI_CONG" LH_PI_CONG
    `!k:num->A->bool a u b c.
       a = u /\ (!x. x IN lh_el k a ==> b x = c x) ==> lh_pi k a b = lh_pi k u c`;
  lh_check "LH_PI_FORM" LH_PI_FORM
    `!k:num->A->bool i j a b.
       oc_sizes k /\ lh_typed k i j a b
       ==> lh_pi k a b IN lh_class k (lh_imax i j)`;
  lh_check "LH_BETA" LH_BETA
    `!k:num->A->bool i j a b f.
       oc_sizes k /\ lh_typed k i j a b /\ lh_section k a b f
       ==> !x. x IN lh_el k a ==> lh_app k (lh_lam k a f) x = f x`;
  lh_check "LH_ETA" LH_ETA
    `!k:num->A->bool i j a b z.
       oc_sizes k /\ lh_typed k i j a b /\ z IN lh_el k (lh_pi k a b)
       ==> lh_section k a b (lh_app k z) /\ lh_lam k a (lh_app k z) = z`;
  lh_check "LH_SECTION_INVERSES" LH_SECTION_INVERSES
    `!k:num->A->bool i j a b. oc_sizes k /\ lh_typed k i j a b
       ==> (!f. f IN lh_space k a b
                ==> lh_lam k a f IN lh_el k (lh_pi k a b) /\
                    RESTRICTION (lh_el k a) (lh_app k (lh_lam k a f)) = f) /\
           (!z. z IN lh_el k (lh_pi k a b)
                ==> RESTRICTION (lh_el k a) (lh_app k z) IN lh_space k a b /\
                    lh_lam k a (RESTRICTION (lh_el k a) (lh_app k z)) = z)`;
  lh_check "LH_SECTION_BIJ" LH_SECTION_BIJ
    `!k:num->A->bool i j a b. oc_sizes k /\ lh_typed k i j a b
       ==> BIJ (lh_lam k a) (lh_space k a b) (lh_el k (lh_pi k a b))`;
  lh_check "LH_PI_EQ" LH_PI_EQ
    `!k:num->A->bool a b u c.
       oc_sizes k /\ lh_proper k a b /\ lh_proper k u c
       ==> (lh_pi k a b = lh_pi k u c <=>
            a = u /\ !x. x IN lh_el k a ==> b x = c x)`;
  lh_check "LH_PI_SHARED" LH_PI_SHARED
    `!k:num->A->bool a b u c.
       oc_sizes k /\ lh_proper k a b /\ lh_proper k u c
       ==> ((?z. z IN lh_el k (lh_pi k a b) /\ z IN lh_el k (lh_pi k u c)) <=>
            a = u /\ !x. x IN lh_el k a ==> ?v. v IN lh_el k (b x) /\ v IN lh_el k (c x))`;
  lh_check "LH_PI_LEVELS" LH_PI_LEVELS
    `!k:num->A->bool a b h.
       oc_sizes k /\ lh_proper k a b
       ==> (lh_pi k a b IN lh_class k h <=>
            ?i j. 0 < j /\ MAX i j = h /\ lh_typed k i j a b)`;
  lh_check "LH_CLASS_POS" LH_CLASS_POS
    `!k:num->A->bool h z. oc_sizes k /\ 0 < h
       ==> (z IN lh_class k h <=>
            z = lh_top k \/ z = lh_sort k (h-1) \/
            (?b d s. lh_data k h b d s /\ z = lh_ty k h b d s) \/
            (?i j a b. 0 < j /\ MAX i j = h /\ lh_typed k i j a b /\
                       ~lh_collapses k a b /\ z = lh_pi k a b))`;
  lh_check "LH_FAMILY_SHARED" LH_FAMILY_SHARED
    `!k:num->A->bool n us m h p s n' vs m' j q t v.
       oc_sizes k /\ lh_ind_carrier k (lh_family k n us m h) p s /\
       lh_ind_carrier k (lh_family k n' vs m' j) q t /\
       v IN lh_elts k s /\ v IN lh_elts k t
       ==> n = n' /\ us = vs /\ m = m' /\ h = j /\ p = q`;
  lh_check "LH_QUO_SHARED" LH_QUO_SHARED
    `!k:num->A->bool h a r s j u q t v.
       oc_sizes k /\ lh_quo_carrier k h a r s /\ lh_quo_carrier k j u q t /\
       v IN lh_elts k s /\ v IN lh_elts k t
       ==> h = j /\ a = u /\ r = q`;
  lh_check "LH_SORT_SHARED" LH_SORT_SHARED
    `!k:num->A->bool i j z.
       oc_sizes k /\ ~(i = j) /\ z IN lh_class k i /\ z IN lh_class k j
       ==> z = lh_top k \/ ?a b. lh_proper k a b /\ z = lh_pi k a b`;
  lh_check "LH_EMPTY_DOMAIN" LH_EMPTY_DOMAIN
    `!k:num->A->bool a b f h.
       oc_sizes k /\ lh_el k a = {}
       ==> lh_pi k a b = lh_top k /\ lh_pi k a b IN lh_class k h /\
           lh_el k (lh_pi k a b) = {lh_star k} /\ lh_lam k a f = lh_star k`;
  lh_check "LH_FALSE_FIBER" LH_FALSE_FIBER
    `!k:num->A->bool i j a b x.
       oc_sizes k /\ lh_typed k i j a b /\ x IN lh_el k a /\ b x = lh_bot k
       ==> ~(?f. lh_section k a b f) /\ lh_el k (lh_pi k a b) = {} /\
           (lh_collapses k a b ==> lh_pi k a b = lh_bot k)`;
  lh_check "LH_PROP_RETURN" LH_PROP_RETURN
    `!k:num->A->bool i a x v.
       oc_sizes k /\ a IN lh_class k i /\ x IN lh_el k a /\ v IN lh_class k 0
       ==> lh_const k a v IN lh_el k (lh_arrow k a (lh_sort k 0)) /\
           lh_app k (lh_const k a v) x = v /\ ~(lh_const k a v = lh_star k)`;
  lh_check "LH_SORT_OVERLAP" LH_SORT_OVERLAP
    `!k:num->A->bool n.
       oc_sizes k /\ n IN lh_class k 1 /\ ~(n IN lh_truths k)
       ==> lh_arrow k (lh_top k) n IN lh_class k 1 /\
           lh_arrow k (lh_top k) n IN lh_class k 2 /\
           lh_label k (lh_arrow k (lh_top k) n) = 5 /\
           (!v. v IN lh_el k n
                ==> lh_const k (lh_top k) v IN lh_el k (lh_arrow k (lh_top k) n) /\
                    lh_app k (lh_const k (lh_top k) v) (lh_star k) = v)`;
  lh_check "LH_OVERLAP" LH_OVERLAP
    `!k:num->A->bool i a x.
       oc_sizes k /\ a IN lh_class k i /\ x IN lh_el k a
       ==> lh_const k a (lh_top k) IN lh_el k (lh_arrow k a (lh_sort k 1)) /\
           lh_const k a (lh_top k) IN lh_el k (lh_arrow k a (lh_sort k 2)) /\
           lh_const k a (lh_sort k 0) IN lh_el k (lh_arrow k a (lh_sort k 1)) /\
           ~(lh_const k a (lh_sort k 0) IN lh_el k (lh_arrow k a (lh_sort k 2))) /\
           ~(lh_el k (lh_arrow k a (lh_sort k 1)) = lh_el k (lh_arrow k a (lh_sort k 2))) /\
           ~(lh_arrow k a (lh_sort k 1) = lh_arrow k a (lh_sort k 2))`;
  lh_check "LH_CLOSED_OVERLAP" LH_CLOSED_OVERLAP
    `!k:num->A->bool. oc_sizes k
       ==> ?p q z w. p IN lh_class k 2 /\ q IN lh_class k 3 /\ ~(p = q) /\
                     z IN lh_el k p /\ z IN lh_el k q /\
                     w IN lh_el k p /\ ~(w IN lh_el k q)`;
  lh_check "LH_TWO_EMPTY_PRODUCTS" LH_TWO_EMPTY_PRODUCTS
    `!k:num->A->bool i j a t u x b.
       oc_sizes k /\ a IN lh_class k i /\ x IN lh_el k a /\
       t IN lh_class k j /\ u IN lh_class k j /\ ~(t = u) /\
       lh_el k t = {} /\ lh_el k u = {} /\ ~(t IN lh_truths k) /\ ~(u IN lh_truths k)
       ==> ~(lh_arrow k a t = lh_arrow k a u) /\
           lh_el k (lh_arrow k a t) = {} /\ lh_el k (lh_arrow k a u) = {} /\
           lh_pi k t b = lh_top k /\ lh_pi k u b = lh_top k`;;

let () =
  ignore(prove
   (`!k:num->A->bool. oc_sizes k
       ==> lh_pi k (lh_bot k) (\x. lh_sort k 1) = lh_top k /\
           lh_pi k (lh_bot k) (\x. lh_sort k 1) IN lh_class k 2`,
    SIMP_TAC[LH_PI; LH_EL_POINTS; LH_COLLAPSES; NOT_IN_EMPTY; LH_PRP; LH_TOP_CLASS]));
  ignore(prove
   (`!k:num->A->bool. oc_sizes k
       ==> ~(?f. lh_section k (lh_top k) (\x. lh_bot k) f)`,
    SIMP_TAC[LH_SECTION; LH_EL_POINTS; IN_SING; NOT_IN_EMPTY] THEN MESON_TAC[]));
  ignore(prove
   (`!k:num->A->bool. oc_sizes k
       ==> ~(lh_const k (lh_top k) (lh_bot k) = lh_star k) /\
           lh_app k (lh_const k (lh_top k) (lh_bot k)) (lh_star k) = lh_bot k`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:num->A->bool`; `0`; `lh_top (k:num->A->bool)`;
                  `lh_star (k:num->A->bool)`; `lh_bot (k:num->A->bool)`] LH_PROP_RETURN) THEN
    ASM_SIMP_TAC[LH_TOP_CLASS; LH_EL_POINTS; LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; IN_SING] THEN
    MESON_TAC[]));;
