(* ========================================================================= *)
(* The twist cost at finite lanes. The cost                                  *)
(* rh_reflection_mirror_twist_cost k p S Ns Is pm x of a nonzero two-page    *)
(* object x is the price of its twist by the list pm net of an independent   *)
(* diagonal on the controls with dimension the list length (0 at 0). The key *)
(* inequalities of the twist theorem of the ERH paper: restriction, one-page *)
(* factors, a linear bound in the lane count, invariance under a change of   *)
(* lanes, block additivity, list comparison and subadditivity                *)
(* (RH_REFLECTION_MIRROR_TWIST_COST_PAIR, grouping by relative permutation), *)
(* superadditivity in the lane count (RH_REFLECTION_MIRROR_TWIST_COST_ADD).  *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_twist_form.ml,                          *)
(* RH/rh_reflection_mirror_twist_tag_price.ml,                               *)
(* Tensor/rh_tensor_rate_basic.ml).                                          *)
(* - Coefficients are a ring k:A ring; the price is a log price              *)
(*   p:(real^2)layout#(idx->A)->real with                                    *)
(*   tr_schanuel_tensor_price_is_price k p (which includes field k).         *)
(* - A two-page object is x IN rh_tensor_rate_objs k                         *)
(*   (rh_reflection_mirror_pages S) (the site set convention of              *)
(*   Tensor/rh_tensor_rate_basic.ml); S is an explicit argument of the cost. *)
(*   Objects are canonical representatives, so the twist in the cost of x    *)
(*   is rh_reflection_mirror_twist_twist k S Ns Is pm x, of x itself. A raw  *)
(*   tensor on the pages is a raw pair U with                                *)
(*   tr_schanuel_tensor_price_raw k U and support in the page sites.         *)
(* - The lanes and the tags are finite sets Ns:N->bool (any type) and        *)
(*   Is:idx->bool (Is not empty where needed); the list is pm:idx->N->N      *)
(*   with pm i permutes Ns for i IN Is. The full list (all permutations of   *)
(*   the lanes) has the tag set rh_reflection_mirror_twist_perms Ns with     *)
(*   the decoding rh_reflection_mirror_twist_full Ns; the list of the block  *)
(*   permutations is rh_reflection_mirror_twist_blocks Ns Ms on the lanes    *)
(*   IMAGE INL Ns UNION IMAGE INR Ms and the tags ixprod of the two tag      *)
(*   sets; the lanes of RH_REFLECTION_MIRROR_TWIST_COST_ADD are the sets of  *)
(*   the numbers below m, n and m + n.                                       *)
(* - RH_REFLECTION_MIRROR_TWIST_COST_BOUND: the bound C is uniform in the    *)
(*   finite lane sets Ns of the type N (the theorem is polymorphic in N).    *)
(*   RH_REFLECTION_MIRROR_TWIST_COST_CONGR takes the change of lanes as      *)
(*   BIJ e Ns Ms.                                                            *)
(* - RH_REFLECTION_MIRROR_TWIST_COST_PAIR, _LIST_LE and _ADD rest on the     *)
(*   price lower bound of tagged families at the sites real^2,               *)
(*   RH_REFLECTION_MIRROR_TWIST_TAG_LOWER                                    *)
(*   (RH/rh_reflection_mirror_twist_tag_price.ml).                           *)
(* - RH_REFLECTION_MIRROR_TWIST_COST_RES_NE is an internal lemma. Other      *)
(*   auxiliary lemmas: RH_REFLECTION_MIRROR_TWIST_COST_TWIST_IN, _OBJ_PAGES, *)
(*   _RAW_OBJ, _SUPP_ONE, _PERMS, _BIJ_CARD, _SUM_PERMUTES.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_twist_form.ml";;
needs "RH/rh_reflection_mirror_twist_tag_price.ml";;
needs "RH/rh_reflection_mirror_routing.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cost.                                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_cost = new_definition
 `rh_reflection_mirror_twist_cost (k:A ring) (p:(real^2)layout#(idx->A)->real)
      (S:real^2->bool) (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
      (x:(real^2+real^2)layout#(idx->A)) =
    if x = tr_schanuel_tensor_price_obj_zero k then &0
    else p (rh_reflection_mirror_twist_twist k S Ns Is pm x) -
         rh_reflection_mirror_wid k p S * tr_tensor_bits Is`;;

let RH_REFLECTION_MIRROR_TWIST_COST_ZERO = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N).
        rh_reflection_mirror_twist_cost k p S Ns Is pm
          (tr_schanuel_tensor_price_obj_zero k) = &0`,
  REWRITE_TAC[rh_reflection_mirror_twist_cost]);;

let RH_REFLECTION_MIRROR_TWIST_COST_TWIST_IN = prove
 (`!(k:A ring) (S:real^2->bool) (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (U:(real^2+real^2)layout#(idx->A)).
        rh_reflection_mirror_twist_twist k S Ns Is pm U IN
        tr_schanuel_tensor_price_obj k`,
  REWRITE_TAC[rh_reflection_mirror_twist_twist; rh_reflection_mirror_twist_tag_obj] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw; RH_REFLECTION_MIRROR_TWIST_TAG_IN]);;

let RH_REFLECTION_MIRROR_TWIST_COST_OBJ_PAGES = prove
 (`!(k:A ring) (S:real^2->bool) (x:(real^2+real^2)layout#(idx->A)).
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> x IN tr_schanuel_tensor_price_obj k /\
            tr_schanuel_tensor_price_raw k x /\
            tr_schanuel_tensor_price_raw_obj k x = x /\
            tr_tensor_layout_supp (FST x) SUBSET rh_reflection_mirror_pages S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ]);;

let RH_REFLECTION_MIRROR_TWIST_COST_RAW_OBJ = prove
 (`!(k:A ring) (S:real^2->bool) (U:(real^2+real^2)layout#(idx->A)).
        tr_schanuel_tensor_price_raw k U /\
        tr_tensor_layout_supp (FST U) SUBSET rh_reflection_mirror_pages S /\
        ~(tr_schanuel_tensor_price_raw_obj k U = tr_schanuel_tensor_price_obj_zero k)
        ==> tr_schanuel_tensor_price_raw k (tr_schanuel_tensor_price_raw_obj k U) /\
            tr_tensor_layout_supp (FST (tr_schanuel_tensor_price_raw_obj k U)) SUBSET
              rh_reflection_mirror_pages S /\
            tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_obj k U) =
            tr_schanuel_tensor_price_raw_obj k U /\
            tr_schanuel_tensor_price_raw_obj k U IN
              rh_tensor_rate_objs k (rh_reflection_mirror_pages S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw_obj (k:A ring) (U:(real^2+real^2)layout#(idx->A)) IN
                tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ]);;

let RH_REFLECTION_MIRROR_TWIST_COST_EQ = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (U:(real^2+real^2)layout#(idx->A)).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        tr_schanuel_tensor_price_raw k U /\
        tr_tensor_layout_supp (FST U) SUBSET rh_reflection_mirror_pages S /\
        ~(tr_schanuel_tensor_price_raw_obj k U =
          tr_schanuel_tensor_price_obj_zero k)
        ==> rh_reflection_mirror_twist_cost k p S Ns Is pm
              (tr_schanuel_tensor_price_raw_obj k U) =
            p (rh_reflection_mirror_twist_twist k S Ns Is pm U) -
            rh_reflection_mirror_wid k p S * tr_tensor_bits Is`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_cost] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RES;
    RH_REFLECTION_MIRROR_TWIST_COST_TWIST_IN; RH_REFLECTION_MIRROR_TWIST_TWIST_RES;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      RH_REFLECTION_MIRROR_TWIST_COST_RAW_OBJ]);;

let RH_REFLECTION_MIRROR_TWIST_COST_SUPP_ONE = prove
 (`!(k:A ring) (s:S->bool).
     tr_tensor_layout_supp (FST (tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A)))
     SUBSET s`,
  REWRITE_TAC[tr_tensor_layout_supp; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT] THEN
  SET_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_COST_ONE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\ ~(Is = {}) /\
        (!i. i IN Is ==> pm i permutes Ns)
        ==> rh_reflection_mirror_twist_cost k p S Ns Is pm
              (tr_schanuel_tensor_price_obj_one k) = &0`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_OBJ;
    RH_REFLECTION_MIRROR_TWIST_COST_EQ; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW;
    RH_REFLECTION_MIRROR_TWIST_COST_SUPP_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO;
    RH_REFLECTION_MIRROR_TWIST_TWIST_ONE; TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL;
    rh_reflection_mirror_wid]);;

let RH_REFLECTION_MIRROR_TWIST_COST_RES_NE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (x:(real^2+real^2)layout#(idx->A)) y.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
        y IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
        tr_schanuel_tensor_price_obj_res k x y /\
        ~(y = tr_schanuel_tensor_price_obj_zero k)
        ==> rh_reflection_mirror_twist_cost k p S Ns Is pm y <=
            rh_reflection_mirror_twist_cost k p S Ns Is pm x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SUBGOAL_THEN `~(x = tr_schanuel_tensor_price_obj_zero (k:A ring):
                    (real^2+real^2)layout#(idx->A))` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE; RH_TENSOR_RATE_OBJS_OBJ];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_COST_OBJ_PAGES) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `y:(real^2+real^2)layout#(idx->A)`]
    RH_REFLECTION_MIRROR_TWIST_COST_OBJ_PAGES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_reflection_mirror_twist_cost] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RES; RH_REFLECTION_MIRROR_TWIST_COST_TWIST_IN;
    RH_REFLECTION_MIRROR_TWIST_TWIST_RES]);;

let RH_REFLECTION_MIRROR_TWIST_COST_NONNEG = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (x:(real^2+real^2)layout#(idx->A)).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\ ~(Is = {}) /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> &0 <= rh_reflection_mirror_twist_cost k p S Ns Is pm x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD; RH_REFLECTION_MIRROR_TWIST_COST_ZERO;
    RH_REFLECTION_MIRROR_TWIST_COST_ONE; RH_REFLECTION_MIRROR_TWIST_COST_RES_NE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO; RH_TENSOR_RATE_OBJS_CLAUSES;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ONE; RH_TENSOR_RATE_OBJS_OBJ]);;

let RH_REFLECTION_MIRROR_TWIST_COST_RES = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (x:(real^2+real^2)layout#(idx->A)) y.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\ ~(Is = {}) /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
        y IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
        tr_schanuel_tensor_price_obj_res k x y
        ==> rh_reflection_mirror_twist_cost k p S Ns Is pm y <=
            rh_reflection_mirror_twist_cost k p S Ns Is pm x`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_COST_ZERO; RH_REFLECTION_MIRROR_TWIST_COST_NONNEG;
    RH_REFLECTION_MIRROR_TWIST_COST_RES_NE]);;

let RH_REFLECTION_MIRROR_TWIST_COST_FACTOR = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (x:(real^2+real^2)layout#(idx->A)) (y:(real^2)layout#(idx->A))
    (f:real^2->real^2+real^2).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\ ~(Is = {}) /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
        y IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        (f = rh_reflection_mirror_page1 \/ f = rh_reflection_mirror_page2 S)
        ==> rh_reflection_mirror_twist_cost k p S Ns Is pm
              (tr_schanuel_tensor_price_obj_mul k x
                 (tr_schanuel_tensor_price_obj_map k f y)) =
            rh_reflection_mirror_twist_cost k p S Ns Is pm x +
            &(CARD Ns) * p y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_COST_OBJ_PAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP (ASSUME
    `(y:(real^2)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`)) THEN
  SUBGOAL_THEN `!z:real^2. f z IN rh_reflection_mirror_pages S` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[RH_REFLECTION_MIRROR_PAGES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_mul (k:A ring) x
      (tr_schanuel_tensor_price_obj_map k (f:real^2->real^2+real^2) y) =
    tr_schanuel_tensor_price_raw_obj k
      (tr_schanuel_tensor_price_raw_prod k x
         (tr_schanuel_tensor_price_raw_map f (y:(real^2)layout#(idx->A))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW;
      tr_schanuel_tensor_price_obj_map];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_REFLECTION_MIRROR_TWIST_COST_EQ o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; tr_schanuel_tensor_price_raw_map] THEN
      TRANS_TAC SUBSET_TRANS `tr_tensor_layout_supp (FST (x:(real^2+real^2)layout#(idx->A))) UNION
        tr_tensor_layout_supp (tr_tensor_layout_map (FST (y:(real^2)layout#(idx->A)))
        (f:real^2->real^2+real^2))` THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_SUPP_PROD; TR_TENSOR_LAYOUT_SUPP_MAP] THEN
      ASM SET_TAC[];
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW;
        tr_schanuel_tensor_price_obj_map; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_twist_twist (k:A ring) S (Ns:N->bool) Is pm
      (tr_schanuel_tensor_price_raw_prod k x
         (tr_schanuel_tensor_price_raw_map (f:real^2->real^2+real^2)
            (y:(real^2)layout#(idx->A)))) =
    tr_schanuel_tensor_price_obj_mul k (rh_reflection_mirror_twist_twist k S Ns Is pm x)
      (tr_schanuel_tensor_price_obj_pow k y (CARD Ns))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_TWIST_FACTOR1; RH_REFLECTION_MIRROR_TWIST_TWIST_FACTOR2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL; RH_REFLECTION_MIRROR_TWIST_COST_TWIST_IN;
    RH_REFLECTION_MIRROR_TWIST_TWIST_NE; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_POW;
    rh_reflection_mirror_twist_cost] THEN REAL_ARITH_TAC);;

let RH_REFLECTION_MIRROR_TWIST_COST_PERMS = prove
 (`!Ns:N->bool.
        FINITE Ns
        ==> FINITE (rh_reflection_mirror_twist_perms Ns) /\
            ~(rh_reflection_mirror_twist_perms Ns = {}) /\
            (!i. i IN rh_reflection_mirror_twist_perms Ns
                 ==> rh_reflection_mirror_twist_full Ns i permutes Ns)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_REFLECTION_MIRROR_TWIST_PERMS) THEN
  ASM_SMT_TAC[rh_reflection_mirror_twist_perms; IMAGE_EQ_EMPTY; MEMBER_NOT_EMPTY; PERMUTES_I]);;

let RH_REFLECTION_MIRROR_TWIST_COST_BOUND = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (x:(real^2+real^2)layout#(idx->A)).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> ?C. !Ns:N->bool.
                  FINITE Ns
                  ==> rh_reflection_mirror_twist_cost k p S Ns
                        (rh_reflection_mirror_twist_perms Ns)
                        (rh_reflection_mirror_twist_full Ns) x <=
                      &(CARD Ns) * C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):
                    (real^2+real^2)layout#(idx->A)` THENL
   [EXISTS_TAC `&0` THEN
    ASM_REWRITE_TAC[RH_REFLECTION_MIRROR_TWIST_COST_ZERO; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:(real^2+real^2)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    tr_schanuel_tensor_price_obj_supp k x SUBSET rh_reflection_mirror_pages S`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:(real^2+real^2)layout#(idx->A)) IN
                   rh_tensor_rate_objs k (rh_reflection_mirror_pages S)` THEN
    REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_SUPPLY_PAGES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(real^2)layout#(idx->A)`
    (X_CHOOSE_THEN `z:(real^2)layout#(idx->A)` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `y1 = tr_schanuel_tensor_price_obj_map (k:A ring) rh_reflection_mirror_page1
                     (y:(real^2)layout#(idx->A))` THEN
  SUBGOAL_THEN
   `(y1:(real^2+real^2)layout#(idx->A)) IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
    tr_schanuel_tensor_price_obj_mul k y1
      (tr_schanuel_tensor_price_obj_map k (rh_reflection_mirror_page2 S)
         (z:(real^2)layout#(idx->A))) IN
      rh_tensor_rate_objs k (rh_reflection_mirror_pages S)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!w:(real^2)layout#(idx->A) f.
        w IN tr_schanuel_tensor_price_obj k /\
        (!a. f a IN rh_reflection_mirror_pages S)
        ==> tr_schanuel_tensor_price_obj_map k f w IN
            rh_tensor_rate_objs k (rh_reflection_mirror_pages S)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[rh_tensor_rate_objs; IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
                   TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "y1" THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_CLAUSES; RH_REFLECTION_MIRROR_PAGES];
    ALL_TAC] THEN
  EXISTS_TAC `(p:(real^2)layout#(idx->A)->real) y + p z` THEN
  X_GEN_TAC `Ns:N->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_REFLECTION_MIRROR_TWIST_COST_PERMS) THEN
  TRANS_TAC REAL_LE_TRANS `rh_reflection_mirror_twist_cost (k:A ring) p S (Ns:N->bool)
    (rh_reflection_mirror_twist_perms Ns) (rh_reflection_mirror_twist_full Ns)
    (tr_schanuel_tensor_price_obj_mul k (y1:(real^2+real^2)layout#(idx->A))
    (tr_schanuel_tensor_price_obj_map k (rh_reflection_mirror_page2 S)
    (z:(real^2)layout#(idx->A))))` THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_COST_RES; RH_REFLECTION_MIRROR_TWIST_COST_FACTOR;
    RH_TENSOR_RATE_OBJS_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
    RH_REFLECTION_MIRROR_TWIST_COST_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE;
      RH_TENSOR_RATE_OBJS_OBJ; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Change of lanes and blocks.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_TWIST_COST_BIJ_CARD = prove
 (`!(e:N->M) Ns Ms. BIJ e Ns Ms /\ FINITE Ns ==> FINITE Ms /\ CARD Ns = CARD Ms`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Ms = IMAGE (e:N->M) Ns` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_IMAGE; CARD_IMAGE_INJ]);;

let RH_REFLECTION_MIRROR_TWIST_COST_CONGR = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (x:(real^2+real^2)layout#(idx->A)) (Ns:N->bool) (Ms:M->bool) (e:N->M).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ BIJ e Ns Ms /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> rh_reflection_mirror_twist_cost k p S Ns
              (rh_reflection_mirror_twist_perms Ns)
              (rh_reflection_mirror_twist_full Ns) x =
            rh_reflection_mirror_twist_cost k p S Ms
              (rh_reflection_mirror_twist_perms Ms)
              (rh_reflection_mirror_twist_full Ms) x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD;
    RH_REFLECTION_MIRROR_TWIST_COST_OBJ_PAGES; RH_REFLECTION_MIRROR_TWIST_COST_BIJ_CARD;
    rh_reflection_mirror_twist_cost; RH_REFLECTION_MIRROR_TWIST_TWIST_CONGR;
    RH_REFLECTION_MIRROR_TWIST_COST_PERMS; RH_REFLECTION_MIRROR_TWIST_PERMS; tr_tensor_bits]);;

let RH_REFLECTION_MIRROR_TWIST_COST_BLOCKS = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (x:(real^2+real^2)layout#(idx->A)) (Ns:N->bool) (Ms:M->bool).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Ms /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> rh_reflection_mirror_twist_cost k p S
              (IMAGE INL Ns UNION IMAGE INR Ms)
              (ixprod (rh_reflection_mirror_twist_perms Ns)
                      (rh_reflection_mirror_twist_perms Ms))
              (rh_reflection_mirror_twist_blocks Ns Ms) x =
            rh_reflection_mirror_twist_cost k p S Ns
              (rh_reflection_mirror_twist_perms Ns)
              (rh_reflection_mirror_twist_full Ns) x +
            rh_reflection_mirror_twist_cost k p S Ms
              (rh_reflection_mirror_twist_perms Ms)
              (rh_reflection_mirror_twist_full Ms) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):
                    (real^2+real^2)layout#(idx->A)` THEN
  ASM_REWRITE_TAC[RH_REFLECTION_MIRROR_TWIST_COST_ZERO; REAL_ADD_LID] THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_COST_OBJ_PAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_COST_PERMS) THEN
  MP_TAC(ISPEC `Ms:M->bool` RH_REFLECTION_MIRROR_TWIST_COST_PERMS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_cost; RH_REFLECTION_MIRROR_TWIST_TWIST_BLOCKS;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL; RH_REFLECTION_MIRROR_TWIST_COST_TWIST_IN;
    RH_REFLECTION_MIRROR_TWIST_TWIST_NE; TR_TENSOR_BITS_PROD] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Subadditivity, list comparison, superadditivity in the lane count.        *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_TWIST_COST_PAIR = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (x:(real^2+real^2)layout#(idx->A)) y.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\ ~(Is = {}) /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
        y IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> rh_reflection_mirror_twist_cost k p S Ns Is pm
              (tr_schanuel_tensor_price_obj_mul k x y) <=
            rh_reflection_mirror_twist_cost k p S Ns Is pm x +
            rh_reflection_mirror_twist_cost k p S Ns
              (rh_reflection_mirror_twist_perms Ns)
              (rh_reflection_mirror_twist_full Ns) y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_COST_PERMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:(real^2+real^2)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
                (y:(real^2+real^2)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RH_TENSOR_RATE_OBJS_OBJ]; ALL_TAC] THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):
                    (real^2+real^2)layout#(idx->A)` THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO; RH_REFLECTION_MIRROR_TWIST_COST_NONNEG];
    ALL_TAC] THEN
  ASM_CASES_TAC `y = tr_schanuel_tensor_price_obj_zero (k:A ring):
                    (real^2+real^2)layout#(idx->A)` THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO; RH_REFLECTION_MIRROR_TWIST_COST_ZERO;
     RH_REFLECTION_MIRROR_TWIST_COST_NONNEG];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_COST_OBJ_PAGES) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `y:(real^2+real^2)layout#(idx->A)`]
    RH_REFLECTION_MIRROR_TWIST_COST_OBJ_PAGES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw (k:A ring)
      (tr_schanuel_tensor_price_raw_prod k (x:(real^2+real^2)layout#(idx->A)) y) /\
    tr_tensor_layout_supp (FST (tr_schanuel_tensor_price_raw_prod k x y)) SUBSET
      rh_reflection_mirror_pages S /\
    ~(tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_prod k x y) =
      tr_schanuel_tensor_price_obj_zero k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW; tr_schanuel_tensor_price_raw_prod;
      TR_TENSOR_LAYOUT_SUPP_PROD; tr_schanuel_tensor_price_obj_mul;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_mul; RH_REFLECTION_MIRROR_TWIST_COST_EQ] THEN
  ASM_REWRITE_TAC[rh_reflection_mirror_twist_cost] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `Ns:N->bool`; `Is:idx->bool`;
                 `pm:idx->N->N`; `x:(real^2+real^2)layout#(idx->A)`;
                 `y:(real^2+real^2)layout#(idx->A)`] RH_REFLECTION_MIRROR_TWIST_TWIST_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(real^2)layout` (X_CHOOSE_THEN `t:idx->idx->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(real^2)layout#(idx->A)->real`; `S:real^2->bool`;
                 `\i:real^2. i`; `L:(real^2)layout`;
                 `rh_reflection_mirror_twist_perms (Ns:N->bool)`; `t:idx->idx->A`;
                 `(p:(real^2)layout#(idx->A)->real)
                    (rh_reflection_mirror_twist_twist k S (Ns:N->bool) Is pm
                       (tr_schanuel_tensor_price_raw_prod k
                          (x:(real^2+real^2)layout#(idx->A)) y))`]
    RH_REFLECTION_MIRROR_TWIST_TAG_LOWER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_TWIST_NE]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    try fst(dest_const(fst(strip_comb(rhs(concl th))))) =
        "rh_reflection_mirror_twist_tag_obj" with _ -> false)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE o
    rand o lhand o snd) THEN
  ASM_REWRITE_TAC[RH_REFLECTION_MIRROR_TWIST_COST_TWIST_IN; rh_reflection_mirror_wid] THEN
  REAL_ARITH_TAC);;

let RH_REFLECTION_MIRROR_TWIST_COST_LIST_LE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (x:(real^2+real^2)layout#(idx->A)).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ FINITE Is /\ ~(Is = {}) /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> rh_reflection_mirror_twist_cost k p S Ns Is pm x <=
            rh_reflection_mirror_twist_cost k p S Ns
              (rh_reflection_mirror_twist_perms Ns)
              (rh_reflection_mirror_twist_full Ns) x`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_COST_PAIR; RH_TENSOR_RATE_OBJS_CLAUSES;
    RH_REFLECTION_MIRROR_TWIST_COST_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
    RH_TENSOR_RATE_OBJS_OBJ]);;

let RH_REFLECTION_MIRROR_TWIST_COST_SUM_PERMUTES = prove
 (`!(f:N->N) (g:M->M) Ns Ms.
        f permutes Ns /\ g permutes Ms
        ==> rh_reflection_mirror_twist_sum_congr f g permutes
              (IMAGE INL Ns UNION IMAGE INR Ms)`,
  MATCH_ACCEPT_TAC RH_REFLECTION_MIRROR_TWIST_FORM_SUM_CONGR_PERMUTES);;

let RH_REFLECTION_MIRROR_TWIST_COST_ADD = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (x:(real^2+real^2)layout#(idx->A)) m n.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> rh_reflection_mirror_twist_cost k p S {i:num | i < m}
              (rh_reflection_mirror_twist_perms {i:num | i < m})
              (rh_reflection_mirror_twist_full {i:num | i < m}) x +
            rh_reflection_mirror_twist_cost k p S {i:num | i < n}
              (rh_reflection_mirror_twist_perms {i:num | i < n})
              (rh_reflection_mirror_twist_full {i:num | i < n}) x <=
            rh_reflection_mirror_twist_cost k p S {i:num | i < m + n}
              (rh_reflection_mirror_twist_perms {i:num | i < m + n})
              (rh_reflection_mirror_twist_full {i:num | i < m + n}) x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_REFLECTION_MIRROR_TWIST_COST_BLOCKS; FINITE_NUMSEG_LT] THEN
  ABBREV_TAC `Ls = IMAGE INL {i:num | i < m} UNION IMAGE INR {i:num | i < n}` THEN
  SUBGOAL_THEN `FINITE (Ls:num+num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Ls" THEN SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_reflection_mirror_twist_cost (k:A ring) p S (Ls:num+num->bool)
    (rh_reflection_mirror_twist_perms Ls) (rh_reflection_mirror_twist_full Ls) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_COST_LIST_LE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `{i:num | i < m}` RH_REFLECTION_MIRROR_TWIST_COST_PERMS) THEN
    MP_TAC(ISPEC `{i:num | i < n}` RH_REFLECTION_MIRROR_TWIST_COST_PERMS) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[rh_reflection_mirror_twist_blocks; TR_BASIC_IXPAIR;
      RH_REFLECTION_MIRROR_TWIST_COST_SUM_PERMUTES];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_COST_CONGR THEN
  EXISTS_TAC `\i:num. if i < m then (INL i):num+num else INR (i - m)` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN EXPAND_TAC "Ls" THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[]; ASM_SMT_TAC[]; ASM_SMT_TAC[];
    X_GEN_TAC `z:num+num` THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THENL
     [EXISTS_TAC `j:num` THEN ASM_SMT_TAC[]; EXISTS_TAC `m + j:num` THEN ASM_SMT_TAC[]]]);;
