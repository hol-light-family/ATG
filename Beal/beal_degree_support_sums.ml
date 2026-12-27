(* ========================================================================= *)
(* Library support of Beal/beal_degree_block.ml and                          *)
(* Beal/beal_degree_rear.ml: finite sums in the monoid of bodies: the sum    *)
(* of zero bodies, the interchange of two finite sums of bodies (needed by   *)
(* BEAL_DEG_SCENE_ORD_COPIES and BEAL_DEG_REAR_COST_RAW), the pullback of a  *)
(* sum of legs placed at sites, the sum over an index set of sums of legs    *)
(* placed at sites as the sum of the placed sums of legs                     *)
(* (BEAL_CONE_LEG_PLACE_SUM under the sum); and two facts on products in a   *)
(* ring: the product of powers of one element is the power with the sum of   *)
(* the exponents, and the quotient of two scalars times the denominator.     *)
(*                                                                           *)
(*   BEAL_DEG_SUMS_BODY_ZERO           sum over s of the zero body = zero    *)
(*   BEAL_DEG_SUMS_BODY_SWAP           sum_s sum_t f i j = sum_t sum_s f i j *)
(*   BEAL_DEG_SUMS_COMAP_AT_SITES      comap (sum_J (M j) at (a j)) f =      *)
(*                                     sum_J (comap (M j) f) at (a j)        *)
(*   BEAL_DEG_SUMS_AT_SITES_SWAP       sum_K sum_J (N k j) at (a j) =        *)
(*                                     sum_J (sum_K (N k j)) at (a j)        *)
(*   BEAL_DEG_SUMS_RING_PRODUCT_POW_NSUM   prod_s x^(f i) = x^(nsum s f)     *)
(*   BEAL_DEG_SUMS_FIELD_SCALE         (t / s) * (s * w) = t * w in a field  *)
(*                                                                           *)
(* Encoding: the index sets of the sums are finite sets of any type (the     *)
(* sums are beal_cone_body_sum of Beal/beal_cone_body.ml and                 *)
(* beal_cone_leg_sum of Beal/beal_degree_power_a.ml).                        *)
(* Inputs: Beal/beal_cone_limit.ml (BEAL_CONE_LIMIT_SUM_BODY; through it     *)
(* BEAL_CONE_BACK_SUM_ADD of Beal/beal_cone_back.ml, bodies, legs placed at  *)
(* sites, the price), Beal/beal_degree_leg_sum.ml (BEAL_CONE_LEG_PLACE_SUM). *)
(* Used in Beal/beal_degree_block.ml (BEAL_DEG_SCENE_ORD_COPIES,             *)
(* BEAL_DEG_BLOCK_SCALE), Beal/beal_degree_rear.ml                           *)
(* (BEAL_DEG_REAR_COST_RAW).                                                 *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_limit.ml";;
needs "Beal/beal_degree_leg_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite sums of bodies.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The sum of zero bodies                                                   *)
let BEAL_DEG_SUMS_BODY_ZERO = prove
 (`!(L:beal_pm) X (s:P->bool).
        beal_cone_price_model L /\ FINITE s
        ==> beal_cone_body_sum L X s (\j. beal_cone_body_zero L X) =
            beal_cone_body_zero L X`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:P->bool`,`s:P->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_SUM_CLAUSES; BEAL_CONE_BODY_ZERO;
    BEAL_CONE_BODY_ADD_LZERO]);;

(* The interchange of two finite sums of bodies                              *)
let BEAL_DEG_SUMS_BODY_SWAP = prove
 (`!(L:beal_pm) X (s:P->bool) (t:Q->bool) f.
        beal_cone_price_model L /\ FINITE s /\ FINITE t /\
        (!i j. i IN s /\ j IN t ==> beal_cone_body L X (f i j))
        ==> beal_cone_body_sum L X s (\i. beal_cone_body_sum L X t (\j. f i j)) =
            beal_cone_body_sum L X t (\j. beal_cone_body_sum L X s (\i. f i j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p ==> q ==> r <=> q ==> p ==> r`] THEN DISCH_TAC THEN
  SPEC_TAC(`s:P->bool`,`s:P->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES; BEAL_DEG_SUMS_BODY_ZERO];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `s:P->bool`;
                 `\i:P. beal_cone_body_sum (L:beal_pm) X (t:Q->bool)
                          (\j. f i j)`; `x:P`]
    (CONJUNCT2 BEAL_CONE_BODY_SUM_CLAUSES)) THEN
  ASM_SIMP_TAC[BEAL_CONE_LIMIT_SUM_BODY] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN ANTS_TAC THENL
   [ASM_MESON_TAC[IN_INSERT]; DISCH_THEN SUBST1_TAC]) THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_BACK_SUM_ADD; BEAL_CONE_LIMIT_SUM_BODY;
    IN_INSERT] THEN
  ASM_SMT_TAC[BEAL_CONE_PRICE_SUM_CONGR; BEAL_CONE_BODY_SUM_CLAUSES]);;

(* The pullback of a sum of legs placed at sites (BEAL_CONE_BODY_COMAP_SUM   *)
(* and BEAL_CONE_LEG_COMAP_AT_SITE under the sum)                            *)
let BEAL_DEG_SUMS_COMAP_AT_SITES = prove
 (`!(L:beal_pm) X Y (J:M->bool) M a f.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> beal_cone_leg L X (M j)) /\
        (!y. y IN Y ==> f y IN X)
        ==> beal_cone_body_comap L X Y
              (beal_cone_body_sum L X J
                 (\j. beal_cone_leg_at_site L X (M j) (a j))) f =
            beal_cone_body_sum L Y J
              (\j. beal_cone_leg_at_site L Y
                     (beal_cone_leg_comap L Y (M j) f) (a j))`,
  ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_SUM; BEAL_CONE_LEG_AT_SITE;
    BEAL_CONE_PRICE_SUM_CONGR; BEAL_CONE_LEG_COMAP_AT_SITE]);;

(* A double sum of legs placed at sites: the inner index moves into the leg  *)
(* (BEAL_DEG_SUMS_BODY_SWAP and BEAL_CONE_LEG_PLACE_SUM under the sum)       *)
let BEAL_DEG_SUMS_AT_SITES_SWAP = prove
 (`!(L:beal_pm) X (K:P->bool) (J:M->bool) N a.
        beal_cone_price_model L /\ FINITE K /\ FINITE J /\
        (!k j. k IN K /\ j IN J ==> beal_cone_leg L X (N k j))
        ==> beal_cone_body_sum L X K
              (\k. beal_cone_body_sum L X J
                     (\j. beal_cone_leg_at_site L X (N k j) (a j))) =
            beal_cone_body_sum L X J
              (\j. beal_cone_leg_at_site L X
                     (beal_cone_leg_sum L X K (\k. N k j)) (a j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_DEG_SUMS_BODY_SWAP; BEAL_CONE_LEG_AT_SITE] THEN
  ASM_SMT_TAC[BEAL_CONE_PRICE_SUM_CONGR; BEAL_CONE_LEG_PLACE_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Products in a ring.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_SUMS_RING_PRODUCT_POW_NSUM = prove
 (`!(r:A ring) x (f:B->num) s.
        FINITE s /\ x IN ring_carrier r
        ==> ring_product r s (\i. ring_pow r x (f i)) =
            ring_pow r x (nsum s f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  ONCE_REWRITE_TAC[TAUT `p ==> q ==> r <=> q ==> p ==> r`] THEN DISCH_TAC THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; RING_POW; RING_POW_ADD;
               ring_pow]);;

(* The quotient of two scalars times the denominator, in a field            *)
let BEAL_DEG_SUMS_FIELD_SCALE = prove
 (`!(r:A ring) t s w.
        field r /\ t IN ring_carrier r /\ s IN ring_carrier r /\
        w IN ring_carrier r /\ ~(s = ring_0 r)
        ==> ring_mul r (ring_mul r t (ring_inv r s)) (ring_mul r s w) =
            ring_mul r t w`,
  FIELD_TAC);;

type_invention_error := false;;
