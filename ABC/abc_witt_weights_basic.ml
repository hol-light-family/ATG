(* ========================================================================= *)
(* The calculus of the weighted support predicates abc_witt_deg,             *)
(* abc_witt_low, abc_witt_high and abc_witt_homog: closure under the ring    *)
(* operations, sums, products and powers, constants, variables and           *)
(* monomials, coefficient vanishing, weight arithmetic (adding, scaling and  *)
(* subtracting weights), the comparisons between the four predicates and     *)
(* ordinary total degrees.                                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_weight.ml and                                 *)
(*   ABC/abc_witt_weights_support.ml. The lemmas whose proof adds weights    *)
(*   of multi-indices (products, powers, the lemmas _ADD_WEIGHT,             *)
(*   _SUB_WEIGHT) assume ring_polynomial r f, which gives the finiteness of  *)
(*   the supports.                                                           *)
(* - Weights as functions: w + v is (\i. w i + v i), c . w is                *)
(*   (\i. c times w i), w - v is (\i. w i - v i), the constant weight 1 is   *)
(*   (\i. &1). Powers are poly_pow r f n, finite products are                *)
(*   ring_product (poly_ring r s) t f (FINITE t, factors in the carrier),    *)
(*   the constant coefficient of f is f monomial_1, the total degree is      *)
(*   poly_deg r.                                                             *)
(* - The lemmas _C_MUL and _MAP as in ABC/abc_witt_weights_support.ml        *)
(*   (multiplication by poly_const r a, composition with a ring              *)
(*   homomorphism).                                                          *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 68 of the 107 theorems of this file are kept. *)

type_invention_error := false;;
needs "ABC/abc_witt_weights_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_WITT_ON_SUPP_MONO_PRED = prove
 (`!(r:A ring) P Q (f:(V->num)->A).
        (!m. P m ==> Q m) /\ abc_witt_on_supp r P f
        ==> abc_witt_on_supp r Q f`,
  REWRITE_TAC[abc_witt_on_supp] THEN MESON_TAC[]);;

let ABC_WITT_ON_SUPP_FINITE = prove
 (`!(r:A ring) P (f:(V->num)->A).
        ring_polynomial r f /\ abc_witt_on_supp r P f
        ==> abc_witt_on_supp r (\m. FINITE(monomial_vars m) /\ P m) f`,
  ASM_SMT_TAC[ring_polynomial; ring_powerseries; abc_witt_on_supp; INFINITE]);;

let ABC_WITT_ON_SUPP_CONJ = prove
 (`!(r:A ring) P Q (f:(V->num)->A).
        abc_witt_on_supp r P f /\ abc_witt_on_supp r Q f
        ==> abc_witt_on_supp r (\m. P m /\ Q m) f`,
  REWRITE_TAC[abc_witt_on_supp] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* abc_witt_deg: weight at most d.                                           *)
(* ------------------------------------------------------------------------- *)

let ABC_WITT_DEG_ZERO = prove
 (`!(r:A ring) (w:V->real) d. abc_witt_deg r w d (poly_0 r)`,
  REWRITE_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_ZERO]);;
let ABC_WITT_DEG_ADD = prove
 (`!(r:A ring) (w:V->real) d f g.
        abc_witt_deg r w d f /\ abc_witt_deg r w d g ==> abc_witt_deg r w d (poly_add r f g)`,
  REWRITE_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_ADD]);;
let ABC_WITT_DEG_NEG = prove
 (`!(r:A ring) (w:V->real) d f.
        abc_witt_deg r w d f ==> abc_witt_deg r w d (poly_neg r f)`,
  REWRITE_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_NEG]);;
let ABC_WITT_DEG_SUB = prove
 (`!(r:A ring) (w:V->real) d f g.
        abc_witt_deg r w d f /\ abc_witt_deg r w d g ==> abc_witt_deg r w d (poly_sub r f g)`,
  REWRITE_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_SUB]);;
let ABC_WITT_DEG_SUM = prove
 (`!(r:A ring) (w:V->real) d (s:V->bool) (t:K->bool) f.
        FINITE t /\
        (!i. i IN t ==> f i IN ring_carrier(poly_ring r s) /\ abc_witt_deg r w d (f i))
        ==> abc_witt_deg r w d (ring_sum (poly_ring r s) t f)`,
  REWRITE_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_SUM]);;

let ABC_WITT_DEG_C_MUL = prove
 (`!(r:A ring) (w:V->real) d f a.
        a IN ring_carrier r /\ ring_polynomial r f /\ abc_witt_deg r w d f
        ==> abc_witt_deg r w d (poly_mul r (poly_const r a) f)`,
  REWRITE_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_C_MUL]);;
let ABC_WITT_DEG_MAP = prove
 (`!(r:A ring) (r':B ring) (w:V->real) d f h.
        ring_homomorphism(r,r') h /\ abc_witt_deg r w d f ==> abc_witt_deg r' w d (h o f)`,
  REWRITE_TAC[abc_witt_deg] THEN MESON_TAC[ABC_WITT_ON_SUPP_MAP]);;
let ABC_WITT_DEG_KEEP = prove
 (`!(r:A ring) (w:V->real) d f Q.
        abc_witt_deg r w d f ==> abc_witt_deg r w d (abc_witt_keep r Q f)`,
  REWRITE_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_KEEP_OF]);;
let ABC_WITT_DEG_MONOMIAL = prove
 (`!(r:A ring) (w:V->real) d (m:V->num) a.
        abc_witt_weight w m <= d ==> abc_witt_deg r w d (tr_mv_polynomial_monomial r m a)`,
  ASM_SMT_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_MONOMIAL]);;
let ABC_WITT_DEG_C = prove
 (`!(r:A ring) (w:V->real) d a.
        &0 <= d ==> abc_witt_deg r w d (poly_const r a:(V->num)->A)`,
  ASM_SMT_TAC[abc_witt_deg; abc_witt_on_supp; poly_const; ABC_WITT_WEIGHT_MONOMIAL_1]);;
let ABC_WITT_DEG_ONE = prove
 (`!(r:A ring) (w:V->real) d.
        &0 <= d ==> abc_witt_deg r w d (poly_1 r:(V->num)->A)`,
  REWRITE_TAC[poly_1; ABC_WITT_DEG_C]);;
let ABC_WITT_DEG_X = prove
 (`!(r:A ring) (w:V->real) d i.
        w i <= d ==> abc_witt_deg r w d (poly_var r i)`,
  ASM_SMT_TAC[abc_witt_deg; abc_witt_on_supp; poly_var; ABC_WITT_WEIGHT_MONOMIAL_VAR]);;
let ABC_WITT_DEG_COEFF_EQ_ZERO = prove
 (`!(r:A ring) (w:V->real) d f m.
        abc_witt_deg r w d f /\ d < abc_witt_weight w m ==> f m = ring_0 r`,
  REWRITE_TAC[abc_witt_deg; abc_witt_on_supp] THEN MESON_TAC[REAL_NOT_LE; REAL_NOT_LT]);;

let ABC_WITT_DEG_MUL = prove
 (`!(r:A ring) (w:V->real) d e f g.
        ring_polynomial r f /\ ring_polynomial r g /\
        abc_witt_deg r w d f /\ abc_witt_deg r w e g
        ==> abc_witt_deg r w (d + e) (poly_mul r f g)`,
  ASM_SMT_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_MUL; ABC_WITT_ON_SUPP_FINITE;
    ABC_WITT_WEIGHT_MONOMIAL_MUL]);;
let ABC_WITT_DEG_ADD_WEIGHT = prove
 (`!(r:A ring) (w:V->real) v d e f.
        ring_polynomial r f /\ abc_witt_deg r w d f /\ abc_witt_deg r v e f
        ==> abc_witt_deg r (\i. w i + v i) (d + e) f`,
  REWRITE_TAC[abc_witt_deg] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_WITT_ON_SUPP_MONO_PRED THEN
  EXISTS_TAC `\m:V->num. FINITE(monomial_vars m) /\
                         abc_witt_weight w m <= d /\ abc_witt_weight v m <= e` THEN
  ASM_SMT_TAC[ABC_WITT_WEIGHT_ADD; ABC_WITT_ON_SUPP_FINITE; ABC_WITT_ON_SUPP_CONJ]);;
let ABC_WITT_DEG_SCALED = prove
 (`!(r:A ring) (w:V->real) d f c.
        abc_witt_deg r w d f /\ &0 <= c ==> abc_witt_deg r (\i. c * w i) (c * d) f`,
  ASM_SMT_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_MONO_PRED; ABC_WITT_WEIGHT_SMUL; REAL_LE_LMUL]);;
let ABC_WITT_DEG_POW = prove
 (`!(r:A ring) (w:V->real) d f n.
        ring_polynomial r f /\ abc_witt_deg r w d f
        ==> abc_witt_deg r w (&n * d) (poly_pow r f n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[POLY_POW; ABC_WITT_DEG_ONE; ABC_WITT_DEG_MUL; RING_POLYNOMIAL_POW]);;
let ABC_WITT_DEG_PROD = prove
 (`!(r:A ring) (w:V->real) (s:V->bool) (t:K->bool) f c.
        FINITE t /\
        (!i. i IN t ==> f i IN ring_carrier(poly_ring r s) /\ abc_witt_deg r w (c i) (f i))
        ==> abc_witt_deg r w (sum t c) (ring_product (poly_ring r s) t f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; SUM_CLAUSES] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_RING_CLAUSES; ABC_WITT_DEG_ONE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT] THEN
  ASM_SMT_TAC[POLY_RING_CLAUSES; ABC_WITT_DEG_MUL; POLY_RING_IMP_POLYNOMIAL; RING_PRODUCT]);;
let ABC_WITT_DEG_MONO = prove
 (`!(r:A ring) (w:V->real) d e f.
        abc_witt_deg r w d f /\ d <= e ==> abc_witt_deg r w e f`,
  ASM_SMT_TAC[abc_witt_deg; ABC_WITT_ON_SUPP_MONO_PRED]);;

(* ------------------------------------------------------------------------- *)
(* abc_witt_low: weight at least d.                                          *)
(* ------------------------------------------------------------------------- *)

(* A lower bound is a degree bound for the negated weight.                   *)
let ABC_WITT_LOW_IFF_DEG_NEG = prove
 (`!(r:A ring) (w:V->real) d f.
        abc_witt_low r w d f <=> abc_witt_deg r (\i. --(w i)) (--d) f`,
  REWRITE_TAC[abc_witt_low; abc_witt_deg; abc_witt_weight; REAL_MUL_RNEG; SUM_NEG;
    REAL_LE_NEG2]);;
let ABC_WITT_LOW_ZERO = prove
 (`!(r:A ring) (w:V->real) d. abc_witt_low r w d (poly_0 r)`,
  REWRITE_TAC[abc_witt_low; ABC_WITT_ON_SUPP_ZERO]);;

let ABC_WITT_LOW_SUB = prove
 (`!(r:A ring) (w:V->real) d f g.
        abc_witt_low r w d f /\ abc_witt_low r w d g ==> abc_witt_low r w d (poly_sub r f g)`,
  REWRITE_TAC[abc_witt_low; ABC_WITT_ON_SUPP_SUB]);;
let ABC_WITT_LOW_SUM = prove
 (`!(r:A ring) (w:V->real) d (s:V->bool) (t:K->bool) f.
        FINITE t /\
        (!i. i IN t ==> f i IN ring_carrier(poly_ring r s) /\ abc_witt_low r w d (f i))
        ==> abc_witt_low r w d (ring_sum (poly_ring r s) t f)`,
  REWRITE_TAC[abc_witt_low; ABC_WITT_ON_SUPP_SUM]);;

let ABC_WITT_LOW_MONOMIAL = prove
 (`!(r:A ring) (w:V->real) d (m:V->num) a.
        d <= abc_witt_weight w m ==> abc_witt_low r w d (tr_mv_polynomial_monomial r m a)`,
  ASM_SMT_TAC[abc_witt_low; ABC_WITT_ON_SUPP_MONOMIAL]);;
let ABC_WITT_LOW_C = prove
 (`!(r:A ring) (w:V->real) d a.
        d <= &0 ==> abc_witt_low r w d (poly_const r a:(V->num)->A)`,
  SIMP_TAC[ABC_WITT_LOW_IFF_DEG_NEG; ABC_WITT_DEG_C; REAL_NEG_GE0]);;
let ABC_WITT_LOW_ONE = prove
 (`!(r:A ring) (w:V->real) d.
        d <= &0 ==> abc_witt_low r w d (poly_1 r:(V->num)->A)`,
  REWRITE_TAC[poly_1; ABC_WITT_LOW_C]);;
let ABC_WITT_LOW_X = prove
 (`!(r:A ring) (w:V->real) d i.
        d <= w i ==> abc_witt_low r w d (poly_var r i)`,
  SIMP_TAC[ABC_WITT_LOW_IFF_DEG_NEG; ABC_WITT_DEG_X; REAL_LE_NEG2]);;
let ABC_WITT_LOW_COEFF_EQ_ZERO = prove
 (`!(r:A ring) (w:V->real) d f m.
        abc_witt_low r w d f /\ abc_witt_weight w m < d ==> f m = ring_0 r`,
  REWRITE_TAC[abc_witt_low; abc_witt_on_supp] THEN MESON_TAC[REAL_NOT_LE; REAL_NOT_LT]);;
let ABC_WITT_LOW_CONSTANT_COEFF_EQ_ZERO = prove
 (`!(r:A ring) (w:V->real) d f.
        abc_witt_low r w d f /\ &0 < d ==> f monomial_1 = ring_0 r`,
  ASM_SMT_TAC[ABC_WITT_LOW_COEFF_EQ_ZERO; ABC_WITT_WEIGHT_MONOMIAL_1]);;
let ABC_WITT_LOW_MUL = prove
 (`!(r:A ring) (w:V->real) d e f g.
        ring_polynomial r f /\ ring_polynomial r g /\
        abc_witt_low r w d f /\ abc_witt_low r w e g
        ==> abc_witt_low r w (d + e) (poly_mul r f g)`,
  REWRITE_TAC[ABC_WITT_LOW_IFF_DEG_NEG; REAL_NEG_ADD; ABC_WITT_DEG_MUL]);;
let ABC_WITT_LOW_ADD_WEIGHT = prove
 (`!(r:A ring) (w:V->real) v d e f.
        ring_polynomial r f /\ abc_witt_low r w d f /\ abc_witt_low r v e f
        ==> abc_witt_low r (\i. w i + v i) (d + e) f`,
  REWRITE_TAC[ABC_WITT_LOW_IFF_DEG_NEG; REAL_NEG_ADD; ABC_WITT_DEG_ADD_WEIGHT]);;
let ABC_WITT_LOW_SCALED = prove
 (`!(r:A ring) (w:V->real) d f c.
        abc_witt_low r w d f /\ &0 <= c ==> abc_witt_low r (\i. c * w i) (c * d) f`,
  REWRITE_TAC[ABC_WITT_LOW_IFF_DEG_NEG; GSYM REAL_MUL_RNEG; ABC_WITT_DEG_SCALED]);;
let ABC_WITT_LOW_POW = prove
 (`!(r:A ring) (w:V->real) d f n.
        ring_polynomial r f /\ abc_witt_low r w d f
        ==> abc_witt_low r w (&n * d) (poly_pow r f n)`,
  REWRITE_TAC[ABC_WITT_LOW_IFF_DEG_NEG; GSYM REAL_MUL_RNEG; ABC_WITT_DEG_POW]);;
let ABC_WITT_LOW_PROD = prove
 (`!(r:A ring) (w:V->real) (s:V->bool) (t:K->bool) f c.
        FINITE t /\
        (!i. i IN t ==> f i IN ring_carrier(poly_ring r s) /\ abc_witt_low r w (c i) (f i))
        ==> abc_witt_low r w (sum t c) (ring_product (poly_ring r s) t f)`,
  REWRITE_TAC[ABC_WITT_LOW_IFF_DEG_NEG; GSYM SUM_NEG; ABC_WITT_DEG_PROD]);;
let ABC_WITT_LOW_MONO = prove
 (`!(r:A ring) (w:V->real) d e f.
        abc_witt_low r w d f /\ e <= d ==> abc_witt_low r w e f`,
  REWRITE_TAC[ABC_WITT_LOW_IFF_DEG_NEG] THEN MESON_TAC[ABC_WITT_DEG_MONO; REAL_LE_NEG2]);;

(* ------------------------------------------------------------------------- *)
(* abc_witt_high: weight above d.                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_WITT_HIGH_ZERO = prove
 (`!(r:A ring) (w:V->real) d. abc_witt_high r w d (poly_0 r)`,
  REWRITE_TAC[abc_witt_high; ABC_WITT_ON_SUPP_ZERO]);;

let ABC_WITT_HIGH_SUM = prove
 (`!(r:A ring) (w:V->real) d (s:V->bool) (t:K->bool) f.
        FINITE t /\
        (!i. i IN t ==> f i IN ring_carrier(poly_ring r s) /\ abc_witt_high r w d (f i))
        ==> abc_witt_high r w d (ring_sum (poly_ring r s) t f)`,
  REWRITE_TAC[abc_witt_high; ABC_WITT_ON_SUPP_SUM]);;

let ABC_WITT_HIGH_COEFF_EQ_ZERO = prove
 (`!(r:A ring) (w:V->real) d f m.
        abc_witt_high r w d f /\ abc_witt_weight w m <= d ==> f m = ring_0 r`,
  REWRITE_TAC[abc_witt_high; abc_witt_on_supp] THEN MESON_TAC[REAL_NOT_LE; REAL_NOT_LT]);;

(* ------------------------------------------------------------------------- *)
(* abc_witt_homog: weight exactly d.                                         *)
(* ------------------------------------------------------------------------- *)

let ABC_WITT_HOMOG_DEG = prove
 (`!(r:A ring) (w:V->real) d f.
        abc_witt_homog r w d f ==> abc_witt_deg r w d f`,
  ASM_SIMP_TAC[abc_witt_homog; abc_witt_deg; abc_witt_on_supp; REAL_LE_REFL]);;
let ABC_WITT_HOMOG_LOW = prove
 (`!(r:A ring) (w:V->real) d f.
        abc_witt_homog r w d f ==> abc_witt_low r w d f`,
  ASM_SIMP_TAC[abc_witt_homog; abc_witt_low; abc_witt_on_supp; REAL_LE_REFL]);;
let ABC_WITT_HOMOG_OF = prove
 (`!(r:A ring) (w:V->real) d f.
        abc_witt_deg r w d f /\ abc_witt_low r w d f
        ==> abc_witt_homog r w d f`,
  REWRITE_TAC[abc_witt_homog; abc_witt_low; abc_witt_deg; abc_witt_on_supp] THEN
  MESON_TAC[REAL_LE_ANTISYM]);;
let ABC_WITT_HOMOG_ZERO = prove
 (`!(r:A ring) (w:V->real) d. abc_witt_homog r w d (poly_0 r)`,
  REWRITE_TAC[abc_witt_homog; ABC_WITT_ON_SUPP_ZERO]);;
let ABC_WITT_HOMOG_ADD = prove
 (`!(r:A ring) (w:V->real) d f g.
        abc_witt_homog r w d f /\ abc_witt_homog r w d g ==> abc_witt_homog r w d (poly_add r f g)`,
  REWRITE_TAC[abc_witt_homog; ABC_WITT_ON_SUPP_ADD]);;

let ABC_WITT_HOMOG_SUB = prove
 (`!(r:A ring) (w:V->real) d f g.
        abc_witt_homog r w d f /\ abc_witt_homog r w d g ==> abc_witt_homog r w d (poly_sub r f g)`,
  REWRITE_TAC[abc_witt_homog; ABC_WITT_ON_SUPP_SUB]);;
let ABC_WITT_HOMOG_SUM = prove
 (`!(r:A ring) (w:V->real) d (s:V->bool) (t:K->bool) f.
        FINITE t /\
        (!i. i IN t ==> f i IN ring_carrier(poly_ring r s) /\ abc_witt_homog r w d (f i))
        ==> abc_witt_homog r w d (ring_sum (poly_ring r s) t f)`,
  REWRITE_TAC[abc_witt_homog; ABC_WITT_ON_SUPP_SUM]);;

let ABC_WITT_HOMOG_C_MUL = prove
 (`!(r:A ring) (w:V->real) d f a.
        a IN ring_carrier r /\ ring_polynomial r f /\ abc_witt_homog r w d f
        ==> abc_witt_homog r w d (poly_mul r (poly_const r a) f)`,
  REWRITE_TAC[abc_witt_homog; ABC_WITT_ON_SUPP_C_MUL]);;

let ABC_WITT_HOMOG_MONOMIAL = prove
 (`!(r:A ring) (w:V->real) d (m:V->num) a.
        abc_witt_weight w m = d ==> abc_witt_homog r w d (tr_mv_polynomial_monomial r m a)`,
  ASM_SMT_TAC[abc_witt_homog; ABC_WITT_ON_SUPP_MONOMIAL]);;
let ABC_WITT_HOMOG_C = prove
 (`!(r:A ring) (w:V->real) d a.
        &0 = d ==> abc_witt_homog r w d (poly_const r a:(V->num)->A)`,
  ASM_SMT_TAC[abc_witt_homog; abc_witt_on_supp; poly_const; ABC_WITT_WEIGHT_MONOMIAL_1]);;

let ABC_WITT_HOMOG_X = prove
 (`!(r:A ring) (w:V->real) d i.
        w i = d ==> abc_witt_homog r w d (poly_var r i)`,
  ASM_SMT_TAC[abc_witt_homog; abc_witt_on_supp; poly_var; ABC_WITT_WEIGHT_MONOMIAL_VAR]);;
let ABC_WITT_HOMOG_COEFF_EQ_ZERO = prove
 (`!(r:A ring) (w:V->real) d f m.
        abc_witt_homog r w d f /\ ~(abc_witt_weight w m = d) ==> f m = ring_0 r`,
  REWRITE_TAC[abc_witt_homog; abc_witt_on_supp] THEN MESON_TAC[REAL_NOT_LE; REAL_NOT_LT]);;

let ABC_WITT_HOMOG_MUL = prove
 (`!(r:A ring) (w:V->real) d e f g.
        ring_polynomial r f /\ ring_polynomial r g /\
        abc_witt_homog r w d f /\ abc_witt_homog r w e g
        ==> abc_witt_homog r w (d + e) (poly_mul r f g)`,
  SMT_TAC[ABC_WITT_HOMOG_OF; ABC_WITT_HOMOG_DEG; ABC_WITT_HOMOG_LOW; ABC_WITT_DEG_MUL;
          ABC_WITT_LOW_MUL]);;
let ABC_WITT_HOMOG_ADD_WEIGHT = prove
 (`!(r:A ring) (w:V->real) v d e f.
        ring_polynomial r f /\ abc_witt_homog r w d f /\ abc_witt_homog r v e f
        ==> abc_witt_homog r (\i. w i + v i) (d + e) f`,
  SMT_TAC[ABC_WITT_HOMOG_OF; ABC_WITT_HOMOG_DEG; ABC_WITT_HOMOG_LOW;
          ABC_WITT_DEG_ADD_WEIGHT; ABC_WITT_LOW_ADD_WEIGHT]);;
let ABC_WITT_HOMOG_SCALED = prove
 (`!(r:A ring) (w:V->real) d f c.
        abc_witt_homog r w d f ==> abc_witt_homog r (\i. c * w i) (c * d) f`,
  ASM_SMT_TAC[abc_witt_homog; ABC_WITT_ON_SUPP_MONO_PRED; ABC_WITT_WEIGHT_SMUL]);;
let ABC_WITT_HOMOG_POW = prove
 (`!(r:A ring) (w:V->real) d f n.
        ring_polynomial r f /\ abc_witt_homog r w d f
        ==> abc_witt_homog r w (&n * d) (poly_pow r f n)`,
  SMT_TAC[ABC_WITT_HOMOG_OF; ABC_WITT_HOMOG_DEG; ABC_WITT_HOMOG_LOW; ABC_WITT_DEG_POW;
          ABC_WITT_LOW_POW]);;
let ABC_WITT_HOMOG_PROD = prove
 (`!(r:A ring) (w:V->real) (s:V->bool) (t:K->bool) f c.
        FINITE t /\
        (!i. i IN t ==> f i IN ring_carrier(poly_ring r s) /\ abc_witt_homog r w (c i) (f i))
        ==> abc_witt_homog r w (sum t c) (ring_product (poly_ring r s) t f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_HOMOG_OF THEN ASM_SIMP_TAC[ABC_WITT_DEG_PROD;
    ABC_WITT_HOMOG_DEG; ABC_WITT_LOW_PROD; ABC_WITT_HOMOG_LOW]);;

let ABC_WITT_LOW_HIGH = prove
 (`!(r:A ring) (w:V->real) d e f.
        abc_witt_low r w d f /\ e < d ==> abc_witt_high r w e f`,
  REWRITE_TAC[abc_witt_high; abc_witt_low; abc_witt_on_supp] THEN
  MESON_TAC[REAL_LTE_TRANS]);;
let ABC_WITT_HIGH_EQ_ZERO = prove
 (`!(r:A ring) (w:V->real) d f.
        abc_witt_high r w d f /\ abc_witt_deg r w d f ==> f = poly_0 r`,
  ASM_SMT_TAC[abc_witt_high; abc_witt_deg; abc_witt_on_supp; FUN_EQ_THM;
    TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY]);;
let ABC_WITT_LOW_ANY = prove
 (`!(r:A ring) (w:V->real) (f:(V->num)->A).
        (!i. &0 <= w i) ==> abc_witt_low r w (&0) f`,
  SIMP_TAC[abc_witt_low; abc_witt_on_supp; ABC_WITT_WEIGHT_NONNEG]);;
let ABC_WITT_HIGH_MUL_LOW = prove
 (`!(r:A ring) (w:V->real) d e f g.
        ring_polynomial r f /\ ring_polynomial r g /\
        abc_witt_high r w d f /\ abc_witt_low r w e g
        ==> abc_witt_high r w (d + e) (poly_mul r f g)`,
  ASM_SMT_TAC[abc_witt_high; abc_witt_low; ABC_WITT_ON_SUPP_MUL; ABC_WITT_ON_SUPP_FINITE;
    ABC_WITT_WEIGHT_MONOMIAL_MUL]);;
let ABC_WITT_LOW_MUL_HIGH = prove
 (`!(r:A ring) (w:V->real) d e f g.
        ring_polynomial r f /\ ring_polynomial r g /\
        abc_witt_low r w d f /\ abc_witt_high r w e g
        ==> abc_witt_high r w (d + e) (poly_mul r f g)`,
  ASM_SMT_TAC[abc_witt_high; abc_witt_low; ABC_WITT_ON_SUPP_MUL; ABC_WITT_ON_SUPP_FINITE;
    ABC_WITT_WEIGHT_MONOMIAL_MUL]);;

let ABC_WITT_HIGH_MUL_LEFT = prove
 (`!(r:A ring) (w:V->real) d f g.
        ring_polynomial r f /\ ring_polynomial r g /\
        abc_witt_high r w d g /\ (!i. &0 <= w i)
        ==> abc_witt_high r w d (poly_mul r f g)`,
  ASM_SMT_TAC[ABC_WITT_LOW_MUL_HIGH; ABC_WITT_LOW_ANY]);;
let ABC_WITT_LOW_MUL_RIGHT = prove
 (`!(r:A ring) (w:V->real) d f g.
        ring_polynomial r f /\ ring_polynomial r g /\
        abc_witt_low r w d f /\ (!i. &0 <= w i)
        ==> abc_witt_low r w d (poly_mul r f g)`,
  ASM_SMT_TAC[ABC_WITT_LOW_MUL; ABC_WITT_LOW_ANY]);;
let ABC_WITT_LOW_MUL_LEFT = prove
 (`!(r:A ring) (w:V->real) d f g.
        ring_polynomial r f /\ ring_polynomial r g /\
        abc_witt_low r w d g /\ (!i. &0 <= w i)
        ==> abc_witt_low r w d (poly_mul r f g)`,
  ASM_SMT_TAC[ABC_WITT_LOW_MUL; ABC_WITT_LOW_ANY]);;
let ABC_WITT_DEG_SUB_WEIGHT = prove
 (`!(r:A ring) (w:V->real) v d e f.
        ring_polynomial r f /\ abc_witt_deg r w d f /\ abc_witt_low r v e f
        ==> abc_witt_deg r (\i. w i - v i) (d - e) f`,
  REWRITE_TAC[abc_witt_deg; abc_witt_low] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_WITT_ON_SUPP_MONO_PRED THEN
  EXISTS_TAC `\m:V->num. FINITE(monomial_vars m) /\
                         abc_witt_weight w m <= d /\ e <= abc_witt_weight v m` THEN
  ASM_SMT_TAC[ABC_WITT_WEIGHT_SUB; ABC_WITT_ON_SUPP_FINITE; ABC_WITT_ON_SUPP_CONJ]);;

(* ------------------------------------------------------------------------- *)
(* Ordinary total degrees.                                                   *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_DEG_ONE_NAT_IFF = prove
 (`!(r:A ring) (f:(V->num)->A) n.
        ring_polynomial r f
        ==> (abc_witt_deg r (\i. &1) (&n) f <=> poly_deg r f <= n)`,
  SIMP_TAC[POLY_DEG_LE_EQ; abc_witt_deg; abc_witt_on_supp;
           ABC_WITT_WEIGHT_ONE; REAL_OF_NUM_LE]);;
