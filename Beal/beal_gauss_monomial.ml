(* ========================================================================= *)
(* Monomials: the pairing of an exponent vector with weights (log radii),    *)
(* the value of a monomial at a point of a commutative monoid, and the       *)
(* expansion of the evaluation of a polynomial over a set of exponents that  *)
(* contains its support.                                                     *)
(*                                                                           *)
(*   beal_gauss_wt d w           the pairing of d with the weights w         *)
(*   BEAL_GAUSS_CONTINUOUS_WT    it is continuous in the weights             *)
(*   beal_gauss_mon r d x        the value of the monomial d at the point x  *)
(*   BEAL_GAUSS_MON_MUL, _MON_MAP, _MON_EXP, _MON_RADIUS,                    *)
(*   BEAL_GAUSS_GENERIC_MON_LOG                                              *)
(*                               the value at a product of points, under a   *)
(*                               homomorphism, at exponentials               *)
(*   BEAL_GAUSS_EXPAND           the expansion of an evaluation              *)
(*                                                                           *)
(* Encoding (polynomials as in Beal/beal_gauss_integral.ml).                 *)
(* - The variables are a set nu:V->bool of a type V; an exponent vector is   *)
(*   d:V->num with monomial nu d (finite support monomial_vars d inside nu); *)
(*   weights w and points x are functions on V of which the values on nu     *)
(*   matter. The two definitions only look at the support of d and take no   *)
(*   carrier (BEAL_GAUSS_MON_CONGR).                                         *)
(* - The monoid of beal_gauss_mon is the multiplicative monoid of a ring     *)
(*   r:A ring (first argument): a field of the calculus, complex_ring        *)
(*   (used in Beal/beal_gauss_arch.ml), or real_ring (then beal_gauss_mon    *)
(*   real_ring d x is the product of the x j pow d j: REAL_RING_PRODUCT,     *)
(*   REAL_RING_POW).                                                         *)
(* - A homomorphism of the multiplicative monoids (BEAL_GAUSS_MON_MAP,       *)
(*   _MON_RADIUS: ring homomorphisms, absolute values, the norm) is a        *)
(*   function f that maps the carrier of r into that of r', the unit to the  *)
(*   unit and products of elements of the carrier to products; into the      *)
(*   reals it is written with &1 and the real product.                       *)
(* - The evaluation of a polynomial is poly_extend (r,r') f x P              *)
(*   (Library/ringtheory.ml); the set D of exponents is a finite set of      *)
(*   multi-indices.                                                          *)
(* - The continuity of beal_gauss_wt d is continuous_map from                *)
(*   product_topology nu (\j. euclideanreal), whose points are the functions *)
(*   that are ARB outside nu (all functions for nu = (:V)).                  *)
(* - beal_gauss_wt d is linear in the weights: BEAL_GAUSS_WT_SMUL, _WT_NEG.  *)
(* - Where nu would occur only in the hypothesis monomial nu d the           *)
(*   hypothesis is written FINITE (monomial_vars d) (the same statement:     *)
(*   take nu = monomial_vars d).                                             *)
(* Inputs: Library/ringtheory.ml (poly_extend, monomial, real_ring),         *)
(* Multivariate/metric.ml (product_topology); all through the two preludes.  *)
(* Lemmas of the proofs: BEAL_GAUSS_MONOMIAL_POW_HOM, _PRODUCT_HOM (for      *)
(* BEAL_GAUSS_MON_MAP).                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The pairing of exponents with weights.                                    *)
(* ------------------------------------------------------------------------- *)

(* The pairing of an exponent vector with weights *)
let beal_gauss_wt = new_definition
 `beal_gauss_wt (d:V->num) (w:V->real) =
    sum (monomial_vars d) (\j. &(d j) * w j)`;;

let BEAL_GAUSS_WT_SMUL = prove
 (`!(d:V->num) c w.
        beal_gauss_wt d (\j. c * w j) = c * beal_gauss_wt d w`,
  REWRITE_TAC[beal_gauss_wt; GSYM SUM_LMUL] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN REAL_ARITH_TAC);;

let BEAL_GAUSS_WT_NEG = prove
 (`!(d:V->num) w. beal_gauss_wt d (\j. --(w j)) = --(beal_gauss_wt d w)`,
  REWRITE_TAC[beal_gauss_wt; GSYM SUM_NEG; REAL_MUL_RNEG]);;

let BEAL_GAUSS_CONTINUOUS_WT = prove
 (`!(nu:V->bool) d.
        monomial nu d
        ==> continuous_map
              (product_topology nu (\j. euclideanreal),euclideanreal)
              (beal_gauss_wt d)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  SUBGOAL_THEN
   `beal_gauss_wt (d:V->num) =
    \w. sum (monomial_vars d) ((\w j. &(d j) * w j) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_gauss_wt]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_SMT_TAC[CONTINUOUS_MAP_REAL_LMUL;
    CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

(* ------------------------------------------------------------------------- *)
(* The value of a monomial.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The value of a monomial, in the multiplicative monoid of the ring r *)
let beal_gauss_mon = new_definition
 `beal_gauss_mon (r:A ring) (d:V->num) (x:V->A) =
    ring_product r (monomial_vars d) (\j. ring_pow r (x j) (d j))`;;

(* Typing *)
let BEAL_GAUSS_MON = prove
 (`!(r:A ring) (d:V->num) x. beal_gauss_mon r d x IN ring_carrier r`,
  REWRITE_TAC[beal_gauss_mon; RING_PRODUCT]);;

(* beal_gauss_mon depends on the point on the support only *)
let BEAL_GAUSS_MON_CONGR = prove
 (`!(r:A ring) (d:V->num) x y.
        (!j. j IN monomial_vars d ==> x j = y j)
        ==> beal_gauss_mon r d x = beal_gauss_mon r d y`,
  ASM_SMT_TAC[beal_gauss_mon; RING_PRODUCT_EQ]);;

let BEAL_GAUSS_MON_MUL = prove
 (`!(r:A ring) (nu:V->bool) d x y.
        monomial nu d /\
        (!j. j IN nu ==> x j IN ring_carrier r) /\
        (!j. j IN nu ==> y j IN ring_carrier r)
        ==> beal_gauss_mon r d (\j. ring_mul r (x j) (y j)) =
            ring_mul r (beal_gauss_mon r d x) (beal_gauss_mon r d y)`,
  ASM_SMT_TAC[beal_gauss_mon; monomial; RING_PRODUCT_EQ;
    RING_MUL_POW; RING_PRODUCT_MUL; RING_POW]);;

(* Two lemmas for BEAL_GAUSS_MON_MAP: a homomorphism of the multiplicative   *)
(* monoids commutes with powers and with finite products                     *)
let BEAL_GAUSS_MONOMIAL_POW_HOM = prove
 (`!(r:A ring) (r':B ring) f x n.
        f (ring_1 r) = ring_1 r' /\
        (!a. a IN ring_carrier r ==> f a IN ring_carrier r') /\
        (!a b. a IN ring_carrier r /\ b IN ring_carrier r
               ==> f (ring_mul r a b) = ring_mul r' (f a) (f b)) /\
        x IN ring_carrier r
        ==> f (ring_pow r x n) = ring_pow r' (f x) n`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; RING_POW]);;

let BEAL_GAUSS_MONOMIAL_PRODUCT_HOM = prove
 (`!(r:A ring) (r':B ring) f (g:V->A) s.
        f (ring_1 r) = ring_1 r' /\
        (!a. a IN ring_carrier r ==> f a IN ring_carrier r') /\
        (!a b. a IN ring_carrier r /\ b IN ring_carrier r
               ==> f (ring_mul r a b) = ring_mul r' (f a) (f b))
        ==> FINITE s
            ==> (!j. j IN s ==> g j IN ring_carrier r)
                ==> f (ring_product r s g) = ring_product r' s (\j. f (g j))`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FORALL_IN_INSERT; RING_PRODUCT]);;

(* f a homomorphism of the multiplicative monoids *)
let BEAL_GAUSS_MON_MAP = prove
 (`!(r:A ring) (r':B ring) (nu:V->bool) d x f.
        monomial nu d /\
        (!j. j IN nu ==> x j IN ring_carrier r) /\
        (!a. a IN ring_carrier r ==> f a IN ring_carrier r') /\
        f (ring_1 r) = ring_1 r' /\
        (!a b. a IN ring_carrier r /\ b IN ring_carrier r
               ==> f (ring_mul r a b) = ring_mul r' (f a) (f b))
        ==> f (beal_gauss_mon r d x) = beal_gauss_mon r' d (\j. f (x j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_mon] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`;
                 `\j:V. ring_pow r ((x:V->A) j) (d j)`;
                 `monomial_vars (d:V->num)`]
         BEAL_GAUSS_MONOMIAL_PRODUCT_HOM) THEN
  ASM_SMT_TAC[RING_POW; RING_PRODUCT_EQ; BEAL_GAUSS_MONOMIAL_POW_HOM]);;

(* In the monoid of real_ring *)
let BEAL_GAUSS_MON_EXP = prove
 (`!(d:V->num) w.
        FINITE (monomial_vars d)
        ==> beal_gauss_mon real_ring d (\j. exp (w j)) =
            exp (beal_gauss_wt d w)`,
  SIMP_TAC[beal_gauss_mon; beal_gauss_wt; REAL_RING_PRODUCT; REAL_RING_POW;
           GSYM REAL_EXP_N; REAL_EXP_SUM]);;

(* f a homomorphism of the multiplicative monoid of r into the reals         *)
let BEAL_GAUSS_MON_RADIUS = prove
 (`!(r:A ring) (nu:V->bool) f x w d.
        monomial nu d /\
        (!j. j IN nu ==> x j IN ring_carrier r) /\
        f (ring_1 r) = &1 /\
        (!a b. a IN ring_carrier r /\ b IN ring_carrier r
               ==> f (ring_mul r a b) = f a * f b) /\
        (!j. j IN nu ==> f (x j) = exp (w j))
        ==> f (beal_gauss_mon r d x) = exp (beal_gauss_wt d w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `real_ring`; `nu:V->bool`; `d:V->num`;
                 `x:V->A`; `f:A->real`] BEAL_GAUSS_MON_MAP) THEN
  ASM_SMT_TAC[REAL_RING_CLAUSES; monomial; BEAL_GAUSS_MON_EXP;
    BEAL_GAUSS_MON_CONGR]);;

(* The absolute value of a monomial at a point whose coordinates have        *)
(* positive absolute values                                                  *)
let BEAL_GAUSS_GENERIC_MON_LOG = prove
 (`!(k:A ring) (nu:V->bool) v x d.
        field k /\ absolute_value k v /\ monomial nu d /\
        (!j. j IN nu ==> x j IN ring_carrier k /\ &0 < v (x j))
        ==> v (beal_gauss_mon k d x) =
            exp (beal_gauss_wt d (\j. log (v (x j))))`,
  ASM_SMT_TAC[BEAL_GAUSS_MON_RADIUS; EXP_LOG; ABSOLUTE_VALUE_1;
    FIELD_NONTRIVIAL; ABSOLUTE_VALUE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Expansion of an evaluation.                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_EXPAND = prove
 (`!(r:A ring) (r':B ring) (nu:V->bool) P D f x.
        P IN ring_carrier (poly_ring r nu) /\
        FINITE D /\ (!d. d IN D ==> monomial nu d) /\
        (!d. ~(P d = ring_0 r) ==> d IN D) /\
        ring_homomorphism (r,r') f /\
        (!j. j IN nu ==> x j IN ring_carrier r')
        ==> poly_extend (r,r') f x P =
            ring_sum r' D
              (\d. ring_mul r' (beal_gauss_mon r' d x) (f (P d)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_extend; GSYM beal_gauss_mon] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r' {m:V->num | ~((P:(V->num)->A) m = ring_0 r)}
      (\d. ring_mul r' (beal_gauss_mon r' d (x:V->B)) ((f:A->B) (P d)))` THEN
  ASM_SMT_TAC[RING_SUM_SUPERSET; RING_HOMOMORPHISM_0;
    RING_MUL_RZERO; BEAL_GAUSS_MON; RING_SUM_EQ; RING_MUL_SYM;
    RING_HOMOMORPHISM_IN_CARRIER; POLY_MONOMIAL_IN_CARRIER]);;

type_invention_error := false;;
