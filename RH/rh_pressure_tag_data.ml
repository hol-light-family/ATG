(* ========================================================================= *)
(* The local data, the parameters held fixed in a local comparison: a        *)
(* constant c > 0, a ring homomorphism phi from the coefficient ring R to    *)
(* the priced field K, a root pi of pi^(p-1) = -p and a root s of            *)
(* s^(p^2) = (1/p)^(p-1) in K; the unit of lowering beta, the exponential    *)
(* coefficients pi^j / j! and the formal series exp(pi s^n X).               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - K is NOT specialized to Q (it contains Dwork pi): R is a ring r:A ring *)
(*    and K a ring k:B ring; that K is a field of characteristic zero is the *)
(*    pair of hypotheses field k, ring_char k = 0 of the theorems on pi, s   *)
(*    and the coefficients.                                                  *)
(*  - The local data are a record of type (A,B)rh_local_data with            *)
(*    constructor RhLocalData c phi pi s and the accessors rh_local_data_c,  *)
(*    rh_local_data_phi, rh_local_data_pi, rh_local_data_s; the conditions   *)
(*    on them (and the typing of phi, pi, s) form the validity predicate     *)
(*    rh_local_data_valid r k p D.                                           *)
(*  - beta, the coefficients and the series take p or k as an argument:      *)
(*    rh_local_data_beta p D, rh_local_data_coeff k D j, rh_local_data_exp   *)
(*    k D n. That p is prime is a hypothesis of its own, prime p.            *)
(*  - Univariate power series over k are functions (1->num)->B as in         *)
(*    Library/ringtheory.ml, and the coefficient of index j is its constant  *)
(*    coeff j. Two notions are new constants here: the rescaling by a is     *)
(*    rh_powser_rescale k a (coefficient a^j times the coefficient), the     *)
(*    exponential series is rh_powser_exp k (coefficient the inverse of j!   *)
(*    in k).                                                                 *)
(*  - p in K is ring_of_num k p, and 1/p is ring_inv k (ring_of_num k p).    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Univariate rescaling and the exponential series.                          *)
(* ------------------------------------------------------------------------- *)

let rh_powser_rescale = new_definition
 `rh_powser_rescale (k:B ring) (a:B) (g:(1->num)->B) =
        \m:1->num. ring_mul k (ring_pow k a (m one)) (g m)`;;

let rh_powser_exp = new_definition
 `rh_powser_exp (k:B ring) =
        \m:1->num. ring_inv k (ring_of_num k (FACT(m one)))`;;

(* ------------------------------------------------------------------------- *)
(* The local data.                                                           *)
(* ------------------------------------------------------------------------- *)

let rh_local_data_INDUCT,rh_local_data_RECURSION = define_type
 "rh_local_data = RhLocalData real (A->B) B B";;

let rh_local_data_c = new_recursive_definition rh_local_data_RECURSION
 `rh_local_data_c (RhLocalData cc (hh:A->B) aa ss) = cc`;;

let rh_local_data_phi = new_recursive_definition rh_local_data_RECURSION
 `rh_local_data_phi (RhLocalData cc (hh:A->B) aa ss) = hh`;;

let rh_local_data_pi = new_recursive_definition rh_local_data_RECURSION
 `rh_local_data_pi (RhLocalData cc (hh:A->B) aa ss) = aa`;;

let rh_local_data_s = new_recursive_definition rh_local_data_RECURSION
 `rh_local_data_s (RhLocalData cc (hh:A->B) aa ss) = ss`;;

let rh_local_data_valid = new_definition
 `rh_local_data_valid (r:A ring) (k:B ring) (p:num) (D:(A,B)rh_local_data) <=>
        &0 < rh_local_data_c D /\
        ring_homomorphism(r,k) (rh_local_data_phi D) /\
        rh_local_data_pi D IN ring_carrier k /\
        ring_pow k (rh_local_data_pi D) (p - 1) =
        ring_neg k (ring_of_num k p) /\
        rh_local_data_s D IN ring_carrier k /\
        ring_pow k (rh_local_data_s D) (p EXP 2) =
        ring_pow k (ring_inv k (ring_of_num k p)) (p - 1)`;;

(* ------------------------------------------------------------------------- *)
(* The unit of lowering.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_local_data_beta = new_definition
 `rh_local_data_beta (p:num) (D:(A,B)rh_local_data) =
        rh_local_data_c D * ((&p - &1) / &p pow 2) * log(&p)`;;

let RH_LOCAL_DATA_BETA_POS = prove
 (`!(r:A ring) (k:B ring) p D.
        prime p /\ rh_local_data_valid r k p D
        ==> &0 < rh_local_data_beta p D`,
  ASM_SMT_TAC[rh_local_data_valid; rh_local_data_beta; PRIME_GE_2; REAL_LT_MUL;
    REAL_LT_DIV; LOG_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* Exponential coefficients and the series exp(pi s^n X).                    *)
(* ------------------------------------------------------------------------- *)

let rh_local_data_coeff = new_definition
 `rh_local_data_coeff (k:B ring) (D:(A,B)rh_local_data) (j:num) =
        ring_div k (ring_pow k (rh_local_data_pi D) j)
                   (ring_of_num k (FACT j))`;;

let rh_local_data_exp = new_definition
 `rh_local_data_exp (k:B ring) (D:(A,B)rh_local_data) (n:num) =
        rh_powser_rescale k
          (ring_mul k (rh_local_data_pi D) (ring_pow k (rh_local_data_s D) n))
          (rh_powser_exp k)`;;

let RH_LOCAL_DATA_COEFF_EXP = prove
 (`!(r:A ring) (k:B ring) p D n j.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D
        ==> coeff j (rh_local_data_exp k D n) =
            ring_mul k (rh_local_data_coeff k D j)
                       (ring_pow k (ring_pow k (rh_local_data_s D) n) j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_valid] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_local_data_exp; rh_local_data_coeff; rh_powser_rescale;
              rh_powser_exp; coeff; ring_div] THEN
  ASM_SMT_TAC[RING_MUL_POW; RING_POW; RING_INV; RING_OF_NUM; RING_MUL_ASSOC;
    RING_MUL_SYM]);;

let RH_LOCAL_DATA_PI_NE_ZERO = prove
 (`!(r:A ring) (k:B ring) p D.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D
        ==> ~(rh_local_data_pi D = ring_0 k)`,
  ASM_SMT_TAC[rh_local_data_valid; RING_POW_ZERO; PRIME_GE_2; RING_NEG_EQ_0;
    RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]);;

let RH_LOCAL_DATA_COEFF_NE_ZERO = prove
 (`!(r:A ring) (k:B ring) p D j.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D
        ==> ~(rh_local_data_coeff k D j = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_PI_NE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_valid]) THEN
  ASM_SMT_TAC[rh_local_data_coeff; ring_div; FIELD_IMP_INTEGRAL_DOMAIN;
    INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; RING_UNIT_INV;
      FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO; FACT_NZ]);;

let RH_LOCAL_DATA_S_NE_ZERO = prove
 (`!(r:A ring) (k:B ring) p D.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D
        ==> ~(rh_local_data_s D = ring_0 k)`,
  ASM_SMT_TAC[rh_local_data_valid; PRIME_GE_2; FIELD_IMP_INTEGRAL_DOMAIN;
    FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO;
    INTEGRAL_DOMAIN_POW_EQ_0; EXP_EQ_0; RING_UNIT_INV]);;
