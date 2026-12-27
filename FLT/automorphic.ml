(* ========================================================================= *)
(* Lemmas on measure integrals and on the components of finite adeles.       *)
(*                                                                           *)
(* A complex constant factor comes out of a measure_integral, with no        *)
(* hypothesis of integrability (MEASURE_INTEGRAL_COMPLEX_LMUL_GEN).          *)
(* Subtraction in the finite adeles of a ring r is that of the fraction      *)
(* field of the completion at each nonzero prime P                           *)
(* (FINITE_ADELE_RING_SUB_EVAL), and finite_adele_valuation r P a depends    *)
(* only on the component of a at P (FINITE_ADELE_VALUATION_EQ_COMPONENT).    *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 164 theorems of this file are kept.  *)

needs "FLT/measurespace.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/ideles.ml";;
needs "ANT/valuation_ring.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Algebra/linear_groups.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/adelic_height.ml";;
needs "FLT/haarquotient.ml";;

(* ------------------------------------------------------------------------- *)
(* A constant factor of a measure integral.                                  *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_COMPLEX_LMUL_GEN = prove
 (`!m (f:A->complex) a.
        measure_integral m (\x. a * f x) = a * measure_integral m f`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRAL_COMPLEX_LMUL_UNCONDITIONAL);;

(* ------------------------------------------------------------------------- *)
(* Components of finite adeles: subtraction, and the valuation at a prime.   *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_RING_SUB_EVAL = prove
 (`!(r:A ring) P (s:finite_adele) t.
     prime_ideal r P /\ ~(P = {ring_0 r})
     ==> ring_sub (finite_adele_ring r) s t P =
         ring_sub (fraction_ring(adic_completion_ring r P)) (s P) (t P)`,
  ASM_SIMP_TAC[ring_sub; FINITE_ADELE_RING; RESTRICTION;
    IN_ELIM_THM]);;

let FINITE_ADELE_VALUATION_EQ_COMPONENT = prove
 (`!(r:A ring) P (a:finite_adele) (b:finite_adele).
     a P = b P
     ==> finite_adele_valuation r P a = finite_adele_valuation r P b`,
  SIMP_TAC[finite_adele_valuation]);;
