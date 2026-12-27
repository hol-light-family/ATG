(* ========================================================================= *)
(* The q-expansion principle on the Fermat model of X_0(64) in the form in   *)
(* which it is applied: the values of a modular function.                    *)
(*                                                                           *)
(* The functions s = fermat_s and t = fermat_t of Modular/fermat_theta.ml    *)
(* satisfy s^4 + t^4 = 1, have no zeros on the upper half-plane and are      *)
(* invariant under Gamma_0(64) = congruence_subgroup_0 64. Below,            *)
(* q = nome (&1) z = exp(2 pi i z), and p is a natural number. Let G be      *)
(* holomorphic on the upper half-plane, invariant under Gamma_0(64) and of   *)
(* at most exponential growth in the height (halfplane_growth of             *)
(* Modular/halfplane_growth.ml), and let q^m G be, on some half-plane, the   *)
(* sum of a series in q whose coefficients have the form p x / 2^k with      *)
(* integers x. By FERMAT_QEXPANSION_PRINCIPLE of                             *)
(* Modular/fermat_qexpansion.ml there are k, e, d and integers c i j with    *)
(*                                                                           *)
(*   2^k (s t)^e G = p times the sum over i, j = 0..d of c i j s^i t^j       *)
(*                                                                           *)
(* on the upper half-plane.                                                  *)
(*                                                                           *)
(* Main result.                                                              *)
(*   FERMAT_QEXPANSION_PRINCIPLE_VALUE: the values. For G as above, let z    *)
(*     be a point of the upper half-plane and r a set of complex numbers     *)
(*     that is closed under addition and multiplication and contains the     *)
(*     integers, 1/2, s(z), 1/s(z), t(z) and 1/t(z). Then G(z) = p w for     *)
(*     some w in r. So at a point where s, t and their inverses are          *)
(*     integral over Z[1/2], the value of G is p times a number that is      *)
(*     integral over Z[1/2].                                                 *)
(* The growth hypothesis is closed under sums, products and the              *)
(* substitutions of integral matrices of positive determinant                *)
(* (Modular/halfplane_growth.ml), and it holds for s, t, 1/s and 1/t         *)
(* (FERMAT_HALFPLANE_GROWTH of Modular/fermat_lambda.ml).                    *)
(*                                                                           *)
(* A lemma:                                                                  *)
(*   FINT_RING_POW: a set of complex numbers that contains 1 and is closed   *)
(*     under multiplication contains the powers of its elements.             *)
(*                                                                           *)
(* Method. The equation above is solved for G(z): since s(z) and t(z) are    *)
(* not 0, G(z) is p (1/2)^k (1/s(z) 1/t(z))^e times the double sum.          *)
(*                                                                           *)
(* Sources: for the q-expansion principle, N. M. Katz, p-adic properties of  *)
(* modular schemes and modular forms, section 1.6.                           *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 8 theorems of this file are kept.    *)

needs "Modular/fermat_qexpansion.ml";;
needs "Modular/congruence.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The values. A set r of complex numbers that is closed under               *)
(* multiplication and contains 1 contains the powers of its elements. If r   *)
(* is also closed under addition and contains the integers, it contains the  *)
(* values of the polynomials with integer coefficients at its elements. So   *)
(* when 1/2, s(z), 1/s(z), t(z) and 1/t(z) are in r, the equation            *)
(* 2^k (s t)^e G = p times a polynomial in s and t with integer              *)
(* coefficients gives G(z) = p w with w in r.                                *)
(* ------------------------------------------------------------------------- *)

let FINT_RING_POW = prove
 (`!(r:complex->bool) x n.
        (!x y. x IN r /\ y IN r ==> x * y IN r) /\
        Cx(&1) IN r /\ x IN r
        ==> x pow n IN r`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow]);;

let FERMAT_QEXPANSION_PRINCIPLE_VALUE = prove
 (`!G m p (r:complex->bool) z.
        G holomorphic_on upper_halfplane /\
        (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
               ==> G(fractional_linear g z) = G z) /\
        halfplane_growth G /\
        (?a b. (!n. ?x k. integer x /\ a n = Cx(&p * x / &2 pow k)) /\
               !z. b < Im z
                   ==> ((\n. a n * nome (&1) z pow n) sums
                        nome (&1) z pow m * G z) (from 0)) /\
        z IN upper_halfplane /\
        (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        inv(Cx(&2)) IN r /\
        fermat_s z IN r /\ inv(fermat_s z) IN r /\
        fermat_t z IN r /\ inv(fermat_t z) IN r
        ==> ?w. w IN r /\ G z = Cx(&p) * w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x y. x IN r /\ y IN r ==> x + y IN r) /\
    (!x y. x IN r /\ y IN r ==> x * y IN r) /\
    Cx(&0) IN r /\ Cx(&1) IN r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL FERMAT_QEXPANSION_PRINCIPLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `z:complex`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "eq") THEN
  MP_TAC(SPEC_ALL FERMAT_THETA_QUARTIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `inv(Cx(&2)) pow k * (inv(fermat_s z) * inv(fermat_t z)) pow e *
    vsum (0..d) (\i. vsum (0..d)
      (\j. Cx(c i j) * fermat_s z pow i * fermat_t z pow j))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINT_RING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[FQEX_MODULE_VSUM; FINITE_NUMSEG;
      FINT_RING_POW];
    SUBGOAL_THEN
     `inv(Cx(&2)) pow k * Cx(&2) pow k = Cx(&1) /\
      (inv(fermat_s z) * inv(fermat_t z)) pow e *
      (fermat_s z * fermat_t z) pow e = Cx(&1)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN CONJ_TAC THEN
      MATCH_MP_TAC(MESON[COMPLEX_POW_ONE]
       `x = Cx(&1) ==> x pow n = Cx(&1)`) THENL
       [CONV_TAC COMPLEX_FIELD;
        UNDISCH_TAC `~(fermat_s z = Cx(&0))` THEN
        UNDISCH_TAC `~(fermat_t z = Cx(&0))` THEN
        CONV_TAC COMPLEX_FIELD];
      USE_THEN "eq" MP_TAC THEN CONV_TAC COMPLEX_RING]]);;
