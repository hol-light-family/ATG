(* ========================================================================= *)
(* The completed zeta function of a lattice in the complex plane.            *)
(*                                                                           *)
(*   lattice_zeta_hat w1 w2 u   zeta(u) - s2 u - (pi / A) cnj(u), where zeta *)
(*                              is the Weierstrass zeta function of the      *)
(*                              lattice with the basis (w1,w2), s2 is the    *)
(*                              constant lattice_s2 w1 w2 and A =            *)
(*                              |Im(cnj(w1) w2)| is the area of a period     *)
(*                              parallelogram                                *)
(*                                                                           *)
(* The zeta function is not periodic: zeta(u + l) = zeta(u) + eta(l) for the *)
(* lattice points l, and the quasi-periods are eta(l) = s2 l + (pi / A)      *)
(* cnj(l) (LATTICE_ZETA_PERIODIC and LATTICE_ETA_CANONICAL of                *)
(* Modular/weierstrass.ml; the second rests on Legendre's relation).         *)
(* Subtracting the function s2 u + (pi / A) cnj(u), which is additive in u   *)
(* and has the same values at the lattice points, gives a function with the  *)
(* lattice as its periods: the sum of a meromorphic function and a multiple  *)
(* of cnj(u), with the principal part 1 / u at the origin.                   *)
(*                                                                           *)
(*   LATTICE_ZETA_HAT_PERIODIC  zeta_hat(u + l) = zeta_hat(u) for lattice    *)
(*                              points l and u off the lattice               *)
(*   LATTICE_ZETA_HAT_NEG       zeta_hat(-u) = -zeta_hat(u) for u not a      *)
(*                              nonzero lattice point                        *)
(*   LATTICE_ZETA_HAT_VSUM      for integers n(i) and points a(i), i in a    *)
(*                              finite set: sum n(i) zeta_hat(a(i)) =        *)
(*                              sum n(i) zeta(a(i)) - (s2 x + (pi / A)       *)
(*                              cnj(x)) with x = sum n(i) a(i)               *)
(*                                                                           *)
(* The last identity compares the trace of zeta_hat over a divisor           *)
(* sum n(i) (a(i)) with the trace of zeta: the difference is the constant    *)
(* c = s2 x + (pi / A) cnj(x) of the unitary normalisation of the functions  *)
(* exp(c u) prod sigma(u - a(i))^(n(i)) (lattice_divisor_function of         *)
(* Modular/weierstrass_divisor.ml).                                          *)
(*                                                                           *)
(* Sources: S. Lang, "Elliptic Functions" (the zeta function, its            *)
(* quasi-periods and Legendre's relation); A. Weil, "Elliptic Functions      *)
(* according to Eisenstein and Kronecker" (the periodic completion of        *)
(* Eisenstein's series of weight 1); C. Alfes, M. Griffin, K. Ono and        *)
(* L. Rolen, "Weierstrass mock modular forms and elliptic curves" (the       *)
(* completed zeta function zeta(u) - S u - (pi / A) cnj(u)).                 *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 10 theorems of this file are kept.   *)

needs "Modular/weierstrass.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The definition, periodicity and parity.                                   *)
(* ------------------------------------------------------------------------- *)

let lattice_zeta_hat = new_definition
 `lattice_zeta_hat (w1:complex) (w2:complex) (u:complex) =
        lattice_zeta w1 w2 u - lattice_s2 w1 w2 * u -
        Cx(pi / abs(Im(cnj w1 * w2))) * cnj u`;;

let LATTICE_ZETA_HAT_PERIODIC = prove
 (`!w1 w2 u l.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2 /\
        ~(u IN period_lattice w1 w2)
        ==> lattice_zeta_hat w1 w2 (u + l) = lattice_zeta_hat w1 w2 u`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[lattice_zeta_hat; LATTICE_ZETA_PERIODIC;
               LATTICE_ETA_CANONICAL; CNJ_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let LATTICE_ZETA_HAT_NEG = prove
 (`!w1 w2 u.
        lattice_basis w1 w2 /\ ~(u IN period_lattice w1 w2 DELETE Cx(&0))
        ==> lattice_zeta_hat w1 w2 (--u) = --(lattice_zeta_hat w1 w2 u)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[lattice_zeta_hat; LATTICE_ZETA_NEG; CNJ_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Integral combinations of values: the trace over a divisor.                *)
(* ------------------------------------------------------------------------- *)

let LATTICE_ZETA_HAT_VSUM = prove
 (`!w1 w2 (s:A->bool) a n.
        FINITE s
        ==> vsum s (\i. Cx(real_of_int(n i)) * lattice_zeta_hat w1 w2 (a i)) =
            vsum s (\i. Cx(real_of_int(n i)) * lattice_zeta w1 w2 (a i)) -
            (lattice_s2 w1 w2 * vsum s (\i. Cx(real_of_int(n i)) * a i) +
             Cx(pi / abs(Im(cnj w1 * w2))) *
             cnj(vsum s (\i. Cx(real_of_int(n i)) * a i)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CNJ_VSUM; GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD;
               GSYM VSUM_SUB] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  REWRITE_TAC[lattice_zeta_hat; CNJ_MUL; CNJ_CX] THEN
  CONV_TAC COMPLEX_RING);;
