(* ========================================================================= *)
(* The q-expansions of the modular forms on Gamma0(N) and of E_2.            *)
(*                                                                           *)
(* A modular form on Gamma0(N) is the sum of its q-expansion in              *)
(* q = nome (&1) z on the upper half-plane (MODULAR_FORM_GAMMA0_QEXPANSION). *)
(* E_2 = 1 - 24 sum_(n>=1) sigma_1(n) q^n there (E2_QEXPANSION), and these   *)
(* coefficients, e2coeff n, are its q-coefficients (QCOEFF_E2). Also:        *)
(* upmats p is the set of the matrices [1 b; 0 p] with b < p (IN_UPMATS),    *)
(* and the difference of two functions that are bounded at infinity is       *)
(* bounded at infinity (BOUNDED_AT_INFINITY_SUB).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 66 theorems of this file are kept.   *)

needs "FLT/mf_hecke.ml";;
let mf_level_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of a modular form on Gamma0(N).                           *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_GAMMA0_QEXPANSION = prove
 (`!k N f. modular_form k (congruence_subgroup_0 N) f
           ==> !z. z IN upper_halfplane
                   ==>
                   ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                       (from 0)`,
  ASM_SMT_TAC[MODULAR_FORM_ALT; MODULAR_FORM_MULT_QEXPANSION]);;

(* ------------------------------------------------------------------------- *)
(* The matrices [1 b; 0 p] with b < p.                                       *)
(* ------------------------------------------------------------------------- *)

let upmats = new_definition
 `(upmats:num->mat2->bool) p =
     IMAGE (\b. ring_mat2 (&1) (&b) (&0) (&p)) {b | b < p}`;;

let IN_UPMATS = prove
 (`!p M. M IN upmats p <=> ?b. b < p /\ M = ring_mat2 (&1) (&b) (&0) (&p)`,
  REWRITE_TAC[upmats; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* E_2: the q-expansion.                                                     *)
(* ------------------------------------------------------------------------- *)

let e2coeff = new_definition
 `e2coeff n = if n = 0 then Cx(&1) else --Cx(&24) * Cx(&(divisor_sum 1 n))`;;

let E2_QEXPANSION = prove
 (`!z. z IN upper_halfplane
       ==> ((\n. e2coeff n * nome (&1) z pow n) sums mf_e2 z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `z:complex`] EISENSTEIN_E_QSERIES) THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE; mf_e2; GSYM EISENSTEIN_E_2;
                  e2coeff; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV BERNOULLI_CONV) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]);;

let QCOEFF_E2 = prove
 (`qcoefficient (&1) mf_e2 = e2coeff`,
  MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01; E2_QEXPANSION]);;

(* ------------------------------------------------------------------------- *)
(* The difference of two functions that are bounded at infinity.             *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_AT_INFINITY_SUB = prove
 (`!f g. bounded_at_infinity f /\ bounded_at_infinity g
         ==> bounded_at_infinity (\z. f z - g z)`,
  REWRITE_TAC[bounded_at_infinity; EVENTUALLY_BOUNDED_SUB]);;

the_interface := mf_level_saved_interface;;
