(* ========================================================================= *)
(* The derivative D = q d/dq = (1/(2 pi i)) d/dz on q-expansions. With       *)
(* qderiv f z = f'(z)/(2 pi i):                                              *)
(*   qcoefficient (qderiv f) n = n a_n                    (QEXP1_QDERIV)     *)
(*                                                                           *)
(* The q-expansion. If f = sum a_n q^n on the upper half-plane,              *)
(* then D f = sum n a_n q^n (QDERIV_SUMS: this is                            *)
(* QSERIES_COMPLEX_DERIVATIVE of Multivariate/periodic_holomorphic.ml).      *)
(*                                                                           *)
(* E2 is the sum of its q-expansion on the upper half-plane (QEXP1_E2).      *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 19 theorems of this file are kept.   *)

needs "FLT/mf_poincare.ml";;
needs "Modular/derivatives.ml";;
let mf_serre_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* D = (1/(2 pi i)) d/dz on q-expansions.                                    *)
(* ------------------------------------------------------------------------- *)

let qderiv = new_definition
 `qderiv f z = complex_derivative f z / (Cx(&2) * Cx pi * ii)`;;

let QDERIV_SUMS = prove
 (`!f z. qexp1 f /\ z IN upper_halfplane
         ==> ((\n. (Cx(&n) * qcoefficient (&1) f n) * nome (&1) z pow n) sums
              qderiv f z) (from 0)`,
  REWRITE_TAC[qexp1; IN_UPPER_HALFPLANE; qderiv] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`]
    QSERIES_COMPLEX_DERIVATIVE) THEN
  ASM_SMT_TAC[complex_div; COMPLEX_MUL_LID]);;

let QEXP1_QDERIV = prove
 (`!f. qexp1 f
       ==> qexp1 (qderiv f) /\
           qcoefficient (&1) (qderiv f) = \n. Cx(&n) * qcoefficient (&1) f n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) (qderiv f) =
      \n. Cx(&n) * qcoefficient (&1) f n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[QCOEFF_UNIQUE; QDERIV_SUMS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[qexp1; QDERIV_SUMS]);;

(* ------------------------------------------------------------------------- *)
(* E2 is the sum of its q-expansion.                                         *)
(* ------------------------------------------------------------------------- *)

let QEXP1_E2 = prove
 (`qexp1 mf_e2`,
  REWRITE_TAC[qexp1; QCOEFF_E2; E2_QEXPANSION]);;

the_interface := mf_serre_saved_interface;;
