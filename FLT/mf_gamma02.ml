(* ========================================================================= *)
(* Two facts on q-expansions in nome (&1) z, where qexp1 f says that f is    *)
(* the sum of its q-expansion on the upper half-plane. A modular form for    *)
(* Gamma0(N) has this property (QEXP1_GAMMA0), and so has the product of two *)
(* functions that have it, with the Cauchy product of the coefficients as    *)
(* its coefficients (QEXP1_MUL).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 81 theorems of this file are kept.   *)

needs "FLT/mf_gamma0idx.ml";;
let mf_gamma02_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of a modular form for Gamma0(N).                          *)
(* ------------------------------------------------------------------------- *)

let QEXP1_GAMMA0 = prove
 (`!k N f. modular_form k (congruence_subgroup_0 N) f ==> qexp1 f`,
  REWRITE_TAC[qexp1] THEN MESON_TAC[MODULAR_FORM_GAMMA0_QEXPANSION]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion calculus for products of functions with qexp1.            *)
(* ------------------------------------------------------------------------- *)

let QEXP1_MUL = prove
 (`!f g. qexp1 f /\ qexp1 g
         ==> qexp1 (\z. f z * g z) /\
             qcoefficient (&1) (\z. f z * g z) =
             \n. vsum(0..n)
                 (\i. qcoefficient (&1) f i * qcoefficient (&1) g (n - i))`,
  REWRITE_TAC[qexp1] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `f:complex->complex`; `g:complex->complex`;
                `qcoefficient (&1) f`; `qcoefficient (&1) g`] QCOEFF_MUL) THEN
  ASM_SIMP_TAC[QEXPANSION_MUL; REAL_LT_01]);;

the_interface := mf_gamma02_saved_interface;;
