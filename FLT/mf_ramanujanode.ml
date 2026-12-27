(* ========================================================================= *)
(* Two lemmas on q-expansions. The Eisenstein series eisenstein_e k of even  *)
(* weight k >= 4 is the sum of its q-expansion on the upper half-plane       *)
(* (QEXP1_EISNORM). For n >= 1 the two end terms split off the sum of a      *)
(* Cauchy product (VSUM_CONV_ENDS):                                          *)
(*   sum_(i<=n) a(i) b(n-i) =                                                *)
(*   a(0) b(n) + a(n) b(0) + sum_(1<=i<=n-1) a(i) b(n-i).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 11 theorems of this file are kept.   *)

needs "FLT/mf_serre.ml";;
let mf_ramanujanode_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein series are the sums of their q-expansions.                 *)
(* ------------------------------------------------------------------------- *)

let QEXP1_EISNORM = prove
 (`!k. 4 <= k /\ EVEN k ==> qexp1 (eisenstein_e k)`,
  ASM_SMT_TAC[QEXP1_GAMMA0; GAMMA0_1; EISNORM_MODULAR_FORM]);;

(* ------------------------------------------------------------------------- *)
(* The end terms of the sum of a Cauchy product.                             *)
(* ------------------------------------------------------------------------- *)

let VSUM_CONV_ENDS = prove
 (`!(a:num->complex) b n.
        1 <= n
        ==> vsum (0..n) (\i. a i * b (n - i)) =
            a 0 * b n + a n * b 0 + vsum (1..n-1) (\i. a i * b (n - i))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES_RIGHT; ARITH_RULE `1 <= n ==> 0 < n`] THEN
  REWRITE_TAC[SUB_0; SUB_REFL] THEN CONV_TAC COMPLEX_RING);;

the_interface := mf_ramanujanode_saved_interface;;
