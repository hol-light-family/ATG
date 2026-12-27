(* ========================================================================= *)
(* Analytic infrastructure for level one: sums over Z, the series of the     *)
(* Lipschitz formula, and unordered sums of absolutely summable families.    *)
(*                                                                           *)
(* Sums over Z are symmetric partial sums folded onto series over num        *)
(* (zfold, zsums, zsum), and lip k w is the sum over n in Z of (w+n)^-k. On  *)
(* the upper half-plane the nome has norm less than 1 (NORM_QNOME_1_LT).     *)
(* The unordered sums of absolutely summable families over an arbitrary      *)
(* index set are the sums of families of Multivariate/family_sums.ml         *)
(* (family_sums, family_sum, family_summable); here are a few further rules  *)
(* for them and the bridges to series over num.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 80 theorems of this file are kept.   *)

needs "Multivariate/gamma.ml";;
needs "100/dirichlet.ml";;
needs "FLT/mf_forms.ml";;
let mf_analysis_saved_interface = !the_interface;;
(* The sums of families over arbitrary index sets. The file is loaded behind *)
(* the line that saves the interface: it sets the priority of the complex    *)
(* numbers at its head, and the saved interface is put back at the end of    *)
(* this file.                                                                *)
needs "Multivariate/family_sums.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Sums over Z, as symmetric sums folded onto series over num.               *)
(* ------------------------------------------------------------------------- *)

let zfold = new_definition
 `zfold (f:int->complex) n = if n = 0 then f(&0) else f(&n) + f(--(&n))`;;

let zsums = new_definition
 `zsums (f:int->complex) l <=> (zfold f sums l) (from 0)`;;

let zsum = new_definition
 `zsum (f:int->complex) = @l. zsums f l`;;

(* ------------------------------------------------------------------------- *)
(* The nome on the upper half-plane.                                         *)
(* ------------------------------------------------------------------------- *)

let NORM_QNOME_1_LT = prove
 (`!w. w IN upper_halfplane ==> norm(nome (&1) w) < &1`,
  ASM_SMT_TAC[QNOME_IN_BALL; COMPLEX_IN_BALL_0]);;

(* ------------------------------------------------------------------------- *)
(* The sum over n in Z of (w+n)^(-k).                                        *)
(* ------------------------------------------------------------------------- *)

let lip = new_definition
 `lip k w = zsum (\n. inv((w + Cx(real_of_int n)) pow k))`;;

(* ------------------------------------------------------------------------- *)
(* Unordered sums of absolutely summable families over arbitrary index sets. *)
(* ------------------------------------------------------------------------- *)

let USUMS_USUM = prove
 (`!s f:A->real^N. family_summable s f ==> (f family_sums (family_sum s f)) s`,
  REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM]);;

(* ------------------------------------------------------------------------- *)
(* A bound for the norm of the sum.                                          *)
(* ------------------------------------------------------------------------- *)

let USUM_NORM_LE = prove
 (`!s f:A->real^N B.
        family_summable s f /\
        (!t. FINITE t /\ t SUBSET s ==> sum t (\x. norm(f x)) <= B)
        ==> norm(family_sum s f) <= B`,
  SIMP_TAC[FAMILY_SUM_NORM_LE]);;

(* ------------------------------------------------------------------------- *)
(* Bridges to series over num.                                               *)
(* ------------------------------------------------------------------------- *)

let USUM_SERIES = prove
 (`!s f:num->real^N. family_summable s f ==> (f sums (family_sum s f)) s`,
  MESON_TAC[FAMILY_SUMS_SERIES; USUMS_USUM]);;

let USUMMABLE_REAL_SUMMABLE = prove
 (`!s f:num->real^N g.
        real_summable s g /\ (!n. n IN s ==> norm(f n) <= g n)
        ==> family_summable s f`,
  REWRITE_TAC[REAL_SUMMABLE; o_DEF; FAMILY_SUMMABLE_COMPARISON_SERIES]);;

the_interface := mf_analysis_saved_interface;;
