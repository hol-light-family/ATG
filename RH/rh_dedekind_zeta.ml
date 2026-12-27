(* ========================================================================= *)
(* An entire continuation of the pole-removed zeta function of Q, and the    *)
(* meromorphic function obtained by restoring the pole at 1.                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - K = Q: the Dedekind zeta function of Q is riemann_zeta                 *)
(*    (Multivariate/zeta.ml) on Re s > 1, so rh_is_continuation takes no     *)
(*    field argument.                                                        *)
(*  - Entire is  g holomorphic_on (:complex).                                *)
(*  - HOL has no meromorphic order. The properties of the continuation are   *)
(*    stated without it: the zeros of rh_meromorphic_zeta g away from 1 are  *)
(*    those of g (RH_MEROMORPHIC_ZETA_ZERO_IFF).                             *)
(*  - Division by zero is 0, so rh_meromorphic_zeta g 1 = 0.                 *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/zeta.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Entire continuations of the pole-removed zeta function of Q.              *)
(* ------------------------------------------------------------------------- *)

let rh_is_continuation = new_definition
 `rh_is_continuation (g:complex->complex) <=>
        g holomorphic_on (:complex) /\
        ~(g(Cx(&1)) = Cx(&0)) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * riemann_zeta s)`;;

(* ------------------------------------------------------------------------- *)
(* The function with the pole restored.                                      *)
(* ------------------------------------------------------------------------- *)

let rh_meromorphic_zeta = new_definition
 `rh_meromorphic_zeta (g:complex->complex) (s:complex) = g s / (s - Cx(&1))`;;

let RH_MEROMORPHIC_ZETA_ZERO_IFF = prove
 (`!(g:complex->complex) s.
        ~(s = Cx(&1))
        ==> (rh_meromorphic_zeta g s = Cx(&0) <=> g s = Cx(&0))`,
  ASM_SMT_TAC[rh_meromorphic_zeta; complex_div; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0;
    COMPLEX_SUB_0]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness: the right half-plane condition determines an entire function. *)
(* ------------------------------------------------------------------------- *)

let RH_IS_CONTINUATION_EQ_OF_AGREES = prove
 (`!(g:complex->complex) (f:complex->complex).
        rh_is_continuation g /\
        f holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> f s = (s - Cx(&1)) * riemann_zeta s)
        ==> g = f`,
  REWRITE_TAC[rh_is_continuation] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPECL [`\z:complex. g z - f z`; `(:complex)`;
                 `{z:complex | &1 < Re z}`; `Cx(&2)`] ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[IN_UNIV; OPEN_UNIV; CONNECTED_UNIV; SUBSET_UNIV] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LIMPT_OF_OPEN THEN
    REWRITE_TAC[IN_ELIM_THM; RE_CX; GSYM real_gt; OPEN_HALFSPACE_RE_GT] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_SUB_REFL]]);;

let RH_IS_CONTINUATION_UNIQUE = prove
 (`!(g:complex->complex) (f:complex->complex).
        rh_is_continuation g /\ rh_is_continuation f ==> g = f`,
  ASM_SMT_TAC[RH_IS_CONTINUATION_EQ_OF_AGREES; rh_is_continuation]);;
