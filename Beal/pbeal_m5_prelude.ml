(* ========================================================================= *)
(* Prerequisites of the files Beal/pbeal_m5_*.ml beyond the context of       *)
(* Beal/pbeal_m4_prelude.ml.                                                 *)
(*                                                                           *)
(* Purpose: every file Beal/pbeal_m5_*.ml starts with                        *)
(*   needs "Beal/pbeal_prelude.ml";;  needs "Beal/pbeal_m4_prelude.ml";;     *)
(*   needs "Beal/pbeal_m5_prelude.ml";;                                      *)
(* so that all of them parse and prove against the same context. This file   *)
(* only loads library files; it defines nothing.                             *)
(*                                                                           *)
(* Contents, beyond Beal/pbeal_m4_prelude.ml:                                *)
(* - Multivariate/rmatrix_posdef.ml (with Library/rmatrix.ml,                *)
(*   Library/products.ml, Multivariate/complex_ring.ml): hermitian positive  *)
(*   definite matrices over complex_ring indexed by a finite set, the form   *)
(*   rmatrix_form, Schur complements and Gram matrices.                      *)
(* - Multivariate/rmatrix_spectral.ml: the units of complex_ring             *)
(*   (COMPLEX_RING_UNIT).                                                    *)
(* - Multivariate/rmatrix_minors.ml: the determinant of a block triangular   *)
(*   complex matrix (RING_DET_COMPLEX_BLOCK_TRIANGULAR).                     *)
(* - Multivariate/rmatrix_qr.ml: triangular complex matrices for an order    *)
(*   given by a function into the reals (RING_DET_COMPLEX_TRIANGULAR),       *)
(*   the Cholesky factorisation.                                             *)
(* The determinant library Library/ring_det.ml (RING_DET_MUL,                *)
(* RING_DET_LOWERTRIANGULAR, RING_DET_UPPERTRIANGULAR, RING_DET_DIAGONAL)    *)
(* and the Cauchy-Binet formula (Library/rmatrix_cauchy_binet.ml) are        *)
(* already in the base context.                                              *)
(*                                                                           *)
(* type_invention_error is cleared before each file, as in                   *)
(* Beal/pbeal_m4_prelude.ml. Priority at the end: num.                       *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;

type_invention_error := false;;
needs "Multivariate/rmatrix_posdef.ml";;
type_invention_error := false;;
needs "Multivariate/rmatrix_spectral.ml";;
type_invention_error := false;;
needs "Multivariate/rmatrix_minors.ml";;
type_invention_error := false;;
needs "Multivariate/rmatrix_qr.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;
