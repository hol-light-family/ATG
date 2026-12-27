(* ========================================================================= *)
(* Small support on rigid realizations, for a general number field K.        *)
(* General version of RH/rh_resonance_seed_rigid_support.ml. If an           *)
(* available core test has spectrum at a momentum P on the interpretation of *)
(* an integral signal held on a cell, the support function of the cell is at *)
(* most 3/4 on rigid approximants of P.                                      *)
(*                                                                           *)
(*   ERH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE                           *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_core_test.ml and                              *)
(* RH/rh_clock_geometry_rigid.ml). The number field K is kh:A ring with      *)
(* number_field kh; a spectral algebra is (k, A, alg, spec) with             *)
(* rh_spectral_algebra k m A alg spec (k:K ring, A:B ring); a core test is   *)
(* (red, ph) with erh_core_test kh k A alg Es red ph, the labels being the   *)
(* carrier Es of the view V (hypothesis rh_view_carrier V = Es); that the    *)
(* core test is available is rh_core_test_available k spec m ph V, and its   *)
(* interpretation of x is erh_core_test_eval red ph x for x:idx->A. The      *)
(* signal x is integral: x e IN ring_carrier (ring_of_integers kh) for       *)
(* e IN Es. The cell U is a set with rh_cell U; that x is held on U is       *)
(* rh_view_holds_on (rh_view_center V) U x; that y has spectrum at P is      *)
(* P IN spec i y. The rigid approximants of P are the net                    *)
(* rh_momentum_rigid P on real^2, and the bound is asked eventually. The     *)
(* step from the vertices of the cell to its support function does not       *)
(* mention K: it is RH_CORE_TEST_RIGID_SUPPORT_LE of                         *)
(* RH/rh_resonance_seed_rigid_support.ml.                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_comparison_core_test.ml";;
needs "RH/rh_clock_geometry_rigid.ml";;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_resonance_seed_rigid_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE = prove
 (`!(kh:A ring) (k:K ring) m (A:B ring) alg spec Es red ph (V:(real^2)view)
    (U:real^2->bool) (x:idx->A) i (P:momentum).
        number_field kh /\ rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg Es red ph /\ rh_view_carrier V = Es /\
        rh_core_test_available k spec m ph V /\
        (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh)) /\
        rh_cell U /\ rh_view_holds_on (rh_view_center V) U x /\
        P IN spec i (erh_core_test_eval red ph x)
        ==> eventually (\p. rh_pl_fun (rh_cell_support U) p <= &3 / &4)
                       (rh_momentum_rigid P)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CORE_TEST_RIGID_SUPPORT_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:real^2` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM LIB_EREAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_view_holds (rh_view_center V) u (x:idx->A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_view_holds_on; RH_CELL_VERTICES_SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ERH_CORE_TEST_AVAILABLE_PASS) THEN
  ASM_SIMP_TAC[rh_spectral_algebra_pass] THEN
  MATCH_MP_TAC(SET_RULE `!s t (y:momentum). y IN s /\ s SUBSET t ==> y IN t`) THEN
  ASM_SMT_TAC[ERH_CORE_TEST_EVAL_HOM; rh_spectral_algebra]);;
