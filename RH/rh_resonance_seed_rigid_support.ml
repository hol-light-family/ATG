(* ========================================================================= *)
(* Small support on rigid realizations. If an available core test has        *)
(* spectrum at a momentum P on the interpretation of a signal held on a      *)
(* cell, the support function of the cell is at most 3/4 on rigid            *)
(* approximants of P.                                                        *)
(*                                                                           *)
(*   RH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE                            *)
(*                                                                           *)
(* Encoding (K = Q, so O_K is the integers; RH/rh_comparison_core_test.ml    *)
(* and RH/rh_clock_geometry_rigid.ml). A spectral algebra is                 *)
(* (k, A, alg, spec) with rh_spectral_algebra k m A alg spec (polymorphic    *)
(* in the types of k and A); a core test is (red, ph) with                   *)
(* rh_core_test k A alg Es red ph, the labels being the carrier Es of the    *)
(* view V (hypothesis rh_view_carrier V = Es, as in                          *)
(* RH/rh_comparison_core_test.ml); that the core test is available is        *)
(* rh_core_test_available k spec m ph V, and its interpretation of x is      *)
(* rh_core_test_eval red ph x for x:idx->int. The cell U is a set with       *)
(* rh_cell U; that x is held on U is rh_view_holds_on (rh_view_center V) U   *)
(* x; that y has spectrum at P is P IN spec i y. The rigid approximants of   *)
(* P are the net rh_momentum_rigid P on real^2, and the bound is asked       *)
(* eventually.                                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_core_test.ml";;
needs "RH/rh_clock_geometry_rigid.ml";;
needs "RH/rh_price_geometry_cell.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A cell whose vertices all have coordinate at most 3/4 at the momentum P   *)
(* has support at most 3/4 on the rigid approximants of P.                   *)

let RH_CORE_TEST_RIGID_SUPPORT_LE = prove
 (`!(U:real^2->bool) (P:momentum).
        rh_cell U /\
        (!u. u IN rh_cell_vertices U
             ==> lib_ereal_le (rh_momentum_coord P u) (lib_ereal(&3 / &4)))
        ==> eventually (\p. rh_pl_fun (rh_cell_support U) p <= &3 / &4)
                       (rh_momentum_rigid P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `eventually
      (\p:real^2. !u. u IN rh_cell_vertices U
                      ==> lib_ereal_le (rh_momentum_coord (rh_momentum_of p) u)
                                       (lib_ereal(&3 / &4)))
      (rh_momentum_rigid P)`
  MP_TAC THENL
   [ASM_SIMP_TAC[EVENTUALLY_FORALL; RH_CELL_FINITE_VERTICES;
                 RH_CELL_VERTICES_NONEMPTY] THEN
    ASM_SMT_TAC[RH_MOMENTUM_STABLE_EVENTUALLY; RH_MOMENTUM_STABLE_OBS_COORD;
      rh_momentum_stable_obs];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_MOMENTUM_OF_COORD; LIB_EREAL_LE; RH_CELL_SUPPORT_APPLY_LEMMA;
    REAL_SUP_LE_FINITE; FINITE_IMAGE; RH_CELL_FINITE_VERTICES; IMAGE_EQ_EMPTY;
    RH_CELL_VERTICES_NONEMPTY; FORALL_IN_IMAGE]);;

let RH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE = prove
 (`!(k:K ring) m (A:B ring) alg spec Es red ph (V:(real^2)view)
    (U:real^2->bool) (x:idx->int) i (P:momentum).
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg Es red ph /\ rh_view_carrier V = Es /\
        rh_core_test_available k spec m ph V /\
        rh_cell U /\ rh_view_holds_on (rh_view_center V) U x /\
        P IN spec i (rh_core_test_eval red ph x)
        ==> eventually (\p. rh_pl_fun (rh_cell_support U) p <= &3 / &4)
                       (rh_momentum_rigid P)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CORE_TEST_RIGID_SUPPORT_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:real^2` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM LIB_EREAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_view_holds (rh_view_center V) u (x:idx->int)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_view_holds_on; RH_CELL_VERTICES_SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_CORE_TEST_AVAILABLE_PASS) THEN
  ASM_SIMP_TAC[rh_spectral_algebra_pass] THEN
  MATCH_MP_TAC(SET_RULE `!s t (y:momentum). y IN s /\ s SUBSET t ==> y IN t`) THEN
  ASM_SMT_TAC[RH_CORE_TEST_EVAL_HOM; rh_spectral_algebra]);;
