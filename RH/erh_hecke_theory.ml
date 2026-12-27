(* ========================================================================= *)
(* The analytic theory of the Hecke L-functions of finite-order Hecke        *)
(* characters: existence (meromorphic continuation, Euler product),          *)
(* excision of finitely many places, analyticity off 1, the normal form,     *)
(* nonvanishing for Re s > 1, the order at 1.                                *)
(*                                                                           *)
(* Hypotheses. Every theorem assumes number_field k and                      *)
(* finite_order_hecke_character k om, and FINITE S /\ S SUBSET               *)
(* tr_arith_fin_place k for the set S of omitted places.                     *)
(*                                                                           *)
(* Orders and meromorphy (see RH/erh_hecke_mero.ml): the normal form at      *)
(* a point is erh_hecke_mero_nf, the order is erh_hecke_mero_order;          *)
(* meromorphy is covered by the normal form ERH_HECKE_L_MERO_NF; that        *)
(* the order is finite is ERH_HECKE_L_NOT_EVENTUALLY_ZERO (the L-function    *)
(* vanishes on no punctured neighbourhood).                                  *)
(*                                                                           *)
(* The pole. The order at 1 is ERH_HECKE_L_ORDER_ONE; its consequence,       *)
(* analyticity at 1 for a nontrivial character, is stated separately (in     *)
(* ERH_HECKE_L_ANALYTIC). Nonvanishing on the line Re s = 1 is in            *)
(* RH/erh_hecke_prime.ml (ERH_HECKE_L_NONVANISHING), with the prime sums     *)
(* whose analysis proves it.                                                 *)
(*                                                                           *)
(* Proofs. The elementary facts rest on the specification lemmas at the      *)
(* end of RH/erh_hecke_l.ml. ERH_HECKE_L_EXISTS: for a nontrivial            *)
(* character ERH_TATE_EULER_L_NONTRIVIAL (RH/erh_tate_euler.ml), for the     *)
(* trivial one ERH_TATE_POLAR_L_EXISTS of RH/erh_tate_polar.ml; these use    *)
(* the Tate                                                                  *)
(* theory of FLT/tateglobal_zeta.ml and FLT/tateglobal_euler.ml.             *)
(* ERH_HECKE_L_ORDER_ONE: for a nontrivial character                         *)
(* ERH_HECKE_LAND_ORDER_ONE (RH/erh_hecke_land.ml), for the trivial one      *)
(* the pole of order 1 for S = {} and excision.                              *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/erh_hecke_l.ml";;
needs "RH/erh_tate_euler.ml";;
needs "RH/erh_tate_polar.ml";;
needs "RH/erh_hecke_land.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Existence of the L-function (meromorphic continuation, Euler product).    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Internal: the trivial character (ERH_TATE_POLAR_L_EXISTS of               *)
(* RH/erh_tate_polar.ml, the same statement).                                *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_L_EXISTS = prove
 (`!(k:A ring) om.
        number_field k /\ finite_order_hecke_character k om
        ==> ?f. erh_hecke_is_l k om {} f`,
  ASM_SMT_TAC[ERH_TATE_POLAR_L_EXISTS; ERH_TATE_EULER_L_NONTRIVIAL]);;

let ERH_HECKE_L_EMPTY_IS_L = prove
 (`!(k:A ring) om.
        number_field k /\ finite_order_hecke_character k om
        ==> erh_hecke_is_l k om {} (erh_hecke_l k om {})`,
  ASM_SMT_TAC[ERH_HECKE_L_EXISTS; ERH_HECKE_L_EQ]);;

let ERH_HECKE_L_IS_L = prove
 (`!(k:A ring) om S.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k
        ==> erh_hecke_is_l k om S (erh_hecke_l k om S)`,
  ASM_SMT_TAC[ERH_HECKE_IS_L_EXCISE; ERH_HECKE_L_EMPTY_IS_L; ERH_HECKE_L_EQ]);;

let ERH_HECKE_L_EXCISE = prove
 (`!(k:A ring) om S s.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k
        ==> erh_hecke_l k om S s =
            erh_hecke_l k om {} s * cproduct S (\P. erh_hecke_euler_den k om P s)`,
  ASM_SMT_TAC[ERH_HECKE_IS_L_EXCISE; ERH_HECKE_L_EMPTY_IS_L; ERH_HECKE_L_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the specification.                                        *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_L_EMPTY_EULER_PRODUCT = prove
 (`!(k:A ring) om s.
        number_field k /\ finite_order_hecke_character k om /\ &1 < Re s
        ==> ((\P. inv(erh_hecke_euler_den k om P s))
             family_products erh_hecke_l k om {} s) (tr_arith_fin_place k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_HECKE_L_EMPTY_IS_L) THEN
  ASM_SIMP_TAC[erh_hecke_is_l; NOT_IN_EMPTY]);;

let ERH_HECKE_L_ANALYTIC_OFF_ONE = prove
 (`!(k:A ring) om S s.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\ ~(s = Cx(&1))
        ==> erh_hecke_l k om S analytic_on {s}`,
  ASM_SMT_TAC[ERH_HECKE_L_IS_L; erh_hecke_is_l]);;

let ERH_HECKE_L_MERO_NF = prove
 (`!(k:A ring) om S z.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k
        ==> erh_hecke_mero_nf (erh_hecke_l k om S) z`,
  ASM_SMT_TAC[ERH_HECKE_L_IS_L; erh_hecke_is_l; ERH_HECKE_MERO_NF_ANALYTIC]);;

(* ------------------------------------------------------------------------- *)
(* Nonvanishing in the half-plane of absolute convergence; Euler factors.    *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_L_NONZERO = prove
 (`!(k:A ring) om S s.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\ &1 < Re s
        ==> ~(erh_hecke_l k om S s = Cx(&0))`,
  ASM_SMT_TAC[ERH_HECKE_IS_L_NONZERO; ERH_HECKE_L_IS_L]);;

let ERH_HECKE_L_ORDER_ONE = prove
 (`!(k:A ring) om S.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k
        ==> erh_hecke_mero_order (erh_hecke_l k om S) (Cx(&1)) =
            if erh_hecke_trivial k om then --(&1) else &0`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[ERH_HECKE_LAND_ORDER_ONE]] THEN
  MP_TAC(SPEC_ALL ERH_HECKE_L_EMPTY_IS_L) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `erh_hecke_mero_order (erh_hecke_l (k:A ring) om {}) (Cx(&1)) = --(&1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_TATE_POLAR_L_EXISTS; ERH_HECKE_L_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_hecke_l (k:A ring) om S =
    (\w. erh_hecke_l k om {} w * cproduct S (\P. erh_hecke_euler_den k om P w))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; ERH_HECKE_L_EXCISE]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`erh_hecke_l (k:A ring) om {}`;
                 `\w. cproduct S (\P. erh_hecke_euler_den (k:A ring) om P w)`;
                 `Cx(&1)`] ERH_HECKE_L_ORDER_MUL_ANALYTIC) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `erh_hecke_is_l (k:A ring) om {} (erh_hecke_l k om {})` THEN
  REWRITE_TAC[erh_hecke_is_l; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. cproduct S (\P. erh_hecke_euler_den (k:A ring) om P s))
    holomorphic_on (:complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN ASM_SMT_TAC[ERH_HECKE_EULER_DEN_HOLOMORPHIC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC ERH_HECKE_MERO_NOT_EVENTUALLY_ZERO THEN
    MAP_EVERY EXISTS_TAC [`Cx(&1)`; `Cx(&2)`] THEN
    ASM_SMT_TAC[ETA_AX; ERH_HECKE_IS_L_NONZERO;
      ERH_HECKE_L_EMPTY_IS_L; RE_CX];
    ASM_SMT_TAC[ANALYTIC_ON_SUBSET; ANALYTIC_ON_OPEN; OPEN_UNIV];
    ASM_SMT_TAC[CPRODUCT_EQ_0; ERH_HECKE_L_DEN_NONZERO; RE_CX]]);;

let ERH_HECKE_L_NOT_EVENTUALLY_ZERO = prove
 (`!(k:A ring) om S z.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k
        ==> ~(eventually (\w. erh_hecke_l k om S w = Cx(&0)) (at z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ERH_HECKE_MERO_NOT_EVENTUALLY_ZERO THEN
  MAP_EVERY EXISTS_TAC [`Cx(&1)`; `Cx(&2)`] THEN
  ASM_SIMP_TAC[ETA_AX; ERH_HECKE_L_ANALYTIC_OFF_ONE; ERH_HECKE_L_NONZERO;
               RE_CX; CX_INJ; REAL_OF_NUM_LT; REAL_OF_NUM_EQ; ARITH]);;

let ERH_HECKE_L_ANALYTIC = prove
 (`!(k:A ring) om S s.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        (erh_hecke_trivial k om ==> ~(s = Cx(&1)))
        ==> erh_hecke_l k om S analytic_on {s}`,
  ASM_SMT_TAC[ERH_HECKE_MERO_NF_ORDER_ANALYTIC; ERH_HECKE_L_MERO_NF; ERH_HECKE_L_ORDER_ONE;
    ERH_HECKE_L_ANALYTIC_OFF_ONE]);;

let ERH_HECKE_RES_ONE = prove
 (`!(k:A ring) om.
        number_field k /\ finite_order_hecke_character k om
        ==> erh_hecke_res k om (Cx(&1)) =
            if erh_hecke_trivial k om then &1 else &0`,
  ASM_SMT_TAC[erh_hecke_res; ERH_HECKE_L_ORDER_ONE; FINITE_EMPTY]);;
