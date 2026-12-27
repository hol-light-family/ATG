(* ========================================================================= *)
(* The critical-line statement for Q (rh_critical_line), the Riemann         *)
(* hypothesis in the tree's inline form (rh_riemann_hypothesis), and their   *)
(* equivalence (RH_CRITICAL_LINE_EQ_RIEMANN_HYPOTHESIS).                     *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - rh_critical_line is the critical-line statement in the case K = Q;     *)
(*    the zeta function of Q is riemann_zeta by construction.                *)
(*  - rh_riemann_hypothesis is the statement that the main theorem proves    *)
(*    (RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml).              *)
(*  - The file gives an explicit continuation, rh_zeta_continuation          *)
(*    (RH_IS_CONTINUATION_ZETA_CONTINUATION), and both directions of the     *)
(*    equivalence (RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS and its converse in   *)
(*    RH_CRITICAL_LINE_EQ_RIEMANN_HYPOTHESIS).                               *)
(*  - RH_NONTRIVIAL_ZERO_IN_STRIP excludes the zeros s = -2 (n + 1).         *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
needs "RH/rh_dedekind_zeta.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Riemann hypothesis, in the tree's inline form.                        *)
(* ------------------------------------------------------------------------- *)

let rh_riemann_hypothesis = new_definition
 `rh_riemann_hypothesis <=>
        !s. riemann_zeta s = Cx(&0) /\ &0 < Re s /\ Re s < &1
            ==> Re s = &1 / &2`;;

(* ------------------------------------------------------------------------- *)
(* The critical-line statement, case K = Q.                                  *)
(* ------------------------------------------------------------------------- *)

let rh_critical_line = new_definition
 `rh_critical_line <=>
        ?g:complex->complex.
            g holomorphic_on (:complex) /\
            ~(g(Cx(&1)) = Cx(&0)) /\
            (!s. &1 < Re s ==> g s = (s - Cx(&1)) * riemann_zeta s) /\
            (!s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0) ==> Re s = &1 / &2)`;;

(* ------------------------------------------------------------------------- *)
(* The entire continuation of (s - 1) zeta(s); its value at 1 is 1.          *)
(* ------------------------------------------------------------------------- *)

let rh_zeta_continuation = new_definition
 `rh_zeta_continuation (s:complex) =
        (s - Cx(&1)) * (riemann_zeta s - inv(s - Cx(&1))) + Cx(&1)`;;

let RH_IS_CONTINUATION_ZETA_CONTINUATION = prove
 (`rh_is_continuation rh_zeta_continuation`,
  REWRITE_TAC[rh_is_continuation] THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
    ASM_SIMP_TAC[rh_zeta_continuation; HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_CONST;
      HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE;
      HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID];
    ASM_SMT_TAC[rh_zeta_continuation; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_LID; CX_INJ];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[rh_zeta_continuation] THEN
    SUBGOAL_THEN `~(s = Cx(&1))` MP_TAC THENL
     [ASM_SMT_TAC[RE_CX];
      CONV_TAC COMPLEX_FIELD]]);;

let RH_IS_CONTINUATION_MEROMORPHIC_ZETA_EQ_RIEMANN_ZETA = prove
 (`!(g:complex->complex) s.
        rh_is_continuation g /\ ~(s = Cx(&1))
        ==> rh_meromorphic_zeta g s = riemann_zeta s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `g = rh_zeta_continuation` SUBST1_TAC THENL
   [ASM_MESON_TAC[RH_IS_CONTINUATION_UNIQUE;
                  RH_IS_CONTINUATION_ZETA_CONTINUATION];
    REWRITE_TAC[rh_meromorphic_zeta; rh_zeta_continuation] THEN
    UNDISCH_TAC `~(s = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD]);;

(* Zeros in the closed left half-plane are the trivial zeros.                *)

let RH_RATIONAL_ZETA_EQ_0_LEFT = prove
 (`!s. Re s <= &0
       ==> (riemann_zeta s = Cx(&0) <=> ?n. 1 <= n /\ s = --Cx(&(2 * n)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC; MESON_TAC[RIEMANN_ZETA_NEG_EVEN]] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `s = Cx(&0)` THENL
   [ASM_REWRITE_TAC[RIEMANN_ZETA_0] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[RIEMANN_ZETA_FUNCTIONAL_EQUATION; COMPLEX_NEG_0; RE_CX;
    CGAMMA_NONZERO_RE_POS; RE_DIV_CX; RE_SUB; ZETA_NONZERO; CPOW_EQ_0; PI_NZ;
    COMPLEX_ENTIRE]);;

let RH_NONTRIVIAL_ZERO_IN_STRIP = prove
 (`!s. riemann_zeta s = Cx(&0) /\
       ~(?n. s = --Cx(&2) * (Cx(&n) + Cx(&1)))
       ==> &0 < Re s /\ Re s < &1`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_RATIONAL_ZETA_EQ_0_LEFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN EXISTS_TAC `n - 1` THEN
    ASM_SMT_TAC[CX_ADD; CX_NEG; CX_MUL];
    ASM_SMT_TAC[ZETA_NONZERO]]);;

let RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS = prove
 (`rh_critical_line ==> rh_riemann_hypothesis`,
  REWRITE_TAC[rh_critical_line; rh_riemann_hypothesis] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `g = rh_zeta_continuation` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC RH_IS_CONTINUATION_UNIQUE THEN
    ASM_REWRITE_TAC[RH_IS_CONTINUATION_ZETA_CONTINUATION; rh_is_continuation];
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[rh_zeta_continuation] THEN
  SUBGOAL_THEN `~(s = Cx(&1))` MP_TAC THENL
   [ASM_SMT_TAC[RE_CX];
    UNDISCH_TAC `riemann_zeta s = Cx(&0)` THEN CONV_TAC COMPLEX_FIELD]);;

let RH_CRITICAL_LINE_EQ_RIEMANN_HYPOTHESIS = prove
 (`rh_critical_line <=> rh_riemann_hypothesis`,
  EQ_TAC THEN REWRITE_TAC[RH_CRITICAL_LINE_RIEMANN_HYPOTHESIS; rh_critical_line;
    rh_riemann_hypothesis] THEN DISCH_TAC THEN
  EXISTS_TAC `rh_zeta_continuation` THEN
  MP_TAC RH_IS_CONTINUATION_ZETA_CONTINUATION THEN
  REWRITE_TAC[rh_is_continuation] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(s = Cx(&1))` MP_TAC THENL
   [ASM_SMT_TAC[];
    UNDISCH_TAC `rh_zeta_continuation s = Cx(&0)` THEN
    REWRITE_TAC[rh_zeta_continuation] THEN CONV_TAC COMPLEX_FIELD]);;
