(* ========================================================================= *)
(* The modularity of the twisted traces of the completed zeta function on    *)
(* X_0(32) over the Heegner forms of level 32.                               *)
(*                                                                           *)
(* For squarefree d0 = 7 (mod 8) and r with r^2 = -d0 (mod 128) let          *)
(* I_h(w) = heegner_theta_lift d0 r h w be the integral over Gamma_0(32)\H   *)
(* of Zs = tyz_zeta_hat against the theta kernel of Kudla and Millson on the *)
(* binary quadratic forms (a,b,c) with 32 | a and b = r h (mod 64), twisted  *)
(* by the genus character of -d0, and let t(d,h) = heegner_twisted_trace d0  *)
(* r d h be the twisted traces of Zs over the Heegner forms of discriminant  *)
(* -d0 d. With e(x) = exp(2 pi i x) and p(h) = i sqrt(d0) for h = r,         *)
(* -i sqrt(d0) for h = -r (mod 64) and 0 otherwise:                          *)
(*                                                                           *)
(*   HEEGNER_THETA_LIFT_COEFF_SUMMABLE                                       *)
(*     the Fourier coefficients of w |-> I_h(128 w) on every horocycle are   *)
(*     absolutely summable                                                   *)
(*   HEEGNER_THETA_LIFT_FOURIER_SERIES                                       *)
(*     I_h(w) is the sum over all integers n of A(n,h) e(n w / 128), where   *)
(*     A(n,h) = heegner_lift_coeff d0 r h n (Im w)                           *)
(*   HEEGNER_THETA_LIFT_EXPANSION                                            *)
(*     I_h(w) = sum_{d >= 1} t(d,h) e(d w / 128) + p(h) e(-d0 w / 128)       *)
(*   HEEGNER_THETA_LIFT_WEAK_FORM                                            *)
(*     I is a weakly holomorphic vector valued modular form of weight 3/2    *)
(*     for the Weil representation of Z/64 with the form x^2 / 128           *)
(*     (dweil_weak_form 32 (&3))                                             *)
(*   HEEGNER_TRACE_FORM                                                      *)
(*     so there is such a form with these expansions: the twisted traces     *)
(*     are the coefficients of a weakly holomorphic modular form             *)
(*                                                                           *)
(* The proof. The function f(w) = I_h(128 w) is continuous on the upper      *)
(* half-plane and has the period 1 (HEEGNER_THETA_LIFT_CONTINUOUS,           *)
(* HEEGNER_THETA_LIFT_PERIODIC). Its Fourier coefficient of index n on the   *)
(* horocycle of height y is c_n(y) = exp(-2 pi n y) A(n,h)                   *)
(* (HEEGNER_THETA_LIFT_FOURIER), and A(n,h) does not depend on the height    *)
(* (HEEGNER_LIFT_COEFF_CONSTANT). Hence c_n(y) = exp(-2 pi n (y - y'))       *)
(* c_n(y') for all y, y' > 0 (HTF_COEFF_SHIFT), and c_n(y') is bounded by    *)
(* the maximum B(y') of |f| on the horocycle of height y'                    *)
(* (HOROCYCLE_COEFFICIENT_BOUND). With y' = y / 2 for n >= 0 and y' = 2 y    *)
(* for n < 0 this gives |c_n(y)| <= (B(y / 2) + B(2 y)) exp(-pi y |n|):      *)
(* the first statement. So f is the sum of its Fourier series on every       *)
(* horocycle (HOROCYCLE_COEFFICIENT_FAMILY_SUMS): the second statement. The  *)
(* coefficients of index n >= 1 are the traces (HEEGNER_LIFT_COEFF_TRACE),   *)
(* the coefficient of index -d0 is p(h) and those of the other indices       *)
(* n <= 0 vanish (HEEGNER_LIFT_COEFF_PRINCIPAL): the third statement. With   *)
(* the two transformation laws of I (HEEGNER_THETA_LIFT_AUTOMORPHIC) the     *)
(* expansion makes I a weakly holomorphic form (DWEIL_WEAK_FORM_SERIES).     *)
(*                                                                           *)
(* Sources: J. H. Bruinier and J. Funke, "Traces of CM values of modular     *)
(* functions" (the theta lift and its Fourier expansion); C. Alfes and       *)
(* S. Ehlen, "Twisted traces of CM values of weak Maass forms" (the twisted  *)
(* lift as a vector valued form of weight 3/2); C. Alfes, M. Griffin,        *)
(* K. Ono and L. Rolen, "Weierstrass mock modular forms and elliptic         *)
(* curves" (the function zeta_hat o F and its traces); J. H. Bruinier and    *)
(* K. Ono, "Heegner divisors, L-functions and harmonic weak Maass forms".    *)
(* ========================================================================= *)

needs "Congruent/heegnerliftgreen.ml";;
needs "Congruent/lifttraces.ml";;
needs "Congruent/liftprincipal.ml";;
needs "Modular/horocycle_decay.ml";;
needs "Multivariate/family_sums.ml";;
needs "Modular/horocycle_coefficients.ml";;
needs "Modular/weil_representation.ml";;
needs "Congruent/heegnertraces.ml";;
needs "Congruent/heegnerlift.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The function w |-> I_h(128 w): continuity and the period 1.               *)
(* ------------------------------------------------------------------------- *)

let HTF_SCALED_CONTINUOUS = prove
 (`!d0 r h. squarefree d0 /\ (d0 == 7) (mod 8)
            ==> (\w. heegner_theta_lift d0 r h (Cx(&128) * w)) continuous_on
                upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w. heegner_theta_lift d0 r h (Cx(&128) * w)) =
    heegner_theta_lift d0 r h o (\w. Cx(&128) * w)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_ON_COMPLEX_LMUL; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[HEEGNER_THETA_LIFT_CONTINUOUS; SUBSET; FORALL_IN_IMAGE;
      IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    REAL_ARITH_TAC]);;

let HTF_SCALED_PERIODIC = prove
 (`!d0 r h z.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ z IN upper_halfplane
        ==> heegner_theta_lift d0 r h (Cx(&128) * (z + Cx(&1))) =
            heegner_theta_lift d0 r h (Cx(&128) * z)`,
  ASM_SMT_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RID;
    HEEGNER_THETA_LIFT_PERIODIC; IN_UPPER_HALFPLANE; IM_MUL_CX]);;

(* ------------------------------------------------------------------------- *)
(* A continuous function on the upper half-plane is bounded on a period of   *)
(* every horocycle.                                                          *)
(* ------------------------------------------------------------------------- *)

let HTF_HOROCYCLE_BOUNDED = prove
 (`!f:complex->complex y.
        f continuous_on upper_halfplane /\ &0 < y
        ==> ?B. !x. &0 <= x /\ x <= &1
                    ==> norm(f(Cx x + ii * Cx y)) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^1. (f:complex->complex)(Cx(drop x) + ii * Cx y)`;
    `interval[vec 0:real^1,vec 1]`] COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_HOROCYCLE; COMPACT_INTERVAL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_INTERVAL_1; DROP_VEC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[LIFT_DROP]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier coefficients on two horocycles, and their summability.        *)
(* ------------------------------------------------------------------------- *)

let HTF_COEFF_SHIFT = prove
 (`!d0 r h n y y'.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ &0 < y /\ &0 < y'
        ==> horocycle_coefficient
              (\w. heegner_theta_lift d0 r h (Cx(&128) * w)) n y =
            Cx(exp(--(&2 * pi * real_of_int n * (y - y')))) *
            horocycle_coefficient
              (\w. heegner_theta_lift d0 r h (Cx(&128) * w)) n y'`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HEEGNER_THETA_LIFT_FOURIER] THEN
  SUBGOAL_THEN
   `heegner_lift_coeff d0 r h n (&128 * y) =
    heegner_lift_coeff d0 r h n (&128 * y')`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HEEGNER_LIFT_COEFF_CONSTANT THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL; GSYM REAL_EXP_ADD] THEN
  ASM_SMT_TAC[]);;

let HEEGNER_THETA_LIFT_COEFF_SUMMABLE = prove
 (`!d0 r h y.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ &0 < y
        ==> family_summable (:int)
              (\n. horocycle_coefficient
                     (\w. heegner_theta_lift d0 r h (Cx(&128) * w)) n y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTF_SCALED_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\w. heegner_theta_lift d0 r h (Cx(&128) * w)`; `y / &2`]
   HTF_HOROCYCLE_BOUNDED) THEN
  MP_TAC(ISPECL
   [`\w. heegner_theta_lift d0 r h (Cx(&128) * w)`; `&2 * y`]
   HTF_HOROCYCLE_BOUNDED) THEN
  ASM_SIMP_TAC[REAL_HALF; REAL_ARITH `&0 < y ==> &0 < &2 * y`] THEN
  DISCH_THEN(X_CHOOSE_TAC `B2:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `B1:real`) THEN
  MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
  EXISTS_TAC
   `\n:int. (abs B1 + abs B2) * exp(--((pi * y) * abs(real_of_int n)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN ASM_SMT_TAC[FAMILY_SUMMABLE_CMUL;
     FAMILY_SUMMABLE_EXP_NEG_ABS_INT; REAL_LT_MUL; PI_POS];
    ALL_TAC] THEN
  X_GEN_TAC `n:int` THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[] THEN
  DISJ_CASES_TAC(REAL_ARITH
   `&0 <= real_of_int n \/ real_of_int n < &0`)
  THENL
   [MP_TAC(SPECL
     [`d0:num`; `r:int`; `h:int`; `n:int`; `y:real`; `y / &2`]
     HTF_COEFF_SHIFT) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
    SUBGOAL_THEN
     `--(&2 * pi * real_of_int n * (y - y / &2)) =
      --((pi * y) * abs(real_of_int n))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE;
      HOROCYCLE_COEFFICIENT_BOUND];
    MP_TAC(SPECL
     [`d0:num`; `r:int`; `h:int`; `n:int`; `y:real`; `&2 * y`]
     HTF_COEFF_SHIFT) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> &0 < &2 * y`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_EXP_POS_LE; NORM_POS_LE; REAL_EXP_MONO_LE] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `x < &0 ==> abs x = --x`] THEN
      ASM_SMT_TAC[REAL_LE_MUL; PI_POS];
      ASM_SMT_TAC[HOROCYCLE_COEFFICIENT_BOUND]]]);;

(* ------------------------------------------------------------------------- *)
(* The lift is the sum of its Fourier series.                                *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_THETA_LIFT_FOURIER_SERIES = prove
 (`!d0 r h w.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ w IN upper_halfplane
        ==> ((\n. heegner_lift_coeff d0 r h n (Im w) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n / &128) * w))
             family_sums heegner_theta_lift d0 r h w) (:int)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im w / &128` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. heegner_theta_lift d0 r h (Cx(&128) * w)`;
    `Im w / &128`; `Re w / &128`] HOROCYCLE_COEFFICIENT_FAMILY_SUMS) THEN
  ASM_SIMP_TAC[HTF_SCALED_CONTINUOUS; HTF_SCALED_PERIODIC;
               HEEGNER_THETA_LIFT_COEFF_SUMMABLE] THEN
  SUBGOAL_THEN
   `Cx(&128) * (Cx(Re w / &128) + ii * Cx(Im w / &128)) = w`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [COMPLEX_EXPAND] THEN
    REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `n:int` THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[HEEGNER_THETA_LIFT_FOURIER; REAL_ARITH `&128 * x / &128 = x`;
    CX_EXP] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(e1:complex) * e2 = e3 ==> (e1 * a) * e2 = a * e3`) THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `w = Cx(Re w) + ii * Cx(Im w)`
   (fun th -> GEN_REWRITE_TAC
     (RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV) [th])
  THENL [REWRITE_TAC[GSYM COMPLEX_EXPAND]; ALL_TAC] THEN
  REWRITE_TAC[CX_NEG; CX_MUL; CX_DIV] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The expansion: the traces and the principal part.                         *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_THETA_LIFT_EXPANSION = prove
 (`!d0 r h w.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ w IN upper_halfplane
        ==> ((\d. heegner_twisted_trace d0 r d h *
                  cexp(Cx(&2) * Cx pi * ii * Cx(&d / &128) * w))
             sums
             (heegner_theta_lift d0 r h w -
              (if (h == r) (mod &64)
               then ii * Cx(sqrt(&d0))
               else if (h == --r) (mod &64)
               then --(ii * Cx(sqrt(&d0)))
               else Cx(&0)) *
              cexp(--(Cx(&2) * Cx pi * ii * Cx(&d0 / &128) * w))))
            (from 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [IN_UPPER_HALFPLANE]) THEN
  ABBREV_TAC
   `K = if (h:int == r) (mod &64) then ii * Cx(sqrt(&d0))
        else if (h == --r) (mod &64) then --(ii * Cx(sqrt(&d0)))
        else Cx(&0)` THEN
  SUBGOAL_THEN `~(d0 = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HEEGNER_THETA_LIFT_FOURIER_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_INT_SERIES) THEN
  ASM_SIMP_TAC[HEEGNER_LIFT_COEFF_PRINCIPAL; INT_NEG_LE0; INT_POS; INT_EQ_NEG2;
    INT_OF_NUM_EQ; INT_ARITH `(&0:int) = --x <=> x = &0`; COMPLEX_MUL_LZERO;
    COMPLEX_SUB_RZERO; int_neg_th; int_of_num_th;
    REAL_ARITH `-- x / &128 = --(x / &128)`; CX_NEG; COMPLEX_MUL_RNEG;
    COMPLEX_MUL_LNEG] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\n. (if n = d0 then K else Cx(&0)) *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(&n / &128) * w))`;
    `K * cexp(--(Cx(&2) * Cx pi * ii * Cx(&d0 / &128) * w))`] o
   MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] SERIES_SUB)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC `{d0:num}` THEN
    REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_FROM; IN_SING; VSUM_SING] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(a:complex) = t ==> (a * e + y) - y = t * e`) THEN
  ASM_SMT_TAC[HEEGNER_LIFT_COEFF_TRACE]);;

(* ------------------------------------------------------------------------- *)
(* The lift is a weakly holomorphic vector valued form of weight 3/2, and    *)
(* the traces are its coefficients.                                          *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_THETA_LIFT_WEAK_FORM = prove
 (`!d0 r. squarefree d0 /\ (d0 == 7) (mod 8) /\
          (r pow 2 == -- &d0) (mod &128)
          ==> dweil_weak_form 32 (&3) (heegner_theta_lift d0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`32`; `&3:int`; `heegner_theta_lift d0 r`;
    `\(h:int) (d:num). heegner_twisted_trace d0 r d h`;
    `\h:int. if (h == r) (mod &64) then ii * Cx(sqrt(&d0))
             else if (h == --r) (mod &64) then --(ii * Cx(sqrt(&d0)))
             else Cx(&0)`;
    `d0:num`] DWEIL_WEAK_FORM_SERIES) THEN
  ASM_SMT_TAC[HEEGNER_THETA_LIFT_AUTOMORPHIC; HEEGNER_THETA_LIFT_EXPANSION]);;

let HEEGNER_TRACE_FORM = prove
 (`!d0 r. squarefree d0 /\ (d0 == 7) (mod 8) /\
          (r pow 2 == -- &d0) (mod &128)
          ==> ?f. dweil_weak_form 32 (&3) f /\
                  !h z. z IN upper_halfplane
                        ==> ((\d. heegner_twisted_trace d0 r d h *
                                  cexp(Cx(&2) * Cx pi * ii *
                                       Cx(&d / &128) * z))
                             sums
                             (f h z -
                              (if (h == r) (mod &64)
                               then ii * Cx(sqrt(&d0))
                               else if (h == --r) (mod &64)
                               then --(ii * Cx(sqrt(&d0)))
                               else Cx(&0)) *
                              cexp(--(Cx(&2) * Cx pi * ii *
                                      Cx(&d0 / &128) * z))))
                            (from 1)`,
  ASM_SMT_TAC[HEEGNER_THETA_LIFT_WEAK_FORM; HEEGNER_THETA_LIFT_EXPANSION]);;
