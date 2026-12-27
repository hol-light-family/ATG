(* ========================================================================= *)
(* The newform of weight 2 and level 32, and the invariant differential of   *)
(* the curve A : y^2 = x^3 + 4 x on the modular curve X_0(32).               *)
(*                                                                           *)
(*   tyz_form z = eta(4 z)^2 eta(8 z)^2                                      *)
(*              = q - 2 q^5 - 3 q^9 + 6 q^13 + 2 q^17 - ...                  *)
(*                                                                           *)
(* with eta = modular_eta, Dedekind's function, and q = exp(2 pi i z) =      *)
(* nome (&1) z. It is the cusp form of the elliptic curves of conductor 32,  *)
(* among them A and E : y^2 = x^3 - x.                                       *)
(*                                                                           *)
(* Let s = fermat_s and t = fermat_t be the theta coordinates of             *)
(* Modular/fermat_theta.ml, with s^4 + t^4 = 1: in terms of Jacobi's theta   *)
(* constants theta_2, theta_3, theta_4 in the variable v = 8 z they are      *)
(* s = theta_2 / theta_3 and t = theta_4 / theta_3, and theta_3(8 z) is      *)
(* jacobi_theta(4 z). For z in the upper half-plane:                         *)
(*                                                                           *)
(*   FERMAT_DERIVATIVES:                                                     *)
(*     s' = 2 pi i theta_3(8 z)^4 t^4 s,  t' = -2 pi i theta_3(8 z)^4 s^4 t. *)
(*   TYZ_FORM_THETA:                                                         *)
(*     tyz_form z = s t^2 theta_3(8 z)^4 / 2                                 *)
(*                = theta_2(8 z) theta_3(8 z) theta_4(8 z)^2 / 2.            *)
(*   X032_DIFFERENTIAL: the functions x = 2 s^2 / (1 - t^2) and              *)
(*     y = 4 s / (1 - t^2), for which y^2 = x^3 + 4 x because                *)
(*     s^4 = (1 - t^2) (1 + t^2), have the derivatives                       *)
(*       x' = -2 pi i 2 tyz_form y,   y' = -2 pi i tyz_form (3 x^2 + 4).     *)
(*     So the invariant differential dx / (2 y) of A pulls back under        *)
(*     z |-> (x(z),y(z)) to -2 pi i tyz_form(z) dz = -tyz_form dq / q.       *)
(*   TYZ_FORM_QSERIES: for &0 < Im z, tyz_form z is the sum of a series      *)
(*     a(n) q^n with integers a(n), a(0) = 0 and a(1) = 1.                   *)
(*   HOLOMORPHIC_ON_TYZ_FORM, LIM_TYZ_FORM: tyz_form is holomorphic on the   *)
(*     upper half-plane and tends to 0 at +i oo.                             *)
(*   TYZ_FORM_QUARTER, TYZ_FORM_QCOEFFICIENT_MOD4: for every z,              *)
(*     tyz_form(z + 1/4) = i tyz_form z; hence the coefficient of q^n in     *)
(*     tyz_form is 0 unless n = 1 (mod 4).                                   *)
(*   TYZ_FORM_SLASH: tyz_form(g z) = (c z + d)^2 tyz_form z for the matrices *)
(*     g of Gamma_0(32) = congruence_subgroup_0 32, with lower row (c,d).    *)
(*   TYZ_FORM_CUSP: tyz_form is a cusp form of weight 2 for Gamma_0(32).     *)
(*                                                                           *)
(* Method. By Jacobi's formulas for the logarithmic derivatives of the       *)
(* theta constants (Modular/theta_derivatives.ml), in the variable v,        *)
(*                                                                           *)
(*   theta_2' / theta_2 - theta_3' / theta_3 = (pi i / 4) theta_4^4,         *)
(*   theta_4' / theta_4 - theta_3' / theta_3 = -(pi i / 4) theta_2^4,        *)
(*                                                                           *)
(* where theta_3^4 = theta_2^4 + theta_4^4 is used; this gives s' and t'.    *)
(* Gauss's identity theta_4(v) eta(v) = eta(v / 2)^2 and Jacobi's            *)
(* theta_2 theta_3 theta_4 = 2 eta^3 give tyz_form z = theta_4 eta^3 at      *)
(* v = 8 z, which is the theta expression. The two derivatives x' and y'     *)
(* are then identities of rational functions of s and t modulo               *)
(* s^4 + t^4 = 1. The series comes from eta(z) = q^(1/24) P(q), P the Euler  *)
(* product of the 1 - q^n, which has integer coefficients and constant term  *)
(* 1: tyz_form z = q P(q^4)^2 P(q^8)^2. The translation by 1/4 multiplies    *)
(* eta(4 z) by exp(pi i / 12) and eta(8 z) by exp(pi i / 6), and q by i.     *)
(* For g in Gamma_0(32) the functions s and t^2 are invariant                *)
(* (Modular/fermat_level.ml), so x(g z) = x(z) and y(g z) = y(z); the        *)
(* derivative of the first equation is                                       *)
(* tyz_form(g z) y(g z) / (c z + d)^2 = tyz_form(z) y(z), and y has no zero. *)
(* For the cusps: |Delta(w)|^2 (Im w)^12 is bounded on the upper half-plane, *)
(* Delta = eta^24 being a cusp form of weight 12, so |eta(w)|^4 Im w is      *)
(* bounded and so is |tyz_form z| Im z <= (|eta(4 z)|^4 + |eta(8 z)|^4)      *)
(* Im z / 2; a holomorphic function with this bound which is invariant in    *)
(* weight 2 under a subgroup of finite index and tends to 0 at +i oo is a    *)
(* cusp form (IN_CUSP_FORMS_GROWTH).                                         *)
(*                                                                           *)
(* Sources: C. G. J. Jacobi, Fundamenta nova theoriae functionum             *)
(* ellipticarum; E. T. Whittaker and G. N. Watson, A Course of Modern        *)
(* Analysis, chapter XXI; Y. Martin and K. Ono, "Eta-quotients and elliptic  *)
(* curves" (the eta quotient of conductor 32); G. Shimura, Introduction to   *)
(* the Arithmetic Theory of Automorphic Functions (cusp forms of weight 2    *)
(* and differentials on modular curves).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

needs "Modular/theta_constants.ml";;
needs "Modular/eta.ml";;
needs "Modular/lfunction_level.ml";;
needs "Modular/theta_derivatives.ml";;
needs "Modular/fermat_theta.ml";;
needs "Modular/fermat_level.ml";;

prioritize_num();;
prioritize_real();;

let tyz_form = new_definition
 `tyz_form (z:complex) =
        modular_eta(Cx(&4) * z) pow 2 * modular_eta(Cx(&8) * z) pow 2`;;

(* ------------------------------------------------------------------------- *)
(* The derivatives of the theta constants at v = 8 z as functions of z:      *)
(* theta_2(8 z) = jacobi_theta z - jacobi_theta(4 z), theta_3(8 z) =         *)
(* jacobi_theta(4 z) and theta_4(8 z) = jacobi_theta(4 z + 1/2). Then the    *)
(* derivatives of s = theta_2 / theta_3 and t = theta_4 / theta_3.           *)
(* ------------------------------------------------------------------------- *)

let NF32_THETA_DERIVATIVES = prove
 (`!z:complex.
        &0 < Im z
        ==> ((\z. jacobi_theta z - jacobi_theta(Cx(&4) * z))
             has_complex_derivative
             Cx(&4) *
             Cx pi * ii / Cx(&6) *
             (eisenstein_e 2 (Cx(&8) * z) +
              jacobi_theta(Cx(&4) * z) pow 4 +
              jacobi_theta(Cx(&4) * z + Cx(&1 / &2)) pow 4) *
             (jacobi_theta z - jacobi_theta(Cx(&4) * z))) (at z) /\
            ((\z. jacobi_theta(Cx(&4) * z))
             has_complex_derivative
             Cx(&4) *
             Cx pi * ii / Cx(&6) *
             (eisenstein_e 2 (Cx(&8) * z) +
              (jacobi_theta z - jacobi_theta(Cx(&4) * z)) pow 4 -
              jacobi_theta(Cx(&4) * z + Cx(&1 / &2)) pow 4) *
             jacobi_theta(Cx(&4) * z)) (at z) /\
            ((\z. jacobi_theta(Cx(&4) * z + Cx(&1 / &2)))
             has_complex_derivative
             Cx(&4) *
             Cx pi * ii / Cx(&6) *
             (eisenstein_e 2 (Cx(&8) * z) -
              (jacobi_theta z - jacobi_theta(Cx(&4) * z)) pow 4 -
              jacobi_theta(Cx(&4) * z) pow 4) *
             jacobi_theta(Cx(&4) * z + Cx(&1 / &2))) (at z)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Im(Cx(&4) * z)` ASSUME_TAC THENL
   [REWRITE_TAC[IM_MUL_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`at(z:complex)`; `Cx(&4)`]
    HAS_COMPLEX_DERIVATIVE_LINEAR) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `Cx(&4) * z` HAS_COMPLEX_DERIVATIVE_JACOBI_THETA_ODD);
    MP_TAC(SPEC `Cx(&4) * z` HAS_COMPLEX_DERIVATIVE_JACOBI_THETA);
    MP_TAC(SPEC `Cx(&4) * z`
     HAS_COMPLEX_DERIVATIVE_JACOBI_THETA_HALF_SHIFT)] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `((\x:complex. Cx(&4) * x) has_complex_derivative Cx(&4)) (at z)` THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; COMPLEX_RING `Cx(&2) * Cx(&4) * z = Cx(&8) * z`;
              COMPLEX_FIELD `(Cx(&4) * z) / Cx(&4) = z`] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let FERMAT_DERIVATIVES = prove
 (`!z:complex.
        z IN upper_halfplane
        ==> (fermat_s has_complex_derivative
             Cx(&2) * Cx pi * ii * jacobi_theta(Cx(&4) * z) pow 4 *
             fermat_t z pow 4 * fermat_s z) (at z) /\
            (fermat_t has_complex_derivative
             --(Cx(&2) * Cx pi * ii * jacobi_theta(Cx(&4) * z) pow 4 *
                fermat_s z pow 4 * fermat_t z)) (at z)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FERMAT_THETA_QUARTIC) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FERMAT_THETA_QUOTIENTS th]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  SUBGOAL_THEN `~(jacobi_theta(Cx(&4) * z) = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[JACOBI_THETA_NONZERO; IM_MUL_CX];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NF32_THETA_DERIVATIVES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s")
   (CONJUNCTS_THEN2 (LABEL_TAC "d") (LABEL_TAC "t"))) THEN
  STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THENL
   [EXISTS_TAC
     `\z. (jacobi_theta z - jacobi_theta(Cx(&4) * z)) /
          jacobi_theta(Cx(&4) * z)`;
    EXISTS_TAC
     `\z. jacobi_theta(Cx(&4) * z + Cx(&1 / &2)) /
          jacobi_theta(Cx(&4) * z)`] THEN
  EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; FERMAT_THETA_QUOTIENTS] THENL
   [USE_THEN "s" MP_TAC; USE_THEN "t" MP_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] HAS_COMPLEX_DERIVATIVE_DIV_AT)) THEN
  USE_THEN "d" (fun th -> DISCH_THEN(MP_TAC o C MATCH_MP th)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(jacobi_theta(Cx(&4) * z) = Cx(&0))` THEN
  UNDISCH_TAC
   `((jacobi_theta z - jacobi_theta(Cx(&4) * z)) /
     jacobi_theta(Cx(&4) * z)) pow 4 +
    (jacobi_theta(Cx(&4) * z + Cx(&1 / &2)) /
     jacobi_theta(Cx(&4) * z)) pow 4 = Cx(&1)` THEN
  SPEC_TAC(`eisenstein_e 2 (Cx(&8) * z)`,`e:complex`) THEN
  SPEC_TAC(`jacobi_theta(Cx(&4) * z + Cx(&1 / &2))`,`c:complex`) THEN
  SPEC_TAC(`jacobi_theta z - jacobi_theta(Cx(&4) * z)`,`a:complex`) THEN
  SPEC_TAC(`jacobi_theta(Cx(&4) * z)`,`b:complex`) THEN
  SPEC_TAC(`Cx pi`,`p:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The form in the theta coordinates: eta(4 z)^2 eta(8 z)^2 =                *)
(* theta_4 eta^3 = theta_2 theta_3 theta_4^2 / 2 at v = 8 z.                 *)
(* ------------------------------------------------------------------------- *)

let TYZ_FORM_THETA = prove
 (`!z:complex.
        z IN upper_halfplane
        ==> tyz_form z =
            fermat_s z * fermat_t z pow 2 *
            jacobi_theta(Cx(&4) * z) pow 4 / Cx(&2)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FERMAT_THETA_QUOTIENTS th]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  SUBGOAL_THEN `&0 < Im(Cx(&4) * z)` ASSUME_TAC THENL
   [REWRITE_TAC[IM_MUL_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `Cx(&4) * z` JACOBI_THETA_NONZERO) THEN
  MP_TAC(SPEC `Cx(&4) * z` MODULAR_ETA_JACOBI_THETA) THEN
  MP_TAC(SPEC `Cx(&4) * z` JACOBI_THETA_HALF_SHIFT_ETA) THEN
  ASM_REWRITE_TAC[tyz_form; COMPLEX_RING `Cx(&2) * Cx(&4) * z = Cx(&8) * z`;
    COMPLEX_FIELD `(Cx(&4) * z) / Cx(&4) = z`] THEN
  SPEC_TAC(`modular_eta(Cx(&4) * z)`,`u:complex`) THEN
  SPEC_TAC(`modular_eta(Cx(&8) * z)`,`v:complex`) THEN
  SPEC_TAC(`jacobi_theta(Cx(&4) * z + Cx(&1 / &2))`,`c:complex`) THEN
  SPEC_TAC(`jacobi_theta z - jacobi_theta(Cx(&4) * z)`,`a:complex`) THEN
  SPEC_TAC(`jacobi_theta(Cx(&4) * z)`,`b:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The differential. First the quotient rule for 2 s^2 / (1 - t^2) and       *)
(* 4 s / (1 - t^2) with any two functions s and t.                           *)
(* ------------------------------------------------------------------------- *)

let NF32_DIFF_QUOTIENTS = prove
 (`!(s:complex->complex) (t:complex->complex) (s':complex) (t':complex)
    (z:complex).
        (s has_complex_derivative s') (at z) /\
        (t has_complex_derivative t') (at z) /\
        ~(Cx(&1) - t z pow 2 = Cx(&0))
        ==> ((\z. Cx(&2) * s z pow 2 / (Cx(&1) - t z pow 2))
             has_complex_derivative
             Cx(&4) * s z *
             (s' * (Cx(&1) - t z pow 2) + s z * t z * t') /
             (Cx(&1) - t z pow 2) pow 2) (at z) /\
            ((\z. Cx(&4) * s z / (Cx(&1) - t z pow 2))
             has_complex_derivative
             Cx(&4) *
             (s' * (Cx(&1) - t z pow 2) + Cx(&2) * s z * t z * t') /
             (Cx(&1) - t z pow 2) pow 2) (at z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\z:complex. (s:complex->complex) z pow 2`;
      `Cx(&2) * (s:complex->complex) z pow (2 - 1) * s'`;
      `\z:complex. Cx(&1) - (t:complex->complex) z pow 2`;
      `Cx(&0) - Cx(&2) * (t:complex->complex) z pow (2 - 1) * t'`;
      `z:complex`] HAS_COMPLEX_DERIVATIVE_DIV_AT);
    MP_TAC(ISPECL
     [`s:complex->complex`; `s':complex`;
      `\z:complex. Cx(&1) - (t:complex->complex) z pow 2`;
      `Cx(&0) - Cx(&2) * (t:complex->complex) z pow (2 - 1) * t'`;
      `z:complex`] HAS_COMPLEX_DERIVATIVE_DIV_AT)] THEN
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_SUB; HAS_COMPLEX_DERIVATIVE_CONST;
    HAS_COMPLEX_DERIVATIVE_POW_AT] THENL
   [DISCH_THEN(MP_TAC o SPEC `Cx(&2)` o MATCH_MP
     HAS_COMPLEX_DERIVATIVE_LMUL_AT);
    DISCH_THEN(MP_TAC o SPEC `Cx(&4)` o MATCH_MP
     HAS_COMPLEX_DERIVATIVE_LMUL_AT)] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_POW_1] THEN
  UNDISCH_TAC `~(Cx(&1) - (t:complex->complex) z pow 2 = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let X032_DIFFERENTIAL = prove
 (`!z:complex.
        z IN upper_halfplane
        ==> ((\z. Cx(&2) * fermat_s z pow 2 / (Cx(&1) - fermat_t z pow 2))
             has_complex_derivative
             --(Cx(&2) * Cx pi * ii) * Cx(&2) * tyz_form z *
             (Cx(&4) * fermat_s z / (Cx(&1) - fermat_t z pow 2))) (at z) /\
            ((\z. Cx(&4) * fermat_s z / (Cx(&1) - fermat_t z pow 2))
             has_complex_derivative
             --(Cx(&2) * Cx pi * ii) * tyz_form z *
             (Cx(&3) *
              (Cx(&2) * fermat_s z pow 2 / (Cx(&1) - fermat_t z pow 2))
              pow 2 +
              Cx(&4))) (at z)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FERMAT_THETA_QUARTIC) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP TYZ_FORM_THETA) THEN
  SUBGOAL_THEN `~(Cx(&1) - fermat_t z pow 2 = Cx(&0))` ASSUME_TAC THENL
   [UNDISCH_TAC `~(fermat_s z = Cx(&0))` THEN
    UNDISCH_TAC `fermat_s z pow 4 + fermat_t z pow 4 = Cx(&1)` THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`] NF32_DIFF_QUOTIENTS) o
   MATCH_MP FERMAT_DERIVATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(Cx(&1) - fermat_t z pow 2 = Cx(&0))` THEN
  UNDISCH_TAC `fermat_s z pow 4 + fermat_t z pow 4 = Cx(&1)` THEN
  SPEC_TAC(`jacobi_theta(Cx(&4) * z)`,`b:complex`) THEN
  SPEC_TAC(`fermat_t z`,`t:complex`) THEN
  SPEC_TAC(`fermat_s z`,`s:complex`) THEN
  SPEC_TAC(`Cx pi`,`p:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Series in the nome with integer coefficients and constant term 1: they    *)
(* are closed under products and under z |-> d z. The product of a series    *)
(* by the nome.                                                              *)
(* ------------------------------------------------------------------------- *)

let NF32_UNIT_QSERIES_MUL = prove
 (`!(h:real) (f:complex->complex) (g:complex->complex) (b:real).
        &0 < h /\
        (?a:num->real.
            (!n. integer(a n)) /\ a 0 = &1 /\
            !z:complex.
                b < Im z
                ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)) /\
        (?a:num->real.
            (!n. integer(a n)) /\ a 0 = &1 /\
            !z:complex.
                b < Im z
                ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0))
        ==> ?a:num->real.
                (!n. integer(a n)) /\ a 0 = &1 /\
                !z:complex.
                    b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z * g z)
                        (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `\n. sum(0..n) (\i. (a:num->real) i * c(n - i))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGER_SUM; INTEGER_CLOSED];
    ASM_REWRITE_TAC[SUM_SING_NUMSEG; SUB_0] THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`h:real`; `f:complex->complex`; `g:complex->complex`;
      `\n. Cx((a:num->real) n)`; `\n. Cx((c:num->real) n)`; `b:real`]
     QSERIES_MUL) THEN
    ASM_REWRITE_TAC[GSYM CX_MUL; VSUM_CX_NUMSEG]]);;

let NF32_UNIT_QSERIES_DILATION = prove
 (`!(h:real) (f:complex->complex) (d:num).
        ~(d = 0) /\
        (?a:num->real.
            (!n. integer(a n)) /\ a 0 = &1 /\
            !z:complex.
                &0 < Im z
                ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0))
        ==> ?a:num->real.
                (!n. integer(a n)) /\ a 0 = &1 /\
                !z:complex.
                    &0 < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums
                         f(Cx(&d) * z)) (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\n. if d divides n then (a:num->real)(n DIV d) else &0` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGER_CLOSED];
    ASM_SIMP_TAC[DIVIDES_0; DIV_0];
    MP_TAC(ISPECL
     [`h:real`; `f:complex->complex`; `\n. Cx((a:num->real) n)`; `&0`;
      `d:num`] QSERIES_NUM_DILATION) THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO] THEN
    MATCH_MP_TAC MONO_FORALL THEN ASM_SMT_TAC[FUN_EQ_THM]]);;

let NF32_QSERIES_NOME_MUL = prove
 (`!(h:real) (a:num->complex) (l:complex) (z:complex).
        ((\n. a n * nome h z pow n) sums l) (from 0)
        ==> ((\n. (if n = 0 then Cx(&0) else a(n - 1)) * nome h z pow n) sums
             nome h z * l) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\n. (if n = 0 then Cx(&0) else a(n - 1)) * nome h z pow n) =
    (\n. if n IN from 1 then a(n - 1) * nome h z pow n else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_FROM; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[FROM_0; SERIES_RESTRICT] THEN
  MP_TAC(ISPECL
   [`1`; `\n. (a:num->complex)(n - 1) * nome h z pow n`;
    `nome h z * l:complex`; `0`] SUMS_REINDEX) THEN
  REWRITE_TAC[ADD_CLAUSES; ADD_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
   [COMPLEX_RING `(a:complex) * q * p = p * a * q`] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The series of the form: with P the Euler product of the 1 - q^n,          *)
(* eta(z) = q^(1/24) P(q) and tyz_form z = q P(q^4)^2 P(q^8)^2.              *)
(* ------------------------------------------------------------------------- *)

let NF32_EULER_QSERIES = prove
 (`!d:num.
        ~(d = 0)
        ==> ?a:num->real.
                (!n. integer(a n)) /\ a 0 = &1 /\
                !z:complex.
                    &0 < Im z
                    ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                         euler_function(nome (&1) (Cx(&d) * z))) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `\z:complex. euler_function(nome (&1) z)`; `d:num`]
   NF32_UNIT_QSERIES_DILATION) THEN
  ASM_SMT_TAC[EULER_FUNCTION_INTEGER_SERIES; NORM_NOME_LT_1]);;

let NF32_TYZ_FORM_NOME = prove
 (`!z:complex.
        &0 < Im z
        ==> tyz_form z =
            nome (&1) z *
            (euler_function(nome (&1) (Cx(&4) * z)) *
             euler_function(nome (&1) (Cx(&4) * z))) *
            (euler_function(nome (&1) (Cx(&8) * z)) *
             euler_function(nome (&1) (Cx(&8) * z)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im(Cx(&4) * z) /\ &0 < Im(Cx(&8) * z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IM_MUL_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[tyz_form; MODULAR_ETA_NOME] THEN
  SUBGOAL_THEN
   `nome (&1) z =
    nome (&24) (Cx(&4) * z) pow 2 * nome (&24) (Cx(&8) * z) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[nome; GSYM CEXP_N; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    CONV_TAC COMPLEX_RING]);;

let TYZ_FORM_QSERIES = prove
 (`?a:num->real.
        (!n. integer(a n)) /\ a 0 = &0 /\ a 1 = &1 /\
        !z:complex.
            &0 < Im z
            ==> ((\n. Cx(a n) * nome (&1) z pow n) sums tyz_form z) (from 0)`,
  MP_TAC(SPEC `8` NF32_EULER_QSERIES) THEN
  MP_TAC(SPEC `4` NF32_EULER_QSERIES) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP NF32_UNIT_QSERIES_MUL
   (CONJ REAL_LT_01 (CONJ th th)))) THEN
  DISCH_THEN(fun th4 -> DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP NF32_UNIT_QSERIES_MUL (CONJ REAL_LT_01 (CONJ th th))) THEN
    MP_TAC th4)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF32_UNIT_QSERIES_MUL o CONJ REAL_LT_01) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n. if n = 0 then &0 else (b:num->real)(n - 1)` THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF32_QSERIES_NOME_MUL) THEN
  ASM_SIMP_TAC[NF32_TYZ_FORM_NOME] THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;

let HOLOMORPHIC_ON_TYZ_FORM = prove
 (`tyz_form holomorphic_on upper_halfplane`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TYZ_FORM_QSERIES THEN
  REWRITE_TAC[upper_halfplane] THEN MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
  MAP_EVERY EXISTS_TAC [`&1`; `\n. Cx((a:num->real) n)`] THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;

let LIM_TYZ_FORM = prove
 (`(tyz_form --> Cx(&0)) at_im_posinfinity`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TYZ_FORM_QSERIES THEN
  MP_TAC(ISPECL
   [`&1`; `tyz_form`; `\n. Cx((a:num->real) n)`; `&0`] QSERIES_LIMIT) THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* The translation by 1/4, under which q is multiplied by i: the form is     *)
(* multiplied by i, so only the powers q^n with n = 1 (mod 4) occur.         *)
(* ------------------------------------------------------------------------- *)

let NF32_CEXP_PI_II_2 = prove
 (`cexp(Cx pi * ii / Cx(&2)) = ii`,
  REWRITE_TAC[COMPLEX_FIELD `Cx pi * ii / Cx(&2) = ii * Cx pi / Cx(&2)`;
    GSYM CX_DIV; CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_PI2; SIN_PI2] THEN
  CONV_TAC COMPLEX_RING);;

let TYZ_FORM_QUARTER = prove
 (`!z:complex. tyz_form(z + Cx(&1 / &4)) = ii * tyz_form z`,
  GEN_TAC THEN REWRITE_TAC[tyz_form] THEN
  SUBGOAL_THEN
   `Cx(&4) * (z + Cx(&1 / &4)) = Cx(&4) * z + Cx(real_of_int(&1)) /\
    Cx(&8) * (z + Cx(&1 / &4)) = Cx(&8) * z + Cx(real_of_int(&2))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[int_of_num_th; CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_ETA_ADD_INT; int_of_num_th; COMPLEX_POW_MUL] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(a:complex) * b = ii ==> (a * u) * (b * v) = ii * u * v`) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM NF32_CEXP_PI_II_2] THEN
  REWRITE_TAC[GSYM CEXP_N; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let TYZ_FORM_QCOEFFICIENT_MOD4 = prove
 (`!n:num. ~((n == 1) (mod 4)) ==> qcoefficient (&1) tyz_form n = Cx(&0)`,
  X_GEN_TAC `n:num` THEN REWRITE_TAC[CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TYZ_FORM_QSERIES THEN
  MP_TAC(ISPECL
   [`&1`; `tyz_form`; `\n. Cx((a:num->real) n)`; `&0`; `&1 / &4`]
   QCOEFFICIENT_TRANSLATION) THEN
  MP_TAC(ISPECL
   [`&1`; `ii`; `tyz_form`; `\n. Cx((a:num->real) n)`; `&0`]
   QCOEFFICIENT_CMUL) THEN
  ASM_REWRITE_TAC[REAL_LT_01; TYZ_FORM_QUARTER] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN `nome (&1) (Cx(&1 / &4)) pow n = ii pow (n MOD 4)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `nome (&1) (Cx(&1 / &4)) = ii` SUBST1_TAC THENL
     [REWRITE_TAC[nome] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM NF32_CEXP_PI_II_2] THEN
      AP_TERM_TAC THEN REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [MATCH_MP DIVISION (ARITH_RULE `~(4 = 0)`)] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[COMPLEX_POW_ADD; GSYM COMPLEX_POW_POW;
      COMPLEX_RING `ii pow 4 = Cx(&1)`; COMPLEX_POW_ONE; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `n MOD 4 = 0 \/ n MOD 4 = 2 \/ n MOD 4 = 3`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Invariance in weight 2 under Gamma_0(32): the function                    *)
(* x = 2 s^2 / (1 - t^2) is invariant, and its derivative is                 *)
(* -2 pi i 2 tyz_form y with y = 4 s / (1 - t^2) invariant and without zero. *)
(* ------------------------------------------------------------------------- *)

let TYZ_FORM_SLASH = prove
 (`!(g:int^2^2) (z:complex).
        g IN congruence_subgroup_0 32 /\ z IN upper_halfplane
        ==> modular_slash (&2) g tyz_form z = tyz_form z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear g z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  REWRITE_TAC[modular_slash; COMPLEX_ZPOW_NUM] THEN
  MP_TAC(SPEC_ALL FERMAT_THETA_QUARTIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X032_DIFFERENTIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `((\z. Cx(&2) * fermat_s z pow 2 / (Cx(&1) - fermat_t z pow 2))
     has_complex_derivative
     (--(Cx(&2) * Cx pi * ii) * Cx(&2) *
      tyz_form(fractional_linear g z) *
      (Cx(&4) * fermat_s z / (Cx(&1) - fermat_t z pow 2))) *
     inv(automorphy_factor g z pow 2)) (at z)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC
     `(\z. Cx(&2) * fermat_s z pow 2 / (Cx(&1) - fermat_t z pow 2)) o
      fractional_linear g` THEN
    ASM_SMT_TAC[OPEN_UPPER_HALFPLANE; o_THM; FERMAT_THETA_INVARIANT_32;
      COMPLEX_DIFF_CHAIN_AT; HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR_MODULAR;
      X032_DIFFERENTIAL];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  MP_TAC CX_PI_NZ THEN
  UNDISCH_TAC `~(fermat_s z = Cx(&0))` THEN
  UNDISCH_TAC `fermat_s z pow 4 + fermat_t z pow 4 = Cx(&1)` THEN
  REWRITE_TAC[complex_div] THEN
  SPEC_TAC(`inv(automorphy_factor g z pow 2)`,`j:complex`) THEN
  SPEC_TAC(`tyz_form(fractional_linear g z)`,`u:complex`) THEN
  SPEC_TAC(`tyz_form z`,`v:complex`) THEN
  SPEC_TAC(`fermat_t z`,`t:complex`) THEN
  SPEC_TAC(`fermat_s z`,`s:complex`) THEN
  SPEC_TAC(`Cx pi`,`p:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Growth: |eta(z)|^4 Im z is bounded on the upper half-plane, because       *)
(* |Delta(z)|^2 (Im z)^12 is; hence so is |tyz_form z| Im z. With the        *)
(* invariance and the limit 0 at +i oo this makes tyz_form a cusp form.      *)
(* ------------------------------------------------------------------------- *)

let NF32_MODULAR_ETA_BOUND = prove
 (`?B. !z:complex.
        z IN upper_halfplane ==> norm(modular_eta z) pow 4 * Im z <= B`,
  MP_TAC(ISPECL
   [`&12:int`; `modular_discriminant`; `modular_discriminant`]
   CUSP_FORMS_MUL_BOUNDED) THEN
  SIMP_TAC[MODULAR_DISCRIMINANT_CUSP_FORM; CUSP_FORMS_IMP_MODULAR_FORMS;
    GSYM MODULAR_ETA_POW_24; COMPLEX_NORM_POW; REAL_ZPOW_NUM] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN EXISTS_TAC `&1 + B` THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE; NORM_POS_LE; IN_UPPER_HALFPLANE;
    REAL_POW_MONO]);;

let NF32_TYZ_FORM_BOUND = prove
 (`?K. !z:complex. z IN upper_halfplane ==> norm(tyz_form z) * Im z <= K`,
  X_CHOOSE_TAC `B:real` NF32_MODULAR_ETA_BOUND THEN
  EXISTS_TAC `(B / &4 + B / &8) / &2` THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `Cx(&8) * z` th) THEN MP_TAC(SPEC `Cx(&4) * z` th)) THEN
  ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL; REAL_OF_NUM_LT;
    ARITH; tyz_form; COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
  MP_TAC(ISPECL
   [`(norm(modular_eta(Cx(&4) * z)) pow 2 -
      norm(modular_eta(Cx(&8) * z)) pow 2) pow 2`;
    `Im z`] REAL_LE_MUL) THEN
  ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC);;

let TYZ_FORM_CUSP = prove
 (`tyz_form IN cusp_forms (&2) (congruence_subgroup_0 32)`,
  X_CHOOSE_TAC `K:real` NF32_TYZ_FORM_BOUND THEN
  MATCH_MP_TAC IN_CUSP_FORMS_GROWTH THEN
  MAP_EVERY EXISTS_TAC [`K:real`; `&1`] THEN
  ASM_SMT_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; HOLOMORPHIC_ON_TYZ_FORM;
    LIM_TYZ_FORM; TYZ_FORM_SLASH; FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
    RPOW_POW; IN_UPPER_HALFPLANE;
    REAL_LE_RDIV_EQ]);;
