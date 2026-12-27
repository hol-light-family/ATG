(* ========================================================================= *)
(* The generalized Riemann hypothesis for Dirichlet L-functions, continued   *)
(* from RH/grh_main.ml: what follows from the main theorem there             *)
(* (ERH_GRH_DIRICHLET_L_CRITICAL_LINE) together with                         *)
(* Sieve/lfun_continuation.ml (the nonvanishing for Re s >= 1, the           *)
(* Dirichlet series for Re s > 0, the zeros of primitive L-functions for     *)
(* Re s <= 0, induced characters). For a Dirichlet character c mod q, q not  *)
(* 0: dirichlet_lfunction q c s is not 0 for Re s > 1/2; every zero of       *)
(* dirichlet_lfunction q c has Re s = 1/2 or Re s = 0 or is a nonpositive    *)
(* integer; and for primitive c every zero off the line Re s = 1/2 is a      *)
(* trivial zero.                                                             *)
(*                                                                           *)
(* The theorems.                                                             *)
(*  - ERH_GRH_DIRICHLET_L_NONZERO: if dirichlet_character q c, ~(q = 0),     *)
(*    1/2 < Re s, and c is not chi_0 q or s is not 1, then                   *)
(*    dirichlet_lfunction q c s is not 0.                                    *)
(*  - ERH_GRH_DIRICHLET_SERIES_NONZERO and                                   *)
(*    ERH_GRH_DIRICHLET_SERIES_CRITICAL_LINE: the same facts for the series  *)
(*    of the terms c(n) / n^s, n >= 1, itself, for nonprincipal c, with no   *)
(*    reference to a continuation. For 1/2 < Re s the series has a sum that  *)
(*    is not 0; if 0 < Re s < 1 and the series has the sum 0, then           *)
(*    Re s = 1/2.                                                            *)
(*  - ERH_GRH_PRIMITIVE_L_ZEROS: if primitive_character q c, ~(q = 0) and    *)
(*    dirichlet_lfunction q c s = Cx(&0), then Re s = 1/2, or c(q - 1) = 1   *)
(*    and s = -(2 n) for some n, or c(q - 1) = -1 and s = -(2 n + 1) for     *)
(*    some n. So every zero off the line is a trivial zero, -(2 n) for even  *)
(*    c and -(2 n + 1) for odd c, the parity being c(q - 1) = 1 or -1.       *)
(*  - ERH_GRH_DIRICHLET_L_ZEROS: if dirichlet_character q c, ~(q = 0) and    *)
(*    dirichlet_lfunction q c s = Cx(&0), then Re s = 1/2 or Re s = 0 or     *)
(*    s = -n for some natural number n. The case Re s = 0 is there for the   *)
(*    zeros of the Euler factors 1 - c'(p) / p^s at the primes p dividing q, *)
(*    c' being the primitive character that induces c. No hypothesis         *)
(*    excludes s = 1, by the next theorem.                                   *)
(*  - ERH_GRH_PRINCIPAL_L_1_NONZERO: for q not 0,                            *)
(*    dirichlet_lfunction q (chi_0 q) (Cx(&1)) is not 0. At s = 1, the pole  *)
(*    of the principal L-function, dirichlet_lfunction is the finite part    *)
(*    of the Laurent expansion (DIRICHLET_LFUNCTION_FINITE_PART of           *)
(*    Multivariate/zeta.ml); the proof shows that its real part is at least  *)
(*    P(1) times the Euler constant, P(1) being the product of 1 - 1/p over  *)
(*    the primes p dividing q.                                               *)
(*                                                                           *)
(* Proofs. ERH_GRH_DIRICHLET_L_NONZERO: for 1/2 < Re s < 1 a zero would      *)
(* contradict the main theorem; for 1 <= Re s there is none by               *)
(* DIRICHLET_LFUNCTION_NONZERO (nonprincipal c) and by                       *)
(* DIRICHLET_LFUNCTION_PRINCIPAL_EQ_0 (both of Sieve/lfun_continuation.ml)   *)
(* with ZETA_NONZERO of 100/pnt.ml (principal c, s not 1).                   *)
(* The series forms: for nonprincipal c and Re s > 0 the series has the sum  *)
(* dseries c s (DSERIES_SUMS of Sieve/dseries.ml with                        *)
(* NONPRINCIPAL_PARTIAL_SUM_BOUND of Sieve/lfun.ml), and dseries c s is      *)
(* dirichlet_lfunction q c s (DIRICHLET_LFUNCTION_DSERIES).                  *)
(* ERH_GRH_PRIMITIVE_L_ZEROS: q = 1 is ERH_GRH_RIEMANN_ZETA_ZEROS of         *)
(* RH/grh_main.ml. For q > 1 the zeros with Re s <= 0 are given by           *)
(* PRIMITIVE_CHARACTER_LFUNCTION_EQ_0_LEFT_EVEN and                          *)
(* PRIMITIVE_CHARACTER_LFUNCTION_EQ_0_LEFT_ODD (the parity by                *)
(* DIRICHLET_CHARACTER_PARITY), there is none with 1 <= Re s                 *)
(* (DIRICHLET_LFUNCTION_NONZERO), and the strip is the main theorem.         *)
(* ERH_GRH_DIRICHLET_L_ZEROS: for s other than 1 and a primitive c' mod r    *)
(* that induces c (PRIMITIVE_CHARACTER_EXISTS of Sieve/characters.ml),       *)
(* dirichlet_lfunction q c s is dirichlet_lfunction r c' s times the         *)
(* product of the factors 1 - c'(p) / p^s over the primes p dividing q       *)
(* (DIRICHLET_LFUNCTION_INDUCED); the factors do not vanish off Re s = 0     *)
(* (ERH_GRH_EULER_FACTOR_NONZERO), and ERH_GRH_PRIMITIVE_L_ZEROS applies to  *)
(* c'.                                                                       *)
(* ERH_GRH_PRINCIPAL_L_1_NONZERO: off 1 the principal L-function is          *)
(* P(s) riemann_zeta s, P(s) the product of 1 - 1/p^s over the primes p      *)
(* dividing q (DIRICHLET_LFUNCTION_PRINCIPAL), and ERH_GRH_FINITE_PART_POS   *)
(* gives the positive real part of the finite part at 1 from P(1) > 0,       *)
(* P(x) >= P(1) for real x > 1 (ERH_GRH_PRINCIPAL_FACTOR_MONO) and           *)
(* euler_mascheroni > 0 (ERH_GRH_EULER_MASCHERONI_POS).                      *)
(*                                                                           *)
(* Encoding: as in RH/grh_main.ml. The principal character mod q is          *)
(* chi_0 q (100/dirichlet.ml), so ~(c = chi_0 q) says that c is              *)
(* nonprincipal. In the series forms ~(q = 0) is not assumed: it follows     *)
(* from ~(c = chi_0 q) (DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL). That   *)
(* the series has the sum z is ((\n. c n / Cx(&n) cpow s) sums z) (from 1).  *)
(*                                                                           *)
(* Load order: the needs lines put Sieve/lfun_continuation.ml after the ERH  *)
(* files, for the reason given there.                                        *)
(*                                                                           *)
(* Overload priority: complex (stated in the preamble).                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/grh_main.ml";;
(* After the ERH files: Multivariate/make_complex.ml, which                  *)
(* Tensor/lib_prelude.ml needs, reloads its parts with loadt, so it must     *)
(* come before the Sieve files.                                              *)
needs "Sieve/lfun_continuation.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Nonvanishing right of 1/2.                                                *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_DIRICHLET_L_NONZERO = prove
 (`!q c s. dirichlet_character q c /\ ~(q = 0) /\ &1 / &2 < Re s /\
           (~(c = chi_0 q) \/ ~(s = Cx(&1)))
           ==> ~(dirichlet_lfunction q c s = Cx(&0))`,
  ASM_SMT_TAC[DIRICHLET_LFUNCTION_NONZERO; ERH_GRH_DIRICHLET_L_CRITICAL_LINE;
    DIRICHLET_LFUNCTION_PRINCIPAL_EQ_0; ZETA_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* The same for the Dirichlet series itself (nonprincipal characters).       *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_DIRICHLET_SERIES_NONZERO = prove
 (`!q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 / &2 < Re s
           ==> ?z. ((\n. c n / Cx(&n) cpow s) sums z) (from 1) /\
                   ~(z = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL]; ALL_TAC] THEN
  EXISTS_TAC `dseries c s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC DSERIES_SUMS THEN ASM_SMT_TAC[NONPRINCIPAL_PARTIAL_SUM_BOUND];
    ASM_SMT_TAC[DIRICHLET_LFUNCTION_DSERIES; ERH_GRH_DIRICHLET_L_NONZERO]]);;

let ERH_GRH_DIRICHLET_SERIES_CRITICAL_LINE = prove
 (`!q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\
           &0 < Re s /\ Re s < &1 /\
           ((\n. c n / Cx(&n) cpow s) sums Cx(&0)) (from 1)
           ==> Re s = &1 / &2`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[ERH_GRH_DIRICHLET_L_CRITICAL_LINE; DIRICHLET_LFUNCTION_DSERIES;
    SERIES_UNIQUE; DSERIES_SUMS; NONPRINCIPAL_PARTIAL_SUM_BOUND;
    DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Strong GRH for primitive characters: the zeros off the line are the       *)
(* trivial zeros 0, -2, -4, ... (even c) or -1, -3, -5, ... (odd c).         *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_PRIMITIVE_L_ZEROS = prove
 (`!q c s. primitive_character q c /\ ~(q = 0) /\
           dirichlet_lfunction q c s = Cx(&0)
           ==> Re s = &1 / &2 \/
               (c(q - 1) = Cx(&1) /\ ?n. s = --Cx(&(2 * n))) \/
               (c(q - 1) = --Cx(&1) /\ ?n. s = --Cx(&(2 * n + 1)))`,
  ASM_SMT_TAC[primitive_character; FUN_EQ_THM; DIRICHLET_CHARACTER_1;
    DIRICHLET_LFUNCTION_TRIVIAL; ERH_GRH_RIEMANN_ZETA_ZEROS;
    PRIMITIVE_CHARACTER_NONPRINCIPAL; DIRICHLET_CHARACTER_PARITY;
    PRIMITIVE_CHARACTER_LFUNCTION_EQ_0_LEFT_EVEN;
    PRIMITIVE_CHARACTER_LFUNCTION_EQ_0_LEFT_ODD; DIRICHLET_LFUNCTION_NONZERO;
    ERH_GRH_DIRICHLET_L_CRITICAL_LINE]);;

(* ------------------------------------------------------------------------- *)
(* Zeros of every Dirichlet L-function. The Euler factors 1 - a p^-s with    *)
(* a = 0 or norm a = 1 do not vanish off Re s = 0. At s = 1 the principal    *)
(* L-function has its pole, and dirichlet_lfunction there is the finite      *)
(* part P(1) gamma plus the derivative of P at 1, P(s) being the product of  *)
(* 1 - p^-s over the primes p dividing q and gamma the Euler constant: its   *)
(* real part is at least P(1) gamma > 0, since P is increasing on the real   *)
(* half-line s > 1.                                                          *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_EULER_FACTOR_NONZERO = prove
 (`!a p s. (a = Cx(&0) \/ norm a = &1) /\ 2 <= p /\ ~(Re s = &0)
           ==> ~(Cx(&1) - a / Cx(&p) cpow s = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN STRIP_TAC THENL
   [ASM_SMT_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; CX_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&p) cpow s = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `a = Cx(&p) cpow s` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`Cx(&1) = a / Cx(&p) cpow s`; `~(Cx(&p) cpow s = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_EXP_EQ_1;
    REAL_ENTIRE; LOG_POS_LT]);;

let ERH_GRH_PRINCIPAL_FACTOR_HOLOMORPHIC = prove
 (`!q. ~(q = 0)
       ==> (\s. cproduct {p | prime p /\ p divides q}
                  (\p. Cx(&1) - inv(Cx(&p) cpow s)))
           holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
  ASM_SIMP_TAC[FINITE_SPECIAL_DIVISORS] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST;
    GSYM CPOW_NEG; HOLOMORPHIC_ON_CPOW_NEG]);;

let ERH_GRH_PRINCIPAL_FACTOR_REAL = prove
 (`!q x. ~(q = 0)
         ==> cproduct {p | prime p /\ p divides q}
               (\p. Cx(&1) - inv(Cx(&p) cpow Cx x)) =
             Cx(product {p | prime p /\ p divides q}
                  (\p. &1 - inv(exp(x * log(&p)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CX_PRODUCT; FINITE_SPECIAL_DIVISORS] THEN
  ASM_SMT_TAC[CPRODUCT_EQ; PRIME_GE_2; CPOW_REAL_REAL; REAL_CX; RE_CX; CX_SUB;
    CX_INV]);;

let ERH_GRH_PRINCIPAL_FACTOR_MONO = prove
 (`!q x. ~(q = 0) /\ &1 <= x
         ==> &0 < product {p | prime p /\ p divides q}
                    (\p. &1 - inv(exp(&1 * log(&p)))) /\
             product {p | prime p /\ p divides q}
               (\p. &1 - inv(exp(&1 * log(&p)))) <=
             product {p | prime p /\ p divides q}
               (\p. &1 - inv(exp(x * log(&p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN {p | prime p /\ p divides q}
        ==> &0 < &1 - inv(exp(&1 * log(&p))) /\
            &1 - inv(exp(&1 * log(&p))) <= &1 - inv(exp(x * log(&p)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&2 <= &p` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LE; PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < log(&p)` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LID] THEN
    SUBGOAL_THEN `exp(log(&p)) = &p` SUBST1_TAC THENL
     [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_INV_LT_1];
      REWRITE_TAC[REAL_ARITH `&1 - a <= &1 - b <=> b <= a`] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `exp(log(&p)) = &p`
       (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THENL
       [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[PRODUCT_POS_LT; FINITE_SPECIAL_DIVISORS; PRODUCT_LE]);;

let ERH_GRH_EULER_MASCHERONI_POS = prove
 (`&0 < euler_mascheroni`,
  ASM_SMT_TAC[EULER_MASCHERONI_APPROX_32]);;

let ERH_GRH_FINITE_PART_POS = prove
 (`!(P:complex->complex) (L:complex->complex) A.
     P continuous at (Cx(&1)) /\
     (!s. ~(s = Cx(&1)) ==> L s = P s * riemann_zeta s) /\
     ((\s. L s - A * inv(s - Cx(&1))) --> L(Cx(&1))) (at (Cx(&1))) /\
     ((\s. (s - Cx(&1)) * L s) --> A) (at (Cx(&1))) /\
     real(P(Cx(&1))) /\ &0 < Re(P(Cx(&1))) /\
     (!x. &1 < x ==> real(P(Cx x)) /\ Re(P(Cx(&1))) <= Re(P(Cx x)))
     ==> &0 < Re(L(Cx(&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `A = (P:complex->complex)(Cx(&1))` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPEC `at(Cx(&1))` LIM_UNIQUE) THEN
    EXISTS_TAC `\s. (s - Cx(&1)) * (L:complex->complex) s` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    EXISTS_TAC
     `\s. (P:complex->complex) s * ((s - Cx(&1)) * riemann_zeta s)` THEN
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN REWRITE_TAC[GSYM DIST_NZ] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      SUBST1_TAC(COMPLEX_RING
       `(P:complex->complex)(Cx(&1)) = P(Cx(&1)) * Cx(&1)`) THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[RIEMANN_ZETA_POLE; GSYM CONTINUOUS_AT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. ((L:complex->complex) s - P(Cx(&1)) * inv(s - Cx(&1))) -
          (P:complex->complex) s * (riemann_zeta s - inv(s - Cx(&1)))) -->
     L(Cx(&1)) - P(Cx(&1)) * Cx euler_mascheroni) (at (Cx(&1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_SMT_TAC[CONTINUOUS_AT; RIEMANN_ZETA_1;
      HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE;
      HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; CONTINUOUS_ON_EQ_CONTINUOUS_AT;
      OPEN_UNIV; COMPLEX_SUB_REFL; COMPLEX_INV_0; COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Re((L:complex->complex)(Cx(&1)) - P(Cx(&1)) * Cx euler_mascheroni) >= &0`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`at (Cx(&1)) within {Cx x | &1 < x}`;
      `\s. ((L:complex->complex) s - P(Cx(&1)) * inv(s - Cx(&1))) -
           (P:complex->complex) s * (riemann_zeta s - inv(s - Cx(&1)))`;
      `{z | Re z >= &0}`;
      `(L:complex->complex)(Cx(&1)) - P(Cx(&1)) * Cx euler_mascheroni`]
     LIM_IN_CLOSED_SET) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[CLOSED_HALFSPACE_RE_GE] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_WITHIN_IMP] THEN
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
      X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      SUBGOAL_THEN `~(Cx x = Cx(&1))` ASSUME_TAC THENL
       [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `(P:complex->complex)(Cx x) * riemann_zeta(Cx x) -
        P(Cx(&1)) * inv(Cx x - Cx(&1)) -
        P(Cx x) * (riemann_zeta(Cx x) - inv(Cx x - Cx(&1))) =
        Cx((Re(P(Cx x)) - Re(P(Cx(&1)))) * inv(x - &1))`
      SUBST1_TAC THENL
       [REWRITE_TAC[CX_MUL; CX_SUB; CX_INV] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[REAL]) THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC COMPLEX_RING;
        ASM_SMT_TAC[RE_CX; REAL_LE_MUL; REAL_LE_INV]];
      REWRITE_TAC[TRIVIAL_LIMIT_WITHIN; LIMPT_APPROACHABLE] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      EXISTS_TAC `Cx(&1 + e / &2)` THEN
      ASM_SMT_TAC[DIST_CX];
      MATCH_MP_TAC LIM_AT_WITHIN THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[RE_MUL_CX; REAL_LT_MUL; ERH_GRH_EULER_MASCHERONI_POS; RE_SUB]);;

let ERH_GRH_PRINCIPAL_L_1_NONZERO = prove
 (`!q. ~(q = 0) ==> ~(dirichlet_lfunction q (chi_0 q) (Cx(&1)) = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\s. cproduct {p | prime p /\ p divides q}
           (\p. Cx(&1) - inv(Cx(&p) cpow s))`;
    `dirichlet_lfunction q (chi_0 q)`;
    `vsum(1..q) (chi_0 q) / Cx(&q)`] ERH_GRH_FINITE_PART_POS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DIRICHLET_LFUNCTION_FINITE_PART; DIRICHLET_LFUNCTION_POLE;
                 DIRICHLET_LFUNCTION_PRINCIPAL; ERH_GRH_PRINCIPAL_FACTOR_REAL;
                 REAL_CX; RE_CX] THEN
    ASM_SMT_TAC[ERH_GRH_PRINCIPAL_FACTOR_HOLOMORPHIC;
      HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; CONTINUOUS_ON_EQ_CONTINUOUS_AT;
      OPEN_UNIV; ERH_GRH_PRINCIPAL_FACTOR_MONO];
    MESON_TAC[RE_CX; REAL_LT_REFL]]);;

let ERH_GRH_DIRICHLET_L_ZEROS = prove
 (`!q c s. dirichlet_character q c /\ ~(q = 0) /\
           dirichlet_lfunction q c s = Cx(&0)
           ==> Re s = &1 / &2 \/ Re s = &0 \/ ?n. s = --Cx(&n)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `Re s = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `s = Cx(&1)` THENL
   [ASM_SMT_TAC[ERH_GRH_PRINCIPAL_L_1_NONZERO; DIRICHLET_LFUNCTION_NONZERO;
     RE_CX];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL PRIMITIVE_CHARACTER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `d:num->complex`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `dirichlet_character r d` ASSUME_TAC THENL
   [ASM_SMT_TAC[primitive_character]; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `r:num`; `d:num->complex`;
                `s:complex`] DIRICHLET_LFUNCTION_INDUCED) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN
  SUBGOAL_THEN
   `~(cproduct {p | prime p /\ p divides q}
        (\p. Cx(&1) - d p / Cx(&p) cpow s) = Cx(&0))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_SPECIAL_DIVISORS; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ERH_GRH_EULER_FACTOR_NONZERO; PRIME_GE_2;
      DIRICHLET_CHARACTER_NORM; COMPLEX_NORM_ZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[ERH_GRH_PRIMITIVE_L_ZEROS; DIVIDES_ZERO]);;

