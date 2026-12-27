(* ========================================================================= *)
(* The Dedekind eta function and its transformation law under the modular    *)
(* group.                                                                    *)
(*                                                                           *)
(*   modular_eta_log z =                                                     *)
(*     Cx pi * ii * z / Cx(&12) +                                            *)
(*     infsum (from 1) (\n. clog(Cx(&1) - nome (&1) z pow n))                *)
(*   modular_eta z = cexp(modular_eta_log z)                                 *)
(*                                                                           *)
(* The two definitions and the first properties of eta stand in              *)
(* Modular/discriminant.ml, where the discriminant is defined as the 24th    *)
(* power of eta: for z in the upper half-plane, with q = exp(2 pi i z),      *)
(*   eta(z) = exp(pi i z / 12) prod_{n >= 1} (1 - q^n)                       *)
(* in terms of Euler's function (MODULAR_ETA_EULER_FUNCTION; here            *)
(* MODULAR_ETA_NOME, with nome (&24) z = exp(pi i z / 12)); eta has no zero  *)
(* at any complex number (MODULAR_ETA_NONZERO) and eta(z)^24 is the          *)
(* discriminant (MODULAR_ETA_POW_24). The eta function is defined as the     *)
(* exponential of modular_eta_log, and not as the product itself, so that    *)
(* it has no zero anywhere: the product converges only in the upper          *)
(* half-plane, and at a rational real point, where q is a root of unity,     *)
(* the partial products vanish from some index on. So modular_eta_log is a   *)
(* logarithm of eta everywhere (CEXP_MODULAR_ETA_LOG), and it is             *)
(* holomorphic on the upper half-plane.                                      *)
(*                                                                           *)
(* Main results. Here z is in the upper half-plane, g is a matrix of the     *)
(* modular group with the rows (a,b) and (c,d), g z = fractional_linear g z, *)
(* c z + d = automorphy_factor g z, s(d,c) is the Dedekind sum               *)
(* dedekind_sum d c of Library/dedekind_sums.ml, and csqrt and clog are the  *)
(* principal square root and logarithm.                                      *)
(*   HOLOMORPHIC_ON_MODULAR_ETA: eta is holomorphic.                         *)
(*   HAS_COMPLEX_DERIVATIVE_MODULAR_ETA,                                     *)
(*   HAS_COMPLEX_DERIVATIVE_MODULAR_ETA_LOG: the derivative of eta is        *)
(*     (pi i / 12) E_2(z) eta(z), and that of its logarithm is               *)
(*     (pi i / 12) E_2(z), where E_2 = eisenstein_e 2.                       *)
(*   EULER_FUNCTION_INTEGER_SERIES: Euler's function is the sum of a power   *)
(*     series with integer coefficients a(n), a(0) = 1, on the unit disc.    *)
(*   LIM_MODULAR_ETA_DIV_NOME: eta(z) / nome (&24) z tends to 1 at +i oo.    *)
(*   MODULAR_ETA_ADD_INT: eta(z + n) = exp(pi i n / 12) eta(z) for every     *)
(*     integer n.                                                            *)
(*   MODULAR_ETA_INVERSION: eta(-1/z) = csqrt(-i z) eta(z).                  *)
(*   MODULAR_ETA_FRACTIONAL_LINEAR (Dedekind's functional equation): if      *)
(*     c > 0 then                                                            *)
(*       eta(g z) = exp(pi i Phi(g) / 12) csqrt(-i (c z + d)) eta(z)         *)
(*     with Rademacher's function Phi(g) = (a + d) / c - 12 s(d,c).          *)
(*     MODULAR_ETA_LOG_FRACTIONAL_LINEAR is its logarithmic form             *)
(*       log eta(g z) =                                                      *)
(*       log eta(z) + clog(-i (c z + d)) / 2 + pi i Phi(g) / 12              *)
(*     for the logarithm modular_eta_log, with MODULAR_ETA_LOG_ADD_INT and   *)
(*     MODULAR_ETA_LOG_INVERSION for translations and the inversion.         *)
(*   MODULAR_ETA_FRACTIONAL_LINEAR_NEG: if c < 0 then                        *)
(*       eta(g z) = exp(pi i ((a + d) / c + 12 s(d,-c)) / 12)                *)
(*                  csqrt(i (c z + d)) eta(z).                               *)
(*                                                                           *)
(* Method. The 24th power of eta is the discriminant, which gives the        *)
(* derivative of eta and of its logarithm. By the law of E_2                 *)
(* (EISENSTEIN_E_2_INVERSION in Modular/eisenstein.ml) the two sides of the  *)
(* logarithmic law for the inversion have the same derivative, and they      *)
(* agree at z = i. A matrix with c > 1 is the product of a matrix with a     *)
(* smaller positive lower left entry, the inversion and a translation; this  *)
(* gives the logarithmic law by induction on c (RADEMACHER_PHI_INDUCT),      *)
(* where the constants are added up by Rademacher's step formula             *)
(* (RADEMACHER_PHI_STEP, a form of the reciprocity law of the Dedekind sums) *)
(* and the logarithms of the automorphy factors by CLOG_ADD_RE_POS_NEG_II.   *)
(* Dedekind's functional equation is the exponential of the logarithmic law. *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 46 theorems of this file are kept.  *)

needs "Modular/discriminant.ml";;
needs "Library/dedekind_sums.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Euler's function is the sum of a power series with integer coefficients   *)
(* on the unit disc. The partial products are polynomials with integer       *)
(* coefficients, and the n-th of them differs from Euler's function by       *)
(* O(q^(n+1)), so that its coefficients up to q^n are those of Euler's       *)
(* function (QSERIES_BOUNDED_DIV_NOME_POW, for the series in the nome).      *)
(* ------------------------------------------------------------------------- *)

let EULER_FUNCTION_PARTIAL_PRODUCT_BOUND = prove
 (`!q n. norm q <= &1 / &2
         ==> norm(euler_function q -
                  cproduct (1..n) (\m. Cx(&1) - q pow m)) <=
             &2 * exp(&1) * norm q pow (n + 1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `r = norm(q:complex)` THEN
  SUBGOAL_THEN `&0 <= r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. sum(1..k) (\i. r pow i) <= &1 - r pow k` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH; real_pow;
                ARITH_RULE `1 <= SUC k`] THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `s <= &1 - p /\ &0 <= (&1 - &2 * r) * p
      ==> s + r * p <= &1 - r * p`) THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. norm(cproduct (1..k) (\m. Cx(&1) - q pow m)) <= exp(&1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NORM_CPRODUCT_LE_EXP o
      lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= (z:real)`) THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE; NORM_NEG; COMPLEX_NORM_POW;
      COMPLEX_RING `(Cx(&1) - w) - Cx(&1) = --w`] THEN
    ASM_SMT_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. norm(cproduct (1..n + k) (\m. Cx(&1) - q pow m) -
             cproduct (1..n) (\m. Cx(&1) - q pow m)) <=
        exp(&1) * r pow (n + 1) * (&2 - &2 * r pow k)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; VECTOR_SUB_REFL; NORM_0; real_pow] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES; CPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC k`;
      COMPLEX_RING `a * (Cx(&1) - t) - b:complex = (a - b) - a * t`] THEN
    MATCH_MP_TAC(NORM_ARITH
     `!a b. norm(x:complex) <= a /\ norm(y:complex) <= b /\ a + b <= c
            ==> norm(x - y) <= c`) THEN
    MAP_EVERY EXISTS_TAC
     [`exp(&1) * r pow (n + 1) * (&2 - &2 * r pow k)`;
      `exp(&1) * r pow (SUC(n + k))`] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE];
      REWRITE_TAC[real_pow; REAL_POW_ADD; REAL_POW_1] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= e * p * r * x * (&1 - &2 * r)
        ==> e * (p * r) * (&2 - &2 * x) + e * r * p * x <=
            e * (p * r) * (&2 - &2 * r * x)`) THEN
      ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_EXP_POS_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC
   `\k. cproduct (1..k) (\m. Cx(&1) - q pow m) -
        cproduct (1..n) (\m. Cx(&1) - q pow m)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN ASM_SMT_TAC[LIM_CONST; EULER_FUNCTION_PRODUCT];
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `n:num` THEN
    X_GEN_TAC `m:num` THEN REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= e * p * x
      ==> a <= e * p * (&2 - &2 * x) ==> a <= &2 * e * p`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_EXP_POS_LE]]);;

let EULER_FUNCTION_INTEGER_SERIES_LEMMA_1 = prove
 (`!m. ?a. (!n. integer(a n)) /\
           !z. &0 < Im z
               ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                    cproduct (1..m) (\k. Cx(&1) - nome (&1) z pow k))
                   (from 0)`,
  INDUCT_TAC THEN
  REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH; ARITH_RULE `1 <= SUC m`] THENL
   [MATCH_MP_TAC INTEGER_QSERIES_CONST THEN REWRITE_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGER_QSERIES_MUL THEN ASM_REWRITE_TAC[REAL_LT_01] THEN
  MATCH_MP_TAC INTEGER_QSERIES_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGER_QSERIES_CONST THEN REWRITE_TAC[INTEGER_CLOSED];
    EXISTS_TAC `\n. if n = SUC m then &1 else &0` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED];
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[MESON[] `Cx(if p then &1 else &0) = if p then Cx(&1) else
        Cx(&0)`; QSERIES_NOME_POW]]]);;

let EULER_FUNCTION_INTEGER_SERIES = prove
 (`?a. (!n. integer(a n)) /\ a 0 = &1 /\
       !q. norm q < &1
           ==> ((\n. Cx(a n) * q pow n) sums euler_function q) (from 0)`,
  ABBREV_TAC
   `c = \n. higher_complex_derivative n euler_function (Cx(&0)) /
            Cx(&(FACT n))` THEN
  SUBGOAL_THEN
   `!q. norm q < &1
        ==> ((\n. c n * q pow n) sums euler_function q) (from 0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "c" THEN
    MP_TAC(ISPECL [`euler_function`; `Cx(&0)`; `q:complex`; `&1`]
      HOLOMORPHIC_POWER_SERIES) THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_EULER_FUNCTION; COMPLEX_IN_BALL_0;
                    COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ?x. integer x /\ (c:num->complex) n = Cx x` MP_TAC THENL
   [X_GEN_TAC `m:num` THEN
    X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC (SPEC `m:num`
      EULER_FUNCTION_INTEGER_SERIES_LEMMA_1) THEN
    EXISTS_TAC `(a:num->real) m` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`&1`;
      `\z. euler_function(nome (&1) z) -
           cproduct (1..m) (\k. Cx(&1) - nome (&1) z pow k)`;
      `\n. (c:num->complex) n - Cx(a n)`; `&0`; `m + 1`]
     QSERIES_BOUNDED_DIV_NOME_POW) THEN
    REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; SERIES_SUB; NORM_NOME_LT_1;
          REAL_LT_01];
        EXISTS_TAC `&2 * exp(&1)` THEN
        MP_TAC(BETA_RULE(ISPECL
         [`&1`;
          `\q. norm((euler_function q -
                     cproduct (1..m) (\k. Cx(&1) - q pow k)) /
                    q pow (m + 1)) <= &2 * exp(&1)`]
         EVENTUALLY_AT_IM_POSINFINITY_NOME)) THEN
        REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `&1 / &2` THEN
        ASM_SMT_TAC[dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_DIV;
          COMPLEX_NORM_POW; REAL_LE_LDIV_EQ; REAL_POW_LT;
            EULER_FUNCTION_PARTIAL_PRODUCT_BOUND]];
      DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
      REWRITE_TAC[ARITH_RULE `m < m + 1`; COMPLEX_SUB_0]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CX_INJ; higher_complex_derivative; COMPLEX_DIV_1;
     EULER_FUNCTION_0];
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The eta function: the derivative and the behaviour at +i oo.              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETA_NOME = prove
 (`!z. &0 < Im z
       ==> modular_eta z = nome (&24) z * euler_function(nome (&1) z)`,
  SIMP_TAC[MODULAR_ETA_EULER_FUNCTION] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[nome] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let COMPLEX_DIFFERENTIABLE_AT_MODULAR_ETA_LOG = prove
 (`!z. &0 < Im z ==> modular_eta_log complex_differentiable at z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_eta_log =
    \z. Cx pi * ii * z / Cx(&12) +
        ((\q. infsum (from 1) (\n. clog(Cx(&1) - q pow n))) o nome (&1)) z`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; modular_eta_log; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_ADD THEN REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THENL
   [COMPLEX_DIFFERENTIABLE_TAC;
    ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_COMPOSE_AT;
      COMPLEX_DIFFERENTIABLE_AT_NOME; complex_differentiable;
      EULER_FUNCTION_LOG_SERIES; NORM_NOME_LT_1]]);;

let COMPLEX_DIFFERENTIABLE_AT_MODULAR_ETA = prove
 (`!z. &0 < Im z ==> modular_eta complex_differentiable at z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_eta = cexp o modular_eta_log` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; modular_eta; o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_COMPOSE_AT;
    COMPLEX_DIFFERENTIABLE_AT_MODULAR_ETA_LOG;
      COMPLEX_DIFFERENTIABLE_AT_CEXP]);;

let HAS_COMPLEX_DERIVATIVE_MODULAR_ETA = prove
 (`!z. &0 < Im z
       ==> (modular_eta has_complex_derivative
            Cx pi * ii / Cx(&12) * eisenstein_e 2 z * modular_eta z) (at z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_DIFFERENTIABLE_AT_MODULAR_ETA) THEN
  REWRITE_TAC[complex_differentiable] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:complex`) THEN
  SUBGOAL_THEN
   `d = Cx pi * ii / Cx(&12) * eisenstein_e 2 z * modular_eta z`
   (fun th -> ASM_REWRITE_TAC[SYM th]) THEN
  MP_TAC(ISPECL [`modular_eta`; `d:complex`; `z:complex`; `24`]
    HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
  ASM_REWRITE_TAC[MODULAR_ETA_POW_24; ETA_AX] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP HAS_COMPLEX_DERIVATIVE_MODULAR_DISCRIMINANT) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  REWRITE_TAC[GSYM MODULAR_ETA_POW_24] THEN
  MP_TAC(SPEC_ALL MODULAR_ETA_NONZERO) THEN
  SUBST1_TAC(SYM(NUM_REDUCE_CONV `SUC 23`)) THEN
  REWRITE_TAC[complex_pow] THEN
  MP_TAC(ISPECL [`modular_eta z`; `23`] COMPLEX_POW_EQ_0) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_FIELD);;

let HOLOMORPHIC_ON_MODULAR_ETA = prove
 (`modular_eta holomorphic_on upper_halfplane`,
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_MODULAR_ETA]);;

let LIM_MODULAR_ETA_DIV_NOME = prove
 (`((\z. modular_eta z / nome (&24) z) --> Cx(&1)) at_im_posinfinity`,
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\z. euler_function(nome (&1) z)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT] THEN EXISTS_TAC `&0` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MODULAR_ETA_NOME] THEN
    MP_TAC(SPECL [`&24`; `z:complex`] NOME_NZ) THEN CONV_TAC COMPLEX_FIELD;
    ASM_SMT_TAC[LIM_AT_IM_POSINFINITY_NOME; LIM_EULER_FUNCTION_AT_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* A holomorphic logarithm of the eta function on the upper half-plane.      *)
(* ------------------------------------------------------------------------- *)

let CEXP_MODULAR_ETA_LOG = prove
 (`!z. cexp(modular_eta_log z) = modular_eta z`,
  REWRITE_TAC[modular_eta]);;

let HAS_COMPLEX_DERIVATIVE_MODULAR_ETA_LOG = prove
 (`!z. &0 < Im z
       ==> (modular_eta_log has_complex_derivative
            Cx pi * ii / Cx(&12) * eisenstein_e 2 z) (at z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP COMPLEX_DIFFERENTIABLE_AT_MODULAR_ETA_LOG) THEN
  REWRITE_TAC[complex_differentiable] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:complex`) THEN
  SUBGOAL_THEN `d = Cx pi * ii / Cx(&12) * eisenstein_e 2 z`
   (fun th -> ASM_REWRITE_TAC[SYM th]) THEN
  MP_TAC(ISPECL
   [`cexp o modular_eta_log`; `modular_eta`; `cexp(modular_eta_log z) * d`;
    `upper_halfplane`; `z:complex`]
   HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE; o_THM;
      COMPLEX_DIFF_CHAIN_AT; HAS_COMPLEX_DERIVATIVE_CEXP;
      CEXP_MODULAR_ETA_LOG];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_MODULAR_ETA) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  ASM_SIMP_TAC[CEXP_MODULAR_ETA_LOG] THEN
  MP_TAC(SPEC_ALL MODULAR_ETA_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Translations by integers.                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETA_LOG_ADD_INT = prove
 (`!z n. modular_eta_log(z + Cx(real_of_int n)) =
         modular_eta_log z + Cx pi * ii / Cx(&12) * Cx(real_of_int n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_eta_log] THEN
  MP_TAC(SPECL [`&1`; `z:complex`; `real_of_int n`]
    NOME_ADD_INTEGER_PERIOD) THEN
  REWRITE_TAC[REAL_MUL_RID; INTEGER_REAL_OF_INT] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_FIELD);;

let MODULAR_ETA_ADD_INT = prove
 (`!z n. modular_eta(z + Cx(real_of_int n)) =
         cexp(Cx pi * ii / Cx(&12) * Cx(real_of_int n)) * modular_eta z`,
  REWRITE_TAC[modular_eta; MODULAR_ETA_LOG_ADD_INT; CEXP_ADD;
              COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The inversion z |-> -1/z. The difference of the two sides of the          *)
(* logarithmic law has the derivative 0 by the law of E_2, and it is 0 at    *)
(* z = i.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETA_LOG_INVERSION = prove
 (`!z. &0 < Im z
       ==> modular_eta_log(--inv z) =
           modular_eta_log z + clog(--ii * z) / Cx(&2)`,
  SUBGOAL_THEN
   `?c. !z. z IN upper_halfplane
            ==> modular_eta_log(--inv z) -
                (modular_eta_log z + clog(--ii * z) / Cx(&2)) = c`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
                IN_UPPER_HALFPLANE] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z = Cx(&0)) /\ &0 < Im(--inv z)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IM_NEG; IM_COMPLEX_INV_LT_0; IM_CX];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z. modular_eta_log(--inv z)`;
      `(Cx pi * ii / Cx(&12) * eisenstein_e 2 (--inv z)) * inv(z pow 2)`;
      `\z. modular_eta_log z + clog(--ii * z) / Cx(&2)`;
      `Cx pi * ii / Cx(&12) * eisenstein_e 2 z + inv(Cx(&2) * z)`;
      `at(z:complex)`] HAS_COMPLEX_DERIVATIVE_SUB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\z:complex. --inv z`; `modular_eta_log`; `inv(z pow 2):complex`;
          `Cx pi * ii / Cx(&12) * eisenstein_e 2 (--inv z)`; `z:complex`]
         COMPLEX_DIFF_CHAIN_AT) THEN
        ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_MODULAR_ETA_LOG; o_DEF] THEN
        DISCH_THEN MATCH_MP_TAC THEN COMPLEX_DIFF_TAC THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
        CONV_TAC COMPLEX_FIELD;
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
        ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_MODULAR_ETA_LOG] THEN
        COMPLEX_DIFF_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II; REAL_NEG_NEG] THEN
        UNDISCH_TAC `~(z = Cx(&0))` THEN
        MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `d = d' ==> (f has_complex_derivative d) net
                 ==> (f has_complex_derivative d') net`) THEN
    ASM_SIMP_TAC[EISENSTEIN_E_2_INVERSION] THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN
    MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  SUBGOAL_THEN `c = Cx(&0)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[IM_II; REAL_LT_01; COMPLEX_INV_II; COMPLEX_NEG_NEG;
      COMPLEX_RING `--ii * ii = --(ii pow 2)`; COMPLEX_POW_II_2; CLOG_1] THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

let MODULAR_ETA_INVERSION = prove
 (`!z. &0 < Im z
       ==> modular_eta(--inv z) = csqrt(--ii * z) * modular_eta z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(--ii * z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II; RE_CX];
    ALL_TAC] THEN
  MP_TAC(SPEC `--inv z` CEXP_MODULAR_ETA_LOG) THEN
  MP_TAC(SPEC_ALL CEXP_MODULAR_ETA_LOG) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MODULAR_ETA_LOG_INVERSION; CSQRT_CEXP_CLOG; CEXP_ADD] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Dedekind's functional equation in logarithmic form, for the matrices of   *)
(* the modular group with a positive lower left entry c: by induction on c   *)
(* with Rademacher's step formula (RADEMACHER_PHI_INDUCT), since the matrix  *)
(* with the rows (a,b), (c,d), d = q c - r, is the product of the matrix     *)
(* with the rows (q a - b,a), (r,c) and z |-> -1 / (z + q). The principal    *)
(* logarithms of the automorphy factors are added up by a lemma: if u, v     *)
(* and w have positive real parts and u v = -i w, then                       *)
(* clog u + clog v = clog w - pi i / 2.                                      *)
(* ------------------------------------------------------------------------- *)

let CLOG_ADD_RE_POS_NEG_II = prove
 (`!u v w. &0 < Re u /\ &0 < Re v /\ &0 < Re w /\ u * v = --ii * w
           ==> clog u + clog v = clog w - Cx pi * ii / Cx(&2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC PI_POS THEN
  SUBGOAL_THEN `clog u + clog v = clog(u * v)` SUBST1_TAC THENL
   [ASM_SMT_TAC[CLOG_MUL_SIMPLE; RE_CLOG_POS_LT_IMP; RE_CX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `clog(--ii * w) = clog(--ii) + clog w` SUBST1_TAC THENL
   [ASM_SMT_TAC[CLOG_MUL_SIMPLE; CLOG_NEG_II; COMPLEX_MUL_LNEG; IM_NEG;
     IM_MUL_II; RE_CX; COMPLEX_NEG_EQ_0; RE_CLOG_POS_LT_IMP];
    REWRITE_TAC[CLOG_NEG_II; CX_DIV] THEN CONV_TAC COMPLEX_FIELD]);;

let MODULAR_ETA_LOG_FRACTIONAL_LINEAR_LEMMA_1 = prove
 (`!c a b d:int.
      0 < c /\ a * d - b * &c = &1
      ==> !z. &0 < Im z
              ==> modular_eta_log
                   ((Cx(real_of_int a) * z + Cx(real_of_int b)) /
                    (Cx(&c) * z + Cx(real_of_int d))) =
                  modular_eta_log z +
                  clog(--ii * (Cx(&c) * z + Cx(real_of_int d))) / Cx(&2) +
                  Cx pi * ii / Cx(&12) *
                  Cx(real_of_int(a + d) / &c - &12 * dedekind_sum d c)`,
  MATCH_MP_TAC RADEMACHER_PHI_INDUCT THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[RADEMACHER_PHI_BASE; COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN
     `(Cx(real_of_int a) * z + Cx(real_of_int b)) /
      (z + Cx(real_of_int d)) =
      --inv(z + Cx(real_of_int d)) + Cx(real_of_int a)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (INT_ARITH
       `a * d - b * &1:int = &1 ==> b = a * d - &1`)) THEN
      REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL] THEN
      SUBGOAL_THEN `~(z + Cx(real_of_int d) = Cx(&0))` MP_TAC THENL
       [ASM_SMT_TAC[IM_CX; IM_ADD];
        CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_ETA_LOG_ADD_INT; MODULAR_ETA_LOG_INVERSION; IM_ADD;
      IM_CX; REAL_ADD_RID; CX_ADD] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ABBREV_TAC `y = z + Cx(real_of_int q)` THEN
  SUBGOAL_THEN `&0 < Im y` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < c` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP (INT_ARITH
   `r:int = q * c - d ==> d = q * c - r`)) THEN
  SUBGOAL_THEN
   `&0 < Im(Cx(&c) * z + Cx(real_of_int(q * &c - &r))) /\
    &0 < Im(Cx(&r) * --inv y + Cx(&c))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_CX; REAL_ADD_RID] THEN
    ASM_SMT_TAC[REAL_LT_MUL; IM_NEG; IM_COMPLEX_INV_LT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&c) * z + Cx(real_of_int(q * &c - &r)) = Cx(&0)) /\
    ~(Cx(&r) * --inv y + Cx(&c) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_CX];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `--inv y`) THEN
  ASM_SIMP_TAC[int_of_num_th; IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0] THEN
  SUBGOAL_THEN
   `(Cx(real_of_int a) * z + Cx(real_of_int b)) /
    (Cx(&c) * z + Cx(real_of_int(q * &c - &r))) =
    (Cx(real_of_int(q * a - b)) * --inv y + Cx(real_of_int a)) /
    (Cx(&r) * --inv y + Cx(&c))`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(Cx(&c) * z + Cx(real_of_int(q * &c - &r)) = Cx(&0))`;
      `~(Cx(&r) * --inv y + Cx(&c) = Cx(&0))`; `~(y = Cx(&0))`] THEN
    EXPAND_TAC "y" THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MODULAR_ETA_LOG_INVERSION] THEN
  SUBGOAL_THEN
   `modular_eta_log y =
    modular_eta_log z + Cx pi * ii / Cx(&12) * Cx(real_of_int q)`
  SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[MODULAR_ETA_LOG_ADD_INT]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`c:num`; `r:num`; `a:int`; `b:int`; `q * &c - &r:int`; `q:int`]
   RADEMACHER_PHI_STEP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`--ii * (Cx(&r) * --inv y + Cx(&c))`; `--ii * y`;
    `--ii * (Cx(&c) * z + Cx(real_of_int(q * &c - &r)))`]
   CLOG_ADD_RE_POS_NEG_II) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II; REAL_NEG_NEG] THEN
    MP_TAC COMPLEX_POW_II_2 THEN UNDISCH_TAC `~(y = Cx(&0))` THEN
    EXPAND_TAC "y" THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[CX_ADD; CX_SUB] THEN CONV_TAC COMPLEX_FIELD);;

let MODULAR_ETA_LOG_FRACTIONAL_LINEAR = prove
 (`!g z. g IN group_carrier modular_group /\ &0 < g$2$1 /\
         z IN upper_halfplane
         ==> modular_eta_log(fractional_linear g z) =
             modular_eta_log z +
             clog(--ii * automorphy_factor g z) / Cx(&2) +
             Cx pi * ii / Cx(&12) *
             Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
                &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT;
              FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2;
              IN_UPPER_HALFPLANE] THEN
  ASM_SMT_TAC[MODULAR_ETA_LOG_FRACTIONAL_LINEAR_LEMMA_1; INT_OF_NUM_LT]);;

(* ------------------------------------------------------------------------- *)
(* Dedekind's functional equation, and the matrices of the modular group     *)
(* with c < 0: the matrix -g acts in the same way as g.                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETA_FRACTIONAL_LINEAR = prove
 (`!g z. g IN group_carrier modular_group /\ &0 < g$2$1 /\
         z IN upper_halfplane
         ==> modular_eta(fractional_linear g z) =
             cexp(Cx pi * ii / Cx(&12) *
                  Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
                     &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))) *
             csqrt(--ii * automorphy_factor g z) * modular_eta z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < Im z /\ &0 < Im(fractional_linear g z) /\
    ~(--ii * automorphy_factor g z = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; II_NZ;
     FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
     AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL MODULAR_ETA_LOG_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `cexp`) THEN
  ASM_SIMP_TAC[CEXP_ADD; CEXP_MODULAR_ETA_LOG; GSYM CSQRT_CEXP_CLOG] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

let MODULAR_ETA_FRACTIONAL_LINEAR_NEG = prove
 (`!g z. g IN group_carrier modular_group /\ g$2$1 < &0 /\
         z IN upper_halfplane
         ==> modular_eta(fractional_linear g z) =
             cexp(Cx pi * ii / Cx(&12) *
                  Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) +
                     &12 * dedekind_sum (g$2$2) (num_of_int(--(g$2$1))))) *
             csqrt(ii * automorphy_factor g z) * modular_eta z`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`ring_mat2 (--a) (--b) (--c) (--d):int^2^2`; `z:complex`]
    MODULAR_ETA_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_NEG; RING_MAT2_COMPONENT;
                  FRACTIONAL_LINEAR_NEG; AUTOMORPHY_FACTOR_NEG] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DEDEKIND_SUM_NEG; COMPLEX_RING `--ii * --w = ii * w`] THEN
  ASM_SMT_TAC[int_neg_th; real_div; REAL_INV_NEG]);;

(* ------------------------------------------------------------------------- *)
(* A lemma on the principal square root: csqrt(-i w) = exp(-pi i / 4)        *)
(* csqrt w for w in the upper half-plane.                                    *)
(* ------------------------------------------------------------------------- *)

let CSQRT_NEG_II_MUL = prove
 (`!w. &0 < Im w
       ==> csqrt(--ii * w) = cexp(--(Cx pi * ii / Cx(&4))) * csqrt w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `clog(--ii * w) = clog(--ii) + clog w` ASSUME_TAC THENL
   [ASM_SMT_TAC[CLOG_MUL_SIMPLE; COMPLEX_NEG_EQ_0; CLOG_NEG_II;
     COMPLEX_MUL_LNEG; IM_NEG; IM_MUL_II; RE_CX; IM_CLOG_POS_LT_IMP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CSQRT_CEXP_CLOG; COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; II_NZ;
    GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CLOG_NEG_II; CX_DIV] THEN CONV_TAC COMPLEX_FIELD);;
