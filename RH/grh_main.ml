(* ========================================================================= *)
(* The generalized Riemann hypothesis for Dirichlet L-functions, deduced     *)
(* from the extended Riemann hypothesis of                                   *)
(* RH/extended_riemann_hypothesis.ml: for every Dirichlet character c mod q, *)
(* q not 0, every zero of its L-function dirichlet_lfunction q c in the      *)
(* strip 0 < Re s < 1 has real part 1/2. With it: the same for primitive     *)
(* characters, the Riemann hypothesis in the form that every zero of         *)
(* riemann_zeta other than -2, -4, -6, ... has real part 1/2, and the        *)
(* critical-line statement of RH/extended_riemann_hypothesis.ml for every    *)
(* entire continuation of (s - 1) dedekind_zeta k s.                         *)
(*                                                                           *)
(* The theorems.                                                             *)
(*  - ERH_GRH_DIRICHLET_L_CRITICAL_LINE (the main theorem): if               *)
(*    dirichlet_character q c, ~(q = 0), dirichlet_lfunction q c s = Cx(&0)  *)
(*    and 0 < Re s < 1, then Re s = 1/2.                                     *)
(*  - ERH_GRH_PRIMITIVE_L_CRITICAL_LINE: the same with primitive_character   *)
(*    q c in place of dirichlet_character q c (a special case).              *)
(*  - ERH_GRH_RIEMANN_HYPOTHESIS: if riemann_zeta s = Cx(&0) and s is not    *)
(*    -2 (n + 1) for a natural number n, then Re s = 1/2. This is the        *)
(*    Riemann hypothesis in the form that excludes the trivial zeros as      *)
(*    s = -2 (n + 1).                                                        *)
(*  - ERH_GRH_RIEMANN_ZETA_ZEROS: the same statement with the trivial zeros  *)
(*    excluded as s = -(2 n), 1 <= n: every zero of riemann_zeta other than  *)
(*    -2, -4, -6, ... has real part 1/2.                                     *)
(*  - ERH_GRH_DEDEKIND_ZETA_CRITICAL_LINE_ALL: if number_field k (k:A ring), *)
(*    g is entire and g s = (s - 1) dedekind_zeta k s for Re s > 1, then     *)
(*    g(1) is not 0 and every zero of g in 0 < Re s < 1 has Re s = 1/2.      *)
(*    This is the statement of ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE          *)
(*    (RH/extended_riemann_hypothesis.ml) for EVERY such g, not only for the *)
(*    one that the theorem gives.                                            *)
(*                                                                           *)
(* The factorization and the transfer of zeros that the main theorem rests   *)
(* on are in RH/erh_grh_factor.ml. RH/grh_lfun.ml goes on from here:         *)
(* the nonvanishing for Re s > 1/2 (ERH_GRH_DIRICHLET_L_NONZERO), the same   *)
(* facts for the Dirichlet series of a nonprincipal character itself, and    *)
(* where the zeros off the line can lie (ERH_GRH_PRIMITIVE_L_ZEROS,          *)
(* ERH_GRH_DIRICHLET_L_ZEROS).                                               *)
(*                                                                           *)
(* Route. Let z = cexp(Cx(&2) * Cx pi * ii / Cx(&q)) and                     *)
(* K = subfield_generated complex_ring {z}, the cyclotomic field of the      *)
(* q-th roots of unity inside C; it is a number field (ERH_GRH_CYCLO_FACTS   *)
(* of RH/erh_grh_factor.ml). ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE for K      *)
(* gives an entire g with g s = (s - 1) dedekind_zeta K s for Re s > 1 and   *)
(* with its zeros in the strip on the line. For Re s > 1,                    *)
(* dedekind_zeta K s is E(s) times the product of dirichlet_lfunction q c s  *)
(* over all the characters c mod q (ERH_GRH_CYCLO_FACTOR), E(s) being the    *)
(* product of the Euler factors inv(1 - N(P)^-s) of K at the places P above  *)
(* the primes dividing q, which is holomorphic on Re s > 0                   *)
(* (ERH_GRH_EULER_LOCAL_HOLOMORPHIC). ERH_GRH_ZERO_TRANSFER then puts the    *)
(* zeros in the strip of every dirichlet_lfunction q c, c principal or not,  *)
(* on the line: they are zeros of g.                                         *)
(* ERH_GRH_RIEMANN_HYPOTHESIS and ERH_GRH_RIEMANN_ZETA_ZEROS are the main    *)
(* theorem at q = 1 and the character chi_0 1, which is constantly 1 and     *)
(* has the L-function riemann_zeta (DIRICHLET_LFUNCTION_TRIVIAL of           *)
(* Multivariate/zeta.ml). That the zeros in question lie in the strip comes  *)
(* from RH_NONTRIVIAL_ZERO_IN_STRIP for the first and from                   *)
(* RH_RATIONAL_ZETA_EQ_0_LEFT (the zeros with Re s <= 0; both of             *)
(* RH/rh_rational.ml) and ZETA_NONZERO (no zero with 1 <= Re s,              *)
(* 100/pnt.ml) for the second. RH/riemann_hypothesis.ml is not loaded.       *)
(* ERH_GRH_DEDEKIND_ZETA_CRITICAL_LINE_ALL: g agrees on Re s > 1 with the    *)
(* function that ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE gives, hence           *)
(* everywhere, by the identity theorem (ERH_IS_CONTINUATION_EQ_OF_AGREES of  *)
(* RH/erh_dedekind_zeta.ml).                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A Dirichlet character mod q is a function c:num->complex with          *)
(*    dirichlet_character q c (100/dirichlet.ml): c(n + q) = c(n), c(n) = 0  *)
(*    exactly when n is not coprime to q, and c(m n) = c(m) c(n).            *)
(*    primitive_character q c (Sieve/characters.ml) says in addition that    *)
(*    for every divisor r of q other than q there is an a = 1 (mod r),       *)
(*    coprime to q, with c(a) not 1.                                         *)
(*  - The L-function of c is dirichlet_lfunction q c (Multivariate/zeta.ml), *)
(*    defined for all s from the Hurwitz zeta function. For Re s > 1 it is   *)
(*    the sum of the series c(n) / n^s (DIRICHLET_LFUNCTION_SUMS); it is     *)
(*    holomorphic off the point 1 (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION) and   *)
(*    entire for nonprincipal c (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM  *)
(*    with DIRICHLET_CHARACTER_ZEROSUM of 100/dirichlet.ml).                 *)
(*  - The hypothesis ~(q = 0) is there because dirichlet_lfunction 0 c is    *)
(*    identically 0: both sums in its definition are then over the empty     *)
(*    range 1..0.                                                            *)
(*  - riemann_zeta (Multivariate/zeta.ml) is defined for all s, and          *)
(*    riemann_zeta(Cx(&1)) is Cx euler_mascheroni (RIEMANN_ZETA_1), which    *)
(*    is not 0 (ZETA_NONZERO). So the two statements on riemann_zeta need    *)
(*    no hypothesis ~(s = Cx(&1)).                                           *)
(*  - number_field k is defined in ANT/numfield.ml and dedekind_zeta k in    *)
(*    ANT/dedekind_zeta.ml (the Dirichlet series of the ideal counts).       *)
(*    Entire is g holomorphic_on (:complex).                                 *)
(*                                                                           *)
(* Overload priority: complex (stated in the preamble).                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/extended_riemann_hypothesis.ml";;
needs "RH/rh_rational.ml";;
needs "RH/erh_grh_factor.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* GRH for Dirichlet L-functions.                                            *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_DIRICHLET_L_CRITICAL_LINE = prove
 (`!q c s. dirichlet_character q c /\ ~(q = 0) /\
           dirichlet_lfunction q c s = Cx(&0) /\ &0 < Re s /\ Re s < &1
           ==> Re s = &1 / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `q:num` ERH_GRH_CYCLO_FACTS) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `q:num` ERH_GRH_CYCLO_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii / Cx(&q))` THEN
  ABBREV_TAC `K = subfield_generated complex_ring {z}` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `K:complex ring` ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`g:complex->complex`;
    `\s. cproduct {p | prime p /\ p divides q}
           (\p. cproduct (tr_arith_p_place (K:complex ring) p)
                  (\P. inv(Cx(&1) -
                           inv(Cx(&(ideal_norm (ring_of_integers K) P))
                               cpow s))))`;
    `dirichlet_lfunction q`;
    `{c | dirichlet_character q c}`] ERH_GRH_ZERO_TRANSFER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
      ASM_SIMP_TAC[FINITE_SPECIAL_DIVISORS; IN_ELIM_THM] THEN
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_P_PLACE_EQ;
                     NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q];
        REWRITE_TAC[tr_arith_p_place; IN_ELIM_THM] THEN
        ASM_SMT_TAC[ERH_GRH_EULER_LOCAL_HOLOMORPHIC]];
      ASM_SMT_TAC[HOLOMORPHIC_ON_DIRICHLET_LFUNCTION];
      ASM_SMT_TAC[COMPLEX_MUL_AC]];
    ASM_SIMP_TAC[IN_ELIM_THM]]);;

(* The same for primitive characters.                                        *)

let ERH_GRH_PRIMITIVE_L_CRITICAL_LINE = prove
 (`!q c s. primitive_character q c /\ ~(q = 0) /\
           dirichlet_lfunction q c s = Cx(&0) /\ &0 < Re s /\ Re s < &1
           ==> Re s = &1 / &2`,
  ASM_SIMP_TAC[primitive_character; ERH_GRH_DIRICHLET_L_CRITICAL_LINE]);;

(* ------------------------------------------------------------------------- *)
(* The Riemann hypothesis for all the zeros of riemann_zeta, from the main   *)
(* theorem at q = 1. The trivial zeros are excluded as s = -2 (n + 1) in     *)
(* ERH_GRH_RIEMANN_HYPOTHESIS and as s = -(2 n), 1 <= n, in                  *)
(* ERH_GRH_RIEMANN_ZETA_ZEROS.                                               *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_RIEMANN_HYPOTHESIS = prove
 (`!s. riemann_zeta s = Cx(&0) /\ ~(?n. s = --Cx(&2) * (Cx(&n) + Cx(&1)))
       ==> Re s = &1 / &2`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_NONTRIVIAL_ZERO_IN_STRIP) THEN
  MATCH_MP_TAC ERH_GRH_DIRICHLET_L_CRITICAL_LINE THEN
  MAP_EVERY EXISTS_TAC [`1`; `chi_0 1`] THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0; ARITH_EQ] THEN
  ASM_SMT_TAC[FUN_EQ_THM; chi_0; COPRIME_1; DIRICHLET_LFUNCTION_TRIVIAL]);;

let ERH_GRH_RIEMANN_ZETA_ZEROS = prove
 (`!s. riemann_zeta s = Cx(&0) /\ ~(?n. 1 <= n /\ s = --Cx(&(2 * n)))
       ==> Re s = &1 / &2`,
  GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `Re s <= &0` THENL
   [ASM_MESON_TAC[RH_RATIONAL_ZETA_EQ_0_LEFT]; ALL_TAC] THEN
  ASM_CASES_TAC `&1 <= Re s` THENL
   [ASM_MESON_TAC[ZETA_NONZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`1`; `chi_0 1`; `s:complex`]
    ERH_GRH_DIRICHLET_L_CRITICAL_LINE) THEN
  ASM_SMT_TAC[DIRICHLET_CHARACTER_CHI_0; FUN_EQ_THM; chi_0;
    COPRIME_1; DIRICHLET_LFUNCTION_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* ERH for every continuation (not only the one that                         *)
(* ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE gives).                              *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_DEDEKIND_ZETA_CRITICAL_LINE_ALL = prove
 (`!(k:A ring) g.
     number_field k /\ g holomorphic_on (:complex) /\
     (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
     ==> ~(g(Cx(&1)) = Cx(&0)) /\
         !s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0) ==> Re s = &1 / &2`,
  ASM_SMT_TAC[ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE; erh_is_continuation;
    ERH_IS_CONTINUATION_EQ_OF_AGREES]);;
