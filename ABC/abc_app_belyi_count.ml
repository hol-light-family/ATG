(* ========================================================================= *)
(* The Riemann-Hurwitz count for Shabat polynomials and                      *)
(* their radical polynomial (Belyi cluster of the abc applications).       *)
(*                                                                           *)
(* A Shabat (Belyi) polynomial is a nonconstant polynomial P whose finite  *)
(* critical values lie in the set of 0 and 1: P'(z) = 0 implies P(z) = 0   *)
(* or P(z) = 1. As a map of P^1 it is unramified outside 0, 1 and infinity, *)
(* and infinity is totally ramified.                                       *)
(* - ABC_APP_BELYI_SHABAT_COUNT: if P has exact degree N >= 1, the set of   *)
(*   z with P(z) = 0 or P(z) = 1 has exactly N + 1 elements (so with the    *)
(*   point at infinity the fibres of 0, 1 and infinity have N + 2 points,   *)
(*   the Riemann-Hurwitz count for genus 0). Proof: the zero orders of P,   *)
(*   P - 1 and P' sum to N, N and N - 1 (NSUM_ZERO_ORDER_COMPLEX_POLYFUN);  *)
(*   at a zero of P or P - 1 the order of P' is one less, and P' has no     *)
(*   other zeros, so N - 1 = (N - A) + (N - B) for the A zeros of P and the *)
(*   B zeros of P - 1.                                                       *)
(* - ABC_APP_BELYI_SHABAT_RADICAL: for P with rational coefficients there is *)
(*   a rational polynomial g of exact degree N + 1 whose zeros are exactly  *)
(*   the z with P(z) = 0 or P(z) = 1 (the radical of P (P - 1)); namely     *)
(*   g = P (P - 1) / P', an exact division by the zero orders              *)
(*   (ABC_APP_RATPOLY_DIVIDES_ZERO_ORDER), with exact degree N + 1 by the    *)
(*   count.                                                                  *)
(* The derivative is written explicitly, see ABC_APP_POLY_DERIVATIVE of      *)
(* ABC/abc_app_belyi_lib.ml.                                                 *)
(* Priority: real (the coefficients are real numbers).                       *)
(*                                                                           *)
(* Internal lemmas: ABC_APP_BELYI_ZERO_ORDER_DERIVATIVE (at a zero of f the   *)
(* derivative has order one less), ABC_APP_BELYI_NSUM_PRED,                  *)
(* ABC_APP_BELYI_COUNT_LEMMA (the counting argument on zero orders),         *)
(* ABC_APP_BELYI_SHABAT_SETTING (P and P - 1 have the same derivative, with  *)
(* the coefficients (i + 1) c (i + 1)),                                      *)
(* ABC_APP_BELYI_RADICAL_LEMMA (the zero orders of P, P - 1 and P' at the    *)
(* marks: P' divides P (P - 1) and the quotient vanishes exactly there).     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_app_belyi_lib.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The count of the fibres over 0 and 1.                                     *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_ZERO_ORDER_DERIVATIVE = prove
 (`!(f:complex->complex) z.
        f holomorphic_on (:complex) /\
        ~(eventually (\w. f w = Cx(&0)) (at z)) /\ f z = Cx(&0)
        ==> zero_order (complex_derivative f) z = zero_order f z - 1`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ZERO_ORDER_UNIQUE_DERIVATIVE THEN
  ASM_SMT_TAC[higher_complex_derivative_alt; HIGHER_COMPLEX_DERIVATIVE_ZERO_ORDER;
    OPEN_UNIV; HIGHER_COMPLEX_DERIVATIVE_LT_ZERO_ORDER]);;

let ABC_APP_BELYI_NSUM_PRED = prove
 (`!(f:A->num) s.
        FINITE s /\ (!x. x IN s ==> 1 <= f x)
        ==> nsum s (\x. f x - 1) + CARD s = nsum s f`,
  ASM_SMT_TAC[CARD_EQ_NSUM; NSUM_ADD; NSUM_EQ]);;

let ABC_APP_BELYI_COUNT_LEMMA = prove
 (`!(A:complex->bool) B C (f:complex->num) (g:complex->num) (h:complex->num) N.
        1 <= N /\ FINITE A /\ FINITE B /\ FINITE C /\ DISJOINT A B /\
        C SUBSET (A UNION B) /\
        nsum A f = N /\ nsum B g = N /\ nsum C h = N - 1 /\
        (!z. z IN A ==> 1 <= f z /\ h z = f z - 1) /\
        (!z. z IN B ==> 1 <= g z /\ h z = g z - 1) /\
        (!z. ~(z IN C) ==> h z = 0)
        ==> CARD(A UNION B) = N + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `nsum (A UNION B) (h:complex->num) = N - 1` MP_TAC THENL
   [ASM_SMT_TAC[NSUM_SUPERSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A:complex->bool) INTER B = {}` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DISJOINT]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_UNION; CARD_UNION] THEN
  SUBGOAL_THEN `nsum A (h:complex->num) = nsum A (\x. f x - 1) /\
                nsum B h = nsum B (\x. g x - 1)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[ABC_APP_BELYI_NSUM_PRED]);;

(* ------------------------------------------------------------------------- *)
(* A polynomial P of degree N >= 1 and P - 1 have the same derivative, with  *)
(* the coefficients (i + 1) c (i + 1) for i <= N - 1.                        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_SHABAT_SETTING = prove
 (`!(c:num->real) N.
        1 <= N
        ==> (!z. vsum(1..N) (\i. Cx(&i * c i) * z pow (i - 1)) =
                 vsum(0..N-1) (\i. Cx(&(i + 1) * c(i + 1)) * z pow i)) /\
            complex_derivative (\z. vsum(0..N) (\i. Cx(c i) * z pow i)) =
            (\z. vsum(0..N-1) (\i. Cx(&(i + 1) * c(i + 1)) * z pow i)) /\
            complex_derivative
             (\z. vsum(0..N) (\i. Cx(if i = 0 then c 0 - &1 else c i) *
                                  z pow i)) =
            (\z. vsum(0..N-1) (\i. Cx(&(i + 1) * c(i + 1)) * z pow i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FUN_EQ_THM; ABC_APP_POLY_DERIVATIVE;
               GSYM ABC_APP_POLY_DERIVATIVE_SHIFT] THEN
  ASM_SMT_TAC[VSUM_EQ_NUMSEG]);;

let ABC_APP_BELYI_SHABAT_COUNT = prove
 (`!(c:num->real) N.
        1 <= N /\ ~(c N = &0) /\
        (!z. vsum(1..N) (\i. Cx(&i * c i) * z pow (i - 1)) = Cx(&0)
             ==> vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&0) \/
                 vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1))
        ==> FINITE {z | vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&0) \/
                        vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1)} /\
            CARD {z | vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&0) \/
                      vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1)} = N + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_APP_BELYI_SHABAT_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:num->real`; `N:num`] ABC_APP_POLY_ROOT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\i. if i = 0 then (c:num->real) 0 - &1 else c i`;
                           `N:num`] ABC_APP_POLY_ROOT_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\i. &(i + 1) * (c:num->real)(i + 1)`; `N - 1`]
    ABC_APP_POLY_ROOT_FACTS)) THEN
  ASM_SIMP_TAC[SUB_ADD; REAL_ENTIRE; REAL_OF_NUM_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SET_RULE `{z:complex | p z \/ q z} = {z | p z} UNION {z | q z}`;
    COMPLEX_RING `x = Cx(&1) <=> x - Cx(&1) = Cx(&0)`;
    GSYM ABC_APP_POLY_SUB_CONST_REAL; FINITE_UNION] THEN
  MATCH_MP_TAC ABC_APP_BELYI_COUNT_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`{z | vsum(0..N-1) (\i. Cx(&(i + 1) * (c:num->real)(i + 1)) * z pow i) =
          Cx(&0)}`;
    `zero_order (\z. vsum(0..N) (\i. Cx((c:num->real) i) * z pow i))`;
    `zero_order (\z. vsum(0..N) (\i. Cx(if i = 0 then (c:num->real) 0 - &1
                                       else c i) * z pow i))`;
    `zero_order (\z. vsum(0..N-1) (\i. Cx(&(i + 1) * (c:num->real)(i + 1)) *
                                       z pow i))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY;
                ABC_APP_POLY_SUB_CONST_REAL; COMPLEX_SUB_0] THEN
    ASM_SMT_TAC[CX_INJ];
    ASM_SIMP_TAC[SUBSET; IN_UNION; IN_ELIM_THM; ABC_APP_POLY_SUB_CONST_REAL;
      COMPLEX_SUB_0];
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`\z. vsum(0..N) (\i. Cx((c:num->real) i) * z pow i)`;
                   `z:complex`] ABC_APP_BELYI_ZERO_ORDER_DERIVATIVE) THEN
    ASM_REWRITE_TAC[ABC_APP_POLY_HOLOMORPHIC];
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`\z. vsum(0..N) (\i. Cx(if i = 0 then (c:num->real) 0 - &1
                                           else c i) * z pow i)`;
                   `z:complex`] ABC_APP_BELYI_ZERO_ORDER_DERIVATIVE) THEN
    ASM_REWRITE_TAC[ABC_APP_POLY_HOLOMORPHIC];
    ASM_SMT_TAC[ZERO_ORDER_NONZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The radical polynomial.                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_RADICAL_LEMMA = prove
 (`!(P:complex->complex) (P1:complex->complex) (Q:complex->complex).
        (!z. P z = Cx(&0) ==> ~(P1 z = Cx(&0))) /\
        (!z. P1 z = Cx(&0) ==> P z = Cx(&1)) /\
        (!z. P z = Cx(&1) ==> P1 z = Cx(&0)) /\
        P holomorphic_on (:complex) /\ P1 holomorphic_on (:complex) /\
        Q holomorphic_on (:complex) /\
        (!z. ~(eventually (\w. P w = Cx(&0)) (at z))) /\
        (!z. ~(eventually (\w. P1 w = Cx(&0)) (at z))) /\
        complex_derivative P = Q /\ complex_derivative P1 = Q /\
        (!z. Q z = Cx(&0) ==> P z = Cx(&0) \/ P z = Cx(&1))
        ==> (!z. zero_order Q z <= zero_order (\w. P w * P1 w) z) /\
            (!q. q holomorphic_on (:complex) /\
                 (!z. P z * P1 z = Q z * q z)
                 ==> !z. q z = Cx(&0) <=> P z = Cx(&0) \/ P z = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. (P:complex->complex) z = Cx(&0)
        ==> zero_order (\w. P w * P1 w) z = zero_order P z /\
            zero_order Q z = zero_order P z - 1 /\ 1 <= zero_order P z`
  (LABEL_TAC "A") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
      ASM_SMT_TAC[ZERO_ORDER_MUL_NONZERO; OPEN_UNIV];
      ASM_SMT_TAC[ABC_APP_BELYI_ZERO_ORDER_DERIVATIVE];
      ASM_SMT_TAC[ZERO_ORDER_EQ_0; OPEN_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. (P1:complex->complex) z = Cx(&0)
        ==> zero_order (\w. P w * P1 w) z = zero_order P1 z /\
            zero_order Q z = zero_order P1 z - 1 /\ 1 <= zero_order P1 z`
  (LABEL_TAC "B") THENL
   [ASM_SMT_TAC[ZERO_ORDER_MUL_NONZERO; OPEN_UNIV;
      ABC_APP_BELYI_ZERO_ORDER_DERIVATIVE; ZERO_ORDER_EQ_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ZERO_ORDER_NONZERO];
    ALL_TAC] THEN
  X_GEN_TAC `q:complex->complex` THEN STRIP_TAC THEN
  X_GEN_TAC `z:complex` THEN EQ_TAC THENL
   [ASM_SMT_TAC[COMPLEX_ENTIRE];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `zero_order (\w. (P:complex->complex) w * P1 w) z = zero_order Q z`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC ZERO_ORDER_MUL_NONZERO THEN EXISTS_TAC `(:complex)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let ABC_APP_BELYI_SHABAT_RADICAL = prove
 (`!(c:num->real) N.
        1 <= N /\ (!i. rational(c i)) /\ ~(c N = &0) /\
        (!z. vsum(1..N) (\i. Cx(&i * c i) * z pow (i - 1)) = Cx(&0)
             ==> vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&0) \/
                 vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1))
        ==> ?g:num->real.
              (!i. rational(g i)) /\ ~(g(N + 1) = &0) /\
              !z. vsum(0..N+1) (\i. Cx(g i) * z pow i) = Cx(&0) <=>
                  vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&0) \/
                  vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_APP_BELYI_SHABAT_COUNT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_APP_BELYI_SHABAT_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:num->real`; `N:num`] ABC_APP_POLY_ROOT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\i. if i = 0 then (c:num->real) 0 - &1 else c i`;
                           `N:num`] ABC_APP_POLY_ROOT_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. vsum(0..N) (\i. Cx((c:num->real) i) * z pow i)`;
    `\z. vsum(0..N) (\i. Cx(if i = 0 then (c:num->real) 0 - &1 else c i) *
                         z pow i)`;
    `\z. vsum(0..N-1) (\i. Cx(&(i + 1) * (c:num->real)(i + 1)) * z pow i)`]
   ABC_APP_BELYI_RADICAL_LEMMA) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABC_APP_POLY_SUB_CONST_REAL; COMPLEX_SUB_0;
                    ABC_APP_POLY_HOLOMORPHIC] THEN
    ASM_MESON_TAC[CX_INJ; REAL_ARITH `~(&0 = &1)`];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q")) THEN
  MP_TAC(ISPECL
   [`N + N:num`;
    `\z. vsum(0..N) (\i. Cx((c:num->real) i) * z pow i) *
         vsum(0..N) (\i. Cx(if i = 0 then c 0 - &1 else c i) * z pow i)`;
    `\i. &(i + 1) * (c:num->real)(i + 1)`; `N - 1`]
   ABC_APP_RATPOLY_DIVIDES_ZERO_ORDER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABC_APP_RATPOLY_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC ABC_APP_RATPOLY_POLY THEN ASM_SMT_TAC[RATIONAL_SUB;
        RATIONAL_NUM];
      ASM_SMT_TAC[RATIONAL_MUL; RATIONAL_NUM];
      ASM_SIMP_TAC[SUB_ADD; REAL_ENTIRE; REAL_OF_NUM_EQ];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N + N) - (N - 1) = N + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:complex->complex` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "q" (MP_TAC o SPEC `q:complex->complex`) THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_HOLOMORPHIC] THEN DISCH_TAC THEN
  UNDISCH_TAC `abc_app_ratpoly (N + 1) q` THEN REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:num->real` THEN
  SUBGOAL_THEN
   `!z. vsum(0..N+1) (\i. Cx((g:num->real) i) * z pow i) = Cx(&0) <=>
        vsum(0..N) (\i. Cx((c:num->real) i) * z pow i) = Cx(&0) \/
        vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th]) THEN ASSUME_TAC th)
  THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. vsum(0..N+1) (\i. Cx((g:num->real) i) * z pow i) =
        vsum(0..N) (\i. Cx(g i) * z pow i)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
  THENL
   [ASM_SMT_TAC[VSUM_CLAUSES_NUMSEG; COMPLEX_MUL_LZERO;
     COMPLEX_ADD_RID];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(BETA_RULE(ISPECL
    [`N:num`; `\i. Cx((g:num->real) i)`] th)))
   [COMPLEX_POLYFUN_ROOTBOUND; COMPLEX_POLYFUN_FINITE_ROOTS] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[ARITH_RULE `~(N + 1 <= N)`]);;
