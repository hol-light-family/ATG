(* ========================================================================= *)
(* The scalar series of a vector valued form with the shape of a generating  *)
(* series of twisted traces is determined by its principal part: an identity *)
(* on Gamma_0(16), its coefficients, and the linear relation between the     *)
(* coefficients that follows from it.                                        *)
(*                                                                           *)
(* Let f = (f_h), h modulo 64, be a weakly holomorphic form of weight 3/2    *)
(* for the Weil representation of the discriminant form (Z/64, x^2/128)      *)
(* whose components have the expansions                                      *)
(*                                                                           *)
(*   f_h(z) = p_h e(-d0 z/128) + sum_{d >= 1} t(d,h) e(d z/128),             *)
(*                                                                           *)
(* e(x) = exp(2 pi i x), where d0 = 7 (mod 8), r^2 = -d0 (mod 128), and p_h  *)
(* is i sqrt(d0), -i sqrt(d0), 0 for h = r, for h = -r (mod 64) and for the  *)
(* other h: this is tunnell_trace_form d0 r f t of                           *)
(* Congruent/traceprojection.ml. Its scalar projection is                    *)
(*                                                                           *)
(*   F(z) = (1/2) sum_{h = 0}^{63} chi4(h) f_h(16 z)                         *)
(*                                                                           *)
(* (tunnell_projection f), with the odd character chi4 modulo 4. Below       *)
(* q = e(z) = nome (&1) z, q^(1/8) = nome (&8) z, eta = modular_eta,         *)
(* H1 = tunnell_h1 = q^(1/8) (1 + q - 4 q^2 - ...) is the form of weight 3/2 *)
(* of Congruent/tunnellh1.ml, x = hauptmodul_16 = 1/q - 2 + ... and          *)
(* u(z) = fermat_t(z / 4) are the Hauptmoduln of Gamma_0(16) of              *)
(* Modular/hauptmodul_16.ml, m = (d0 + 1)/8 and kappa = chi4(r) i sqrt(d0).  *)
(*                                                                           *)
(*   TUNNELL_PROJECTION_IDENTITY: let P = p(1) X + ... + p(m) X^m be a       *)
(*     polynomial such that H1 P(x) - q^(1/8 - m) is q^(1/8) times a power   *)
(*     series in q on the upper half-plane. Then there are numbers sigma and *)
(*     sigma1 with                                                           *)
(*       F = kappa H1 P(x) + sigma H1 + sigma1 eta^3                         *)
(*     on the upper half-plane.                                              *)
(*   TUNNELL_TRACE_COEFFICIENTS: there are integers a(n) and e(n), the       *)
(*     coefficients of H1 / q^(1/8) and of eta^3 / q^(1/8), with             *)
(*     2 a(n) = tunnell_sum (8 n + 1), a(0) = a(1) = 1, e(0) = 1 and         *)
(*     e(1) = -3, and for every d0 = 7 (mod 8) there are integers B(n),      *)
(*     such that for every f as above there are numbers sigma, sigma1 with   *)
(*       chi4(h) t(8 n + 1,h) = kappa B(n) + sigma a(n) + sigma1 e(n)        *)
(*     for all n and all h with h^2 = 8 n + 1 (mod 128).                     *)
(*   TUNNELL_TRACE_RELATION: for d1 = 1 (mod 8) let e be the coefficient of  *)
(*     q^((d1 - 1)/8) in eta^3 / q^(1/8), an integer. Then for every f as    *)
(*     above and every h with h^2 = d1 (mod 128) there is an integer b with  *)
(*       8 chi4(h) t(d1,h) - (3 s + 2 e) t(1,1) + (s - 2 e) t(9,3)           *)
(*         = b i sqrt(d0),      s = tunnell_sum d1.                          *)
(*                                                                           *)
(* Here tunnell_sum n is the sum of the signs (-1)^z over the integer        *)
(* solutions of 2 x^2 + y^2 + 8 z^2 = n (Congruent/tunnell.ml).              *)
(*                                                                           *)
(* Method. The identity. The quotient R = F / H1 is holomorphic on the upper *)
(* half-plane and invariant under Gamma_0(16): F / eta^3 is invariant        *)
(* (TUNNELL_PROJECTION_ETA_INVARIANT), and so is eta^3 / H1 = u              *)
(* (TUNNELL_H1_FERMAT, FERMAT_T_QUARTER_GAMMA0_16). It is bounded at the     *)
(* cusps 0, 1/4, 1/8 and 3/4 and has at most a simple pole at the cusp 1/2   *)
(* (TUNNELL_PROJECTION_QUOTIENT_CUSPS), and the invariant function x is      *)
(* bounded at these five cusps (HAUPTMODUL_16_CUSPS). At +i oo both          *)
(* F - kappa q^(1/8 - m) (TUNNELL_PROJECTION_SUMS) and H1 P(x) - q^(1/8 - m) *)
(* are q^(1/8) times power series in q, so (F - kappa H1 P(x)) / q^(1/8) is  *)
(* bounded there, and q^(1/8) / H1 tends to 1. So R - kappa P(x) is          *)
(* holomorphic, invariant, bounded at five of the six cusps of Gamma_0(16),  *)
(* with at most a simple pole at the sixth: it is sigma + sigma1 u           *)
(* (GAMMA0_16_SIMPLE_POLE), and H1 u = eta^3.                                *)
(*                                                                           *)
(* The coefficients. Take the polynomial P with integer coefficients of      *)
(* TUNNELL_POLE_FORMS, for which (H1 P(x) - q^(1/8 - m)) / q^(1/8) is the    *)
(* sum of the B(n) q^n with integers B(n). By the identity,                  *)
(* (F - kappa q^(1/8 - m)) / q^(1/8) is the sum of the                       *)
(* (kappa B(n) + sigma a(n) + sigma1 e(n)) q^n; it is also the sum of the    *)
(* s(n) q^n with s(n) = chi4(h) t(8 n + 1,h) (TUNNELL_PROJECTION_SUMS), and  *)
(* a function has only one expansion in powers of q (QSERIES_UNIQUE).        *)
(*                                                                           *)
(* The relation. Let d1 = 8 n + 1, a = a(n), e = e(n), so that s = 2 a. With *)
(* s(n) = kappa B(n) + sigma a(n) + sigma1 e(n), s(0) = t(1,1) and           *)
(* s(1) = -t(9,3), the left side is                                          *)
(*   8 s(n) - (6 a + 2 e) s(0) - (2 a - 2 e) s(1)                            *)
(*     = kappa (8 B(n) - (6 a + 2 e) B(0) - (2 a - 2 e) B(1)),               *)
(* because the coefficients 8 a - (6 a + 2 e) - (2 a - 2 e) of sigma and     *)
(* 8 e - (6 a + 2 e) + 3 (2 a - 2 e) of sigma1 vanish; and chi4(r) is 1, -1  *)
(* or 0.                                                                     *)
(*                                                                           *)
(* Sources: D. Zagier, Traces of singular moduli (in Motives, Polylogarithms *)
(* and Hodge Theory, Part I, 2002), for the identification of a generating   *)
(* series of traces, a weakly holomorphic form of weight 3/2, through its    *)
(* principal part; B. Gross, W. Kohnen and D. Zagier, Heegner points and     *)
(* derivatives of L-series. II (Mathematische Annalen 278, 1987), for the    *)
(* relations between Heegner points that come from forms of weight 3/2;      *)
(* J. B. Tunnell, A classical Diophantine problem and modular forms of       *)
(* weight 3/2 (Inventiones mathematicae 72, 1983), for the form of weight    *)
(* 3/2 whose part with the exponents 1 (mod 8) is H1; N. Koblitz,            *)
(* Introduction to Elliptic Curves and Modular Forms, chapter IV, for forms  *)
(* of half-integral weight and their expansions at the cusps.                *)
(* ========================================================================= *)

needs "Congruent/tracescalar.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The scalar projection of a vector of holomorphic functions is             *)
(* holomorphic, and its quotient by H1 is invariant under Gamma_0(16) when   *)
(* the vector has the two laws of a form of weight 3/2: F / eta^3 and        *)
(* eta^3 / H1 = u are invariant.                                             *)
(* ------------------------------------------------------------------------- *)

let TRID_PROJECTION_HOLOMORPHIC = prove
 (`!f:int->complex->complex.
        (!h. f h holomorphic_on upper_halfplane)
        ==> tunnell_projection f holomorphic_on upper_halfplane`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tunnell_projection f =
    \z. vsum (0..63) (\j. dirichlet_chi4 (&j) * f (&j) (Cx(&16) * z)) /
        Cx(&2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; tunnell_projection]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  REWRITE_TAC[HOLOMORPHIC_ON_CONST; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
  REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  MP_TAC(ISPECL
   [`\z:complex. Cx(&16) * z`; `(f:int->complex->complex) (&j)`;
    `upper_halfplane`; `upper_halfplane`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST;
    IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH]);;

let TRID_QUOTIENT_INVARIANT = prove
 (`!f g z.
        dweil_automorphic 32 (&3) f /\
        g IN congruence_subgroup_0 16 /\ z IN upper_halfplane
        ==> tunnell_projection f (fractional_linear g z) /
            tunnell_h1 (fractional_linear g z) =
            tunnell_projection f z / tunnell_h1 z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `fractional_linear g z IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
    ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TUNNELL_PROJECTION_ETA_INVARIANT) THEN
  MP_TAC(SPEC `fractional_linear g z` TUNNELL_H1_FERMAT) THEN
  MP_TAC(SPEC_ALL TUNNELL_H1_FERMAT) THEN
  ASM_SIMP_TAC[FERMAT_T_QUARTER_GAMMA0_16] THEN
  MP_TAC(SPEC `fractional_linear g z` TUNNELL_H1_NONZERO) THEN
  MP_TAC(SPEC_ALL TUNNELL_H1_NONZERO) THEN
  MP_TAC(SPEC `fractional_linear g z` MODULAR_ETA_NONZERO) THEN
  MP_TAC(SPEC_ALL MODULAR_ETA_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Bounds. A polynomial in an eventually bounded function is eventually      *)
(* bounded; q^(1/8) / H1 tends to 1 as Im z -> +oo, so it is bounded there;  *)
(* and if u - k q^(1/8 - m) and H1 v - q^(1/8 - m) are q^(1/8) times power   *)
(* series in q, then u / H1 - k v is bounded as Im z -> +oo: it is the       *)
(* product of q^(1/8) / H1 and a power series in q.                          *)
(* ------------------------------------------------------------------------- *)

let TRID_POLYNOMIAL_BOUNDED = prove
 (`!net:(A)net x p m.
        (?B. eventually (\z. norm(x z:complex) <= B) net)
        ==> ?B. eventually
                 (\z. norm(vsum (1..m) (\j. p j * x z pow j)) <= B) net`,
  ASM_SIMP_TAC[EVENTUALLY_BOUNDED_VSUM; FINITE_NUMSEG;
    EVENTUALLY_BOUNDED_COMPLEX_MUL; EVENTUALLY_BOUNDED_CONST;
    EVENTUALLY_BOUNDED_COMPLEX_POW]);;

let TRID_NOME_DIV_H1_BOUNDED = prove
 (`?B. eventually (\z. norm(nome (&8) z / tunnell_h1 z) <= B)
                  at_im_posinfinity`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TUNNELL_H1_QSERIES THEN
  MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN
  EXISTS_TAC `inv(Cx(&1))` THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_INV_DIV] THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPECL [`at_im_posinfinity`; `\z. tunnell_h1 z / nome (&8) z`]
     LIM_COMPLEX_INV)) THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  MP_TAC(ISPECL
   [`&1:real`; `\z. tunnell_h1 z / nome (&8) z`;
    `\n. Cx((a:num->real) n)`; `&0:real`] QSERIES_LIMIT) THEN
  ASM_REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE]);;

let TRID_QUOTIENT_BOUNDED = prove
 (`!u v s b m k.
        (!z. z IN upper_halfplane
             ==> ((\n. s n * nome (&1) z pow n) sums
                  (u z - k * nome (&8) z / nome (&1) z pow m) /
                  nome (&8) z) (from 0)) /\
        (!z. z IN upper_halfplane
             ==> ((\n. b n * nome (&1) z pow n) sums
                  (tunnell_h1 z * v z - nome (&8) z / nome (&1) z pow m) /
                  nome (&8) z) (from 0))
        ==> ?B. eventually (\z. norm(u z / tunnell_h1 z - k * v z) <= B)
                           at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1:real`;
    `\z. (u z - k * nome (&8) z / nome (&1) z pow m) / nome (&8) z -
         k * (tunnell_h1 z * v z - nome (&8) z / nome (&1) z pow m) /
             nome (&8) z`;
    `\n. (s:num->complex) n - k * b n`; `&0:real`] QSERIES_IMP_BOUNDED) THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; GSYM COMPLEX_MUL_ASSOC; SERIES_SUB;
      SERIES_COMPLEX_LMUL];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`;
    `\z. (u z - k * nome (&8) z / nome (&1) z pow m) / nome (&8) z -
         k * (tunnell_h1 z * v z - nome (&8) z / nome (&1) z pow m) /
             nome (&8) z`;
    `\z. nome (&8) z / tunnell_h1 z`] EVENTUALLY_BOUNDED_COMPLEX_MUL) THEN
  ASM_REWRITE_TAC[TRID_NOME_DIV_H1_BOUNDED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPEC_ALL TUNNELL_H1_NONZERO) THEN
  MP_TAC(SPECL [`&8`; `z:complex`] NOME_NZ) THEN
  SPEC_TAC(`nome (&8) z / nome (&1) z pow m`,`w:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The identity. The function F / H1 - kappa P(x) is holomorphic on the      *)
(* upper half-plane, invariant under Gamma_0(16), bounded as Im z -> +oo     *)
(* along z, -1 / z, z / (4 z + 1), z / (8 z + 1) and z / (1 - 4 z), and      *)
(* q^(1/4) times its value at z / (2 z + 1) is bounded: so it is             *)
(* sigma + sigma1 u, and H1 u = eta^3.                                       *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_PROJECTION_IDENTITY = prove
 (`!m p d0 r f t.
        ~(m = 0) /\ d0 + 1 = 8 * m /\ tunnell_trace_form d0 r f t /\
        (?b. !z. z IN upper_halfplane
                 ==> ((\n. b n * nome (&1) z pow n) sums
                      (tunnell_h1 z *
                       vsum (1..m) (\j. p j * hauptmodul_16 z pow j) -
                       nome (&8) z / nome (&1) z pow m) /
                      nome (&8) z) (from 0))
        ==> ?sigma sigma1.
              !z. z IN upper_halfplane
                  ==> tunnell_projection f z =
                      dirichlet_chi4 r * ii * Cx(sqrt(&d0)) *
                      tunnell_h1 z *
                      vsum (1..m) (\j. p j * hauptmodul_16 z pow j) +
                      sigma * tunnell_h1 z + sigma1 * modular_eta z pow 3`,
  let poly_tac =
    REPEAT(MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN
           REWRITE_TAC[EVENTUALLY_BOUNDED_CONST]) THEN
    MATCH_MP_TAC TRID_POLYNOMIAL_BOUNDED THEN
    REWRITE_TAC[HAUPTMODUL_16_CUSPS] in
  let cusp_tac =
    MATCH_MP_TAC EVENTUALLY_BOUNDED_SUB THEN ASM_REWRITE_TAC[] THEN
    poly_tac in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:num->complex`)))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:num->complex` (ASSUME_TAC o CONJUNCT2) o
    MATCH_MP TUNNELL_PROJECTION_SUMS) THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    MATCH_MP TUNNELL_PROJECTION_QUOTIENT_CUSPS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tunnell_trace_form]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [dweil_weak_form]) THEN
  SUBGOAL_THEN `(d0 + 1) DIV 8 = m` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC
   `\z. tunnell_projection f z / tunnell_h1 z -
        dirichlet_chi4 r * ii * Cx(sqrt(&d0)) *
        vsum (1..m) (\j. p j * hauptmodul_16 z pow j)`
   GAMMA0_16_SIMPLE_POLE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[HOLOMORPHIC_ON_DIV; ETA_AX; HOLOMORPHIC_ON_TUNNELL_H1;
          TUNNELL_H1_NONZERO; TRID_PROJECTION_HOLOMORPHIC];
        REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
               REWRITE_TAC[HOLOMORPHIC_ON_CONST]) THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_VSUM; FINITE_NUMSEG; HOLOMORPHIC_ON_MUL;
          HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_POW;
          HOLOMORPHIC_ON_HAUPTMODUL_16]];
      ASM_SIMP_TAC[TRID_QUOTIENT_INVARIANT; HAUPTMODUL_16_INVARIANT];
      MP_TAC(ISPECL
       [`tunnell_projection f`;
        `\z. vsum (1..m) (\j. p j * hauptmodul_16 z pow j)`;
        `s:num->complex`; `b:num->complex`; `m:num`;
        `dirichlet_chi4 r * ii * Cx(sqrt(&d0))`] TRID_QUOTIENT_BOUNDED) THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC];
      cusp_tac; cusp_tac; cusp_tac; cusp_tac;
      REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
      MATCH_MP_TAC EVENTUALLY_BOUNDED_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN
        EXISTS_TAC `Cx(&0)` THEN REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC LIM_NOME_AT_IM_POSINFINITY THEN REAL_ARITH_TAC;
        poly_tac]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c0:complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c1:complex` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TUNNELL_H1_FERMAT) THEN
    MP_TAC(SPEC_ALL TUNNELL_H1_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients. For d0 = 7 (mod 8) the number m = (d0 + 1)/8 is a       *)
(* positive integer. With the polynomial P of TUNNELL_POLE_FORMS both sides  *)
(* of the identity, minus kappa q^(1/8 - m) and divided by q^(1/8), are      *)
(* power series in q, and the coefficients of a power series are unique.     *)
(* ------------------------------------------------------------------------- *)

let TRID_LEVEL = prove
 (`!d0. (d0 == 7) (mod 8) ==> ?m. ~(m = 0) /\ d0 + 1 = 8 * m`,
  GEN_TAC THEN REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN EXISTS_TAC `d0 DIV 8 + 1` THEN ASM_ARITH_TAC);;

let TRID_SERIES_COMBINATION = prove
 (`!f g h l m n s.
        (f sums l) s /\ (g sums m) s /\ (h sums n) s
        ==> !a b c. ((\i. a * f i + b * g i + c * h i) sums
                     (a * l + b * m + c * n:complex)) s`,
  ASM_SIMP_TAC[SERIES_ADD; SERIES_COMPLEX_LMUL]);;

let TUNNELL_TRACE_COEFFICIENTS = prove
 (`?a e. (!n. integer(a n)) /\ (!n. integer(e n)) /\
         (!n. &2 * a n = real_of_int(tunnell_sum(8 * n + 1))) /\
         a 0 = &1 /\ a 1 = &1 /\ e 0 = &1 /\ e 1 = -- &3 /\
         (!z. z IN upper_halfplane
              ==> ((\n. Cx(e n) * nome (&1) z pow n) sums
                   modular_eta z pow 3 / nome (&8) z) (from 0)) /\
         !d0. (d0 == 7) (mod 8)
              ==> ?B. (!n. integer(B n)) /\
                      !r f t.
                         tunnell_trace_form d0 r f t
                         ==> ?sigma sigma1.
                               !n h. (h pow 2 == &(8 * n + 1)) (mod &128)
                                     ==> dirichlet_chi4 h * t (8 * n + 1) h =
                                         dirichlet_chi4 r * ii *
                                         Cx(sqrt(&d0)) * Cx(B n) +
                                         sigma * Cx(a n) + sigma1 * Cx(e n)`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TUNNELL_H1_QSERIES THEN
  X_CHOOSE_THEN `e:num->real` STRIP_ASSUME_TAC ETA_CUBE_QSERIES THEN
  MAP_EVERY EXISTS_TAC [`a:num->real`; `e:num->real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `d0:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC o MATCH_MP TRID_LEVEL) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num->real`
   (X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC) o
   MATCH_MP TUNNELL_POLE_FORMS) THEN
  EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `\j. Cx((p:num->real) j)`; `d0:num`; `r:int`;
    `f:int->complex->complex`; `t:num->int->complex`]
   TUNNELL_PROJECTION_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXISTS_TAC `\n. Cx((b:num->real) n)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c0:complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c1:complex` THEN
  DISCH_THEN(LABEL_TAC "id") THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:num->complex` STRIP_ASSUME_TAC o
    MATCH_MP TUNNELL_PROJECTION_SUMS) THEN
  SUBGOAL_THEN `(d0 + 1) DIV 8 = m` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1:real`;
    `\z. (tunnell_projection f z -
          dirichlet_chi4 r * ii * Cx(sqrt(&d0)) *
          nome (&8) z / nome (&1) z pow m) / nome (&8) z`;
    `s:num->complex`;
    `\n:num. dirichlet_chi4 r * ii * Cx(sqrt(&d0)) * Cx(b n) +
             c0 * Cx(a n) + c1 * Cx(e n)`;
    `&0:real`; `&0:real`] QSERIES_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((\n. Cx(b n) * nome (&1) z pow n) sums
       (tunnell_h1 z * vsum (1..m) (\j. Cx(p j) * hauptmodul_16 z pow j) -
        nome (&8) z / nome (&1) z pow m) / nome (&8) z) (from 0) /\
      ((\n. Cx(a n) * nome (&1) z pow n) sums
       tunnell_h1 z / nome (&8) z) (from 0) /\
      ((\n. Cx(e n) * nome (&1) z pow n) sums
       modular_eta z pow 3 / nome (&8) z) (from 0)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`dirichlet_chi4 r * ii * Cx(sqrt(&d0))`; `c0:complex`; `c1:complex`] o
     MATCH_MP TRID_SERIES_COMBINATION) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      USE_THEN "id" (fun th -> ASM_SIMP_TAC[]) THEN
      MP_TAC(SPECL [`&8`; `z:complex`] NOME_NZ) THEN
      SPEC_TAC(`nome (&8) z / nome (&1) z pow m`,`w:complex`) THEN
      CONV_TAC COMPLEX_FIELD];
    DISCH_THEN(fun th ->
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `h:int`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The relation. The character chi4 has integer values, 1 at 1 and -1 at 3.  *)
(* For d1 = 8 n + 1 the coefficients of the classes of 1, 3 and h for the    *)
(* exponents 1, 9 and d1 are s(0), -s(1) and chi4(h) s(n), and the           *)
(* combination 8 s(n) - (6 a(n) + 2 e(n)) s(0) - (2 a(n) - 2 e(n)) s(1) of   *)
(* the numbers s(n) = kappa B(n) + sigma a(n) + sigma1 e(n) is free of sigma *)
(* and of sigma1, because a(0) = a(1) = 1, e(0) = 1 and e(1) = -3.           *)
(* ------------------------------------------------------------------------- *)

let TRID_CHI4_INTEGER = prove
 (`!h. ?c. integer c /\ dirichlet_chi4 h = Cx c`,
  ASM_SMT_TAC[dirichlet_chi4; CX_NEG; INTEGER_CLOSED]);;

let TRID_CHI4_1_3 = prove
 (`dirichlet_chi4 (&1) = Cx(&1) /\ dirichlet_chi4 (&3) = --Cx(&1)`,
  MP_TAC(SPEC `&0:int` DIRICHLET_CHI4_VALUES) THEN
  CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]);;

let TUNNELL_TRACE_RELATION = prove
 (`!d1. (d1 == 1) (mod 8)
        ==> ?e. integer e /\
                Cx e = qcoefficient (&1)
                         (\z. modular_eta z pow 3 / nome (&8) z)
                         ((d1 - 1) DIV 8) /\
                !d0 r f t h.
                   tunnell_trace_form d0 r f t /\
                   (h pow 2 == &d1) (mod &128)
                   ==> ?b. integer b /\
                           Cx(&8) * dirichlet_chi4 h * t d1 h -
                           Cx(&3 * real_of_int(tunnell_sum d1) + &2 * e) *
                           t 1 (&1) +
                           Cx(real_of_int(tunnell_sum d1) - &2 * e) *
                           t 9 (&3) =
                           Cx b * ii * Cx(sqrt(&d0))`,
  X_GEN_TAC `d1:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?n. d1 = 8 * n + 1` (X_CHOOSE_THEN `n:num` SUBST1_TAC) THENL
   [EXISTS_TAC `d1 DIV 8` THEN ASM_SMT_TAC[CONG];
    POP_ASSUM(K ALL_TAC)] THEN
  REWRITE_TAC[ARITH_RULE `((8 * n + 1) - 1) DIV 8 = n`] THEN
  X_CHOOSE_THEN `a:num->real` (X_CHOOSE_THEN `e:num->real` STRIP_ASSUME_TAC)
    TUNNELL_TRACE_COEFFICIENTS THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `n:num`) THEN
  EXISTS_TAC `(e:num->real) n` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`&1:real`; `\z. modular_eta z pow 3 / nome (&8) z`;
      `\n. Cx((e:num->real) n)`; `&0:real`] QCOEFFICIENT_UNIQUE) THEN
    ASM_REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(d0 == 7) (mod 8)` ASSUME_TAC THENL
   [ASM_MESON_TAC[tunnell_trace_form]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d0:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:num->real` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL
     [`r:int`; `f:int->complex->complex`; `t:num->int->complex`]))) THEN
  ASM_REWRITE_TAC[] THEN
  X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)
   (SPEC `r:int` TRID_CHI4_INTEGER) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:complex` (X_CHOOSE_THEN `c1:complex`
   (fun th -> MP_TAC(SPECL [`n:num`; `h:int`] th) THEN
              MP_TAC(SPECL [`0`; `&1:int`] th) THEN
              MP_TAC(SPECL [`1`; `&3:int`] th)))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  ASM_REWRITE_TAC[INT_CONG_REFL; TRID_CHI4_1_3] THEN
  DISCH_THEN(fun th3 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
    EXISTS_TAC
     `c * (&8 * B(n:num) - (&6 * a n + &2 * e n) * B 0 -
           (&2 * a n - &2 * e n) * B 1)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[INTEGER_CLOSED];
      MAP_EVERY MP_TAC [th1; th2; th3] THEN
      REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_NEG] THEN
      CONV_TAC COMPLEX_RING]))));;
