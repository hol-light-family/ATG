(* ========================================================================= *)
(* The completed zeta function on X_0(32) and its twisted traces over the    *)
(* Heegner forms of level 32.                                                *)
(*                                                                           *)
(* Let F(z) = sum_{n >= 1} a(n) q^n / n be the Eichler integral of the       *)
(* newform sum a(n) q^n of level 32 (tyz_form of Congruent/newform32.ml), so *)
(* that -F = tyz_eichler is the uniformizing parameter of the curve          *)
(* A: y^2 = x^3 + 4 x (Congruent/uniformization.ml), and let zeta_hat be the *)
(* completed zeta function of the lattice Z[i] a32_omega of A                *)
(* (lattice_zeta_hat of Modular/weierstrass_zeta_hat.ml).                    *)
(*                                                                           *)
(*   tyz_zeta_hat z          zeta_hat(F(z)): a harmonic function on the      *)
(*                           upper half-plane                                *)
(*   heegner_twisted_trace d0 r d h                                          *)
(*                           the sum of chi(Q) tyz_zeta_hat(root of Q) over  *)
(*                           the classes modulo Gamma_0(32) of the positive  *)
(*                           definite forms Q = (a,b,c) of discriminant      *)
(*                           -d0 d with 32 | a and b = r h (mod 64), minus   *)
(*                           the same sum for b = -r h (mod 64); chi is the  *)
(*                           genus character form_genus_character d0, and    *)
(*                           the sums are heegner_class_sum of               *)
(*                           Modular/heegner_forms.ml                        *)
(*                                                                           *)
(* For squarefree d0 = 7 (mod 8) and r with r^2 = -d0 (mod 128) these traces *)
(* are the coefficients of a modular form of weight 3/2: there is a weakly   *)
(* holomorphic vector valued form f of weight 3/2 for the Weil               *)
(* representation of Z/64 with the form x^2 / 128 such that                  *)
(*   f h z = sum_{d >= 1} t(d,h) e(d z / 128) + p(h) e(-d0 z / 128),         *)
(* where t(d,h) = heegner_twisted_trace d0 r d h, e(x) = exp(2 pi i x), and  *)
(* p(h) is i sqrt(d0) for h = r, -i sqrt(d0) for h = -r (mod 64) and 0       *)
(* otherwise. That is HEEGNER_TRACE_FORM of Congruent/heegnertraceform.ml,   *)
(* the modularity of the generating series of twisted traces of harmonic     *)
(* functions (Bruinier and Ono; Alfes and Ehlen) in the case of the function *)
(* zeta_hat o F of Alfes, Griffin, Ono and Rolen; it is not proved in this   *)
(* file, which has the function, the traces and the Gauss sum.               *)
(*                                                                           *)
(* The function. For g in Gamma_0(32) the values of F at z and g z differ by *)
(* a point of the lattice (TYZ_EICHLER_PERIODS) and F(z) is not a lattice    *)
(* point (X032_UNIFORMIZATION_WP), so by the periodicity of zeta_hat         *)
(*                                                                           *)
(*   TYZ_ZETA_HAT_INVARIANT   tyz_zeta_hat(g z) = tyz_zeta_hat z             *)
(*                            for g in Gamma_0(32)                           *)
(*                                                                           *)
(* The lattice is stable under complex conjugation: cnj(a32_omega) =         *)
(* -i a32_omega (HTRACE_A32_OMEGA_CNJ).                                      *)
(*                                                                           *)
(* The Gauss sum of the genus character at level 32. For squarefree          *)
(* d0 = 7 (mod 8), r^2 = -d0 (mod 128), a form (a',b',c') with 32 | a' and   *)
(* b' = r h' (mod 64), and every h:                                          *)
(*                                                                           *)
(*   HEEGNER_GAUSS_SUM                                                       *)
(*     the sum over the (a,b,c) with 0 <= a < 32 d0, 32 | a,                 *)
(*     0 <= b < 64 d0, b = r h (mod 64), 0 <= c < d0 of                      *)
(*     chi(a,b,c) e((2 b b' - 4 a c' - 4 a' c) / (128 d0))                   *)
(*     is -i sqrt(d0) d0 e(-h h' / 64) chi(a',b',c')                         *)
(*   HEEGNER_GAUSS_SUM_CNJ                                                   *)
(*     the same sum with e(-(2 b b' - 4 a c' - 4 a' c) / (128 d0))           *)
(*     is i sqrt(d0) d0 e(h h' / 64) chi(a',b',c')                           *)
(*                                                                           *)
(* The first is FORM_GENUS_GAUSS_SUM of ANT/form_genus_gauss_level.ml for    *)
(* the level 32 and the discriminant -d0, with the Jacobi symbol             *)
(* (32 / d0) = 1 and the value i sqrt(d0) of the quadratic Gauss sum of      *)
(* d0 = 3 (mod 4) (QUADRATIC_GAUSS_SUM_VALUE of                              *)
(* Modular/quadratic_gauss_sum.ml), whose complex conjugate enters           *)
(* (HTRACE_GAUSS_SUM_CNJ). The second is the first for the form              *)
(* (-a',-b',-c') and -h', since chi(-a',-b',-c') = (-1 / d0) chi(a',b',c') = *)
(* -chi(a',b',c') (FORM_GENUS_CHARACTER_SCALE); it is the form of            *)
(* Proposition 4.2 of Bruinier and Ono.                                      *)
(*                                                                           *)
(* Sources: J. H. Bruinier and K. Ono, "Heegner divisors, L-functions and    *)
(* harmonic weak Maass forms" (the genus character on forms, Proposition     *)
(* 4.2, the twisted theta lift); C. Alfes and S. Ehlen, "Twisted traces of   *)
(* CM values of weak Maass forms" (the generating series of twisted traces   *)
(* as vector valued forms of weight 3/2); C. Alfes, M. Griffin, K. Ono and   *)
(* L. Rolen, "Weierstrass mock modular forms and elliptic curves" (the       *)
(* function zeta_hat o F and its traces); B. Gross, W. Kohnen and            *)
(* D. Zagier, "Heegner points and derivatives of L-series. II" (the forms    *)
(* of level N with b in a residue class modulo 2 N).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 24 theorems of this file are kept.  *)

needs "Modular/heegner_classes.ml";;
needs "ANT/form_genus_gauss_level.ml";;
needs "Modular/quadratic_gauss_sum.ml";;
needs "Modular/weil_representation.ml";;
needs "Modular/weierstrass_zeta_hat.ml";;
needs "Congruent/uniformization.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let tyz_zeta_hat = new_definition
 `tyz_zeta_hat (z:complex) =
        lattice_zeta_hat (ii * a32_omega) a32_omega
                         (eichler_integral tyz_form z)`;;

let heegner_twisted_trace = new_definition
 `heegner_twisted_trace (d0:num) (r:int) (d:num) (h:int) =
        heegner_class_sum 32 d0 (--(&d0 * &d)) (r * h) tyz_zeta_hat -
        heegner_class_sum 32 d0 (--(&d0 * &d)) (--(r * h)) tyz_zeta_hat`;;

(* ------------------------------------------------------------------------- *)
(* The lattice of A is stable under complex conjugation.                     *)
(* ------------------------------------------------------------------------- *)

let HTRACE_A32_OMEGA_CNJ = prove
 (`cnj a32_omega = --ii * a32_omega`,
  REWRITE_TAC[a32_omega; CNJ_MUL; CNJ_DIV; CNJ_ADD; CNJ_CX; CNJ_II] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The function tyz_zeta_hat: invariance under Gamma_0(32).                  *)
(* ------------------------------------------------------------------------- *)

let HTRACE_EICHLER = prove
 (`!z. eichler_integral tyz_form z = --(tyz_eichler z)`,
  REWRITE_TAC[tyz_eichler; COMPLEX_NEG_NEG]);;

let TYZ_ZETA_HAT_INVARIANT = prove
 (`!g z. g IN congruence_subgroup_0 32 /\ z IN upper_halfplane
         ==> tyz_zeta_hat(fractional_linear g z) = tyz_zeta_hat z`,
  ASM_SMT_TAC[TYZ_EICHLER_PERIODS; tyz_zeta_hat; HTRACE_EICHLER;
    COMPLEX_NEG_ADD; LATTICE_ZETA_HAT_PERIODIC; A32_LATTICE;
    PERIOD_LATTICE_NEG; X032_UNIFORMIZATION_WP]);;

(* ------------------------------------------------------------------------- *)
(* The classes of forms: the representative CHOICE c of a class c of         *)
(* heegner_classes M D b0 is a form of heegner_forms M D b0.                 *)
(* ------------------------------------------------------------------------- *)

let HTRACE_CHOICE = prove
 (`!M D b0 c.
        D < &0 /\ c IN heegner_classes M D b0
        ==> CHOICE c IN heegner_forms M D b0`,
  ASM_SMT_TAC[HEEGNER_CLASSES_PARTITION; IN_UNIONS; CHOICE_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Numbers d = 7 (mod 8): d is odd, d = 3 (mod 4), and (32 / d) = 1. The     *)
(* conjugate of the quadratic Gauss sum of such a squarefree d is            *)
(* -i sqrt(d).                                                               *)
(* ------------------------------------------------------------------------- *)

let HTRACE_7_MOD_8 = prove
 (`!d. (d == 7) (mod 8)
       ==> ODD d /\ ~((d == 1) (mod 4)) /\ coprime(32,d) /\
           int_jacobi(&32,&d) = &1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ODD d /\ ~((d == 1) (mod 4))` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONG]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    SUBGOAL_THEN `d = 8 * d DIV 8 + 7` SUBST1_TAC THENL
     [MP_TAC(SPECL [`d:num`; `8`] DIVISION) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ODD_ADD; ODD_MULT; CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ARITH_RULE `8 * q + 7 = (2 * q + 1) * 4 + 3`;
                MOD_MULT_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `32 = 2 EXP 5`; COPRIME_LEXP; COPRIME_2] THEN
  REWRITE_TAC[INT_JACOBI_NUMS; JACOBI_LEXP; JACOBI_OF_2_CASES] THEN
  ASM_SMT_TAC[]);;

let HTRACE_GAUSS_SUM_CNJ = prove
 (`!d. (d == 7) (mod 8) /\ squarefree d
       ==> vsum (0..d - 1)
                (\x. Cx(real_of_int(jacobi(x,d))) *
                     cexp(--(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d)))) =
           --ii * Cx(sqrt(&d))`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTRACE_7_MOD_8) THEN
  MP_TAC(SPEC `d:num` QUADRATIC_GAUSS_SUM_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
  ASM_SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG; CNJ_MUL; CNJ_CX; CNJ_CEXP; CNJ_DIV;
    CNJ_II; COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss sum of the genus character at the level 32, in closed form,     *)
(* with both signs of the exponent.                                          *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_GAUSS_SUM = prove
 (`!d0 r h h' a' b' c'.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\
        (&32:int) divides a' /\ (b' == r * h') (mod &64)
        ==> vsum {(a:int,b:int,c:int) |
                    &0 <= a /\ a < &(32 * d0) /\ (&32:int) divides a /\
                    &0 <= b /\ b < &(64 * d0) /\ (b == r * h) (mod &64) /\
                    &0 <= c /\ c < &d0}
                 (\(a,b,c).
                      Cx(real_of_int(form_genus_character d0 (a,b,c))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int
                               (&2 * b * b' - &4 * a * c' - &4 * a' * c) /
                              &(128 * d0)))) =
            --ii * Cx(sqrt(&d0)) * Cx(&d0) *
            cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(h * h') / &64))) *
            Cx(real_of_int(form_genus_character d0 (a',b',c')))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTRACE_7_MOD_8) THEN
  MP_TAC(SPECL
   [`32`; `d0:num`; `r:int`; `h:int`; `h':int`; `a':int`; `b':int`;
    `c':int`] FORM_GENUS_GAUSS_SUM) THEN
  ASM_SIMP_TAC[HTRACE_GAUSS_SUM_CNJ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[ARITH_RULE `2 * 32 * d0 = 64 * d0`;
                  ARITH_RULE `4 * 32 * d0 = 128 * d0`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; REAL_ARITH `--x / y = --(x / y)`;
              CX_NEG; COMPLEX_MUL_RNEG; COMPLEX_MUL_LID] THEN
  CONV_TAC COMPLEX_RING);;

let HTRACE_CONG_NEG = INTEGER_RULE
 `!b r h n:int. (b == r * h) (mod n) ==> (--b == r * --h) (mod n)`;;

let HTRACE_POLAR_NEG = INT_ARITH
 `!a b c a' b' c':int.
        &2 * b * --b' - &4 * a * --c' - &4 * --a' * c =
        --(&2 * b * b' - &4 * a * c' - &4 * a' * c)`;;

let HEEGNER_GAUSS_SUM_CNJ = prove
 (`!d0 r h h' a' b' c'.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\
        (&32:int) divides a' /\ (b' == r * h') (mod &64)
        ==> vsum {(a:int,b:int,c:int) |
                    &0 <= a /\ a < &(32 * d0) /\ (&32:int) divides a /\
                    &0 <= b /\ b < &(64 * d0) /\ (b == r * h) (mod &64) /\
                    &0 <= c /\ c < &d0}
                 (\(a,b,c).
                      Cx(real_of_int(form_genus_character d0 (a,b,c))) *
                      cexp(--(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int
                                  (&2 * b * b' - &4 * a * c' - &4 * a' * c) /
                                 &(128 * d0))))) =
            ii * Cx(sqrt(&d0)) * Cx(&d0) *
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(h * h') / &64)) *
            Cx(real_of_int(form_genus_character d0 (a',b',c')))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTRACE_7_MOD_8) THEN
  MP_TAC(SPECL
   [`d0:num`; `r:int`; `h:int`; `--h':int`; `--a':int`; `--b':int`;
    `--c':int`] HEEGNER_GAUSS_SUM) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_RNEG] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HTRACE_CONG_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[HTRACE_POLAR_NEG; INT_MUL_RNEG; int_neg_th;
    REAL_ARITH `--x / y = --(x / y)`; CX_NEG; COMPLEX_MUL_RNEG;
    COMPLEX_NEG_NEG] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`d0:num`; `-- &1:int`; `a':int`; `b':int`; `c':int`]
    FORM_GENUS_CHARACTER_SCALE) THEN
  ASM_REWRITE_TAC[GSYM INT_NEG_MINUS1] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INT_JACOBI_MINUS1; GSYM num_divides; DIVIDES_2; GSYM NOT_ODD;
    INT_ABS_NUM; GSYM num_congruent; int_mul_th; int_neg_th; int_of_num_th;
    CX_MUL; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;
