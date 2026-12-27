(* ========================================================================= *)
(* The theta kernel of Kudla-Millson type on the lattice of the integral     *)
(* binary quadratic forms, and its sums over the forms of one discriminant,  *)
(* decay like exp(-e y^2) at the cusp, for every weight that has a period    *)
(* in c on the isotropic forms (0,b,c), with constants that do not depend    *)
(* on the weight.                                                            *)
(*                                                                           *)
(* Notation of Modular/ternary_theta.ml: a form is q = (a,b,c), z = x + i y  *)
(* is a point of the upper half-plane, Q = form_qz q z and D = form_disc q;  *)
(* theta_km_gen m W w z is the kernel of scale m with the weight             *)
(* W:int#int#int->complex; km_coeff W D t z and sg_coeff W D t z are the     *)
(* sums of W q * km_schwartz t q z and of W q * exp(-t Q) over the forms q   *)
(* of discriminant D.                                                        *)
(*                                                                           *)
(* Let the weight W have norm at most 1 everywhere and the period N > 0 in   *)
(* c on the forms with a = 0: W(0,b,c + N) = W(0,b,c). Nothing but the bound *)
(* is asked of W on the forms with a <> 0. Then there are constants C and    *)
(* e > 0, the same for all such W, with the following bounds for all z with  *)
(* Im z >= 1/2.                                                              *)
(*                                                                           *)
(*   THETA_KM_GEN_CUSP: |theta_km_gen m W w z| <= C exp(-e (Im z)^2) for     *)
(*     v1 <= Im w <= v2, where 0 < v1 (C and e depend on m, N, v1, v2)       *)
(*   KM_COEFF_CUSP: |km_coeff W D t z| <= C exp(-e (Im z)^2) for             *)
(*     t1 <= t <= t2, where 0 < t1 (C and e depend on N, D, t1, t2)          *)
(*   SG_COEFF_CUSP: if moreover the weight has mean value zero on every      *)
(*     isotropic line, W(0,b,0) + ... + W(0,b,N - 1) = 0 for all b, then     *)
(*     the same bound holds for sg_coeff W D t z and for its derivative      *)
(*     wirtinger_dz (sg_coeff W D t) z                                       *)
(*                                                                           *)
(* The uniformity in the weight gives the decay at all cusps at once: by     *)
(* THETA_KM_GEN_SUBST_INV the kernel at g z, g in the modular group, is the  *)
(* kernel at z of the weight q |-> W(q o g^-1), and for a weight W that is   *)
(* given by congruences these weights have a common period on the isotropic  *)
(* forms. Without the mean value zero a Gaussian sum can grow like y: the    *)
(* term n = 0 of its Poisson form below is y sqrt(pi / t) / N times the sum  *)
(* of the weight over a period.                                              *)
(*                                                                           *)
(* Proof. W is the sum of its parts on a <> 0 and on a = 0 (KM_COEFF_SPLIT,  *)
(* SG_COEFF_SPLIT; for the kernel, the sum of two summable families).        *)
(*                                                                           *)
(* The part a <> 0. In the coordinates A = a y, B = 2 a x + b,               *)
(* C = (a x^2 + b x + c) / y the majorant E = 2 Q - D is 2 A^2 + B^2 + 2 C^2 *)
(* >= y^2 + a positive definite form in (a,b,c), and 0 <= Q - D <= E,        *)
(* 0 <= Q <= E. So every term is dominated by a constant times               *)
(* (1 + E)^k exp(-c0 E) with k <= 1, and the finite sums of these are        *)
(* O(y^2 exp(-c0 y^2)) by GAUSS_SUM_A:                                       *)
(*   TTC_FAMILY_SUM_A: the bound for the sum of any family with such a       *)
(*     majorant, with a constant that depends on a lower bound of c0 only    *)
(*   TTC_KM_COEFF_A, TTC_SG_COEFF_A, TTC_SG_COEFF_DZ_A, TTC_THETA_KM_GEN_A:  *)
(*     the four sums, for a weight that vanishes on the forms with a = 0     *)
(*                                                                           *)
(* The part a = 0. By Poisson summation over c the sum over the forms        *)
(* (0,b,c) of discriminant D is the sum over the at most two b with b^2 = D  *)
(* of a sum over the integers n of                                           *)
(*     What(n) P(n) exp(-pi^2 (n y / N)^2 / t) e(n b x / N),                 *)
(* What(n) the sum of the W(0,b,j) e(n j / N) over j = 0, ..., N - 1         *)
(* (KM_COEFF_DEGENERATE, SG_COEFF_DEGENERATE, SG_COEFF_DZ_DEGENERATE). The   *)
(* term n = 0 vanishes: for the function of Kudla and Millson because P is   *)
(* a multiple of n^2 (its integral along an isotropic line is 0), for the    *)
(* Gaussian and its derivative because What(0) = 0 is the mean value zero.   *)
(* The terms n <> 0 carry exp(-pi^2 y^2 / (t N^2)):                          *)
(*   TTC_DUAL_SUM_BOUND: the bound C exp(-e y^2) for a sum over n of terms   *)
(*     dominated by (1 + (n y / N)^2) exp(-pi^2 (n y / N)^2 / t) that        *)
(*     vanish at n = 0, even with a factor 1 + y                             *)
(*   TTC_KM_COEFF_SLICE, TTC_SG_COEFF_SLICE: the sums of a weight that is    *)
(*     supported on a = 0; the first bound has the factor exp(-t D) and a    *)
(*     constant that does not depend on D                                    *)
(*   TTC_THETA_KM_GEN_SLICE: the kernel of such a weight; it is the sum      *)
(*     over D of e(-D w / m) km_coeff W D (4 pi Im w / m) z                  *)
(*     (THETA_KM_GEN_EXPANSION), a geometric series in exp(-2 pi Im w / m)   *)
(*     by the bound before, since the terms with D < 0 vanish                *)
(*     (TTC_KM_COEFF_SLICE_NEG)                                              *)
(*                                                                           *)
(* The rates: e is the smaller of t1 / 4 and pi^2 / (8 t2 N^2) for the sums  *)
(* over one discriminant, and of pi v1 / m and pi m / (32 v2 N^2) for the    *)
(* kernel.                                                                   *)
(*                                                                           *)
(* Sources: J. H. Bruinier and J. Funke, Traces of CM values of modular      *)
(* functions (Journal fuer die reine und angewandte Mathematik 594, 2006),   *)
(* Proposition 4.1 (the kernel is O(exp(-C y^2)) at every cusp), and         *)
(* J. Funke, Heegner divisors and nonholomorphic modular forms (Compositio   *)
(* Mathematica 133, 2002), for the method: the forms with a <> 0 by the      *)
(* majorant, the isotropic lines by Poisson summation.                       *)
(* ========================================================================= *)

needs "Modular/ternary_theta_slices.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Three inequalities for real numbers: abs x <= 1 + x^2; a power of y is    *)
(* absorbed by half of a Gaussian, y^2 exp(-2 c y^2) <= exp(-c y^2) / c;     *)
(* and two bounds C1 exp(-e1 y^2), C2 exp(-e2 y^2) add to a bound with the   *)
(* smaller rate.                                                             *)
(* ------------------------------------------------------------------------- *)

let TTC_ABS_LE_SQUARE = prove
 (`!x:real. abs x <= &1 + x pow 2`,
  GEN_TAC THEN MP_TAC(SPEC `abs x - &1` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let TTC_EXP_ABSORB = prove
 (`!c y. &0 < c /\ &1 / &2 <= y
         ==> y pow 2 * exp(--(&2 * c * y pow 2)) <=
             inv c * exp(--(c * y pow 2)) /\
             (&1 + y) * exp(--(&2 * c * y pow 2)) <=
             &6 / c * exp(--(c * y pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `exp(--(&2 * c * y pow 2)) =
      exp(--(c * y pow 2)) * exp(--(c * y pow 2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC(SPECL [`1`; `c * y pow 2`] REAL_POW_EXP_BOUND) THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2; REAL_POW_1;
      REAL_LE_LCANCEL_IMP; REAL_MUL_RINV; REAL_MUL_ASSOC];
    DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `&6 * y pow 2 * exp(--(&2 * c * y pow 2))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MP_TAC(SPECL [`&2 * y - &1`; `&3 * y + &1`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let TTC_EXP_MIN = prove
 (`!e1 e2 y C1 C2 a b.
        &0 <= C1 /\ &0 <= C2 /\
        a <= C1 * exp(--(e1 * y pow 2)) /\ b <= C2 * exp(--(e2 * y pow 2))
        ==> a + b <= (C1 + C2) * exp(--(min e1 e2 * y pow 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SMT_TAC[REAL_LE_TRANS; REAL_EXP_MONO_LE;
    REAL_LE_NEG2; REAL_LE_RMUL; REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The forms with a <> 0. For such a form 2 Q - D >= y^2 + (a positive       *)
(* definite form in (a,b,c)), where Q = form_qz q z, D = form_disc q and     *)
(* y = Im z, so the finite sums of the Gaussians exp(-c0 (2 Q - D)), also    *)
(* with a power of 1 + 2 Q - D as a factor, are O(y^2 exp(-c0 y^2)),         *)
(* uniformly for c0 >= c1 > 0 (GAUSS_SUM_A). Hence the sum of a family f on  *)
(* a set of forms that vanishes at the forms with a = 0 and is dominated by  *)
(* B (1 + 2 Q - D)^k exp(-c0 (2 Q - D)) at the others is at most             *)
(* B K exp(-(c1 / 2) y^2) in norm, for y >= 1/2, where K depends on c1 and   *)
(* k only.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TTC_FAMILY_SUM_A = prove
 (`!c1 k.
        &0 < c1
        ==> ?K. &0 <= K /\
                !c0 z B (s:int#int#int->bool) (f:int#int#int->complex).
                   c1 <= c0 /\ &1 / &2 <= Im z /\ &0 <= B /\
                   (!q. q IN s /\ FST q = &0 ==> f q = Cx(&0)) /\
                   (!q. q IN s /\ ~(FST q = &0)
                        ==> norm(f q) <=
                            B * (&1 + &2 * form_qz q z -
                                 real_of_int(form_disc q)) pow k *
                                exp(--(c0 * (&2 * form_qz q z -
                                             real_of_int(form_disc q)))))
                   ==> norm(family_sum s f) <=
                       B * K * exp(--(c1 / &2 * Im z pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GAUSS_SUM_A) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `K:real`) THEN
  EXISTS_TAC `abs K * inv(c1 / &2)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN
  X_GEN_TAC `u:int#int#int->bool` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `B * sum {q | q IN u /\ ~(FST q = &0)}
            (\q. (&1 + &2 * form_qz q z - real_of_int(form_disc q)) pow k *
                 exp(--(c0 * (&2 * form_qz q z -
                              real_of_int(form_disc q)))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL; SUM_RESTRICT_SET] THEN
    ASM_SMT_TAC[SUM_LE; COMPLEX_NORM_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `K * Im z pow 2 * exp(--(c0 * Im z pow 2))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs K * Im z pow 2 * exp(--(&2 * c1 / &2 * Im z pow 2))` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `abs K * Im z pow 2 * exp(--(c0 * Im z pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_ABS_LE; REAL_LE_MUL;
        REAL_LE_POW_2; REAL_EXP_POS_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_MONO_LE; REAL_LE_NEG2;
        REAL_ARITH `&2 * c / &2 * y = c * y`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL; TTC_EXP_ABSORB]]);;

let TTC_FORM_QZ_POS = prove
 (`!q z. &0 < Im z
         ==> &0 <= form_qz q z /\
             &0 <= form_qz q z - real_of_int(form_disc q)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SMT_TAC[FORM_QZ_SUB_DISC;
    REAL_LE_POW_2; form_qz; REAL_LE_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The terms of the sums in the form that the lemma above asks for. With     *)
(* E = 2 Q - D one has 0 <= Q - D <= E and 0 <= Q <= E, and                  *)
(* exp(-t Q) = exp(-(t / 2) D) exp(-(t / 2) E). So for 0 < t <= t2:          *)
(*   |km_schwartz t q z| <= (t2 / pi + 1 / (2 pi)) exp(-(t / 2) D) *         *)
(*                          (1 + E) exp(-(t / 2) E);                         *)
(* the term of q in the derivative d/dz of a Gaussian sum has the absolute   *)
(* value (t / y) |a |z|^2 + b x + c| |a z^2 + b z + c| / y^2 exp(-t Q),      *)
(* where the two absolute values are y sqrt(Q - D) and y sqrt Q, so it is    *)
(* at most 2 t2 exp(-(t / 2) D) (1 + E) exp(-(t / 2) E) for y >= 1/2; and    *)
(*   |km_term m q w z| <= (4 v2 / m + 1 / (2 pi)) (1 + E) *                  *)
(*                        exp(-(2 pi Im w / m) E)      for 0 < Im w <= v2.   *)
(* ------------------------------------------------------------------------- *)

let TTC_LINEAR_BOUND = prove
 (`!(a:real) a2 b x e.
        &0 <= a /\ a <= a2 /\ &0 <= b /\ &0 <= x /\ x <= e
        ==> abs(a * x - b) <= (a2 + b) * (&1 + e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `a2:real`; `x:real`; `e:real`] REAL_LE_MUL2) THEN
  MP_TAC(SPECL [`a:real`; `x:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`b:real`; `e:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

let TTC_KM_SCHWARTZ_BOUND = prove
 (`!t t2 q z.
        &0 < t /\ t <= t2 /\ &0 < Im z
        ==> abs(km_schwartz t q z) <=
            ((t2 / pi + inv(&2 * pi)) *
             exp(--(t / &2 * real_of_int(form_disc q)))) *
            (&1 + &2 * form_qz q z - real_of_int(form_disc q)) pow 1 *
            exp(--(t / &2 * (&2 * form_qz q z - real_of_int(form_disc q))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[km_schwartz; REAL_ABS_MUL; REAL_ABS_EXP; REAL_POW_1] THEN
  SUBGOAL_THEN
   `exp(--(t * form_qz q z)) =
    exp(--(t / &2 * real_of_int(form_disc q))) *
    exp(--(t / &2 * (&2 * form_qz q z - real_of_int(form_disc q))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV
   [REAL_ARITH `(c * e1) * p * e2 = (c * p) * e1 * e2`] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_EXP_POS_LE; TTC_LINEAR_BOUND;
    REAL_LE_DIV; REAL_LE_DIV2_EQ; PI_POS;
    REAL_LE_INV_EQ; TTC_FORM_QZ_POS]);;

let TTC_FORM_VALUE_NORM = prove
 (`!a b c z.
        &0 < Im z
        ==> norm(Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
                 Cx(real_of_int c)) pow 2 =
            form_qz (a,b,c) z * Im z pow 2 /\
            (real_of_int a * norm z pow 2 + real_of_int b * Re z +
             real_of_int c) pow 2 =
            (form_qz (a,b,c) z - real_of_int(form_disc(a,b,c))) *
            Im z pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FORM_QZ_SUB_DISC; COMPLEX_SQNORM; form_qz] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

let TTC_DZ_REAL = prove
 (`!t t2 u n y Q D.
        &0 < t /\ t <= t2 /\ &1 / &2 <= y /\ &0 <= n /\
        &0 <= Q /\ &0 <= Q - D /\
        n pow 2 = Q * y pow 2 /\ u pow 2 = (Q - D) * y pow 2
        ==> t * abs u * n / y pow 3 <= &2 * t2 * (&1 + &2 * Q - D)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs u * n / y pow 3 <= &2 * Q - D` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `a * n / d = (a * n) / d`; REAL_LE_LDIV_EQ;
      REAL_POW_LT] THEN
    MP_TAC(SPEC `abs u - n` REAL_LE_POW_2) THEN
    ASM_REWRITE_TAC[REAL_ARITH `(a - n) pow 2 = a pow 2 - &2 * a * n + n pow
      2`; REAL_POW2_ABS] THEN
    MP_TAC(SPECL [`(&2 * Q - D) * y pow 2`; `&1 / &2`; `y:real`]
      REAL_LE_LMUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `t2 * (&2 * Q - D)` THEN ASM_SMT_TAC[REAL_LE_MUL2;
    REAL_LE_MUL; REAL_LE_DIV; REAL_POW_LE]);;

let TTC_DZ_TERM_BOUND = prove
 (`!t t2 a b c z.
        &0 < t /\ t <= t2 /\ &1 / &2 <= Im z
        ==> norm(--(Cx t * ii *
                    Cx(real_of_int a * norm z pow 2 + real_of_int b * Re z +
                       real_of_int c) *
                    cnj(Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
                        Cx(real_of_int c)) / Cx(Im z pow 3)) *
                 Cx(exp(--(t * form_qz (a,b,c) z)))) <=
            (&2 * t2 * exp(--(t / &2 * real_of_int(form_disc(a,b,c))))) *
            (&1 + &2 * form_qz (a,b,c) z -
             real_of_int(form_disc(a,b,c))) pow 1 *
            exp(--(t / &2 * (&2 * form_qz (a,b,c) z -
                             real_of_int(form_disc(a,b,c)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; NORM_NEG; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
    COMPLEX_NORM_II; COMPLEX_NORM_CNJ; REAL_ABS_EXP; REAL_ABS_POW;
    REAL_MUL_LID; REAL_POW_1; REAL_ARITH `&0 < x ==> abs x = x`] THEN
  SUBGOAL_THEN
   `exp(--(t * form_qz (a,b,c) z)) =
    exp(--(t / &2 * real_of_int(form_disc(a,b,c)))) *
    exp(--(t / &2 * (&2 * form_qz (a,b,c) z -
                     real_of_int(form_disc(a,b,c)))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV
   [REAL_ARITH `(&2 * t2 * e1) * p * e2 = (&2 * t2 * p) * e1 * e2`] THEN
  ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_EXP_POS_LE; TTC_DZ_REAL;
               NORM_POS_LE; TTC_FORM_VALUE_NORM; TTC_FORM_QZ_POS]);;

let TTC_KM_TERM_BOUND = prove
 (`!m v2 q w z.
        &0 < m /\ &0 < Im w /\ Im w <= v2 /\ &0 < Im z
        ==> norm(km_term m q w z) <=
            (&4 * v2 / m + inv(&2 * pi)) *
            (&1 + &2 * form_qz q z - real_of_int(form_disc q)) pow 1 *
            exp(--((&2 * pi * Im w / m) *
                   (&2 * form_qz q z - real_of_int(form_disc q))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[KM_TERM_NORM; REAL_POW_1; REAL_MUL_ASSOC] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; TTC_LINEAR_BOUND; REAL_LE_DIV;
    REAL_LE_DIV2_EQ; REAL_LE_INV_EQ; PI_POS; TTC_FORM_QZ_POS]);;

(* ------------------------------------------------------------------------- *)
(* The sums of a weight that vanishes on the forms with a = 0. For t in      *)
(* [t1,t2], Im w in [v1,v2] and y = Im z >= 1/2 the sums km_coeff W D t z,   *)
(* sg_coeff W D t z, the derivative d/dz of the latter (termwise, by         *)
(* SG_COEFF_WIRTINGER_DZ) and the kernel theta_km_gen m W w z are            *)
(* O(exp(-(t1 / 4) y^2)), respectively O(exp(-(pi v1 / m) y^2)), with a      *)
(* constant that does not depend on the weight W of norm at most 1.          *)
(* ------------------------------------------------------------------------- *)

let TTC_KM_COEFF_A = prove
 (`!D t1 t2.
        &0 < t1 /\ t1 <= t2
        ==> ?C. &0 <= C /\
                !W t z. (!q. norm(W q) <= &1) /\
                        (!q. FST q = &0 ==> W q = Cx(&0)) /\
                        t1 <= t /\ t <= t2 /\ &1 / &2 <= Im z
                        ==> norm(km_coeff W D t z) <=
                            C * exp(--(t1 / &4 * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t1 / &2`; `1`] TTC_FAMILY_SUM_A) THEN
  REWRITE_TAC[REAL_ARITH `t1 / &2 / &2 = t1 / &4`] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `((t2 / pi + inv(&2 * pi)) * exp(t2 / &2 * abs(real_of_int D))) * K` THEN
  SUBGOAL_THEN `&0 <= t2 / pi + inv(&2 * pi)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_INV_EQ; PI_POS_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `((t2 / pi + inv(&2 * pi)) * exp(--(t / &2 * real_of_int D))) * K *
    exp(--(t1 / &4 * Im z pow 2))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[km_coeff] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `t / &2` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; IN_ELIM_THM; REAL_LE_MUL;
                 REAL_EXP_POS_LE] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:int#int#int` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE; TTC_KM_SCHWARTZ_BOUND];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= y ==> --x <= y`) THEN
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_RMUL]]);;

let TTC_SG_COEFF_A = prove
 (`!D t1 t2.
        &0 < t1 /\ t1 <= t2
        ==> ?C. &0 <= C /\
                !W t z. (!q. norm(W q) <= &1) /\
                        (!q. FST q = &0 ==> W q = Cx(&0)) /\
                        t1 <= t /\ t <= t2 /\ &1 / &2 <= Im z
                        ==> norm(sg_coeff W D t z) <=
                            C * exp(--(t1 / &4 * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t1 / &2`; `0`] TTC_FAMILY_SUM_A) THEN
  REWRITE_TAC[REAL_ARITH `t1 / &2 / &2 = t1 / &4`] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `exp(t2 / &2 * abs(real_of_int D)) * K` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `exp(--(t / &2 * real_of_int D)) * K *
    exp(--(t1 / &4 * Im z pow 2))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[sg_coeff] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `t / &2` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; IN_ELIM_THM; REAL_EXP_POS_LE] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:int#int#int` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP; real_pow;
                REAL_MUL_LID] THEN
    MATCH_MP_TAC(REAL_ARITH
     `n * e <= &1 * e /\ e = r ==> n * e <= r`) THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_EXP_ADD];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= y ==> --x <= y`) THEN
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_RMUL]]);;

let TTC_SG_COEFF_DZ_A = prove
 (`!D t1 t2.
        &0 < t1 /\ t1 <= t2
        ==> ?C. &0 <= C /\
                !W t z. (!q. norm(W q) <= &1) /\
                        (!q. FST q = &0 ==> W q = Cx(&0)) /\
                        t1 <= t /\ t <= t2 /\ &1 / &2 <= Im z
                        ==> norm(wirtinger_dz (sg_coeff W D t) z) <=
                            C * exp(--(t1 / &4 * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t1 / &2`; `1`] TTC_FAMILY_SUM_A) THEN
  REWRITE_TAC[REAL_ARITH `t1 / &2 / &2 = t1 / &4`] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(&2 * t2 * exp(t2 / &2 * abs(real_of_int D))) * K` THEN
  SUBGOAL_THEN `&0 <= t2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_POS]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`W:int#int#int->complex`; `&1`; `D:int`; `t:real`;
                 `z:complex`] SG_COEFF_WIRTINGER_DZ) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  TRANS_TAC REAL_LE_TRANS
   `(&2 * t2 * exp(--(t / &2 * real_of_int D))) * K *
    exp(--(t1 / &4 * Im z pow 2))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `t / &2` THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_POS] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN STRIP_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [COMPLEX_NORM_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE; TTC_DZ_TERM_BOUND]];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= y ==> --x <= y`) THEN
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_RMUL]]);;

let TTC_THETA_KM_GEN_A = prove
 (`!m v1 v2.
        &0 < m /\ &0 < v1 /\ v1 <= v2
        ==> ?C. &0 <= C /\
                !W w z. (!q. norm(W q) <= &1) /\
                        (!q. FST q = &0 ==> W q = Cx(&0)) /\
                        v1 <= Im w /\ Im w <= v2 /\ &1 / &2 <= Im z
                        ==> norm(theta_km_gen m W w z) <=
                            C * exp(--((&2 * pi * v1 / m) / &2 *
                                       Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&2 * pi * v1 / m`; `1`] TTC_FAMILY_SUM_A) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; PI_POS; REAL_ARITH `&0 < &2`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(&4 * v2 / m + inv(&2 * pi)) * K` THEN
  SUBGOAL_THEN `&0 <= &4 * v2 / m + inv(&2 * pi)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_INV_EQ; PI_POS_LE;
     REAL_LE_DIV];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im w /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[theta_km_gen; GSYM REAL_MUL_ASSOC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `&2 * pi * Im w / m` THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LZERO; IN_UNIV] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_LE_DIV2_EQ; PI_POS;
                 REAL_ARITH `&0 < &2`];
    ALL_TAC] THEN
  X_GEN_TAC `q:int#int#int` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SIMP_TAC[REAL_LE_MUL2; NORM_POS_LE; TTC_KM_TERM_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* The forms with a = 0. The sums over them are given in Poisson form by     *)
(* KM_COEFF_DEGENERATE, SG_COEFF_DEGENERATE and SG_COEFF_DZ_DEGENERATE: a    *)
(* sum over the at most two integers b with b^2 = D of sums over the         *)
(* integers n of terms                                                       *)
(*     What(n) * P(n) exp(-pi^2 (n y / N)^2 / t) * e(n b x / N),             *)
(* where What(n), the finite Fourier transform of the weight on the line     *)
(* (0,b,c), has norm at most N. Auxiliary facts: a sum over the b; the norm  *)
(* of one term; four inequalities for real numbers.                          *)
(* ------------------------------------------------------------------------- *)

let TTC_VSUM_SQUARE_ROOTS_NORM = prove
 (`!D (f:int->complex) B.
        &0 <= B /\ (!b. b pow 2 = D ==> norm(f b) <= B)
        ==> norm(vsum {b:int | b pow 2 = D} f) <= &2 * B`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum {b:int | b pow 2 = D} (\b. B)` THEN
  ASM_SIMP_TAC[VSUM_NORM_LE; TTC_SQUARE_ROOTS; IN_ELIM_THM; SUM_CONST;
               REAL_LE_RMUL; REAL_OF_NUM_LE]);;

let TTC_DUAL_TERM_NORM = prove
 (`!N (W:int#int#int->complex) b n p r.
        ~(N = 0) /\ (!q. norm(W q) <= &1)
        ==> norm(vsum (0..N-1)
                      (\j. W(&0,b,&j) *
                           cexp(Cx(&2) * Cx pi * ii *
                                Cx(real_of_int n * &j / &N))) *
                 Cx p * cexp(Cx(&2) * Cx pi * ii * Cx r)) <=
            &N * abs p`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP; RE_MUL_CX;
              RE_MUL_II; IM_CX; REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0;
              REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  TRANS_TAC REAL_LE_TRANS `sum (0..N-1) (\j. &1)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_NORM_LE; FINITE_NUMSEG; COMPLEX_NORM_MUL; NORM_CEXP;
     RE_MUL_CX; RE_MUL_II; IM_CX; REAL_EXP_0];
    REWRITE_TAC[SUM_CONST_NUMSEG; REAL_MUL_RID; REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC]);;

let TTC_DIV_NUM_LE = prove
 (`!y N. ~(N = 0) /\ &0 <= y ==> y / &N <= y`,
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_MUL_RID;
    REAL_LE_LMUL; REAL_OF_NUM_LE]);;

let TTC_RATE_MONO = prove
 (`!t t2 p w. &0 < t /\ t <= t2 /\ &0 <= p /\ &0 <= w
              ==> p / t2 * w <= p * w / t`,
  ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_LE_INV2]);;

let TTC_REAL_DUAL = prove
 (`!a w. &0 < a /\ &0 <= w
         ==> (&1 + w) * exp(--(a * w)) <=
             (&2 * (&1 + inv a)) * exp(--(a / &2 * w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp(--(a / &2 * w)) = exp(a / &2 * w) * exp(--(a * w))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN
  SUBGOAL_THEN `&0 <= inv a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&2 * (&1 + inv a)) * (&1 + a / &2 * w)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(&2 * (&1 + inv a)) * (&1 + a / &2 * w) =
      &2 + &2 * inv a + a * w + w`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MP_TAC(SPECL [`a:real`; `w:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_LE_X]]);;

let TTC_REAL_SPLIT = prove
 (`!c p s. &0 <= c /\ &1 / &4 <= p /\ &1 <= s
           ==> c / &4 * p + c / &16 * s <= c / &2 * (p * s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:real`; `p * (s - &1) + s * (p - &1 / &4)`]
    REAL_LE_MUL) THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The dual sums. Let f be a family on the integers with f(0) = 0 and        *)
(*     |f(n)| <= K (1 + (n y / N)^2) exp(-pi^2 (n y / N)^2 / t)              *)
(* for all n, where 0 < t <= t2 and y >= 1/2. With mu = pi^2 / (t2 N^2) the  *)
(* term of n <> 0 is at most                                                 *)
(*     2 K (1 + t2 / pi^2) exp(-(mu / 4) y^2) exp(-(mu / 16) n^2),           *)
(* since n^2 >= 1 and y^2 >= 1/4; so by GAUSSIAN_SUM_INT_BOUND               *)
(*     (1 + y) |sum of f| <= K C exp(-(mu / 8) y^2)                          *)
(* with a constant C that depends on N and t2 only.                          *)
(* ------------------------------------------------------------------------- *)

let TTC_DUAL_SUM_BOUND = prove
 (`!N t2.
        ~(N = 0) /\ &0 < t2
        ==> ?C e. &0 <= C /\ &0 < e /\
                  !(f:int->complex) K t y.
                     &0 <= K /\ &0 < t /\ t <= t2 /\ &1 / &2 <= y /\
                     f(&0) = Cx(&0) /\
                     (!n. norm(f n) <=
                          K * (&1 + (real_of_int n * y / &N) pow 2) *
                          exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 /
                                 t)))
                     ==> (&1 + y) * norm(family_sum (:int) f) <=
                         K * C * exp(--(e * y pow 2))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = pi pow 2 / t2` THEN
  ABBREV_TAC `mu = a / &N pow 2` THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; PI_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < mu /\ &0 <= mu / &16 /\ &0 <= mu / &8` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_POW_LT];
    ALL_TAC] THEN
  ABBREV_TAC `c2 = &2 * (&1 + inv a)` THEN
  ABBREV_TAC `G = &2 + &2 / (mu / &16)` THEN
  SUBGOAL_THEN `&0 <= c2 /\ &0 <= G` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_INV_EQ];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c2 * G * &6 / (mu / &8)`; `mu / &8`] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_POS;
    REAL_ARITH `&0 < mu / &8 <=> &0 < mu`] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `norm(family_sum (:int) (f:int->complex)) <=
    (K * c2 * exp(--(&2 * mu / &8 * y pow 2))) * G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN X_GEN_TAC `u:int->bool` THEN
    STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum u (\n. (K * c2 * exp(--(&2 * mu / &8 * y pow 2))) *
                 exp(--(mu / &16 * (real_of_int n + &0) pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `n:int` THEN DISCH_TAC THEN
      ASM_CASES_TAC `n:int = &0` THENL
       [ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_LE_MUL; REAL_EXP_POS_LE];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS
       `K * (&1 + (real_of_int n * y / &N) pow 2) *
        exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 / t))` THEN
      ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS
       `(&1 + (real_of_int n * y / &N) pow 2) *
        exp(--(a * (real_of_int n * y / &N) pow 2))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2; REAL_EXP_MONO_LE;
         REAL_LE_NEG2; TTC_RATE_MONO];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS
       `c2 * exp(--(a / &2 * (real_of_int n * y / &N) pow 2))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[TTC_REAL_DUAL; REAL_LE_POW_2];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
      MP_TAC(SPECL [`mu:real`; `y pow 2`; `real_of_int n pow 2`]
        TTC_REAL_SPLIT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
         [MP_TAC(SPECL [`2`; `&1 / &2`; `y:real`] REAL_POW_LE2) THEN
          ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          ASM_SIMP_TAC[TSL_INT_NZ_SQUARE]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `a / &2 * (real_of_int n * y / &N) pow 2 =
        mu / &2 * (y pow 2 * real_of_int n pow 2)`
      SUBST1_TAC THENL
       [EXPAND_TAC "mu" THEN
        SUBGOAL_THEN `~(&N = &0)` MP_TAC THENL
         [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ADD_RID] THEN REAL_ARITH_TAC;
      REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE];
        EXPAND_TAC "G" THEN MATCH_MP_TAC GAUSSIAN_SUM_INT_BOUND THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&1 + y) * (K * c2 * exp(--(&2 * mu / &8 * y pow 2))) * G` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`mu / &8`; `y:real`] TTC_EXP_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `K * c2 * G` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The factors P(n) and the factors in front of the three dual sums, for     *)
(* 0 < t1 <= t; the sum over the b with b^2 = D.                             *)
(* ------------------------------------------------------------------------- *)

let TTC_KM_FACTOR = prove
 (`!t1 t x e.
        &0 < t1 /\ t1 <= t /\ &0 <= e
        ==> abs(--(pi * sqrt pi / (t * sqrt t)) * x pow 2 * e) <=
            pi * sqrt pi / (t1 * sqrt t1) * (&1 + x pow 2) * e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= sqrt pi / (t * sqrt t) /\
    sqrt pi / (t * sqrt t) <= sqrt pi / (t1 * sqrt t1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; SQRT_POS_LE; PI_POS_LE; real_div; REAL_LE_LMUL;
     REAL_LE_INV2; REAL_LT_MUL; SQRT_POS_LT;
     REAL_LE_MUL2; SQRT_MONO_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `--(p * c) * x * e = --(p * c * x * e)`;
              REAL_ABS_NEG] THEN
  ASM_SMT_TAC[REAL_ABS_REFL; REAL_LE_MUL; REAL_LE_POW_2; PI_POS_LE;
    REAL_LE_MUL2]);;

let TTC_PREFACTOR = prove
 (`!N t1 t y.
        ~(N = 0) /\ &0 < t1 /\ t1 <= t /\ &0 <= y
        ==> abs(y / &N * sqrt(pi / t)) <= sqrt(pi / t1) * (&1 + y) /\
            abs(inv(&N) * sqrt(pi / t)) <= sqrt(pi / t1) * (&1 + y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt(pi / t) /\ sqrt(pi / t) <= sqrt(pi / t1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; PI_POS_LE; SQRT_POS_LE;
     SQRT_MONO_LE; real_div; REAL_LE_LMUL; REAL_LE_INV2];
    ALL_TAC] THEN
  ASM_SMT_TAC[TTC_DIV_NUM_LE; REAL_LE_DIV; REAL_LE_INV_EQ;
    REAL_INV_LE_1; REAL_ABS_MUL; REAL_LE_MUL2]);;

let TTC_MUL_CHAIN = prove
 (`!(p:real) s y n R.
        &0 <= n /\ &0 <= s /\ p <= s * (&1 + y) /\ (&1 + y) * n <= R
        ==> p * n <= s * R`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(s * (&1 + y)) * n` THEN
  ASM_SIMP_TAC[REAL_LE_RMUL; GSYM REAL_MUL_ASSOC; REAL_LE_LMUL]);;

let TTC_SLICE_BOUND = prove
 (`!D (g:int->complex) t t2 B.
        &0 < t /\ t <= t2 /\ &0 <= B /\
        (!b. b pow 2 = D ==> norm(g b) <= B)
        ==> norm(Cx(exp(--(t * real_of_int D))) *
                 vsum {b:int | b pow 2 = D} g) <=
            (&2 * exp(t2 * abs(real_of_int D))) * B`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP;
    REAL_ARITH `(&2 * e) * b = e * &2 * b`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[REAL_EXP_POS_LE; NORM_POS_LE; TTC_VSUM_SQUARE_ROOTS_NORM;
    REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `abs x <= y ==> --x <= y`) THEN
  ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_RMUL]);;

let TTC_DZ_FACTOR = prove
 (`!t1 t b d x.
        &0 < t1 /\ t1 <= t /\ b pow 2 = d
        ==> abs(&1 / &2 - pi pow 2 * x pow 2 / t - b * pi * x) <=
            (&1 / &2 + pi pow 2 / t1 + (&1 + abs d) * pi) *
            (&1 + x pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= pi pow 2 * x pow 2 / t /\
    pi pow 2 * x pow 2 / t <= pi pow 2 / t1 * x pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_MUL; REAL_LE_POW_2; real_div;
     REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_LE_INV2];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(b * pi * x) <= ((&1 + abs d) * pi) * (&1 + x pow 2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_PI; REAL_MUL_ASSOC] THEN
    ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL; PI_POS_LE;
      TTC_ABS_LE_SQUARE];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The sums of a weight that is supported on the forms with a = 0 and has    *)
(* the period N in c there. For the function of Kudla and Millson the term   *)
(* n = 0 of the dual sum vanishes by itself (its factor is n^2), and the     *)
(* bound keeps the factor exp(-t D), so that it can be summed over D; a      *)
(* negative D is not a square, and the sum is 0. For the Gaussian and its    *)
(* derivative d/dz the term n = 0 is What(0) times a factor that does not    *)
(* vanish, and What(0) is the sum of the weight over a period: this is       *)
(* where the mean value zero is needed.                                      *)
(* ------------------------------------------------------------------------- *)

let TTC_KM_COEFF_SLICE = prove
 (`!N t1 t2.
        ~(N = 0) /\ &0 < t1 /\ t1 <= t2
        ==> ?C e. &0 <= C /\ &0 < e /\
                  !W D t z.
                     (!q. norm(W q) <= &1) /\
                     (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
                     (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
                     t1 <= t /\ t <= t2 /\ &1 / &2 <= Im z
                     ==> norm(km_coeff W D t z) <=
                         C * exp(--(t * real_of_int D)) *
                         exp(--(e * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TTC_DUAL_SUM_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `K = &N * pi * sqrt pi / (t1 * sqrt t1)` THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; PI_POS_LE; REAL_LE_DIV; SQRT_POS_LE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`&2 * K * C`; `e:real`] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[KM_COEFF_DEGENERATE] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
  GEN_REWRITE_TAC RAND_CONV
   [REAL_ARITH `(&2 * k * c) * e1 * e2 = e1 * &2 * k * c * e2`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC TTC_VSUM_SQUARE_ROOTS_NORM THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE]; ALL_TAC] THEN
  X_GEN_TAC `b:int` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  W(fun (asl,w) ->
     FIRST_X_ASSUM(MP_TAC o SPECL
      [rand(rand(rand(lhand w))); `K:real`; `t:real`; `Im z`])) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO; REAL_POW_ZERO; ARITH_EQ;
                  REAL_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    X_GEN_TAC `n:int` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TTC_DUAL_TERM_NORM o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    EXPAND_TAC "K" THEN ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; REAL_LE_LMUL;
      REAL_POS; TTC_KM_FACTOR; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a * n <= b * n ==> b * n <= c ==> a * n <= c`) THEN
  ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; TTC_DIV_NUM_LE; REAL_LE_DIV]);;

let TTC_KM_COEFF_SLICE_NEG = prove
 (`!N W D t z.
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
        &0 < t /\ &0 < Im z /\ D < &0
        ==> km_coeff W D t z = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[KM_COEFF_DEGENERATE] THEN
  SUBGOAL_THEN `{b:int | b pow 2 = D} = {}` SUBST1_TAC THENL
   [ASM_SMT_TAC[INT_LE_POW_2];
    REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

let TTC_SG_COEFF_SLICE = prove
 (`!N D t1 t2.
        ~(N = 0) /\ &0 < t1 /\ t1 <= t2
        ==> ?C e. &0 <= C /\ &0 < e /\
                  !W t z.
                     (!q. norm(W q) <= &1) /\
                     (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
                     (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
                     (!b. vsum (0..N-1) (\j. W(&0,b,&j)) = Cx(&0)) /\
                     t1 <= t /\ t <= t2 /\ &1 / &2 <= Im z
                     ==> norm(sg_coeff W D t z) <=
                         C * exp(--(e * Im z pow 2)) /\
                         norm(wirtinger_dz (sg_coeff W D t) z) <=
                         C * exp(--(e * Im z pow 2))`,
  let DUAL_TAC =
    MATCH_MP_TAC TTC_MUL_CHAIN THEN EXISTS_TAC `Im z` THEN
    ASM_SIMP_TAC[NORM_POS_LE; TTC_PREFACTOR; REAL_LT_IMP_LE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `t:real` THEN
    ASM_REWRITE_TAC[REAL_POS] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO; COMPLEX_MUL_RZERO;
                      CEXP_0; COMPLEX_MUL_RID; COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    X_GEN_TAC `n:int` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TTC_DUAL_TERM_NORM o
      lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TTC_DUAL_SUM_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt(pi / t1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; PI_POS_LE; SQRT_POS_LE];
    ALL_TAC] THEN
  ABBREV_TAC
   `K = &N * (&1 / &2 + pi pow 2 / t1 +
              (&1 + abs(real_of_int D)) * pi)` THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LE_POW_2;
     PI_POS_LE];
    ALL_TAC] THEN
  ABBREV_TAC `G = &2 * exp(t2 * abs(real_of_int D))` THEN
  SUBGOAL_THEN `&0 <= G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`G * sqrt(pi / t1) * (&N + K) * C`; `e:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL SG_COEFF_DEGENERATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `G * sqrt(pi / t1) * &N * C * exp(--(e * Im z pow 2))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "G" THEN MATCH_MP_TAC TTC_SLICE_BOUND THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_EXP_POS_LE]; ALL_TAC] THEN
      X_GEN_TAC `b:int` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      DUAL_TAC THEN
      REWRITE_TAC[REAL_ABS_EXP] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_POS] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      ASM_SIMP_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_LE_ADDR; REAL_LE_POW_2];
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_EXP_POS_LE]];
    ASM_SIMP_TAC[SG_COEFF_DZ_DEGENERATE] THEN
    TRANS_TAC REAL_LE_TRANS
     `G * sqrt(pi / t1) * K * C * exp(--(e * Im z pow 2))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "G" THEN MATCH_MP_TAC TTC_SLICE_BOUND THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE]; ALL_TAC] THEN
      X_GEN_TAC `b:int` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NEG; COMPLEX_NORM_II;
                  COMPLEX_NORM_CX; REAL_MUL_LID] THEN
      DUAL_TAC THEN
      EXPAND_TAC "K" THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP; GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[REAL_MUL_ASSOC;
        REAL_LE_RMUL; REAL_EXP_POS_LE; TTC_DZ_FACTOR];
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_EXP_POS_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of a weight supported on the forms with a = 0: it is the sum   *)
(* over the integers D of e(-D w / m) km_coeff W D t z with                  *)
(* t = 4 pi Im w / m (THETA_KM_GEN_EXPANSION), and |e(-D w / m)| is          *)
(* exp((t / 2) D). So the term of D >= 0 is at most                          *)
(* C exp(-(t / 2) D) exp(-e y^2), the terms of D < 0 vanish, and the         *)
(* geometric series in exp(-2 pi v1 / m) bounds the sum.                     *)
(* ------------------------------------------------------------------------- *)

let TTC_RATE_D = prove
 (`!m v1 v d.
        &0 < m /\ v1 <= v /\ &0 <= d
        ==> &2 * pi * d / m * v + --((&4 * pi * v / m) * d) <=
            d * --(&2 * pi * v1 / m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d * &2 * pi / m`; `v1:real`; `v:real`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV; PI_POS_LE]);;

let TTC_THETA_KM_GEN_SLICE = prove
 (`!m N v1 v2.
        &0 < m /\ ~(N = 0) /\ &0 < v1 /\ v1 <= v2
        ==> ?C e. &0 <= C /\ &0 < e /\
                  !W w z. (!q. norm(W q) <= &1) /\
                          (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
                          (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
                          v1 <= Im w /\ Im w <= v2 /\ &1 / &2 <= Im z
                          ==> norm(theta_km_gen m W w z) <=
                              C * exp(--(e * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `&4 * pi * v1 / m`; `&4 * pi * v2 / m`]
    TTC_KM_COEFF_SLICE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; PI_POS; REAL_ARITH `&0 < &4`;
                 REAL_LE_LMUL_EQ; REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `x = exp(--(&2 * pi * v1 / m))` THEN
  SUBGOAL_THEN `&0 <= x /\ x < &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LE; REAL_EXP_0; REAL_EXP_MONO_LT; REAL_LT_MUL;
     REAL_LT_DIV; PI_POS];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`C * inv(&1 - x)`; `e:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im w /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:real`; `W:int#int#int->complex`; `&1`; `w:complex`;
                 `z:complex`] THETA_KM_GEN_EXPANSION) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  ABBREV_TAC `t = &4 * pi * Im w / m` THEN
  SUBGOAL_THEN
   `&4 * pi * v1 / m <= t /\ t <= &4 * pi * v2 / m /\ &0 < t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_LT_DIV; PI_POS; REAL_LE_LMUL_EQ;
     REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN X_GEN_TAC `u:int->bool` THEN
  STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {D:int | D IN u /\ &0 <= D}
        (\D. (C * exp(--(e * Im z pow 2))) * x pow (num_of_int D))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUM_RESTRICT_SET] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `D:int` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_NEG; RE_MUL_CX; RE_MUL_II;
                IM_MUL_CX; REAL_MUL_RNEG; REAL_NEG_NEG] THEN
    COND_CASES_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[TTC_KM_COEFF_SLICE_NEG; COMPLEX_NORM_0]] THEN
    TRANS_TAC REAL_LE_TRANS
     `exp(&2 * pi * real_of_int D / m * Im w) *
      C * exp(--(t * real_of_int D)) * exp(--(e * Im z pow 2))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `e1 * c * e2 * e3 = (c * e3) * (e1 * e2)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE]; ALL_TAC] THEN
    EXPAND_TAC "x" THEN
    REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&(num_of_int D) = real_of_int D` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "t" THEN
    MP_TAC(SPECL [`m:real`; `v1:real`; `Im w`; `real_of_int D`]
      TTC_RATE_D) THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[SUM_LMUL] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `(c * i) * e = (c * e) * i`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE]; ALL_TAC] THEN
    MATCH_MP_TAC GAUSSIAN_SUM_GEOMETRIC_COMPARISON THEN
    EXISTS_TAC `num_of_int` THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM; REAL_LE_REFL] THEN
    MESON_TAC[INT_OF_NUM_OF_INT]]);;

(* ------------------------------------------------------------------------- *)
(* The theorems: a weight W of norm at most 1 with a period in c on the      *)
(* forms with a = 0 is the sum of its parts on a <> 0 and on a = 0; the      *)
(* first is bounded by the lemmas for weights that vanish at a = 0, the      *)
(* second by those for weights supported there, and the smaller of the two   *)
(* rates serves for the sum.                                                 *)
(* ------------------------------------------------------------------------- *)

let KM_COEFF_CUSP = prove
 (`!N D t1 t2.
        ~(N = 0) /\ &0 < t1 /\ t1 <= t2
        ==> ?C e. &0 < e /\
                  !W t z. (!q. norm(W q) <= &1) /\
                          (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
                          t1 <= t /\ t <= t2 /\ &1 / &2 <= Im z
                          ==> norm(km_coeff W D t z) <=
                              C * exp(--(e * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TTC_KM_COEFF_A) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CA:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A"))) THEN
  MP_TAC(SPEC_ALL TTC_KM_COEFF_SLICE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C0:real`; `e0:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "S"))) THEN
  MAP_EVERY EXISTS_TAC
   [`CA + C0 * exp(t2 * abs(real_of_int D))`; `min (t1 / &4) e0`] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL KM_COEFF_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH lhand NORM_TRIANGLE o lhand o snd) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC TTC_EXP_MIN THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE] THEN CONJ_TAC THENL
   [USE_THEN "A" MATCH_MP_TAC THEN ASM_SIMP_TAC[TSL_SPLIT_BOUND];
    TRANS_TAC REAL_LE_TRANS
     `C0 * exp(--(t * real_of_int D)) * exp(--(e0 * Im z pow 2))` THEN
    CONJ_TAC THENL
     [USE_THEN "S" MATCH_MP_TAC THEN ASM_SIMP_TAC[TSL_SPLIT_BOUND];
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `abs x <= y ==> --x <= y`) THEN
      ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_RMUL]]]);;

let SG_COEFF_CUSP = prove
 (`!N D t1 t2.
        ~(N = 0) /\ &0 < t1 /\ t1 <= t2
        ==> ?C e. &0 < e /\
                  !W t z. (!q. norm(W q) <= &1) /\
                          (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
                          (!b. vsum (0..N-1) (\j. W(&0,b,&j)) = Cx(&0)) /\
                          t1 <= t /\ t <= t2 /\ &1 / &2 <= Im z
                          ==> norm(sg_coeff W D t z) <=
                              C * exp(--(e * Im z pow 2)) /\
                              norm(wirtinger_dz (sg_coeff W D t) z) <=
                              C * exp(--(e * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TTC_SG_COEFF_A) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A1"))) THEN
  MP_TAC(SPEC_ALL TTC_SG_COEFF_DZ_A) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A2"))) THEN
  MP_TAC(SPEC_ALL TTC_SG_COEFF_SLICE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C0:real`; `e0:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "S"))) THEN
  MAP_EVERY EXISTS_TAC [`(C1 + C2) + C0`; `min (t1 / &4) e0`] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL SG_COEFF_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  REMOVE_THEN "S" (MP_TAC o SPECL
   [`\q:int#int#int. if FST q = &0 then (W:int#int#int->complex) q
                     else Cx(&0)`;
    `t:real`; `z:complex`]) THEN
  REMOVE_THEN "A1" (MP_TAC o SPECL
   [`\q:int#int#int. if FST q = &0 then Cx(&0)
                     else (W:int#int#int->complex) q`;
    `t:real`; `z:complex`]) THEN
  REMOVE_THEN "A2" (MP_TAC o SPECL
   [`\q:int#int#int. if FST q = &0 then Cx(&0)
                     else (W:int#int#int->complex) q`;
    `t:real`; `z:complex`]) THEN
  ASM_SIMP_TAC[TSL_SPLIT_BOUND] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH lhand NORM_TRIANGLE o lhand o snd) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THENL
   [TRANS_TAC REAL_LE_TRANS
     `(C1 + C0) * exp(--(min (t1 / &4) e0 * Im z pow 2))`;
    TRANS_TAC REAL_LE_TRANS
     `(C2 + C0) * exp(--(min (t1 / &4) e0 * Im z pow 2))`] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC TTC_EXP_MIN THEN ASM_SIMP_TAC[];
     ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE]]));;

let THETA_KM_GEN_CUSP = prove
 (`!m N v1 v2.
        &0 < m /\ ~(N = 0) /\ &0 < v1 /\ v1 <= v2
        ==> ?C e. &0 < e /\
                  !W w z. (!q. norm(W q) <= &1) /\
                          (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
                          v1 <= Im w /\ Im w <= v2 /\ &1 / &2 <= Im z
                          ==> norm(theta_km_gen m W w z) <=
                              C * exp(--(e * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TTC_THETA_KM_GEN_A) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CA:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A"))) THEN
  MP_TAC(SPEC_ALL TTC_THETA_KM_GEN_SLICE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C0:real`; `e0:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "S"))) THEN
  MAP_EVERY EXISTS_TAC
   [`CA + C0`; `min ((&2 * pi * v1 / m) / &2) e0`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MIN; REAL_ARITH `&0 < x / &2 <=> &0 < x`; REAL_LT_DIV;
      REAL_LT_MUL; PI_POS; REAL_ARITH `&0 < &2`];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im w /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_km_gen m W w z =
    theta_km_gen m (\q. if FST q = &0 then Cx(&0) else W q) w z +
    theta_km_gen m (\q. if FST q = &0 then W q else Cx(&0)) w z`
  SUBST1_TAC THENL
   [REWRITE_TAC[theta_km_gen] THEN
    W(MP_TAC o PART_MATCH (rand o rand) FAMILY_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC KM_TERM_SUMMABLE THEN EXISTS_TAC `&1` THEN
      ASM_SIMP_TAC[IN_UPPER_HALFPLANE; TSL_SPLIT_BOUND];
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH lhand NORM_TRIANGLE o lhand o snd) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SIMP_TAC[TTC_EXP_MIN; TSL_SPLIT_BOUND]);;
