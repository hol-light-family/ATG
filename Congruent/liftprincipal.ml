(* ========================================================================= *)
(* The Fourier coefficients of index n <= 0 of the theta lift of the         *)
(* completed zeta function on X_0(32): the principal part.                   *)
(*                                                                           *)
(* For squarefree d0 = 7 (mod 8) and r with r^2 = -d0 (mod 128) let          *)
(* A(n,h;v) = heegner_lift_coeff d0 r h n v be the integral over             *)
(* Gamma_0(32)\H of Zs(z) K(t,z) dx dy / y^2, where Zs = tyz_zeta_hat,       *)
(* K(t,z) = km_coeff W D t z is the sum of W(q) phi(t,q,z) over the binary   *)
(* quadratic forms q = (a,b,c) of discriminant D = -d0 n, phi the function   *)
(* of Kudla and Millson with the Gaussian parameter t = pi v / (32 d0), and  *)
(* W = km_weight d0 r h the genus character on the forms with 32 | a and     *)
(* b = r h (mod 64). It is the sum over the 48 cosets Gamma_0(32) g of the   *)
(* integrals over the standard fundamental domain F of Zs(g z) K(t,g z).     *)
(* For n <= 0 (so that D >= 0):                                              *)
(*                                                                           *)
(*   HEEGNER_LIFT_CUSP_LIMIT       for g outside Gamma_0(32) the integral    *)
(*                                 tends to 0 as v -> +oo                    *)
(*   HEEGNER_LIFT_INFINITY_LIMIT   for g in Gamma_0(32) it tends to          *)
(*                                 s(h) G(d0) if n = -d0 and to 0 otherwise  *)
(*   HEEGNER_LIFT_COEFF_LIMIT      hence so does A(n,h;v)                    *)
(*   HEEGNER_LIFT_COEFF_PRINCIPAL  A(-d0,h;v) = s(h) i sqrt(d0) and          *)
(*                                 A(n,h;v) = 0 for the other n <= 0, for    *)
(*                                 every v > 0                               *)
(*                                                                           *)
(* Here G(d0) is the quadratic Gauss sum, the sum of (x / d0) e(x / d0)      *)
(* over x modulo d0, e(x) = exp(2 pi i x), and s(h) is 1 for h = r, -1 for   *)
(* h = -r (mod 64) and 0 otherwise. The last statement follows from the      *)
(* limit because A(n,h;v) does not depend on v                               *)
(* (HEEGNER_LIFT_COEFF_CONSTANT) and G(d0) = i sqrt(d0) for d0 = 3 (mod 4)   *)
(* (QUADRATIC_GAUSS_SUM_VALUE).                                              *)
(*                                                                           *)
(* The proof. K(t,g z) is the sum K with the weight W o g^-1 at the point z  *)
(* (KM_COEFF_SUBST_INV); this weight is bounded by 1, has the period 64 d0   *)
(* in c on the forms (0,b,c) and vanishes at the form 0 (LPR_WEIGHT_COSET).  *)
(* A sum K is the sum of its parts over the forms with a <> 0 and with       *)
(* a = 0 (KM_COEFF_SPLIT). The integral over a measurable part of F of the   *)
(* first against a function of at most exponential growth, and of the        *)
(* second against a bounded function, tends to 0 as t -> +oo                 *)
(* (KM_COEFF_INTEGRAL_LIMIT_LARGE_A, KM_COEFF_INTEGRAL_LIMIT_DEGENERATE;     *)
(* here LPR_LIMIT_LARGE_A, LPR_LIMIT_DEGENERATE, LPR_LIMIT_BOUNDED in the    *)
(* variable v). For g outside Gamma_0(32) the function Zs o g is bounded on  *)
(* F (TYZ_ZETA_HAT_BOUNDED_CUSPS): the first statement. For g in             *)
(* Gamma_0(32) the integrand is that of g = 1 (TYZ_ZETA_HAT_INVARIANT,       *)
(* KM_WEIGHT_SUBST), and Zs(z) - e(-z) is bounded on F                       *)
(* (TYZ_ZETA_HAT_POLE_BOUND). For a continuous function f on the upper       *)
(* half-plane with f(z) - e(-z) bounded on F, the integral of f K over F is  *)
(* the sum of the integrals of                                               *)
(*                                                                           *)
(*   f times the part a <> 0, over F;                                        *)
(*   (f - e(-z)) times the part a = 0, over F;                               *)
(*   e(-z) times the part a = 0, over the part of F below the height 1;      *)
(*   e(-z) times the part a = 0, over the half strip |x| <= 1/2, y >= 1,     *)
(*                                                                           *)
(* (LPR_POLE_SPLIT), of which the first three tend to 0 (LPR_POLE_LIMIT).    *)
(* The last one is the main term, with the limit s(h) G(d0) at n = -d0 and   *)
(* 0 otherwise (HEEGNER_LIFT_POLE_LIMIT). Exactly one of a set of            *)
(* representatives of the cosets lies in Gamma_0(32)                         *)
(* (LPR_VSUM_REPRESENTATIVES), so the limits add up to the third statement   *)
(* (HEEGNER_LIFT_COEFF_REPRESENTATIVES).                                     *)
(*                                                                           *)
(* Sources: J. H. Bruinier and J. Funke, "Traces of CM values of modular     *)
(* functions" (the Fourier coefficients of the theta lift of a weakly        *)
(* holomorphic function, the principal part from the cusps); C. Alfes and    *)
(* S. Ehlen, "Twisted traces of CM values of weak Maass forms" (the twisted  *)
(* lift); J. H. Bruinier and K. Ono, "Heegner divisors, L-functions and      *)
(* harmonic weak Maass forms" (the genus character and its Gauss sum).       *)
(* ========================================================================= *)

needs "Congruent/heegnerliftgreen.ml";;
needs "Congruent/zetahatcusps.ml";;
needs "Congruent/liftpole.ml";;
needs "Modular/ternary_theta.ml";;
needs "Modular/ternary_theta_slices.ml";;
needs "Modular/halfstrip_integrals.ml";;
needs "Modular/ternary_theta_limits.ml";;
needs "Modular/quadratic_gauss_sum.ml";;
needs "Modular/subgroup_forms.ml";;
needs "Congruent/kmkernel.ml";;
needs "Congruent/kmcusp.ml";;
needs "Congruent/zetahat32.ml";;
needs "Congruent/heegnerlift.ml";;
needs "Congruent/heegnertraces.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A limit for t -> +oo is a limit for v -> +oo with t = pi v / d.           *)
(* ------------------------------------------------------------------------- *)

let LPR_LIM_PARAMETER = prove
 (`!f:real->real^N l d.
        &0 < d /\ (f --> l) at_posinfinity
        ==> ((\v. f(pi * v / d)) --> l) at_posinfinity`,
  MATCH_ACCEPT_TAC LPOLE_LIM_PARAMETER);;

(* ------------------------------------------------------------------------- *)
(* The number d0 and the discriminants -d0 n.                                *)
(* ------------------------------------------------------------------------- *)

let LPR_7_MOD_8 = prove
 (`!d0. (d0 == 7) (mod 8)
        ==> ODD d0 /\ ~(d0 = 0) /\ ~(d0 = 1) /\ ~((d0 == 1) (mod 4)) /\
            ~(64 * d0 = 0) /\ &0 < &32 * &d0`,
  ASM_SMT_TAC[HTRACE_7_MOD_8; HTL_7_MOD_8]);;

let LPR_DISC_POS = prove
 (`!d0 n:int. n <= &0 ==> &0 <= --(&d0 * n)`,
  ASM_SMT_TAC[INT_MUL_RNEG; INT_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The weight along an element g of the modular group: it is bounded by 1,   *)
(* has the period 64 d0 in c on the forms (0,b,c), and vanishes at the form  *)
(* 0. The coefficient sum at g z is the sum with the weight W o g^-1 at z.   *)
(* ------------------------------------------------------------------------- *)

let LPR_FORM_SUBST_ZERO = prove
 (`!g. form_subst g (&0,&0,&0) = (&0,&0,&0)`,
  REWRITE_TAC[form_subst; PAIR_EQ] THEN INT_ARITH_TAC);;

let LPR_WEIGHT_ZERO = prove
 (`!d0 r h. squarefree d0 /\ (d0 == 7) (mod 8)
            ==> km_weight d0 r h (&0,&0,&0) = &0`,
  ASM_SMT_TAC[LPR_7_MOD_8; KM_WEIGHT_DEGENERATE; INT_JACOBI_0]);;

let LPR_WEIGHT_COSET = prove
 (`!d0 r h g.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        g IN group_carrier modular_group
        ==> (!q. norm(Cx(real_of_int(km_weight d0 r h (form_subst g q))))
                 <= &1) /\
            (!b c. Cx(real_of_int(km_weight d0 r h
                      (form_subst g (&0,b,c + &(64 * d0))))) =
                   Cx(real_of_int(km_weight d0 r h
                      (form_subst g (&0,b,c))))) /\
            Cx(real_of_int(km_weight d0 r h (form_subst g (&0,&0,&0)))) =
            Cx(&0)`,
  ASM_SMT_TAC[LPR_7_MOD_8; KM_WEIGHT_BOUND; KM_WEIGHT_SUBST_PERIODIC;
    LPR_FORM_SUBST_ZERO; LPR_WEIGHT_ZERO]);;

let LPR_WEIGHT_SLICE = prove
 (`!d0 r h.
        squarefree d0 /\ (d0 == 7) (mod 8)
        ==> (!q. norm(Cx(real_of_int(km_weight d0 r h q))) <= &1) /\
            (!b c. Cx(real_of_int(km_weight d0 r h (&0,b,c + &(64 * d0)))) =
                   Cx(real_of_int(km_weight d0 r h (&0,b,c)))) /\
            Cx(real_of_int(km_weight d0 r h (&0,&0,&0))) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d0:num`; `r:int`; `h:int`; `group_id modular_group`]
    LPR_WEIGHT_COSET) THEN
  ASM_SIMP_TAC[GROUP_ID; MODULAR_GROUP; FORM_SUBST_ID]);;

let LPR_KM_COEFF_COSET = prove
 (`!d0 r h D t g z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t
                     (fractional_linear g z) =
            km_coeff (\q. Cx(real_of_int(km_weight d0 r h
                           (form_subst (group_inv modular_group g) q))))
                     D t z`,
  ASM_SMT_TAC[KM_COEFF_SUBST_INV]);;

(* ------------------------------------------------------------------------- *)
(* The integrals over a measurable part s of the standard fundamental domain *)
(* of f(z) K(t,z) dx dy / y^2, for a coefficient sum K with a weight W       *)
(* bounded by 1, in the variable v, t = pi v / d: the part a <> 0 of K       *)
(* against a function of at most exponential growth, the part a = 0 against  *)
(* a bounded function (W has a period in c on the forms (0,b,c) and          *)
(* vanishes at the form 0), and K itself against a bounded function.         *)
(* ------------------------------------------------------------------------- *)

let LPR_LIMIT_LARGE_A = prove
 (`!f a C (W:int#int#int->complex) D s d.
        f continuous_on upper_halfplane /\
        (!z. z IN s ==> norm(f z) <= C * exp(a * Im z)) /\
        (!q. norm(W q) <= &1) /\ &0 <= D /\ &0 < d /\
        lebesgue_measurable s /\ s SUBSET modular_fundamental_domain
        ==> ((\v. integral s
                   (\z. (f z *
                         km_coeff (\q. if FST q = &0 then Cx(&0) else W q)
                                  D (pi * v / d) z) /
                        Cx(Im z pow 2)))
             --> Cx(&0)) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `a:real`; `C:real`;
    `\q:int#int#int. if FST q = &0 then Cx(&0)
                     else (W:int#int#int->complex) q`;
    `D:int`; `s:complex->bool`] KM_COEFF_INTEGRAL_LIMIT_LARGE_A) THEN
  ASM_SMT_TAC[COMPLEX_NORM_CX; LPR_LIM_PARAMETER]);;

let LPR_LIMIT_DEGENERATE = prove
 (`!f C N (W:int#int#int->complex) D s d.
        f continuous_on upper_halfplane /\
        (!z. z IN s ==> norm(f z) <= C) /\
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
        W(&0,&0,&0) = Cx(&0) /\ &0 <= D /\ &0 < d /\
        lebesgue_measurable s /\ s SUBSET modular_fundamental_domain
        ==> ((\v. integral s
                   (\z. (f z *
                         km_coeff (\q. if FST q = &0 then W q else Cx(&0))
                                  D (pi * v / d) z) /
                        Cx(Im z pow 2)))
             --> Cx(&0)) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `C:real`; `N:num`;
    `\q:int#int#int. if FST q = &0 then (W:int#int#int->complex) q
                     else Cx(&0)`;
    `D:int`; `s:complex->bool`] KM_COEFF_INTEGRAL_LIMIT_DEGENERATE) THEN
  ASM_SMT_TAC[LPR_LIM_PARAMETER]);;

let LPR_INTEGRABLE_PARTS = prove
 (`!f a C N (W:int#int#int->complex) D t s.
        f continuous_on upper_halfplane /\
        (!z. z IN s ==> norm(f z) <= C * exp(a * Im z)) /\
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\ &0 < t /\
        lebesgue_measurable s /\ s SUBSET modular_fundamental_domain
        ==> (\z. (f z *
                  km_coeff (\q. if FST q = &0 then Cx(&0) else W q) D t z) /
                 Cx(Im z pow 2)) integrable_on s /\
            (\z. (f z *
                  km_coeff (\q. if FST q = &0 then W q else Cx(&0)) D t z) /
                 Cx(Im z pow 2)) integrable_on s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  MATCH_MP_TAC KM_COEFF_INTEGRABLE_FUNDAMENTAL_DOMAIN THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `C:real`; `N:num`] THEN
  ASM_SMT_TAC[COMPLEX_NORM_CX]);;

let LPR_INTEGRAL_SPLIT = prove
 (`!f a C N (W:int#int#int->complex) D t s.
        f continuous_on upper_halfplane /\
        (!z. z IN s ==> norm(f z) <= C * exp(a * Im z)) /\
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\ &0 < t /\
        lebesgue_measurable s /\ s SUBSET modular_fundamental_domain
        ==> integral s (\z. (f z * km_coeff W D t z) / Cx(Im z pow 2)) =
            integral s
             (\z. (f z *
                   km_coeff (\q. if FST q = &0 then Cx(&0) else W q) D t z) /
                  Cx(Im z pow 2)) +
            integral s
             (\z. (f z *
                   km_coeff (\q. if FST q = &0 then W q else Cx(&0)) D t z) /
                  Cx(Im z pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LPR_INTEGRABLE_PARTS) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP INTEGRAL_ADD (SPEC `D:int` th))]) THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL KM_COEFF_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE;
      MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[complex_div] THEN
    CONV_TAC COMPLEX_RING]);;

let LPR_LIMIT_BOUNDED = prove
 (`!f C N (W:int#int#int->complex) D s d.
        f continuous_on upper_halfplane /\
        (!z. z IN s ==> norm(f z) <= C) /\
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
        W(&0,&0,&0) = Cx(&0) /\ &0 <= D /\ &0 < d /\
        lebesgue_measurable s /\ s SUBSET modular_fundamental_domain
        ==> ((\v. integral s
                   (\z. (f z * km_coeff W D (pi * v / d) z) /
                        Cx(Im z pow 2)))
             --> Cx(&0)) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `v:real` (ISPECL
   [`f:complex->complex`; `&0`; `C:real`; `N:num`; `W:int#int#int->complex`;
    `D:int`; `pi * v / d`; `s:complex->bool`] LPR_INTEGRAL_SPLIT)) THEN
  ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_RID; REAL_LT_MUL_EQ;
               PI_POS; REAL_LT_RDIV_EQ] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] LPOLE_LIM_TRANSFORM)) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_ADD_LID] THEN
  MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC LPR_LIMIT_LARGE_A THEN
    MAP_EVERY EXISTS_TAC [`&0`; `C:real`];
    MATCH_MP_TAC LPR_LIMIT_DEGENERATE THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `N:num`]] THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* A coset outside Gamma_0(32): the function Zs o g is bounded on the        *)
(* standard fundamental domain.                                              *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_LIFT_CUSP_LIMIT = prove
 (`!d0 r h n g.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ n <= &0 /\
        g IN group_carrier modular_group /\
        ~(g IN congruence_subgroup_0 32)
        ==> ((\v. integral modular_fundamental_domain
                    (\z. (tyz_zeta_hat(fractional_linear g z) *
                          km_coeff (\q. Cx(real_of_int(km_weight d0 r h q)))
                                   (--(&d0 * n)) (pi * v / (&32 * &d0))
                                   (fractional_linear g z)) /
                         Cx(Im z pow 2)))
             --> Cx(&0)) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LPR_7_MOD_8) THEN
  MP_TAC(SPEC `&1 / &2` TYZ_ZETA_HAT_BOUNDED_CUSPS) THEN
  ANTS_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\z. tyz_zeta_hat(fractional_linear g z)`; `C:real`; `64 * d0`;
    `\q. Cx(real_of_int(km_weight d0 r h
            (form_subst (group_inv modular_group g) q)))`;
    `--(&d0 * n):int`; `modular_fundamental_domain`; `&32 * &d0`]
   LPR_LIMIT_BOUNDED) THEN
  ASM_SIMP_TAC[TYZ_ZETA_HAT_CONTINUOUS_FRACTIONAL_LINEAR; LPR_DISC_POS;
               LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN; SUBSET_REFL;
               MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF; LPR_WEIGHT_COSET;
                 GROUP_INV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ABS_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LPR_KM_COEFF_COSET THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SUBSET; MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The function e(-z) = exp(-2 pi i z) and the functions f with f - e(-z)    *)
(* bounded on the standard fundamental domain.                               *)
(* ------------------------------------------------------------------------- *)

let LPR_NORM_POLE = prove
 (`!z. norm(cexp(--(Cx(&2) * Cx pi * ii * z))) = exp((&2 * pi) * Im z)`,
  ASM_SMT_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_MUL_II]);;

let LPR_POLE_CONTINUOUS = prove
 (`!s. (\z. cexp(--(Cx(&2) * Cx pi * ii * z))) continuous_on s`,
  GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  COMPLEX_DIFFERENTIABLE_TAC);;

let LPR_POLE_GE_1 = prove
 (`!z. z IN modular_fundamental_domain ==> &1 <= exp((&2 * pi) * Im z)`,
  ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE; REAL_LE_MUL;
    MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF; PI_POS]);;

let LPR_POLE_GROWTH = prove
 (`!f C. (!z. z IN modular_fundamental_domain
              ==> norm(f z - cexp(--(Cx(&2) * Cx pi * ii * z))) <= C)
         ==> !z. z IN modular_fundamental_domain
                 ==> norm(f z) <= (abs C + &1) * exp((&2 * pi) * Im z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL LPR_NORM_POLE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LPR_POLE_GE_1) THEN
  SPEC_TAC(`exp((&2 * pi) * Im z)`,`u:real`) THEN GEN_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `C + u:real` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `!e:complex. norm e = u /\ norm(f - e) <= C ==> norm f <= C + u`) THEN
    EXISTS_TAC `cexp(--(Cx(&2) * Cx pi * ii * z))` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REAL_ARITH
     `C <= a /\ &0 <= a * (u - &1) ==> C + u <= (a + &1) * u`) THEN
    ASM_SMT_TAC[REAL_LE_MUL]]);;

let LPR_MEASURABLE_BELOW = prove
 (`lebesgue_measurable {z | z IN modular_fundamental_domain /\ Im z < &1} /\
   {z | z IN modular_fundamental_domain /\ Im z < &1} SUBSET
   modular_fundamental_domain`,
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  REWRITE_TAC[SET_RULE
   `{z:complex | z IN s /\ P z} = s INTER {z | P z}`] THEN
  MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN
  SIMP_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
           LEBESGUE_MEASURABLE_OPEN; OPEN_HALFSPACE_IM_LT]);;

let LPR_MEASURABLE_ABOVE = prove
 (`lebesgue_measurable {z | z IN modular_fundamental_domain /\ &1 <= Im z} /\
   {z | z IN modular_fundamental_domain /\ &1 <= Im z} SUBSET
   modular_fundamental_domain`,
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  REWRITE_TAC[SET_RULE
   `{z:complex | z IN s /\ P z} = s INTER {z | P z}`] THEN
  MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN] THEN
  MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
  REWRITE_TAC[GSYM real_ge; CLOSED_HALFSPACE_IM_GE]);;

(* ------------------------------------------------------------------------- *)
(* The integral of f K over the standard fundamental domain, for f with      *)
(* f - e(-z) bounded there: the four parts, and the limit for v -> +oo,      *)
(* which is the limit of the integral of e(-z) times the part a = 0 of K     *)
(* over the half strip above the height 1.                                   *)
(* ------------------------------------------------------------------------- *)

let LPR_POLE_SPLIT = prove
 (`!f C N (W:int#int#int->complex) D t.
        f continuous_on upper_halfplane /\
        (!z. z IN modular_fundamental_domain
             ==> norm(f z - cexp(--(Cx(&2) * Cx pi * ii * z))) <= C) /\
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\ &0 < t
        ==> integral modular_fundamental_domain
              (\z. (f z * km_coeff W D t z) / Cx(Im z pow 2)) =
            integral modular_fundamental_domain
              (\z. (f z *
                    km_coeff (\q. if FST q = &0 then Cx(&0) else W q)
                             D t z) /
                   Cx(Im z pow 2)) +
            integral modular_fundamental_domain
              (\z. ((f z - cexp(--(Cx(&2) * Cx pi * ii * z))) *
                    km_coeff (\q. if FST q = &0 then W q else Cx(&0))
                             D t z) /
                   Cx(Im z pow 2)) +
            integral {z | z IN modular_fundamental_domain /\ Im z < &1}
              (\z. (cexp(--(Cx(&2) * Cx pi * ii * z)) *
                    km_coeff (\q. if FST q = &0 then W q else Cx(&0))
                             D t z) /
                   Cx(Im z pow 2)) +
            integral {z | abs(Re z) <= &1 / &2 /\ &1 <= Im z}
              (\z. (cexp(--(Cx(&2) * Cx pi * ii * z)) *
                    km_coeff (\q. if FST q = &0 then W q else Cx(&0))
                             D t z) /
                   Cx(Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LPR_POLE_GROWTH) THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `&2 * pi`; `abs C + &1`; `N:num`;
    `W:int#int#int->complex`; `D:int`; `t:real`;
    `modular_fundamental_domain`] LPR_INTEGRAL_SPLIT) THEN
  ASM_REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                  SUBSET_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z - cexp(--(Cx(&2) * Cx pi * ii * z))`;
    `&0`; `C:real`; `N:num`; `W:int#int#int->complex`; `D:int`; `t:real`;
    `modular_fundamental_domain`] LPR_INTEGRABLE_PARTS) THEN
  MP_TAC(GEN `s:complex->bool` (ISPECL
   [`\z. cexp(--(Cx(&2) * Cx pi * ii * z))`;
    `&2 * pi`; `&1`; `N:num`; `W:int#int#int->complex`; `D:int`; `t:real`;
    `s:complex->bool`] LPR_INTEGRABLE_PARTS)) THEN
  ASM_SIMP_TAC[LPR_POLE_CONTINUOUS; LPR_NORM_POLE; REAL_MUL_LID;
               REAL_LE_REFL; REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_RID;
               CONTINUOUS_ON_SUB; SUBSET_REFL;
               LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN] THEN
  DISCH_THEN(LABEL_TAC "e") THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  TRANS_TAC EQ_TRANS `integral modular_fundamental_domain (\z.
    (((f:complex->complex) z - cexp(--(Cx(&2) * Cx pi * ii * z))) * km_coeff
    (\q. if FST q = &0 then (W:int#int#int->complex) q else Cx(&0)) D t z) /
    Cx(Im z pow 2)) + integral modular_fundamental_domain (\z. (cexp(--(Cx(&2)
    * Cx pi * ii * z)) * km_coeff (\q. if FST q = &0 then
    (W:int#int#int->complex) q else Cx(&0)) D t z) / Cx(Im z pow 2))` THEN
  CONJ_TAC THENL
   [W(fun (asl,w) ->
      MP_TAC(PART_MATCH (rand o rand) INTEGRAL_ADD (rand w))) THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                 SUBSET_REFL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC INTEGRAL_EQ THEN
    REWRITE_TAC[complex_div] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    AP_TERM_TAC] THEN
  SIMP_TAC[GSYM MODULAR_FUNDAMENTAL_DOMAIN_ABOVE; REAL_LE_REFL] THEN
  SUBGOAL_THEN
   `modular_fundamental_domain =
    {z | z IN modular_fundamental_domain /\ Im z < &1} UNION
    {z | z IN modular_fundamental_domain /\ &1 <= Im z}`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
  THENL [REWRITE_TAC[GSYM REAL_NOT_LT] THEN SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_UNION THEN
  ASM_SIMP_TAC[LPR_MEASURABLE_BELOW; LPR_MEASURABLE_ABOVE] THEN
  SUBGOAL_THEN
   `{z | z IN modular_fundamental_domain /\ Im z < &1} INTER
    {z | z IN modular_fundamental_domain /\ &1 <= Im z} = {}`
   (fun th -> REWRITE_TAC[th; NEGLIGIBLE_EMPTY]) THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN SET_TAC[]);;

let LPR_POLE_LIMIT = prove
 (`!f C N (W:int#int#int->complex) D d l.
        f continuous_on upper_halfplane /\
        (!z. z IN modular_fundamental_domain
             ==> norm(f z - cexp(--(Cx(&2) * Cx pi * ii * z))) <= C) /\
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
        W(&0,&0,&0) = Cx(&0) /\ &0 <= D /\ &0 < d /\
        ((\v. integral {z | abs(Re z) <= &1 / &2 /\ &1 <= Im z}
               (\z. (cexp(--(Cx(&2) * Cx pi * ii * z)) *
                     km_coeff (\q. if FST q = &0 then W q else Cx(&0))
                              D (pi * v / d) z) /
                    Cx(Im z pow 2)))
         --> l) at_posinfinity
        ==> ((\v. integral modular_fundamental_domain
                   (\z. (f z * km_coeff W D (pi * v / d) z) /
                        Cx(Im z pow 2)))
             --> l) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LPR_POLE_GROWTH) THEN
  MP_TAC(GEN `v:real` (ISPECL
   [`f:complex->complex`; `C:real`; `N:num`; `W:int#int#int->complex`;
    `D:int`; `pi * v / d`] LPR_POLE_SPLIT)) THEN
  ASM_SIMP_TAC[REAL_LT_MUL_EQ; PI_POS; REAL_LT_RDIV_EQ; REAL_MUL_LZERO] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] LPOLE_LIM_TRANSFORM)) THEN
  SUBGOAL_THEN `l = Cx(&0) + Cx(&0) + Cx(&0) + l` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC LIM_ADD THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC LPR_LIMIT_LARGE_A THEN
    ASM_SMT_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN];
    MATCH_MP_TAC LPR_LIMIT_DEGENERATE THEN
    ASM_SMT_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
      CONTINUOUS_ON_SUB; LPR_POLE_CONTINUOUS];
    MATCH_MP_TAC LPR_LIMIT_DEGENERATE THEN
    MAP_EVERY EXISTS_TAC [`exp(&2 * pi)`; `N:num`] THEN
    ASM_REWRITE_TAC[LPR_MEASURABLE_BELOW; LPR_POLE_CONTINUOUS; LPR_NORM_POLE;
      IN_ELIM_THM; REAL_EXP_MONO_LE] THEN
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The coset of Gamma_0(32): the integrand is that of g = 1, and Zs - e(-z)  *)
(* is bounded on the standard fundamental domain.                            *)
(* ------------------------------------------------------------------------- *)

let LPR_INFINITY_REDUCE = prove
 (`!d0 r h D t g z.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        g IN congruence_subgroup_0 32 /\ z IN upper_halfplane
        ==> tyz_zeta_hat(fractional_linear g z) *
            km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t
                     (fractional_linear g z) =
            tyz_zeta_hat z *
            km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t z`,
  ASM_SIMP_TAC[LPR_7_MOD_8; TYZ_ZETA_HAT_INVARIANT; HTL_KM_COEFF_INVARIANT]);;

let HEEGNER_LIFT_INFINITY_LIMIT = prove
 (`!d0 r h n g.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ n <= &0 /\
        g IN congruence_subgroup_0 32
        ==> ((\v. integral modular_fundamental_domain
                    (\z. (tyz_zeta_hat(fractional_linear g z) *
                          km_coeff (\q. Cx(real_of_int(km_weight d0 r h q)))
                                   (--(&d0 * n)) (pi * v / (&32 * &d0))
                                   (fractional_linear g z)) /
                         Cx(Im z pow 2)))
             -->
             (if n = -- &d0
              then (if (h == r) (mod &64) then Cx(&1)
                    else if (h == --r) (mod &64) then --Cx(&1)
                    else Cx(&0)) *
                   vsum (0..d0 - 1)
                        (\x. Cx(real_of_int(jacobi(x,d0))) *
                             cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0)))
              else Cx(&0)))
            at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LPR_7_MOD_8) THEN
  MP_TAC(SPEC `&1 / &2` TYZ_ZETA_HAT_POLE_BOUND) THEN
  ANTS_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\v. integral modular_fundamental_domain
         (\z. (tyz_zeta_hat z *
               km_coeff (\q. Cx(real_of_int(km_weight d0 r h q)))
                        (--(&d0 * n)) (pi * v / (&32 * &d0)) z) /
              Cx(Im z pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `v:real` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_EQ THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LPR_INFINITY_REDUCE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBSET; MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    MATCH_MP_TAC LPR_POLE_LIMIT THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `64 * d0`] THEN
    ASM_SIMP_TAC[TYZ_ZETA_HAT_CONTINUOUS; LPR_DISC_POS; LPR_WEIGHT_SLICE;
                 MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF;
                 HEEGNER_LIFT_POLE_LIMIT]]);;

(* ------------------------------------------------------------------------- *)
(* The sum over a set of representatives of the right cosets of a subgroup:  *)
(* exactly one representative lies in the subgroup.                          *)
(* ------------------------------------------------------------------------- *)

let LPR_VSUM_REPRESENTATIVES = prove
 (`!G H (R:A->bool) (l:real^N).
        H subgroup_of G /\ R SUBSET group_carrier G /\
        (!g. g IN group_carrier G
             ==> ?!x. x IN R /\ g IN right_coset G H x)
        ==> vsum R (\x. if x IN H then l else vec 0) = l`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_id G:A`) THEN REWRITE_TAC[GROUP_ID] THEN
  SUBGOAL_THEN
   `!x:A. x IN R ==> (group_id G IN right_coset G H x <=> x IN H)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; IN_RIGHT_COSET; GROUP_ID;
     GROUP_MUL_LID; GROUP_INV; IN_SUBGROUP_INV; GROUP_INV_INV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
   `(?!x:A. P x) ==> ?x0. !x. P x <=> x = x0`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `x0:A`) THEN
  REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
  SUBGOAL_THEN `{x:A | x IN R /\ x IN H} = {x0}`
   (fun th -> REWRITE_TAC[th; VSUM_SING]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The limit of the coefficients of index n <= 0, and their value.           *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_LIFT_COEFF_LIMIT = prove
 (`!d0 r h n.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ n <= &0
        ==> ((\v. heegner_lift_coeff d0 r h n v) -->
             (if n = -- &d0
              then (if (h == r) (mod &64) then Cx(&1)
                    else if (h == --r) (mod &64) then --Cx(&1)
                    else Cx(&0)) *
                   vsum (0..d0 - 1)
                        (\x. Cx(real_of_int(jacobi(x,d0))) *
                             cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d0)))
              else Cx(&0)))
            at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `congruence_subgroup_0 32`
    MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
           FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(GEN `v:real` (SPEC_ALL HEEGNER_LIFT_COEFF_REPRESENTATIVES)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`modular_group`; `congruence_subgroup_0 32`; `R:int^2^2->bool`]
   (INST_TYPE [`:2`,`:N`] LPR_VSUM_REPRESENTATIVES)) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; COMPLEX_VEC_0] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM th]) THEN
  MATCH_MP_TAC LIM_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC HEEGNER_LIFT_INFINITY_LIMIT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HEEGNER_LIFT_CUSP_LIMIT THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[]]);;

let HEEGNER_LIFT_COEFF_PRINCIPAL = prove
 (`!d0 r h n v.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ n <= &0 /\ &0 < v
        ==> heegner_lift_coeff d0 r h n v =
            if n = -- &d0
            then if (h == r) (mod &64) then ii * Cx(sqrt(&d0))
                 else if (h == --r) (mod &64) then --(ii * Cx(sqrt(&d0)))
                 else Cx(&0)
            else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LPR_7_MOD_8) THEN
  MP_TAC(SPEC_ALL HEEGNER_LIFT_COEFF_LIMIT) THEN
  ASM_SIMP_TAC[QUADRATIC_GAUSS_SUM_VALUE] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(ISPEC `at_posinfinity` LIM_UNIQUE) THEN
    EXISTS_TAC `\u:real. heegner_lift_coeff d0 r h n u` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN CONJ_TAC THENL
     [ALL_TAC; MP_TAC th]) THENL
   [MATCH_MP_TAC LIM_EVENTUALLY THEN
    REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&1` THEN
    X_GEN_TAC `u:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
    MATCH_MP_TAC HEEGNER_LIFT_COEFF_CONSTANT THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    CONV_TAC COMPLEX_RING]);;
