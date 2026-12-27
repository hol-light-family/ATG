(* ========================================================================= *)
(* The three theta constants in terms of the theta series.                   *)
(*                                                                           *)
(* With th = jacobi_theta (Modular/theta.ml), th(z) = the sum over all       *)
(* integers n of exp(2 pi i n^2 z), Jacobi's theta constants are, in the     *)
(* variable v = 2 z,                                                         *)
(*                                                                           *)
(*   theta_2(v) = th(z / 4) - th(z)   (the terms of odd index of th(z / 4)), *)
(*   theta_3(v) = th(z),                                                     *)
(*   theta_4(v) = th(z + 1/2) = 2 th(4 z) - th(z).                           *)
(*                                                                           *)
(* No constants are defined for them: all statements are written with        *)
(* jacobi_theta, for z in the upper half-plane (&0 < Im z).                  *)
(*                                                                           *)
(* Shifts and conjugation:                                                   *)
(*   JACOBI_THETA_CNJ: th(-cnj z) = cnj(th z) (the q-coefficients are real). *)
(*   JACOBI_THETA_EIGHTH_SHIFT: th(z + 1/8) =                                *)
(*     th(4 z + 1/2) + exp(pi i / 4) (th(z) - th(4 z)).                      *)
(*   JACOBI_THETA_QUARTER_SHIFT: th(z + 1/4) =                               *)
(*     th(4 z) + i (th(z) - th(4 z)).                                        *)
(*                                                                           *)
(* The inversion v -> -1 / v, with the principal square root                 *)
(* r = csqrt(-2 i z) = sqrt(-i v) (JACOBI_THETA_INVERSION of                 *)
(* Modular/theta.ml is theta_3(-1 / v) = r theta_3(v)):                      *)
(*   JACOBI_THETA_INVERSION_HALF_SHIFT: th(-1 / (4 z) + 1/2) =               *)
(*     r (th(z / 4) - th(z)), that is, theta_4(-1 / v) = r theta_2(v).       *)
(*   JACOBI_THETA_INVERSION_ODD: th(-1 / (16 z)) - th(-1 / (4 z)) =          *)
(*     r th(z + 1/2), that is, theta_2(-1 / v) = r theta_4(v).               *)
(*                                                                           *)
(* The cusp:                                                                 *)
(*   LIM_JACOBI_THETA_ODD_DIV_NOME: (th(z) - th(4 z)) / q tends to 2 at      *)
(*     +i oo, q = nome (&1) z (th(z) - th(4 z) = 2 q + 2 q^9 + ...).         *)
(*                                                                           *)
(* Jacobi's identity and the forms of level one (E_4, E_6, Delta and eta are *)
(* taken at v = 2 z):                                                        *)
(*   JACOBI_THETA_QUARTIC: theta_3^4 = theta_2^4 + theta_4^4.                *)
(*   EISENSTEIN_E_4_JACOBI_THETA: 2 E_4 = theta_2^8 + theta_3^8 + theta_4^8. *)
(*   EISENSTEIN_E_6_JACOBI_THETA: 2 E_6 =                                    *)
(*     (theta_2^4 + theta_3^4) (theta_3^4 + theta_4^4)                       *)
(*     (theta_4^4 - theta_2^4).                                              *)
(*   MODULAR_DISCRIMINANT_JACOBI_THETA: 256 Delta =                          *)
(*     (theta_2 theta_3 theta_4)^8.                                          *)
(*   JACOBI_THETA_NONZERO, JACOBI_THETA_ODD_NONZERO: th(z) and               *)
(*     th(z) - th(4 z) have no zeros in the upper half-plane; so none of the *)
(*     three theta constants has one.                                        *)
(*   MODULAR_ETA_JACOBI_THETA: theta_2 theta_3 theta_4 = 2 eta^3.            *)
(*                                                                           *)
(* Method. The shift by 1/8 multiplies the term of index n by                *)
(* exp(2 pi i n^2 / 8), which is exp(pi i / 4) for odd n (n^2 = 1 mod 8),    *)
(* and the terms of even index n = 2 k are those of th at 4 z + 1/2 and at   *)
(* 4 z; this is a statement on families over the integers, on the pattern of *)
(* JACOBI_THETA_HALF_SHIFT. The two inversion formulas follow from           *)
(* JACOBI_THETA_INVERSION at z / 4, z and 4 z, and from                      *)
(* JACOBI_THETA_HALF_SHIFT. Hence the fourth powers a = theta_2^4,           *)
(* b = theta_3^4, c = theta_4^4 are permuted up to sign by the generators of *)
(* the modular group: v -> v + 1 maps (a,b,c) to (-a,c,b), and v -> -1 / v   *)
(* maps it to -v^2 (c,b,a) (THETA_CONSTANT_SHIFT,                            *)
(* THETA_CONSTANT_POW_4_SHIFT, THETA_CONSTANT_POW_4_INVERSION and            *)
(* JACOBI_THETA_POW_4_INVERSION). So (b - a - c)^2 and a^2 + b^2 + c^2 are   *)
(* modular forms of weight 4 and level one, and (a + b) (b + c) (c - a) is   *)
(* one of weight 6, with the limits 0, 2 and 2 at +i oo. A form of level one *)
(* and weight k < 12 is its constant term times E_k                          *)
(* (MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM of Modular/level_one.ml; here as   *)
(* THETA_CONSTANT_LEVEL_ONE, for functions of z = v / 2), which gives the    *)
(* three identities; and 1728 Delta = E_4^3 - E_6^2 gives the fourth, since  *)
(* with b = a + c                                                            *)
(*                                                                           *)
(*   4 (a^2 + a c + c^2)^3 - ((2 a + c) (a + 2 c) (c - a))^2 = 27 (a b c)^2. *)
(*                                                                           *)
(* Finally the quotient of theta_2 theta_3 theta_4 by 2 eta^3 is a           *)
(* continuous function whose eighth power is 1, hence a constant, and it     *)
(* tends to 1 at +i oo, because theta_2(v) / q^(1/8) tends to 2 and          *)
(* eta(v) / q^(1/24) to 1, where q = exp(2 pi i v)                           *)
(* (THETA_CONSTANT_LIM_DIV_NOME, LIM_MODULAR_ETA_DIV_NOME).                  *)
(*                                                                           *)
(* Sources: E. T. Whittaker and G. N. Watson, A Course of Modern Analysis,   *)
(* chapter XXI (the theta functions: Jacobi's identity, Jacobi's imaginary   *)
(* transformation, and theta_1' = theta_2 theta_3 theta_4, of which the      *)
(* product formula for eta^3 is a form); D. Mumford, Tata Lectures on Theta  *)
(* I, chapter I (the functional equation and Jacobi's identity); D. Zagier,  *)
(* Elliptic modular forms and their applications (in The 1-2-3 of Modular    *)
(* Forms), the section on Jacobi's theta series (identities between theta    *)
(* constants from the forms of level one).                                   *)
(* ========================================================================= *)

needs "Modular/theta.ml";;
needs "Modular/eta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Conjugation: the q-coefficients of the theta series are real.             *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA_CNJ = prove
 (`!z. &0 < Im z ==> jacobi_theta(--cnj z) = cnj(jacobi_theta z)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `jacobi_theta`;
    `\n. if n = 0 then Cx(&1)
         else if ?m. n = m EXP 2 then Cx(&2) else Cx(&0)`; `&0`]
   QSERIES_CNJ) THEN
  REWRITE_TAC[JACOBI_THETA_QSERIES] THEN
  DISCH_THEN(MP_TAC o SPEC `--cnj z`) THEN
  MP_TAC(SPEC `--cnj z` JACOBI_THETA_QSERIES) THEN
  ASM_REWRITE_TAC[IM_NEG; IM_CNJ; REAL_NEG_NEG; CNJ_NEG; CNJ_CNJ;
                  COMPLEX_NEG_NEG] THEN
  SUBGOAL_THEN
   `!n. cnj(if n = 0 then Cx(&1)
            else if ?m. n = m EXP 2 then Cx(&2) else Cx(&0)) =
        if n = 0 then Cx(&1)
        else if ?m. n = m EXP 2 then Cx(&2) else Cx(&0)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP SERIES_UNIQUE)]);;

(* ------------------------------------------------------------------------- *)
(* The theta series at z + 1/8 and at z + 1/4. The square of an odd integer  *)
(* is 1 modulo 8, so the shift by 1/8 multiplies the terms of odd index by   *)
(* exp(pi i / 4); the terms of even index 2 k are the terms of the theta     *)
(* series at 4 z + 1/2.                                                      *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA_EIGHTH_SHIFT = prove
 (`!z. &0 < Im z
       ==> jacobi_theta(z + Cx(&1 / &8)) =
           jacobi_theta(Cx(&4) * z + Cx(&1 / &2)) +
           cexp(ii * Cx(pi / &4)) *
           (jacobi_theta z - jacobi_theta(Cx(&4) * z))`,
  let lemma2 = prove
   (`!n:int. ~(?k. n = &2 * k) ==> ?m. n pow 2 = &8 * m + &1`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:int`; `&4:int`] INT_DIVISION) THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_NUM] THEN
    ABBREV_TAC `q = n div &4` THEN ABBREV_TAC `r = n rem &4` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `r:int = &0 \/ r = &1 \/ r = &2 \/ r = &3`
     (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)
    THENL
     [ASM_INT_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `&2 * q:int` o
        GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN ASM_INT_ARITH_TAC;
      EXISTS_TAC `&2 * q pow 2 + q:int` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_RING;
      FIRST_X_ASSUM(MP_TAC o SPEC `&2 * q + &1:int` o
        GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN ASM_INT_ARITH_TAC;
      EXISTS_TAC `&2 * q pow 2 + &3 * q + &1:int` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_RING])
  and lemma3 = prove
   (`!m z. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&8 * m + &1)) *
                (z + Cx(&1 / &8))) =
           cexp(ii * Cx(pi / &4)) *
           cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&8 * m + &1)) * z)`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `Cx(&2) * Cx pi * ii * Cx(real_of_int(&8 * m + &1)) *
      (z + Cx(&1 / &8)) =
      Cx(&2 * real_of_int m * pi) * ii +
      (ii * Cx(pi / &4) +
       Cx(&2) * Cx pi * ii * Cx(real_of_int(&8 * m + &1)) * z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_mul_th; int_add_th; int_of_num_th; CX_MUL; CX_ADD;
                  CX_DIV] THEN
      CONV_TAC COMPLEX_FIELD;
      SIMP_TAC[CEXP_ADD; CEXP_INTEGER_2PI; INTEGER_REAL_OF_INT;
        COMPLEX_MUL_LID]]) in
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a - e * c = b - e * d ==> a = b + e * (c - d)`) THEN
  MATCH_MP_TAC(ISPEC `(:int)` FAMILY_SUMS_UNIQUE) THEN
  EXISTS_TAC
   `\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 *
             (z + Cx(&1 / &8))) -
        cexp(ii * Cx(pi / &4)) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FAMILY_SUMS_SUB; FAMILY_SUMS_COMPLEX_LMUL;
                 FAMILY_SUMS_JACOBI_THETA; IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPECL
    [`(:int)`; `IMAGE (\k:int. &2 * k) (:int)`] FAMILY_SUMS_SUPERSET) o
    snd) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE; COMPLEX_VEC_0] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `n:int` THEN
    DISCH_THEN(X_CHOOSE_TAC `m:int` o MATCH_MP lemma2) THEN
    ASM_REWRITE_TAC[GSYM CX_POW; GSYM int_pow_th; lemma3; COMPLEX_SUB_REFL];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[FAMILY_SUMS_REINDEX; INT_ARITH `&2 * x:int = &2 * y <=> x = y`;
    o_DEF; JACOBI_THETA_TERM_EVEN; COMPLEX_RING `Cx(&4) * (z + Cx(&1 / &8)) =
    Cx(&4) * z + Cx(&4) * Cx(&1 / &8)`; GSYM CX_MUL] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC FAMILY_SUMS_SUB THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL] THEN
  ASM_SMT_TAC[FAMILY_SUMS_JACOBI_THETA; IM_ADD; IM_CX; IM_MUL_CX]);;

let THETA_CONSTANT_CEXP_POW = prove
 (`cexp(ii * Cx(pi / &4)) pow 2 = ii /\
   cexp(ii * Cx(pi / &4)) pow 4 = --Cx(&1)`,
  MATCH_MP_TAC(COMPLEX_RING
   `e pow 2 = ii /\ ii pow 2 = --Cx(&1)
    ==> e pow 2 = ii /\ e pow 4 = --Cx(&1)`) THEN
  REWRITE_TAC[COMPLEX_POW_II_2; GSYM CEXP_N] THEN
  SUBGOAL_THEN `Cx(&2) * ii * Cx(pi / &4) = ii * Cx(pi / &2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_PI2; SIN_PI2] THEN
    CONV_TAC COMPLEX_RING]);;

let JACOBI_THETA_QUARTER_SHIFT = prove
 (`!z. &0 < Im z
       ==> jacobi_theta(z + Cx(&1 / &4)) =
           jacobi_theta(Cx(&4) * z) +
           ii * (jacobi_theta z - jacobi_theta(Cx(&4) * z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `z + Cx(&1 / &8)` JACOBI_THETA_EIGHTH_SHIFT) THEN
  ASM_REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN
  ASM_SIMP_TAC[JACOBI_THETA_EIGHTH_SHIFT] THEN
  SUBGOAL_THEN
   `(z + Cx(&1 / &8)) + Cx(&1 / &8) = z + Cx(&1 / &4) /\
    Cx(&4) * (z + Cx(&1 / &8)) = Cx(&4) * z + Cx(&1 / &2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&4) * z + Cx(&1 / &2)) + Cx(&1 / &2) = Cx(&4) * z + Cx(&1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[JACOBI_THETA_PERIODIC] THEN
  MP_TAC(CONJUNCT1 THETA_CONSTANT_CEXP_POW) THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The inversion formula at z / 4 and at 4 z, where the principal square     *)
(* root changes by the factor 2 (the case x = 4 of CSQRT_MUL_LCX of          *)
(* Multivariate/cvectors.ml, a file that is not loaded here).                *)
(* ------------------------------------------------------------------------- *)

let THETA_CONSTANT_CSQRT = prove
 (`!w. csqrt(Cx(&4) * w) = Cx(&2) * csqrt w`,
  GEN_TAC THEN MATCH_MP_TAC CSQRT_UNIQUE THEN
  REWRITE_TAC[COMPLEX_POW_MUL; CSQRT; RE_MUL_CX; IM_MUL_CX] THEN
  CONJ_TAC THENL
   [CONV_TAC COMPLEX_RING;
    MP_TAC(SPEC `w:complex` CSQRT_PRINCIPAL) THEN REAL_ARITH_TAC]);;

let JACOBI_THETA_INVERSION_HALF_SHIFT = prove
 (`!z. &0 < Im z
       ==> jacobi_theta(--inv(Cx(&4) * z) + Cx(&1 / &2)) =
           csqrt(--(Cx(&2) * ii * z)) *
           (jacobi_theta(z / Cx(&4)) - jacobi_theta z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `--inv(Cx(&4) * z)` JACOBI_THETA_HALF_SHIFT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0; IM_MUL_CX] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `Cx(&4) * --inv(Cx(&4) * z) = --inv(Cx(&4) * z / Cx(&4))`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[JACOBI_THETA_INVERSION; IM_DIV_CX; REAL_LT_DIV;
               REAL_ARITH `&0 < &4`] THEN
  SUBGOAL_THEN
   `--(Cx(&2) * ii * z) = Cx(&4) * --(Cx(&2) * ii * z / Cx(&4))`
  SUBST1_TAC THENL
   [CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[THETA_CONSTANT_CSQRT] THEN CONV_TAC COMPLEX_RING]);;

let JACOBI_THETA_INVERSION_ODD = prove
 (`!z. &0 < Im z
       ==> jacobi_theta(--inv(Cx(&16) * z)) -
           jacobi_theta(--inv(Cx(&4) * z)) =
           csqrt(--(Cx(&2) * ii * z)) * jacobi_theta(z + Cx(&1 / &2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Cx(&16) * z = Cx(&4) * Cx(&4) * z` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[JACOBI_THETA_INVERSION; JACOBI_THETA_HALF_SHIFT; IM_MUL_CX;
               REAL_LT_MUL; REAL_ARITH `&0 < &4`] THEN
  SUBGOAL_THEN
   `--(Cx(&2) * ii * Cx(&4) * z) = Cx(&4) * --(Cx(&2) * ii * z)`
  SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING;
    REWRITE_TAC[THETA_CONSTANT_CSQRT] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The terms of odd index: th(z) - th(4 z) = 2 q + 2 q^9 + ..., from the     *)
(* q-series of the theta series.                                             *)
(* ------------------------------------------------------------------------- *)

let LIM_JACOBI_THETA_ODD_DIV_NOME = prove
 (`((\z. (jacobi_theta z - jacobi_theta(Cx(&4) * z)) / nome (&1) z)
    --> Cx(&2)) at_im_posinfinity`,
  MP_TAC(ISPECL
   [`&1`; `jacobi_theta`;
    `\n. if n = 0 then Cx(&1)
         else if ?m. n = m EXP 2 then Cx(&2) else Cx(&0)`; `&0`; `4`]
   QSERIES_NUM_DILATION) THEN
  REWRITE_TAC[JACOBI_THETA_QSERIES; ARITH_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `\z. jacobi_theta z - jacobi_theta(Cx(&4) * z)`;
    `\n. (if n = 0 then Cx(&1)
          else if ?m. n = m EXP 2 then Cx(&2) else Cx(&0)) -
         (if 4 divides n
          then if n DIV 4 = 0 then Cx(&1)
               else if ?m. n DIV 4 = m EXP 2 then Cx(&2) else Cx(&0)
          else Cx(&0))`; `&0`; `1`]
   QSERIES_DIV_NOME_POW) THEN
  REWRITE_TAC[COMPLEX_POW_1] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; SERIES_SUB; JACOBI_THETA_QSERIES];
      ASM_SMT_TAC[DIVIDES_0; COMPLEX_SUB_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ_ALT] QSERIES_LIMIT)) THEN
  ASM_SMT_TAC[DIVIDES_ONE; COMPLEX_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The theta series composed with a function into the upper half-plane:      *)
(* holomorphy, and the limit 1 where the imaginary part of the inner         *)
(* function tends to infinity.                                               *)
(* ------------------------------------------------------------------------- *)

let THETA_CONSTANT_HOLOMORPHIC_COMPOSE = prove
 (`!f s. f holomorphic_on s /\ (!z. z IN s ==> &0 < Im(f z))
         ==> (\z. jacobi_theta(f z)) holomorphic_on s`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_COMPOSE_GEN; o_DEF; HOLOMORPHIC_ON_JACOBI_THETA;
    IN_UPPER_HALFPLANE]);;

let THETA_CONSTANT_LIM_COMPOSE = prove
 (`!(net:A net) f.
        (!b. eventually (\x. b <= Im(f x)) net)
        ==> ((\x. jacobi_theta(f x)) --> Cx(&1)) net`,
  ASM_SIMP_TAC[LIM_AT_IM_POSINFINITY_COMPOSE; LIM_JACOBI_THETA]);;

(* ------------------------------------------------------------------------- *)
(* The three theta constants th(z / 4) - th(z), th(z), th(z + 1/2) as        *)
(* functions of z: they are holomorphic on the upper half-plane and tend to  *)
(* 0, 1, 1 at +i oo.                                                         *)
(* ------------------------------------------------------------------------- *)

let THETA_CONSTANT_HOLOMORPHIC = prove
 (`(\z. jacobi_theta(z / Cx(&4))) holomorphic_on upper_halfplane /\
   (\z. jacobi_theta(z + Cx(&1 / &2))) holomorphic_on upper_halfplane`,
  CONJ_TAC THEN MATCH_MP_TAC THETA_CONSTANT_HOLOMORPHIC_COMPOSE THEN
  SIMP_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_CX; REAL_ADD_RID;
    HOLOMORPHIC_ON_DIV; HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID;
    HOLOMORPHIC_ON_CONST; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REAL_ARITH_TAC);;

let THETA_CONSTANT_POW_4_HOLOMORPHIC = prove
 (`(\z. (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4) holomorphic_on
   upper_halfplane /\
   (\z. jacobi_theta z pow 4) holomorphic_on upper_halfplane /\
   (\z. jacobi_theta(z + Cx(&1 / &2)) pow 4) holomorphic_on upper_halfplane`,
  SIMP_TAC[HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_JACOBI_THETA;
    THETA_CONSTANT_HOLOMORPHIC]);;

let THETA_CONSTANT_LIM = prove
 (`((\z. jacobi_theta(z / Cx(&4)) - jacobi_theta z) --> Cx(&0))
   at_im_posinfinity /\
   ((\z. jacobi_theta(z + Cx(&1 / &2))) --> Cx(&1)) at_im_posinfinity`,
  CONJ_TAC THENL
   [SUBST1_TAC(SYM(SPEC `Cx(&1)` COMPLEX_SUB_REFL)) THEN
    MATCH_MP_TAC LIM_SUB THEN
    SIMP_TAC[LIM_JACOBI_THETA_DIV; REAL_ARITH `&0 < &4`; LIM_JACOBI_THETA];
    MATCH_MP_TAC THETA_CONSTANT_LIM_COMPOSE THEN
    ASM_SMT_TAC[EVENTUALLY_AT_IM_POSINFINITY; IM_ADD; IM_CX]]);;

let THETA_CONSTANT_POW_4_LIM = prove
 (`((\z. (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4) --> Cx(&0))
   at_im_posinfinity /\
   ((\z. jacobi_theta z pow 4) --> Cx(&1)) at_im_posinfinity /\
   ((\z. jacobi_theta(z + Cx(&1 / &2)) pow 4) --> Cx(&1)) at_im_posinfinity`,
  ASM_SMT_TAC[LIM_NULL_COMPLEX_POW; THETA_CONSTANT_LIM; LIM_COMPLEX_POW;
    COMPLEX_POW_ONE; LIM_JACOBI_THETA]);;

(* ------------------------------------------------------------------------- *)
(* The theta constants under the two generators z -> z + 1/2 and             *)
(* z -> -1 / (4 z), that is, v -> v + 1 and v -> -1 / v for v = 2 z. The     *)
(* shift: theta_2(v + 1) = exp(pi i / 4) theta_2(v) and theta_4(v + 1) =     *)
(* theta_3(v) (THETA_CONSTANT_SHIFT), while theta_3(v + 1) = theta_4(v)      *)
(* holds by the choice of the terms. The inversion is                        *)
(* JACOBI_THETA_INVERSION_ODD, JACOBI_THETA_INVERSION and                    *)
(* JACOBI_THETA_INVERSION_HALF_SHIFT. For the fourth powers no root of unity *)
(* and no square root is left; for the middle one, th(z)^4, the inversion is *)
(* JACOBI_THETA_POW_4_INVERSION.                                             *)
(* ------------------------------------------------------------------------- *)

let THETA_CONSTANT_SHIFT = prove
 (`!z. &0 < Im z
       ==> jacobi_theta((z + Cx(&1 / &2)) / Cx(&4)) -
           jacobi_theta(z + Cx(&1 / &2)) =
           cexp(ii * Cx(pi / &4)) *
           (jacobi_theta(z / Cx(&4)) - jacobi_theta z) /\
           jacobi_theta((z + Cx(&1 / &2)) + Cx(&1 / &2)) = jacobi_theta z`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `(z + Cx(&1 / &2)) / Cx(&4) = z / Cx(&4) + Cx(&1 / &8)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[JACOBI_THETA_EIGHTH_SHIFT; IM_DIV_CX; REAL_LT_DIV;
      REAL_ARITH `&0 < &4`; COMPLEX_FIELD `Cx(&4) * z / Cx(&4) = z`] THEN
    CONV_TAC COMPLEX_RING;
    SUBGOAL_THEN `(z + Cx(&1 / &2)) + Cx(&1 / &2) = z + Cx(&1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[JACOBI_THETA_PERIODIC]]]);;

let THETA_CONSTANT_POW_4_SHIFT = prove
 (`!z. &0 < Im z
       ==> (jacobi_theta((z + Cx(&1 / &2)) / Cx(&4)) -
            jacobi_theta(z + Cx(&1 / &2))) pow 4 =
           --((jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4) /\
           jacobi_theta((z + Cx(&1 / &2)) + Cx(&1 / &2)) = jacobi_theta z`,
  SIMP_TAC[THETA_CONSTANT_SHIFT; COMPLEX_POW_MUL;
           THETA_CONSTANT_CEXP_POW] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let THETA_CONSTANT_POW_4_INVERSION = prove
 (`!z. &0 < Im z
       ==> (jacobi_theta(--inv(Cx(&4) * z) / Cx(&4)) -
            jacobi_theta(--inv(Cx(&4) * z))) pow 4 =
           --(Cx(&4) * z pow 2) * jacobi_theta(z + Cx(&1 / &2)) pow 4 /\
           jacobi_theta(--inv(Cx(&4) * z) + Cx(&1 / &2)) pow 4 =
           --(Cx(&4) * z pow 2) *
           (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `--inv(Cx(&4) * z) / Cx(&4) = --inv(Cx(&16) * z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[complex_div; COMPLEX_INV_MUL; GSYM CX_INV; COMPLEX_MUL_LNEG;
      COMPLEX_NEG_EQ; COMPLEX_NEG_NEG; COMPLEX_RING `(a * z) * b = (a * b) *
      z`; GSYM CX_MUL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REFL_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[JACOBI_THETA_INVERSION_ODD;
               JACOBI_THETA_INVERSION_HALF_SHIFT] THEN
  MP_TAC(SPEC `--(Cx(&2) * ii * z)` CSQRT) THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A holomorphic function f on the upper half-plane with f(z + 1/2) = f(z),  *)
(* f(-1 / (4 z)) = (2 z)^k f(z) and a limit l at +i oo is l E_k(2 z), for    *)
(* k = 4, 6, 8, 10: the function f(v / 2) of v is a modular form of weight k *)
(* and level one with the constant term l.                                   *)
(* ------------------------------------------------------------------------- *)

let THETA_CONSTANT_LEVEL_ONE = prove
 (`!k f l.
        EVEN k /\ 4 <= k /\ k < 12 /\
        f holomorphic_on upper_halfplane /\
        (!z. &0 < Im z ==> f(z + Cx(&1 / &2)) = f z) /\
        (!z. &0 < Im z
             ==> f(--inv(Cx(&4) * z)) = (Cx(&2) * z) pow k * f z) /\
        (f --> l) at_im_posinfinity
        ==> !z. &0 < Im z ==> f z = l * eisenstein_e k (Cx(&2) * z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\z. (f:complex->complex)(z / Cx(&2))) --> l) at_im_posinfinity`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIM_AT_IM_POSINFINITY_COMPOSE THEN
    ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; IM_DIV_CX] THEN
    X_GEN_TAC `b:real` THEN
    EXISTS_TAC `&2 * b` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex)(z / Cx(&2))) IN
    modular_forms (&k) (group_carrier modular_group)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE_GENERATORS; COMPLEX_ZPOW_NUM;
                IN_UPPER_HALFPLANE] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\z. z / Cx(&2)`; `f:complex->complex`; `upper_halfplane`;
        `upper_halfplane`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; HOLOMORPHIC_ON_DIV;
        HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST; CX_INJ; REAL_OF_NUM_EQ;
        ARITH_EQ] THEN
      REAL_ARITH_TAC;
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z + Cx(&1)) / Cx(&2) = z / Cx(&2) + Cx(&1 / &2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
      ASM_SMT_TAC[IM_DIV_CX];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `--inv z / Cx(&2) = --inv(Cx(&4) * z / Cx(&2))`
      SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z / Cx(&2)`) THEN
      REWRITE_TAC[IM_DIV_CX] THEN ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_FIELD `Cx(&2) * z / Cx(&2) = z`];
      ASM_SIMP_TAC[LIM_IMP_EVENTUALLY_BOUNDED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. (f:complex->complex)(z / Cx(&2))) 0 = l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LIM_UNIQUE; TRIVIAL_LIMIT_AT_IM_POSINFINITY;
     MODULAR_FORMS_LIMIT; MODULAR_GROUP_GENERATORS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&k:int`; `eisenstein_e k`; `\z. (f:complex->complex)(z / Cx(&2))`]
   MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM) THEN
  ASM_SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E;
               INT_OF_NUM_LT; IN_UPPER_HALFPLANE] THEN
  DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&2) * z`) THEN
  ASM_SIMP_TAC[IM_MUL_CX; REAL_LT_MUL; REAL_ARITH `&0 < &2`;
    COMPLEX_FIELD `(Cx(&2) * z) / Cx(&2) = z`]);;

(* ------------------------------------------------------------------------- *)
(* Jacobi's identity, and E_4 and E_6 in terms of the theta constants.       *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA_QUARTIC = prove
 (`!z. &0 < Im z
       ==> jacobi_theta z pow 4 =
           (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4 +
           jacobi_theta(z + Cx(&1 / &2)) pow 4`,
  MP_TAC(ISPECL
   [`4`;
    `\z. (jacobi_theta z pow 4 -
          (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4 -
          jacobi_theta(z + Cx(&1 / &2)) pow 4) pow 2`;
    `Cx(&0)`] THETA_CONSTANT_LEVEL_ONE) THEN
  REWRITE_TAC[ARITH] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_POW;
               THETA_CONSTANT_POW_4_HOLOMORPHIC];
      ASM_SIMP_TAC[THETA_CONSTANT_POW_4_SHIFT] THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[THETA_CONSTANT_POW_4_INVERSION;
                   JACOBI_THETA_POW_4_INVERSION] THEN
      CONV_TAC COMPLEX_RING;
      SUBGOAL_THEN `Cx(&0) = (Cx(&1) - Cx(&0) - Cx(&1)) pow 2`
      SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      ASM_SIMP_TAC[LIM_COMPLEX_POW; LIM_SUB; THETA_CONSTANT_POW_4_LIM]];
    DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

let EISENSTEIN_E_4_JACOBI_THETA = prove
 (`!z. &0 < Im z
       ==> Cx(&2) * eisenstein_e 4 (Cx(&2) * z) =
           (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 8 +
           jacobi_theta z pow 8 +
           jacobi_theta(z + Cx(&1 / &2)) pow 8`,
  MP_TAC(ISPECL
   [`4`;
    `\z. ((jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4) pow 2 +
         (jacobi_theta z pow 4) pow 2 +
         (jacobi_theta(z + Cx(&1 / &2)) pow 4) pow 2`;
    `Cx(&2)`] THETA_CONSTANT_LEVEL_ONE) THEN
  REWRITE_TAC[ARITH] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_POW;
               THETA_CONSTANT_POW_4_HOLOMORPHIC];
      ASM_SIMP_TAC[THETA_CONSTANT_POW_4_SHIFT] THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[THETA_CONSTANT_POW_4_INVERSION;
                   JACOBI_THETA_POW_4_INVERSION] THEN
      CONV_TAC COMPLEX_RING;
      SUBGOAL_THEN
       `Cx(&2) = Cx(&0) pow 2 + Cx(&1) pow 2 + Cx(&1) pow 2`
      SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      ASM_SIMP_TAC[LIM_ADD; LIM_COMPLEX_POW; THETA_CONSTANT_POW_4_LIM]];
    DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

let EISENSTEIN_E_6_JACOBI_THETA = prove
 (`!z. &0 < Im z
       ==> Cx(&2) * eisenstein_e 6 (Cx(&2) * z) =
           ((jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4 +
            jacobi_theta z pow 4) *
           (jacobi_theta z pow 4 + jacobi_theta(z + Cx(&1 / &2)) pow 4) *
           (jacobi_theta(z + Cx(&1 / &2)) pow 4 -
            (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4)`,
  MP_TAC(ISPECL
   [`6`;
    `\z. ((jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4 +
          jacobi_theta z pow 4) *
         (jacobi_theta z pow 4 + jacobi_theta(z + Cx(&1 / &2)) pow 4) *
         (jacobi_theta(z + Cx(&1 / &2)) pow 4 -
          (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4)`;
    `Cx(&2)`] THETA_CONSTANT_LEVEL_ONE) THEN
  REWRITE_TAC[ARITH] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_MUL;
               THETA_CONSTANT_POW_4_HOLOMORPHIC];
      ASM_SIMP_TAC[THETA_CONSTANT_POW_4_SHIFT] THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[THETA_CONSTANT_POW_4_INVERSION;
                   JACOBI_THETA_POW_4_INVERSION] THEN
      CONV_TAC COMPLEX_RING;
      SUBGOAL_THEN
       `Cx(&2) =
        (Cx(&0) + Cx(&1)) * (Cx(&1) + Cx(&1)) * (Cx(&1) - Cx(&0))`
      SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      ASM_SIMP_TAC[LIM_COMPLEX_MUL; LIM_ADD; LIM_SUB;
                   THETA_CONSTANT_POW_4_LIM]];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant: 1728 Delta = E_4^3 - E_6^2, and with a + c = b the      *)
(* right-hand side is (27 / 4) (a b c)^2. Hence the theta constants have no  *)
(* zeros.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DISCRIMINANT_JACOBI_THETA = prove
 (`!z. &0 < Im z
       ==> Cx(&256) * modular_discriminant(Cx(&2) * z) =
           ((jacobi_theta(z / Cx(&4)) - jacobi_theta z) *
            jacobi_theta z *
            jacobi_theta(z + Cx(&1 / &2))) pow 8`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `Cx(&2) * z` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
  ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL;
               REAL_ARITH `&0 < &2`] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EISENSTEIN_E_4_JACOBI_THETA) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EISENSTEIN_E_6_JACOBI_THETA) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JACOBI_THETA_QUARTIC) THEN
  REWRITE_TAC[COMPLEX_RING `x pow 8 = (x pow 4) pow 2`; COMPLEX_POW_MUL] THEN
  SPEC_TAC(`(jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4`,
           `a:complex`) THEN
  CONV_TAC COMPLEX_RING);;

let JACOBI_THETA_NONZERO = prove
 (`!z. &0 < Im z ==> ~(jacobi_theta z = Cx(&0))`,
  ASM_SMT_TAC[MODULAR_DISCRIMINANT_JACOBI_THETA; COMPLEX_POW_ZERO;
    COMPLEX_ENTIRE;
    MODULAR_DISCRIMINANT_NONZERO; CX_INJ]);;

let JACOBI_THETA_ODD_NONZERO = prove
 (`!z. &0 < Im z ==> ~(jacobi_theta z = jacobi_theta(Cx(&4) * z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Cx(&4) * z` MODULAR_DISCRIMINANT_JACOBI_THETA) THEN
  ASM_SIMP_TAC[IM_MUL_CX; REAL_LT_MUL; REAL_ARITH `&0 < &4`;
    COMPLEX_FIELD `(Cx(&4) * z) / Cx(&4) = z`; COMPLEX_SUB_REFL;
    COMPLEX_MUL_LZERO; COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_ENTIRE;
    MODULAR_DISCRIMINANT_NONZERO; CX_INJ; REAL_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The product of the three theta constants is 2 eta(2 z)^3. The eighth      *)
(* powers of the two sides agree, by the formula for the discriminant, so    *)
(* their quotient is a continuous function on the upper half-plane with      *)
(* values in the eighth roots of unity, hence constant; and it tends to 1 at *)
(* +i oo, since theta_2 and eta^3 both begin with q^(1/8), q = exp(2 pi i v) *)
(* (here nome (&4) z).                                                       *)
(* ------------------------------------------------------------------------- *)

let THETA_CONSTANT_LIM_DIV_NOME = prove
 (`((\z. (jacobi_theta(z / Cx(&4)) - jacobi_theta z) / nome (&4) z)
    --> Cx(&2)) at_im_posinfinity`,
  MP_TAC(ISPECL
   [`at_im_posinfinity`;
    `\z. (jacobi_theta z - jacobi_theta(Cx(&4) * z)) / nome (&1) z`;
    `\z. z / Cx(&4)`; `Cx(&2)`] LIM_AT_IM_POSINFINITY_COMPOSE) THEN
  REWRITE_TAC[LIM_JACOBI_THETA_ODD_DIV_NOME; EVENTUALLY_AT_IM_POSINFINITY;
    IM_DIV_CX; COMPLEX_FIELD `Cx(&4) * z / Cx(&4) = z`; nome;
    COMPLEX_DIV_1] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `b:real` THEN EXISTS_TAC `&4 * b` THEN REAL_ARITH_TAC);;

let MODULAR_ETA_JACOBI_THETA = prove
 (`!z. &0 < Im z
       ==> (jacobi_theta(z / Cx(&4)) - jacobi_theta z) *
           jacobi_theta z *
           jacobi_theta(z + Cx(&1 / &2)) =
           Cx(&2) * modular_eta(Cx(&2) * z) pow 3`,
  ABBREV_TAC
   `p = \z. (jacobi_theta(z / Cx(&4)) - jacobi_theta z) *
            jacobi_theta z *
            jacobi_theta(z + Cx(&1 / &2))` THEN
  ABBREV_TAC `q = \z. Cx(&2) * modular_eta(Cx(&2) * z) pow 3` THEN
  SUBGOAL_THEN `!z. ~((q:complex->complex) z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; MODULAR_ETA_NONZERO; CX_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. &0 < Im z ==> ((p:complex->complex) z / q z) pow 8 = Cx(&1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_POW_DIV] THEN
    SUBGOAL_THEN `(p:complex->complex) z pow 8 = q z pow 8` SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["p"; "q"] THEN
      ASM_SIMP_TAC[GSYM MODULAR_DISCRIMINANT_JACOBI_THETA;
        GSYM MODULAR_ETA_POW_24] THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[COMPLEX_DIV_REFL; COMPLEX_POW_EQ_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. (p:complex->complex) z / q z`; `upper_halfplane`]
   CONTINUOUS_FINITE_RANGE_CONSTANT) THEN
  REWRITE_TAC[CONNECTED_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [EXPAND_TAC "p" THEN
        SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_SUB;
          HOLOMORPHIC_ON_JACOBI_THETA; THETA_CONSTANT_HOLOMORPHIC];
        EXPAND_TAC "q" THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
        MP_TAC(ISPECL
         [`\z. Cx(&2) * z`; `modular_eta`; `upper_halfplane`;
          `upper_halfplane`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        SIMP_TAC[HOLOMORPHIC_ON_MODULAR_ETA; IN_UPPER_HALFPLANE; IM_MUL_CX;
          HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID] THEN
        REAL_ARITH_TAC];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{w | w pow 8 = Cx(&1)}` THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_ROOTS_UNITY; ARITH_EQ; SUBSET;
                   FORALL_IN_IMAGE; IN_ELIM_THM; IN_UPPER_HALFPLANE]];
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:complex`)] THEN
  SUBGOAL_THEN `a = Cx(&1)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
    EXISTS_TAC `\z. (p:complex->complex) z / q z` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[LIM_EVENTUALLY; EVENTUALLY_AT_IM_POSINFINITY];
      ALL_TAC];
    ASM_MESON_TAC[COMPLEX_FIELD
     `~(q = Cx(&0)) /\ p / q = Cx(&1) ==> p = q`]] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\z. (((jacobi_theta(z / Cx(&4)) - jacobi_theta z) / nome (&4) z) *
         jacobi_theta z * jacobi_theta(z + Cx(&1 / &2))) /
        (Cx(&2) *
         (modular_eta(Cx(&2) * z) / nome (&24) (Cx(&2) * z)) pow 3)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["p"; "q"] THEN
    SUBGOAL_THEN `nome (&24) (Cx(&2) * z) pow 3 = nome (&4) z` MP_TAC THENL
     [REWRITE_TAC[NOME_POW; nome] THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MP_TAC(SPECL [`&4`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&1) = (Cx(&2) * Cx(&1) * Cx(&1)) / (Cx(&2) * Cx(&1) pow 3)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[LIM_COMPLEX_MUL; THETA_CONSTANT_LIM_DIV_NOME;
                 THETA_CONSTANT_LIM; LIM_JACOBI_THETA];
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
    MATCH_MP_TAC LIM_COMPLEX_POW THEN
    MP_TAC(ISPECL
     [`at_im_posinfinity`; `\z. modular_eta z / nome (&24) z`;
      `\z. Cx(&2) * z`; `Cx(&1)`] LIM_AT_IM_POSINFINITY_COMPOSE) THEN
    REWRITE_TAC[LIM_MODULAR_ETA_DIV_NOME; EVENTUALLY_AT_IM_POSINFINITY;
                IM_MUL_CX] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    CONV_TAC COMPLEX_FIELD]);;
