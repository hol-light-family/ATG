(* ========================================================================= *)
(* The Hecke operator T_3 on the newform of level 32, and the Hecke          *)
(* correspondence T_3 on the modular parametrization of the curve            *)
(* A: y^2 = x^3 + 4 x.                                                       *)
(*                                                                           *)
(* Let F = tyz_form = eta(4 z)^2 eta(8 z)^2 = sum a(n) q^n, q = exp(2 pi i   *)
(* z), be the newform of weight 2 and level 32 (Congruent/newform32.ml),     *)
(* u = tyz_eichler = - sum a(n) q^n / n the negative of its Eichler          *)
(* integral, and x032_point the modular parametrization of A by X_0(32)      *)
(* (Congruent/modparam.ml), which is the Weierstrass parametrization of A    *)
(* composed with u (Congruent/uniformization.ml). The curve A has complex    *)
(* multiplication by Z[i], in which 3 is inert: this is the reason why       *)
(* a(3) = 0 and why F, an eigenform, is annihilated by T_3. Here this is     *)
(* proved by a computation. The results:                                     *)
(*                                                                           *)
(*   TYZ_FORM_QCOEFFICIENT_SMALL: a(1) = 1, a(9) = -3, a(21) = 0.            *)
(*   TYZ_FORM_HECKE_ZERO: T_3 F = 0 on the upper half-plane, where T_3 is    *)
(*     hecke_operator_level 32 3 (&2) of Modular/hecke_level.ml.             *)
(*   TYZ_FORM_HECKE_3: a(3 m) = -3 a(m / 3) if 3 divides m, and a(3 m) = 0   *)
(*     otherwise.                                                            *)
(*   TYZ_EICHLER_HECKE_3: for z in the upper half-plane,                     *)
(*     u(3 z) + u(z / 3) + u((z + 1) / 3) + u((z + 2) / 3) = 0.              *)
(*   X032_HECKE_3: the four points x032_point(3 z), x032_point(z / 3),       *)
(*     x032_point((z + 1) / 3), x032_point((z + 2) / 3) of A add up to the   *)
(*     neutral element of A.                                                 *)
(*                                                                           *)
(* Method. F = q P(q^4)^2 P(q^8)^2 with Euler's function P, the product of   *)
(* the 1 - q^n (NF32_TYZ_FORM_NOME). P differs from its n-th partial product *)
(* by O(q^(n + 1)) (EULER_FUNCTION_PARTIAL_PRODUCT_BOUND of Modular/eta.ml), *)
(* so the coefficients of P up to q^n are those of the partial product       *)
(* (HK32_EULER_QCOEFFICIENT_PARTIAL); up to q^5 they are 1, -1, -1, 0, 0, 1. *)
(* Cauchy products express a(4 n + 1) by the coefficients of P up to the     *)
(* index n (HK32_TYZ_FORM_QCOEFFICIENT): the series of P(x)^2 P(x^2)^2       *)
(* begins with 1 - 2 x - 3 x^2 + 6 x^3 + 2 x^4 + 0 x^5.                      *)
(*                                                                           *)
(* The function T_3 F is a cusp form of weight 2 on Gamma_0(32) with the     *)
(* coefficients b(m) = a(3 m) + 3 a(m / 3), the second term only if 3        *)
(* divides m (HK32_HECKE_3_QCOEFFICIENT; HK32_QCOEFFICIENT_HECKE_PRIME for   *)
(* any form on Gamma_0(n) and any prime not dividing n). The index of        *)
(* Gamma_0(32) in the modular group is 48 (HK32_INDEX_PRIME_POWER: the index *)
(* of Gamma_0(p^k) is p^(k - 1) (p + 1)), so by Sturm's bound a modular form *)
(* of weight 2 on Gamma_0(32) is zero if its coefficients of index m <= 8    *)
(* are (HK32_STURM_32, from MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM of     *)
(* Modular/congruence_forms.ml). As a(n) = 0 unless n = 1 (mod 4), the only  *)
(* b(m) with m <= 8 that are not sums of such zeros are                      *)
(* b(3) = a(9) + 3 a(1) = 0 and b(7) = a(21) = 0. So T_3 F = 0 and all b(m)  *)
(* vanish.                                                                   *)
(*                                                                           *)
(* For any function f with a q-expansion sum c(n) q^n and any p > 0, the sum *)
(* of the Eichler integral of f at p z and at the points (z + b) / p, b < p, *)
(* is the sum over n >= 1 of (c(p n) + p c(n / p)) q^n / n, the second term  *)
(* only if p divides n (HK32_EICHLER_INTEGRAL_HECKE_QSERIES): the Eichler    *)
(* integral turns the Hecke correspondence into the Hecke operator of weight *)
(* 2. For F and p = 3 the coefficients are the b(n) / n = 0. Finally the     *)
(* Weierstrass parametrization is a homomorphism from the complex numbers    *)
(* onto the group of A (LATTICE_CURVE_EPIMORPHISM of                         *)
(* Elliptic/ecweierstrass.ml; HK32_LATTICE_CURVE_POINT_VSUM for finite       *)
(* sums), so the sum of the four points is the point with the parameter 0.   *)
(*                                                                           *)
(* Sources: J. Sturm, "On the congruence of modular forms"; F. Diamond and   *)
(* J. Shurman, "A First Course in Modular Forms" (the operators T_p on       *)
(* q-expansions, section 5.3); A. W. Knapp, "Elliptic Curves" (Hecke         *)
(* operators and the Eichler-Shimura theory of the modular parametrization); *)
(* Y. Martin and K. Ono, "Eta-quotients and elliptic curves" (the eta        *)
(* quotient of conductor 32).                                                *)
(* ========================================================================= *)

needs "Congruent/uniformization.ml";;
needs "Modular/hecke_level.ml";;
needs "Modular/congruence_forms.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Euler's function in the nome: its expansion, and its coefficients up to   *)
(* the index n, which are those of the n-th partial product.                 *)
(* ------------------------------------------------------------------------- *)

let HK32_EULER_QSERIES = prove
 (`!z. &0 < Im z
       ==> ((\n. qcoefficient (&1) (\z. euler_function(nome (&1) z)) n *
                 nome (&1) z pow n) sums
            euler_function(nome (&1) z)) (from 0)`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC
    EULER_FUNCTION_INTEGER_SERIES THEN
  MP_TAC(ISPECL
   [`&1`; `\z. euler_function(nome (&1) z)`; `\n. Cx((a:num->real) n)`;
    `&0`] QSERIES_QCOEFFICIENT) THEN
  ASM_SMT_TAC[NORM_NOME_LT_1]);;

let HK32_EULER_QCOEFFICIENT_PARTIAL = prove
 (`!n (a:num->complex).
        (!z. &0 < Im z
             ==> ((\k. a k * nome (&1) z pow k) sums
                  cproduct (1..n) (\k. Cx(&1) - nome (&1) z pow k)) (from 0))
        ==> !m. m <= n
                ==> qcoefficient (&1) (\z. euler_function(nome (&1) z)) m =
                    a m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`;
    `\z. euler_function(nome (&1) z) -
         cproduct (1..n) (\k. Cx(&1) - nome (&1) z pow k)`;
    `\k. qcoefficient (&1) (\z. euler_function(nome (&1) z)) k -
         (a:num->complex) k`;
    `&0`; `n + 1`] QSERIES_BOUNDED_DIV_NOME_POW) THEN
  REWRITE_TAC[REAL_LT_01; ARITH_RULE `m < n + 1 <=> m <= n`;
              COMPLEX_SUB_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; SERIES_SUB; HK32_EULER_QSERIES];
    EXISTS_TAC `&2 * exp(&1)` THEN
    MP_TAC(BETA_RULE(ISPECL
     [`&1`;
      `\q. norm((euler_function q -
                 cproduct (1..n) (\k. Cx(&1) - q pow k)) /
                q pow (n + 1)) <= &2 * exp(&1)`]
     EVENTUALLY_AT_IM_POSINFINITY_NOME)) THEN
    REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `&1 / &2` THEN
    ASM_SMT_TAC[dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_DIV; COMPLEX_NORM_POW;
      REAL_LE_LDIV_EQ; REAL_POW_LT; EULER_FUNCTION_PARTIAL_PRODUCT_BOUND]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of Euler's function up to q^5: the product of the        *)
(* 1 - q^k, k <= 5, is 1 - q - q^2 + q^5 + q^6 + q^7 - q^8 - q^9 - q^10 +    *)
(* q^13 + q^14 - q^15.                                                       *)
(* ------------------------------------------------------------------------- *)

let HK32_EULER_QCOEFFICIENT = prove
 (`qcoefficient (&1) (\z. euler_function(nome (&1) z)) 0 = Cx(&1) /\
   qcoefficient (&1) (\z. euler_function(nome (&1) z)) 1 = --Cx(&1) /\
   qcoefficient (&1) (\z. euler_function(nome (&1) z)) 2 = --Cx(&1) /\
   qcoefficient (&1) (\z. euler_function(nome (&1) z)) 3 = Cx(&0) /\
   qcoefficient (&1) (\z. euler_function(nome (&1) z)) 4 = Cx(&0) /\
   qcoefficient (&1) (\z. euler_function(nome (&1) z)) 5 = Cx(&1)`,
  let lemma = prove
   (`!f. cproduct (1..5) f = f 1 * f 2 * f 3 * f 4 * f 5`,
    GEN_TAC THEN
    REWRITE_TAC[num_CONV `5`; num_CONV `4`; num_CONV `3`; num_CONV `2`;
                num_CONV `1`; CPRODUCT_CLAUSES_NUMSEG] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LID]) in
  MP_TAC(ISPECL
   [`5`;
    `\k. (if k = 0 then Cx(&1) else Cx(&0)) -
         (if k = 1 then Cx(&1) else Cx(&0)) -
         (if k = 2 then Cx(&1) else Cx(&0)) +
         (if k = 5 then Cx(&1) else Cx(&0)) +
         (if k = 6 then Cx(&1) else Cx(&0)) +
         (if k = 7 then Cx(&1) else Cx(&0)) -
         (if k = 8 then Cx(&1) else Cx(&0)) -
         (if k = 9 then Cx(&1) else Cx(&0)) -
         (if k = 10 then Cx(&1) else Cx(&0)) +
         (if k = 13 then Cx(&1) else Cx(&0)) +
         (if k = 14 then Cx(&1) else Cx(&0)) -
         (if k = 15 then Cx(&1) else Cx(&0))`]
   HK32_EULER_QCOEFFICIENT_PARTIAL) THEN
  REWRITE_TAC[lemma] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[]
     `!l'. l' = l /\ ((f:num->complex) sums l') s ==> (f sums l) s`) THEN
    EXISTS_TAC
     `nome (&1) z pow 0 - nome (&1) z pow 1 - nome (&1) z pow 2 +
      nome (&1) z pow 5 + nome (&1) z pow 6 + nome (&1) z pow 7 -
      nome (&1) z pow 8 - nome (&1) z pow 9 - nome (&1) z pow 10 +
      nome (&1) z pow 13 + nome (&1) z pow 14 - nome (&1) z pow 15` THEN
    CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB; COMPLEX_SUB_RDISTRIB] THEN
    REPEAT((MATCH_MP_TAC SERIES_ADD ORELSE MATCH_MP_TAC SERIES_SUB) THEN
           CONJ_TAC) THEN
    REWRITE_TAC[QSERIES_NOME_POW];
    DISCH_THEN(fun th -> SIMP_TAC[th; ARITH]) THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the newform: with e(n) those of Euler's function P,   *)
(* a(4 n + 1) is the coefficient of x^n in P(x)^2 P(x^2)^2, written as a     *)
(* Cauchy product of Cauchy products. (The other coefficients vanish:        *)
(* TYZ_FORM_QCOEFFICIENT_MOD4.)                                              *)
(* ------------------------------------------------------------------------- *)

let HK32_TYZ_FORM_QCOEFFICIENT = prove
 (`!e. (!z. &0 < Im z
            ==> ((\n. e n * nome (&1) z pow n) sums
                 euler_function(nome (&1) z)) (from 0))
       ==> !n. qcoefficient (&1) tyz_form (4 * n + 1) =
               vsum (0..n)
                (\i. vsum (0..i) (\j. e j * e (i - j)) *
                     vsum (0..n - i)
                      (\j. (if 2 divides j then e (j DIV 2) else Cx(&0)) *
                           (if 2 divides n - i - j
                            then e ((n - i - j) DIV 2)
                            else Cx(&0))))`,
  GEN_TAC THEN DISCH_THEN(fun th0 ->
    let th1 = MATCH_MP QSERIES_MUL (CONJ REAL_LT_01 (CONJ th0 th0))
    and th2 = REWRITE_RULE[real_div; REAL_MUL_LZERO]
     (MATCH_MP QSERIES_NUM_DILATION (CONJ (ARITH_RULE `~(2 = 0)`) th0)) in
    let th3 = MATCH_MP QSERIES_MUL (CONJ REAL_LT_01 (CONJ th2 th2)) in
    let th4 = MATCH_MP QSERIES_MUL (CONJ REAL_LT_01 (CONJ th1 th3)) in
    MP_TAC(REWRITE_RULE[real_div; REAL_MUL_LZERO]
     (MATCH_MP QSERIES_NUM_DILATION
       (CONJ (ARITH_RULE `~(4 = 0)`) th4)))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) tyz_form =
    \n. if n = 0 then Cx(&0)
        else (\n. if 4 divides n
                  then vsum (0..n DIV 4)
                        (\i. vsum (0..i) (\j. e j * e (i - j)) *
                             vsum (0..n DIV 4 - i)
                              (\j. (if 2 divides j then e (j DIV 2)
                                    else Cx(&0)) *
                                   (if 2 divides n DIV 4 - i - j
                                    then e ((n DIV 4 - i - j) DIV 2)
                                    else Cx(&0))))
                  else Cx(&0)) (n - 1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `&0` THEN
    REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NF32_TYZ_FORM_NOME] THEN
    MATCH_MP_TAC NF32_QSERIES_NOME_MUL THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_RING `Cx(&2) * Cx(&4) * z = Cx(&8) * z`];
    ASM_SIMP_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB; DIV_MULT; DIVIDES_RMUL;
      DIVIDES_REFL]]);;

let TYZ_FORM_QCOEFFICIENT_SMALL = prove
 (`qcoefficient (&1) tyz_form 1 = Cx(&1) /\
   qcoefficient (&1) tyz_form 9 = --Cx(&3) /\
   qcoefficient (&1) tyz_form 21 = Cx(&0)`,
  MP_TAC(MATCH_MP HK32_TYZ_FORM_QCOEFFICIENT HK32_EULER_QSERIES) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `5` th)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  CONV_TAC(TOP_DEPTH_CONV
   (EXPAND_VSUM_CONV ORELSEC BETA_CONV ORELSEC NUM_RED_CONV ORELSEC
    DIVIDES_CONV)) THEN
  REWRITE_TAC[HK32_EULER_QCOEFFICIENT] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The index of Gamma_0(p^k) in the modular group is p^(k - 1) (p + 1); the  *)
(* index of Gamma_0(32) is 48.                                               *)
(* ------------------------------------------------------------------------- *)

let HK32_INDEX_PRIME_POWER = prove
 (`!p k. prime p /\ ~(k = 0)
         ==> group_cosets modular_group (congruence_subgroup_0 (p EXP k))
             HAS_SIZE (p EXP (k - 1) * (p + 1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPEC `p EXP k` INDEX_MODULAR_CONGRUENCE_SUBGROUP_0) THEN
  ASM_REWRITE_TAC[EXP_EQ_0; HAS_SIZE] THEN
  SUBGOAL_THEN `{q | prime q /\ q divides p EXP k} = {p}` SUBST1_TAC THENL
   [ASM_SMT_TAC[PRIME_DIVEXP;
     DIVIDES_PRIME_PRIME; DIVIDES_REXP];
    ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_SING] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  SUBGOAL_THEN `k = SUC(k - 1)` (fun th -> GEN_REWRITE_TAC
   (LAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `~(&p = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD]);;

let HK32_INDEX_32 = prove
 (`group_cosets modular_group (congruence_subgroup_0 32) HAS_SIZE 48`,
  MP_TAC(SPECL [`2`; `5`] HK32_INDEX_PRIME_POWER) THEN
  REWRITE_TAC[PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Sturm's bound in weight 2 and level 32: a modular form whose coefficients *)
(* of index m <= 8 = 2 * 48 / 12 vanish is zero.                             *)
(* ------------------------------------------------------------------------- *)

let HK32_STURM_32 = prove
 (`!f. f IN modular_forms (&2) (congruence_subgroup_0 32) /\
       (!m. m <= 8 ==> qcoefficient (&1) f m = Cx(&0))
       ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  ASM_SMT_TAC[MODULAR_FORMS_CONGRUENCE_SUBGROUP_0_STURM; HAS_SIZE;
    HK32_INDEX_32]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of T_p f for a form f on Gamma_0(n) and a prime p not    *)
(* dividing n: the diamond operator of p is the identity on such forms. For  *)
(* F and p = 3: T_3 F is a cusp form of weight 2 on Gamma_0(32) with the     *)
(* coefficients a(3 m) + 3 a(m / 3), the second term only if 3 divides m.    *)
(* ------------------------------------------------------------------------- *)

let HK32_QCOEFFICIENT_HECKE_PRIME = prove
 (`!n p k f l.
        prime p /\ coprime(p,n) /\
        f IN modular_forms k (congruence_subgroup_0 n)
        ==> qcoefficient (&1) (hecke_operator_level n p k f) l =
            qcoefficient (&1) f (p * l) +
            (if p divides l
             then complex_zpow (Cx(&p)) (k - &1) *
                  qcoefficient (&1) f (l DIV p)
             else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME) THEN
  ASM_SMT_TAC[MODULAR_FORMS_CONGRUENCE_SUBGROUPS_SUBSET;
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE; DIAMOND_OPERATOR_CONGRUENCE_SUBGROUP_0;
    IN_MODULAR_FORMS]);;

let HK32_HECKE_3_CUSP = prove
 (`hecke_operator_level 32 3 (&2) tyz_form IN
   cusp_forms (&2) (congruence_subgroup_0 32)`,
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS_CONGRUENCE_SUBGROUP_0 THEN
  REWRITE_TAC[TYZ_FORM_CUSP; ARITH_EQ]);;

let HK32_HECKE_3_QCOEFFICIENT = prove
 (`!m. qcoefficient (&1) (hecke_operator_level 32 3 (&2) tyz_form) m =
       qcoefficient (&1) tyz_form (3 * m) +
       (if 3 divides m
        then Cx(&3) * qcoefficient (&1) tyz_form (m DIV 3)
        else Cx(&0))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`32`; `3`; `&2:int`; `tyz_form`; `m:num`]
    HK32_QCOEFFICIENT_HECKE_PRIME) THEN
  SIMP_TAC[TYZ_FORM_CUSP; CUSP_FORMS_IMP_MODULAR_FORMS;
           PRIME_CONV `prime 3`; COPRIME_CONV `coprime(3,32)`] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_ZPOW_1]);;

(* ------------------------------------------------------------------------- *)
(* T_3 F = 0, by Sturm's bound: the coefficients of index m <= 8 vanish.     *)
(* Hence the relation between the coefficients of F.                         *)
(* ------------------------------------------------------------------------- *)

let TYZ_FORM_HECKE_ZERO = prove
 (`!z. z IN upper_halfplane
       ==> hecke_operator_level 32 3 (&2) tyz_form z = Cx(&0)`,
  let lemma = prove
   (`qcoefficient (&1) tyz_form 0 = Cx(&0) /\
     qcoefficient (&1) tyz_form 2 = Cx(&0) /\
     qcoefficient (&1) tyz_form 3 = Cx(&0) /\
     qcoefficient (&1) tyz_form 6 = Cx(&0) /\
     qcoefficient (&1) tyz_form 12 = Cx(&0) /\
     qcoefficient (&1) tyz_form 15 = Cx(&0) /\
     qcoefficient (&1) tyz_form 18 = Cx(&0) /\
     qcoefficient (&1) tyz_form 24 = Cx(&0)`,
    REPEAT CONJ_TAC THEN MATCH_MP_TAC TYZ_FORM_QCOEFFICIENT_MOD4 THEN
    REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV) in
  MATCH_MP_TAC HK32_STURM_32 THEN
  SIMP_TAC[ETA_AX; HK32_HECKE_3_CUSP; CUSP_FORMS_IMP_MODULAR_FORMS;
    ARITH_RULE `m <= 8 <=> m < 9`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[HK32_HECKE_3_QCOEFFICIENT] THEN
  CONV_TAC(DEPTH_CONV(DIVIDES_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[TYZ_FORM_QCOEFFICIENT_SMALL; lemma] THEN
  CONV_TAC COMPLEX_RING);;

let TYZ_FORM_HECKE_3 = prove
 (`!m. qcoefficient (&1) tyz_form (3 * m) =
       if 3 divides m
       then --(Cx(&3) * qcoefficient (&1) tyz_form (m DIV 3))
       else Cx(&0)`,
  GEN_TAC THEN MP_TAC(SPEC `m:num` HK32_HECKE_3_QCOEFFICIENT) THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (hecke_operator_level 32 3 (&2) tyz_form) =
    qcoefficient (&1) (\z. Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REWRITE_TAC[TYZ_FORM_HECKE_ZERO];
    SIMP_TAC[QCOEFFICIENT_CONST; REAL_LT_01; COND_ID] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The Eichler integral and the Hecke correspondence: if f is the sum of     *)
(* the c(n) q^n, then the sum of the Eichler integral of f at p z and at the *)
(* points (z + b) / p, b < p, is the sum of the                              *)
(* (c(p n) + p c(n / p)) q^n / n, n >= 1, the second term only if p divides  *)
(* n: the Eichler integral of the series that the Hecke operator T_p of      *)
(* weight 2 makes of the series of f.                                        *)
(* ------------------------------------------------------------------------- *)

let HK32_EICHLER_INTEGRAL_HECKE_QSERIES = prove
 (`!f (a:num->complex) p.
        ~(p = 0) /\
        (!z. &0 < Im z ==> ((\n. a n * nome (&1) z pow n) sums f z) (from 0))
        ==> !z. &0 < Im z
                ==> ((\n. (if n = 0 then Cx(&0)
                           else (a(p * n) +
                                 (if p divides n then Cx(&p) * a(n DIV p)
                                  else Cx(&0))) / Cx(&n)) *
                          nome (&1) z pow n) sums
                     (eichler_integral f (Cx(&p) * z) +
                      vsum {b | b < p}
                           (\b. eichler_integral f
                                  ((z + Cx(&b)) / Cx(&p)))))
                    (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EICHLER_INTEGRAL_QSERIES) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`1`; `p:num`; `eichler_integral f`;
    `\n. if n = 0 then Cx(&0) else (a:num->complex) n / Cx(&n)`;
    `z:complex`] QSERIES_HECKE_ROW) THEN
  ASM_REWRITE_TAC[ARITH_EQ; IN_UPPER_HALFPLANE; MULT_CLAUSES;
                  COMPLEX_MUL_LID] THEN
  MP_TAC(ISPECL
   [`&1`; `eichler_integral f`;
    `\n. if n = 0 then Cx(&0) else (a:num->complex) n / Cx(&n)`;
    `&0`; `p:num`] QSERIES_NUM_DILATION) THEN
  ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SERIES_ADD) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_0; DIV_0] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  ASM_CASES_TAC `p divides n` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    ASM_SIMP_TAC[DIV_MULT; GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    SUBGOAL_THEN `~(Cx(&k) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    SUBGOAL_THEN `~(Cx(&n) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke relation at 3 for the uniformizing parameter.                   *)
(* ------------------------------------------------------------------------- *)

let HK32_TYZ_FORM_QSERIES = prove
 (`!z. &0 < Im z
       ==> ((\n. qcoefficient (&1) tyz_form n * nome (&1) z pow n) sums
            tyz_form z) (from 0)`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TYZ_FORM_QSERIES THEN
  MATCH_MP_TAC QSERIES_QCOEFFICIENT THEN
  EXISTS_TAC `\n. Cx((a:num->real) n)` THEN ASM_REWRITE_TAC[REAL_LT_01]);;

let TYZ_EICHLER_HECKE_3 = prove
 (`!z. z IN upper_halfplane
       ==> tyz_eichler(Cx(&3) * z) +
           vsum (0..2) (\i. tyz_eichler((z + Cx(&i)) / Cx(&3))) = Cx(&0)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`tyz_form`; `qcoefficient (&1) tyz_form`; `3`]
    HK32_EICHLER_INTEGRAL_HECKE_QSERIES) THEN
  REWRITE_TAC[ARITH_EQ; HK32_TYZ_FORM_QSERIES] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[TYZ_FORM_HECKE_3; MESON[COMPLEX_ADD_LINV;
    COMPLEX_ADD_LID] `(if p then --x else Cx(&0)) + (if p then x else Cx(&0)) =
    Cx(&0)`; complex_div; COMPLEX_MUL_LZERO; COND_ID] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  DISCH_THEN(MP_TAC o SPEC `vec 0:complex` o
    MATCH_MP(REWRITE_RULE[IMP_CONJ] SERIES_UNIQUE)) THEN
  REWRITE_TAC[SERIES_0; COMPLEX_VEC_0] THEN
  SUBGOAL_THEN `{b | b < 3} = 0..2` SUBST1_TAC THENL
   [REWRITE_TAC[NUMSEG_LT; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[tyz_eichler; VSUM_NEG; GSYM COMPLEX_NEG_ADD] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_NEG_0]);;

(* ------------------------------------------------------------------------- *)
(* The Weierstrass parametrization of the curve of a lattice takes finite    *)
(* sums of parameters to sums of points. Hence the Hecke relation at 3 for   *)
(* the modular parametrization of A.                                         *)
(* ------------------------------------------------------------------------- *)

let HK32_LATTICE_CURVE_POINT_VSUM = prove
 (`!(w1:complex) (w2:complex) (s:K->bool) (f:K->complex).
        lattice_basis w1 w2 /\ FINITE s
        ==> lattice_curve_point w1 w2 (vsum s f) =
            group_sum (ec_group(lattice_curve w1 w2)) s
                      (\i. lattice_curve_point w1 w2 (f i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_additive_group complex_ring`; `ec_group(lattice_curve w1 w2)`;
    `lattice_curve_point w1 w2`; `s:K->bool`; `f:K->complex`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; COMPLEX_RING_SUM;
    FINITE_RESTRICT; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV; o_DEF;
    GROUP_EPIMORPHISM_IMP_HOMOMORPHISM; LATTICE_CURVE_EPIMORPHISM]);;

let X032_HECKE_3 = prove
 (`!z. z IN upper_halfplane
       ==> ec_add curve_a32 (x032_point(Cx(&3) * z))
             (group_sum (ec_group curve_a32) (0..2)
                (\i. x032_point((z + Cx(&i)) / Cx(&3)))) = NONE`,
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `Cx(&3) * z IN upper_halfplane /\
    !i. (z + Cx(&i)) / Cx(&3) IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; IM_DIV_CX; IM_ADD; IM_CX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[X032_UNIFORMIZATION] THEN
  ASM_SMT_TAC[HK32_LATTICE_CURVE_POINT_VSUM; A32_LATTICE; FINITE_NUMSEG;
    LATTICE_CURVE_POINT_ADD; TYZ_EICHLER_HECKE_3; ECW_POINT_EQ_NONE;
    PERIOD_LATTICE_0]);;
