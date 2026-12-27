(* ========================================================================= *)
(* The theta coordinates of X_0(64): expansions at the cusp +i oo and a      *)
(* bound by the modular invariant.                                           *)
(*                                                                           *)
(* The functions s = fermat_s and t = fermat_t of Modular/fermat_theta.ml    *)
(* satisfy s^4 + t^4 = 1 and have no zeros on the upper half-plane. Below,   *)
(* q = nome (&1) z, theta = jacobi_theta, j = klein_j, and lambda stands for *)
(* s^4 (it is the modular function lambda at 8 z).                           *)
(*                                                                           *)
(* Main results:                                                             *)
(*   INTEGER_QSERIES_INV: let f(z) be the sum of a series a(0) + a(1) q +    *)
(*     ... in the nome of period h, with integers a(n) and a(0) = 1, on a    *)
(*     half-plane b < Im z where f has no zeros. Then 1 / f is the sum of    *)
(*     such a series there, with integers c(n), c(0) = 1, and the c(n) are   *)
(*     given by the recursion a(0) c(n) + ... + a(n) c(0) = 0 for n > 0.     *)
(*   FERMAT_S_UNIT_QSERIES, FERMAT_S_QSERIES: on the upper half-plane        *)
(*     s / (2 q) is the sum of a series in q with integer coefficients and   *)
(*     constant term 1, and s = 2 q + ... is the sum of a series with        *)
(*     integer coefficients.                                                 *)
(*   FERMAT_T_QSERIES: t = 1 - 4 q^4 + ... is the sum of a series in q with  *)
(*     integer coefficients and constant term 1.                             *)
(*   FERMAT_THETA_KLEIN_J_BOUND: the fourth powers of the norms of s, 1 / s, *)
(*     t and 1 / t at z are at most 26 + |j(8 z)|.                           *)
(*                                                                           *)
(* Method. The inverse: 1 / f is holomorphic on the half-plane, has the      *)
(* period h and tends to 1 at +i oo, so it is the sum of a series with       *)
(* complex coefficients (HOLOMORPHIC_PERIODIC_QSERIES). Its Cauchy product   *)
(* with the series of f is a series for the constant 1, so by the uniqueness *)
(* of the coefficients the recursion holds, and it shows by induction that   *)
(* the coefficients are integers.                                            *)
(*                                                                           *)
(* The expansions: theta(d z) = 1 + 2 q^d + ... has integer coefficients,    *)
(* which are even except for the constant term (FCSP_THETA_QSERIES). Hence   *)
(* (theta(z) - theta(4 z)) / (2 q) = 1 + ... has integer coefficients        *)
(* (FCSP_ODD_QSERIES), and s / (2 q) is its product with 1 / theta(4 z).     *)
(* Also t = 2 theta(16 z) / theta(4 z) - 1, where 1 / theta(4 z) =           *)
(* 1 - 2 q^4 + ... by the recursion (FCSP_INV_THETA_4_QSERIES).              *)
(*                                                                           *)
(* The bound: by KLEIN_J_FERMAT_S_POW_4 the number x = lambda(z) is a root   *)
(* of the sextic                                                             *)
(*                                                                           *)
(*   256 (1 - x + x^2)^3 = j(8 z) x^2 (1 - x)^2                              *)
(*                                                                           *)
(* which is carried to itself by x -> 1 - x and x -> 1 / x, so that 1 / x,   *)
(* 1 - x = t^4 and 1 / (1 - x) are roots too. A root of norm greater than 1  *)
(* satisfies x = 3 - 6 / x + 7 / x^2 - 6 / x^3 + 3 / x^4 - 1 / x^5 +         *)
(* (j / 256) (1 / x - 2 / x^2 + 1 / x^3), hence |x| <= 26 + |j|              *)
(* (FCSP_SEXTIC_BOUND).                                                      *)
(*                                                                           *)
(* Sources: L. V. Ahlfors, Complex Analysis, and K. Chandrasekharan,         *)
(* Elliptic Functions, for the modular function lambda, the six values       *)
(* lambda, 1 - lambda, 1 / lambda, ... and the relation between j and        *)
(* lambda.                                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 25 theorems of this file are kept.  *)

needs "Modular/fermat_level.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The inverse of a series in the nome with integer coefficients and         *)
(* constant term 1, on a half-plane where its sum has no zeros.              *)
(* ------------------------------------------------------------------------- *)

let INTEGER_QSERIES_INV = prove
 (`!h f a b.
        &0 < h /\ (!n. integer(a n)) /\ a 0 = &1 /\
        (!z. b < Im z
             ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)) /\
        (!z. b < Im z ==> ~(f z = Cx(&0)))
        ==> ?c. (!n. integer(c n)) /\ c 0 = &1 /\
                (!n. ~(n = 0) ==> sum (0..n) (\i. a i * c (n - i)) = &0) /\
                !z. b < Im z
                    ==> ((\n. Cx(c n) * nome h z pow n) sums inv(f z))
                        (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\z. inv((f:complex->complex) z)`; `b:real`]
    HOLOMORPHIC_PERIODIC_QSERIES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `\n. Cx((a:num->real) n)`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL
       [`h:real`; `f:complex->complex`; `\n. Cx((a:num->real) n)`; `b:real`]
       QSERIES_IMP_PERIODIC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN
      EXISTS_TAC `inv(Cx(&1))` THEN
      MATCH_MP_TAC LIM_COMPLEX_INV THEN
      REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      MP_TAC(ISPECL
       [`h:real`; `f:complex->complex`; `\n. Cx((a:num->real) n)`; `b:real`]
       QSERIES_LIMIT) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:num->complex`) THEN
  SUBGOAL_THEN
   `!n. vsum(0..n) (\i. Cx(a i) * (d:num->complex)(n - i)) =
        if n = 0 then Cx(&1) else Cx(&0)`
  (LABEL_TAC "prod") THENL
   [MP_TAC(ISPECL
     [`h:real`; `\z:complex. Cx(&1)`;
      `\n. vsum(0..n) (\i. Cx(a i) * (d:num->complex)(n - i))`;
      `\n. if n = 0 then Cx(&1) else Cx(&0)`; `b:real`; `b:real`]
     QSERIES_UNIQUE) THEN
    ASM_REWRITE_TAC[QSERIES_CONST; FUN_EQ_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`h:real`; `f:complex->complex`; `\z. inv((f:complex->complex) z)`;
      `\n. Cx((a:num->real) n)`; `d:num->complex`; `b:real`]
     QSERIES_MUL) THEN
    ASM_SMT_TAC[COMPLEX_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. integer(Re((d:num->complex) n)) /\ d n = Cx(Re(d n))`
  (STRIP_ASSUME_TAC o GSYM o REWRITE_RULE[FORALL_AND_THM]) THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(d:num->complex) n =
      Cx((if n = 0 then &1 else &0) -
         sum(1..n) (\i. a i * Re(d(n - i))))`
    SUBST1_TAC THENL
     [USE_THEN "prod" (MP_TAC o SPEC `n:num`) THEN
      SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN
      ASM_REWRITE_TAC[SUB_0; COMPLEX_MUL_LID; ADD_CLAUSES] THEN
      SUBGOAL_THEN
       `vsum(1..n) (\i. Cx(a i) * (d:num->complex)(n - i)) =
        Cx(sum(1..n) (\i. a i * Re(d(n - i))))`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[VSUM_CX; VSUM_EQ; IN_NUMSEG; CX_MUL];
        COND_CASES_TAC THEN REWRITE_TAC[CX_SUB] THEN
        CONV_TAC COMPLEX_RING];
      ASM_SMT_TAC[RE_CX; INTEGER_CLOSED; INTEGER_SUM; IN_NUMSEG]];
    ALL_TAC] THEN
  EXISTS_TAC `\n. Re((d:num->complex) n)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_SING_NUMSEG; COMPLEX_MUL_LID; RE_CX];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[GSYM CX_INJ; GSYM VSUM_CX; CX_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The theta series at d z: integer coefficients, 1 + 2 q^d + ..., all even  *)
(* beyond the constant term. Hence the series of the terms of odd index,     *)
(* theta(z) - theta(4 z), divided by 2 q, and the inverse of theta(4 z).     *)
(* ------------------------------------------------------------------------- *)

let FCSP_CX_COND = prove
 (`!p x y. Cx(if p then x else y) = if p then Cx x else Cx y`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let FCSP_THETA_QSERIES = prove
 (`!d. ~(d = 0)
       ==> ?a. (!n. integer(a n)) /\ a 0 = &1 /\ a d = &2 /\
               (!n. ~(n = 0) ==> integer(a n / &2)) /\
               (!n. ~(n = 0) /\ n < d ==> a n = &0) /\
               !z. &0 < Im z
                   ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                        jacobi_theta(Cx(&d) * z)) (from 0)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\n. if d divides n
        then if n DIV d = 0 then &1
             else if ?m. n DIV d = m EXP 2 then &2 else &0
        else &0` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REPEAT(COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED]);
    REWRITE_TAC[DIVIDES_0; DIV_0];
    ASM_SMT_TAC[DIVIDES_REFL; DIV_REFL];
    ASM_SMT_TAC[INTEGER_CLOSED; DIVIDES_LE];
    ASM_SMT_TAC[DIVIDES_LE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&1`; `jacobi_theta`;
      `\n. if n = 0 then Cx(&1)
           else if ?m. n = m EXP 2 then Cx(&2) else Cx(&0)`;
      `&0`; `d:num`] QSERIES_NUM_DILATION) THEN
    ASM_SIMP_TAC[JACOBI_THETA_QSERIES; real_div; REAL_MUL_LZERO;
      FCSP_CX_COND]]);;

let FCSP_ODD_QSERIES = prove
 (`?a. (!n. integer(a n)) /\ a 0 = &1 /\
       !z. &0 < Im z
           ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                (jacobi_theta z - jacobi_theta(Cx(&4) * z)) /
                (Cx(&2) * nome (&1) z)) (from 0)`,
  MP_TAC(SPEC `4` FCSP_THETA_QSERIES) THEN
  MP_TAC(SPEC `1` FCSP_THETA_QSERIES) THEN
  REWRITE_TAC[ARITH_EQ; COMPLEX_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n. ((u:num->real)(n + 1) - v(n + 1)) / &2` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[real_div; REAL_SUB_RDISTRIB; INTEGER_SUB];
    ASM_SMT_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&1`; `\z. jacobi_theta z - jacobi_theta(Cx(&4) * z)`;
      `\n. Cx((u:num->real) n - v n)`; `&0`; `1`] QSERIES_DIV_NOME_POW) THEN
    ASM_REWRITE_TAC[ARITH_RULE `n < 1 <=> n = 0`; FORALL_UNWIND_THM2;
      COMPLEX_SUB_REFL; CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_SUB THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC `z:complex`)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&2)` o MATCH_MP SERIES_COMPLEX_DIV) THEN
    REWRITE_TAC[CX_DIV; CX_SUB; complex_div; COMPLEX_POW_1;
                COMPLEX_INV_MUL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [ABS_TAC; ALL_TAC] THEN
    CONV_TAC COMPLEX_RING]);;

let FCSP_INV_THETA_4_QSERIES = prove
 (`?c. (!n. integer(c n)) /\
       c 0 = &1 /\ c 1 = &0 /\ c 2 = &0 /\ c 3 = &0 /\ c 4 = -- &2 /\
       !z. &0 < Im z
           ==> ((\n. Cx(c n) * nome (&1) z pow n) sums
                inv(jacobi_theta(Cx(&4) * z))) (from 0)`,
  MP_TAC(SPEC `4` FCSP_THETA_QSERIES) THEN REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`&1`; `\z. jacobi_theta(Cx(&4) * z)`; `v:num->real`; `&0`]
   INTEGER_QSERIES_INV) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[JACOBI_THETA_NONZERO; IM_MUL_CX];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rec") ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(v:num->real) 1 = &0 /\ v 2 = &0 /\ v 3 = &0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun t -> USE_THEN "rec" (MP_TAC o SPEC t))
   [`4`; `3`; `2`; `1`] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The expansions of s / (2 q), s and t.                                     *)
(* ------------------------------------------------------------------------- *)

let FERMAT_S_UNIT_QSERIES = prove
 (`?a. (!n. integer(a n)) /\ a 0 = &1 /\
       !z. &0 < Im z
           ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                fermat_s z / (Cx(&2) * nome (&1) z)) (from 0)`,
  X_CHOOSE_THEN `u:num->real` STRIP_ASSUME_TAC FCSP_ODD_QSERIES THEN
  X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC FCSP_INV_THETA_4_QSERIES THEN
  EXISTS_TAC `\n. sum(0..n) (\i. (u:num->real) i * c(n - i))` THEN
  ASM_SIMP_TAC[INTEGER_SUM; INTEGER_MUL; SUM_SING_NUMSEG; SUB_0] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`;
    `\z. (jacobi_theta z - jacobi_theta(Cx(&4) * z)) /
         (Cx(&2) * nome (&1) z)`;
    `\z. inv(jacobi_theta(Cx(&4) * z))`;
    `\n. Cx((u:num->real) n)`; `\n. Cx((c:num->real) n)`; `&0`]
   QSERIES_MUL) THEN
  ASM_REWRITE_TAC[REAL_LT_01; GSYM CX_MUL; VSUM_CX] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[fermat_s] THEN
  SUBGOAL_THEN `~(jacobi_theta(Cx(&4) * z) = Cx(&0))` MP_TAC THENL
   [ASM_SMT_TAC[JACOBI_THETA_NONZERO; IM_MUL_CX];
    MP_TAC(SPECL [`&1`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD]);;

let FERMAT_S_QSERIES = prove
 (`?a. (!n. integer(a n)) /\
       !z. &0 < Im z
           ==> ((\n. Cx(a n) * nome (&1) z pow n) sums fermat_s z) (from 0)`,
  MP_TAC(ISPECL
   [`&1`; `\z. Cx(&2) * nome (&1) z`;
    `\z. fermat_s z / (Cx(&2) * nome (&1) z)`; `&0`]
   INTEGER_QSERIES_MUL) THEN
  REWRITE_TAC[REAL_LT_01] THEN
  SUBGOAL_THEN
   `!z. (Cx(&2) * nome (&1) z) * fermat_s z / (Cx(&2) * nome (&1) z) =
        fermat_s z`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MP_TAC(SPECL [`&1`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN MATCH_MP_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGER_QSERIES_CMUL THEN REWRITE_TAC[INTEGER_CLOSED] THEN
    EXISTS_TAC `\n. if n = 1 then &1 else &0` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[INTEGER_CLOSED];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`&1`; `1`; `z:complex`] QSERIES_NOME_POW) THEN
      REWRITE_TAC[COMPLEX_POW_1; FCSP_CX_COND]];
    ASM_SMT_TAC[FERMAT_S_UNIT_QSERIES]]);;

let FERMAT_T_QSERIES = prove
 (`?a. (!n. integer(a n)) /\
       a 0 = &1 /\ a 1 = &0 /\ a 2 = &0 /\ a 3 = &0 /\ a 4 = -- &4 /\
       !z. &0 < Im z
           ==> ((\n. Cx(a n) * nome (&1) z pow n) sums fermat_t z) (from 0)`,
  MP_TAC(SPEC `16` FCSP_THETA_QSERIES) THEN REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->real` STRIP_ASSUME_TAC) THEN
  X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC FCSP_INV_THETA_4_QSERIES THEN
  EXISTS_TAC
   `\n. &2 * sum(0..n) (\i. (w:num->real) i * c(n - i)) -
        (if n = 0 then &1 else &0)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(w:num->real) 1 = &0 /\ w 2 = &0 /\ w 3 = &0 /\ w 4 = &0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC INTEGER_SUB THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGER_CLOSED; INTEGER_SUM];
      COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED]];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&1`; `Cx(&1)`; `z:complex`] QSERIES_CONST) THEN
  MP_TAC(ISPECL
   [`&1`; `\z. jacobi_theta(Cx(&16) * z)`;
    `\z. inv(jacobi_theta(Cx(&4) * z))`;
    `\n. Cx((w:num->real) n)`; `\n. Cx((c:num->real) n)`; `&0`]
   QSERIES_MUL) THEN
  ASM_REWRITE_TAC[REAL_LT_01; GSYM CX_MUL; VSUM_CX] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&2)` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP SERIES_SUB) THEN
  REWRITE_TAC[fermat_t; CX_SUB; CX_MUL; FCSP_CX_COND; complex_div] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ABS_TAC; ALL_TAC] THEN
  CONV_TAC COMPLEX_RING);;

let FCSP_SEXTIC_BOUND_LEMMA1 = prove
 (`!a b p q. norm(a:complex) <= p /\ norm(b:complex) <= q
             ==> norm(a + b) <= p + q`,
  CONV_TAC NORM_ARITH);;

let FCSP_SEXTIC_BOUND_LEMMA2 = prove
 (`!c m b. norm(m:complex) <= b ==> norm(c % m) <= abs c * b`,
  ASM_SMT_TAC[NORM_MUL; REAL_LE_LMUL]);;

let FCSP_SEXTIC_BOUND_LEMMA3 = prove
 (`!x j. ~(x = Cx(&0)) /\
         j * x pow 2 * (Cx(&1) - x) pow 2 =
         Cx(&256) * (Cx(&1) - x + x pow 2) pow 3
         ==> x = &3 % inv x pow 0 + -- &6 % inv x pow 1 +
                 &7 % inv x pow 2 + -- &6 % inv x pow 3 +
                 &3 % inv x pow 4 + -- &1 % inv x pow 5 +
                 inv(&256) % (j * inv x pow 1) +
                 --(&2 / &256) % (j * inv x pow 2) +
                 inv(&256) % (j * inv x pow 3)`,
  REWRITE_TAC[COMPLEX_CMUL; CX_NEG; CX_INV; CX_DIV] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The sextic 256 (1 - x + x^2)^3 = j x^2 (1 - x)^2: a bound for its roots,  *)
(* the same for 1 / x, 1 - x and 1 / (1 - x), which are roots too, and the   *)
(* bound for s, 1 / s, t and 1 / t by the modular invariant.                 *)
(* ------------------------------------------------------------------------- *)

let FCSP_SEXTIC_BOUND = prove
 (`!x j. j * x pow 2 * (Cx(&1) - x) pow 2 =
         Cx(&256) * (Cx(&1) - x + x pow 2) pow 3
         ==> norm x <= &26 + norm j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `norm(x:complex) <= &1` THENL
   [MP_TAC(ISPEC `j:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_0];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL FCSP_SEXTIC_BOUND_LEMMA3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!k. norm(inv x pow k) <= &1` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_INV] THEN
    ASM_SMT_TAC[REAL_POW_1_LE; REAL_LE_INV_EQ; REAL_INV_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. norm(j * inv x pow k) <= norm j` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= j /\
    x <= abs(&3) * &1 + abs(-- &6) * &1 + abs(&7) * &1 +
         abs(-- &6) * &1 + abs(&3) * &1 + abs(-- &1) * &1 +
         abs(inv(&256)) * j + abs(--(&2 / &256)) * j + abs(inv(&256)) * j
    ==> x <= &26 + j`) THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  REPEAT(MATCH_MP_TAC FCSP_SEXTIC_BOUND_LEMMA1 THEN CONJ_TAC) THEN
  MATCH_MP_TAC FCSP_SEXTIC_BOUND_LEMMA2 THEN ASM_REWRITE_TAC[]);;

let FCSP_SEXTIC_BOUNDS = prove
 (`!x j. ~(x = Cx(&0)) /\ ~(x = Cx(&1)) /\
         j * x pow 2 * (Cx(&1) - x) pow 2 =
         Cx(&256) * (Cx(&1) - x + x pow 2) pow 3
         ==> norm x <= &26 + norm j /\
             norm(inv x) <= &26 + norm j /\
             norm(Cx(&1) - x) <= &26 + norm j /\
             norm(inv(Cx(&1) - x)) <= &26 + norm j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FCSP_SEXTIC_BOUND THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD);;

let FERMAT_THETA_KLEIN_J_BOUND = prove
 (`!z. z IN upper_halfplane
       ==> norm(fermat_s z) pow 4 <= &26 + norm(klein_j(Cx(&8) * z)) /\
           norm(inv(fermat_s z)) pow 4 <= &26 + norm(klein_j(Cx(&8) * z)) /\
           norm(fermat_t z) pow 4 <= &26 + norm(klein_j(Cx(&8) * z)) /\
           norm(inv(fermat_t z)) pow 4 <= &26 + norm(klein_j(Cx(&8) * z))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FERMAT_THETA_QUARTIC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KLEIN_J_FERMAT_S_POW_4) THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_POW; COMPLEX_POW_INV] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP (COMPLEX_RING
   `s + t = Cx(&1) ==> t = Cx(&1) - s`)) THEN
  MATCH_MP_TAC FCSP_SEXTIC_BOUNDS THEN
  ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_POW_POW; ARITH] THEN
  UNDISCH_TAC `~(fermat_t z = Cx(&0))` THEN
  UNDISCH_TAC `fermat_s z pow 4 + fermat_t z pow 4 = Cx(&1)` THEN
  CONV_TAC COMPLEX_RING);;
