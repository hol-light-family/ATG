(* ========================================================================= *)
(* The quotients of discriminants at the neighbours of a point of the upper  *)
(* half-plane are integral over Z[1/(p-1)!][j].                              *)
(*                                                                           *)
(* Let p be a prime and z a point of the upper half-plane. The p + 1         *)
(* neighbours of z are the points p z and (z + i) / p, i < p: the lattices   *)
(* Z p z + Z and Z (z + i) + Z p are the sublattices of index p of Z z + Z   *)
(* (LATTICE_SUBLATTICES_PRIME of Modular/lattice_pairs.ml). With Delta =     *)
(* modular_discriminant and j = klein_j put                                  *)
(*                                                                           *)
(*   y_oo = Delta(z) / Delta(p z),                                           *)
(*   y_i = p^12 Delta(z) / Delta((z + i) / p),                               *)
(*   Phi_oo = p^12 Delta(p z) / Delta(z),                                    *)
(*   Phi_i = Delta((z + i) / p) / Delta(z)            (i < p),               *)
(*                                                                           *)
(* so that y_k Phi_k = p^12 for each of the p + 1 indices k. The y_k are the *)
(* quotients Delta(L) / Delta(L2) for the sublattices L2 of index p of a     *)
(* lattice L = a (Z z + Z) (LATTICE_DELTA_SUBLATTICE_TAU of                  *)
(* Modular/lattice_functions.ml), and their sum is hasse_trace p 1 of        *)
(* Modular/hasse_trace.ml. A ring is here a set r of complex numbers that is *)
(* closed under addition and multiplication and contains the integers,       *)
(*                                                                           *)
(*   (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\                *)
(*   (!n. integer n ==> Cx n IN r),                                          *)
(*                                                                           *)
(* and it is integrally closed in the complex numbers if every complex root  *)
(* of a monic polynomial with coefficients in r lies in r.                   *)
(*                                                                           *)
(*   MODULAR_FORMS_LEVEL_ONE_INTEGER_VALUE: for a modular form f of level    *)
(*     one and weight 12 m with integer coefficients, f / Delta^m is a       *)
(*     polynomial in j with integer coefficients: its value at z lies in     *)
(*     every ring that contains j(z);                                        *)
(*   DISCRIMINANT_QUOTIENT_POWER_SUM: for m > 0 the sum of the m-th powers   *)
(*     of the p + 1 numbers Phi_k lies in every ring that contains j(z);     *)
(*   HASSE_TRACE_ONE_VALUE: so does the sum hasse_trace p 1 of the p + 1     *)
(*     numbers y_k;                                                          *)
(*   MONIC_ROOTS_OF_POWER_SUMS: Newton's identities in the form needed here: *)
(*     the polynomial with the roots x_i, i in a finite set s of n indices,  *)
(*     has its coefficients in a ring that contains the power sums of the    *)
(*     x_i with the exponents 1, ..., n - 2, the numbers 1 / k for           *)
(*     0 < k <= n - 2, the product of the x_i and the sum of the products of *)
(*     all but one of them;                                                  *)
(*   DISCRIMINANT_QUOTIENTS_INTEGRAL: the numbers y_k and Phi_k lie in every *)
(*     ring that is integrally closed in the complex numbers and contains    *)
(*     j(z) and the numbers 1 / k, 0 < k < p. (Also for p = 2.)              *)
(*                                                                           *)
(* Method. A form of level one and weight 12 m with integer coefficients is  *)
(* a combination with integer coefficients of the monomials E_4^a E_6^b      *)
(* Delta^n with 4 a + 6 b + 12 n = 12 m                                      *)
(* (MODULAR_FORMS_LEVEL_ONE_INTEGER_MONOMIALS of Modular/integral_forms.ml); *)
(* then a = 3 a', b = 2 b', a' + b' + n = m, and the monomial divided by     *)
(* Delta^m is j^a' (j - 1728)^b', because j = E_4^3 / Delta and              *)
(* j - 1728 = E_6^2 / Delta (KLEIN_J_SUB_1728 of Modular/valence.ml). The    *)
(* sum of the m-th powers of the Phi_k is p T_p(Delta^m) / Delta^m with the  *)
(* Hecke operator T_p of weight 12 m (HECKE_OPERATOR_EXPLICIT of             *)
(* Modular/hecke.ml), and T_p(Delta^m) is a form of level one with integer   *)
(* coefficients for m > 0 (INTEGER_QCOEFFICIENT_HECKE_OPERATOR). The sum Y   *)
(* of the y_k is invariant under the modular group                           *)
(* (HASSE_TRACE_INVARIANT), and q^(p-1) Y is a series in q = exp(2 pi i z)   *)
(* with integer coefficients (HASSE_TRACE_QSERIES); as Delta / q is such a   *)
(* series too, Delta^(p-1) Y is a form of level one and weight 12 (p - 1)    *)
(* with integer coefficients. Now let c_0, ..., c_(p+1) be the coefficients  *)
(* of the product of the t - Phi_k. Then c_(p+1) = 1; c_0 is, up to the      *)
(* sign, the product of the Phi_k, which is (-1)^(p-1) p^12                  *)
(* (MODULAR_DISCRIMINANT_SUBLATTICES of Modular/lattice_functions.ml); c_1   *)
(* is, up to the sign, the sum of the products of all Phi_k but one, that    *)
(* is, the sum of the (-1)^(p-1) y_k; and for 2 <= n <= p Newton's identity  *)
(* (p + 1 - n) c_n = - sum_(k > n) c_k P_(k-n) (NEWTON_IDENTITIES of         *)
(* Baker/algebraic.ml) gives c_n from the power sums P_1, ..., P_(p-1) of    *)
(* the Phi_k and the numbers 1 / 1, ..., 1 / (p - 1). So each Phi_k is a     *)
(* root of a monic polynomial with coefficients in the ring, and y_k is      *)
(* (-1)^(p-1) times the product of the other Phi_l.                          *)
(*                                                                           *)
(* Sources: H. Hasse, Neue Begruendung der komplexen Multiplikation I,       *)
(* J. reine angew. Math. 157 (1927), section 3: the functions                *)
(* phi_M = m^12 Delta(M(w1,w2)) / Delta(w1,w2) and Satz 9, by which the      *)
(* polynomial with the roots phi_M (the multiplier equation of Delta) has    *)
(* its coefficients in Z[j]; the weaker statement proved here, with the      *)
(* denominators 1, ..., p - 1, needs only the power sums of the roots.       *)
(* S. Lang, Elliptic Functions, the chapter on the function                  *)
(* Delta(alpha tau) / Delta(tau); J.-P. Serre, A Course in Arithmetic,       *)
(* chapter VII (the forms of level one and the Hecke operators T_p).         *)
(* ========================================================================= *)

needs "Modular/hasse_trace.ml";;
needs "Modular/integral_forms.ml";;
needs "Modular/valence.ml";;
needs "Modular/lattice_functions.ml";;
needs "Baker/algebraic.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Rings of complex numbers. A set r of complex numbers that is closed under *)
(* addition and multiplication and contains the integers is closed under     *)
(* negation, subtraction, powers, finite sums and finite products.           *)
(* ------------------------------------------------------------------------- *)

let DQUOT_RING_NEG = prove
 (`!(r:complex->bool) x.
        (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        x IN r
        ==> --x IN r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--x = Cx(-- &1) * x` SUBST1_TAC THENL
   [REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[INTEGER_CLOSED]]);;

let DQUOT_RING_SUB = prove
 (`!(r:complex->bool) x y.
        (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        x IN r /\ y IN r
        ==> x - y IN r`,
  ASM_SMT_TAC[complex_sub; DQUOT_RING_NEG]);;

let DQUOT_RING_POW = prove
 (`!(r:complex->bool) x n.
        (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        x IN r
        ==> x pow n IN r`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow; INTEGER_CLOSED]);;

let DQUOT_RING_VSUM = prove
 (`!(r:complex->bool) (f:A->complex) s.
        (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        FINITE s /\ (!i. i IN s ==> f i IN r)
        ==> vsum s f IN r`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; INTEGER_CLOSED;
               FORALL_IN_INSERT]);;

let DQUOT_RING_CPRODUCT = prove
 (`!(r:complex->bool) (f:A->complex) s.
        (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        FINITE s /\ (!i. i IN s ==> f i IN r)
        ==> cproduct s f IN r`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; INTEGER_CLOSED; FORALL_IN_INSERT]);;

(* ------------------------------------------------------------------------- *)
(* A form f of level one and weight 12 m with integer coefficients is a      *)
(* combination with integer coefficients of the monomials E_4^a E_6^b        *)
(* Delta^n with 4 a + 6 b + 12 n = 12 m. For such a triple a = 3 a' and      *)
(* b = 2 b' with a' + b' + n = m, and the monomial divided by Delta^m is     *)
(* j^a' (j - 1728)^b', since j = E_4^3 / Delta and j - 1728 = E_6^2 / Delta. *)
(* So f / Delta^m is a polynomial in j with integer coefficients, and its    *)
(* value at z lies in every ring that contains j(z).                         *)
(* ------------------------------------------------------------------------- *)

let DQUOT_DIVIDES_LEMMA = prove
 (`!d a x y. (d + 1) * a + d * x = d * y ==> d divides a`,
  CONV_TAC NUMBER_RULE);;

let DQUOT_MONOMIAL = prove
 (`!a b n z.
        z IN upper_halfplane
        ==> eisenstein_e 4 z pow (3 * a) * eisenstein_e 6 z pow (2 * b) *
            modular_discriminant z pow n *
            inv(modular_discriminant z pow (a + b + n)) =
            klein_j z pow a * (klein_j z - Cx(&1728)) pow b`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[KLEIN_J_SUB_1728; klein_j;
    COMPLEX_POW_DIV; COMPLEX_POW_ADD; GSYM COMPLEX_POW_POW] THEN
  SUBGOAL_THEN
   `~(modular_discriminant z pow a = Cx(&0)) /\
    ~(modular_discriminant z pow b = Cx(&0)) /\
    ~(modular_discriminant z pow n = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO];
    CONV_TAC COMPLEX_FIELD]);;

let MODULAR_FORMS_LEVEL_ONE_INTEGER_VALUE = prove
 (`!m f (r:complex->bool) z.
        f IN modular_forms (&(12 * m)) (group_carrier modular_group) /\
        (!n. ?x. integer x /\ qcoefficient (&1) f n = Cx x) /\
        z IN upper_halfplane /\
        (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        klein_j z IN r
        ==> f z / modular_discriminant z pow m IN r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`12 * m`; `f:complex->complex`]
    MODULAR_FORMS_LEVEL_ONE_INTEGER_MONOMIALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->num->real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN SIMP_TAC[complex_div; GSYM VSUM_COMPLEX_RMUL;
    FINITE_ISOBARIC_EXPONENTS_4_6_12] THEN
  MATCH_MP_TAC DQUOT_RING_VSUM THEN
  ASM_REWRITE_TAC[FINITE_ISOBARIC_EXPONENTS_4_6_12; FORALL_PAIR_THM;
                  IN_ELIM_TRIPLE_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `n:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `3 divides a /\ 2 divides b` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DQUOT_DIVIDES_LEMMA THENL
     [MAP_EVERY EXISTS_TAC [`2 * b + 4 * n`; `4 * m`];
      MAP_EVERY EXISTS_TAC [`a + 3 * n`; `3 * m`]] THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a':num` SUBST_ALL_TAC)
   (X_CHOOSE_THEN `b':num` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `m:num = a' + b' + n` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM COMPLEX_MUL_ASSOC; DQUOT_MONOMIAL] THEN
  SUBGOAL_THEN
   `klein_j z pow a' IN r /\ (klein_j z - Cx(&1728)) pow b' IN r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DQUOT_RING_POW; DQUOT_RING_SUB; INTEGER_CLOSED];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator T_p of level one for a prime p:                        *)
(*   (T_p f)(z) = (1/p) sum_(i < p) f((z + i)/p) + p^(k-1) f(p z).           *)
(* ------------------------------------------------------------------------- *)

let DQUOT_HECKE_OPERATOR_PRIME = prove
 (`!p k f z.
        prime p
        ==> hecke_operator p k f z =
            vsum (0..p-1) (\i. f((z + Cx(&i)) / Cx(&p))) / Cx(&p) +
            complex_zpow (Cx(&p)) (k - &1) * f(Cx(&p) * z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_EXPLICIT; HSTR_DIVISORS_PRIME; VSUM_CLAUSES;
    FINITE_INSERT; FINITE_EMPTY; IN_SING; NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[DIV_1; DIV_REFL; NUMSEG_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; COMPLEX_VEC_0; COMPLEX_ADD_RID;
              COMPLEX_ZPOW_ONE; COMPLEX_DIV_1; COMPLEX_MUL_LID;
              COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RZERO] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[COMPLEX_ZPOW_SUB; CX_INJ; REAL_OF_NUM_EQ;
               COMPLEX_ZPOW_1] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(c = Cx(&0)) /\ ~(w = Cx(&0)) ==> w / c * s / w = s / c`) THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The power sums of the p + 1 quotients                                     *)
(*   Phi_oo = p^12 Delta(p z) / Delta(z),  Phi_i = Delta((z + i)/p)/Delta(z) *)
(* (i < p). The sum of their m-th powers is p T_p(Delta^m) / Delta^m, where  *)
(* T_p is the Hecke operator of weight 12 m; for m > 0 the form T_p(Delta^m) *)
(* has integer coefficients, so the sum is a polynomial in j with integer    *)
(* coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let DISCRIMINANT_QUOTIENT_POWER_SUM = prove
 (`!p m (r:complex->bool) z.
        prime p /\ ~(m = 0) /\ z IN upper_halfplane /\
        (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        klein_j z IN r
        ==> (Cx(&p) pow 12 * modular_discriminant(Cx(&p) * z) /
             modular_discriminant z) pow m +
            vsum (0..p-1)
                 (\i. (modular_discriminant((z + Cx(&i)) / Cx(&p)) /
                       modular_discriminant z) pow m)
            IN r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`;
    `hecke_operator p (&(12 * m)) (\z. modular_discriminant z pow m)`;
    `r:complex->bool`; `z:complex`]
   MODULAR_FORMS_LEVEL_ONE_INTEGER_VALUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`0`; `0`; `m:num`] EISENSTEIN_DISCRIMINANT_MONOMIAL) THEN
    MP_TAC(SPECL [`0`; `0`; `m:num`]
      INTEGER_QCOEFFICIENT_EISENSTEIN_DISCRIMINANT_MONOMIAL) THEN
    REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; MULT_CLAUSES; ADD_CLAUSES] THEN
    ASM_SMT_TAC[HECKE_OPERATOR_MODULAR_FORMS;
      INTEGER_QCOEFFICIENT_HECKE_OPERATOR];
    DISCH_TAC] THEN
  MATCH_MP_TAC(MESON[] `!x y:complex. y IN r /\ x = y ==> x IN r`) THEN
  EXISTS_TAC
   `Cx(&p) *
    hecke_operator p (&(12 * m)) (\z. modular_discriminant z pow m) z /
    modular_discriminant z pow m` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGER_CLOSED];
    ASM_SIMP_TAC[DQUOT_HECKE_OPERATOR_PRIME; COMPLEX_ZPOW_SUB; CX_INJ;
      REAL_OF_NUM_EQ; COMPLEX_ZPOW_1; COMPLEX_ZPOW_NUM; COMPLEX_POW_MUL;
      COMPLEX_POW_DIV; COMPLEX_POW_POW; complex_div; VSUM_COMPLEX_RMUL;
      FINITE_NUMSEG] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(c = Cx(&0))
      ==> q * a * d + s * d = c * (s * inv c + (q * inv c) * a) * d`) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The sum Y = hasse_trace p 1 of the p + 1 quotients                        *)
(*   y_oo = Delta(z) / Delta(p z),  y_i = p^12 Delta(z) / Delta((z + i)/p).  *)
(* Delta / q and q^(p-1) Y are series in q with integer coefficients, so     *)
(* Delta^(p-1) Y = (q^(p-1) Y) (Delta / q)^(p-1) is one; it is therefore     *)
(* holomorphic on the upper half-plane and bounded at +i oo, and Y is        *)
(* invariant under the modular group. Hence Delta^(p-1) Y is a form of level *)
(* one and weight 12 (p - 1) with integer coefficients, and Y is a           *)
(* polynomial in j with integer coefficients.                                *)
(* ------------------------------------------------------------------------- *)

let DQUOT_DISCRIMINANT_DIV_NOME = prove
 (`?a. (!n. integer(a n)) /\
       !z. &0 < Im z
           ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                modular_discriminant z / nome (&1) z) (from 0)`,
  EXISTS_TAC `\n. real_of_int(ramanujan_tau(n + 1))` THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
  MP_TAC(ISPECL
   [`&1`; `modular_discriminant`; `\n. Cx(real_of_int(ramanujan_tau n))`;
    `&0`; `1`] QSERIES_DIV_NOME_POW) THEN
  REWRITE_TAC[MODULAR_DISCRIMINANT_QSERIES_RAMANUJAN_TAU; COMPLEX_POW_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[ARITH_RULE `n < 1 <=> n = 0`; RAMANUJAN_TAU_0; int_of_num_th]);;

let DQUOT_HASSE_TRACE_ONE_QSERIES = prove
 (`!p. prime p
       ==> ?a. (!n. integer(a n)) /\
               !z. &0 < Im z
                   ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                        modular_discriminant z pow (p - 1) *
                        hasse_trace p (\z. Cx(&1)) z) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. modular_discriminant z pow (p - 1) * hasse_trace p (\z. Cx(&1)) z =
        (nome (&1) z pow (p - 1) * hasse_trace p (\z. Cx(&1)) z) *
        (modular_discriminant z / nome (&1) z) pow (p - 1)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[COMPLEX_POW_DIV] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(q = Cx(&0)) ==> d * y = (q * y) * d / q`) THEN
    REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGER_QSERIES_MUL; REAL_LT_01; HASSE_TRACE_QSERIES;
    INTEGER_QSERIES_CONST; INTEGER_CLOSED; INTEGER_QSERIES_POW;
    DQUOT_DISCRIMINANT_DIV_NOME]);;

let DQUOT_HASSE_TRACE_ONE_FORM = prove
 (`!p. prime p
       ==> (\z. modular_discriminant z pow (p - 1) *
                hasse_trace p (\z. Cx(&1)) z) IN
           modular_forms (&(12 * (p - 1))) (group_carrier modular_group) /\
           !n. ?x. integer x /\
                   qcoefficient (&1)
                    (\z. modular_discriminant z pow (p - 1) *
                         hasse_trace p (\z. Cx(&1)) z) n = Cx x`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DQUOT_HASSE_TRACE_ONE_QSERIES) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[upper_halfplane] THEN
      MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`&1`; `\n. Cx((a:num->real) n)`] THEN
      ASM_REWRITE_TAC[REAL_LT_01];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL [`0`; `0`; `p - 1`] EISENSTEIN_DISCRIMINANT_MONOMIAL) THEN
      REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; MULT_CLAUSES;
                  ADD_CLAUSES] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE] THEN
      DISCH_THEN(MP_TAC o SPECL [`g:int^2^2`; `z:complex`] o
        CONJUNCT1 o CONJUNCT2) THEN
      MP_TAC(SPECL
       [`1`; `p:num`; `\z:complex. Cx(&1)`; `g:int^2^2`; `z:complex`]
       HASSE_TRACE_INVARIANT) THEN
      ASM_REWRITE_TAC[COPRIME_1; CONGRUENCE_SUBGROUPS_LEVEL_ONE;
        modular_slash] THEN ASM_SMT_TAC[complex_div; COMPLEX_MUL_AC];
      MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
      MAP_EVERY EXISTS_TAC
       [`&1`; `\n. Cx((a:num->real) n)`; `&0`] THEN
      ASM_REWRITE_TAC[REAL_LT_01]];
    ASM_SMT_TAC[INTEGER_QSERIES_IMP_QCOEFFICIENT; REAL_LT_01]]);;

let HASSE_TRACE_ONE_VALUE = prove
 (`!p (r:complex->bool) z.
        prime p /\ z IN upper_halfplane /\
        (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        klein_j z IN r
        ==> hasse_trace p (\z. Cx(&1)) z IN r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DQUOT_HASSE_TRACE_ONE_FORM) THEN
  MP_TAC(ISPECL
   [`p - 1`;
    `\z. modular_discriminant z pow (p - 1) *
         hasse_trace p (\z. Cx(&1)) z`;
    `r:complex->bool`; `z:complex`]
   MODULAR_FORMS_LEVEL_ONE_INTEGER_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(d = Cx(&0)) ==> (d * y) / d = y`) THEN
  REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* Newton's identities. Let c_0, ..., c_n be the coefficients of the product *)
(* of the t - x_i over a set s of n indices; c_n = 1. For 2 <= k < n the     *)
(* identity (n - k) c_k = - sum_(j > k) c_j P_(j-k), with the power sums P_m *)
(* of the x_i, has the factor n - k <= n - 2 and uses P_1, ..., P_(n-2)      *)
(* only; c_0 is (-1)^n times the product of the x_i, and c_1, the derivative *)
(* of the product at 0, is (-1)^(n-1) times the sum of the products of all   *)
(* x_i but one.                                                              *)
(* ------------------------------------------------------------------------- *)

let DQUOT_CPRODUCT_NEG = prove
 (`!(x:A->complex) s.
        FINITE s
        ==> cproduct s (\i. --(x i)) =
            (--Cx(&1)) pow (CARD s) * cproduct s x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM CPRODUCT_CONST; GSYM CPRODUCT_MUL] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let DQUOT_POLYFUN_AT_0 = prove
 (`!c n. vsum (0..n) (\k. c k * Cx(&0) pow k) = c 0`,
  MATCH_ACCEPT_TAC COMPLEX_POLYFUN_AT_0);;

let DQUOT_POLYFUN_DERIVATIVE_0 = prove
 (`!c n. ((\t. vsum (0..n) (\k. c k * t pow k)) has_complex_derivative
          (if n = 0 then Cx(&0) else c 1)) (at (Cx(&0)))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; HAS_COMPLEX_DERIVATIVE_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; NOT_SUC] THEN
  SUBGOAL_THEN
   `(c:num->complex) 1 =
    (if n = 0 then Cx(&0) else c 1) +
    c(SUC n) * Cx(&(SUC n)) * Cx(&0) pow (SUC n - 1) * Cx(&1)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_POW_ZERO; COMPLEX_MUL_RZERO;
     COMPLEX_ADD_RID; COMPLEX_ADD_LID; COMPLEX_MUL_RID];
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_ADD; HAS_COMPLEX_DERIVATIVE_LMUL_AT;
      HAS_COMPLEX_DERIVATIVE_POW_AT; HAS_COMPLEX_DERIVATIVE_ID]]);;

let MONIC_ROOTS_OF_POWER_SUMS = prove
 (`!(x:A->complex) s (r:complex->bool).
        FINITE s /\
        (!u v. u IN r /\ v IN r ==> u + v IN r /\ u * v IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        (!k. 0 < k /\ k + 2 <= CARD s ==> inv(Cx(&k)) IN r) /\
        (!k. 0 < k /\ k + 2 <= CARD s ==> vsum s (\i. x i pow k) IN r) /\
        vsum s (\i. cproduct (s DELETE i) x) IN r /\
        cproduct s x IN r
        ==> ?c. c(CARD s) = Cx(&1) /\ (!k. k <= CARD s ==> c k IN r) /\
                !t. cproduct s (\i. t - x i) =
                    vsum (0..CARD s) (\k. c k * t pow k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `x:A->complex`] CPRODUCT_LINEAR_POLYFUN) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:num->complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = CARD(s:A->bool)` THEN
  SUBGOAL_THEN `(--Cx(&1)) pow n IN r /\ (--Cx(&1)) pow (n - 1) IN r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DQUOT_RING_POW; CX_NEG; INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->complex) 0 IN r` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `Cx(&0)`) THEN
    REWRITE_TAC[DQUOT_POLYFUN_AT_0; COMPLEX_SUB_LZERO] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[DQUOT_CPRODUCT_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0) ==> (c:num->complex) 1 IN r` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:num->complex) 1 =
      (--Cx(&1)) pow (n - 1) *
      vsum s (\i. cproduct (s DELETE i) (x:A->complex))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
      MAP_EVERY EXISTS_TAC
       [`\t. cproduct s (\i:A. t - x i)`; `Cx(&0)`] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC_ALL DQUOT_POLYFUN_DERIVATIVE_0) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`s:A->bool`; `\(i:A) (t:complex). t - x i`; `\i:A. Cx(&1)`;
          `Cx(&0)`] HAS_COMPLEX_DERIVATIVE_CPRODUCT) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [REPEAT STRIP_TAC THEN COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
          ALL_TAC] THEN
        ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; COMPLEX_SUB_LZERO;
          COMPLEX_MUL_LID; DQUOT_CPRODUCT_NEG; FINITE_DELETE; CARD_DELETE]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d k. k + d = n /\ 2 <= k ==> (c:num->complex) k IN r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `d = 0` THENL
     [SUBGOAL_THEN `k:num = n` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[INTEGER_CLOSED]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:A->bool`; `x:A->complex`; `c:num->complex`]
      NEWTON_IDENTITIES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `n - k:num = d` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_FIELD
     `a * b = c ==> ~(a = Cx(&0)) ==> b = inv a * c`)) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `inv(Cx(&d)) IN r /\
      --vsum (k + 1..n)
             (\j. c j * vsum s (\i. (x:A->complex) i pow (j - k))) IN r`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC DQUOT_RING_NEG THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DQUOT_RING_VSUM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:num->complex) j IN r /\
      vsum s (\i. (x:A->complex) i pow (j - k)) IN r`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `n - j:num`) THEN
      ASM_SMT_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `k = 0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_SMT_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `n - k:num` THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Hence, in a ring r that is integrally closed in the complex numbers:      *)
(* finitely many numbers x_i whose power sums P_1, ..., P_(n-2), product and *)
(* sum of the products of all but one lie in r, where the numbers 1/k,       *)
(* k < n - 1, lie in r, are in r themselves, and so are the products of all  *)
(* but one of them.                                                          *)
(* ------------------------------------------------------------------------- *)

let DQUOT_ROOTS_IN_RING = prove
 (`!(x:A->complex) s (r:complex->bool).
        FINITE s /\
        (!u v. u IN r /\ v IN r ==> u + v IN r /\ u * v IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        (!k. 0 < k /\ k + 2 <= CARD s ==> inv(Cx(&k)) IN r) /\
        (!n c w. c n = Cx(&1) /\ (!i. i < n ==> c i IN r) /\
                 vsum (0..n) (\i. c i * w pow i) = Cx(&0)
                 ==> w IN r) /\
        (!k. 0 < k /\ k + 2 <= CARD s ==> vsum s (\i. x i pow k) IN r) /\
        vsum s (\i. cproduct (s DELETE i) x) IN r /\
        cproduct s x IN r
        ==> !i. i IN s ==> x i IN r /\ cproduct (s DELETE i) x IN r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MONIC_ROOTS_OF_POWER_SUMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i:A. i IN s ==> (x:A->complex) i IN (r:complex->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_EQ_0; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  ASM_SMT_TAC[DQUOT_RING_CPRODUCT; FINITE_DELETE]);;

(* ------------------------------------------------------------------------- *)
(* The quotients of discriminants at the p + 1 neighbours of z. The numbers  *)
(*   Phi_oo = p^12 Delta(p z) / Delta(z),  Phi_i = Delta((z + i)/p)/Delta(z) *)
(* (i < p) have the product (-1)^(p-1) p^12, so the product of all but       *)
(* Phi_k is (-1)^(p-1) y_k with y_k = p^12 / Phi_k, and the sum of these     *)
(* products is (-1)^(p-1) hasse_trace p 1. With the power sums of the Phi_k  *)
(* this gives the Phi_k, and then the y_k, in every integrally closed ring   *)
(* that contains j(z) and the numbers 1/k, k < p.                            *)
(* ------------------------------------------------------------------------- *)

let DISCRIMINANT_QUOTIENTS_INTEGRAL = prove
 (`!p z (r:complex->bool).
        prime p /\ z IN upper_halfplane /\
        (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
        (!n. integer n ==> Cx n IN r) /\
        (!k. 0 < k /\ k < p ==> inv(Cx(&k)) IN r) /\
        (!n c x. c n = Cx(&1) /\ (!i. i < n ==> c i IN r) /\
                 vsum (0..n) (\i. c i * x pow i) = Cx(&0)
                 ==> x IN r) /\
        klein_j z IN r
        ==> modular_discriminant z / modular_discriminant(Cx(&p) * z) IN r /\
            Cx(&p) pow 12 * modular_discriminant(Cx(&p) * z) /
            modular_discriminant z IN r /\
            (!i. i < p
                 ==> Cx(&p) pow 12 * modular_discriminant z /
                     modular_discriminant((z + Cx(&i)) / Cx(&p)) IN r /\
                     modular_discriminant((z + Cx(&i)) / Cx(&p)) /
                     modular_discriminant z IN r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC `e = if p = 2 then --Cx(&1) else Cx(&1)` THEN
  SUBGOAL_THEN `e IN r /\ e * e = Cx(&1)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[GSYM CX_NEG; INTEGER_CLOSED] THEN
    REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&p) pow 12 IN r /\ ~(Cx(&p) pow 12 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC DQUOT_RING_POW THEN ASM_SIMP_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = \k. if k = p
            then Cx(&p) pow 12 * modular_discriminant(Cx(&p) * z) /
                 modular_discriminant z
            else modular_discriminant((z + Cx(&k)) / Cx(&p)) /
                 modular_discriminant z` THEN
  SUBGOAL_THEN
   `(u:num->complex) p =
    Cx(&p) pow 12 * modular_discriminant(Cx(&p) * z) /
    modular_discriminant z /\
    (!i. i < p
         ==> u i = modular_discriminant((z + Cx(&i)) / Cx(&p)) /
                   modular_discriminant z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN SIMP_TAC[LT_IMP_NE]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. ~((u:num->complex) i = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_ENTIRE; COMPLEX_DIV_EQ_0;
     MODULAR_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:complex->complex.
        vsum (0..p) (\i. g((u:num->complex) i)) =
        g(u p) +
        vsum (0..p-1)
             (\i. g(modular_discriminant((z + Cx(&i)) / Cx(&p)) /
                    modular_discriminant z))`
   (LABEL_TAC "split") THENL
   [GEN_TAC THEN SIMP_TAC[VSUM_CLAUSES_RIGHT; LE_0; LE_1;
                          ASSUME `~(p = 0)`] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_ADD_SYM] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cproduct (0..p) (u:num->complex) = e * Cx(&p) pow 12`
   (LABEL_TAC "prod") THENL
   [SIMP_TAC[CPRODUCT_CLAUSES_RIGHT; LE_0; LE_1; ASSUME `~(p = 0)`] THEN
    SUBGOAL_THEN
     `cproduct (0..p-1) (u:num->complex) =
      cproduct (0..p-1)
               (\i. modular_discriminant((z + Cx(&i)) / Cx(&p))) *
      inv(modular_discriminant z pow p)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `cproduct (0..p-1)
                 (\i. modular_discriminant((z + Cx(&i)) / Cx(&p)) *
                      inv(modular_discriminant z))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SMT_TAC[IN_NUMSEG; complex_div];
        SIMP_TAC[CPRODUCT_MUL; FINITE_NUMSEG; CPRODUCT_CONST_NUMSEG;
                 COMPLEX_POW_INV] THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL MODULAR_DISCRIMINANT_SUBLATTICES) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(dn = Cx(&0)) /\ ~(d = Cx(&0))
      ==> dp * c = e * dn * d ==> (c * inv dn) * w * dp / d = e * w`) THEN
    REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= p
        ==> cproduct ((0..p) DELETE i) (u:num->complex) =
            e * Cx(&p) pow 12 / u i`
   (LABEL_TAC "cof") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`u:num->complex`; `0..p`; `i:num`] CPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(x = Cx(&0)) ==> e * w = x * c ==> c = e * w / x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&p) pow 12 /
    (Cx(&p) pow 12 * modular_discriminant(Cx(&p) * z) /
     modular_discriminant z) =
    modular_discriminant z / modular_discriminant(Cx(&p) * z) /\
    (!i. Cx(&p) pow 12 /
         (modular_discriminant((z + Cx(&i)) / Cx(&p)) /
          modular_discriminant z) =
         Cx(&p) pow 12 * modular_discriminant z /
         modular_discriminant((z + Cx(&i)) / Cx(&p)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; GEN_TAC] THENL
     [MATCH_MP_TAC(COMPLEX_FIELD
       `~(w = Cx(&0)) /\ ~(a = Cx(&0)) /\ ~(d = Cx(&0))
        ==> w / (w * a / d) = d / a`) THEN
      ASM_REWRITE_TAC[MODULAR_DISCRIMINANT_NONZERO];
      MATCH_MP_TAC(COMPLEX_FIELD
       `~(a = Cx(&0)) /\ ~(d = Cx(&0)) ==> w / (a / d) = w * d / a`) THEN
      REWRITE_TAC[MODULAR_DISCRIMINANT_NONZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= p
        ==> (u:num->complex) i IN r /\ Cx(&p) pow 12 / u i IN r`
   (LABEL_TAC "mem") THENL
   [MP_TAC(ISPECL [`u:num->complex`; `0..p`; `r:complex->bool`]
      DQUOT_ROOTS_IN_RING) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; SUB_0; IN_NUMSEG; LE_0;
                    ARITH_RULE `k + 2 <= p + 1 <=> k < p`] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
        MATCH_MP_TAC DISCRIMINANT_QUOTIENT_POWER_SUM THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `0 < k` THEN ARITH_TAC;
        SUBGOAL_THEN
         `vsum (0..p) (\i. cproduct ((0..p) DELETE i) (u:num->complex)) =
          e * hasse_trace p (\z. Cx(&1)) z`
        SUBST1_TAC THENL
         [TRANS_TAC EQ_TRANS
           `vsum (0..p)
                 (\i. e * (\w. Cx(&p) pow 12 / w) ((u:num->complex) i))` THEN
          CONJ_TAC THENL
           [ASM_SIMP_TAC[];
            ALL_TAC] THEN
          SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
          ASM_SIMP_TAC[hasse_trace; COMPLEX_MUL_LID; VSUM_COMPLEX_LMUL;
            FINITE_NUMSEG];
          ASM_SIMP_TAC[HASSE_TRACE_ONE_VALUE]];
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
      ASM_SMT_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[]);;
