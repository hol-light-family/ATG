(* ========================================================================= *)
(* The congruence of Kronecker at a point of the upper half-plane and a      *)
(* place of the algebraic numbers.                                           *)
(*                                                                           *)
(* Let p be an odd prime and z a point of the upper half-plane. The p + 1    *)
(* neighbours of z are the points p z and (z + i) / p, i < p: their lattices *)
(* are, up to scaling, the sublattices of index p of Z z + Z. With Delta =   *)
(* modular_discriminant the quotients of discriminants are                   *)
(*                                                                           *)
(*   y_oo = Delta(z) / Delta(p z),   y_i = p^12 Delta(z) / Delta((z + i)/p), *)
(*                                                                           *)
(* and for a function f on the upper half-plane                              *)
(*                                                                           *)
(*   hasse_trace p f z - f(z)^p hasse_trace p 1 z =                          *)
(*     (f(p z) - f(z)^p) y_oo + sum_(i < p) (f((z + i) / p) - f(z)^p) y_i    *)
(*                                                                           *)
(* (hasse_trace of Modular/hasse_trace.ml; KCONG_HASSE_TRACE_SUB). Let f be  *)
(* holomorphic on the upper half-plane, invariant under Gamma_0(64), of at   *)
(* most exponential growth in the height (halfplane_growth of                *)
(* Modular/halfplane_growth.ml) and the sum of a series in q = exp(2 pi i z) *)
(* with integer coefficients. The theta coordinates s = fermat_s and         *)
(* t = fermat_t of Modular/fermat_theta.ml are such functions.               *)
(*                                                                           *)
(*   HASSE_TRACE_FROBENIUS_VALUE: the value at z of the function             *)
(*     hasse_trace p f - f^p hasse_trace p 1 is p times an element of every  *)
(*     ring of complex numbers that contains 1/2 and the numbers s(z),       *)
(*     1/s(z), t(z), 1/t(z).                                                 *)
(*                                                                           *)
(* A place of the algebraic numbers is a valuation ring v of the field       *)
(* algebraic_numbers together with its maximal ideal m                       *)
(* (ANT/algebraic_places.ml); it lies above p if p is an element of m.       *)
(*                                                                           *)
(*   HASSE_CONGRUENCE_PLACE: let (v,m) be a place above p such that j(z),    *)
(*     s(z), 1/s(z), t(z), 1/t(z) and the values of f at z and at the        *)
(*     neighbours of z lie in v. If z' is a neighbour of z whose quotient of *)
(*     discriminants does not lie in m, then f(z') - f(z)^p lies in m.       *)
(*   FERMAT_HASSE_CONGRUENCE: the same for f = s and f = t.                  *)
(*                                                                           *)
(* This is the argument of Hasse's proof of the congruence of Kronecker for  *)
(* the singular values of j, with a function on Gamma_0(64) in the place of  *)
(* j. No complex multiplication is assumed here: the statements are about    *)
(* one point and one place. They are applied at points with complex          *)
(* multiplication, where the quotient of one neighbour is a unit at the      *)
(* places above a prime ideal of norm p.                                     *)
(*                                                                           *)
(* Method. The series in q of q^(p-1) (hasse_trace p f - f^p hasse_trace p   *)
(* 1) has integer coefficients divisible by p                                *)
(* (HASSE_TRACE_FROBENIUS_QSERIES), and this function is holomorphic,        *)
(* invariant under Gamma_0(64), as p is prime to 64                          *)
(* (HASSE_TRACE_INVARIANT), and of at most exponential growth in the height. *)
(* The q-expansion principle on the Fermat model                             *)
(* (FERMAT_QEXPANSION_PRINCIPLE_VALUE of Modular/fermat_integrality.ml) then *)
(* gives its value at z as p times an element of the ring.                   *)
(*                                                                           *)
(* The numbers Phi_oo = p^12 Delta(p z) / Delta(z) and Phi_i =               *)
(* Delta((z + i) / p) / Delta(z), i < p, lie in v                            *)
(* (DISCRIMINANT_QUOTIENTS_INTEGRAL of Modular/discriminant_quotients.ml: v  *)
(* is integrally closed in the complex numbers and contains j(z) and the     *)
(* numbers 1/k, 0 < k < p). Their product is p^12, as p is odd               *)
(* (MODULAR_DISCRIMINANT_SUBLATTICES of Modular/lattice_functions.ml), so it *)
(* lies in m, and the product of all of them but Phi_k is the quotient y_k   *)
(* (KCONG_DISCRIMINANT_COFACTORS; the p + 1 numbers are indexed by 0, ..., p *)
(* with the index p for the point p z). Now m is a prime ideal of v. If a    *)
(* product of finitely many elements of v lies in m, then at most one of the *)
(* products of all factors but one lies outside m (KCONG_COFACTORS); hence   *)
(* if a sum of these products with coefficients a_k in v lies in m and the   *)
(* k-th of them does not, then a_k lies in m (KCONG_UNIT_COFACTOR). This is  *)
(* applied to a_k = f(z_k) - f(z)^p for the neighbours z_k of z: the sum is  *)
(* the value of the trace function at z, which is p times an element of v    *)
(* (1/2 lies in v as p is odd).                                              *)
(*                                                                           *)
(* Sources: H. Hasse, Neue Begruendung der komplexen Multiplikation I,       *)
(* J. reine angew. Math. 157 (1927), the proof of Satz 11 (for f = j: the    *)
(* value at t = 0 of the polynomial                                          *)
(* G_p(t) = sum_nu (j^p - j o P_nu) prod_(mu /= nu) (t - phi_mu), its        *)
(* divisibility by p, and the prime factorization of the numbers phi_mu);    *)
(* S. Lang, Elliptic Functions, the chapter on the function                  *)
(* Delta(alpha tau) / Delta(tau) (the analytic proof of the congruence       *)
(* relation of j).                                                           *)
(* ========================================================================= *)

needs "Modular/fermat_integrality.ml";;
needs "Modular/discriminant_quotients.ml";;
needs "ANT/algebraic_places.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The value of the trace function. For an odd prime p the function          *)
(* hasse_trace p f - f^p hasse_trace p 1 is holomorphic on the upper         *)
(* half-plane, invariant under Gamma_0(64) and of at most exponential growth *)
(* in the height, and q^(p-1) times it is the sum of a series in q whose     *)
(* coefficients are integers divisible by p; so the q-expansion principle on *)
(* the Fermat model applies to it.                                           *)
(* ------------------------------------------------------------------------- *)

let HASSE_TRACE_FROBENIUS_VALUE = prove
 (`!p f (r:complex->bool) z.
      prime p /\ ~(p = 2) /\
      f holomorphic_on upper_halfplane /\
      (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
             ==> f(fractional_linear g z) = f z) /\
      halfplane_growth f /\
      (?a. (!n. integer(a n)) /\
           !z. &0 < Im z
               ==> ((\n. Cx(a n) * nome (&1) z pow n) sums f z) (from 0)) /\
      z IN upper_halfplane /\
      (!x y. x IN r /\ y IN r ==> x + y IN r /\ x * y IN r) /\
      (!n. integer n ==> Cx n IN r) /\
      inv(Cx(&2)) IN r /\
      fermat_s z IN r /\ inv(fermat_s z) IN r /\
      fermat_t z IN r /\ inv(fermat_t z) IN r
      ==> ?w. w IN r /\
              hasse_trace p f z - f z pow p * hasse_trace p (\z. Cx(&1)) z =
              Cx(&p) * w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ coprime(p,64)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    SUBST1_TAC(ARITH_RULE `64 = 2 EXP 6`) THEN
    ASM_SIMP_TAC[PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. hasse_trace p f z - f z pow p * hasse_trace p (\z. Cx(&1)) z`;
    `p - 1`; `p:num`; `r:complex->bool`; `z:complex`]
   FERMAT_QEXPANSION_PRINCIPLE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; ETA_AX; HOLOMORPHIC_ON_HASSE_TRACE;
      HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_CONST];
    ASM_SMT_TAC[HASSE_TRACE_INVARIANT];
    ASM_SIMP_TAC[HALFPLANE_GROWTH_SUB; ETA_AX; HALFPLANE_GROWTH_HASSE_TRACE;
      HALFPLANE_GROWTH_MUL; HALFPLANE_GROWTH_POW; HALFPLANE_GROWTH_CONST];
    MP_TAC(SPEC_ALL HASSE_TRACE_FROBENIUS_QSERIES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `a:num->real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`\n:num. Cx(&p * (c:num->real) n)`; `&0`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    MAP_EVERY EXISTS_TAC [`(c:num->real) n`; `0`] THEN
    ASM_REWRITE_TAC[real_pow; REAL_DIV_1]]);;

(* ------------------------------------------------------------------------- *)
(* Cofactors at a place. Let x_i, i in a finite set s, be elements of the    *)
(* valuation ring v whose product lies in the maximal ideal m. As m is a     *)
(* prime ideal of v, at most one of the cofactors (the products of all x_j   *)
(* with j /= i) lies outside m: if the cofactor of x_k does, then x_k lies   *)
(* in m, and x_k is a factor of every other cofactor. Hence if a sum of the  *)
(* cofactors with coefficients a_i in v lies in m and the cofactor of x_k    *)
(* does not, then a_k lies in m.                                             *)
(* ------------------------------------------------------------------------- *)

let KCONG_COFACTORS = prove
 (`!v m (x:A->complex) s k.
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        FINITE s /\ (!i. i IN s ==> x i IN v) /\
        cproduct s x IN m /\
        k IN s /\ ~(cproduct (s DELETE k) x IN m)
        ==> !i. i IN s /\ ~(i = k) ==> cproduct (s DELETE i) x IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. t SUBSET s ==> cproduct t (x:A->complex) IN v`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_PLACE_VSUM; FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A->complex) k IN m` ASSUME_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_DELETE; DELETE_SUBSET; ALGEBRAIC_PLACE];
    ALL_TAC] THEN
  X_GEN_TAC `i:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`x:A->complex`; `s DELETE (i:A)`; `k:A`] CPRODUCT_DELETE) THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
  DISCH_THEN SUBST1_TAC THEN
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  SUBGOAL_THEN `cproduct (s DELETE i DELETE k) (x:A->complex) IN v`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC[];
    ASM_SIMP_TAC[ALGEBRAIC_PLACE]]);;

let KCONG_UNIT_COFACTOR = prove
 (`!v m (x:A->complex) a s k.
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        FINITE s /\ (!i. i IN s ==> x i IN v /\ a i IN v) /\
        cproduct s x IN m /\
        vsum s (\i. a i * cproduct (s DELETE i) x) IN m /\
        k IN s /\ ~(cproduct (s DELETE k) x IN m)
        ==> a k IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALGEBRAIC_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL KCONG_COFACTORS) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`v:complex->bool`; `m:complex->bool`;
                 `\i:A. a i * cproduct (s DELETE i) (x:A->complex)`;
                 `s DELETE (k:A)`] ALGEBRAIC_PLACE_VSUM) THEN
  ASM_REWRITE_TAC[FINITE_DELETE] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_DELETE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (MESON[COMPLEX_RING `(s:complex) - (s - g) = g`]
     `(s:complex) - g IN m
      ==> (!x y. x IN m /\ y IN m ==> x + y IN m /\ x - y IN m) /\ s IN m
          ==> g IN m`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`v:complex->bool`; `m:complex->bool`; `x:A->complex`;
                 `s DELETE (k:A)`] ALGEBRAIC_PLACE_VSUM) THEN
  ASM_SMT_TAC[FINITE_DELETE]);;

(* ------------------------------------------------------------------------- *)
(* The numbers Phi_k at the p + 1 neighbours of z, indexed by k = 0, ..., p: *)
(*   u_p = p^12 Delta(p z) / Delta(z),   u_i = Delta((z + i) / p) / Delta(z) *)
(* for i < p. For every prime p their product is (-1)^(p-1) p^12, and the    *)
(* product of all of them but u_k is (-1)^(p-1) times the quotient of        *)
(* discriminants y_k of the k-th neighbour (y_k u_k = p^12). The difference  *)
(* hasse_trace p f - c hasse_trace p 1 is the sum of the (f(z_k) - c) y_k    *)
(* over the neighbours z_k of z, so it is (-1)^(p-1) times the sum of the    *)
(* products of all u_l, l /= k, with the coefficients f(z_k) - c.            *)
(* ------------------------------------------------------------------------- *)

let KCONG_DISCRIMINANT_COFACTORS = prove
 (`!p z u.
        prime p /\ z IN upper_halfplane /\
        u p = Cx(&p) pow 12 * modular_discriminant(Cx(&p) * z) /
              modular_discriminant z /\
        (!i. i < p
             ==> u i = modular_discriminant((z + Cx(&i)) / Cx(&p)) /
                       modular_discriminant z)
        ==> cproduct (0..p) u =
            (if p = 2 then --Cx(&1) else Cx(&1)) * Cx(&p) pow 12 /\
            cproduct ((0..p) DELETE p) u =
            (if p = 2 then --Cx(&1) else Cx(&1)) *
            modular_discriminant z / modular_discriminant(Cx(&p) * z) /\
            (!i. i < p
                 ==> cproduct ((0..p) DELETE i) u =
                     (if p = 2 then --Cx(&1) else Cx(&1)) *
                     Cx(&p) pow 12 * modular_discriminant z /
                     modular_discriminant((z + Cx(&i)) / Cx(&p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC `e = if p = 2 then --Cx(&1) else Cx(&1)` THEN
  SUBGOAL_THEN `~(e = Cx(&0)) /\ ~(Cx(&p) pow 12 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_POW_EQ_0; CX_INJ; COMPLEX_NEG_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `cproduct (0..p) (u:num->complex) = e * Cx(&p) pow 12`
  ASSUME_TAC THENL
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
       [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM complex_div] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_ARITH_TAC;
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
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`u:num->complex`; `0..p`; `i:num`] CPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(e = Cx(&0)) /\ ~(w = Cx(&0))
      ==> e * w = x * c ==> c = e * w / x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LE_REFL; LT_IMP_LE] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(w = Cx(&0)) /\ ~(a = Cx(&0)) /\ ~(d = Cx(&0))
      ==> w / (w * a / d) = d / a`) THEN
    ASM_REWRITE_TAC[MODULAR_DISCRIMINANT_NONZERO];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(a = Cx(&0)) /\ ~(d = Cx(&0)) ==> w / (a / d) = w * d / a`) THEN
    REWRITE_TAC[MODULAR_DISCRIMINANT_NONZERO]]);;

let KCONG_HASSE_TRACE_SUB = prove
 (`!p f c z.
        hasse_trace p f z - c * hasse_trace p (\z. Cx(&1)) z =
        (f(Cx(&p) * z) - c) *
        modular_discriminant z / modular_discriminant(Cx(&p) * z) +
        vsum (0..p-1)
             (\i. (f((z + Cx(&i)) / Cx(&p)) - c) *
                  Cx(&p) pow 12 * modular_discriminant z /
                  modular_discriminant((z + Cx(&i)) / Cx(&p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hasse_trace] THEN
  SUBGOAL_THEN
   `vsum (0..p-1)
         (\i. (f((z + Cx(&i)) / Cx(&p)) - c) *
              Cx(&p) pow 12 * modular_discriminant z /
              modular_discriminant((z + Cx(&i)) / Cx(&p))) =
    Cx(&p) pow 12 *
    vsum (0..p-1)
         (\i. f((z + Cx(&i)) / Cx(&p)) * modular_discriminant z /
              modular_discriminant((z + Cx(&i)) / Cx(&p))) -
    c * Cx(&p) pow 12 *
    vsum (0..p-1)
         (\i. Cx(&1) * modular_discriminant z /
              modular_discriminant((z + Cx(&i)) / Cx(&p)))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING]);;

let KCONG_HASSE_TRACE_COFACTORS = prove
 (`!p f c z u a.
        prime p /\ z IN upper_halfplane /\
        u p = Cx(&p) pow 12 * modular_discriminant(Cx(&p) * z) /
              modular_discriminant z /\
        (!i. i < p
             ==> u i = modular_discriminant((z + Cx(&i)) / Cx(&p)) /
                       modular_discriminant z) /\
        a p = f(Cx(&p) * z) - c /\
        (!i. i < p ==> a i = f((z + Cx(&i)) / Cx(&p)) - c)
        ==> vsum (0..p) (\k. a k * cproduct ((0..p) DELETE k) u) =
            (if p = 2 then --Cx(&1) else Cx(&1)) *
            (hasse_trace p f z - c * hasse_trace p (\z. Cx(&1)) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL KCONG_DISCRIMINANT_COFACTORS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = if p = 2 then --Cx(&1) else Cx(&1)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES_RIGHT; LE_0; LE_1; KCONG_HASSE_TRACE_SUB;
    COMPLEX_ADD_LDISTRIB] THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_ADD_SYM] THEN BINOP_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(i:num) < p` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The congruence at a place above an odd prime p. The numbers u_k lie in v, *)
(* their product p^12 lies in m, and the sum of the (f(z_k) - f(z)^p) y_k    *)
(* over the neighbours z_k of z is p times an element of v. So               *)
(* f(z_k) - f(z)^p lies in m for a neighbour z_k whose quotient y_k is not   *)
(* in m.                                                                     *)
(* ------------------------------------------------------------------------- *)

let HASSE_CONGRUENCE_PLACE = prove
 (`!p f z v m.
      prime p /\ ~(p = 2) /\
      f holomorphic_on upper_halfplane /\
      (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
             ==> f(fractional_linear g z) = f z) /\
      halfplane_growth f /\
      (?a. (!n. integer(a n)) /\
           !z. &0 < Im z
               ==> ((\n. Cx(a n) * nome (&1) z pow n) sums f z) (from 0)) /\
      z IN upper_halfplane /\
      valuation_subring algebraic_numbers v /\
      maximal_ideal (subring_generated algebraic_numbers v) m /\
      Cx(&p) IN m /\
      klein_j z IN v /\
      fermat_s z IN v /\ inv(fermat_s z) IN v /\
      fermat_t z IN v /\ inv(fermat_t z) IN v /\
      f z IN v /\ f(Cx(&p) * z) IN v /\
      (!i. i < p ==> f((z + Cx(&i)) / Cx(&p)) IN v)
      ==> (~(modular_discriminant z / modular_discriminant(Cx(&p) * z) IN m)
           ==> f(Cx(&p) * z) - f z pow p IN m) /\
          (!i. i < p /\
               ~(Cx(&p) pow 12 * modular_discriminant z /
                 modular_discriminant((z + Cx(&i)) / Cx(&p)) IN m)
               ==> f((z + Cx(&i)) / Cx(&p)) - f z pow p IN m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ALGEBRAIC_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALGEBRAIC_PLACE_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `inv(Cx(&2)) IN v` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_PLACE_PRIME; DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `z:complex`; `v:complex->bool`]
    DISCRIMINANT_QUOTIENTS_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->complex`; `v:complex->bool`;
                `z:complex`] HASSE_TRACE_FROBENIUS_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `u = \k. if k = p
            then Cx(&p) pow 12 * modular_discriminant(Cx(&p) * z) /
                 modular_discriminant z
            else modular_discriminant((z + Cx(&k)) / Cx(&p)) /
                 modular_discriminant z` THEN
  ABBREV_TAC
   `a = \k. (if k = p then (f:complex->complex)(Cx(&p) * z)
             else f((z + Cx(&k)) / Cx(&p))) - f z pow p` THEN
  SUBGOAL_THEN
   `(u:num->complex) p =
    Cx(&p) pow 12 * modular_discriminant(Cx(&p) * z) /
    modular_discriminant z /\
    (!i. i < p
         ==> u i = modular_discriminant((z + Cx(&i)) / Cx(&p)) /
                   modular_discriminant z) /\
    (a:num->complex) p = (f:complex->complex)(Cx(&p) * z) - f z pow p /\
    (!i. i < p ==> a i = f((z + Cx(&i)) / Cx(&p)) - f z pow p)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "a"] THEN SIMP_TAC[LT_IMP_NE]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL KCONG_DISCRIMINANT_COFACTORS) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= p ==> (u:num->complex) i IN v /\ (a:num->complex) i IN v`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&p) pow 12 IN m` ASSUME_TAC THENL
   [SUBST1_TAC(COMPLEX_RING `Cx(&p) pow 12 = Cx(&p) pow 11 * Cx(&p)`) THEN
    ASM_SIMP_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (0..p) (\i. (a:num->complex) i * cproduct ((0..p) DELETE i) u) IN m`
  ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`p:num`; `f:complex->complex`; `(f:complex->complex) z pow p`;
      `z:complex`; `u:num->complex`; `a:num->complex`]
     KCONG_HASSE_TRACE_COFACTORS) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k <= p /\ ~(cproduct ((0..p) DELETE k) (u:num->complex) IN m)
        ==> (a:num->complex) k IN m`
   (LABEL_TAC "main") THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC KCONG_UNIT_COFACTOR THEN
    MAP_EVERY EXISTS_TAC [`v:complex->bool`; `u:num->complex`; `0..p`] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theta coordinates s and t are holomorphic on the upper half-plane,    *)
(* invariant under Gamma_0(64), of at most exponential growth in the height  *)
(* and sums of series in q with integer coefficients.                        *)
(* ------------------------------------------------------------------------- *)

let FERMAT_HASSE_CONGRUENCE = prove
 (`!p z v m.
      prime p /\ ~(p = 2) /\ z IN upper_halfplane /\
      valuation_subring algebraic_numbers v /\
      maximal_ideal (subring_generated algebraic_numbers v) m /\
      Cx(&p) IN m /\
      klein_j z IN v /\
      fermat_s z IN v /\ inv(fermat_s z) IN v /\
      fermat_t z IN v /\ inv(fermat_t z) IN v /\
      fermat_s(Cx(&p) * z) IN v /\ fermat_t(Cx(&p) * z) IN v /\
      (!i. i < p
           ==> fermat_s((z + Cx(&i)) / Cx(&p)) IN v /\
               fermat_t((z + Cx(&i)) / Cx(&p)) IN v)
      ==> (~(modular_discriminant z / modular_discriminant(Cx(&p) * z) IN m)
           ==> fermat_s(Cx(&p) * z) - fermat_s z pow p IN m /\
               fermat_t(Cx(&p) * z) - fermat_t z pow p IN m) /\
          (!i. i < p /\
               ~(Cx(&p) pow 12 * modular_discriminant z /
                 modular_discriminant((z + Cx(&i)) / Cx(&p)) IN m)
               ==> fermat_s((z + Cx(&i)) / Cx(&p)) - fermat_s z pow p IN m /\
                   fermat_t((z + Cx(&i)) / Cx(&p)) - fermat_t z pow p IN m)`,
  ASM_SMT_TAC[FERMAT_T_QSERIES; HASSE_CONGRUENCE_PLACE;
    HOLOMORPHIC_ON_FERMAT_THETA; FERMAT_THETA_INVARIANT;
    FERMAT_HALFPLANE_GROWTH; FERMAT_S_QSERIES]);;
