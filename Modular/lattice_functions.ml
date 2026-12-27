(* ========================================================================= *)
(* The discriminant and the invariant j of a lattice in the complex numbers, *)
(* as functions of the lattice, and the product of the discriminants of the  *)
(* sublattices of prime index.                                               *)
(*                                                                           *)
(*   lattice_delta L   g2^3 - 27 g3^2, where g2 = 60 sum 1 / l^4 and         *)
(*                     g3 = 140 sum 1 / l^6 over the points l of L (the term *)
(*                     for l = 0 is 0, as in lattice_eisenstein of           *)
(*                     Modular/weierstrass.ml)                               *)
(*   lattice_j L       1728 g2^3 / (g2^3 - 27 g3^2)                          *)
(*                                                                           *)
(* A lattice is a set of complex numbers (complex_lattice of                 *)
(* Modular/complex_lattices.ml). For the lattice with a basis w1, w2 the two *)
(* functions are the expressions in lattice_g2 w1 w2 and lattice_g3 w1 w2 of *)
(* Modular/weierstrass.ml (LATTICE_DELTA_PERIOD_LATTICE). For the lattice    *)
(* a (Z z + Z) with z in the upper half-plane,                               *)
(*                                                                           *)
(*   Delta(a (Z z + Z)) = (2 pi / a)^12 Delta(z)        (LATTICE_DELTA_TAU)  *)
(*   j(a (Z z + Z)) = j(z)                              (LATTICE_J_TAU)      *)
(*                                                                           *)
(* with modular_discriminant of Modular/discriminant.ml and klein_j of       *)
(* Modular/klein_j.ml. The discriminant of a lattice is not zero             *)
(* (LATTICE_DELTA_NONZERO), and Delta(c L) = c^-12 Delta(L) for c not zero   *)
(* (LATTICE_DELTA_SCALE).                                                    *)
(*                                                                           *)
(* Sublattices of prime index p. The sublattices L2 of index p of the        *)
(* lattice L = a (Z z + Z) are a (Z p z + Z) and a (Z (z + i) + Z p) for     *)
(* i < p (LATTICE_SUBLATTICES_PRIME of Modular/lattice_pairs.ml), and the    *)
(* quotient Delta(L) / Delta(L2) is Delta(z) / Delta(p z) for the first of   *)
(* them and p^12 Delta(z) / Delta((z + i) / p) for the others                *)
(* (LATTICE_DELTA_SUBLATTICE_TAU). The product formula                       *)
(*                                                                           *)
(*   Delta(p z) prod_(i < p) Delta((z + i) / p)                              *)
(*     = (-1)^(p - 1) Delta(z)^(p + 1)                                       *)
(*                                                                           *)
(* for a prime p and z in the upper half-plane                               *)
(* (MODULAR_DISCRIMINANT_SUBLATTICES; the sign is -1 for p = 2 only) is      *)
(* proved as follows. The quotient f of the two sides is holomorphic on the  *)
(* upper half-plane. Its inverse is, up to the factor p^(12 p), the product  *)
(* of Delta(L) / Delta(L2) over the p + 1 sublattices L2 of index p of       *)
(* L = a (Z z + Z), for every a, and Z z + Z = (c z + d) (Z g(z) + Z) for a  *)
(* matrix g of the modular group with the second row c, d; so f is invariant *)
(* under the modular group. And f tends to (-1)^(p - 1) at +i oo, because    *)
(* Delta(z) / q tends to 1 for q = exp(2 pi i z), and the product of q over  *)
(* the points p z and (z + i) / p is (-1)^(p - 1) q^(p + 1). A holomorphic   *)
(* function on the upper half-plane that is invariant under the modular      *)
(* group and bounded at +i oo is constant                                    *)
(* (MODULAR_INVARIANT_BOUNDED_CONSTANT of Modular/modular_forms.ml).         *)
(*                                                                           *)
(* Sources: J.-P. Serre, A Course in Arithmetic, chapter VII, sections 2     *)
(* and 3 (lattice functions, the discriminant, the modular invariant) and    *)
(* section 5 (the sublattices of a given index); S. Lang, Elliptic           *)
(* Functions, chapter 3 (the modular function j) and the chapter on the      *)
(* function Delta(alpha tau) / Delta(tau) (these quotients and their         *)
(* product); D. A. Cox, Primes of the Form x^2 + n y^2, section 10 (the      *)
(* invariant j of a lattice and homothety).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 19 theorems of this file are kept.  *)

needs "Modular/lattice_pairs.ml";;
needs "Modular/weierstrass_modular.ml";;
needs "Modular/klein_j.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The discriminant and the invariant j of a lattice.                        *)
(* ------------------------------------------------------------------------- *)

let lattice_delta = new_definition
 `lattice_delta (L:complex->bool) =
        (Cx(&60) * family_sum L (\l. inv(l pow 4))) pow 3 -
        Cx(&27) * (Cx(&140) * family_sum L (\l. inv(l pow 6))) pow 2`;;

let lattice_j = new_definition
 `lattice_j (L:complex->bool) =
        Cx(&1728) * (Cx(&60) * family_sum L (\l. inv(l pow 4))) pow 3 /
        lattice_delta L`;;

let LATTICE_DELTA_PERIOD_LATTICE = prove
 (`!w1 w2.
        lattice_basis w1 w2
        ==> lattice_delta(period_lattice w1 w2) =
            lattice_g2 w1 w2 pow 3 - Cx(&27) * lattice_g3 w1 w2 pow 2 /\
            lattice_j(period_lattice w1 w2) =
            Cx(&1728) * lattice_g2 w1 w2 pow 3 /
            (lattice_g2 w1 w2 pow 3 - Cx(&27) * lattice_g3 w1 w2 pow 2)`,
  ASM_SMT_TAC[lattice_j; lattice_delta; lattice_g2; lattice_g3;
    LATTICE_EISENSTEIN_ALT]);;

(* ------------------------------------------------------------------------- *)
(* The lattice a (Z z + Z), z in the upper half-plane.                       *)
(* ------------------------------------------------------------------------- *)

let LATTICE_DELTA_TAU = prove
 (`!a z. ~(a = Cx(&0)) /\ z IN upper_halfplane
         ==> lattice_delta(period_lattice (a * z) a) =
             (Cx(&2) * Cx pi / a) pow 12 * modular_discriminant z`,
  ASM_SMT_TAC[IN_UPPER_HALFPLANE; LATTICE_BASIS_TAU;
    LATTICE_DELTA_PERIOD_LATTICE; LATTICE_DISCRIMINANT_TAU]);;

let LATTICE_J_TAU = prove
 (`!a z. ~(a = Cx(&0)) /\ z IN upper_halfplane
         ==> lattice_j(period_lattice (a * z) a) = klein_j z`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lattice_basis (a * z) a` ASSUME_TAC THENL
   [ASM_SMT_TAC[LATTICE_BASIS_TAU];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LATTICE_DELTA_PERIOD_LATTICE] THEN
  MP_TAC(SPECL [`a * z:complex`; `a:complex`]
    LATTICE_DISCRIMINANT_MODULAR) THEN
  MP_TAC(SPECL [`a * z:complex`; `a:complex`] LATTICE_G2_EISENSTEIN_E) THEN
  ASM_SIMP_TAC[COMPLEX_FIELD `~(a = Cx(&0)) ==> (a * z) / a = z`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[klein_j; CX_DIV] THEN
  MP_TAC(SPEC_ALL MODULAR_DISCRIMINANT_NONZERO) THEN
  MP_TAC CX_PI_NZ THEN
  UNDISCH_TAC `~(a = Cx(&0))` THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`eisenstein_e 4 z`,`e4:complex`;
    `modular_discriminant z`,`dl:complex`;
    `Cx pi`,`q:complex`] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The discriminant is not zero; homogeneity.                                *)
(* ------------------------------------------------------------------------- *)

let LATTICE_DELTA_NONZERO = prove
 (`!L. complex_lattice L ==> ~(lattice_delta L = Cx(&0))`,
  ASM_SMT_TAC[complex_lattice; LATTICE_DELTA_PERIOD_LATTICE;
    LATTICE_DISCRIMINANT_NZ]);;

let LATTICE_DELTA_SCALE = prove
 (`!c L. complex_lattice L /\ ~(c = Cx(&0))
         ==> lattice_delta(IMAGE (\x. c * x) L) =
             inv(c pow 12) * lattice_delta L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_lattice] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w1:complex` (X_CHOOSE_THEN `w2:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) ASSUME_TAC) THEN
  ASM_SIMP_TAC[GSYM PERIOD_LATTICE_SCALE; LATTICE_DELTA_PERIOD_LATTICE;
    LATTICE_G2_SCALE; LATTICE_G3_SCALE; LATTICE_BASIS_SCALE;
    GSYM COMPLEX_POW_INV] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The quotients Delta(L) / Delta(L2) for the sublattices a (Z p z + Z) and  *)
(* a (Z (z + i) + Z p) of L = a (Z z + Z).                                   *)
(* ------------------------------------------------------------------------- *)

let LATTICE_DELTA_SUBLATTICE_TAU = prove
 (`!p a z.
        ~(p = 0) /\ ~(a = Cx(&0)) /\ z IN upper_halfplane
        ==> lattice_delta(period_lattice (a * z) a) /
            lattice_delta(period_lattice (a * Cx(&p) * z) a) =
            modular_discriminant z / modular_discriminant(Cx(&p) * z) /\
            (!i. lattice_delta(period_lattice (a * z) a) /
                 lattice_delta
                  (period_lattice (a * (z + Cx(&i))) (a * Cx(&p))) =
                 Cx(&p) pow 12 * modular_discriminant z /
                 modular_discriminant((z + Cx(&i)) / Cx(&p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  ASSUME_TAC CX_PI_NZ THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LATTICE_DELTA_TAU; DILATION_IN_UPPER_HALFPLANE] THEN
    MP_TAC(SPEC `Cx(&p) * z` MODULAR_DISCRIMINANT_NONZERO) THEN
    SUBGOAL_THEN `~((Cx(&2) * Cx pi / a) pow 12 = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; ARITH_EQ] THEN
      UNDISCH_TAC `~(Cx pi = Cx(&0))` THEN UNDISCH_TAC `~(a = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
     [`(Cx(&2) * Cx pi / a) pow 12`,`k:complex`;
      `modular_discriminant(Cx(&p) * z)`,`d:complex`] THEN
    REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN
  SUBGOAL_THEN `(z + Cx(&i)) / Cx(&p) IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_CX; REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a * (z + Cx(&i)) = (a * Cx(&p)) * (z + Cx(&i)) / Cx(&p)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LATTICE_DELTA_TAU; COMPLEX_ENTIRE] THEN
  MP_TAC(SPEC `(z + Cx(&i)) / Cx(&p)` MODULAR_DISCRIMINANT_NONZERO) THEN
  REWRITE_TAC[COMPLEX_POW_DIV; COMPLEX_POW_MUL] THEN
  SUBGOAL_THEN
   `~(Cx(&2) pow 12 = Cx(&0)) /\ ~(Cx pi pow 12 = Cx(&0)) /\
    ~(a pow 12 = Cx(&0)) /\ ~(Cx(&p) pow 12 = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; ARITH_EQ; CX_INJ; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`Cx(&2) pow 12`,`k2:complex`;
    `Cx pi pow 12`,`kp:complex`;
    `a pow 12`,`ka:complex`;
    `Cx(&p) pow 12`,`kq:complex`;
    `modular_discriminant((z + Cx(&i)) / Cx(&p))`,`d:complex`] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The product of the nome q = exp(2 pi i z) over the points p z and         *)
(* (z + i) / p, i < p, is (-1)^(p - 1) q^(p + 1).                            *)
(* ------------------------------------------------------------------------- *)

let LATFUN_CPRODUCT_CEXP = prove
 (`!a b n. cproduct (0..n) (\i. cexp(a + Cx(&i) * b)) =
           cexp(Cx(&(n + 1)) * a + Cx(&(n * (n + 1)) / &2) * b)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; LE_0] THENL
   [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ASM_REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[ADD1; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL; CX_ADD;
      CX_MUL; CX_DIV] THEN CONV_TAC COMPLEX_FIELD]);;

let LATFUN_NOME_PRODUCT = prove
 (`!p z. ~(p = 0)
         ==> nome (&1) (Cx(&p) * z) *
             cproduct (0..p-1) (\i. nome (&1) ((z + Cx(&i)) / Cx(&p))) =
             (--Cx(&1)) pow (p - 1) * nome (&1) z pow (p + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\i. nome (&1) ((z + Cx(&i)) / Cx(&p))) =
    (\i. cexp(Cx(&2) * Cx pi * ii * z / Cx(&p) +
              Cx(&i) * Cx(&2) * Cx pi * ii / Cx(&p)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; nome] THEN X_GEN_TAC `i:num` THEN
    AP_TERM_TAC THEN UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LATFUN_CPRODUCT_CEXP; SUB_ADD; LE_1; nome; GSYM CEXP_II_PI;
    GSYM CEXP_N; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD;
    GSYM REAL_OF_NUM_SUB; LE_1; CX_ADD; CX_SUB; CX_MUL; CX_DIV] THEN
  UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The function Delta(p z) prod_(i < p) Delta((z + i) / p) / Delta(z)^(p+1)  *)
(* is holomorphic on the upper half-plane and tends to (-1)^(p - 1) at       *)
(* +i oo, because Delta(z) / q tends to 1.                                   *)
(* ------------------------------------------------------------------------- *)

let LATFUN_HOLOMORPHIC = prove
 (`!p. ~(p = 0)
       ==> (\z. (modular_discriminant(Cx(&p) * z) *
                 cproduct (0..p-1)
                   (\i. modular_discriminant((z + Cx(&i)) / Cx(&p)))) /
                modular_discriminant z pow (p + 1))
           holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\z:complex. Cx(&p) * z`; `modular_discriminant`;
        `upper_halfplane`; `upper_halfplane`]
       HOLOMORPHIC_ON_COMPOSE_GEN) THEN
      ASM_SMT_TAC[o_DEF; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT;
        DILATION_IN_UPPER_HALFPLANE; HOLOMORPHIC_ON_LMUL; HOLOMORPHIC_ON_ID];
      MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\z:complex. (z + Cx(&i)) / Cx(&p)`; `modular_discriminant`;
        `upper_halfplane`; `upper_halfplane`]
       HOLOMORPHIC_ON_COMPOSE_GEN) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[HOLOMORPHIC_ON_MODULAR_DISCRIMINANT] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[HOLOMORPHIC_ON_DIV; HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID;
          HOLOMORPHIC_ON_CONST; CX_INJ; REAL_OF_NUM_EQ];
        ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_CX;
          REAL_ADD_RID; REAL_LT_DIV; REAL_OF_NUM_LT; LT_NZ]]];
    ASM_SIMP_TAC[HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT]]);;

let LATFUN_LIMIT = prove
 (`!p. ~(p = 0)
       ==> ((\z. (modular_discriminant(Cx(&p) * z) *
                  cproduct (0..p-1)
                    (\i. modular_discriminant((z + Cx(&i)) / Cx(&p)))) /
                 modular_discriminant z pow (p + 1))
            --> (--Cx(&1)) pow (p - 1)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = \z. modular_discriminant z / nome (&1) z` THEN
  SUBGOAL_THEN `(d --> Cx(&1)) at_im_posinfinity` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[LIM_MODULAR_DISCRIMINANT_DIV_NOME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. (--Cx(&1)) pow (p - 1) *
          (d(Cx(&p) * z) *
           cproduct (0..p-1) (\i. d((z + Cx(&i)) / Cx(&p)))) /
          d z pow (p + 1))
     --> (--Cx(&1)) pow (p - 1) *
         (Cx(&1) * cproduct (0..p-1) (\i. Cx(&1))) / Cx(&1) pow (p + 1))
    at_im_posinfinity`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_COMPLEX_DIV THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`d:complex->complex`; `Cx(&1)`; `&p`; `Cx(&0)`]
          LIM_AT_IM_POSINFINITY_AFFINE) THEN
        ASM_REWRITE_TAC[COMPLEX_ADD_RID; REAL_OF_NUM_LT; LT_NZ];
        MATCH_MP_TAC LIM_CPRODUCT THEN REWRITE_TAC[FINITE_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`d:complex->complex`; `Cx(&1)`; `inv(&p)`; `Cx(&i) / Cx(&p)`]
         LIM_AT_IM_POSINFINITY_AFFINE) THEN
        ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_NZ] THEN
        SUBGOAL_THEN
         `!z. Cx(inv(&p)) * z + Cx(&i) / Cx(&p) = (z + Cx(&i)) / Cx(&p)`
         (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[CX_INV] THEN CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC LIM_COMPLEX_POW THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPLEX_POW_ONE; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  REWRITE_TAC[CPRODUCT_CONST_NUMSEG; COMPLEX_POW_ONE; COMPLEX_DIV_1;
    COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  EXPAND_TAC "d" THEN REWRITE_TAC[COMPLEX_POW_DIV] THEN
  MP_TAC(SPEC_ALL LATFUN_NOME_PRODUCT) THEN
  ASM_SIMP_TAC[complex_div; CPRODUCT_MUL; CPRODUCT_INV; FINITE_NUMSEG] THEN
  SUBGOAL_THEN
   `~((--Cx(&1)) pow (p - 1) = Cx(&0)) /\
    ~(nome (&1) z pow (p + 1) = Cx(&0)) /\
    ~(nome (&1) (Cx(&p) * z) = Cx(&0)) /\
    ~(modular_discriminant z pow (p + 1) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ; MODULAR_DISCRIMINANT_NONZERO] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`(--Cx(&1)) pow (p - 1)`,`c:complex`;
    `nome (&1) z pow (p + 1)`,`nz:complex`;
    `nome (&1) (Cx(&p) * z)`,`n1:complex`;
    `modular_discriminant z pow (p + 1)`,`dz:complex`;
    `modular_discriminant(Cx(&p) * z)`,`d1:complex`;
    `cproduct (0..p-1) (\i. nome (&1) ((z + Cx(&i)) * inv(Cx(&p))))`,
    `pn:complex`;
    `cproduct (0..p-1)
       (\i. modular_discriminant((z + Cx(&i)) * inv(Cx(&p))))`,
    `pd:complex`] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The product of Delta(L) / Delta(L2) over the sublattices L2 of index p of *)
(* L = a (Z z + Z), in terms of z. The sublattices are a (Z p z + Z) and     *)
(* a (Z (z + i) + Z p), i < p; they are p + 1 lattices, so that the product  *)
(* is one over the indices 0..p.                                             *)
(* ------------------------------------------------------------------------- *)

let LATFUN_SUBLATTICES_TAU = prove
 (`!p a z.
        prime p /\ ~(a = Cx(&0)) /\ z IN upper_halfplane
        ==> cproduct {L2 | cyclic_sublattice p L2 (period_lattice (a * z) a)}
                     (\L2. lattice_delta(period_lattice (a * z) a) /
                           lattice_delta L2) =
            Cx(&p) pow (12 * p) * modular_discriminant z pow (p + 1) /
            (modular_discriminant(Cx(&p) * z) *
             cproduct (0..p-1)
               (\i. modular_discriminant((z + Cx(&i)) / Cx(&p))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC
   `h = \i. if i = p then period_lattice (a * Cx(&p) * z) a
            else period_lattice (a * (z + Cx(&i))) (a * Cx(&p))` THEN
  SUBGOAL_THEN
   `{L2 | cyclic_sublattice p L2 (period_lattice (a * z) a)} =
    IMAGE (h:num->complex->bool) (0..p)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `L2:complex->bool` THEN
    ASM_SIMP_TAC[LATTICE_SUBLATTICES_PRIME] THEN
    EXPAND_TAC "h" THEN EQ_TAC THENL
     [STRIP_TAC THENL
       [EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[LE_REFL];
        EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[LT_IMP_LE; LT_IMP_NE]];
      DISCH_THEN(X_CHOOSE_THEN `i:num` MP_TAC) THEN
      ASM_CASES_TAC `i:num = p` THEN ASM_REWRITE_TAC[] THENL
       [SIMP_TAC[];
        STRIP_TAC THEN DISJ2_TAC THEN EXISTS_TAC `i:num` THEN
        ASM_REWRITE_TAC[LT_LE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN 0..p /\ j IN 0..p /\ (h:num->complex->bool) i = h j
          ==> i = j`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `period_lattice (a * z) a`]
      LATTICE_SUBLATTICES_PRIME_CARD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_LATTICE_TAU] THEN
      MAP_EVERY EXISTS_TAC [`a:complex`; `z:complex`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[HAS_SIZE; CARD_IMAGE_EQ_INJ; FINITE_NUMSEG; CARD_NUMSEG;
      SUB_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:num->complex->bool`;
    `\L2. lattice_delta(period_lattice (a * z) a) / lattice_delta L2`;
    `0..p`] CPRODUCT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES_RIGHT; LE_0; LT_NZ] THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `cproduct (0..p-1)
      ((\L2. lattice_delta(period_lattice (a * z) a) / lattice_delta L2) o
       (h:num->complex->bool)) =
    cproduct (0..p-1)
      (\i. Cx(&p) pow 12 * modular_discriminant z /
           modular_discriminant((z + Cx(&i)) / Cx(&p)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0; o_THM] THEN
    ASM_SMT_TAC[LATTICE_DELTA_SUBLATTICE_TAU];
    ALL_TAC] THEN
  EXPAND_TAC "h" THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LATTICE_DELTA_SUBLATTICE_TAU] THEN
  SIMP_TAC[complex_div; CPRODUCT_MUL; CPRODUCT_INV; FINITE_NUMSEG] THEN
  REWRITE_TAC[CPRODUCT_CONST_NUMSEG; SUB_0] THEN
  ASM_SIMP_TAC[SUB_ADD; LE_1] THEN
  REWRITE_TAC[COMPLEX_POW_POW; COMPLEX_POW_ADD; COMPLEX_POW_1;
              COMPLEX_INV_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Invariance under the modular group: for a matrix g with the second row    *)
(* c, d the lattice Z z + Z is (c z + d) (Z g(z) + Z), and the product over  *)
(* the sublattices of index p is the same for both points.                   *)
(* ------------------------------------------------------------------------- *)

let LATFUN_INVARIANT = prove
 (`!p g z.
        prime p /\ g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> (modular_discriminant(Cx(&p) * fractional_linear g z) *
             cproduct (0..p-1)
               (\i. modular_discriminant
                     ((fractional_linear g z + Cx(&i)) / Cx(&p)))) /
            modular_discriminant(fractional_linear g z) pow (p + 1) =
            (modular_discriminant(Cx(&p) * z) *
             cproduct (0..p-1)
               (\i. modular_discriminant((z + Cx(&i)) / Cx(&p)))) /
            modular_discriminant z pow (p + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `fractional_linear g z IN upper_halfplane` MP_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  ABBREV_TAC `w = fractional_linear g z` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`Cx(&1)`; `z:complex`; `Cx(&1) * automorphy_factor g z`; `w:complex`]
   LATTICE_TAU_EQ) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `Cx(&1)`; `z:complex`] LATFUN_SUBLATTICES_TAU) THEN
  MP_TAC(SPECL [`p:num`; `automorphy_factor g z`; `w:complex`]
    LATFUN_SUBLATTICES_TAU) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_SMT_TAC[COMPLEX_INV_DIV; COMPLEX_EQ_MUL_LCANCEL;
    COMPLEX_POW_EQ_0; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The product formula: the function above is invariant under the modular    *)
(* group, holomorphic and bounded at +i oo, hence constant, and the constant *)
(* is its limit (-1)^(p - 1).                                                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DISCRIMINANT_SUBLATTICES = prove
 (`!p z. prime p /\ z IN upper_halfplane
         ==> modular_discriminant(Cx(&p) * z) *
             cproduct (0..p-1)
                      (\i. modular_discriminant((z + Cx(&i)) / Cx(&p))) =
             (if p = 2 then --Cx(&1) else Cx(&1)) *
             modular_discriminant z pow (p + 1)`,
  GEN_TAC THEN ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC
   `f = \z. (modular_discriminant(Cx(&p) * z) *
             cproduct (0..p-1)
               (\i. modular_discriminant((z + Cx(&i)) / Cx(&p)))) /
            modular_discriminant z pow (p + 1)` THEN
  SUBGOAL_THEN `(f --> (--Cx(&1)) pow (p - 1)) at_im_posinfinity`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC LATFUN_LIMIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL MODULAR_INVARIANT_BOUNDED_CONSTANT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LATFUN_HOLOMORPHIC; LATFUN_INVARIANT;
     LIM_IMP_EVENTUALLY_BOUNDED];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  SUBGOAL_THEN `c = (--Cx(&1)) pow (p - 1)` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[LIM_UNIQUE; TRIVIAL_LIMIT_AT_IM_POSINFINITY; LIM_EVENTUALLY;
      EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE; EVENTUALLY_MONO];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "f" THEN
  SUBGOAL_THEN
   `(--Cx(&1)) pow (p - 1) = if p = 2 then --Cx(&1) else Cx(&1)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[PRIME_ODD; COMPLEX_POW_NEG; COMPLEX_POW_ONE;
     EVEN_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(modular_discriminant z pow (p + 1) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;
