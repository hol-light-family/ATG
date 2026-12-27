(* ========================================================================= *)
(* Pairs of lattices with a cyclic quotient and the points of the upper      *)
(* half-plane modulo Gamma_0(M).                                             *)
(*                                                                           *)
(* A lattice in the complex numbers is a (Z z + Z) for a point z of the      *)
(* upper half-plane, and z is determined by the lattice up to the modular    *)
(* group: b (Z w + Z) = a (Z z + Z) iff w = g z and b = a (c z + d) for a    *)
(* matrix g of the modular group with second row c, d (LATTICE_TAU_EQ).      *)
(* This file has the same for a pair of lattices L in L' with L' / L cyclic  *)
(* of order M (cyclic_sublattice M L L' of Modular/complex_lattices.ml),     *)
(* where Gamma_0(M) (congruence_subgroup_0 M) takes the place of the         *)
(* modular group:                                                            *)
(*                                                                           *)
(*   lattice_pair_tau M L L' z   z is in the upper half-plane and            *)
(*                               L = a (Z z + Z), L' = a (Z z + Z / M) for   *)
(*                               some complex number a not 0                 *)
(*                                                                           *)
(* In terms of elliptic curves, z is the point of the upper half-plane       *)
(* modulo Gamma_0(M) that belongs to the curve C / L with its cyclic         *)
(* subgroup L' / L of order M. Lattices are sets: period_lattice w1 w2 is    *)
(* Z w1 + Z w2 (Modular/weierstrass.ml), c L is IMAGE (\x. c * x) L and the  *)
(* complex conjugate of L is IMAGE cnj L. Where M > 0 is needed it is        *)
(* assumed.                                                                  *)
(*                                                                           *)
(* Main results:                                                             *)
(*   LATTICE_PAIR_TAU_EXISTS: a pair with a cyclic quotient of order M has a *)
(*     point.                                                                *)
(*   LATTICE_PAIR_TAU_UNIQUE, LATTICE_PAIR_TAU_ORBIT: the points of a pair   *)
(*     are one orbit of Gamma_0(M).                                          *)
(*   LATTICE_PAIR_TAU_SCALE, LATTICE_PAIR_TAU_CNJ, LATTICE_PAIR_TAU_FRICKE:  *)
(*     the pair (c L, c L') has the points of (L, L'); the pair of the       *)
(*     conjugate lattices has the point -cnj z; the pair (M L', L) has the   *)
(*     point -1 / (M z) (the Fricke involution).                             *)
(*   LATTICE_PAIR_TAU_SPLIT: for M = d e and a subgroup L1 between L and L'  *)
(*     with d L1 in L and e L' in L1, the pair (L, L1) has order d and the   *)
(*     point z, and the pair (L1, L') has order e and the point d z.         *)
(*   LATTICE_SUBLATTICES_PRIME, LATTICE_SUBLATTICES_PRIME_CARD: for a prime  *)
(*     p the sublattices of index p of a (Z z + Z) are a (Z p z + Z) and     *)
(*     a (Z (z + i) + Z p) for i < p, and these are p + 1 lattices.          *)
(*   LATTICE_PAIR_SUBLATTICE: for p prime to M, sublattices L2 of L and L3   *)
(*     of L' of index p with L2 in L3 are the same one of these p + 1        *)
(*     choices in L and in L'.                                               *)
(*                                                                           *)
(* Sources: Diamond and Shurman, "A First Course in Modular Forms", section  *)
(* 1.5 (pairs and the points modulo Gamma_0(M)); Serre, "A Course in         *)
(* Arithmetic", chapter VII, section 5 (the sublattices of index p); Lang,   *)
(* "Elliptic Functions", chapter 5 (sublattices with a cyclic quotient).     *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 27 theorems of this file are kept.  *)

needs "Modular/complex_lattices.ml";;
needs "Modular/congruence.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The point of a pair of lattices.                                          *)
(* ------------------------------------------------------------------------- *)

let lattice_pair_tau = new_definition
 `lattice_pair_tau (M:num) (L:complex->bool) (L':complex->bool)
                   (z:complex) <=>
        z IN upper_halfplane /\
        ?a. ~(a = Cx(&0)) /\
            L = period_lattice (a * z) a /\
            L' = period_lattice (a * z) (a / Cx(&M))`;;

(* ------------------------------------------------------------------------- *)
(* Bases a z, a / M; coordinates; subgroups; shifts and conjugation.         *)
(* ------------------------------------------------------------------------- *)

let LPAIR_BASIS = prove
 (`!a z M. ~(a = Cx(&0)) /\ ~(Im z = &0) /\ ~(M = 0)
           ==> lattice_basis (a * z) (a / Cx(&M))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[LATTICE_BASIS_SYM] THEN
  REWRITE_TAC[lattice_basis] THEN
  SUBGOAL_THEN `~(Cx(&M) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[IM_MUL_CX; REAL_ENTIRE; REAL_OF_NUM_EQ; COMPLEX_FIELD
   `~(a = Cx(&0)) /\ ~(m = Cx(&0)) ==> (a * z) / (a / m) = m * z`] THEN
  MAP_EVERY UNDISCH_TAC [`~(a = Cx(&0))`; `~(Cx(&M) = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

let LPAIR_BASIS_1 = prove
 (`!a z. ~(a = Cx(&0)) /\ ~(Im z = &0) ==> lattice_basis (a * z) a`,
  MATCH_ACCEPT_TAC CLAT_BASIS_TAU);;

let LPAIR_COORD_EQ = prove
 (`!w1 w2 m n m' n'.
        lattice_basis w1 w2 /\
        Cx(real_of_int m) * w1 + Cx(real_of_int n) * w2 =
        Cx(real_of_int m') * w1 + Cx(real_of_int n') * w2
        ==> m = m' /\ n = n'`,
  ASM_SMT_TAC[LATTICE_POINT; LATTICE_POINT_INJ]);;

let LPAIR_SHIFT = prove
 (`!w1 w2 n. period_lattice (w1 + Cx(real_of_int n) * w2) w2 =
             period_lattice w1 w2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_PERIOD_LATTICE; LATTICE_POINT] THEN
  X_GEN_TAC `x:complex` THEN EQ_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `k:int`] THEN DISCH_THEN SUBST1_TAC THENL
   [MAP_EVERY EXISTS_TAC [`m:int`; `m * n + k:int`];
    MAP_EVERY EXISTS_TAC [`m:int`; `k - m * n:int`]] THEN
  REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; CX_ADD; CX_SUB; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let LPAIR_CNJ = prove
 (`!w1 w2. IMAGE cnj (period_lattice w1 w2) =
           period_lattice (cnj w1) (cnj w2)`,
  MATCH_ACCEPT_TAC CLAT_PERIOD_LATTICE_CNJ);;

(* ------------------------------------------------------------------------- *)
(* Two normal forms a (Z z + Z) and b (Z w + Z) of one lattice: w = g z and  *)
(* b = a (c z + d) for a matrix g of the modular group.                      *)
(* ------------------------------------------------------------------------- *)

let LATTICE_TAU_EQ = prove
 (`!a z b w.
        ~(a = Cx(&0)) /\ ~(b = Cx(&0)) /\
        z IN upper_halfplane /\ w IN upper_halfplane
        ==> (period_lattice (b * w) b = period_lattice (a * z) a <=>
             ?g. g IN group_carrier modular_group /\
                 w = fractional_linear g z /\
                 b = a * automorphy_factor g z)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lattice_basis (a * z) a /\ lattice_basis (b * w) b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LPAIR_BASIS_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a * z:complex`; `a:complex`; `b * w:complex`; `b:complex`]
    PERIOD_LATTICE_EQ_BASES) THEN
  ASM_REWRITE_TAC[LATTICE_POINT] THEN DISCH_THEN SUBST1_TAC THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`A:int`; `B:int`; `C:int`; `D:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mat2 A C B D:int^2^2` THEN
    REWRITE_TAC[IN_MODULAR_GROUP_MAT2; FRACTIONAL_LINEAR_MAT2;
                AUTOMORPHY_FACTOR_MAT2] THEN
    MATCH_MP_TAC(TAUT `(q /\ r) /\ (q ==> p) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`b * w = Cx(real_of_int A) * a * z + Cx(real_of_int C) * a`;
        `b = Cx(real_of_int B) * a * z + Cx(real_of_int D) * a`;
        `~(a = Cx(&0))`; `~(b = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      DISCH_TAC] THEN
    MP_TAC(SPECL [`ring_mat2 A C B D:int^2^2`; `z:complex`]
      IM_FRACTIONAL_LINEAR) THEN
    REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2;
                INTEGER_MATRIX_DET_MAT2] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBST1_TAC(INT_ARITH `A * D - C * B:int = A * D - B * C`) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SMT_TAC[REAL_LE_DIV; REAL_POW_LE; NORM_POS_LE];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`A:int`; `B:int`; `C:int`; `D:int`] THEN
    REWRITE_TAC[IN_MODULAR_GROUP_MAT2; FRACTIONAL_LINEAR_MAT2;
                AUTOMORPHY_FACTOR_MAT2] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`A:int`; `C:int`; `B:int`; `D:int`] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      MAP_EVERY UNDISCH_TAC
       [`w = (Cx(real_of_int A) * z + Cx(real_of_int B)) /
            (Cx(real_of_int C) * z + Cx(real_of_int D))`;
        `b = a * (Cx(real_of_int C) * z + Cx(real_of_int D))`;
        `~(a = Cx(&0))`; `~(b = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* A pair with a cyclic quotient of order M has a point.                     *)
(* ------------------------------------------------------------------------- *)

let LATTICE_PAIR_TAU_EXISTS = prove
 (`!M L L'. ~(M = 0) /\ cyclic_sublattice M L L'
            ==> ?z. lattice_pair_tau M L L' z`,
  REWRITE_TAC[cyclic_sublattice; lattice_pair_tau; IN_UPPER_HALFPLANE] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN SUBST1_TAC)) THEN
  ONCE_REWRITE_TAC[GSYM LATTICE_BASIS_SYM] THEN
  REWRITE_TAC[lattice_basis] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&M) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Im(w1 / (Cx(&M) * w2)) = &0)` MP_TAC THENL
   [SUBGOAL_THEN `w1 / (Cx(&M) * w2) = w1 / w2 / Cx(&M)` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~(w2 = Cx(&0))`; `~(Cx(&M) = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      ASM_REWRITE_TAC[IM_DIV_CX; REAL_DIV_EQ_0; REAL_OF_NUM_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&M) * w2) * w1 / (Cx(&M) * w2) = w1 /\
    (Cx(&M) * w2) * --(w1 / (Cx(&M) * w2)) = --w1 /\
    (Cx(&M) * w2) / Cx(&M) = w2 /\
    ~(Cx(&M) * w2 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(w2 = Cx(&0))`; `~(Cx(&M) = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[IM_NEG; PERIOD_LATTICE_NEG_BASIS]);;

(* ------------------------------------------------------------------------- *)
(* The point of a pair is unique modulo Gamma_0(M), and the points of a pair *)
(* are a whole orbit of Gamma_0(M).                                          *)
(* ------------------------------------------------------------------------- *)

let LATTICE_PAIR_TAU_UNIQUE = prove
 (`!M L L' z w.
        ~(M = 0) /\ lattice_pair_tau M L L' z /\ lattice_pair_tau M L L' w
        ==> ?g. g IN congruence_subgroup_0 M /\ w = fractional_linear g z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lattice_pair_tau] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:complex` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:complex` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `period_lattice (b * w) b = period_lattice (a * z) a /\
    period_lattice (b * w) (b / Cx(&M)) =
    period_lattice (a * z) (a / Cx(&M))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `b / Cx(&M) IN period_lattice (a * z) (a / Cx(&M))`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[PERIOD_LATTICE_BASIS];
    ALL_TAC] THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(Cx(&M) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL LATTICE_TAU_EQ) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`A:int`; `B:int`; `C:int`; `D:int`] THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; AUTOMORPHY_FACTOR_MAT2] THEN
  STRIP_TAC THEN EXISTS_TAC `ring_mat2 A B C D:int^2^2` THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MP_TAC(SPECL [`a * z:complex`; `a:complex`; `C:int`; `D:int`;
                `&M * m:int`; `n:int`] LPAIR_COORD_EQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LPAIR_BASIS_1 THEN
      ASM_MESON_TAC[IN_UPPER_HALFPLANE; REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
    MAP_EVERY UNDISCH_TAC
     [`b / Cx(&M) =
       Cx(real_of_int m) * a * z + Cx(real_of_int n) * a / Cx(&M)`;
      `b = a * (Cx(real_of_int C) * z + Cx(real_of_int D))`;
      `~(Cx(&M) = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN CONV_TAC INTEGER_RULE]);;

let LATTICE_PAIR_TAU_ORBIT = prove
 (`!M L L' z g.
        ~(M = 0) /\ lattice_pair_tau M L L' z /\ g IN congruence_subgroup_0 M
        ==> lattice_pair_tau M L L' (fractional_linear g z)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`A:int`; `B:int`; `C:int`; `D:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; lattice_pair_tau] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST1_TAC))))
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `C':int` THEN DISCH_THEN SUBST_ALL_TAC THEN
  ABBREV_TAC `g:int^2^2 = ring_mat2 A B (&M * C') D` THEN
  SUBGOAL_THEN `(g:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2]; ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&M) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE] THEN
  EXISTS_TAC `a * automorphy_factor g z` THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN CONJ_TAC THEN
  CONV_TAC SYM_CONV THENL
   [ASM_SMT_TAC[LATTICE_TAU_EQ; COMPLEX_ENTIRE;
      FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    MP_TAC(SPECL
     [`a * z:complex`; `a / Cx(&M)`;
      `(a * automorphy_factor g z) * fractional_linear g z`;
      `(a * automorphy_factor g z) / Cx(&M)`] PERIOD_LATTICE_EQ_BASES) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC LPAIR_BASIS THEN
      ASM_MESON_TAC[IN_UPPER_HALFPLANE; REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [ALL_TAC; SIMP_TAC[]] THEN
    MAP_EVERY EXISTS_TAC [`A:int`; `C':int`; `&M * B:int`; `D:int`] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `~(automorphy_factor g z = Cx(&0))` THEN
    UNDISCH_TAC `~(Cx(&M) = Cx(&0))` THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[LATTICE_POINT; FRACTIONAL_LINEAR_MAT2;
                AUTOMORPHY_FACTOR_MAT2; int_mul_th; int_of_num_th; CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Homothety, complex conjugation and the Fricke involution.                 *)
(* ------------------------------------------------------------------------- *)

let LATTICE_PAIR_TAU_SCALE = prove
 (`!M c L L' z.
        ~(c = Cx(&0)) /\ lattice_pair_tau M L L' z
        ==> lattice_pair_tau M (IMAGE (\x. c * x) L) (IMAGE (\x. c * x) L') z`,
  REWRITE_TAC[lattice_pair_tau] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `c * a:complex` THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; GSYM PERIOD_LATTICE_SCALE; COMPLEX_MUL_ASSOC;
    complex_div]);;

let LATTICE_PAIR_TAU_CNJ = prove
 (`!M L L' z.
        lattice_pair_tau M L L' z
        ==> lattice_pair_tau M (IMAGE cnj L) (IMAGE cnj L') (--cnj z)`,
  ASM_SMT_TAC[lattice_pair_tau; IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ;
    CNJ_EQ_0; LPAIR_CNJ; CNJ_MUL; CNJ_DIV; CNJ_CX;
    COMPLEX_MUL_RNEG; PERIOD_LATTICE_NEG_BASIS]);;

let LATTICE_PAIR_TAU_FRICKE = prove
 (`!M L L' z.
        ~(M = 0) /\ lattice_pair_tau M L L' z
        ==> lattice_pair_tau M (IMAGE (\x. Cx(&M) * x) L') L
                             (--inv(Cx(&M) * z))`,
  REWRITE_TAC[lattice_pair_tau; IN_UPPER_HALFPLANE] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[IM_NEG; IM_COMPLEX_INV_LT_0; IM_MUL_CX;
     REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&M) = Cx(&0)) /\ ~(z = Cx(&0))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_INJ; IM_CX];
    ALL_TAC] THEN
  EXISTS_TAC `a * Cx(&M) * z` THEN
  SUBGOAL_THEN
   `(a * Cx(&M) * z) * --inv(Cx(&M) * z) = --a /\
    (a * Cx(&M) * z) / Cx(&M) = a * z /\
    Cx(&M) * a / Cx(&M) = a /\
    Cx(&M) * a * z = a * Cx(&M) * z /\
    ~(a * Cx(&M) * z = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(a = Cx(&0))`; `~(z = Cx(&0))`; `~(Cx(&M) = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM PERIOD_LATTICE_SCALE; PERIOD_LATTICE_NEG_BASIS] THEN
  CONJ_TAC THEN MATCH_ACCEPT_TAC PERIOD_LATTICE_SYM);;

(* ------------------------------------------------------------------------- *)
(* A lattice between the two lattices of a pair: if L in L1 in L' with       *)
(* d L1 in L and e L' in L1, where the pair (L,L') has order d e, then the   *)
(* pairs (L,L1) and (L1,L') have orders d and e and the points z and d z.   *)
(* ------------------------------------------------------------------------- *)

let LATTICE_PAIR_TAU_SPLIT = prove
 (`!d e L L1 L' z.
        ~(d = 0) /\ ~(e = 0) /\ lattice_pair_tau (d * e) L L' z /\
        L SUBSET L1 /\ L1 SUBSET L' /\
        (!x y. x IN L1 /\ y IN L1 ==> x - y IN L1) /\
        (!x. x IN L1 ==> Cx(&d) * x IN L) /\
        (!x. x IN L' ==> Cx(&e) * x IN L1)
        ==> lattice_pair_tau d L L1 z /\
            lattice_pair_tau e L1 L' (Cx(&d) * z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lattice_pair_tau; IN_UPPER_HALFPLANE] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(Cx(&d) = Cx(&0)) /\ ~(Cx(&e) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `L1 = period_lattice (a * z) (a / Cx(&d))` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `x IN period_lattice (a * z) (a / Cx(&(d * e))) /\
        Cx(&d) * x IN period_lattice (a * z) a`
      MP_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int` ASSUME_TAC))
       (X_CHOOSE_THEN `m':int` (X_CHOOSE_THEN `n':int` ASSUME_TAC))) THEN
      MP_TAC(SPECL
       [`a * z:complex`; `a / Cx(&(d * e))`; `&d * m:int`; `&d * n:int`;
        `m':int`; `&d * &e * n':int`] LPAIR_COORD_EQ) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [ASM_SIMP_TAC[LPAIR_BASIS; REAL_LT_IMP_NZ; MULT_EQ_0];
          ALL_TAC] THEN
        POP_ASSUM MP_TAC THEN POP_ASSUM SUBST1_TAC THEN
        REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL;
                    GSYM REAL_OF_NUM_MUL] THEN
        MAP_EVERY UNDISCH_TAC
         [`~(Cx(&d) = Cx(&0))`; `~(Cx(&e) = Cx(&0))`] THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      MAP_EVERY EXISTS_TAC [`m:int`; `n':int`] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
      REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL;
                  GSYM REAL_OF_NUM_MUL] THEN
      MAP_EVERY UNDISCH_TAC
       [`~(Cx(&d) = Cx(&0))`; `~(Cx(&e) = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC CLAT_PERIOD_LATTICE_SUBSET THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        REWRITE_TAC[PERIOD_LATTICE_BASIS];
        SUBGOAL_THEN `a / Cx(&d) = Cx(&e) * a / Cx(&(d * e))`
        SUBST1_TAC THENL
         [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
          MAP_EVERY UNDISCH_TAC
           [`~(Cx(&d) = Cx(&0))`; `~(Cx(&e) = Cx(&0))`] THEN
          CONV_TAC COMPLEX_FIELD;
          ASM_SIMP_TAC[PERIOD_LATTICE_BASIS]]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IM_MUL_CX] THEN CONJ_TAC THENL
   [EXISTS_TAC `a:complex` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  EXISTS_TAC `a / Cx(&d)` THEN
  SUBGOAL_THEN
   `~(a / Cx(&d) = Cx(&0)) /\
    a / Cx(&d) * Cx(&d) * z = a * z /\
    a / Cx(&d) / Cx(&e) = a / Cx(&(d * e))`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(a = Cx(&0))`; `~(Cx(&d) = Cx(&0))`; `~(Cx(&e) = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A sublattice L of L' with cyclic quotient of order M is a subgroup of L'  *)
(* that contains M L'; for M > 1 it is neither L' nor M L'.                  *)
(* ------------------------------------------------------------------------- *)

let LPAIR_NUM_DIVIDES = prove
 (`!a b m:int. m * &a = &b ==> a divides b`,
  ASM_SMT_TAC[num_divides; int_divides]);;

let LPAIR_CYCLIC_IMP = prove
 (`!M L L'.
        cyclic_sublattice M L L'
        ==> L SUBSET L' /\
            (!x y. x IN L /\ y IN L ==> x - y IN L) /\
            (!x. x IN L' ==> Cx(&M) * x IN L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclic_sublattice; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[PERIOD_LATTICE_SUB] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CLAT_PERIOD_LATTICE_SUBSET THEN
    REWRITE_TAC[PERIOD_LATTICE_SUB; PERIOD_LATTICE_BASIS] THEN
    REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT] THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `&M:int`] THEN
    REWRITE_TAC[int_of_num_th] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`&M * m:int`; `n:int`] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
    CONV_TAC COMPLEX_RING]);;

let LPAIR_CYCLIC_PROPER = prove
 (`!M L L'.
        2 <= M /\ cyclic_sublattice M L L'
        ==> ~(L = L') /\ ~(L = IMAGE (\x. Cx(&M) * x) L')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclic_sublattice] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST1_TAC)) THEN
  SUBGOAL_THEN `!n:int. ~(n * &M = &1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LPAIR_NUM_DIVIDES; DIVIDES_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM PERIOD_LATTICE_SCALE] THEN CONJ_TAC THENL
   [DISCH_THEN(fun th ->
      MP_TAC(CONJUNCT2(SPEC_ALL PERIOD_LATTICE_BASIS)) THEN
      SUBST1_TAC(SYM th)) THEN
    REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; NOT_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `m:int`; `n * &M:int`;
                  `&0:int`; `&1:int`] LPAIR_COORD_EQ);
    DISCH_THEN(fun th ->
      MP_TAC(CONJUNCT1(SPECL [`w1:complex`; `Cx(&M) * w2`]
        PERIOD_LATTICE_BASIS)) THEN
      SUBST1_TAC th) THEN
    REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; NOT_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `m * &M:int`; `n * &M:int`;
                  `&1:int`; `&0:int`] LPAIR_COORD_EQ)] THEN
  ASM_REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The subgroups H with p L in H in L for a lattice L and a prime p: L, p L  *)
(* and p + 1 others, read off the Hermite basis of H.                        *)
(* ------------------------------------------------------------------------- *)

let LPAIR_HERMITE = prove
 (`!w1 w2 A B E x y.
        lattice_basis w1 w2
        ==> (lattice_point w1 w2 (x,y) IN
             period_lattice (Cx(&A) * w1) (Cx(&B) * w1 + Cx(&E) * w2) <=>
             ?m n. m * &A + n * &B = x /\ n * &E = y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT] THEN
  EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`m:int`; `n:int`] THEN
    MATCH_MP_TAC LPAIR_COORD_EQ THEN
    MAP_EVERY EXISTS_TAC [`w1:complex`; `w2:complex`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    MAP_EVERY EXISTS_TAC [`m:int`; `n:int`]] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let LPAIR_PRIME_SUBGROUPS = prove
 (`!p w1 w2 H.
        prime p /\ lattice_basis w1 w2 /\ H SUBSET period_lattice w1 w2 /\
        (!x y. x IN H /\ y IN H ==> x - y IN H) /\
        (!x. x IN period_lattice w1 w2 ==> Cx(&p) * x IN H)
        ==> H = period_lattice w1 w2 \/
            H = IMAGE (\x. Cx(&p) * x) (period_lattice w1 w2) \/
            H = period_lattice w1 (Cx(&p) * w2) \/
            ?i. i < p /\
                H = period_lattice (Cx(&p) * w1) (Cx(&i) * w1 + w2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `lattice_point w1 w2 (&p,&0) IN H /\ lattice_point w1 w2 (&0,&p) IN H`
  MP_TAC THENL
   [ASM_SMT_TAC[LATTICE_POINT; int_of_num_th; COMPLEX_MUL_LZERO;
     COMPLEX_ADD_LID; COMPLEX_ADD_RID; PERIOD_LATTICE_BASIS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `H:complex->bool`; `p:num`]
    COMPLEX_SUBLATTICE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PERIOD_LATTICE_BASIS] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:num` (X_CHOOSE_THEN `B:num`
   (X_CHOOSE_THEN `E:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))) THEN
  ASM_SIMP_TAC[LPAIR_HERMITE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m1:int` (X_CHOOSE_THEN `n1:int` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `m2:int` (X_CHOOSE_THEN `n2:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(A:num) divides p /\ (E:num) divides p`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LPAIR_NUM_DIVIDES; INT_ENTIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A = 1 \/ A = p) /\ (E = 1 \/ E = p)` MP_TAC THENL
   [ASM_MESON_TAC[prime]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (DISJ_CASES_THEN SUBST_ALL_TAC) (DISJ_CASES_THEN SUBST_ALL_TAC)) THENL
   [ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    ASM_SMT_TAC[COMPLEX_MUL_LID];
    SUBGOAL_THEN `B = 0` SUBST_ALL_TAC THENL
     [MP_TAC(SPECL [`p:num`; `B:num`] DIVIDES_LE) THEN ANTS_TAC THENL
       [MATCH_MP_TAC LPAIR_NUM_DIVIDES THEN EXISTS_TAC `--m2:int` THEN
        SUBGOAL_THEN `n2:int = &1` SUBST_ALL_TAC THENL
         [MAP_EVERY UNDISCH_TAC [`n2 * &p:int = &p`; `~(p = 0)`] THEN
          REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN CONV_TAC INT_RING;
          UNDISCH_TAC `m2 * &p + &1 * &B:int = &0` THEN INT_ARITH_TAC];
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; PERIOD_LATTICE_SCALE]]);;

(* ------------------------------------------------------------------------- *)
(* The sublattices of index p of a (Z z + Z): a (Z p z + Z) and the lattices *)
(* a (Z (z + i) + Z p) for i < p; which points x a z + y a they contain.     *)
(* ------------------------------------------------------------------------- *)

let LPAIR_IN_DILATED = prove
 (`!a z p x y.
        ~(a = Cx(&0)) /\ ~(Im z = &0)
        ==> (a * (Cx(real_of_int x) * z + Cx(real_of_int y)) IN
             period_lattice (a * Cx(&p) * z) a <=>
             &p divides x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; int_divides] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `m:int` THEN
    MP_TAC(SPECL [`a * z:complex`; `a:complex`; `x:int`; `y:int`;
                  `&p * m:int`; `n:int`] LPAIR_COORD_EQ) THEN
    ASM_SIMP_TAC[LPAIR_BASIS_1] THEN ANTS_TAC THENL
     [REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
      SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `m:int` SUBST1_TAC) THEN
    MAP_EVERY EXISTS_TAC [`m:int`; `y:int`] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
    CONV_TAC COMPLEX_RING]);;

let LPAIR_IN_SHEARED = prove
 (`!a z p i x y.
        ~(a = Cx(&0)) /\ ~(Im z = &0)
        ==> (a * (Cx(real_of_int x) * z + Cx(real_of_int y)) IN
             period_lattice (a * (z + Cx(&i))) (a * Cx(&p)) <=>
             (y == x * &i) (mod &p))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; int_congruent] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `n:int` THEN
    MP_TAC(SPECL [`a * z:complex`; `a:complex`; `x:int`; `y:int`;
                  `m:int`; `m * &i + n * &p:int`] LPAIR_COORD_EQ) THEN
    ASM_SIMP_TAC[LPAIR_BASIS_1] THEN ANTS_TAC THENL
     [REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN INT_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `n:int` (SUBST1_TAC o MATCH_MP (INT_ARITH
     `y - x * i:int = p * n ==> y = x * i + n * p`))) THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `n:int`] THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
    CONV_TAC COMPLEX_RING]);;

let LPAIR_SHIFT_NUM = prove
 (`!a z i. period_lattice (a * (z + Cx(&i))) a = period_lattice (a * z) a`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `a * (z + Cx(&i)) = a * z + Cx(real_of_int(&i)) * a`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_of_num_th] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[LPAIR_SHIFT]]);;

let LATTICE_SUBLATTICES_PRIME = prove
 (`!p a z L2.
        prime p /\ ~(a = Cx(&0)) /\ z IN upper_halfplane
        ==> (cyclic_sublattice p L2 (period_lattice (a * z) a) <=>
             L2 = period_lattice (a * Cx(&p) * z) a \/
             ?i. i < p /\
                 L2 = period_lattice (a * (z + Cx(&i))) (a * Cx(&p)))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lattice_basis a (a * z)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LATTICE_BASIS_SYM; LPAIR_BASIS_1];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `L2:complex->bool`; `period_lattice (a * z) a`]
      LPAIR_CYCLIC_PROPER) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `a:complex`; `a * z:complex`; `L2:complex->bool`]
      LPAIR_PRIME_SUBGROUPS) THEN
    SUBST1_TAC(SPECL [`a * z:complex`; `a:complex`] PERIOD_LATTICE_SYM) THEN
    ASM_SIMP_TAC[LPAIR_CYCLIC_IMP; PRIME_GE_2] THEN STRIP_TAC THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(COMPLEX_RING `Cx(&p) * a * z = a * Cx(&p) * z`) THEN
      MATCH_ACCEPT_TAC PERIOD_LATTICE_SYM;
      DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(COMPLEX_RING `Cx(&i) * a + a * z = a * (z + Cx(&i))`) THEN
      SUBST1_TAC(COMPLEX_RING `Cx(&p) * a = a * Cx(&p)`) THEN
      MATCH_ACCEPT_TAC PERIOD_LATTICE_SYM];
    STRIP_TAC THEN ASM_REWRITE_TAC[cyclic_sublattice] THENL
     [MAP_EVERY EXISTS_TAC [`a:complex`; `a * z:complex`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC PERIOD_LATTICE_SYM; ALL_TAC] THEN
      SUBST1_TAC(COMPLEX_RING `Cx(&p) * a * z = a * Cx(&p) * z`) THEN
      MATCH_ACCEPT_TAC PERIOD_LATTICE_SYM;
      ASM_SMT_TAC[LPAIR_SHIFT_NUM; LPAIR_BASIS_1; IM_ADD; IM_CX;
        COMPLEX_MUL_SYM]]]);;

let LATTICE_SUBLATTICES_PRIME_CARD = prove
 (`!p L. prime p /\ complex_lattice L
         ==> {L2 | cyclic_sublattice p L2 L} HAS_SIZE (p + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_lattice] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP LATTICE_NORMAL_FORM) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `z:complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
  SUBGOAL_THEN
   `{L2 | cyclic_sublattice p L2 (period_lattice (a * z) a)} =
    period_lattice (a * Cx(&p) * z) a INSERT
    IMAGE (\i. period_lattice (a * (z + Cx(&i))) (a * Cx(&p))) {i | i < p}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; IN_INSERT; IN_IMAGE; LATTICE_SUBLATTICES_PRIME;
      IN_UPPER_HALFPLANE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD1; HAS_SIZE_CLAUSES] THEN
  MAP_EVERY EXISTS_TAC
   [`period_lattice (a * Cx(&p) * z) a`;
    `IMAGE (\i. period_lattice (a * (z + Cx(&i))) (a * Cx(&p)))
           {i | i < p}`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:complex`; `z:complex`; `p:num`; `j:num`;
                  `&1:int`; `&i:int`] LPAIR_IN_SHEARED) THEN
    ASM_SMT_TAC[int_of_num_th; COMPLEX_MUL_LID; PERIOD_LATTICE_BASIS;
      num_congruent; CONG_IMP_EQ];
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; NOT_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:complex`; `z:complex`; `p:num`; `i:num`;
                  `&0:int`; `&1:int`] LPAIR_IN_SHEARED) THEN
    ASM_SMT_TAC[REAL_LT_IMP_NZ; int_of_num_th; COMPLEX_MUL_LZERO;
      COMPLEX_ADD_LID; COMPLEX_MUL_RID; INT_MUL_LZERO; PERIOD_LATTICE_BASIS;
      num_congruent; CONG_0_DIVIDES; DIVIDES_ONE; PRIME_1]]);;

(* ------------------------------------------------------------------------- *)
(* Sublattices of index p of the two lattices of a pair of order M, for a    *)
(* prime p not dividing M: if one contains the other they are of the same    *)
(* kind.                                                                     *)
(* ------------------------------------------------------------------------- *)

let LATTICE_PAIR_SUBLATTICE = prove
 (`!M p a z L2 L3.
        ~(M = 0) /\ prime p /\ coprime(p,M) /\
        ~(a = Cx(&0)) /\ z IN upper_halfplane /\
        cyclic_sublattice p L2 (period_lattice (a * z) a) /\
        cyclic_sublattice p L3 (period_lattice (a * z) (a / Cx(&M))) /\
        L2 SUBSET L3
        ==> L2 = period_lattice (a * Cx(&p) * z) a /\
            L3 = period_lattice (a * Cx(&p) * z) (a / Cx(&M)) \/
            (?i. i < p /\
                 L2 = period_lattice (a * (z + Cx(&i))) (a * Cx(&p)) /\
                 L3 = period_lattice (a * (z + Cx(&i)))
                                     (a * Cx(&p) / Cx(&M)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&M) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(a / Cx(&M) = Cx(&0)) /\ &0 < Im(Cx(&M) * z) /\
    a / Cx(&M) * Cx(&M) * z = a * z`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IM_MUL_CX] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~(a = Cx(&0))`; `~(Cx(&M) = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
      UNDISCH_TAC `~(Cx(&M) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a / Cx(&M)`; `Cx(&M) * z`; `L3:complex->bool`]
    LATTICE_SUBLATTICES_PRIME) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  MP_TAC(SPEC_ALL LATTICE_SUBLATTICES_PRIME) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
   [DISJ1_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(Cx(&M) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    MP_TAC(SPECL [`a / Cx(&M)`; `Cx(&M) * z`; `p:num`; `j:num`;
                  `&0:int`; `&M:int`] LPAIR_IN_SHEARED) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; int_of_num_th; COMPLEX_MUL_LZERO;
      COMPLEX_ADD_LID; INT_MUL_LZERO;
      COMPLEX_FIELD `~(m = Cx(&0)) ==> a / m * m = a`] THEN
    SUBGOAL_THEN
     `a IN period_lattice (a / Cx(&M) * (Cx(&M) * z + Cx(&j)))
                          (a / Cx(&M) * Cx(&p))`
     (fun th -> REWRITE_TAC[th])
    THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      REWRITE_TAC[PERIOD_LATTICE_BASIS];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM num_congruent; CONG_0_DIVIDES] THEN
    ASM_MESON_TAC[coprime; DIVIDES_REFL; PRIME_1];
    MP_TAC(SPECL [`a / Cx(&M)`; `Cx(&M) * z`; `p:num`;
                  `&1:int`; `&M * &i:int`] LPAIR_IN_DILATED) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; int_mul_th; int_of_num_th; COMPLEX_MUL_LID;
      CX_MUL; COMPLEX_FIELD
       `~(m = Cx(&0)) ==> a / m * (m * z + m * i) = a * (z + i)`] THEN
    ASM_SMT_TAC[PERIOD_LATTICE_BASIS; num_divides; DIVIDES_ONE;
      PRIME_1];
    MP_TAC(SPECL [`a / Cx(&M)`; `Cx(&M) * z`; `p:num`; `j:num`;
                  `&1:int`; `&M * &i:int`] LPAIR_IN_SHEARED) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; int_mul_th; int_of_num_th; COMPLEX_MUL_LID;
      CX_MUL; COMPLEX_FIELD
       `~(m = Cx(&0)) ==> a / m * (m * z + m * i) = a * (z + i)`] THEN
    SUBGOAL_THEN
     `a * (z + Cx(&i)) IN
      period_lattice (a / Cx(&M) * (Cx(&M) * z + Cx(&j)))
                     (a / Cx(&M) * Cx(&p))`
     (fun th -> REWRITE_TAC[th])
    THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      REWRITE_TAC[PERIOD_LATTICE_BASIS];
      ALL_TAC] THEN
    REWRITE_TAC[int_congruent; INT_MUL_LID; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `d:int` THEN
    DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN
    REWRITE_TAC[CX_SUB; CX_MUL] THEN DISCH_TAC THEN
    DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `a * (z + Cx(&i)) =
      a / Cx(&M) * (Cx(&M) * z + Cx(&j)) +
      Cx(real_of_int d) * a / Cx(&M) * Cx(&p) /\
      a * Cx(&p) / Cx(&M) = a / Cx(&M) * Cx(&p)`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [POP_ASSUM MP_TAC THEN UNDISCH_TAC `~(Cx(&M) = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[LPAIR_SHIFT]]]);;
