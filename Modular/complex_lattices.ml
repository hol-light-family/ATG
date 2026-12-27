(* ========================================================================= *)
(* Lattices in the complex numbers as sets, and their sublattices.           *)
(*                                                                           *)
(*   complex_lattice L         L = Z w1 + Z w2 for a basis w1, w2            *)
(*                             (lattice_basis and period_lattice of          *)
(*                             Modular/weierstrass.ml)                       *)
(*   cyclic_sublattice M L L'  L' = Z w1 + Z w2 and L = Z w1 + Z M w2 for a  *)
(*                             basis w1, w2 of L': L is a sublattice of L'   *)
(*                             and L' / L is cyclic of order M               *)
(*                                                                           *)
(* A basis is not part of the data of a lattice. Every lattice is            *)
(* a (Z z + Z) with a not zero and z in the upper half-plane                 *)
(* (COMPLEX_LATTICE_TAU); a lattice is a subgroup of the complex numbers and *)
(* not the zero group (COMPLEX_LATTICE_CLOSED). Two bases of one lattice     *)
(* differ by an integer matrix of determinant 1 or -1, and every such matrix *)
(* gives a basis (PERIOD_LATTICE_EQ_BASES).                                  *)
(*                                                                           *)
(* Subgroups of finite index: a subgroup H of Z w1 + Z w2 that contains M w1 *)
(* and M w2 for some M > 0 has the Hermite basis a w1, b w1 + e w2 with      *)
(* a > 0, e > 0 and 0 <= b < a (COMPLEX_SUBLATTICE_BASIS: e generates the    *)
(* second coordinates of the elements of H, and a the first coordinates of   *)
(* those on the line Z w1), so it is a lattice (COMPLEX_LATTICE_SUBGROUP).   *)
(*                                                                           *)
(* The index of L in L' is stated with the set of the cosets y + L, y in L'. *)
(* It is multiplicative in towers of subgroups                               *)
(* (COMPLEX_LATTICE_INDEX_TOWER); the index of Z w1 + Z n w2 in Z w1 + Z w2  *)
(* is n (CLAT_INDEX_BASIC), so that of a lattice in Hermite form is a e      *)
(* (CLAT_INDEX_HERMITE); and the sublattice with the basis a w1 + c w2,      *)
(* b w1 + d w2 has the index |a d - b c| (COMPLEX_SUBLATTICE_INDEX), because *)
(* Im(cnj(v1) v2) is the same up to sign for all bases v1, v2 of one         *)
(* lattice.                                                                  *)
(*                                                                           *)
(* Cyclic quotients: for a cyclic sublattice L of order M of L' both are     *)
(* lattices, M L' is contained in L and the index is M (CYCLIC_SUBLATTICE).  *)
(* The criterion (CYCLIC_SUBLATTICE_EQ): a subgroup L of a lattice L' with   *)
(* M L' contained in L is a cyclic sublattice of order M if and only if for  *)
(* every prime q that divides M neither (M / q) L' is contained in L nor L   *)
(* in q L'. In the proof the entries a, b, e of the Hermite basis of L have  *)
(* no common prime factor, so that some u a + b is prime to e                *)
(* (CLAT_COPRIME_SHIFT) and the vector (u a + b) w1 + e w2 of L is the first *)
(* vector of a basis v1, v2 of L' (CLAT_PRIMITIVE_VECTOR); then              *)
(* L = Z v1 + Z m v2, where m generates the integers n with n v2 in L, and   *)
(* m = M by the first condition (CLAT_ADAPTED_BASIS). For a prime p the two  *)
(* conditions say that L is neither L' nor p L' (CYCLIC_SUBLATTICE_PRIME).   *)
(*                                                                           *)
(* Sources: J.-P. Serre, A Course in Arithmetic, chapter VII, section 5      *)
(* (lattices and their sublattices of a given index); S. Lang, Elliptic      *)
(* Functions, chapter 5 (sublattices with cyclic quotient); H. Cohen, A      *)
(* Course in Computational Algebraic Number Theory, section 2.4 (the Hermite *)
(* normal form).                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 43 theorems of this file are kept.  *)

needs "Library/prime.ml";;
needs "Modular/weierstrass_addition.ml";;
needs "Library/ring_groups.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Modular/modular_group.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Lattices as sets, and sublattices with a cyclic quotient.                 *)
(* ------------------------------------------------------------------------- *)

let complex_lattice = new_definition
 `complex_lattice (L:complex->bool) <=>
        ?w1 w2. lattice_basis w1 w2 /\ L = period_lattice w1 w2`;;

let cyclic_sublattice = new_definition
 `cyclic_sublattice (M:num) (L:complex->bool) (L':complex->bool) <=>
        ?w1 w2. lattice_basis w1 w2 /\
                L' = period_lattice w1 w2 /\
                L = period_lattice w1 (Cx(&M) * w2)`;;

(* ------------------------------------------------------------------------- *)
(* Subgroups of the integers and of the complex numbers: a subgroup of the   *)
(* integers other than 0 is d Z with d > 0; a set of complex numbers that is *)
(* closed under subtraction is closed under the group operations and under   *)
(* multiplication by integers, and contains Z v1 + Z v2 with v1 and v2; two  *)
(* cosets y + H and y' + H are equal if and only if y - y' is in H.          *)
(* ------------------------------------------------------------------------- *)

let CLAT_INT_SUBGROUP = prove
 (`!s:int->bool.
        (!x y. x IN s /\ y IN s ==> x - y IN s) /\
        (?x. x IN s /\ ~(x = &0))
        ==> ?d. ~(d = 0) /\ s = {x | &d divides x}`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x0:int` (CONJUNCTS_THEN2 (LABEL_TAC "x0") ASSUME_TAC))) THEN
  X_CHOOSE_THEN `g:int` STRIP_ASSUME_TAC
   (REWRITE_RULE[cyclic_group] CYCLIC_INTEGER_GROUP) THEN
  MP_TAC(ISPECL [`integer_group`; `s:int->bool`; `g:int`]
    SUBGROUP_OF_CYCLIC_GROUP_EXPLICIT) THEN
  ASM_REWRITE_TAC[subgroup_of; INTEGER_GROUP; SUBSET_UNIV; IN_UNIV;
                  GROUP_ZPOW_INTEGER_GROUP] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[INT_SUB_REFL; INT_ARITH `--x:int = &0 - x`;
                  INT_ARITH `x + y:int = x - (&0 - y)`];
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)] THEN
  EXISTS_TAC `num_of_int(abs(&k * g))` THEN
  SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ZERO;
           INT_DIVIDES_LABS] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "x0" MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[INT_ARITH `(k * n) * g:int = n * k * g`; INT_MUL_RZERO];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; int_divides;
                INT_ARITH `(k * g) * n:int = (k * n) * g`] THEN
    MESON_TAC[]]);;

let CLAT_SUBGROUP_CLOSED = prove
 (`!H:complex->bool.
        (!x y. x IN H /\ y IN H ==> x - y IN H)
        ==> (!x. x IN H ==> Cx(&0) IN H) /\
            (!x. x IN H ==> --x IN H) /\
            (!x y. x IN H /\ y IN H ==> x + y IN H) /\
            (!m x. x IN H ==> Cx(real_of_int m) * x IN H)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:complex. x IN H ==> Cx(&0) IN H` ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPLEX_SUB_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:complex. x IN H ==> --x IN H` ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPLEX_RING `--x = Cx(&0) - x`]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:complex. x IN H /\ y IN H ==> x + y IN H`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPLEX_RING `x + y:complex = x - --y`]; ALL_TAC] THEN
  SUBGOAL_THEN `!n x:complex. x IN H ==> Cx(&n) * x IN H` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_SMT_TAC[REAL_OF_NUM_SUC; CX_ADD; COMPLEX_ADD_RDISTRIB;
      COMPLEX_MUL_LZERO; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_INT_CASES; int_neg_th; int_of_num_th; CX_NEG;
    COMPLEX_MUL_LNEG]);;

let CLAT_PERIOD_LATTICE_SUBSET = prove
 (`!H v1 v2.
        (!x y. x IN H /\ y IN H ==> x - y IN H) /\ v1 IN H /\ v2 IN H
        ==> period_lattice v1 v2 SUBSET H`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[CLAT_SUBGROUP_CLOSED; IN_PERIOD_LATTICE;
    LATTICE_POINT]);;

let CLAT_COSET_EQ = prove
 (`!(H:complex->bool) y y'.
        (!x y. x IN H /\ y IN H ==> x - y IN H) /\ ~(H = {})
        ==> (IMAGE (\x. y + x) H = IMAGE (\x. y' + x) H <=> y - y' IN H)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CLAT_SUBGROUP_CLOSED) THEN
  SUBGOAL_THEN `Cx(&0) IN H` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:complex`) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `Cx(&0)` THEN ASM_REWRITE_TAC[COMPLEX_ADD_RID];
      DISCH_THEN(X_CHOOSE_THEN `h:complex` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[COMPLEX_RING `(y' + h) - y':complex = h`]];
    DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    CONJ_TAC THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THENL
     [EXISTS_TAC `(y - y') + x:complex` THEN ASM_SIMP_TAC[] THEN
      CONV_TAC COMPLEX_RING;
      EXISTS_TAC `x - (y - y'):complex` THEN ASM_SIMP_TAC[] THEN
      CONV_TAC COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Two facts on natural numbers: if no prime divides a, b and e, then        *)
(* u a + b is prime to e for some u (by induction on e: for a prime p with   *)
(* e = p e' and u a + b prime to e', one of u and u + e' serves); and M does *)
(* not divide M / q for a prime q that divides M.                            *)
(* ------------------------------------------------------------------------- *)

let CLAT_COPRIME_SHIFT = prove
 (`!e a b. ~(e = 0) /\
           (!p. prime p /\ p divides a /\ p divides b ==> ~(p divides e))
           ==> ?u. coprime(u * a + b,e)`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `e:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `e = 1` THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[COPRIME_1]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':num` SUBST_ALL_TAC) THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `e':num`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `e' = 1 * e'`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:num`; `b:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_LMUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `u:num`) THEN
  ASM_CASES_TAC `p divides (u * a + b)` THENL
   [ALL_TAC;
    ASM_SMT_TAC[COPRIME_RMUL; COPRIME_SYM; PRIME_COPRIME_EQ]] THEN
  EXISTS_TAC `u + e':num` THEN REWRITE_TAC[COPRIME_RMUL] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `p divides (e' * a)` MP_TAC THENL
     [UNDISCH_TAC `p divides ((u + e') * a + b)` THEN
      UNDISCH_TAC `p divides (u * a + b)` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `p divides 1` MP_TAC THENL
       [UNDISCH_TAC `coprime(u * a + b,e')` THEN
        UNDISCH_TAC `p divides (u * a + b)` THEN
        UNDISCH_TAC `p divides e'` THEN CONV_TAC NUMBER_RULE;
        REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]];
      FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [UNDISCH_TAC `p divides (u * a + b)` THEN
        UNDISCH_TAC `p divides a` THEN CONV_TAC NUMBER_RULE;
        CONV_TAC NUMBER_RULE]];
    UNDISCH_TAC `coprime(u * a + b,e')` THEN CONV_TAC NUMBER_RULE]);;

let CLAT_NOT_DIVIDES_DIV = prove
 (`!M q. ~(M = 0) /\ prime q /\ q divides M ==> ~(M divides M DIV q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  SUBGOAL_THEN `2 * k <= q * k` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lattices: the normal form a (Z z + Z) and the group structure.            *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_LATTICE_PERIOD_LATTICE = prove
 (`!w1 w2. lattice_basis w1 w2 ==> complex_lattice(period_lattice w1 w2)`,
  REWRITE_TAC[complex_lattice] THEN MESON_TAC[]);;

let CLAT_BASIS_TAU = prove
 (`!a z. ~(a = Cx(&0)) /\ ~(Im z = &0) ==> lattice_basis (a * z) a`,
  ONCE_REWRITE_TAC[GSYM LATTICE_BASIS_SYM] THEN
  SIMP_TAC[lattice_basis; COMPLEX_FIELD `~(a = Cx(&0)) ==> (a * z) / a = z`]);;

let COMPLEX_LATTICE_TAU = prove
 (`!L. complex_lattice L <=>
       ?a z. ~(a = Cx(&0)) /\ z IN upper_halfplane /\
             L = period_lattice (a * z) a`,
  ASM_SMT_TAC[complex_lattice; IN_UPPER_HALFPLANE; LATTICE_NORMAL_FORM;
    CLAT_BASIS_TAU]);;

let CLAT_PERIOD_LATTICE_CNJ = prove
 (`!w1 w2. IMAGE cnj (period_lattice w1 w2) =
           period_lattice (cnj w1) (cnj w2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_lattice; GSYM IMAGE_o] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; FORALL_PAIR_THM; LATTICE_POINT; CNJ_ADD;
              CNJ_MUL; CNJ_CX]);;

let COMPLEX_LATTICE_CLOSED = prove
 (`!L. complex_lattice L
       ==> Cx(&0) IN L /\
           (!x. x IN L ==> --x IN L) /\
           (!x y. x IN L /\ y IN L ==> x + y IN L /\ x - y IN L) /\
           (!m x. x IN L ==> Cx(real_of_int m) * x IN L) /\
           (?x. x IN L /\ ~(x = Cx(&0)))`,
  ASM_SMT_TAC[complex_lattice; CLAT_SUBGROUP_CLOSED; PERIOD_LATTICE_SUB;
    PERIOD_LATTICE_BASIS; LATTICE_BASIS_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* Changes of basis. For v1 = a w1 + c w2 and v2 = b w1 + d w2 the number    *)
(* Im(cnj(v1) v2) is (a d - b c) Im(cnj(w1) w2), so that v1, v2 is a basis   *)
(* if and only if a d - b c is not zero; the lattices are equal if and only  *)
(* if a d - b c is 1 or -1.                                                  *)
(* ------------------------------------------------------------------------- *)

let CLAT_IM_CNJ_COMBINATION = prove
 (`!w1 w2 a b c d.
        Im(cnj(Cx a * w1 + Cx b * w2) * (Cx c * w1 + Cx d * w2)) =
        (a * d - b * c) * Im(cnj w1 * w2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[complex_mul; complex_add; cnj; RE; IM; RE_CX; IM_CX] THEN
  REAL_ARITH_TAC);;

let CLAT_BASIS_COMBINATION = prove
 (`!w1 w2 (a:int) (b:int) (c:int) (d:int).
        lattice_basis w1 w2
        ==> (lattice_basis (lattice_point w1 w2 (a,c))
                           (lattice_point w1 w2 (b,d)) <=>
             ~(a * d - b * c = &0))`,
  ASM_SMT_TAC[LATTICE_BASIS_EQ_IM_CNJ; LATTICE_POINT; CLAT_IM_CNJ_COMBINATION;
    REAL_ENTIRE]);;

let CLAT_BASIS_HERMITE = prove
 (`!w1 w2 a b e.
        lattice_basis w1 w2 /\ ~(a = &0) /\ ~(e = &0)
        ==> lattice_basis (Cx a * w1) (Cx b * w1 + Cx e * w2)`,
  REWRITE_TAC[LATTICE_BASIS_EQ_IM_CNJ] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `a:real`; `&0`; `b:real`;
                `e:real`] CLAT_IM_CNJ_COMBINATION) THEN
  ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; REAL_ENTIRE]);;

let CLAT_UNIMODULAR_BASIS = prove
 (`!w1 w2 (a:int) (b:int) (c:int) (d:int).
        lattice_basis w1 w2 /\
        (a * d - b * c = &1 \/ a * d - b * c = -- &1)
        ==> lattice_basis (lattice_point w1 w2 (a,c))
                          (lattice_point w1 w2 (b,d)) /\
            period_lattice (lattice_point w1 w2 (a,c))
                           (lattice_point w1 w2 (b,d)) =
            period_lattice w1 w2`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CLAT_BASIS_COMBINATION] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(real_of_int a) * Cx(real_of_int d) -
     Cx(real_of_int b) * Cx(real_of_int c)) pow 2 = Cx(&1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; GSYM CX_POW; CX_INJ] THEN
    POP_ASSUM(MP_TAC o REWRITE_RULE
     [int_eq; int_sub_th; int_mul_th; int_neg_th; int_of_num_th]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC CLAT_PERIOD_LATTICE_SUBSET THEN
  REWRITE_TAC[PERIOD_LATTICE_SUB; LATTICE_POINT_IN_PERIOD_LATTICE;
    IN_PERIOD_LATTICE] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`(a * d - b * c) * d:int`; `--((a * d - b * c) * c):int`];
    MAP_EVERY EXISTS_TAC
     [`--((a * d - b * c) * b):int`; `(a * d - b * c) * a:int`]] THEN
  REWRITE_TAC[LATTICE_POINT; int_mul_th; int_sub_th; int_neg_th; CX_MUL;
              CX_SUB; CX_NEG] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING);;

let CLAT_UNIMODULAR_LEMMA = prove
 (`!w1 w2 (a:int) (b:int) (c:int) (d:int)
          (a':int) (b':int) (c':int) (d':int).
        lattice_basis w1 w2 /\
        w1 = lattice_point (lattice_point w1 w2 (a,c))
                           (lattice_point w1 w2 (b,d)) (a',c') /\
        w2 = lattice_point (lattice_point w1 w2 (a,c))
                           (lattice_point w1 w2 (b,d)) (b',d')
        ==> a * d - b * c = &1 \/ a * d - b * c = -- &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LATTICE_POINT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a' * a + c' * b:int,a' * c + c' * d:int) = (&1,&0) /\
    (b' * a + d' * b:int,b' * c + d' * d:int) = (&0,&1)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LATTICE_POINT_INJ THEN
    MAP_EVERY EXISTS_TAC [`w1:complex`; `w2:complex`] THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[LATTICE_POINT; int_add_th; int_mul_th; int_of_num_th;
                CX_ADD; CX_MUL] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[PAIR_EQ] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a * d - b * c) * (a' * d' - b' * c'):int = &1`
    MP_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
      REWRITE_TAC[INT_MUL_EQ_1] THEN MESON_TAC[]]]);;

let PERIOD_LATTICE_EQ_BASES = prove
 (`!w1 w2 v1 v2.
        lattice_basis w1 w2
        ==> (lattice_basis v1 v2 /\
             period_lattice v1 v2 = period_lattice w1 w2 <=>
             ?(a:int) (b:int) (c:int) (d:int).
                (a * d - b * c = &1 \/ a * d - b * c = -- &1) /\
                v1 = lattice_point w1 w2 (a,c) /\
                v2 = lattice_point w1 w2 (b,d))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[IN_PERIOD_LATTICE; PERIOD_LATTICE_BASIS;
      CLAT_UNIMODULAR_LEMMA];
    ASM_SMT_TAC[CLAT_UNIMODULAR_BASIS]]);;

let CLAT_PERIOD_LATTICE_SHEAR = prove
 (`!w1 w2 (c:int).
        period_lattice w1 (Cx(real_of_int c) * w1 + w2) =
        period_lattice w1 w2`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC CLAT_PERIOD_LATTICE_SUBSET THEN
  REWRITE_TAC[PERIOD_LATTICE_SUB; PERIOD_LATTICE_BASIS] THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT] THENL
   [MAP_EVERY EXISTS_TAC [`c:int`; `&1:int`];
    MAP_EVERY EXISTS_TAC [`--c:int`; `&1:int`]] THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Hermite basis of a subgroup of finite index of a lattice.             *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_SUBLATTICE_BASIS = prove
 (`!w1 w2 H M.
        lattice_basis w1 w2 /\ H SUBSET period_lattice w1 w2 /\
        (!x y. x IN H /\ y IN H ==> x - y IN H) /\
        ~(M = 0) /\ Cx(&M) * w1 IN H /\ Cx(&M) * w2 IN H
        ==> ?a b e. ~(a = 0) /\ ~(e = 0) /\ b < a /\
                    H = period_lattice (Cx(&a) * w1)
                                       (Cx(&b) * w1 + Cx(&e) * w2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CLAT_SUBGROUP_CLOSED) THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; EXTENSION]
   (SPEC `{n:int | ?m:int. lattice_point w1 w2 (m,n) IN H}`
     CLAT_INT_SUBGROUP)) THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; EXTENSION]
   (SPEC `{m:int | lattice_point w1 w2 (m,&0) IN H}`
     CLAT_INT_SUBGROUP)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `lattice_point w1 w2 (x - y,&0) =
        lattice_point w1 w2 (x,&0) - lattice_point w1 w2 (y,&0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM LATTICE_POINT_SUB; INT_SUB_REFL];
        ASM_SIMP_TAC[]];
      EXISTS_TAC `&M:int` THEN ASM_SMT_TAC[LATTICE_POINT;
        COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A"))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_TAC `m:int`) (X_CHOOSE_TAC `m':int`)) THEN
      EXISTS_TAC `m - m':int` THEN ASM_SIMP_TAC[LATTICE_POINT_SUB];
      EXISTS_TAC `&M:int` THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
      EXISTS_TAC `&0:int` THEN
      ASM_REWRITE_TAC[LATTICE_POINT; int_of_num_th; COMPLEX_MUL_LZERO;
                      COMPLEX_ADD_LID]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E"))) THEN
  USE_THEN "E" (MP_TAC o SPEC `&e:int`) THEN
  REWRITE_TAC[INT_DIVIDES_REFL] THEN
  DISCH_THEN(X_CHOOSE_TAC `m0:int`) THEN
  MP_TAC(SPECL [`m0:int`; `&a:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN STRIP_TAC THEN
  MP_TAC(SPEC `m0 rem &a` INT_OF_NUM_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `e:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `lattice_point w1 w2 (&a,&0) IN H /\ lattice_point w1 w2 (&b,&e) IN H`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "A" (fun th -> REWRITE_TAC[th; INT_DIVIDES_REFL]);
      SUBGOAL_THEN
       `lattice_point w1 w2 (&b,&e) =
        lattice_point w1 w2 (m0,&e) -
        lattice_point w1 w2 (m0 div &a * &a,&0)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[LATTICE_POINT_SUB];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC INTEGER_RULE]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[CLAT_PERIOD_LATTICE_SUBSET; LATTICE_POINT; COMPLEX_MUL_LZERO;
      COMPLEX_ADD_RID]] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN period_lattice w1 w2` MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  USE_THEN "E" (MP_TAC o SPEC `n:int`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC) THEN
  USE_THEN "A" (MP_TAC o SPEC `m - k * &b:int`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `lattice_point w1 w2 (m - k * &b,&0) =
      lattice_point w1 w2 (m,&e * k) -
      Cx(real_of_int k) * lattice_point w1 w2 (&b,&e)`
    SUBST1_TAC THENL
     [REWRITE_TAC[LATTICE_POINT; int_sub_th; int_mul_th; int_of_num_th;
                  CX_SUB; CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN
  MAP_EVERY EXISTS_TAC [`j:int`; `k:int`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP
   (INT_ARITH `m - x:int = y ==> m = y + x`)) THEN
  REWRITE_TAC[LATTICE_POINT; int_add_th; int_mul_th; int_of_num_th;
              CX_ADD; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let COMPLEX_LATTICE_SUBGROUP = prove
 (`!L H M. complex_lattice L /\ H SUBSET L /\
           (!x y. x IN H /\ y IN H ==> x - y IN H) /\
           ~(M = 0) /\ (!x. x IN L ==> Cx(&M) * x IN H)
           ==> complex_lattice H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_lattice] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:complex` (X_CHOOSE_THEN `w2:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  MP_TAC(SPEC_ALL COMPLEX_SUBLATTICE_BASIS) THEN
  ASM_SIMP_TAC[PERIOD_LATTICE_BASIS] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
   (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`Cx(&a) * w1`; `Cx(&b) * w1 + Cx(&e) * w2`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `&a:int`; `&b:int`; `&0:int`;
                `&e:int`] CLAT_BASIS_COMBINATION) THEN
  ASM_SIMP_TAC[LATTICE_POINT; int_of_num_th; COMPLEX_MUL_LZERO;
    COMPLEX_ADD_RID; INT_MUL_RZERO; INT_SUB_RZERO; INT_ENTIRE;
    INT_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The index: towers, the sublattice Z w1 + Z n w2, sublattices in Hermite   *)
(* form, and the sublattice given by an integer matrix.                      *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_LATTICE_INDEX_TOWER = prove
 (`!(L:complex->bool) L' L'' m n.
        ~(L = {}) /\ L SUBSET L' /\ L' SUBSET L'' /\
        (!x y. x IN L /\ y IN L ==> x - y IN L) /\
        (!x y. x IN L' /\ y IN L' ==> x - y IN L') /\
        (!x y. x IN L'' /\ y IN L'' ==> x - y IN L'') /\
        {IMAGE (\x. y + x) L' | y IN L''} HAS_SIZE m /\
        {IMAGE (\x. y + x) L | y IN L'} HAS_SIZE n
        ==> {IMAGE (\x. y + x) L | y IN L''} HAS_SIZE (m * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(L':complex->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `L':complex->bool` CLAT_SUBGROUP_CLOSED) THEN
  MP_TAC(ISPEC `L'':complex->bool` CLAT_SUBGROUP_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Cx(&0) IN L'` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{IMAGE (\x:complex. y + x) L | y IN L''} =
    UNIONS {{IMAGE (\x:complex. z + x) L | z IN C} |
            C IN {IMAGE (\x:complex. y + x) L' | y IN L''}}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `D:complex->bool` THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; EXISTS_IN_GSPEC;
                EXISTS_IN_IMAGE] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:complex` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `y:complex` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `Cx(&0)` THEN ASM_REWRITE_TAC[COMPLEX_ADD_RID];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_UNIONS THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `y:complex` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `{IMAGE (\x:complex. z + x) L | z IN IMAGE (\x. y + x) L'} =
      IMAGE (\D. IMAGE (\x:complex. y + x) D)
            {IMAGE (\x:complex. u + x) L | u IN L'}`
    SUBST1_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM IMAGE_o; o_DEF; COMPLEX_ADD_ASSOC];
      MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `\x:complex. y + x` INJECTIVE_IMAGE) THEN
      REWRITE_TAC[COMPLEX_EQ_ADD_LCANCEL] THEN MESON_TAC[]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    X_GEN_TAC `y':complex` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[SET_RULE `~DISJOINT (s:A->bool) t <=> ?x. x IN s /\ x IN t`;
      IN_ELIM_THM; EXISTS_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:complex->bool` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:complex` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `u':complex` STRIP_ASSUME_TAC))) THEN
    UNDISCH_TAC `D = IMAGE (\x:complex. (y' + u') + x) L` THEN
    ASM_SIMP_TAC[CLAT_COSET_EQ] THEN DISCH_TAC THEN
    SUBGOAL_THEN `y - y' = ((y + u) - (y' + u')) - (u - u'):complex`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]]]);;

let CLAT_IN_SUBLATTICE = prove
 (`!w1 w2 n (m:int) (k:int).
        lattice_basis w1 w2
        ==> (lattice_point w1 w2 (m,k) IN period_lattice w1 (Cx(&n) * w2) <=>
             &n divides k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_PERIOD_LATTICE] THEN
  SUBGOAL_THEN
   `!m' k'. lattice_point w1 (Cx(&n) * w2) (m',k') =
            lattice_point w1 w2 (m',&n * k')`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[LATTICE_POINT; int_mul_th; int_of_num_th; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[LATTICE_POINT_INJ; int_divides]);;

let CLAT_INDEX_BASIC = prove
 (`!w1 w2 n.
        lattice_basis w1 w2 /\ ~(n = 0)
        ==> {IMAGE (\x. y + x) (period_lattice w1 (Cx(&n) * w2)) |
             y | y IN period_lattice w1 w2} HAS_SIZE n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = period_lattice w1 (Cx(&n) * w2)` THEN
  SUBGOAL_THEN
   `(!x y. x IN K /\ y IN K ==> x - y IN K) /\ ~(K:complex->bool = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PERIOD_LATTICE_SUB; PERIOD_LATTICE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m k:int. lattice_point w1 w2 (m,k) IN K <=> &n divides k`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN ASM_SIMP_TAC[CLAT_IN_SUBLATTICE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{IMAGE (\x:complex. y + x) K | y | y IN period_lattice w1 w2} =
    IMAGE (\j. IMAGE (\x:complex. Cx(&j) * w2 + x) K) {j | j < n}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; FORALL_IN_IMAGE; IN_ELIM_THM;
      IN_IMAGE] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_PERIOD_LATTICE; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`y:complex`; `m:int`; `k:int`] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [`k:int`; `&n:int`] INT_DIVISION) THEN
      ASM_SIMP_TAC[INT_OF_NUM_EQ; INT_ABS_NUM; CLAT_COSET_EQ] THEN
      STRIP_TAC THEN
      MP_TAC(SPEC `k rem &n` INT_OF_NUM_EXISTS) THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `lattice_point w1 w2 (m,k) - Cx(&j) * w2 =
        lattice_point w1 w2 (m,k - &j)`
      SUBST1_TAC THENL
       [REWRITE_TAC[LATTICE_POINT; int_sub_th; int_of_num_th; CX_SUB] THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `k - &j:int = k div &n * &n` SUBST1_TAC THENL
         [ASM_INT_ARITH_TAC; CONV_TAC INTEGER_RULE];
        REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_INT_ARITH_TAC];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXISTS_TAC `Cx(&j) * w2` THEN
      REWRITE_TAC[IN_PERIOD_LATTICE] THEN
      MAP_EVERY EXISTS_TAC [`&0:int`; `&j:int`] THEN
      REWRITE_TAC[LATTICE_POINT; int_of_num_th; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_LID]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN ASM_SIMP_TAC[CLAT_COSET_EQ] THEN
  SUBGOAL_THEN
   `Cx(&i) * w2 - Cx(&j) * w2 = lattice_point w1 w2 (&0,&i - &j)`
  SUBST1_TAC THENL
   [REWRITE_TAC[LATTICE_POINT; int_sub_th; int_of_num_th; CX_SUB] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_DIVIDES_LE]);;

let CLAT_INDEX_HERMITE = prove
 (`!w1 w2 a b e.
        lattice_basis w1 w2 /\ ~(a = 0) /\ ~(e = 0)
        ==> {IMAGE (\x. y + x)
                   (period_lattice (Cx(&a) * w1)
                                   (Cx(&b) * w1 + Cx(&e) * w2)) |
             y | y IN period_lattice w1 w2} HAS_SIZE (e * a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lattice_basis (Cx(&b) * w1 + Cx(&e) * w2) w1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LATTICE_BASIS_SYM; CLAT_BASIS_HERMITE; COMPLEX_MUL_LID;
     REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `v = Cx(&b) * w1 + Cx(&e) * w2` THEN
  MATCH_MP_TAC COMPLEX_LATTICE_INDEX_TOWER THEN
  EXISTS_TAC `period_lattice w1 v` THEN
  REWRITE_TAC[PERIOD_LATTICE_SUB] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[PERIOD_LATTICE_0];
    MATCH_MP_TAC CLAT_PERIOD_LATTICE_SUBSET THEN
    REWRITE_TAC[PERIOD_LATTICE_SUB; PERIOD_LATTICE_BASIS] THEN
    REWRITE_TAC[IN_PERIOD_LATTICE] THEN
    MAP_EVERY EXISTS_TAC [`&a:int`; `&0:int`] THEN
    REWRITE_TAC[LATTICE_POINT; int_of_num_th; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_RID];
    ASM_SMT_TAC[CLAT_PERIOD_LATTICE_SUBSET; PERIOD_LATTICE_SUB;
      PERIOD_LATTICE_BASIS; IN_PERIOD_LATTICE; LATTICE_POINT; int_of_num_th];
    MP_TAC(SPECL [`w1:complex`; `Cx(&e) * w2`; `&b:int`]
      CLAT_PERIOD_LATTICE_SHEAR) THEN
    ASM_REWRITE_TAC[int_of_num_th] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CLAT_INDEX_BASIC THEN ASM_REWRITE_TAC[];
    SUBST1_TAC(SPECL [`v:complex`; `Cx(&a) * w1`] PERIOD_LATTICE_SYM) THEN
    SUBST1_TAC(SPECL [`v:complex`; `w1:complex`] PERIOD_LATTICE_SYM) THEN
    MATCH_MP_TAC CLAT_INDEX_BASIC THEN ASM_REWRITE_TAC[]]);;

let COMPLEX_SUBLATTICE_INDEX = prove
 (`!w1 w2 (a:int) (b:int) (c:int) (d:int).
        lattice_basis w1 w2 /\ ~(a * d - b * c = &0)
        ==> {IMAGE (\x. y + x)
                   (period_lattice (lattice_point w1 w2 (a,c))
                                   (lattice_point w1 w2 (b,d))) |
             y | y IN period_lattice w1 w2}
            HAS_SIZE num_of_int(abs(a * d - b * c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?s:int. s * (a * d - b * c) = abs(a * d - b * c)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[INT_SGN_ABS_ALT]; ALL_TAC] THEN
  MP_TAC(SPEC `abs(a * d - b * c):int` INT_OF_NUM_EXISTS) THEN
  REWRITE_TAC[INT_ABS_POS] THEN DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NUM_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN
   `Cx(real_of_int s) *
    (Cx(real_of_int a) * Cx(real_of_int d) -
     Cx(real_of_int b) * Cx(real_of_int c)) = Cx(&M)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_MUL; CX_SUB];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`w1:complex`; `w2:complex`;
    `period_lattice (lattice_point w1 w2 (a,c)) (lattice_point w1 w2 (b,d))`;
    `M:num`] COMPLEX_SUBLATTICE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PERIOD_LATTICE_SUB] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CLAT_PERIOD_LATTICE_SUBSET THEN
      REWRITE_TAC[PERIOD_LATTICE_SUB; LATTICE_POINT_IN_PERIOD_LATTICE];
      REWRITE_TAC[IN_PERIOD_LATTICE] THEN
      MAP_EVERY EXISTS_TAC [`s * d:int`; `--(s * c):int`] THEN
      REWRITE_TAC[LATTICE_POINT; int_mul_th; int_neg_th; CX_MUL; CX_NEG] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[IN_PERIOD_LATTICE] THEN
      MAP_EVERY EXISTS_TAC [`--(s * b):int`; `s * a:int`] THEN
      REWRITE_TAC[LATTICE_POINT; int_mul_th; int_neg_th; CX_MUL; CX_NEG] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':num` (X_CHOOSE_THEN `b':num`
   (X_CHOOSE_THEN `e':num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `M:num = e' * a'` SUBST1_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[CLAT_INDEX_HERMITE]] THEN
  MP_TAC(SPECL
   [`lattice_point w1 w2 (a,c)`; `lattice_point w1 w2 (b,d)`;
    `Cx(&a') * w1`; `Cx(&b') * w1 + Cx(&e') * w2`]
   PERIOD_LATTICE_EQ_BASES) THEN
  ASM_SIMP_TAC[CLAT_BASIS_HERMITE; REAL_OF_NUM_EQ; CLAT_BASIS_COMBINATION] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
   (X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `t:int`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `&a':real`; `&0:real`;
                `&b':real`; `&e':real`] CLAT_IM_CNJ_COMBINATION) THEN
  MP_TAC(SPECL
   [`lattice_point w1 w2 (a,c)`; `lattice_point w1 w2 (b,d)`;
    `real_of_int p`; `real_of_int r`; `real_of_int q`; `real_of_int t`]
   CLAT_IM_CNJ_COMBINATION) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `real_of_int a`; `real_of_int c`;
                `real_of_int b`; `real_of_int d`] CLAT_IM_CNJ_COMBINATION) THEN
  ASM_SIMP_TAC[GSYM LATTICE_POINT; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
    REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(real_of_int p * real_of_int t - real_of_int r * real_of_int q) *
    (real_of_int a * real_of_int d - real_of_int c * real_of_int b) =
    &a' * &e'`
  MP_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `!x. ~(x = &0) /\ e * (d * x) = p * x ==> e * d = p`) THEN
    EXISTS_TAC `Im(cnj w1 * w2)` THEN ASM_SIMP_TAC[LATTICE_BASIS_IM_CNJ];
    ALL_TAC] THEN
  UNDISCH_TAC `abs(a * d - b * c):int = &M` THEN
  UNDISCH_TAC `p * t - q * r:int = &1 \/ p * t - q * r = -- &1` THEN
  REWRITE_TAC[int_eq; int_abs_th; int_sub_th; int_mul_th; int_neg_th;
    int_of_num_th; GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  MP_TAC(SPECL [`&a':real`; `&e':real`] REAL_LE_MUL) THEN
  REWRITE_TAC[REAL_POS] THEN DISCH_TAC THEN
  DISCH_THEN DISJ_CASES_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `real_of_int p * real_of_int t - real_of_int r * real_of_int q = &1`
    SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `real_of_int p * real_of_int t - real_of_int r * real_of_int q = -- &1`
    SUBST1_TAC THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Sublattices with a cyclic quotient: properties, and the criterion by the  *)
(* exponent and primitivity.                                                 *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_SUBLATTICE = prove
 (`!M L L'. ~(M = 0) /\ cyclic_sublattice M L L'
            ==> complex_lattice L /\ complex_lattice L' /\ L SUBSET L' /\
                (!x. x IN L' ==> Cx(&M) * x IN L) /\
                {IMAGE (\x. y + x) L | y IN L'} HAS_SIZE M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cyclic_sublattice] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:complex` (X_CHOOSE_THEN `w2:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST1_TAC)))) THEN
  SUBGOAL_THEN `lattice_basis w1 (Cx(&M) * w2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CLAT_BASIS_HERMITE; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
     COMPLEX_ADD_LID; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_LATTICE_PERIOD_LATTICE; CLAT_INDEX_BASIC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CLAT_PERIOD_LATTICE_SUBSET THEN
    REWRITE_TAC[PERIOD_LATTICE_SUB; PERIOD_LATTICE_BASIS] THEN
    ASM_SMT_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; int_of_num_th;
      COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    REWRITE_TAC[IN_PERIOD_LATTICE; LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`&M * m:int`; `n:int`] THEN
    REWRITE_TAC[LATTICE_POINT; int_mul_th; int_of_num_th; CX_MUL] THEN
    CONV_TAC COMPLEX_RING]);;

let CLAT_PRIMITIVE_VECTOR = prove
 (`!M L w1 w2.
      ~(M = 0) /\ lattice_basis w1 w2 /\ L SUBSET period_lattice w1 w2 /\
      (!x y. x IN L /\ y IN L ==> x - y IN L) /\
      (!x. x IN period_lattice w1 w2 ==> Cx(&M) * x IN L) /\
      (!q. prime q /\ q divides M
           ==> ?x. x IN L /\ ~(x / Cx(&q) IN period_lattice w1 w2))
      ==> ?v1 v2. lattice_basis v1 v2 /\
                  period_lattice v1 v2 = period_lattice w1 w2 /\
                  v1 IN L`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `L:complex->bool`; `M:num`]
    COMPLEX_SUBLATTICE_BASIS) THEN
  ASM_SIMP_TAC[PERIOD_LATTICE_BASIS] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
   (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!x. x IN L <=>
        ?j k:int. x = lattice_point w1 w2 (j * &a + k * &b,k * &e)`
  (LABEL_TAC "L") THENL
   [ASM_REWRITE_TAC[IN_PERIOD_LATTICE] THEN GEN_TAC THEN
    REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN AP_TERM_TAC THEN
    REWRITE_TAC[LATTICE_POINT; int_add_th; int_mul_th; int_of_num_th;
                CX_ADD; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `!p. prime p /\ p divides a /\ p divides b ==> ~(p divides e)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN REWRITE_TAC[num_divides] THEN STRIP_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `p divides M` ASSUME_TAC THENL
     [REMOVE_THEN "L" (MP_TAC o SPEC `Cx(&M) * w1`) THEN
      ASM_SIMP_TAC[PERIOD_LATTICE_BASIS] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `k:int` MP_TAC)) THEN
      SUBGOAL_THEN `Cx(&M) * w1 = lattice_point w1 w2 (&M,&0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[LATTICE_POINT; int_of_num_th; COMPLEX_MUL_LZERO;
                    COMPLEX_ADD_RID];
        ALL_TAC] THEN
      DISCH_TAC THEN
      MP_TAC(SPECL [`w1:complex`; `w2:complex`; `(&M:int),(&0:int)`;
                    `(j * &a + k * &b:int),(k * &e:int)`]
        LATTICE_POINT_INJ) THEN
      ASM_REWRITE_TAC[PAIR_EQ; num_divides] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      UNDISCH_TAC `(&p:int) divides &a` THEN
      UNDISCH_TAC `(&p:int) divides &b` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    UNDISCH_TAC
     `!q. prime q /\ q divides M
          ==> ?x. x IN L /\ ~(x / Cx(&q) IN period_lattice w1 w2)` THEN
    DISCH_THEN(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[NOT_EXISTS_THM;
      TAUT `~(p /\ ~q) <=> p ==> q`] THEN
    X_GEN_TAC `x:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `k:int` SUBST1_TAC)) THEN
    UNDISCH_TAC `(&p:int) divides &a` THEN
    UNDISCH_TAC `(&p:int) divides &b` THEN
    UNDISCH_TAC `(&p:int) divides &e` THEN
    REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `e1:int` THEN DISCH_TAC THEN
    X_GEN_TAC `b1:int` THEN DISCH_TAC THEN
    X_GEN_TAC `a1:int` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_PERIOD_LATTICE] THEN
    MAP_EVERY EXISTS_TAC [`j * a1 + k * b1:int`; `k * e1:int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LATTICE_POINT; int_add_th; int_mul_th; int_of_num_th;
                CX_ADD; CX_MUL] THEN
    SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL CLAT_COPRIME_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:num` MP_TAC) THEN
  REWRITE_TAC[num_coprime; int_coprime] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
  MAP_EVERY EXISTS_TAC
   [`lattice_point w1 w2 (&(u * a + b),&e)`;
    `lattice_point w1 w2 (--y,x)`] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CLAT_UNIMODULAR_BASIS];
    REMOVE_THEN "L" (fun th -> REWRITE_TAC[]) THEN
    MAP_EVERY EXISTS_TAC [`&u:int`; `&1:int`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL; INT_MUL_LID]]);;

let CLAT_ADAPTED_BASIS = prove
 (`!M L v1 v2.
      ~(M = 0) /\ lattice_basis v1 v2 /\ L SUBSET period_lattice v1 v2 /\
      (!x y. x IN L /\ y IN L ==> x - y IN L) /\ v1 IN L /\
      (!x. x IN period_lattice v1 v2 ==> Cx(&M) * x IN L) /\
      (!q. prime q /\ q divides M
           ==> ?x. x IN period_lattice v1 v2 /\ ~(Cx(&(M DIV q)) * x IN L))
      ==> L = period_lattice v1 (Cx(&M) * v2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CLAT_SUBGROUP_CLOSED) THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; EXTENSION]
   (SPEC `{n:int | Cx(real_of_int n) * v2 IN L}` CLAT_INT_SUBGROUP)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[int_sub_th; CX_SUB; COMPLEX_SUB_RDISTRIB];
      EXISTS_TAC `&M:int` THEN
      ASM_SMT_TAC[PERIOD_LATTICE_BASIS]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "V"))) THEN
  SUBGOAL_THEN `L = period_lattice v1 (Cx(&m) * v2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x IN period_lattice v1 v2` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_PERIOD_LATTICE; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      USE_THEN "V" (MP_TAC o SPEC `j:int`) THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `Cx(real_of_int j) * v2 =
          lattice_point v1 v2 (i,j) - Cx(real_of_int i) * v1`
        SUBST1_TAC THENL
         [REWRITE_TAC[LATTICE_POINT] THEN CONV_TAC COMPLEX_RING;
          ASM_SIMP_TAC[]];
        REWRITE_TAC[int_divides] THEN
        DISCH_THEN(X_CHOOSE_THEN `j':int` SUBST1_TAC) THEN
        MAP_EVERY EXISTS_TAC [`i:int`; `j':int`] THEN
        REWRITE_TAC[LATTICE_POINT; int_mul_th; int_of_num_th; CX_MUL] THEN
        CONV_TAC COMPLEX_RING];
      ASM_SMT_TAC[CLAT_PERIOD_LATTICE_SUBSET; INT_DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `m:num = M` (fun th -> ASM_MESON_TAC[th]) THEN
  SUBGOAL_THEN `m divides M` MP_TAC THENL
   [ASM_SMT_TAC[num_divides; PERIOD_LATTICE_BASIS];
    ALL_TAC] THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `r:num`) THEN
  ASM_CASES_TAC `r = 1` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':num` SUBST_ALL_TAC) THEN
  UNDISCH_TAC
   `!q. prime q /\ q divides M
        ==> ?x. x IN period_lattice v1 v2 /\ ~(Cx(&(M DIV q)) * x IN L)` THEN
  DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
  MATCH_MP_TAC(TAUT `a /\ ~b ==> ((a ==> b) ==> c)`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  SUBGOAL_THEN `(m * q * r') DIV q = m * r'` SUBST1_TAC THENL
   [SUBST1_TAC(NUM_RING `m * q * r':num = q * (m * r')`) THEN
    MATCH_MP_TAC DIV_MULT THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `i:int`; `j:int`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY EXISTS_TAC [`&(m * r') * i:int`; `&r' * j:int`] THEN
  REWRITE_TAC[LATTICE_POINT; int_mul_th; int_of_num_th; CX_MUL;
              GSYM REAL_OF_NUM_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let CYCLIC_SUBLATTICE_EQ = prove
 (`!M L L'.
        ~(M = 0)
        ==> (cyclic_sublattice M L L' <=>
             complex_lattice L' /\ L SUBSET L' /\ ~(L = {}) /\
             (!x y. x IN L /\ y IN L ==> x - y IN L) /\
             (!x. x IN L' ==> Cx(&M) * x IN L) /\
             (!q. prime q /\ q divides M
                  ==> (?x. x IN L' /\ ~(Cx(&(M DIV q)) * x IN L)) /\
                      (?x. x IN L /\ ~(x / Cx(&q) IN L'))))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    ASM_SIMP_TAC[CYCLIC_SUBLATTICE] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cyclic_sublattice]) THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:complex` (X_CHOOSE_THEN `w2:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST_ALL_TAC)))) THEN
    REWRITE_TAC[PERIOD_LATTICE_SUB; GSYM MEMBER_NOT_EMPTY] THEN
    CONJ_TAC THENL [MESON_TAC[PERIOD_LATTICE_0]; ALL_TAC] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN CONJ_TAC THENL
     [EXISTS_TAC `w2:complex` THEN REWRITE_TAC[PERIOD_LATTICE_BASIS] THEN
      SUBGOAL_THEN
       `Cx(&(M DIV q)) * w2 = lattice_point w1 w2 (&0,&(M DIV q))`
      SUBST1_TAC THENL
       [REWRITE_TAC[LATTICE_POINT; int_of_num_th; COMPLEX_MUL_LZERO;
                    COMPLEX_ADD_LID];
        ALL_TAC] THEN
      ASM_SMT_TAC[CLAT_IN_SUBLATTICE; num_divides; CLAT_NOT_DIVIDES_DIV];
      EXISTS_TAC `w1:complex` THEN REWRITE_TAC[PERIOD_LATTICE_BASIS] THEN
      REWRITE_TAC[IN_PERIOD_LATTICE; NOT_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`w1:complex`; `w2:complex`; `(&1:int),(&0:int)`;
                    `(&q * i:int),(&q * j:int)`] LATTICE_POINT_INJ) THEN
      ASM_REWRITE_TAC[PAIR_EQ; NOT_IMP] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `~(Cx(&q) = Cx(&0))` MP_TAC THENL
         [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        POP_ASSUM MP_TAC THEN
        REWRITE_TAC[LATTICE_POINT; int_mul_th; int_of_num_th; CX_MUL] THEN
        CONV_TAC COMPLEX_FIELD;
        ASM_SMT_TAC[INT_MUL_EQ_1]]];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [complex_lattice]) THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:complex` (X_CHOOSE_THEN `w2:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    MP_TAC(SPEC_ALL CLAT_PRIMITIVE_VECTOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v1:complex` (X_CHOOSE_THEN `v2:complex`
      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[cyclic_sublattice] THEN
    MAP_EVERY EXISTS_TAC [`v1:complex`; `v2:complex`] THEN
    ASM_SMT_TAC[CLAT_ADAPTED_BASIS]]);;

let CYCLIC_SUBLATTICE_PRIME = prove
 (`!p L L'.
        prime p
        ==> (cyclic_sublattice p L L' <=>
             complex_lattice L' /\ L SUBSET L' /\ ~(L = {}) /\
             (!x y. x IN L /\ y IN L ==> x - y IN L) /\
             (!x. x IN L' ==> Cx(&p) * x IN L) /\
             ~(L = L') /\ ~(L = IMAGE (\x. Cx(&p) * x) L'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[CYCLIC_SUBLATTICE_EQ] THEN
  REPEAT(MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
         DISCH_TAC) THEN
  SUBGOAL_THEN `!q. prime q /\ q divides p <=> q = p`
   (fun th -> REWRITE_TAC[th; FORALL_UNWIND_THM2])
  THENL [ASM_MESON_TAC[prime; DIVIDES_REFL]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_REFL; COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  BINOP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x / Cx(&p) IN L' ==> x IN L` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_DIV_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x = Cx(&p) * y <=> y = x / Cx(&p)`
  ASSUME_TAC THENL
   [POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; UNWIND_THM2] THEN
  ASM_MESON_TAC[]);;
