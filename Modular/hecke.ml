(* ========================================================================= *)
(* Hecke operators on modular forms of level one.                            *)
(*                                                                           *)
(* For a positive integer n, an integer weight k and f:complex->complex,     *)
(*                                                                           *)
(*   hecke_operator n k f =                                                  *)
(*     \z. n^(k-1) * (sum over g in hecke_matrices n                         *)
(*                     of modular_slash k g f z)                             *)
(*                                                                           *)
(* where hecke_matrices n is the set of the matrices ring_mat2 a b 0 d with  *)
(* natural numbers a, b, d such that a d = n and b < d (the Hermite normal   *)
(* forms of the integer matrices of determinant n), so that                  *)
(* (HECKE_OPERATOR_EXPLICIT)                                                 *)
(*                                                                           *)
(*   (T_n f)(z) = n^(k-1) sum over a d = n, 0 <= b < d of                    *)
(*                d^-k f((a z + b) / d).                                     *)
(*                                                                           *)
(* The powers are complex_zpow, so the weight k is any integer. The operator *)
(* on coefficient sequences is                                               *)
(*                                                                           *)
(*   hecke_coefficient n k c m =                                             *)
(*     sum over the common divisors d of n and m of                          *)
(*     d^(k-1) c((n DIV d) * (m DIV d)).                                     *)
(*                                                                           *)
(* Main results:                                                             *)
(*   HECKE_MATRICES_EXISTS, HECKE_MATRICES_UNIQUE: every integer matrix of   *)
(*     determinant n > 0 is h m with h in the modular group and m in         *)
(*     hecke_matrices n, and h and m are unique. HECKE_MATRICES_PERMUTES:    *)
(*     for h in the modular group there is a permutation p of                *)
(*     hecke_matrices n such that m h is in the coset of p m under the       *)
(*     modular group.                                                        *)
(*     VSUM_HECKE_MATRICES: a sum over hecke_matrices n is an iterated sum   *)
(*     over the divisors a of n and the b < n DIV a.                         *)
(*   HECKE_OPERATOR_MODULAR_FORMS: T_n maps the modular forms of weight k    *)
(*     and level one to themselves (the slash by h permutes the terms of     *)
(*     T_n f, and the slash by an upper triangular matrix keeps the          *)
(*     behaviour at +i oo).                                                  *)
(*   HECKE_OPERATOR_QSERIES: if f(z) is the sum of c(m) q^m on the upper     *)
(*     half-plane, q = nome (&1) z, then (T_n f)(z) is the sum of            *)
(*     hecke_coefficient n k c m q^m (in the sum over b of the q-series of   *)
(*     f((a z + b) / d) only the terms with d dividing m remain, by          *)
(*     VSUM_COMPLEX_ROOT_UNITY). QCOEFFICIENT_HECKE_OPERATOR is this for     *)
(*     forms of level one.                                                   *)
(*   HECKE_MATRICES_NUM_OF_INT: the upper left entry of a matrix of          *)
(*     hecke_matrices m is a natural number.                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 79 theorems of this file are kept.  *)

needs "Modular/modular_forms.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The set of the matrices ring_mat2 a b 0 d with natural numbers a, b, d    *)
(* such that a d = n and b < d.                                              *)
(* ------------------------------------------------------------------------- *)

let hecke_matrices = new_definition
 `hecke_matrices n =
        {ring_mat2 (&a) (&b) (&0) (&d):int^2^2 | a * d = n /\ b < d}`;;

let IN_HECKE_MATRICES = prove
 (`!n g. g IN hecke_matrices n <=>
         ?a b d. a * d = n /\ b < d /\
                 g = ring_mat2 (&a) (&b) (&0) (&d)`,
  REWRITE_TAC[hecke_matrices; IN_ELIM_THM] THEN MESON_TAC[]);;

let IN_HECKE_MATRICES_MAT2 = prove
 (`!n a b c d:int.
        ~(n = 0)
        ==> (ring_mat2 a b c d IN hecke_matrices n <=>
             &0 < a /\ &0 <= b /\ b < d /\ c = &0 /\ a * d = &n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_HECKE_MATRICES; RING_MAT2_EQ] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; INT_OF_NUM_MUL; LT_NZ] THEN
    ASM_SMT_TAC[];
    MAP_EVERY EXISTS_TAC
     [`num_of_int a`; `num_of_int b`; `num_of_int d`] THEN
    ASM_SMT_TAC[INT_OF_NUM_MUL]]);;

let HECKE_MATRICES_ALT = prove
 (`!n. ~(n = 0)
       ==> hecke_matrices n =
           {ring_mat2 (&a) (&b) (&0) (&(n DIV a)):int^2^2 | a,b |
            a divides n /\ b < n DIV a}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_HECKE_MATRICES; IN_ELIM_THM] THEN
  ASM_SMT_TAC[DIV_MULT; DIVIDES_DIV_MULT]);;

let FINITE_HECKE_MATRICES = prove
 (`!n. ~(n = 0) ==> FINITE(hecke_matrices n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKE_MATRICES_ALT] THEN
  MP_TAC(ISPECL
   [`\a b. ring_mat2 (&a) (&b) (&0) (&(n DIV a)):int^2^2`;
    `{a | a divides n}`; `\a. {b | b < n DIV a}`]
   FINITE_PRODUCT_DEPENDENT) THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let VSUM_HECKE_MATRICES = prove
 (`!n (f:int^2^2->real^N).
        ~(n = 0)
        ==> vsum (hecke_matrices n) f =
            vsum {a | a divides n}
                 (\a. vsum {b | b < n DIV a}
                           (\b. f(ring_mat2 (&a) (&b) (&0) (&(n DIV a)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke_matrices n =
    IMAGE (\(a,b). ring_mat2 (&a) (&b) (&0) (&(n DIV a)):int^2^2)
          {a,b | a IN {a | a divides n} /\ b IN {b | b < n DIV a}}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[HECKE_MATRICES_ALT; EXTENSION; IN_IMAGE; EXISTS_PAIR_THM;
      IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_IMAGE; FINITE_PRODUCT_DEPENDENT; FINITE_DIVISORS;
    FINITE_NUMSEG_LT; FORALL_PAIR_THM; RING_MAT2_EQ;
    INT_OF_NUM_EQ; VSUM_VSUM_PRODUCT] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM]);;

let HECKE_MATRICES_DET = prove
 (`!n g. g IN hecke_matrices n ==> ring_matrix_det integer_ring g = &n`,
  ASM_SMT_TAC[IN_HECKE_MATRICES; INTEGER_MATRIX_DET_MAT2; INT_OF_NUM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Every integer matrix g of determinant n > 0 is h m with h in the modular  *)
(* group and m in hecke_matrices n (by the Euclidean algorithm on the first  *)
(* column and a division with remainder), and h and m are unique.            *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_EXISTS = prove
 (`!n g. ~(n = 0) /\ ring_matrix_det integer_ring g = &n
         ==> ?h m. h IN group_carrier modular_group /\
                   m IN hecke_matrices n /\
                   g = ring_matrix_mul integer_ring h m`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_DET_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `z:int`; `w:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:int`; `z:int`] INT_GCD_EXISTS_POS) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `x1:int`)
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `z1:int`)
        (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
          (ASSUME_TAC o SYM))))))) THEN
  SUBGOAL_THEN `~(&n:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (e:int)` ASSUME_TAC THENL
   [ASM_CASES_TAC `e:int = &0` THENL [ALL_TAC; ASM_INT_ARITH_TAC] THEN
    UNDISCH_TAC `~(&n:int = &0)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MAP_EVERY UNDISCH_TAC
     [`x * w - y * z = &n:int`; `x = e * x1:int`; `z = e * z1:int`;
      `e:int = &0`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `x1 * u + z1 * v = &1:int` ASSUME_TAC THENL
   [SUBGOAL_THEN `(e:int) * (x1 * u + z1 * v) = e * &1` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`x * u + z * v = e:int`; `x = e * x1:int`; `z = e * z1:int`] THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[INT_EQ_MUL_LCANCEL] THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `d = x1 * w - z1 * y:int` THEN
  ABBREV_TAC `b = u * y + v * w:int` THEN
  SUBGOAL_THEN `(e:int) * d = &n` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`x * w - y * z = &n:int`; `x = e * x1:int`; `z = e * z1:int`;
      `x1 * w - z1 * y = d:int`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (d:int)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`e:int`; `d:int`] (CONJUNCT1 INT_LT_MUL_EQ)) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:int`; `d:int`] INT_DIVISION) THEN
  ASM_SIMP_TAC[INT_ARITH `&0 < d ==> ~(d:int = &0) /\ abs d = d`] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `ring_mat2 x1 (b div d * x1 - v) z1 (u + b div d * z1):int^2^2` THEN
  EXISTS_TAC `ring_mat2 e (b rem d) (&0) d:int^2^2` THEN
  ASM_SIMP_TAC[IN_MODULAR_GROUP_MAT2; IN_HECKE_MATRICES_MAT2;
               INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  MAP_EVERY UNDISCH_TAC
   [`x1 * u + z1 * v = &1:int`; `x1 * w - z1 * y = d:int`;
    `u * y + v * w = b:int`; `b = b div d * d + b rem d`] THEN
  CONV_TAC INT_RING);;

let HECKE_MATRICES_UNIQUE_LEMMA_1 = prove
 (`!n h m m'.
        ~(n = 0) /\ h IN group_carrier modular_group /\
        m IN hecke_matrices n /\ m' IN hecke_matrices n /\
        ring_matrix_mul integer_ring h m = m'
        ==> m = m'`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN ASM_SIMP_TAC[FORALL_RING_MAT2;
    IN_MODULAR_GROUP_MAT2; IN_HECKE_MATRICES_MAT2; INTEGER_MATRIX_MUL_MAT2;
    RING_MAT2_EQ] THEN
  MAP_EVERY X_GEN_TAC
   [`p:int`; `q:int`; `r:int`; `s:int`; `a:int`; `b:int`; `c:int`;
    `d:int`; `a':int`; `b':int`; `c':int`; `d':int`] THEN
  STRIP_TAC THEN
  UNDISCH_THEN `c:int = &0` SUBST_ALL_TAC THEN
  UNDISCH_THEN `c':int = &0` SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_MUL_RZERO; INT_ADD_RID]) THEN
  SUBGOAL_THEN `r:int = &0` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [INT_MUL_LZERO; INT_MUL_RZERO; INT_ADD_LID; INT_SUB_RZERO]) THEN
  UNDISCH_TAC `p * s:int = &1` THEN REWRITE_TAC[INT_MUL_EQ_1] THEN
  DISCH_THEN(DISJ_CASES_THEN(CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
   [ALL_TAC; ASM_INT_ARITH_TAC] THEN
  SUBGOAL_THEN `q:int = &0` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(INT_ARITH
     `~(&1 <= q) /\ ~(q <= -- &1) ==> q:int = &0`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `&0 <= (q - &1) * d:int` MP_TAC THENL
       [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;
        ASM_INT_ARITH_TAC];
      SUBGOAL_THEN `&0 <= (--q - &1) * d:int` MP_TAC THENL
       [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;
        ASM_INT_ARITH_TAC]];
    ASM_INT_ARITH_TAC]);;

let HECKE_MATRICES_UNIQUE = prove
 (`!n h h' m m'.
        ~(n = 0) /\
        h IN group_carrier modular_group /\
        h' IN group_carrier modular_group /\
        m IN hecke_matrices n /\ m' IN hecke_matrices n /\
        ring_matrix_mul integer_ring h m = ring_matrix_mul integer_ring h' m'
        ==> h = h' /\ m = m'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_MATRICES_UNIQUE_LEMMA_1 THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `group_mul modular_group (group_inv modular_group h') h`] THEN
    ASM_SMT_TAC[GROUP_MUL; GROUP_INV; INTEGER_MATRIX_MUL_LCANCEL;
      IN_MODULAR_GROUP; INTEGER_MATRIX_MUL_ASSOC; MODULAR_GROUP_MUL;
      GROUP_MUL_RINV; GROUP_MUL_LID];
    ASM_SMT_TAC[INTEGER_MATRIX_MUL_RCANCEL; HECKE_MATRICES_DET]]);;

(* ------------------------------------------------------------------------- *)
(* Right multiplication by an element h of the modular group permutes the    *)
(* matrices of hecke_matrices n, up to left multiplication by elements of    *)
(* the modular group.                                                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_PERMUTES = prove
 (`!n h. ~(n = 0) /\ h IN group_carrier modular_group
         ==> ?p. p permutes hecke_matrices n /\
                 !m. m IN hecke_matrices n
                     ==> ?h'. h' IN group_carrier modular_group /\
                              ring_matrix_mul integer_ring m h =
                              ring_matrix_mul integer_ring h' (p m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ?m'. m IN hecke_matrices n
             ==> m' IN hecke_matrices n /\
                 ?h'. h' IN group_carrier modular_group /\
                      ring_matrix_mul integer_ring m h =
                      ring_matrix_mul integer_ring h' m'`
  MP_TAC THENL
   [X_GEN_TAC `m:int^2^2` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `ring_matrix_mul integer_ring (m:int^2^2) (h:int^2^2)`]
     HECKE_MATRICES_EXISTS) THEN
    ASM_SMT_TAC[INTEGER_MATRIX_DET_MUL; HECKE_MATRICES_DET; IN_MODULAR_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `p:int^2^2->int^2^2` THEN DISCH_TAC THEN
  EXISTS_TAC
   `\m. if m IN hecke_matrices n then (p:int^2^2->int^2^2) m else m` THEN
  ASM_SIMP_TAC[PERMUTES_FINITE_INJECTIVE; FINITE_HECKE_MATRICES] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x IN hecke_matrices n` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `y IN hecke_matrices n` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `y:int^2^2` th) THEN MP_TAC(SPEC `x:int^2^2` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `h1:int^2^2` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `h2:int^2^2` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL
   [`n:num`; `group_mul modular_group h2 (group_inv modular_group h1)`;
    `ring_matrix_1 integer_ring:int^2^2`; `x:int^2^2`; `y:int^2^2`]
   HECKE_MATRICES_UNIQUE) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM MODULAR_GROUP_ID; GROUP_ID] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[MODULAR_GROUP_ID; INTEGER_MATRIX_MUL_LID] THEN
  ASM_SMT_TAC[INTEGER_MATRIX_MUL_RCANCEL; IN_MODULAR_GROUP;
    INTEGER_MATRIX_MUL_ASSOC; MODULAR_GROUP_MUL; GROUP_MUL_LINV;
      GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The operator T_n of weight k: n^(k-1) times the sum of the slashes by the *)
(* matrices of hecke_matrices n. It maps holomorphic functions on the upper  *)
(* half-plane to holomorphic functions.                                      *)
(* ------------------------------------------------------------------------- *)

let hecke_operator = new_definition
 `hecke_operator n (k:int) (f:complex->complex) =
        \z. complex_zpow (Cx(&n)) (k - &1) *
            vsum (hecke_matrices n) (\g. modular_slash k g f z)`;;

let HECKE_OPERATOR_EXPLICIT = prove
 (`!n k f z.
        ~(n = 0)
        ==> hecke_operator n k f z =
            complex_zpow (Cx(&n)) (k - &1) *
            vsum {a | a divides n}
                 (\a. vsum {b | b < n DIV a}
                           (\b. f((Cx(&a) * z + Cx(&b)) / Cx(&(n DIV a)))) /
                      complex_zpow (Cx(&(n DIV a))) k)`,
  ASM_SIMP_TAC[hecke_operator; VSUM_HECKE_MATRICES;
    MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th; complex_div;
    VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT]);;

let HOLOMORPHIC_ON_HECKE_OPERATOR = prove
 (`!n k f. ~(n = 0) /\ f holomorphic_on upper_halfplane
           ==> hecke_operator n k f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
  ASM_SMT_TAC[FINITE_HECKE_MATRICES; ETA_AX; HOLOMORPHIC_ON_MODULAR_SLASH;
    HECKE_MATRICES_DET]);;

(* ------------------------------------------------------------------------- *)
(* T_n preserves invariance under the modular group and boundedness at       *)
(* +i oo, hence the modular forms of weight k and level one.                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_HECKE_OPERATOR = prove
 (`!n k f h z.
        ~(n = 0) /\
        (!g w. g IN group_carrier modular_group /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        h IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash k h (hecke_operator n k f) z =
            hecke_operator n k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_slash k h (hecke_operator n k f) z =
    complex_zpow (Cx(&n)) (k - &1) *
    vsum (hecke_matrices n)
         (\m. modular_slash k h (modular_slash k m f) z)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[hecke_operator; MODULAR_SLASH; complex_div; VSUM_COMPLEX_RMUL;
      FINITE_HECKE_MATRICES; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_operator] THEN AP_TERM_TAC THEN
  MP_TAC(SPEC_ALL HECKE_MATRICES_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS `vsum (hecke_matrices n) ((\m. modular_slash k m f z) o
    (p:int^2^2->int^2^2))` THEN
  ASM_SMT_TAC[VSUM_EQ; o_THM; IN_MODULAR_GROUP;
    HECKE_MATRICES_DET; MODULAR_SLASH_MUL; MODULAR_SLASH_MUL_INVARIANT;
    VSUM_INJECTION; PERMUTES_FINITE_INJECTIVE; FINITE_HECKE_MATRICES]);;

let EVENTUALLY_BOUNDED_HECKE_OPERATOR = prove
 (`!n k f.
        ~(n = 0) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ?B. eventually (\z. norm(hecke_operator n k f z) <= B)
                           at_im_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN
  REWRITE_TAC[EVENTUALLY_BOUNDED_CONST] THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_VSUM THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES; FORALL_RING_MAT2;
    IN_HECKE_MATRICES_MAT2] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; ASM_MESON_TAC[]]);;

let HECKE_OPERATOR_MODULAR_FORMS = prove
 (`!n k f. ~(n = 0) /\
           f IN modular_forms k (group_carrier modular_group)
           ==> hecke_operator n k f IN
               modular_forms k (group_carrier modular_group)`,
  ASM_SMT_TAC[MODULAR_FORMS_LEVEL_ONE; HOLOMORPHIC_ON_HECKE_OPERATOR;
    MODULAR_SLASH_HECKE_OPERATOR; EVENTUALLY_BOUNDED_HECKE_OPERATOR]);;

(* ------------------------------------------------------------------------- *)
(* The operator T_n of weight k on coefficient sequences:                    *)
(* hecke_coefficient n k c m is the sum over the common divisors d of n and  *)
(* m of d^(k-1) c((n DIV d) * (m DIV d)).                                    *)
(* ------------------------------------------------------------------------- *)

let hecke_coefficient = new_definition
 `hecke_coefficient n (k:int) (c:num->complex) m =
        vsum {d | d divides n /\ d divides m}
             (\d. complex_zpow (Cx(&d)) (k - &1) *
                  c((n DIV d) * (m DIV d)))`;;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of T_n f for a function f with a q-series on the upper    *)
(* half-plane. For a d = n, the sum over b < d of f((a z + b) / d) is d      *)
(* times the sum of c(d j) q^(a j).                                          *)
(* ------------------------------------------------------------------------- *)

let QSERIES_HECKE_ROW = prove
 (`!a d f c z.
        ~(a = 0) /\ ~(d = 0) /\
        (!w. w IN upper_halfplane
             ==> ((\m. c m * nome (&1) w pow m) sums f w) (from 0)) /\
        z IN upper_halfplane
        ==> ((\j. Cx(&d) * c(d * j) * nome (&1) z pow (a * j)) sums
             vsum {b | b < d} (\b. f((Cx(&a) * z + Cx(&b)) / Cx(&d))))
            (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\b m. (c:num->complex) m *
           nome (&1) ((Cx(&a) * z + Cx(&b)) / Cx(&d)) pow m`;
    `\b. (f:complex->complex)((Cx(&a) * z + Cx(&b)) / Cx(&d))`;
    `from 0`; `{b | b < d:num}`] SERIES_VSUM_FINITE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX;
     REAL_LT_DIV; REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b m. nome (&1) ((Cx(&a) * z + Cx(&b)) / Cx(&d)) pow m =
          nome (&1) (Cx(&a) * z / Cx(&d)) pow m *
          cexp(Cx(&2) * Cx pi * ii * Cx(&m / &d)) pow b`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_N; GSYM CEXP_ADD] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CX_DIV; complex_div] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT;
    VSUM_COMPLEX_ROOT_UNITY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\j. Cx(&d) * (c:num->complex)(d * j) *
         nome (&1) (Cx(&a) * z / Cx(&d)) pow (d * j)`;
    `vsum {b | b < d}
          (\b. (f:complex->complex)((Cx(&a) * z + Cx(&b)) / Cx(&d)))`;
    `d:num`] SERIES_DILATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0] THEN
    UNDISCH_TAC `(d:num) divides m` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    DISCH_THEN(SUBST1_TAC o ONCE_REWRITE_RULE[MULT_SYM]) THEN
    CONV_TAC COMPLEX_RING;
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN UNDISCH_TAC `~(d = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD]);;

let HECKE_OPERATOR_QSERIES_LEMMA_1 = prove
 (`!a d k. ~(d = 0)
           ==> complex_zpow (Cx(&(a * d))) (k - &1) *
               inv(complex_zpow (Cx(&d)) k) * Cx(&d) =
               complex_zpow (Cx(&a)) (k - &1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_ZPOW_MUL] THEN
  SUBGOAL_THEN
   `complex_zpow (Cx(&d)) k = complex_zpow (Cx(&d)) (k - &1) * Cx(&d)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_ZPOW_ADD; CX_INJ; COMPLEX_ZPOW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&d) = Cx(&0)) /\
    ~(complex_zpow (Cx(&d)) (k - &1) = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
    CONV_TAC COMPLEX_FIELD]);;

let HECKE_OPERATOR_QSERIES = prove
 (`!n k f c.
        ~(n = 0) /\
        (!w. w IN upper_halfplane
             ==> ((\m. c m * nome (&1) w pow m) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\m. hecke_coefficient n k c m * nome (&1) z pow m) sums
                     hecke_operator n k f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_EXPLICIT; GSYM VSUM_COMPLEX_LMUL;
               FINITE_DIVISORS] THEN
  SUBGOAL_THEN
   `!m. hecke_coefficient n k c m * nome (&1) z pow m =
        vsum {a | a divides n}
             (\a. if a divides m
                  then complex_zpow (Cx(&a)) (k - &1) *
                       c((n DIV a) * (m DIV a)) * nome (&1) z pow m
                  else vec 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[hecke_coefficient; GSYM VSUM_RESTRICT_SET; IN_ELIM_THM;
      GSYM VSUM_COMPLEX_RMUL; FINITE_COMMON_DIVISORS_EQ; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_VSUM_FINITE THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(n DIV a = 0) /\ a * n DIV a = n`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\m. if a divides m
        then (\j. complex_zpow (Cx(&a)) (k - &1) *
                  (c:num->complex)(n DIV a * j) *
                  nome (&1) z pow (a * j)) (m DIV a)
        else vec 0` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [MATCH_MP SERIES_DILATION (ASSUME `~(a = 0)`)] THEN
  MP_TAC(ISPECL [`a:num`; `n DIV a`; `f:complex->complex`; `c:num->complex`;
                 `z:complex`] QSERIES_HECKE_ROW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `complex_zpow (Cx(&n)) (k - &1) *
    inv(complex_zpow (Cx(&(n DIV a))) k)` o
   MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ASM_SMT_TAC[HECKE_OPERATOR_QSERIES_LEMMA_1; COMPLEX_MUL_AC];
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC]]);;

let QCOEFFICIENT_HECKE_OPERATOR_QSERIES = prove
 (`!n k f c.
        ~(n = 0) /\
        (!w. w IN upper_halfplane
             ==> ((\m. c m * nome (&1) w pow m) sums f w) (from 0))
        ==> qcoefficient (&1) (hecke_operator n k f) =
            hecke_coefficient n k c`,
  ASM_SMT_TAC[QCOEFFICIENT_UNIQUE; IN_UPPER_HALFPLANE;
    HECKE_OPERATOR_QSERIES]);;

let QCOEFFICIENT_HECKE_OPERATOR = prove
 (`!n k f. ~(n = 0) /\
           f IN modular_forms k (group_carrier modular_group)
           ==> qcoefficient (&1) (hecke_operator n k f) =
               hecke_coefficient n k (qcoefficient (&1) f)`,
  ASM_SMT_TAC[QCOEFFICIENT_HECKE_OPERATOR_QSERIES; MODULAR_FORMS_QSERIES;
    MODULAR_GROUP_GENERATORS]);;

(* ------------------------------------------------------------------------- *)
(* The upper left entry of a matrix of hecke_matrices m is a natural number. *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_NUM_OF_INT = prove
 (`!m g. g IN hecke_matrices m
         ==> &(num_of_int(g$1$1)) = g$1$1 /\
             (!n. coprime(num_of_int(g$1$1),n) <=> coprime(g$1$1,&n))`,
  REWRITE_TAC[IN_HECKE_MATRICES] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM; num_coprime]);;
