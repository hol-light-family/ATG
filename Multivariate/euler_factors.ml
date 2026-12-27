(* ========================================================================= *)
(* The product of 1 - z y over the n-th roots of unity z.                    *)
(*                                                                           *)
(*   CPRODUCT_ONE_SUB_ROOTS_UNITY: for n <> 0 the product of 1 - z y over    *)
(*     the z with z^n = 1 is 1 - y^n                                         *)
(* On the way:                                                               *)
(*   COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT_MONIC, COMPLEX_POLYFUN_ROOTS_FACTOR: *)
(*     the roots of a polynomial function factor out, and the quotient has   *)
(*     the same leading coefficient                                          *)
(*   CPRODUCT_SUB_ROOTS_UNITY: the product of z - w over the w with w^n = 1  *)
(*     is z^n - 1                                                            *)
(*                                                                           *)
(* Method. z^n - 1 has the n roots w with w^n = 1, so it is the product of   *)
(* the z - w times a polynomial of degree 0 with the leading coefficient 1.  *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 11 theorems of this file are kept.   *)

needs "Multivariate/zeta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The roots of a polynomial function factor out, with the same leading      *)
(* coefficient.                                                              *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT_MONIC = prove
 (`!a c n. 1 <= n /\ vsum(0..n) (\i. c i * a pow i) = Cx(&0)
           ==> ?b. b(n - 1) = c n /\
                   !z. vsum(0..n) (\i. c i * z pow i) =
                       (z - a) * vsum(0..n-1) (\i. b i * z pow i)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\j. vsum (j + 1..n) (\i. (c:num->complex) i * a pow (i - j - 1))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID];
    X_GEN_TAC `z:complex` THEN
    MP_TAC(ISPECL [`c:num->complex`; `z:complex`; `a:complex`; `n:num`]
      COMPLEX_SUB_POLYFUN) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO]]);;

let COMPLEX_POLYFUN_ROOTS_FACTOR = prove
 (`!s. FINITE s
       ==> !n c. CARD s <= n /\
                 (!a. a IN s ==> vsum(0..n) (\i. c i * a pow i) = Cx(&0))
                 ==> ?b. b(n - CARD s) = c n /\
                         !z. vsum(0..n) (\i. c i * z pow i) =
                             cproduct s (\a. z - a) *
                             vsum(0..n - CARD s) (\i. b i * z pow i)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES; CPRODUCT_CLAUSES; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `s:complex->bool`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[CARD_CLAUSES; CPRODUCT_CLAUSES; FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "roots"))) THEN
  MP_TAC(SPEC_ALL COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT_MONIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fac"))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n - 1`; `b1:num->complex`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:num->complex` THEN
  ASM_REWRITE_TAC[ARITH_RULE `n - SUC m = (n - 1) - m`;
                  GSYM COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The roots of unity: z^n - 1 is the product of the z - w, and 1 - y^n is   *)
(* the product of the 1 - w y.                                               *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POW_SUB_CONST_POLYFUN = prove
 (`!n a z.
        1 <= n
        ==> vsum(0..n) (\i. (if i = 0 then --a else if i = n then Cx(&1)
                             else Cx(&0)) * z pow i) =
            z pow n - a`,
  ASM_SIMP_TAC[VSUM_CLAUSES_RIGHT; LE_1; LE_0] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
  ASM_SIMP_TAC[LE_1; ARITH_RULE `1 <= n /\ 1 <= i /\ i <= n - 1
                           ==> ~(i = n)`] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; complex_pow; COMPLEX_MUL_RID] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; VECTOR_ADD_RID] THEN
  CONV_TAC COMPLEX_RING);;

let CPRODUCT_SUB_ROOTS_UNITY = prove
 (`!n z. ~(n = 0)
         ==> cproduct {w | w pow n = Cx(&1)} (\w. z - w) =
             z pow n - Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `{w:complex | w pow n = Cx(&1)}`
    COMPLEX_POLYFUN_ROOTS_FACTOR) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_ROOTS_UNITY; CARD_COMPLEX_ROOTS_UNITY] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`n:num`;
    `\i. if i = 0 then --Cx(&1) else if i = n then Cx(&1) else Cx(&0)`]) THEN
  ASM_SIMP_TAC[COMPLEX_POW_SUB_CONST_POLYFUN; LE_REFL; SUB_REFL;
               IN_ELIM_THM; COMPLEX_SUB_REFL; VSUM_SING_NUMSEG; complex_pow;
               COMPLEX_MUL_RID] THEN
  ASM_SMT_TAC[COMPLEX_MUL_RID]);;

let CPRODUCT_ONE_SUB_ROOTS_UNITY = prove
 (`!n y. ~(n = 0)
         ==> cproduct {z | z pow n = Cx(&1)} (\z. Cx(&1) - z * y) =
             Cx(&1) - y pow n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `y = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; CPRODUCT_1;
                    COMPLEX_POW_ZERO];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cproduct {z | z pow n = Cx(&1)} (\z. y * (inv y - z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN UNDISCH_TAC `~(y = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_MUL; CPRODUCT_CONST; CPRODUCT_SUB_ROOTS_UNITY;
    FINITE_COMPLEX_ROOTS_UNITY; CARD_COMPLEX_ROOTS_UNITY; LE_1;
    COMPLEX_POW_INV] THEN
  SUBGOAL_THEN `~(y pow n = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  SPEC_TAC(`y pow n`,`w:complex`) THEN CONV_TAC COMPLEX_FIELD);;
