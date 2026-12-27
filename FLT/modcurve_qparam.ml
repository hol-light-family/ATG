(* ========================================================================= *)
(* The q-parameter: the Laurent q-series of a product, and a Laurent         *)
(* q-series is fixed by its sums on the upper half plane.                    *)
(*                                                                           *)
(* The theorems:                                                             *)
(*   HASSUM_QPARAM_MUL_LAURENT                                               *)
(*   LAURENT_QPARAM_COEFF_UNIQUE                                             *)
(* Conventions: the q-parameter at width h is nome h                         *)
(* (Multivariate/periodic_holomorphic.ml); its power m for m:int is nome h   *)
(* (Cx(real_of_int m) * z); Laurent series over C are the carrier of         *)
(* laurent_field complex_ring; sums over int are family_sums (:int)          *)
(* (unconditional sums, Multivariate/family_sums.ml).                        *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 41 theorems of this file are kept.   *)

needs "FLT/mf_leancore.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;

let HASSUM_QPARAM_MUL_LAURENT_QNOME_ADD = prove
 (`!h z (m:int) n.
        nome h (Cx(real_of_int(m + &n)) * z) =
        nome h (Cx(real_of_int m) * z) * nome h z pow n`,
  REWRITE_TAC[int_add_th; int_of_num_th; CX_ADD; COMPLEX_ADD_RDISTRIB;
              NOME_ADD; NOME_POW]);;

let HASSUM_QPARAM_LAURENT_SHIFT = prove
 (`!h z (c:int->complex) n l.
        (!j. j < --(&n) ==> c j = Cx(&0)) /\
        ((\m. c m * nome h (Cx(real_of_int m) * z)) family_sums l) (:int)
        ==> ((\i. c(&i - &n) * nome h z pow i) sums (nome h z pow n * l))
            (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FROM_0] THEN
  MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC `\i:num. nome h z pow n *
                      (c(&i - &n:int) *
                       nome h (Cx(real_of_int(&i - &n)) * z))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `z:complex`; `&i - &n:int`; `n:num`]
                  HASSUM_QPARAM_MUL_LAURENT_QNOME_ADD) THEN
    REWRITE_TAC[INT_SUB_ADD; int_of_num_th; GSYM NOME_POW] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL] THEN
  MP_TAC(ISPECL [`(:int)`; `IMAGE (\i:num. &i - &n:int) (:num)`;
                 `\m. (c:int->complex) m * nome h (Cx(real_of_int m) * z)`;
                 `l:complex`] FAMILY_SUMS_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN X_GEN_TAC `m:int` THEN
    ASM_CASES_TAC `m < --(&n:int)` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `num_of_int(m + &n)`) THEN
    ASM_SMT_TAC[];
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[]] THEN
  ASM_SMT_TAC[FAMILY_SUMS_REINDEX; o_DEF]);;

let HASSUM_QPARAM_MUL_LAURENT_LUNSHIFT = prove
 (`!h (c:int->complex) n g.
        &0 < h /\
        (!j. j < --(&n) ==> c j = Cx(&0)) /\
        (!z. z IN upper_halfplane
             ==> ((\i. c(&i - &n) * nome h z pow i) sums
                  (nome h z pow n * g z)) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\m. c m * nome h (Cx(real_of_int m) * z))
                     family_sums (g z)) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(nome h z pow n = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(:int)`; `IMAGE (\i:num. &i - &n:int) (:num)`;
                 `\m. (c:int->complex) m * nome h (Cx(real_of_int m) * z)`;
                 `(g:complex->complex) z`] FAMILY_SUMS_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN X_GEN_TAC `m:int` THEN
    ASM_CASES_TAC `m < --(&n:int)` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `num_of_int(m + &n)`) THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`\i:num. &i - &n:int`; `(:num)`;
                 `\m. (c:int->complex) m * nome h (Cx(real_of_int m) * z)`;
                 `(g:complex->complex) z`] FAMILY_SUMS_REINDEX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNIV; INT_ARITH `x - n:int = y - n <=> x = y`;
                INT_OF_NUM_EQ];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]] THEN
  SUBGOAL_THEN
   `((\i. c(&i - &n:int) * nome h z pow i)
     family_sums (nome h z pow n * g z)) (:num)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `\z. nome h z pow n * (g:complex->complex) z`;
                   `\i. (c:int->complex)(&i - &n)`; `z:complex`]
                  QEXPANSION_ABSCONV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `family_summable (:num)
        (\i. c(&i - &n:int) * nome h z pow i)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC USUMMABLE_REAL_SUMMABLE THEN
      EXISTS_TAC `\i. norm(c(&i - &n:int) * nome h z pow i)` THEN
      ASM_REWRITE_TAC[REAL_SUMMABLE; o_DEF; GSYM FROM_0; REAL_LE_REFL];
      ALL_TAC] THEN
    ASM_SMT_TAC[USUMS_USUM; SERIES_UNIQUE; FROM_0; FAMILY_SUMS_SERIES];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(nome h z pow n)` o
             MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`h:real`; `z:complex`; `&i - &n:int`; `n:num`]
                  HASSUM_QPARAM_MUL_LAURENT_QNOME_ADD) THEN
    REWRITE_TAC[INT_SUB_ADD; int_of_num_th; GSYM NOME_POW] THEN
    UNDISCH_TAC `~(nome h z pow n = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    UNDISCH_TAC `~(nome h z pow n = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

let HASSUM_QPARAM_MUL_LAURENT_LMULCOEFF = prove
 (`!A B n.
        A IN ring_carrier(laurent_field complex_ring) /\
        B IN ring_carrier(laurent_field complex_ring) /\
        (!j. j < --(&n) ==> laurent_coeff complex_ring j A = Cx(&0)) /\
        (!j. j < --(&n) ==> laurent_coeff complex_ring j B = Cx(&0))
        ==> (!m. m < --(&2 * &n)
                 ==> laurent_coeff complex_ring m
                       (ring_mul (laurent_field complex_ring) A B) =
                     Cx(&0)) /\
            (!i. laurent_coeff complex_ring (&i - &2 * &n)
                   (ring_mul (laurent_field complex_ring) A B) =
                 vsum(0..i)
                  (\j. laurent_coeff complex_ring (&j - &n) A *
                       laurent_coeff complex_ring (&(i - j) - &n) B))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `A:(((1->num)->real^2)#((1->num)->real^2)->bool)`;
                 `B:(((1->num)->real^2)#((1->num)->real^2)->bool)`; `n:num`]
                LAURENT_COEFF_MUL) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_INT_SEG] THEN DISCH_THEN(K ALL_TAC) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{j:int | --(&n) <= j /\ j <= m + &n} = {}` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]];
    X_GEN_TAC `i:num`] THEN
  SUBGOAL_THEN `{j:int | --(&n) <= j /\ j <= (&i - &2 * &n) + &n} =
                IMAGE (\j. &j - &n) (0..i)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
    X_GEN_TAC `j:int` THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `num_of_int(j + &n)` THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[VSUM_IMAGE; FINITE_NUMSEG; VSUM_EQ_NUMSEG; o_DEF]);;

let HASSUM_QPARAM_MUL_LAURENT = prove
 (`!h A B (f:complex->complex) g.
        &0 < h /\
        A IN ring_carrier(laurent_field complex_ring) /\
        B IN ring_carrier(laurent_field complex_ring) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m A *
                           nome h (Cx(real_of_int m) * z)) family_sums (f z))
                  (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m B *
                           nome h (Cx(real_of_int m) * z)) family_sums (g z))
                  (:int))
        ==> !z. z IN upper_halfplane
                ==> ((\m:int. laurent_coeff complex_ring m
                                (ring_mul (laurent_field complex_ring) A B) *
                              nome h (Cx(real_of_int m) * z))
                     family_sums (f z * g z)) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?n. (!j. j < --(&n) ==> laurent_coeff complex_ring j A = Cx(&0)) /\
        (!j. j < --(&n) ==> laurent_coeff complex_ring j B = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`;
                   `A:(((1->num)->real^2)#((1->num)->real^2)->bool)`]
                  LAURENT_COEFF_BOUNDED) THEN
    MP_TAC(ISPECL [`complex_ring`;
                   `B:(((1->num)->real^2)#((1->num)->real^2)->bool)`]
                  LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_TAC `b2:int`) THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:int`) THEN
    EXISTS_TAC `num_of_int(abs b1 + abs b2)` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HASSUM_QPARAM_MUL_LAURENT_LMULCOEFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT_LUNSHIFT THEN EXISTS_TAC `2 * n` THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `\z. nome h z pow n * (f:complex->complex) z`;
    `\z. nome h z pow n * (g:complex->complex) z`;
    `\i. laurent_coeff complex_ring (&i - &n)
           (A:(((1->num)->real^2)#((1->num)->real^2)->bool))`;
    `\i. laurent_coeff complex_ring (&i - &n)
           (B:(((1->num)->real^2)#((1->num)->real^2)->bool))`]
   QEXPANSION_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HASSUM_QPARAM_LAURENT_SHIFT];
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[MULT_2; COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING]);;

let LAURENT_QPARAM_COEFF_UNIQUE =
  prove
   (`!h A B (f:complex->complex).
        &0 < h /\
        A IN ring_carrier(laurent_field complex_ring) /\
        B IN ring_carrier(laurent_field complex_ring) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m A *
                           nome h (Cx(real_of_int m) * z)) family_sums (f z))
                  (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m B *
                           nome h (Cx(real_of_int m) * z)) family_sums (f z))
                  (:int))
        ==> A = B`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?n:num. (!j. j < --(&n) ==> laurent_coeff complex_ring j A = Cx(&0)) /\
              (!j. j < --(&n) ==> laurent_coeff complex_ring j B = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `complex_ring` LAURENT_COEFF_BOUNDED) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN(fun th ->
        MP_TAC(MATCH_MP th
          (ASSUME `A IN ring_carrier(laurent_field complex_ring)`)) THEN
        MP_TAC(MATCH_MP th
          (ASSUME `B IN ring_carrier(laurent_field complex_ring)`))) THEN
      DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
      DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
      EXISTS_TAC `num_of_int(abs a + abs b)` THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    MP_TAC(ISPECL
     [`h:real`; `\z. nome h z pow n * (f:complex->complex) z`;
      `\i:num. laurent_coeff complex_ring (&i - &n) A`;
      `\i:num. laurent_coeff complex_ring (&i - &n) B`] QEXPANSION_UNIQUE) THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[HASSUM_QPARAM_LAURENT_SHIFT];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `i:int` THEN
    ASM_CASES_TAC `i < --(&n:int)` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(i + &n)`) THEN
    ASM_SMT_TAC[]);;
