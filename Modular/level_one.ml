(* ========================================================================= *)
(* Modular forms of level one: the structure of the spaces of forms.         *)
(*                                                                           *)
(* Write M_k = modular_forms k (group_carrier modular_group) and             *)
(* S_k = cusp_forms k (group_carrier modular_group) for an integer k,        *)
(* E_k = eisenstein_e k, Delta = modular_discriminant, and a_n(f) =          *)
(* qcoefficient (&1) f n for the coefficients of the q-expansion. Forms are  *)
(* total functions of which only the values on the upper half-plane matter,  *)
(* so equations between forms are stated for z IN upper_halfplane.           *)
(*                                                                           *)
(* Weight 0 and division by the discriminant:                                *)
(*   MODULAR_FORMS_WEIGHT_ZERO, CUSP_FORMS_WEIGHT_ZERO: M_0 is the constants *)
(*     and S_0 = 0 (by MODULAR_INVARIANT_BOUNDED_CONSTANT of                 *)
(*     Modular/modular_forms.ml: a bounded invariant holomorphic function is *)
(*     constant);                                                            *)
(*   MODULAR_FORMS_DIV, MODULAR_FORMS_DIV_DISCRIMINANT_POW: quotients by a   *)
(*     form without zeros, in particular f / Delta^m is in M_(k - 12 m) if   *)
(*     a_n(f) = 0 for n < m (by two lemmas on q-series of                    *)
(*     Multivariate/periodic_holomorphic.ml: division by a power of the      *)
(*     nome, QSERIES_DIV_NOME_POW, and powers of a series without constant   *)
(*     term, QCOEFFICIENT_POW_LOW);                                          *)
(*     MODULAR_FORMS_MUL_DISCRIMINANT_POW is the converse;                   *)
(*   MODULAR_FORMS_NEGATIVE_WEIGHT: M_k = 0 for k < 0.                       *)
(*                                                                           *)
(* Cusp forms and the Sturm bound:                                           *)
(*   CUSP_FORMS_LEVEL_ONE_DISCRIMINANT: S_k = Delta M_(k - 12);              *)
(*   MODULAR_FORMS_LEVEL_ONE_STURM, MODULAR_FORMS_LEVEL_ONE_STURM_EQ: a form *)
(*     of weight k is determined by its coefficients a_n with 12 n <= k.     *)
(*                                                                           *)
(* Small weights:                                                            *)
(*   MODULAR_FORMS_LEVEL_ONE_ODD_WEIGHT, MODULAR_FORMS_WEIGHT_TWO: M_k = 0   *)
(*     for odd k and for k = 2;                                              *)
(*   MODULAR_FORMS_LEVEL_ONE_DECOMPOSITION: if e is in M_k and a_0(e) = 1,   *)
(*     then every f in M_k is a_0(f) e + Delta g with g in M_(k - 12);       *)
(*   MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM: for k < 12 and for k = 14 this   *)
(*     gives f = a_0(f) e, so that M_k is spanned by e.                      *)
(*                                                                           *)
(* Identities between Eisenstein series and the discriminant:                *)
(*   EISENSTEIN_E_8_EISENSTEIN_E_4: E_8 = E_4^2;                             *)
(*   MODULAR_DISCRIMINANT_EISENSTEIN_E: 1728 Delta = E_4^3 - E_6^2.          *)
(*                                                                           *)
(* The bound for the dimension, in terms of coefficients: for a natural      *)
(* number k let d = k DIV 12 if k MOD 12 = 2 and d = k DIV 12 + 1 otherwise. *)
(* Then                                                                      *)
(*   MODULAR_FORMS_LEVEL_ONE_DIMENSION_UNIQUE: a form of weight k is         *)
(*     determined by a_0, ..., a_(d-1).                                      *)
(*                                                                           *)
(* Method. The discriminant has no zeros in the upper half-plane and its     *)
(* expansion starts with q, so a form whose expansion starts with q^m can be *)
(* divided by Delta^m; forms of negative weight vanish because a suitable    *)
(* product of powers of f and Delta is a cusp form of weight 0. This gives   *)
(* the Sturm bound and S_k = Delta M_(k - 12). A form f of weight 2 with     *)
(* constant term a satisfies f E_4 = a E_6 and f E_6 = a E_8 by the Sturm    *)
(* bound, and the coefficients of q give a = 0, hence f = 0. For the bound   *)
(* for the dimension, a form with a_n = 0 for n < d is Delta^d times a form  *)
(* of negative weight or of weight 2.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 46 theorems of this file are kept.  *)

needs "Modular/discriminant.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The forms of weight 0 and level one are the constants, since a            *)
(* holomorphic function on the upper half-plane that is invariant under the  *)
(* modular group and bounded at +i oo is constant                            *)
(* (MODULAR_INVARIANT_BOUNDED_CONSTANT).                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_WEIGHT_ZERO = prove
 (`!f. f IN modular_forms (&0) (group_carrier modular_group) <=>
       ?c. !z. z IN upper_halfplane ==> f z = c`,
  GEN_TAC THEN EQ_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FORMS_LEVEL_ONE; modular_slash; COMPLEX_ZPOW_0;
      COMPLEX_DIV_1; MODULAR_INVARIANT_BOUNDED_CONSTANT];
    ASM_SMT_TAC[MODULAR_FORMS_EQ; MODULAR_FORMS_CONST]]);;

let CUSP_FORMS_WEIGHT_ZERO = prove
 (`!f. f IN cusp_forms (&0) (group_carrier modular_group) <=>
       !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
    REWRITE_TAC[MODULAR_FORMS_WEIGHT_ZERO] THEN
    ASM_SMT_TAC[LIM_UNIQUE; TRIVIAL_LIMIT_AT_IM_POSINFINITY; LIM_EVENTUALLY;
      EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE; EVENTUALLY_MONO;
      CUSP_FORMS_LIM_NULL];
    ASM_SMT_TAC[CUSP_FORMS_EQ; CUSP_FORMS_0]]);;

(* ------------------------------------------------------------------------- *)
(* Quotients of forms of level one: if the denominator h does not vanish on  *)
(* the upper half-plane, and the q-expansion of f starts no earlier than     *)
(* that of h, then f / h is a modular form of the difference of the weights. *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_DIV = prove
 (`!k l m f h.
        f IN modular_forms k (group_carrier modular_group) /\
        h IN modular_forms l (group_carrier modular_group) /\
        (!z. z IN upper_halfplane ==> ~(h z = Cx(&0))) /\
        (!n. n < m ==> qcoefficient (&1) f n = Cx(&0)) /\
        (!n. n < m ==> qcoefficient (&1) h n = Cx(&0)) /\
        ~(qcoefficient (&1) h m = Cx(&0))
        ==> (\z. f z / h z) IN
            modular_forms (k - l) (group_carrier modular_group) /\
            qcoefficient (&1) (\z. f z / h z) 0 =
            qcoefficient (&1) f m / qcoefficient (&1) h m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\z. f z / h z) --> qcoefficient (&1) f m / qcoefficient (&1) h m)
    at_im_posinfinity`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\z. (f:complex->complex) z / h z) =
      (\z. (f z / nome (&1) z pow m) / (h z / nome (&1) z pow m))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
      SUBGOAL_THEN `~(nome (&1) z pow m = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC LIM_COMPLEX_DIV THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`&1`; `\z. (f:complex->complex) z / nome (&1) z pow m`;
        `\n. qcoefficient (&1) (f:complex->complex) (n + m)`; `&0`]
       QSERIES_LIMIT);
      MP_TAC(ISPECL
       [`&1`; `\z. (h:complex->complex) z / nome (&1) z pow m`;
        `\n. qcoefficient (&1) (h:complex->complex) (n + m)`; `&0`]
       QSERIES_LIMIT)] THEN
    REWRITE_TAC[REAL_LT_01; ADD_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC QSERIES_DIV_NOME_POW THEN
    ASM_SMT_TAC[IN_UPPER_HALFPLANE; MODULAR_FORMS_QSERIES;
      MODULAR_GROUP_GENERATORS];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_FORMS_LEVEL_ONE]) THEN
    REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE] THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC)) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`g:int^2^2`; `z:complex`])) THEN
      ASM_SIMP_TAC[modular_slash; COMPLEX_ZPOW_SUB;
        AUTOMORPHY_FACTOR_NONZERO_MODULAR] THEN
      SUBGOAL_THEN
       `~(complex_zpow (automorphy_factor g z) k = Cx(&0)) /\
        ~(complex_zpow (automorphy_factor g z) l = Cx(&0)) /\
        ~((h:complex->complex) z = Cx(&0))`
      MP_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_ZPOW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR];
          CONV_TAC COMPLEX_FIELD];
      ASM_SIMP_TAC[LIM_IMP_EVENTUALLY_BOUNDED]];
    ASM_SMT_TAC[LIM_UNIQUE; TRIVIAL_LIMIT_AT_IM_POSINFINITY;
      MODULAR_FORMS_LIMIT; MODULAR_GROUP_GENERATORS]]);;

(* ------------------------------------------------------------------------- *)
(* Division by powers of the discriminant, and forms of negative weight.     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_DIV_DISCRIMINANT_POW = prove
 (`!k m f.
        f IN modular_forms k (group_carrier modular_group) /\
        (!n. n < m ==> qcoefficient (&1) f n = Cx(&0))
        ==> (\z. f z / modular_discriminant z pow m) IN
            modular_forms (k - &12 * &m) (group_carrier modular_group) /\
            qcoefficient (&1) (\z. f z / modular_discriminant z pow m) 0 =
            qcoefficient (&1) f m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC MODULAR_DISCRIMINANT_MODULAR_FORM THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `modular_discriminant`; `qcoefficient (&1) modular_discriminant`;
    `&0`; `m:num`] QCOEFFICIENT_POW_LOW) THEN
  REWRITE_TAC[REAL_LT_01; MODULAR_DISCRIMINANT_QSERIES;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_0;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1; COMPLEX_POW_ONE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&12 * &m:int = &m * &12` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `&m * &12:int`; `m:num`; `f:complex->complex`;
    `\z. modular_discriminant z pow m`] MODULAR_FORMS_DIV) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_DIV_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[MODULAR_DISCRIMINANT_NONZERO] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_POW THEN ASM_REWRITE_TAC[SUBSET_REFL];
    CONV_TAC COMPLEX_RING]);;

let MODULAR_FORMS_NEGATIVE_WEIGHT = prove
 (`!k f. k < &0 /\ f IN modular_forms k (group_carrier modular_group)
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `D = modular_discriminant` THEN
  SUBGOAL_THEN
   `D IN cusp_forms (&12) (group_carrier modular_group) /\
    (!z. z IN upper_halfplane ==> ~(D z = Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_DISCRIMINANT_CUSP_FORM; MODULAR_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. ~(n = 0) /\ k:int = --(&n)` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `num_of_int(--k)` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `\z. (D:complex->complex) z pow n * f z pow 12`
    CUSP_FORMS_WEIGHT_ZERO) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&0:int = &12 * k + &n * &12` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC CUSP_FORMS_MUL THEN REWRITE_TAC[SUBSET_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_POW THEN ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `n = SUC(n - 1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[complex_pow; GSYM INT_OF_NUM_SUC] THEN
    SUBGOAL_THEN `(&(n - 1) + &1) * &12:int = &(n - 1) * &12 + &12`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC CUSP_FORMS_MUL THEN ASM_SMT_TAC[MODULAR_FORMS_POW;
      CUSP_FORMS_IMP_MODULAR_FORMS];
    ASM_SMT_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* Cusp forms of level one are the products of the discriminant and the      *)
(* forms of weight 12 less.                                                  *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORMS_LEVEL_ONE_DISCRIMINANT = prove
 (`!k f. f IN cusp_forms k (group_carrier modular_group) <=>
         ?g. g IN modular_forms (k - &12) (group_carrier modular_group) /\
             !z. z IN upper_halfplane
                 ==> f z = modular_discriminant z * g z`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:int`; `1`; `f:complex->complex`]
      MODULAR_FORMS_DIV_DISCRIMINANT_POW) THEN
    ASM_REWRITE_TAC[ARITH_RULE `n < 1 <=> n = 0`; FORALL_UNWIND_THM2;
                    COMPLEX_POW_1; INT_MUL_RID] THEN
    STRIP_TAC THEN EXISTS_TAC `\z. f z / modular_discriminant z` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_THEN(K(MP_TAC(SPEC_ALL MODULAR_DISCRIMINANT_NONZERO))) THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CUSP_FORMS_EQ THEN
    ASM_SMT_TAC[COMPLEX_MUL_SYM; CUSP_FORMS_MUL;
      MODULAR_DISCRIMINANT_CUSP_FORM]]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by a power of the discriminant shifts the q-expansion.     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_MUL_DISCRIMINANT_POW = prove
 (`!k m f.
        f IN modular_forms k (group_carrier modular_group)
        ==> (\z. f z * modular_discriminant z pow m) IN
            modular_forms (k + &12 * &m) (group_carrier modular_group) /\
            (!n. n < m
                 ==> qcoefficient (&1)
                       (\z. f z * modular_discriminant z pow m) n =
                     Cx(&0)) /\
            qcoefficient (&1) (\z. f z * modular_discriminant z pow m) m =
            qcoefficient (&1) f 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. modular_discriminant z pow m) IN
    modular_forms (&m * &12) (group_carrier modular_group)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_POW THEN
    REWRITE_TAC[SUBSET_REFL; MODULAR_DISCRIMINANT_MODULAR_FORM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1`; `modular_discriminant`; `qcoefficient (&1) modular_discriminant`;
    `&0`; `m:num`] QCOEFFICIENT_POW_LOW) THEN
  REWRITE_TAC[REAL_LT_01; MODULAR_DISCRIMINANT_QSERIES;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_0;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1; COMPLEX_POW_ONE] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MODULAR_FORMS_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QCOEFFICIENT_MODULAR_FORMS_MUL; MODULAR_GROUP_GENERATORS] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN ASM_SMT_TAC[COMPLEX_MUL_RZERO];
    ASM_SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; SUB_0; COMPLEX_MUL_RID] THEN
    MATCH_MP_TAC(COMPLEX_RING `b = Cx(&0) ==> a + b = a`) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN
      ASM_SMT_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound: a form of weight k and level one is determined by its    *)
(* coefficients of index at most k / 12.                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_STURM = prove
 (`!k f. f IN modular_forms k (group_carrier modular_group) /\
         (!n. &12 * &n <= k ==> qcoefficient (&1) f n = Cx(&0))
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `k:int < &0` THENL
   [ASM_MESON_TAC[MODULAR_FORMS_NEGATIVE_WEIGHT]; ALL_TAC] THEN
  SUBGOAL_THEN `?m. k:int = &m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&m:int`; `m DIV 12 + 1`; `f:complex->complex`]
    MODULAR_FORMS_DIV_DISCRIMINANT_POW) THEN
  ASM_SMT_TAC[INT_OF_NUM_MUL; MODULAR_FORMS_NEGATIVE_WEIGHT; COMPLEX_DIV_EQ_0;
    COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]);;

let MODULAR_FORMS_LEVEL_ONE_STURM_EQ = prove
 (`!k f g. f IN modular_forms k (group_carrier modular_group) /\
           g IN modular_forms k (group_carrier modular_group) /\
           (!n. &12 * &n <= k
                ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
           ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `\z. (f:complex->complex) z - g z`]
    MODULAR_FORMS_LEVEL_ONE_STURM) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_SUB; COMPLEX_SUB_0] THEN
  ASM_SMT_TAC[QCOEFFICIENT_MODULAR_FORMS_SUB; MODULAR_GROUP_GENERATORS;
    COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Forms of odd weight vanish, since minus the identity is in the group.     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_ODD_WEIGHT = prove
 (`!k f. f IN modular_forms k (group_carrier modular_group) /\
         ~(&2 divides k)
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  ASM_SMT_TAC[MODULAR_FORMS_ODD_WEIGHT; IN_MODULAR_GROUP_MAT2]);;

(* ------------------------------------------------------------------------- *)
(* If e is a form of weight k with constant term 1, then every form of       *)
(* weight k is a multiple of e plus the discriminant times a form of weight  *)
(* k - 12.                                                                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_DECOMPOSITION = prove
 (`!k e f.
        e IN modular_forms k (group_carrier modular_group) /\
        qcoefficient (&1) e 0 = Cx(&1) /\
        f IN modular_forms k (group_carrier modular_group)
        ==> ?g. g IN modular_forms (k - &12) (group_carrier modular_group) /\
                !z. z IN upper_halfplane
                    ==> f z = qcoefficient (&1) f 0 * e z +
                              modular_discriminant z * g z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. f z - qcoefficient (&1) f 0 * e z) IN
    cusp_forms k (group_carrier modular_group)`
  MP_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT; MODULAR_FORMS_SUB;
      MODULAR_FORMS_CMUL] THEN
    MP_TAC(ISPECL
     [`k:int`; `group_carrier modular_group`; `f:complex->complex`;
      `\z. qcoefficient (&1) f 0 * (e:complex->complex) z`; `0`]
     QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
    ASM_SIMP_TAC[QCOEFFICIENT_MODULAR_FORMS_CMUL; MODULAR_FORMS_CMUL;
      MODULAR_GROUP_GENERATORS] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_DISCRIMINANT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:complex->complex` THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

let MODULAR_FORMS_WEIGHT_TWO_LEMMA_1 = prove
 (`!k l f e e'.
      f IN modular_forms k (group_carrier modular_group) /\
      e IN modular_forms l (group_carrier modular_group) /\
      e' IN modular_forms (k + l) (group_carrier modular_group) /\
      qcoefficient (&1) e 0 = Cx(&1) /\
      qcoefficient (&1) e' 0 = Cx(&1) /\
      k + l < &12
      ==> qcoefficient (&1) f 0 * qcoefficient (&1) e 1 +
          qcoefficient (&1) f 1 =
          qcoefficient (&1) f 0 * qcoefficient (&1) e' 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`k:int`; `l:int`; `group_carrier modular_group`;
    `f:complex->complex`; `e:complex->complex`; `n:num`]
   QCOEFFICIENT_MODULAR_FORMS_MUL)) THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`k + l:int`; `group_carrier modular_group`; `qcoefficient (&1) f 0`;
    `e':complex->complex`; `n:num`] QCOEFFICIENT_MODULAR_FORMS_CMUL)) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> f z * e z = qcoefficient (&1) f 0 * e' z`
  MP_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_STURM_EQ THEN
    EXISTS_TAC `k + l:int` THEN
    ASM_SIMP_TAC[MODULAR_FORMS_MUL; MODULAR_FORMS_CMUL; SUBSET_REFL] THEN
    ASM_SMT_TAC[VSUM_SING_NUMSEG];
    DISCH_THEN(MP_TAC o SPEC `&1` o
      MATCH_MP QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
    DISCH_THEN(MP_TAC o C AP_THM `1`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
    ASM_REWRITE_TAC[ARITH; COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* There are no forms of weight 2: for such a form f with constant term a,   *)
(* f E_4 = a E_6 and f E_6 = a E_8 by the Sturm bound, and the coefficients  *)
(* of index 1 give a = 0.                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_WEIGHT_TWO = prove
 (`!f. f IN modular_forms (&2) (group_carrier modular_group)
       ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) f 0 = Cx(&0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`&2:int`; `&4:int`; `f:complex->complex`; `eisenstein_e 4`;
      `eisenstein_e 6`] MODULAR_FORMS_WEIGHT_TWO_LEMMA_1) THEN
    MP_TAC(ISPECL
     [`&2:int`; `&6:int`; `f:complex->complex`; `eisenstein_e 6`;
      `eisenstein_e 8`] MODULAR_FORMS_WEIGHT_TWO_LEMMA_1) THEN
    CONV_TAC INT_REDUCE_CONV THEN
    ASM_SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; ARITH; DIVISOR_SUM_1;
                 QCOEFFICIENT_EISENSTEIN_E_4; QCOEFFICIENT_EISENSTEIN_E_6;
                 QCOEFFICIENT_EISENSTEIN_E_8; COMPLEX_MUL_RID] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[MODULAR_FORMS_LEVEL_ONE_STURM]);;

(* ------------------------------------------------------------------------- *)
(* The spaces of weight k < 12 and of weight 14 are at most one-dimensional. *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM = prove
 (`!k e f.
        (k < &12 \/ k = &14) /\
        e IN modular_forms k (group_carrier modular_group) /\
        qcoefficient (&1) e 0 = Cx(&1) /\
        f IN modular_forms k (group_carrier modular_group)
        ==> !z. z IN upper_halfplane ==> f z = qcoefficient (&1) f 0 * e z`,
  ASM_SMT_TAC[MODULAR_FORMS_LEVEL_ONE_DECOMPOSITION; COMPLEX_MUL_RZERO;
    COMPLEX_ADD_RID; MODULAR_FORMS_NEGATIVE_WEIGHT;
    MODULAR_FORMS_WEIGHT_TWO]);;

(* ------------------------------------------------------------------------- *)
(* The monomials in E_4 and E_6: forms with constant term 1.                 *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_4_6_MONOMIAL = prove
 (`!a b. (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) IN
         modular_forms (&(4 * a + 6 * b)) (group_carrier modular_group) /\
         qcoefficient (&1)
           (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) 0 = Cx(&1)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
    ASM_SIMP_TAC[MODULAR_FORMS_MUL; SUBSET_REFL; MODULAR_FORMS_POW;
      EISENSTEIN_E_MODULAR_FORM; ARITH; ETA_AX];
    DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC
     [`&(4 * a + 6 * b):int`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
    MP_TAC(ISPECL
     [`at_im_posinfinity`; `\z. eisenstein_e 4 z pow a`;
      `\z. eisenstein_e 6 z pow b`; `Cx(&1) pow a`; `Cx(&1) pow b`]
     LIM_COMPLEX_MUL) THEN
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[LIM_COMPLEX_POW; LIM_EISENSTEIN_E;
      COMPLEX_POW_ONE]]);;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein series of weight 8 in terms of E_4.                        *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_8_EISENSTEIN_E_4 = prove
 (`!z. z IN upper_halfplane
       ==> eisenstein_e 8 z = eisenstein_e 4 z pow 2`,
  MP_TAC(SPECL
   [`&8:int`; `\z. eisenstein_e 4 z pow 2 * eisenstein_e 6 z pow 0`;
    `eisenstein_e 8`] MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM) THEN
  MP_TAC(SPECL [`2`; `0`] EISENSTEIN_E_4_6_MONOMIAL) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E; ARITH;
    complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_RID]);;

let EISENSTEIN_E_10_EISENSTEIN_E_4_6 = prove
 (`!z. z IN upper_halfplane
       ==> eisenstein_e 10 z = eisenstein_e 4 z * eisenstein_e 6 z`,
  MP_TAC(SPECL
   [`&10:int`; `\z. eisenstein_e 4 z pow 1 * eisenstein_e 6 z pow 1`;
    `eisenstein_e 10`] MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM) THEN
  MP_TAC(SPECL [`1`; `1`] EISENSTEIN_E_4_6_MONOMIAL) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[EISENSTEIN_E_MODULAR_FORM; QCOEFFICIENT_EISENSTEIN_E; ARITH] THEN
  REWRITE_TAC[COMPLEX_POW_1; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant in terms of E_4 and E_6.                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DISCRIMINANT_EISENSTEIN_E = prove
 (`!z. z IN upper_halfplane
       ==> Cx(&1728) * modular_discriminant z =
           eisenstein_e 4 z pow 3 - eisenstein_e 6 z pow 2`,
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> Cx(&1728) * modular_discriminant z =
            eisenstein_e 4 z * eisenstein_e 8 z -
            eisenstein_e 6 z * eisenstein_e 6 z`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN upper_halfplane` THEN
    ASM_SIMP_TAC[EISENSTEIN_E_8_EISENSTEIN_E_4] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING] THEN
  MP_TAC(SPEC `4` EISENSTEIN_E_MODULAR_FORM) THEN
  MP_TAC(SPEC `6` EISENSTEIN_E_MODULAR_FORM) THEN
  MP_TAC(SPEC `8` EISENSTEIN_E_MODULAR_FORM) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. eisenstein_e 4 z * eisenstein_e 8 z) IN
    modular_forms (&12) (group_carrier modular_group) /\
    (\z. eisenstein_e 6 z * eisenstein_e 6 z) IN
    modular_forms (&12) (group_carrier modular_group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_FORMS_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_STURM_EQ THEN EXISTS_TAC `&12:int` THEN
  ASM_SIMP_TAC[MODULAR_FORMS_CMUL; MODULAR_FORMS_SUB;
               MODULAR_DISCRIMINANT_MODULAR_FORM] THEN
  X_GEN_TAC `n:num` THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LE;
              ARITH_RULE `12 * n <= 12 <=> n = 0 \/ n = 1`] THEN
  ASSUME_TAC(CONJUNCT2 MODULAR_GROUP_GENERATORS) THEN
  ASSUME_TAC MODULAR_DISCRIMINANT_MODULAR_FORM THEN
  ASM_SIMP_TAC[QCOEFFICIENT_MODULAR_FORMS_CMUL; QCOEFFICIENT_MODULAR_FORMS_SUB;
               QCOEFFICIENT_MODULAR_FORMS_MUL; ETA_AX] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[QCOEFFICIENT_MODULAR_DISCRIMINANT_0;
              QCOEFFICIENT_MODULAR_DISCRIMINANT_1] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E_4; QCOEFFICIENT_EISENSTEIN_E_6;
              QCOEFFICIENT_EISENSTEIN_E_8; DIVISOR_SUM_1; ARITH] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Monomials x^a y^b with 4 a + 6 b = k (of weight k in two variables of     *)
(* weights 4 and 6): there are such exponents a and b if and only if k is    *)
(* even and not 2.                                                           *)
(* ------------------------------------------------------------------------- *)

let EVEN_EXISTS_4_6 = prove
 (`!k. EVEN k /\ ~(k = 2) <=> ?a b. 4 * a + 6 * b = k`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[EVEN_EXISTS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) ASSUME_TAC) THEN
    DISJ_CASES_THEN (X_CHOOSE_TAC `n:num`)
     (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS] (SPEC `m:num` EVEN_OR_ODD))
    THENL
     [MAP_EVERY EXISTS_TAC [`n:num`; `0`] THEN ASM_ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`n - 1`; `1`] THEN ASM_ARITH_TAC];
    ASM_SMT_TAC[EVEN_ADD; EVEN_MULT]]);;

let MODULAR_FORMS_LEVEL_ONE_DIMENSION_UNIQUE_LEMMA_1 = prove
 (`!k m h.
      h IN modular_forms (&k) (group_carrier modular_group) /\
      (k < 12 * m \/ k = 12 * m + 2) /\
      (!n. n < m ==> qcoefficient (&1) h n = Cx(&0))
      ==> !z. z IN upper_halfplane ==> h z = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(SPECL [`&k:int`; `m:num`; `h:complex->complex`]
    MODULAR_FORMS_DIV_DISCRIMINANT_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> (\z. h z / modular_discriminant z pow m) z = Cx(&0)`
  MP_TAC THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [ASM_SMT_TAC[MODULAR_FORMS_NEGATIVE_WEIGHT];
      ASM_SMT_TAC[MODULAR_FORMS_WEIGHT_TWO]];
    ASM_SMT_TAC[COMPLEX_DIV_EQ_0; COMPLEX_POW_EQ_0;
      MODULAR_DISCRIMINANT_NONZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The bound for the dimension in terms of coefficients: with d = k DIV 12   *)
(* for k = 2 (mod 12) and d = k DIV 12 + 1 for the other even k, a form of   *)
(* weight k is determined by its first d coefficients.                       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_DIMENSION_UNIQUE = prove
 (`!k f g.
        f IN modular_forms (&k) (group_carrier modular_group) /\
        g IN modular_forms (&k) (group_carrier modular_group) /\
        (!n. n < (if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1)
             ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
        ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:num`; `if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1`;
    `\z. (f:complex->complex) z - g z`]
      MODULAR_FORMS_LEVEL_ONE_DIMENSION_UNIQUE_LEMMA_1) THEN
  ASM_SIMP_TAC[MODULAR_FORMS_SUB; COMPLEX_SUB_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[QCOEFFICIENT_MODULAR_FORMS_SUB; MODULAR_GROUP_GENERATORS;
      COMPLEX_SUB_REFL]]);;
