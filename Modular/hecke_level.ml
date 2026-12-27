(* ========================================================================= *)
(* Hecke operators on modular forms of level n.                              *)
(*                                                                           *)
(* For natural numbers n (the level) and m, an integer weight k and          *)
(* f:complex->complex,                                                       *)
(*                                                                           *)
(*   hecke_operator_level n m k f =                                          *)
(*     \z. m^(k-1) * (sum over g in hecke_matrices m                         *)
(*                     of modular_slash k g (<a> f) z),   a = g$1$1,         *)
(*                                                                           *)
(* where hecke_matrices m is the set of the matrices with the rows (a,b),    *)
(* (0,d), a d = m, 0 <= b < d, of Modular/hecke.ml, and <a> is the diamond   *)
(* operator diamond_operator n k a of Modular/congruence_forms.ml, which is  *)
(* zero if a is not coprime to n. So (HECKE_OPERATOR_LEVEL_EXPLICIT)         *)
(*                                                                           *)
(*   (T_m f)(z) = m^(k-1) sum over a d = m, 0 <= b < d of                    *)
(*                d^-k (<a> f)((a z + b) / d).                               *)
(*                                                                           *)
(* This is the operator T_m on the forms on Gamma_1(n), the functions in     *)
(* modular_forms k (congruence_subgroup_1 n). Equations between functions    *)
(* hold on the upper half-plane; "f is invariant under Gamma_1(n)" means     *)
(* modular_slash k g f z = f z for g in Gamma_1(n) and z in upper_halfplane; *)
(* the level n is arbitrary, and the index m is assumed not to be 0 where    *)
(* this is needed; a(l) stands for the q-coefficient qcoefficient (&1) f l.  *)
(*                                                                           *)
(* Basics:                                                                   *)
(*   HECKE_OPERATOR_LEVEL_EQ: T_m f depends only on the values of f on the   *)
(*     upper half-plane (for all functions f).                               *)
(*                                                                           *)
(* The matrices behind T_m:                                                  *)
(*   HECKE_MATRICES_LEVEL_PERMUTES: for x in Gamma_0(n) there is a           *)
(*     permutation p of the g in hecke_matrices m with g$1$1 coprime to n    *)
(*     such that g x = h (p g) with h in Gamma_0(n) and                      *)
(*     h$2$2 g$1$1 == (p g)$1$1 x$2$2 (mod n).                               *)
(*                                                                           *)
(* The operators on the spaces:                                              *)
(*   MODULAR_SLASH_HECKE_OPERATOR_LEVEL: for x in Gamma_0(n) and f invariant *)
(*     under Gamma_1(n), the slash by x of T_m f is T_m of the slash of f.   *)
(*   HECKE_OPERATOR_LEVEL_INVARIANT: so T_m f is invariant under Gamma_1(n). *)
(*   HECKE_OPERATOR_LEVEL_MODULAR_FORMS, _CUSP_FORMS,                        *)
(*   HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CONGRUENCE_SUBGROUP_0 (and _CUSP_):  *)
(*     T_m maps the modular forms and the cusp forms on Gamma_1(n) to        *)
(*     themselves, and also the forms on Gamma_0(n).                         *)
(*   HECKE_OPERATOR_LEVEL_CONGRUENCE_SUBGROUP_0: on functions invariant      *)
(*     under Gamma_0(n) the operator <a> in the definition is the identity   *)
(*     for a coprime to n.                                                   *)
(*                                                                           *)
(* The q-expansion:                                                          *)
(*   HECKE_OPERATOR_LEVEL_QSERIES, QCOEFFICIENT_HECKE_OPERATOR_LEVEL: for a  *)
(*     form f on Gamma_1(n) the coefficient of index l of T_m f is the sum   *)
(*     over the common divisors d of m and l of d^(k-1) times the            *)
(*     coefficient of index (m DIV d) * (l DIV d) of <d> f.                  *)
(*   QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME: for a prime p the coefficient  *)
(*     of index l of T_p f is a(p l), plus p^(k-1) times the coefficient of  *)
(*     index l DIV p of <p> f if p divides l.                                *)
(*                                                                           *)
(* Method. An element h of Gamma_0(n) acts on a function invariant under     *)
(* Gamma_1(n) as the diamond operator of its lower right entry, so the term  *)
(* of g in T_m f is the slash of f by h g for any such h with                *)
(* h$2$2 == g$1$1 (mod n). Right multiplication by x in Gamma_0(n) permutes  *)
(* the matrices g up to such factors on the left (the permutation is that of *)
(* HECKE_MATRICES_PERMUTES for level one, and the congruences are checked    *)
(* on the entries), which gives the invariance of T_m f. The conditions at   *)
(* the cusps hold for each term by the general slash                         *)
(* MODULAR_SLASH_MODULAR_FORMS of Modular/subgroup_forms.ml. The q-expansion *)
(* is computed as in level one (QSERIES_HECKE_ROW of Modular/hecke.ml). The  *)
(* statements and proofs here follow Diamond and Shurman, A First Course in  *)
(* Modular Forms, sections 5.2 and 5.3.                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 97 theorems of this file are kept.  *)

needs "Modular/congruence_forms.ml";;
needs "Multivariate/zeta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The operator T_m of level n and weight k. In the sum over the matrices    *)
(* with the rows (a,b), (0,d) of hecke_matrices m the terms with a not       *)
(* coprime to n vanish.                                                      *)
(* ------------------------------------------------------------------------- *)

let hecke_operator_level = new_definition
 `hecke_operator_level n m (k:int) (f:complex->complex) =
        \z. complex_zpow (Cx(&m)) (k - &1) *
            vsum (hecke_matrices m)
                 (\g. modular_slash k g
                        (diamond_operator n k (num_of_int(g$1$1)) f) z)`;;

let HECKE_OPERATOR_LEVEL_COPRIME = prove
 (`!n m k f z.
        hecke_operator_level n m k f z =
        complex_zpow (Cx(&m)) (k - &1) *
        vsum {g | g IN hecke_matrices m /\ coprime(g$1$1,&n)}
             (\g. modular_slash k g
                    (diamond_operator n k (num_of_int(g$1$1)) f) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_operator_level] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[VSUM_SUPERSET; HECKE_MATRICES_NUM_OF_INT;
    DIAMOND_OPERATOR_NOT_COPRIME; MODULAR_SLASH_0; COMPLEX_VEC_0]);;

let HECKE_OPERATOR_LEVEL_EXPLICIT = prove
 (`!n m k f z.
        ~(m = 0)
        ==> hecke_operator_level n m k f z =
            complex_zpow (Cx(&m)) (k - &1) *
            vsum {a | a divides m}
                 (\a. vsum {b | b < m DIV a}
                           (\b. diamond_operator n k a f
                                  ((Cx(&a) * z + Cx(&b)) / Cx(&(m DIV a)))) /
                      complex_zpow (Cx(&(m DIV a))) k)`,
  ASM_SIMP_TAC[hecke_operator_level; VSUM_HECKE_MATRICES; RING_MAT2_COMPONENT;
    NUM_OF_INT_OF_NUM; MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th;
    complex_div; VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Dependence only on the values on the upper half-plane (no invariance of   *)
(* f is needed for this, since the diamond operator is the slash by one      *)
(* fixed matrix).                                                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_EQ = prove
 (`!n m k f f' z.
        ~(m = 0) /\ (!w. w IN upper_halfplane ==> f' w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level n m k f' z = hecke_operator_level n m k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operator_level] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[modular_slash] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[DIAMOND_OPERATOR_EQ; FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE;
    HECKE_MATRICES_DET; INT_OF_NUM_LT; LT_NZ]);;

let HECKE_MATRICES_LEVEL_PERMUTES_LEMMA_1 = prove
 (`!n m x g h g'.
        ~(m = 0) /\ x IN congruence_subgroup_0 n /\
        g IN hecke_matrices m /\ h IN group_carrier modular_group /\
        g' IN hecke_matrices m /\
        ring_matrix_mul integer_ring g x = ring_matrix_mul integer_ring h g'
        ==> (coprime(g'$1$1,&n) <=> coprime(g$1$1,&n)) /\
            (coprime(g$1$1,&n)
             ==> h IN congruence_subgroup_0 n /\
                 (h$2$2 * g$1$1 == g'$1$1 * x$2$2) (mod &n))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  ASM_CASES_TAC `m = 0` THEN ASM_SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2;
    IN_HECKE_MATRICES_MAT2; IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
    RING_MAT2_EQ; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`x1:int`; `x2:int`; `x3:int`; `x4:int`;
    `a:int`; `b:int`; `c:int`; `d:int`;
    `h1:int`; `h2:int`; `h3:int`; `h4:int`;
    `a':int`; `b':int`; `c':int`; `d':int`] THEN
  STRIP_TAC THEN
  UNDISCH_THEN `c:int = &0` SUBST_ALL_TAC THEN
  UNDISCH_THEN `c':int = &0` SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [INT_MUL_LZERO; INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID]) THEN
  MAP_EVERY UNDISCH_TAC
   [`x1 * x4 - x2 * x3:int = &1`; `(&n:int) divides x3`;
    `h1 * h4 - h2 * h3:int = &1`;
    `a * x1 + b * x3:int = h1 * a'`; `d * x3:int = h3 * a'`] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Right multiplication by an element x of Gamma_0(n) permutes the matrices  *)
(* g of hecke_matrices m with g$1$1 coprime to n, up to left multiplication  *)
(* by elements h of Gamma_0(n), with control of the lower right entry of h.  *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_LEVEL_PERMUTES = prove
 (`!n m x.
        ~(m = 0) /\ x IN congruence_subgroup_0 n
        ==> ?p. p permutes {g | g IN hecke_matrices m /\ coprime(g$1$1,&n)} /\
                !g. g IN hecke_matrices m /\ coprime(g$1$1,&n)
                    ==> ?h. h IN congruence_subgroup_0 n /\
                            (h$2$2 * g$1$1 == (p g)$1$1 * x$2$2) (mod &n) /\
                            ring_matrix_mul integer_ring g x =
                            ring_matrix_mul integer_ring h (p g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `x:int^2^2`] HECKE_MATRICES_PERMUTES) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g. g IN hecke_matrices m
        ==> (p:int^2^2->int^2^2) g IN hecke_matrices m /\
            (coprime((p g)$1$1,&n) <=> coprime(g$1$1,&n)) /\
            (coprime(g$1$1,&n)
             ==> ?h. h IN congruence_subgroup_0 n /\
                     (h$2$2 * g$1$1 == (p g)$1$1 * x$2$2) (mod &n) /\
                     ring_matrix_mul integer_ring g x =
                     ring_matrix_mul integer_ring h (p g))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PERMUTES_IN_IMAGE]; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL
     [`n:num`; `m:num`; `x:int^2^2`; `g:int^2^2`; `h:int^2^2`;
      `(p:int^2^2->int^2^2) g`] HECKE_MATRICES_LEVEL_PERMUTES_LEMMA_1) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\g. if g IN hecke_matrices m /\ coprime(g$1$1,&n)
        then (p:int^2^2->int^2^2) g else g` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) PERMUTES_FINITE_INJECTIVE o snd) THEN
    ASM_SMT_TAC[FINITE_SUBSET; FINITE_HECKE_MATRICES; PERMUTES_INJECTIVE];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The slash by an element x of Gamma_0(n) commutes with T_m on functions    *)
(* invariant under Gamma_1(n): the terms of T_m f are permuted. Hence T_m f  *)
(* is again invariant under Gamma_1(n).                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_HECKE_OPERATOR_LEVEL = prove
 (`!n m k f x z.
        ~(m = 0) /\
        (!g w. g IN congruence_subgroup_1 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        x IN congruence_subgroup_0 n /\ z IN upper_halfplane
        ==> modular_slash k x (hecke_operator_level n m k f) z =
            hecke_operator_level n m k (modular_slash k x f) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {g:int^2^2 | g IN hecke_matrices m /\ coprime(g$1$1,&n)}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_HECKE_MATRICES]; ALL_TAC] THEN
  ABBREV_TAC
   `s = {g:int^2^2 | g IN hecke_matrices m /\ coprime(g$1$1,&n)}` THEN
  SUBGOAL_THEN
   `!g. g IN s <=> g IN hecke_matrices m /\ coprime((g:int^2^2)$1$1,&n)`
  ASSUME_TAC THENL [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. hecke_operator_level n m k f =
        \z. complex_zpow (Cx(&m)) (k - &1) *
            vsum s (\g. modular_slash k g
                         (diamond_operator n k (num_of_int(g$1$1)) f) z)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[FUN_EQ_THM; HECKE_OPERATOR_LEVEL_COPRIME];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_CMUL; MODULAR_SLASH_VSUM] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ETA_AX] THEN
  MP_TAC(SPEC_ALL HECKE_MATRICES_LEVEL_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `vsum s ((\g. modular_slash k g
                  (diamond_operator n k (num_of_int(g$1$1))
                     (modular_slash k x f)) z) o
            (p:int^2^2->int^2^2))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[VSUM_INJECTION; PERMUTES_IN_IMAGE; PERMUTES_INJECTIVE]] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(p:int^2^2->int^2^2) g IN s` MP_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  UNDISCH_TAC `(g:int^2^2) IN s` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `g' = (p:int^2^2->int^2^2) g` THEN
  SUBGOAL_THEN
   `coprime(num_of_int((g:int^2^2)$1$1),n) /\
    coprime(num_of_int((g':int^2^2)$1$1),n) /\
    &(num_of_int((g:int^2^2)$1$1)):int = g$1$1 /\
    &(num_of_int((g':int^2^2)$1$1)):int = g'$1$1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HECKE_MATRICES_NUM_OF_INT]; ALL_TAC] THEN
  ABBREV_TAC `a = num_of_int((g:int^2^2)$1$1)` THEN
  ABBREV_TAC `a' = num_of_int((g':int^2^2)$1$1)` THEN
  MP_TAC(SPECL [`n:num`; `a':num`] DIAMOND_OPERATOR) THEN
  MP_TAC(SPECL [`n:num`; `a:num`] DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:int^2^2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `x IN group_carrier modular_group /\ h IN group_carrier modular_group /\
    s1 IN group_carrier modular_group /\ s2 IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (g:int^2^2) /\
    &0 < ring_matrix_det integer_ring (g':int^2^2) /\
    &0 < ring_matrix_det integer_ring (x:int^2^2) /\
    &0 < ring_matrix_det integer_ring (h:int^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HECKE_MATRICES_DET; IN_MODULAR_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MODULAR_SLASH_MUL] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_MUL] THEN
  GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ABBREV_TAC `w = fractional_linear g' z` THEN
  SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `s1:int^2^2`; `h:int^2^2`; `f:complex->complex`; `w:complex`]
   MODULAR_SLASH_MUL_MODULAR) THEN
  MP_TAC(SPECL
   [`k:int`; `x:int^2^2`; `s2:int^2^2`; `f:complex->complex`; `w:complex`]
   MODULAR_SLASH_MUL_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC MODULAR_SLASH_CONGRUENCE_SUBGROUP_0_EQ THEN
  EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[IN_SUBGROUP_MUL; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  MP_TAC(SPECL [`n:num`; `s1:int^2^2`; `h:int^2^2`]
    CONGRUENCE_SUBGROUP_0_MUL_DIAGONAL) THEN
  MP_TAC(SPECL [`n:num`; `x:int^2^2`; `s2:int^2^2`]
    CONGRUENCE_SUBGROUP_0_MUL_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  GEN_REWRITE_TAC I [IMP_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o CONJUNCT2)) THEN
  MAP_EVERY UNDISCH_TAC
   [`((s1:int^2^2)$2$2 == (g:int^2^2)$1$1) (mod &n)`;
    `((s2:int^2^2)$2$2 == (g':int^2^2)$1$1) (mod &n)`;
    `((h:int^2^2)$2$2 * (g:int^2^2)$1$1 == (g':int^2^2)$1$1 * (x:int^2^2)$2$2)
     (mod &n)`] THEN
  CONV_TAC INTEGER_RULE);;

let HECKE_OPERATOR_LEVEL_INVARIANT = prove
 (`!n m k f.
        ~(m = 0) /\
        (!g z. g IN congruence_subgroup_1 n /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g z. g IN congruence_subgroup_1 n /\ z IN upper_halfplane
                  ==> modular_slash k g (hecke_operator_level n m k f) z =
                      hecke_operator_level n m k f z`,
  ASM_SMT_TAC[MODULAR_SLASH_HECKE_OPERATOR_LEVEL; IN_CONGRUENCE_SUBGROUP_1_ALT;
    HECKE_OPERATOR_LEVEL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* T_m maps the modular forms and the cusp forms on Gamma_1(n) to            *)
(* themselves: the conditions at the cusps hold for each term, a slash by a  *)
(* matrix of positive determinant.                                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_MODULAR_FORMS = prove
 (`!n m k f.
        ~(m = 0) /\ f IN modular_forms k (congruence_subgroup_1 n)
        ==> hecke_operator_level n m k f IN
            modular_forms k (congruence_subgroup_1 n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `hecke_operator_level n m k f IN modular_forms k {}`
  MP_TAC THENL
   [REWRITE_TAC[hecke_operator_level] THEN
    MATCH_MP_TAC MODULAR_FORMS_CMUL THEN MATCH_MP_TAC MODULAR_FORMS_VSUM THEN
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_SLASH_MODULAR_FORMS THEN
    EXISTS_TAC `congruence_subgroup_1 n` THEN
    ASM_SIMP_TAC[DIAMOND_OPERATOR_MODULAR_FORMS; EMPTY_SUBSET; NOT_IN_EMPTY;
      HECKE_MATRICES_DET; INT_OF_NUM_LT; LT_NZ];
    ASM_SMT_TAC[IN_MODULAR_FORMS; HECKE_OPERATOR_LEVEL_INVARIANT]]);;

let HECKE_OPERATOR_LEVEL_CUSP_FORMS = prove
 (`!n m k f.
        ~(m = 0) /\ f IN cusp_forms k (congruence_subgroup_1 n)
        ==> hecke_operator_level n m k f IN
            cusp_forms k (congruence_subgroup_1 n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `hecke_operator_level n m k f IN cusp_forms k {}`
  MP_TAC THENL
   [REWRITE_TAC[hecke_operator_level] THEN
    MATCH_MP_TAC CUSP_FORMS_CMUL THEN MATCH_MP_TAC CUSP_FORMS_VSUM THEN
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
    EXISTS_TAC `congruence_subgroup_1 n` THEN
    ASM_SIMP_TAC[DIAMOND_OPERATOR_CUSP_FORMS; EMPTY_SUBSET; NOT_IN_EMPTY;
      HECKE_MATRICES_DET; INT_OF_NUM_LT; LT_NZ];
    ASM_SMT_TAC[IN_CUSP_FORMS; HECKE_OPERATOR_LEVEL_INVARIANT]]);;

(* ------------------------------------------------------------------------- *)
(* T_m maps the forms on Gamma_0(n) to themselves. On functions invariant    *)
(* under Gamma_0(n) the diamond operators in the definition are the          *)
(* identity, for a coprime to n.                                             *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CONGRUENCE_SUBGROUP_0 = prove
 (`!n m k f.
        ~(m = 0) /\ f IN modular_forms k (congruence_subgroup_0 n)
        ==> hecke_operator_level n m k f IN
            modular_forms k (congruence_subgroup_0 n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HECKE_OPERATOR_LEVEL_MODULAR_FORMS) THEN
  ASM_SMT_TAC[IN_MODULAR_FORMS; MODULAR_SLASH_HECKE_OPERATOR_LEVEL;
    HECKE_OPERATOR_LEVEL_EQ; MODULAR_FORMS_CONGRUENCE_SUBGROUPS_SUBSET]);;

let HECKE_OPERATOR_LEVEL_CUSP_FORMS_CONGRUENCE_SUBGROUP_0 = prove
 (`!n m k f.
        ~(m = 0) /\ f IN cusp_forms k (congruence_subgroup_0 n)
        ==> hecke_operator_level n m k f IN
            cusp_forms k (congruence_subgroup_0 n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `f IN cusp_forms k (congruence_subgroup_1 n) /\
    f IN modular_forms k (congruence_subgroup_0 n)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CUSP_FORMS_CONGRUENCE_SUBGROUPS_SUBSET; SUBSET;
                  CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  ASM_SMT_TAC[HECKE_OPERATOR_LEVEL_CUSP_FORMS;
    HECKE_OPERATOR_LEVEL_MODULAR_FORMS_CONGRUENCE_SUBGROUP_0; IN_MODULAR_FORMS;
    IN_CUSP_FORMS]);;

let HECKE_OPERATOR_LEVEL_CONGRUENCE_SUBGROUP_0 = prove
 (`!n m k f z.
        ~(m = 0) /\
        (!g w. g IN congruence_subgroup_0 n /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level n m k f z =
            complex_zpow (Cx(&m)) (k - &1) *
            vsum {g | g IN hecke_matrices m /\ coprime(g$1$1,&n)}
                 (\g. modular_slash k g f z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HECKE_OPERATOR_LEVEL_COPRIME] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:int^2^2` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[modular_slash] THEN
  ASM_SMT_TAC[DIAMOND_OPERATOR_CONGRUENCE_SUBGROUP_0;
    HECKE_MATRICES_NUM_OF_INT; FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE;
    HECKE_MATRICES_DET]);;

let HECKE_OPERATOR_LEVEL_QSERIES_LEMMA_1 = prove
 (`!a d k. ~(d = 0)
           ==> complex_zpow (Cx(&(a * d))) (k - &1) *
               inv(complex_zpow (Cx(&d)) k) * Cx(&d) =
               complex_zpow (Cx(&a)) (k - &1)`,
  MATCH_ACCEPT_TAC HECKE_OPERATOR_QSERIES_LEMMA_1);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of T_m f. If for every divisor a of m the function <a> f  *)
(* is the sum of the series with the coefficients u a j on the upper         *)
(* half-plane, then T_m f is the sum of the series with the coefficients     *)
(*                                                                           *)
(*   sum over the common divisors d of m and l of                            *)
(*   d^(k-1) u d ((m DIV d) * (l DIV d)).                                    *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_LEVEL_QSERIES = prove
 (`!n m k f (u:num->num->complex).
        ~(m = 0) /\
        (!a w. a divides m /\ w IN upper_halfplane
               ==> ((\j. u a j * nome (&1) w pow j) sums
                    diamond_operator n k a f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\l. vsum {d | d divides m /\ d divides l}
                               (\d. complex_zpow (Cx(&d)) (k - &1) *
                                    u d ((m DIV d) * (l DIV d))) *
                          nome (&1) z pow l) sums
                     hecke_operator_level n m k f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_EXPLICIT; GSYM VSUM_COMPLEX_LMUL;
               FINITE_DIVISORS] THEN
  SUBGOAL_THEN
   `!l. vsum {d | d divides m /\ d divides l}
             (\d. complex_zpow (Cx(&d)) (k - &1) *
                  (u:num->num->complex) d ((m DIV d) * (l DIV d))) *
        nome (&1) z pow l =
        vsum {a | a divides m}
             (\a. if a divides l
                  then complex_zpow (Cx(&a)) (k - &1) *
                       u a ((m DIV a) * (l DIV a)) * nome (&1) z pow l
                  else vec 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM VSUM_RESTRICT_SET; IN_ELIM_THM;
      GSYM VSUM_COMPLEX_RMUL; FINITE_COMMON_DIVISORS_EQ; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_VSUM_FINITE THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(m DIV a = 0) /\ a * m DIV a = m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\l. if a divides l
        then (\j. complex_zpow (Cx(&a)) (k - &1) *
                  (u:num->num->complex) a (m DIV a * j) *
                  nome (&1) z pow (a * j)) (l DIV a)
        else vec 0` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [MATCH_MP SERIES_DILATION (ASSUME `~(a = 0)`)] THEN
  MP_TAC(ISPECL
   [`a:num`; `m DIV a`; `diamond_operator n k a f`;
    `(u:num->num->complex) a`; `z:complex`] QSERIES_HECKE_ROW) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `complex_zpow (Cx(&m)) (k - &1) *
    inv(complex_zpow (Cx(&(m DIV a))) k)` o
   MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ASM_SMT_TAC[HECKE_OPERATOR_LEVEL_QSERIES_LEMMA_1; COMPLEX_MUL_AC];
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC]]);;

let QCOEFFICIENT_HECKE_OPERATOR_LEVEL = prove
 (`!n m k f l.
        ~(m = 0) /\ f IN modular_forms k (congruence_subgroup_1 n)
        ==> qcoefficient (&1) (hecke_operator_level n m k f) l =
            vsum {d | d divides m /\ d divides l}
                 (\d. complex_zpow (Cx(&d)) (k - &1) *
                      qcoefficient (&1) (diamond_operator n k d f)
                                   ((m DIV d) * (l DIV d)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `hecke_operator_level n m k f`;
    `\l. vsum {d | d divides m /\ d divides l}
              (\d. complex_zpow (Cx(&d)) (k - &1) *
                   qcoefficient (&1) (diamond_operator n k d f)
                                ((m DIV d) * (l DIV d)))`;
    `&0`] QCOEFFICIENT_UNIQUE) THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[]
     (ISPECL [`n:num`; `m:num`; `k:int`; `f:complex->complex`;
              `\a. qcoefficient (&1) (diamond_operator n k a f)`]
       HECKE_OPERATOR_LEVEL_QSERIES)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_QSERIES;
      DIAMOND_OPERATOR_MODULAR_FORMS];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Particular coefficients: the coefficients of T_p f for a prime p.         *)
(* ------------------------------------------------------------------------- *)

let QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME = prove
 (`!n p k f l.
        prime p /\ f IN modular_forms k (congruence_subgroup_1 n)
        ==> qcoefficient (&1) (hecke_operator_level n p k f) l =
            qcoefficient (&1) f (p * l) +
            (if p divides l
             then complex_zpow (Cx(&p)) (k - &1) *
                  qcoefficient (&1) (diamond_operator n k p f) (l DIV p)
             else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[QCOEFFICIENT_HECKE_OPERATOR_LEVEL] THEN
  SUBGOAL_THEN
   `{d | d divides p /\ d divides l} = if p divides l then {1,p} else {1}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[prime; DIVIDES_1; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (diamond_operator n k 1 f) = qcoefficient (&1) f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE; DIAMOND_OPERATOR_1;
     IN_MODULAR_FORMS];
    ALL_TAC] THEN
  ASM_SMT_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; DIV_1; DIV_REFL;
    COMPLEX_VEC_0; COMPLEX_ADD_RID;
    COMPLEX_ZPOW_ONE; COMPLEX_MUL_LID]);;
