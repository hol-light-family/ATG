(* ========================================================================= *)
(* The triangular retraction theorem (paper section 5): a linear-form        *)
(* retraction mod p through d gives a retraction of the triangular system    *)
(* E (j,h) (the linear form at level h plus terms in the lower levels)       *)
(* through any D with D DIV p^(s-1) <= d, slot by slot                       *)
(* (ABC_POLAR_TRI_RETRACTION_THEOREM).                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The statement is abc_polar_tri_retraction_statement of                  *)
(*   ABC/abc_polar_retraction.ml (universe sets replace the quantification   *)
(*   over types); the theorem holds for all universe sets.                   *)
(* Proof (internal definitions and lemmas of this file).                     *)
(* abc_polar_tri_system is the system at the stage m (E below slot m, the    *)
(* renamed linear forms from slot m on) and abc_polar_partial_retraction     *)
(* the retraction property at the stage m (at m = s it gives                 *)
(* abc_polar_tri_retraction: ABC_POLAR_TRI_FINISH). ABC_POLAR_TRI_START      *)
(* (the substitution X (i,h) -> sum of b j i X (j,h), via                    *)
(* ABC_POLAR_TRI_DELTA_ALGEBRA), ABC_POLAR_TRI_STEP (compose with the slot   *)
(* operator of ABC_POLAR_SLOT_OP_NONEMPTY for the dilated retraction of      *)
(* ABC_POLAR_LINE_RETRACTION_DILATE, with ABC_POLAR_TRI_OUTSIDE_SYSTEM),     *)
(* ABC_POLAR_TRI_FINISH; the theorem is the induction on m.                  *)
(* Helper: ABC_POLAR_TRI_SUM_INDEP.                                          *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_retraction.ml";;
needs "ABC/abc_polar_retraction_slot.ml";;
needs "ABC/abc_polar_retraction_api.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal definitions.                                                     *)
(* ------------------------------------------------------------------------- *)

let abc_polar_tri_system = new_definition
 `abc_polar_tri_system (II:A->bool) p (A:A->B->int)
     (E:B#num->((A#num)->num)->int) (m:num) (x:B#num) =
        if SND x < m then E x
        else tr_mv_polynomial_rename (integer_mod_ring p) (\i:A. (i,SND x))
               (abc_polar_lin_form (integer_mod_ring p) II A (FST x))`;;

let abc_polar_partial_retraction = new_definition
 `abc_polar_partial_retraction (II:A->bool) (JJ:B->bool) p s (A:A->B->int)
     (E:B#num->((A#num)->num)->int) D q m
     (L:(((A#num)->num)->int)->(((B#num)->num)->int)) <=>
        abc_polar_poly_linear (integer_mod_ring p)
          (II CROSS {h | h < s}) (JJ CROSS {h | h < s}) L /\
        L (poly_1 (integer_mod_ring p)) = poly_1 (integer_mod_ring p) /\
        (!g n. g IN ring_carrier(poly_ring (integer_mod_ring p)
                                           (II CROSS {h | h < s})) /\
               abc_is_weighted_homogeneous (integer_mod_ring p)
                 (abc_polar_gen_weight p) g n
               ==> abc_is_weighted_homogeneous (integer_mod_ring p)
                     (abc_polar_gen_weight p) (L g) n) /\
        (!x g n. x IN JJ CROSS {h | h < s} /\
                 g IN ring_carrier(poly_ring (integer_mod_ring p)
                                             (II CROSS {h | h < s})) /\
                 abc_is_weighted_homogeneous (integer_mod_ring p)
                   (abc_polar_gen_weight p) g n /\
                 abc_polar_gen_weight p x + n <= D
                 ==> L (poly_mul (integer_mod_ring p)
                          (abc_polar_tri_system II p A E m x) g) =
                     poly_mul (integer_mod_ring p)
                       (poly_var (integer_mod_ring p) x) (L g)) /\
        (!x g. x IN II CROSS {h | h < s} /\ SND x < m /\
               g IN ring_carrier(poly_ring (integer_mod_ring p)
                                           (II CROSS {h | h < s}))
               ==> L (poly_mul (integer_mod_ring p)
                        (ring_pow (poly_ring (integer_mod_ring p)
                                             (II CROSS {h | h < s}))
                           (poly_var (integer_mod_ring p) x)
                           (abc_polar_gen_cap s p q x)) g) =
                   poly_0 (integer_mod_ring p))`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_TRI_DELTA_ALGEBRA = prove
 (`!(k:K ring) (vs:V->bool) (II:A->bool) (JJ:B->bool) (A:A->B->K) b z k0.
        FINITE II /\ FINITE JJ /\ k0 IN JJ /\
        (!i j. i IN II /\ j IN JJ ==> A i j IN ring_carrier k /\
                                      b j i IN ring_carrier k) /\
        (!j l. j IN JJ /\ l IN JJ
               ==> ring_sum k II (\i. ring_mul k (b j i) (A i l)) =
                   (if j = l then ring_1 k else ring_0 k)) /\
        (!j. j IN JJ ==> z j IN ring_carrier(poly_ring k vs))
        ==> ring_sum (poly_ring k vs) II
              (\i. ring_mul (poly_ring k vs) (poly_const k (A i k0))
                     (ring_sum (poly_ring k vs) JJ
                        (\j. ring_mul (poly_ring k vs) (poly_const k (b j i))
                               (z j)))) =
            z k0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (vs:V->bool)`; `II:A->bool`; `JJ:B->bool`;
                 `\i l. poly_const (k:K ring) ((A:A->B->K) i l):(V->num)->K`;
                 `\l i. poly_const (k:K ring) ((b:B->A->K) l i):(V->num)->K`;
                 `z:B->(V->num)->K`; `k0:B`] ABC_POLAR_DILATE_DELTA_ALG) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[POLY_CONST] THEN
  X_GEN_TAC `l:B` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (poly_ring k (vs:V->bool)) II
      (\i. poly_const k (ring_mul k ((b:B->A->K) l i) ((A:A->B->K) i k0)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; POLY_CONST_MUL; ABC_POLAR_POLY_RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i. ring_mul k ((b:B->A->K) l i) ((A:A->B->K) i k0)`;
                 `II:A->bool`]
    (MATCH_MP (INST_TYPE [`:Z`,`:K`] RING_HOMOMORPHISM_SUM)
       (ISPECL [`k:K ring`; `vs:V->bool`] RING_HOMOMORPHISM_POLY_CONST))) THEN
  ASM_SMT_TAC[RING_MUL; o_DEF; poly_1; poly_0; ABC_POLAR_POLY_RING_1;
    ABC_POLAR_POLY_RING_0]);;

let ABC_POLAR_TRI_START = prove
 (`!(II:A->bool) (JJ:B->bool) p s (A:A->B->int) (b:B->A->int) E D q.
        FINITE II /\ FINITE JJ /\
        (!i j. i IN II /\ j IN JJ
               ==> A i j IN ring_carrier(integer_mod_ring p) /\
                   b j i IN ring_carrier(integer_mod_ring p)) /\
        (!j l. j IN JJ /\ l IN JJ
               ==> ring_sum (integer_mod_ring p) II
                     (\i. ring_mul (integer_mod_ring p) (b j i) (A i l)) =
                   (if j = l then ring_1 (integer_mod_ring p)
                    else ring_0 (integer_mod_ring p)))
        ==> ?L. abc_polar_partial_retraction II JJ p s A E D q 0 L`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `y = \x:A#num. ring_sum (poly_ring (integer_mod_ring p)
                                    ((JJ:B->bool) CROSS {h | h < s})) JJ
          (\j. ring_mul (poly_ring (integer_mod_ring p) (JJ CROSS {h | h < s}))
                 (poly_const (integer_mod_ring p) ((b:B->A->int) j (FST x)))
                 (poly_var (integer_mod_ring p) (j,SND x)))` THEN
  ABBREV_TAC
   `evy = poly_extend (integer_mod_ring p,
                       poly_ring (integer_mod_ring p)
                                 ((JJ:B->bool) CROSS {h | h < s}))
            (poly_const (integer_mod_ring p))
            (y:A#num->(B#num->num)->int)` THEN
  SUBGOAL_THEN
   `!t. ring_homomorphism
          (poly_ring (integer_mod_ring p) (t:A#num->bool),
           poly_ring (integer_mod_ring p) ((JJ:B->bool) CROSS {h | h < s}))
          (evy:((A#num->num)->int)->((B#num->num)->int))`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier(integer_mod_ring p)
         ==> (evy:((A#num->num)->int)->((B#num->num)->int))
               (poly_const (integer_mod_ring p) c) =
             poly_const (integer_mod_ring p) c) /\
    (!x:A#num. (evy:((A#num->num)->int)->((B#num->num)->int))
                 (poly_var (integer_mod_ring p) x) = y x)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["evy"; "y"] THEN
    SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
             RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k h. k IN JJ /\ h < s
          ==> (evy:((A#num->num)->int)->((B#num->num)->int))
                (tr_mv_polynomial_rename (integer_mod_ring p) (\i:A. (i,h))
                   (abc_polar_lin_form (integer_mod_ring p) II (A:A->B->int) k)) =
              poly_var (integer_mod_ring p) (k:B,h:num)`
  (LABEL_TAC "plin") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "hom" (ASSUME_TAC o SPEC `(:A#num)`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_DILATE_HOM_CLAUSES) THEN
    ASM_SIMP_TAC[ABC_POLAR_SLOT_RENAME_LIN_FORM; ABC_POLAR_DILATE_HOM_SUM;
                 ABC_POLAR_POLY_CLOSED; POLY_CONST; IN_UNIV] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `(JJ:B->bool) CROSS {h:num | h < s}`;
                   `II:A->bool`; `JJ:B->bool`; `A:A->B->int`; `b:B->A->int`;
                   `\j:B. poly_var (integer_mod_ring p) (j,h:num)`; `k:B`]
      ABC_POLAR_TRI_DELTA_ALGEBRA) THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; IN_CROSS; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV] THEN
    EXPAND_TAC "y" THEN REWRITE_TAC[ABC_POLAR_POLY_RING_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `evy:((A#num->num)->int)->((B#num->num)->int)` THEN
  REWRITE_TAC[abc_polar_partial_retraction; abc_polar_tri_system; LT] THEN
  USE_THEN "hom" (ASSUME_TAC o SPEC `(II:A->bool) CROSS {h:num | h < s}`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_DILATE_HOM_CLAUSES) THEN
  ASM_SIMP_TAC[ABC_POLAR_DILATE_HOM_LINEAR] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXPAND_TAC "evy" THEN MATCH_MP_TAC ABC_HOMOGENEOUS_BIND1 THEN
    MAP_EVERY EXISTS_TAC [`(II:A->bool) CROSS {h:num | h < s}`;
                          `abc_polar_gen_weight p:A#num->num`] THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:A`; `h:num`] THEN STRIP_TAC THEN
    EXPAND_TAC "y" THEN REWRITE_TAC[RING_SUM] THEN
    MATCH_MP_TAC ABC_IS_WEIGHTED_HOMOGENEOUS_SUM THEN
    X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    REWRITE_TAC[ABC_POLAR_POLY_RING_MUL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; IN_CROSS; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC ABC_HOMOGENEOUS_SMUL THEN
    EXISTS_TAC `(JJ:B->bool) CROSS {h:num | h < s}` THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; IN_CROSS; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_VAR; abc_polar_gen_weight];
    ASM_SMT_TAC[IN_CROSS; ABC_POLAR_EXTEND_RENAME_IN;
      ABC_POLAR_DILATE_LIN_FORM_IN]]);;

let ABC_POLAR_TRI_SUM_INDEP = prove
 (`!(k:K ring) (s:V->bool) t (KK:Z->bool) f.
        FINITE KK /\ t SUBSET s /\
        (!i. i IN KK ==> f i IN ring_carrier(poly_ring k t))
        ==> ring_sum (poly_ring k s) KK f = ring_sum (poly_ring k t) KK f`,
  ASM_SMT_TAC[FUN_EQ_THM; TR_MV_POLYNOMIAL_COEFF_SUM_APPLY; POLY_RING_MONO]);;

let ABC_POLAR_TRI_OUTSIDE_SYSTEM = prove
 (`!(II:A->bool) (JJ:B->bool) p s (A:A->B->int) E h x.
        FINITE II /\ prime p /\ h < s /\
        (!i j. i IN II /\ j IN JJ
               ==> A i j IN ring_carrier(integer_mod_ring p)) /\
        (!x. x IN JJ CROSS {h | h < s}
             ==> E x IN ring_carrier(poly_ring (integer_mod_ring p)
                                               (II CROSS {h | h < s})) /\
                 abc_is_weighted_homogeneous (integer_mod_ring p)
                   (abc_polar_gen_weight p) (E x) (abc_polar_gen_weight p x)) /\
        x IN JJ CROSS {h | h < s} /\ ~(SND x = h)
        ==> abc_polar_tri_system II p A E h x IN
            ring_carrier(poly_ring (integer_mod_ring p)
              ((II CROSS {h | h < s}) DIFF IMAGE (\i:A. (i,h)) II))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`II:A->bool`; `JJ:B->bool`; `p:num`; `s:num`;
                       `A:A->B->int`; `E:B#num->((A#num)->num)->int`; `h:num`;
                       `j:B`; `h':num`] THEN
  REWRITE_TAC[IN_CROSS; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[abc_polar_tri_system] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_SUPPORTED_OF_HIGH_VARS THEN
    MAP_EVERY EXISTS_TAC [`abc_polar_gen_weight p:A#num->num`;
                          `p EXP h'`] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FORALL_IN_IMAGE;
                abc_polar_gen_weight] THEN
    ASM_SMT_TAC[abc_polar_gen_weight; EXP_EQ_0; LT_IMP_LE; LT_EXP; IN_IMAGE; PRIME_GE_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_SLOT_RENAME_LIN_FORM] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `(:A#num)`;
                 `((II:A->bool) CROSS {h | h < s}) DIFF IMAGE (\i:A. (i,h)) II`;
                 `II:A->bool`;
                 `\i. poly_mul (integer_mod_ring p)
                        (poly_const (integer_mod_ring p) ((A:A->B->int) i j))
                        (poly_var (integer_mod_ring p) (i:A,h':num))`]
    ABC_POLAR_TRI_SUM_INDEP) THEN
  ASM_SMT_TAC[IN_CROSS; IN_IMAGE; ABC_POLAR_POLY_CLOSED; RING_SUM]);;

let ABC_POLAR_TRI_STEP = prove
 (`!(II:A->bool) (JJ:B->bool) p s d q D (A:A->B->int) (b:B->A->int)
    (E:B#num->((A#num)->num)->int) L m L0.
        FINITE II /\ FINITE JJ /\ prime p /\ m < s /\
        (!i j. i IN II /\ j IN JJ
               ==> A i j IN ring_carrier(integer_mod_ring p) /\
                   b j i IN ring_carrier(integer_mod_ring p)) /\
        (!j l. j IN JJ /\ l IN JJ
               ==> ring_sum (integer_mod_ring p) II
                     (\i. ring_mul (integer_mod_ring p) (b j i) (A i l)) =
                   (if j = l then ring_1 (integer_mod_ring p)
                    else ring_0 (integer_mod_ring p))) /\
        (!x. x IN JJ CROSS {h | h < s}
             ==> E x IN ring_carrier(poly_ring (integer_mod_ring p)
                                               (II CROSS {h | h < s})) /\
                 abc_is_weighted_homogeneous (integer_mod_ring p)
                   (abc_polar_gen_weight p) (E x) (abc_polar_gen_weight p x)) /\
        (!i j h. i IN II /\ j IN JJ /\ h < s
                 ==> E (j,h) (monomial_var (i,h)) = A i j) /\
        abc_polar_line_retraction (integer_mod_ring p) II JJ A d q L /\
        D DIV (p EXP (s - 1)) <= d /\
        abc_polar_partial_retraction II JJ p s A E D q m L0
        ==> ?L1. abc_polar_partial_retraction II JJ p s A E D q (m + 1) L1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "Ab") (CONJUNCTS_THEN2 (LABEL_TAC "inv")
   (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "Ec")
   (CONJUNCTS_THEN2 (LABEL_TAC "Lr") (CONJUNCTS_THEN2 (LABEL_TAC "Dd")
     (LABEL_TAC "P0"))))))))))) THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL [ASM_SMT_TAC[PRIME_GE_2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`II:A->bool`; `JJ:B->bool`; `p:num`; `A:A->B->int`;
                 `b:B->A->int`; `d:num`; `q:num`;
                 `L:((A->num)->int)->((B->num)->int)`; `s - 1 - m`;
                 `D DIV (p EXP m)`] ABC_POLAR_LINE_RETRACTION_DILATE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[DIV_DIV; EXP_ADD];
    DISCH_THEN(X_CHOOSE_TAC `Lh:((A->num)->int)->((B->num)->int)`)] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `II:A->bool`; `JJ:B->bool`;
                 `(II:A->bool) CROSS {h:num | h < s}`; `\i:A. (i,m:num)`;
                 `abc_polar_gen_weight p:A#num->num`; `p EXP m`; `A:A->B->int`;
                 `\j:B. (E:B#num->((A#num)->num)->int) (j,m)`; `D:num`;
                 `q * p EXP (s - 1 - m)`;
                 `Lh:((A->num)->int)->((B->num)->int)`]
    ABC_POLAR_SLOT_OP_NONEMPTY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[IN_CROSS; abc_polar_gen_weight;
     EXP_EQ_0];
    DISCH_THEN(X_CHOOSE_TAC `Fop:((A#num->num)->int)->((A#num->num)->int)`)] THEN
  EXISTS_TAC
   `\g. (L0:(((A#num)->num)->int)->(((B#num)->num)->int))
          ((Fop:((A#num->num)->int)->((A#num->num)->int)) g)` THEN
  UNDISCH_TAC
   `abc_polar_slot_op (integer_mod_ring p) II JJ ((II:A->bool) CROSS {h | h < s})
      (\i:A. (i,m:num)) (abc_polar_gen_weight p) (p EXP m) (A:A->B->int)
      (\j:B. (E:B#num->((A#num)->num)->int) (j,m)) D (q * p EXP (s - 1 - m))
      (Fop:((A#num->num)->int)->((A#num->num)->int))` THEN
  REWRITE_TAC[abc_polar_slot_op; abc_polar_poly_linear] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "Fc") (CONJUNCTS_THEN2 (LABEL_TAC "Fa")
      (LABEL_TAC "Fs")))
    (CONJUNCTS_THEN2 (LABEL_TAC "F1") (CONJUNCTS_THEN2 (LABEL_TAC "Fh")
    (CONJUNCTS_THEN2 (LABEL_TAC "Fi") (CONJUNCTS_THEN2 (LABEL_TAC "Fk")
      (LABEL_TAC "Fo")))))) THEN
  USE_THEN "P0" (MP_TAC o REWRITE_RULE[abc_polar_partial_retraction;
                                       abc_polar_poly_linear]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "Lc") (CONJUNCTS_THEN2 (LABEL_TAC "La")
      (LABEL_TAC "Ls")))
    (CONJUNCTS_THEN2 (LABEL_TAC "L1") (CONJUNCTS_THEN2 (LABEL_TAC "Lh")
    (CONJUNCTS_THEN2 (LABEL_TAC "Li") (LABEL_TAC "Lk"))))) THEN
  REWRITE_TAC[abc_polar_partial_retraction; abc_polar_poly_linear] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`j:B`; `h:num`; `g:(A#num->num)->int`; `n:num`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(Fop:((A#num->num)->int)->((A#num->num)->int))
        (poly_mul (integer_mod_ring p)
           (abc_polar_tri_system II p (A:A->B->int) E (m + 1) (j,h)) g) =
      poly_mul (integer_mod_ring p) (abc_polar_tri_system II p A E m (j,h))
        (Fop g)`
    SUBST1_TAC THENL
     [ASM_CASES_TAC `h:num = m` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        REWRITE_TAC[abc_polar_tri_system; LT_REFL;
                    ARITH_RULE `m < m + 1`] THEN
        ASM_SMT_TAC[abc_polar_gen_weight];
        SUBGOAL_THEN
         `abc_polar_tri_system II p (A:A->B->int) E (m + 1) (j:B,h:num) =
          abc_polar_tri_system II p A E m (j,h)`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[abc_polar_tri_system];
          ALL_TAC] THEN
        USE_THEN "Fo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC ABC_POLAR_TRI_OUTSIDE_SYSTEM THEN
        EXISTS_TAC `JJ:B->bool` THEN
        ASM_SIMP_TAC[IN_CROSS; IN_ELIM_THM]];
      ALL_TAC] THEN
    ASM_SMT_TAC[IN_CROSS];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:A`; `h:num`; `g:(A#num->num)->int`] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `h:num = m` THENL
     [ASM_SMT_TAC[abc_polar_gen_cap; ABC_POLAR_POLY_LINEAR_0;
       abc_polar_partial_retraction];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (poly_ring (integer_mod_ring p) ((II:A->bool) CROSS {h | h < s}))
        (poly_var (integer_mod_ring p) (i:A,h:num))
        (abc_polar_gen_cap s p q (i,h)) IN
      ring_carrier(poly_ring (integer_mod_ring p)
        ((II CROSS {h | h < s}) DIFF IMAGE (\i:A. (i,m)) II))`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[ISPECL
       [`integer_mod_ring p`; `(II:A->bool) CROSS {h:num | h < s}`;
        `((II:A->bool) CROSS {h:num | h < s}) DIFF IMAGE (\i:A. (i,m)) II`]
       ABC_POLAR_RETRACTION_POW_INDEP] THEN
      ASM_SMT_TAC[RING_POW; ABC_POLAR_POLY_CLOSED; IN_CROSS; IN_IMAGE];
      ALL_TAC] THEN
    ASM_SMT_TAC[IN_CROSS]]);;

let ABC_POLAR_TRI_FINISH = prove
 (`!(II:A->bool) (JJ:B->bool) p s (A:A->B->int) E D q L.
        abc_polar_partial_retraction II JJ p s A E D q s L
        ==> abc_polar_tri_retraction II JJ p s E D q L`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_polar_partial_retraction; abc_polar_tri_retraction;
              abc_polar_retraction] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "int")
      (LABEL_TAC "kill"))))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[abc_polar_tri_system; IN_CROSS];
    MAP_EVERY X_GEN_TAC [`x:A#num`; `g:(A#num->num)->int`] THEN STRIP_TAC THEN
    USE_THEN "kill" MATCH_MP_TAC THEN ASM_SMT_TAC[IN_CROSS]]);;

let ABC_POLAR_TRI_RETRACTION_THEOREM = prove
 (`!(u:A->bool) (v:B->bool). abc_polar_tri_retraction_statement u v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_tri_retraction_statement] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. m <= s
        ==> ?L0. abc_polar_partial_retraction II JJ p s (A:A->B->int) E D q m L0`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC ABC_POLAR_TRI_START THEN
      EXISTS_TAC `b:B->A->int` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL
       [ASM_ARITH_TAC;
        DISCH_THEN(X_CHOOSE_TAC
          `L0:(((A#num)->num)->int)->(((B#num)->num)->int)`)] THEN
      REWRITE_TAC[ADD1] THEN MATCH_MP_TAC ABC_POLAR_TRI_STEP THEN
      ASM_SMT_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `s:num`) THEN ASM_SMT_TAC[ABC_POLAR_TRI_FINISH]]);;
