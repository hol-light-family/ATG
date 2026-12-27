(* ========================================================================= *)
(* The square-free retraction recurrence: polynomials w s (s a subset of the *)
(* rows), homogeneous of degree card s, with down A j w s = X j w s for      *)
(* card s < D (abc_polar_cube_solves), and a normalized solution (w {} = 1)  *)
(* over the rationals for 100 D <= card II (ABC_POLAR_CUBE_RECURRENCE_RAT).  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Cube functions as in ABC/abc_polar_linear_cube.ml with values in the    *)
(*   ring poly_ring k JJ; homogeneous is                                     *)
(*   abc_is_weighted_homogeneous k (\j. 1) (ABC/abc_homogeneous.ml). The     *)
(*   recurrence is the predicate abc_polar_cube_solves k II JJ A D w; it     *)
(*   contains the typing w s IN ring_carrier(poly_ring k JJ) for             *)
(*   s SUBSET II.                                                            *)
(* - The rational polynomials are polynomials over real_ring with rational   *)
(*   coefficients (the predicate rational of Library/floor.ml).              *)
(* Proof. Induction on D. The step ABC_POLAR_CUBE_NEXT_LAYER applies the     *)
(* rational-valued ABC_POLAR_CUBE_POTENTIAL to the coefficient of each       *)
(* monomial m of y j s = X j w s (s in layer d): this 1-form is closed by    *)
(* ABC_POLAR_CUBE_RECUR_KEY (down commutes with coefficients,                *)
(* ABC_POLAR_COEFF_HOM, and with multiplication by X l, ABC_POLAR_MUL_HOM),  *)
(* and the solutions are reassembled into polynomials supported on the       *)
(* finite union of the supports of the X j w t. Helpers:                     *)
(* ABC_POLAR_RATIONAL_POLY_MUL, _POLY_VAR, _POLY_1, _POLY_0.                 *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_homogeneous.ml";;
needs "ABC/abc_polar_linear_cube.ml";;
needs "ABC/abc_polar_linear_potential.ml";;
needs "ABC/abc_polar_moments.ml";;
needs "ABC/abc_polar_dual_pairing.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_polar_cube_solves = new_definition
 `abc_polar_cube_solves (k:K ring) (II:A->bool) (JJ:B->bool) (A:A->B->int)
                        (D:num) (w:(A->bool)->(B->num)->K) <=>
        (!s. s SUBSET II
             ==> w s IN ring_carrier(poly_ring k JJ) /\
                 abc_is_weighted_homogeneous k (\j. 1) (w s) (CARD s)) /\
        (!j s. j IN JJ /\ s SUBSET II /\ CARD s < D
               ==> abc_polar_cube_down (poly_ring k JJ) II A j w s =
                   poly_mul k (poly_var k j) (w s))`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_COEFF_HOM = prove
 (`!(k:K ring) (vs:V->bool) (m:V->num).
        group_homomorphism
          (ring_additive_group(poly_ring k vs),ring_additive_group k)
          (\p. p m)`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
    POLY_MONOMIAL_IN_CARRIER; POLY_RING; poly_add]);;

let ABC_POLAR_MUL_HOM = prove
 (`!(r:R ring) a.
        a IN ring_carrier r
        ==> group_homomorphism (ring_additive_group r,ring_additive_group r)
                               (\x. ring_mul r a x)`,
  SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
           RING_MUL; RING_ADD_LDISTRIB]);;

let ABC_POLAR_RATIONAL_POLY_MUL = prove
 (`!(p:(V->num)->real) q m.
        (!m. rational(p m)) /\ (!m. rational(q m))
        ==> rational(poly_mul real_ring p q m)`,
  ASM_SIMP_TAC[poly_mul; REAL_RING_SUM; REAL_RING_CLAUSES; RATIONAL_SUM; FORALL_PAIR_THM;
    RATIONAL_CLOSED]);;

let ABC_POLAR_RATIONAL_POLY_VAR = prove
 (`!(j:V) m. rational(poly_var real_ring j m)`,
  ASM_SMT_TAC[poly_var; REAL_RING_CLAUSES; RATIONAL_NUM]);;

let ABC_POLAR_RATIONAL_POLY_1 = prove
 (`!m:V->num. rational(poly_1 real_ring m)`,
  REWRITE_TAC[poly_1; poly_const; REAL_RING_CLAUSES] THEN ASM_SMT_TAC[RATIONAL_NUM]);;

let ABC_POLAR_RATIONAL_POLY_0 = prove
 (`!m:V->num. rational(poly_0 real_ring m)`,
  REWRITE_TAC[poly_0; poly_const; REAL_RING_CLAUSES; COND_ID; RATIONAL_NUM]);;

let ABC_POLAR_CUBE_RECUR_KEY = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) d
    (w:(A->bool)->(B->num)->real) m j l s.
        FINITE II /\
        (!s. s SUBSET II ==> w s IN ring_carrier(poly_ring real_ring JJ)) /\
        (!j s. j IN JJ /\ s SUBSET II /\ CARD s < d
               ==> abc_polar_cube_down (poly_ring real_ring JJ) II A j w s =
                   poly_mul real_ring (poly_var real_ring j) (w s)) /\
        j IN JJ /\ l IN JJ /\ s SUBSET II /\ CARD s + 1 = d
        ==> abc_polar_cube_down real_ring II A j
              (\s. if CARD s = d
                   then poly_mul real_ring (poly_var real_ring l) (w s) m
                   else &0) s =
            poly_mul real_ring (poly_var real_ring l)
              (poly_mul real_ring (poly_var real_ring j) (w s)) m`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `abc_polar_cube_down real_ring II (A:A->B->int) j
      (\t. poly_mul real_ring (poly_var real_ring l)
             ((w:(A->bool)->(B->num)->real) t) (m:B->num)) s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_CUBE_DOWN_CONGR THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`poly_ring real_ring (JJ:B->bool)`; `real_ring`; `II:A->bool`;
    `A:A->B->int`; `j:B`;
    `\t. poly_mul real_ring (poly_var real_ring (l:B))
           ((w:(A->bool)->(B->num)->real) t)`;
    `\p:(B->num)->real. p m`; `s:A->bool`] ABC_POLAR_CUBE_MAP_DOWN)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_COEFF_HOM; ABC_POLAR_POLY_CLOSED];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`poly_ring real_ring (JJ:B->bool)`; `poly_ring real_ring (JJ:B->bool)`;
    `II:A->bool`; `A:A->B->int`; `j:B`; `w:(A->bool)->(B->num)->real`;
    `\x. ring_mul (poly_ring real_ring (JJ:B->bool)) (poly_var real_ring (l:B)) x`;
    `s:A->bool`] ABC_POLAR_CUBE_MAP_DOWN)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_MUL_HOM; ABC_POLAR_POLY_CLOSED];
    REWRITE_TAC[ABC_POLAR_POLY_RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[]);;

let ABC_POLAR_CUBE_NEXT_LAYER = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) (d:num)
    (w:(A->bool)->(B->num)->real).
        FINITE II /\ ~(II = {}) /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        100 * d <= CARD II /\
        abc_polar_cube_solves real_ring II JJ A d w /\
        (!s m. s SUBSET II ==> rational(w s m))
        ==> ?v. (!s. s SUBSET II
                     ==> v s IN ring_carrier(poly_ring real_ring JJ) /\
                         abc_is_weighted_homogeneous real_ring (\j. 1) (v s)
                           (d + 1)) /\
                (!s m. s SUBSET II ==> rational(v s m)) /\
                (!j s. j IN JJ /\ s SUBSET II /\ CARD s = d
                       ==> abc_polar_cube_down (poly_ring real_ring JJ) II A j
                             v s =
                           poly_mul real_ring (poly_var real_ring j) (w s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_cube_solves] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "wh") (LABEL_TAC "weq"))
     (LABEL_TAC "wq"))))))) THEN
  SUBGOAL_THEN
   `!s. s SUBSET II
        ==> (w:(A->bool)->(B->num)->real) s IN
            ring_carrier(poly_ring real_ring JJ)`
  (LABEL_TAC "wc") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j t. j IN JJ /\ t SUBSET II
          ==> poly_mul real_ring (poly_var real_ring j)
                ((w:(A->bool)->(B->num)->real) t) IN
              ring_carrier(poly_ring real_ring JJ)`
  (LABEL_TAC "xwc") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:B->num. ?v:(A->bool)->real.
       (!s. s SUBSET II ==> rational(v s)) /\
       abc_polar_cube_pure real_ring II (d + 1) v /\
       !j s. j IN JJ /\ s SUBSET II
             ==> abc_polar_cube_down real_ring II (A:A->B->int) j v s =
                 (if CARD s = d
                  then poly_mul real_ring (poly_var real_ring j)
                         ((w:(A->bool)->(B->num)->real) s) m
                  else &0)`
  MP_TAC THENL
   [X_GEN_TAC `m:B->num` THEN
    MATCH_MP_TAC ABC_POLAR_CUBE_POTENTIAL THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RATIONAL_NUM; ABC_POLAR_RATIONAL_POLY_MUL;
       ABC_POLAR_RATIONAL_POLY_VAR];
      SIMP_TAC[abc_polar_cube_pure; REAL_RING_CLAUSES];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_CASES_TAC `CARD(s:A->bool) + 1 = d` THENL
       [MP_TAC(SPEC_ALL ABC_POLAR_CUBE_RECUR_KEY) THEN
        MP_TAC(ISPECL [`II:A->bool`; `JJ:B->bool`; `A:A->B->int`; `d:num`;
                       `w:(A->bool)->(B->num)->real`; `m:B->num`;
                       `l:B`; `j:B`; `s:A->bool`] ABC_POLAR_CUBE_RECUR_KEY) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
        AP_THM_TAC THEN
        MP_TAC(ISPECL [`poly_ring real_ring (JJ:B->bool)`;
                       `poly_var real_ring (l:B)`; `poly_var real_ring (j:B)`;
                       `(w:(A->bool)->(B->num)->real) s`]
          ABC_POLAR_CUBE_RING_MUL_LCOMM) THEN
        ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_POLY_RING_MUL];
        ASM_SMT_TAC[ABC_POLAR_CUBE_DOWN_ZERO; REAL_RING_CLAUSES]]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `vv:(B->num)->(A->bool)->real` (LABEL_TAC "vv")) THEN
  ABBREV_TAC `SS = {m:B->num | ?j t. j IN JJ /\ t SUBSET II /\ CARD t = d /\
                     ~(poly_mul real_ring (poly_var real_ring j)
                         ((w:(A->bool)->(B->num)->real) t) m = &0)}` THEN
  SUBGOAL_THEN `FINITE(SS:(B->num)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\q. {m:B->num | ~(poly_mul real_ring
                           (poly_var real_ring (FST q))
                           ((w:(A->bool)->(B->num)->real) (SND q)) m = &0)})
                    ((JJ:B->bool) CROSS {t:A->bool | t SUBSET II}))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_POWERSET];
        REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`j:B`; `t:A->bool`] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`real_ring`; `JJ:B->bool`;
                       `poly_mul real_ring (poly_var real_ring (j:B))
                          ((w:(A->bool)->(B->num)->real) t)`]
          ABC_POLAR_POLY_SUPPORT) THEN
        ASM_SIMP_TAC[REAL_RING_CLAUSES]];
      EXPAND_TAC "SS" THEN
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; EXISTS_PAIR_THM;
                  IN_CROSS; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET II
        ==> (\m:B->num. if m IN SS then (vv:(B->num)->(A->bool)->real) m s
                        else &0) IN ring_carrier(poly_ring real_ring JJ)`
  (LABEL_TAC "vc") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[ABC_POLAR_POLY_CARRIER; REAL_RING_CLAUSES; IN_UNIV] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `SS:(B->num)->bool` THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `m:B->num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN UNDISCH_TAC `(m:B->num) IN SS` THEN EXPAND_TAC "SS" THEN
      ASM_SMT_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL; REAL_RING_CLAUSES]];
    ALL_TAC] THEN
  EXISTS_TAC `\s:A->bool. \m:B->num.
      if m IN SS then (vv:(B->num)->(A->bool)->real) m s else &0` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[abc_is_weighted_homogeneous;
      REAL_RING_CLAUSES] THEN
    X_GEN_TAC `m:B->num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `(m:B->num) IN SS` THEN EXPAND_TAC "SS" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:B` (X_CHOOSE_THEN `t:A->bool`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`real_ring`; `JJ:B->bool`; `(\j:B. 1)`;
                   `poly_var real_ring (j:B)`;
                   `(w:(A->bool)->(B->num)->real) t`; `1`; `CARD(t:A->bool)`]
      ABC_IS_WEIGHTED_HOMOGENEOUS_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED;
        REWRITE_RULE[] (ISPECL [`real_ring`; `(\j:B. 1)`; `j:B`]
                          ABC_IS_WEIGHTED_HOMOGENEOUS_VAR)];
      ASM_SMT_TAC[abc_is_weighted_homogeneous; REAL_RING_CLAUSES]];
    ASM_SMT_TAC[RATIONAL_NUM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:B->num` THEN
    MP_TAC(BETA_RULE(ISPECL
     [`poly_ring real_ring (JJ:B->bool)`; `real_ring`; `II:A->bool`;
      `A:A->B->int`; `j:B`;
      `\s:A->bool. \m:B->num.
          if m IN SS then (vv:(B->num)->(A->bool)->real) m s else &0`;
      `\p:(B->num)->real. p m`; `s:A->bool`] ABC_POLAR_CUBE_MAP_DOWN)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_COEFF_HOM]; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `(m:B->num) IN SS` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SMT_TAC[ETA_AX];
      ASM_SIMP_TAC[ABC_POLAR_CUBE_DOWN_ZERO; REAL_RING_CLAUSES] THEN
      UNDISCH_TAC `~((m:B->num) IN SS)` THEN EXPAND_TAC "SS" THEN
      ASM_SMT_TAC[]]]);;

let ABC_POLAR_CUBE_RECURRENCE_RAT = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) D.
        FINITE II /\ ~(II = {}) /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        100 * D <= CARD II
        ==> ?w. abc_polar_cube_solves real_ring II JJ A D w /\
                (!s m. s SUBSET II ==> rational(w s m)) /\
                w {} = poly_1 real_ring`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC `\s:A->bool. if s = {} then poly_1 real_ring
                            else poly_0 real_ring:(B->num)->real` THEN
    ASM_SMT_TAC[abc_polar_cube_solves; ABC_POLAR_POLY_CLOSED;
      ABC_IS_WEIGHTED_HOMOGENEOUS_ZERO; CARD_CLAUSES; poly_1;
      ABC_IS_WEIGHTED_HOMOGENEOUS_CONST; ABC_POLAR_RATIONAL_POLY_1;
      ABC_POLAR_RATIONAL_POLY_0];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(A->bool)->(B->num)->real`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`II:A->bool`; `JJ:B->bool`; `A:A->B->int`; `D:num`;
                   `w:(A->bool)->(B->num)->real`] ABC_POLAR_CUBE_NEXT_LAYER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(A->bool)->(B->num)->real`
      (CONJUNCTS_THEN2 (LABEL_TAC "vh")
        (CONJUNCTS_THEN2 (LABEL_TAC "vq") (LABEL_TAC "veq")))) THEN
    EXISTS_TAC `\s:A->bool. if CARD s = D + 1
                            then (v:(A->bool)->(B->num)->real) s else w s` THEN
    UNDISCH_TAC `abc_polar_cube_solves real_ring II JJ (A:A->B->int) D
                   (w:(A->bool)->(B->num)->real)` THEN
    REWRITE_TAC[abc_polar_cube_solves] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wh") (LABEL_TAC "weq")) THEN
    ASM_REWRITE_TAC[CARD_CLAUSES; ARITH_RULE `~(0 = D + 1)`] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(CARD(s:A->bool) = D + 1)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `CARD(s:A->bool) = D` THENL
       [ASM_SMT_TAC[ABC_POLAR_CUBE_DOWN_CONGR];
        TRANS_TAC EQ_TRANS
         `abc_polar_cube_down (poly_ring real_ring JJ) II (A:A->B->int) j
            (w:(A->bool)->(B->num)->real) s` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ABC_POLAR_CUBE_DOWN_CONGR THEN
          ASM_SIMP_TAC[EQ_ADD_RCANCEL];
          ASM_SMT_TAC[]]];
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]]);;
