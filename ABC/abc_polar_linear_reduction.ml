(* ========================================================================= *)
(* Reduction of square-free solutions: clear the denominators of a rational  *)
(* solution of the recurrence and reduce modulo every prime not dividing     *)
(* the common denominator (ABC_POLAR_CUBE_RECURRENCE_MOD).                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_polar_linear_recurrence.ml; the integers modulo p are     *)
(*   integer_mod_ring p, and for all sufficiently large primes p is          *)
(*   ?N. !p. N <= p /\ prime p ==> ...                                       *)
(* Proof (internal lemmas of this file). ABC_POLAR_CUBE_SOLVES_SCALE (a      *)
(* solution times a constant), ABC_POLAR_CUBE_SOLVES_REDUCE (its image under *)
(* a ring homomorphism, via RING_HOMOMORPHISM_POLY_RINGS),                   *)
(* ABC_POLAR_CUBE_SOLVES_REFLECT (back along a ring monomorphism) and        *)
(* ABC_POLAR_CUBE_SOLVES_CONGR (families that agree on the subsets of II).   *)
(* ABC_POLAR_RATIONAL_COMMON_DENOM clears the denominators of the finitely   *)
(* many coefficients of the rational solution; the integer solution is       *)
(* reduced modulo p > |d| and scaled by the inverse of d mod p.              *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_linear_recurrence.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_CUBE_SOLVES_REDUCE = prove
 (`!(r:R ring) (r':S ring) (f:R->S) (II:A->bool) (JJ:B->bool) (A:A->B->int)
    D w.
        ring_homomorphism(r,r') f /\ FINITE II /\
        abc_polar_cube_solves r II JJ A D w
        ==> abc_polar_cube_solves r' II JJ A D (\s. f o w s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_cube_solves] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "wh") (LABEL_TAC "weq")))) THEN
  MP_TAC(ISPECL [`r:R ring`; `r':S ring`; `f:R->S`; `JJ:B->bool`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; ABC_HOMOGENEOUS_MAP];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`poly_ring (r:R ring) (JJ:B->bool)`; `poly_ring (r':S ring) (JJ:B->bool)`;
      `II:A->bool`; `A:A->B->int`; `j:B`; `w:(A->bool)->(B->num)->R`;
      `\p:(B->num)->R. (f:R->S) o p`; `s:A->bool`] ABC_POLAR_CUBE_MAP_DOWN)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism (poly_ring (r:R ring) (JJ:B->bool),poly_ring (r':S ring) JJ)
                        (\p:(B->num)->R. (f:R->S) o p)`))) THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_POLY_RING_MUL; POLY_MAP_CLAUSES]]);;

let ABC_POLAR_CUBE_SOLVES_SCALE = prove
 (`!(r:R ring) (II:A->bool) (JJ:B->bool) (A:A->B->int) D w c.
        c IN ring_carrier r /\ FINITE II /\
        abc_polar_cube_solves r II JJ A D w
        ==> abc_polar_cube_solves r II JJ A D
              (\s. poly_mul r (poly_const r c) (w s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_cube_solves] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "wh") (LABEL_TAC "weq")))) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_POLY_CLOSED; ABC_HOMOGENEOUS_SMUL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`poly_ring (r:R ring) (JJ:B->bool)`; `poly_ring (r:R ring) (JJ:B->bool)`;
      `II:A->bool`; `A:A->B->int`; `j:B`; `w:(A->bool)->(B->num)->R`;
      `\x. ring_mul (poly_ring (r:R ring) (JJ:B->bool))
                   (poly_const r (c:R):(B->num)->R) x`;
      `s:A->bool`] ABC_POLAR_CUBE_MAP_DOWN)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_MUL_HOM; ABC_POLAR_POLY_CLOSED];
      REWRITE_TAC[ABC_POLAR_POLY_RING_MUL] THEN
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`poly_ring (r:R ring) (JJ:B->bool)`;
                   `poly_const (r:R ring) (c:R):(B->num)->R`;
                   `poly_var (r:R ring) (j:B)`;
                   `(w:(A->bool)->(B->num)->R) s`]
      ABC_POLAR_CUBE_RING_MUL_LCOMM) THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_POLY_RING_MUL]]);;

let ABC_POLAR_CUBE_SOLVES_CONGR = prove
 (`!(r:R ring) (II:A->bool) (JJ:B->bool) (A:A->B->int) D w w'.
        FINITE II /\ (!s. s SUBSET II ==> w s = w' s)
        ==> (abc_polar_cube_solves r II JJ A D w <=>
             abc_polar_cube_solves r II JJ A D w')`,
  ASM_SMT_TAC[ABC_POLAR_CUBE_DOWN_CONGR; abc_polar_cube_solves]);;

let ABC_POLAR_CUBE_SOLVES_REFLECT = prove
 (`!(r:R ring) (r':S ring) (f:R->S) (II:A->bool) (JJ:B->bool) (A:A->B->int)
    D w.
        ring_monomorphism(r,r') f /\ FINITE II /\
        (!s. s SUBSET II ==> w s IN ring_carrier(poly_ring r JJ)) /\
        abc_polar_cube_solves r' II JJ A D (\s. f o w s)
        ==> abc_polar_cube_solves r II JJ A D w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_cube_solves] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "wc")
      (CONJUNCTS_THEN2 (LABEL_TAC "fh") (LABEL_TAC "feq"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:R ring`; `r':S ring`; `f:R->S`; `JJ:B->bool`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p q. p IN ring_carrier(poly_ring r (JJ:B->bool)) /\
          q IN ring_carrier(poly_ring r JJ) /\ (f:R->S) o p = f o q
          ==> p = q`
  (LABEL_TAC "inj") THENL
   [ASM_SMT_TAC[FUN_EQ_THM; o_THM; RING_MONOMORPHISM_INJECTIVE_EQ;
     POLY_MONOMIAL_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; abc_is_weighted_homogeneous; o_THM;
     RING_MONOMORPHISM_EQ_0];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_CUBE_DOWN_IN_CARRIER; ABC_POLAR_POLY_CLOSED] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`poly_ring (r:R ring) (JJ:B->bool)`; `poly_ring (r':S ring) (JJ:B->bool)`;
      `II:A->bool`; `A:A->B->int`; `j:B`; `w:(A->bool)->(B->num)->R`;
      `\p:(B->num)->R. (f:R->S) o p`; `s:A->bool`] ABC_POLAR_CUBE_MAP_DOWN)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "feq" (MP_TAC o SPECL [`j:B`; `s:A->bool`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism (poly_ring (r:R ring) (JJ:B->bool),poly_ring (r':S ring) JJ)
                        (\p:(B->num)->R. (f:R->S) o p)`))) THEN
    DISCH_THEN(MP_TAC o SPECL [`poly_var (r:R ring) (j:B)`;
                               `(w:(A->bool)->(B->num)->R) s`]) THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_POLY_RING_MUL;
                 POLY_MAP_CLAUSES]]);;

let ABC_POLAR_RATIONAL_COMMON_DENOM = prove
 (`!s:real->bool.
        FINITE s /\ (!x. x IN s ==> rational x)
        ==> ?d. integer d /\ ~(d = &0) /\ !x. x IN s ==> integer(d * x)`,
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `rational x` THEN REWRITE_TAC[rational] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC `d * b:real` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGER_CLOSED];
      ASM_REWRITE_TAC[REAL_ENTIRE];
      SUBGOAL_THEN `(d * b) * a / b = d * a:real` SUBST1_TAC THENL
       [UNDISCH_TAC `~(b = &0)` THEN CONV_TAC REAL_FIELD;
        ASM_SIMP_TAC[INTEGER_CLOSED]];
      X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(d * b) * y = b * (d * y):real` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ASM_SIMP_TAC[INTEGER_CLOSED]]]]);;

let ABC_POLAR_CUBE_RECURRENCE_MOD = prove
 (`!(II:A->bool) (JJ:B->bool) (A:A->B->int) D.
        FINITE II /\ ~(II = {}) /\ FINITE JJ /\ abc_polar_moments II JJ A /\
        100 * D <= CARD II
        ==> ?N. !p. N <= p /\ prime p
                    ==> ?w. abc_polar_cube_solves (integer_mod_ring p)
                              II JJ A D w /\
                            w {} = poly_1 (integer_mod_ring p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_CUBE_RECURRENCE_RAT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->bool)->(B->num)->real`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "wq") (LABEL_TAC "w0")))) THEN
  SUBGOAL_THEN
   `!s. s SUBSET II
        ==> (w:(A->bool)->(B->num)->real) s IN
            ring_carrier(poly_ring real_ring JJ)`
  (LABEL_TAC "wc") THENL
   [ASM_SMT_TAC[abc_polar_cube_solves];
    ALL_TAC] THEN
  ABBREV_TAC `TT = \s:A->bool. {m:B->num | ~((w:(A->bool)->(B->num)->real) s m = &0)}` THEN
  MP_TAC(ISPEC
    `{(w:(A->bool)->(B->num)->real) s m |
      s IN {s:A->bool | s SUBSET II} /\ m IN (TT:(A->bool)->(B->num)->bool) s}`
    ABC_POLAR_RATIONAL_COMMON_DENOM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
      ASM_SIMP_TAC[FINITE_POWERSET; IN_ELIM_THM] THEN X_GEN_TAC `s:A->bool` THEN
      DISCH_TAC THEN
      EXPAND_TAC "TT" THEN
      MP_TAC(ISPECL [`real_ring`; `JJ:B->bool`;
                     `(w:(A->bool)->(B->num)->real) s`] ABC_POLAR_POLY_SUPPORT) THEN
      ASM_SIMP_TAC[REAL_RING_CLAUSES];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dint"))))] THEN
  SUBGOAL_THEN
   `!s m. s SUBSET II ==> integer(d * (w:(A->bool)->(B->num)->real) s m)`
  (LABEL_TAC "di") THENL
   [REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(w:(A->bool)->(B->num)->real) s m = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO; INTEGER_CLOSED];
      USE_THEN "dint" MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`s:A->bool`; `m:B->num`] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "TT" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int(int_of_real d) = d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_rep]; ALL_TAC] THEN
  ABBREV_TAC `v = \s:A->bool. \m:B->num.
                    int_of_real(d * (w:(A->bool)->(B->num)->real) s m)` THEN
  SUBGOAL_THEN
   `!s m. s SUBSET II
          ==> real_of_int((v:(A->bool)->(B->num)->int) s m) =
              d * (w:(A->bool)->(B->num)->real) s m`
  (LABEL_TAC "vr") THENL
   [ASM_SMT_TAC[int_rep];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET II
        ==> (v:(A->bool)->(B->num)->int) s IN
            ring_carrier(poly_ring integer_ring JJ)`
  (LABEL_TAC "vc") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[ABC_POLAR_POLY_CARRIER; INTEGER_RING; IN_UNIV] THEN
    SUBGOAL_THEN
     `!m. (v:(A->bool)->(B->num)->int) s m = &0 <=>
          (w:(A->bool)->(B->num)->real) s m = &0`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[REAL_ENTIRE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`real_ring`; `JJ:B->bool`;
                   `(w:(A->bool)->(B->num)->real) s`] ABC_POLAR_POLY_CARRIER) THEN
    ASM_SIMP_TAC[REAL_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_polar_cube_solves integer_ring II JJ (A:A->B->int) D
      (v:(A->bool)->(B->num)->int)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`integer_ring`; `real_ring`; `real_of_int`]
                   ABC_POLAR_CUBE_SOLVES_REFLECT) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism; REAL_RING_OF_INT;
       RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`real_ring`; `II:A->bool`; `JJ:B->bool`; `A:A->B->int`;
       `D:num`; `\s:A->bool. real_of_int o (v:(A->bool)->(B->num)->int) s`;
       `\s:A->bool. poly_mul real_ring (poly_const real_ring d)
                      ((w:(A->bool)->(B->num)->real) s)`]
      ABC_POLAR_CUBE_SOLVES_CONGR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_polynomial real_ring
                      ((w:(A->bool)->(B->num)->real) s)` ASSUME_TAC THENL
       [USE_THEN "wc" (fun th -> MP_TAC(MATCH_MP th
          (ASSUME `(s:A->bool) SUBSET II`))) THEN
        SIMP_TAC[POLY_RING; IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[POLY_MUL_CONST; REAL_RING_CLAUSES; IN_UNIV; FUN_EQ_THM;
                   o_THM];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_CUBE_SOLVES_SCALE; REAL_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:(A->bool)->(B->num)->int) {} = poly_const integer_ring (int_of_real d)`
  (LABEL_TAC "v0") THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_SMT_TAC[poly_const; INTEGER_RING; poly_1;
     REAL_RING_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int(abs(int_of_real d)) + 1` THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_int (integer_mod_ring p) (int_of_real d) =
      ring_0 (integer_mod_ring p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES;
                INT_REM_EQ_0] THEN
    ASM_SMT_TAC[INT_DIVIDES_LE];
    ALL_TAC] THEN
  EXISTS_TAC
   `\s:A->bool. poly_mul (integer_mod_ring p)
      (poly_const (integer_mod_ring p)
         (ring_inv (integer_mod_ring p)
            (ring_of_int (integer_mod_ring p) (int_of_real d))))
      (ring_of_int (integer_mod_ring p) o (v:(A->bool)->(B->num)->int) s)` THEN
  CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`integer_mod_ring p`; `II:A->bool`; `JJ:B->bool`; `A:A->B->int`; `D:num`;
      `\s:A->bool. ring_of_int (integer_mod_ring p) o
                   (v:(A->bool)->(B->num)->int) s`;
      `ring_inv (integer_mod_ring p)
         (ring_of_int (integer_mod_ring p) (int_of_real d))`]
      ABC_POLAR_CUBE_SOLVES_SCALE)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV; RING_OF_INT] THEN
    MATCH_MP_TAC(ISPEC `integer_ring` ABC_POLAR_CUBE_SOLVES_REDUCE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    REWRITE_TAC[] THEN USE_THEN "v0" SUBST1_TAC THEN
    REWRITE_TAC[REWRITE_RULE[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                             INTEGER_RING; IN_UNIV]
     (ISPECL [`integer_ring`; `integer_mod_ring p`;
              `ring_of_int (integer_mod_ring p)`] POLY_MAP_CLAUSES)] THEN
    ASM_SMT_TAC[POLY_CONST_MUL; RING_INV; RING_OF_INT; FIELD_MUL_LINV;
      FIELD_INTEGER_MOD_RING; poly_1]]);;
