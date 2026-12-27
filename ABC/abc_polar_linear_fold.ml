(* ========================================================================= *)
(* Folding from the square-free case (ABC_POLAR_FOLD_RETRACTION): a          *)
(* linear-form retraction with cap 2 for the matrix with every row repeated  *)
(* card T times gives one with cap q = card T + 1 for the original matrix    *)
(* (substitute for each variable the sum of its copies).                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials and retractions as in ABC/abc_polar_retraction.ml; the row  *)
(*   set of the repeated matrix is TT CROSS II with the matrix               *)
(*   \x j. A (SND x) j. Finiteness (FINITE II, FINITE TT) and the typing of  *)
(*   A (values in ring_carrier k) are explicit.                              *)
(* Proof (internal definitions and lemmas of this file).                     *)
(* abc_polar_fold_sum k II TT i is the sum of the copies X (t,i) and         *)
(* abc_polar_fold_map k II TT the substitution X i -> that sum, a ring       *)
(* homomorphism (ABC_POLAR_FOLD_MAP_HOM, _MAP_CONST, _MAP_VAR, _SUM_HOMOG);  *)
(* ABC_POLAR_FOLD_MAP_LIN maps the linear forms of A to those of the         *)
(* repeated matrix. The new map is L composed with the substitution. For     *)
(* the killing of X i ^ q, ABC_POLAR_FOLD_KILL_SUM_POW: a map that kills     *)
(* the multiples of every x t ^ 2 kills those of the power CARD s + 1 of     *)
(* the sum of the x t (the binomial theorem RING_BINOMIAL_THEOREM, with      *)
(* ABC_POLAR_FOLD_ABSORB, _ABSORB_L, _ABSORB_R and _KILL_SUM for the ideal   *)
(* property of the annihilator of L).                                        *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_homogeneous.ml";;
needs "ABC/abc_polar_retraction.ml";;
needs "ABC/abc_polar_retraction_dilate.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal definitions.                                                     *)
(* ------------------------------------------------------------------------- *)

let abc_polar_fold_sum = new_definition
 `abc_polar_fold_sum (k:K ring) (II:A->bool) (TT:C->bool) (i:A) =
        ring_sum (poly_ring k (TT CROSS II)) TT (\t. poly_var k (t,i))`;;

let abc_polar_fold_map = new_definition
 `abc_polar_fold_map (k:K ring) (II:A->bool) (TT:C->bool) =
        poly_extend (k,poly_ring k (TT CROSS II)) (poly_const k)
          (abc_polar_fold_sum k II TT)`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_FOLD_ABSORB = prove
 (`!(r:R ring) (L:R->S) (z0:S) z a.
        z IN ring_carrier r /\ a IN ring_carrier r /\
        (!y. y IN ring_carrier r ==> L (ring_mul r z y) = z0)
        ==> (!y. y IN ring_carrier r ==> L (ring_mul r (ring_mul r a z) y) = z0) /\
            (!y. y IN ring_carrier r ==> L (ring_mul r (ring_mul r z a) y) = z0)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `a:R`; `z:R`; `y:R`]
      (RING_RULE `!r a z y:R. ring_mul r (ring_mul r a z) y =
                              ring_mul r z (ring_mul r a y)`));
    MP_TAC(ISPECL [`r:R ring`; `a:R`; `z:R`; `y:R`]
      (RING_RULE `!r a z y:R. ring_mul r (ring_mul r z a) y =
                              ring_mul r z (ring_mul r a y)`))] THEN
  ASM_SMT_TAC[RING_MUL]);;

let ABC_POLAR_FOLD_KILL_SUM = prove
 (`!(r:R ring) (r':S ring) (L:R->S) (f:N->R) u.
        (!a b. a IN ring_carrier r /\ b IN ring_carrier r
               ==> L (ring_add r a b) = ring_add r' (L a) (L b)) /\
        L (ring_0 r) = ring_0 r' /\ FINITE u /\
        (!i. i IN u ==> f i IN ring_carrier r /\
                        !y. y IN ring_carrier r
                            ==> L (ring_mul r (f i) y) = ring_0 r')
        ==> !y. y IN ring_carrier r
                ==> L (ring_mul r (ring_sum r u f) y) = ring_0 r'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add")
    (CONJUNCTS_THEN2 (LABEL_TAC "zero") MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`u:N->bool`,`u:N->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[RING_SUM_CLAUSES;
    RING_MUL_LZERO; FORALL_IN_INSERT; RING_ADD_RDISTRIB; RING_SUM; RING_MUL;
    RING_ADD_LZERO; RING_0]);;

let ABC_POLAR_FOLD_ABSORB_L = prove
 (`!(r:R ring) (L:R->S) (z0:S) z a.
        z IN ring_carrier r /\ a IN ring_carrier r /\
        (!y. y IN ring_carrier r ==> L (ring_mul r z y) = z0)
        ==> !y. y IN ring_carrier r ==> L (ring_mul r (ring_mul r a z) y) = z0`,
  MESON_TAC[ABC_POLAR_FOLD_ABSORB]);;

let ABC_POLAR_FOLD_ABSORB_R = prove
 (`!(r:R ring) (L:R->S) (z0:S) z a.
        z IN ring_carrier r /\ a IN ring_carrier r /\
        (!y. y IN ring_carrier r ==> L (ring_mul r z y) = z0)
        ==> !y. y IN ring_carrier r ==> L (ring_mul r (ring_mul r z a) y) = z0`,
  MESON_TAC[ABC_POLAR_FOLD_ABSORB]);;

let ABC_POLAR_FOLD_KILL_SUM_POW = prove
 (`!(r:R ring) (r':S ring) (L:R->S) (x:T->R) s.
        (!a b. a IN ring_carrier r /\ b IN ring_carrier r
               ==> L (ring_add r a b) = ring_add r' (L a) (L b)) /\
        L (ring_0 r) = ring_0 r' /\
        FINITE s /\ (!t. t IN s ==> x t IN ring_carrier r) /\
        (!t. t IN s ==> !y. y IN ring_carrier r
                            ==> L (ring_mul r (ring_pow r (x t) 2) y) =
                                ring_0 r')
        ==> !y. y IN ring_carrier r
                ==> L (ring_mul r (ring_pow r (ring_sum r s x) (CARD s + 1)) y) =
                    ring_0 r'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add")
    (CONJUNCTS_THEN2 (LABEL_TAC "zero") MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:T->bool`,`s:T->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; CARD_CLAUSES; ADD_CLAUSES; RING_POW_1; RING_0;
      RING_MUL_LZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:T`; `s:T->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xs")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kt") (LABEL_TAC "ks")) THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "kS") THEN
  ABBREV_TAC `SS = ring_sum r s (x:T->R)` THEN
  SUBGOAL_THEN `(SS:R) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "SS" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; CARD_CLAUSES; RING_BINOMIAL_THEOREM] THEN
  MATCH_MP_TAC ABC_POLAR_FOLD_KILL_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW]; ALL_TAC] THEN
  ASM_CASES_TAC `2 <= j` THENL
   [SUBGOAL_THEN
     `ring_pow r ((x:T->R) t) j =
      ring_mul r (ring_pow r (x t) 2) (ring_pow r (x t) (j - 2))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ABC_POLAR_FOLD_ABSORB_L THEN
    ASM_SMT_TAC[RING_MUL; RING_OF_NUM; RING_POW; RING_MUL_ASSOC];
    SUBGOAL_THEN
     `ring_pow r SS ((SUC (CARD (s:T->bool)) + 1) - j) =
      ring_mul r (ring_pow r SS (CARD s + 1)) (ring_pow r (SS:R) (1 - j))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ABC_POLAR_FOLD_ABSORB_L THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW] THEN
    MATCH_MP_TAC ABC_POLAR_FOLD_ABSORB_L THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    MATCH_MP_TAC ABC_POLAR_FOLD_ABSORB_R THEN
    ASM_SIMP_TAC[RING_POW]]);;

let ABC_POLAR_FOLD_MAP_HOM = prove
 (`!(k:K ring) (II:A->bool) (TT:C->bool).
        ring_homomorphism (poly_ring k II,poly_ring k (TT CROSS II))
                          (abc_polar_fold_map k II TT)`,
  ASM_SMT_TAC[abc_polar_fold_map; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST; abc_polar_fold_sum; RING_SUM]);;

let ABC_POLAR_FOLD_MAP_CONST = prove
 (`!(k:K ring) (II:A->bool) (TT:C->bool) c.
        c IN ring_carrier k
        ==> abc_polar_fold_map k II TT (poly_const k c) = poly_const k c`,
  ASM_SIMP_TAC[abc_polar_fold_map; POLY_EXTEND_CONST;
    RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_POLAR_FOLD_MAP_VAR = prove
 (`!(k:K ring) (II:A->bool) (TT:C->bool) i.
        abc_polar_fold_map k II TT (poly_var k i) = abc_polar_fold_sum k II TT i`,
  ASM_SMT_TAC[abc_polar_fold_map; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
    abc_polar_fold_sum; RING_SUM]);;

let ABC_POLAR_FOLD_SUM_HOMOG = prove
 (`!(k:K ring) (II:A->bool) (TT:C->bool) i.
        i IN II
        ==> abc_is_weighted_homogeneous k (\x. 1)
              (abc_polar_fold_sum k II TT i) 1`,
  ASM_SIMP_TAC[abc_polar_fold_sum; ABC_IS_WEIGHTED_HOMOGENEOUS_SUM;
    ABC_POLAR_POLY_CLOSED; IN_CROSS; ABC_IS_WEIGHTED_HOMOGENEOUS_VAR]);;

let ABC_POLAR_FOLD_MAP_LIN = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) (TT:C->bool) (A:A->B->K) j.
        FINITE II /\ FINITE TT /\ j IN JJ /\
        (!i j. i IN II /\ j IN JJ ==> A i j IN ring_carrier k)
        ==> abc_polar_fold_map k II TT (abc_polar_lin_form k II A j) =
            abc_polar_lin_form k (TT CROSS II) (\x j. A (SND x) j) j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_lin_form] THEN
  ASSUME_TAC(SPEC_ALL ABC_POLAR_FOLD_MAP_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_DILATE_HOM_CLAUSES) THEN
  ASM_SIMP_TAC[ABC_POLAR_DILATE_HOM_SUM; ABC_POLAR_POLY_CLOSED; POLY_CONST] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (poly_ring k ((TT:C->bool) CROSS (II:A->bool))) II
      (\i. ring_sum (poly_ring k (TT CROSS II)) TT
             (\t. poly_mul k (poly_const k ((A:A->B->K) i j))
                    (poly_var k (t,i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_FOLD_MAP_CONST;
      ABC_POLAR_FOLD_MAP_VAR; abc_polar_fold_sum; GSYM(ISPECL [`k:K ring`;
      `(TT:C->bool) CROSS (II:A->bool)`] ABC_POLAR_POLY_RING_MUL); RING_SUM_LMUL;
      ABC_POLAR_POLY_CLOSED; IN_CROSS];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; IN_CROSS]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUM_PRODUCT o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; IN_CROSS]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM CROSS] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM]);;

let ABC_POLAR_FOLD_RETRACTION = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) (TT:C->bool) (A:A->B->K) D q L.
        FINITE II /\ FINITE TT /\
        (!i j. i IN II /\ j IN JJ ==> A i j IN ring_carrier k) /\
        abc_polar_line_retraction k (TT CROSS II) JJ (\x j. A (SND x) j)
          D 2 L /\
        q = CARD TT + 1
        ==> ?L'. abc_polar_line_retraction k II JJ A D q L'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_polar_line_retraction; abc_polar_retraction] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_polar_poly_linear]) THEN
  ASSUME_TAC(SPEC_ALL ABC_POLAR_FOLD_MAP_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_DILATE_HOM_CLAUSES) THEN
  SUBGOAL_THEN
   `!g d. g IN ring_carrier(poly_ring k II) /\
          abc_is_weighted_homogeneous k (\i. 1) g d
          ==> abc_is_weighted_homogeneous k (\i. 1)
                (abc_polar_fold_map (k:K ring) (II:A->bool) (TT:C->bool) g) d`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_polar_fold_map; ABC_HOMOGENEOUS_BIND1;
      ABC_POLAR_FOLD_SUM_HOMOG; abc_polar_fold_sum; RING_SUM];
    ALL_TAC] THEN
  EXISTS_TAC
   `\g. (L:((C#A->num)->K)->((B->num)->K))
          (abc_polar_fold_map (k:K ring) (II:A->bool) (TT:C->bool) g)` THEN
  REWRITE_TAC[abc_polar_poly_linear] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[POLY_CONST; ABC_POLAR_FOLD_MAP_CONST];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_DILATE_LIN_FORM_IN] THEN
    MP_TAC(SPEC_ALL ABC_POLAR_FOLD_MAP_LIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `d:num` THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_POW; POLY_VAR; ABC_POLAR_FOLD_MAP_VAR] THEN
    MP_TAC(ISPECL [`poly_ring (k:K ring) ((TT:C->bool) CROSS (II:A->bool))`;
                   `poly_ring (k:K ring) (JJ:B->bool)`;
                   `L:((C#A->num)->K)->((B->num)->K)`;
                   `\t:C. poly_var (k:K ring) (t,(i:A))`; `TT:C->bool`]
      ABC_POLAR_FOLD_KILL_SUM_POW) THEN
    REWRITE_TAC[ABC_POLAR_POLY_RING_0; ABC_POLAR_POLY_RING_ADD;
                ABC_POLAR_POLY_RING_MUL] THEN
    ASM_SMT_TAC[ABC_POLAR_POLY_LINEAR_0; POLY_VAR; IN_CROSS;
      abc_polar_fold_sum]]);;
