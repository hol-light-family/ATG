(* ========================================================================= *)
(* Weighted homogeneous polynomials (natural-number weights): the graded     *)
(* induction principle (zero, constants, sums, products with a variable:     *)
(* ABC_HOMOGENEOUS_INDUCTION_ON_C_ADD_X) and closure under scalar multiples  *)
(* (ABC_HOMOGENEOUS_SMUL), evaluation at weighted homogeneous polynomials    *)
(* (_AEVAL, _BIND1), renaming (_RENAME), coefficient maps (_MAP),            *)
(* reweighting (_REWEIGHT) and subtraction (_SUB).                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials as in Tensor/tr_shared_mv_polynomial_coefficient.ml: over a *)
(*   ring r:A ring (HOL rings are commutative with 1), p:(V->num)->A, in     *)
(*   ring_carrier(poly_ring r s) for a variable set s:V->bool. Statements    *)
(*   that need it have the carrier hypotheses.                               *)
(* - The weights are natural numbers. The definitions:                       *)
(*     abc_homogeneous_weight w d = the nsum over monomial_vars d of the     *)
(*     products d i w i                                                      *)
(*   (the weight of the monomial d) and                                      *)
(*     abc_is_weighted_homogeneous r w p m                                   *)
(*   (every monomial d with a nonzero coefficient p d has weight m).         *)
(* - Constants, variables, monomials, scalar multiples and coefficient maps  *)
(*   are poly_const r a, poly_var r i, tr_mv_polynomial_monomial r d a,      *)
(*   poly_mul r (poly_const r a) f and g o f. The evaluation of f at the     *)
(*   polynomials g i, along a ring homomorphism h from r to r', is           *)
(*   poly_extend (r,poly_ring r' t) (\a. poly_const r' (h a)) g f, as for    *)
(*   rh_signal_shift in RH/rh_pressure_bose_shift.ml;                        *)
(*   ABC_HOMOGENEOUS_BIND1 is the case r' = r, h = identity. Renaming is     *)
(*   the shared constant tr_mv_polynomial_rename r g f of                    *)
(*   Tensor/tr_shared_mv_polynomial_sum.ml.                                  *)
(* - ABC_HOMOGENEOUS_INDUCTION_ON_C_ADD_X has a motive                       *)
(*   P:num->((V->num)->A)->bool on the polynomials of poly_ring r s and      *)
(*   variables in s.                                                         *)
(* - ABC_HOMOGENEOUS_REWEIGHT is stated for an additive map phi:num->num     *)
(*   (every such map is multiplication by phi 1).                            *)
(* - Lemmas: the weight of monomial_1, monomial_var and monomial_mul         *)
(*   (ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_1, _MONOMIAL_VAR, _MONOMIAL_MUL), and  *)
(*   ABC_IS_WEIGHTED_HOMOGENEOUS_ZERO, _CONST, _VAR, _MONOMIAL, _ADD, _MUL,  *)
(*   _POW, _SUM, _PRODUCT; ABC_HOMOGENEOUS_MONOMIAL_INDUCT is induction on   *)
(*   the monomials in the variables of a set s (from monomial_1 by           *)
(*   multiplication with one variable at a time).                            *)
(* Priority: num (weights and degrees are natural numbers).                  *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
needs "Tensor/tr_shared_mv_polynomial_sum.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Weights of monomials and weighted homogeneity.                            *)
(* ------------------------------------------------------------------------- *)

let abc_homogeneous_weight = new_definition
 `abc_homogeneous_weight (w:V->num) (d:V->num) =
    nsum (monomial_vars d) (\i. d i * w i)`;;

let abc_is_weighted_homogeneous = new_definition
 `abc_is_weighted_homogeneous (r:A ring) (w:V->num) (p:(V->num)->A) (m:num) <=>
    !d. ~(p d = ring_0 r) ==> abc_homogeneous_weight w d = m`;;

let ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_1 = prove
 (`!w:V->num. abc_homogeneous_weight w monomial_1 = 0`,
  ASM_SIMP_TAC[abc_homogeneous_weight; monomial_vars; monomial_1; EMPTY_GSPEC; NSUM_CLAUSES]);;

let ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_VAR = prove
 (`!(w:V->num) i. abc_homogeneous_weight w (monomial_var i) = w i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_homogeneous_weight; monomial_vars] THEN
  SUBGOAL_THEN `{j:V | ~(monomial_var i j = 0)} = {i}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; monomial_var] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REWRITE_TAC[NSUM_SING; monomial_var] THEN ARITH_TAC]);;

let ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_MUL = prove
 (`!(w:V->num) d e.
        FINITE(monomial_vars d) /\ FINITE(monomial_vars e)
        ==> abc_homogeneous_weight w (monomial_mul d e) =
            abc_homogeneous_weight w d + abc_homogeneous_weight w e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_homogeneous_weight; MONOMIAL_VARS_MUL; monomial_mul;
    RIGHT_ADD_DISTRIB] THEN
  ASM_SIMP_TAC[NSUM_ADD; FINITE_UNION] THEN BINOP_TAC THEN
  MATCH_MP_TAC NSUM_SUPERSET THEN
  ASM_SIMP_TAC[SUBSET_UNION; monomial_vars; IN_ELIM_THM; MULT_CLAUSES]);;

let ABC_IS_WEIGHTED_HOMOGENEOUS_ZERO = prove
 (`!(r:A ring) (w:V->num) m. abc_is_weighted_homogeneous r w (poly_0 r) m`,
  REWRITE_TAC[abc_is_weighted_homogeneous; poly_0; poly_const; COND_ID]);;

let ABC_IS_WEIGHTED_HOMOGENEOUS_CONST = prove
 (`!(r:A ring) (w:V->num) a.
        abc_is_weighted_homogeneous r w (poly_const r a:(V->num)->A) 0`,
  ASM_SMT_TAC[abc_is_weighted_homogeneous; poly_const; ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_1]);;

let ABC_IS_WEIGHTED_HOMOGENEOUS_VAR = prove
 (`!(r:A ring) (w:V->num) i.
        abc_is_weighted_homogeneous r w (poly_var r i) (w i)`,
  ASM_SMT_TAC[abc_is_weighted_homogeneous; poly_var; ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_VAR]);;

let ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL = prove
 (`!(r:A ring) (w:V->num) d a.
        abc_is_weighted_homogeneous r w (tr_mv_polynomial_monomial r d a)
                                    (abc_homogeneous_weight w d)`,
  ASM_SMT_TAC[abc_is_weighted_homogeneous; tr_mv_polynomial_monomial]);;

let ABC_IS_WEIGHTED_HOMOGENEOUS_ADD = prove
 (`!(r:A ring) (w:V->num) p q m.
        abc_is_weighted_homogeneous r w p m /\
        abc_is_weighted_homogeneous r w q m
        ==> abc_is_weighted_homogeneous r w (poly_add r p q) m`,
  ASM_SMT_TAC[abc_is_weighted_homogeneous; poly_add; RING_ADD_LZERO; RING_0]);;

let ABC_HOMOGENEOUS_POLY_SUPPORT = prove
 (`!(r:A ring) (s:V->bool) p d.
        p IN ring_carrier(poly_ring r s) /\ ~(p d = ring_0 r)
        ==> FINITE(monomial_vars d) /\ monomial_vars d SUBSET s`,
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; monomial] THEN MESON_TAC[]);;

let ABC_IS_WEIGHTED_HOMOGENEOUS_MUL = prove
 (`!(r:A ring) (s:V->bool) (w:V->num) p q m n.
        p IN ring_carrier(poly_ring r s) /\
        q IN ring_carrier(poly_ring r s) /\
        abc_is_weighted_homogeneous r w p m /\
        abc_is_weighted_homogeneous r w q n
        ==> abc_is_weighted_homogeneous r w (poly_mul r p q) (m + n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[abc_is_weighted_homogeneous; poly_mul] THEN
  X_GEN_TAC `d:V->num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; RING_MUL_LZERO; RING_MUL_RZERO;
    ABC_HOMOGENEOUS_POLY_SUPPORT; ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_MUL;
      abc_is_weighted_homogeneous]);;

let ABC_IS_WEIGHTED_HOMOGENEOUS_POW = prove
 (`!(r:A ring) (s:V->bool) (w:V->num) p m k.
        p IN ring_carrier(poly_ring r s) /\
        abc_is_weighted_homogeneous r w p m
        ==> abc_is_weighted_homogeneous r w (ring_pow (poly_ring r s) p k)
                                        (k * m)`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[ring_pow; MULT_CLAUSES; POLY_RING_CLAUSES; poly_1;
    ABC_IS_WEIGHTED_HOMOGENEOUS_CONST; ABC_IS_WEIGHTED_HOMOGENEOUS_MUL; RING_POW]);;

let ABC_IS_WEIGHTED_HOMOGENEOUS_SUM = prove
 (`!(r:A ring) (s:V->bool) (w:V->num) (f:K->(V->num)->A) (I:K->bool) m.
        (!i. i IN I
             ==> f i IN ring_carrier(poly_ring r s) /\
                 abc_is_weighted_homogeneous r w (f i) m)
        ==> abc_is_weighted_homogeneous r w (ring_sum (poly_ring r s) I f) m`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:V->bool`; `w:V->num`;
                       `f:K->(V->num)->A`; `kk:K->bool`; `m:num`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`;
                 `\q. abc_is_weighted_homogeneous (r:A ring) (w:V->num) q m`;
                 `f:K->(V->num)->A`; `kk:K->bool`] RING_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[POLY_RING_CLAUSES; ABC_IS_WEIGHTED_HOMOGENEOUS_ZERO;
               ABC_IS_WEIGHTED_HOMOGENEOUS_ADD]);;

let ABC_HOMOGENEOUS_PRODUCT_LEMMA = prove
 (`!(r:A ring) (s:V->bool) (w:V->num) (f:K->(V->num)->A) (m:K->num) kk.
        FINITE kk
        ==> (!i. i IN kk
                 ==> f i IN ring_carrier(poly_ring r s) /\
                     abc_is_weighted_homogeneous r w (f i) (m i))
            ==> abc_is_weighted_homogeneous r w
                  (ring_product (poly_ring r s) kk f) (nsum kk m)`,
  REPLICATE_TAC 5 GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; poly_1; ABC_IS_WEIGHTED_HOMOGENEOUS_CONST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `t:K->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[POLY_RING_CLAUSES; ABC_IS_WEIGHTED_HOMOGENEOUS_MUL;
    RING_PRODUCT]);;

let ABC_IS_WEIGHTED_HOMOGENEOUS_PRODUCT = prove
 (`!(r:A ring) (s:V->bool) (w:V->num) (f:K->(V->num)->A) (I:K->bool) m.
        FINITE I /\
        (!i. i IN I
             ==> f i IN ring_carrier(poly_ring r s) /\
                 abc_is_weighted_homogeneous r w (f i) (m i))
        ==> abc_is_weighted_homogeneous r w (ring_product (poly_ring r s) I f)
                                        (nsum I m)`,
  SMT_TAC[ABC_HOMOGENEOUS_PRODUCT_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* The induction principle and the closure properties.                       *)
(* ------------------------------------------------------------------------- *)

let ABC_HOMOGENEOUS_MONOMIAL_DIV_EQ = prove
 (`!(d:V->num) m i.
        ~(d i = 0)
        ==> ((~(m i = 0) /\
              monomial_div d (monomial_var i) = monomial_div m (monomial_var i)) <=>
             d = m)`,
  ASM_SMT_TAC[FUN_EQ_THM; monomial_div; monomial_var]);;

let ABC_HOMOGENEOUS_MONOMIAL_MUL_VAR = prove
 (`!(r:A ring) (d:V->num) a i.
        ~(d i = 0) /\ FINITE(monomial_vars d) /\ a IN ring_carrier r
        ==> poly_mul r (tr_mv_polynomial_monomial r
                          (monomial_div d (monomial_var i)) a)
                       (poly_var r i) =
            tr_mv_polynomial_monomial r d a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_monomial (r:A ring) (monomial_div (d:V->num) (monomial_var (i:V))) (a:A) IN
    ring_carrier(poly_ring r (:V))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING THEN
    ASM_REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `monomial_vars(d:V->num)` THEN ASM_REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM;
      monomial_div] THEN ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_MUL_SYM o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
    REWRITE_TAC[RING_POLYNOMIAL_VAR] THEN
    UNDISCH_TAC `tr_mv_polynomial_monomial (r:A ring) (monomial_div (d:V->num) (monomial_var (i:V))) (a:A) IN
                 ring_carrier(poly_ring r (:V))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[FUN_EQ_THM; TR_MV_POLYNOMIAL_COEFF_X_MUL_APPLY; TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY;
    ABC_HOMOGENEOUS_MONOMIAL_DIV_EQ]);;

let ABC_HOMOGENEOUS_MONOMIAL_INDUCT = prove
 (`!(s:V->bool) (P:(V->num)->bool).
        P monomial_1 /\
        (!d i. FINITE(monomial_vars d) /\ monomial_vars d SUBSET s /\
               i IN s /\ P d
               ==> P (monomial_mul d (monomial_var i)))
        ==> !d. FINITE(monomial_vars d) /\ monomial_vars d SUBSET s ==> P d`,
  ASM_SMT_TAC[monomial; MONOMIAL_INDUCT; MONOMIAL_MUL_SYM]);;

let ABC_HOMOGENEOUS_INDUCTION_MONOMIAL = prove
 (`!(r:A ring) (s:V->bool) (w:V->num) (P:num->((V->num)->A)->bool).
        (!a. a IN ring_carrier r ==> P 0 (poly_const r a)) /\
        (!n p i. p IN ring_carrier(poly_ring r s) /\ i IN s /\
                 abc_is_weighted_homogeneous r w p n /\ P n p
                 ==> P (n + w i) (poly_mul r p (poly_var r i)))
        ==> !k d a. nsum (monomial_vars d) d = k /\
                    FINITE(monomial_vars d) /\ monomial_vars d SUBSET s /\
                    a IN ring_carrier r
                    ==> P (abc_homogeneous_weight w d)
                          (tr_mv_polynomial_monomial r d a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d. FINITE(monomial_vars d) /\ monomial_vars d SUBSET s
        ==> !a. a IN ring_carrier r
                ==> (P:num->((V->num)->A)->bool)
                      (abc_homogeneous_weight (w:V->num) d)
                      (tr_mv_polynomial_monomial r d a)`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC ABC_HOMOGENEOUS_MONOMIAL_INDUCT THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_1; tr_mv_polynomial_monomial;
     poly_const];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_MUL; MONOMIAL_VARS_VAR;
               FINITE_SING; ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_VAR] THEN
  MP_TAC(ISPECL [`r:A ring`; `monomial_mul (d:V->num) (monomial_var i)`;
                 `a:A`; `i:V`] ABC_HOMOGENEOUS_MONOMIAL_MUL_VAR) THEN
  SUBGOAL_THEN
   `monomial_div (monomial_mul (d:V->num) (monomial_var i)) (monomial_var i) =
    d`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; monomial_div; monomial_mul; ADD_SUB]; ALL_TAC] THEN
  ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_VARS_VAR; FINITE_SING; monomial_mul;
    monomial_var; ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING]);;

let ABC_HOMOGENEOUS_POLY_AS_SUM = prove
 (`!(r:A ring) (s:V->bool) f.
        f IN ring_carrier(poly_ring r s)
        ==> f = ring_sum (poly_ring r s) {d | ~(f d = ring_0 r)}
                  (\d. tr_mv_polynomial_monomial r d (f d))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; ABC_HOMOGENEOUS_POLY_SUPPORT;
      POLY_MONOMIALS_FINITE; POLY_MONOMIAL_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY; POLY_MONOMIAL_IN_CARRIER; RING_SUM_DELTA;
    IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let ABC_HOMOGENEOUS_INDUCTION_ON_C_ADD_X = prove
 (`!(r:A ring) (s:V->bool) (w:V->num) (P:num->((V->num)->A)->bool).
        (!n. P n (poly_0 r)) /\
        (!a. a IN ring_carrier r ==> P 0 (poly_const r a)) /\
        (!n p q. p IN ring_carrier(poly_ring r s) /\
                 q IN ring_carrier(poly_ring r s) /\
                 abc_is_weighted_homogeneous r w p n /\
                 abc_is_weighted_homogeneous r w q n /\
                 P n p /\ P n q
                 ==> P n (poly_add r p q)) /\
        (!n p i. p IN ring_carrier(poly_ring r s) /\ i IN s /\
                 abc_is_weighted_homogeneous r w p n /\ P n p
                 ==> P (n + w i) (poly_mul r p (poly_var r i)))
        ==> !m f. f IN ring_carrier(poly_ring r s) /\
                  abc_is_weighted_homogeneous r w f m
                  ==> P m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_HOMOGENEOUS_INDUCTION_MONOMIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABC_HOMOGENEOUS_POLY_AS_SUM) THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET {d | ~((f:(V->num)->A) d = ring_0 r)}
            ==> (P:num->((V->num)->A)->bool) m
                  (ring_sum (poly_ring r s) t
                     (\d. tr_mv_polynomial_monomial r d (f d)))`
   (fun th -> ASM_SMT_TAC[th; POLY_MONOMIALS_FINITE]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; POLY_RING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INSERT_SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING;
    abc_is_weighted_homogeneous; RING_SUM; ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL;
    ABC_IS_WEIGHTED_HOMOGENEOUS_SUM; ABC_HOMOGENEOUS_POLY_SUPPORT; POLY_MONOMIAL_IN_CARRIER]);;

let ABC_HOMOGENEOUS_SMUL = prove
 (`!(r:A ring) (s:V->bool) (w:V->num) f m a.
        f IN ring_carrier(poly_ring r s) /\
        abc_is_weighted_homogeneous r w f m /\ a IN ring_carrier r
        ==> abc_is_weighted_homogeneous r w
              (poly_mul r (poly_const r a) f) m`,
  ASM_SMT_TAC[abc_is_weighted_homogeneous; TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; RING_MUL_RZERO]);;

let ABC_HOMOGENEOUS_AEVAL = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (s:V->bool) (t:W->bool)
    (w:V->num) (v:W->num) f m (g:V->(W->num)->B).
        ring_homomorphism(r,r') h /\
        f IN ring_carrier(poly_ring r s) /\
        abc_is_weighted_homogeneous r w f m /\
        (!i. i IN s
             ==> g i IN ring_carrier(poly_ring r' t) /\
                 abc_is_weighted_homogeneous r' v (g i) (w i))
        ==> abc_is_weighted_homogeneous r' v
              (poly_extend (r,poly_ring r' t) (\a. poly_const r' (h a)) g f)
              m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_extend] THEN
  MATCH_MP_TAC ABC_IS_WEIGHTED_HOMOGENEOUS_SUM THEN
  X_GEN_TAC `d:V->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:(V->num)->A) d IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
    SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; POLY_CONST; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (poly_ring (r':B ring) (t:W->bool)) = poly_mul r'`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `m = 0 + nsum (monomial_vars d) (\i:V. d i * w i)` SUBST1_TAC THENL
   [ASM_SMT_TAC[abc_is_weighted_homogeneous; abc_homogeneous_weight];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_IS_WEIGHTED_HOMOGENEOUS_MUL THEN EXISTS_TAC `t:W->bool` THEN
  ASM_SMT_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_CONST; RING_PRODUCT;
    ABC_IS_WEIGHTED_HOMOGENEOUS_PRODUCT; RING_POW; ABC_IS_WEIGHTED_HOMOGENEOUS_POW; POLY_CONST;
      RING_HOMOMORPHISM_IN_CARRIER; ABC_HOMOGENEOUS_POLY_SUPPORT]);;

let ABC_HOMOGENEOUS_BIND1 = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool)
    (w:V->num) (v:W->num) f m (g:V->(W->num)->A).
        f IN ring_carrier(poly_ring r s) /\
        abc_is_weighted_homogeneous r w f m /\
        (!i. i IN s
             ==> g i IN ring_carrier(poly_ring r t) /\
                 abc_is_weighted_homogeneous r v (g i) (w i))
        ==> abc_is_weighted_homogeneous r v
              (poly_extend (r,poly_ring r t) (poly_const r) g f) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `I:A->A`; `s:V->bool`; `t:W->bool`;
                 `w:V->num`; `v:W->num`; `f:(V->num)->A`; `m:num`;
                 `g:V->(W->num)->A`] ABC_HOMOGENEOUS_AEVAL) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM; ETA_AX]);;

let ABC_HOMOGENEOUS_RENAME = prove
 (`!(r:A ring) (s:V->bool) (w:V->num) (v:W->num) f m (g:V->W).
        f IN ring_carrier(poly_ring r s) /\
        abc_is_weighted_homogeneous r w f m /\
        (!i. i IN s ==> v (g i) = w i)
        ==> abc_is_weighted_homogeneous r v (tr_mv_polynomial_rename r g f) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_rename] THEN
  MATCH_MP_TAC ABC_HOMOGENEOUS_BIND1 THEN
  MAP_EVERY EXISTS_TAC [`s:V->bool`; `w:V->num`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:V` THEN DISCH_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
              RING_POLYNOMIAL_VAR] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP (ASSUME `(i:V) IN s`)) THEN
  REWRITE_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_VAR]);;

let ABC_HOMOGENEOUS_MAP = prove
 (`!(r:A ring) (r':B ring) (w:V->num) f m (g:A->B).
        abc_is_weighted_homogeneous r w f m /\ ring_homomorphism(r,r') g
        ==> abc_is_weighted_homogeneous r' w (g o f) m`,
  ASM_SMT_TAC[abc_is_weighted_homogeneous; o_THM; RING_HOMOMORPHISM_0]);;

let ABC_HOMOGENEOUS_ADDITIVE = prove
 (`!ff:num->num.
        (!a b. ff(a + b) = ff a + ff b)
        ==> ff 0 = 0 /\ (!k x. ff(k * x) = k * ff x) /\
            (!s (g:K->num). FINITE s ==> ff(nsum s g) = nsum s (\i. ff(g i)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ff:num->num) 0 = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
    REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[NSUM_CLAUSES]]);;

let ABC_HOMOGENEOUS_REWEIGHT = prove
 (`!(r:A ring) (s:V->bool) (w:V->num) (w':V->num) f m (phi:num->num).
        f IN ring_carrier(poly_ring r s) /\
        abc_is_weighted_homogeneous r w f m /\
        (!a b. phi(a + b) = phi a + phi b) /\
        (!i. w' i = phi(w i))
        ==> abc_is_weighted_homogeneous r w' f (phi m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (INST_TYPE [`:V`,`:K`]
    ABC_HOMOGENEOUS_ADDITIVE)) THEN
  UNDISCH_TAC `abc_is_weighted_homogeneous (r:A ring) (w:V->num) f m` THEN
  REWRITE_TAC[abc_is_weighted_homogeneous] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `d:V->num` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ABC_HOMOGENEOUS_POLY_SUPPORT; abc_homogeneous_weight]);;

let ABC_HOMOGENEOUS_SUB = prove
 (`!(r:A ring) (w:V->num) p q m.
        abc_is_weighted_homogeneous r w p m /\
        abc_is_weighted_homogeneous r w q m
        ==> abc_is_weighted_homogeneous r w (poly_sub r p q) m`,
  ASM_SMT_TAC[abc_is_weighted_homogeneous; poly_sub; RING_SUB_REFL; RING_0]);;
