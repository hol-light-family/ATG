(* ========================================================================= *)
(* Joining one exponent vector from each of finitely many blocks into an     *)
(* exponent vector on the product variables (abc_decoder_join_add_equiv),    *)
(* with the weights of joined vectors and the coefficients of products of    *)
(* polynomials renamed into the blocks.                                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Exponent vectors are functions m:V->num of finite support               *)
(*   (monomial_vars m); the weights are real. The blocks are a FINITE set    *)
(*   u:I->bool; exponent vectors on the product variables are functions      *)
(*   I#V->num.                                                               *)
(* - abc_decoder_join_add_equiv u f is the function with value f i x at      *)
(*   (i,x) for i IN u and 0 outside u x V. In the other direction, the part  *)
(*   of f in the block i is the function of x with value f(i,x), written     *)
(*   explicitly (no constant).                                               *)
(* - The weight is abc_witt_weight of ABC/abc_witt_weight.ml. Renaming into  *)
(*   the block i is tr_mv_polynomial_rename r (\x. (i,x)) of                 *)
(*   Tensor/tr_shared_mv_polynomial_sum.ml (into the polynomials over all of *)
(*   I#V) and the monomial with exponent vector m and coefficient a is       *)
(*   tr_mv_polynomial_monomial r m a. Polynomials are as in                  *)
(*   ABC/abc_witt_weight.ml: functions with ring_polynomial r f.             *)
(* - The typing is explicit: supports of exponent vectors are finite (and,   *)
(*   for ABC_DECODER_WEIGHT_EQ_SUM_CURRY, inside u x V), the coefficients    *)
(*   a i are in the carrier and the f i are polynomials.                     *)
(* Priority: num (exponents).                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
needs "Tensor/tr_shared_mv_polynomial_sum.ml";;
needs "ABC/abc_witt_weight.ml";;
needs "ABC/abc_witt_weights_support.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Joining exponent vectors.                                                 *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_join_add_equiv = new_definition
 `abc_decoder_join_add_equiv (u:I->bool) (f:I->V->num) =
        \x:I#V. if FST x IN u then f (FST x) (SND x) else 0`;;

let ABC_DECODER_JOIN_ADD_EQUIV_APPLY = prove
 (`!(u:I->bool) (f:I->V->num) i x.
        abc_decoder_join_add_equiv u f (i,x) = if i IN u then f i x else 0`,
  REWRITE_TAC[abc_decoder_join_add_equiv]);;

let ABC_DECODER_CURRY_JOIN_ADD_EQUIV = prove
 (`!(u:I->bool) (f:I->V->num) i.
        i IN u ==> (\x. abc_decoder_join_add_equiv u f (i,x)) = f i`,
  SIMP_TAC[abc_decoder_join_add_equiv; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Weights of joined vectors.                                                *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_WEIGHT_EQ_SUM_CURRY = prove
 (`!(u:I->bool) (w:I#V->real) (f:I#V->num).
        FINITE u /\ FINITE(monomial_vars f) /\
        (!i x. ~(i IN u) ==> f(i,x) = 0)
        ==> abc_witt_weight w f =
            sum u (\i. abc_witt_weight (\x. w(i,x)) (\x. f(i,x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:I#V->real`; `f:I#V->num`;
    `(u:I->bool) CROSS IMAGE SND (monomial_vars (f:I#V->num))`]
    ABC_WITT_WEIGHT_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `x:V`] THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(i:I,x:V) IN monomial_vars f` THEN
      REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      EXISTS_TAC `(i:I,x:V)` THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!i. abc_witt_weight (\x. (w:I#V->real)(i,x)) (\x. (f:I#V->num)(i,x)) =
        sum (IMAGE SND (monomial_vars f)) (\x. &(f(i,x)) * w(i,x))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MATCH_MP_TAC ABC_WITT_WEIGHT_SUPERSET THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_SUM_PRODUCT; FINITE_IMAGE; CROSS] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let ABC_DECODER_WEIGHT_JOIN_ADD_EQUIV = prove
 (`!(u:I->bool) (w:I#V->real) (f:I->V->num).
        FINITE u /\ (!i. i IN u ==> FINITE(monomial_vars (f i)))
        ==> abc_witt_weight w (abc_decoder_join_add_equiv u f) =
            sum u (\i. abc_witt_weight (\x. w(i,x)) (f i))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_WEIGHT_EQ_SUM_CURRY o lhand
      o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABC_DECODER_JOIN_ADD_EQUIV_APPLY] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS {{i} CROSS monomial_vars ((f:I->V->num) i) | i IN u}`
        THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FORALL_IN_GSPEC; SIMPLE_IMAGE; FINITE_IMAGE;
        FINITE_CROSS; FINITE_SING];
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; monomial_vars; IN_ELIM_THM;
                  UNIONS_GSPEC; IN_CROSS; IN_SING;
                  ABC_DECODER_JOIN_ADD_EQUIV_APPLY] THEN
      MESON_TAC[]];
    ASM_SMT_TAC[SUM_EQ; ABC_DECODER_CURRY_JOIN_ADD_EQUIV]]);;

(* ------------------------------------------------------------------------- *)
(* Products of polynomials renamed into the blocks.                          *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_BLOCK_MUL_BLOCK = prove
 (`!(r:A ring) (i:I) (f:(X->num)->A) (Q:(I#X->num)->A) m.
        ring_polynomial r f /\ ring_polynomial r Q /\
        (!m2. ~(Q m2 = ring_0 r) ==> !x. m2(i,x) = 0)
        ==> poly_mul r (tr_mv_polynomial_rename r (\x. (i,x)) f) Q m =
            ring_mul r (f (\x. m(i,x)))
                       (Q (\z. if FST z = i then 0 else m z))`,
  REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN
   `!n. tr_mv_polynomial_rename r (\x:X. (i:I,x)) f n =
        if !z. ~(FST z = i) ==> n z = 0 then (f:(X->num)->A) (\x. n(i,x))
        else ring_0 r`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_RENAME_INJ_APPLY; PAIR_EQ; POLY_RING_CLAUSES;
      IN_ELIM_THM; SUBSET_UNIV] THEN
  MATCH_MP_TAC(MESON[] `(p <=> q) ==> (if p then a else b:A) = (if q then a
      else b)`) THEN
  REWRITE_TAC[IN_IMAGE; IN_UNIV; FORALL_PAIR_THM; PAIR_EQ] THEN
  MESON_TAC[];
    REWRITE_TAC[poly_mul] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\(m1,m2). ring_mul r
        (tr_mv_polynomial_rename r (\x:X. (i:I,x)) f m1) ((Q:(I#X->num)->A)
            m2)`;
    `{((\z. if FST z = i then (m:I#X->num) z else 0),
       (\z:I#X. if FST z = i then 0 else m z))}`;
    `{m1,m2 | monomial_mul m1 m2 = (m:I#X->num)}`] RING_SUM_SUPERSET) THEN
    (ANTS_TAC THENL
     [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_SING; IN_ELIM_PAIR_THM; FORALL_PAIR_THM] THEN
      REWRITE_TAC[PAIR_EQ; monomial_mul; FUN_EQ_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_SING; IN_ELIM_PAIR_THM; PAIR_EQ] THEN
    ASM_SMT_TAC[monomial_mul; ring_polynomial; ring_powerseries;
      RING_MUL_RZERO; RING_0; RING_MUL_LZERO];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[RING_SUM_SING] THEN
  ASM_SMT_TAC[RING_MUL; ring_polynomial; ring_powerseries]])]));;

let ABC_DECODER_BLOCK_RENAME_POLY = prove
 (`!(r:A ring) (i:I) (f:(X->num)->A).
        ring_polynomial r f
        ==> ring_polynomial r (tr_mv_polynomial_rename r (\x. (i,x)) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_rename r (\x:X. (i:I,x)) f IN
    ring_carrier(poly_ring (r:A ring) (:I#X))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (:X)` THEN
    ASM_REWRITE_TAC[TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM; POLY_RING_CLAUSES;
      IN_ELIM_THM; SUBSET_UNIV];
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]]);;

let ABC_DECODER_BLOCK_PROD_RENAME_APPLY = prove
 (`!(r:A ring) (u:I->bool) (f:I->(X->num)->A).
        FINITE u /\ (!i. i IN u ==> ring_polynomial r (f i))
        ==> !m. ring_product (poly_ring r (:I#X)) u
                  (\i. tr_mv_polynomial_rename r (\x. (i,x)) (f i)) m =
                if !j x. ~(j IN u) ==> m(j,x) = 0
                then ring_product r u (\i. f i (\x. m(i,x)))
                else ring_0 r`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
  [REWRITE_TAC[RING_PRODUCT_CLAUSES; NOT_IN_EMPTY; POLY_RING_CLAUSES;
                TR_MV_POLYNOMIAL_COEFF_ONE_APPLY; monomial_1] THEN
   ASM_SMT_TAC[FORALL_PAIR_THM];
   MAP_EVERY X_GEN_TAC [`i:I`; `u:I->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `f:I->(X->num)->A` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  STRIP_TAC THEN X_GEN_TAC `m:I#X->num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:I->(X->num)->A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_rename r (\x:X. (i:I,x)) (f i) IN
    ring_carrier(poly_ring (r:A ring) (:I#X))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
       ABC_DECODER_BLOCK_RENAME_POLY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (f:I->(X->num)->A) i n IN ring_carrier r` ASSUME_TAC
  THENL [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
   W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_BLOCK_MUL_BLOCK o lhand o
       snd) THEN
   (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`poly_ring (r:A ring) (:I#X)`; `u:I->bool`;
        `\i. tr_mv_polynomial_rename (r:A ring) (\x:X. (i:I,x)) (f i)`]
        RING_PRODUCT) THEN
      SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
      ASM_SMT_TAC[]];
     DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN
   `(!j. ~(j IN u) ==> (!x. (if j = i then 0 else (m:I#X->num)(j,x)) = 0)) <=>
    (!j. ~(j IN i INSERT u) ==> (!x. m(j,x) = 0))`
  SUBST1_TAC THENL [REWRITE_TAC[IN_INSERT] THEN MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC RING_MUL_RZERO THEN ASM_REWRITE_TAC[]]])]);;

let ABC_DECODER_PROD_RENAME_MONOMIAL = prove
 (`!(r:A ring) (u:I->bool) (d:I->V->num) (a:I->A).
        FINITE u /\
        (!i. i IN u ==> FINITE(monomial_vars (d i)) /\ a i IN ring_carrier r)
        ==> ring_product (poly_ring r (:I#V)) u
              (\i. tr_mv_polynomial_rename r (\x. (i,x))
                     (tr_mv_polynomial_monomial r (d i) (a i))) =
            tr_mv_polynomial_monomial r (abc_decoder_join_add_equiv u d)
              (ring_product r u a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `m:I#V->num` THEN
  MP_TAC(ISPECL [`r:A ring`; `u:I->bool`;
    `\i. tr_mv_polynomial_monomial (r:A ring) ((d:I->V->num) i) (a i)`]
    ABC_DECODER_BLOCK_PROD_RENAME_APPLY) THEN
  (ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(:V)`; `(d:I->V->num) i`; `(a:I->A) i`]
      TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING) THEN
    ASM_SIMP_TAC[SUBSET_UNIV; POLY_RING_CLAUSES; IN_ELIM_THM];
    DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th]) THEN
  REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY] THEN
    (ASM_CASES_TAC `abc_decoder_join_add_equiv u (d:I->V->num) = m` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_SMT_TAC[ABC_DECODER_JOIN_ADD_EQUIV_APPLY; RING_PRODUCT_EQ];
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_PRODUCT_ZERO THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(abc_decoder_join_add_equiv u (d:I->V->num) = m)` THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; ABC_DECODER_JOIN_ADD_EQUIV_APPLY;
              NOT_FORALL_THM] THEN
  ASM_SMT_TAC[]])]));;

let ABC_DECODER_COEFF_PROD_RENAME = prove
 (`!(r:A ring) (u:I->bool) (f:I->(V->num)->A) (d:I->V->num).
        FINITE u /\
        (!i. i IN u ==> ring_polynomial r (f i) /\
                        FINITE(monomial_vars (d i)))
        ==> ring_product (poly_ring r (:I#V)) u
              (\i. tr_mv_polynomial_rename r (\x. (i,x)) (f i))
              (abc_decoder_join_add_equiv u d) =
            ring_product r u (\i. f i (d i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `u:I->bool`; `f:I->(V->num)->A`]
    ABC_DECODER_BLOCK_PROD_RENAME_APPLY) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SIMP_TAC[ABC_DECODER_JOIN_ADD_EQUIV_APPLY] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN ASM_REWRITE_TAC[ETA_AX]);;
