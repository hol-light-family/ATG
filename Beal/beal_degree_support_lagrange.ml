(* ========================================================================= *)
(* Support file of Beal/beal_degree_interpolation.ml: one fact of Lagrange   *)
(* interpolation. For nodes v injective on a finite set s and a polynomial P *)
(* of degree less than the size #s of s, the coefficient of degree #s - 1 of *)
(* P is the sum over i in s of P(v i) divided by the product over the other  *)
(* j in s of (v i - v j). Here it is stated in the one instance that         *)
(* BEAL_DEG_EXTRACT1 uses: the nodes are the elements of a finite subset s   *)
(* of the field, P = X^m with m <= d and #s = d + 1, so that the coefficient *)
(* of degree d of P is 1 or 0.                                               *)
(*                                                                           *)
(*   BEAL_DEG_LAGRANGE_POW_SUM   sum over x in s of x^m / prod (x - y) =     *)
(*                               (if m = d then 1 else 0), CARD s = d + 1,   *)
(*                               m <= d                                      *)
(*                                                                           *)
(* Encoding: the field is k:A ring with field k; the set of the nodes is a   *)
(* set s:A->bool with FINITE s and s SUBSET ring_carrier k; the division is  *)
(* multiplication by ring_inv k.                                             *)
(* Proof: the coefficient form of Lagrange interpolation is                  *)
(* RING_SUM_LAGRANGE_COEFF (Library/ringtheory.ml, after                     *)
(* POLY_LAGRANGE_INTERPOLATION), for nodes x:num->A injective below m; the   *)
(* statement is its instance at the top coefficient j = d, where the         *)
(* coefficient of the product of the X - x s is 1                            *)
(* (BEAL_DEG_LAGRANGE_TOP_COEFF, from MONIC_POLY_PRODUCT and                 *)
(* POLY_DEG_PRODUCT_MONIC), after an enumeration of s (HAS_SIZE_INDEX,       *)
(* RING_SUM_IMAGE, RING_PRODUCT_IMAGE).                                      *)
(* The Lagrange basis over an index set, with TR_GRID_LAGRANGE_INTERP and    *)
(* TR_GRID_LAGRANGE_MUL_VEC_EVAL, is in                                      *)
(* Tensor/tr_shared_grid_vandermonde.ml; it is not needed here.              *)
(* Inputs: Library/ringtheory.ml (through the prelude).                      *)
(* Used in Beal/beal_degree_interpolation.ml (BEAL_DEG_EXTRACT1).            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* the top coefficient of the product of the X - x i, i < n, i distinct      *)
(* from t, is 1                                                              *)
let BEAL_DEG_LAGRANGE_TOP_COEFF = prove
 (`!(k:A ring) (x:num->A) n t.
        ~trivial_ring k /\ (!i. i < n ==> x i IN ring_carrier k) /\ t < n
        ==> coeff (n - 1)
              (ring_product (poly_ring k (:1)) ({i | i < n} DELETE t)
                 (\i. poly_sub k (poly_var k one) (poly_const k (x i)))) =
            ring_1 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\i:num. poly_sub k (poly_var k one) (poly_const k ((x:num->A) i))`;
    `{i:num | i < n} DELETE t`] MONIC_POLY_PRODUCT) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\i:num. poly_sub k (poly_var k one) (poly_const k ((x:num->A) i))`;
    `{i:num | i < n} DELETE t`] POLY_DEG_PRODUCT_MONIC) THEN
  REWRITE_TAC[FINITE_DELETE; FINITE_NUMSEG_LT; IN_DELETE; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
    MONIC_X_MINUS_A] THEN
  SUBGOAL_THEN
   `nsum ({i | i < n} DELETE t)
      (\i. poly_deg k
             (poly_sub k (poly_var k one) (poly_const k ((x:num->A) i)))) =
    n - 1`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `nsum ({i:num | i < n} DELETE t) (\i. 1)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[NSUM_EQ; POLY_DEG_X_MINUS_A];
      ASM_SIMP_TAC[NSUM_CONST; FINITE_DELETE; FINITE_NUMSEG_LT; MULT_CLAUSES;
        CARD_DELETE; IN_ELIM_THM; CARD_NUMSEG_LT]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[monic]);;

(* Lagrange interpolation: the top coefficient at the nodes s and for X^m *)
let BEAL_DEG_LAGRANGE_POW_SUM = prove
 (`!(k:A ring) s d m.
        field k /\ FINITE s /\ s SUBSET ring_carrier k /\
        CARD s = d + 1 /\ m <= d
        ==> ring_sum k s
              (\x. ring_mul k (ring_pow k x m)
                     (ring_inv k
                        (ring_product k (s DELETE x)
                           (\y. ring_sub k x y)))) =
            if m = d then ring_1 k else ring_0 k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_NONTRIVIAL_RING) THEN
  MP_TAC(ISPECL [`s:A->bool`; `d + 1`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!t. t < d + 1 ==> (x:num->A) t IN ring_carrier k) /\
    (!p q. p < d + 1 /\ q < d + 1 /\ x p = x q ==> p = q) /\
    s = IMAGE x {t | t < d + 1}`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:num->A`; `d + 1`; `m:num`; `d:num`]
    RING_SUM_LAGRANGE_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:num->A`; `d + 1`; `t:num`]
    BEAL_DEG_LAGRANGE_TOP_COEFF) THEN
  ASM_REWRITE_TAC[ADD_SUB] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `IMAGE (x:num->A) {t | t < d + 1} DELETE x t =
    IMAGE x ({i | i < d + 1} DELETE t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_DELETE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_PRODUCT_IMAGE; o_DEF; ring_div;
    RING_MUL_RID; RING_MUL; RING_POW; RING_INV; RING_PRODUCT]);;

type_invention_error := false;;
