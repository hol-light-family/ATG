(* ========================================================================= *)
(* The Kronecker product of two matrices.                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Matrices as in Tensor/tr_shared_rank.ml (which this file needs). The    *)
(*   Kronecker product is the constant                                       *)
(*   tr_matrix_kronecker r s1 t1 s2 t2 a b, for a over s1, t1 and b over     *)
(*   s2, t2, with rows indexed by s1 CROSS s2 and columns by t1 CROSS t2,    *)
(*   entry ring_mul r (a i j) (b k l) at the pair of (i,k) and (j,l). Like   *)
(*   the operations of Library/rmatrix.ml it is RESTRICTION-ed to its index  *)
(*   sets, so it lies in rmatrix r (s1 CROSS s2) (t1 CROSS t2).              *)
(* - Basic theorems on the Kronecker product for its users:                  *)
(*   TR_MATRIX_KRONECKER_COMPONENT, TR_MATRIX_KRONECKER_IN_RMATRIX,          *)
(*   TR_MATRIX_KRONECKER_MUL (the mixed product rule) and                    *)
(*   TR_MATRIX_KRONECKER_ONE (of two identity matrices).                     *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/tr_shared_rank.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Kronecker product.                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_matrix_kronecker = new_definition
 `tr_matrix_kronecker (r:A ring) (s1:K1->bool) (t1:L1->bool)
                      (s2:K2->bool) (t2:L2->bool)
                      (a:K1->L1->A) (b:K2->L2->A) =
        RESTRICTION (s1 CROSS s2) (\x. RESTRICTION (t1 CROSS t2)
          (\y. ring_mul r (a (FST x) (FST y)) (b (SND x) (SND y))))`;;

let TR_MATRIX_KRONECKER_COMPONENT = prove
 (`!(r:A ring) (s1:K1->bool) (t1:L1->bool) (s2:K2->bool) (t2:L2->bool)
    (a:K1->L1->A) (b:K2->L2->A) i j k l.
        i IN s1 /\ k IN s2 /\ j IN t1 /\ l IN t2
        ==> tr_matrix_kronecker r s1 t1 s2 t2 a b (i,k) (j,l) =
            ring_mul r (a i j) (b k l)`,
  SIMP_TAC[tr_matrix_kronecker; RESTRICTION; IN_CROSS]);;

let TR_MATRIX_KRONECKER_IN_RMATRIX = prove
 (`!(r:A ring) (s1:K1->bool) (t1:L1->bool) (s2:K2->bool) (t2:L2->bool)
    (a:K1->L1->A) (b:K2->L2->A).
        (!i j. i IN s1 /\ j IN t1 ==> a i j IN ring_carrier r) /\
        (!i j. i IN s2 /\ j IN t2 ==> b i j IN ring_carrier r)
        ==> tr_matrix_kronecker r s1 t1 s2 t2 a b IN
            rmatrix r (s1 CROSS s2) (t1 CROSS t2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_matrix_kronecker; RMATRIX_RESTRICTION] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN ASM_SIMP_TAC[RING_MUL]);;

let TR_MATRIX_KRONECKER_MUL = prove
 (`!(r:A ring) (s1:K1->bool) (t1:L1->bool) (u1:M1->bool)
    (s2:K2->bool) (t2:L2->bool) (u2:M2->bool)
    (a:K1->L1->A) (b:K2->L2->A) (c:L1->M1->A) (d:L2->M2->A).
        FINITE t1 /\ FINITE t2 /\
        a IN rmatrix r s1 t1 /\ b IN rmatrix r s2 t2 /\
        c IN rmatrix r t1 u1 /\ d IN rmatrix r t2 u2
        ==> rmatrix_mul r (s1 CROSS s2) (t1 CROSS t2) (u1 CROSS u2)
              (tr_matrix_kronecker r s1 t1 s2 t2 a b)
              (tr_matrix_kronecker r t1 u1 t2 u2 c d) =
            tr_matrix_kronecker r s1 u1 s2 u2
              (rmatrix_mul r s1 t1 u1 a c) (rmatrix_mul r s2 t2 u2 b d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i j. i IN s1 /\ j IN t1 ==> (a:K1->L1->A) i j IN ring_carrier r) /\
    (!i j. i IN s2 /\ j IN t2 ==> (b:K2->L2->A) i j IN ring_carrier r) /\
    (!i j. i IN t1 /\ j IN u1 ==> (c:L1->M1->A) i j IN ring_carrier r) /\
    (!i j. i IN t2 /\ j IN u2 ==> (d:L2->M2->A) i j IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_RMATRIX]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `(s1:K1->bool) CROSS (s2:K2->bool)`;
    `(u1:M1->bool) CROSS (u2:M2->bool)`] THEN
  REWRITE_TAC[RMATRIX_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_MATRIX_KRONECKER_IN_RMATRIX THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_ENTRY THENL
     [MAP_EVERY EXISTS_TAC [`s1:K1->bool`; `u1:M1->bool`];
      MAP_EVERY EXISTS_TAC [`s2:K2->bool`; `u2:M2->bool`]] THEN
    ASM_REWRITE_TAC[RMATRIX_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i1:K1`; `i2:K2`; `j1:M1`; `j2:M2`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_MATRIX_KRONECKER_COMPONENT; rmatrix_mul;
               RMATRIX_RESTRICTION_COMPONENT; IN_CROSS] THEN
  ASM_SIMP_TAC[RING_SUM_MUL_SUMS; RING_MUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUM_PRODUCT o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM CROSS] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`k1:L1`; `k2:L2`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_MATRIX_KRONECKER_COMPONENT] THEN
  RING_TAC THEN ASM_SIMP_TAC[]);;

let TR_MATRIX_KRONECKER_ONE = prove
 (`!(r:A ring) (s1:K1->bool) (s2:K2->bool).
        tr_matrix_kronecker r s1 s1 s2 s2 (rmatrix_1 r s1) (rmatrix_1 r s2) =
        rmatrix_1 r (s1 CROSS s2)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [tr_matrix_kronecker] THEN
  GEN_REWRITE_TAC RAND_CONV [rmatrix_1] THEN
  REWRITE_TAC[RMATRIX_RESTRICTION_EQ] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`i1:K1`; `i2:K2`; `j1:K1`; `j2:K2`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rmatrix_1; RMATRIX_RESTRICTION_COMPONENT] THEN
  ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1]);;
