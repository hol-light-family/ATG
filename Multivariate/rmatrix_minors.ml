(* ========================================================================= *)
(* The determinant of a block triangular matrix over the complex numbers,    *)
(* with rows and columns indexed by a finite set.                            *)
(*                                                                           *)
(* The principal minor of a matrix x on a subset u of the index set s is     *)
(* ring_det complex_ring u x: the determinant reads only the entries x i j   *)
(* with i and j in u, so no submatrix has to be formed.                      *)
(*                                                                           *)
(*   RING_DET_COMPLEX_BLOCK_TRIANGULAR                                       *)
(*                                    the determinant over s is the product  *)
(*                                    of those over u and s DIFF u if one of *)
(*                                    the two off-diagonal blocks vanishes   *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 18 theorems of this file is kept.    *)

needs "Multivariate/rmatrix_spectral.ml";;

prioritize_int();; prioritize_num();; prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Block triangular matrices.                                                *)
(* ------------------------------------------------------------------------- *)

let RING_DET_COMPLEX_BLOCK_TRIANGULAR = prove
 (`!(s:K->bool) u f.
        FINITE s /\ u SUBSET s /\
        ((!i j. i IN u /\ j IN s DIFF u ==> f i j = Cx(&0)) \/
         (!i j. i IN s DIFF u /\ j IN u ==> f i j = Cx(&0)))
        ==> ring_det complex_ring s f =
            ring_det complex_ring u f * ring_det complex_ring (s DIFF u) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    DISJ_CASES_TAC)) THENL
   [MP_TAC(ISPECL [`complex_ring`; `u:K->bool`; `s DIFF u:K->bool`;
                   `f:K->K->complex`] RING_DET_BLOCK_TRIANGULAR);
    MP_TAC(ISPECL [`complex_ring`; `s DIFF u:K->bool`; `u:K->bool`;
                   `f:K->K->complex`] RING_DET_BLOCK_TRIANGULAR)] THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; FINITE_DIFF;
               SET_RULE `(u:K->bool) SUBSET s ==> u UNION (s DIFF u) = s`;
               SET_RULE `(u:K->bool) SUBSET s ==> (s DIFF u) UNION u = s`;
               SET_RULE `DISJOINT (u:K->bool) (s DIFF u) /\
                         DISJOINT (s DIFF u) u`] THEN
  ASM_SMT_TAC[FINITE_SUBSET; COMPLEX_MUL_SYM]);;
