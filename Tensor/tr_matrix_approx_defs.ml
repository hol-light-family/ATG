(* ========================================================================= *)
(* Approximation modulo low rank: shared definitions.                        *)
(* tr_matrix_approx_low_rank bounds the rank of a matrix, and                *)
(* tr_matrix_approx_pi_kronecker is the Kronecker product of a finite        *)
(* family of matrices.                                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Matrices are those of Library/rmatrix.ml: over a ring r, rows indexed   *)
(*   by s:K->bool and columns by t:L->bool, a:K->L->A; rmatrix r s t is the  *)
(*   set of EXTENSIONAL ones with entries in the carrier and rmatrix_mul the *)
(*   product. The predicate below only looks at the entries indexed by s and *)
(*   t. The index sets are sets of any type; finiteness is a hypothesis of   *)
(*   the theorems that need it.                                              *)
(* - tr_matrix_approx_low_rank: the bound is stated by a factorization       *)
(*   through d columns, d a natural number with real d at most the bound:    *)
(*   the matrix agrees on s and t with a product of an s by d and a d by t   *)
(*   matrix, the inner index set being the numbers below d. Over a field     *)
(*   this is equivalent to the bound on the rank, the dimension of the       *)
(*   column space.                                                           *)
(* - tr_matrix_approx_pi_kronecker: a family a over a finite index set u,    *)
(*   row and column sets cartesian_product u mu and cartesian_product u nu.  *)
(* Priority: prioritize_real, the rank bounds are real.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 14 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/rmatrix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rank bound.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_matrix_approx_low_rank = new_definition
 `tr_matrix_approx_low_rank (r:A ring) (s:K->bool) (t:L->bool) rk
                            (a:K->L->A) <=>
        ?d (b:K->num->A) (c:num->L->A).
            &d <= rk /\
            b IN rmatrix r s {k | k < d} /\
            c IN rmatrix r {k | k < d} t /\
            !i j. i IN s /\ j IN t
                  ==> a i j = rmatrix_mul r s {k | k < d} t b c i j`;;

(* ------------------------------------------------------------------------- *)
(* Kronecker product of a finite family of rectangular matrices.             *)
(* ------------------------------------------------------------------------- *)

let tr_matrix_approx_pi_kronecker = new_definition
 `tr_matrix_approx_pi_kronecker (r:A ring) (u:I->bool) (mu:I->K->bool)
                                (nu:I->L->bool) (a:I->K->L->A) =
        RESTRICTION (cartesian_product u mu)
          (\x. RESTRICTION (cartesian_product u nu)
                 (\y. ring_product r u (\i. a i (x i) (y i))))`;;

let TR_MATRIX_APPROX_PI_KRONECKER_APPLY = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (nu:I->L->bool) a x y.
        x IN cartesian_product u mu /\ y IN cartesian_product u nu
        ==> tr_matrix_approx_pi_kronecker r u mu nu a x y =
            ring_product r u (\i. a i (x i) (y i))`,
  SIMP_TAC[tr_matrix_approx_pi_kronecker; RESTRICTION]);;
