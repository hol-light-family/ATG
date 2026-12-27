(* ========================================================================= *)
(* The decoder contract abc_decoder_has_decode: matrix form of the decoder   *)
(* identities of the definition of transport data (paper, sections 6 and     *)
(* 8). Inputs in good channels are tested on the images of the section,      *)
(* inputs in at most a beta fraction of bad channels are arbitrary.          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Matrices are those of Library/rmatrix.ml, as in                         *)
(*   Tensor/tr_matrix_approx_defs.ml: over a ring r:A ring, rows indexed by  *)
(*   a set s:K->bool and columns by t:L->bool, a:K->L->A. Equality of        *)
(*   matrices is equality of the entries on the index sets; the products and *)
(*   Kronecker products used below are RESTRICTION-ed (extensional), so the  *)
(*   equations of the definition are plain equalities of HOL functions.      *)
(* - The index sets: rs (probe rows), ds (probe columns), bs (packet         *)
(*   coordinates), vs (ambient coordinates), ls (labels), alts               *)
(*   (alternatives, type variable Alt) and ms (mask values). A family        *)
(*   indexed by the j < n is a function num->X of which the values below n   *)
(*   matter; the index set of the families in vs, paired with rs, is the     *)
(*   cartesian_product of vs over the j < n, CROSS rs. Finiteness of the     *)
(*   index sets is a hypothesis of the theorems using it.                    *)
(* - The Kronecker product is tr_matrix_kronecker r s t s' t' a b of         *)
(*   Tensor/tr_shared_kronecker_rank.ml (rows s CROSS s', columns t CROSS    *)
(*   t', entry a i j times b i' j'); the Kronecker product of a family is    *)
(*   tr_matrix_approx_pi_kronecker of Tensor/tr_matrix_approx_defs.ml over   *)
(*   the index set of the j < n.                                             *)
(* - In abc_decoder_has_decode the quantifiers over labels, alternatives and *)
(*   mask values range over the index sets; the arbitrary inputs P j have    *)
(*   entries in the carrier on vs x bs, and P j = FF i j (mask j) is         *)
(*   equality of the entries on vs x bs. The set J of the bad channels is a  *)
(*   subset of the j < n. The decoder dec is a matrix of rmatrix r.          *)
(* Priority: real (the fraction beta is real).                               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_matrix_approx_defs.ml";;
needs "Tensor/tr_shared_kronecker_rank.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Robust decoding.                                                          *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_has_decode = new_definition
 `abc_decoder_has_decode (r:A ring) (n:num) (rs:R->bool) (ds:D->bool)
        (bs:B->bool) (vs:V->bool) (ls:L->bool) (alts:Alt->bool)
        (ms:M->bool) (beta:real) (S:L->Alt->R->D->A) (first:Alt)
        (proj:B->V->A) (FF:L->num->M->V->B->A) <=>
   !target (mask:num->M).
     target IN ls /\ (!j. j < n ==> mask j IN ms)
     ==> ?dec:(num->B)#D->(num->V)#R->A.
           dec IN rmatrix r
                    (cartesian_product {j | j < n} (\j. bs) CROSS ds)
                    (cartesian_product {j | j < n} (\j. vs) CROSS rs) /\
           !i (P:num->V->B->A) J.
             i IN ls /\
             (!j v b. j < n /\ v IN vs /\ b IN bs
                      ==> P j v b IN ring_carrier r) /\
             J SUBSET {j | j < n} /\ &(CARD J) <= beta * &n /\
             (!j v b. j < n /\ ~(j IN J) /\ v IN vs /\ b IN bs
                      ==> P j v b = FF i j (mask j) v b)
             ==> (!a. a IN alts
                      ==> rmatrix_mul r
                            (cartesian_product {j | j < n} (\j. bs) CROSS ds)
                            (cartesian_product {j | j < n} (\j. vs) CROSS rs)
                            (cartesian_product {j | j < n} (\j. bs) CROSS ds)
                            dec
                            (tr_matrix_kronecker r
                               (cartesian_product {j | j < n} (\j. vs))
                               (cartesian_product {j | j < n} (\j. bs)) rs ds
                               (tr_matrix_approx_pi_kronecker r {j | j < n}
                                  (\j. vs) (\j. bs) P)
                               (rmatrix_sub r rs ds (S i first) (S i a))) =
                          rmatrix_0 r
                            (cartesian_product {j | j < n} (\j. bs) CROSS ds)
                            (cartesian_product {j | j < n} (\j. bs) CROSS ds))
             /\ (i = target
                  ==> rmatrix_mul r
                        (cartesian_product {j | j < n} (\j. bs) CROSS ds)
                        (cartesian_product {j | j < n} (\j. vs) CROSS rs)
                        (cartesian_product {j | j < n} (\j. bs) CROSS ds)
                        dec
                        (tr_matrix_kronecker r
                           (cartesian_product {j | j < n} (\j. vs))
                           (cartesian_product {j | j < n} (\j. bs)) rs ds
                           (tr_matrix_approx_pi_kronecker r {j | j < n}
                              (\j. vs) (\j. bs) P)
                           (S i first)) =
                      tr_matrix_kronecker r
                        (cartesian_product {j | j < n} (\j. bs))
                        (cartesian_product {j | j < n} (\j. bs)) ds ds
                        (tr_matrix_approx_pi_kronecker r {j | j < n}
                           (\j. bs) (\j. bs)
                           (\j. rmatrix_mul r bs vs bs proj (P j)))
                        (rmatrix_1 r ds))`;;
