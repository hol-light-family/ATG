(* ========================================================================= *)
(* The stacked error array of one test (section 12.1 of the abc paper). The  *)
(* high-discrepancy tail of the Kronecker product of the family f expanded   *)
(* around g (the terms with more than beta n discrepancy channels), and the  *)
(* error array: for each label and transport coefficient, that coefficient   *)
(* times the tail of the input packet sections expanded around the output    *)
(* packet sections. All labels are stacked, so that any substack is selected *)
(* by a local map at M.                                                      *)
(*                                                                           *)
(*   abc_cost_tail r n vs bs beta f g    the tail of f expanded around g     *)
(*   abc_cost_tail_idx n labs D bs vs    a format                            *)
(*   abc_cost_tail_tensor r n vs bs beta m l R f g                           *)
(*                                       the error array                     *)
(*   abc_cost_tail_word n c              the function on the j < n of a      *)
(*                                       code, as a matrix index             *)
(*                                                                           *)
(* Encoding (as in Tensor/tr_matrix_approx_defs.ml,                          *)
(* Tensor/tr_matrix_approx_pi_kronecker.ml, ABC/abc_decoder_decode.ml).      *)
(* - Matrices are those of Library/rmatrix.ml over a ring r:A ring, with     *)
(*   index sets vs, bs (any types); the families of matrices are             *)
(*   f g:num->K->L->A (the j < n matter). The Kronecker product is           *)
(*   tr_matrix_approx_pi_kronecker over {j | j < n}: rows and columns are    *)
(*   the extensional functions of cartesian_product {j | j < n} (\j. vs)     *)
(*   (resp. bs). The tail is the rmatrix_sum over the subsets J of           *)
(*   {j | j < n} with beta * &n < &(CARD J); the family of the term J is     *)
(*   \j. if j IN J then rmatrix_sub r vs bs (f j) (g j) else g j, as in      *)
(*   TR_MATRIX_APPROX_PI_KRONECKER_MULTI_ADD_UNIV.                           *)
(* - The error array is a tensor on the format abc_cost_tail_idx n labs D    *)
(*   bs vs = ixpow bs n x (ixpow D n x ((labs x ixpow D n) x ixpow vs n))    *)
(*   (ixprod codes ixpair a (ixpair x (ixpair (ixpair i y) v))); labels,     *)
(*   transport coordinates, mask values and the packet index sets are        *)
(*   formats (sets of idx). The tail matrix is read at the functions         *)
(*   abc_cost_tail_word n v and abc_cost_tail_word n a of the codes v, a     *)
(*   (RESTRICTION to the j < n of ixapp {j | j < n} c). The arguments are    *)
(*   R:idx->num->idx->idx->A (R i j a matrix over D), f:idx->idx->idx->A     *)
(*   and g:idx->num->idx->idx->idx->A (f a and g i j c matrices over vs      *)
(*   and bs), m l:idx->idx.                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_basic.ml";;
needs "Tensor/tr_matrix_approx_pi_kronecker.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_tail = new_definition
 `abc_cost_tail (r:A ring) (n:num) (vs:K->bool) (bs:L->bool) (beta:real)
                (f:num->K->L->A) (g:num->K->L->A) =
    rmatrix_sum r (cartesian_product {j | j < n} (\j. vs))
                  (cartesian_product {j | j < n} (\j. bs))
      {J | J SUBSET {j | j < n} /\ beta * &n < &(CARD J)}
      (\J. tr_matrix_approx_pi_kronecker r {j | j < n} (\j. vs) (\j. bs)
             (\j. if j IN J then rmatrix_sub r vs bs (f j) (g j) else g j))`;;

let abc_cost_tail_idx = new_definition
 `abc_cost_tail_idx (n:num) (labs:idx->bool) (D:idx->bool) (bs:idx->bool)
                    (vs:idx->bool) =
    ixprod (ixpow bs n)
      (ixprod (ixpow D n) (ixprod (ixprod labs (ixpow D n)) (ixpow vs n)))`;;

let abc_cost_tail_word = new_definition
 `abc_cost_tail_word (n:num) (c:idx) =
    RESTRICTION {j | j < n} (\j. ixapp {j | j < n} c j)`;;

let abc_cost_tail_tensor = new_definition
 `abc_cost_tail_tensor (r:A ring) (n:num) (vs:idx->bool) (bs:idx->bool)
       (beta:real) (m:idx->idx) (l:idx->idx) (R:idx->num->idx->idx->A)
       (f:idx->idx->idx->A) (g:idx->num->idx->idx->idx->A) =
    \z. ring_mul r
          (ring_product r {j | j < n}
             (\j. R (ixfst(ixfst(ixsnd(ixsnd z)))) j
                    (ixapp {j | j < n} (ixsnd(ixfst(ixsnd(ixsnd z)))) j)
                    (ixapp {j | j < n} (ixfst(ixsnd z)) j)))
          (abc_cost_tail r n vs bs beta
             (\j. f (m (ixapp {j | j < n} (ixfst(ixsnd z)) j)))
             (\j. g (ixfst(ixfst(ixsnd(ixsnd z)))) j
                    (l (ixapp {j | j < n} (ixsnd(ixfst(ixsnd(ixsnd z)))) j)))
             (abc_cost_tail_word n (ixsnd(ixsnd(ixsnd z))))
             (abc_cost_tail_word n (ixfst z)))`;;

let ABC_COST_TAIL_WORD = prove
 (`!n X (c:idx).
        c IN ixpow X n
        ==> abc_cost_tail_word n c IN cartesian_product {j | j < n} (\j. X) /\
            ixfun {j | j < n} (abc_cost_tail_word n c) = c`,
  REWRITE_TAC[abc_cost_tail_word; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  REPEAT STRIP_TAC THENL
   [TR_IX_TAC;
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ_IXAPP_LT; RESTRICTION; IN_ELIM_THM]]);;

let ABC_COST_TAIL_WORD_IXFUN = prove
 (`!n (w:num->idx).
        abc_cost_tail_word n (ixfun {j | j < n} w) =
        RESTRICTION {j | j < n} w`,
  SIMP_TAC[abc_cost_tail_word; RESTRICTION_EXTENSION; TR_BASIC_IXAPP_IXFUN;
           FINITE_NUMSEG_LT]);;

let ABC_COST_TAIL_TENSOR_APPLY = prove
 (`!(r:A ring) n vs bs beta m l R f g a x i y v.
        abc_cost_tail_tensor r n vs bs beta m l R f g
          (ixpair a (ixpair x (ixpair (ixpair i y) v))) =
        ring_mul r
          (ring_product r {j | j < n}
             (\j. R i j (ixapp {j | j < n} y j) (ixapp {j | j < n} x j)))
          (abc_cost_tail r n vs bs beta
             (\j. f (m (ixapp {j | j < n} x j)))
             (\j. g i j (l (ixapp {j | j < n} y j)))
             (abc_cost_tail_word n v) (abc_cost_tail_word n a))`,
  REWRITE_TAC[abc_cost_tail_tensor; TR_BASIC_IXPAIR]);;

(* The tail only reads the families at the j < n.                            *)

let ABC_COST_RESTORE_TAIL_CONG_LEMMA = prove
 (`!(r:A ring) n (vs:K->bool) (bs:L->bool) beta f f' g g'.
        (!j. j < n ==> f j = f' j /\ g j = g' j)
        ==> abc_cost_tail r n vs bs beta f g =
            abc_cost_tail r n vs bs beta f' g'`,
  ASM_SMT_TAC[abc_cost_tail; RMATRIX_SUM_EQ;
    TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ]);;
