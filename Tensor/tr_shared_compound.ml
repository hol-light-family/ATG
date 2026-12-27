(* ========================================================================= *)
(* The Cauchy-Binet formula in the principal-minor form, over an arbitrary   *)
(* commutative ring: TR_CAUCHY_BINET_DET_MUL_EQ_SUM_PRINCIPAL_MINORS.        *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - Matrices are arrays f:K->L->A over index sets, determinants are        *)
(*    ring_det of Library/ring_det.ml (index set of any type), rings are     *)
(*    the commutative rings r:A ring of Library/ringtheory.ml.  A subset of  *)
(*    m with as many elements as n is a set s with s SUBSET m and            *)
(*    s HAS_SIZE CARD n.                                                     *)
(*  - The general formula is RING_DET_CAUCHY_BINET_SUBSETS of                *)
(*    Library/rmatrix_cauchy_binet.ml.                                       *)
(*  - The principal-minor form needs no enumeration, since ring_det works    *)
(*    over any finite index set: the minor on s is ring_det over s.          *)
(*                                                                           *)
(* Arithmetic: num and ring terms. The file sets prioritize_num() in its     *)
(* preamble and annotates the types of its numeric variables anyway.         *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 6 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/rmatrix_cauchy_binet.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The principal-minor form: det(a b) is the sum of the principal minors of  *)
(* b a on the subsets s of m with as many elements as n.                     *)
(* ------------------------------------------------------------------------- *)

let TR_CAUCHY_BINET_DET_MUL_EQ_SUM_PRINCIPAL_MINORS = prove
 (`!(r:B ring) (n:C->bool) (m:A->bool) (a:C->A->B) (b:A->C->B).
        FINITE n /\ FINITE m /\
        (!i x. i IN n /\ x IN m ==> a i x IN ring_carrier r) /\
        (!x j. x IN m /\ j IN n ==> b x j IN ring_carrier r)
        ==> ring_det r n
              (\i j. ring_sum r m (\x. ring_mul r (a i x) (b x j))) =
            ring_sum r {s:A->bool | s SUBSET m /\ s HAS_SIZE CARD n}
              (\s. ring_det r s
                     (\x y. ring_sum r n (\i. ring_mul r (b x i) (a i y))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_DET_CAUCHY_BINET_SUBSETS] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_ENUM; RMATRIX_ENUM_IMAGE;
    RING_DET_REINDEX; RING_DET_MUL; RING_MUL_SYM; RING_DET]);;
