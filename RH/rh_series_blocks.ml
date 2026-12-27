(* ========================================================================= *)
(* Two blocks of variables in multivariate power series: the multi-indices   *)
(* of the variables A + B are the pairs of a multi-index of A and one of B,  *)
(* glued by rh_series_blocks_sum_index.                                      *)
(*                                                                           *)
(* Encoding (Library/ringtheory.ml): a power series over the ring r in       *)
(* variables of type V is a function from monomials V->num to the carrier,   *)
(* the ring being powser_ring r (:V). The two blocks are the type variables  *)
(* A and B; monomials are m:V->num (power series vanish at monomials of      *)
(* infinite support); the coefficient of f at m is f m.                      *)
(*  - Two multi-indices are glued by the function                            *)
(*    rh_series_blocks_sum_index on pairs, with its inverse                  *)
(*    rh_series_blocks_sum_index_inv, bijectivity and additivity lemmas.     *)
(*  - RH_SERIES_BLOCKS_SUM_INDEX_INL and _INR are the defining equations of  *)
(*    rh_series_blocks_sum_index.                                            *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Glue two multi-indices and split them back.                               *)
(* ------------------------------------------------------------------------- *)

let rh_series_blocks_sum_index = new_recursive_definition sum_RECURSION
 `(!a. rh_series_blocks_sum_index (ij:(A->num)#(B->num)) (INL a) = FST ij a) /\
  (!b. rh_series_blocks_sum_index (ij:(A->num)#(B->num)) (INR b) = SND ij b)`;;

let rh_series_blocks_sum_index_inv = new_definition
 `rh_series_blocks_sum_index_inv (m:(A+B)->num) =
        ((\a. m(INL a)),(\b. m(INR b)))`;;

let RH_SERIES_BLOCKS_SUM_INDEX_INL = prove
 (`!(i:A->num) (j:B->num) a.
        rh_series_blocks_sum_index (i,j) (INL a) = i a`,
  REWRITE_TAC[rh_series_blocks_sum_index]);;

let RH_SERIES_BLOCKS_SUM_INDEX_INR = prove
 (`!(i:A->num) (j:B->num) b.
        rh_series_blocks_sum_index (i,j) (INR b) = j b`,
  REWRITE_TAC[rh_series_blocks_sum_index]);;

let RH_SERIES_BLOCKS_SUM_INDEX_INV = prove
 (`(!ij:(A->num)#(B->num).
        rh_series_blocks_sum_index_inv (rh_series_blocks_sum_index ij) = ij) /\
   (!m:(A+B)->num.
        rh_series_blocks_sum_index (rh_series_blocks_sum_index_inv m) = m)`,
  REWRITE_TAC[rh_series_blocks_sum_index_inv; rh_series_blocks_sum_index;
              ETA_AX; FUN_EQ_THM; FORALL_SUM_THM]);;

let RH_SERIES_BLOCKS_SUM_INDEX_ADD = prove
 (`!(i:A->num) (j:B->num) i' j'.
        rh_series_blocks_sum_index (monomial_mul i i',monomial_mul j j') =
        monomial_mul (rh_series_blocks_sum_index (i,j))
                     (rh_series_blocks_sum_index (i',j'))`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; monomial_mul;
              rh_series_blocks_sum_index]);;

let RH_SERIES_BLOCKS_SUM_INDEX_ZERO = prove
 (`!(i:A->num) (j:B->num).
        rh_series_blocks_sum_index (i,j) = monomial_1 <=>
        i = monomial_1 /\ j = monomial_1`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; monomial_1;
              rh_series_blocks_sum_index]);;

let RH_SERIES_BLOCKS_SUM_INDEX_SINGLE_RIGHT = prove
 (`!(b:B) k.
        rh_series_blocks_sum_index
          ((monomial_1:A->num),(\x. if x = b then k else 0)) =
        (\x. if x = INR b then k else 0)`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; monomial_1; sum_INJECTIVE;
              sum_DISTINCT; rh_series_blocks_sum_index]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: injectivity and surjectivity of the index gluing,       *)
(* coefficients, finite supports, carriers.                                  *)
(* ------------------------------------------------------------------------- *)

let RH_SERIES_BLOCKS_SUM_INDEX_EQ = prove
 (`!(i:A->num) (j:B->num) i' j'.
        rh_series_blocks_sum_index (i,j) = rh_series_blocks_sum_index (i',j') <=>
        i = i' /\ j = j'`,
  ASM_SMT_TAC[RH_SERIES_BLOCKS_SUM_INDEX_INV]);;

let RH_SERIES_BLOCKS_FORALL = prove
 (`!P. (!m:(A+B)->num. P m) <=>
       (!(i:A->num) (j:B->num). P(rh_series_blocks_sum_index(i,j)))`,
  GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `m:(A+B)->num` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`FST(rh_series_blocks_sum_index_inv(m:(A+B)->num))`;
    `SND(rh_series_blocks_sum_index_inv(m:(A+B)->num))`]) THEN
  REWRITE_TAC[RH_SERIES_BLOCKS_SUM_INDEX_INV]);;

let RH_SERIES_BLOCKS_FINITE_VARS = prove
 (`!(i:A->num) (j:B->num).
        FINITE(monomial_vars(rh_series_blocks_sum_index(i,j))) <=>
        FINITE(monomial_vars i) /\ FINITE(monomial_vars j)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `monomial_vars(rh_series_blocks_sum_index(i,j)) =
                IMAGE INL (monomial_vars(i:A->num)) UNION
                IMAGE INR (monomial_vars(j:B->num))` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_SUM_THM; IN_UNION; IN_IMAGE; monomial_vars;
                IN_ELIM_THM; sum_INJECTIVE; sum_DISTINCT;
                rh_series_blocks_sum_index] THEN
    MESON_TAC[];
    ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE_INJ_EQ]]);;

let RH_SERIES_BLOCKS_POWSER_UNIV = prove
 (`!(r:R ring) (p:(V->num)->R).
        p IN ring_carrier(powser_ring r (:V)) <=> ring_powerseries r p`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV]);;

let RH_SERIES_BLOCKS_POWSER_MUL = prove
 (`!(r:R ring) (s:V->bool) p q.
        p IN ring_carrier(powser_ring r s) /\ q IN ring_carrier(powser_ring r s)
        ==> poly_mul r p q IN ring_carrier(powser_ring r s)`,
  ASM_SMT_TAC[RING_MUL; POWSER_RING]);;

let RH_SERIES_BLOCKS_SOURCE_ZERO = prove
 (`!(r:R ring) (f:((A+B)->num)->R) i j.
        f IN ring_carrier(powser_ring r (:A+B)) /\
        ~(FINITE(monomial_vars i) /\ FINITE(monomial_vars j))
        ==> f(rh_series_blocks_sum_index(i,j)) = ring_0 r`,
  ASM_SMT_TAC[RH_SERIES_BLOCKS_POWSER_UNIV; ring_powerseries; INFINITE;
    RH_SERIES_BLOCKS_FINITE_VARS]);;
