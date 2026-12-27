(* ========================================================================= *)
(* The coefficients of the product of the two short polynomials with         *)
(* coefficients x (F,i) and x (T,j), i, j < n (the convolution gate of the   *)
(* Segre bound).                                                             *)
(*                                                                           *)
(*   beal_segre_coeff r n x k    the coefficient at k                        *)
(*   BEAL_SEGRE_COEFF            the value is in the carrier, for every x    *)
(*   BEAL_SEGRE_COEFF_CONGR      only the values at (b,i), i < n, matter     *)
(*   BEAL_SEGRE_MAP_COEFF        a map f with the hypotheses below maps the  *)
(*                               coefficients of x to those of \z. f (x z)   *)
(*   BEAL_SEGRE_MAP_COEFF_HOM    the same for a ring homomorphism            *)
(*   BEAL_SEGRE_COEFF_OF_GE      the coefficient at k is 0 for 2 n - 1 <= k  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - r is a ring r:A ring of Library/ringtheory.ml (commutative, with 1); r  *)
(*   is the first argument, then n, x and k.                                 *)
(* - x is x:bool#num->A; only the values x (b,i) with i < n are used         *)
(*   (BEAL_SEGRE_COEFF_CONGR). No coding of the index set in idx is made     *)
(*   here: a file whose inputs are a code in ixpi K (..) writes              *)
(*   \z. ixapp K x (c z) for its coding c of the index set K (beal_segre_dec *)
(*   of Beal/beal_segre_laws.ml).                                            *)
(* - The double sum over the numbers below n is the double ring_sum over     *)
(*   {i | i < n}.                                                            *)
(* - For a ring of functions on a set X the coefficient is written           *)
(*   pointwise, \w. beal_segre_coeff k n (\z. x z w) j                       *)
(*   (Beal/beal_segre_bonus.ml).                                             *)
(* - BEAL_SEGRE_MAP_COEFF has the typing hypothesis that the values x (b,i), *)
(*   i < n, are in the carrier of r, and the hypotheses on f are written out *)
(*   (f maps the carrier into the carrier, f 0 = 0, f is additive and        *)
(*   multiplicative; f 1 = 1 is not asked). BEAL_SEGRE_MAP_COEFF_HOM is the  *)
(*   case of a ring homomorphism (used in Beal/beal_segre_bonus.ml,          *)
(*   Beal/beal_segre_thermal.ml).                                            *)
(* - BEAL_SEGRE_COEFF_OF_GE has no typing hypothesis (it holds for every x). *)
(* Inputs: Library/ringtheory.ml (ring_sum) through the prelude.             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The coefficients of the product of the two short polynomials *)
let beal_segre_coeff = new_definition
 `beal_segre_coeff (r:A ring) (n:num) (x:bool#num->A) (k:num) =
    ring_sum r {i | i < n}
      (\i. ring_sum r {j | j < n}
             (\j. if i + j = k then ring_mul r (x (F,i)) (x (T,j))
                  else ring_0 r))`;;

(* Typing: the value is in the carrier (for every x) *)
let BEAL_SEGRE_COEFF = prove
 (`!(r:A ring) n x k. beal_segre_coeff r n x k IN ring_carrier r`,
  REWRITE_TAC[beal_segre_coeff; RING_SUM]);;

(* Only the values x (b,i) with i < n matter *)
let BEAL_SEGRE_COEFF_CONGR = prove
 (`!(r:A ring) n x y k.
        (!b i. i < n ==> x (b,i) = y (b,i))
        ==> beal_segre_coeff r n x k = beal_segre_coeff r n y k`,
  ASM_SMT_TAC[beal_segre_coeff; RING_SUM_EQ]);;

let BEAL_SEGRE_MAP_COEFF = prove
 (`!(r:A ring) (r':B ring) f n x k.
        (!a. a IN ring_carrier r ==> f a IN ring_carrier r') /\
        f (ring_0 r) = ring_0 r' /\
        (!a b. a IN ring_carrier r /\ b IN ring_carrier r
               ==> f (ring_add r a b) = ring_add r' (f a) (f b)) /\
        (!a b. a IN ring_carrier r /\ b IN ring_carrier r
               ==> f (ring_mul r a b) = ring_mul r' (f a) (f b)) /\
        (!b i. i < n ==> x (b,i) IN ring_carrier r)
        ==> f (beal_segre_coeff r n x k) =
            beal_segre_coeff r' n (\z. f (x z)) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(h:num->A) s.
        FINITE s
        ==> (!i. i IN s ==> h i IN ring_carrier r)
            ==> (f:A->B) (ring_sum r s h) = ring_sum r' s (\i. f (h i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; RING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[beal_segre_coeff] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand o rand) th o lhand o snd)) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand o rand) th o lhand o snd)) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[RING_MUL; RING_0;
    RING_SUM_EQ]);;

(* BEAL_SEGRE_MAP_COEFF for a ring homomorphism (the form of all uses) *)
let BEAL_SEGRE_MAP_COEFF_HOM = prove
 (`!(r:A ring) (r':B ring) f n x k.
        ring_homomorphism (r,r') f /\
        (!b i. i < n ==> x (b,i) IN ring_carrier r)
        ==> f (beal_segre_coeff r n x k) =
            beal_segre_coeff r' n (\z. f (x z)) k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_SEGRE_MAP_COEFF THEN ASM_SIMP_TAC[]);;

let BEAL_SEGRE_COEFF_OF_GE = prove
 (`!(r:A ring) n x k.
        2 * n - 1 <= k ==> beal_segre_coeff r n x k = ring_0 r`,
  ASM_SMT_TAC[beal_segre_coeff; RING_SUM_EQ_0]);;

type_invention_error := false;;
