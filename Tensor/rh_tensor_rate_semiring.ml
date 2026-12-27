(* ========================================================================= *)
(* Tensors up to mutual restriction (tensor classes), the literal block      *)
(* direct sum on coordinate arrays, the reading rules, the semiring          *)
(* operations on classes and tensor rank. The reading rules are proved in    *)
(* Tensor/rh_tensor_rate_blocks.ml (RH_TENSOR_RATE_READING_RULES).           *)
(*                                                                           *)
(*   rh_tensor_rate_mutual_setoid k x y  restriction both ways               *)
(*   rh_tensor_rate_tensor_class k s x   the class of x among the objects of *)
(*                                       s                                   *)
(*   rh_tensor_rate_tensor_classes k s   the set of the classes              *)
(*   rh_tensor_rate_embed_block J j x, rh_tensor_rate_block k J Al j t       *)
(*                                       the array x tagged with j; t on the *)
(*                                       block j, zero elsewhere             *)
(*   rh_tensor_rate_reading_rules k s    the reading rules                   *)
(*   rh_tensor_rate_comm_semiring C z u ad mu,                               *)
(*   rh_tensor_rate_semiring_sum z ad J f, _semiring_nsmul z ad n x,         *)
(*   _semiring_pow u mu x n, _semiring_nat z u ad n,                         *)
(*   _semiring_hom C z u ad mu g         commutative semirings on a carrier  *)
(*                                       set                                 *)
(*   rh_tensor_rate_tensor_class_ops k s z u ad mu                           *)
(*                                       the semiring operations on classes  *)
(*   rh_tensor_rate_tensor_rank k s x    the tensor rank of x                *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_basic.ml,                                 *)
(* Tensor/rh_tensor_rate_layout.ml).                                         *)
(* - The sites are finite site sets s; the objects of s are                  *)
(*   rh_tensor_rate_objs k s. Tensor classes: rh_tensor_rate_tensor_classes  *)
(*   k s is the set of the classes (the y IN rh_tensor_rate_objs k s with    *)
(*   rh_tensor_rate_mutual_setoid k x y) of the objects x of s; the class of *)
(*   x depends on s (restrictions between objects of s).                     *)
(* - Commutative semirings: a carrier set C with zero z, one u, addition ad  *)
(*   and multiplication mu satisfying the semiring axioms on C               *)
(*   (rh_tensor_rate_comm_semiring). The multiples and the powers are        *)
(*   defined by recursion (rh_tensor_rate_semiring_nsmul, _semiring_pow),    *)
(*   the natural numbers are the multiples of the one                        *)
(*   (rh_tensor_rate_semiring_nat); finite sums over a finite set J are      *)
(*   rh_tensor_rate_semiring_sum, a fold along list_of_set J (any order      *)
(*   gives the same value on C). Semiring homomorphisms g to the             *)
(*   nonnegative reals are functions g with rh_tensor_rate_semiring_hom and  *)
(*   nonnegative values on C.                                                *)
(* - Coordinate arrays: the alphabets are Al:idx->S->idx->bool with          *)
(*   J:idx->bool; the cartesian layout over the site set is                  *)
(*   rh_tensor_rate_cart s; an array for the block j is a code ixfun s g in  *)
(*   ixpi s (Al j); the tagged union of the alphabets at the site a is the   *)
(*   format ixsigma J (\j. Al j a), with the code ixpair j (ixapp s x a) for *)
(*   the entry of x at a tagged with j. rh_tensor_rate_embed_block takes no  *)
(*   alphabet (the code does not depend on it); the extension by zero is     *)
(*   the definition by cases of rh_tensor_rate_block.                        *)
(* - The quantifiers over index sets inside the predicates (as in the last   *)
(*   conjunct of rh_tensor_rate_reading_rules) use finite sets J of idx and  *)
(*   summands t:idx->idx->A with values in the carrier. Layouts have finite  *)
(*   formats, so the conjuncts of rh_tensor_rate_reading_rules that build    *)
(*   cartesian layouts (the second and the third) assume finite index sets   *)
(*   and alphabets. rh_tensor_rate_reading_rules k s does not assume that s  *)
(*   is finite: the users have FINITE s.                                     *)
(* - rh_tensor_rate_tensor_rank is 0 when no number qualifies (the case is   *)
(*   explicit in the definition).                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_basic.ml";;
needs "Tensor/rh_tensor_rate_layout.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tensor classes.                                                           *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_mutual_setoid = new_definition
 `rh_tensor_rate_mutual_setoid (k:A ring) (x:(S)layout#(idx->A)) y <=>
    tr_schanuel_tensor_price_obj_res k x y /\ tr_schanuel_tensor_price_obj_res k y x`;;

let rh_tensor_rate_tensor_class = new_definition
 `rh_tensor_rate_tensor_class (k:A ring) (s:S->bool) (x:(S)layout#(idx->A)) =
    {y | y IN rh_tensor_rate_objs k s /\ rh_tensor_rate_mutual_setoid k x y}`;;

let rh_tensor_rate_tensor_classes = new_definition
 `rh_tensor_rate_tensor_classes (k:A ring) (s:S->bool) =
    IMAGE (rh_tensor_rate_tensor_class k s) (rh_tensor_rate_objs k s)`;;

let RH_TENSOR_RATE_RES_CARRIER = prove
 (`!(k:A ring) (L:(S)layout) TT M U y.
        tr_tensor_layout_res k L TT M U /\ y IN tr_tensor_layout_fmt M
        ==> U y IN ring_carrier k`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_IFF; RING_SUM]);;

let RH_TENSOR_RATE_MUTUAL_SETOID_EQUIV = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y z.
        (x IN tr_schanuel_tensor_price_obj k
         ==> rh_tensor_rate_mutual_setoid k x x) /\
        (rh_tensor_rate_mutual_setoid k x y ==> rh_tensor_rate_mutual_setoid k y x) /\
        (rh_tensor_rate_mutual_setoid k x y /\ rh_tensor_rate_mutual_setoid k y z
         ==> rh_tensor_rate_mutual_setoid k x z)`,
  ASM_SMT_TAC[rh_tensor_rate_mutual_setoid; tr_schanuel_tensor_price_obj_res;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_RES_REFL;
    TR_TENSOR_LAYOUT_RES_TRANS; RH_TENSOR_RATE_RES_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The literal direct sum on coordinate arrays.                              *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_embed_block = new_definition
 `rh_tensor_rate_embed_block (J:S->bool) (j:idx) (x:idx) =
    ixfun J (\a. ixpair j (ixapp J x a))`;;

let rh_tensor_rate_block = new_definition
 `rh_tensor_rate_block (k:A ring) (J:S->bool) (Al:idx->S->idx->bool) (j:idx)
                       (t:idx->A) =
    \y. if ?x. x IN ixpi J (Al j) /\ rh_tensor_rate_embed_block J j x = y
        then t (@x. x IN ixpi J (Al j) /\ rh_tensor_rate_embed_block J j x = y)
        else ring_0 k`;;

(* ------------------------------------------------------------------------- *)
(* Reading rules.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_reading_rules = new_definition
 `rh_tensor_rate_reading_rules (k:A ring) (s:S->bool) <=>
    (!(J:idx->bool) (Al:idx->S->idx->bool) j t.
        j IN J
        ==> (!x. x IN ixpi s (Al j)
                 ==> rh_tensor_rate_block k s Al j t
                       (rh_tensor_rate_embed_block s j x) = t x) /\
            (!y. ~(?x. x IN ixpi s (Al j) /\ rh_tensor_rate_embed_block s j x = y)
                 ==> rh_tensor_rate_block k s Al j t y = ring_0 k)) /\
    (!(J:idx->bool) (Al:idx->S->idx->bool) j t.
        FINITE J /\ j IN J /\ (!i a. i IN J /\ a IN s ==> FINITE (Al i a)) /\
        (!x. x IN ixpi s (Al j) ==> t x IN ring_carrier k)
        ==> rh_tensor_rate_tensor_class k s
              (tr_schanuel_tensor_price_raw_obj k
                 (rh_tensor_rate_cart s (\a. ixsigma J (\i. Al i a)),
                  rh_tensor_rate_block k s Al j t)) =
            rh_tensor_rate_tensor_class k s
              (tr_schanuel_tensor_price_raw_obj k (rh_tensor_rate_cart s (Al j),t))) /\
    (!(J:idx->bool) (Al:idx->S->idx->bool) t a.
        FINITE J /\ (!i b. i IN J /\ b IN s ==> FINITE (Al i b)) /\ a IN s
        ==> rh_tensor_rate_reads k J (rh_tensor_rate_cart s (\b. ixsigma J (\i. Al i b)))
              (\j. rh_tensor_rate_block k s Al j (t j)) a) /\
    (!(J:idx->bool) x.
        FINITE J /\ (!j. j IN J ==> x j IN rh_tensor_rate_tensor_classes k s)
        ==> ?(L:(S)layout) (t:idx->idx->A).
                tr_tensor_layout_supp L SUBSET s /\
                (!j y. j IN J /\ y IN tr_tensor_layout_fmt L ==> t j y IN ring_carrier k) /\
                (!a. a IN s ==> rh_tensor_rate_reads k J L t a) /\
                !j. j IN J
                    ==> rh_tensor_rate_tensor_class k s
                          (tr_schanuel_tensor_price_raw_obj k (L,t j)) = x j)`;;

(* ------------------------------------------------------------------------- *)
(* Commutative semirings on a carrier set.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_comm_semiring = new_definition
 `rh_tensor_rate_comm_semiring (C:B->bool) (z:B) (u:B) (ad:B->B->B) (mu:B->B->B) <=>
    z IN C /\ u IN C /\
    (!x y. x IN C /\ y IN C ==> ad x y IN C /\ mu x y IN C) /\
    (!x y. x IN C /\ y IN C ==> ad x y = ad y x /\ mu x y = mu y x) /\
    (!x y w. x IN C /\ y IN C /\ w IN C
             ==> ad x (ad y w) = ad (ad x y) w /\ mu x (mu y w) = mu (mu x y) w /\
                 mu x (ad y w) = ad (mu x y) (mu x w)) /\
    (!x. x IN C ==> ad z x = x /\ mu u x = x /\ mu z x = z)`;;

let rh_tensor_rate_semiring_sum = new_definition
 `rh_tensor_rate_semiring_sum (z:B) (ad:B->B->B) (J:C->bool) (f:C->B) =
    ITLIST (\j a. ad (f j) a) (list_of_set J) z`;;

let rh_tensor_rate_semiring_nsmul = define
 `(rh_tensor_rate_semiring_nsmul (z:B) (ad:B->B->B) 0 x = z) /\
  (rh_tensor_rate_semiring_nsmul z ad (SUC n) x =
     ad (rh_tensor_rate_semiring_nsmul z ad n x) x)`;;

let rh_tensor_rate_semiring_pow = define
 `(rh_tensor_rate_semiring_pow (u:B) (mu:B->B->B) x 0 = u) /\
  (rh_tensor_rate_semiring_pow u mu x (SUC n) =
     mu (rh_tensor_rate_semiring_pow u mu x n) x)`;;

let rh_tensor_rate_semiring_nat = new_definition
 `rh_tensor_rate_semiring_nat (z:B) (u:B) (ad:B->B->B) n =
    rh_tensor_rate_semiring_nsmul z ad n u`;;

let rh_tensor_rate_semiring_hom = new_definition
 `rh_tensor_rate_semiring_hom (C:B->bool) (z:B) (u:B) (ad:B->B->B) (mu:B->B->B)
                              (g:B->real) <=>
    g z = &0 /\ g u = &1 /\
    (!x y. x IN C /\ y IN C ==> g (ad x y) = g x + g y /\ g (mu x y) = g x * g y)`;;

(* ------------------------------------------------------------------------- *)
(* Zero, unit, products, direct sums and labels as semiring operations.      *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_tensor_class_ops = new_definition
 `rh_tensor_rate_tensor_class_ops (k:A ring) (s:S->bool) z u ad mu <=>
    rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_zero k) = z /\
    rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_one k) = u /\
    (!x y. x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s
           ==> rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_obj_mul k x y) =
               mu (rh_tensor_rate_tensor_class k s x)
                  (rh_tensor_rate_tensor_class k s y)) /\
    (!(J:idx->bool) (L:(S)layout) (t:idx->idx->A).
        FINITE J /\ tr_tensor_layout_supp L SUBSET s /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!a. a IN s ==> rh_tensor_rate_reads k J L t a)
        ==> rh_tensor_rate_tensor_class k s
              (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))) =
            rh_tensor_rate_semiring_sum z ad J
              (\j. rh_tensor_rate_tensor_class k s
                     (tr_schanuel_tensor_price_raw_obj k (L,t j)))) /\
    (!X. FINITE X
         ==> rh_tensor_rate_tensor_class k s
               (tr_schanuel_tensor_price_raw_obj k
                  (tr_schanuel_tensor_price_raw_label k s (\a. a) X)) =
             rh_tensor_rate_semiring_nat z u ad (CARD X)) /\
    (!x n. x IN rh_tensor_rate_objs k s
           ==> rh_tensor_rate_tensor_class k s
                 (tr_schanuel_tensor_price_obj_mul k
                    (tr_schanuel_tensor_price_raw_obj k
                       (tr_schanuel_tensor_price_raw_label k s (\a. a) (ixnums n)))
                    x) =
               rh_tensor_rate_semiring_nsmul z ad n (rh_tensor_rate_tensor_class k s x))`;;

(* ------------------------------------------------------------------------- *)
(* Tensor rank.                                                              *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_tensor_rank = new_definition
 `rh_tensor_rate_tensor_rank (k:A ring) (s:S->bool) (x:(S)layout#(idx->A)) =
    if ?n. tr_schanuel_tensor_price_obj_res k
             (tr_schanuel_tensor_price_raw_obj k
                (tr_schanuel_tensor_price_raw_label k s (\a. a) (ixnums n))) x
    then minimal n. tr_schanuel_tensor_price_obj_res k
                      (tr_schanuel_tensor_price_raw_obj k
                         (tr_schanuel_tensor_price_raw_label k s (\a. a) (ixnums n))) x
    else 0`;;
