(* ========================================================================= *)
(* Digit reductions, for K = Q: the residue field is Z/q; reduction at one   *)
(* precision truncates to any earlier precision; each new layer is an        *)
(* additive copy of the residue field, by multiplication with the            *)
(* corresponding beta.                                                       *)
(*                                                                           *)
(* Encoding (K = Q):                                                         *)
(*  - Z/n is integer_mod_ring n (carrier the integers 0 .. n - 1).           *)
(*    Surjectivity of a map is stated as an IMAGE equation on carriers.      *)
(*  - The truncation from Z/q^n to Z/q^j is rh_digit_prime_trunc q j         *)
(*    (reduction mod q^j, independent of n); its ring-map property from      *)
(*    Z/q^n needs j <= n (RH_DIGIT_PRIME_TRUNC_HOM).                         *)
(*  - The layer j (an additive map from Z/q to Z/q^(j+1)) is the function    *)
(*    rh_digit_prime_layer q j with its additivity on the carrier            *)
(*    (RH_DIGIT_PRIME_LAYER_ADD).                                            *)
(*  - Exactness of the layer and the truncation                              *)
(*    (RH_DIGIT_PRIME_LAYER_EXACT) is: for y in Z/q^(j+1), the truncation    *)
(*    of y to precision j is 0 iff y is the layer j of some x in Z/q.        *)
(*  - For Q the quotient by the prime ideal is Z/q itself: no                *)
(*    residue-field isomorphism is stated.                                   *)
(*                                                                           *)
(* Overload priority: prioritize_int (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 25 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_primes_digit_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

let RH_DIGIT_PRIME_RESIDUE_LEMMA = prove
 (`!q. rh_digit_prime q
       ==> 0 < q /\ (!j. ~(q EXP j = 0)) /\ (!j. ~(&(q EXP j):int = &0)) /\
           (!j. rh_digit_prime_beta q j = &(q EXP j)) /\
           rh_digit_prime_alpha q = &q /\
           (!j x. rh_digit_prime_red q j x = x rem &(q EXP j)) /\
           (!x. rh_digit_prime_res q x = x rem &q) /\
           (!x. rh_digit_prime_rep_one q x = x rem &q)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_Q_POS) THEN
  ASM_REWRITE_TAC[rh_digit_prime_beta; rh_digit_prime_alpha; rh_digit_prime_red;
                  rh_digit_prime_res; rh_digit_prime_rep_one; rh_digit_prime_rep;
                  INT_OF_NUM_POW; INT_OF_NUM_EQ; EXP_EQ_0; EXP_1] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Truncation to a lower precision.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_digit_prime_trunc = new_definition
 `rh_digit_prime_trunc (q:num) (j:num) (x:int) = x rem &(q EXP j)`;;

let RH_DIGIT_PRIME_TRUNC_HOM = prove
 (`!q j n. rh_digit_prime q /\ j <= n
           ==> ring_homomorphism(integer_mod_ring(q EXP n),
                                 integer_mod_ring(q EXP j))
                                (rh_digit_prime_trunc q j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_digit_prime_trunc q j = \x. x rem &(q EXP j)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rh_digit_prime_trunc]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RINGS; DIVIDES_EXP_LE_IMP]);;

let RH_DIGIT_PRIME_TRUNC_SURJECTIVE = prove
 (`!q j n. rh_digit_prime q /\ j <= n
           ==> IMAGE (rh_digit_prime_trunc q j)
                     (ring_carrier(integer_mod_ring(q EXP n))) =
               ring_carrier(integer_mod_ring(q EXP j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_RESIDUE_LEMMA) THEN
  SUBGOAL_THEN `q EXP j <= q EXP n` ASSUME_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[IN_IMAGE; rh_digit_prime_trunc; INTEGER_MOD_RING_CARRIER_REM_EQ;
    IN_INTEGER_MOD_RING_CARRIER]);;

let RH_DIGIT_PRIME_TRUNC_RED = prove
 (`!q j n x. rh_digit_prime q /\ j <= n
             ==> rh_digit_prime_trunc q j (rh_digit_prime_red q n x) =
                 rh_digit_prime_red q j x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_RESIDUE_LEMMA) THEN
  ASM_REWRITE_TAC[rh_digit_prime_trunc; INT_REM_EQ] THEN
  SUBGOAL_THEN `(&(q EXP j):int) divides &(q EXP n)` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM num_divides; DIVIDES_EXP_LE_IMP]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[INTEGER_RULE `!x n:int. (x == x) (mod n)`] (SPECL [`x:int`; `x:int`; `&(q EXP n):int`] INT_CONG_LREM)) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Layers.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_DIGIT_PRIME_RED_BETA_MUL_EQ = prove
 (`!q j x y.
        rh_digit_prime q
        ==> (rh_digit_prime_red q (j + 1) (rh_digit_prime_beta q j * x) =
             rh_digit_prime_red q (j + 1) (rh_digit_prime_beta q j * y) <=>
             rh_digit_prime_res q x = rh_digit_prime_res q y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_RESIDUE_LEMMA) THEN
  ASM_REWRITE_TAC[INT_REM_EQ; EXP_ADD; EXP_1; GSYM INT_OF_NUM_MUL] THEN
  SUBGOAL_THEN `~(&(q EXP j):int = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[]; CONV_TAC INTEGER_RULE]);;

let rh_digit_prime_layer = new_definition
 `rh_digit_prime_layer (q:num) (j:num) (x:int) =
        rh_digit_prime_red q (j + 1)
          (rh_digit_prime_beta q j * rh_digit_prime_rep_one q x)`;;

let RH_DIGIT_PRIME_LAYER_CONG = prove
 (`!q j x. rh_digit_prime q
           ==> rh_digit_prime_layer q j x =
               (&(q EXP j) * x) rem &(q EXP (j + 1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_RESIDUE_LEMMA) THEN
  ASM_REWRITE_TAC[rh_digit_prime_layer; INT_REM_EQ; EXP_ADD; EXP_1;
                  GSYM INT_OF_NUM_MUL] THEN
  MP_TAC(REWRITE_RULE[INTEGER_RULE `!x n:int. (x == x) (mod n)`] (SPECL [`x:int`; `x:int`; `&q:int`] INT_CONG_LREM)) THEN
  CONV_TAC INTEGER_RULE);;

let RH_DIGIT_PRIME_LAYER_ADD_LEMMA = prove
 (`!a b c d e x y:int.
        (a == x + y) (mod e) /\ (b == d * x) (mod (d * e)) /\
        (c == d * y) (mod (d * e))
        ==> (d * a == b + c) (mod (d * e))`,
  CONV_TAC INTEGER_RULE);;

let RH_DIGIT_PRIME_LAYER_ADD = prove
 (`!q j x y.
        rh_digit_prime q /\
        x IN ring_carrier(integer_mod_ring q) /\
        y IN ring_carrier(integer_mod_ring q)
        ==> rh_digit_prime_layer q j (ring_add (integer_mod_ring q) x y) =
            ring_add (integer_mod_ring(q EXP (j + 1)))
                     (rh_digit_prime_layer q j x) (rh_digit_prime_layer q j y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_DIGIT_PRIME_LAYER_CONG; INTEGER_MOD_RING; INT_REM_EQ;
    EXP_ADD; EXP_1; GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC RH_DIGIT_PRIME_LAYER_ADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN CONV_TAC INTEGER_RULE);;

let RH_DIGIT_PRIME_LAYER_CARRIER = prove
 (`!q j x. rh_digit_prime q
           ==> rh_digit_prime_layer q j x IN
               ring_carrier(integer_mod_ring(q EXP (j + 1)))`,
  SIMP_TAC[RH_DIGIT_PRIME_LAYER_CONG; INTEGER_MOD_RING_CARRIER_REM]);;

let RH_DIGIT_PRIME_LAYER_RES = prove
 (`!q j x. rh_digit_prime q
           ==> rh_digit_prime_layer q j (rh_digit_prime_res q x) =
               rh_digit_prime_red q (j + 1) (rh_digit_prime_beta q j * x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_DIGIT_PRIME_LAYER_CONG] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_RESIDUE_LEMMA) THEN
  ASM_REWRITE_TAC[INT_REM_EQ; EXP_ADD; EXP_1; GSYM INT_OF_NUM_MUL] THEN
  MP_TAC(REWRITE_RULE[INTEGER_RULE `!x n:int. (x == x) (mod n)`] (SPECL [`x:int`; `x:int`; `&q:int`] INT_CONG_LREM)) THEN
  CONV_TAC INTEGER_RULE);;

let RH_DIGIT_PRIME_LAYER_INJECTIVE = prove
 (`!q j x y.
        rh_digit_prime q /\
        x IN ring_carrier(integer_mod_ring q) /\
        y IN ring_carrier(integer_mod_ring q) /\
        rh_digit_prime_layer q j x = rh_digit_prime_layer q j y
        ==> x = y`,
  ASM_SMT_TAC[rh_digit_prime_layer; RH_DIGIT_PRIME_RED_BETA_MUL_EQ; RH_DIGIT_PRIME_RESIDUE_LEMMA;
    INTEGER_MOD_RING_CARRIER_REM_EQ]);;

let RH_DIGIT_PRIME_LAYER_EXACT = prove
 (`!q j y.
        rh_digit_prime q /\ y IN ring_carrier(integer_mod_ring(q EXP (j + 1)))
        ==> (rh_digit_prime_trunc q j y = &0 <=>
             ?x. x IN ring_carrier(integer_mod_ring q) /\
                 rh_digit_prime_layer q j x = y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_DIGIT_PRIME_LAYER_CONG] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_RESIDUE_LEMMA) THEN
  REWRITE_TAC[rh_digit_prime_trunc; INT_REM_EQ_0] THEN
  UNDISCH_TAC `y IN ring_carrier(integer_mod_ring(q EXP (j + 1)))` THEN
  ASM_REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; EXP_ADD; EXP_1; GSYM INT_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&0 < (&(q EXP j):int) /\ &0 < (&q:int)` MP_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  ASM_SMT_TAC[int_divides; INT_LT_MUL; INT_LT_LMUL_EQ; INT_REM_LT]);;
