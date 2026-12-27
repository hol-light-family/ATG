(* ========================================================================= *)
(* Beal's conjecture: the shared vocabulary of the estimates on primitive    *)
(* sums.                                                                     *)
(*                                                                           *)
(* - beal_primitive_sum a b c: positive, pairwise coprime, and one of the    *)
(*   three is the sum of the other two.                                      *)
(* - beal_full k n: every prime dividing n divides it at least k times       *)
(*   (index p n is the exponent of p in n; index p 0 = 0, so                 *)
(*   beal_full k 0 holds only for k = 0).                                    *)
(* - beal_log_ht a b c: the logarithm of the largest of the three.           *)
(* - beal_exclude i j k: no primitive sum of an i-th, a j-th and a k-th      *)
(*   power, in any order of the three terms.                                 *)
(* - beal_reduced_exponent i: i is an odd prime or four.                     *)
(*                                                                           *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 21 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;

prioritize_real();;
prioritize_num();;

let beal_primitive_sum = new_definition
 `beal_primitive_sum (a:num) (b:num) (c:num) <=>
        0 < a /\ 0 < b /\ 0 < c /\
        coprime(a,b) /\ coprime(b,c) /\ coprime(a,c) /\
        (a = b + c \/ b = a + c \/ c = a + b)`;;

let beal_full = new_definition
 `beal_full (k:num) (n:num) <=>
        !p. prime p /\ p divides n ==> k <= index p n`;;

let beal_log_ht = new_definition
 `beal_log_ht (a:num) (b:num) (c:num) = log(&(MAX a (MAX b c)))`;;

let beal_exclude = new_definition
 `beal_exclude (i:num) (j:num) (k:num) <=>
        !a b c. ~beal_primitive_sum (a EXP i) (b EXP j) (c EXP k)`;;

let beal_reduced_exponent = new_definition
 `beal_reduced_exponent (i:num) <=> 3 <= i /\ (prime i \/ i = 4)`;;

(* ========================================================================= *)
(* Lemmas.                                                                   *)
(*                                                                           *)
(* BEAL_FULL_MONO: beal_full k a gives beal_full m a for m <= k;             *)
(* BEAL_FULL_POW: the k-th power of a positive number is full for k.         *)
(* BEAL_PRIMITIVE_SUM_BAC, _ACB, _BCA, _CAB, _CBA: the permutations of a     *)
(* primitive sum. BEAL_PRIMITIVE_SUM_A_LE: the first term is at most the     *)
(* sum of the other two. BEAL_PRIMITIVE_SUM_LOGB_LE, _LOGC_LE: the           *)
(* logarithm of the second and of the third term is at most the height       *)
(* beal_log_ht a b c.                                                        *)
(* BEAL_FULL_POW_LE is BEAL_FULL_POW followed by BEAL_FULL_MONO, the form    *)
(* the callers use; BEAL_LOG_HT_PERM: the height does not depend on the      *)
(* order.                                                                    *)
(* In BEAL_FULL_POW the hypothesis 0 < a is needed (0 EXP k = 0 for k > 0,   *)
(* and beal_full k 0 fails for k > 0).                                       *)
(* ========================================================================= *)

let BEAL_FULL_MONO = prove
 (`!k m a. beal_full k a /\ m <= k ==> beal_full m a`,
  REWRITE_TAC[beal_full] THEN MESON_TAC[LE_TRANS]);;

let BEAL_FULL_POW = prove
 (`!a k. 0 < a ==> beal_full k (a EXP k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_full] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INDEX_EXP] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
  SUBGOAL_THEN `~(index p a = 0)` MP_TAC THENL
   [REWRITE_TAC[INDEX_EQ_0] THEN
    ASM_MESON_TAC[PRIME_DIVEXP; PRIME_1; LT_REFL];
    SPEC_TAC(`index p a`,`e:num`) THEN GEN_TAC THEN DISCH_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `k = k * 1`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let BEAL_FULL_POW_LE = prove
 (`!a k n. 0 < a /\ k <= n ==> beal_full k (a EXP n)`,
  MESON_TAC[BEAL_FULL_POW; BEAL_FULL_MONO]);;

let BEAL_PRIMITIVE_SUM_BAC = prove
 (`!a b c. beal_primitive_sum a b c ==> beal_primitive_sum b a c`,
  ASM_SMT_TAC[beal_primitive_sum; COPRIME_SYM]);;

let BEAL_PRIMITIVE_SUM_ACB = prove
 (`!a b c. beal_primitive_sum a b c ==> beal_primitive_sum a c b`,
  ASM_SMT_TAC[beal_primitive_sum; COPRIME_SYM]);;

let BEAL_PRIMITIVE_SUM_BCA = prove
 (`!a b c. beal_primitive_sum a b c ==> beal_primitive_sum b c a`,
  MESON_TAC[BEAL_PRIMITIVE_SUM_BAC; BEAL_PRIMITIVE_SUM_ACB]);;

let BEAL_PRIMITIVE_SUM_CAB = prove
 (`!a b c. beal_primitive_sum a b c ==> beal_primitive_sum c a b`,
  MESON_TAC[BEAL_PRIMITIVE_SUM_BAC; BEAL_PRIMITIVE_SUM_ACB]);;

let BEAL_PRIMITIVE_SUM_CBA = prove
 (`!a b c. beal_primitive_sum a b c ==> beal_primitive_sum c b a`,
  MESON_TAC[BEAL_PRIMITIVE_SUM_BAC; BEAL_PRIMITIVE_SUM_ACB]);;

let BEAL_PRIMITIVE_SUM_A_LE = prove
 (`!a b c. beal_primitive_sum a b c ==> a <= b + c`,
  REWRITE_TAC[beal_primitive_sum] THEN ARITH_TAC);;

let BEAL_LOG_HT_PERM = prove
 (`!a b c. beal_log_ht b a c = beal_log_ht a b c /\
           beal_log_ht a c b = beal_log_ht a b c /\
           beal_log_ht b c a = beal_log_ht a b c /\
           beal_log_ht c a b = beal_log_ht a b c /\
           beal_log_ht c b a = beal_log_ht a b c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_log_ht] THEN
  ASM_SMT_TAC[]);;

let BEAL_PRIMITIVE_SUM_LOGB_LE = prove
 (`!a b c. beal_primitive_sum a b c ==> log(&b) <= beal_log_ht a b c`,
  ASM_SMT_TAC[beal_primitive_sum; beal_log_ht; LOG_MONO_LE_IMP]);;

let BEAL_PRIMITIVE_SUM_LOGC_LE = prove
 (`!a b c. beal_primitive_sum a b c ==> log(&c) <= beal_log_ht a b c`,
  ASM_SMT_TAC[beal_primitive_sum; beal_log_ht; LOG_MONO_LE_IMP]);;
