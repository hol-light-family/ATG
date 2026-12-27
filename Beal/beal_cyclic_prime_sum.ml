(* ========================================================================= *)
(* Beal's conjecture, the bridge: convenience lemmas for sums over the       *)
(* primes and for the valuation.                                             *)
(*                                                                           *)
(*   beal_cyclic_has_prime_sum f x   f:num->real has finite support on the   *)
(*                                   primes and beal_cyclic_prime_sum f = x; *)
(*                                   only the values of f at the primes      *)
(*                                   matter                                  *)
(*   BEAL_CYCLIC_HAS_PRIME_SUM_ZERO, _ADD, _NEG, _SUB, _CONST_MUL,           *)
(*   _DIV_CONST, _FACTORIZATION, _SINGLE, _ONE, _TWO, _THREE                 *)
(*                                   its rules                               *)
(*   BEAL_VEXACT_PAD_VAL, BEAL_JEXACT_PAD_VAL                                *)
(*                                   the valuation function on exact         *)
(*                                   valuations                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_CYCLIC_HAS_PRIME_SUM_FACTORIZATION (the exponent of p in n is      *)
(*   index p n) has the hypothesis ~(n = 0): log(&0) is not specified in HOL *)
(*   Light. Every use has n positive.                                        *)
(* - BEAL_CYCLIC_HAS_PRIME_SUM_SINGLE: the function is                       *)
(*   \q. if q = p then x else &0.                                            *)
(*                                                                           *)
(* Proofs. The HOL sum over the infinite set of the primes is the sum over   *)
(* the support when that is finite (SUM_ADD_GEN, SUM_LMUL, SUM_NEG, SUM_EQ,  *)
(* SUM_DELTA, SUM_SUPERSET hold in that generality); the support of          *)
(* p |-> f p log p on the primes is that of f, since log p is not 0 at a     *)
(* prime (BEAL_CYCLIC_PRIME_SUM_LOG_NZ and BEAL_CYCLIC_PRIME_SUM_SUPPORT).   *)
(* The factorization is PRIME_FACTORIZATION (Library/prime.ml) with          *)
(* LOG_PRODUCT and LOG_POW; the two statements on the valuation are          *)
(* BEAL_VEXACT_NE, BEAL_VEXACT_LOG_EQ.                                       *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_global.ml, Beal/beal_cyclic_jets_valuation.ml.   *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 18 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_valuation.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_cyclic_global.ml";;

prioritize_real();;
prioritize_num();;

let beal_cyclic_has_prime_sum = new_definition
 `beal_cyclic_has_prime_sum (f:num->real) (x:real) <=>
        FINITE {p | prime p /\ ~(f p = &0)} /\
        beal_cyclic_prime_sum f = x`;;

(* Two lemmas on the support: at a prime the logarithm is not zero, so the   *)
(* support of p |-> f p * log p on the primes is that of f.                  *)

let BEAL_CYCLIC_PRIME_SUM_LOG_NZ = prove
 (`!p. prime p ==> &0 < log(&p) /\ ~(log(&p) = &0)`,
  ASM_SMT_TAC[PRIME_GE_2; LOG_POS_LT]);;

let BEAL_CYCLIC_PRIME_SUM_SUPPORT = prove
 (`!f:num->real.
        {p | p IN {p | prime p} /\ ~(f p * log(&p) = &0)} =
        {p | prime p /\ ~(f p = &0)}`,
  ASM_SMT_TAC[REAL_ENTIRE;
    BEAL_CYCLIC_PRIME_SUM_LOG_NZ]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_ZERO = prove
 (`beal_cyclic_has_prime_sum (\p. &0) (&0)`,
  REWRITE_TAC[beal_cyclic_has_prime_sum; beal_cyclic_prime_sum;
              REAL_MUL_LZERO; SUM_0; EMPTY_GSPEC; FINITE_EMPTY]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_ADD = prove
 (`!f g x y.
        beal_cyclic_has_prime_sum f x /\ beal_cyclic_has_prime_sum g y
        ==> beal_cyclic_has_prime_sum (\p. f p + g p) (x + y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_has_prime_sum; beal_cyclic_prime_sum] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_UNION];
    ASM_SIMP_TAC[REAL_ADD_RDISTRIB; SUM_ADD_GEN;
      BEAL_CYCLIC_PRIME_SUM_SUPPORT]]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_NEG = prove
 (`!f x. beal_cyclic_has_prime_sum f x
         ==> beal_cyclic_has_prime_sum (\p. --(f p)) (--x)`,
  ASM_SIMP_TAC[beal_cyclic_has_prime_sum; beal_cyclic_prime_sum; REAL_NEG_EQ_0;
    REAL_MUL_LNEG; SUM_NEG]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_SUB = prove
 (`!f g x y.
        beal_cyclic_has_prime_sum f x /\ beal_cyclic_has_prime_sum g y
        ==> beal_cyclic_has_prime_sum (\p. f p - g p) (x - y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_sub] THEN
  ASM_SMT_TAC[BEAL_CYCLIC_HAS_PRIME_SUM_ADD; BEAL_CYCLIC_HAS_PRIME_SUM_NEG]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_CONST_MUL = prove
 (`!f x r. beal_cyclic_has_prime_sum f x
           ==> beal_cyclic_has_prime_sum (\p. r * f p) (r * x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_has_prime_sum; beal_cyclic_prime_sum] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL]]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_DIV_CONST = prove
 (`!f x r. beal_cyclic_has_prime_sum f x
           ==> beal_cyclic_has_prime_sum (\p. f p / r) (x / r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:num->real`; `x:real`; `inv r:real`]
    BEAL_CYCLIC_HAS_PRIME_SUM_CONST_MUL) THEN
  ASM_REWRITE_TAC[real_div; REAL_MUL_AC]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_FACTORIZATION = prove
 (`!n. ~(n = 0)
       ==> beal_cyclic_has_prime_sum (\p. &(index p n)) (log(&n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cyclic_has_prime_sum; beal_cyclic_prime_sum] THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ p divides n}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_SPECIAL_DIVISORS]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[INDEX_EQ_0];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum {p | prime p /\ p divides n} (\p. &(index p n) * log(&p))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_SUPERSET; INDEX_ZERO];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP PRIME_FACTORIZATION th)]) THEN
  ASM_SMT_TAC[REAL_OF_NUM_NPRODUCT; LOG_PRODUCT; EXP_LT_0; PRIME_IMP_NZ;
    SUM_EQ; REAL_OF_NUM_POW; LOG_POW]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_SINGLE = prove
 (`!p x. prime p
         ==> beal_cyclic_has_prime_sum (\q. if q = p then x else &0)
                                       (x * log(&p))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cyclic_has_prime_sum; beal_cyclic_prime_sum] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num}` THEN
    ASM_SMT_TAC[FINITE_SING];
    SUBGOAL_THEN
     `(\q. (if q = p then x else &0) * log(&q)) =
      (\q. if q = p then x * log(&p) else &0)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ASM_REWRITE_TAC[SUM_DELTA; IN_ELIM_THM]]]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_ONE = prove
 (`!p. prime p
       ==> beal_cyclic_has_prime_sum (\q. if q = p then &1 else &0)
                                     (log(&p))`,
  ASM_SMT_TAC[BEAL_CYCLIC_HAS_PRIME_SUM_SINGLE]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_TWO = prove
 (`beal_cyclic_has_prime_sum (\q. if q = 2 then &1 else &0) (log(&2))`,
  MATCH_MP_TAC BEAL_CYCLIC_HAS_PRIME_SUM_ONE THEN REWRITE_TAC[PRIME_2]);;

let BEAL_CYCLIC_HAS_PRIME_SUM_THREE = prove
 (`beal_cyclic_has_prime_sum (\q. if q = 3 then &1 else &0) (log(&3))`,
  MATCH_MP_TAC BEAL_CYCLIC_HAS_PRIME_SUM_ONE THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The valuation function on exact valuations.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_VEXACT_PAD_VAL = prove
 (`!p f x c. beal_pabs p f /\ beal_vexact p f x c
             ==> beal_cyclic_pad_val p f x = c`,
  ASM_SMT_TAC[beal_cyclic_pad_val; BEAL_VEXACT_NE; BEAL_VEXACT_LOG_EQ]);;

let BEAL_JEXACT_PAD_VAL = prove
 (`!p f x c d. beal_pabs p f /\ beal_jexact p f x c d
               ==> beal_cyclic_pad_val p f x = c`,
  REWRITE_TAC[beal_jexact] THEN MESON_TAC[BEAL_VEXACT_PAD_VAL]);;
