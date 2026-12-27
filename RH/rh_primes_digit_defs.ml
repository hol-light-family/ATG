(* ========================================================================= *)
(* Widths, digit primes and their residue maps, for K = Q: shared data.      *)
(*                                                                           *)
(* Encoding (K = Q, ring of integers Z):                                     *)
(*  - The width bound (a bound at every ring map to C) is stated for         *)
(*    integers: the only ring map from Z to C is the inclusion, so           *)
(*    rh_width_le x h is abs(real_of_int x) <= exp h.                        *)
(*  - rh_digit_cost q is log q divided by the degree of Q over Q, that is    *)
(*    log q.                                                                 *)
(*  - A digit prime over Q is a prime q with the canonical data, which are   *)
(*    functions of q:                                                        *)
(*      p           the ideal qZ (not represented: p^j is qZ^j = q^j Z),     *)
(*      beta j      rh_digit_prime_beta q j = q^j (an integer),              *)
(*      red j       rh_digit_prime_red q j x = x rem q^j, a ring map from    *)
(*                  integer_ring to integer_mod_ring (q^j) (carrier the      *)
(*                  integers 0 .. q^j - 1),                                  *)
(*      rep j       rh_digit_prime_rep q j x = x rem q^j (representatives),  *)
(*      cc          rh_digit_prime_cc q = 1.                                 *)
(*    rh_digit_prime q is the conjunction of the conditions on these data    *)
(*    (q is prime, beta 0 is 1, beta j generates p^j, the kernel of red j    *)
(*    is p^j, red j (rep j x) = x, 0 < cc, the width bounds for rep j x and  *)
(*    beta j, the lower bound for beta j), with the two conditions on p^j    *)
(*    as divisibility statements, and of the ring-map property of red j.     *)
(*    It holds exactly for the primes (RH_DIGIT_PRIME, below).               *)
(*  - That there are arbitrarily large digit primes is not a constant        *)
(*    here: it is the statement of the theorem RH_HAS_DIGIT_PRIMES in        *)
(*    RH/rh_primes_digit_exists.ml.                                          *)
(*  - Derived data: rh_digit_prime_c q is the digit cost of q,               *)
(*    rh_digit_prime_alpha q is beta 1, rh_digit_prime_res q x is x rem q    *)
(*    and rh_digit_prime_rep_one q is rep 1.                                 *)
(*                                                                           *)
(* Overload priority: prioritize_int (stated in the preamble).               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/prime.ml";;
needs "Library/ringtheory.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Widths of integers: the second argument is a log width.                   *)
(* ------------------------------------------------------------------------- *)

let rh_width_le = new_definition
 `rh_width_le (x:int) (h:real) <=> abs(real_of_int x) <= exp h`;;

(* ------------------------------------------------------------------------- *)
(* Main-term log width per digit.                                            *)
(* ------------------------------------------------------------------------- *)

let rh_digit_cost = new_definition
 `rh_digit_cost (q:num) = log(&q)`;;

(* ------------------------------------------------------------------------- *)
(* The canonical data of a digit prime over Q.                               *)
(* ------------------------------------------------------------------------- *)

let rh_digit_prime_beta = new_definition
 `rh_digit_prime_beta (q:num) (j:num) = (&q:int) pow j`;;

let rh_digit_prime_red = new_definition
 `rh_digit_prime_red (q:num) (j:num) (x:int) = x rem &(q EXP j)`;;

let rh_digit_prime_rep = new_definition
 `rh_digit_prime_rep (q:num) (j:num) (x:int) = x rem &(q EXP j)`;;

let rh_digit_prime_cc = new_definition
 `rh_digit_prime_cc (q:num) = &1:real`;;

(* ------------------------------------------------------------------------- *)
(* Digit primes over Q: the conditions on the canonical data.                *)
(* ------------------------------------------------------------------------- *)

let rh_digit_prime = new_definition
 `rh_digit_prime (q:num) <=>
        prime q /\
        rh_digit_prime_beta q 0 = &1 /\
        (!j x. rh_digit_prime_beta q j divides x <=> &(q EXP j) divides x) /\
        (!j. ring_homomorphism(integer_ring,integer_mod_ring(q EXP j))
                              (rh_digit_prime_red q j)) /\
        (!j x. rh_digit_prime_red q j x = &0 <=> &(q EXP j) divides x) /\
        (!j x. x IN ring_carrier(integer_mod_ring(q EXP j))
               ==> rh_digit_prime_red q j (rh_digit_prime_rep q j x) = x) /\
        &0 < rh_digit_prime_cc q /\
        (!j x. rh_width_le (rh_digit_prime_rep q j x)
                           (&j * rh_digit_cost q + rh_digit_prime_cc q)) /\
        (!j. rh_width_le (rh_digit_prime_beta q j)
                         (&j * rh_digit_cost q + rh_digit_prime_cc q)) /\
        (!j. exp(&j * rh_digit_cost q - rh_digit_prime_cc q) <=
             abs(real_of_int(rh_digit_prime_beta q j)))`;;

(* ------------------------------------------------------------------------- *)
(* Over Q every prime carries the canonical digit-prime data.                *)
(* ------------------------------------------------------------------------- *)

let RH_DIGIT_PRIME_REM_BOUNDS = prove
 (`!n x:int. ~(n = 0)
             ==> &0 <= real_of_int(x rem &n) /\ real_of_int(x rem &n) < &n`,
  ASM_SMT_TAC[]);;

let RH_DIGIT_PRIME_EXP_LOG_POW = prove
 (`!q j. ~(q = 0) ==> exp(&j * log(&q)) = &(q EXP j)`,
  ASM_SMT_TAC[REAL_EXP_N; REAL_OF_NUM_POW; EXP_LOG]);;

let RH_DIGIT_PRIME = prove
 (`!q. rh_digit_prime q <=> prime q`,
  GEN_TAC THEN REWRITE_TAC[rh_digit_prime] THEN
  EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 <= exp(&1)` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1:real` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_digit_prime_beta; rh_digit_prime_red; rh_digit_prime_rep;
    rh_digit_prime_cc; rh_digit_cost; rh_width_le; INT_OF_NUM_POW; INT_REM_EQ_0;
    INT_REM_REM; GSYM INTEGER_MOD_RING_CARRIER_REM_EQ; REAL_LT_01;
    int_of_num_th; REAL_EXP_ADD; REAL_EXP_SUB; RH_DIGIT_PRIME_EXP_LOG_POW;
    REAL_ABS_NUM; EXP; PRIME_IMP_NZ] THEN REPEAT CONJ_TAC THEN
    REPEAT GEN_TAC THENL
   [SUBGOAL_THEN `rh_digit_prime_red q j =
                  ring_of_int(integer_mod_ring(q EXP j))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; INTEGER_MOD_RING_OF_INT; rh_digit_prime_red];
      MESON_TAC[RING_EPIMORPHISM_INTEGER_MOD_RING; ring_epimorphism]];
    MP_TAC(SPECL [`q EXP j`; `x:int`] RH_DIGIT_PRIME_REM_BOUNDS) THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&(q EXP j):real` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ASM_SMT_TAC[REAL_LE_LMUL];
    ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_MUL_RID; REAL_LE_LMUL;
      REAL_POS]]);;

(* ------------------------------------------------------------------------- *)
(* Derived data.                                                             *)
(* ------------------------------------------------------------------------- *)

let rh_digit_prime_c = new_definition
 `rh_digit_prime_c (q:num) = rh_digit_cost q`;;

let rh_digit_prime_alpha = new_definition
 `rh_digit_prime_alpha (q:num) = rh_digit_prime_beta q 1`;;

let rh_digit_prime_res = new_definition
 `rh_digit_prime_res (q:num) (x:int) = x rem &q`;;

let rh_digit_prime_rep_one = new_definition
 `rh_digit_prime_rep_one (q:num) (x:int) = rh_digit_prime_rep q 1 x`;;
