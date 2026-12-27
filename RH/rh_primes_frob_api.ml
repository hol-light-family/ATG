(* ========================================================================= *)
(* Elementary API for the Frobenius data of Q: the places above a prime,     *)
(* bounds for rh_primes_prime_weight, and the identity Frobenius detecting   *)
(* split primes.                                                             *)
(*                                                                           *)
(* The case K = Q (see RH/rh_primes_frob.ml):                                *)
(*  - There is one place above each prime (RH_PRIMES_FROB_PLACES);           *)
(*    RH_PRIMES_MASS_ONE gives rh_primes_mass p (1 if rh_primes_splits p,    *)
(*    else 0).                                                               *)
(*  - RH_PRIMES_FERMAT_INT is Fermat's little theorem;                       *)
(*    RH_PRIMES_IS_FROB says that every prime is unramified with trivial     *)
(*    Frobenius.                                                             *)
(*  - RH_PRIMES_PRIME_WEIGHT_EQ: rh_primes_prime_weight p is                 *)
(*    rh_primes_d_log p at primes.                                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "RH/rh_primes_frob.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Fermat's little theorem for all integers (RH_PRIMES_FERMAT_INT).          *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_FERMAT_NUM = prove
 (`!p n. prime p ==> (n EXP p == n) (mod p)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `coprime(n,p)` THENL
   [MP_TAC(SPECL [`n:num`; `p:num`] FERMAT_LITTLE_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n EXP p = n * n EXP (p - 1)` SUBST1_TAC THENL
     [ASM_SMT_TAC[EXP; PRIME_GE_2];
      CONV_TAC NUMBER_RULE];
    SUBGOAL_THEN `p divides n` MP_TAC THENL
     [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `~(p = 0)` MP_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SPEC_TAC(`p:num`,`p:num`) THEN INDUCT_TAC THEN REWRITE_TAC[NOT_SUC; EXP] THEN
    CONV_TAC NUMBER_RULE]);;

let RH_PRIMES_INT_CONG_POW = prove
 (`!n x y k. (x == y) (mod n) ==> ((x:int) pow k == y pow k) (mod n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[INT_POW] THENL
   [CONV_TAC INTEGER_RULE;
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE]);;

let RH_PRIMES_FERMAT_INT = prove
 (`!p x:int. prime p ==> &p divides x pow p - x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?n. (x:int) rem &p = &n` (X_CHOOSE_TAC `n:num`) THENL
   [EXISTS_TAC `num_of_int((x:int) rem &p)` THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `((x:int) == &n) (mod &p)` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:int) rem &p = &n` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_CONG_RREM] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRIMES_FERMAT_NUM) THEN
  ASM_REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_POW] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:num` o MATCH_MP RH_PRIMES_INT_CONG_POW) THEN
  UNDISCH_TAC `((x:int) == &n) (mod &p)` THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius data of Q.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_IS_FROB = prove
 (`!v. rh_primes_is_frob v <=> prime v`,
  GEN_TAC THEN REWRITE_TAC[rh_primes_is_frob] THEN
  EQ_TAC THEN SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:int` o MATCH_MP RH_PRIMES_FERMAT_INT) THEN
  CONV_TAC INTEGER_RULE);;

let RH_PRIMES_FROB_PLACES = prove
 (`!p. prime p ==> rh_primes_frob_places p = {p}`,
  REWRITE_TAC[EXTENSION; rh_primes_frob_places; IN_ELIM_THM; IN_SING;
              RH_PRIMES_IS_FROB] THEN
  MESON_TAC[]);;

let RH_PRIMES_MASS_ONE = prove
 (`!p. rh_primes_mass p = if rh_primes_splits p then &1 else &0`,
  GEN_TAC THEN REWRITE_TAC[rh_primes_mass; rh_primes_splits] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RH_PRIMES_FROB_PLACES; SUM_SING] THEN
  SUBGOAL_THEN `rh_primes_frob_places p = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; rh_primes_frob_places; IN_ELIM_THM; NOT_IN_EMPTY;
                RH_PRIMES_IS_FROB] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SUM_CLAUSES]]);;

let RH_PRIMES_D_LOG_POS = prove
 (`!p. prime p ==> &0 < rh_primes_d_log p`,
  ASM_SMT_TAC[PRIME_GE_2; rh_primes_d_log; REAL_LT_MUL; REAL_LT_DIV; REAL_POW_LT;
    LOG_POS_LT]);;

let RH_PRIMES_PRIME_WEIGHT_EQ = prove
 (`!p. prime p ==> rh_primes_prime_weight p = rh_primes_d_log p`,
  SIMP_TAC[rh_primes_prime_weight; RH_PRIMES_MASS_ONE; rh_primes_splits;
           REAL_MUL_LID]);;

let RH_PRIMES_PRIME_WEIGHT_NONNEG = prove
 (`!p. prime p ==> &0 <= rh_primes_prime_weight p`,
  SIMP_TAC[RH_PRIMES_PRIME_WEIGHT_EQ; RH_PRIMES_D_LOG_POS; REAL_LT_IMP_LE]);;

let RH_PRIMES_PRIME_WEIGHT_LE = prove
 (`!p. prime p ==> rh_primes_prime_weight p <= log(&p) / &p`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_PRIMES_PRIME_WEIGHT_EQ] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `&2 <= (&p:real)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  REWRITE_TAC[rh_primes_d_log] THEN
  SUBGOAL_THEN `((&p:real) - &1) / &p pow 2 * log(&p) =
                ((&p - &1) / &p) * (log(&p) / &p)` SUBST1_TAC THENL
   [UNDISCH_TAC `&2 <= (&p:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_LDIV_EQ; REAL_LE_DIV; LOG_POS_LT]);;
