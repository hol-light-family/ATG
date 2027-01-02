(* ========================================================================= *)
(* Powerful terms of x^n - 1 and of the Fibonacci sequence, from the abc     *)
(* conjecture.                                                               *)
(*                                                                           *)
(*   ABC_APP_POWERFUL_POWER_MINUS_ONE                                        *)
(*     |- FINITE {(x,n) | x,n |                                              *)
(*                2 <= x /\ 3 <= n /\                                        *)
(*                !p. prime p /\ p divides x EXP n - 1                       *)
(*                    ==> p EXP 2 divides x EXP n - 1}                       *)
(*   ABC_APP_POWERFUL_MERSENNE                                               *)
(*     |- !a. 2 <= a                                                         *)
(*            ==> FINITE {n | !p. prime p /\ p divides a EXP n - 1           *)
(*                                ==> p EXP 2 divides a EXP n - 1}           *)
(*   ABC_APP_POWERFUL_FIBONACCI                                              *)
(*     |- FINITE {n | !p. prime p /\ p divides fib n                         *)
(*                        ==> p EXP 2 divides fib n}                         *)
(*                                                                           *)
(* In words: a natural number is powerful if p^2 divides it for every prime  *)
(* p that divides it. Only finitely many of the numbers x^n - 1 with x >= 2  *)
(* and n >= 3 are powerful, all bases and all exponents at once; for every   *)
(* a >= 2 only finitely many terms of the sequence a^n - 1 are powerful;     *)
(* and only finitely many Fibonacci numbers are powerful. The statements     *)
(* have no hypothesis: they are consequences of the abc conjecture, which    *)
(* is a theorem of this repository (ABC_RATIONAL_REDUCTION of                *)
(* ABC/abc_rational_deduction.ml), cited here through                        *)
(* ABC_APP_CONSECUTIVE_RADICALS of Extras/abc_app_full_numbers.ml and        *)
(* ABC_APP_HALL_ABC of Extras/abc_app_hall.ml. They are not effective: the   *)
(* bounds come from the constant of the abc theorem, which is only said to   *)
(* exist, and no list of the powerful terms is given.                        *)
(*                                                                           *)
(* The source is P. Ribenboim and P. G. Walsh, "The ABC conjecture and the   *)
(* powerful part of terms in binary recurring sequences", Journal of Number  *)
(* Theory 74 (1999), 134-147: the sequences a^n - 1 and fib are binary       *)
(* recurring sequences. Their paper is about the powerful part of the terms  *)
(* of such sequences in general; what is proved here is the finiteness of    *)
(* the powerful terms of these two kinds of sequences only, and the first    *)
(* theorem, which is uniform in the base. In the first theorem the exponent  *)
(* 2 must be left out: the solutions of x^2 - 8 y^2 = 1 give infinitely      *)
(* many powerful numbers x^2 - 1 = 8 y^2 (8, 288, 9800). For one exponent    *)
(* n >= 3 the finiteness in x is a case of ABC_APP_POWERFUL_VALUES_GENERAL   *)
(* of Extras/abc_app_powerful_values.ml (a polynomial with three simple      *)
(* roots has finitely many powerful values at the integers), and             *)
(* ABC_APP_MERSENNE_PRIME_FACTOR of Extras/abc_app_mersenne.ml is about the  *)
(* largest prime factor of 2^n - 1. The Fibonacci numbers 0, 1, 8 and 144    *)
(* are powerful. They are the perfect powers among the Fibonacci numbers     *)
(* (Y. Bugeaud, M. Mignotte and S. Siksek (2006)); that the perfect powers   *)
(* among them are finitely many is known without any hypothesis, and in      *)
(* HOL Light it is FIBONACCI_PERFECT_POWERS_FINITE of                        *)
(* Baker/perfect_powers.ml. A powerful number need not be a perfect power,   *)
(* and the theorem here rests on the abc conjecture.                         *)
(*                                                                           *)
(* In the statements:                                                        *)
(*                                                                           *)
(* - x, n, a and p are natural numbers. The subtraction of natural numbers   *)
(*   is cut off at 0; for x >= 2 and n >= 1 the term x EXP n - 1 is the      *)
(*   number x^n - 1 >= 1.                                                    *)
(* - That p EXP 2 divides m for every prime p that divides m says that m is  *)
(*   powerful. The numbers 0 and 1 satisfy it, so the set of the second      *)
(*   theorem has n = 0, and the set of the third has n = 0, 1 and 2.         *)
(* - fib (Examples/gcdrecurrence.ml of HOL Light) is the Fibonacci           *)
(*   sequence: fib 0 = 0, fib 1 = 1 and fib(n + 2) = fib(n + 1) + fib n.     *)
(* - abc_radical m (ABC/abc_basic.ml) is the radical of m, the product of    *)
(*   the primes that divide m, written rad(m) below.                         *)
(*                                                                           *)
(* The route.                                                                *)
(* - The numbers x^n - 1 (ABC_APP_POWERFUL_POWER_MINUS_ONE). Let x >= 2,     *)
(*   n >= 3 and x^n - 1 be powerful. Then rad(x^n - 1)^2 <= x^n - 1          *)
(*   (ABC_APP_RADICAL_POWERFUL of Extras/abc_app_restored.ml), and           *)
(*   rad(x^n)^3 = rad(x)^3 <= x^3 <= x^n (ABC_APP_RADICAL_POW,               *)
(*   ABC_APP_RADICAL_LE of the same file). As 1/2 + 1/3 < 1, the number      *)
(*   x^n - 1 is at most the bound N of ABC_APP_CONSECUTIVE_RADICALS, which   *)
(*   does not depend on x and n. So x^n <= N + 1, hence x <= N + 1 and       *)
(*   n <= N + 1 (ABC_APP_FC_EXP_BOUND of Extras/abc_app_fermat_catalan.ml),  *)
(*   and the pairs lie in a box (ABC_APP_FINITE_BOX2 of                      *)
(*   Extras/abc_app_restored.ml).                                            *)
(* - The sequence a^n - 1 (ABC_APP_POWERFUL_MERSENNE). The n >= 3 of the     *)
(*   set are second coordinates of pairs of the first theorem.               *)
(* - The Lucas numbers (FIB_LUCAS_IDENTITY, FIB_LUCAS_SQUARE). The number    *)
(*   L = 2 fib(n + 1) - fib n is the n-th Lucas number, and by induction     *)
(*     L^2 = 5 fib(n)^2 + 4 (-1)^n.                                          *)
(*   So 5 fib(n)^2 + 4 or 5 fib(n)^2 - 4 is a square, for every n.           *)
(* - The growth (FIB_LOWER_BOUND). n <= fib n + 1, as the sequence           *)
(*   increases from n = 2 on (FIB_INCREASES_LT of                            *)
(*   Examples/gcdrecurrence.ml).                                             *)
(* - The radical (ABC_APP_POWERFUL_LUCAS_RADICAL). Let f >= 1, and let       *)
(*   5 f^2 + 4 = m^2 or m^2 + 4 = 5 f^2. Then m >= 1 and m <= 3 f. The abc   *)
(*   conjecture in the form ABC_APP_HALL_ABC (no coprimality; the summand 4  *)
(*   enters as a factor) gives, for every e > 0 and the larger side c of     *)
(*   either equation,                                                        *)
(*     f^2 <= c < K (20 rad(f) m)^(1 + e) <= K (60 rad(f) f)^(1 + e),        *)
(*   as the primes that divide 5 f^2 divide 5 rad(f)                         *)
(*   (ABC_APP_PRIME_DIVIDES_RADICAL of ABC/abc_app_lib.ml) and those that    *)
(*   divide m^2 divide m. Hence f^(1 - e) < K 60^(1 + e) rad(f)^(1 + e).     *)
(*   (Extras/abc_app_wall_sun_sun.ml uses this lemma with e = 1/50.)         *)
(* - The bound (ABC_APP_POWERFUL_LUCAS_BOUND). Let f be powerful as well.    *)
(*   Then rad(f)^2 <= f (ABC_APP_RADICAL_POWERFUL), and the last step with   *)
(*   e = 1/6 gives, in logarithms,                                           *)
(*     (5/6) log f < log K + (7/6) log rad(f) <= log K + (7/12) log f,       *)
(*   so that log f < 4 log K.                                                *)
(* - The Fibonacci numbers (ABC_APP_POWERFUL_FIBONACCI). If fib n is         *)
(*   powerful, then fib n is at most the bound B of the last step, and       *)
(*   n <= fib n + 1 <= B + 1.                                                *)
(*                                                                           *)
(* The three lemmas on fib use HOL Light's library alone; the other          *)
(* theorems use the abc conjecture.                                          *)
(*                                                                           *)
(* The file needs the proof of the abc conjecture with the library for its   *)
(* applications (ABC/abc_basic.ml: ABC_RADICAL_POS; ABC/abc_app_lib.ml:      *)
(* ABC_APP_PRIME_DIVIDES_RADICAL; Extras/abc_app_restored.ml: the three      *)
(* radical lemmas above and ABC_APP_FINITE_BOX2;                             *)
(* Extras/abc_app_fermat_catalan.ml: ABC_APP_FC_LE_EXP,                      *)
(* ABC_APP_FC_EXP_BOUND; Extras/abc_app_hall.ml: ABC_APP_HALL_ABC;           *)
(* Extras/abc_app_full_numbers.ml: ABC_APP_CONSECUTIVE_RADICALS), and of     *)
(* HOL Light Library/prime.ml (PRIME_DIVPROD_EQ, PRIME_DIVEXP,               *)
(* PRIME_DIVEXP_EQ), Multivariate/transcendentals.ml (log and the powers     *)
(* x rpow t of real numbers) and Examples/gcdrecurrence.ml (fib with         *)
(* FIB_EQ_0, FIB_INCREASES_LE, FIB_INCREASES_LT). Priority: num. At its end  *)
(* the file hides the names fib, pellx and pelly of                          *)
(* Examples/gcdrecurrence.ml again; after its needs lines it makes fib       *)
(* visible, for a second reading.                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
type_invention_error := false;;
needs "ABC/abc_app_lib.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored.ml";;
type_invention_error := false;;
needs "Extras/abc_app_fermat_catalan.ml";;
type_invention_error := false;;
needs "Extras/abc_app_hall.ml";;
type_invention_error := false;;
needs "Extras/abc_app_full_numbers.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Examples/gcdrecurrence.ml";;

(* The name fib is made visible (the file hides it again at its end), so     *)
(* that the file can be read a second time in one session.                   *)
unhide_constant "fib";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Powerful numbers x^n - 1.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The pairs (x,n) with x >= 2, n >= 3 and x^n - 1 powerful are finitely     *)
(* many: x^n - 1 and x^n are consecutive numbers with rad(x^n - 1)^2 and     *)
(* rad(x^n)^3 at most the numbers themselves.                                *)

let ABC_APP_POWERFUL_POWER_MINUS_ONE = prove
 (`FINITE {(x,n) | x,n |
           2 <= x /\ 3 <= n /\
           !p. prime p /\ p divides x EXP n - 1
               ==> p EXP 2 divides x EXP n - 1}`,
  X_CHOOSE_TAC `N:num` ABC_APP_CONSECUTIVE_RADICALS THEN
  MATCH_MP_TAC ABC_APP_FINITE_BOX2 THEN EXISTS_TAC `N + 1` THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `n:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_APP_FC_EXP_BOUND THEN
  ASM_SIMP_TAC[ARITH_RULE `3 <= n ==> ~(n = 0)`] THEN
  SUBGOAL_THEN `1 < x EXP n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:num`; `n:num`] ABC_APP_FC_LE_EXP) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `y - 1 <= N ==> y <= N + 1`) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`2`; `3`] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 < y ==> (y - 1) + 1 = y`; ARITH_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_APP_RADICAL_POWERFUL THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    TRANS_TAC LE_TRANS `x EXP 3` THEN CONJ_TAC THENL
     [MATCH_MP_TAC EXP_MONO_LE_IMP THEN
      ASM_SIMP_TAC[ABC_APP_RADICAL_POW; ARITH_RULE `3 <= n ==> ~(n = 0)`] THEN
      MATCH_MP_TAC ABC_APP_RADICAL_LE THEN ASM_ARITH_TAC;
      REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]]);;

(* For a fixed base a >= 2: the exponents n >= 3 are second coordinates of   *)
(* pairs of the set above.                                                   *)

let ABC_APP_POWERFUL_MERSENNE = prove
 (`!a. 2 <= a
       ==> FINITE {n | !p. prime p /\ p divides a EXP n - 1
                           ==> p EXP 2 divides a EXP n - 1}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `(0..2) UNION
    IMAGE SND {(x,n) | x,n |
               2 <= x /\ 3 <= n /\
               !p. prime p /\ p divides x EXP n - 1
                   ==> p EXP 2 divides x EXP n - 1}` THEN
  SIMP_TAC[FINITE_UNION; FINITE_NUMSEG; FINITE_IMAGE;
           ABC_APP_POWERFUL_POWER_MINUS_ONE] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_NUMSEG; IN_IMAGE; IN_ELIM_THM;
              EXISTS_PAIR_THM; IN_ELIM_PAIR_THM; LE_0] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n <= 2` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `n:num`] THEN ASM_REWRITE_TAC[SND] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Fibonacci numbers and the Lucas numbers.                              *)
(* ------------------------------------------------------------------------- *)

(* L^2 = 5 fib(n)^2 + 4 (-1)^n for the Lucas number                          *)
(* L = 2 fib(n + 1) - fib n, over the real numbers. It is a case of          *)
(* LUCAS_SEQUENCE_SQUARE_IDENTITY of Baker/perfect_powers.ml of HOL Light    *)
(* (the sequences with w(n + 2) = P w(n + 1) - Q w(n); here P = 1 and        *)
(* Q = -1), a file that is not read here: it stands on the whole of          *)
(* Baker's method.                                                           *)

let FIB_LUCAS_IDENTITY = prove
 (`!n. (&2 * &(fib(n + 1)) - &(fib n):real) pow 2 =
       &5 * &(fib n) pow 2 + &4 * --(&1) pow n`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; fib] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[ADD1; ARITH_RULE `(n + 1) + 1 = n + 2`; fib;
                GSYM REAL_OF_NUM_ADD; REAL_POW_ADD; REAL_POW_1] THEN
    CONV_TAC REAL_RING]);;

(* In natural numbers: 5 fib(n)^2 + 4 or 5 fib(n)^2 - 4 is a square.         *)

let FIB_LUCAS_SQUARE = prove
 (`!n. ?m. 5 * fib n EXP 2 + 4 = m EXP 2 \/ m EXP 2 + 4 = 5 * fib n EXP 2`,
  GEN_TAC THEN EXISTS_TAC `2 * fib(n + 1) - fib n` THEN
  MP_TAC(SPEC `n:num` FIB_LUCAS_IDENTITY) THEN
  MP_TAC(SPECL [`n:num`; `n + 1`] FIB_INCREASES_LE) THEN
  REWRITE_TAC[LE_ADD] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_SUB;
               ARITH_RULE `a <= b ==> a <= 2 * b`] THEN
  REWRITE_TAC[REAL_POW_NEG; REAL_POW_ONE] THEN COND_CASES_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  REAL_ARITH_TAC);;

(* n <= fib n + 1. (LUCAS_SEQUENCE_GROWTH of Baker/perfect_powers.ml of HOL  *)
(* Light gives n <= 2 fib n + 1; that file is not read here.)                *)

let FIB_LOWER_BOUND = prove
 (`!n. n <= fib n + 1`,
  INDUCT_TAC THEN REWRITE_TAC[LE_0] THEN
  MP_TAC(SPECL [`n:num`; `SUC n`] FIB_INCREASES_LT) THEN
  MP_TAC(SPEC `SUC n` FIB_EQ_0) THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Powerful Fibonacci numbers.                                               *)
(* ------------------------------------------------------------------------- *)

(* Let f >= 1 and 5 f^2 + 4 or 5 f^2 - 4 be a square m^2. Then               *)
(* f^(1 - e) < K rad(f)^(1 + e), for every e > 0: the abc conjecture         *)
(* without coprimality for the equation, where the primes of 5 f^2 divide    *)
(* 5 rad(f), those of m^2 divide m, and m <= 3 f, gives                      *)
(* f^2 < K (60 rad(f) f)^(1 + e).                                            *)

let ABC_APP_POWERFUL_LUCAS_RADICAL = prove
 (`!e. &0 < e
       ==> ?K. &0 < K /\
               !f m. ~(f = 0) /\
                     (5 * f EXP 2 + 4 = m EXP 2 \/ m EXP 2 + 4 = 5 * f EXP 2)
                     ==> &f rpow (&1 - e)
                         < K * &(abc_radical f) rpow (&1 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC o
    MATCH_MP ABC_APP_HALL_ABC) THEN
  EXISTS_TAC `K * &60 rpow (&1 + e)` THEN
  ASM_SIMP_TAC[REAL_LT_MUL; RPOW_POS_LT; REAL_OF_NUM_LT; ARITH] THEN
  MAP_EVERY X_GEN_TAC [`f:num`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ABBREV_TAC `r = abc_radical f` THEN
  SUBGOAL_THEN `~(r = 0) /\ ~(f EXP 2 = 0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    ASM_REWRITE_TAC[EXP_EQ_0; REWRITE_RULE[LT_NZ] ABC_RADICAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p. prime p /\ p divides 5 * f EXP 2 ==> p divides 5 * r) /\
    (!p. prime p /\ p divides m EXP 2 ==> p divides m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MESON_TAC[PRIME_DIVEXP]] THEN
    EXPAND_TAC "r" THEN X_GEN_TAC `p:num` THEN ASM_CASES_TAC `prime p` THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ARITH_EQ;
                 ABC_APP_PRIME_DIVIDES_RADICAL];
    DISCH_TAC] THEN
  SUBGOAL_THEN `~(m = 0) /\ m <= 3 * f` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(m EXP 2 = 0) /\ m EXP 2 <= (3 * f) EXP 2` MP_TAC THENL
     [REWRITE_TAC[MULT_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[EXP_EQ_0; EXP_MONO_LE; ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(f EXP 2) < K * &(60 * r * f) rpow (&1 + e)` MP_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
       [`5 * f EXP 2`; `4`; `m EXP 2`; `5 * r`; `m:num`]);
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`m EXP 2`; `4`; `5 * f EXP 2`; `m:num`; `5 * r`])] THEN
    ASM_REWRITE_TAC[LT_NZ; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(a:real) <= c /\ x <= y ==> c < x ==> a < y`) THEN
    (CONJ_TAC THENL
      [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
    (CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC]) THEN
    REWRITE_TAC[ARITH_RULE
     `(5 * r) * 4 * m = (20 * r) * m /\ m * 4 * 5 * r = (20 * r) * m /\
      60 * r * f = (20 * r) * 3 * f`] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &f rpow (&1 + e)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `&(f EXP 2) = &f rpow (&1 - e) * &f rpow (&1 + e)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_OF_NUM_LT; LT_NZ] THEN
    REWRITE_TAC[REAL_ARITH `(&1 - e) + (&1 + e) = &2`; RPOW_POW;
                REAL_OF_NUM_POW];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; RPOW_MUL; REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[REAL_LT_RMUL_EQ]);;

(* A powerful number f such that 5 f^2 + 4 or 5 f^2 - 4 is a square m^2 is   *)
(* bounded: rad(f)^2 <= f, and the lemma above with e = 1/6 gives            *)
(* log f < 4 log K.                                                          *)

let ABC_APP_POWERFUL_LUCAS_BOUND = prove
 (`?B. !f m. (!p. prime p /\ p divides f ==> p EXP 2 divides f) /\
             (5 * f EXP 2 + 4 = m EXP 2 \/ m EXP 2 + 4 = 5 * f EXP 2)
             ==> f <= B`,
  X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC
   (CONV_RULE REAL_RAT_REDUCE_CONV
     (SPEC `&1 / &6` ABC_APP_POWERFUL_LUCAS_RADICAL)) THEN
  MP_TAC(SPEC `exp(&4 * log K)` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:num`; `m:num`] THEN
  ASM_CASES_TAC `f = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:num`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(abc_radical f = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[LT_NZ] ABC_RADICAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `log(&(abc_radical f EXP 2)) <= log(&f)` MP_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT; LT_NZ; EXP_EQ_0;
                 ABC_APP_RADICAL_POWERFUL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&f rpow (&5 / &6)`; `K * &(abc_radical f) rpow (&7 / &6)`]
    LOG_MONO_LT_IMP) THEN
  MP_TAC(SPECL [`&f`; `exp(&4 * log K)`] LOG_MONO_LT) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_POW; LOG_MUL; LOG_POW; LOG_RPOW; LOG_EXP;
               RPOW_POS_LT; REAL_EXP_POS_LT; REAL_OF_NUM_LT; LT_NZ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC);;

(* Only finitely many Fibonacci numbers are powerful.                        *)

let ABC_APP_POWERFUL_FIBONACCI = prove
 (`FINITE {n | !p. prime p /\ p divides fib n ==> p EXP 2 divides fib n}`,
  X_CHOOSE_TAC `B:num` ABC_APP_POWERFUL_LUCAS_BOUND THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..B+1` THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM; LE_0] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_CHOOSE_TAC `m:num` (SPEC `n:num` FIB_LUCAS_SQUARE) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`fib n`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` FIB_LOWER_BOUND) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The names fib, pellx and pelly, which Examples/gcdrecurrence.ml defines,  *)
(* are hidden again: a file that is read after this one may have variables   *)
(* of these names (Extras/prime_ideal_theorem.ml has a variable fib), and    *)
(* they would be read as the constants. The theorems above are not touched   *)
(* and are printed as before; a file that means the Fibonacci sequence says  *)
(* unhide_constant "fib" first, as this file does after its needs lines (it  *)
(* can then be read a second time in one session).                           *)
(* ------------------------------------------------------------------------- *)

do_list hide_constant ["fib"; "pellx"; "pelly"];;

prioritize_real();;
prioritize_num();;
