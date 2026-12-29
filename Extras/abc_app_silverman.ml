(* ========================================================================= *)
(* Silverman's theorem from the abc conjecture.                              *)
(*                                                                           *)
(* J. H. Silverman, Wieferich's criterion and the abc-conjecture,            *)
(* J. Number Theory 30 (1988) 226-237: for every base a >= 2 there are       *)
(* infinitely many primes p with a^(p-1) not congruent to 1 mod p^2          *)
(* (non-Wieferich primes to base a), from the abc conjecture.                *)
(*                                                                           *)
(* Exports.                                                                  *)
(* - ABC_APP_WIEFERICH_LIFT (without abc): if p is a Wieferich prime to      *)
(*   base a (not dividing a) and a^n is 1 mod p, then a^n is 1 mod p^2.      *)
(* - ABC_APP_NON_WIEFERICH: to every base a >= 2 the non-Wieferich primes    *)
(*   are infinitely many.                                                    *)
(*                                                                           *)
(* Proof.  Lift: with k the order of a mod p and p - 1 = k j, x = a^k is     *)
(* 1 + t p and x^j is 1 + j t p mod p^2 (ABC_APP_SILVERMAN_BINOMIAL_CONG),   *)
(* so p divides j t, hence t, as j < p.  Main theorem: if the set S of the   *)
(* non-Wieferich primes were finite with product P, then for n > 0 the       *)
(* number (a^n - 1) P^2 is powerful (a prime dividing a^n - 1 but not P is   *)
(* Wieferich, so its square divides a^n - 1 by the lift), hence              *)
(* rad(a^n - 1)^2 <= P^2 (a^n - 1) (ABC_APP_SILVERMAN_RADICAL_BOUND).        *)
(* abc with e = 1/2 on 1 + (a^n - 1) = a^n then gives a^n <= C^4 (P a)^6     *)
(* for all n > 0 (ABC_APP_SILVERMAN_REAL_BOUND), which is false.             *)
(*                                                                           *)
(* Internal lemmas: ABC_APP_SILVERMAN_BINOMIAL_CONG,                         *)
(* ABC_APP_SILVERMAN_CONG_LIFT, ABC_APP_SILVERMAN_LT_EXP,                    *)
(* ABC_APP_SILVERMAN_RADICAL_BOUND, ABC_APP_SILVERMAN_RPOW_POW (from         *)
(* x <= k r^s with s q = p to x^q <= k^q r^p), ABC_APP_SILVERMAN_REAL_BOUND. *)
(* The abc input is the theorem ABC_RATIONAL_REDUCTION of                    *)
(* ABC/abc_rational_deduction.ml, which states abc_conjecture of             *)
(* ABC/abc_basic.ml; the radical lemmas come from ABC/abc_app_lib.ml and     *)
(* Extras/abc_app_restored.ml.                                               *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_rational_deduction.ml";;
needs "ABC/abc_app_lib.ml";;
needs "Extras/abc_app_restored.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Wieferich lift.                                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_BINOMIAL_CONG = prove
 (`!t p j:num. ((1 + t * p) EXP j == 1 + j * t * p) (mod (p EXP 2))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES; CONG_REFL] THEN
  MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `(1 + t * p) * (1 + j * t * p):num` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONG_MULT THEN ASM_REWRITE_TAC[CONG_REFL];
    REWRITE_TAC[EXP_2] THEN NUMBER_TAC]);;

let ABC_APP_SILVERMAN_CONG_LIFT = prove
 (`!x j p:num. prime p /\ ~(p divides j) /\ (x == 1) (mod p) /\
               (x EXP j == 1) (mod (p EXP 2))
               ==> (x == 1) (mod (p EXP 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m. x = 1 + m * p` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[CONG_TO_1; PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `p:num`; `j:num`]
    ABC_APP_SILVERMAN_BINOMIAL_CONG) THEN
  UNDISCH_TAC `((1 + m * p) EXP j == 1) (mod (p EXP 2))` THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
   `(x == 1) (mod n) /\ (x == 1 + y) (mod n) ==> n divides y`)) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2; ARITH_RULE `j * m * p = (j * m) * p:num`] THEN
  ASM_SIMP_TAC[DIVIDES_RMUL2_EQ] THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
  MATCH_ACCEPT_TAC(NUMBER_RULE
   `!p r:num. (1 + (p * r) * p == 1) (mod (p * p))`));;

let ABC_APP_WIEFERICH_LIFT = prove
 (`!a n p. prime p /\ ~(p divides a) /\
          (a EXP (p - 1) == 1) (mod (p EXP 2)) /\ (a EXP n == 1) (mod p)
          ==> (a EXP n == 1) (mod (p EXP 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `order p a divides n /\ order p a divides p - 1`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ORDER_DIVIDES] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FERMAT_LITTLE_PRIME THEN
    ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `j:num` o REWRITE_RULE[divides]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `~(p divides j)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `j divides p - 1` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `p - 1 = order p a * j` THEN
    ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM EXP_EXP] THEN
  SUBGOAL_THEN `(a EXP order p a == 1) (mod (p EXP 2))` MP_TAC THENL
   [MATCH_MP_TAC ABC_APP_SILVERMAN_CONG_LIFT THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[ORDER_WORKS; EXP_EXP] THEN
    UNDISCH_TAC `p - 1 = order p a * j` THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[GSYM th]);
    DISCH_THEN(MP_TAC o SPEC `q:num` o MATCH_MP CONG_EXP) THEN
    REWRITE_TAC[EXP_ONE]]);;

(* ------------------------------------------------------------------------- *)
(* The radical of a^n - 1 when the non-Wieferich primes are finitely many.   *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_LT_EXP = prove
 (`!a n. 2 <= a ==> n < a EXP n`,
  REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `2 EXP n` THEN
  ASM_SIMP_TAC[LT_POW2_REFL; EXP_MONO_LE_IMP]);;

let ABC_APP_SILVERMAN_RADICAL_BOUND = prove
 (`!a n. 2 <= a /\ ~(n = 0) /\
         FINITE {p | prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))}
         ==> abc_radical(a EXP n - 1) EXP 2 <=
             nproduct {p | prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))}
                      (\p. p) EXP 2 * (a EXP n - 1)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `s = {p | prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN s <=> prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))`
   ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `P = nproduct s (\p:num. p)` THEN
  SUBGOAL_THEN `~(P = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[GSYM LT_NZ] THEN
    MATCH_MP_TAC NPRODUCT_POS_LT THEN ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < a EXP n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `n:num`] ABC_APP_SILVERMAN_LT_EXP) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `N = a EXP n - 1` THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abc_radical(N * P EXP 2) EXP 2 <= N * P EXP 2` ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_APP_RADICAL_POWERFUL THEN
    ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `q divides P` THENL
     [MATCH_MP_TAC DIVIDES_LMUL THEN ASM_SIMP_TAC[DIVIDES_EXP]; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN
    SUBGOAL_THEN `q divides N` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP]; ALL_TAC] THEN
    SUBGOAL_THEN `~((q:num) IN s)` MP_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`s:num->bool`; `q:num`; `\p:num. p`]
        DIVIDES_NPRODUCT_ELEMENT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a EXP n == 1) (mod q)` ASSUME_TAC THENL
     [REWRITE_TAC[CONG_1_DIVIDES_EQ] THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(q divides a)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `q divides a EXP n - (a EXP n - 1)` MP_TAC THENL
       [MATCH_MP_TAC DIVIDES_SUB THEN ASM_SIMP_TAC[DIVIDES_REXP];
        ASM_SIMP_TAC[ARITH_RULE `1 < x ==> x - (x - 1) = 1`; DIVIDES_ONE] THEN
        ASM_MESON_TAC[PRIME_1]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`; `n:num`; `q:num`] ABC_APP_WIEFERICH_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONG_1_DIVIDES) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abc_radical N <= abc_radical(N * P EXP 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_LE_IMP THEN
    REWRITE_TAC[MESON[ABC_RADICAL_POS; LT_NZ] `!m. ~(abc_radical m = 0)`] THEN
    MATCH_MP_TAC ABC_APP_RADICAL_MONO THEN
    ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `abc_radical(N * P EXP 2) EXP 2` THEN
  ASM_SIMP_TAC[EXP_MONO_LE_IMP] THEN
  ASM_MESON_TAC[MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Real powers: from the abc inequality to a polynomial one.                 *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SILVERMAN_RPOW_POW = prove
 (`!x k r s:real p q:num.
        &0 <= x /\ &0 <= k /\ &0 <= r /\ s * &q = &p /\ x <= k * r rpow s
        ==> x pow q <= k pow q * r pow p`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(k * r rpow s) pow q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_POW_MUL; GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LE_REFL]]);;

let ABC_APP_SILVERMAN_REAL_BOUND = prove
 (`!x r b c:real. &0 < x /\ &0 <= r /\ &0 <= b /\ &0 <= c /\
                  x <= c * r rpow (&1 + &1 / &2) /\ r pow 2 <= b * x
                  ==> x <= c pow 4 * b pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `c:real`; `r:real`; `&1 + &1 / &2`; `6`; `4`]
    ABC_APP_SILVERMAN_RPOW_POW) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(r:real) pow 6 <= (b * x) pow 3` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `6 = 2 * 3`; GSYM REAL_POW_POW] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:real) * x pow 3 <= (c pow 4 * b pow 3) * x pow 3` MP_TAC
  THENL
   [REWRITE_TAC[REAL_RING `(x:real) * x pow 3 = x pow 4`;
                REAL_RING `((c:real) pow 4 * b pow 3) * x pow 3 =
                           c pow 4 * (b * x) pow 3`] THEN
    TRANS_TAC REAL_LE_TRANS `(c:real) pow 4 * (r:real) pow 6` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE];
    ASM_SIMP_TAC[REAL_LE_RMUL_EQ; REAL_POW_LT]]);;

(* ------------------------------------------------------------------------- *)
(* Silverman's theorem from abc.                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_NON_WIEFERICH = prove
 (`!a. 2 <= a
       ==> INFINITE {p | prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))}`,
  MP_TAC ABC_RATIONAL_REDUCTION THEN
  REWRITE_TAC[abc_conjecture] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2:real`) THEN
  REWRITE_TAC[REAL_ARITH `&0:real < &1 / &2`] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:real` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  REWRITE_TAC[INFINITE] THEN DISCH_TAC THEN
  ABBREV_TAC
   `P = nproduct {p | prime p /\ ~((a EXP (p - 1) == 1) (mod (p EXP 2)))}
                 (\p. p)` THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> &(a EXP n):real <= cc pow 4 * (&P pow 2 * &a pow 2) pow 3`
   ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:num`; `n:num`] ABC_APP_SILVERMAN_RADICAL_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `1 < a EXP n` ASSUME_TAC THENL
     [MP_TAC(SPECL [`a:num`; `n:num`] ABC_APP_SILVERMAN_LT_EXP) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `a EXP n - 1`; `a EXP n`]) THEN
    ASM_SIMP_TAC[COPRIME_1; ARITH_RULE `1 < x ==> 0 < x - 1 /\ 0 < x /\
                                                 1 + (x - 1) = x`;
                 ARITH_RULE `0 < 1`] THEN
    DISCH_TAC THEN MATCH_MP_TAC ABC_APP_SILVERMAN_REAL_BOUND THEN
    EXISTS_TAC `&(abc_radical(1 * (a EXP n - 1) * a EXP n)):real` THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LT; REAL_LE_POW_2] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS; REAL_LT_IMP_LE;
                 ARITH_RULE `1 < x ==> 0 < x`] THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `(P EXP 2 * a EXP n) * a EXP 2` THEN CONJ_TAC THENL
     [TRANS_TAC LE_TRANS `(P EXP 2 * (a EXP n - 1)) * a EXP 2` THEN
      CONJ_TAC THENL
       [TRANS_TAC LE_TRANS `(abc_radical(a EXP n - 1) * a) EXP 2` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC EXP_MONO_LE_IMP THEN
          REWRITE_TAC[MULT_CLAUSES] THEN
          TRANS_TAC LE_TRANS
            `abc_radical(a EXP n - 1) * abc_radical(a EXP n)` THEN
          REWRITE_TAC[ABC_APP_RADICAL_MUL_LE] THEN
          ASM_SIMP_TAC[ABC_APP_RADICAL_POW; LE_MULT_LCANCEL] THEN
          DISJ2_TAC THEN MATCH_MP_TAC ABC_APP_RADICAL_LE THEN ASM_ARITH_TAC;
          ASM_REWRITE_TAC[MULT_EXP; LE_MULT_RCANCEL]];
        REWRITE_TAC[LE_MULT_RCANCEL; LE_MULT_LCANCEL] THEN ARITH_TAC];
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `(cc:real) pow 4 * (&P pow 2 * &a pow 2) pow 3`
    REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m + 1`) THEN
  REWRITE_TAC[ADD_EQ_0; ARITH_EQ; REAL_NOT_LE] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `(d:real) <= &m ==> &m < x ==> d < x`)) THEN
  REWRITE_TAC[REAL_OF_NUM_LT] THEN
  MP_TAC(SPECL [`a:num`; `m + 1`] ABC_APP_SILVERMAN_LT_EXP) THEN
  ASM_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
