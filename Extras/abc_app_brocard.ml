(* ========================================================================= *)
(* Brocard's and Dabrowski's equations from abc.                             *)
(*                                                                           *)
(* M. Overholt, The Diophantine equation n! + 1 = m^2, Bull. London Math.    *)
(* Soc. 25 (1993) 104; A. Dabrowski, On the Diophantine equation             *)
(* x! + A = y^2, Nieuw Arch. Wisk. 14 (1996) 321-324: from the abc           *)
(* conjecture, for every A > 0 the equation n! + A = m^2 has                 *)
(* only finitely many solutions; A = 1 is Brocard's problem.                 *)
(*                                                                           *)
(* Exports.                                                                  *)
(* - ABC_APP_DABROWSKI: every set of pairs (n,m) with FACT n + a = m EXP 2,  *)
(*   a > 0 fixed, is finite.                                                 *)
(* - ABC_APP_BROCARD: the case a = 1.                                        *)
(* Both are stated without the antecedent abc_conjecture (it is the theorem  *)
(* ABC_RATIONAL_REDUCTION, cited in ABC/abc_app_lib.ml).                     *)
(*                                                                           *)
(* Proof.  ABC_APP_GCD with e = 1/3 on n! + a = m^2: the gcd is at most a    *)
(* and rad(n! a m^2) <= 4^n a m (ABC_APP_BROCARD_RADICAL_LE, from            *)
(* ABC_APP_RADICAL_FACT_LE), so m^2 < C a (4^n a m)^(4/3), hence             *)
(* m^2 <= C^3 a^7 256^n (ABC_APP_BROCARD_REAL_BOUND, cubing both sides).     *)
(* Then n! < C^3 a^7 256^n bounds n, since (n + 512)! >= 512^n               *)
(* (ABC_APP_BROCARD_EXP_LE_FACT, ABC_APP_BROCARD_FACT_GROWTH), and m is      *)
(* bounded by m^2 = n! + a; ABC_APP_FINITE_BOX2 gives finiteness.            *)
(* The constant is ineffective: no list of solutions (Brocard: n = 4, 5,     *)
(* 7 are known) is claimed.                                                  *)
(*                                                                           *)
(* Internal lemmas: ABC_APP_BROCARD_RPOW_POW (from x <= k r^s                *)
(* with s q = p to x^q <= k^q r^p), ABC_APP_BROCARD_REAL_BOUND,              *)
(* ABC_APP_BROCARD_EXP_LE_FACT (k^n <= (n + k)!),                            *)
(* ABC_APP_BROCARD_FACT_GROWTH, ABC_APP_BROCARD_RADICAL_LE.                  *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_app_lib.ml";;
needs "Extras/abc_app_restored.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Real powers: from the abc inequality to a polynomial one.                 *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BROCARD_RPOW_POW = prove
 (`!x k r s:real p q:num.
        &0 <= x /\ &0 <= k /\ &0 <= r /\ s * &q = &p /\ x <= k * r rpow s
        ==> x pow q <= k pow q * r pow p`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(k * r rpow s) pow q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_POW_MUL; GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LE_REFL]]);;

let ABC_APP_BROCARD_REAL_BOUND = prove
 (`!y g r c a b:real.
        &0 < y /\ &0 <= g /\ g <= a /\ &0 <= r /\ r <= b * y /\
        y pow 2 < c * g * r rpow (&1 + &1 / &3)
        ==> y pow 2 <= c pow 3 * a pow 3 * b pow 4`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= g * r rpow (&1 + &1 / &3)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; RPOW_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`--c:real`; `g * r rpow (&1 + &1 / &3)`] REAL_LE_MUL) THEN
    ASM_REWRITE_TAC[REAL_NEG_GE0] THEN
    MP_TAC(SPECL [`y:real`; `2`] REAL_POW_LT) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:real) pow 2 < c * g * r rpow (&1 + &1 / &3)` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(y:real) pow 2`; `(c:real) * g`; `r:real`; `&1 + &1 / &3`;
                `4`; `3`] ABC_APP_BROCARD_RPOW_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_POW_LE;
                 GSYM REAL_MUL_ASSOC] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    DISCH_TAC] THEN
  SUBGOAL_THEN `((y:real) pow 2) pow 3 <= (c * a) pow 3 * (b * y) pow 4`
   MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `((c:real) * g) pow 3 * r pow 4` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_MUL; REAL_LT_IMP_LE] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_LE_LMUL];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_RING `((y:real) pow 2) pow 3 = y pow 2 * y pow 4`;
              REAL_RING `((c:real) * a) pow 3 * (b * y) pow 4 =
                         (c pow 3 * a pow 3 * b pow 4) * y pow 4`] THEN
  ASM_SIMP_TAC[REAL_LE_RMUL_EQ; REAL_POW_LT]);;

(* ------------------------------------------------------------------------- *)
(* The factorial beats every exponential.                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BROCARD_EXP_LE_FACT = prove
 (`!k n. k EXP n <= FACT(n + k)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP; ADD_CLAUSES] THEN
    MESON_TAC[FACT_LT; ARITH_RULE `0 < x ==> 1 <= x`];
    REWRITE_TAC[EXP; ADD_CLAUSES; FACT] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let ABC_APP_BROCARD_FACT_GROWTH = prove
 (`!d:real. ?N. !n. &(FACT n) <= d * &(4 EXP n) pow 4 ==> n <= N`,
  GEN_TAC THEN MP_TAC(SPEC `d * &256 pow 512` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN EXISTS_TAC `M + 512` THEN
  X_GEN_TAC `n:num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_LE; REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?k. n = k + 512 /\ M < k`
   (CHOOSE_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THENL
   [EXISTS_TAC `n - 512` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(4 EXP (k + 512)) EXP 4 = 256 EXP 512 * 256 EXP k`
   (fun th -> REWRITE_TAC[REAL_OF_NUM_POW; th]) THENL
   [REWRITE_TAC[EXP_EXP; ARITH_RULE `(k + 512) * 4 = 4 * (k + 512)`] THEN
    REWRITE_TAC[GSYM EXP_EXP; EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; REAL_MUL_ASSOC] THEN
  TRANS_TAC REAL_LET_TRANS `&M * &256 pow k` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LT] THEN
  TRANS_TAC LTE_TRANS `2 EXP k * 256 EXP k` THEN CONJ_TAC THENL
   [REWRITE_TAC[LT_MULT_RCANCEL; EXP_EQ_0; ARITH_EQ] THEN
    MP_TAC(SPEC `k:num` LT_POW2_REFL) THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM MULT_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ABC_APP_BROCARD_EXP_LE_FACT]]);;

(* ------------------------------------------------------------------------- *)
(* Dabrowski and Brocard from abc.                                           *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BROCARD_RADICAL_LE = prove
 (`!n a m. ~(a = 0) /\ ~(m = 0)
           ==> abc_radical(FACT n * a * m EXP 2) <= (4 EXP n * a) * m`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `abc_radical(FACT n) * abc_radical(a * m EXP 2)` THEN
  REWRITE_TAC[ABC_APP_RADICAL_MUL_LE; GSYM MULT_ASSOC] THEN
  MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[ABC_APP_RADICAL_FACT_LE] THEN
  TRANS_TAC LE_TRANS `abc_radical a * abc_radical(m EXP 2)` THEN
  REWRITE_TAC[ABC_APP_RADICAL_MUL_LE] THEN
  ASM_SIMP_TAC[ABC_APP_RADICAL_POW; ARITH_EQ] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[ABC_APP_RADICAL_LE]);;

let ABC_APP_DABROWSKI = prove
 (`!a. 0 < a ==> FINITE {(n,m) | n,m | FACT n + a = m EXP 2}`,
  MP_TAC(SPEC `&1 / &3:real` ABC_APP_GCD) THEN
  REWRITE_TAC[REAL_ARITH `&0:real < &1 / &3`] THEN
  DISCH_THEN(X_CHOOSE_TAC `cc:real`) THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m. FACT n + a = m EXP 2
          ==> &(FACT n) <= (cc pow 3 * &a pow 3 * &a pow 4) * &(4 EXP n) pow 4`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`FACT n`; `a:num`; `m EXP 2`]) THEN
    ASM_REWRITE_TAC[FACT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `FACT n + a = 0 EXP 2` THEN
      REWRITE_TAC[EXP_2; MULT_CLAUSES] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&m pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_RING
     `((cc:real) pow 3 * a pow 3 * a pow 4) * b pow 4 =
      cc pow 3 * a pow 3 * (b * a) pow 4`] THEN
    MATCH_MP_TAC ABC_APP_BROCARD_REAL_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`&(gcd(FACT n,a)):real`;
      `&(abc_radical(FACT n * a * m EXP 2)):real`] THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LT; LT_NZ; GSYM REAL_OF_NUM_POW] THEN
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE; REAL_OF_NUM_POW] THEN
    ASM_SIMP_TAC[ABC_APP_BROCARD_RADICAL_LE; GCD_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `(cc:real) pow 3 * &a pow 3 * &a pow 4`
    ABC_APP_BROCARD_FACT_GROWTH) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC ABC_APP_FINITE_BOX2 THEN EXISTS_TAC `N + FACT N + a` THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `m:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `n <= N` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `m EXP 2` THEN
  REWRITE_TAC[EXP_2; LE_SQUARE_REFL] THEN
  REWRITE_TAC[GSYM EXP_2] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`n:num`; `N:num`] FACT_MONO) THEN ASM_ARITH_TAC);;

let ABC_APP_BROCARD = prove
 (`FINITE {(n,m) | n,m | FACT n + 1 = m EXP 2}`,
  MP_TAC(SPEC `1` ABC_APP_DABROWSKI) THEN
  REWRITE_TAC[ARITH]);;

prioritize_real();;
prioritize_num();;
