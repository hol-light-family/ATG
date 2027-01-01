(* ========================================================================= *)
(* The equation of Nagell and Ljunggren, from the abc conjecture: only       *)
(* finitely many of the numbers 1 + x + ... + x^(n - 1) with n >= 3 are      *)
(* perfect powers.                                                           *)
(*                                                                           *)
(*   ABC_APP_NAGELL_LJUNGGREN                                                *)
(*     |- FINITE {(x,y,n,q) | x,y,n,q |                                      *)
(*                2 <= x /\ 2 <= y /\ 3 <= n /\ 2 <= q /\                    *)
(*                x EXP n - 1 = (x - 1) * y EXP q}                           *)
(*                                                                           *)
(* In words: the equation                                                    *)
(*                                                                           *)
(*   (x^n - 1) / (x - 1) = y^q                                               *)
(*                                                                           *)
(* has only finitely many solutions in natural numbers x >= 2, y >= 2,       *)
(* n >= 3 and q >= 2, all four unknowns at once. The left side is            *)
(* 1 + x + ... + x^(n - 1), the number that is written with n digits 1 in    *)
(* the base x: only finitely often is a number with at least three digits,   *)
(* all of them 1, a perfect power.                                           *)
(*                                                                           *)
(* The statement has no hypothesis: the abc conjecture is a theorem of this  *)
(* repository (ABC_RATIONAL_REDUCTION of ABC/abc_rational_deduction.ml),     *)
(* cited here in the form ABC_APP_COPRIME of ABC/abc_app_lib.ml. The theorem *)
(* is ineffective: the proof bounds x^n by a power of the constant of the    *)
(* abc theorem, which is only said to exist, and it gives no list of the     *)
(* solutions.                                                                *)
(*                                                                           *)
(* The equation is named after T. Nagell and W. Ljunggren. Three solutions   *)
(* are known,                                                                *)
(*                                                                           *)
(*   (x,y,n,q) = (3,11,5,2), (7,20,4,2), (18,7,3,3),                         *)
(*                                                                           *)
(* that is, 1 + 3 + 9 + 27 + 81 = 11^2, 1 + 7 + 49 + 343 = 20^2 and          *)
(* 1 + 18 + 324 = 7^3, and it is conjectured that there is no other. That    *)
(* is not proved here, and neither is any of the theorems on the equation    *)
(* that are known without hypothesis (for them see Y. Bugeaud and            *)
(* P. Mihailescu, "On the Nagell-Ljunggren equation                          *)
(* (x^n - 1)/(x - 1) = y^q", Mathematica Scandinavica 101 (2007)): the       *)
(* theorem is the finiteness alone.                                          *)
(*                                                                           *)
(* In the statement:                                                         *)
(*                                                                           *)
(* - x, y, n and q are natural numbers and x EXP n is the power x^n. The     *)
(*   subtraction of natural numbers is cut off at 0; for x >= 2 the terms    *)
(*   x EXP n - 1 and x - 1 are the numbers x^n - 1 >= 1 and x - 1 >= 1, so   *)
(*   that the equation of the statement is the equation above.               *)
(* - The conditions on x, n and q cannot be dropped: for x <= 1 both sides   *)
(*   of the written equation are 0, for n = 2 it reads x + 1 = y^q, and for  *)
(*   q = 1 every x and n give a solution. The condition y >= 2 holds in      *)
(*   every solution with the other three (y <= 1 would give x^n <= x); it    *)
(*   belongs to the classical statement.                                     *)
(*                                                                           *)
(* The route.                                                                *)
(* - No solution has n = 3 and q = 2 (ABC_APP_NAGELL_LJUNGGREN_SQUARE): the  *)
(*   equation is then x^2 + x + 1 = y^2, and x^2 + x + 1 lies strictly       *)
(*   between the consecutive squares x^2 and (x + 1)^2.                      *)
(* - The exponents (ABC_APP_NAGELL_LJUNGGREN_EXP_BOUND). Let P = x y (x - 1) *)
(*   and let (n,q) be different from (3,2). As (x - 1) y^q = x^n - 1 <= x^n, *)
(*     P^q = (x - 1)^(q - 1) x^q ((x - 1) y^q) <= x^(2 q + n - 1),           *)
(*   and 9 (2 q + n - 1) <= 8 n q, with equality for n = q = 3. So           *)
(*   P^(9 q) <= x^(8 n q), that is,                                          *)
(*     P^9 <= (x^n)^8.                                                       *)
(* - The bound (ABC_APP_NAGELL_LJUNGGREN_BOUND). The abc conjecture with the *)
(*   exponent 21/20, for 1 + (x - 1) y^q = x^n: the radical of the product   *)
(*   of the three terms is at most P (ABC_APP_PILLAI_RADICAL of              *)
(*   Extras/abc_app_pillai.ml), and P <= (x^n)^(8/9) (ABC_APP_FC_ROOT of     *)
(*   Extras/abc_app_fermat_catalan.ml), so that                              *)
(*     x^n < C (x^n)^((8/9) (21/20)) = C (x^n)^(14/15)                       *)
(*   and x^n <= C^15 (ABC_APP_BOUND of Extras/abc_app_restored.ml).          *)
(* - The end (ABC_APP_NAGELL_LJUNGGREN). With x^n also x, n, y and q are     *)
(*   bounded (ABC_APP_PILLAI_COORDS of Extras/abc_app_pillai.ml, for         *)
(*   x^n = y^q + k with k = (x - 2) y^q + 1), and a set of quadruples in a   *)
(*   box is finite (ABC_APP_FINITE_BOX4 of Extras/abc_app_restored.ml).      *)
(* The first two lemmas do not use the abc conjecture.                       *)
(*                                                                           *)
(* For comparison: ABC_APP_PILLAI (Extras/abc_app_pillai.ml) is about        *)
(* x^m = y^n + k for a fixed k, and ABC_APP_FERMAT_CATALAN                   *)
(* (Extras/abc_app_fermat_catalan.ml) is about x^p + y^q = z^r; here the     *)
(* equation is x^n = (x - 1) y^q + 1, with a coefficient that varies with x. *)
(*                                                                           *)
(* The file needs the proof of the abc conjecture with the library for its   *)
(* applications (ABC/abc_app_lib.ml: ABC_APP_COPRIME;                        *)
(* Extras/abc_app_restored.ml: ABC_APP_BOUND, ABC_APP_FINITE_BOX4), the two  *)
(* files named in the route for the three lemmas that are cited from them,   *)
(* and of HOL Light Library/prime.ml (COPRIME_1) and                         *)
(* Multivariate/transcendentals.ml (the powers with real exponents).         *)
(* Priority: num (the real inequalities of the proofs carry their types).    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_app_lib.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored.ml";;
type_invention_error := false;;
needs "Extras/abc_app_pillai.ml";;
type_invention_error := false;;
needs "Extras/abc_app_fermat_catalan.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The case n = 3, q = 2 has no solution: x^3 - 1 = (x - 1) (x^2 + x + 1),   *)
(* and x^2 + x + 1 lies strictly between x^2 and (x + 1)^2.                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_NAGELL_LJUNGGREN_SQUARE = prove
 (`!x y. 2 <= x ==> ~(x EXP 3 - 1 = (x - 1) * y EXP 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
  SUBGOAL_THEN
   `(2 + d) EXP 3 - 1 = ((2 + d) - 1) * ((2 + d) EXP 2 + (2 + d) + 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(2 + d) - 1 = d + 1`] THEN
    MATCH_MP_TAC(ARITH_RULE `a = b + 1 ==> a - 1 = b`) THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EQ_MULT_LCANCEL; ARITH_RULE `~((2 + d) - 1 = 0)`] THEN
  MP_TAC(SPECL [`2 + d`; `y:num`; `2`] EXP_MONO_LT) THEN
  MP_TAC(SPECL [`y:num`; `(2 + d) + 1`; `2`] EXP_MONO_LT) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The exponents: in every other case P = x y (x - 1) satisfies              *)
(* P^9 <= (x^n)^8. With n = 3 + m and q = 2 + j: P^q is                      *)
(* (x - 1)^(q - 1) x^q (x^n - 1) <= x^((q - 1) + q + n), and 9 times this    *)
(* exponent is at most 8 n q.                                                *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_NAGELL_LJUNGGREN_EXP_BOUND = prove
 (`!x y n q.
        3 <= n /\ 2 <= q /\ ~(n = 3 /\ q = 2) /\
        x EXP n - 1 = (x - 1) * y EXP q
        ==> (x * y * (x - 1)) EXP 9 <= (x EXP n) EXP 8`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `n:num`] LE_EXISTS) THEN
  MP_TAC(SPECL [`2`; `q:num`] LE_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `(x * y * (x - 1)) EXP (2 + j) <=
    (x EXP (1 + j) * x EXP (2 + j)) * x EXP (3 + m)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(x * y * (x - 1)) EXP (2 + j) =
      ((x - 1) EXP (1 + j) * x EXP (2 + j)) * (x EXP (3 + m) - 1)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[MULT_EXP; EXP_ADD; EXP_1; EXP_2] THEN
      REWRITE_TAC[MULT_AC];
      ALL_TAC] THEN
    MATCH_MP_TAC LE_MULT2 THEN
    REWRITE_TAC[ARITH_RULE `a - 1 <= a`; LE_MULT_RCANCEL] THEN
    DISJ1_TAC THEN MATCH_MP_TAC EXP_MONO_LE_IMP THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((x * y * (x - 1)) EXP 9) EXP (2 + j) <=
    ((x EXP (3 + m)) EXP 8) EXP (2 + j)`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[EXP_MONO_LE; ADD_EQ_0; ARITH_EQ]] THEN
  TRANS_TAC LE_TRANS
   `((x EXP (1 + j) * x EXP (2 + j)) * x EXP (3 + m)) EXP 9` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `!p. (p EXP 9) EXP (2 + j) = (p EXP (2 + j)) EXP 9`
     (fun th -> REWRITE_TAC[th])
    THENL [REWRITE_TAC[EXP_EXP; MULT_SYM]; ALL_TAC] THEN
    MATCH_MP_TAC EXP_MONO_LE_IMP THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM EXP_ADD; EXP_EXP; LE_EXP] THEN
    COND_CASES_TAC THENL [ARITH_TAC; DISJ2_TAC] THEN
    UNDISCH_TAC `~(3 + m = 3 /\ 2 + j = 2)` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The bound for x^n on the solutions, from the abc conjecture for           *)
(* 1 + (x - 1) y^q = x^n with the exponent 21/20: the radical is at most     *)
(* P <= (x^n)^(8/9), so that x^n < C (x^n)^(14/15).                          *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_NAGELL_LJUNGGREN_BOUND = prove
 (`?B. !x y n q.
        2 <= x /\ 2 <= y /\ 3 <= n /\ 2 <= q /\
        x EXP n - 1 = (x - 1) * y EXP q
        ==> x EXP n <= B`,
  MP_TAC(SPEC `&1 / &20` ABC_APP_COPRIME) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `C rpow inv(&1 - &14 / &15)` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `n:num`; `q:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 3 /\ q = 2)` ASSUME_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    ASM_MESON_TAC[ABC_APP_NAGELL_LJUNGGREN_SQUARE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x EXP n = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `(a:real) <= b ==> x <= a ==> x <= b`)) THEN
  MATCH_MP_TAC ABC_APP_BOUND THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`1`; `y EXP q * (x - 1)`; `x EXP n`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COPRIME_1; LT_MULT; EXP_LT_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `(r:real) <= s ==> x < r ==> x <= s`) THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&((x EXP n) EXP 8) rpow inv(&9)) rpow (&21 / &20)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC[REAL_POS] THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
    TRANS_TAC REAL_LE_TRANS `&(x * y * (x - 1))` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE; MULT_CLAUSES; GSYM MULT_ASSOC] THEN
      MATCH_MP_TAC ABC_APP_PILLAI_RADICAL THEN ASM_ARITH_TAC;
      MATCH_MP_TAC ABC_APP_FC_ROOT THEN REWRITE_TAC[ARITH_EQ] THEN
      MATCH_MP_TAC ABC_APP_NAGELL_LJUNGGREN_EXP_BOUND THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM RPOW_POW] THEN
    SIMP_TAC[RPOW_RPOW; REAL_POS; RPOW_POS_LE] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The equation of Nagell and Ljunggren has only finitely many solutions:    *)
(* with x^n all four coordinates are bounded, as x^n = y^q + k for           *)
(* k = (x - 2) y^q + 1.                                                      *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_NAGELL_LJUNGGREN = prove
 (`FINITE {(x,y,n,q) | x,y,n,q |
           2 <= x /\ 2 <= y /\ 3 <= n /\ 2 <= q /\
           x EXP n - 1 = (x - 1) * y EXP q}`,
  X_CHOOSE_TAC `B:num` ABC_APP_NAGELL_LJUNGGREN_BOUND THEN
  MATCH_MP_TAC ABC_APP_FINITE_BOX4 THEN EXISTS_TAC `B:num` THEN
  REWRITE_TAC[IN_ELIM_QUAD_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `n:num`; `q:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:num`; `y:num`; `n:num`; `q:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_APP_PILLAI_COORDS THEN
  EXISTS_TAC `(x - 2) * y EXP q + 1` THEN
  ASM_SIMP_TAC[ARITH_RULE `3 <= n ==> 2 <= n`] THEN
  MATCH_MP_TAC(ARITH_RULE
   `~(a = 0) /\ a - 1 = b + c ==> a = b + c + 1`) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= x ==> x - 1 = 1 + (x - 2)`] THEN
  REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES]);;

prioritize_real();;
prioritize_num();;
