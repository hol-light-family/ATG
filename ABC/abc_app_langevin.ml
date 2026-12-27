(* ========================================================================= *)
(* From the abc conjecture: the radical bound for binary forms (Langevin).   *)
(*                                                                           *)
(* - ABC_APP_LANGEVIN_FORM: let F(x,y) = sum(0..d) of a i x^i y^(d-i)        *)
(*   be a binary form with integer coefficients and without repeated       *)
(*   factor: the polynomial f(t) = F(t,1) has no multiple complex root and  *)
(*   not both a d and a (d - 1) vanish (infinity is at most a simple root). *)
(*   Then for every e > 0 there is c > 0 with                                *)
(*     c max(abs x, abs y)^(d - 2 - e) <= rad(abs F(x,y))                   *)
(*   for all coprime integers x, y with F(x,y) nonzero.                     *)
(* M. Langevin, Liens entre le theoreme de Mason et la conjecture (abc),    *)
(* CRM Proc. Lecture Notes 19 (1999) 187-213; N. D. Elkies, IMRN 1991 no. 7 *)
(* 99-109; A. Granville and T. J. Tucker, Notices AMS 49 (2002).            *)
(*                                                                           *)
(* Proof. Take                                                               *)
(* the Belyi data of ABC_APP_BELYI_DATA for f: P = U/D of degree N with     *)
(* U integral, the radical g of degree N + 1. For coprime x, y not over a   *)
(* mark, A = U(x,y) (the form of degree N), C = D y^N and B = C - A are     *)
(* nonzero; gcd(A,C) divides D u_N^N; max(abs A, abs C) >= c0 H^N with      *)
(* H = max(abs x, abs y); every prime of A B C divides a fixed integer      *)
(* times y g(x,y) (ABC_APP_RATPOLY_DIVIDES_POW), and F divides y g as a     *)
(* form of degree N + 2 (ABC_APP_RATPOLY_DIVIDES_SQUAREFREE), so            *)
(* rad(A B C) <= K rad(F(x,y)) H^(N + 2 - d). abc with exponent 1 + e'      *)
(* gives H^N << (rad(F(x,y)) H^(N + 2 - d))^(1 + e'); choose e' small. The  *)
(* x, y over a mark have bounded H.                                         *)
(* Internal lemmas (prefix ABC_APP_LANGEVIN_): forms _FORM_SPLIT,           *)
(* _FORM_UPPER, _FORM_LOWER, _FORM_INTEGER, _LOWER (bounds for the values   *)
(* of binary forms); integers _CONG_POW, _COPRIME_POW, _GCD (the gcd of A   *)
(* and D y^N divides D u_N^N), _EXCEPTIONAL, _NUM_ABS, _INTEGER_INT,        *)
(* _INT_TRANSFER; abc _ABC_CORE, _ABC (signed abc with a gcd bound),        *)
(* _RAD_NUM, _RAD (the radical of A B C); real algebra _FINAL, _SMALL,      *)
(* _CONST; polynomials _DROP, _DEGREE_LE, _SQUAREFREE, _POW, _BELYI         *)
(* (integral Belyi data), _SHIFT, _SETUP (the form identities at every      *)
(* point); _POINT (the bound at one coprime pair).                          *)
(* Conventions: stated without the antecedent abc_conjecture (it is the      *)
(* theorem ABC_RATIONAL_REDUCTION, cited in ABC/abc_app_lib.ml). x and y     *)
(* are integers (int), the coefficients are real numbers with integer a i,  *)
(* the value is the natural number m with real m = abs F(x,y).              *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 29 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_app_belyi.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Values of binary forms at a point.                                        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_LANGEVIN_FORM_SPLIT = prove
 (`!(v:num->real) N x y.
        1 <= N
        ==> sum(0..N) (\i. v i * x pow i * y pow (N - i)) =
            v N * x pow N +
            y * sum(0..N-1) (\i. v i * x pow i * y pow ((N - 1) - i))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(1 <= 0)`] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  SIMP_TAC[SUC_SUB1; SUM_CLAUSES_NUMSEG; LE_0; SUB_REFL; REAL_MUL_RID;
    GSYM SUM_LMUL; ARITH_RULE `i <= N ==> SUC N - i = SUC(N - i)`; real_pow; REAL_MUL_AC;
    REAL_ADD_AC]);;

let ABC_APP_LANGEVIN_FORM_UPPER = prove
 (`!(v:num->real) n x y.
        abs(sum(0..n) (\i. v i * x pow i * y pow (n - i))) <=
        sum(0..n) (\i. abs(v i)) * max (abs x) (abs y) pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
  W(MP_TAC o PART_MATCH lhand SUM_ABS_NUMSEG o lhand o snd) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c:real`) THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_ADD; REAL_POW_LE; REAL_POW_LE2]);;

let ABC_APP_LANGEVIN_FORM_LOWER = prove
 (`!(v:num->real) N x y L.
        1 <= N /\ &1 <= L /\
        &2 * sum(0..N-1) (\i. abs(v i)) <= L * abs(v N) /\
        L * abs y <= abs x
        ==> abs(v N) * abs x pow N <=
            &2 * abs(sum(0..N) (\i. v i * x pow i * y pow (N - i)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_APP_LANGEVIN_FORM_SPLIT] THEN
  MP_TAC(ISPECL [`v:num->real`; `N - 1`; `x:real`; `y:real`]
    ABC_APP_LANGEVIN_FORM_UPPER) THEN
  SUBGOAL_THEN `max (abs x) (abs y) = abs(x:real)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`&1`; `L:real`; `abs(y:real)`] REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:real. z pow N = z * z pow (N - 1)`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[real_pow]; ALL_TAC] THEN
  ABBREV_TAC `W = sum(0..N-1) (\i. v i * x pow i * y pow ((N - 1) - i))` THEN
  ABBREV_TAC `S = sum(0..N-1) (\i. abs((v:num->real) i))` THEN
  ABBREV_TAC `P = abs(x:real) pow (N - 1)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[REAL_POW_LE; REAL_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(y * W) <= abs y * S * P` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * S) * (abs y * P) <= (L * abs(v(N:num))) * (abs y * P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(L * abs y) * (abs(v(N:num)) * P) <= abs x * (abs(v N) * P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(REAL_ARITH `abs(v(N:num) * x * x pow (N - 1)) - abs(y * W) <=
                     abs(v N * x * x pow (N - 1) + y * W)`) THEN
  ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC);;

let ABC_APP_LANGEVIN_FORM_INTEGER = prove
 (`!(v:num->real) n x y.
        (!i. i <= n ==> integer(v i)) /\ integer x /\ integer y
        ==> integer(sum(0..n) (\i. v i * x pow i * y pow (n - i)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGER_SUM THEN
  ASM_SIMP_TAC[IN_NUMSEG; INTEGER_CLOSED]);;

let ABC_APP_LANGEVIN_SMALL = prove
 (`!c H H0 R d e.
        &0 < c /\ c * H0 pow d <= &1 /\ &1 <= H /\ H <= H0 /\ &1 <= R /\
        &0 < e
        ==> c * H rpow (&d - &2 - e) <= R`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `c * H0 pow d` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  TRANS_TAC REAL_LE_TRANS `H pow d` THEN ASM_SMT_TAC[RPOW_POW; RPOW_MONO_LE; REAL_POW_LE2]);;

let ABC_APP_LANGEVIN_LOWER = prove
 (`!(u:num->real) N x y L D.
        1 <= N /\ &1 <= abs(u N) /\ &0 <= D /\
        L = &1 + &2 * sum(0..N-1) (\i. abs(u i)) + &4 * D /\
        L * abs y < max (abs x) (abs y)
        ==> max (abs x) (abs y) pow N <=
            &2 * abs(sum(0..N) (\i. u i * x pow i * y pow (N - i))) /\
            ~(sum(0..N) (\i. u i * x pow i * y pow (N - i)) = D * y pow N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sum(0..N-1) (\i. abs((u:num->real) i))` ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(y:real) <= L * abs y` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `max (abs x) (abs y) = abs(x:real)` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`u:num->real`; `N:num`; `x:real`; `y:real`; `L:real`]
    ABC_APP_LANGEVIN_FORM_LOWER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `L * &1` THEN ASM_SMT_TAC[REAL_LE_LMUL];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `A = sum(0..N) (\i. u i * x pow i * y pow (N - i))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `abs(x:real) pow N <= abs(u(N:num)) * abs x pow N` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z:real. z pow N = z * z pow (N - 1)) /\ &0 < abs(x:real)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[real_pow]; ALL_TAC] THEN
  SUBGOAL_THEN `&4 * abs(D * y pow N) < abs(x:real) pow N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_ARITH `&4 * abs D * a * b = (&4 * abs D * a) *
      b`] THEN
    TRANS_TAC REAL_LET_TRANS `(&4 * abs D * abs y) * abs(x:real) pow (N - 1)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_POW_LE2];
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
      SUBGOAL_THEN `(&4 * D) * abs(y:real) <= L * abs y` MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RMUL];
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integers, the signed abc conjecture with a gcd bound, radicals.           *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_LANGEVIN_CONG_POW = prove
 (`!n x y:int k. (x == y) (mod n) ==> (x pow k == y pow k) (mod n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[INT_POW] THENL
   [CONV_TAC INTEGER_RULE;
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE]);;

let ABC_APP_LANGEVIN_COPRIME_POW = prove
 (`!x y:int m n. coprime(x,y) ==> coprime(x pow m,y pow n)`,
  SUBGOAL_THEN `!x y:int n. coprime(x,y) ==> coprime(x,y pow n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[INT_POW] THEN
    ASM_MESON_TAC[INTEGER_RULE
     `coprime(x:int,&1) /\
      (coprime(x,y) /\ coprime(x,z) ==> coprime(x,y * z))`];
    ASM_MESON_TAC[INTEGER_RULE `coprime(a:int,b) <=> coprime(b,a)`]]);;

let ABC_APP_LANGEVIN_GCD = prove
 (`!A W u x y D g:int N.
        A = u * x pow N + y * W /\ coprime(x,y) /\
        g divides A /\ g divides D * y pow N
        ==> g divides D * u pow N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:int`; `(u:int) * (x:int) pow N`; `(y:int) * --(W:int)`; `N:num`]
    ABC_APP_LANGEVIN_CONG_POW) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(g:int) divides A` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[INT_POW_MUL; INT_POW_POW] THEN
  MP_TAC(ISPECL [`x:int`; `y:int`; `(N:num) * N`; `N:num`]
    ABC_APP_LANGEVIN_COPRIME_POW) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(g:int) divides D * y pow N` THEN
  CONV_TAC INTEGER_RULE);;

let ABC_APP_LANGEVIN_EXCEPTIONAL = prove
 (`!A W u x y D:int N.
        1 <= N /\ A = u * x pow N + y * W /\ coprime(x,y) /\
        (A = &0 \/ A = D * y pow N)
        ==> y divides u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`x:int`; `y:int`; `N:num`; `1`]
    ABC_APP_LANGEVIN_COPRIME_POW) THEN
  ASM_REWRITE_TAC[INT_POW_1] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(y:int) divides u * a ==> coprime(a,y) ==> y divides u`) THEN
  SUBGOAL_THEN `(y:int) pow N = y * y pow (N - 1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_POW]; ALL_TAC] THEN
  UNDISCH_TAC `A = u * x pow N + y * W:int` THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC INTEGER_RULE);;

let ABC_APP_LANGEVIN_NUM_ABS = prove
 (`(!X:int. &(num_of_int(abs X)) = abs X) /\
   (!X:int. (&(num_of_int(abs X)):real) = real_of_int(abs X)) /\
   (!X:int. num_of_int(abs X) = 0 <=> X = &0) /\
   (!X Y:int. num_of_int(abs(X * Y)) = num_of_int(abs X) * num_of_int(abs Y)) /\
   (!X:int n. num_of_int(abs(X pow n)) = num_of_int(abs X) EXP n)`,
  ASM_SMT_TAC[int_of_num_th; INT_OF_NUM_EQ; INT_ABS_ZERO; INT_OF_NUM_MUL; INT_ABS_MUL;
    INT_OF_NUM_POW; INT_ABS_POW]);;

let ABC_APP_LANGEVIN_ABC_CORE = prove
 (`!e. &0 < e
       ==> ?K. &0 < K /\
               !A B C G0:int.
                 ~(A = &0) /\ ~(B = &0) /\ ~(C = &0) /\ A + B = C /\
                 ~(G0 = &0) /\
                 (!g. g divides A /\ g divides B ==> g divides G0)
                 ==> real_of_int(abs C) <=
                     K * real_of_int(abs G0) *
                     &(abc_radical(num_of_int(abs(A * B * C)))) rpow
                     (&1 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` ABC_APP_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `K0:real`) THEN
  EXISTS_TAC `abs K0 + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`A:int`; `B:int`] INT_GCD_EXISTS) THEN
  REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d0:int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a1:int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b1:int`)
     (X_CHOOSE_THEN `s:int` (X_CHOOSE_TAC `t:int`)))) THEN
  UNDISCH_TAC `A = d0 * (a1:int)` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `B = d0 * (b1:int)` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `coprime(a1:int,b1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[int_coprime; INT_RING
     `~(d:int = &0) /\ d = (d * a) * s + (d * b) * t ==> a * s + b * t = &1`; INT_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `C = (d0:int) * (a1 + b1)` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `d0 * a1 + d0 * b1 = C:int` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a1:int`; `b1:int`; `a1 + b1:int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_MUL_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(d0:int) <= abs G0` MP_TAC THENL
   [ASM_MESON_TAC[INT_DIVIDES_LE; INTEGER_RULE `(d:int) divides d * a`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_radical(num_of_int(abs(a1 * b1 * (a1 + b1)))) <=
    abc_radical(num_of_int(abs((d0 * a1) * (d0 * b1) * d0 * (a1 + b1))))`
  MP_TAC THENL
   [MATCH_MP_TAC(MESON[DIVIDES_LE; ABC_RADICAL_POS; LT_NZ]
     `abc_radical m divides abc_radical n
      ==> abc_radical m <= abc_radical n`) THEN
    MATCH_MP_TAC ABC_APP_RADICAL_MONO THEN
    ASM_REWRITE_TAC[ABC_APP_LANGEVIN_NUM_ABS; num_divides; INT_ENTIRE; INT_DIVIDES_LABS;
      INT_DIVIDES_RABS] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  ABBREV_TAC `Rm = &(abc_radical(num_of_int(abs(a1 * b1 * (a1 + b1))))):real` THEN
  ABBREV_TAC `Rn = &(abc_radical(num_of_int(abs((d0 * a1) * (d0 * b1) * d0 * (a1 + b1))))):real` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `real_of_int(abs d0) <= real_of_int(abs G0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[INT_ABS_MUL; int_mul_th] THEN
  TRANS_TAC REAL_LE_TRANS `real_of_int(abs G0) * (abs K0 + &1) * Rn rpow (&1 + e)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[] THEN
  REPEAT(CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_INT_CLAUSES; INT_ABS_POS]; ALL_TAC]) THEN
  MATCH_MP_TAC(REAL_ARITH
   `x < K0 * Rm rpow (&1 + e) /\
    K0 * Rm rpow (&1 + e) <= abs K0 * Rm rpow (&1 + e) /\
    abs K0 * Rm rpow (&1 + e) <= abs K0 * Rn rpow (&1 + e) /\
    &0 <= Rn rpow (&1 + e)
    ==> x <= (abs K0 + &1) * Rn rpow (&1 + e)`) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; RPOW_POS_LE; RPOW_LE2]);;

let ABC_APP_LANGEVIN_ABC = prove
 (`!e. &0 < e
       ==> ?K. &0 < K /\
               !A B C G0:int.
                 ~(A = &0) /\ ~(B = &0) /\ ~(C = &0) /\ A + B = C /\
                 ~(G0 = &0) /\
                 (!g. g divides A /\ g divides C ==> g divides G0)
                 ==> real_of_int(abs A) <=
                     K * real_of_int(abs G0) *
                     &(abc_radical(num_of_int(abs(A * B * C)))) rpow
                     (&1 + e) /\
                     real_of_int(abs C) <=
                     K * real_of_int(abs G0) *
                     &(abc_radical(num_of_int(abs(A * B * C)))) rpow
                     (&1 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` ABC_APP_LANGEVIN_ABC_CORE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `K:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`C:int`; `--B:int`; `A:int`; `G0:int`]) THEN
    SUBGOAL_THEN `abs(C * --B * A) = abs(A * B * C:int)` SUBST1_TAC THENL
     [REWRITE_TAC[INT_ABS_MUL; INT_ABS_NEG; INT_MUL_AC]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_NEG_EQ_0] THEN
    CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[INTEGER_RULE
     `g divides c /\ g divides --b /\ a + b = c ==> g divides (a:int)`];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INTEGER_RULE
     `g divides a /\ g divides b /\ a + b = c ==> g divides (c:int)`]]);;

let ABC_APP_LANGEVIN_RAD_NUM = prove
 (`!a b c f y g q1 q2 q3 k1 k2 k3 dd N:num.
        a * q2 = k2 * g EXP N /\ b * q3 = k3 * g EXP N /\
        c = dd * y EXP N /\ k1 * y * g = f * q1 /\
        ~(f = 0) /\ ~(q1 = 0) /\ ~(k2 = 0) /\ ~(k3 = 0) /\ ~(dd = 0)
        ==> abc_radical(a * b * c) <= (k2 * k3 * dd) * abc_radical f * q1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC ABC_APP_RADICAL_LE_DIVISOR THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; MESON[ABC_RADICAL_POS; LT_NZ] `~(abc_radical n = 0)`];
    ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u v:num. p divides u * v <=> p divides u \/ p divides v`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVPROD_EQ]; ALL_TAC] THEN
  ASM_SMT_TAC[PRIME_DIVEXP; ABC_APP_PRIME_DIVIDES_RADICAL]);;

let ABC_APP_LANGEVIN_RAD = prove
 (`!A B C Fv y G Q1 Q2 Q3 K1 K2 K3 D:int N.
        K2 * G pow N = A * Q2 /\ K3 * G pow N = B * Q3 /\
        C = D * y pow N /\ K1 * y * G = Fv * Q1 /\
        ~(Fv = &0) /\ ~(Q1 = &0) /\ ~(K2 = &0) /\ ~(K3 = &0) /\ ~(D = &0)
        ==> &(abc_radical(num_of_int(abs(A * B * C)))) <=
            real_of_int(abs(K2 * K3 * D)) *
            &(abc_radical(num_of_int(abs Fv))) * real_of_int(abs Q1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`num_of_int(abs A)`; `num_of_int(abs B)`; `num_of_int(abs C)`;
                `num_of_int(abs Fv)`; `num_of_int(abs y)`; `num_of_int(abs G)`;
                `num_of_int(abs Q1)`; `num_of_int(abs Q2)`; `num_of_int(abs Q3)`;
                `num_of_int(abs K1)`; `num_of_int(abs K2)`; `num_of_int(abs K3)`;
                `num_of_int(abs D)`; `N:num`] ABC_APP_LANGEVIN_RAD_NUM) THEN
  ASM_SMT_TAC[ABC_APP_LANGEVIN_NUM_ABS; REAL_OF_NUM_LE; REAL_OF_NUM_MUL]);;

let ABC_APP_LANGEVIN_INTEGER_INT = prove
 (`!r. integer r ==> ?i:int. real_of_int i = r`,
  MESON_TAC[REAL_OF_INT_OF_REAL]);;

let ABC_APP_LANGEVIN_INT_TRANSFER = prove
 (`(!x y:int. x = y <=> real_of_int x = real_of_int y) /\
   (!x y:int. x <= y <=> real_of_int x <= real_of_int y)`,
  REWRITE_TAC[REAL_OF_INT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Real algebra.                                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_LANGEVIN_FINAL = prove
 (`!N M d e K5 c0 c H R.
        1 <= N /\ M + d = N + 2 /\ &0 < e /\ &0 < K5 /\ &0 < c /\ c <= &1 /\
        K5 * c <= c0 /\ &1 <= H /\ &0 <= R /\
        c0 * H pow N <= K5 * (R * H pow M) rpow (&1 + e / &N)
        ==> c * H rpow (&d - &2 - e) <= R`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `e' = e / &N` THEN
  SUBGOAL_THEN `&0 < e' /\ &N * e' = e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e'" THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_LMUL;
      REAL_OF_NUM_LT; REAL_OF_NUM_EQ; LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < H` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `R * H pow M < c * H rpow (&N - e)` ASSUME_TAC THENL
   [SUBGOAL_THEN `H rpow (&N - e) = H rpow (&d - &2 - e) * H pow M`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RPOW_POW; RPOW_ADD];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LT_RMUL; REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(R * H pow M) rpow (&1 + e') <
                (c * H rpow (&N - e)) rpow (&1 + e')` MP_TAC THENL
   [ASM_SMT_TAC[RPOW_LT2; REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_MUL; RPOW_RPOW; REAL_LT_IMP_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `c rpow (&1 + e') <= c` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
    ASM_SMT_TAC[RPOW_POW; RPOW_MONO_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `H rpow ((&N - e) * (&1 + e')) <= H pow N` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_LE THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= e * e'` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&N * e' = e` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `K5 * (c * H pow N) <= c0 * H pow N` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; RPOW_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `K5 * (R * H pow M) rpow (&1 + e') <
                K5 * c rpow (&1 + e') * H rpow ((&N - e) * (&1 + e'))`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LMUL; RPOW_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `K5 * c rpow (&1 + e') * H rpow ((&N - e) * (&1 + e')) <=
                K5 * c * H pow N` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL2; RPOW_POS_LE];
      ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let ABC_APP_LANGEVIN_CONST = prove
 (`!K5 P Q.
        &0 < K5 /\ &0 < P /\ &0 < Q
        ==> &0 < min (min (&1) (inv P / K5)) (inv Q) /\
            min (min (&1) (inv P / K5)) (inv Q) <= &1 /\
            K5 * min (min (&1) (inv P / K5)) (inv Q) <= inv P /\
            min (min (&1) (inv P / K5)) (inv Q) * Q <= &1`,
  ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_INV_EQ; REAL_LE_RDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial identities from the Belyi data.                                *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_LANGEVIN_DROP = prove
 (`!(a:num->real) d.
        ~(a d = &0 /\ a(d - 1) = &0)
        ==> ?k. ~(a k = &0) /\ (k = d \/ d = k + 1) /\
                (!z. vsum(0..d) (\i. Cx(a i) * z pow i) =
                     vsum(0..k) (\i. Cx(a i) * z pow i)) /\
                (!z. vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) =
                     vsum(1..k) (\i. Cx(&i * a i) * z pow (i - 1)))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(a:num->real) d = &0` THENL
   [ALL_TAC; DISCH_TAC THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `d = 0` THENL [ASM_MESON_TAC[SUB_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
    MATCH_MP (MESON[num_CASES] `~(d = 0) ==> ?k. d = SUC k`)) THEN
  EXISTS_TAC `k:num` THEN ASM_SMT_TAC[VSUM_CLAUSES_NUMSEG; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]);;

let ABC_APP_LANGEVIN_DEGREE_LE = prove
 (`!(g:num->real) (a:num->real) (b:num->real) n k.
        ~(g n = &0) /\ ~(a k = &0) /\
        (!z. vsum(0..n) (\i. Cx(g i) * z pow i) =
             vsum(0..k) (\i. Cx(a i) * z pow i) *
             vsum(0..n-k) (\i. Cx(b i) * z pow i))
        ==> k <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `n - k = 0` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VSUM_SING_NUMSEG; complex_pow;
                              COMPLEX_MUL_RID]) THEN
  SUBGOAL_THEN
   `!z. vsum(0..k) (\i. Cx(if i <= n then g i else &0) * z pow i) =
        vsum(0..k) (\i. Cx(b 0 * a i) * z pow i)`
  MP_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    ASM_SIMP_TAC[ABC_APP_POLY_EXTEND; LT_IMP_LE; CX_MUL; GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL;
      FINITE_NUMSEG] THEN
    REWRITE_TAC[COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POLYFUN_EQ; IN_NUMSEG; LE_0] THEN
  ASM_SMT_TAC[LE_REFL; LT_IMP_LE; CX_INJ; REAL_ENTIRE; REAL_MUL_LZERO]);;

let ABC_APP_LANGEVIN_SQUAREFREE = prove
 (`!(g:num->real) n (a:num->real) m M.
        (!i. rational(g i)) /\ ~(g n = &0) /\
        (!i. rational(a i)) /\ ~(a m = &0) /\
        ~(?z. vsum(0..m) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..m) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0)) /\
        (!z. vsum(0..m) (\i. Cx(a i) * z pow i) = Cx(&0)
             ==> vsum(0..n) (\i. Cx(g i) * z pow i) = Cx(&0)) /\
        n - m <= M
        ==> m <= n /\
            ?K (b:num->real).
                integer K /\ &1 <= K /\ (!i. i <= M ==> integer(b i)) /\
                !z. Cx K * vsum(0..n) (\i. Cx(g i) * z pow i) =
                    vsum(0..m) (\i. Cx(a i) * z pow i) *
                    vsum(0..M) (\i. Cx(b i) * z pow i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `\z. vsum(0..n) (\i. Cx(g i) * z pow i)`;
                 `a:num->real`; `m:num`]
    ABC_APP_RATPOLY_DIVIDES_SQUAREFREE) THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:complex->complex` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [abc_app_ratpoly]) THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:num->real` STRIP_ASSUME_TAC) THEN
    ASM_MESON_TAC[ABC_APP_LANGEVIN_DEGREE_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(n:num) - m`; `M:num`; `q:complex->complex`]
    ABC_APP_RATPOLY_MONO) THEN
  ASM_REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(X_CHOOSE_THEN `be:num->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`be:num->real`; `M:num`] ABC_APP_POLY_CLEAR_DENOMINATORS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`K:real`; `\i. K * (be:num->real) i`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `z:complex` THEN
  SIMP_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  CONV_TAC COMPLEX_RING);;

let ABC_APP_LANGEVIN_POW = prove
 (`!(g:num->real) n (a:num->real) m.
        (!i. rational(g i)) /\ (!i. rational(a i)) /\ ~(a m = &0) /\
        (!z. vsum(0..m) (\i. Cx(a i) * z pow i) = Cx(&0)
             ==> vsum(0..n) (\i. Cx(g i) * z pow i) = Cx(&0))
        ==> ?K (b:num->real).
                integer K /\ &1 <= K /\
                (!i. i <= n * m - m ==> integer(b i)) /\
                !z. Cx K * vsum(0..n) (\i. Cx(g i) * z pow i) pow m =
                    vsum(0..m) (\i. Cx(a i) * z pow i) *
                    vsum(0..n * m - m) (\i. Cx(b i) * z pow i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `\z. vsum(0..n) (\i. Cx(g i) * z pow i)`;
                 `a:num->real`; `m:num`]
    ABC_APP_RATPOLY_DIVIDES_POW) THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:complex->complex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [abc_app_ratpoly]) THEN
  DISCH_THEN(X_CHOOSE_THEN `be:num->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`be:num->real`; `(n:num) * m - m`] ABC_APP_POLY_CLEAR_DENOMINATORS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`K:real`; `\i. K * (be:num->real) i`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `z:complex` THEN
  SIMP_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  CONV_TAC COMPLEX_RING);;

let ABC_APP_LANGEVIN_BELYI = prove
 (`!(a:num->real) k.
        (!i. rational(a i)) /\ ~(a k = &0)
        ==> ?N (u:num->real) (g:num->real) D.
              1 <= N /\ (!i. rational(u i)) /\ (!i. i <= N ==> integer(u i)) /\
              ~(u N = &0) /\
              (!i. rational(g i)) /\ (!i. i <= N + 1 ==> integer(g i)) /\
              ~(g(N + 1) = &0) /\ integer D /\ &1 <= D /\
              (!z. vsum(0..N+1) (\i. Cx(g i) * z pow i) = Cx(&0) <=>
                   vsum(0..N) (\i. Cx(u i) * z pow i) = Cx(&0) \/
                   vsum(0..N) (\i. Cx(u i) * z pow i) = Cx D) /\
              (!z. vsum(0..k) (\i. Cx(a i) * z pow i) = Cx(&0)
                   ==> vsum(0..N+1) (\i. Cx(g i) * z pow i) = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_APP_BELYI_DATA) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `c:num->real`; `g0:num->real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`c:num->real`; `N:num`] ABC_APP_POLY_CLEAR_DENOMINATORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`g0:num->real`; `N + 1`] ABC_APP_POLY_CLEAR_DENOMINATORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Kg:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `\i. D * (c:num->real) i`; `\i. Kg * (g0:num->real) i`; `D:real`] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE; REAL_ARITH `&1 <= x ==> ~(x = &0)`; CX_MUL;
    GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL; FINITE_NUMSEG; COMPLEX_ENTIRE; CX_INJ;
    COMPLEX_FIELD `~(d = Cx(&0)) ==> (d * w = d <=> w = Cx(&1))`] THEN
  ASM_MESON_TAC[]);;

let ABC_APP_LANGEVIN_SHIFT = prove
 (`!(u:num->real) D N z.
        vsum(0..N) (\i. Cx((if i = 0 then D else &0) - u i) * z pow i) =
        Cx D - vsum(0..N) (\i. Cx(u i) * z pow i)`,
  ASM_SIMP_TAC[CX_SUB; COMPLEX_SUB_RDISTRIB; VSUM_SUB_NUMSEG; ABC_APP_POLY_MONOMIAL; LE_0;
    complex_pow; COMPLEX_MUL_RID]);;

let ABC_APP_LANGEVIN_SETUP = prove
 (`!(a:num->real) d.
        (!i. integer(a i)) /\ ~(a d = &0 /\ a(d - 1) = &0) /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
        ==> ?N M (u:num->real) (g:num->real) (b1:num->real) (b2:num->real)
                 (b3:num->real) D K1 K2 K3.
              1 <= N /\ M + d = N + 2 /\
              (!i. i <= N ==> integer(u i)) /\ ~(u N = &0) /\
              (!i. i <= N + 1 ==> integer(g i)) /\
              (!i. i <= M ==> integer(b1 i)) /\
              (!i. i <= N * N ==> integer(b2 i)) /\
              (!i. i <= N * N ==> integer(b3 i)) /\
              integer D /\ &1 <= D /\ integer K1 /\ &1 <= K1 /\
              integer K2 /\ &1 <= K2 /\ integer K3 /\ &1 <= K3 /\
              !x y. ~(y = &0)
                    ==> K1 * y * sum(0..N+1) (\i. g i * x pow i * y pow ((N + 1) - i)) =
                        sum(0..d) (\i. a i * x pow i * y pow (d - i)) *
                        sum(0..M) (\i. b1 i * x pow i * y pow (M - i)) /\
                        K2 * sum(0..N+1) (\i. g i * x pow i * y pow ((N + 1) - i)) pow N =
                        sum(0..N) (\i. u i * x pow i * y pow (N - i)) *
                        sum(0..N*N) (\i. b2 i * x pow i * y pow (N * N - i)) /\
                        K3 * sum(0..N+1) (\i. g i * x pow i * y pow ((N + 1) - i)) pow N =
                        (D * y pow N - sum(0..N) (\i. u i * x pow i * y pow (N - i))) *
                        sum(0..N*N) (\i. b3 i * x pow i * y pow (N * N - i)) /\
                        (~(sum(0..N) (\i. u i * x pow i * y pow (N - i)) = &0) /\
                         ~(sum(0..N) (\i. u i * x pow i * y pow (N - i)) = D * y pow N)
                         ==> ~(sum(0..N+1) (\i. g i * x pow i * y pow ((N + 1) - i)) = &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ABC_APP_LANGEVIN_DROP) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dp")
     (LABEL_TAC "dd"))))) THEN
  MP_TAC(SPEC_ALL ABC_APP_LANGEVIN_BELYI) THEN
  ASM_SIMP_TAC[RATIONAL_INTEGER; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`g:num->real`; `N + 1`; `a:num->real`; `k:num`; `(N + 2) - d`]
    ABC_APP_LANGEVIN_SQUAREFREE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RATIONAL_INTEGER];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `K1:real` (X_CHOOSE_THEN `b1:num->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1"))))))) THEN
  MP_TAC(ISPECL [`g:num->real`; `N + 1`; `u:num->real`; `N:num`]
    ABC_APP_LANGEVIN_POW) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(N + 1) * N - N = N * N`] THEN
  DISCH_THEN(X_CHOOSE_THEN `K2:real` (X_CHOOSE_THEN `b2:num->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c2")))))) THEN
  MP_TAC(ISPECL [`g:num->real`; `N + 1`;
                 `\i. (if i = 0 then D else &0) - (u:num->real) i`; `N:num`]
    ABC_APP_LANGEVIN_POW) THEN
  REWRITE_TAC[ABC_APP_LANGEVIN_SHIFT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RATIONAL_CLOSED];
      ASM_SIMP_TAC[ARITH_RULE `1 <= N ==> ~(N = 0)`] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(N + 1) * N - N = N * N`] THEN
  DISCH_THEN(X_CHOOSE_THEN `K3:real` (X_CHOOSE_THEN `b3:num->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c3")))))) THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `(N + 2) - d`; `u:num->real`; `g:num->real`; `b1:num->real`;
    `b2:num->real`; `b3:num->real`; `D:real`; `K1:real`; `K2:real`;
    `K3:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_APP_POLY_FORM] THEN
  USE_THEN "c1" (MP_TAC o SPEC `Cx(x / y)`) THEN
  USE_THEN "dp" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "c2" (MP_TAC o SPEC `Cx(x / y)`) THEN
  USE_THEN "c3" (MP_TAC o SPEC `Cx(x / y)`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `Cx(x / y)` o check (is_iff o snd o dest_forall o concl)) THEN
  REWRITE_TAC[ABC_APP_POLY_CX; GSYM CX_MUL; GSYM CX_POW; GSYM CX_SUB; CX_INJ] THEN
  ABBREV_TAC `rg = sum(0..N+1) (\i. (g:num->real) i * (x / y) pow i)` THEN
  ABBREV_TAC `ru = sum(0..N) (\i. (u:num->real) i * (x / y) pow i)` THEN
  ABBREV_TAC `ra = sum(0..d) (\i. (a:num->real) i * (x / y) pow i)` THEN
  ABBREV_TAC `r1 = sum(0..(N + 2) - d) (\i. (b1:num->real) i * (x / y) pow i)` THEN
  ABBREV_TAC `r2 = sum(0..N * N) (\i. (b2:num->real) i * (x / y) pow i)` THEN
  ABBREV_TAC `r3 = sum(0..N * N) (\i. (b3:num->real) i * (x / y) pow i)` THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[REAL_POW_MUL; CONJ_ASSOC] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `y pow d * y pow ((N + 2) - d) = y * y pow (N + 1) /\
      (y pow (N + 1)) pow N = y pow N * y pow (N * N)`
    MP_TAC THENL
     [REWRITE_TAC[REAL_POW_POW; GSYM REAL_POW_ADD; GSYM(CONJUNCT2 real_pow)] THEN
      CONJ_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      MAP_EVERY UNDISCH_TAC
       [`K1 * rg = ra * r1`; `K2 * rg pow N = ru * r2`;
        `K3 * rg pow N = (D - ru) * r3`] THEN
      CONV_TAC REAL_RING];
    ASM_SMT_TAC[REAL_ENTIRE; REAL_POW_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The bound at one coprime pair.                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_LANGEVIN_POINT = prove
 (`!K e N M d (x:int) (y:int) (A:int) (W:int) (G:int) (Fv:int) (Q1:int)
    (Q2:int) (Q3:int) (K1:int) (K2:int) (K3:int) (D:int) (U:int) (m:num)
    S1 L c.
     (!A B C G0:int.
        ~(A = &0) /\ ~(B = &0) /\ ~(C = &0) /\ A + B = C /\ ~(G0 = &0) /\
        (!g. g divides A /\ g divides C ==> g divides G0)
        ==> real_of_int(abs A) <=
            K * real_of_int(abs G0) *
            &(abc_radical(num_of_int(abs(A * B * C)))) rpow (&1 + e / &N) /\
            real_of_int(abs C) <=
            K * real_of_int(abs G0) *
            &(abc_radical(num_of_int(abs(A * B * C)))) rpow (&1 + e / &N)) /\
     1 <= N /\ M + d = N + 2 /\ &0 < e /\ &0 < K /\
     coprime(x,y) /\ ~(y = &0) /\ ~(U = &0) /\
     &1 <= D /\ &1 <= K1 /\ &1 <= K2 /\ &1 <= K3 /\
     A = U * x pow N + y * W /\
     K1 * y * G = Fv * Q1 /\ K2 * G pow N = A * Q2 /\
     K3 * G pow N = (D * y pow N - A) * Q3 /\
     (~(A = &0) /\ ~(A = D * y pow N) ==> ~(G = &0)) /\
     &m = real_of_int(abs Fv) /\ ~(m = 0) /\
     &0 < S1 /\
     real_of_int(abs Q1) <=
       S1 * max (real_of_int(abs x)) (real_of_int(abs y)) pow M /\
     &1 <= L /\
     (L * real_of_int(abs y) < max (real_of_int(abs x)) (real_of_int(abs y))
      ==> max (real_of_int(abs x)) (real_of_int(abs y)) pow N <=
          &2 * real_of_int(abs A) /\ ~(A = D * y pow N)) /\
     &0 < c /\ c <= &1 /\
     (K * real_of_int(abs(D * U pow N)) *
      (real_of_int(K2 * K3 * D) * S1) rpow (&1 + e / &N)) * c <=
     inv(&2 * L pow N) /\
     c * (L * real_of_int(abs U)) pow d <= &1
     ==> c * max (real_of_int(abs x)) (real_of_int(abs y)) rpow (&d - &2 - e) <=
         &(abc_radical m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  UNDISCH_THEN `A:int = U * x pow N + y * W` (ASSUME_TAC o SYM) THEN
  ABBREV_TAC `H = max (real_of_int(abs x)) (real_of_int(abs y))` THEN
  ABBREV_TAC `R = &(abc_radical m):real` THEN
  SUBGOAL_THEN `&1 <= real_of_int(abs y)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= H /\ &1 <= R` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["H"; "R"] THEN
    REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> 0 < n`;
                ABC_RADICAL_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `A:int = &0 \/ A = D * y pow N` THENL
   [DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC ABC_APP_LANGEVIN_SMALL THEN
    EXISTS_TAC `L * real_of_int(abs U)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(INST [`U:int`,`u:int`] (SPEC_ALL ABC_APP_LANGEVIN_EXCEPTIONAL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `real_of_int(abs y) <= real_of_int(abs U)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN ASM_MESON_TAC[INT_DIVIDES_LE];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `L * real_of_int(abs y)` THEN ASM_SMT_TAC[REAL_POW_LE_1; REAL_LE_LMUL];
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DE_MORGAN_THM])] THEN
  SUBGOAL_THEN
   `~(G:int = &0) /\ ~(Q1:int = &0) /\ ~(Fv:int = &0) /\
    ~((D:int) * y pow N = &0) /\ ~((D:int) * y pow N - A = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE; INT_POW_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`A:int`; `(D:int) * y pow N - A`; `(D:int) * y pow N`;
    `(D:int) * U pow N`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE; INT_POW_EQ_0; ABC_APP_LANGEVIN_GCD];
    STRIP_TAC] THEN
  MP_TAC(INST [`(D:int) * y pow N - A`,`B:int`; `(D:int) * y pow N`,`C:int`]
    (SPEC_ALL ABC_APP_LANGEVIN_RAD)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `num_of_int(abs Fv) = m` SUBST1_TAC THENL
   [ASM_MESON_TAC[ABC_APP_LANGEVIN_NUM_ABS; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `Rabc = &(abc_radical (num_of_int (abs
     (A * ((D:int) * y pow N - A) * D * y pow N)))):real` THEN
  ABBREV_TAC `z = &1 + e / &N` THEN
  SUBGOAL_THEN `&0 < real_of_int(K2 * K3 * D) /\
                real_of_int(abs(K2 * K3 * D)) = real_of_int(K2 * K3 * D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < real_of_int(abs(D * U pow N))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES; INT_ARITH `&0 < abs x <=> ~(x:int = &0)`; INT_ENTIRE;
      INT_POW_EQ_0] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Rabc /\ &0 < z /\ &1 <= L pow N` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE_1; REAL_LE_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `K * real_of_int(abs((D:int) * U pow N)) * Rabc rpow z <=
    (K * real_of_int(abs((D:int) * U pow N)) *
     (real_of_int(K2 * K3 * D) * S1) rpow z) * (R * H pow M) rpow z`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM RPOW_MUL] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN
           CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    TRANS_TAC REAL_LE_TRANS
     `real_of_int(abs(K2 * K3 * D)) * R * real_of_int(abs Q1)` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV
     [REAL_ARITH `a * s * r * h = a * r * s * h:real`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(&2 * L pow N) * H pow N <=
    K * real_of_int(abs((D:int) * U pow N)) * Rabc rpow z`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ;
                 REAL_ARITH `&1 <= p ==> &0 < &2 * p`] THEN
    ABBREV_TAC
     `w = K * real_of_int(abs((D:int) * U pow N)) * Rabc rpow z` THEN
    SUBGOAL_THEN
     `&0 <= real_of_int(abs A) /\
      real_of_int(abs y) pow N <= real_of_int(abs((D:int) * y pow N))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_INT_CLAUSES; INT_ABS_MUL; INT_ABS_POW;
                  INT_ABS_POS] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_LID] THEN
      ASM_SMT_TAC[INT_LE_RMUL; INT_POW_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `H pow N <= &2 * w \/ H pow N <= L pow N * w` MP_TAC THENL
     [ASM_CASES_TAC `L * real_of_int(abs y) < H` THENL
       [ASM_SMT_TAC[];
        DISJ2_TAC THEN
        TRANS_TAC REAL_LE_TRANS `(L * real_of_int(abs y)) pow N` THEN
        ASM_SMT_TAC[REAL_POW_LE2; REAL_POW_MUL; REAL_LE_LMUL]];
      MP_TAC(SPECL [`w:real`; `&1`; `L pow N`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_APP_LANGEVIN_FINAL THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `M:num`;
    `K * real_of_int(abs((D:int) * U pow N)) *
     (real_of_int(K2 * K3 * D) * S1) rpow z`;
    `inv(&2 * L pow N)`] THEN
  ASM_SMT_TAC[REAL_LT_MUL; RPOW_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* The radical bound for squarefree binary forms.                            *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_LANGEVIN_FORM = prove
 (`!(a:num->real) d e.
     (!i. integer(a i)) /\ ~(a d = &0 /\ a(d - 1) = &0) /\
     ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
           vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0)) /\
     &0 < e
     ==> ?c. &0 < c /\
             !(x:int) (y:int) (m:num).
                coprime(x,y) /\
                &m = abs(sum(0..d) (\i. a i * real_of_int x pow i *
                                        real_of_int y pow (d - i))) /\
                ~(m = 0)
                ==> c * max (real_of_int(abs x)) (real_of_int(abs y)) rpow
                        (&d - &2 - e) <= &(abc_radical m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_APP_LANGEVIN_SETUP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `e / &N` ABC_APP_LANGEVIN_ABC) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY (fun (t,v) ->
     MP_TAC(SPEC t ABC_APP_LANGEVIN_INTEGER_INT) THEN
     ANTS_TAC THENL [ASM_SIMP_TAC[LE_REFL]; DISCH_THEN(X_CHOOSE_TAC v)])
   [`D:real`,`Di:int`; `K1:real`,`K1i:int`; `K2:real`,`K2i:int`;
    `K3:real`,`K3i:int`; `(u:num->real) N`,`Ui:int`] THEN
  ABBREV_TAC `L = &1 + &2 * sum(0..N-1) (\i. abs((u:num->real) i)) + &4 * D` THEN
  ABBREV_TAC `S1 = sum(0..M) (\i. abs((b1:num->real) i)) + &1` THEN
  ABBREV_TAC `K5 = K * real_of_int(abs(Di * Ui pow N)) *
                   (real_of_int(K2i * K3i * Di) * S1) rpow (&1 + e / &N)` THEN
  SUBGOAL_THEN `&1 <= L /\ &0 < S1 /\ &1 <= real_of_int(abs Ui)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE_NUMSEG; int_of_num_th;
                ABC_APP_LANGEVIN_INT_TRANSFER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < K5 /\ &0 < &2 * L pow N /\ &0 < (L * real_of_int(abs Ui)) pow d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; int_mul_th; int_pow_th; REAL_ENTIRE;
                REAL_POW_EQ_0; RPOW_POS_LT; REAL_POW_LT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`K5:real`; `&2 * L pow N`; `(L * real_of_int(abs Ui)) pow d`]
    ABC_APP_LANGEVIN_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = min (min (&1) (inv(&2 * L pow N) / K5))
                      (inv((L * real_of_int(abs Ui)) pow d))` THEN
  STRIP_TAC THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &(abc_radical m)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> 0 < n`;
                ABC_RADICAL_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `y:int = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `abs(x:int) = &1` SUBST1_TAC THENL
     [ASM_MESON_TAC[INTEGER_RULE `coprime(x:int,&0) ==> x divides &1`;
                    int_divides; INT_ABS_MUL_1; INT_ABS_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[INT_ABS_NUM; int_of_num_th; REAL_ARITH `max (&1) (&0) = &1`; RPOW_ONE;
      REAL_MUL_RID] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`real_of_int x`; `real_of_int y`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th;
                    GSYM(CONJUNCT1 ABC_APP_LANGEVIN_INT_TRANSFER)];
    STRIP_TAC] THEN
  MAP_EVERY (fun (c,n,v) ->
     MP_TAC(SPEC (vsubst [c,`c:num->real`; n,`n:num`]
       `sum(0..n) (\i. (c:num->real) i * real_of_int x pow i *
                       real_of_int y pow (n - i))`)
       ABC_APP_LANGEVIN_INTEGER_INT) THEN
     ANTS_TAC THENL
      [MATCH_MP_TAC ABC_APP_LANGEVIN_FORM_INTEGER THEN
       ASM_SIMP_TAC[INTEGER_REAL_OF_INT] THEN
       ASM_MESON_TAC[ARITH_RULE `i <= N - 1 ==> i <= N`];
       DISCH_THEN(X_CHOOSE_TAC v)])
   [`u:num->real`,`N:num`,`Ai:int`; `u:num->real`,`N - 1`,`Wi:int`;
    `g:num->real`,`N + 1`,`Gi:int`; `a:num->real`,`d:num`,`Fi:int`;
    `b1:num->real`,`M:num`,`Q1i:int`; `b2:num->real`,`(N:num) * N`,`Q2i:int`;
    `b3:num->real`,`(N:num) * N`,`Q3i:int`] THEN
  MP_TAC(SPECL [`K:real`; `e:real`; `N:num`; `M:num`; `d:num`; `x:int`;
     `y:int`; `Ai:int`; `Wi:int`; `Gi:int`; `Fi:int`; `Q1i:int`; `Q2i:int`;
     `Q3i:int`; `K1i:int`; `K2i:int`; `K3i:int`; `Di:int`; `Ui:int`; `m:num`;
     `S1:real`; `L:real`; `c:real`] ABC_APP_LANGEVIN_POINT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[ABC_APP_LANGEVIN_INT_TRANSFER; int_mul_th;
    int_add_th; int_sub_th; int_pow_th; int_abs_th; int_of_num_th] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_APP_LANGEVIN_FORM_SPLIT];
    TRANS_TAC REAL_LE_TRANS
     `sum(0..M) (\i. abs((b1:num->real) i)) *
      max (abs (real_of_int x)) (abs (real_of_int y)) pow M` THEN
    REWRITE_TAC[ABC_APP_LANGEVIN_FORM_UPPER] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [EXPAND_TAC "S1" THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
    DISCH_TAC THEN MATCH_MP_TAC ABC_APP_LANGEVIN_LOWER THEN
    EXISTS_TAC `L:real` THEN ASM_SMT_TAC[]]);;
