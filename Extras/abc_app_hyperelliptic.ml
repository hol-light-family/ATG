(* ========================================================================= *)
(* Faltings's theorem (Mordell's conjecture) for the hyperelliptic curves    *)
(* y^2 = f(x), deg f >= 5 (all curves of genus 2 among them), from the abc   *)
(* conjecture.                                                               *)
(*                                                                           *)
(* ABC_APP_HYPERELLIPTIC_FALTINGS: for f with rational coefficients, of      *)
(* degree d >= 5 and without multiple complex root, the equation y^2 = f(x)  *)
(* has only finitely many rational solutions (x,y) (ineffective, no list).   *)
(* N. D. Elkies, IMRN 1991 no. 7 99-109; M. Langevin (1999); A. Granville    *)
(* and T. J. Tucker, Notices AMS 49 (2002).                                  *)
(*                                                                           *)
(* Proof. Scale f by the square of a common denominator (y becomes D y).     *)
(* Let D' = d if d is even and d + 1 otherwise, and G the form of degree D'  *)
(* with the coefficients of f (so G = y F when d is odd): it has no repeated *)
(* factor. For x = p/q in lowest terms, G(p,q) = q^D' y^2 is the square of   *)
(* the integer q^(D'/2) y, so rad(abs G(p,q)) <= abs G(p,q)^(1/2) <=         *)
(* C H^(D'/2) with H = max(abs p, q), while ABC_APP_LANGEVIN_FORM with       *)
(* e = 1/2 gives rad(abs G(p,q)) >= c H^(D' - 5/2) unless G(p,q) = 0 (then   *)
(* y = 0 and x is one of the finitely many rational roots). As D' >= 6, H is *)
(* bounded, so x lies in a finite set, and each x has at most two y.         *)
(* Internal lemmas: ABC_APP_HYPERELLIPTIC_LOWEST (a rational as a coprime    *)
(* pair of int with positive denominator), _RATIONAL_SQUARE (a rational      *)
(* with integral square is an integer), _FORM_BOUND (abs F(p,q) <= S H^n),   *)
(* _EXPONENT (the exponent comparison for e = 1/2), _POINT_BOUND (one        *)
(* rational point with y nonzero has x = p/q with abs p, abs q <= S / c^2).  *)
(* Conventions: ABC_APP_HYPERELLIPTIC_FALTINGS is stated without the         *)
(* antecedent abc_conjecture (it is the theorem ABC_RATIONAL_REDUCTION,      *)
(* cited in ABC/abc_app_lib.ml) and proved from ABC/abc_app_langevin.ml,     *)
(* with ABC_APP_RADICAL_LE and ABC_APP_RADICAL_POW of                        *)
(* Extras/abc_app_restored.ml. The set has the explicit binders x,y.         *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_app_langevin.ml";;
needs "Extras/abc_app_restored.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lowest terms, rational squares and size bounds.                           *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_HYPERELLIPTIC_LOWEST = prove
 (`!x. rational x
       ==> ?x0 y0:int. coprime(x0,y0) /\ &0 < real_of_int y0 /\
                       x = real_of_int x0 / real_of_int y0`,
  GEN_TAC THEN REWRITE_TAC[RATIONAL_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`u:num`; `v:num`] GCD_COPRIME_EXISTS) THEN
  ABBREV_TAC `g = gcd(u:num,v)` THEN
  DISCH_THEN(X_CHOOSE_THEN `u':num` (X_CHOOSE_THEN `v':num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(g = 0) /\ ~(v' = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(v = 0)` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `if &0 <= x then &u':int else -- &u'` THEN
  EXISTS_TAC `&v':int` THEN
  REWRITE_TAC[int_of_num_th] THEN REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM ABC_APP_INT_COPRIME_ABS] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM] THEN
    ASM_REWRITE_TAC[GSYM num_coprime];
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs x = &u' / &v' /\ ~(&v' = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN `~(&g = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `~(&v' = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[int_neg_th; int_of_num_th] THEN
  REWRITE_TAC[real_div; REAL_MUL_LNEG] THEN ASM_REAL_ARITH_TAC);;

let ABC_APP_HYPERELLIPTIC_RATIONAL_SQUARE = prove
 (`!z. rational z /\ integer(z pow 2) ==> integer z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `z:real` ABC_APP_HYPERELLIPTIC_LOWEST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:int` (X_CHOOSE_THEN `y0:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(x0:int) pow 2 = int_of_real(z pow 2) * y0 pow 2`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(CONJUNCT1 REAL_OF_INT_CLAUSES)] THEN
    REWRITE_TAC[int_pow_th; int_mul_th] THEN
    ASM_SIMP_TAC[REAL_OF_INT_OF_REAL] THEN
    UNDISCH_TAC `&0 < real_of_int y0` THEN
    UNDISCH_TAC `z = real_of_int x0 / real_of_int y0` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y0:int) divides &1` MP_TAC THENL
   [UNDISCH_TAC `(x0:int) pow 2 = int_of_real(z pow 2) * y0 pow 2` THEN
    UNDISCH_TAC `coprime(x0:int,y0)` THEN
    SPEC_TAC(`int_of_real(z pow 2)`,`n:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  UNDISCH_TAC `&0 < real_of_int y0` THEN
  REWRITE_TAC[GSYM int_of_num_th; REAL_OF_INT_CLAUSES] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `abs(&1:int) = &1 /\ ~(&1:int = &0)` (fun th -> REWRITE_TAC[th])
  THENL [INT_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `y0:int = &1` SUBST_ALL_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[int_of_num_th; REAL_DIV_1; INTEGER_REAL_OF_INT]);;

let ABC_APP_HYPERELLIPTIC_FORM_BOUND = prove
 (`!(b:num->real) n P Q H.
        abs P <= H /\ abs Q <= H
        ==> abs(sum(0..n) (\i. b i * P pow i * Q pow (n - i))) <=
            sum(0..n) (\i. abs(b i)) * H pow n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
  MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  SUBGOAL_THEN `(H:real) pow n = H pow i * H pow (n - i)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS; REAL_POW_LE2]);;

let ABC_APP_HYPERELLIPTIC_EXPONENT = prove
 (`!H c n. &1 <= H /\ 6 <= n
           ==> c pow 2 * H pow n * H <=
               (c * H rpow (&n - &2 - &1 / &2)) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(H rpow (&n - &2 - &1 / &2)) pow 2 = H pow (2 * n - 5)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_ARITH `&1 <= H ==> &0 <= H`] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `6 <= n ==> 5 <= 2 * n`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  SUBGOAL_THEN `2 * n - 5 = n + (n - 5)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
  MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The height bound for one rational point.                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_HYPERELLIPTIC_POINT_BOUND = prove
 (`!(a:num->real) d (b:num->real) n D c x y.
        (!i. integer(b i)) /\ EVEN n /\ 6 <= n /\ integer D /\ ~(D = &0) /\
        &0 < c /\
        (!t. sum(0..n) (\i. b i * t pow i) =
             D pow 2 * sum(0..d) (\i. a i * t pow i)) /\
        (!(x0:int) (y0:int) (m:num).
            coprime(x0,y0) /\
            &m = abs(sum(0..n) (\i. b i * real_of_int x0 pow i *
                                    real_of_int y0 pow (n - i))) /\
            ~(m = 0)
            ==> c * max (real_of_int(abs x0)) (real_of_int(abs y0)) rpow
                    (&n - &2 - &1 / &2) <= &(abc_radical m)) /\
        rational x /\ rational y /\
        y pow 2 = sum(0..d) (\i. a i * x pow i) /\ ~(y = &0)
        ==> ?p q. integer p /\ integer q /\
                  abs p <= sum(0..n) (\i. abs(b i)) / c pow 2 /\
                  abs q <= sum(0..n) (\i. abs(b i)) / c pow 2 /\
                  x = p / q`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "form") STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `x:real` ABC_APP_HYPERELLIPTIC_LOWEST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:int` (X_CHOOSE_THEN `y0:int`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`real_of_int x0`; `real_of_int y0`] THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
  ABBREV_TAC `S = sum(0..n) (\i. abs((b:num->real) i))` THEN
  ABBREV_TAC `H = max (abs(real_of_int x0)) (abs(real_of_int y0))` THEN
  SUBGOAL_THEN `abs(real_of_int x0) <= H /\ abs(real_of_int y0) <= H`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `H <= S / c pow 2` (fun th -> ASM_MESON_TAC[th; REAL_LE_TRANS])
  THEN
  SUBGOAL_THEN `&1 <= real_of_int y0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&0`; `real_of_int y0`] REAL_LT_INTEGERS) THEN
    ASM_REWRITE_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= H /\ &0 <= H` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `G = sum(0..n) (\i. b i * real_of_int x0 pow i *
                                  real_of_int y0 pow (n - i))` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k0:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [EVEN_EXISTS]) THEN
  SUBGOAL_THEN `G = (real_of_int y0 pow k0 * D * y) pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABC_APP_POLY_FORM o lhand o snd) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "e1" (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `x = real_of_int x0 / real_of_int y0` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `y pow 2 = sum(0..d) (\i. a i * x pow i)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `real_of_int y0 pow (2 * k0) = (real_of_int y0 pow k0) pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC;
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `integer(real_of_int y0 pow k0 * D * y)` MP_TAC THENL
   [MATCH_MP_TAC ABC_APP_HYPERELLIPTIC_RATIONAL_SQUARE THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RATIONAL_CLOSED; INTEGER_REAL_OF_INT];
      UNDISCH_TAC `G = (real_of_int y0 pow k0 * D * y) pow 2` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "G" THEN MATCH_MP_TAC INTEGER_SUM THEN
      ASM_SIMP_TAC[INTEGER_MUL; INTEGER_POW; INTEGER_REAL_OF_INT]];
    ALL_TAC] THEN
  REWRITE_TAC[integer] THEN DISCH_THEN(X_CHOOSE_TAC `z:num`) THEN
  SUBGOAL_THEN `~(z = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `abs(real_of_int y0 pow k0 * D * y) = &0` THEN
    REWRITE_TAC[REAL_ABS_ZERO; REAL_ENTIRE; REAL_POW_EQ_0] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "form" (MP_TAC o SPECL [`x0:int`; `y0:int`; `z EXP 2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ; GSYM REAL_OF_NUM_POW; REAL_ABS_POW];
    ALL_TAC] THEN
  REWRITE_TAC[int_abs_th] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ABC_APP_RADICAL_POW; ARITH_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `c * H rpow (&(2 * k0) - &2 - &1 / &2) <= &z` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&(abc_radical z)` THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; ABC_APP_RADICAL_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `c pow 2 * H pow (2 * k0) * H <= S * H pow (2 * k0)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(c * H rpow (&(2 * k0) - &2 - &1 / &2)) pow 2` THEN
    ASM_SIMP_TAC[ABC_APP_HYPERELLIPTIC_EXPONENT] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&z pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; RPOW_POS_LE];
      ALL_TAC] THEN
    UNDISCH_TAC `abs(real_of_int y0 pow k0 * D * y) = &z` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_POW2_ABS] THEN
    UNDISCH_TAC `G = (real_of_int y0 pow k0 * D * y) pow 2` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REAL_ARITH `abs g <= b ==> g <= b`) THEN
    EXPAND_TAC "G" THEN EXPAND_TAC "S" THEN
    MATCH_MP_TAC ABC_APP_HYPERELLIPTIC_FORM_BOUND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < H pow (2 * k0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT] THEN
  MATCH_MP_TAC(ISPEC `H pow (2 * k0)` REAL_LE_LCANCEL_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `c pow 2 * H pow (2 * k0) * H <= S * H pow (2 * k0)` THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finiteness of the rational points.                                        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_HYPERELLIPTIC_FALTINGS = prove
 (`!(a:num->real) d.
        5 <= d /\ (!i. rational(a i)) /\ ~(a d = &0) /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
        ==> FINITE {(x,y) | x,y | rational x /\ rational y /\
                                  y pow 2 = sum(0..d) (\i. a i * x pow i)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`] ABC_APP_POLY_CLEAR_DENOMINATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(D = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?n. EVEN n /\ (n = d \/ n = SUC d)`
  (X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN ASSUME_TAC)) THENL
   [ASM_CASES_TAC `EVEN d` THENL
     [EXISTS_TAC `d:num`; EXISTS_TAC `SUC d`] THEN
    ASM_REWRITE_TAC[EVEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `6 <= n /\ d <= n` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `n = d \/ n = SUC d` THEN UNDISCH_TAC `EVEN n` THEN
    REWRITE_TAC[EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `k0:num` SUBST1_TAC) THEN
    ASM_CASES_TAC `k0 <= 2` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?b:num->real. (!i. integer(b i)) /\
                              (!i. i <= d ==> b i = D pow 2 * a i) /\
                              (!i. ~(i <= d) ==> b i = &0)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\i:num. if i <= d then (D:real) pow 2 * a i else &0` THEN
    SIMP_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[INTEGER_CLOSED; REAL_POW_2; GSYM REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. sum(0..n) (\i. b i * t pow i) =
                    D pow 2 * sum(0..d) (\i. a i * t pow i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`\i. (b:num->real) i * t pow i`; `0..d`; `0..n`]
      SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET_NUMSEG; IN_NUMSEG] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~((j:num) <= d)`
       (fun th -> ASM_SIMP_TAC[th; REAL_MUL_LZERO]) THEN
      ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. vsum(0..n) (\i. Cx(b i) * z pow i) =
         Cx(D pow 2) * vsum(0..d) (\i. Cx(a i) * z pow i)) /\
    (!z. vsum(1..n) (\i. Cx(&i * b i) * z pow (i - 1)) =
         Cx(D pow 2) * vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `z:complex` THENL
     [MP_TAC(ISPECL [`\i. Cx((b:num->real) i) * z pow i`; `0..d`; `0..n`]
        VSUM_SUPERSET);
      MP_TAC(ISPECL [`\i. Cx(&i * (b:num->real) i) * z pow (i - 1)`;
                     `1..d`; `1..n`] VSUM_SUPERSET)] THEN
    (ANTS_TAC THENL
      [REWRITE_TAC[SUBSET_NUMSEG; IN_NUMSEG] THEN
       CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
       X_GEN_TAC `j:num` THEN STRIP_TAC THEN
       SUBGOAL_THEN `~((j:num) <= d)`
        (fun th -> ASM_SIMP_TAC[th; REAL_MUL_RZERO; COMPLEX_MUL_LZERO;
                                COMPLEX_VEC_0]) THEN
       ASM_ARITH_TAC;
       DISCH_THEN SUBST1_TAC]) THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    ASM_SIMP_TAC[CX_MUL; COMPLEX_MUL_ASSOC] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC ABC_APP_LANGEVIN_FORM THEN
  DISCH_THEN(MP_TAC o SPECL [`b:num->real`; `n:num`; `&1 / &2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_POW_EQ_0; ARITH_EQ] THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    SUBGOAL_THEN `~((b:num->real) d = &0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LE_REFL; REAL_ENTIRE; REAL_POW_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    UNDISCH_TAC `n = d \/ n = SUC d` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SUC_SUB1];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{(x,y) | x IN ({x | sum(0..d) (\i. a i * x pow i) = &0} UNION
                   {p / q | p IN {p | integer p /\
                                      abs p <= sum(0..n) (\i. abs(b i)) /
                                               c pow 2} /\
                            q IN {q | integer q /\
                                      abs q <= sum(0..n) (\i. abs(b i)) /
                                               c pow 2}}) /\
             y IN {sqrt(sum(0..d) (\i. a i * x pow i)),
                   --sqrt(sum(0..d) (\i. a i * x pow i))}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FINITE_UNION] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_POLYFUN_FINITE_ROOTS] THEN EXISTS_TAC `d:num` THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL];
      MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
      REWRITE_TAC[REAL_ABS_BOUNDS; FINITE_INTSEG]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    ASM_CASES_TAC `y = &0` THENL
     [DISJ1_TAC THEN UNDISCH_TAC `y pow 2 = sum(0..d) (\i. a i * x pow i)` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      DISJ2_TAC] THEN
    MP_TAC(SPECL [`a:num->real`; `d:num`; `b:num->real`; `n:num`; `D:real`;
                  `c:real`; `x:real`; `y:real`]
      ABC_APP_HYPERELLIPTIC_POINT_BOUND) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    UNDISCH_TAC `y pow 2 = sum(0..d) (\i. a i * x pow i)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[POW_2_SQRT_ABS] THEN REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
