(* ========================================================================= *)
(* The steps of the theorem of Matiyasevich, Robinson, Davis and Putnam      *)
(* (MRDP).                                                                   *)
(*                                                                           *)
(* Terms nterm are polynomials with natural coefficients in variables        *)
(* Nvar i, formulas nform are built from equations of terms by               *)
(* conjunction, disjunction, existential and bounded universal               *)
(* quantification, and a set of assignments num -> num is ndiophantine if    *)
(* it is the projection of the solution set of an equation of terms.         *)
(* Exponentiation is diophantine (through the Pell equation, a port of       *)
(* HOL Light's Examples/pell.ml), so are binomial coefficients, factorials   *)
(* and products of arithmetic progressions, and diophantine sets are closed  *)
(* under bounded universal quantification (Davis, Putnam, Robinson;          *)
(* NDIOPHANTINE_BOUNDED_FORALL).                                             *)
(*                                                                           *)
(* Also Lagrange's four-square theorem for the integers (INT_FOUR_SQUARES,   *)
(* a port of 100/four_squares.ml).                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 180 of 240 theorems of this file are kept.    *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Library/prime.ml";;
needs "Library/floor.ml";;
needs "Elliptic/h10examples.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mrdp_iface = !the_interface;;
let ellport_mrdp_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Terms, formulas and diophantine sets of assignments; the Pell             *)
(* sequences of Examples/pell.ml (there called X and Y).                     *)
(* ------------------------------------------------------------------------- *)

(* Terms: polynomials with natural coefficients in the variables Nvar i.     *)

let nterm_INDUCT,nterm_RECURSION = define_type
 "nterm = Nvar num | Nconst num | Nadd nterm nterm | Nmul nterm nterm";;

let nval = define
 `(nval (v:num->num) (Nvar i) = v i) /\
  (nval v (Nconst n) = n) /\
  (nval v (Nadd s t) = nval v s + nval v t) /\
  (nval v (Nmul s t) = nval v s * nval v t)`;;

(* Formulas: equations of terms, conjunction, disjunction, existential      *)
(* quantification and bounded universal quantification                      *)
(* (Nall x t p: for all x < t, p; the bound t is evaluated outside).         *)

let nform_INDUCT,nform_RECURSION = define_type
 "nform = Neq nterm nterm | Nand nform nform | Nor nform nform
        | Nex num nform | Nall num nterm nform";;

let nholds = define
 `(nholds (v:num->num) (Neq s t) <=> nval v s = nval v t) /\
  (nholds v (Nand p q) <=> nholds v p /\ nholds v q) /\
  (nholds v (Nor p q) <=> nholds v p \/ nholds v q) /\
  (nholds v (Nex x p) <=> ?n. nholds (\i. if i = x then n else v i) p) /\
  (nholds v (Nall x t p) <=>
        !n. n < nval v t ==> nholds (\i. if i = x then n else v i) p)`;;

(* A set of assignments is diophantine if it is the set of v for which some *)
(* equation p = q of terms has a solution, the even variables being v and   *)
(* the odd ones the unknowns.                                               *)

let ndiophantine = new_definition
 `ndiophantine (s:(num->num)->bool) <=>
        ?p q. !v. v IN s <=>
                  ?w. nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) p =
                      nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) q`;;

let XPELL_DEF_TH_1 = prove
 (`!a. ?X. !n. X n = if n = 0 then 1
                     else if n = 1 then a
                     else 2 * a * X(n-1) - X(n-2)`,
  GEN_TAC THEN MATCH_MP_TAC(MATCH_MP WF_REC WF_num) THEN
  ASM_SMT_TAC[]);;

(* The Pell sequences of Examples/pell.ml: x_n + y_n sqrt(a^2 - 1) =         *)
(* (a + sqrt(a^2 - 1))^n.                                                   *)

let XPELL_DEF =
  new_specification ["xpell"] (REWRITE_RULE[SKOLEM_THM] XPELL_DEF_TH_1);;

let YPELL_DEF_TH_1 = prove
 (`!a. ?Y. !n. Y n = if n = 0 then 0
                     else if n = 1 then 1
                     else 2 * a * Y(n-1) - Y(n-2)`,
  GEN_TAC THEN MATCH_MP_TAC(MATCH_MP WF_REC WF_num) THEN
  ASM_SMT_TAC[]);;

let YPELL_DEF =
  new_specification ["ypell"] (REWRITE_RULE[SKOLEM_THM] YPELL_DEF_TH_1);;

(* ------------------------------------------------------------------------- *)
(* The Pell equation and exponentiation: a port of HOL Light's               *)
(* Examples/pell.ml by John Harrison. The theorems carry the prefix          *)
(* SPL_, and sqrt is Multivariate's. DIOPH_Y and DIOPH_EXP_LEMMA of the      *)
(* original are PELL_DIOPH_Y and PELL_DIOPH_EXP here.                        *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let SPL_PELL_INDUCTION = prove
 (`P 0 /\ P 1 /\ (!n. P n /\ P (n + 1) ==> P(n + 2)) ==> !n. P n`,
  STRIP_TAC THEN
  SUBGOAL_THEN `!n. P n /\ P(n + 1)` (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  ASM_SIMP_TAC[ADD1; ARITH_RULE `SUC(n + 1) = n + 2`]);;

(* ------------------------------------------------------------------------- *)
(* Useful number-theoretic basics                                            *)
(* ------------------------------------------------------------------------- *)

let SPL_ROOT_NONPOWER = prove
 (`!p q d n. ~(q = 0) /\ (p EXP n = d * q EXP n) ==> ?a. d = a EXP n`,
  MESON_TAC[EXP_MULT_EXISTS; MULT_SYM]);;

let SPL_INTEGER_SUB_LEMMA = prove
 (`!x y. ?n. (&x - &y) pow 2 = &n pow 2`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN MP_TAC (SPECL [`&x`; `&y`] REAL_LE_TOTAL) THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN DISCH_TAC THENL
   [EXISTS_TAC `y - x:num`; EXISTS_TAC `x - y:num`] THEN
  ASM_SMT_TAC[REAL_POW_2]);;

let SPL_SQRT_POW_2 = prove
 (`!a. ~(a = 0) ==> sqrt(&a pow 2 - &1) pow 2 = &a pow 2 - &1`,
  SIMP_TAC[SQRT_POW_2; REAL_SUB_LE; REAL_POW_LE_1; REAL_OF_NUM_LE;
           ARITH_RULE `1 <= a <=> ~(a = 0)`]);;

let SPL_REAL_OF_NUM_SUB1 = prove
 (`!a. ~(a = 0) ==> &(a EXP 2 - 1) = &a pow 2 - &1`,
  SIMP_TAC[GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_SUB; LE_1; EXP_EQ_0]);;

let SPL_SQRT_LINEAR_EQ = prove
 (`!a u v x y.
       2 <= a
       ==> ((&u + &v * sqrt(&a pow 2 - &1) = &x + &y * sqrt(&a pow 2 - &1)) <=>
            (u = x) /\ (v = y))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(LABEL_TAC "e") THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  X_CHOOSE_THEN `p:num` (LABEL_TAC "p")
   (SPECL [`u:num`; `x:num`] SPL_INTEGER_SUB_LEMMA) THEN
  X_CHOOSE_THEN `q:num` (LABEL_TAC "q")
   (SPECL [`y:num`; `v:num`] SPL_INTEGER_SUB_LEMMA) THEN
  MP_TAC(SPECL [`p:num`; `q:num`; `a EXP 2 - 1`; `2`] SPL_ROOT_NONPOWER) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_POW_EQ_0];
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL;
                  GSYM REAL_OF_NUM_POW] THEN
      MP_TAC(SPEC `a:num` SPL_SQRT_POW_2) THEN
      ASM_SIMP_TAC[SPL_REAL_OF_NUM_SUB1;
                   ARITH_RULE `2 <= a ==> ~(a = 0)`] THEN
      MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["e"; "p"; "q"] THEN
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
  MP_TAC(SPECL [`b:num`; `a:num`; `2`] EXP_MONO_LT) THEN
  MP_TAC(SPECL [`b + 1`; `a:num`; `2`] EXP_MONO_LE) THEN
  MP_TAC(SPECL [`2`; `a:num`; `2`] EXP_MONO_LE) THEN
  ASM_SMT_TAC[EXP_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Recurrence defining the solutions.                                        *)
(* ------------------------------------------------------------------------- *)

let SPL_X_CLAUSES = prove
 (`(!a. xpell a 0 = 1) /\
   (!a. xpell a 1 = a) /\
   (!a n. xpell a (n + 2) = 2 * a * xpell a (n + 1) - xpell a (n))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [XPELL_DEF] THEN
  REWRITE_TAC[ARITH_EQ; ADD_EQ_0; ARITH_RULE `~(n + 2 = 1)`] THEN
  REWRITE_TAC[ARITH_RULE `((n + 2) - 2 = n) /\ ((n + 2) - 1 = n + 1)`]);;

let SPL_Y_CLAUSES = prove
 (`(!a. ypell a 0 = 0) /\
   (!a. ypell a 1 = 1) /\
   (!a n. ypell a (n + 2) = 2 * a * ypell a (n + 1) - ypell a (n))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [YPELL_DEF] THEN
  REWRITE_TAC[ARITH_EQ; ADD_EQ_0; ARITH_RULE `~(n + 2 = 1)`] THEN
  REWRITE_TAC[ARITH_RULE `((n + 2) - 2 = n) /\ ((n + 2) - 1 = n + 1)`]);;

(* ------------------------------------------------------------------------- *)
(* An obvious but tiresome lemma: the Xs and Ys increase. First one step of  *)
(* the recurrence z = 2 a x - y, over the naturals and the reals.            *)
(* ------------------------------------------------------------------------- *)

let SPL_PELL_STEP = prove
 (`!a x y. ~(a = 0) /\ y <= x
           ==> x <= 2 * a * x - y /\
               (2 * a * x - y) + y = 2 * a * x /\
               &(2 * a * x - y) = &2 * &a * &x - &y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `y <= 2 * a * x /\ x <= 2 * a * x - y` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`1`; `a:num`; `x:num`] LE_MULT_RCANCEL) THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; REAL_OF_NUM_MUL; SUB_ADD]]);;

let SPL_X_INCREASES = prove
 (`!a n. ~(a = 0) ==> xpell a n <= xpell a (n + 1)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ADD1; ARITH_RULE `0 + 1 = 1 /\ (n + 1) + 1 = n + 2`;
               SPL_X_CLAUSES; SPL_PELL_STEP;
               ARITH_RULE `1 <= a <=> ~(a = 0)`]);;

let SPL_Y_INCREASES = prove
 (`!a n. ~(a = 0) ==> ypell a n <= ypell a (n + 1)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ADD1; ARITH_RULE `0 + 1 = 1 /\ (n + 1) + 1 = n + 2`;
               SPL_Y_CLAUSES; SPL_PELL_STEP; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Show that the expression is a power of the basis.                         *)
(* ------------------------------------------------------------------------- *)

let SPL_XY_POWER = prove
 (`!a s n. ~(a = 0) /\ s pow 2 = &a pow 2 - &1
           ==> &(xpell a n) + &(ypell a n) * s = (&a + s) pow n`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s")) THEN
  MATCH_MP_TAC SPL_PELL_INDUCTION THEN
  ASM_SIMP_TAC[SPL_X_CLAUSES; SPL_Y_CLAUSES; SPL_PELL_STEP; SPL_X_INCREASES;
               SPL_Y_INCREASES; REAL_POW_ADD] THEN
  REPEAT CONJ_TAC THEN TRY GEN_TAC THEN USE_THEN "s" MP_TAC THEN
  CONV_TAC REAL_RING);;

let SPL_XY_POWER_POS = prove
 (`!a n. ~(a = 0) ==> (&(xpell a n) + &(ypell a n) * sqrt(&a pow 2 - &1) =
                       (&a + sqrt(&a pow 2 - &1)) pow n)`,
  ASM_SMT_TAC[SPL_XY_POWER; SPL_SQRT_POW_2]);;

let SPL_XY_POWER_NEG = prove
 (`!a n. ~(a = 0) ==> (&(xpell a n) - &(ypell a n) * sqrt(&a pow 2 - &1) =
                       (&a - sqrt(&a pow 2 - &1)) pow n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `--sqrt(&a pow 2 - &1)`; `n:num`] SPL_XY_POWER) THEN
  ASM_SIMP_TAC[REAL_POW_NEG; ARITH; SPL_SQRT_POW_2; REAL_MUL_RNEG;
               GSYM real_sub]);;

(* ------------------------------------------------------------------------- *)
(* Hence all members of recurrence relations are Pell solutions.             *)
(* ------------------------------------------------------------------------- *)

let SPL_XY_ARE_SOLUTIONS = prove
 (`!a n. ~(a = 0)
         ==> ((xpell a n) EXP 2 = (a EXP 2 - 1) * (ypell a n) EXP 2 + 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP SPL_XY_POWER_NEG) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP SPL_XY_POWER_POS) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th ->
   MP_TAC(MK_COMB(AP_TERM `( * )` (CONJUNCT1 th),CONJUNCT2 th))) THEN
  REWRITE_TAC[GSYM REAL_POW_MUL; REAL_ARITH `(x + y) * (x - y) = x * x - y *
    y`] THEN
  ONCE_REWRITE_TAC[AC REAL_MUL_AC
    `(a * b) * (c * d) = (a * c) * (b * d)`] THEN
  ASM_SIMP_TAC[GSYM REAL_POW_2; SPL_SQRT_POW_2] THEN
  ASM_SMT_TAC[REAL_POW_ONE; REAL_OF_NUM_POW; REAL_POW_LE_1; REAL_OF_NUM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* And they are all solutions.                                               *)
(* ------------------------------------------------------------------------- *)

let SPL_X_DEGENERATE = prove
 (`!n. xpell 1 n = 1`,
  MATCH_MP_TAC SPL_PELL_INDUCTION THEN SIMP_TAC[SPL_X_CLAUSES; ARITH]);;

let SPL_Y_DEGENERATE = prove
 (`!n. ypell 1 n = n`,
  MATCH_MP_TAC SPL_PELL_INDUCTION THEN SIMP_TAC[SPL_Y_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ARITH_TAC);;

let SPL_SOLUTIONS_INDUCTION = prove
 (`!a x y.
        ~(a = 0) /\ ~(a = 1) /\ ~(y = 0) /\
        (x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1)
        ==> ?x' y'. x' < x /\ y' < y /\
                    (x' EXP 2 = (a EXP 2 - 1) * y' EXP 2 + 1) /\
                    (&x + &y * sqrt(&a pow 2 - &1) =
                     (&x' + &y' * sqrt(&a pow 2 - &1)) *
                     (&a + sqrt(&a pow 2 - &1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x <= a * y:num` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SYM(REWRITE_RULE[NOT_SUC]
      (SPECL [`x:num`; `y:num`; `SUC 1`] EXP_MONO_LE))] THEN
    ASM_SMT_TAC[MULT_EXP; EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(a EXP 2 - 1) * y <= a * x:num` ASSUME_TAC THENL
   [SUBGOAL_THEN `(a EXP 2 - 1) * y EXP 2 < a * x * y` MP_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[MULT_ASSOC; EXP_2; LT_MULT_RCANCEL; LT_IMP_LE]] THEN
    ASM_SMT_TAC[LE_SUC_LT; ADD1; MULT_SYM; EXP_2; MULT_ASSOC; LE_MULT_LCANCEL];
    ALL_TAC] THEN
  ABBREV_TAC `u = a * x - (a EXP 2 - 1) * y` THEN
  ABBREV_TAC `v = a * y - x:num` THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `v:num`] THEN
  SUBGOAL_THEN
   `&u = &a * &x - (&a pow 2 - &1) * &y /\ &v = &a * &y - &x /\
    &x pow 2 = (&a pow 2 - &1) * &y pow 2 + &1`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x2")))
  THENL
   [ASM_SMT_TAC[REAL_OF_NUM_SUB; REAL_OF_NUM_MUL; SPL_REAL_OF_NUM_SUB1;
     REAL_OF_NUM_POW; REAL_OF_NUM_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(c /\ d) /\ (c ==> a /\ b) ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
                GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    MP_TAC(SPEC `a:num` SPL_SQRT_POW_2) THEN
    ASM_SIMP_TAC[SPL_REAL_OF_NUM_SUB1] THEN USE_THEN "x2" MP_TAC THEN
    CONV_TAC REAL_RING;
    DISCH_TAC] THEN
  SUBGOAL_THEN `x = a * u + (a EXP 2 - 1) * v /\ y = a * v + u` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
      GSYM REAL_OF_NUM_MUL; SPL_REAL_OF_NUM_SUB1] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `a:num`; `u:num`] LE_MULT_RCANCEL) THEN
  MP_TAC(SPECL [`1`; `a:num`; `v:num`] LE_MULT_RCANCEL) THEN
  ASM_SMT_TAC[EXP_2]);;

let SPL_SOLUTIONS_ARE_XY = prove
 (`!a x y.
    ~(a = 0) /\
    (x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1)
    ==> ?n. (x = xpell a n) /\ (y = ypell a n)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `a = 1` THENL
   [ASM_SIMP_TAC[ARITH; MULT_CLAUSES; EXP_2; MULT_EQ_1; SPL_X_DEGENERATE;
      SPL_Y_DEGENERATE; GSYM EXISTS_REFL];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?n. &x + &y * sqrt(&a pow 2 - &1) =
                    (&a + sqrt(&a pow 2 - &1)) pow n`
  MP_TAC THENL
   [UNDISCH_TAC `x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1` THEN
    SPEC_TAC(`x:num`,`x:num`) THEN SPEC_TAC(`y:num`,`y:num`) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `y0:num` THEN DISCH_TAC THEN
    X_GEN_TAC `x0:num` THEN
    ASM_CASES_TAC `y0 = 0` THENL
     [ASM_REWRITE_TAC[EXP_2; MULT_CLAUSES; ADD_CLAUSES; MULT_EQ_1] THEN
      ASM_SMT_TAC[real_pow]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`a:num`; `x0:num`; `y0:num`] SPL_SOLUTIONS_INDUCTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:num` (X_CHOOSE_THEN `y1:num`
        STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y1:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x1:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    EXISTS_TAC `SUC n` THEN REWRITE_TAC[real_pow; REAL_MUL_AC]; ALL_TAC] THEN
  ASM_SMT_TAC[SPL_XY_POWER_POS; SPL_SQRT_LINEAR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Addition formulas.                                                        *)
(* ------------------------------------------------------------------------- *)

let SPL_ADDITION_FORMULA_POS = prove
 (`!a m n.
     ~(a = 0)
     ==> ((xpell a (m + n) =
           xpell a m * xpell a n + (a EXP 2 - 1) * ypell a m * ypell a n) /\
          (ypell a (m + n) = xpell a m * ypell a n + xpell a n * ypell a m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `a = 1` THENL
   [ASM_REWRITE_TAC[SPL_X_DEGENERATE; SPL_Y_DEGENERATE; ARITH; MULT_CLAUSES;
      ADD_AC]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `m + n:num`] SPL_XY_POWER_POS) THEN
  MP_TAC(SPECL [`a:num`; `m:num`] SPL_XY_POWER_POS) THEN
  MP_TAC(SPEC_ALL SPL_XY_POWER_POS) THEN
  ASM_REWRITE_TAC[REAL_POW_ADD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[REAL_ARITH `(a + b * s) * (c + d * s) = (a * c + (s * s) * b *
    d) + (a * d + b * c) * s`; GSYM REAL_POW_2; SPL_SQRT_POW_2] THEN
  ASM_SMT_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_SUB; REAL_POW_LE_1;
    REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; SPL_SQRT_LINEAR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Some stronger monotonicity theorems for Y.                                *)
(* ------------------------------------------------------------------------- *)

let SPL_X_POS = prove
 (`!a n. ~(a = 0) ==> 1 <= xpell a n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP SPL_XY_ARE_SOLUTIONS) THEN
  ASM_CASES_TAC `xpell a n = 0` THEN ASM_REWRITE_TAC[EXP_2; MULT_CLAUSES] THEN
  ASM_ARITH_TAC);;

let SPL_Y_INCREASES_SUC = prove
 (`!a n. ~(a = 0) ==> ypell a n < ypell a (SUC n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADD1; SPL_ADDITION_FORMULA_POS;
    SPL_X_CLAUSES; SPL_Y_CLAUSES] THEN
  MP_TAC(SPECL [`1`; `a:num`; `ypell a n`] LE_MULT_RCANCEL) THEN
  MP_TAC(SPEC_ALL SPL_X_POS) THEN ASM_ARITH_TAC);;

let SPL_Y_INCREASES_LT = prove
 (`!a m n. ~(a = 0) /\ m < n ==> ypell a m < ypell a n`,
  GEN_TAC THEN ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN
  ASM_SIMP_TAC[SPL_Y_INCREASES_SUC] THEN ARITH_TAC);;

let SPL_Y_INJ = prove
 (`!a m n. ~(a = 0) ==> ((ypell a m = ypell a n) <=> (m = n))`,
  ASM_SMT_TAC[SPL_Y_INCREASES_LT]);;

let SPL_Y_EQ_0 = prove
 (`!a n. ~(a = 0) ==> ((ypell a n = 0) <=> (n = 0))`,
  REPEAT STRIP_TAC THEN
  SUBST1_TAC(SYM(SPEC `a:num` (CONJUNCT1 SPL_Y_CLAUSES))) THEN
  ASM_SIMP_TAC[SPL_Y_INJ; SPL_Y_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* One for X (to get the same as Y, need a /= 1).                            *)
(* ------------------------------------------------------------------------- *)

let SPL_X_INCREASES_LE = prove
 (`!a m n. ~(a = 0) /\ m <= n ==> xpell a m <= xpell a n`,
  GEN_TAC THEN ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
  ASM_SIMP_TAC[ADD1; SPL_X_INCREASES; LE_REFL] THEN ARITH_TAC);;

let SPL_X_INCREASES_LT = prove
 (`!a m n. ~(a = 0) /\ ~(a = 1) /\ m < n ==> xpell a m < xpell a n`,
  GEN_TAC THEN ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `a = 1` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN
  CONJ_TAC THENL [ARITH_TAC; X_GEN_TAC `n:num`] THEN
  ASM_SIMP_TAC[ADD1; SPL_ADDITION_FORMULA_POS; SPL_X_CLAUSES;
               SPL_Y_CLAUSES] THEN
  MP_TAC(SPECL [`2`; `a:num`; `xpell a n`] LE_MULT_RCANCEL) THEN
  MP_TAC(SPEC_ALL SPL_X_POS) THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Coprimality of "X a n" and "Y a n".                                       *)
(* ------------------------------------------------------------------------- *)

let SPL_XY_COPRIME = prove
 (`!a n. ~(a = 0) ==> coprime(xpell a n,ypell a n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP SPL_XY_ARE_SOLUTIONS) THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Divisibility properties.                                                  *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_DIVIDES_LEMMA = prove
 (`!a k n. ~(a = 0) ==> (ypell a n) divides (ypell a (n * k))`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MULT_CLAUSES; SPL_Y_CLAUSES; DIVIDES_0;
               SPL_ADDITION_FORMULA_POS] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUMBER_RULE);;

let SPL_Y_DIVIDES = prove
 (`!a m n. ~(a = 0) ==> ((ypell a m) divides (ypell a n) <=> m divides n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    ASM_SIMP_TAC[LEFT_IMP_EXISTS_THM; SPL_Y_DIVIDES_LEMMA]] THEN
  ASM_CASES_TAC `m = 0` THEN
  ASM_SIMP_TAC[SPL_Y_CLAUSES; DIVIDES_ZERO; SPL_Y_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `m:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = n DIV m` THEN ABBREV_TAC `r = n MOD m` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ypell a m divides ypell a r`
   (MP_TAC o MATCH_MP DIVIDES_LE) THENL
   [MP_TAC(SPECL [`a:num`; `q:num`; `m:num`]
      (ONCE_REWRITE_RULE[MULT_SYM] SPL_Y_DIVIDES_LEMMA)) THEN
    MP_TAC(SPECL [`a:num`; `q * m:num`] SPL_XY_COPRIME) THEN
    UNDISCH_TAC `ypell a m divides ypell a (q * m + r)` THEN
    ASM_SIMP_TAC[SPL_ADDITION_FORMULA_POS] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SPL_Y_EQ_0; GSYM NOT_LT; SPL_Y_INCREASES_LT; ADD_CLAUSES] THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* A lower bound theorem.                                                    *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_LOWERBOUND = prove
 (`!a n. (2 * a - 1) EXP n <= ypell a (n + 1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[EXP; ARITH; SPL_Y_CLAUSES] THEN
  ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[ARITH; MULT_CLAUSES; LE_0;
    ARITH_RULE `SUC n + 1 = n + 2`; SPL_Y_CLAUSES] THEN
  TRANS_TAC LE_TRANS `(2 * a - 1) * ypell a (n + 1)` THEN
  ASM_SMT_TAC[LE_MULT_LCANCEL; RIGHT_SUB_DISTRIB; SPL_Y_INCREASES]);;

let SPL_Y_UPPERBOUND = prove
 (`!a n. ypell a (n + 1) <= (2 * a) EXP n`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[EXP; ADD_CLAUSES; SPL_Y_CLAUSES; LE_REFL;
    ARITH_RULE `SUC(n + 1) = n + 2`] THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b ==> a - c <= b:num`) THEN
  ASM_REWRITE_TAC[MULT_ASSOC; LE_MULT_LCANCEL]);;

(* ------------------------------------------------------------------------- *)
(* Now a key congruence.                                                     *)
(* ------------------------------------------------------------------------- *)

let SPL_XY_Y3_CONGRUENCE = prove
 (`!a n k. ~(a = 0)
           ==> ?q. ypell a (n * k) =
                   k * (xpell a n) EXP (k - 1) * ypell a n +
                   q * (ypell a n) EXP 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?q r. ypell a (n * k) =
          k * (xpell a n) EXP (k - 1) * ypell a n + q * (ypell a n) EXP 3 /\
          xpell a (n * k) = (xpell a n) EXP k + r * (ypell a n) EXP 2`
  MP_TAC THENL
   [SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
     [REPEAT(EXISTS_TAC `0`) THEN
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EXP; SPL_X_CLAUSES;
                  SPL_Y_CLAUSES];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `r:num` MP_TAC)) THEN
    ASM_SIMP_TAC[MULT_CLAUSES; SPL_ADDITION_FORMULA_POS; SUC_SUB1; EXP] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    EXISTS_TAC `xpell a n * q + r` THEN
    EXISTS_TAC `xpell a n * r + (a EXP 2 - 1) *
                (k * xpell a n EXP (k - 1) + q * ypell a n EXP 2)` THEN
    ASM_SMT_TAC[EXP];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The other key divisibility result.                                        *)
(* ------------------------------------------------------------------------- *)

let SPL_Y2_DIVIDES = prove
 (`!a m n. ~(a = 0)
           ==> (((ypell a m) EXP 2) divides (ypell a n) <=>
                (m * ypell a m) divides n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [ASM_SMT_TAC[SPL_Y_CLAUSES; DIVIDES_ZERO; EXP_2; SPL_Y_INJ];
     ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `!c. (a ==> c) /\ (b ==> c) /\ (c ==> (a <=> b)) ==> (a <=> b)`) THEN
  EXISTS_TAC `m divides n` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SPL_Y_DIVIDES; divides; EXP_2; MULT_ASSOC];
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  MP_TAC(SPECL [`a:num`; `m:num`; `k:num`] SPL_XY_Y3_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
  ASM_SIMP_TAC[EXP_2; DIVIDES_LMUL2_EQ; SPL_Y_EQ_0; NUM_RING
   `k * e * y + q * y EXP 3 = y * (k * e + q * y EXP 2)`] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `coprime(e,y) ==> (y divides k * e + q * y * y <=> y divides k)`) THEN
  ASM_SIMP_TAC[COPRIME_LEXP; SPL_XY_COPRIME]);;

(* ------------------------------------------------------------------------- *)
(* Some more congruences.                                                    *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_GE = prove
 (`!a n. ~(a = 0) ==> n <= ypell a n`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[SPL_Y_INCREASES_SUC]);;

let SPL_Y_CONG = prove
 (`!a m n. ~(a = 0) /\ (2 * a == 2) (mod m) ==> (ypell a n == n) (mod m)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC SPL_PELL_INDUCTION THEN
  REWRITE_TAC[SPL_Y_CLAUSES; CONG_REFL] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(SPECL [`a:num`; `ypell a (n + 1)`; `ypell a n`] SPL_PELL_STEP) THEN
  ASM_SIMP_TAC[SPL_Y_INCREASES] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SPEC_TAC(`2 * a * ypell a (n + 1) - ypell a n`,`z:num`) THEN
  UNDISCH_TAC `(2 * a == 2) (mod m)` THEN CONV_TAC NUMBER_RULE);;

let SPL_Y_N_MOD2 = prove
 (`!a n. ~(a = 0) ==> ?q. ypell a n = 2 * q + n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `2`; `n:num`] SPL_Y_CONG) THEN
  ASM_SIMP_TAC[CONG_LE; SPL_Y_GE; NUMBER_RULE `(2 * a == 2) (mod 2)`] THEN
  MESON_TAC[MULT_SYM]);;

let SPL_XY_MONO = prove
 (`!a a' n. ~(a = 0) /\ a <= a'
            ==> xpell a n <= xpell a' n /\ ypell a n <= ypell a' n`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(a' = 0) /\ a EXP 2 - 1 <= a' EXP 2 - 1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `a':num`; `2`] EXP_MONO_LE_IMP) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[SPL_X_CLAUSES; SPL_Y_CLAUSES; LE_REFL; ADD1;
    SPL_ADDITION_FORMULA_POS; LE_ADD2; LE_MULT2]);;

let SPL_X_CONGRUENT = prove
 (`!a b c n. ~(a = 0) ==> ?q. xpell (a + b * c) n = xpell a n + q * c`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV) [ADD_SYM] THEN
  MP_TAC(SPECL [`a:num`; `a + b * c:num`; `n:num`] SPL_XY_MONO) THEN
  ASM_SIMP_TAC[LE_ADD; GSYM CONG_LE] THEN DISCH_THEN(K ALL_TAC) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN MATCH_MP_TAC SPL_PELL_INDUCTION THEN
  REWRITE_TAC[SPL_X_CLAUSES; CONG_REFL] THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s")) THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!x y. (z + y:num == w + x) (mod c) /\ (y == x) (mod c)
          ==> (z == w) (mod c)`) THEN
  MAP_EVERY EXISTS_TAC [`xpell a n`; `xpell (a + b * c) n`] THEN
  ASM_SIMP_TAC[SPL_PELL_STEP; SPL_X_INCREASES; ADD_EQ_0] THEN
  REMOVE_THEN "s" MP_TAC THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* A more important congruence.                                              *)
(* ------------------------------------------------------------------------- *)

let SPL_X_CONGRUENT_2NJ_POS = prove
 (`!a n j. ~(a = 0) ==> ?q. xpell a (2 * n + j) + xpell a j = q * xpell a n`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV) [MULT_SYM] THEN
  REWRITE_TAC[GSYM divides; ARITH_RULE `2 * n + j = n + n + j`] THEN
  ASM_SIMP_TAC[SPL_ADDITION_FORMULA_POS] THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP SPL_XY_ARE_SOLUTIONS) THEN
  CONV_TAC NUMBER_RULE);;

let SPL_X_CONGRUENT_4NJ_POS = prove
 (`!a n j. ~(a = 0) ==> ?q. xpell a (4 * n + j) = q * xpell a n + xpell a j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `2 * n + j`] SPL_X_CONGRUENT_2NJ_POS) THEN
  MP_TAC(SPEC_ALL SPL_X_CONGRUENT_2NJ_POS) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 * n + 2 * n + j = 4 * n + j`; GSYM CONG_LE;
               SPL_X_INCREASES_LE; ARITH_RULE `j <= 4 * n + j`] THEN
  CONV_TAC NUMBER_RULE);;

let SPL_X_CONGRUENT_4MNJ_POS = prove
 (`!a m n j. ~(a = 0)
             ==> ?q. xpell a (4 * m * n + j) = q * xpell a n + xpell a j`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `q1:num` o SPECL [`n:num`; `j:num`]) THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `4 * m * n + j`]
    SPL_X_CONGRUENT_4NJ_POS) THEN
  ASM_REWRITE_TAC[ARITH_RULE
   `4 * SUC m * n + j = 4 * n + 4 * m * n + j`] THEN
  DISCH_THEN(X_CHOOSE_THEN `q2:num` SUBST1_TAC) THEN
  EXISTS_TAC `q2 + q1:num` THEN ARITH_TAC);;

let SPL_X_CONGRUENT_2NJ_NEG_LEMMA = prove
 (`!a n j. ~(a = 0) /\ j <= n
           ==> ?q. xpell a (2 * n - j) + xpell a j = q * xpell a n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS])) THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV) [MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM divides; ARITH_RULE `2 * (j + k) - j = (j + k) + k`;
    SPL_ADDITION_FORMULA_POS] THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:num` o MATCH_MP SPL_XY_ARE_SOLUTIONS) THEN
  CONV_TAC NUMBER_RULE);;

let SPL_X_CONGRUENT_2NJ_NEG = prove
 (`!a n j. ~(a = 0) /\ j <= 2 * n
           ==> ?q. xpell a (2 * n - j) + xpell a j = q * xpell a n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `j <= n:num` THEN
  ASM_SIMP_TAC[SPL_X_CONGRUENT_2NJ_NEG_LEMMA] THEN
  MP_TAC(SPECL [`a:num`; `n:num`; `2 * n - j`]
    SPL_X_CONGRUENT_2NJ_NEG_LEMMA) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The "step-down" lemma.                                                    *)
(* ------------------------------------------------------------------------- *)

let SPL_CONG_LT_LE = prove
 (`!m x y. (x == y) (mod m) /\ x < y /\ y <= m ==> x = 0`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[CONG_SYM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[CONG_LE; LT_IMP_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THEN
  MP_TAC(SPECL [`1`; `q:num`; `m:num`] LE_MULT_RCANCEL) THEN
  MP_TAC(SPECL [`q:num`; `m:num`] MULT_EQ_0) THEN ASM_ARITH_TAC);;

let SPL_X_DOUBLE_LT = prove
 (`!a n. ~(a = 0) /\ ~(a = 1) /\ 2 <= n
         ==> 2 * xpell a (n - 1) < xpell a n`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `2 + k = k + 2 /\ (k + 2) - 1 = k + 1`;
              SPL_X_CLAUSES] THEN
  MP_TAC(SPECL [`a:num`; `k:num`] SPL_X_INCREASES) THEN
  MP_TAC(SPECL [`a:num`; `k + 1`] SPL_X_POS) THEN
  MP_TAC(SPECL [`2`; `a:num`; `xpell a (k + 1)`] LE_MULT_RCANCEL) THEN
  ASM_ARITH_TAC);;

(* The step-down lemma for a congruence modulo xpell a n: if i < j <= 2 n    *)
(* and the values at i and j are congruent, then by the reflection           *)
(* j |-> 2 n - j the value at n divides a positive sum or difference of two  *)
(* values that is too small, except in one case.                             *)

let SPL_STEP_DOWN_CONG = prove
 (`!a i j n.
        ~(a = 0) /\ ~(a = 1) /\ i < j /\ j <= 2 * n /\
        (xpell a i == xpell a j) (mod (xpell a n))
        ==> a = 2 /\ n = 1 /\ i = 0 /\ j = 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `i:num`] SPL_X_POS) THEN
  MP_TAC(SPECL [`a:num`; `2 * n - j`] SPL_X_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `n < j:num` ASSUME_TAC THENL
   [ASM_SMT_TAC[SPL_CONG_LT_LE; SPL_X_INCREASES_LE; SPL_X_INCREASES_LT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SPL_X_CONGRUENT_2NJ_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `q1:num`) THEN
  ASM_CASES_TAC `i < n:num` THENL
   [MP_TAC(SPECL [`xpell a n`; `xpell a (2 * n - j) + xpell a i`]
      DIVIDES_LE) THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`xpell a (2 * n - j) + xpell a j = q1 * xpell a n`;
        `(xpell a i == xpell a j) (mod (xpell a n))`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ASM_CASES_TAC `n = 1` THENL
     [ASM_SMT_TAC[SPL_X_CLAUSES];
      MP_TAC(SPEC_ALL SPL_X_DOUBLE_LT) THEN
      MP_TAC(SPECL [`a:num`; `2 * n - j`; `n - 1`] SPL_X_INCREASES_LE) THEN
      MP_TAC(SPECL [`a:num`; `i:num`; `n - 1`] SPL_X_INCREASES_LE) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    MP_TAC(SPECL [`a:num`; `n:num`; `i:num`] SPL_X_CONGRUENT_2NJ_NEG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `q2:num`)] THEN
    MP_TAC(SPECL [`xpell a n`; `xpell a (2 * n - j)`; `xpell a (2 * n - i)`]
      SPL_CONG_LT_LE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`xpell a (2 * n - j) + xpell a j = q1 * xpell a n`;
          `xpell a (2 * n - i) + xpell a i = q2 * xpell a n`;
          `(xpell a i == xpell a j) (mod (xpell a n))`] THEN
        CONV_TAC NUMBER_RULE;
        MATCH_MP_TAC SPL_X_INCREASES_LT THEN ASM_ARITH_TAC;
        MATCH_MP_TAC SPL_X_INCREASES_LE THEN ASM_ARITH_TAC];
      ASM_ARITH_TAC]]);;

let SPL_STEP_DOWN_CONG_2 = prove
 (`!a i k n.
        ~(a = 0) /\ ~(a = 1) /\ 0 < i /\ i <= n /\ k <= 2 * n /\
        (xpell a k == xpell a i) (mod (xpell a n))
        ==> k = i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (NUMBER_RULE
   `(x:num == y) (mod n) ==> (y == x) (mod n)`)) THEN
  ASM_SMT_TAC[SPL_STEP_DOWN_CONG]);;

let SPL_STEP_DOWN_CONG_4 = prove
 (`!a i j n.
        ~(a = 0) /\ ~(a = 1) /\ 0 < i /\ i <= n /\ j < 4 * n /\
        (xpell a j == xpell a i) (mod (xpell a n))
        ==> j = i \/ j = 4 * n - i`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j <= 2 * n` THENL
   [ASM_SMT_TAC[SPL_STEP_DOWN_CONG_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(xpell a (4 * n - j) == xpell a i) (mod (xpell a n))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`; `n:num`; `j - 2 * n`] SPL_X_CONGRUENT_2NJ_POS) THEN
    MP_TAC(SPECL [`a:num`; `n:num`; `j - 2 * n`] SPL_X_CONGRUENT_2NJ_NEG) THEN
    ASM_SIMP_TAC[ARITH_RULE `j < 4 * n ==> j - 2 * n <= 2 * n`; ARITH_RULE
     `~(j <= 2 * n)
      ==> 2 * n + j - 2 * n = j /\ 2 * n - (j - 2 * n) = 4 * n - j`] THEN
    UNDISCH_TAC `(xpell a j == xpell a i) (mod (xpell a n))` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[SPL_STEP_DOWN_CONG_2]);;

let SPL_STEP_DOWN_CONG_STRONG = prove
 (`!a i j n.
        ~(a = 0) /\ ~(a = 1) /\ 0 < i /\ i <= n /\
        (xpell a j == xpell a i) (mod (xpell a n))
        ==> (?q. j = i + 4 * n * q) \/ (?q. j + i = 4 * n * q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`j:num`; `4 * n`] DIVISION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = j DIV (4 * n)` THEN ABBREV_TAC `k = j MOD (4 * n)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`a:num`; `i:num`; `k:num`; `n:num`] SPL_STEP_DOWN_CONG_4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:num`; `q:num`; `n:num`; `k:num`]
      SPL_X_CONGRUENT_4MNJ_POS) THEN
    ASM_REWRITE_TAC[ARITH_RULE `4 * q * n + k = q * 4 * n + k`] THEN
    UNDISCH_TAC
     `(xpell a (q * 4 * n + k) == xpell a i) (mod (xpell a n))` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [DISJ1_TAC THEN EXISTS_TAC `q:num` THEN ARITH_TAC;
    DISJ2_TAC THEN EXISTS_TAC `q + 1` THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Diophantine nature of the Y sequence.                                     *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_DIOPH = prove
 (`~(a = 0) /\ ~(a = 1) /\ ~(y = 0)
   ==> ((y = ypell a k) <=>
        ?x u v r b p q s t c d.
                0 < r /\
                (x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1) /\
                (u EXP 2 = (a EXP 2 - 1) * v EXP 2 + 1) /\
                (s EXP 2 = (b EXP 2 - 1) * t EXP 2 + 1) /\
                (v = r * y EXP 2) /\
                (b = 1 + 4 * p * y) /\
                (b = a + q * u) /\
                (s = x + c * u) /\
                (t = k + 4 * d * y) /\
                k <= y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
    MP_TAC(SPEC_ALL SPL_SOLUTIONS_ARE_XY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (STRIP_ASSUME_TAC o GSYM)) THEN
    MP_TAC(SPECL [`a:num`; `u:num`; `v:num`] SPL_SOLUTIONS_ARE_XY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (STRIP_ASSUME_TAC o GSYM)) THEN
    SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
     [FIND_ASSUM(SUBST1_TAC o SYM) `1 + 4 * p * y = b` THEN
      REWRITE_TAC[ADD_EQ_0; ARITH_EQ]; ALL_TAC] THEN
    MP_TAC(SPECL [`b:num`; `s:num`; `t:num`] SPL_SOLUTIONS_ARE_XY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (STRIP_ASSUME_TAC o GSYM)) THEN
    SUBGOAL_THEN `~(i = 0) /\ i <= n /\ i <= y` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`a:num`; `n:num`; `i:num`] SPL_Y_INCREASES_LT) THEN
      MP_TAC(SPECL [`a:num`; `i:num`] SPL_Y_GE) THEN
      MP_TAC(SPECL [`a:num`; `i:num`] SPL_Y_EQ_0) THEN
      MP_TAC(SPECL [`1`; `r * y:num`; `y:num`] LE_MULT_RCANCEL) THEN
      ASM_SMT_TAC[MULT_EQ_0; EXP_2];
      ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`; `i:num`; `n:num`] SPL_Y2_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `y EXP 2 divides v` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `r * y EXP 2 = v` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`b:num`; `4 * y`; `j:num`] SPL_Y_CONG) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `1 + 4 * p * y = b` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`a:num`; `q:num`; `u:num`; `j:num`] SPL_X_CONGRUENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `q1:num`) THEN
    MP_TAC(SPEC_ALL SPL_STEP_DOWN_CONG_STRONG) THEN
    ASM_SIMP_TAC[LT_NZ] THEN ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`s = xpell a j + q1 * u`; `x + c * u = s:num`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!e. j = i + 4 * n * e ==> (k == i) (mod (4 * y))) /\
      (!e. j + i = 4 * n * e ==> (4 * y) divides (k + i))`
    (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THENL
     [MAP_EVERY UNDISCH_TAC
       [`(t == j) (mod (4 * y))`; `k + 4 * d * y = t`; `i * y divides n`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ASM_SMT_TAC[CONG_IMP_EQ; DIVIDES_LE]] THEN
  DISCH_THEN SUBST_ALL_TAC THEN ABBREV_TAC `m = 2 * k * ypell a k` THEN
  SUBGOAL_THEN `ODD(xpell a m)` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_2; EVEN_ADD; EVEN_MULT; SPL_Y_N_MOD2;
      SPL_XY_ARE_SOLUTIONS];
    ALL_TAC] THEN
  SUBGOAL_THEN `?r. ypell a m = r * ypell a k EXP 2` (X_CHOOSE_TAC `r:num`)
  THENL
   [ASM_SMT_TAC[SPL_Y2_DIVIDES; divides];
    ALL_TAC] THEN
  SUBGOAL_THEN `?b p q. b = 1 + p * 4 * ypell a k /\ b = a + q * xpell a m`
  (X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
    (STRIP_ASSUME_TAC o GSYM)))) THENL
   [MATCH_MP_TAC CHINESE_REMAINDER THEN
    ASM_SIMP_TAC[MULT_EQ_0; ARITH_EQ] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`a:num`; `m:num`] SPL_XY_COPRIME) THEN
      ASM_SIMP_TAC[ARITH_RULE `4 = 2 * 2`; COPRIME_LMUL; COPRIME_2] THEN
      CONV_TAC NUMBER_RULE;
      ASM_MESON_TAC[ODD]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `q:num`; `xpell a m`; `k:num`] SPL_X_CONGRUENT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
  SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `1 + p * 4 * ypell a k = b` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`b:num`; `4 * ypell a k`; `k:num`] SPL_Y_CONG) THEN
  ASM_SIMP_TAC[CONG_LE; SPL_Y_GE] THEN ANTS_TAC THENL
   [UNDISCH_TAC `1 + p * 4 * ypell a k = b` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
  MAP_EVERY EXISTS_TAC
   [`xpell a k`; `xpell a m`; `ypell a m`; `r:num`; `b:num`; `p:num`;
    `q:num`; `xpell b k`; `ypell b k`; `c:num`; `d:num`] THEN
  ASM_SMT_TAC[SPL_XY_ARE_SOLUTIONS; SPL_Y_EQ_0; MULT_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A ratio approaches a^n for large enough k.                                *)
(* ------------------------------------------------------------------------- *)

let SPL_BINOMIALISH_LEMMA = prove
 (`!m n. m EXP n * (m - n) <= m * (m - 1) EXP n`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[EXP; SUB_0; MULT_CLAUSES; LE_REFL] THEN
  TRANS_TAC LE_TRANS `(m - 1) * m EXP n * (m - n)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RIGHT_SUB_DISTRIB];
    ASM_SMT_TAC[MULT_AC; LE_MULT_LCANCEL]]);;

let SPL_EXP_RATIO_LEMMA = prove
 (`!A m n. (2 * A + 1) * n < m
           ==> 2 * A * m EXP n < (2 * A + 1) * (m - 1) EXP n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL SPL_BINOMIALISH_LEMMA) THEN
  SUBGOAL_THEN `?d. m = n + d /\ 2 * A * n < d`
   (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
  THENL [EXISTS_TAC `m - n:num` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB2] THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[LT_MULT_LCANCEL]
   `!k:num. k * a < k * b ==> a < b`) THEN
  EXISTS_TAC `n + d:num` THEN
  MP_TAC(SPECL [`2 * A + 1`; `(n + d) EXP n * d`;
                `(n + d) * ((n + d) - 1) EXP n`] LE_MULT_LCANCEL) THEN
  MP_TAC(SPECL [`(n + d) EXP n`; `2 * A * n`; `d:num`] LT_MULT_LCANCEL) THEN
  ASM_REWRITE_TAC[EXP_EQ_0; ADD_EQ_0] THEN ASM_ARITH_TAC);;

let SPL_XY_EXP_LEMMA = prove
 (`!a k n.
        ~(a = 0) /\
        2 * n * a EXP n < k
        ==> abs(&(ypell (a * k) (n + 1)) / &(ypell k (n + 1)) - &a pow n)
            < &1 / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP (ARITH_RULE
     `a < k ==> ~(k = 0)`)); ALL_TAC] THEN
  SUBGOAL_THEN `0 < ypell k (n + 1)` ASSUME_TAC THENL
   [SUBST1_TAC(SYM(SPEC `k:num` (CONJUNCT1 SPL_Y_CLAUSES))) THEN
    ASM_SIMP_TAC[SPL_Y_INCREASES_LT; ARITH_RULE `0 < n + 1`];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN
  EXISTS_TAC `abs(&(ypell k (n + 1)))` THEN
  ASM_SIMP_TAC[GSYM REAL_ABS_MUL; REAL_SUB_LDISTRIB; REAL_ABS_NUM;
    REAL_LT_IMP_NZ; REAL_OF_NUM_LT; REAL_DIV_LMUL; real_div; REAL_MUL_LID] THEN
  SIMP_TAC[GSYM real_div; REAL_OF_NUM_LT; ARITH; REAL_LT_RDIV_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!lx ly ux uy.
        lx <= x /\ x <= ux /\ ly <= y /\ y <= uy /\
        &2 * uy < &2 * lx + d /\ &2 * ux < &2 * ly + d
        ==> abs(x - y) * &2 < d`) THEN
  MAP_EVERY EXISTS_TAC
   [`&((2 * a * k - 1) EXP n)`; `&((2 * k - 1) EXP n) * &a pow n`;
    `&((2 * a * k) EXP n)`; `&((2 * k) EXP n) * &a pow n`] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LE; SPL_Y_LOWERBOUND; SPL_Y_UPPERBOUND;
    REAL_LE_RMUL_EQ; REAL_POW_LT; REAL_OF_NUM_LT;
    ARITH_RULE `~(a = 0) ==> 0 < a`; REAL_OF_NUM_ADD; REAL_OF_NUM_POW;
    REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `a EXP n * (2 * k - 1) EXP n <= (2 * a * k - 1) EXP n`
  MP_TAC THENL
   [ASM_SMT_TAC[MULT_EXP; EXP_MONO_LE; LEFT_SUB_DISTRIB];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a EXP n`; `2 * k`; `n:num`] SPL_EXP_RATIO_LEMMA) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`1`; `a EXP n`; `n:num`] LE_MULT_RCANCEL) THEN
    ASM_REWRITE_TAC[EXP_EQ_0; ARITH_RULE `1 <= x <=> ~(x = 0)`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[SPL_Y_LOWERBOUND; MULT_EXP]);;

let SPL_ABS_LT_REPRESENTATION = prove
 (`!x y z.
    ~(y = 0)
    ==> (abs(&x / &y - &z) < &1 / &2 <=>
         4 * x EXP 2 + 4 * (y * z) EXP 2 < 8 * x * y * z + y EXP 2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  MP_TAC(SPECL [`&2 * (&x - &y * &z)`; `&y`] REAL_LT_SQUARE_ABS) THEN
  SUBGOAL_THEN `&x / &y - &z = (&x - &y * &z) / &y` SUBST1_TAC THENL
   [UNDISCH_TAC `~(y = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_MUL; REAL_ABS_NUM; REAL_LT_LDIV_EQ;
               REAL_OF_NUM_LT; LE_1] THEN
  REAL_ARITH_TAC);;

let SPL_XY_EXP_LEMMA1 = prove
 (`(?x y z. (a:num = x) /\ (b:num = y) /\ (c:num = z) /\ P x y z) <=>
   P a b c`,
  MESON_TAC[]);;

let SPL_XY_EXP_LEMMA2 =
  CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV SYM_CONV))
           (SPEC_ALL SPL_ABS_LT_REPRESENTATION);;

let SPL_XY_EXP = prove
 (`~(a = 0)
   ==> ((a EXP n = p) <=>
        ?k x y z. (ypell (a * k) (n + 1) = x) /\
                  (ypell k (n + 1) = y) /\
                  (ypell a (n + 1) = z) /\
                  2 * n * z < k /\
                  4 * x EXP 2 + 4 * (y * p) EXP 2 < 8 * x * y * p + y EXP 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SPL_XY_EXP_LEMMA1] THEN
  GEN_REWRITE_TAC (RAND_CONV o BINDER_CONV o LAND_CONV)
    [ARITH_RULE `n < k <=> n < k /\ ~(k = 0)`] THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b <=> ~(a ==> ~b)`] THEN
  ASM_SIMP_TAC[SPL_XY_EXP_LEMMA2; SPL_Y_EQ_0; ADD_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[NOT_IMP] THEN
  REWRITE_TAC[ARITH_RULE `n < k /\ ~(k = 0) <=> n < k`] THEN
  SUBGOAL_THEN `n * a EXP n <= n * ypell a (n + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    TRANS_TAC LE_TRANS `(2 * a - 1) EXP n` THEN
    ASM_SMT_TAC[SPL_Y_LOWERBOUND; EXP_MONO_LE];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXISTS_TAC `2 * n * ypell a (n + 1) + 1` THEN
    ASM_SMT_TAC[REAL_OF_NUM_POW; SPL_XY_EXP_LEMMA];
    ALL_TAC] THEN
  ASM_SMT_TAC[SPL_XY_EXP_LEMMA; REAL_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* Inequalities.                                                             *)
(* ------------------------------------------------------------------------- *)

let SPL_DIOPH_LE = prove
 (`x <= y <=> ?d:num. x + d = y`,
  ASM_SMT_TAC[LE_EXISTS]);;

let SPL_DIOPH_LT = prove
 (`x < y <=> ?d. x + d + 1 = y`,
  ASM_SMT_TAC[LT_EXISTS; ADD1]);;

(* ------------------------------------------------------------------------- *)
(* Exponentiation (from the Pell stuff).                                     *)
(* ------------------------------------------------------------------------- *)

let SPL_Y_0 = prove
 (`!k. ypell 0 k = if k = 1 then 1 else 0`,
  INDUCT_TAC THEN REWRITE_TAC[SPL_Y_CLAUSES; ARITH_EQ] THEN
  SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[SPL_Y_CLAUSES; ARITH;
    ARITH_RULE `SUC(SUC n) = n + 2`] THEN
  REWRITE_TAC[MULT_CLAUSES; SUB_0; ARITH_RULE `~(k + 2 = 1)`]);;

let PELL_DIOPH_Y = prove
 (`!a k y:num.
        ypell a k = y <=>
        (a = 0) /\ (k = 1) /\ (y = 1) \/
        (a = 0) /\ ~(k = 1) /\ (y = 0) \/
        (k = 0) /\ (y = 0) \/
        (a = 1) /\ (y = k) \/
        ~(a = 0) /\ ~(k = 0) /\ ~(a = 1) /\ ~(y = 0) /\
        ?x u v r b p q s t c d.
                0 < r /\
                (x EXP 2 = (a EXP 2 - 1) * y EXP 2 + 1) /\
                (u EXP 2 = (a EXP 2 - 1) * v EXP 2 + 1) /\
                (s EXP 2 = (b EXP 2 - 1) * t EXP 2 + 1) /\
                (v = r * y EXP 2) /\
                (b = 1 + 4 * p * y) /\
                (b = a + q * u) /\
                (s = x + c * u) /\
                (t = k + 4 * d * y) /\
                k <= y`,
  ASM_SMT_TAC[SPL_Y_0; SPL_Y_DEGENERATE; SPL_Y_EQ_0;
    SPL_Y_DIOPH]);;

let PELL_DIOPH_EXP = prove
 (`!m n p:num.
        m EXP n = p <=>
        (m = 0) /\ (n = 0) /\ (p = 1) \/
        (m = 0) /\ ~(n = 0) /\ (p = 0) \/
        ~(m = 0) /\
        ?k x y z. (ypell (m * k) (n + 1) = x) /\
                  (ypell k (n + 1) = y) /\
                  (ypell m (n + 1) = z) /\
                  2 * n * z < k /\
                  4 * x EXP 2 + 4 * (y * p) EXP 2 < 8 * x * y * p + y EXP 2`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
   [SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[EXP; MULT_CLAUSES; NOT_SUC; EQ_SYM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[SPL_XY_EXP]);;

(* ------------------------------------------------------------------------- *)
(* Diophantine sets of assignments: equations and inequalities of terms,     *)
(* intersection, union, existential quantification, substitution,            *)
(* finiteness of the support, and exponentiation.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Merging two assignments (even and odd variables) and substitution.        *)
(* ------------------------------------------------------------------------- *)

let sna_merge = new_definition
 `sna_merge (v:num->A) (w:num->A) =
        \i. if EVEN i then v(i DIV 2) else w(i DIV 2)`;;

let SNA_MERGE = prove
 (`!v w:num->A i.
        sna_merge v w i = if EVEN i then v(i DIV 2) else w(i DIV 2)`,
  REWRITE_TAC[sna_merge]);;

let SNA_MERGE_EVEN = prove
 (`!v w:num->A i. sna_merge v w (2 * i) = v i`,
  REWRITE_TAC[SNA_MERGE; EVEN_DOUBLE; HALF_DOUBLE]);;

let SNA_MERGE_ODD = prove
 (`!v w:num->A i. sna_merge v w (2 * i + 1) = w i`,
  ASM_SMT_TAC[SNA_MERGE; EVEN_ADD; EVEN_DOUBLE; ARITH_EVEN; DIV_UNIQ]);;

let SNA_MERGE_1 = prove
 (`!v w:num->A. sna_merge v w 1 = w 0`,
  MESON_TAC[SNA_MERGE_ODD; ARITH_RULE `1 = 2 * 0 + 1`]);;

let SNA_NDIOPHANTINE = prove
 (`!s. ndiophantine s <=>
       ?p q. !v. v IN s <=>
                 ?w. nval (sna_merge v w) p = nval (sna_merge v w) q`,
  REWRITE_TAC[ndiophantine; sna_merge]);;

let sna_subst = define
 `(sna_subst (f:num->nterm) (Nvar i) = f i) /\
  (sna_subst f (Nconst n) = Nconst n) /\
  (sna_subst f (Nadd s t) = Nadd (sna_subst f s) (sna_subst f t)) /\
  (sna_subst f (Nmul s t) = Nmul (sna_subst f s) (sna_subst f t))`;;

let SNA_NVAL_SUBST = prove
 (`!f v t. nval v (sna_subst f t) = nval (\i. nval v (f i)) t`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC nterm_INDUCT THEN
  SIMP_TAC[sna_subst; nval]);;

let SNA_NVAL_DOUBLE = prove
 (`!v w t. nval (sna_merge v w) (sna_subst (\i. Nvar(2 * i)) t) = nval v t`,
  REWRITE_TAC[SNA_NVAL_SUBST; nval; SNA_MERGE_EVEN; ETA_AX]);;

let SNA_NVAL_SPLIT = prove
 (`!v w t.
        nval (sna_merge v w)
             (sna_subst (sna_merge (\i. Nvar(2 * i))
                                   (\j. Nvar(2 * (2 * j) + 1))) t) =
        nval (sna_merge v (\j. w(2 * j))) t /\
        nval (sna_merge v w)
             (sna_subst (sna_merge (\i. Nvar(2 * i))
                                   (\j. Nvar(2 * (2 * j + 1) + 1))) t) =
        nval (sna_merge v (\j. w(2 * j + 1))) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NVAL_SUBST] THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; SNA_MERGE] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[nval; SNA_MERGE_EVEN; SNA_MERGE_ODD]);;

let SNA_NVAL_SHIFT = prove
 (`!v w x t.
        nval (sna_merge v w)
             (sna_subst (sna_merge (\i. if i = x then Nvar 1 else Nvar(2 * i))
                                   (\j. Nvar(2 * (j + 1) + 1))) t) =
        nval (sna_merge (\i. if i = x then w 0 else v i) (\j. w(j + 1))) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NVAL_SUBST] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; SNA_MERGE] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[nval; SNA_MERGE_ODD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[nval; SNA_MERGE_EVEN; SNA_MERGE_1]);;

let SNA_NVAL_INST = prove
 (`!v w (f:num->nterm) t.
        nval (sna_merge v w)
             (sna_subst (sna_merge (\i. sna_subst (\k. Nvar(2 * k)) (f i))
                                   (\j. Nvar(2 * j + 1))) t) =
        nval (sna_merge (\i. nval v (f i)) w) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NVAL_SUBST] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; SNA_MERGE] THEN GEN_TAC THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[nval; SNA_MERGE_EVEN; SNA_MERGE_ODD; SNA_NVAL_SUBST; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Two equations as one (Examples/pell.ml, DIOPH_CONJ and DIOPH_DISJ).       *)
(* ------------------------------------------------------------------------- *)

let SNA_CONJ_EQ = prove
 (`!a b c d:num.
        a * a + b * b + c * c + d * d = 2 * (a * b) + 2 * (c * d) <=>
        a = b /\ c = d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  REWRITE_TAC[GSYM REAL_SOS_EQ_0] THEN REAL_ARITH_TAC);;

let SNA_DISJ_EQ = prove
 (`!a b c d:num. a * c + b * d = a * d + b * c <=> a = b \/ c = d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  REWRITE_TAC[GSYM REAL_ENTIRE] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Splitting and shifting systems of unknowns.                               *)
(* ------------------------------------------------------------------------- *)

let SNA_EXISTS_SPLIT = prove
 (`!P Q. ((?w1:num->num. P w1) /\ (?w2. Q w2) <=>
          ?w. P (\j. w(2 * j)) /\ Q (\j. w(2 * j + 1))) /\
         ((?w1:num->num. P w1) \/ (?w2. Q w2) <=>
          ?w. P (\j. w(2 * j)) \/ Q (\j. w(2 * j + 1)))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `w1:num->num`)
                               (X_CHOOSE_TAC `w2:num->num`)) THEN
    EXISTS_TAC `sna_merge (w1:num->num) w2` THEN
    ASM_REWRITE_TAC[SNA_MERGE_EVEN; SNA_MERGE_ODD; ETA_AX];
    MESON_TAC[];
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `u:num->num`)) THEN
    EXISTS_TAC `sna_merge (u:num->num) u` THEN
    ASM_REWRITE_TAC[SNA_MERGE_EVEN; SNA_MERGE_ODD; ETA_AX];
    MESON_TAC[]]);;

let SNA_EXISTS_SHIFT = prove
 (`!P. (?n (w:num->num). P n w) <=> ?w. P (w 0) (\j. w(j + 1))`,
  GEN_TAC THEN EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `\j. if j = 0 then n else (w:num->num)(j - 1)` THEN
  ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB; ETA_AX]);;

let SNA_NDIOPHANTINE_PAIR = prove
 (`!s t. ndiophantine s /\ ndiophantine t
         ==> ?p1 q1 p2 q2.
               !v. (v IN s /\ v IN t <=>
                    ?w. nval (sna_merge v w) p1 = nval (sna_merge v w) q1 /\
                        nval (sna_merge v w) p2 = nval (sna_merge v w) q2) /\
                   (v IN s \/ v IN t <=>
                    ?w. nval (sna_merge v w) p1 = nval (sna_merge v w) q1 \/
                        nval (sna_merge v w) p2 = nval (sna_merge v w) q2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a1:nterm` (X_CHOOSE_TAC `b1:nterm`))
   (X_CHOOSE_THEN `a2:nterm` (X_CHOOSE_TAC `b2:nterm`))) THEN
  MAP_EVERY EXISTS_TAC
   [`sna_subst (sna_merge (\i. Nvar(2 * i))
                          (\j. Nvar(2 * (2 * j) + 1))) a1`;
    `sna_subst (sna_merge (\i. Nvar(2 * i))
                          (\j. Nvar(2 * (2 * j) + 1))) b1`;
    `sna_subst (sna_merge (\i. Nvar(2 * i))
                          (\j. Nvar(2 * (2 * j + 1) + 1))) a2`;
    `sna_subst (sna_merge (\i. Nvar(2 * i))
                          (\j. Nvar(2 * (2 * j + 1) + 1))) b2`] THEN
  ASM_REWRITE_TAC[SNA_NVAL_SPLIT; SNA_EXISTS_SPLIT]);;

(* ------------------------------------------------------------------------- *)
(* Closure properties.                                                       *)
(* ------------------------------------------------------------------------- *)

let NDIOPHANTINE_NTERM_EQ = prove
 (`!s t. ndiophantine {v:num->num | nval v s = nval v t}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[SNA_NVAL_DOUBLE]);;

let NDIOPHANTINE_NTERM_LT = prove
 (`!s t. ndiophantine {v:num->num | nval v s < nval v t}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`Nadd (sna_subst (\i. Nvar(2 * i)) s) (Nadd (Nvar 1) (Nconst 1))`;
    `sna_subst (\i. Nvar(2 * i)) t`] THEN
  REWRITE_TAC[nval; SNA_NVAL_DOUBLE; SNA_MERGE_1; LT_EXISTS; ADD1] THEN
  GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `\i:num. (d:num)` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    EXISTS_TAC `(w:num->num) 0` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let NDIOPHANTINE_INTER = prove
 (`!s t:(num->num)->bool.
        ndiophantine s /\ ndiophantine t ==> ndiophantine(s INTER t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SNA_NDIOPHANTINE_PAIR) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_INTER] THEN
  MAP_EVERY EXISTS_TAC
   [`Nadd (Nmul p1 p1) (Nadd (Nmul q1 q1) (Nadd (Nmul p2 p2) (Nmul q2 q2)))`;
    `Nadd (Nmul (Nconst 2) (Nmul p1 q1)) (Nmul (Nconst 2) (Nmul p2 q2))`] THEN
  ASM_REWRITE_TAC[nval; SNA_CONJ_EQ]);;

let NDIOPHANTINE_UNION = prove
 (`!s t:(num->num)->bool.
        ndiophantine s /\ ndiophantine t ==> ndiophantine(s UNION t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SNA_NDIOPHANTINE_PAIR) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_UNION] THEN
  MAP_EVERY EXISTS_TAC
   [`Nadd (Nmul p1 p2) (Nmul q1 q2)`; `Nadd (Nmul p1 q2) (Nmul q1 p2)`] THEN
  ASM_REWRITE_TAC[nval; SNA_DISJ_EQ]);;

let NDIOPHANTINE_EXISTS_VAR = prove
 (`!s x. ndiophantine s
        ==> ndiophantine
             {v:num->num | ?n. (\i. if i = x then n else v i) IN s}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:nterm` (X_CHOOSE_TAC `q:nterm`)) THEN
  MAP_EVERY EXISTS_TAC
   [`sna_subst (sna_merge (\i. if i = x then Nvar 1 else Nvar(2 * i))
                          (\j. Nvar(2 * (j + 1) + 1))) p`;
    `sna_subst (sna_merge (\i. if i = x then Nvar 1 else Nvar(2 * i))
                          (\j. Nvar(2 * (j + 1) + 1))) q`] THEN
  ASM_REWRITE_TAC[SNA_NVAL_SHIFT; SNA_EXISTS_SHIFT]);;

let NDIOPHANTINE_SUBST = prove
 (`!s (f:num->nterm).
        ndiophantine s
        ==> ndiophantine {v:num->num | (\i. nval v (f i)) IN s}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:nterm` (X_CHOOSE_TAC `q:nterm`)) THEN
  MAP_EVERY EXISTS_TAC
   [`sna_subst (sna_merge (\i. sna_subst (\k. Nvar(2 * k)) (f i))
                          (\j. Nvar(2 * j + 1))) p`;
    `sna_subst (sna_merge (\i. sna_subst (\k. Nvar(2 * k)) (f i))
                          (\j. Nvar(2 * j + 1))) q`] THEN
  ASM_REWRITE_TAC[SNA_NVAL_INST]);;

(* ------------------------------------------------------------------------- *)
(* An ndiophantine set depends on finitely many variables only.              *)
(* ------------------------------------------------------------------------- *)

let sna_vars = define
 `(sna_vars (Nvar i) = {i}) /\
  (sna_vars (Nconst n) = {}) /\
  (sna_vars (Nadd s t) = sna_vars s UNION sna_vars t) /\
  (sna_vars (Nmul s t) = sna_vars s UNION sna_vars t)`;;

let SNA_VARS_FINITE = prove
 (`!t. FINITE(sna_vars t)`,
  MATCH_MP_TAC nterm_INDUCT THEN
  SIMP_TAC[sna_vars; FINITE_SING; FINITE_EMPTY; FINITE_UNION]);;

let SNA_NVAL_LOCAL = prove
 (`!t v v'. (!i. i IN sna_vars t ==> v i = v' i) ==> nval v t = nval v' t`,
  MATCH_MP_TAC nterm_INDUCT THEN
  REWRITE_TAC[sna_vars; nval; IN_SING; IN_UNION] THEN
  MESON_TAC[]);;

let SNA_NDIOPHANTINE_BOUNDED = prove
 (`!s. ndiophantine s
       ==> ?m p q.
            (!v. v IN s <=>
                 ?w. nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) p =
                     nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) q) /\
            (!v w v' w'.
               (!i. i < m ==> v i = v' i /\ w i = w' i)
               ==> nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) p =
                   nval (\i. if EVEN i then v'(i DIV 2) else w'(i DIV 2)) p /\
                   nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) q =
                   nval (\i. if EVEN i then v'(i DIV 2) else w'(i DIV 2)) q)`,
  GEN_TAC THEN REWRITE_TAC[GSYM sna_merge; SNA_NDIOPHANTINE;
    LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `sna_vars p UNION sna_vars q` num_FINITE) THEN
  REWRITE_TAC[FINITE_UNION; SNA_VARS_FINITE; IN_UNION] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MAP_EVERY EXISTS_TAC [`N + 1`; `p:nterm`; `q:nterm`] THEN
  ASM_SMT_TAC[SNA_NVAL_LOCAL; SNA_MERGE]);;

let SNA_NDIOPHANTINE_FINITE = prove
 (`!s. ndiophantine s
       ==> ?n. !v v'. (!i. i < n ==> v i = v' i) ==> (v IN s <=> v' IN s)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SNA_NDIOPHANTINE_BOUNDED) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN EXISTS_TAC `m:num` THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ABS_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`v:num->num`; `w:num->num`; `v':num->num`; `w:num->num`]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Formulas without bounded universal quantifiers give ndiophantine sets.    *)
(* ------------------------------------------------------------------------- *)

let sna_positive = define
 `(sna_positive (Neq s t) <=> T) /\
  (sna_positive (Nand p q) <=> sna_positive p /\ sna_positive q) /\
  (sna_positive (Nor p q) <=> sna_positive p /\ sna_positive q) /\
  (sna_positive (Nex x p) <=> sna_positive p) /\
  (sna_positive (Nall x t p) <=> F)`;;

let SNA_NHOLDS_NDIOPHANTINE = prove
 (`!p. sna_positive p ==> ndiophantine {v:num->num | nholds v p}`,
  MATCH_MP_TAC nform_INDUCT THEN
  REWRITE_TAC[sna_positive; nholds; NDIOPHANTINE_NTERM_EQ] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[SET_RULE
     `{v:num->num | P v /\ Q v} = {v | P v} INTER {v | Q v}`] THEN
    MATCH_MP_TAC NDIOPHANTINE_INTER THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SET_RULE
     `{v:num->num | P v \/ Q v} = {v | P v} UNION {v | Q v}`] THEN
    MATCH_MP_TAC NDIOPHANTINE_UNION THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[NDIOPHANTINE_EXISTS_VAR]]);;

let SNA_NDIOPHANTINE_NHOLDS = prove
 (`!P p. sna_positive p /\ (!v. nholds v p <=> P v)
         ==> ndiophantine {v | P v}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SNA_NHOLDS_NDIOPHANTINE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reflection: a goal ndiophantine {v | P v}, P built from equations of      *)
(* polynomials in the v i (i a numeral) by /\, \/ and ?, is reduced to       *)
(* SNA_NDIOPHANTINE_NHOLDS with an explicit formula.                         *)
(* ------------------------------------------------------------------------- *)

let SNA_NDIOPHANTINE_TAC =
  let nvar = `Nvar` and nconst = `Nconst` and nadd = `Nadd`
  and nmul = `Nmul` and neq = `Neq` and nand = `Nand` and nor = `Nor`
  and nex = `Nex` and add_tm = `(+):num->num->num`
  and mul_tm = `( * ):num->num->num` in
  let rec reflect_term v env tm =
    if is_numeral tm then mk_comb(nconst,tm)
    else if is_var tm then mk_comb(nvar,mk_small_numeral(assoc tm env))
    else
      let l,r = dest_comb tm in
      if l = v && is_numeral r then mk_comb(nvar,r) else
      let op,a = dest_comb l in
      let a' = reflect_term v env a and r' = reflect_term v env r in
      if op = add_tm then list_mk_comb(nadd,[a';r'])
      else if op = mul_tm then list_mk_comb(nmul,[a';r'])
      else failwith "SNA_NDIOPHANTINE_TAC: term" in
  let rec reflect_form v env n fm =
    if is_conj fm || is_disj fm then
      let c = if is_conj fm then nand else nor in
      let a = lhand fm and b = rand fm in
      let a',n1 = reflect_form v env n a in
      let b',n2 = reflect_form v env n1 b in
      list_mk_comb(c,[a';b']),n2
    else if is_exists fm then
      let x,bod = dest_exists fm in
      let bod',n1 = reflect_form v ((x,n)::env) (n + 1) bod in
      list_mk_comb(nex,[mk_small_numeral n; bod']),n1
    else if is_eq fm && type_of(lhand fm) = `:num` then
      let l,r = dest_eq fm in
      list_mk_comb(neq,[reflect_term v env l; reflect_term v env r]),n
    else failwith "SNA_NDIOPHANTINE_TAC: formula" in
  let tac (asl,w as gl) =
    let v,bod = dest_forall(rand(snd(dest_exists w))) in
    let fm = rand bod in
    let idx = map (dest_small_numeral o rand)
     (find_terms (fun t -> is_comb t && rator t = v) fm) in
    let p,_ = reflect_form v [] (itlist max idx 0 + 1) fm in
    (EXISTS_TAC p THEN CONJ_TAC THENL
      [REWRITE_TAC[sna_positive];
       GEN_TAC THEN REWRITE_TAC[nholds; nval; ARITH_EQ] THEN
       REFL_TAC]) gl in
  MATCH_MP_TAC SNA_NDIOPHANTINE_NHOLDS THEN tac;;

(* ------------------------------------------------------------------------- *)
(* Exponentiation.                                                           *)
(* ------------------------------------------------------------------------- *)

let SNA_NE0 = prove
 (`!x:num. ~(x = 0) <=> ?d. x = d + 1`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `(x:num) - 1` THEN ASM_ARITH_TAC;
    STRIP_TAC THEN ASM_ARITH_TAC]);;

let SNA_NE1 = prove
 (`!x:num. ~(x = 1) <=> x = 0 \/ ?d. x = d + 2`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `(x:num) = 0` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(x:num) - 2` THEN ASM_ARITH_TAC;
    STRIP_TAC THEN ASM_ARITH_TAC]);;

let SNA_SUB1 = prove
 (`!a x y:num.
        x = (a - 1) * y + 1 <=>
        a = 0 /\ x = 1 \/ (?e. a = e + 1 /\ x = e * y + 1)`,
  ASM_SMT_TAC[ADD_SUB]);;

let SNA_EXP_POSITIVE =
  REWRITE_RULE[SPL_DIOPH_LT; SPL_DIOPH_LE; SNA_NE0; SNA_NE1; SNA_SUB1; EXP_2]
   (REWRITE_RULE[PELL_DIOPH_Y] PELL_DIOPH_EXP);;

let NDIOPHANTINE_EXP = prove
 (`ndiophantine {v:num->num | v 0 EXP v 1 = v 2}`,
  REWRITE_TAC[SNA_EXP_POSITIVE] THEN SNA_NDIOPHANTINE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Binomial coefficients, factorials and products of arithmetic              *)
(* progressions (Robinson, Davis).                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A tactic for goals ndiophantine {v | P v}, P built from atoms with        *)
(* /\, \/ and ?. An atom is matched against the given theorems              *)
(* !s t ... ndiophantine {v | R[nval v s,nval v t,...]}, each nval v s       *)
(* standing for a polynomial in the v i (+, *, v i and terms free of v);     *)
(* an existential becomes a fresh variable v i (NDIOPHANTINE_EXISTS_VAR).    *)
(* ------------------------------------------------------------------------- *)

let SBF_NDIOPHANTINE_TRANS = prove
 (`!s t:(num->num)->bool.
        ndiophantine s /\ (!v. v IN t <=> v IN s) ==> ndiophantine t`,
  REWRITE_TAC[GSYM EXTENSION] THEN MESON_TAC[]);;

let sbf_dest_nset tm =
  let gs,ab = dest_comb tm in
  if not (is_const gs && fst(dest_const gs) = "GSPEC")
  then failwith "sbf_dest_nset" else
  let gv,bd = dest_abs ab in
  let v,sp = dest_exists bd in
  match strip_comb sp with
    c,[g;p;v'] when is_const c && fst(dest_const c) = "SETSPEC" &&
                    g = gv && v' = v -> v,p
  | _ -> failwith "sbf_dest_nset";;

let sbf_mk_nset v p =
  let ty = type_of v in
  let gv = genvar ty in
  let gspec = mk_const("GSPEC",[ty,aty])
  and setspec = mk_const("SETSPEC",[ty,aty]) in
  mk_comb(gspec,mk_abs(gv,mk_exists(v,list_mk_comb(setspec,[gv;p;v]))));;

let sbf_nterm_of =
  let nvar = `Nvar` and nconst = `Nconst`
  and nadd = `Nadd` and nmul = `Nmul`
  and add_tm = `(+):num->num->num` and mul_tm = `( * ):num->num->num` in
  fun v ->
    let rec ntm t =
      if not (vfree_in v t) then mk_comb(nconst,t)
      else if is_comb t && rator t = v then mk_comb(nvar,rand t) else
      let op,r = dest_comb t in
      let op',l = dest_comb op in
      if op' = add_tm then mk_comb(mk_comb(nadd,ntm l),ntm r)
      else if op' = mul_tm then mk_comb(mk_comb(nmul,ntm l),ntm r)
      else failwith "sbf_nterm_of" in
    ntm;;

let sbf_atom_rule =
  let nval_tm = `nval` in
  fun v tm th ->
    let xs,bd = strip_forall(concl th) in
    let v',pat = sbf_dest_nset(rand bd) in
    let rec mtch bnd env p t =
      match p with
        Comb(Comb(c,w),x) when c = nval_tm && w = v && mem x xs ->
          if exists (fun (_,b) -> vfree_in b t) bnd
          then failwith "sbf_atom_rule" else
          let n = sbf_nterm_of v t in
          if can (assoc x) env then
            if assoc x env = n then env else failwith "sbf_atom_rule"
          else (x,n)::env
      | Comb(p1,p2) ->
          (match t with
             Comb(t1,t2) -> mtch bnd (mtch bnd env p1 t1) p2 t2
           | _ -> failwith "sbf_atom_rule")
      | Abs(pv,pb) ->
          (match t with
             Abs(tv,tb) when type_of pv = type_of tv ->
               mtch ((pv,tv)::bnd) env pb tb
           | _ -> failwith "sbf_atom_rule")
      | _ -> if (if can (assoc p) bnd then assoc p bnd = t else p = t)
             then env else failwith "sbf_atom_rule" in
    let env = mtch [] [] (vsubst [v,v'] pat) tm in
    SPECL (map (fun x -> assoc x env) xs) th;;

let sbf_fresh_index v tm =
  let ixs = map rand (find_terms (fun t -> is_comb t && rator t = v) tm) in
  itlist (fun t n -> max n (dest_small_numeral t + 1)) ixs 0;;

let SBF_DIOPH_TAC =
  let trans_tac s' tac1 tac2 =
    MATCH_MP_TAC SBF_NDIOPHANTINE_TRANS THEN EXISTS_TAC s' THEN
    CONJ_TAC THENL [tac1; tac2] in
  let rec tac atoms (asl,w as g) =
    let v,bod = sbf_dest_nset(rand w) in
    if is_conj bod || is_disj bod then
      let l,r,th0 = if is_conj bod
                    then let l,r = dest_conj bod in l,r,NDIOPHANTINE_INTER
                    else let l,r = dest_disj bod in l,r,NDIOPHANTINE_UNION in
      let th = ISPECL [sbf_mk_nset v l; sbf_mk_nset v r] th0 in
      trans_tac (rand(rand(concl th)))
        (MATCH_MP_TAC th THEN CONJ_TAC THEN tac atoms)
        (REWRITE_TAC[IN_INTER; IN_UNION; IN_ELIM_THM]) g
    else if is_exists bod then
      let x,b = dest_exists bod in
      let i = mk_small_numeral(sbf_fresh_index v bod) in
      let inner = sbf_mk_nset v (vsubst [mk_comb(v,i),x] b) in
      let th = ISPECL [inner; i] NDIOPHANTINE_EXISTS_VAR in
      trans_tac (rand(rand(concl th)))
        (MATCH_MP_TAC th THEN tac atoms)
        (REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC NUM_REDUCE_CONV THEN
         REWRITE_TAC[]) g
    else
      let th = tryfind (sbf_atom_rule v bod) atoms in
      trans_tac (rand(concl th)) (ACCEPT_TAC th)
        (REWRITE_TAC[IN_ELIM_THM; nval]) g in
  tac;;

(* ------------------------------------------------------------------------- *)
(* Exponentials with terms as arguments.                                     *)
(* ------------------------------------------------------------------------- *)

let SBF_EXP_NTERM = prove
 (`!s t u. ndiophantine {v:num->num | nval v s EXP nval v t = nval v u}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{v:num->num | v 0 EXP v 1 = v 2}`;
                 `\i. if i = 0 then (s:nterm) else if i = 1 then t else u`]
         NDIOPHANTINE_SUBST) THEN
  ASM_SMT_TAC[NDIOPHANTINE_EXP]);;

(* ------------------------------------------------------------------------- *)
(* Binomial coefficients: with u = 2^n + 1 they are the base-u digits of     *)
(* (u + 1)^n = sum_i binom(n,i) u^i.                                         *)
(* ------------------------------------------------------------------------- *)

let SBF_EXP_MONO = prove
 (`!u m n. 0 < u /\ m <= n ==> u EXP m <= u EXP n`,
  ASM_SMT_TAC[LE_EXP]);;

let SBF_NSUM_DIGITS_BOUND = prove
 (`!u d m. (!i. i <= m ==> d i < u)
           ==> nsum(0..m) (\i. d i * u EXP i) < u EXP (m + 1)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[NSUM_SING_NUMSEG; EXP; ADD_CLAUSES; MULT_CLAUSES; EXP_1] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `i <= m ==> i <= SUC m`]; DISCH_TAC] THEN
  SUBGOAL_THEN `(d (SUC m) + 1) * u EXP (m + 1) <= u * u EXP (m + 1)`
  MP_TAC THENL
   [ASM_SMT_TAC[LE_MULT2];
    POP_ASSUM MP_TAC] THEN
  REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0; ADD1; EXP_ADD; EXP_1] THEN
  ARITH_TAC);;

let SBF_NSUM_DIGITS = prove
 (`!u d m k.
        (!i. i <= m ==> d i < u)
        ==> ?q r. nsum(0..m) (\i. d i * u EXP i) =
                  q * u EXP (k + 1) + (if k <= m then d k else 0) * u EXP k +
                  r /\
                  r < u EXP k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `k <= m:num` THEN ASM_REWRITE_TAC[] THENL
   [MAP_EVERY UNDISCH_TAC
     [`k <= m:num`; `!i. i <= m ==> (d:num->num) i < u`] THEN
    SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
     [REWRITE_TAC[LE; NSUM_SING_NUMSEG] THEN DISCH_TAC THEN
      DISCH_THEN SUBST1_TAC THEN MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
      REWRITE_TAC[EXP] THEN ARITH_TAC;
      ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "ih") THEN DISCH_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THEN
    ASM_CASES_TAC `k <= m:num` THENL
     [REMOVE_THEN "ih" MP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `i <= m ==> i <= SUC m`] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `r:num`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`q + d(SUC m) * u EXP (m - k)`; `r:num`] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `u EXP (SUC m) = u EXP (m - k) * u EXP (k + 1)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[EXP_ADD];
        ARITH_TAC];
      SUBGOAL_THEN `k = SUC m` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`0`; `nsum(0..m) (\i. d i * u EXP i)`] THEN
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
      CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ADD1] THEN MATCH_MP_TAC SBF_NSUM_DIGITS_BOUND THEN
      ASM_SIMP_TAC[ARITH_RULE `i <= m ==> i <= SUC m`]];
    MAP_EVERY EXISTS_TAC [`0`; `nsum(0..m) (\i. d i * u EXP i)`] THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    TRANS_TAC LTE_TRANS `u EXP (m + 1)` THEN
    ASM_SIMP_TAC[SBF_NSUM_DIGITS_BOUND] THEN MATCH_MP_TAC SBF_EXP_MONO THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_ARITH_TAC]);;

let SBF_DECOMP_UNIQ = prove
 (`!u k q z r q' z' r'.
        q * u EXP (k + 1) + z * u EXP k + r =
        q' * u EXP (k + 1) + z' * u EXP k + r' /\
        r < u EXP k /\ r' < u EXP k /\ z < u /\ z' < u
        ==> z = z'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; EXP_1] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q * u EXP k * u + z * u EXP k + r`; `u EXP k`;
                `(q:num) * u + z`; `r:num`; `(q':num) * u + z'`; `r':num`]
         DIVMOD_UNIQ_LEMMA) THEN
  ASM_SMT_TAC[DIVMOD_UNIQ_LEMMA]);;

let SBF_BINOM_LE = prove
 (`!n k. binom(n,k) <= 2 EXP n`,
  INDUCT_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[binom; EXP]);;

let SBF_BINOM_DIGITS = prove
 (`!n k z u.
        u = 2 EXP n + 1
        ==> (binom(n,k) = z <=>
             ?q r. (u + 1) EXP n = q * u EXP (k + 1) + z * u EXP k + r /\
                   r < u EXP k /\ z < u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u + 1) EXP n = nsum(0..n) (\i. binom(n,i) * u EXP i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[BINOMIAL_THEOREM; EXP_ONE; MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. binom(n,i) < u` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `x < y + 1 <=> x <= y`; SBF_BINOM_LE];
    UNDISCH_THEN `u = 2 EXP n + 1` (K ALL_TAC)] THEN
  MP_TAC(SPECL [`u:num`; `\i. binom(n,i)`; `n:num`; `k:num`]
         SBF_NSUM_DIGITS) THEN
  ASM_SMT_TAC[BINOM_EQ_0; SBF_DECOMP_UNIQ]);;

let NDIOPHANTINE_BINOM = prove
 (`ndiophantine {v:num->num | binom(v 0,v 1) = v 2}`,
  MATCH_MP_TAC SBF_NDIOPHANTINE_TRANS THEN
  EXISTS_TAC
   `{v:num->num | ?e u a b c q r. 2 EXP v 0 = e /\ e + 1 = u /\
                                  (u + 1) EXP v 0 = a /\
                                  u EXP (v 1 + 1) = b /\ u EXP v 1 = c /\
                                  a = q * b + v 2 * c + r /\
                                  r < c /\ v 2 < u}` THEN
  CONJ_TAC THENL
   [SBF_DIOPH_TAC [NDIOPHANTINE_NTERM_EQ; NDIOPHANTINE_NTERM_LT;
                   SBF_EXP_NTERM];
    ASM_SMT_TAC[SBF_BINOM_DIGITS]]);;

let SBF_BINOM_NTERM = prove
 (`!s t u. ndiophantine {v:num->num | binom(nval v s,nval v t) = nval v u}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{v:num->num | binom(v 0,v 1) = v 2}`;
                 `\i. if i = 0 then (s:nterm) else if i = 1 then t else u`]
         NDIOPHANTINE_SUBST) THEN
  ASM_SMT_TAC[NDIOPHANTINE_BINOM]);;

(* ------------------------------------------------------------------------- *)
(* Factorials (Robinson): n! = r^n DIV binom(r,n) once r > n^2 (n! + 1).     *)
(* ------------------------------------------------------------------------- *)

let SBF_LE_MULT_L = prove
 (`!a b c:num. a <= b ==> c * a <= c * b`,
  SIMP_TAC[LE_MULT_LCANCEL]);;

let SBF_FACT_BINOM_SUC = prove
 (`!r n. FACT(SUC n) * binom(r,SUC n) = (r - n) * FACT n * binom(r,n)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`r:num`; `n:num`] BINOM_BOTTOM_STEP) THEN
  REWRITE_TAC[FACT; ADD1] THEN
  DISCH_THEN(MP_TAC o AP_TERM `( * ) (FACT n)`) THEN ARITH_TAC);;

let SBF_FACT_BINOM_LE = prove
 (`!r n. FACT n * binom(r,n) <= r EXP n`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[FACT; binom; EXP; MULT_CLAUSES; LE_REFL];
    ASM_SMT_TAC[SBF_FACT_BINOM_SUC; EXP; LE_MULT2]]);;

let SBF_FACT_BINOM_GAP = prove
 (`!r n. n <= r
         ==> r * r EXP n <= r * (FACT n * binom(r,n)) + n * n * r EXP n`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[FACT; binom; EXP] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [UNDISCH_TAC `SUC n <= r` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `r:num` o MATCH_MP SBF_LE_MULT_L) THEN
  MP_TAC(SPEC_ALL SBF_FACT_BINOM_LE) THEN
  DISCH_THEN(MP_TAC o SPEC `r * n:num` o MATCH_MP SBF_LE_MULT_L) THEN
  ASM_SMT_TAC[SBF_FACT_BINOM_SUC; EXP]);;

let SBF_ROBINSON = prove
 (`!r n. n * n * (FACT n + 1) < r ==> r EXP n < (FACT n + 1) * binom(r,n)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC_ALL SBF_FACT_BINOM_GAP) THEN
  MP_TAC(SPECL [`FACT n + 1`; `r * r EXP n`;
                `r * (FACT n * binom(r,n)) + n * n * r EXP n`]
         LE_MULT_LCANCEL) THEN
  MP_TAC(SPECL [`n * n * (FACT n + 1) + 1`; `r:num`; `r EXP n`]
         LE_MULT_RCANCEL) THEN
  MP_TAC(SPECL [`r * FACT n`; `r EXP n`; `(FACT n + 1) * binom(r,n)`]
         LT_MULT_LCANCEL) THEN
  MP_TAC(SPECL [`r:num`; `n:num`] EXP_EQ_0) THEN
  MP_TAC(SPEC `n:num` LE_SQUARE_REFL) THEN ASM_ARITH_TAC);;

let NDIOPHANTINE_FACT = prove
 (`ndiophantine {v:num->num | FACT(v 0) = v 1}`,
  MATCH_MP_TAC SBF_NDIOPHANTINE_TRANS THEN
  EXISTS_TAC
   `{v:num->num | ?r a b m. v 0 * v 0 * (v 1 + 1) < r /\ r EXP v 0 = a /\
                            binom(r,v 0) = b /\ a = v 1 * b + m /\ m < b}` THEN
  CONJ_TAC THENL
   [SBF_DIOPH_TAC [NDIOPHANTINE_NTERM_EQ; NDIOPHANTINE_NTERM_LT;
                   SBF_EXP_NTERM; SBF_BINOM_NTERM];
    X_GEN_TAC `v:num->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SPEC_TAC(`(v:num->num) 1`,`z:num`) THEN
    SPEC_TAC(`(v:num->num) 0`,`n:num`) THEN REPEAT GEN_TAC THEN
    EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN
      ABBREV_TAC `r = n * n * (FACT n + 1) + 1` THEN
      MAP_EVERY EXISTS_TAC [`r:num`; `r EXP n`; `binom(r,n)`;
                            `r EXP n - FACT n * binom(r,n)`] THEN
      ASM_SMT_TAC[SBF_FACT_BINOM_LE; SBF_ROBINSON];
      STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                           check (is_var o rhs o concl))) THEN
      MAP_EVERY (MP_TAC o SPEC_ALL) [SBF_ROBINSON; SBF_FACT_BINOM_LE] THEN
      MP_TAC(SPECL [`FACT n`; `z + 1`; `binom(r,n)`] LT_MULT_RCANCEL) THEN
      MP_TAC(SPECL [`z:num`; `FACT n + 1`; `binom(r,n)`] LT_MULT_RCANCEL) THEN
      MP_TAC(SPECL [`n * n:num`; `FACT n + 1`; `z + 1`] LE_MULT_LCANCEL) THEN
      ASM_ARITH_TAC]]);;

let SBF_FACT_NTERM = prove
 (`!s t. ndiophantine {v:num->num | FACT(nval v s) = nval v t}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{v:num->num | FACT(v 0) = v 1}`;
                 `\i. if i = 0 then (s:nterm) else t`]
         NDIOPHANTINE_SUBST) THEN
  ASM_SMT_TAC[NDIOPHANTINE_FACT]);;

(* ------------------------------------------------------------------------- *)
(* Products of arithmetic progressions (Davis): for b > 0, with              *)
(* M = b (a + b y)^y + 1 and b q = a (mod M), the product is the residue     *)
(* of b^y y! binom(q + y,y) modulo M.                                        *)
(* ------------------------------------------------------------------------- *)

let SBF_NPRODUCT_SHIFT = prove
 (`!q y. nproduct(1..y) (\k. q + k) = FACT y * binom(q + y,y)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `FACT q * nproduct(1..y) (\k. q + k) = FACT q * FACT y * binom(q + y,y)`
  MP_TAC THENL
   [REWRITE_TAC[BINOM_FACT] THEN SPEC_TAC(`y:num`,`y:num`) THEN
    INDUCT_TAC THEN
    ASM_SMT_TAC[NPRODUCT_CLAUSES_NUMSEG; FACT];
    REWRITE_TAC[EQ_MULT_LCANCEL; FACT_NZ]]);;

let SBF_DAVIS = prove
 (`!a b y q t.
        0 < b /\ b * q = a + (b * (a + b * y) EXP y + 1) * t
        ==> nproduct(1..y) (\k. a + b * k) =
            (b EXP y * FACT y * binom(q + y,y)) MOD
            (b * (a + b * y) EXP y + 1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = b * (a + b * y) EXP y + 1` THEN
  TRANS_TAC EQ_TRANS `nproduct(1..y) (\k. a + b * k) MOD M` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LET_TRANS `(a + b * y) EXP y` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[NPRODUCT_CONST_NUMSEG_1; NPRODUCT_LE_NUMSEG; LE_ADD_LCANCEL;
       LE_MULT_LCANCEL];
      EXPAND_TAC "M" THEN
      MP_TAC(SPECL [`1`; `b:num`; `(a + b * y) EXP y`] LE_MULT_RCANCEL) THEN
      UNDISCH_TAC `0 < b` THEN ARITH_TAC];
    REWRITE_TAC[GSYM CONG] THEN
    SUBGOAL_THEN `b EXP y * FACT y * binom(q + y,y) =
                  nproduct(1..y) (\k. b * q + b * k)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LEFT_ADD_DISTRIB; NPRODUCT_MUL_NUMSEG;
                  NPRODUCT_CONST_NUMSEG_1; SBF_NPRODUCT_SHIFT];
      MATCH_MP_TAC CONG_NPRODUCT THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      UNDISCH_TAC `(b:num) * q = a + M * t` THEN CONV_TAC NUMBER_RULE]]);;

let SBF_DAVIS_EXISTS = prove
 (`!a b y. 0 < b ==> ?q t. b * q = a + (b * (a + b * y) EXP y + 1) * t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LT_EXISTS; ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST1_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`a * (c * (a + SUC c * y) EXP y + 1)`; `c * a:num`] THEN
  ASM_SMT_TAC[]);;

let NDIOPHANTINE_PRODUCT_AP = prove
 (`ndiophantine {v:num->num | nproduct(1..v 0) (\k. v 1 + v 2 * k) = v 3}`,
  MATCH_MP_TAC SBF_NDIOPHANTINE_TRANS THEN
  EXISTS_TAC
   `{v:num->num | v 2 = 0 /\ v 1 EXP v 0 = v 3 \/
                  ?p q t e f g c. 0 < v 2 /\ (v 1 + v 2 * v 0) EXP v 0 = p /\
                                  v 2 * q = v 1 + (v 2 * p + 1) * t /\
                                  v 2 EXP v 0 = e /\ FACT(v 0) = f /\
                                  binom(q + v 0,v 0) = g /\
                                  e * f * g = c * (v 2 * p + 1) + v 3 /\
                                  v 3 < v 2 * p + 1}` THEN
  CONJ_TAC THENL
   [SBF_DIOPH_TAC [NDIOPHANTINE_NTERM_EQ; NDIOPHANTINE_NTERM_LT;
                   SBF_EXP_NTERM; SBF_BINOM_NTERM; SBF_FACT_NTERM];
    X_GEN_TAC `v:num->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SPEC_TAC(`(v:num->num) 3`,`z:num`) THEN
    SPEC_TAC(`(v:num->num) 2`,`b:num`) THEN
    SPEC_TAC(`(v:num->num) 1`,`a:num`) THEN
    SPEC_TAC(`(v:num->num) 0`,`y:num`) THEN REPEAT GEN_TAC THEN
    ASM_CASES_TAC `b = 0` THEN ASM_REWRITE_TAC[LT_REFL] THENL
     [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; NPRODUCT_CONST_NUMSEG_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `0 < b` ASSUME_TAC THENL
     [UNDISCH_TAC `~(b = 0)` THEN ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(SPEC_ALL SBF_DAVIS_EXISTS) THEN
      ASM_SMT_TAC[SBF_DAVIS];
      ASM_SMT_TAC[SBF_DAVIS; MOD_UNIQ]]]);;

let SBF_PRODUCT_AP_NTERM = prove
 (`!s t u w.
        ndiophantine {v:num->num | nproduct(1..nval v s)
                                     (\k. nval v t + nval v u * k) =
                                   nval v w}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{v:num->num | nproduct(1..v 0) (\k. v 1 + v 2 * k) = v 3}`;
                 `\i. if i = 0 then (s:nterm) else if i = 1 then t
                      else if i = 2 then u else w`]
         NDIOPHANTINE_SUBST) THEN
  ASM_SMT_TAC[NDIOPHANTINE_PRODUCT_AP]);;

(* ------------------------------------------------------------------------- *)
(* Bounded universal quantification (Davis, Putnam, Robinson).               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A bound for the variables of a term, and the congruence and monotonicity  *)
(* of term values.                                                           *)
(* ------------------------------------------------------------------------- *)

let sbu_nbound = define
 `(sbu_nbound (Nvar i) = SUC i) /\
  (sbu_nbound (Nconst n) = 0) /\
  (sbu_nbound (Nadd s t) = MAX (sbu_nbound s) (sbu_nbound t)) /\
  (sbu_nbound (Nmul s t) = MAX (sbu_nbound s) (sbu_nbound t))`;;

let SBU_NVAL_CONG = prove
 (`!t (V:num->num) V' m.
        (!k. k < sbu_nbound t ==> (V k == V' k) (mod m))
        ==> (nval V t == nval V' t) (mod m)`,
  MATCH_MP_TAC nterm_INDUCT THEN
  REWRITE_TAC[sbu_nbound; nval; CONG_REFL] THEN
  ASM_SMT_TAC[CONG_ADD; CONG_MULT]);;

let SBU_NVAL_MONO = prove
 (`!t (V:num->num) V'.
        (!k. k < sbu_nbound t ==> V k <= V' k)
        ==> nval V t <= nval V' t`,
  MATCH_MP_TAC nterm_INDUCT THEN
  REWRITE_TAC[sbu_nbound; nval; LE_REFL] THEN
  ASM_SMT_TAC[LE_ADD2; LE_MULT2]);;

(* ------------------------------------------------------------------------- *)
(* Closure lemmas for ndiophantine sets used below.                          *)
(* ------------------------------------------------------------------------- *)

let SBU_NDIOPH_AND = prove
 (`!P Q. ndiophantine {v:num->num | P v} /\ ndiophantine {v | Q v}
         ==> ndiophantine {v | P v /\ Q v}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{v:num->num | P v /\ Q v} = {v | P v} INTER {v | Q v}`
  SUBST1_TAC THENL
   [SET_TAC[]; MATCH_MP_TAC NDIOPHANTINE_INTER THEN ASM_REWRITE_TAC[]]);;

let SBU_NDIOPH_TRUE = prove
 (`ndiophantine {v:num->num | T}`,
  MP_TAC(SPECL [`Nconst 0`; `Nconst 0`] NDIOPHANTINE_NTERM_EQ) THEN
  REWRITE_TAC[]);;

let SBU_NDIOPH_ALL_LT = prove
 (`!K P. (!i. i < K ==> ndiophantine {v:num->num | P i v:bool})
         ==> ndiophantine {v | !i:num. i < K ==> P i v}`,
  INDUCT_TAC THEN REWRITE_TAC[LT; SBU_NDIOPH_TRUE] THEN GEN_TAC THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  STRIP_TAC THEN MATCH_MP_TAC SBU_NDIOPH_AND THEN ASM_SIMP_TAC[]);;

let SBU_NDIOPH_LE = prove
 (`!s t. ndiophantine {v:num->num | nval v s <= nval v t}`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`s:nterm`; `Nadd t (Nconst 1)`] NDIOPHANTINE_NTERM_LT) THEN
  REWRITE_TAC[nval; ARITH_RULE `a < b + 1 <=> a <= b`]);;

let SBU_NDIOPH_DIVPROD = prove
 (`!r a b c.
        ndiophantine {v:num->num | nval v r divides
                                   nproduct(1..nval v a)
                                           (\k. nval v b + nval v c * k)}`,
  SUBGOAL_THEN
   `ndiophantine {v:num->num | v 4 divides
                               nproduct(1..v 0) (\k. v 1 + v 2 * k)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Nvar 0`; `Nvar 1`; `Nvar 2`; `Nvar 5`]
                  SBF_PRODUCT_AP_NTERM) THEN
    MP_TAC(ISPECL [`Nvar 5`; `Nmul (Nvar 4) (Nvar 6)`]
                  NDIOPHANTINE_NTERM_EQ) THEN
    REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP SBU_NDIOPH_AND) THEN
    DISCH_THEN(MP_TAC o SPEC `6` o MATCH_MP NDIOPHANTINE_EXISTS_VAR) THEN
    DISCH_THEN(MP_TAC o SPEC `5` o MATCH_MP NDIOPHANTINE_EXISTS_VAR) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; nval; ARITH_EQ; divides] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `\i:num. if i = 0 then a else if i = 1 then b
                  else if i = 2 then c else r:nterm` o
    MATCH_MP NDIOPHANTINE_SUBST) THEN
  REWRITE_TAC[IN_ELIM_THM; ARITH_EQ]);;

let SBU_NDIOPH_CONG = prove
 (`!s t r. ndiophantine {v:num->num | (nval v s == nval v t)
                                      (mod (nval v r))}`,
  SUBGOAL_THEN `ndiophantine {v:num->num | (v 0 == v 1) (mod (v 2))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Nadd (Nvar 0) (Nmul (Nvar 2) (Nvar 3))`;
                   `Nadd (Nvar 1) (Nmul (Nvar 2) (Nvar 4))`]
                  NDIOPHANTINE_NTERM_EQ) THEN
    DISCH_THEN(MP_TAC o SPEC `4` o MATCH_MP NDIOPHANTINE_EXISTS_VAR) THEN
    DISCH_THEN(MP_TAC o SPEC `3` o MATCH_MP NDIOPHANTINE_EXISTS_VAR) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; nval; ARITH_EQ; cong; nat_mod];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `\i:num. if i = 0 then s else if i = 1 then t else r:nterm` o
    MATCH_MP NDIOPHANTINE_SUBST) THEN
  REWRITE_TAC[IN_ELIM_THM; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Existential projection onto the odd variables.                            *)
(* ------------------------------------------------------------------------- *)

let sbu_pidx = new_definition
 `sbu_pidx k =
        if EVEN k then
          if EVEN(k DIV 2) then 2 * (k DIV 2 DIV 2)
          else 2 * (2 * (k DIV 2 DIV 2)) + 1
        else 2 * (2 * (k DIV 2) + 1) + 1`;;

let SBU_MERGE_PIDX = prove
 (`!v w W:num->num k. sna_merge v (sna_merge w W) (sbu_pidx k) =
                     sna_merge (sna_merge v w) W k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sbu_pidx] THEN
  REPEAT(COND_CASES_TAC) THEN
  ASM_REWRITE_TAC[SNA_MERGE; EVEN_ADD; EVEN_MULT; ARITH_EVEN;
    ARITH_RULE `(2 * m) DIV 2 = m /\ (2 * m + 1) DIV 2 = m`]);;

let SBU_MERGE_SPLIT = prove
 (`!f:num->num. sna_merge (\a. f(2 * a)) (\b. f(2 * b + 1)) = f`,
  ASM_SMT_TAC[FUN_EQ_THM; SNA_MERGE]);;

let SBU_MERGE_PIDX_SPLIT = prove
 (`!v W:num->num.
        sna_merge (sna_merge v (\a. W(2 * a))) (\b. W(2 * b + 1)) =
        (\k. sna_merge v W (sbu_pidx k))`,
  REWRITE_TAC[FUN_EQ_THM; GSYM SBU_MERGE_PIDX; SBU_MERGE_SPLIT]);;

let SBU_NDIOPH_PROJECT = prove
 (`!s. ndiophantine s
       ==> ndiophantine
            {v:num->num | ?w. (\i. if EVEN i then v(i DIV 2) else w(i DIV 2))
                              IN s}`,
  GEN_TAC THEN REWRITE_TAC[ndiophantine; GSYM sna_merge; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:nterm` (X_CHOOSE_TAC `q:nterm`)) THEN
  MAP_EVERY EXISTS_TAC [`sna_subst (\k. Nvar(sbu_pidx k)) p`;
                        `sna_subst (\k. Nvar(sbu_pidx k)) q`] THEN
  ASM_REWRITE_TAC[SNA_NVAL_SUBST; nval] THEN
  X_GEN_TAC `v:num->num` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:num->num` (X_CHOOSE_TAC `W:num->num`)) THEN
    EXISTS_TAC `sna_merge (w:num->num) W` THEN
    ASM_REWRITE_TAC[SBU_MERGE_PIDX; ETA_AX];
    ASM_SMT_TAC[SBU_MERGE_PIDX_SPLIT]]);;

(* ------------------------------------------------------------------------- *)
(* Elementary number theory: bounds, products, Chinese remainders.           *)
(* ------------------------------------------------------------------------- *)

let SBU_BOUND_EXISTS = prove
 (`!K (f:num->num). ?u. !j. j < K ==> f j <= u`,
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  GEN_TAC THEN FIRST_X_ASSUM(X_CHOOSE_TAC `u:num` o SPEC `f:num->num`) THEN
  EXISTS_TAC `u + (f:num->num) K` THEN ASM_SMT_TAC[]);;

let SBU_DIVIDES_NPRODUCT = prove
 (`!(f:A->num) s n a. FINITE s /\ a IN s /\ n divides f a
                      ==> n divides nproduct s f`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; NPRODUCT_CLAUSES;
    DIVIDES_RMUL]);;

let SBU_PRIME_DIVIDES_NPRODUCT = prove
 (`!p s (f:A->num). prime p /\ FINITE s /\ p divides (nproduct s f)
                    ==> ?x. x IN s /\ p divides (f x)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; NPRODUCT_CLAUSES; PRIME_DIVPROD;
    DIVIDES_ONE; PRIME_1]);;

let SBU_COPRIME_NPRODUCT = prove
 (`!Y (m:num->num).
        (!k k'. 1 <= k /\ k <= SUC Y /\ 1 <= k' /\ k' <= SUC Y /\ ~(k = k')
                ==> coprime(m k,m k'))
        ==> coprime(nproduct(1..Y) m,m(SUC Y))`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[COPRIME_SYM; COPRIME_NPRODUCT;
    FINITE_NUMSEG; IN_NUMSEG]);;

let SBU_CONG_NPRODUCT = prove
 (`!Y (m:num->num) a b.
        (!k k'. 1 <= k /\ k <= Y /\ 1 <= k' /\ k' <= Y /\ ~(k = k')
                ==> coprime(m k,m k')) /\
        (!k. 1 <= k /\ k <= Y ==> (a == b) (mod (m k)))
        ==> (a == b) (mod (nproduct(1..Y) m))`,
  INDUCT_TAC THEN
  ASM_SMT_TAC[NPRODUCT_CLAUSES_NUMSEG; CONG_MOD_1; CONG_CHINESE;
    SBU_COPRIME_NPRODUCT]);;

let SBU_CRT_SHIFT = prove
 (`!Y (m:num->num) (r:num->num) b.
        (!k. 1 <= k /\ k <= Y ==> ~(m k = 0)) /\
        (!k k'. 1 <= k /\ k <= Y /\ 1 <= k' /\ k' <= Y /\ ~(k = k')
                ==> coprime(m k,m k'))
        ==> ?d. !k. 1 <= k /\ k <= Y ==> (d + b == r k) (mod (m k))`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`1..Y`; `m:num->num`; `\k. (r:num->num) k + b * (m k - 1)`]
    CHINESE_REMAINDER_FAMILY) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; pairwise; IN_NUMSEG] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `k:num` THEN
  ASM_CASES_TAC `1 <= k /\ k <= Y` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(m:num->num) k - 1 + 1 = m k` MP_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> n - 1 + 1 = n`]; ALL_TAC] THEN
  SPEC_TAC(`(m:num->num) k - 1`,`e:num`) THEN CONV_TAC NUMBER_RULE);;

let SBU_NPRODUCT_AP = prove
 (`!Y t. 1 <= Y ==> ?c. nproduct(1..Y) (\k. 1 + t * k) = 1 + (c + 1) * t`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(1 <= 0)`] THEN GEN_TAC THEN
  REWRITE_TAC[NPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
  ASM_CASES_TAC `Y = 0` THENL
   [ASM_SMT_TAC[NPRODUCT_CLAUSES_NUMSEG];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN ASM_SIMP_TAC[LE_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST1_TAC) THEN
  EXISTS_TAC `(Y + 1) + c + (c + 1) * t * (Y + 1)` THEN
  REWRITE_TAC[ADD1] THEN CONV_TAC NUM_RING);;

let SBU_AP_COPRIME = prove
 (`!Y q k k'. Y <= q /\ 1 <= k /\ k <= Y /\ 1 <= k' /\ k' <= Y /\ ~(k = k')
              ==> coprime(1 + FACT q * k,1 + FACT q * k')`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!d t k k'. d divides t /\ (k + d = k' \/ k' + d = k)
               ==> coprime(1 + t * k,1 + t * k')`) THEN
  EXISTS_TAC `(k' - k) + (k - k'):num` THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_FACT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let SBU_FACTOR_LEMMA = prove
 (`!m d u w. w <= u /\ (d + u + 1 == w) (mod m)
             ==> m divides nproduct(1..u + 1) (\k. d + k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SBU_DIVIDES_NPRODUCT THEN
  EXISTS_TAC `(u + 1) - w` THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d + u + 1 = (d + ((u + 1) - w)) + w` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!m x w. (x + w == w:num) (mod m) ==> m divides x`) THEN
  EXISTS_TAC `w:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Davis-Putnam-Robinson equivalence, for abstract P and Q that depend   *)
(* only on the variables below K and respect congruences (and are monotone). *)
(* ------------------------------------------------------------------------- *)

let SBU_CORE_IMP = prove
 (`!(P:(num->num)->num) (Q:(num->num)->num) K (v:num->num) x Y.
        (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                  ==> (P V == P V') (mod m)) /\
        (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                  ==> (Q V == Q V') (mod m)) /\
        1 <= Y /\
        (!n. n < Y
             ==> ?w. P(\i. if EVEN i then if i DIV 2 = x then n
                                          else v(i DIV 2)
                           else w(i DIV 2)) =
                     Q(\i. if EVEN i then if i DIV 2 = x then n
                                          else v(i DIV 2)
                           else w(i DIV 2)))
        ==> ?u t c z d.
              Y <= z /\ u <= z /\ (!i. i < K ==> v i <= z) /\
              FACT(P(\k. z) + Q(\k. z) + z + 1) = t /\
              nproduct(1..Y) (\k. 1 + t * k) = 1 + (c + 1) * t /\
              (!j. j < K
                   ==> (1 + (c + 1) * t) divides
                       nproduct(1..u + 1) (\k. d j + k)) /\
              (P(\i. if EVEN i then if i DIV 2 = x then c else v(i DIV 2)
                     else d(i DIV 2) + u + 1) ==
               Q(\i. if EVEN i then if i DIV 2 = x then c else v(i DIV 2)
                     else d(i DIV 2) + u + 1)) (mod (1 + (c + 1) * t))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "KP") (CONJUNCTS_THEN2
   (LABEL_TAC "KQ") (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num->num->num` (LABEL_TAC "W") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MP_TAC(GEN `n:num` (ISPECL [`K:num`; `(W:num->num->num) n`]
    SBU_BOUND_EXISTS)) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `U:num->num`) THEN
  MP_TAC(ISPECL [`Y:num`; `U:num->num`] SBU_BOUND_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_TAC `u:num`) THEN
  SUBGOAL_THEN `!n j. n < Y /\ j < K ==> (W:num->num->num) n j <= u`
  (LABEL_TAC "u") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:num`; `v:num->num`] SBU_BOUND_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  ABBREV_TAC `z = (Y:num) + u + a` THEN
  ABBREV_TAC `t = FACT((P:(num->num)->num) (\k. z) +
                       (Q:(num->num)->num) (\k. z) + z + 1)` THEN
  MP_TAC(SPEC_ALL SBU_NPRODUCT_AP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (LABEL_TAC "c")) THEN
  SUBGOAL_THEN
   `!k k'. 1 <= k /\ k <= Y /\ 1 <= k' /\ k' <= Y /\ ~(k = k')
           ==> coprime(1 + t * k,1 + t * k')`
  (LABEL_TAC "cop") THENL
   [ASM_SMT_TAC[SBU_AP_COPRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?e. !k. 1 <= k /\ k <= Y
                ==> (e + u + 1 == (W:num->num->num) (k - 1) j)
                    (mod (1 + t * k))`
  MP_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC SBU_CRT_SHIFT THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->num` (LABEL_TAC "d")) THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `t:num`; `c:num`; `z:num`; `d:num->num`] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "z" THEN ARITH_TAC;
    EXPAND_TAC "z" THEN ARITH_TAC;
    ASM_SMT_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "c" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM CONG_0_DIVIDES] THEN MATCH_MP_TAC SBU_CONG_NPRODUCT THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [USE_THEN "cop" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[CONG_0_DIVIDES] THEN
    MATCH_MP_TAC SBU_FACTOR_LEMMA THEN
    EXISTS_TAC `(W:num->num->num) (k - 1) j` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "c" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SBU_CONG_NPRODUCT THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL [USE_THEN "cop" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c == k - 1) (mod (1 + t * k))` ASSUME_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!g c n t. g divides 1 + (c + 1) * t /\ g divides 1 + t * (n + 1)
                ==> (c == n) (mod g)`) THEN
    EXISTS_TAC `t:num` THEN CONJ_TAC THENL
     [USE_THEN "c" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SBU_DIVIDES_NPRODUCT THEN EXISTS_TAC `k:num` THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; DIVIDES_REFL];
      SUBGOAL_THEN `k - 1 + 1 = k` SUBST1_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[DIVIDES_REFL]]];
    ALL_TAC] THEN
  USE_THEN "W" (MP_TAC o SPEC `k - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(LABEL_TAC "Wk")] THEN
  USE_THEN "Wk" (MATCH_MP_TAC o MATCH_MP (NUMBER_RULE
   `a = b
    ==> !n a' b'. (a' == a) (mod n) /\ (b' == b) (mod n)
                  ==> (a' == b':num) (mod n)`)) THEN
  ASM_SMT_TAC[CONG_REFL]);;

let SBU_CORE_REV = prove
 (`!(P:(num->num)->num) (Q:(num->num)->num) K (v:num->num) x Y u t c z d.
        (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                  ==> (P V == P V') (mod m)) /\
        (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                  ==> (Q V == Q V') (mod m)) /\
        (!V V'. (!k. k < K ==> V k <= V' k) ==> P V <= P V') /\
        (!V V'. (!k. k < K ==> V k <= V' k) ==> Q V <= Q V') /\
        Y <= z /\ u <= z /\ (!i. i < K ==> v i <= z) /\
        FACT(P(\k. z) + Q(\k. z) + z + 1) = t /\
        nproduct(1..Y) (\k. 1 + t * k) = 1 + (c + 1) * t /\
        (!j. j < K
             ==> (1 + (c + 1) * t) divides
                 nproduct(1..u + 1) (\k. d j + k)) /\
        (P(\i. if EVEN i then if i DIV 2 = x then c else v(i DIV 2)
               else d(i DIV 2) + u + 1) ==
         Q(\i. if EVEN i then if i DIV 2 = x then c else v(i DIV 2)
               else d(i DIV 2) + u + 1)) (mod (1 + (c + 1) * t))
        ==> !n. n < Y
                ==> ?w. P(\i. if EVEN i then if i DIV 2 = x then n
                                             else v(i DIV 2)
                              else w(i DIV 2)) =
                        Q(\i. if EVEN i then if i DIV 2 = x then n
                                             else v(i DIV 2)
                              else w(i DIV 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,th) -> LABEL_TAC s th)
   (zip ["KP"; "KQ"; "MP"; "MQ"; "Yz"; "uz"; "vz"; "t"; "c"; "div"; "cong"]
        (CONJUNCTS th))) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(1 + t * (n + 1)) divides (1 + (c + 1) * t)` ASSUME_TAC THENL
   [USE_THEN "c" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SBU_DIVIDES_NPRODUCT THEN EXISTS_TAC `n + 1` THEN
    ASM_SMT_TAC[FINITE_NUMSEG; IN_NUMSEG; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t = 0)` ASSUME_TAC THENL
   [USE_THEN "t" (SUBST1_TAC o SYM) THEN REWRITE_TAC[FACT_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `1 + t * (n + 1)` PRIME_FACTOR) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `1 + x = 1 <=> x = 0`; MULT_EQ_0; ADD_EQ_0;
      ARITH_EQ];
    DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `r divides 1 + (c + 1) * t` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(r divides t)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `r divides 1` MP_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!r t k. r divides 1 + t * k /\ r divides t ==> r divides 1`) THEN
      MAP_EVERY EXISTS_TAC [`t:num`; `n + 1`] THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[DIVIDES_ONE; PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c == n) (mod (r:num))` ASSUME_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!g c n t. g divides 1 + (c + 1) * t /\ g divides 1 + t * (n + 1)
                ==> (c == n) (mod g)`) THEN
    EXISTS_TAC `t:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?l. (j:num) < K ==> l <= u /\ ((d:num->num) j + u + 1 == l) (mod r)`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN ASM_CASES_TAC `(j:num) < K` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:num`; `1..u + 1`; `\k:num. (d:num->num) j + k`]
                  SBU_PRIME_DIVIDES_NPRODUCT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_NUMSEG; DIVIDES_TRANS];
      ALL_TAC] THEN
    REWRITE_TAC[IN_NUMSEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(u + 1) - i` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(d:num->num) j + u + 1 = (d j + i) + ((u + 1) - i)`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!r x l. r divides x ==> (x + l == l:num) (mod r)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:num->num` (LABEL_TAC "L")) THEN
  SUBGOAL_THEN
   `!l. l < K
        ==> (if EVEN l then if l DIV 2 = x then n else (v:num->num)(l DIV 2)
             else (L:num->num)(l DIV 2)) <= z`
  (LABEL_TAC "le") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `L:num->num` THEN MATCH_MP_TAC CONG_IMP_EQ THEN
  EXISTS_TAC `r:num` THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC LET_TRANS `(P:(num->num)->num) (\k. z)` THEN
    ASM_SMT_TAC[DIVIDES_FACT_PRIME];
    TRANS_TAC LET_TRANS `(Q:(num->num)->num) (\k. z)` THEN
    ASM_SMT_TAC[DIVIDES_FACT_PRIME];
    USE_THEN "cong" (MATCH_MP_TAC o MATCH_MP (NUMBER_RULE
     `(a == b) (mod m)
      ==> !r a' b'. r divides m /\ (a' == a) (mod r) /\ (b' == b) (mod r)
                    ==> (a' == b':num) (mod r)`)) THEN
    ASM_SMT_TAC[CONG_REFL; CONG_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* The diophantine set of the Davis-Putnam-Robinson conditions. In the       *)
(* merged assignment V, V(2i) = v i, V 1 = u, V 3 = t, V 5 = c, V 7 = z and  *)
(* V(2j + 9) = d j.                                                          *)
(* ------------------------------------------------------------------------- *)

let sbu_bqsub = new_definition
 `sbu_bqsub x l =
        if EVEN l then if l DIV 2 = x then Nvar 5 else Nvar l
        else Nadd (Nvar(l + 8)) (Nadd (Nvar 1) (Nconst 1))`;;

let sbu_bqset = new_definition
 `sbu_bqset p q x y =
    {V:num->num |
       nval V (Nvar(2 * y)) <= nval V (Nvar 7) /\
       nval V (Nvar 1) <= nval V (Nvar 7) /\
       (!i. i < sbu_nbound p + sbu_nbound q
            ==> nval V (Nvar(2 * i)) <= nval V (Nvar 7)) /\
       FACT(nval V (Nadd (sna_subst (\k. Nvar 7) p)
                         (Nadd (sna_subst (\k. Nvar 7) q)
                               (Nadd (Nvar 7) (Nconst 1))))) =
       nval V (Nvar 3) /\
       nproduct(1..nval V (Nvar(2 * y)))
               (\k. nval V (Nconst 1) + nval V (Nvar 3) * k) =
       nval V (Nadd (Nconst 1) (Nmul (Nadd (Nvar 5) (Nconst 1)) (Nvar 3))) /\
       (!j. j < sbu_nbound p + sbu_nbound q
            ==> nval V (Nadd (Nconst 1)
                             (Nmul (Nadd (Nvar 5) (Nconst 1)) (Nvar 3)))
                divides
                nproduct(1..nval V (Nadd (Nvar 1) (Nconst 1)))
                        (\k. nval V (Nvar(2 * j + 9)) +
                             nval V (Nconst 1) * k)) /\
       (nval V (sna_subst (sbu_bqsub x) p) ==
        nval V (sna_subst (sbu_bqsub x) q))
       (mod (nval V (Nadd (Nconst 1)
                          (Nmul (Nadd (Nvar 5) (Nconst 1)) (Nvar 3)))))}`;;

let SBU_BQSET_DIOPH = prove
 (`!p q x y. ndiophantine(sbu_bqset p q x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sbu_bqset] THEN
  REPEAT(MATCH_MP_TAC SBU_NDIOPH_AND THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[SBU_NDIOPH_ALL_LT; SBU_NDIOPH_LE; SBF_FACT_NTERM;
    SBF_PRODUCT_AP_NTERM; SBU_NDIOPH_DIVPROD; SBU_NDIOPH_CONG]);;

let SBU_BQSUB_NVAL = prove
 (`!v w x i.
        nval (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) (sbu_bqsub x i) =
        if EVEN i then if i DIV 2 = x then w 2 else v(i DIV 2)
        else w(i DIV 2 + 4) + w 0 + 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sbu_bqsub] THEN
  ASM_CASES_TAC `EVEN i` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[nval] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[nval; EVEN_ADD; ARITH_EVEN] THEN ASM_SMT_TAC[]]);;

let SBU_NVAL_BOUNDS = prove
 (`!p q K. sbu_nbound p + sbu_nbound q = K
           ==> (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                         ==> (nval V p == nval V' p) (mod m)) /\
               (!V V' m. (!k. k < K ==> (V k == V' k) (mod m))
                         ==> (nval V q == nval V' q) (mod m)) /\
               (!V V'. (!k. k < K ==> V k <= V' k)
                       ==> nval V p <= nval V' p) /\
               (!V V'. (!k. k < K ==> V k <= V' k)
                       ==> nval V q <= nval V' q)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC SBU_NVAL_CONG; MATCH_MP_TAC SBU_NVAL_CONG;
    MATCH_MP_TAC SBU_NVAL_MONO; MATCH_MP_TAC SBU_NVAL_MONO] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let SBU_BQSET_REP = prove
 (`!p q x y.
        {v | !n. n < v y
                 ==> ?w. nval (\i. if EVEN i then if i DIV 2 = x then n
                                                  else v(i DIV 2)
                                   else w(i DIV 2)) p =
                         nval (\i. if EVEN i then if i DIV 2 = x then n
                                                  else v(i DIV 2)
                                   else w(i DIV 2)) q} =
        {v | v y = 0} UNION
        {v | ?w. (\i. if EVEN i then v(i DIV 2) else w(i DIV 2)) IN
                 sbu_bqset p q x y}`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `v:num->num` THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(v:num->num) y = 0` THEN ASM_REWRITE_TAC[LT; sbu_bqset;
    IN_ELIM_THM; SNA_NVAL_SUBST; SBU_BQSUB_NVAL; nval] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN; MULT_CLAUSES;
              ARITH_RULE `(2 * i) DIV 2 = i /\ (2 * j + 9) DIV 2 = j + 4`] THEN
  ABBREV_TAC `K = sbu_nbound p + sbu_nbound q` THEN
  MP_TAC(SPEC_ALL SBU_NVAL_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`\V:num->num. nval V p`; `\V:num->num. nval V q`;
                   `K:num`; `v:num->num`; `x:num`; `(v:num->num) y`]
                  SBU_CORE_IMP) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    EXISTS_TAC `\k. if k = 0 then u else if k = 1 then t
                    else if k = 2 then c else if k = 3 then z
                    else (d:num->num)(k - 4)` THEN
    ASM_REWRITE_TAC[ARITH_EQ; ARITH_RULE `~(j + 4 = 0) /\ ~(j + 4 = 1) /\ ~(j +
      4 = 2) /\ ~(j + 4 = 3) /\ (j + 4) - 4 = j`];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `w:num->num` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`\V:num->num. nval V p`; `\V:num->num. nval V q`;
                   `K:num`; `v:num->num`; `x:num`; `(v:num->num) y`;
                   `(w:num->num) 0`; `(w:num->num) 1`; `(w:num->num) 2`;
                   `(w:num->num) 3`; `\j. (w:num->num)(j + 4)`]
                  SBU_CORE_REV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of Davis, Putnam and Robinson.                                *)
(* ------------------------------------------------------------------------- *)

let NDIOPHANTINE_BOUNDED_FORALL = prove
 (`!s x y. ndiophantine s
          ==> ndiophantine
               {v:num->num | !n. n < v y
                                 ==> (\i. if i = x then n else v i) IN s}`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ndiophantine] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:nterm` (X_CHOOSE_TAC `q:nterm`)) THEN
  ASM_REWRITE_TAC[SBU_BQSET_REP] THEN
  MATCH_MP_TAC NDIOPHANTINE_UNION THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`Nvar y`; `Nconst 0`] NDIOPHANTINE_NTERM_EQ) THEN
    REWRITE_TAC[nval];
    MATCH_MP_TAC SBU_NDIOPH_PROJECT THEN REWRITE_TAC[SBU_BQSET_DIOPH]]);;

(* ------------------------------------------------------------------------- *)
(* Lagrange's four-square theorem: a port of HOL Light's                     *)
(* 100/four_squares.ml by John Harrison. The theorems carry the prefix       *)
(* SSF_; REAL_ARCH_LEAST of Library/analysis.ml is replaced by floor.        *)
(* LAGRANGE_INT of the original is INT_FOUR_SQUARES here.                    *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General pigeonhole lemma.                                                 *)
(* ------------------------------------------------------------------------- *)

let SSF_PIGEONHOLE_LEMMA = prove
 (`!f:A->B g s t.
        FINITE(s) /\ FINITE(t) /\
        (!x. x IN s ==> f(x) IN t) /\
        (!x y. x IN s /\ y IN s /\ (f x = f y) ==> (x = y)) /\
        (!x. x IN s ==> g(x) IN t) /\
        (!x y. x IN s /\ y IN s /\ (g x = g y) ==> (x = y)) /\
        CARD(t) < 2 * CARD(s)
        ==> ?x y. x IN s /\ y IN s /\ (f x = g y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`IMAGE (f:A->B) s`; `IMAGE (g:A->B) s`] CARD_UNION) THEN
  SUBGOAL_THEN `(CARD(IMAGE (f:A->B) s) = CARD s) /\
                (CARD(IMAGE (g:A->B) s) = CARD s)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CARD_IMAGE_INJ]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC(TAUT `(~a ==> c) /\ ~b ==> (a ==> b) ==> c`) THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `!t. t < 2 * s /\ p <= t ==> ~(p = s + s)`) THEN
  EXISTS_TAC `CARD(t:B->bool)` THEN ASM_SMT_TAC[CARD_SUBSET; IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* In particular, consider functions out of 0...(p-1)/2, mod p.              *)
(* ------------------------------------------------------------------------- *)

let SSF_PIGEONHOLE_LEMMA_P12 = prove
 (`!f g p.
        ODD(p) /\
        (!x. 2 * x < p ==> f(x) < p) /\
        (!x y. 2 * x < p /\ 2 * y < p /\ (f x = f y) ==> (x = y)) /\
        (!x. 2 * x < p ==> g(x) < p) /\
        (!x y. 2 * x < p /\ 2 * y < p /\ (g x = g y) ==> (x = y))
        ==> ?x y. 2 * x < p /\ 2 * y < p /\ (f x = g y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  MP_TAC(ISPECL [`f:num->num`; `g:num->num`;
                 `{x:num | 2 * x < 2 * k + 1}`; `{x:num | x < 2 * k + 1}`]
         SSF_PIGEONHOLE_LEMMA) THEN
  REWRITE_TAC[ADD1; ARITH_RULE `2 * x < 2 * k + 1 <=> x < k + 1`;
    FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM;
    ARITH_RULE `2 * k + 1 < 2 * (k + 1)`]);;

(* ------------------------------------------------------------------------- *)
(* Show that \x. x^2 + a (mod p) satisfies the conditions.                   *)
(* ------------------------------------------------------------------------- *)

let SSF_SQUAREMOD_INJ_LEMMA = prove
 (`!p x d. prime(p) /\ 2 * (x + d) < p /\
           ((x + d) * (x + d) + m * p = x * x + n * p)
           ==> (d = 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p divides d \/ p divides (2 * x + d)` MP_TAC THENL
   [MATCH_MP_TAC PRIME_DIVPROD THEN ASM_REWRITE_TAC[divides] THEN
    EXISTS_TAC `n - m:num` THEN ASM_SMT_TAC[LEFT_SUB_DISTRIB];
    ASM_SMT_TAC[DIVIDES_LE]]);;

let SSF_SQUAREMOD_INJ = prove
 (`!p. prime(p)
   ==> (!x. 2 * x < p ==> (x EXP 2 + a) MOD p < p) /\
       (!x y. 2 * x < p /\ 2 * y < p /\
              ((x EXP 2 + a) MOD p = (y EXP 2 + a) MOD p)
              ==> (x = y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP(ARITH_RULE `x < a ==> ~(a = 0)`)) THEN
  ASM_SIMP_TAC[DIVISION] THEN
  SUBGOAL_THEN
   `(x EXP 2 + a = (x EXP 2 + a) DIV p * p + (x EXP 2 + a) MOD p) /\
    (y EXP 2 + a = (y EXP 2 + a) DIV p * p + (y EXP 2 + a) MOD p)`
  MP_TAC THENL [ASM_SIMP_TAC[DIVISION]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
   `(x2 + a = xp + b:num) /\ (y2 + a = yp + b)
    ==> (x2 + yp = y2 + xp)`)) THEN
  DISJ_CASES_THEN MP_TAC (SPECL [`x:num`; `y:num`] LE_CASES) THEN
  ASM_SMT_TAC[LE_EXISTS; EXP_2; SSF_SQUAREMOD_INJ_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Hence the main result.                                                    *)
(* ------------------------------------------------------------------------- *)

let SSF_LAGRANGE_LEMMA_ODD = prove
 (`!a p. prime(p) /\ ODD(p)
         ==> ?n x y. 2 * x < p /\ 2 * y < p /\
                     (n * p = x EXP 2 + y EXP 2 + a + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. (x EXP 2 + a) MOD p`;
                 `\x. p - 1 - (x EXP 2 + 0) MOD p`; `p:num`]
                SSF_PIGEONHOLE_LEMMA_P12) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[SSF_SQUAREMOD_INJ]; ALL_TAC] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(x EXP 2 + y EXP 2 + a + 1) DIV p`; `x:num`; `y:num`] THEN
  ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
   `(x = p - 1 - y) ==> y < p ==> (x + y + 1 = p)`)) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ] THEN
  MP_TAC(SPECL [`x EXP 2 + a`; `p:num`] CONG_MOD) THEN
  MP_TAC(SPECL [`y EXP 2 + 0`; `p:num`] CONG_MOD) THEN
  SPEC_TAC(`(x EXP 2 + a) MOD p`,`r1:num`) THEN
  SPEC_TAC(`(y EXP 2 + 0) MOD p`,`r2:num`) THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Avoid the additional conditions.                                          *)
(* ------------------------------------------------------------------------- *)

let SSF_LAGRANGE_LEMMA = prove
 (`!a p. prime(p)
         ==> ?n x y. 2 * x <= p /\ 2 * y <= p /\
                     (n * p = x EXP 2 + y EXP 2 + a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o
    MATCH_MP PRIME_ODD)
  THENL
   [MAP_EVERY EXISTS_TAC [`a DIV 2 + a MOD 2`; `a MOD 2`; `0`] THEN
    DISJ_CASES_TAC(ARITH_RULE `a MOD 2 = 0 \/ a MOD 2 = 1`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ASM_CASES_TAC `a = 0` THENL
     [MAP_EVERY EXISTS_TAC [`0`; `0`; `0`] THEN
      ASM_REWRITE_TAC[LE_0; ADD_CLAUSES; MULT_CLAUSES; EXP_2]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE
     `~(a = 0) ==> (a = (a - 1) + 1)`)) THEN
    ASM_MESON_TAC[SSF_LAGRANGE_LEMMA_ODD; LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Aubrey's lemma showing that rationals suffice for sums of 4 squares.      *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

let SSF_REAL_INTEGER_CLOSURES = prove
 (`(!n. ?p. abs(&n) = &p) /\
   (!x y. (?m. abs(x) = &m) /\ (?n. abs(y) = &n) ==> ?p. abs(x + y) = &p) /\
   (!x y. (?m. abs(x) = &m) /\ (?n. abs(y) = &n) ==> ?p. abs(x - y) = &p) /\
   (!x y. (?m. abs(x) = &m) /\ (?n. abs(y) = &n) ==> ?p. abs(x * y) = &p) /\
   (!x r. (?n. abs(x) = &n) ==> ?p. abs(x pow r) = &p) /\
   (!x. (?n. abs(x) = &n) ==> ?p. abs(--x) = &p) /\
   (!x. (?n. abs(x) = &n) ==> ?p. abs(abs x) = &p)`,
  MATCH_MP_TAC(TAUT
   `x /\ c /\ d /\ e /\ f /\ (a /\ e ==> b) /\ a
    ==> x /\ a /\ b /\ c /\ d /\ e /\ f`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_NUM] THEN MESON_TAC[];
    REWRITE_TAC[REAL_ABS_MUL] THEN MESON_TAC[REAL_OF_NUM_MUL];
    REWRITE_TAC[REAL_ABS_POW] THEN MESON_TAC[REAL_OF_NUM_POW];
    REWRITE_TAC[REAL_ABS_NEG]; REWRITE_TAC[REAL_ABS_ABS];
    REWRITE_TAC[real_sub] THEN MESON_TAC[]; ALL_TAC] THEN
  SIMP_TAC[REAL_ARITH `&0 <= a ==> ((abs(x) = a) <=> (x = a) \/ (x = --a))`;
           REAL_POS] THEN
  ASM_SMT_TAC[REAL_OF_NUM_ADD; LE_EXISTS]);;

let SSF_REAL_NUM_ROUND = prove
 (`!x. &0 <= x ==> ?n. abs(x - &n) <= &1 / &2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `n:num` o MATCH_MP FLOOR_POS) THEN
  MP_TAC(CONJUNCT2(SPEC `x:real` FLOOR)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
    `a <= x /\ x < a + &1
     ==> abs(x - a) * &2 <= &1 \/ abs(x - (a + &1)) * &2 <= &1`)) THEN
  SIMP_TAC[REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH] THEN
  MESON_TAC[REAL_OF_NUM_ADD]);;

let SSF_REAL_RAT_ABS_MIDDLE = prove
 (`!m n p. (abs(&m / &p - &n) = &1 / &2)
         ==> (&m / &p = &(n - 1) + &1 / &2) \/ (&m / &p = &n + &1 / &2)`,
  ASM_SMT_TAC[REAL_LE_DIV]);;

let SSF_REAL_HALF_DIFF = prove
 (`!a b. (EVEN a <=> EVEN b) ==> ?k. abs((&a - &b) / &2) = &k`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `EVEN b` THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[NOT_EVEN; EVEN_EXISTS; ODD_EXISTS; LEFT_IMP_EXISTS_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC;
    GSYM REAL_OF_NUM_MUL; REAL_ARITH `(&2 * x - &2 * y) / &2 = x - y /\ ((&2 *
    x + &1) - (&2 * y + &1)) / &2 = x - y`] THEN
  MESON_TAC[SSF_REAL_INTEGER_CLOSURES]);;

let SSF_AUBREY_LEMMA_4 = prove
 (`!m n p q r.
        ~(m = 0) /\ ~(m = 1) /\
        ((&n / &m) pow 2 + (&p / &m) pow 2 +
         (&q / &m) pow 2 + (&r / &m) pow 2 = &N)
        ==> ?m' n' p' q' r'.
               ~(m' = 0) /\ m' < m /\
               ((&n' / &m') pow 2 + (&p' / &m') pow 2 +
                (&q' / &m') pow 2 + (&r' / &m') pow 2 = &N)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> p) ==> p`) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?n' p' q' r'.
        (&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +
        (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 < &1 \/
        (((&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +
          (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 = &1) /\
         (m = 2) /\ (EVEN(n' + p' + q' + r') = EVEN(N)))`
  MP_TAC THENL
   [ASM_CASES_TAC
     `?n' p' q' r'. (&n / &m = &n' + &1 / &2) /\
                    (&p / &m = &p' + &1 / &2) /\
                    (&q / &m = &q' + &1 / &2) /\
                    (&r / &m = &r' + &1 / &2)` THENL
     [FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`n':num`; `p':num`; `q':num`] THEN
      SUBGOAL_THEN `m = 2` SUBST_ALL_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL
         [`2`; `2 * n' + 1`; `2 * p' + 1`; `2 * q' + 1`; `2 * r' + 1`]) THEN
        ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(EVEN(n' + p' + q' + r') <=> EVEN(N)) \/
                    (EVEN(n' + p' + q' + r' + 1) <=> EVEN(N))`
      DISJ_CASES_TAC THENL
       [REWRITE_TAC[EVEN_ADD; ARITH_EVEN] THEN CONV_TAC TAUT;
        EXISTS_TAC `r':num` THEN DISJ2_TAC THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        EXISTS_TAC `r' + 1` THEN DISJ2_TAC THEN
        ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t SSF_REAL_NUM_ROUND))
     [`&n / &m`; `&p / &m`; `&q / &m`; `&r / &m`] THEN
    SIMP_TAC[REAL_LE_DIV; REAL_POS] THEN
    MAP_EVERY (fun t -> DISCH_THEN(X_CHOOSE_TAC t))
     [`r':num`; `q':num`; `p':num`; `n':num`] THEN
    MAP_EVERY EXISTS_TAC [`n':num`; `p':num`; `q':num`; `r':num`] THEN
    DISJ1_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `!m. a <= m /\ b <= m /\ c <= m /\ d <= m /\
          ~((a = m) /\ (b = m) /\ (c = m) /\ (d = m)) /\
          &4 * m <= &1
          ==> a + b + c + d < &1`) THEN
    EXISTS_TAC `(&1 / &2) pow 2` THEN
    ASM_REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS; GSYM REAL_EQ_SQUARE_ABS;
                    REAL_ABS_DIV; REAL_ABS_NUM] THEN
    CONV_TAC(RAND_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[TAUT `~b ==> ~a <=> a ==> b`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN
     (MP_TAC o MATCH_MP SSF_REAL_RAT_ABS_MIDDLE)) THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  ABBREV_TAC `s = &n - &m * &n'` THEN ABBREV_TAC `t = &p - &m * &p'` THEN
  ABBREV_TAC `u = &q - &m * &q'` THEN ABBREV_TAC `v = &r - &m * &r'` THEN
  SUBGOAL_THEN
   `?N' M. &n' pow 2 + &p' pow 2 + &q' pow 2 + &r' pow 2 = &N' /\
           &2 * (&n * &n' + &p * &p' + &q * &q' + &r * &r') = &M`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&n / &m - &n') pow 2 + (&p / &m - &p') pow 2 +
    (&q / &m - &q') pow 2 + (&r / &m - &r') pow 2 =
    ((&N + &N') * &m - &M) / &m /\
    s pow 2 + t pow 2 + u pow 2 + v pow 2 = ((&N + &N') * &m - &M) * &m`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    UNDISCH_TAC `~(m = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `?m'. (&N + &N') * &m - &M = &m'`
   (X_CHOOSE_THEN `m':num` (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th))
  THENL
   [SIMP_TAC[GSYM NONNEGATIVE_INTEGER; INTEGER_CLOSED] THEN
    MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `&m` THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_EQ_LDIV_EQ; REAL_MUL_LID] THEN
  DISCH_TAC THEN ASM_CASES_TAC `m' = 0` THENL
   [MAP_EVERY EXISTS_TAC [`1`; `n':num`; `p':num`; `q':num`; `r':num`] THEN
    UNDISCH_TAC `s pow 2 + t pow 2 + u pow 2 + v pow 2 = &m' * &m` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
     `a + b + c + d = &0
      ==> &0 <= a /\ &0 <= b /\ &0 <= c /\ &0 <= d
          ==> a = &0 /\ b = &0 /\ c = &0 /\ d = &0`)) THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_POW_EQ_0; ARITH_EQ] THEN
    MAP_EVERY EXPAND_TAC ["s"; "t"; "u"; "v"] THEN UNDISCH_TAC `~(m = 0)` THEN
    SIMP_TAC[REAL_OF_NUM_EQ; REAL_FIELD
     `~(m = &0) ==> (n - m * n' = &0 <=> n / m = n')`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&n' * &m' + s * (&N' - &N)) pow 2 + (&p' * &m' + t * (&N' - &N)) pow 2 +
    (&q' * &m' + u * (&N' - &N)) pow 2 + (&r' * &m' + v * (&N' - &N)) pow 2 =
    &N * &m' pow 2`
  (LABEL_TAC "P") THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
   [EXISTS_TAC `m':num` THEN
    SUBGOAL_THEN
     `?a b c d. (abs(&n' * &m' + s * (&N' - &N)) = &a) /\
                (abs(&p' * &m' + t * (&N' - &N)) = &b) /\
                (abs(&q' * &m' + u * (&N' - &N)) = &c) /\
                (abs(&r' * &m' + v * (&N' - &N)) = &d)`
    MP_TAC THENL
     [MAP_EVERY EXPAND_TAC ["s"; "t"; "u"; "v"] THEN
      REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM] THEN
      SMT_TAC[SSF_REAL_INTEGER_CLOSURES]; ALL_TAC] THEN
    MAP_EVERY (fun t -> MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC t)
     [`a:num`; `b:num`; `c:num`; `d:num`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LT; REAL_POW_DIV; REAL_POW2_ABS] THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(m = &0) /\ a + b + c + d = n * m pow 2
      ==> a / m pow 2 + b / m pow 2 + c / m pow 2 + d / m pow 2 = n`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_EQ] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "par") THEN
  SUBGOAL_THEN `?k. abs((&N' - &N) / &2) = &k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SSF_REAL_HALF_DIFF; REAL_OF_NUM_POW; REAL_OF_NUM_ADD;
     EVEN_ADD; EVEN_EXP];
    ALL_TAC] THEN
  EXISTS_TAC `1` THEN
  SUBGOAL_THEN
    `?a b c d. (abs(&n' + s * (&N' - &N) / &2) = &a) /\
               (abs(&p' + t * (&N' - &N) / &2) = &b) /\
               (abs(&q' + u * (&N' - &N) / &2) = &c) /\
               (abs(&r' + v * (&N' - &N) / &2) = &d)`
  MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"; "u"; "v"] THEN
    REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM] THEN
    UNDISCH_TAC `?k. abs ((&N' - &N) / &2) = &k` THEN
    SMT_TAC[SSF_REAL_INTEGER_CLOSURES]; ALL_TAC] THEN
  MAP_EVERY (fun t -> MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC t)
     [`a:num`; `b:num`; `c:num`; `d:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[ARITH; REAL_DIV_1; REAL_POW2_ABS] THEN
  USE_THEN "P" MP_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hence the main result.                                                    *)
(* ------------------------------------------------------------------------- *)

let SSF_AUBREY_THM_4 = prove
 (`(?q. ~(q = 0) /\
       ?a b c d.
            (&a / &q) pow 2 + (&b / &q) pow 2 +
            (&c / &q) pow 2 + (&d / &q) pow 2 = &N)
   ==> ?a b c d. &a pow 2 + &b pow 2 + &c pow 2 + &d pow 2 = &N`,
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  ASM_SMT_TAC[REAL_DIV_1; SSF_AUBREY_LEMMA_4]);;

(* ------------------------------------------------------------------------- *)
(* The algebraic lemma.                                                      *)
(* ------------------------------------------------------------------------- *)

let SSF_LAGRANGE_IDENTITY = REAL_ARITH
  `(w1 pow 2 + x1 pow 2 + y1 pow 2 + z1 pow 2) *
   (w2 pow 2 + x2 pow 2 + y2 pow 2 + z2 pow 2) =
   (w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2) pow 2 +
   (w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2) pow 2 +
   (w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2) pow 2 +
   (w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2) pow 2`;;

let SSF_LAGRANGE_REAL_NUM_LEMMA_1 = prove
 (`(?a. abs(w) = &a) /\ (?b. abs(x) = &b) /\
   (?c. abs(y) = &c) /\ (?d. abs(z) = &d)
   ==> ?a b c d. w pow 2 + x pow 2 + y pow 2 + z pow 2 =
                 &a pow 2 + &b pow 2 + &c pow 2 + &d pow 2`,
  STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Now sum of 4 squares.                                                     *)
(* ------------------------------------------------------------------------- *)

let SSF_LAGRANGE_REAL_NUM = prove
 (`!n. ?w x y z. &n = &w pow 2 + &x pow 2 + &y pow 2 + &z pow 2`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `p divides n` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` MP_TAC) THEN
  ASM_CASES_TAC `m = 1` THENL
   [ALL_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(fun th ->
     MP_TAC(SPEC `p:num` th) THEN MP_TAC(SPEC `m:num` th)) THEN
    SUBGOAL_THEN `m < p * m /\ p < p * m:num` (fun th -> REWRITE_TAC[th])
    THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      MP_TAC(SPECL [`2`; `p:num`; `m:num`] LE_MULT_RCANCEL) THEN
      MP_TAC(SPECL [`p:num`; `2`; `m:num`] LE_MULT_LCANCEL) THEN
      ASM_SMT_TAC[MULT_EQ_0];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`w1:num`; `x1:num`; `y1:num`; `z1:num`] THEN
    DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`w2:num`; `x2:num`; `y2:num`; `z2:num`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL;
      SSF_LAGRANGE_IDENTITY] THEN
    ASM_SMT_TAC[SSF_LAGRANGE_REAL_NUM_LEMMA_1; SSF_REAL_INTEGER_CLOSURES]] THEN
  UNDISCH_TAC `m = 1` THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SSF_LAGRANGE_LEMMA) THEN
  DISCH_THEN(MP_TAC o SPEC `1 EXP 2 + 0 EXP 2`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `x:num`; `y:num`] THEN STRIP_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV SYM_CONV) THEN MATCH_MP_TAC SSF_AUBREY_THM_4 THEN
  SUBGOAL_THEN `q * p < p EXP 2` MP_TAC THENL
   [ASM_REWRITE_TAC[EXP_2; MULT_CLAUSES; ADD_CLAUSES] THEN
    MATCH_MP_TAC(ARITH_RULE
     `(2 * x) * (2 * x) <= p * p /\ (2 * y) * (2 * y) <= p * p /\
      2 * 2 <= p * p
      ==> x * x + y * y + 1 < p * p`) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC LE_MULT2 THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXP_2; LT_MULT_RCANCEL] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `c:num`; `d:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a' b' c' d'. &q * &(q * p) =
                  &a' pow 2 + &b' pow 2 + &c' pow 2 + &d' pow 2`
  (REPEAT_TCL CHOOSE_THEN (LABEL_TAC "sq")) THENL
   [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_POW;
                    SSF_LAGRANGE_IDENTITY] THEN
    ASM_SMT_TAC[SSF_LAGRANGE_REAL_NUM_LEMMA_1; SSF_REAL_INTEGER_CLOSURES];
    ALL_TAC] THEN
  EXISTS_TAC `q:num` THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a':num`; `b':num`; `c':num`; `d':num`] THEN
  USE_THEN "sq" MP_TAC THEN UNDISCH_TAC `~(q = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* And for the integers.                                                     *)
(* ------------------------------------------------------------------------- *)

let INT_FOUR_SQUARES = prove
 (`!a:int. &0 <= a <=> ?w x y z. a = w pow 2 + x pow 2 + y pow 2 + z pow 2`,
  GEN_TAC THEN EQ_TAC THENL
   [SPEC_TAC(`a:int`,`a:int`) THEN REWRITE_TAC[GSYM INT_FORALL_POS] THEN
    X_GEN_TAC `n:num` THEN MP_TAC(SPEC `n:num` SSF_LAGRANGE_REAL_NUM) THEN
    ASM_SMT_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_ADD; INT_OF_NUM_POW;
      INT_OF_NUM_ADD];
    STRIP_TAC THEN ASM_SIMP_TAC[INT_LE_SQUARE; INT_LE_ADD; INT_POW_2]]);;

prioritize_real();;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mrdp_iface;;
type_invention_error := ellport_mrdp_tie;;
