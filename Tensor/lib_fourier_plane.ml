(* ========================================================================= *)
(* Real trigonometric polynomials on real^N and uniform approximation with   *)
(* a global bound (a shared library file; used by the Fourier uniqueness     *)
(* step of RH/rh_pressure_measure_unique.ml).                                *)
(*                                                                           *)
(*  - lib_trig: the smallest set of functions real^N -> real containing the  *)
(*    functions x |-> cos(v dot x) and x |-> sin(v dot x) for every v and    *)
(*    closed under sums and scalar multiples (the real span of the           *)
(*    characters). Its rules, induction and cases are lib_trig_RULES,        *)
(*    lib_trig_INDUCT, lib_trig_CASES.                                       *)
(*  - LIB_TRIG_COS, _SIN, _CONST, _ADD, _CMUL, _MUL, _POW, _POLYNOMIAL: an   *)
(*    algebra containing the constants, closed under composition with real   *)
(*    polynomials (product-to-sum formulas, LIB_TRIG_PRODUCT_FORMULAS).      *)
(*  - LIB_TRIG_CONTINUOUS, LIB_TRIG_BOUNDED, LIB_TRIG_SEPARATES (the         *)
(*    characters separate points); LIB_TRIG_CONTINUOUS_COMPOSE (continuity   *)
(*    of a continuous real function of a continuous function on real^N).     *)
(*  - LIB_TRIG_APPROX: a continuous f on a compact set s with abs f <= A on  *)
(*    s is approximated within e on s by a trigonometric polynomial g with   *)
(*    abs g <= A + e everywhere (Stone-Weierstrass on s, then a real         *)
(*    polynomial approximating the clamp to the interval from -A to A).      *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let lib_trig_RULES,lib_trig_INDUCT,lib_trig_CASES = new_inductive_definition
 `(!v:real^N. lib_trig (\x. cos(v dot x))) /\
  (!v:real^N. lib_trig (\x. sin(v dot x))) /\
  (!f g. lib_trig f /\ lib_trig g ==> lib_trig (\x:real^N. f x + g x)) /\
  (!c f. lib_trig f ==> lib_trig (\x:real^N. c * f x))`;;

let LIB_TRIG_COS = prove
 (`!v:real^N. lib_trig (\x. cos(v dot x))`,
  REWRITE_TAC[lib_trig_RULES]);;

let LIB_TRIG_SIN = prove
 (`!v:real^N. lib_trig (\x. sin(v dot x))`,
  REWRITE_TAC[lib_trig_RULES]);;

let LIB_TRIG_ADD = prove
 (`!f g:real^N->real. lib_trig f /\ lib_trig g ==> lib_trig (\x. f x + g x)`,
  REWRITE_TAC[lib_trig_RULES]);;

let LIB_TRIG_CMUL = prove
 (`!c f:real^N->real. lib_trig f ==> lib_trig (\x. c * f x)`,
  REWRITE_TAC[lib_trig_RULES]);;

let LIB_TRIG_CONST = prove
 (`!c. lib_trig (\x:real^N. c)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`c:real`; `\x:real^N. cos(vec 0 dot x)`] LIB_TRIG_CMUL) THEN
  REWRITE_TAC[LIB_TRIG_COS; DOT_LZERO; COS_0; REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Continuity and boundedness.                                               *)
(* ------------------------------------------------------------------------- *)

let LIB_TRIG_CONTINUOUS_COMPOSE = prove
 (`!(g:real->real) (f:real^N->real).
        (!y. g real_continuous atreal y) /\
        (lift o f) continuous_on (:real^N)
        ==> (lift o (\x. g(f x))) continuous_on (:real^N)`,
  ASM_SMT_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV;
    REAL_CONTINUOUS_CONTINUOUS1; o_DEF; REAL_CONTINUOUS_AT_COMPOSE;
    REAL_CONTINUOUS_ATREAL_WITHINREAL]);;

let LIB_TRIG_CONTINUOUS = prove
 (`!f:real^N->real. lib_trig f ==> (lift o f) continuous_on (:real^N)`,
  MATCH_MP_TAC lib_trig_INDUCT THEN ASM_SIMP_TAC[LIB_TRIG_CONTINUOUS_COMPOSE;
    REAL_CONTINUOUS_AT_COS; CONTINUOUS_ON_LIFT_DOT; REAL_CONTINUOUS_AT_SIN;
    o_DEF; LIFT_ADD; CONTINUOUS_ON_ADD; LIFT_CMUL; CONTINUOUS_ON_CMUL]);;

let LIB_TRIG_BOUNDED = prove
 (`!f:real^N->real. lib_trig f ==> ?B. !x. abs(f x) <= B`,
  MATCH_MP_TAC lib_trig_INDUCT THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[COS_BOUND];
    GEN_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[SIN_BOUND];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`)
                               (X_CHOOSE_TAC `C:real`)) THEN
    EXISTS_TAC `B + C:real` THEN ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    EXISTS_TAC `abs c * B` THEN ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Closure under products (product-to-sum formulas) and polynomials.         *)
(* ------------------------------------------------------------------------- *)

let LIB_TRIG_PRODUCT_FORMULAS = prove
 (`!v w x:real^N.
        cos(v dot x) * cos(w dot x) =
        inv(&2) * cos((v + w) dot x) + inv(&2) * cos((v - w) dot x) /\
        sin(v dot x) * sin(w dot x) =
        inv(&2) * cos((v - w) dot x) + --inv(&2) * cos((v + w) dot x) /\
        sin(v dot x) * cos(w dot x) =
        inv(&2) * sin((v + w) dot x) + inv(&2) * sin((v - w) dot x) /\
        cos(v dot x) * sin(w dot x) =
        inv(&2) * sin((w + v) dot x) + inv(&2) * sin((w - v) dot x)`,
  REWRITE_TAC[DOT_LADD; DOT_LSUB; COS_ADD; COS_SUB; SIN_ADD; SIN_SUB] THEN
  REAL_ARITH_TAC);;

let LIB_TRIG_TAC =
  REPEAT((MATCH_MP_TAC LIB_TRIG_ADD THEN CONJ_TAC) ORELSE
         MATCH_MP_TAC LIB_TRIG_CMUL) THEN
  REWRITE_TAC[LIB_TRIG_COS; LIB_TRIG_SIN];;

let LIB_TRIG_MUL_BASE = prove
 (`!g:real^N->real.
        lib_trig g
        ==> !v. lib_trig (\x. cos(v dot x) * g x) /\
                lib_trig (\x. sin(v dot x) * g x)`,
  MATCH_MP_TAC lib_trig_INDUCT THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LIB_TRIG_PRODUCT_FORMULAS] THEN
    CONJ_TAC THEN LIB_TRIG_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[LIB_TRIG_PRODUCT_FORMULAS] THEN
    CONJ_TAC THEN LIB_TRIG_TAC;
    ASM_SIMP_TAC[REAL_ADD_LDISTRIB; LIB_TRIG_ADD];
    REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[REAL_ARITH `a * c * b = c * a * b`] THEN
    MATCH_MP_TAC LIB_TRIG_CMUL THEN ASM_REWRITE_TAC[]]);;

let LIB_TRIG_MUL = prove
 (`!f g:real^N->real.
        lib_trig f /\ lib_trig g ==> lib_trig (\x. f x * g x)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC lib_trig_INDUCT THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[LIB_TRIG_MUL_BASE];
    SIMP_TAC[LIB_TRIG_MUL_BASE];
    ASM_SIMP_TAC[REAL_ADD_RDISTRIB; LIB_TRIG_ADD];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC LIB_TRIG_CMUL THEN ASM_SIMP_TAC[]]);;

let LIB_TRIG_POW = prove
 (`!f:real^N->real n. lib_trig f ==> lib_trig (\x. f x pow n)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[real_pow; LIB_TRIG_CONST] THEN
  DISCH_TAC THEN MATCH_MP_TAC LIB_TRIG_MUL THEN ASM_SIMP_TAC[]);;

let LIB_TRIG_POLYNOMIAL = prove
 (`!f:real^N->real p.
        lib_trig f /\ polynomial_function p ==> lib_trig (\x. p(f x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[polynomial_function] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[SUM_CLAUSES_NUMSEG; LE_0; LIB_TRIG_CMUL;
    LIB_TRIG_POW; LIB_TRIG_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Separation of points.                                                     *)
(* ------------------------------------------------------------------------- *)

let LIB_TRIG_SEPARATES = prove
 (`!x y:real^N. ~(x = y) ==> ?f. lib_trig f /\ ~(f x = f y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `v:real^N = (pi / norm(x - y) pow 2) % (x - y)` THEN
  SUBGOAL_THEN `(v:real^N) dot x = v dot y + pi` ASSUME_TAC THENL
   [ASM_SMT_TAC[DOT_RSUB; DOT_LMUL; NORM_POW_2; REAL_DIV_RMUL; REAL_POW_EQ_0;
     NORM_EQ_0; VECTOR_SUB_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `cos((v:real^N) dot x) = cos(v dot y)` THENL
   [EXISTS_TAC `\z:real^N. sin(v dot z)` THEN
    ASM_REWRITE_TAC[LIB_TRIG_SIN] THEN
    ASM_SMT_TAC[SIN_ADD; COS_ADD; SIN_PI; COS_PI; SIN_CIRCLE];
    ASM_SMT_TAC[LIB_TRIG_COS]]);;
(* ------------------------------------------------------------------------- *)
(* Uniform approximation on a compact set with a global bound.               *)
(* ------------------------------------------------------------------------- *)

let LIB_TRIG_APPROX = prove
 (`!(f:real^N->real) s A e.
        compact s /\ (lift o f) continuous_on s /\ &0 <= A /\
        (!x. x IN s ==> abs(f x) <= A) /\ &0 < e
        ==> ?g. lib_trig g /\ (!x. x IN s ==> abs(g x - f x) < e) /\
                (!x. abs(g x) <= A + e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`lib_trig:(real^N->real)->bool`; `s:real^N->bool`]
    STONE_WEIERSTRASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LIB_TRIG_CONST; LIB_TRIG_ADD; LIB_TRIG_MUL] THEN
    ASM_SMT_TAC[REAL_CONTINUOUS_CONTINUOUS1; CONTINUOUS_AT_WITHIN;
      LIB_TRIG_CONTINUOUS; CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV;
        LIB_TRIG_SEPARATES];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:real^N->real`; `e / &2`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_CONTINUOUS_CONTINUOUS1;
     CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^N->real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIB_TRIG_BOUNDED) THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  MP_TAC(ISPECL [`\y. max (--A) (min A y)`; `real_interval[--B,B]`; `e / &2`]
    REAL_STONE_WEIERSTRASS_POLYNOMIAL_FUNCTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_COMPACT_INTERVAL; REAL_HALF; REAL_CONTINUOUS_ON_MAX;
      REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_MIN; REAL_CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:real->real`
    (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
  EXISTS_TAC `\x. (p:real->real) ((g:real^N->real) x)` THEN
  ASM_SIMP_TAC[LIB_TRIG_POLYNOMIAL] THEN
  ASM_SMT_TAC[IN_REAL_INTERVAL]);;
