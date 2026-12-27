(* ========================================================================= *)
(* The Bose measure is determined off zero by its integrals of the hinges    *)
(* P |-> (v . P - a)+ over all directions v and thresholds a > 0             *)
(* (compensated exponentials are integrals of hinges; second differences     *)
(* recover Fourier transforms of the measures times a cosine weight):        *)
(* RH_BOSE_MEASURE_UNIQUE.                                                   *)
(*                                                                           *)
(* Encoding. The Bose measure is the integration data rh_bose_integrable t,  *)
(* rh_bose_integral t (RH/rh_pressure_measure_defs.ml). The tree has no      *)
(* type of measures: a measure on the punctured plane is given here by a     *)
(* positive linear functional on compactly supported continuous functions    *)
(* on the punctured plane (the two are equivalent by the                     *)
(* Riesz-Markov-Kakutani theorem, and a measure integrating every hinge is   *)
(* locally finite on the punctured plane); the theorem is used in this form  *)
(* in RH/rh_pressure_measure_sandwich.ml:                                    *)
(*  - rh_bose_measure_tests is the space of test functions: continuous       *)
(*    functions on real^2 vanishing outside some annulus a <= norm x <= b    *)
(*    with 0 < a (the compactly supported continuous functions on the        *)
(*    punctured plane, extended by 0);                                       *)
(*  - the measure is L:(real^2->real)->real, additive, homogeneous and       *)
(*    positive on tests;                                                     *)
(*  - that a hinge is integrable with integral equal to its Bose integral    *)
(*    is: the Bose integral of the hinge is the least upper bound of L g     *)
(*    over the tests 0 <= g <= hinge (inner regularity / monotone            *)
(*    convergence for the measure of L);                                     *)
(*  - that the measure is the Bose measure is: L g is the Bose integral of   *)
(*    g for every test g.                                                    *)
(* The inner product is dot, the positive part of x is max x (&0).           *)
(*                                                                           *)
(* Proof. With a positive linear functional in place of a measure, the       *)
(* argument runs on the inner extension of the functional                    *)
(* (Tensor/lib_positive_functional.ml):                                      *)
(*  - an abstract uniqueness theorem, RH_BOSE_UNIQ_MASTER, for two positive  *)
(*    functionals L1, L2 on the tests with the same inner extension on every *)
(*    hinge (rh_bose_uniq_pair), when L2 integrates the moment weight        *)
(*    rh_bose_uniq_mom P = min (norm P pow 2) (norm P):                      *)
(*    - hat interpolants (rh_bose_uniq_hat, _hsum, _approx) are hinge        *)
(*      combinations converging, uniformly on bounded sets and dominated by  *)
(*      the moment weight, to ridge functions ph(u dot P) with ph of order   *)
(*      min (y^2) (abs y); Fatou transfers the moment bound from L2 to L1,   *)
(*      and dominated convergence makes the compensated exponentials         *)
(*      1 - cos(u dot P) and u dot P - sin(u dot P) agree                    *)
(*      (rh_bose_uniq_agree);                                                *)
(*    - second differences give agreement on w_s(P) cos(v dot P) and         *)
(*      w_s(P) sin(v dot P), w_s(P) = 2 (1 - cos(s dot P)) (rh_bose_uniq_w), *)
(*      hence on w_s times every trigonometric polynomial                    *)
(*      (Tensor/lib_fourier_plane.ml);                                       *)
(*    - Stone-Weierstrass with a global bound and tightness give             *)
(*      L1(w_s g) = L2(w_s g) for every test g (RH_BOSE_UNIQ_FOURIER);       *)
(*    - the sum of w_s for s = c e1 and s = c e2 is positive on the annulus  *)
(*      of a test g for small c > 0, and g divided by it is a test.          *)
(*  - the Bose integral satisfies these hypotheses                           *)
(*    (RH_BOSE_UNIQ_BOSE_POSITIVE, RH_BOSE_UNIQ_BOSE_HINGE by dominated      *)
(*    convergence, RH_BOSE_UNIQ_BOSE_MOM via the radial majorant).           *)
(* Internal definitions: rh_bose_uniq_hinge, rh_bose_uniq_pair,              *)
(* rh_bose_uniq_agree, rh_bose_uniq_m, rh_bose_uniq_mom, rh_bose_uniq_hat,   *)
(* rh_bose_uniq_hsum, rh_bose_uniq_approx, rh_bose_uniq_w.                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 93 of the 98 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_measure_projection.ml";;
needs "RH/rh_pressure_measure_hinge.ml";;
needs "RH/rh_pressure_measure_radial.ml";;
needs "Tensor/lib_positive_functional.ml";;
needs "Tensor/lib_fourier_plane.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_bose_measure_tests = new_definition
 `rh_bose_measure_tests =
    {g:real^2->real |
       (lift o g) continuous_on (:real^2) /\
       ?a b. &0 < a /\ !x. ~(a <= norm x /\ norm x <= b) ==> g x = &0}`;;

(* ------------------------------------------------------------------------- *)
(* The tests form a test space in the sense of lib_pf_space.                 *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_UNIQ_IN_TESTS = prove
 (`!g:real^2->real.
        g IN rh_bose_measure_tests <=>
        (lift o g) continuous_on (:real^2) /\
        ?a b. &0 < a /\ !x. ~(a <= norm x /\ norm x <= b) ==> g x = &0`,
  REWRITE_TAC[rh_bose_measure_tests; IN_ELIM_THM]);;

let RH_BOSE_UNIQ_CONT_NORM = prove
 (`(lift o (\x:real^2. norm x)) continuous_on (:real^2) /\
   (lift o (norm:real^2->real)) continuous_on (:real^2)`,
  REWRITE_TAC[ETA_AX; CONTINUOUS_ON_LIFT_NORM]);;

let RH_BOSE_UNIQ_CONT_DOT = prove
 (`!v:real^2. (lift o (\x. v dot x)) continuous_on (:real^2)`,
  REWRITE_TAC[CONTINUOUS_ON_LIFT_DOT]);;

let RH_BOSE_UNIQ_TESTS_SPACE = prove
 (`lib_pf_space rh_bose_measure_tests`,
  REWRITE_TAC[lib_pf_space; RH_BOSE_UNIQ_IN_TESTS] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LIB_PF_CONT_CONST];
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01];
    ASM_SMT_TAC[LIB_PF_CONT_ADD];
    X_GEN_TAC `f:real^2->real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `cball(vec 0:real^2,b)` THEN
    ASM_SMT_TAC[BOUNDED_CBALL; IN_CBALL_0];
    ASM_SMT_TAC[];
    X_GEN_TAC `f:real^2->real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC
     `\x:real^2. max (&0) (min (&1) (min ((&2 / a) * norm x - &1)
                                         ((b + &1) - norm x)))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LIB_PF_CONT_MAX THEN REWRITE_TAC[LIB_PF_CONT_CONST] THEN
      MATCH_MP_TAC LIB_PF_CONT_MIN THEN ASM_SIMP_TAC[LIB_PF_CONT_CONST; LIB_PF_CONT_MIN;
        LIB_PF_CONT_SUB; LIB_PF_CONT_CMUL; CONTINUOUS_ON_LIFT_NORM];
      MAP_EVERY EXISTS_TAC [`a / &2`; `b + &1`] THEN
      ASM_SMT_TAC[REAL_NOT_LE; REAL_LT_LDIV_EQ; real_div];
      REWRITE_TAC[] THEN REAL_ARITH_TAC;
      X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `a <= norm(x:real^2) /\ norm x <= b` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&1 <= norm(x:real^2) / a` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[]]]);;

let RH_BOSE_UNIQ_SPACE = RH_BOSE_UNIQ_TESTS_SPACE;;

(* ------------------------------------------------------------------------- *)
(* Hinges, pairs of functionals with the same hinge values, agreement.       *)
(* ------------------------------------------------------------------------- *)

let rh_bose_uniq_hinge = new_definition
 `rh_bose_uniq_hinge (v:real^2) (a:real) (P:real^2) = max (v dot P - a) (&0)`;;

let rh_bose_uniq_pair = new_definition
 `rh_bose_uniq_pair (L1:(real^2->real)->real) (L2:(real^2->real)->real) <=>
    lib_pf_positive rh_bose_measure_tests L1 /\
    lib_pf_positive rh_bose_measure_tests L2 /\
    (!v a. &0 < a
           ==> lib_pf_bdd rh_bose_measure_tests L1 (rh_bose_uniq_hinge v a) /\
               lib_pf_bdd rh_bose_measure_tests L2 (rh_bose_uniq_hinge v a) /\
               lib_pf_star rh_bose_measure_tests L1 (rh_bose_uniq_hinge v a) =
               lib_pf_star rh_bose_measure_tests L2 (rh_bose_uniq_hinge v a))`;;

let rh_bose_uniq_agree = new_definition
 `rh_bose_uniq_agree (L1:(real^2->real)->real) (L2:(real^2->real)->real)
                     (f:real^2->real) <=>
    lib_pf_dom rh_bose_measure_tests L1 f /\
    lib_pf_dom rh_bose_measure_tests L2 f /\
    lib_pf_ext rh_bose_measure_tests L1 f =
    lib_pf_ext rh_bose_measure_tests L2 f`;;

let RH_BOSE_UNIQ_HINGE_CONT = prove
 (`!v a. (lift o rh_bose_uniq_hinge v a) continuous_on (:real^2)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LIB_PF_CONT_EQ THEN
  EXISTS_TAC `\P:real^2. max (v dot P - a) (&0)` THEN
  ASM_SIMP_TAC[rh_bose_uniq_hinge; LIB_PF_CONT_MAX; LIB_PF_CONT_CONST; LIB_PF_CONT_SUB;
    RH_BOSE_UNIQ_CONT_DOT]);;

let RH_BOSE_UNIQ_HINGE_POS = prove
 (`!v a P. &0 <= rh_bose_uniq_hinge v a P`,
  REWRITE_TAC[rh_bose_uniq_hinge] THEN REAL_ARITH_TAC);;

let RH_BOSE_UNIQ_PAIR_POS = prove
 (`!L1 L2. rh_bose_uniq_pair L1 L2
           ==> lib_pf_positive rh_bose_measure_tests L1 /\
               lib_pf_positive rh_bose_measure_tests L2`,
  SIMP_TAC[rh_bose_uniq_pair]);;

let RH_BOSE_UNIQ_AGREE_HINGE = prove
 (`!L1 L2 v a. rh_bose_uniq_pair L1 L2 /\ &0 < a
               ==> rh_bose_uniq_agree L1 L2 (rh_bose_uniq_hinge v a)`,
  ASM_SMT_TAC[rh_bose_uniq_pair; rh_bose_uniq_agree; LIB_PF_EXT_NONNEG; RH_BOSE_UNIQ_HINGE_POS;
    RH_BOSE_UNIQ_SPACE; LIB_PF_DOM_NONNEG; RH_BOSE_UNIQ_HINGE_CONT]);;

let RH_BOSE_UNIQ_AGREE_ADD = prove
 (`!L1 L2 f g.
        rh_bose_uniq_pair L1 L2 /\ rh_bose_uniq_agree L1 L2 f /\
        rh_bose_uniq_agree L1 L2 g
        ==> rh_bose_uniq_agree L1 L2 (\x. f x + g x)`,
  ASM_SMT_TAC[RH_BOSE_UNIQ_PAIR_POS; rh_bose_uniq_agree; LIB_PF_DOM_ADD; LIB_PF_EXT_ADD;
    RH_BOSE_UNIQ_SPACE]);;

let RH_BOSE_UNIQ_AGREE_CMUL = prove
 (`!L1 L2 c f.
        rh_bose_uniq_pair L1 L2 /\ rh_bose_uniq_agree L1 L2 f
        ==> rh_bose_uniq_agree L1 L2 (\x. c * f x)`,
  ASM_SMT_TAC[RH_BOSE_UNIQ_PAIR_POS; rh_bose_uniq_agree; LIB_PF_DOM_CMUL; LIB_PF_EXT_CMUL;
    RH_BOSE_UNIQ_SPACE]);;

let RH_BOSE_UNIQ_AGREE_SUB = prove
 (`!L1 L2 f g.
        rh_bose_uniq_pair L1 L2 /\ rh_bose_uniq_agree L1 L2 f /\
        rh_bose_uniq_agree L1 L2 g
        ==> rh_bose_uniq_agree L1 L2 (\x. f x - g x)`,
  ASM_SMT_TAC[RH_BOSE_UNIQ_PAIR_POS; rh_bose_uniq_agree; LIB_PF_DOM_SUB; LIB_PF_EXT_SUB;
    RH_BOSE_UNIQ_SPACE]);;

let RH_BOSE_UNIQ_AGREE_EQ = prove
 (`!L1 L2 f g.
        (!x. f x = g x) /\ rh_bose_uniq_agree L1 L2 f
        ==> rh_bose_uniq_agree L1 L2 g`,
  ASM_SMT_TAC[FUN_EQ_THM]);;

let RH_BOSE_UNIQ_AGREE_SUM = prove
 (`!L1 L2 (f:A->real^2->real) s.
        rh_bose_uniq_pair L1 L2 /\ FINITE s /\
        (!i. i IN s ==> rh_bose_uniq_agree L1 L2 (f i))
        ==> rh_bose_uniq_agree L1 L2 (\x. sum s (\i. f i x))`,
  ASM_SMT_TAC[RH_BOSE_UNIQ_PAIR_POS; rh_bose_uniq_agree; LIB_PF_EXT_SUM;
    RH_BOSE_UNIQ_SPACE; SUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The moment weight m y = min (y^2) |y| and the domination function.        *)
(* ------------------------------------------------------------------------- *)

let rh_bose_uniq_m = new_definition
 `rh_bose_uniq_m (y:real) = min (y pow 2) (abs y)`;;

let rh_bose_uniq_mom = new_definition
 `rh_bose_uniq_mom (P:real^2) = rh_bose_uniq_m (norm P)`;;

let RH_BOSE_UNIQ_M_POS = prove
 (`!y. &0 <= rh_bose_uniq_m y`,
  REWRITE_TAC[rh_bose_uniq_m; REAL_LE_MIN; REAL_LE_POW_2; REAL_ABS_POS]);;

let RH_BOSE_UNIQ_M_ABS = prove
 (`!y. rh_bose_uniq_m (abs y) = rh_bose_uniq_m y`,
  REWRITE_TAC[rh_bose_uniq_m; REAL_POW2_ABS; REAL_ABS_ABS]);;

let RH_BOSE_UNIQ_M_NEG = prove
 (`!y. rh_bose_uniq_m (--y) = rh_bose_uniq_m y`,
  ONCE_REWRITE_TAC[GSYM RH_BOSE_UNIQ_M_ABS] THEN REWRITE_TAC[REAL_ABS_NEG]);;

let RH_BOSE_UNIQ_M_SMALL = prove
 (`!y. abs y <= &1 ==> rh_bose_uniq_m y = y pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_uniq_m] THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  SUBGOAL_THEN `abs y pow 2 <= abs y` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    REAL_ARITH_TAC]);;

let RH_BOSE_UNIQ_M_LARGE = prove
 (`!y. &1 <= abs y ==> rh_bose_uniq_m y = abs y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_uniq_m] THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  SUBGOAL_THEN `abs y <= abs y pow 2` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    REAL_ARITH_TAC]);;

let RH_BOSE_UNIQ_M_MONO = prove
 (`!y z. abs y <= abs z ==> rh_bose_uniq_m y <= rh_bose_uniq_m z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_uniq_m] THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  SUBGOAL_THEN `abs y pow 2 <= abs z pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    UNDISCH_TAC `abs y <= abs z` THEN REAL_ARITH_TAC]);;

let RH_BOSE_UNIQ_M_LE_SQ = prove
 (`!y. rh_bose_uniq_m y <= y pow 2`,
  REWRITE_TAC[rh_bose_uniq_m] THEN REAL_ARITH_TAC);;

let RH_BOSE_UNIQ_M_SCALE = prove
 (`!c y. rh_bose_uniq_m (c * y) <= (c pow 2 + abs c) * rh_bose_uniq_m y`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `&0 <= c pow 2 * abs y /\ &0 <= abs c * y pow 2 /\
                &0 <= c pow 2 * y pow 2 /\ &0 <= abs c * abs y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_UNIQ_M_SMALL; rh_bose_uniq_m; RH_BOSE_UNIQ_M_LARGE;
    REAL_ABS_MUL]);;

let RH_BOSE_UNIQ_M_SUBADD = prove
 (`!a b. &0 <= a /\ &0 <= b
         ==> rh_bose_uniq_m (a + b) <= &2 * (rh_bose_uniq_m a + rh_bose_uniq_m b)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `a <= &1` THEN ASM_CASES_TAC `b <= &1` THENL
   [SUBGOAL_THEN `rh_bose_uniq_m a = a pow 2 /\ rh_bose_uniq_m b = b pow 2`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC RH_BOSE_UNIQ_M_SMALL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(a + b) pow 2` THEN
    REWRITE_TAC[RH_BOSE_UNIQ_M_LE_SQ] THEN
    MP_TAC(SPEC `a - b:real` REAL_LE_POW_2) THEN
    REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[RH_BOSE_UNIQ_M_LARGE; RH_BOSE_UNIQ_M_POS];
    ASM_SMT_TAC[RH_BOSE_UNIQ_M_LARGE; RH_BOSE_UNIQ_M_POS];
    ASM_SMT_TAC[RH_BOSE_UNIQ_M_LARGE]]);;

let RH_BOSE_UNIQ_M_DOT = prove
 (`!u P:real^2.
        rh_bose_uniq_m (u dot P) <=
        (norm u pow 2 + norm u) * rh_bose_uniq_mom P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_uniq_mom] THEN
  TRANS_TAC REAL_LE_TRANS `rh_bose_uniq_m (norm(u:real^2) * norm(P:real^2))` THEN
  ASM_SMT_TAC[RH_BOSE_UNIQ_M_MONO; REAL_ABS_NORM; NORM_CAUCHY_SCHWARZ_ABS;
    RH_BOSE_UNIQ_M_SCALE]);;

let RH_BOSE_UNIQ_MOM_COORDS = prove
 (`!P:real^2.
        rh_bose_uniq_mom P <= &2 * (rh_bose_uniq_m (P$1) + rh_bose_uniq_m (P$2))`,
  GEN_TAC THEN REWRITE_TAC[rh_bose_uniq_mom] THEN
  TRANS_TAC REAL_LE_TRANS `rh_bose_uniq_m (abs((P:real^2)$1) + abs(P$2))` THEN
  ASM_SMT_TAC[RH_BOSE_UNIQ_M_MONO; NORM_LE_L1; DIMINDEX_2; SUM_2; NORM_POS_LE; RH_BOSE_UNIQ_M_ABS;
    RH_BOSE_UNIQ_M_SUBADD]);;

let RH_BOSE_UNIQ_M_EQ = prove
 (`rh_bose_uniq_m = \y. min (y pow 2) (abs y)`,
  REWRITE_TAC[FUN_EQ_THM; rh_bose_uniq_m]);;

let RH_BOSE_UNIQ_M_CONT = prove
 (`rh_bose_uniq_m real_continuous_on (:real)`,
  REWRITE_TAC[RH_BOSE_UNIQ_M_EQ] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
  SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID] THEN
  MP_TAC(ISPECL [`\x:real. x`; `(:real)`] REAL_CONTINUOUS_ON_ABS) THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_ID; ETA_AX]);;

let RH_BOSE_UNIQ_MOM_CONT = prove
 (`(lift o rh_bose_uniq_mom) continuous_on (:real^2)`,
  MATCH_MP_TAC LIB_PF_CONT_EQ THEN
  EXISTS_TAC `\P:real^2. min (norm P * norm P) (norm P)` THEN
  REWRITE_TAC[rh_bose_uniq_mom; rh_bose_uniq_m; REAL_ABS_NORM; REAL_POW_2] THEN
  ASM_SMT_TAC[LIB_PF_CONT_MIN; RH_BOSE_UNIQ_CONT_NORM; LIB_PF_CONT_MUL]);;

let RH_BOSE_UNIQ_MOM_POS = prove
 (`!P. &0 <= rh_bose_uniq_mom P`,
  REWRITE_TAC[rh_bose_uniq_mom; RH_BOSE_UNIQ_M_POS]);;

(* ------------------------------------------------------------------------- *)
(* The compensated exponentials are O(m).                                    *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_UNIQ_COS_M = prove
 (`!y. abs(&1 - cos y) <= &2 * rh_bose_uniq_m y`,
  GEN_TAC THEN
  ASM_CASES_TAC `abs y <= &1` THENL
   [ASM_SIMP_TAC[RH_BOSE_UNIQ_M_SMALL] THEN
    MP_TAC(SPEC `y / &2` COS_DOUBLE_SIN) THEN
    REWRITE_TAC[REAL_ARITH `&2 * y / &2 = y`] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `sin(y / &2) pow 2 <= (y / &2) pow 2` MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW2_ABS; REAL_POW_LE2; REAL_ABS_SIN_BOUND_LE];
      ASM_SMT_TAC[REAL_LE_POW_2]];
    ASM_SMT_TAC[RH_BOSE_UNIQ_M_LARGE; COS_BOUND]]);;

let RH_BOSE_UNIQ_SIN_M = prove
 (`!y. abs(y - sin y) <= &2 * rh_bose_uniq_m y`,
  GEN_TAC THEN ASM_CASES_TAC `abs y <= &1` THENL
   [ASM_SIMP_TAC[RH_BOSE_UNIQ_M_SMALL] THEN
    MP_TAC(SPEC `y:real` RH_ANGULAR_SIN_TAYLOR) THEN
    SUBGOAL_THEN `abs y pow 5 <= y pow 2 /\ abs y pow 3 <= y pow 2`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW2_ABS; REAL_POW_MONO_INV];
      ALL_TAC] THEN
    MP_TAC(SPEC `y pow 3` REAL_ABS_POS) THEN
    REWRITE_TAC[REAL_ABS_POW] THEN
    MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[RH_BOSE_UNIQ_M_LARGE; SIN_BOUND]]);;

(* ------------------------------------------------------------------------- *)
(* Hat functions: second differences of hinges in one variable.              *)
(* ------------------------------------------------------------------------- *)

let rh_bose_uniq_hat = new_definition
 `rh_bose_uniq_hat (d:real) (j:num) (y:real) =
    (max (y - (&j - &1) * d) (&0) - &2 * max (y - &j * d) (&0) +
     max (y - (&j + &1) * d) (&0)) / d`;;

let RH_BOSE_UNIQ_HAT_ALT = prove
 (`!d j y. &0 < d
           ==> rh_bose_uniq_hat d j y = max (&0) (&1 - abs(y / d - &j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_uniq_hat] THEN
  ABBREV_TAC `t = y / d - &j` THEN
  SUBGOAL_THEN `y - (&j - &1) * d = d * (t + &1) /\ y - &j * d = d * t /\
                y - (&j + &1) * d = d * (t - &1)`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "t" THEN UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_PF_MAX_CMUL; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `!X Y Z. (d * X - &2 * d * Y + d * Z) / d = X - &2 * Y + Z`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC]);;

let RH_BOSE_UNIQ_HAT_POS = prove
 (`!d j y. &0 < d ==> &0 <= rh_bose_uniq_hat d j y`,
  SIMP_TAC[RH_BOSE_UNIQ_HAT_ALT] THEN REAL_ARITH_TAC);;

let RH_BOSE_UNIQ_HAT_ZERO = prove
 (`!d j y. &0 < d /\ d <= abs(y - &j * d) ==> rh_bose_uniq_hat d j y = &0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_BOSE_UNIQ_HAT_ALT] THEN
  SUBGOAL_THEN `y / d - &j = (y - &j * d) / d` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs d = d` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= abs(y - &j * d) / d` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID]; REAL_ARITH_TAC]);;

let RH_BOSE_UNIQ_HAT_NZ = prove
 (`!d j y. &0 < d /\ ~(rh_bose_uniq_hat d j y = &0) ==> abs(y - &j * d) < d`,
  MESON_TAC[RH_BOSE_UNIQ_HAT_ZERO; REAL_NOT_LE]);;

let RH_BOSE_UNIQ_HAT_SUM = prove
 (`!d M y. &0 < d /\ 2 <= M
           ==> sum(2..M) (\j. rh_bose_uniq_hat d j y) =
               (max (y - d) (&0) - max (y - &2 * d) (&0)) / d -
               (max (y - &M * d) (&0) - max (y - (&M + &1) * d) (&0)) / d`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `f = \k. (max (y - (&k - &1) * d) (&0) - max (y - &k * d) (&0)) / d` THEN
  SUBGOAL_THEN `!j. rh_bose_uniq_hat d j y = f j - f (j + 1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[rh_bose_uniq_hat];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUM_DIFFS] THEN ASM_SMT_TAC[]);;

let RH_BOSE_UNIQ_HAT_SUM_LE = prove
 (`!d M y. &0 < d /\ 2 <= M ==> sum(2..M) (\j. rh_bose_uniq_hat d j y) <= &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_BOSE_UNIQ_HAT_SUM] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= &1 /\ &0 <= b ==> a - b <= &1`) THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_DIV]);;

let RH_BOSE_UNIQ_HAT_SUM_EQ = prove
 (`!d M y. &0 < d /\ 2 <= M /\ &2 * d <= y /\ y <= &M * d
           ==> sum(2..M) (\j. rh_bose_uniq_hat d j y) = &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_BOSE_UNIQ_HAT_SUM] THEN
  SUBGOAL_THEN `max (y - d) (&0) - max (y - &2 * d) (&0) = d /\
                max (y - &M * d) (&0) - max (y - (&M + &1) * d) (&0) = &0`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[REAL_DIV_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Interpolation by hats on the half line.                                   *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_UNIQ_HAT_SUM_LE1 = prove
 (`!d M y. &0 < d ==> sum(2..M) (\j. rh_bose_uniq_hat d j y) <= &1`,
  ASM_SMT_TAC[RH_BOSE_UNIQ_HAT_SUM_LE; SUM_TRIV_NUMSEG]);;

let rh_bose_uniq_hsum = new_definition
 `rh_bose_uniq_hsum (ph:real->real) (d:real) (M:num) (y:real) =
    sum(2..M) (\j. ph(&j * d) * rh_bose_uniq_hat d j y)`;;

let RH_BOSE_UNIQ_HSUM_SMALL = prove
 (`!ph d M y. &0 < d /\ y <= d ==> rh_bose_uniq_hsum ph d M y = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_uniq_hsum] THEN
  MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_uniq_hat d j y = &0`
  (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
  MATCH_MP_TAC RH_BOSE_UNIQ_HAT_ZERO THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&2 * d <= &j * d` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RMUL; REAL_OF_NUM_LE; REAL_LT_IMP_LE];
    ASM_REAL_ARITH_TAC]);;

let RH_BOSE_UNIQ_HSUM_BOUND = prove
 (`!ph d M K y.
        &0 < d /\ &0 <= K /\
        (!z. &0 <= z ==> abs(ph z) <= K * rh_bose_uniq_m z)
        ==> abs(rh_bose_uniq_hsum ph d M y) <= &6 * K * rh_bose_uniq_m y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &6 * K * rh_bose_uniq_m y` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; RH_BOSE_UNIQ_M_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `y <= d` THENL
   [ASM_SIMP_TAC[RH_BOSE_UNIQ_HSUM_SMALL; REAL_ABS_0]; ALL_TAC] THEN
  REWRITE_TAC[rh_bose_uniq_hsum] THEN TRANS_TAC REAL_LE_TRANS `sum(2..M) (\j. (&6 * K *
    rh_bose_uniq_m y) * rh_bose_uniq_hat d j y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[REAL_ABS_MUL; RH_BOSE_UNIQ_HAT_POS;
      REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    ASM_CASES_TAC `rh_bose_uniq_hat d j y = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RH_BOSE_UNIQ_HAT_POS] THEN
    TRANS_TAC REAL_LE_TRANS `K * rh_bose_uniq_m(&j * d)` THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS;
      REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `rh_bose_uniq_m(&j * d) <= &6 * rh_bose_uniq_m y` MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `rh_bose_uniq_m(&2 * y)` THEN
      ASM_SMT_TAC[RH_BOSE_UNIQ_M_MONO; RH_BOSE_UNIQ_M_SCALE; RH_BOSE_UNIQ_HAT_NZ];
      DISCH_TAC THEN
      MP_TAC(SPECL [`K:real`; `rh_bose_uniq_m(&j * d)`;
                    `&6 * rh_bose_uniq_m y`] REAL_LE_LMUL) THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC];
    REWRITE_TAC[SUM_LMUL] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RH_BOSE_UNIQ_HAT_SUM_LE1]]);;

let RH_BOSE_UNIQ_HSUM_CLOSE = prove
 (`!ph d M y w.
        &0 < d /\ 2 <= M /\ &2 * d <= y /\ y <= &M * d /\ &0 <= w /\
        (!z. abs(z - y) < d ==> abs(ph z - ph y) <= w)
        ==> abs(rh_bose_uniq_hsum ph d M y - ph y) <= w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(ph:real->real) y = sum(2..M) (\j. ph y * rh_bose_uniq_hat d j y)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUM_LMUL; RH_BOSE_UNIQ_HAT_SUM_EQ; REAL_MUL_RID]; ALL_TAC] THEN
  REWRITE_TAC[rh_bose_uniq_hsum; GSYM SUM_SUB_NUMSEG] THEN
  TRANS_TAC REAL_LE_TRANS `sum(2..M) (\j. w * rh_bose_uniq_hat d j y)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM REAL_SUB_RDISTRIB; REAL_ABS_MUL; RH_BOSE_UNIQ_HAT_POS;
      REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; RH_BOSE_UNIQ_HAT_POS;
      RH_BOSE_UNIQ_HAT_NZ];
    ASM_SIMP_TAC[SUM_LMUL; RH_BOSE_UNIQ_HAT_SUM_EQ; REAL_MUL_RID; REAL_LE_REFL]]);;

let RH_BOSE_UNIQ_HSUM_NEAR = prove
 (`!ps d M K y e.
        &0 < d /\ d <= &1 /\ 2 <= M /\ &0 <= K /\
        (!z. &0 <= z ==> abs(ps z) <= K * rh_bose_uniq_m z) /\
        &0 <= y /\ y <= &M * d /\ &28 * K * d <= e /\
        (!z. abs(z - y) < d ==> abs(ps z - ps y) <= e)
        ==> abs(rh_bose_uniq_hsum ps d M y - ps y) <= e`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `&2 * d <= y` THENL
   [ASM_SMT_TAC[RH_BOSE_UNIQ_HSUM_CLOSE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ps:real->real`; `d:real`; `M:num`; `K:real`; `y:real`]
    RH_BOSE_UNIQ_HSUM_BOUND) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o
    check (free_in `K:real` o concl)) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_bose_uniq_m y <= &4 * d` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `y pow 2` THEN
    REWRITE_TAC[RH_BOSE_UNIQ_M_LE_SQ] THEN
    TRANS_TAC REAL_LE_TRANS `(&2 * d) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `d * d <= &1 * d` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `K * rh_bose_uniq_m y <= K * (&4 * d)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Ridge approximation in the plane by hinge combinations.                   *)
(* ------------------------------------------------------------------------- *)

let rh_bose_uniq_approx = new_definition
 `rh_bose_uniq_approx (ph:real->real) (u:real^2) (n:num) (P:real^2) =
    rh_bose_uniq_hsum ph (inv(&n + &1)) ((n + 1) * (n + 1)) (u dot P) +
    rh_bose_uniq_hsum (\z. ph(--z)) (inv(&n + &1)) ((n + 1) * (n + 1))
                      (--(u dot P))`;;

let RH_BOSE_UNIQ_INV_POS = prove
 (`!n. &0 < inv(&n + &1)`,
  GEN_TAC THEN MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC);;

let RH_BOSE_UNIQ_AGREE_HAT = prove
 (`!L1 L2 d j u.
        rh_bose_uniq_pair L1 L2 /\ &0 < d /\ 2 <= j
        ==> rh_bose_uniq_agree L1 L2 (\P. rh_bose_uniq_hat d j (u dot P))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_EQ THEN
  EXISTS_TAC
   `\P. inv d * ((rh_bose_uniq_hinge u ((&j - &1) * d) P -
                  &2 * rh_bose_uniq_hinge u (&j * d) P) +
                 rh_bose_uniq_hinge u ((&j + &1) * d) P)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_uniq_hat; rh_bose_uniq_hinge; real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_CMUL THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_ADD THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_SUB THEN ASM_SMT_TAC[ETA_AX; RH_BOSE_UNIQ_AGREE_HINGE;
     REAL_LT_MUL; RH_BOSE_UNIQ_AGREE_CMUL];
    ASM_SMT_TAC[ETA_AX; RH_BOSE_UNIQ_AGREE_HINGE; REAL_LT_MUL]]);;

let RH_BOSE_UNIQ_AGREE_APPROX = prove
 (`!L1 L2 ph u n.
        rh_bose_uniq_pair L1 L2
        ==> rh_bose_uniq_agree L1 L2 (rh_bose_uniq_approx ph u n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_EQ THEN
  EXISTS_TAC
   `\P. sum(2..(n + 1) * (n + 1))
          (\j. ph(&j * inv(&n + &1)) *
               rh_bose_uniq_hat (inv(&n + &1)) j ((u:real^2) dot P)) +
        sum(2..(n + 1) * (n + 1))
          (\j. ph(--(&j * inv(&n + &1))) *
               rh_bose_uniq_hat (inv(&n + &1)) j ((--u) dot P))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_uniq_approx; rh_bose_uniq_hsum; DOT_LNEG]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_ADD THEN ASM_SIMP_TAC[RH_BOSE_UNIQ_AGREE_SUM; FINITE_NUMSEG;
    IN_NUMSEG; RH_BOSE_UNIQ_AGREE_CMUL; RH_BOSE_UNIQ_AGREE_HAT; RH_BOSE_UNIQ_INV_POS]);;

let RH_BOSE_UNIQ_APPROX_BOUND = prove
 (`!ph u K n P.
        &0 <= K /\ (!z. abs(ph z) <= K * rh_bose_uniq_m z)
        ==> abs(rh_bose_uniq_approx ph u n P) <=
            &6 * K * rh_bose_uniq_m (u dot P)`,
  ASM_SMT_TAC[rh_bose_uniq_approx; RH_BOSE_UNIQ_INV_POS; RH_BOSE_UNIQ_HSUM_SMALL; REAL_ADD_RID;
    RH_BOSE_UNIQ_HSUM_BOUND; REAL_ADD_LID; RH_BOSE_UNIQ_M_NEG]);;

let RH_BOSE_UNIQ_APPROX_CONV = prove
 (`!ph u K.
        ph real_continuous_on (:real) /\ &0 <= K /\
        (!z. abs(ph z) <= K * rh_bose_uniq_m z)
        ==> !r e. &0 < e
                  ==> ?N. !n P. N <= n /\ norm P <= r
                                ==> abs(rh_bose_uniq_approx ph u n P -
                                        ph(u dot P)) <= e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `R = norm(u:real^2) * abs r + &2` THEN
  MP_TAC(ISPECL [`ph:real->real`; `real_interval[--R,R]`]
    REAL_COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_COMPACT_INTERVAL; REAL_CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[real_uniformly_continuous_on] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta_r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < e / (&28 * K + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < min (min eta_r (&1)) (e / (&28 * K + &1))` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [REAL_ARCH_INV]) THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `R:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `N1 + N2:num` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `d = inv(&n + &1)` THEN
  SUBGOAL_THEN `&0 < d /\ d <= inv(&N1)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_UNIQ_INV_POS; REAL_LE_INV2];
    ALL_TAC] THEN
  SUBGOAL_THEN `d <= &1 /\ d < eta_r /\ &28 * K * d <= e` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `d < e / (&28 * K + &1)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&((n + 1) * (n + 1)) * d = &n + &1` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
    SUBGOAL_THEN `~(&n + &1 = &0)` MP_TAC THENL
     [REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((u:real^2) dot P) <= R - &2` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN TRANS_TAC REAL_LE_TRANS `norm(u:real^2) * norm(P:real^2)` THEN
    REWRITE_TAC[NORM_CAUCHY_SCHWARZ_ABS] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= (b + &2) - &2`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL; NORM_POS_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_uniq_approx] THEN
  ASM_CASES_TAC `&0 <= (u:real^2) dot P` THENL
   [ASM_SMT_TAC[RH_BOSE_UNIQ_HSUM_SMALL; REAL_ADD_RID; RH_BOSE_UNIQ_HSUM_NEAR; LE_MULT2];
    SUBGOAL_THEN
     `rh_bose_uniq_hsum ph d ((n + 1) * (n + 1)) ((u:real^2) dot P) = &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RH_BOSE_UNIQ_HSUM_SMALL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ADD_LID]] THEN
    MP_TAC(ISPECL [`\z. (ph:real->real)(--z)`; `d:real`; `(n + 1) * (n + 1)`;
                   `K:real`; `--((u:real^2) dot P)`; `e:real`]
      RH_BOSE_UNIQ_HSUM_NEAR) THEN
    ASM_SMT_TAC[RH_BOSE_UNIQ_M_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* Agreement is closed under dominated limits; ridge functions agree.        *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_UNIQ_MOM_CMUL = prove
 (`!L K. lib_pf_positive rh_bose_measure_tests L /\
         lib_pf_bdd rh_bose_measure_tests L rh_bose_uniq_mom
         ==> lib_pf_bdd rh_bose_measure_tests L (\x. abs K * rh_bose_uniq_mom x)`,
  ASM_SMT_TAC[LIB_PF_STAR_CMUL; RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_MOM_POS]);;

let RH_BOSE_UNIQ_AGREE_LIMIT = prove
 (`!L1 L2 (f:num->real^2->real) f0 K.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L1 rh_bose_uniq_mom /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom /\
        (!n. rh_bose_uniq_agree L1 L2 (f n)) /\
        (lift o f0) continuous_on (:real^2) /\
        (!n x. abs(f n x) <= K * rh_bose_uniq_mom x) /\
        (!x. abs(f0 x) <= K * rh_bose_uniq_mom x) /\
        (!r e. &0 < e
               ==> ?N. !n x. N <= n /\ norm x <= r
                             ==> abs(f n x - f0 x) <= e)
        ==> rh_bose_uniq_agree L1 L2 f0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_UNIQ_PAIR_POS) THEN
  SUBGOAL_THEN `!x. K * rh_bose_uniq_mom x <= abs K * rh_bose_uniq_mom x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; RH_BOSE_UNIQ_MOM_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(lift o (\x. abs K * rh_bose_uniq_mom x)) continuous_on (:real^2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LIB_PF_CONT_CMUL; RH_BOSE_UNIQ_MOM_CONT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L. lib_pf_positive rh_bose_measure_tests L /\
        lib_pf_bdd rh_bose_measure_tests L rh_bose_uniq_mom /\
        (!n. lib_pf_dom rh_bose_measure_tests L (f n))
        ==> lib_pf_dom rh_bose_measure_tests L f0 /\
            ((\n. lib_pf_ext rh_bose_measure_tests L (f n)) --->
             lib_pf_ext rh_bose_measure_tests L f0) sequentially`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[LIB_PF_DOM_LE; RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_MOM_CMUL];
      MATCH_MP_TAC LIB_PF_EXT_DCT THEN
      EXISTS_TAC `\x. abs K * rh_bose_uniq_mom x` THEN
      ASM_SMT_TAC[RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_MOM_CMUL; lib_pf_dom]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `L1:(real^2->real)->real` th) THEN
    MP_TAC(SPEC `L2:(real^2->real)->real` th)) THEN
  UNDISCH_TAC `!n. rh_bose_uniq_agree L1 L2 ((f:num->real^2->real) n)` THEN
  REWRITE_TAC[rh_bose_uniq_agree] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[REALLIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY]);;

let RH_BOSE_UNIQ_RIDGE_CONT = prove
 (`!ph u. ph real_continuous_on (:real)
          ==> (lift o (\P:real^2. ph(u dot P))) continuous_on (:real^2)`,
  ASM_SMT_TAC[LIB_TRIG_CONTINUOUS_COMPOSE; RH_BOSE_UNIQ_CONT_DOT;
    REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV]);;

let RH_BOSE_UNIQ_AGREE_RIDGE = prove
 (`!L1 L2 ph u K.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L1 rh_bose_uniq_mom /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom /\
        ph real_continuous_on (:real) /\ &0 <= K /\
        (!z. abs(ph z) <= K * rh_bose_uniq_m z)
        ==> rh_bose_uniq_agree L1 L2 (\P. ph(u dot P))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_LIMIT THEN
  MAP_EVERY EXISTS_TAC
   [`rh_bose_uniq_approx ph u`;
    `&6 * K * (norm(u:real^2) pow 2 + norm u)`] THEN
  ASM_SIMP_TAC[RH_BOSE_UNIQ_AGREE_APPROX; RH_BOSE_UNIQ_RIDGE_CONT] THEN
  SUBGOAL_THEN
   `!P:real^2. &6 * K * rh_bose_uniq_m (u dot P) <=
               (&6 * K * (norm(u:real^2) pow 2 + norm u)) * rh_bose_uniq_mom P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL; RH_BOSE_UNIQ_M_DOT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN TRANS_TAC REAL_LE_TRANS `&6 * K * rh_bose_uniq_m ((u:real^2) dot x)` THEN
    ASM_SIMP_TAC[RH_BOSE_UNIQ_APPROX_BOUND];
    ASM_SMT_TAC[];
    MATCH_MP_TAC RH_BOSE_UNIQ_APPROX_CONV THEN EXISTS_TAC `K:real` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Transfer of the second moment from L2 to L1 (Fatou).                      *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_UNIQ_APPROX_POS = prove
 (`!ph u n P. (!z. &0 <= ph z) ==> &0 <= rh_bose_uniq_approx ph u n P`,
  ASM_SMT_TAC[rh_bose_uniq_approx; rh_bose_uniq_hsum; SUM_POS_LE_NUMSEG; REAL_LE_MUL;
    RH_BOSE_UNIQ_HAT_POS; RH_BOSE_UNIQ_INV_POS]);;

let RH_BOSE_UNIQ_M_BOUND1 = prove
 (`!z. abs(rh_bose_uniq_m z) <= &1 * rh_bose_uniq_m z`,
  REWRITE_TAC[REAL_MUL_LID] THEN
  MESON_TAC[RH_BOSE_UNIQ_M_POS; REAL_ARITH `&0 <= x ==> abs x <= x`]);;

let RH_BOSE_UNIQ_FATOU_COORD = prove
 (`!L1 L2 i.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom /\
        1 <= i /\ i <= 2
        ==> lib_pf_bdd rh_bose_measure_tests L1
              (\P. rh_bose_uniq_m (basis i dot P))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_UNIQ_PAIR_POS) THEN
  MP_TAC(ISPECL [`rh_bose_measure_tests`; `L2:(real^2->real)->real`;
                 `&12`; `rh_bose_uniq_mom`] LIB_PF_STAR_CMUL) THEN
  ASM_SIMP_TAC[RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_MOM_POS] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN STRIP_TAC THEN
  SUBGOAL_THEN `!P:real^2. &6 * &1 * rh_bose_uniq_m (basis i dot P) <=
                           &12 * rh_bose_uniq_mom P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_UNIQ_M_DOT; NORM_BASIS; DIMINDEX_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rh_bose_measure_tests`; `L1:(real^2->real)->real`;
    `rh_bose_uniq_approx rh_bose_uniq_m (basis i)`;
    `\P:real^2. rh_bose_uniq_m (basis i dot P)`;
    `lib_pf_star rh_bose_measure_tests L2 (\x. &12 * rh_bose_uniq_mom x)`]
   LIB_PF_STAR_FATOU) THEN
  ASM_SIMP_TAC[RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_APPROX_POS; RH_BOSE_UNIQ_M_POS] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `!n. rh_bose_uniq_agree L1 L2 (rh_bose_uniq_approx rh_bose_uniq_m (basis i) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_APPROX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n x. &0 <= rh_bose_uniq_approx rh_bose_uniq_m (basis i) n x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_UNIQ_APPROX_POS; RH_BOSE_UNIQ_M_POS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_uniq_agree; lib_pf_dom; LIB_PF_BDD_MONO; RH_BOSE_UNIQ_SPACE];
    GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
      check (can (find_term ((=) `rh_bose_uniq_agree L1 L2`)) o concl)) THEN
    REWRITE_TAC[rh_bose_uniq_agree] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rh_bose_measure_tests`; `L1:(real^2->real)->real`;
                   `rh_bose_uniq_approx rh_bose_uniq_m (basis i) n`]
      LIB_PF_EXT_NONNEG) THEN
    MP_TAC(ISPECL [`rh_bose_measure_tests`; `L2:(real^2->real)->real`;
                   `rh_bose_uniq_approx rh_bose_uniq_m (basis i) n`]
      LIB_PF_EXT_NONNEG) THEN
    ASM_REWRITE_TAC[RH_BOSE_UNIQ_SPACE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[LIB_PF_EXT_NONNEG; RH_BOSE_UNIQ_SPACE] THEN
    TRANS_TAC REAL_LE_TRANS `lib_pf_star rh_bose_measure_tests L2 (\x. &12 * rh_bose_uniq_mom x)`
      THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[REAL_LE_REFL]] THEN
    MATCH_MP_TAC LIB_PF_STAR_MONO_LE THEN
    ASM_REWRITE_TAC[RH_BOSE_UNIQ_SPACE] THEN X_GEN_TAC `P:real^2` THEN
    MP_TAC(ISPECL [`rh_bose_uniq_m`; `basis i:real^2`; `&1`; `n:num`; `P:real^2`]
      RH_BOSE_UNIQ_APPROX_BOUND) THEN
    ASM_SMT_TAC[RH_BOSE_UNIQ_M_BOUND1];
    MP_TAC(ISPECL [`rh_bose_uniq_m`; `basis i:real^2`; `&1`]
      RH_BOSE_UNIQ_APPROX_CONV) THEN
    REWRITE_TAC[RH_BOSE_UNIQ_M_CONT; REAL_POS; RH_BOSE_UNIQ_M_BOUND1]]);;

let RH_BOSE_UNIQ_FATOU_TRANSFER = prove
 (`!L1 L2.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom
        ==> lib_pf_bdd rh_bose_measure_tests L1 rh_bose_uniq_mom`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_UNIQ_PAIR_POS) THEN
  MP_TAC(SPECL [`L1:(real^2->real)->real`; `L2:(real^2->real)->real`; `1`]
    RH_BOSE_UNIQ_FATOU_COORD) THEN
  MP_TAC(SPECL [`L1:(real^2->real)->real`; `L2:(real^2->real)->real`; `2`]
    RH_BOSE_UNIQ_FATOU_COORD) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_bose_measure_tests`; `L1:(real^2->real)->real`; `&2`;
                 `\P:real^2. rh_bose_uniq_m (basis 1 dot P) +
                             rh_bose_uniq_m (basis 2 dot P)`]
    LIB_PF_STAR_CMUL) THEN
  ASM_SIMP_TAC[RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_M_POS; REAL_LE_ADD; LIB_PF_STAR_SUBADD;
    RH_BOSE_UNIQ_RIDGE_CONT; RH_BOSE_UNIQ_M_CONT] THEN
  ASM_SMT_TAC[LIB_PF_BDD_MONO; RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_MOM_POS; DOT_BASIS; DIMINDEX_2;
    RH_BOSE_UNIQ_MOM_COORDS]);;

(* ------------------------------------------------------------------------- *)
(* Compensated exponentials agree; so do weighted characters.                *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_UNIQ_AGREE_COS = prove
 (`!L1 L2 u.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L1 rh_bose_uniq_mom /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom
        ==> rh_bose_uniq_agree L1 L2 (\P. &1 - cos(u dot P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L1:(real^2->real)->real`; `L2:(real^2->real)->real`;
                 `\y. &1 - cos y`; `u:real^2`; `&2`] RH_BOSE_UNIQ_AGREE_RIDGE) THEN
  ASM_SMT_TAC[RH_BOSE_UNIQ_COS_M; REAL_CONTINUOUS_ON_SUB; REAL_CONTINUOUS_ON_CONST;
    REAL_CONTINUOUS_ON_COS]);;

let RH_BOSE_UNIQ_AGREE_SIN = prove
 (`!L1 L2 u.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L1 rh_bose_uniq_mom /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom
        ==> rh_bose_uniq_agree L1 L2 (\P. u dot P - sin(u dot P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L1:(real^2->real)->real`; `L2:(real^2->real)->real`;
                 `\y. y - sin y`; `u:real^2`; `&2`] RH_BOSE_UNIQ_AGREE_RIDGE) THEN
  ASM_SMT_TAC[RH_BOSE_UNIQ_SIN_M; REAL_CONTINUOUS_ON_SUB; REAL_CONTINUOUS_ON_ID;
    REAL_CONTINUOUS_ON_SIN]);;

let rh_bose_uniq_w = new_definition
 `rh_bose_uniq_w (s:real^2) (P:real^2) = &2 * (&1 - cos(s dot P))`;;

let RH_BOSE_UNIQ_W_POS = prove
 (`!s P. &0 <= rh_bose_uniq_w s P`,
  ASM_SMT_TAC[rh_bose_uniq_w; COS_BOUND]);;

let RH_BOSE_UNIQ_W_MOM = prove
 (`!s P. rh_bose_uniq_w s P <=
         (&4 * (norm(s:real^2) pow 2 + norm s)) * rh_bose_uniq_mom P`,
  ASM_SMT_TAC[rh_bose_uniq_w; RH_BOSE_UNIQ_COS_M; RH_BOSE_UNIQ_M_DOT]);;

let RH_BOSE_UNIQ_W_CONT = prove
 (`!s. (lift o rh_bose_uniq_w s) continuous_on (:real^2)`,
  GEN_TAC THEN MATCH_MP_TAC LIB_PF_CONT_EQ THEN
  EXISTS_TAC `\P:real^2. &2 * (&1 - cos(s dot P))` THEN
  REWRITE_TAC[rh_bose_uniq_w] THEN
  MP_TAC(ISPECL [`\y. &2 * (&1 - cos y)`; `s:real^2`]
    RH_BOSE_UNIQ_RIDGE_CONT) THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_SUB; REAL_CONTINUOUS_ON_CONST;
    REAL_CONTINUOUS_ON_COS]);;

let RH_BOSE_UNIQ_W_BDD = prove
 (`!L s c. lib_pf_positive rh_bose_measure_tests L /\
           lib_pf_bdd rh_bose_measure_tests L rh_bose_uniq_mom /\ &0 <= c
           ==> lib_pf_bdd rh_bose_measure_tests L (\P. c * rh_bose_uniq_w s P)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIB_PF_BDD_MONO THEN
  EXISTS_TAC `\P. abs(c * &4 * (norm(s:real^2) pow 2 + norm s)) *
                  rh_bose_uniq_mom P` THEN
  ASM_SIMP_TAC[RH_BOSE_UNIQ_MOM_CMUL; RH_BOSE_UNIQ_SPACE] THEN
  SUBGOAL_THEN `abs(c * &4 * (norm(s:real^2) pow 2 + norm s)) =
                c * &4 * (norm s pow 2 + norm s)` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL; RH_BOSE_UNIQ_W_POS; REAL_MUL_ASSOC; REAL_LE_LMUL; RH_BOSE_UNIQ_W_MOM]);;

let RH_BOSE_UNIQ_AGREE_WCOS = prove
 (`!L1 L2 s v.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L1 rh_bose_uniq_mom /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom
        ==> rh_bose_uniq_agree L1 L2 (\P. rh_bose_uniq_w s P * cos(v dot P))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_EQ THEN
  EXISTS_TAC `\P. ((&1 - cos(((v:real^2) + s) dot P)) +
                   (&1 - cos((v - s) dot P))) - &2 * (&1 - cos(v dot P))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_uniq_w; DOT_LADD; DOT_LSUB; COS_ADD; COS_SUB] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[RH_BOSE_UNIQ_AGREE_SUB; RH_BOSE_UNIQ_AGREE_ADD;
                 RH_BOSE_UNIQ_AGREE_CMUL; RH_BOSE_UNIQ_AGREE_COS]]);;

let RH_BOSE_UNIQ_AGREE_WSIN = prove
 (`!L1 L2 s v.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L1 rh_bose_uniq_mom /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom
        ==> rh_bose_uniq_agree L1 L2 (\P. rh_bose_uniq_w s P * sin(v dot P))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_EQ THEN
  EXISTS_TAC `\P. ((((v:real^2) + s) dot P - sin((v + s) dot P)) +
                   ((v - s) dot P - sin((v - s) dot P))) -
                  &2 * (v dot P - sin(v dot P))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_uniq_w; DOT_LADD; DOT_LSUB; SIN_ADD; SIN_SUB] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[RH_BOSE_UNIQ_AGREE_SUB; RH_BOSE_UNIQ_AGREE_ADD;
                 RH_BOSE_UNIQ_AGREE_CMUL; RH_BOSE_UNIQ_AGREE_SIN]]);;

let RH_BOSE_UNIQ_AGREE_TRIG = prove
 (`!L1 L2.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L1 rh_bose_uniq_mom /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom
        ==> !f. lib_trig f
                ==> !s. rh_bose_uniq_agree L1 L2 (\P. rh_bose_uniq_w s P * f P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC lib_trig_INDUCT THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_UNIQ_AGREE_WCOS];
    ASM_SIMP_TAC[RH_BOSE_UNIQ_AGREE_WSIN];
    ASM_SIMP_TAC[REAL_ADD_LDISTRIB; RH_BOSE_UNIQ_AGREE_ADD];
    REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[REAL_ARITH `w * c * f = c * w * f`] THEN
    MATCH_MP_TAC RH_BOSE_UNIQ_AGREE_CMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fourier uniqueness for the weighted functionals.                          *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_UNIQ_W_BDD1 = prove
 (`!L s. lib_pf_positive rh_bose_measure_tests L /\
         lib_pf_bdd rh_bose_measure_tests L rh_bose_uniq_mom
         ==> lib_pf_bdd rh_bose_measure_tests L (rh_bose_uniq_w s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIB_PF_BDD_MONO THEN
  ASM_SMT_TAC[RH_BOSE_UNIQ_W_BDD; RH_BOSE_UNIQ_SPACE; REAL_MUL_LID; RH_BOSE_UNIQ_W_POS]);;

let RH_BOSE_UNIQ_FOURIER_EST = prove
 (`!L s g Tp B e r.
        lib_pf_positive rh_bose_measure_tests L /\
        lib_pf_bdd rh_bose_measure_tests L rh_bose_uniq_mom /\
        g IN rh_bose_measure_tests /\ lib_trig Tp /\ &0 < e /\ e <= &1 /\
        (!x. abs(g x) <= B) /\
        (!x. norm x <= r ==> abs(Tp x - g x) <= e) /\
        (!x. abs(Tp x) <= B + e) /\
        (!f. (!x. &0 <= f x /\ f x <= (&2 * B + &1) * rh_bose_uniq_w s x) /\
             (!x. norm x <= r ==> f x = &0)
             ==> lib_pf_bdd rh_bose_measure_tests L f /\
                 lib_pf_star rh_bose_measure_tests L f <= e)
        ==> abs(L (\P. rh_bose_uniq_w s P * g P) -
                lib_pf_ext rh_bose_measure_tests L
                  (\P. rh_bose_uniq_w s P * Tp P)) <=
            e * (lib_pf_star rh_bose_measure_tests L (rh_bose_uniq_w s) + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\P. rh_bose_uniq_w s P * g P) IN rh_bose_measure_tests`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIB_PF_SPACE_SUBORD THEN EXISTS_TAC `g:real^2->real` THEN
    ASM_SIMP_TAC[RH_BOSE_UNIQ_SPACE; REAL_MUL_RZERO; LIB_PF_CONT_MUL; ETA_AX; RH_BOSE_UNIQ_W_CONT;
      LIB_PF_SPACE_CONTINUOUS];
    ALL_TAC] THEN
  SUBGOAL_THEN `lib_pf_dom rh_bose_measure_tests L (\P. rh_bose_uniq_w s P * Tp P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIB_PF_DOM_LE THEN
    EXISTS_TAC `\P. (B + &1) * rh_bose_uniq_w s P` THEN
    ASM_SIMP_TAC[RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_W_BDD;
                 REAL_ARITH `&0 <= B ==> &0 <= B + &1`; LIB_PF_CONT_MUL; ETA_AX;
                   RH_BOSE_UNIQ_W_CONT; LIB_TRIG_CONTINUOUS] THEN
    X_GEN_TAC `x:real^2` THEN SIMP_TAC[REAL_ABS_MUL; RH_BOSE_UNIQ_W_POS;
      REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; RH_BOSE_UNIQ_W_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `lib_pf_dom rh_bose_measure_tests L (\P. rh_bose_uniq_w s P * g P)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LIB_PF_DOM_TEST; RH_BOSE_UNIQ_SPACE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_bose_measure_tests`; `L:(real^2->real)->real`;
                 `\P. rh_bose_uniq_w s P * (g:real^2->real) P`]
    LIB_PF_EXT_TEST) THEN
  ASM_REWRITE_TAC[RH_BOSE_UNIQ_SPACE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM LIB_PF_EXT_SUB; RH_BOSE_UNIQ_SPACE] THEN
  MP_TAC(ISPECL [`rh_bose_measure_tests`; `L:(real^2->real)->real`;
                 `\P. rh_bose_uniq_w s P * (g:real^2->real) P -
                      rh_bose_uniq_w s P * Tp P`] LIB_PF_EXT_ABS) THEN
  ASM_SIMP_TAC[RH_BOSE_UNIQ_SPACE; LIB_PF_DOM_SUB] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  ABBREV_TAC
   `tl = \x:real^2. if norm x <= r then &0
                    else (&2 * B + &1) * rh_bose_uniq_w s x` THEN
  SUBGOAL_THEN
   `lib_pf_bdd rh_bose_measure_tests L tl /\
    lib_pf_star rh_bose_measure_tests L tl <= e`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; RH_BOSE_UNIQ_W_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_bose_measure_tests`; `L:(real^2->real)->real`;
                 `\P. e * rh_bose_uniq_w s P`; `tl:real^2->real`]
    LIB_PF_STAR_SUBADD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_W_BDD; REAL_LT_IMP_LE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIB_PF_CONT_CMUL THEN REWRITE_TAC[ETA_AX; RH_BOSE_UNIQ_W_CONT];
      X_GEN_TAC `x:real^2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; RH_BOSE_UNIQ_W_POS];
        EXPAND_TAC "tl" THEN ASM_SMT_TAC[REAL_LE_MUL; RH_BOSE_UNIQ_W_POS]]];
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[])] THEN
  MP_TAC(ISPECL [`rh_bose_measure_tests`; `L:(real^2->real)->real`; `e:real`;
                 `rh_bose_uniq_w s`] LIB_PF_STAR_CMUL) THEN
  ASM_SIMP_TAC[RH_BOSE_UNIQ_SPACE; REAL_LT_IMP_LE; RH_BOSE_UNIQ_W_POS;
               RH_BOSE_UNIQ_W_BDD1] THEN
  DISCH_THEN(fun th -> SUBST_ALL_TAC(last(CONJUNCTS th))) THEN
  TRANS_TAC REAL_LE_TRANS `lib_pf_star rh_bose_measure_tests L (\x. e * rh_bose_uniq_w s x + tl x)`
    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LIB_PF_STAR_MONO_LE THEN ASM_REWRITE_TAC[RH_BOSE_UNIQ_SPACE] THEN
    X_GEN_TAC `x:real^2` THEN SIMP_TAC[REAL_ABS_POS; GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL;
      RH_BOSE_UNIQ_W_POS; REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    EXPAND_TAC "tl" THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[REAL_ADD_RID; REAL_LE_LMUL; RH_BOSE_UNIQ_W_POS];
      MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ b <= c ==> b <= a + c`) THEN
      ASM_SMT_TAC[REAL_LE_MUL; RH_BOSE_UNIQ_W_POS; REAL_LE_LMUL]];
    ASM_REAL_ARITH_TAC]);;

let RH_BOSE_UNIQ_FOURIER = prove
 (`!L1 L2 s g.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L1 rh_bose_uniq_mom /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom /\
        g IN rh_bose_measure_tests
        ==> L1 (\P. rh_bose_uniq_w s P * g P) = L2 (\P. rh_bose_uniq_w s P * g P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_UNIQ_PAIR_POS) THEN
  MP_TAC(ISPECL [`rh_bose_measure_tests`; `g:real^2->real`]
    LIB_PF_SPACE_BOUNDED) THEN
  ASM_REWRITE_TAC[RH_BOSE_UNIQ_SPACE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `C = lib_pf_star rh_bose_measure_tests L1 (rh_bose_uniq_w s) +
        lib_pf_star rh_bose_measure_tests L2 (rh_bose_uniq_w s) + &2` THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [ASM_SMT_TAC[LIB_PF_STAR_NONNEG; RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_W_BDD1; RH_BOSE_UNIQ_W_POS];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  MATCH_MP_TAC(REAL_ARITH `abs x <= &0 ==> x = &0`) THEN
  MATCH_MP_TAC LIB_PF_LE_EPS_MUL THEN EXISTS_TAC `C:real` THEN
  ASM_REWRITE_TAC[REAL_ADD_LID] THEN X_GEN_TAC `e0:real` THEN DISCH_TAC THEN
  ABBREV_TAC `e = min e0 (&1)` THEN
  SUBGOAL_THEN `&0 < e /\ e <= &1 /\ e <= e0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(lift o (\x. (&2 * B + &1) * rh_bose_uniq_w s x)) continuous_on (:real^2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIB_PF_CONT_CMUL THEN REWRITE_TAC[ETA_AX; RH_BOSE_UNIQ_W_CONT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= (&2 * B + &1) * rh_bose_uniq_w s x` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; RH_BOSE_UNIQ_W_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_bose_measure_tests`; `L1:(real^2->real)->real`;
                 `\x. (&2 * B + &1) * rh_bose_uniq_w s x`; `e:real`]
    LIB_PF_STAR_TIGHT) THEN
  ASM_SIMP_TAC[RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_W_BDD;
               REAL_ARITH `&0 < B ==> &0 <= &2 * B + &1`] THEN
  DISCH_THEN(X_CHOOSE_TAC `r1:real`) THEN
  MP_TAC(ISPECL [`rh_bose_measure_tests`; `L2:(real^2->real)->real`;
                 `\x. (&2 * B + &1) * rh_bose_uniq_w s x`; `e:real`]
    LIB_PF_STAR_TIGHT) THEN
  ASM_SIMP_TAC[RH_BOSE_UNIQ_SPACE; RH_BOSE_UNIQ_W_BDD;
               REAL_ARITH `&0 < B ==> &0 <= &2 * B + &1`] THEN
  DISCH_THEN(X_CHOOSE_TAC `r2:real`) THEN
  ABBREV_TAC `R = abs r1 + abs r2` THEN
  MP_TAC(ISPECL [`g:real^2->real`; `cball(vec 0:real^2,R)`; `B:real`; `e:real`]
    LIB_TRIG_APPROX) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[COMPACT_CBALL; CONTINUOUS_ON_SUBSET; LIB_PF_SPACE_CONTINUOUS;
     RH_BOSE_UNIQ_SPACE];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CBALL_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `Tp:real^2->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`L1:(real^2->real)->real`; `s:real^2`; `g:real^2->real`;
                 `Tp:real^2->real`; `B:real`; `e:real`; `R:real`]
    RH_BOSE_UNIQ_FOURIER_EST) THEN
  MP_TAC(ISPECL [`L2:(real^2->real)->real`; `s:real^2`; `g:real^2->real`;
                 `Tp:real^2->real`; `B:real`; `e:real`; `R:real`]
    RH_BOSE_UNIQ_FOURIER_EST) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_UNIQ_AGREE_TRIG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Tp:real^2->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `s:real^2`) THEN
  REWRITE_TAC[rh_bose_uniq_agree] THEN STRIP_TAC THEN
  SUBGOAL_THEN `e * C <= e0 * C` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Covering the punctured plane by two weights; the abstract uniqueness.     *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_UNIQ_PI_GT1 = prove
 (`&1 < &2 * pi`,
  MP_TAC PI_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let RH_BOSE_UNIQ_COS_EQ_1 = prove
 (`!y. abs y < &2 * pi /\ cos y = &1 ==> y = &0`,
  GEN_TAC THEN REWRITE_TAC[COS_ONE_2PI] THEN
  SUBGOAL_THEN `!n. abs(&n * &2 * pi) < &2 * pi ==> n = 0` ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM REAL_MUL_LID] THEN
    SIMP_TAC[REAL_LT_RMUL_EQ; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH; PI_POS] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_BOSE_UNIQ_W_SUM_POS = prove
 (`!c P:real^2.
        &0 < c /\ c * norm P < &2 * pi /\ ~(P = vec 0)
        ==> &0 < rh_bose_uniq_w (c % basis 1) P + rh_bose_uniq_w (c % basis 2) P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 2 /\ rh_bose_uniq_w (c % basis i) P = &0
                    ==> (P:real^2)$i = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `c * (P:real^2)$i = &0` MP_TAC THENL
     [MATCH_MP_TAC RH_BOSE_UNIQ_COS_EQ_1 THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_ABS_MUL] THEN
        TRANS_TAC REAL_LET_TRANS `c * norm(P:real^2)` THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < c ==> abs c = c`; REAL_LE_LMUL; REAL_LT_IMP_LE;
          COMPONENT_LE_NORM];
        ASM_SMT_TAC[rh_bose_uniq_w; DOT_LMUL; DOT_BASIS; DIMINDEX_2]];
      ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c % basis 1:real^2`; `P:real^2`] RH_BOSE_UNIQ_W_POS) THEN
  MP_TAC(SPECL [`c % basis 2:real^2`; `P:real^2`] RH_BOSE_UNIQ_W_POS) THEN
  REWRITE_TAC[REAL_LE_LT] THEN
  ASM_CASES_TAC `rh_bose_uniq_w (c % basis 1) P = &0` THEN
  ASM_CASES_TAC `rh_bose_uniq_w (c % basis 2) P = &0` THEN
  ASM_SIMP_TAC[rh_bose_uniq_w; DOT_LMUL] THEN TRY REAL_ARITH_TAC THEN
  UNDISCH_TAC `~(P:real^2 = vec 0)` THEN
  ASM_SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VEC_COMPONENT; ARITH]);;

let RH_BOSE_UNIQ_MASTER = prove
 (`!L1 L2.
        rh_bose_uniq_pair L1 L2 /\
        lib_pf_bdd rh_bose_measure_tests L2 rh_bose_uniq_mom
        ==> !g. g IN rh_bose_measure_tests ==> L1 g = L2 g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lib_pf_bdd rh_bose_measure_tests L1 rh_bose_uniq_mom`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_UNIQ_FATOU_TRANSFER];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_UNIQ_PAIR_POS) THEN
  X_GEN_TAC `g:real^2->real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[RH_BOSE_UNIQ_IN_TESTS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `c = inv(abs b + &1)` THEN
  SUBGOAL_THEN `&0 < c /\ c * abs b < &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV; REAL_MUL_SYM; real_div; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = \P:real^2. rh_bose_uniq_w (c % basis 1) P + rh_bose_uniq_w (c % basis 2) P` THEN
  SUBGOAL_THEN `!P:real^2. a <= norm P /\ norm P <= b ==> &0 < W P`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "W" THEN
    MATCH_MP_TAC RH_BOSE_UNIQ_W_SUM_POS THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LET_TRANS `&1` THEN
      REWRITE_TAC[RH_BOSE_UNIQ_PI_GT1] THEN
      TRANS_TAC REAL_LE_TRANS `c * abs b` THEN
      ASM_SMT_TAC[REAL_LE_LMUL];
      ASM_SMT_TAC[NORM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(lift o (W:real^2->real)) continuous_on (:real^2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LIB_PF_CONT_ADD; RH_BOSE_UNIQ_W_CONT];
    ALL_TAC] THEN
  ABBREV_TAC `u = \P:real^2. g P / W P` THEN
  SUBGOAL_THEN `!P:real^2. ~(a <= norm P /\ norm P <= b) ==> u P = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:real^2->real) IN rh_bose_measure_tests` ASSUME_TAC THENL
   [REWRITE_TAC[RH_BOSE_UNIQ_IN_TESTS] THEN CONJ_TAC THENL
     [ALL_TAC; MAP_EVERY EXISTS_TAC [`a:real`; `b:real`] THEN ASM_REWRITE_TAC[]] THEN
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV] THEN
    X_GEN_TAC `x:real^2` THEN
    ASM_CASES_TAC `a <= norm(x:real^2) /\ norm x <= b` THENL
     [ASM_SMT_TAC[REAL_CONTINUOUS_CONTINUOUS1; REAL_CONTINUOUS_DIV_AT;
       CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV];
      MATCH_MP_TAC CONTINUOUS_TRANSFORM_AT THEN
      EXISTS_TAC `\y:real^2. vec 0:real^1` THEN
      EXISTS_TAC `if norm(x:real^2) < a then a - norm x else norm x - b` THEN
      REWRITE_TAC[CONTINUOUS_CONST] THEN CONJ_TAC THENL
       [COND_CASES_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM; GSYM LIFT_NUM; LIFT_EQ] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN
      UNDISCH_TAC `~(a <= norm(x:real^2) /\ norm x <= b)` THEN
      CONV_TAC NORM_ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:real^2. g P = rh_bose_uniq_w (c % basis 1) P * u P +
                     rh_bose_uniq_w (c % basis 2) P * u P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:real^2` THEN REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN
    ASM_CASES_TAC `a <= norm(P:real^2) /\ norm P <= b` THENL
     [SUBGOAL_THEN `&0 < (W:real^2->real) P` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "u" THEN EXPAND_TAC "W" THEN
      CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REAL_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. (\P:real^2. rh_bose_uniq_w s P * u P) IN rh_bose_measure_tests`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LIB_PF_SPACE_SUBORD; LIB_PF_CONT_MUL; RH_BOSE_UNIQ_W_CONT; LIB_PF_SPACE_CONTINUOUS;
      RH_BOSE_UNIQ_SPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L. lib_pf_positive rh_bose_measure_tests L
        ==> L g = L (\P:real^2. rh_bose_uniq_w (c % basis 1) P * u P) +
                  L (\P:real^2. rh_bose_uniq_w (c % basis 2) P * u P)`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [ASM_SMT_TAC[LIB_PF_POS_ADD; LIB_PF_POS_EQ];
    ALL_TAC] THEN
  BINOP_TAC THEN MATCH_MP_TAC RH_BOSE_UNIQ_FOURIER THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Bose integral is a positive linear functional on tests satisfying the *)
(* hinge sandwich and integrating the moment weight.                         *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_UNIQ_BOSE_CMUL = prove
 (`!t c f. rh_bose_integrable t f
           ==> rh_bose_integrable t (\P. c * f P) /\
               rh_bose_integral t (\P. c * f P) = c * rh_bose_integral t f`,
  SIMP_TAC[RH_BOSE_INSERTION_EXT_INTEGRABLE_CMUL; RH_BOSE_INSERTION_EXT_INTEGRAL_CMUL]);;

let RH_BOSE_UNIQ_BOSE_MONO = prove
 (`!t f g. rh_bose_integrable t f /\ rh_bose_integrable t g /\
           (!x. f x <= g x)
           ==> rh_bose_integral t f <= rh_bose_integral t g`,
  MATCH_ACCEPT_TAC RH_BOSE_INSERTION_EXT_INTEGRAL_MONO);;

let RH_BOSE_UNIQ_BOSE_ZERO = prove
 (`!t. rh_bose_integrable t (\P. &0) /\ rh_bose_integral t (\P. &0) = &0`,
  MATCH_ACCEPT_TAC RH_BOSE_INSERTION_EXT_INTEGRABLE_ZERO);;

let RH_BOSE_UNIQ_BOSE_POS = prove
 (`!t f. rh_bose_integrable t f /\ (!x. &0 <= f x)
         ==> &0 <= rh_bose_integral t f`,
  ASM_SMT_TAC[RH_BOSE_UNIQ_BOSE_MONO; RH_BOSE_UNIQ_BOSE_ZERO]);;

let RH_BOSE_UNIQ_BOSE_TEST = prove
 (`!t g. g IN rh_bose_measure_tests ==> rh_bose_integrable t g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_INTEGRABLE_BOSE_OF_LE THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[RH_BOSE_UNIQ_IN_TESTS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `a:real` THEN ASM_SMT_TAC[];
    MP_TAC(ISPECL [`rh_bose_measure_tests`; `g:real^2->real`]
      LIB_PF_SPACE_BOUNDED) THEN
    ASM_REWRITE_TAC[RH_BOSE_UNIQ_SPACE] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `B:real` THEN X_GEN_TAC `P:real^2` THEN
    TRANS_TAC REAL_LE_TRANS `B:real` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; NORM_POS_LE]]);;

let RH_BOSE_UNIQ_BOSE_POSITIVE = prove
 (`!t. lib_pf_positive rh_bose_measure_tests (rh_bose_integral t)`,
  ASM_SIMP_TAC[lib_pf_positive; RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD; RH_BOSE_UNIQ_BOSE_TEST;
    RH_BOSE_UNIQ_BOSE_CMUL; RH_BOSE_UNIQ_BOSE_POS]);;

let RH_BOSE_UNIQ_BOSE_HINGE = prove
 (`!t (v:real^2) a.
        &0 < t /\ &0 < a
        ==> (!g. g IN rh_bose_measure_tests /\
                 (!x. &0 <= g x /\ g x <= max (v dot x - a) (&0))
                 ==> rh_bose_integral t g <=
                     rh_bose_integral t (\P. max (v dot P - a) (&0))) /\
            (!e. &0 < e
                 ==> ?g. g IN rh_bose_measure_tests /\
                         (!x. &0 <= g x /\ g x <= max (v dot x - a) (&0)) /\
                         rh_bose_integral t (\P. max (v dot P - a) (&0)) - e <=
                         rh_bose_integral t g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_UNIQ_BOSE_MONO; RH_BOSE_UNIQ_BOSE_TEST; RH_BOSE_MEASURE_INTEGRABLE_HINGE];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `v:real^2 = vec 0` THENL
   [EXISTS_TAC `\x:real^2. &0` THEN
    ASM_SIMP_TAC[LIB_PF_SPACE_ZERO; RH_BOSE_UNIQ_SPACE; DOT_LZERO;
                 REAL_ARITH `&0 < a ==> max (&0 - a) (&0) = &0`; REAL_LE_REFL;
                 RH_BOSE_UNIQ_BOSE_ZERO] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `gs = \n:num. \P:real^2. max (v dot P - a) (&0) *
                            max (&0) (min (&1) ((&n + &1) - norm P))` THEN
  SUBGOAL_THEN `!n:num. (gs:num->real^2->real) n IN rh_bose_measure_tests`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "gs" THEN REWRITE_TAC[RH_BOSE_UNIQ_IN_TESTS] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LIB_PF_CONT_MUL THEN
      SIMP_TAC[LIB_PF_CONT_MAX; LIB_PF_CONT_MIN; LIB_PF_CONT_SUB; LIB_PF_CONT_CONST;
               RH_BOSE_UNIQ_CONT_DOT; RH_BOSE_UNIQ_CONT_NORM];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`a / norm(v:real^2)`; `&n + &1`] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; NORM_POS_LT] THEN X_GEN_TAC `P:real^2` THEN
    REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LE] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `max ((v:real^2) dot P - a) (&0) = &0`
      (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
      ASM_SMT_TAC[REAL_LT_RDIV_EQ; NORM_CAUCHY_SCHWARZ_ABS; NORM_POS_LT];
      SUBGOAL_THEN `max (&0) (min (&1) ((&n + &1) - norm(P:real^2))) = &0`
      (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. &0 <= (gs:num->real^2->real) n x /\ gs n x <= max (v dot x - a) (&0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "gs" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n:num p:real^2. lift(rh_bose_measure_density t p * (gs:num->real^2->real) n p)`;
    `\p:real^2. lift(rh_bose_measure_density t p * max (v dot p - a) (&0))`;
    `\p:real^2. lift(rh_bose_measure_density t p * max (v dot p - a) (&0))`;
    `(:real^2)`] DOMINATED_CONVERGENCE) THEN
  SUBGOAL_THEN
   `(\p:real^2. lift(rh_bose_measure_density t p * max (v dot p - a) (&0)))
    absolutely_integrable_on (:real^2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t:real`; `v:real^2`; `a:real`]
      RH_BOSE_MEASURE_INTEGRABLE_HINGE) THEN
    ASM_SIMP_TAC[RH_BOSE_MEASURE_BOSE_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:num. (\p:real^2. lift(rh_bose_measure_density t p * (gs:num->real^2->real) n p))
        absolutely_integrable_on (:real^2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_UNIQ_BOSE_TEST; RH_BOSE_MEASURE_BOSE_DEF];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; IN_UNIV] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN SIMP_TAC[NORM_LIFT; LIFT_DROP; REAL_ABS_MUL; RH_BOSE_PROJ_DENSITY_NONNEG;
        REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; RH_BOSE_PROJ_DENSITY_NONNEG];
      X_GEN_TAC `x:real^2` THEN MATCH_MP_TAC LIM_EVENTUALLY THEN
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      MP_TAC(SPEC `norm(x:real^2)` REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN EXPAND_TAC "gs" THEN
      REWRITE_TAC[LIFT_EQ] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `max (&0) (min (&1) ((&n + &1) - norm(x:real^2))) = &1`
      (fun th -> REWRITE_TAC[th; REAL_MUL_RID]) THEN
      SUBGOAL_THEN `&N <= &n` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_OF_NUM_LE]; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[LIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_SMT_TAC[LE_REFL; RH_BOSE_MEASURE_BOSE_DEF; dist;
    NORM_REAL; drop; DROP_SUB]);;

let RH_BOSE_UNIQ_RADIAL_F1 = prove
 (`rh_radial_integrable (\P:real^2. if norm P <= &1 then norm P pow 2 else &0)`,
  REWRITE_TAC[rh_radial_integrable] THEN
  MP_TAC(CONJUNCT1(ISPEC
    `\x:real^2. inv(&2 * norm x pow 3) *
                (if norm x <= &1 then norm x pow 2 else &0)` RH_LINTEGRAL_POLAR)) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
  EXISTS_TAC `\z:real^2. if z IN {z:real^2 | z$1 <= &1} then lift(&1 / &2)
                         else vec 0` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:real^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NORM_MUL; RH_ANGULAR_NORM_CIRCLE; REAL_MUL_RID;
      REAL_ARITH `&0 < x ==> abs x = x`] THEN
    ASM_CASES_TAC `(z:real^2)$1 <= &1` THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; LIFT_NUM] THEN
    AP_TERM_TAC THEN UNDISCH_TAC `&0 < (z:real^2)$1` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_INTER;
              ABSOLUTELY_INTEGRABLE_ON_CONST] THEN
  DISJ2_TAC THEN MATCH_MP_TAC MEASURABLE_CONVEX THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `{z:real^2 | z$1 <= &1} INTER
      {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi} =
      {z:real^2 | z$1 <= &1} INTER {z:real^2 | z$1 > &0} INTER
      {z:real^2 | z$2 >= &0} INTER {z:real^2 | z$2 <= &2 * pi}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      ASM_SMT_TAC[CONVEX_INTER; CONVEX_HALFSPACE_COMPONENT_LE; CONVEX_HALFSPACE_COMPONENT_GT;
        CONVEX_HALFSPACE_COMPONENT_GE]];
    MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `cball(vec 0:real^2,&1 + &2 * pi)` THEN
    ASM_SMT_TAC[BOUNDED_CBALL; IN_CBALL_0; NORM_LE_L1; DIMINDEX_2;
      SUM_2]]);;

let RH_BOSE_UNIQ_BOSE_MOM_INT = prove
 (`!t. rh_bose_integrable t rh_bose_uniq_mom`,
  GEN_TAC THEN ASM_CASES_TAC `&0 < t` THENL
   [ALL_TAC;
    MP_TAC(SPEC `t:real` RH_BOSE_OF_NONPOS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]] THEN
  MP_TAC(ISPECL [`t:real`;
                 `\P:real^2. if norm P <= &1 then norm P pow 2 else &0`]
    RH_BOSE_LE_RADIAL) THEN
  REWRITE_TAC[RH_BOSE_UNIQ_RADIAL_F1] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`\P:real^2. max (norm P - &1 / &2) (&0)`; `t:real`]
    RH_INTEGRABLE_BOSE_OF_LE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON; LIB_PF_CONT_MAX; LIB_PF_CONT_CONST;
        LIB_PF_CONT_SUB; RH_BOSE_UNIQ_CONT_NORM];
      EXISTS_TAC `&1 / &2` THEN ASM_SMT_TAC[];
      EXISTS_TAC `&1` THEN ASM_SMT_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_MEASURE_BOSE_DEF] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC
   `\p:real^2. lift(rh_bose_measure_density t p *
                    (if norm p <= &1 then norm p pow 2 else &0)) +
               &2 % lift(rh_bose_measure_density t p *
                         max (norm p - &1 / &2) (&0))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_LIFT_MUL THEN
    ASM_SMT_TAC[RH_BOSE_RADIAL_DENSITY_MEASURABLE; CONTINUOUS_IMP_MEASURABLE_ON; o_DEF;
      RH_BOSE_UNIQ_MOM_CONT];
    ASM_SIMP_TAC[INTEGRABLE_ADD; INTEGRABLE_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    X_GEN_TAC `p:real^2` THEN DISCH_TAC THEN
    SIMP_TAC[NORM_LIFT; DROP_ADD; DROP_CMUL; LIFT_DROP; REAL_ABS_MUL; RH_BOSE_PROJ_DENSITY_NONNEG;
      RH_BOSE_UNIQ_MOM_POS; REAL_ARITH `&0 <= x ==> abs x = x`;
      REAL_ARITH `d * a + &2 * d * b = d * (a + &2 * b)`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; RH_BOSE_PROJ_DENSITY_NONNEG; rh_bose_uniq_mom; rh_bose_uniq_m]]);;

let RH_BOSE_UNIQ_BOSE_MOM = prove
 (`!t. lib_pf_bdd rh_bose_measure_tests (rh_bose_integral t) rh_bose_uniq_mom`,
  GEN_TAC THEN REWRITE_TAC[lib_pf_bdd] THEN
  EXISTS_TAC `rh_bose_integral t rh_bose_uniq_mom` THEN ASM_SMT_TAC[RH_BOSE_UNIQ_BOSE_MONO;
    RH_BOSE_UNIQ_BOSE_TEST; RH_BOSE_UNIQ_BOSE_MOM_INT]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_MEASURE_UNIQUE = prove
 (`!t (L:(real^2->real)->real).
        &0 < t /\
        (!f g. f IN rh_bose_measure_tests /\ g IN rh_bose_measure_tests
               ==> L (\x. f x + g x) = L f + L g) /\
        (!c f. f IN rh_bose_measure_tests ==> L (\x. c * f x) = c * L f) /\
        (!f. f IN rh_bose_measure_tests /\ (!x. &0 <= f x) ==> &0 <= L f) /\
        (!(v:real^2) a.
            &0 < a
            ==> (!g. g IN rh_bose_measure_tests /\
                     (!x. &0 <= g x /\ g x <= max (v dot x - a) (&0))
                     ==> L g <=
                         rh_bose_integral t (\P. max (v dot P - a) (&0))) /\
                (!e. &0 < e
                     ==> ?g. g IN rh_bose_measure_tests /\
                             (!x. &0 <= g x /\ g x <= max (v dot x - a) (&0)) /\
                             rh_bose_integral t (\P. max (v dot P - a) (&0)) -
                             e <= L g))
        ==> !g. g IN rh_bose_measure_tests ==> L g = rh_bose_integral t g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:(real^2->real)->real`; `rh_bose_integral t`]
    RH_BOSE_UNIQ_MASTER) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[rh_bose_uniq_pair; RH_BOSE_UNIQ_BOSE_POSITIVE;
              RH_BOSE_UNIQ_BOSE_MOM] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[lib_pf_positive]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_bose_uniq_hinge v a = \P. max (v dot P - a) (&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rh_bose_uniq_hinge]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:real^2`; `a:real`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_UNIQ_BOSE_HINGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_bose_measure_tests`; `L:(real^2->real)->real`;
                 `\P:real^2. max (v dot P - a) (&0)`;
                 `rh_bose_integral t (\P. max (v dot P - a) (&0))`]
    LIB_PF_STAR_CHAR) THEN
  ASM_SMT_TAC[LIB_PF_STAR_CHAR; RH_BOSE_UNIQ_SPACE]);;
