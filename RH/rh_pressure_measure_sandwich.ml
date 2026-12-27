(* ========================================================================= *)
(* Squeezing a profile's price between those of hinge portfolios.            *)
(* Given the Bose hinge costs and a proposed price r of a PL profile f that  *)
(* vanishes near zero, if r passes the upper and lower consistency checks    *)
(* against signed portfolios of hinges (negative intercepts), then r is the  *)
(* Bose integral of f (RH_EQ_INTEGRAL_BOSE, the interface theorem).          *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_measure_hinge.ml,                                *)
(* RH/rh_pressure_measure_unique.ml). PL functions are the type pl           *)
(* (rh_pl_fun, rh_pl_add, rh_pl_le, ...), pairs real^(2,1)finite_sum; the    *)
(* sum of the hinges of a list s of pairs is rh_hinges s, the sums of        *)
(* hinges with negative intercept are rh_bose_measure_is_sum, the buffer     *)
(* and the potential are rh_bose_measure_buffer and                          *)
(* rh_bose_measure_potential. The Bose measure is the integration data       *)
(* rh_bose_integrable t, rh_bose_integral t; the integral of a PL function   *)
(* p against it is rh_bose_integral t (rh_pl_fun p). Near zero is: on some   *)
(* open ball around vec 0 (as in RH/rh_pressure_measure_hinge.ml). In        *)
(* RH_EQ_INTEGRAL_BOSE the portfolios are rh_hinges s, rh_hinges s' for      *)
(* lists s, s' of pairs with negative intercept (MEM p s ==>                 *)
(* rh_pair_b p < &0).                                                        *)
(*                                                                           *)
(* Measures as positive linear functionals (as in                            *)
(* RH/rh_pressure_measure_unique.ml, RH_BOSE_MEASURE_UNIQUE). The tree has   *)
(* no Riesz-Markov-Kakutani theorem, so no measure on the punctured plane    *)
(* is constructed: the proof keeps the positive linear functional            *)
(* L:(real^2->real)->real on the tests rh_bose_measure_tests (the compactly  *)
(* supported continuous functions on the punctured plane, extended by        *)
(* zero) that M. Riesz extension gives. The steps:                           *)
(*  - rh_bose_measure_market t f r (0 < t, f vanishes near zero, and the     *)
(*    two consistency checks) and rh_bose_measure_market_trade t f r a h y   *)
(*    (h is a f + p - q for sums of hinges p, q, and y is its price), with   *)
(*    the lemmas RH_BOSE_MEASURE_MARKET_TRADE_...;                           *)
(*  - LIB_RIESZ_CONE_MINORANT of Tensor/lib_riesz_extension.ml (M. Riesz     *)
(*    extension: a pointed cone of upper bounds over a space V of real       *)
(*    functions, nonnegative over 0 and containing the nonpositive elements, *)
(*    has a positive linear minorant; Hahn-Banach by Zorn's lemma, the tree  *)
(*    having no Hahn-Banach theorem);                                        *)
(*  - rh_bose_measure_test_functional L (L additive, homogeneous and         *)
(*    positive on tests; the hypotheses of RH_BOSE_MEASURE_UNIQUE) and       *)
(*    rh_bose_measure_market_fits t f r L (L g <= y for every trade          *)
(*    (a, h, y) and every test g <= h);                                      *)
(*  - RH_BOSE_MEASURE_MARKET_REPRESENT (a market has a functional that       *)
(*    fits), _MAJORIZE, _CUTOFF_COMPACT, _CUTOFF_BOUNDS;                     *)
(*  - RH_BOSE_MEASURE_MARKET_RECOVER: that a trade h >= 0 is integrable      *)
(*    with integral y is stated in the inner approximation form of           *)
(*    RH_BOSE_MEASURE_UNIQUE: L g <= y for the tests 0 <= g <= h, and        *)
(*    y - e <= L g for some such test, for every e > 0;                      *)
(*  - RH_BOSE_MEASURE_MARKET_IDENTIFY: that the measure is the Bose measure  *)
(*    at t is stated as L g = rh_bose_integral t g for every test g (by      *)
(*    RH_BOSE_MEASURE_UNIQUE);                                               *)
(*  - RH_BOSE_MEASURE_INNER_TESTS: the same inner approximation for the      *)
(*    Bose integral itself (by the cutoff with small buffers,                *)
(*    RH_BOSE_MEASURE_SANDWICH_SMALL_BUFFER), used in                        *)
(*    RH_BOSE_MEASURE_MARKET_RESULT.                                         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_measure_hinge.ml";;
needs "RH/rh_pressure_measure_unique.ml";;
needs "Tensor/lib_riesz_extension.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Markets and trades.                                                       *)
(* ------------------------------------------------------------------------- *)

let rh_bose_measure_market = new_definition
 `rh_bose_measure_market (t:real) (f:pl) (r:real) <=>
    &0 < t /\
    (?e. &0 < e /\ !P. norm P < e ==> rh_pl_fun f P = &0) /\
    (!p q. rh_bose_measure_is_sum p /\ rh_bose_measure_is_sum q
           ==> (rh_pl_le (rh_pl_add f p) q
                ==> r + rh_bose_integral t (rh_pl_fun p) <=
                    rh_bose_integral t (rh_pl_fun q)) /\
               (rh_pl_le q (rh_pl_add f p)
                ==> rh_bose_integral t (rh_pl_fun q) <=
                    r + rh_bose_integral t (rh_pl_fun p)))`;;

let rh_bose_measure_market_trade = new_definition
 `rh_bose_measure_market_trade (t:real) (f:pl) (r:real) (a:real) (h:pl)
                               (y:real) <=>
    ?p q. rh_bose_measure_is_sum p /\ rh_bose_measure_is_sum q /\
          h = rh_pl_sub (rh_pl_add (rh_pl_smul a f) p) q /\
          y = (a * r + rh_bose_integral t (rh_pl_fun p)) -
              rh_bose_integral t (rh_pl_fun q)`;;

let RH_BOSE_MEASURE_SANDWICH_INT = prove
 (`!t (f:real^2->real) g c.
        rh_bose_integrable t f /\ rh_bose_integrable t g
        ==> rh_bose_integrable t (\P. c * f P) /\
            rh_bose_integral t (\P. c * f P) = c * rh_bose_integral t f /\
            rh_bose_integrable t (\P. f P - g P) /\
            rh_bose_integral t (\P. f P - g P) =
            rh_bose_integral t f - rh_bose_integral t g /\
            rh_bose_integrable t (\P. f P + g P) /\
            rh_bose_integral t (\P. f P + g P) =
            rh_bose_integral t f + rh_bose_integral t g /\
            ((!P. f P <= g P) ==> rh_bose_integral t f <= rh_bose_integral t g)`,
  SIMP_TAC[RH_BOSE_INSERTION_EXT_INTEGRABLE_CMUL; RH_BOSE_INSERTION_EXT_INTEGRAL_CMUL;
    RH_BOSE_INSERTION_EXT_INTEGRABLE_SUB; RH_BOSE_INSERTION_EXT_INTEGRAL_SUB;
    RH_PRESSURE_MEASURE_HINGE_INTEGRABLE_ADD; RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD] THEN
  MESON_TAC[RH_BOSE_INSERTION_EXT_INTEGRAL_MONO]);;

let RH_BOSE_MEASURE_SANDWICH_INT_ZERO = prove
 (`!t. rh_bose_integrable t (\P:real^2. &0) /\
       rh_bose_integral t (\P:real^2. &0) = &0`,
  MATCH_ACCEPT_TAC RH_BOSE_UNIQ_BOSE_ZERO);;

let RH_BOSE_MEASURE_SANDWICH_PL_FUN = prove
 (`(!f g:pl. rh_pl_fun (rh_pl_add f g) = (\P. rh_pl_fun f P + rh_pl_fun g P)) /\
   (!f g:pl. rh_pl_fun (rh_pl_sub f g) = (\P. rh_pl_fun f P - rh_pl_fun g P)) /\
   (!c f:pl. rh_pl_fun (rh_pl_smul c f) = (\P. c * rh_pl_fun f P)) /\
   (!f:pl. rh_pl_fun (rh_pl_neg f) = (\P. --(rh_pl_fun f P))) /\
   rh_pl_fun rh_pl_zero = (\P. &0)`,
  REWRITE_TAC[FUN_EQ_THM; RH_PL_SUB_APPLY; RH_PL_ADD_APPLY; RH_PL_SMUL_APPLY;
              RH_PL_NEG_APPLY; RH_PL_ZERO_APPLY]);;

let RH_BOSE_MEASURE_SANDWICH_SUM_INT = prove
 (`!t p q c.
        rh_bose_measure_is_sum p /\ rh_bose_measure_is_sum q
        ==> rh_bose_integral t (rh_pl_fun (rh_pl_add p q)) =
            rh_bose_integral t (rh_pl_fun p) + rh_bose_integral t (rh_pl_fun q) /\
            rh_bose_integral t (rh_pl_fun (rh_pl_smul c p)) =
            c * rh_bose_integral t (rh_pl_fun p) /\
            rh_bose_integral t (rh_pl_fun rh_pl_zero) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RH_BOSE_MEASURE_SANDWICH_PL_FUN;
              RH_BOSE_MEASURE_SANDWICH_INT_ZERO] THEN
  MP_TAC(ISPECL [`t:real`; `rh_pl_fun p`; `rh_pl_fun q`; `c:real`]
         RH_BOSE_MEASURE_SANDWICH_INT) THEN
  ASM_SIMP_TAC[RH_BOSE_MEASURE_IS_SUM_INTEGRABLE]);;

let RH_BOSE_MEASURE_MARKET_OF_SUM = prove
 (`!t f r p.
        rh_bose_measure_is_sum p
        ==> rh_bose_measure_market_trade t f r (&0) p
              (rh_bose_integral t (rh_pl_fun p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_measure_market_trade] THEN
  MAP_EVERY EXISTS_TAC [`p:pl`; `rh_pl_zero`] THEN
  ASM_SMT_TAC[RH_BOSE_MEASURE_IS_SUM_RULES; RH_PL_EXT; RH_BOSE_MEASURE_SANDWICH_PL_FUN;
    RH_BOSE_MEASURE_SANDWICH_INT_ZERO]);;

let RH_BOSE_MEASURE_MARKET_ZERO = prove
 (`!t f r. rh_bose_measure_market_trade t f r (&0) rh_pl_zero (&0)`,
  ASM_SMT_TAC[RH_BOSE_MEASURE_MARKET_OF_SUM; RH_BOSE_MEASURE_IS_SUM_RULES;
    RH_BOSE_MEASURE_SANDWICH_PL_FUN; RH_BOSE_MEASURE_SANDWICH_INT_ZERO]);;

let RH_BOSE_MEASURE_MARKET_TARGET = prove
 (`!t f r. rh_bose_measure_market_trade t f r (&1) f r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_measure_market_trade] THEN
  MAP_EVERY EXISTS_TAC [`rh_pl_zero`; `rh_pl_zero`] THEN
  ASM_SMT_TAC[RH_BOSE_MEASURE_IS_SUM_RULES; RH_PL_EXT; RH_BOSE_MEASURE_SANDWICH_PL_FUN]);;

let RH_BOSE_MEASURE_MARKET_TRADE_VANISHES = prove
 (`!t f r a h y.
        rh_bose_measure_market t f r /\ rh_bose_measure_market_trade t f r a h y
        ==> ?e. &0 < e /\ !P. norm P < e ==> rh_pl_fun h P = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_bose_measure_market; rh_bose_measure_market_trade] THEN
  ASM_SMT_TAC[RH_BOSE_MEASURE_IS_SUM_EVENTUALLY_EQ_ZERO; RH_PL_SUB_APPLY;
    RH_PL_ADD_APPLY; RH_PL_SMUL_APPLY]);;

let RH_BOSE_MEASURE_MARKET_TRADE_NEG = prove
 (`!t f r a h y.
        rh_bose_measure_market_trade t f r a h y
        ==> rh_bose_measure_market_trade t f r (--a) (rh_pl_neg h) (--y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_measure_market_trade] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:pl` (X_CHOOSE_THEN `q:pl` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`q:pl`; `p:pl`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MATCH_MP_TAC RH_PL_EXT THEN
      REWRITE_TAC[RH_PL_SUB_APPLY; RH_PL_ADD_APPLY; RH_PL_SMUL_APPLY;
                  RH_PL_NEG_APPLY] THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let RH_BOSE_MEASURE_MARKET_TRADE_ADD = prove
 (`!t f r a h y b k z.
        rh_bose_measure_market_trade t f r a h y /\
        rh_bose_measure_market_trade t f r b k z
        ==> rh_bose_measure_market_trade t f r (a + b) (rh_pl_add h k) (y + z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_measure_market_trade] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `p:pl` (X_CHOOSE_THEN `q:pl` STRIP_ASSUME_TAC))
    (X_CHOOSE_THEN `p':pl` (X_CHOOSE_THEN `q':pl` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`rh_pl_add p p'`; `rh_pl_add q q'`] THEN
  ASM_SIMP_TAC[RH_BOSE_MEASURE_IS_SUM_RULES; RH_BOSE_MEASURE_SANDWICH_SUM_INT] THEN
  CONJ_TAC THENL [MATCH_MP_TAC RH_PL_EXT THEN
      REWRITE_TAC[RH_PL_SUB_APPLY; RH_PL_ADD_APPLY; RH_PL_SMUL_APPLY] THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC]);;

let RH_BOSE_MEASURE_MARKET_TRADE_SMUL = prove
 (`!t f r a h y b.
        rh_bose_measure_market_trade t f r a h y /\ &0 <= b
        ==> rh_bose_measure_market_trade t f r (b * a) (rh_pl_smul b h)
              (b * y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_measure_market_trade] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `p:pl` (X_CHOOSE_THEN `q:pl` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`rh_pl_smul b p`; `rh_pl_smul b q`] THEN
  ASM_SIMP_TAC[RH_BOSE_MEASURE_IS_SUM_SMUL; RH_BOSE_MEASURE_SANDWICH_SUM_INT] THEN
  CONJ_TAC THENL [MATCH_MP_TAC RH_PL_EXT THEN
      REWRITE_TAC[RH_PL_SUB_APPLY; RH_PL_ADD_APPLY; RH_PL_SMUL_APPLY] THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC]);;

let RH_BOSE_MEASURE_MARKET_TRADE_NONNEG_UNIT = prove
 (`!t f r h y.
        rh_bose_measure_market t f r /\
        rh_bose_measure_market_trade t f r (&1) h y /\
        rh_pl_le rh_pl_zero h
        ==> &0 <= y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_bose_measure_market; rh_bose_measure_market_trade] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "test")))
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `p:pl` (X_CHOOSE_THEN `q:pl` STRIP_ASSUME_TAC))
      ASSUME_TAC)) THEN
  USE_THEN "test" (MP_TAC o SPECL [`p:pl`; `q:pl`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ANTS_TAC THENL
   [UNDISCH_TAC `rh_pl_le rh_pl_zero h` THEN
    ASM_REWRITE_TAC[rh_pl_le; RH_PL_SUB_APPLY;
      RH_PL_ADD_APPLY; RH_PL_SMUL_APPLY; RH_PL_ZERO_APPLY] THEN
    MATCH_MP_TAC MONO_FORALL THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let RH_BOSE_MEASURE_MARKET_TRADE_NONPOS_UNIT = prove
 (`!t f r h y.
        rh_bose_measure_market t f r /\
        rh_bose_measure_market_trade t f r (&1) h y /\
        rh_pl_le h rh_pl_zero
        ==> y <= &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_bose_measure_market; rh_bose_measure_market_trade] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "test")))
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `p:pl` (X_CHOOSE_THEN `q:pl` STRIP_ASSUME_TAC))
      ASSUME_TAC)) THEN
  USE_THEN "test" (MP_TAC o SPECL [`p:pl`; `q:pl`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ANTS_TAC THENL
   [UNDISCH_TAC `rh_pl_le h rh_pl_zero` THEN
    ASM_REWRITE_TAC[rh_pl_le; RH_PL_SUB_APPLY;
      RH_PL_ADD_APPLY; RH_PL_SMUL_APPLY; RH_PL_ZERO_APPLY] THEN
    MATCH_MP_TAC MONO_FORALL THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let RH_BOSE_MEASURE_MARKET_TRADE_NONNEG = prove
 (`!t f r a h y.
        rh_bose_measure_market t f r /\
        rh_bose_measure_market_trade t f r a h y /\
        rh_pl_le rh_pl_zero h
        ==> &0 <= y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (REAL_ARITH `&0 < a \/ a = &0 \/ a < &0`) THENL
   [MP_TAC(SPECL [`t:real`; `f:pl`; `r:real`; `a:real`; `h:pl`; `y:real`;
                  `inv a`] RH_BOSE_MEASURE_MARKET_TRADE_SMUL) THEN
    ASM_SMT_TAC[REAL_MUL_LINV; RH_BOSE_MEASURE_MARKET_TRADE_NONNEG_UNIT; rh_pl_le;
      RH_PL_SMUL_APPLY; RH_PL_ZERO_APPLY;
      REAL_LE_MUL_EQ; REAL_LT_INV_EQ];
    UNDISCH_TAC `rh_bose_measure_market_trade t f r a h y` THEN
    ASM_REWRITE_TAC[rh_bose_measure_market_trade] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:pl` (X_CHOOSE_THEN `q:pl` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`t:real`; `rh_pl_fun q`; `rh_pl_fun p`; `&0`]
           RH_BOSE_MEASURE_SANDWICH_INT) THEN
    ASM_SIMP_TAC[RH_BOSE_MEASURE_IS_SUM_INTEGRABLE] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN ANTS_TAC THENL
     [UNDISCH_TAC `rh_pl_le rh_pl_zero h` THEN
      ASM_REWRITE_TAC[rh_pl_le; RH_PL_SUB_APPLY; RH_PL_ADD_APPLY;
                      RH_PL_SMUL_APPLY; RH_PL_ZERO_APPLY] THEN
      MATCH_MP_TAC MONO_FORALL THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    MP_TAC(SPECL [`t:real`; `f:pl`; `r:real`; `a:real`; `h:pl`; `y:real`;
                  `inv(--a)`] RH_BOSE_MEASURE_MARKET_TRADE_SMUL) THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_ARITH `a < &0 ==> &0 <= --a`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RH_BOSE_MEASURE_MARKET_TRADE_NEG) THEN
    SUBGOAL_THEN `--(inv(--a) * a) = &1` SUBST1_TAC THENL
     [UNDISCH_TAC `a < &0` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`t:real`; `f:pl`; `r:real`;
                  `rh_pl_neg (rh_pl_smul (inv(--a)) h)`; `--(inv(--a) * y)`]
           RH_BOSE_MEASURE_MARKET_TRADE_NONPOS_UNIT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `rh_pl_le rh_pl_zero h` THEN
      REWRITE_TAC[rh_pl_le; RH_PL_SMUL_APPLY; RH_PL_ZERO_APPLY;
                  RH_PL_NEG_APPLY] THEN
      ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ];
      ASM_SMT_TAC[REAL_LT_INV_EQ; REAL_LE_MUL_EQ]]]);;

(* ------------------------------------------------------------------------- *)
(* Extension to test functions (M. Riesz extension).                         *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_MEASURE_SANDWICH_PL_CONT = prove
 (`!f:pl. (lift o rh_pl_fun f) continuous_on (:real^2)`,
  MATCH_ACCEPT_TAC RH_PRESSURE_MEASURE_HINGE_PL_CONTINUOUS_ON);;

let RH_BOSE_MEASURE_SANDWICH_TESTS = prove
 (`(\x:real^2. &0) IN rh_bose_measure_tests /\
   (!g h. g IN rh_bose_measure_tests /\ h IN rh_bose_measure_tests
          ==> (\x. g x + h x) IN rh_bose_measure_tests) /\
   (!c g. g IN rh_bose_measure_tests
          ==> (\x. c * g x) IN rh_bose_measure_tests)`,
  REWRITE_TAC[rh_bose_measure_tests; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; CONTINUOUS_ON_CONST] THEN
    MESON_TAC[REAL_LT_01];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a1:real`
        (X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC)))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a2:real`
        (X_CHOOSE_THEN `b2:real` STRIP_ASSUME_TAC)))) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[o_DEF; LIFT_ADD] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
      ASM_REWRITE_TAC[GSYM o_DEF];
      MAP_EVERY EXISTS_TAC [`min a1 a2`; `max b1 b2`] THEN
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a1:real`
        (X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[o_DEF; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      ASM_REWRITE_TAC[GSYM o_DEF];
      MAP_EVERY EXISTS_TAC [`a1:real`; `b1:real`] THEN ASM_SIMP_TAC[REAL_MUL_RZERO]]]);;

let RH_BOSE_MEASURE_SANDWICH_TESTS_BOUND = prove
 (`!g. g IN rh_bose_measure_tests
       ==> (?e. &0 < e /\ !P. norm P < e ==> g P = &0) /\
           (?B. &0 < B /\ !x. abs(g x) <= B) /\
           (lift o g) measurable_on (:real^2)`,
  GEN_TAC THEN REWRITE_TAC[rh_bose_measure_tests; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:real`
        (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC))) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `a:real` THEN ASM_SMT_TAC[];
    MP_TAC(ISPECL [`lift o (g:real^2->real)`; `cball(vec 0:real^2,b)`]
           COMPACT_CONTINUOUS_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[COMPACT_CBALL; CONTINUOUS_ON_SUBSET];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; o_THM; NORM_LIFT; IN_CBALL_0] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN ASM_REWRITE_TAC[]]);;

let rh_bose_measure_test_functional = new_definition
 `rh_bose_measure_test_functional (L:(real^2->real)->real) <=>
    (!g h. g IN rh_bose_measure_tests /\ h IN rh_bose_measure_tests
           ==> L (\x. g x + h x) = L g + L h) /\
    (!c g. g IN rh_bose_measure_tests ==> L (\x. c * g x) = c * L g) /\
    (!g. g IN rh_bose_measure_tests /\ (!x. &0 <= g x) ==> &0 <= L g)`;;

let rh_bose_measure_market_fits = new_definition
 `rh_bose_measure_market_fits (t:real) (f:pl) (r:real)
                              (L:(real^2->real)->real) <=>
    !a h y g. rh_bose_measure_market_trade t f r a h y /\
              g IN rh_bose_measure_tests /\ (!x. g x <= rh_pl_fun h x)
              ==> L g <= y`;;

let RH_BOSE_MEASURE_MARKET_MAJORIZE = prove
 (`!g. g IN rh_bose_measure_tests
       ==> ?p. rh_bose_measure_is_sum p /\ !x. g x <= rh_pl_fun p x`,
  GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_MEASURE_SANDWICH_TESTS_BOUND) THEN
  MATCH_MP_TAC RH_BOSE_MEASURE_EXISTS_SUM THEN CONJ_TAC THENL
   [EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `B:real` THEN ASM_SMT_TAC[REAL_LE_MUL; NORM_POS_LE]);;

let RH_BOSE_MEASURE_MARKET_REPRESENT = prove
 (`!t f r.
        rh_bose_measure_market t f r
        ==> ?L. rh_bose_measure_test_functional L /\
                rh_bose_measure_market_fits t f r L`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC RH_BOSE_MEASURE_SANDWICH_TESTS THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t0")
    (CONJUNCTS_THEN2 (LABEL_TAC "tadd") (LABEL_TAC "tmul"))) THEN
  MP_TAC(ISPECL
   [`rh_bose_measure_tests`;
    `{(g,y) | g IN rh_bose_measure_tests /\
              ?a h. rh_bose_measure_market_trade t f r a h y /\
                    !x. g x <= rh_pl_fun h x}`]
   LIB_RIESZ_CONE_MINORANT) THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "tadd" ACCEPT_TAC;
      USE_THEN "tmul" ACCEPT_TAC;
      SIMP_TAC[];
      USE_THEN "t0" ACCEPT_TAC;
      MAP_EVERY EXISTS_TAC [`&0`; `rh_pl_zero`] THEN
      REWRITE_TAC[RH_BOSE_MEASURE_MARKET_ZERO; RH_PL_ZERO_APPLY; REAL_LE_REFL];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN
           `h:pl` STRIP_ASSUME_TAC)))
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a':real` (X_CHOOSE_THEN
           `h':pl` STRIP_ASSUME_TAC)))) THEN
      CONJ_TAC THENL [USE_THEN "tadd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`a + a':real`; `rh_pl_add h h'`] THEN
      ASM_SIMP_TAC[RH_BOSE_MEASURE_MARKET_TRADE_ADD; RH_PL_ADD_APPLY; REAL_LE_ADD2];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN
           `h:pl` STRIP_ASSUME_TAC)))) THEN
      CONJ_TAC THENL [USE_THEN "tmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`c * a:real`; `rh_pl_smul c h`] THEN
      ASM_SIMP_TAC[RH_BOSE_MEASURE_MARKET_TRADE_SMUL; RH_PL_SMUL_APPLY;
                   REAL_LE_LMUL];
      ASM_SMT_TAC[RH_BOSE_MEASURE_MARKET_MAJORIZE; RH_BOSE_MEASURE_MARKET_OF_SUM];
      ASM_SMT_TAC[RH_BOSE_MEASURE_MARKET_TRADE_NONNEG; rh_pl_le; RH_PL_ZERO_APPLY];
      ASM_SMT_TAC[RH_BOSE_MEASURE_MARKET_ZERO; RH_PL_ZERO_APPLY]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(real^2->real)->real` STRIP_ASSUME_TAC) THEN
  ASM_SMT_TAC[rh_bose_measure_test_functional; rh_bose_measure_market_fits]);;

(* ------------------------------------------------------------------------- *)
(* Recovery via compact lower approximants.                                  *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_MEASURE_MARKET_CUTOFF_COMPACT = prove
 (`!(h:pl) C b.
        (?e. &0 < e /\ !P. norm P < e ==> rh_pl_fun h P = &0) /\
        &0 <= C /\ &0 < b /\
        (!P. abs(rh_pl_fun h P) <= C * norm P)
        ==> (\x. max (rh_pl_fun h x -
                      C * &2 * rh_pl_fun (rh_bose_measure_buffer b) x) (&0)) IN
            rh_bose_measure_tests`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x. &0 <= rh_pl_fun (rh_bose_measure_buffer b) x` ASSUME_TAC THENL
   [MP_TAC(SPEC `rh_bose_measure_buffer b` RH_BOSE_MEASURE_IS_SUM_NONNEG) THEN
    ASM_SIMP_TAC[RH_BOSE_MEASURE_BUFFER_SUM; rh_pl_le; RH_PL_ZERO_APPLY];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_measure_tests; IN_ELIM_THM] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x. max (rh_pl_fun h x -
                C * &2 * rh_pl_fun (rh_bose_measure_buffer b) x) (&0)) =
      rh_pl_fun (rh_pl_sup (rh_pl_sub h (rh_pl_smul (C * &2)
                                          (rh_bose_measure_buffer b)))
                           rh_pl_zero)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RH_PL_SUP_APPLY; RH_PL_SUB_APPLY; RH_PL_SMUL_APPLY;
                  RH_PL_ZERO_APPLY; REAL_MUL_ASSOC];
      REWRITE_TAC[RH_BOSE_MEASURE_SANDWICH_PL_CONT]];
    MAP_EVERY EXISTS_TAC [`e:real`; `&4 * b`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^2` THEN
    REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LE] THEN STRIP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      MATCH_MP_TAC(REAL_ARITH `h <= y ==> max (h - y) (&0) = &0`) THEN
      TRANS_TAC REAL_LE_TRANS `C * norm(x:real^2)` THEN CONJ_TAC THENL
       [ASM_MESON_TAC[REAL_ABS_LE; REAL_LE_TRANS]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[RH_BOSE_MEASURE_BUFFER_BOUND]]]);;

let RH_BOSE_MEASURE_MARKET_CUTOFF_BOUNDS = prove
 (`!t f r L a h y c b g.
        rh_bose_measure_market t f r /\ rh_bose_measure_test_functional L /\
        rh_bose_measure_market_fits t f r L /\
        rh_bose_measure_market_trade t f r a h y /\
        rh_pl_le rh_pl_zero h /\ &0 <= c /\ &0 < b /\
        g IN rh_bose_measure_tests /\
        (!x. g x = max (rh_pl_fun h x -
                        c * rh_pl_fun (rh_bose_measure_buffer b) x) (&0))
        ==> y - c * (&4 * rh_bose_measure_potential t b) <= L g /\ L g <= y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!x. &0 <= rh_pl_fun (rh_bose_measure_buffer b) x` ASSUME_TAC THENL
   [MP_TAC(SPEC `rh_bose_measure_buffer b` RH_BOSE_MEASURE_IS_SUM_NONNEG) THEN
    ASM_SIMP_TAC[RH_BOSE_MEASURE_BUFFER_SUM; rh_pl_le; RH_PL_ZERO_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_measure_market]; ALL_TAC] THEN
  UNDISCH_TAC `rh_bose_measure_market_fits t f r L` THEN
  REWRITE_TAC[rh_bose_measure_market_fits] THEN DISCH_THEN(LABEL_TAC "fits") THEN
  UNDISCH_TAC `rh_bose_measure_test_functional L` THEN
  REWRITE_TAC[rh_bose_measure_test_functional] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ladd")
    (CONJUNCTS_THEN2 (LABEL_TAC "lmul") (LABEL_TAC "lpos"))) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`t:real`; `f:pl`; `r:real`; `rh_bose_measure_buffer b`]
           RH_BOSE_MEASURE_MARKET_OF_SUM) THEN
    ASM_SIMP_TAC[RH_BOSE_MEASURE_BUFFER_SUM; RH_BOSE_MEASURE_INTEGRAL_BUFFER] THEN
    DISCH_TAC THEN
    USE_THEN "fits" (MP_TAC o SPECL
     [`c * &0 + --a`;
      `rh_pl_add (rh_pl_smul c (rh_bose_measure_buffer b)) (rh_pl_neg h)`;
      `c * &4 * rh_bose_measure_potential t b + --y`;
      `\x:real^2. --(&1) * g x`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_BOSE_MEASURE_SANDWICH_TESTS; RH_BOSE_MEASURE_MARKET_TRADE_ADD;
        RH_BOSE_MEASURE_MARKET_TRADE_SMUL; RH_BOSE_MEASURE_MARKET_TRADE_NEG] THEN
      ASM_SMT_TAC[RH_PL_ADD_APPLY; RH_PL_SMUL_APPLY; RH_PL_NEG_APPLY];
      USE_THEN "lmul" (fun th -> ASM_SIMP_TAC[]) THEN
      REAL_ARITH_TAC];
    ASM_SMT_TAC[rh_pl_le; RH_PL_ZERO_APPLY; REAL_LE_MUL]]);;

let RH_BOSE_MEASURE_SANDWICH_SMALL_BUFFER = prove
 (`!t (h:pl) e.
        &0 < t /\ &0 < e /\ rh_pl_le rh_pl_zero h /\
        (?e0. &0 < e0 /\ !P. norm P < e0 ==> rh_pl_fun h P = &0)
        ==> ?C b. &0 <= C /\ &0 < b /\
                  (\x. max (rh_pl_fun h x -
                            C * &2 * rh_pl_fun (rh_bose_measure_buffer b) x)
                           (&0)) IN rh_bose_measure_tests /\
                  (!x. &0 <= max (rh_pl_fun h x -
                                  C * &2 * rh_pl_fun (rh_bose_measure_buffer b) x)
                                 (&0) /\
                       max (rh_pl_fun h x -
                            C * &2 * rh_pl_fun (rh_bose_measure_buffer b) x)
                           (&0) <= rh_pl_fun h x) /\
                  (C * &2) * (&4 * rh_bose_measure_potential t b) <= e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPEC `h:pl` RH_BOSE_MEASURE_NORM_LE) THEN ANTS_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[NORM_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `t:real` RH_BOSE_MEASURE_TENDSTO_POTENTIAL) THEN
  ASM_REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / (&8 * C + &1)`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `max B (&1)`] THEN
  ASM_REWRITE_TAC[REAL_LT_MAX; REAL_LT_01] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_MEASURE_MARKET_CUTOFF_COMPACT THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[RH_BOSE_MEASURE_IS_SUM_NONNEG; RH_BOSE_MEASURE_BUFFER_SUM; rh_pl_le;
      RH_PL_ZERO_APPLY; REAL_LE_MUL];
    ASM_SMT_TAC[RH_BOSE_MEASURE_POTENTIAL_NONNEG; REAL_LT_RDIV_EQ;
      REAL_LE_MUL]]);;

let RH_BOSE_MEASURE_MARKET_RECOVER = prove
 (`!t f r L a h y.
        rh_bose_measure_market t f r /\ rh_bose_measure_test_functional L /\
        rh_bose_measure_market_fits t f r L /\
        rh_bose_measure_market_trade t f r a h y /\ rh_pl_le rh_pl_zero h
        ==> (!g. g IN rh_bose_measure_tests /\
                 (!x. &0 <= g x /\ g x <= rh_pl_fun h x)
                 ==> L g <= y) /\
            (!e. &0 < e
                 ==> ?g. g IN rh_bose_measure_tests /\
                         (!x. &0 <= g x /\ g x <= rh_pl_fun h x) /\
                         y - e <= L g)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_measure_market]; ALL_TAC] THEN
  UNDISCH_TAC `rh_bose_measure_market_fits t f r L` THEN
  REWRITE_TAC[rh_bose_measure_market_fits] THEN DISCH_THEN(LABEL_TAC "fits") THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_MEASURE_SANDWICH_SMALL_BUFFER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_MEASURE_MARKET_TRADE_VANISHES];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\x. max (rh_pl_fun h x -
                       C * &2 * rh_pl_fun (rh_bose_measure_buffer b) x) (&0)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`t:real`; `f:pl`; `r:real`; `L:(real^2->real)->real`;
                `a:real`; `h:pl`; `y:real`; `C * &2`; `b:real`;
                `\x. max (rh_pl_fun h x -
                          C * &2 * rh_pl_fun (rh_bose_measure_buffer b) x) (&0)`]
         RH_BOSE_MEASURE_MARKET_CUTOFF_BOUNDS) THEN
  ASM_SMT_TAC[rh_bose_measure_market_fits]);;

let RH_BOSE_MEASURE_MARKET_IDENTIFY = prove
 (`!t f r L.
        rh_bose_measure_market t f r /\ rh_bose_measure_test_functional L /\
        rh_bose_measure_market_fits t f r L
        ==> !g. g IN rh_bose_measure_tests ==> L g = rh_bose_integral t g`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_measure_market]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_MEASURE_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a /\ b /\ c) /\ d ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `rh_bose_measure_test_functional L` THEN
    SIMP_TAC[rh_bose_measure_test_functional];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `hh = rh_pl_sup (rh_pair_pl (rh_pair_mk (v:real^2) (--a))) rh_pl_zero` THEN
  SUBGOAL_THEN `rh_pl_fun hh = (\P. max (v dot P - a) (&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PL_SUP_APPLY; RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY;
     RH_PL_ZERO_APPLY];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:real`; `f:pl`; `r:real`; `L:(real^2->real)->real`; `&0`;
                `hh:pl`; `rh_bose_integral t (rh_pl_fun hh)`]
         RH_BOSE_MEASURE_MARKET_RECOVER) THEN
  ASM_SMT_TAC[RH_BOSE_MEASURE_MARKET_OF_SUM; RH_BOSE_MEASURE_IS_SUM_NONNEG;
    RH_BOSE_MEASURE_IS_SUM_RULES; RH_PAIR_MK_PROJ]);;

let RH_BOSE_MEASURE_INNER_TESTS = prove
 (`!t (h:pl).
        &0 < t /\ rh_pl_le rh_pl_zero h /\
        (?e. &0 < e /\ !P. norm P < e ==> rh_pl_fun h P = &0)
        ==> (!g. g IN rh_bose_measure_tests /\
                 (!x. &0 <= g x /\ g x <= rh_pl_fun h x)
                 ==> rh_bose_integral t g <= rh_bose_integral t (rh_pl_fun h)) /\
            (!e. &0 < e
                 ==> ?g. g IN rh_bose_measure_tests /\
                         (!x. &0 <= g x /\ g x <= rh_pl_fun h x) /\
                         rh_bose_integral t (rh_pl_fun h) - e <=
                         rh_bose_integral t g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `rh_bose_integrable t (rh_pl_fun h)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PL_INTEGRABLE_BOSE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_MEASURE_SANDWICH_INT; RH_BOSE_UNIQ_BOSE_TEST];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_MEASURE_SANDWICH_SMALL_BUFFER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `e0:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `g0 = \x. max (rh_pl_fun h x -
                            C * &2 * rh_pl_fun (rh_bose_measure_buffer b) x) (&0)` THEN
  EXISTS_TAC `g0:real^2->real` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`t:real`; `rh_pl_fun h`; `g0:real^2->real`; `&0`]
         RH_BOSE_MEASURE_SANDWICH_INT) THEN
  ASM_SIMP_TAC[RH_BOSE_UNIQ_BOSE_TEST] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`t:real`; `rh_pl_fun (rh_bose_measure_buffer b)`;
                 `rh_pl_fun (rh_bose_measure_buffer b)`; `C * &2`]
         RH_BOSE_MEASURE_SANDWICH_INT) THEN
  ASM_SIMP_TAC[RH_BOSE_MEASURE_IS_SUM_INTEGRABLE; RH_BOSE_MEASURE_BUFFER_SUM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`t:real`; `\P. rh_pl_fun h P - (g0:real^2->real) P`;
                 `\P. (C * &2) * rh_pl_fun (rh_bose_measure_buffer b) P`; `&0`]
         RH_BOSE_MEASURE_SANDWICH_INT) THEN
  ASM_SMT_TAC[RH_BOSE_MEASURE_INTEGRAL_BUFFER]);;

let RH_BOSE_MEASURE_SANDWICH_LE_EPS = prove
 (`!x y. (!e. &0 < e ==> x - e <= y) ==> x <= y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x - y) / &2`) THEN ASM_REAL_ARITH_TAC);;

let RH_BOSE_MEASURE_MARKET_RESULT = prove
 (`!t f r.
        rh_bose_measure_market t f r ==> r = rh_bose_integral t (rh_pl_fun f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[rh_bose_measure_market]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL RH_BOSE_MEASURE_MARKET_REPRESENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(real^2->real)->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `\P. abs(rh_pl_fun f P)` RH_BOSE_MEASURE_EXISTS_SUM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `e0:real` THEN ASM_SIMP_TAC[REAL_ABS_0];
      ASM_SIMP_TAC[RH_BOSE_MEASURE_LINEAR_GROWTH; NORM_0]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:pl` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_pl_le rh_pl_zero (rh_pl_add f p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_pl_le; RH_PL_ZERO_APPLY; RH_PL_ADD_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_bose_measure_market_trade t f r (&1 + &0) (rh_pl_add f p)
                  (r + rh_bose_integral t (rh_pl_fun p))` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_BOSE_MEASURE_MARKET_TRADE_ADD THEN
    ASM_SIMP_TAC[RH_BOSE_MEASURE_MARKET_TARGET; RH_BOSE_MEASURE_MARKET_OF_SUM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:real`; `f:pl`; `r:real`; `L:(real^2->real)->real`;
                `&1 + &0`; `rh_pl_add f p`;
                `r + rh_bose_integral t (rh_pl_fun p)`]
         RH_BOSE_MEASURE_MARKET_RECOVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "a2")) THEN
  MP_TAC(SPEC_ALL RH_BOSE_MEASURE_MARKET_IDENTIFY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  MP_TAC(SPECL [`t:real`; `rh_pl_add f p`] RH_BOSE_MEASURE_INNER_TESTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_MEASURE_MARKET_TRADE_VANISHES];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2")) THEN
  SUBGOAL_THEN `r + rh_bose_integral t (rh_pl_fun p) =
                rh_bose_integral t (rh_pl_fun (rh_pl_add f p))` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN ASM_SMT_TAC[RH_BOSE_MEASURE_SANDWICH_LE_EPS];
    ALL_TAC] THEN
  REWRITE_TAC[RH_BOSE_MEASURE_SANDWICH_PL_FUN] THEN
  MP_TAC(ISPECL [`t:real`; `rh_pl_fun f`; `rh_pl_fun p`; `&0`]
         RH_BOSE_MEASURE_SANDWICH_INT) THEN
  ASM_SMT_TAC[RH_PL_INTEGRABLE_BOSE; RH_BOSE_MEASURE_IS_SUM_INTEGRABLE]);;

(* ------------------------------------------------------------------------- *)
(* The interface theorem.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_EQ_INTEGRAL_BOSE = prove
 (`!t (f:pl) r.
        &0 < t /\
        (?e. &0 < e /\ !P. norm P < e ==> rh_pl_fun f P = &0) /\
        (!s s'. (!p. MEM p s ==> rh_pair_b p < &0) /\
                (!p. MEM p s' ==> rh_pair_b p < &0)
                ==> (rh_pl_le (rh_pl_add f (rh_hinges s)) (rh_hinges s')
                     ==> r + rh_bose_integral t (rh_pl_fun (rh_hinges s)) <=
                         rh_bose_integral t (rh_pl_fun (rh_hinges s'))) /\
                    (rh_pl_le (rh_hinges s') (rh_pl_add f (rh_hinges s))
                     ==> rh_bose_integral t (rh_pl_fun (rh_hinges s')) <=
                         r + rh_bose_integral t (rh_pl_fun (rh_hinges s))))
        ==> r = rh_bose_integral t (rh_pl_fun f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_MEASURE_MARKET_RESULT THEN
  ASM_SMT_TAC[rh_bose_measure_market; RH_BOSE_MEASURE_IS_SUM_EXISTS_LIST]);;
