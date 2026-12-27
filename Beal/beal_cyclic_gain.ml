(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: the two ways for a flag to    *)
(* be credible. The gain integral psi of a flag over the band [1/q,1) is     *)
(* computed in the logarithmic frequency t = log u and bounded from below.   *)
(*                                                                           *)
(*   beal_cyclic_interval_integral a b h  the oriented integral of h from a  *)
(*                                        to b                               *)
(*   beal_cyclic_chosen_w q sg c d        the chosen w                       *)
(*   BEAL_CYCLIC_PSI_FREQ                 psi in the logarithmic frequency   *)
(*   BEAL_CYCLIC_INTEGRAL_EXP_NEG         the oriented integral of           *)
(*                                        x * exp(--t)                       *)
(*   BEAL_CYCLIC_UP_TO_CROSSING           oriented integral comparison       *)
(*   BEAL_CYCLIC_INTEGRAL_MIN             a lower bound for the oriented     *)
(*                                        integral of min w (x * exp(--t))   *)
(*   BEAL_CYCLIC_PSI_SPLIT                psi as two integrals of this form  *)
(*   BEAL_CYCLIC_CREDIBLE_ZERO            credible, the first way: w = 0     *)
(*   BEAL_CYCLIC_CREDIBLE_CHOSEN          credible, the second way: the      *)
(*                                        chosen w                           *)
(*   BEAL_CYCLIC_INTERVAL_INTEGRAL_LE     the oriented integral for a <= b   *)
(*   BEAL_CYCLIC_INTERVAL_INTEGRAL_ADD    adjacent intervals, for a          *)
(*                                        continuous integrand (used by      *)
(*                                        BEAL_CYCLIC_INTEGRAL_MIN)          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The oriented integral (the integral over [a,b] for a <= b, minus the    *)
(*   integral over [b,a] otherwise) has no HOL Light constant; it is         *)
(*   beal_cyclic_interval_integral, defined here from real_integral.         *)
(*   BEAL_CYCLIC_INTEGRAL_EXP_NEG, _UP_TO_CROSSING and _INTEGRAL_MIN need it *)
(*   for both orientations (the crossing point b = log x - log w of          *)
(*   BEAL_CYCLIC_INTEGRAL_MIN lies on either side of a and of 0).            *)
(*   real_integral is the gauge integral; every integrand here is            *)
(*   continuous; BEAL_CYCLIC_UP_TO_CROSSING has continuity on the whole      *)
(*   line as hypotheses.                                                     *)
(* - BEAL_CYCLIC_PSI_FREQ and BEAL_CYCLIC_PSI_SPLIT are stated with          *)
(*   real_integral over real_interval[--(log q),&0] (the interval is not     *)
(*   empty: 1 < q), which is how BEAL_SPECTRAL_FLAG_PSI_LOG gives psi;       *)
(*   BEAL_CYCLIC_INTERVAL_INTEGRAL_LE turns the oriented integral into it.   *)
(* - BEAL_CYCLIC_CHOSEN_W_NONNEG: in HOL Light sqrt(--x) = --sqrt x, so the  *)
(*   statement has the hypotheses 0 <= q and 0 <= d (2 c - d), which hold    *)
(*   wherever it is used (1 < q, 0 <= d <= c).                               *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_local_bridge.ml (beal_cyclic_freq,               *)
(* beal_cyclic_credible), Beal/beal_cyclic_local.ml                          *)
(* (beal_cyclic_shape_score), Beal/beal_spectral_basic.ml                    *)
(* (BEAL_SPECTRAL_FLAG_PSI_LOG).                                             *)
(* The proofs.                                                               *)
(* - BEAL_CYCLIC_INTERVAL_INTEGRAL_ADD: every oriented integral of a         *)
(*   continuous h is a difference of two integrals from a common lower       *)
(*   point m (BEAL_CYCLIC_GAIN_FROM, by REAL_INTEGRAL_COMBINE), taken at     *)
(*   m = min a (min b c).                                                    *)
(* - BEAL_CYCLIC_INTEGRAL_EXP_NEG: the fundamental theorem of calculus with  *)
(*   the antiderivative --(x * exp(--t)) on an ordered interval              *)
(*   (BEAL_CYCLIC_GAIN_EXP_NEG_LE).                                          *)
(* - BEAL_CYCLIC_PSI_SPLIT: the pointwise identity under one integral, then  *)
(*   REAL_INTEGRAL_ADD, _SUB, _CONST.                                        *)
(* - BEAL_CYCLIC_CREDIBLE_CHOSEN: the real arithmetic after                  *)
(*   BEAL_CYCLIC_PSI_SPLIT and the two uses of BEAL_CYCLIC_INTEGRAL_MIN is   *)
(*   the lemma BEAL_CYCLIC_GAIN_CHOSEN_REAL.                                 *)
(* Lemmas: BEAL_CYCLIC_GAIN_INTEGRABLE, _FROM, _CONT_EXP_NEG, _CONT_LMUL,    *)
(* _CONT_MIN, _EXP_NEG_LE, _CONST (the oriented integral of a constant),     *)
(* _CHOSEN_REAL.                                                             *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_local_bridge.ml";;
needs "Beal/beal_spectral_basic.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* The oriented integral of h from a to b *)
let beal_cyclic_interval_integral = new_definition
 `beal_cyclic_interval_integral (a:real) (b:real) (h:real->real) =
        if a <= b then real_integral (real_interval[a,b]) h
        else --(real_integral (real_interval[b,a]) h)`;;

(* The oriented integral for a <= b *)
let BEAL_CYCLIC_INTERVAL_INTEGRAL_LE = prove
 (`!(a:real) (b:real) (h:real->real).
        a <= b
        ==> beal_cyclic_interval_integral a b h =
            real_integral (real_interval[a,b]) h`,
  SIMP_TAC[beal_cyclic_interval_integral]);;

(* A continuous function on the line is integrable on every interval *)
let BEAL_CYCLIC_GAIN_INTEGRABLE = prove
 (`!(h:real->real) (a:real) (b:real).
        h real_continuous_on (:real)
        ==> h real_integrable_on real_interval[a,b]`,
  ASM_SMT_TAC[REAL_INTEGRABLE_CONTINUOUS; REAL_CONTINUOUS_ON_SUBSET]);;

(* The oriented integral as a difference of integrals from a common point *)
let BEAL_CYCLIC_GAIN_FROM = prove
 (`!(h:real->real) (m:real) (x:real) (y:real).
        h real_continuous_on (:real) /\ m <= x /\ m <= y
        ==> beal_cyclic_interval_integral x y h =
            real_integral (real_interval[m,y]) h -
            real_integral (real_interval[m,x]) h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cyclic_interval_integral] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`h:real->real`; `m:real`; `y:real`; `x:real`]
      REAL_INTEGRAL_COMBINE) THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_GAIN_INTEGRABLE] THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`h:real->real`; `m:real`; `x:real`; `y:real`]
      REAL_INTEGRAL_COMBINE) THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_GAIN_INTEGRABLE] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

(* The oriented integrals over adjacent intervals add (continuous h)         *)
let BEAL_CYCLIC_INTERVAL_INTEGRAL_ADD = prove
 (`!(a:real) (b:real) (c:real) (h:real->real).
        h real_continuous_on (:real)
        ==> beal_cyclic_interval_integral a b h +
            beal_cyclic_interval_integral b c h =
            beal_cyclic_interval_integral a c h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real->real`; `min (a:real) (min b c)`]
    BEAL_CYCLIC_GAIN_FROM) THEN
  ASM_SMT_TAC[]);;

(* psi in the logarithmic frequency t = log u *)
let BEAL_CYCLIC_PSI_FREQ = prove
 (`!(fl:beal_flag) (q:real).
        &1 < q
        ==> beal_spectral_flag_psi fl (beal_cyclic_freq q) =
            real_integral (real_interval[--(log q),&0])
              (\t. min (beal_spectral_flag_w fl)
                       (min (&2 * beal_spectral_flag_c fl * exp(--t) -
                             beal_spectral_flag_w fl)
                            (beal_spectral_flag_d fl * exp(--t))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_SPECTRAL_FLAG_PSI_LOG; BEAL_CYCLIC_FREQ; LOG_INV; LOG_1;
    REAL_ARITH `&1 < q ==> &0 < q`; real_div; REAL_EXP_NEG]);;

(* Continuity of the integrands of this file *)
let BEAL_CYCLIC_GAIN_CONT_EXP_NEG = prove
 (`!(s:real->bool). (\t. exp(--t)) real_continuous_on s`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\t:real. --t`; `exp`; `s:real->bool`]
    REAL_CONTINUOUS_ON_COMPOSE) THEN
  REWRITE_TAC[o_DEF; REAL_CONTINUOUS_ON_EXP] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_ID]);;

let BEAL_CYCLIC_GAIN_CONT_LMUL = prove
 (`!(s:real->bool) (x:real). (\t. x * exp(--t)) real_continuous_on s`,
  ASM_SMT_TAC[REAL_CONTINUOUS_ON_LMUL; BEAL_CYCLIC_GAIN_CONT_EXP_NEG]);;

let BEAL_CYCLIC_GAIN_CONT_MIN = prove
 (`!(s:real->bool) (w:real) (x:real).
        (\t. min w (x * exp(--t))) real_continuous_on s`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; BEAL_CYCLIC_GAIN_CONT_LMUL]);;

(* The integral of x * exp(--t) over [a,b], a <= b *)
let BEAL_CYCLIC_GAIN_EXP_NEG_LE = prove
 (`!(x:real) (a:real) (b:real).
        a <= b
        ==> real_integral (real_interval[a,b]) (\t. x * exp(--t)) =
            x * (exp(--a) - exp(--b))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL [`\t:real. --(x * exp(--t))`; `\t:real. x * exp(--t)`;
                 `a:real`; `b:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[]]);;

let BEAL_CYCLIC_INTEGRAL_EXP_NEG = prove
 (`!(x:real) (a:real) (b:real).
        beal_cyclic_interval_integral a b (\t. x * exp(--t)) =
        x * (exp(--a) - exp(--b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_interval_integral] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[BEAL_CYCLIC_GAIN_EXP_NEG_LE] THEN
  MP_TAC(ISPECL [`x:real`; `b:real`; `a:real`]
    BEAL_CYCLIC_GAIN_EXP_NEG_LE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REAL_ARITH_TAC);;

(* Oriented integral comparison: h2 minorizes h1 up to the crossing b and    *)
(* majorizes it afterwards                                                   *)
let BEAL_CYCLIC_UP_TO_CROSSING = prove
 (`!(a:real) (b:real) (h1:real->real) (h2:real->real).
        h1 real_continuous_on (:real) /\ h2 real_continuous_on (:real) /\
        (!t. t <= b ==> h2 t <= h1 t) /\
        (!t. b <= t ==> h1 t <= h2 t)
        ==> beal_cyclic_interval_integral a b h2 <=
            beal_cyclic_interval_integral a b h1`,
  ASM_SMT_TAC[beal_cyclic_interval_integral; REAL_INTEGRAL_LE;
    BEAL_CYCLIC_GAIN_INTEGRABLE; IN_REAL_INTERVAL]);;

(* The oriented integral of a constant *)
let BEAL_CYCLIC_GAIN_CONST = prove
 (`!(a:real) (b:real) (w:real).
        beal_cyclic_interval_integral a b (\t. w) = (b - a) * w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_interval_integral] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:real`; `a:real`; `w:real`] REAL_INTEGRAL_CONST) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REAL_ARITH_TAC);;

let BEAL_CYCLIC_INTEGRAL_MIN = prove
 (`!(a:real) (x:real) (w:real).
        &0 < x /\ &0 < w
        ==> (log x - log w - a) * w + w - x <=
            beal_cyclic_interval_integral a (&0) (\t. min w (x * exp(--t)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `b:real = log x - log w` THEN
  SUBGOAL_THEN `x * exp(--b) = (w:real)` (LABEL_TAC "cross") THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[REAL_NEG_SUB; REAL_EXP_SUB; EXP_LOG] THEN
    UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t:real. t <= b ==> w <= x * exp(--t)) /\
    (!t:real. b <= t ==> x * exp(--t) <= w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:real`; `b:real`; `\t:real. min w (x * exp(--t))`;
                 `\t:real. (w:real)`] BEAL_CYCLIC_UP_TO_CROSSING) THEN
  REWRITE_TAC[BEAL_CYCLIC_GAIN_CONT_MIN; REAL_CONTINUOUS_ON_CONST;
              BEAL_CYCLIC_GAIN_CONST] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MIN; REAL_LE_REFL] THEN REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`&0:real`; `b:real`; `\t:real. x * exp(--t)`;
                 `\t:real. min w (x * exp(--t))`]
    BEAL_CYCLIC_UP_TO_CROSSING) THEN
  REWRITE_TAC[BEAL_CYCLIC_GAIN_CONT_MIN; BEAL_CYCLIC_GAIN_CONT_LMUL;
              BEAL_CYCLIC_INTEGRAL_EXP_NEG] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MIN; REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "cross" (fun th ->
    REWRITE_TAC[REAL_SUB_LDISTRIB; th; REAL_NEG_0; REAL_EXP_0;
                REAL_MUL_RID]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`a:real`; `&0:real`; `b:real`;
                 `\t:real. min w (x * exp(--t))`]
    BEAL_CYCLIC_INTERVAL_INTEGRAL_ADD) THEN
  REWRITE_TAC[BEAL_CYCLIC_GAIN_CONT_MIN] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_CYCLIC_CREDIBLE_ZERO = prove
 (`!(fl:beal_flag) (q:real) (sg:real) (g:real).
        &1 < q /\
        beal_spectral_flag_w fl = &0 /\ beal_spectral_flag_d fl <= &0 /\
        g <= beal_spectral_flag_d fl
        ==> beal_cyclic_credible fl sg q g`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_cyclic_credible;
    BEAL_CYCLIC_PSI_FREQ; REAL_MUL_LZERO; REAL_SUB_RZERO; REAL_LT_REFL;
    REAL_MUL_RZERO] THEN
  SUBGOAL_THEN
   `!t:real. min (&0) (min (&2 * beal_spectral_flag_c fl * exp(--t))
                           (beal_spectral_flag_d fl * exp(--t))) =
             beal_spectral_flag_d fl * exp(--t)`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `t:real` THEN
    MP_TAC(ISPECL [`beal_spectral_flag_c fl`; `exp(--t)`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`--(beal_spectral_flag_d fl)`; `exp(--t)`]
      REAL_LE_MUL) THEN
    REWRITE_TAC[BEAL_SPECTRAL_FLAG_C_NONNEG; REAL_EXP_POS_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--(log q) <= &0 /\ &0 < q` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `q:real` LOG_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_GAIN_EXP_NEG_LE; REAL_NEG_NEG; REAL_NEG_0;
               REAL_EXP_0; EXP_LOG] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; BEAL_SPECTRAL_FLAG_C_NONNEG;
      SQRT_POS_LE];
    ONCE_REWRITE_TAC[REAL_ARITH `x * g <= &0 <=> &0 <= x * --g`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

let BEAL_CYCLIC_PSI_SPLIT = prove
 (`!(fl:beal_flag) (q:real).
        &1 < q
        ==> beal_spectral_flag_psi fl (beal_cyclic_freq q) =
            (real_integral (real_interval[--(log q),&0])
               (\t. min (beal_spectral_flag_w fl)
                        (beal_spectral_flag_d fl * exp(--t))) +
             real_integral (real_interval[--(log q),&0])
               (\t. min (beal_spectral_flag_w fl)
                        ((&2 * beal_spectral_flag_c fl -
                          beal_spectral_flag_d fl) * exp(--t)))) -
            log q * beal_spectral_flag_w fl`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CYCLIC_PSI_FREQ] THEN
  SUBGOAL_THEN `--(log q) <= &0` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:real` LOG_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_D_LE) THEN
  SPEC_TAC(`beal_spectral_flag_d fl`,`d:real`) THEN
  SPEC_TAC(`beal_spectral_flag_c fl`,`c:real`) THEN
  SPEC_TAC(`beal_spectral_flag_w fl`,`w:real`) THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `real_integral (real_interval[--(log q),&0]) (\t. (min w
    (d * exp(--t)) + min w ((&2 * c - d) * exp(--t))) - w)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `t:real` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`d:real`; `c:real`; `exp(--t)`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real. min w (d * exp(--t)) + min w ((&2 * c - d) * exp(--t))`;
    `\t:real. (w:real)`; `real_interval[--(log q),&0]`]
   REAL_INTEGRAL_SUB) THEN
  MP_TAC(ISPECL
   [`\t:real. min w (d * exp(--t))`;
    `\t:real. min w ((&2 * c - d) * exp(--t))`;
    `real_interval[--(log q),&0]`] REAL_INTEGRAL_ADD) THEN
  MP_TAC(ISPECL
   [`\t:real. min w (d * exp(--t))`;
    `\t:real. min w ((&2 * c - d) * exp(--t))`;
    `real_interval[--(log q),&0]`] REAL_INTEGRABLE_ADD) THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS; BEAL_CYCLIC_GAIN_CONT_MIN;
    REAL_INTEGRABLE_CONST; REAL_INTEGRAL_CONST] THEN
  REPEAT DISCH_TAC THEN REAL_ARITH_TAC);;

let beal_cyclic_chosen_w = new_definition
 `beal_cyclic_chosen_w (q:real) (sg:real) (c:real) (d:real) =
        exp(--sg / &2) * sqrt q * sqrt(d * (&2 * c - d))`;;

(* The chosen w is nonnegative (the hypotheses: see the header) *)
let BEAL_CYCLIC_CHOSEN_W_NONNEG = prove
 (`!(q:real) (sg:real) (c:real) (d:real).
        &0 <= q /\ &0 <= d * (&2 * c - d)
        ==> &0 <= beal_cyclic_chosen_w q sg c d`,
  ASM_SMT_TAC[beal_cyclic_chosen_w; REAL_LE_MUL; REAL_EXP_POS_LE;
    SQRT_POS_LE]);;

(* The real arithmetic of BEAL_CYCLIC_CREDIBLE_CHOSEN (0 < d): i1, i2 stand  *)
(* for the two integrals of BEAL_CYCLIC_PSI_SPLIT, bounded below by          *)
(* BEAL_CYCLIC_INTEGRAL_MIN                                                  *)
let BEAL_CYCLIC_GAIN_CHOSEN_REAL = prove
 (`!(q:real) (sg:real) (g:real) (w:real) (c:real) (d:real) (i1:real)
    (i2:real).
        &1 < q /\ &0 <= sg /\ &0 <= c /\ d <= c /\ &0 < d /\
        w = exp(--sg / &2) * sqrt q * sqrt(d * (&2 * c - d)) /\
        g <= &2 * (exp(--sg / &2) * sqrt q * sqrt(d * (&2 * c - d)) - c) /
             (q - &1) /\
        (&0 < w ==> (log d - log w - --(log q)) * w + w - d <= i1) /\
        (&0 < w
         ==> (log(&2 * c - d) - log w - --(log q)) * w + w - (&2 * c - d)
             <= i2)
        ==> (q - &1) * g <= ((i1 + i2) - log q * w) - w * sg /\
            (&0 < w ==> &0 <= sg) /\
            w <= sqrt q * exp(--sg / &2) * c /\
            (q - &1) * g <= &2 * (&1 - &1 / sqrt q) * w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < q /\ &0 < q - &1 /\ &0 < &2 * c - d`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(d * (&2 * c - d))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(d * (&2 * c - d)) <= c` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `c - d:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(q - &1) * g <= &2 * (w - c)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < w` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `w <= sqrt q * exp(--sg / &2) * c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ARITH `(e:real) * s * r <= s * e * c <=> (e * s) * r
      <= (e * s) * c`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log w = --sg / &2 + log q / &2 + (log d + log(&2 * c - d)) / &2`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_MUL; LOG_EXP; LOG_SQRT; REAL_LT_MUL;
                 REAL_EXP_POS_LT];
    ALL_TAC] THEN
  UNDISCH_THEN
   `w = exp (--sg / &2) * sqrt q * sqrt (d * (&2 * c - d))` (K ALL_TAC) THEN
  SUBGOAL_THEN `&1 / sqrt q * w <= c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&1 / s * w = w / s`; REAL_LE_LDIV_EQ] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `(w:real) <= x ==> x <= y ==> w <= y`)) THEN
    REWRITE_TAC[REAL_ARITH
     `s * e * c <= c * s <=> s * e * c <= s * &1 * c`] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_0;
      REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BEAL_CYCLIC_CREDIBLE_CHOSEN = prove
 (`!(fl:beal_flag) (q:real) (sg:real) (g:real).
        &1 < q /\ &0 <= sg /\
        beal_spectral_flag_w fl =
        beal_cyclic_chosen_w q sg (beal_spectral_flag_c fl)
                                  (beal_spectral_flag_d fl) /\
        &0 <= beal_spectral_flag_d fl /\
        g <= beal_cyclic_shape_score q sg (beal_spectral_flag_c fl)
                                          (beal_spectral_flag_d fl)
        ==> beal_cyclic_credible fl sg q g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_chosen_w; beal_cyclic_shape_score] THEN
  ASM_CASES_TAC `beal_spectral_flag_d fl = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; SQRT_0; REAL_MUL_RZERO] THEN
    STRIP_TAC THEN MATCH_MP_TAC BEAL_CYCLIC_CREDIBLE_ZERO THEN
    ASM_SMT_TAC[REAL_LE_DIV; BEAL_SPECTRAL_FLAG_C_NONNEG];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_SPECTRAL_FLAG_D_LE; LOG_POS_LT; beal_cyclic_credible;
    BEAL_CYCLIC_PSI_SPLIT; BEAL_CYCLIC_GAIN_CHOSEN_REAL;
    BEAL_CYCLIC_INTEGRAL_MIN;
    BEAL_CYCLIC_INTERVAL_INTEGRAL_LE]);;

type_invention_error := false;;
