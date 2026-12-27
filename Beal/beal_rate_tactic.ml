(* ========================================================================= *)
(* The tactic BEAL_RATES_TAC, which proves a comparison (<=, <, = over the   *)
(* reals or the naturals) between expressions in the powers of a large       *)
(* rate by interval arithmetic on the ladder of the rate, from the           *)
(* inequalities among the assumptions and in a list of theorems given.       *)
(*                                                                           *)
(* The tactic is written in OCaml in this file:                              *)
(*                                                                           *)
(*   BEAL_RATES_TAC : thm list -> tactic                                     *)
(*       proves a goal x <= y, x < y, x = y (also >=, >) over real or num    *)
(*       from the inequalities among the assumptions of the goal and the     *)
(*       theorems given; the scale is a variable of type beal_rate free in   *)
(*       the goal or the assumptions (each is tried, the last introduced     *)
(*       first).                                                             *)
(*   BEAL_RATES_SCALE_TAC : term -> thm list -> tactic                       *)
(*       the same; the scale s:beal_rate is given.                           *)
(*   BEAL_RATES_RULE : term -> thm list -> term -> thm                       *)
(*       BEAL_RATES_RULE s ths tm returns the comparison tm from the         *)
(*       theorems ths alone; its hypotheses are those of ths.                *)
(*   BEAL_RATE_TACTIC_ONLY_TAC : term -> thm list -> tactic                  *)
(*       as BEAL_RATES_SCALE_TAC, but the assumptions are not used.          *)
(*   BEAL_RATE_TACTIC_EXPLAIN_TAC : term -> thm list -> tactic               *)
(*       prints the boxes of ALL sub-expressions (goal and facts) for the    *)
(*       scale given, proof or not; leaves the goal as it is.                *)
(*   beal_rate_tactic_verbose : bool ref (true)   print a report on failure  *)
(*   beal_rate_tactic_report_limit : int ref (60) nodes listed in a report   *)
(*   beal_rate_tactic_passes : int ref (8)        passes over the rules      *)
(*                                                                           *)
(* HOW TO USE IT. (Terms are written between ' ' here.)                      *)
(* Goal: a comparison x <= y, x < y, x = y, x >= y, x > y, ~(x <= y),        *)
(* ~(x < y) over real or num, a membership x IN real_interval[a,b] (or the   *)
(* open interval), or a conjunction of such goals (each conjunct is proved   *)
(* separately, from the same facts). Strip the goal first: an implication    *)
(* or a quantifier is not a comparison.                                      *)
(* Facts: the assumptions of the goal (not for BEAL_RATES_RULE and the ONLY  *)
(* tactic) and the theorems given, each split along /\, of the forms above   *)
(* (a membership in a real interval or in a set {x | P x} gives the          *)
(* inequalities it stands for); beta-redexes and let-terms are reduced       *)
(* first. Everything else is ignored: instantiate a quantified hypothesis    *)
(* before giving it. beal_rate_le t s, beal_rate_le s t and beal_rate_lt     *)
(* bound the powers of another rate t.                                       *)
(* Scale: BEAL_RATES_TAC tries the variables of type beal_rate that are      *)
(* free in the goal or the assumptions (first those that occur in no         *)
(* assumption, then those of the assumptions, a variable whose first         *)
(* occurrence is in an older assumption later), then those that occur in     *)
(* the theorems given only. If there is none (a goal without any rate),      *)
(* give the scale with BEAL_RATES_SCALE_TAC.                                 *)
(* What is understood (everything else is an atom, bounded by facts only):   *)
(*   real: numerals &n; + - * / -- inv abs max min; x pow k and x zpow k     *)
(*     for a closed exponent of absolute value at most 256; exp; sqrt;       *)
(*     lib_rlog; log; beal_rate_r t k; casts &m of naturals m.               *)
(*   num: numerals; + - * DIV MAX MIN SUC; m EXP k (closed k <= 256);        *)
(*     beal_rate_n t k; beal_rate_base t; the natural numbers floor x and    *)
(*     ceiling x written num_of_int(int_of_real(floor x)) and                *)
(*     num_of_int(int_of_real(--(floor(--x)))).                              *)
(*   Exponents k of beal_rate_r, beal_rate_n, pow, zpow, EXP: literals or    *)
(*     closed expressions in literals, &, --, + - *, pow (EXP) with          *)
(*     exponent at most 30 (&2 * &10 pow 9); powers of the scale are exact   *)
(*     for abs k <= 10^14.                                                   *)
(* At the edges of the domains of log and sqrt:                              *)
(*   log x is bounded only when the box of x has a positive lower bound      *)
(*     (a fact beal_rate_r s (-- &1) <= x suffices); write lib_rlog x for    *)
(*     the logarithm of a term of unknown sign;                              *)
(*   sqrt x has a lower bound only when the box of x gives &0 <= x; the      *)
(*     upper bound needs nothing;                                            *)
(*   the floor and ceiling forms are bounded only when the box of x gives    *)
(*     &0 <= x.                                                              *)
(* The arithmetic is coarse (a numeral from 2 to 10^30 is between 1 and      *)
(* s^(1/10^6); x - x is not 0; strict facts are used as weak ones, so a      *)
(* reciprocal needs a quantitative lower bound such as                       *)
(* beal_rate_r s (-- &1) <= x, not &0 < x); a variable that occurs without   *)
(* a bound makes its sums and products unbounded, except that an upper       *)
(* bound suffices where it is multiplied by a nonnegative factor; terms      *)
(* are compared up to the names of bound variables only (&2 / x and          *)
(* &2 * inv x are different sub-expressions).                                *)
(*                                                                           *)
(* Worked example 1 (the goal of BEAL_RATES_USE_GE_31).                      *)
(*   g '!g d u tp. &0 <= d /\ d <= beal_rate_r g (&12000) /\                 *)
(*                 tp = beal_rate_r g (&200000) /\ u <= beal_rate_r g (&1)   *)
(*                 ==> &4 * (d + u) <= tp';;                                 *)
(*   e(REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;                             *)
(* The four assumptions are the facts, g is the scale. The boxes found       *)
(* (print them with e(BEAL_RATE_TACTIC_EXPLAIN_TAC 'g:beal_rate' [])):       *)
(*     [1, r(1/1000000)] : &4               r(k) is the scale to the k       *)
(*     [0, r(12000)] : d                    ? is no bound                    *)
(*     [?, r(1)] : u                                                         *)
(*     [?, r(12000000001/1000000)] : d + u                                   *)
(*     [?, r(6000000001/500000)] : &4 * (d + u)                              *)
(*     [r(200000), r(200000)] : tp                                           *)
(* and the goal holds because the upper bound of the left side is below      *)
(* the lower bound of the right side. If the assumption on u is missing      *)
(* the tactic fails with the message BEAL_RATES_TAC: could not bound the     *)
(* goal (scale g: left [?, ?], right [r(200000), r(200000)]) after           *)
(* printing the number of facts found, the boxes of the sub-expressions of   *)
(* the goal and                                                              *)
(*     atoms without a lower or an upper bound:                              *)
(*       [?, ?] : u                                                          *)
(* which names the sub-expression that needs a fact. A theorem               *)
(* hu : |- u <= beal_rate_r g (&1) can be given instead of an assumption:    *)
(* BEAL_RATES_TAC[hu]; a theorem given in which no comparison is found       *)
(* (a quantified one, an implication) is named in the report.                *)
(* Worked example 2 (BEAL_RATES_USE_GE_63; exp, sqrt, a goal with >=, the    *)
(* rule).                                                                    *)
(*   BEAL_RATES_RULE 'g:beal_rate' [ASSUME 'beal_rate_r g (-- &1) <= c']     *)
(*     'beal_rate_r g (-- &1000000) >=                                       *)
(*      exp(--c * sqrt(beal_rate_r g (&48000)))'                             *)
(* returns beal_rate_r g (-- &1) <= c |- beal_rate_r g (-- &1000000) >= ...  *)
(* with the boxes                                                            *)
(*     [r(-1), ?] : c                                                        *)
(*     [r(24000), r(24000)] : sqrt (beal_rate_r g (&48000))                  *)
(*     [?, -r(23999)] : --c * sqrt (beal_rate_r g (&48000))                  *)
(*     [0, exp(-r(23999))] : exp (--c * sqrt (beal_rate_r g (&48000)))       *)
(*     [r(-1000000), r(-1000000)] : beal_rate_r g (-- &1000000)              *)
(* (beyond the powers s^k, abs k <= 10^14, the ladder continues with         *)
(* iterated exponentials, printed exp(r(k)), exp(-r(k)), exp(exp(r(k)))).    *)
(*                                                                           *)
(* How it works. Every sub-expression of the goal and of the facts is a      *)
(* node with a certificate A |- beal_rate_ladder_fits s x (l,u), the box     *)
(* (l,u) in normal form; the rules are the lemmas BEAL_RATE_LADDER_FITS_...  *)
(* of Beal/beal_rate_pair.ml and of this file, applied forward (and          *)
(* backward through --, abs, inv, exp, log), and the facts x <= y            *)
(* (BEAL_RATE_LADDER_FITS_BELOW, _FITS_ABOVE); the boxes are computed by     *)
(* beal_rate_tactic_eval (Beal/beal_rate_tactic_eval.ml), an evaluator of    *)
(* the definitions of Beal/beal_rate_ladder.ml, Beal/beal_rate_upper.ml and  *)
(* Beal/beal_rate_pair.ml on integer literals (0.2 to 2 ms for an            *)
(* operation, results remembered); Parts 2 to 5 are below; at most 8         *)
(* passes over the rules, each followed by the test of the goal              *)
(* (BEAL_RATE_LADDER_FITS_LE, _FITS_LT). Speed: the 22 acceptance tests      *)
(* take 1.3 to 42 ms each from an empty table of evaluations (0.26 s         *)
(* together; 0.13 s in sequence, as in this file, where they share           *)
(* evaluations; 1 to 3 ms for a goal that is repeated); a sum of 200         *)
(* products with 600 facts takes 0.26 s.                                     *)
(*                                                                           *)
(* What the file states.                                                     *)
(* - Lemmas of the tactic for signs, log and sqrt:                           *)
(*   BEAL_RATE_LADDER_FITS_NONNEG, _FITS_POS (signs read off a box),         *)
(*   _FITS_SQRT_UPPER (the upper bound of sqrt x without a sign condition),  *)
(*   _FITS_LOG_OF_POS, _FITS_LOG_BACK_OF_POS (log x for 0 < x; the lemmas    *)
(*   of Beal/beal_rate_pair.ml are about lib_rlog); two lemmas of the        *)
(*   tactic itself, BEAL_RATE_TACTIC_LT_SUC_LE and                           *)
(*   BEAL_RATE_TACTIC_LT_IMP_LE.                                             *)
(* - ACCEPTANCE TESTS: 22 goals of the files that use the tactic, with       *)
(*   their quantities (state depths, band data, margins, sums over primes,   *)
(*   ...) replaced by variables and the inequalities that the tactic needs   *)
(*   as hypotheses: BEAL_RATES_USE_GE_... (used in                           *)
(*   Beal/beal_spectral_bound_global_estimate.ml), BEAL_RATES_USE_FEE_...    *)
(*   (Beal/beal_calibration_fee.ml), BEAL_RATES_USE_TAPER_...                *)
(*   (Beal/beal_calibration_taper.ml). Each is proved BY THE TACTIC          *)
(*   (REPEAT STRIP_TAC THEN BEAL_RATES_TAC[], and BEAL_RATES_SCALE_TAC for   *)
(*   BEAL_RATES_USE_GE_116).                                                 *)
(*                                                                           *)
(* In the tests: the powers of the rate g are beal_rate_r g (&k) or          *)
(* (-- &k) and beal_rate_n g k; a membership in a closed interval is         *)
(* a <= x /\ x <= b; casts of naturals are explicit; the logarithm of a      *)
(* positive band endpoint is log (BEAL_RATES_USE_GE_78_A, _GE_78_B); sqrt    *)
(* is applied to a power of the rate (BEAL_RATES_USE_GE_63).                 *)
(* Inputs: Beal/beal_rate.ml, Beal/beal_rate_ladder.ml,                      *)
(* Beal/beal_rate_upper.ml, Beal/beal_rate_pair.ml, and                      *)
(* Beal/beal_rate_tactic_eval.ml (Part 1 of the tactic, the evaluator of     *)
(* boxes).                                                                   *)
(* Used in Beal/beal_spectral_bound_global_estimate.ml,                      *)
(* Beal/beal_calibration_fee.ml, Beal/beal_calibration_taper.ml,             *)
(* Beal/beal_calibration_sweep_noise.ml, Beal/beal_width_reduction.ml.       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_rate.ml";;
needs "Beal/beal_rate_ladder.ml";;
needs "Beal/beal_rate_upper.ml";;
needs "Beal/beal_rate_pair.ml";;
needs "Beal/beal_rate_tactic_eval.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the tactic for signs, log and sqrt.                             *)
(* ------------------------------------------------------------------------- *)

(* a box whose lower bound is at most zero holds a nonnegative number *)
let BEAL_RATE_LADDER_FITS_NONNEG = prove
 (`!s x a. beal_rate_ladder_fits s x a /\
           beal_rate_ladder_box_le beal_rate_ladder_box_zero a
           ==> &0 <= x`,
  MESON_TAC[BEAL_RATE_LADDER_FITS_LE; BEAL_RATE_LADDER_FITS_ZERO]);;

(* a box with a negative rung as lower bound holds a positive number *)
let BEAL_RATE_LADDER_FITS_POS = prove
 (`!s x a. beal_rate_ladder_fits s x a /\
           beal_rate_ladder_box_lt beal_rate_ladder_box_zero a
           ==> &0 < x`,
  MESON_TAC[BEAL_RATE_LADDER_FITS_LT; BEAL_RATE_LADDER_FITS_ZERO]);;

(* the upper bound of sqrt x needs no sign condition (the lower bound does:  *)
(* BEAL_RATE_LADDER_FITS_SQRT)                                               *)
let BEAL_RATE_LADDER_FITS_SQRT_UPPER = prove
 (`!s x a. beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s (sqrt x)
                 (Beal_rate_ladder_u_any,beal_rate_ladder_u_sqrt_u (SND a))`,
  SIMP_TAC[beal_rate_ladder_fits; beal_rate_ladder_u_b;
            BEAL_RATE_LADDER_U_B_SQRT_U]);;

(* the logarithm log of a positive number *)
let BEAL_RATE_LADDER_FITS_LOG_OF_POS = prove
 (`!s x a. &0 < x /\ beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s (log x) (beal_rate_ladder_box_log_nn a)`,
  ASM_SMT_TAC[LIB_RLOG_POS; BEAL_RATE_LADDER_FITS_LOG_NN]);;

(* from a box of log x back to a box of the positive number x *)
let BEAL_RATE_LADDER_FITS_LOG_BACK_OF_POS = prove
 (`!s x a. &0 < x /\ beal_rate_ladder_fits s (log x) a
           ==> beal_rate_ladder_fits s x
                 (SND(beal_rate_ladder_box_exp a),
                  SND(beal_rate_ladder_box_exp a))`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_FITS_LOG_BACK; LIB_RLOG_POS]);;

(* ------------------------------------------------------------------------- *)
(* Part 2. The lemmas BEAL_RATE_LADDER_FITS_... as inference steps. A        *)
(* certificate of a real term x is a theorem                                 *)
(* A |- beal_rate_ladder_fits s x (l,u) with the box in normal form.         *)
(* ------------------------------------------------------------------------- *)

let beal_rate_tactic_prep th =
  let vs,_ = strip_forall(concl th) in
  vs,PURE_REWRITE_RULE[IMP_CONJ] (SPEC_ALL th);;

(* instantiate the variables of a prepared lemma, discharge its premises *)
let beal_rate_tactic_apply (vs,th) args prems =
  rev_itlist (fun p th -> MP th p) prems (INST (zip args vs) th);;

(* evaluate the box of a certificate *)
let beal_rate_tactic_norm th =
  let tm = concl th in
  let b = rand tm in
  if beal_rate_tactic_is_box b then th
  else EQ_MP (AP_TERM (rator tm) (beal_rate_tactic_eval b)) th;;

let beal_rate_tactic_step lem args prems =
  beal_rate_tactic_norm (beal_rate_tactic_apply lem args prems);;

let beal_rate_tactic_box th = rand(concl th);;

let BEAL_RATE_TACTIC_LT_SUC_LE = prove
 (`!m n:num. m < n ==> SUC m <= n`,
  REWRITE_TAC[LE_SUC_LT]);;

let BEAL_RATE_TACTIC_LT_IMP_LE = prove
 (`!s t. beal_rate_lt s t ==> beal_rate_le s t`,
  SIMP_TAC[BEAL_RATE_LT_LE]);;

(* the initial certificates, with the boxes in normal form *)
let beal_rate_tactic_l_any,beal_rate_tactic_l_nat_nn =
  let norm th =
    let vs,_ = strip_forall(concl th) in
    vs,beal_rate_tactic_norm(SPEC_ALL th) in
  norm BEAL_RATE_LADDER_FITS_ANY,norm BEAL_RATE_LADDER_FITS_NAT_NN;;

let beal_rate_tactic_l_inter = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_INTER
and beal_rate_tactic_l_above = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_ABOVE
and beal_rate_tactic_l_below = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_BELOW
and beal_rate_tactic_l_le = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_LE
and beal_rate_tactic_l_lt = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_LT
and beal_rate_tactic_l_neg = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NEG
and beal_rate_tactic_l_add = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_ADD
and beal_rate_tactic_l_sub = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_SUB
and beal_rate_tactic_l_mul = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_MUL
and beal_rate_tactic_l_inv = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_INV
and beal_rate_tactic_l_div = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_DIV
and beal_rate_tactic_l_max = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_MAX
and beal_rate_tactic_l_min = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_MIN
and beal_rate_tactic_l_abs = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_ABS
and beal_rate_tactic_l_sq = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_SQ
and beal_rate_tactic_l_exp = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_EXP
and beal_rate_tactic_l_log = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_LOG
and beal_rate_tactic_l_sqrt = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_SQRT
and beal_rate_tactic_l_sqrt_upper = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_SQRT_UPPER
and beal_rate_tactic_l_log_of_pos = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_LOG_OF_POS
and beal_rate_tactic_l_log_back_of_pos = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_LOG_BACK_OF_POS
and beal_rate_tactic_l_nonneg = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NONNEG
and beal_rate_tactic_l_pos = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_POS
and beal_rate_tactic_l_neg_back = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NEG_BACK
and beal_rate_tactic_l_abs_back = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_ABS_BACK
and beal_rate_tactic_l_exp_back = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_EXP_BACK
and beal_rate_tactic_l_inv_back = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_INV_BACK
and beal_rate_tactic_l_log_back = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_LOG_BACK
and beal_rate_tactic_l_pow_zero = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_POW_ZERO
and beal_rate_tactic_l_pow_one = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_POW_ONE
and beal_rate_tactic_l_pow_double = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_POW_DOUBLE
and beal_rate_tactic_l_pow_odd = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_POW_ODD
and beal_rate_tactic_l_zpow_nat = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_ZPOW_NAT
and beal_rate_tactic_l_zpow_neg = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_ZPOW_NEG
and beal_rate_tactic_l_floor = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_FLOOR
and beal_rate_tactic_l_ceil = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_CEIL
and beal_rate_tactic_l_lit = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_LIT
and beal_rate_tactic_l_nat_add = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NAT_ADD
and beal_rate_tactic_l_nat_succ = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NAT_SUCC
and beal_rate_tactic_l_nat_sub = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NAT_SUB
and beal_rate_tactic_l_nat_mul = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NAT_MUL
and beal_rate_tactic_l_nat_min = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NAT_MIN
and beal_rate_tactic_l_nat_max = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NAT_MAX
and beal_rate_tactic_l_nat_div = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NAT_DIV
and beal_rate_tactic_l_nat_pow = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_NAT_POW
and beal_rate_tactic_l_home = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_HOME
and beal_rate_tactic_l_foreign = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_FOREIGN
and beal_rate_tactic_l_smaller = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_SMALLER
and beal_rate_tactic_l_larger = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_LARGER
and beal_rate_tactic_l_via_n = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_VIA_N
and beal_rate_tactic_l_via_base = beal_rate_tactic_prep BEAL_RATE_LADDER_FITS_VIA_BASE
and beal_rate_tactic_l_n_to_le = beal_rate_tactic_prep BEAL_RATE_LADDER_HELPER_N_TO_LE
and beal_rate_tactic_l_n_to_eq = beal_rate_tactic_prep BEAL_RATE_LADDER_HELPER_N_TO_EQ
and beal_rate_tactic_l_n_of_le = beal_rate_tactic_prep BEAL_RATE_LADDER_HELPER_N_OF_LE
and beal_rate_tactic_l_n_of_lt = beal_rate_tactic_prep BEAL_RATE_LADDER_HELPER_N_OF_LT
and beal_rate_tactic_l_n_of_eq = beal_rate_tactic_prep BEAL_RATE_LADDER_HELPER_N_OF_EQ
and beal_rate_tactic_l_to_le = beal_rate_tactic_prep REAL_LT_IMP_LE
and beal_rate_tactic_l_eq_to_le = beal_rate_tactic_prep REAL_EQ_IMP_LE
and beal_rate_tactic_l_eq_to_ge = beal_rate_tactic_prep BEAL_RATE_LADDER_HELPER_EQ_TO_GE
and beal_rate_tactic_l_eq_of_le = beal_rate_tactic_prep BEAL_RATE_LADDER_HELPER_EQ_OF_LE
and beal_rate_tactic_l_lt_imp_le = beal_rate_tactic_prep LT_IMP_LE
and beal_rate_tactic_l_lt_suc_le =
      beal_rate_tactic_prep BEAL_RATE_TACTIC_LT_SUC_LE;;

(* the sign of x read off its certificate: |- &0 <= x, |- &0 < x *)
let beal_rate_tactic_nonneg,beal_rate_tactic_pos =
  let le0 = `beal_rate_ladder_box_le beal_rate_ladder_box_zero`
  and lt0 = `beal_rate_ladder_box_lt beal_rate_ladder_box_zero` in
  let sign lem p th =
    let tm = concl th in
    let a = rand tm and x = rand(rator tm) and s = rand(rator(rator tm)) in
    match beal_rate_tactic_holds (mk_comb(p,a)) with
      Some pth -> Some(beal_rate_tactic_apply lem [s; x; a] [th; pth])
    | None -> None in
  sign beal_rate_tactic_l_nonneg le0,sign beal_rate_tactic_l_pos lt0;;

(* closed exponents: |- k = literal for a small closed integer (natural)     *)
(* expression k (literals, casts, negation, + - *, powers with exponent at   *)
(* most 30, absolute values below 2^128)                                     *)
let beal_rate_tactic_small_int,beal_rate_tactic_small_num =
  let lim = pow2 128 and n30 = Num.num_of_int 30 in
  let safe n = if abs_num n </ lim then n else failwith "small" in
  let rec val_int tm =
    if is_intconst tm then safe(dest_intconst tm) else
    match tm with
      Comb(Const("int_of_num",_),n) -> val_num n
    | Comb(Const("int_neg",_),x) -> safe(minus_num(val_int x))
    | Comb(Comb(Const("int_add",_),x),y) -> safe(val_int x +/ val_int y)
    | Comb(Comb(Const("int_sub",_),x),y) -> safe(val_int x -/ val_int y)
    | Comb(Comb(Const("int_mul",_),x),y) -> safe(val_int x */ val_int y)
    | Comb(Comb(Const("int_pow",_),x),n) ->
        let m = val_num n in
        if m >/ n30 then failwith "small"
        else safe(power_num (val_int x) m)
    | _ -> failwith "small"
  and val_num tm =
    if is_numeral tm then safe(dest_numeral tm) else
    match tm with
      Comb(Comb(Const("+",_),x),y) -> safe(val_num x +/ val_num y)
    | Comb(Comb(Const("-",_),x),y) ->
        let d = val_num x -/ val_num y in
        safe(if d </ num_0 then num_0 else d)
    | Comb(Comb(Const("*",_),x),y) -> safe(val_num x */ val_num y)
    | Comb(Comb(Const("EXP",_),x),n) ->
        let m = val_num n in
        if m >/ n30 then failwith "small"
        else safe(power_num (val_num x) m)
    | _ -> failwith "small" in
  let small_int k =
    if is_intconst k then REFL k else
    let v = val_int k in
    let th = (NUM_REDUCE_CONV THENC INT_REDUCE_CONV) k in
    if rand(concl th) = mk_intconst v then th else failwith "small"
  and small_num k =
    if is_numeral k then REFL k else
    let v = val_num k in
    let th = NUM_REDUCE_CONV k in
    if rand(concl th) = mk_numeral v then th else failwith "small" in
  small_int,small_num;;

(* certificate of x pow n from the certificate a of x *)
let beal_rate_tactic_pow =
  let fix = CONV_RULE(RATOR_CONV(RAND_CONV(RAND_CONV NUM_REDUCE_CONV))) in
  let rec pow s x a n =
    if n = 0 then beal_rate_tactic_step beal_rate_tactic_l_pow_zero [s; x] []
    else if n = 1 then
      beal_rate_tactic_step beal_rate_tactic_l_pow_one
        [s; x; beal_rate_tactic_box a] [a]
    else if n = 2 then
      beal_rate_tactic_step beal_rate_tactic_l_sq
        [s; x; beal_rate_tactic_box a] [a]
    else
      let k = n / 2 in
      let b = pow s x a k in
      let kt = mk_small_numeral k in
      if n mod 2 = 0 then
        fix(beal_rate_tactic_step beal_rate_tactic_l_pow_double
              [s; x; kt; beal_rate_tactic_box b] [b])
      else
        fix(beal_rate_tactic_step beal_rate_tactic_l_pow_odd
              [s; x; kt; beal_rate_tactic_box a; beal_rate_tactic_box b]
              [a; b]) in
  pow;;

(* ------------------------------------------------------------------------- *)
(* Part 3. The graph of sub-expressions and the propagation rules.           *)
(* ------------------------------------------------------------------------- *)

type beal_rate_tactic_rule =
  { rout : int;                       (* the node whose box the rule improves *)
    rdeps : int list;                 (* the nodes it reads *)
    reval : thm array -> thm;         (* a certificate of the node rout *)
    mutable rlast : thm list };;      (* the certificates read last time *)

type beal_rate_tactic_graph =
  { gscale : term;                            (* the scale s *)
    gcmp : (term * (bool * thm)) list;        (* t, (T, |- beal_rate_le t s) *)
                                              (* or (F, |- beal_rate_le s t) *)
    mutable gsize : int;                      (* number of nodes *)
    mutable greal : term list;                (* their real terms, reversed *)
    mutable ginit : thm list;                 (* initial certificates, rev. *)
    mutable gatoms : int list;                (* nodes without a rule *)
    mutable grules : beal_rate_tactic_rule list;       (* reversed *)
    gmemo : (int,term * int) Hashtbl.t };;    (* term as written -> node *)

(* hash of a term up to the names of bound variables, to a fixed depth *)
let beal_rate_tactic_hash =
  let rec h d env tm =
    if d = 0 then 1 else
    match tm with
      Var(v,_) -> if mem tm env then 2 else Hashtbl.hash v
    | Const(c,_) -> Hashtbl.hash c
    | Comb(f,x) ->
        (h (d - 1) env f * 65599 + h (d - 1) env x * 31 + 7) land 0x3fffffff
    | Abs(v,b) -> (h (d - 1) (v::env) b * 3 + 11) land 0x3fffffff in
  h 10 [];;

let beal_rate_tactic_find g e =
  snd(find (fun (e',_) -> aconv e e')
           (Hashtbl.find_all g.gmemo (beal_rate_tactic_hash e)));;

let beal_rate_tactic_remember g e i =
  Hashtbl.add g.gmemo (beal_rate_tactic_hash e) (e,i);;

let beal_rate_tactic_node g e x init =
  let i = g.gsize in
  g.gsize <- i + 1; g.greal <- x :: g.greal; g.ginit <- init :: g.ginit;
  beal_rate_tactic_remember g e i; i;;

let beal_rate_tactic_rule g out deps f =
  g.grules <- {rout = out; rdeps = deps; reval = f; rlast = [TRUTH]} ::
              g.grules;;

(* replace the exponent literal in a certificate of x pow k, x zpow k,       *)
(* beal_rate_r t k (path: the conversional reaching the exponent) by the     *)
(* closed expression it was computed from                                    *)
let beal_rate_tactic_unreduce path kth th =
  let l,r = dest_eq(concl kth) in
  if l == r then th
  else CONV_RULE(RATOR_CONV(RAND_CONV(path(K(SYM kth))))) th;;

(* certificate of beal_rate_r t k, k an integer literal *)
let beal_rate_tactic_rate =
  let home_ok = `beal_rate_ladder_box_home_ok` in
  fun g t k ->
    let s = g.gscale in
    match beal_rate_tactic_holds (mk_comb(home_ok,k)) with
      Some ok ->
        if aconv t s then
          beal_rate_tactic_step beal_rate_tactic_l_home [s; k] [ok]
        else
         (match (try Some(snd(find (fun (t',_) -> aconv t t') g.gcmp))
                 with Failure _ -> None) with
            Some(true,h) ->
              beal_rate_tactic_step beal_rate_tactic_l_smaller
                [s; t; k] [ok; h]
          | Some(false,h) ->
              beal_rate_tactic_step beal_rate_tactic_l_larger
                [s; t; k] [ok; h]
          | None ->
              beal_rate_tactic_step beal_rate_tactic_l_foreign [s; t; k] [])
    | None -> beal_rate_tactic_step beal_rate_tactic_l_foreign [s; t; k] [];;

let rec beal_rate_tactic_parse_real g e =
  try beal_rate_tactic_find g e with Failure _ ->
  let s = g.gscale in
  let fresh() =
    beal_rate_tactic_node g e e
      (beal_rate_tactic_apply beal_rate_tactic_l_any [s; e] []) in
  let atom() = let i = fresh() in g.gatoms <- i :: g.gatoms; i in
  let unary lem back x =
    let ix = beal_rate_tactic_parse_real g x in
    let i = fresh() in
    beal_rate_tactic_rule g i [ix] (fun t ->
      beal_rate_tactic_step lem [s; x; beal_rate_tactic_box t.(ix)] [t.(ix)]);
    (match back with
       Some blem ->
         beal_rate_tactic_rule g ix [i] (fun t ->
           beal_rate_tactic_step blem
             [s; x; beal_rate_tactic_box t.(i)] [t.(i)])
     | None -> ());
    i in
  let binary lem x y =
    let ix = beal_rate_tactic_parse_real g x in
    let iy = beal_rate_tactic_parse_real g y in
    let i = fresh() in
    beal_rate_tactic_rule g i [ix; iy] (fun t ->
      beal_rate_tactic_step lem
        [s; x; y; beal_rate_tactic_box t.(ix); beal_rate_tactic_box t.(iy)]
        [t.(ix); t.(iy)]);
    i in
  let small f k = try Some(f k) with Failure _ -> None in
  match e with
    Comb(Const("real_of_num",_),n) ->
      let i = beal_rate_tactic_parse_num g n in
      beal_rate_tactic_remember g e i; i
  | Comb(Comb(Const("beal_rate_r",_),t),k) ->
     (match small beal_rate_tactic_small_int k with
        Some kth ->
          let c = beal_rate_tactic_unreduce RAND_CONV kth
                    (beal_rate_tactic_rate g t (rand(concl kth))) in
          let i = fresh() in
          beal_rate_tactic_rule g i [] (fun t -> c); i
      | None -> atom())
  | Comb(Const("real_neg",_),x) ->
      unary beal_rate_tactic_l_neg (Some beal_rate_tactic_l_neg_back) x
  | Comb(Comb(Const("real_mul",_),x),y) -> binary beal_rate_tactic_l_mul x y
  | Comb(Comb(Const("real_add",_),x),y) -> binary beal_rate_tactic_l_add x y
  | Comb(Comb(Const("real_sub",_),x),y) -> binary beal_rate_tactic_l_sub x y
  | Comb(Comb(Const("real_div",_),x),y) -> binary beal_rate_tactic_l_div x y
  | Comb(Comb(Const("real_max",_),x),y) -> binary beal_rate_tactic_l_max x y
  | Comb(Comb(Const("real_min",_),x),y) -> binary beal_rate_tactic_l_min x y
  | Comb(Const("real_inv",_),x) ->
      unary beal_rate_tactic_l_inv (Some beal_rate_tactic_l_inv_back) x
  | Comb(Const("real_abs",_),x) ->
      unary beal_rate_tactic_l_abs (Some beal_rate_tactic_l_abs_back) x
  | Comb(Const("exp",_),x) ->
      unary beal_rate_tactic_l_exp (Some beal_rate_tactic_l_exp_back) x
  | Comb(Const("lib_rlog",_),x) ->
      unary beal_rate_tactic_l_log (Some beal_rate_tactic_l_log_back) x
  | Comb(Const("log",_),x) ->
      (* the HOL logarithm: only when the box of x certifies &0 < x *)
      let ix = beal_rate_tactic_parse_real g x in
      let i = fresh() in
      beal_rate_tactic_rule g i [ix] (fun t ->
        match beal_rate_tactic_pos t.(ix) with
          Some pth ->
            beal_rate_tactic_step beal_rate_tactic_l_log_of_pos
              [s; x; beal_rate_tactic_box t.(ix)] [pth; t.(ix)]
        | None -> t.(i));
      beal_rate_tactic_rule g ix [i; ix] (fun t ->
        match beal_rate_tactic_pos t.(ix) with
          Some pth ->
            beal_rate_tactic_step beal_rate_tactic_l_log_back_of_pos
              [s; x; beal_rate_tactic_box t.(i)] [pth; t.(i)]
        | None -> t.(ix));
      i
  | Comb(Const("sqrt",_),x) ->
      (* lower bound only when the box of x certifies &0 <= x *)
      let ix = beal_rate_tactic_parse_real g x in
      let i = fresh() in
      beal_rate_tactic_rule g i [ix] (fun t ->
        match beal_rate_tactic_nonneg t.(ix) with
          Some pth ->
            beal_rate_tactic_step beal_rate_tactic_l_sqrt
              [s; x; beal_rate_tactic_box t.(ix)] [pth; t.(ix)]
        | None ->
            beal_rate_tactic_step beal_rate_tactic_l_sqrt_upper
              [s; x; beal_rate_tactic_box t.(ix)] [t.(ix)]);
      i
  | Comb(Comb(Const("real_pow",_),x),k) ->
     (match small beal_rate_tactic_small_num k with
        Some kth when dest_numeral(rand(concl kth)) <=/ Num.num_of_int 256 ->
          let n = Num.int_of_num(dest_numeral(rand(concl kth))) in
          let ix = beal_rate_tactic_parse_real g x in
          let i = fresh() in
          beal_rate_tactic_rule g i [ix] (fun t ->
            beal_rate_tactic_unreduce RAND_CONV kth
              (beal_rate_tactic_pow s x t.(ix) n));
          i
      | _ -> atom())
  | Comb(Comb(Const("real_zpow",_),x),k) ->
     (match small beal_rate_tactic_small_int k with
        Some kth when abs_num(dest_intconst(rand(concl kth))) <=/
                      Num.num_of_int 256 ->
          let v = dest_intconst(rand(concl kth)) in
          let n = Num.int_of_num(abs_num v) in
          let nt = mk_small_numeral n in
          let ix = beal_rate_tactic_parse_real g x in
          let i = fresh() in
          beal_rate_tactic_rule g i [ix] (fun t ->
            let b = beal_rate_tactic_pow s x t.(ix) n in
            beal_rate_tactic_unreduce RAND_CONV kth
             (beal_rate_tactic_step
               (if v </ num_0 then beal_rate_tactic_l_zpow_neg
                else beal_rate_tactic_l_zpow_nat)
               [s; x; nt; beal_rate_tactic_box b] [b]));
          i
      | _ -> atom())
  | _ -> atom()

and beal_rate_tactic_parse_num =
  let real_of_num_tm = `real_of_num` and int_of_num_tm = `int_of_num`
  and int_one = `&1:int` in
  fun g e ->
  try beal_rate_tactic_find g e with Failure _ ->
  let s = g.gscale in
  let fresh() =
    beal_rate_tactic_node g e (mk_comb(real_of_num_tm,e))
      (beal_rate_tactic_apply beal_rate_tactic_l_nat_nn [s; e] []) in
  let atom() = let i = fresh() in g.gatoms <- i :: g.gatoms; i in
  let known c = let i = fresh() in beal_rate_tactic_rule g i [] (fun t -> c); i in
  let binary lem x y =
    let ix = beal_rate_tactic_parse_num g x in
    let iy = beal_rate_tactic_parse_num g y in
    let i = fresh() in
    beal_rate_tactic_rule g i [ix; iy] (fun t ->
      beal_rate_tactic_step lem
        [s; x; y; beal_rate_tactic_box t.(ix); beal_rate_tactic_box t.(iy)]
        [t.(ix); t.(iy)]);
    i in
  (* the naturals floor x, ceiling x: only when the box certifies &0 <= x *)
  let rounding lem x =
    let ix = beal_rate_tactic_parse_real g x in
    let i = fresh() in
    beal_rate_tactic_rule g i [ix] (fun t ->
      match beal_rate_tactic_nonneg t.(ix) with
        Some pth ->
          beal_rate_tactic_step lem
            [s; x; beal_rate_tactic_box t.(ix)] [pth; t.(ix)]
      | None -> t.(i));
    i in
  let small f k = try Some(f k) with Failure _ -> None in
  if is_numeral e then
    known(beal_rate_tactic_step beal_rate_tactic_l_lit [s; e] [])
  else match e with
    Comb(Comb(Const("beal_rate_n",_),t),k) ->
     (match small beal_rate_tactic_small_num k with
        Some kth ->
          let n = rand(concl kth) in
          let c = beal_rate_tactic_rate g t (mk_comb(int_of_num_tm,n)) in
          known(beal_rate_tactic_unreduce (RAND_CONV o RAND_CONV) kth
                 (beal_rate_tactic_step beal_rate_tactic_l_via_n
                    [s; t; n; beal_rate_tactic_box c] [c]))
      | None -> atom())
  | Comb(Const("beal_rate_base",_),t) ->
      let c = beal_rate_tactic_rate g t int_one in
      known(beal_rate_tactic_step beal_rate_tactic_l_via_base
              [s; t; beal_rate_tactic_box c] [c])
  | Comb(Const("SUC",_),x) ->
      let ix = beal_rate_tactic_parse_num g x in
      let i = fresh() in
      beal_rate_tactic_rule g i [ix] (fun t ->
        beal_rate_tactic_step beal_rate_tactic_l_nat_succ
          [s; x; beal_rate_tactic_box t.(ix)] [t.(ix)]);
      i
  | Comb(Comb(Const("*",_),x),y) -> binary beal_rate_tactic_l_nat_mul x y
  | Comb(Comb(Const("+",_),x),y) -> binary beal_rate_tactic_l_nat_add x y
  | Comb(Comb(Const("-",_),x),y) -> binary beal_rate_tactic_l_nat_sub x y
  | Comb(Comb(Const("DIV",_),x),y) -> binary beal_rate_tactic_l_nat_div x y
  | Comb(Comb(Const("MAX",_),x),y) -> binary beal_rate_tactic_l_nat_max x y
  | Comb(Comb(Const("MIN",_),x),y) -> binary beal_rate_tactic_l_nat_min x y
  | Comb(Const("num_of_int",_),Comb(Const("int_of_real",_),
      Comb(Const("floor",_),x))) ->
      rounding beal_rate_tactic_l_floor x
  | Comb(Const("num_of_int",_),Comb(Const("int_of_real",_),
      Comb(Const("real_neg",_),Comb(Const("floor",_),
        Comb(Const("real_neg",_),x))))) ->
      rounding beal_rate_tactic_l_ceil x
  | Comb(Comb(Const("EXP",_),x),k) ->
     (match small beal_rate_tactic_small_num k with
        Some kth when dest_numeral(rand(concl kth)) <=/ Num.num_of_int 256 ->
          let n = Num.int_of_num(dest_numeral(rand(concl kth))) in
          let nt = rand(concl kth) in
          let ix = beal_rate_tactic_parse_num g x in
          let rx = mk_comb(real_of_num_tm,x) in
          let i = fresh() in
          beal_rate_tactic_rule g i [ix] (fun t ->
            let b = beal_rate_tactic_pow s rx t.(ix) n in
            beal_rate_tactic_unreduce (RAND_CONV o RAND_CONV) kth
             (beal_rate_tactic_step beal_rate_tactic_l_nat_pow
               [s; x; nt; beal_rate_tactic_box b] [b]));
          i
      | _ -> atom())
  | _ -> atom();;

(* a fact as a rule: h is |- x <= y for the real terms of the nodes ix, iy *)
let beal_rate_tactic_le_rules g ix iy h =
  if ix = iy then () else
  let s = g.gscale in
  let x = lhand(concl h) and y = rand(concl h) in
  beal_rate_tactic_rule g ix [iy] (fun t ->
    beal_rate_tactic_step beal_rate_tactic_l_below
      [s; x; y; beal_rate_tactic_box t.(iy)] [t.(iy); h]);
  beal_rate_tactic_rule g iy [ix] (fun t ->
    beal_rate_tactic_step beal_rate_tactic_l_above
      [s; x; y; beal_rate_tactic_box t.(ix)] [t.(ix); h]);;

(* A fact is (isnum,rel,x,y,th): th proves x <= y (rel 0), x < y (rel 1) or  *)
(* x = y (rel 2) over num (isnum) or real                                    *)
let beal_rate_tactic_hint =
  let suc_tm = `SUC` and real_of_num_tm = `real_of_num` in
  fun g (isnum,rel,x,y,th) ->
    if isnum then
      let ix = beal_rate_tactic_parse_num g x in
      let iy = beal_rate_tactic_parse_num g y in
      if rel = 0 then
        beal_rate_tactic_le_rules g ix iy
          (beal_rate_tactic_apply beal_rate_tactic_l_n_to_le [x; y] [th])
      else if rel = 1 then
       (beal_rate_tactic_le_rules g ix iy
          (beal_rate_tactic_apply beal_rate_tactic_l_n_to_le [x; y]
            [beal_rate_tactic_apply beal_rate_tactic_l_lt_imp_le [x; y] [th]]);
        let sx = mk_comb(suc_tm,x) in
        let isx = beal_rate_tactic_parse_num g sx in
        beal_rate_tactic_le_rules g isx iy
          (beal_rate_tactic_apply beal_rate_tactic_l_n_to_le [sx; y]
            [beal_rate_tactic_apply beal_rate_tactic_l_lt_suc_le [x; y] [th]]))
      else
        let rx = mk_comb(real_of_num_tm,x) and ry = mk_comb(real_of_num_tm,y) in
        let eth = beal_rate_tactic_apply beal_rate_tactic_l_n_to_eq [x; y] [th] in
        beal_rate_tactic_le_rules g ix iy
          (beal_rate_tactic_apply beal_rate_tactic_l_eq_to_le [rx; ry] [eth]);
        beal_rate_tactic_le_rules g iy ix
          (beal_rate_tactic_apply beal_rate_tactic_l_eq_to_ge [rx; ry] [eth])
    else
      let ix = beal_rate_tactic_parse_real g x in
      let iy = beal_rate_tactic_parse_real g y in
      if rel = 0 then beal_rate_tactic_le_rules g ix iy th
      else if rel = 1 then
        beal_rate_tactic_le_rules g ix iy
          (beal_rate_tactic_apply beal_rate_tactic_l_to_le [x; y] [th])
      else
       (beal_rate_tactic_le_rules g ix iy
          (beal_rate_tactic_apply beal_rate_tactic_l_eq_to_le [x; y] [th]);
        beal_rate_tactic_le_rules g iy ix
          (beal_rate_tactic_apply beal_rate_tactic_l_eq_to_ge [x; y] [th]));;

(* ------------------------------------------------------------------------- *)
(* Part 4. Facts, propagation, the comparison, reports.                      *)
(* ------------------------------------------------------------------------- *)

(* beta-redexes and let-terms are reduced in facts and goals *)
let beal_rate_tactic_tidy_conv =
  let rec redex tm =
    match tm with
      Comb(Abs(_,_),_) -> true
    | Comb(Comb(Const("LET",_),_),_) -> true
    | Comb(f,x) -> redex f || redex x
    | Abs(_,b) -> redex b
    | _ -> false in
  let conv = REDEPTH_CONV(BETA_CONV ORELSEC let_CONV) in
  fun tm ->
    if not(redex tm) then failwith "tidy" else
    let th = conv tm in
    if rand(concl th) = tm then failwith "tidy" else th;;

(* the forms that are rewritten to comparisons or to conjunctions of them *)
let beal_rate_tactic_canon_conv =
  let conv = GEN_REWRITE_CONV I
   [real_ge; real_gt; GE; GT; REAL_NOT_LE; REAL_NOT_LT; NOT_LE; NOT_LT;
    IN_REAL_INTERVAL] in
  fun tm ->
    try beal_rate_tactic_tidy_conv tm with Failure _ ->
    try conv tm with Failure _ ->
    match tm with
      Comb(Comb(Const("IN",_),_),Comb(Const("GSPEC",_),_)) ->
        (PURE_REWRITE_CONV[IN_ELIM_THM] THENC
         TRY_CONV beal_rate_tactic_tidy_conv) tm
    | _ -> failwith "canon";;

(* the facts of a theorem: (comparisons over real and num, comparisons of    *)
(* rates), added in front of acc (so the lists are in reverse order)         *)
let beal_rate_tactic_facts =
  let real_ty = `:real` and num_ty = `:num` in
  let rec facts th ((ineqs,cmps) as acc) =
    match concl th with
      Comb(Comb(Const("/\\",_),_),_) ->
        facts (CONJUNCT2 th) (facts (CONJUNCT1 th) acc)
    | Comb(Comb(Const("real_le",_),x),y) -> (false,0,x,y,th)::ineqs,cmps
    | Comb(Comb(Const("real_lt",_),x),y) -> (false,1,x,y,th)::ineqs,cmps
    | Comb(Comb(Const("<=",_),x),y) -> (true,0,x,y,th)::ineqs,cmps
    | Comb(Comb(Const("<",_),x),y) -> (true,1,x,y,th)::ineqs,cmps
    | Comb(Comb(Const("=",_),x),y) when type_of x = real_ty ->
        (false,2,x,y,th)::ineqs,cmps
    | Comb(Comb(Const("=",_),x),y) when type_of x = num_ty ->
        (true,2,x,y,th)::ineqs,cmps
    | Comb(Comb(Const("beal_rate_le",_),t),u) -> ineqs,(t,u,th)::cmps
    | Comb(Comb(Const("beal_rate_lt",_),t),u) ->
        ineqs,(t,u,MATCH_MP BEAL_RATE_TACTIC_LT_IMP_LE th)::cmps
    | tm ->
        (match (try Some(beal_rate_tactic_canon_conv tm)
                with Failure _ -> None) with
           Some eth when not(rand(concl eth) = tm) -> facts (EQ_MP eth th) acc
         | _ -> acc) in
  facts;;

(* a term on one line, cut to a reasonable length *)
let beal_rate_tactic_show tm =
  let s = string_of_term tm in
  let b = Buffer.create 160 and sp = ref false in
  String.iter (fun c ->
    let c' = if c = '\n' then ' ' else c in
    if c' = ' ' && !sp then ()
    else (Buffer.add_char b c'; sp := (c' = ' '))) s;
  let s' = Buffer.contents b in
  if String.length s' > 150 then String.sub s' 0 147 ^ "..." else s';;

(* one application of a rule; true if the table changed *)
let beal_rate_tactic_update =
  let inter = `beal_rate_ladder_box_inter`
  and anybox = `Beal_rate_ladder_u_any,Beal_rate_ladder_u_any` in
  let rec same l1 l2 =
    match (l1,l2) with
      ([],[]) -> true
    | (h1::t1,h2::t2) -> h1 == h2 && same t1 t2
    | _ -> false in
  fun s xs t r ->
    let ins = map (fun i -> t.(i)) r.rdeps in
    if same ins r.rlast then false else
    (r.rlast <- ins;
     let a = t.(r.rout) in
     let b =
       try r.reval t with Failure m ->
         failwith ("BEAL_RATES_TAC: internal error at the sub-expression " ^
                   beal_rate_tactic_show xs.(r.rout) ^ ": " ^ m) in
     let ab = beal_rate_tactic_box a and bb = beal_rate_tactic_box b in
     if ab = bb then false else
     (* the intersection with the box without bounds is the other box *)
     if ab = anybox then (t.(r.rout) <- b; true) else
     let ith = beal_rate_tactic_eval (mk_comb(mk_comb(inter,ab),bb)) in
     let ib = rand(concl ith) in
     if ib = ab then false
     else if ib = bb then (t.(r.rout) <- b; true)
     else
      (t.(r.rout) <-
         beal_rate_tactic_step beal_rate_tactic_l_inter
           [s; xs.(r.rout); ab; bb] [a; b];
       true));;

(* the comparison of two nodes from their certificates *)
let beal_rate_tactic_finish =
  let box_le = `beal_rate_ladder_box_le`
  and box_lt = `beal_rate_ladder_box_lt` in
  let prove lem p s a b =
    let tma = concl a and tmb = concl b in
    let ab = rand tma and bb = rand tmb in
    match beal_rate_tactic_holds (mk_comb(mk_comb(p,ab),bb)) with
      Some pth ->
        Some(beal_rate_tactic_apply lem
               [s; rand(rator tma); rand(rator tmb); ab; bb] [a; b; pth])
    | None -> None in
  fun s rel a b ->
    if rel = 0 then prove beal_rate_tactic_l_le box_le s a b
    else if rel = 1 then prove beal_rate_tactic_l_lt box_lt s a b
    else
      match prove beal_rate_tactic_l_le box_le s a b with
        Some th1 ->
         (match prove beal_rate_tactic_l_le box_le s b a with
            Some th2 ->
              Some(beal_rate_tactic_apply beal_rate_tactic_l_eq_of_le
                     [lhand(concl th1); rand(concl th1)] [th1; th2])
          | None -> None)
      | None -> None;;

(* names of rungs, bounds and boxes in the messages: r(k) is the k-th power  *)
(* of the scale, ? is no bound                                               *)
let beal_rate_tactic_box_name =
  let cap = num_of_string "100000000000000000000"
  and res = num_of_string "1000000" in
  let rec rung k i =
    if k = 0 then "L(" ^ string_of_num i ^ ")"
    else if cap </ i then "exp(" ^ rung (k - 1) (i -/ cap) ^ ")"
    else if i </ minus_num cap then
      "exp(-" ^ rung (k - 1) (minus_num i -/ cap) ^ ")"
    else if i =/ num_0 then "1"
    else
      let d = gcd_num (abs_num i) res in
      if d =/ res then "r(" ^ string_of_num (quo_num i d) ^ ")"
      else "r(" ^ string_of_num (quo_num i d) ^ "/" ^
           string_of_num (quo_num res d) ^ ")" in
  let bound neg tm =
    match tm with
      Const("Beal_rate_ladder_u_zero",_) -> "0"
    | Const("Beal_rate_ladder_u_any",_) -> "?"
    | Comb(Const("Beal_rate_ladder_u_pos",_),i) ->
        (if neg then "-" else "") ^ rung 5 (dest_intconst i)
    | Comb(Const("Beal_rate_ladder_u_neg",_),i) ->
        (if neg then "" else "-") ^ rung 5 (dest_intconst i)
    | _ -> "??" in
  fun tm ->
    match tm with
      Comb(Comb(Const(",",_),l),u) ->
        "[" ^ bound true l ^ ", " ^ bound false u ^ "]"
    | _ -> "[??]";;

(* printed when no proof is found; set to false to silence the tactic *)
let beal_rate_tactic_verbose = ref true;;

(* the number of nodes listed in a report *)
let beal_rate_tactic_report_limit = ref 60;;

(* the number of passes over the rules *)
let beal_rate_tactic_passes = ref 8;;

(* One comparison with one scale: the theorem, if the boxes prove it, and    *)
(* the report of the boxes (of all nodes, or of the nodes of the goal        *)
(* only). facts and cmps are in the order of use.                            *)
let beal_rate_tactic_solve =
  let has_any tm =
    match tm with
      Comb(Comb(Const(",",_),Const("Beal_rate_ladder_u_any",_)),_) -> true
    | Comb(Comb(Const(",",_),_),Const("Beal_rate_ladder_u_any",_)) -> true
    | _ -> false in
  fun s facts cmps (isnum,rel,x,y) ->
    let cmp =
      mapfilter (fun (t,u,th) ->
        if aconv u s then t,(true,th)
        else if aconv t s then u,(false,th)
        else fail()) cmps in
    let g = { gscale = s; gcmp = cmp; gsize = 0; greal = []; ginit = [];
              gatoms = []; grules = []; gmemo = Hashtbl.create 97 } in
    let parse = if isnum then beal_rate_tactic_parse_num g
                else beal_rate_tactic_parse_real g in
    let ix = parse x in
    let iy = parse y in
    let ngoal = g.gsize in
    do_list (beal_rate_tactic_hint g) facts;
    let t = Array.of_list(rev g.ginit)
    and xs = Array.of_list(rev g.greal)
    and rules = rev g.grules
    and cut = ref false in
    let rec passes k =
      if k = 0 then (cut := true; None) else
      let changed = ref false in
      do_list (fun r ->
        if beal_rate_tactic_update s xs t r then changed := true else ())
        rules;
      match beal_rate_tactic_finish s rel t.(ix) t.(iy) with
        Some th -> Some th
      | None -> if !changed then passes (k - 1) else None in
    let res =
      match passes (!beal_rate_tactic_passes) with
        Some th ->
          Some(if not isnum then th
               else beal_rate_tactic_apply
                     (if rel = 0 then beal_rate_tactic_l_n_of_le
                      else if rel = 1 then beal_rate_tactic_l_n_of_lt
                      else beal_rate_tactic_l_n_of_eq) [x; y] [th])
      | None -> None in
    let report all =
      let name i = beal_rate_tactic_box_name(beal_rate_tactic_box t.(i)) in
      let line i = "    " ^ name i ^ " : " ^ beal_rate_tactic_show xs.(i) in
      let lines l = String.concat "\n" (map line l) ^ "\n" in
      let m = if all then Array.length xs else ngoal in
      let n = min m (if all then 4 * !beal_rate_tactic_report_limit
                     else !beal_rate_tactic_report_limit) in
      let loose = filter (fun i -> i < n &&
                            has_any(beal_rate_tactic_box t.(i)))
                         (rev g.gatoms) in
      "scale " ^ beal_rate_tactic_show s ^ ": left " ^ name ix ^
      ", right " ^ name iy ^ "\n" ^
      "  facts: " ^ string_of_int(length facts) ^ " comparisons" ^
      (if cmp = [] then "" else
       "; comparisons of rates with the scale: " ^
       string_of_int(length cmp)) ^ "\n" ^
      (if !cut then
         "  (the boxes were still changing after " ^
         string_of_int(!beal_rate_tactic_passes) ^
         " passes: a larger beal_rate_tactic_passes may help)\n"
       else "") ^
      "  boxes [lower, upper] of the sub-expressions" ^
      (if all then "" else " of the goal") ^
      " (r(k) = scale^k, ? = no bound):\n" ^
      lines (0--(n - 1)) ^ (if n < m then "    ...\n" else "") ^
      (if loose = [] then "" else
       "  atoms without a lower or an upper bound:\n" ^ lines loose) in
    res,report;;

(* ------------------------------------------------------------------------- *)
(* Part 5. The interface.                                                    *)
(* ------------------------------------------------------------------------- *)

(* a goal is a comparison, a conjunction of goals, a membership in a real    *)
(* interval, or T; leaf proves the comparisons                               *)
let beal_rate_tactic_goal =
  let real_ty = `:real` and num_ty = `:num` in
  let dest tm =
    match tm with
      Comb(Comb(Const("real_le",_),x),y) -> (false,0,x,y)
    | Comb(Comb(Const("real_lt",_),x),y) -> (false,1,x,y)
    | Comb(Comb(Const("<=",_),x),y) -> (true,0,x,y)
    | Comb(Comb(Const("<",_),x),y) -> (true,1,x,y)
    | Comb(Comb(Const("=",_),x),y) when type_of x = real_ty -> (false,2,x,y)
    | Comb(Comb(Const("=",_),x),y) when type_of x = num_ty -> (true,2,x,y)
    | _ -> failwith "dest" in
  fun who leaf ->
    let rec prove tm =
      match tm with
        Comb(Comb(Const("/\\",_),p),q) -> let th = prove p in CONJ th (prove q)
      | Const("T",_) -> TRUTH
      | _ ->
        match (try Some(beal_rate_tactic_canon_conv tm)
               with Failure _ -> None) with
          Some eth when not(rand(concl eth) = tm) ->
            EQ_MP (SYM eth) (prove(rand(concl eth)))
        | _ ->
          leaf tm
           (try dest tm with Failure _ ->
              failwith (who ^ ": the goal is not a comparison (<=, <, =, " ^
                        ">=, >) over real or num: " ^
                        beal_rate_tactic_show tm)) in
    prove;;

let beal_rate_tactic_collect ths =
  let tidy th =
    try EQ_MP (beal_rate_tactic_tidy_conv(concl th)) th
    with Failure _ -> th in
  let ineqs,cmps =
    rev_itlist (fun th -> beal_rate_tactic_facts(tidy th)) ths ([],[]) in
  rev ineqs,rev cmps;;

(* the hints in which no comparison was found (named in the reports) *)
let beal_rate_tactic_ignored ths =
  let unused th =
    match beal_rate_tactic_collect [th] with
      [],[] -> true
    | _ -> false in
  match filter unused ths with
    [] -> ""
  | l -> "hints without a comparison (ignored; instantiate, split them):\n" ^
         String.concat ""
          (map (fun th -> "    " ^ beal_rate_tactic_show(concl th) ^ "\n") l);;

(* a comparison with the first scale that proves it; ths: the hints *)
let beal_rate_tactic_attempt who scales ths facts cmps tm goal =
  let rec attempt scales msgs =
    match scales with
      s::rest ->
       (match beal_rate_tactic_solve s facts cmps goal with
          Some th,_ -> th
        | None,report -> attempt rest (report false :: msgs))
    | [] ->
       (if !beal_rate_tactic_verbose then
         (Format.print_string
            (who ^ ": no proof of\n  " ^ beal_rate_tactic_show tm ^ "\n" ^
             String.concat "" (rev msgs) ^ beal_rate_tactic_ignored ths);
          Format.print_newline())
        else ());
       failwith (who ^ ": could not bound the goal (" ^
         (let m = hd(rev msgs) in String.sub m 0 (String.index m '\n')) ^
         ")") in
  attempt scales [];;

let beal_rate_tactic_check_scale =
  let rate_ty = `:beal_rate` in
  fun who s ->
    if type_of s = rate_ty then ()
    else failwith (who ^ ": the scale must have type beal_rate");;

let (BEAL_RATES_RULE : term -> thm list -> term -> thm) =
  fun s ths tm ->
    let who = "BEAL_RATES_RULE" in
    beal_rate_tactic_check_scale who s;
    let facts,cmps = beal_rate_tactic_collect ths in
    beal_rate_tactic_goal who
      (beal_rate_tactic_attempt who [s] ths facts cmps) tm;;

let (BEAL_RATES_SCALE_TAC : term -> thm list -> tactic) =
  fun s ths (asl,w) ->
    let who = "BEAL_RATES_SCALE_TAC" in
    beal_rate_tactic_check_scale who s;
    let facts,cmps = beal_rate_tactic_collect (rev(map snd asl) @ ths) in
    ACCEPT_TAC
     (beal_rate_tactic_goal who
       (beal_rate_tactic_attempt who [s] ths facts cmps) w) (asl,w);;

let (BEAL_RATES_TAC : thm list -> tactic) =
  let rate_ty = `:beal_rate` in
  (* the free variables of type beal_rate, the last found first *)
  let rec rates bound acc tm =
    match tm with
      Var(_,ty) ->
        if ty = rate_ty && not(mem tm bound) && not(mem tm acc)
        then tm::acc else acc
    | Const(_,_) -> acc
    | Comb(f,x) -> rates bound (rates bound acc f) x
    | Abs(v,b) -> rates (v::bound) acc b in
  fun ths (asl,w) ->
    let who = "BEAL_RATES_TAC" in
    let thl = rev(map snd asl) @ ths in
    let own =
      rev_itlist (fun tm acc -> rates [] acc tm)
        (map concl (rev(map snd asl)) @ [w]) [] in
    let scales =
      own @ subtract (rev_itlist (fun th acc -> rates [] acc (concl th))
                                 ths []) own in
    if scales = [] then
      failwith (who ^ ": no variable of type beal_rate in the goal, the " ^
                "assumptions and the hints; use BEAL_RATES_SCALE_TAC")
    else
      let facts,cmps = beal_rate_tactic_collect thl in
      ACCEPT_TAC
       (beal_rate_tactic_goal who
         (beal_rate_tactic_attempt who scales ths facts cmps) w) (asl,w);;

(* the assumptions of the goal are not used *)
let (BEAL_RATE_TACTIC_ONLY_TAC : term -> thm list -> tactic) =
  fun s ths (asl,w) -> ACCEPT_TAC (BEAL_RATES_RULE s ths w) (asl,w);;

(* print the boxes of all sub-expressions of the goal and of the facts       *)
(* (assumptions and ths) for the scale s; the goal is unchanged              *)
let (BEAL_RATE_TACTIC_EXPLAIN_TAC : term -> thm list -> tactic) =
  fun s ths (asl,w) ->
    let who = "BEAL_RATE_TACTIC_EXPLAIN_TAC" in
    beal_rate_tactic_check_scale who s;
    let facts,cmps = beal_rate_tactic_collect (rev(map snd asl) @ ths) in
    let leaf tm goal =
      let res,report = beal_rate_tactic_solve s facts cmps goal in
      Format.print_string
       (who ^ ": " ^ (if res = None then "NO proof" else "proof") ^
        " of\n  " ^ beal_rate_tactic_show tm ^ "\n" ^ report true ^
        beal_rate_tactic_ignored ths);
      Format.print_newline();
      ASSUME tm in
    ignore(beal_rate_tactic_goal who leaf w);
    ALL_TAC (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Acceptance tests: Beal/beal_spectral_bound_global_estimate.ml.            *)
(* ------------------------------------------------------------------------- *)

(* a goal over the naturals *)
let BEAL_RATES_USE_GE_27 = prove
 (`!g (q:num). beal_rate_n g 10000000 <= q ==> 0 < q`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* worked example 1 of the head comment *)
let BEAL_RATES_USE_GE_31 = prove
 (`!g d u tp.
        &0 <= d /\ d <= beal_rate_r g (&12000) /\
        tp = beal_rate_r g (&200000) /\ u <= beal_rate_r g (&1)
        ==> &4 * (d + u) <= tp`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

let BEAL_RATES_USE_GE_32 = prove
 (`!g d u.
        &0 <= d /\ d <= beal_rate_r g (&12000) /\ u <= beal_rate_r g (&1)
        ==> d + u <= beal_rate_r g (&500000)`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

let BEAL_RATES_USE_GE_34 = prove
 (`!g lw tp.
        lw <= beal_rate_r g (&1) /\ tp = beal_rate_r g (&200000) ==> lw <= tp`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* the hypothesis bounds the compound term 2 / lo *)
let BEAL_RATES_USE_GE_35 = prove
 (`!g lo tp.
        &2 / lo <= beal_rate_r g (&1) /\ tp = beal_rate_r g (&200000)
        ==> &2 / lo <= tp`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* a lower bound 0; casts of naturals bounded by beal_rate_n g 1 *)
let BEAL_RATES_USE_GE_44_A = prove
 (`!g eta h tp (c:num) (k:num).
        tp = beal_rate_r g (&200000) /\
        eta = beal_rate_r g (-- &1000000000) /\
        &0 <= h /\ h <= beal_rate_r g (&12000) /\
        c <= beal_rate_n g 1 /\ k <= beal_rate_n g 1
        ==> &0 <= &6 * eta * (&c * h + &k) + beal_rate_r g (&40000) / tp`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* the upper bound of the same term *)
let BEAL_RATES_USE_GE_44_B = prove
 (`!g eta h tp (c:num) (k:num).
        tp = beal_rate_r g (&200000) /\
        eta = beal_rate_r g (-- &1000000000) /\
        &0 <= h /\ h <= beal_rate_r g (&12000) /\
        c <= beal_rate_n g 1 /\ k <= beal_rate_n g 1
        ==> &6 * eta * (&c * h + &k) + beal_rate_r g (&40000) / tp <=
            beal_rate_r g (-- &150000)`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* a strict inequality between two powers *)
let BEAL_RATES_USE_GE_56 = prove
 (`!g. beal_rate_r g (&1) < beal_rate_r g (&48000)`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* the error of the prime estimate: exp, sqrt of a power *)
let BEAL_RATES_USE_GE_63 = prove
 (`!g c. beal_rate_r g (-- &1) <= c
         ==> exp(--c * sqrt(beal_rate_r g (&48000))) <=
             beal_rate_r g (-- &1000000)`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

let BEAL_RATES_USE_GE_73 = prove
 (`!g. beal_rate_r g (&48000) <= beal_rate_r g (&71000)`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* the hypotheses: the margin mg, the sum of depths sm with its bound,       *)
(* both-sided bounds of lo and the width wd, eps                             *)
let BEAL_RATES_USE_GE_77 = prove
 (`!g wd h mg sm lo eps.
        h <= beal_rate_r g (&12000) /\
        &0 <= mg /\ mg <= beal_rate_r g (-- &150000) /\
        sm <= (&2 / lo) *
              (beal_rate_r g (&71000) - beal_rate_r g (&48000) +
               beal_rate_r g (-- &1000000)) /\
        beal_rate_r g (-- &1) <= lo /\ lo <= beal_rate_r g (&1) /\
        beal_rate_r g (-- &1) <= wd /\ wd <= beal_rate_r g (&1) /\
        beal_rate_r g (-- &1) <= eps
        ==> &4 * wd * beal_rate_r g (-- &1000000) * h + mg * sm <= eps`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* the logarithm of a positive atom *)
let BEAL_RATES_USE_GE_78_A = prove
 (`!g hi.
        beal_rate_r g (-- &1) <= hi /\ hi <= beal_rate_r g (&1)
        ==> beal_rate_r g (&48000) <= beal_rate_r g (&49000) - log hi`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

let BEAL_RATES_USE_GE_78_B = prove
 (`!g lo ln.
        beal_rate_r g (-- &1) <= lo /\ lo <= beal_rate_r g (&1) /\
        ln <= beal_rate_r g (&1)
        ==> beal_rate_r g (&70000) - log lo + ln <= beal_rate_r g (&71000)`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

let BEAL_RATES_USE_GE_94 = prove
 (`!g eps.
        beal_rate_r g (-- &1) <= eps /\ eps <= &1
        ==> beal_rate_r g (-- &10000000) <= eps`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

let BEAL_RATES_USE_GE_95 = prove
 (`!g eps.
        beal_rate_r g (-- &1) <= eps /\ eps <= &1
        ==> beal_rate_r g (-- &9000000) <= eps`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

let BEAL_RATES_USE_GE_96 = prove
 (`!g mg lw tp ch eps.
        &0 <= mg /\ mg <= beal_rate_r g (-- &150000) /\
        tp = beal_rate_r g (&200000) /\ abs ch <= beal_rate_r g (&1) /\
        beal_rate_r g (-- &1) <= lw /\ lw <= beal_rate_r g (&1) /\
        beal_rate_r g (-- &1) <= eps /\ eps <= &1
        ==> mg * lw - (lw / tp) * (ch + eps) <= eps`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* two rates among the hypotheses, the scale r is given *)
let BEAL_RATES_USE_GE_116 = prove
 (`!g r. beal_rate_r g (-- &1) <= beal_rate_r r (-- &500)
         ==> beal_rate_r r (-- &500) <= &1`,
  REPEAT STRIP_TAC THEN BEAL_RATES_SCALE_TAC `r:beal_rate` []);;

(* ------------------------------------------------------------------------- *)
(* Acceptance tests: Beal/beal_calibration_fee.ml.                           *)
(* ------------------------------------------------------------------------- *)

(* max, exp in a denominator *)
let BEAL_RATES_USE_FEE_25 = prove
 (`!g h (c:num) dc th eps.
        &0 <= h /\ h <= beal_rate_r g (&12000) /\ c <= beal_rate_n g 1 /\
        dc <= beal_rate_r g (&1) /\ th <= beal_rate_r g (&1) /\ eps <= &1
        ==> h * (&c * (&2 * (&3 / exp(beal_rate_r g (&49000))) *
                       max (&0) (beal_rate_r g (&510000) +
                                 (dc / &2 + th + eps)))) <=
            beal_rate_r g (-- &10000000)`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* the first two hypotheses bound the compound term lf - 2 bw *)
let BEAL_RATES_USE_FEE_44 = prove
 (`!g lf bw eta lo sw dc th eps (k:num).
        &0 <= lf - &2 * bw /\ lf - &2 * bw <= &6 * eta / lo /\
        eta = beal_rate_r g (-- &1000000000) /\
        sw <= beal_rate_r g (&510000) /\ k <= beal_rate_n g 1 /\
        beal_rate_r g (-- &1) <= lo /\
        dc <= beal_rate_r g (&1) /\ th <= beal_rate_r g (&1) /\ eps <= &1
        ==> beal_rate_r g (-- &10000000) +
            &k * (&2 * (lf - &2 * bw) * (sw + (dc / &2 + th + eps))) <=
            beal_rate_r g (-- &9000000)`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Acceptance tests: Beal/beal_calibration_taper.ml.                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_RATES_USE_TAPER_81_A = prove
 (`!g d ah.
        &0 <= d /\ d <= beal_rate_r g (&12000) /\
        &0 <= ah /\ ah <= beal_rate_r g (&12000)
        ==> &0 <= d + ah`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

let BEAL_RATES_USE_TAPER_81_B = prove
 (`!g d ah.
        &0 <= d /\ d <= beal_rate_r g (&12000) /\
        &0 <= ah /\ ah <= beal_rate_r g (&12000)
        ==> d + ah <= beal_rate_r g (&500000)`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

(* a cast natural in a denominator, a square *)
let BEAL_RATES_USE_TAPER_86 = prove
 (`!g ln tp eta w x (k:num) (q:num).
        tp = beal_rate_r g (&200000) /\ beal_rate_n g 10000000 <= q /\
        eta = beal_rate_r g (-- &1000000000) /\
        x <= beal_rate_r g (-- &10000000) /\
        beal_rate_r g (-- &1) <= w /\ k <= beal_rate_n g 1 /\
        ln <= beal_rate_r g (&1)
        ==> &k * (ln * (beal_rate_r g (&500000) / &q / &2 +
                        tp pow 2 / beal_rate_r g (&500000) +
                        &2 * eta * beal_rate_r g (&500000)) +
                  &6 * eta * beal_rate_r g (&500000)) +
            beal_rate_r g (&500000) / w * x <=
            beal_rate_r g (-- &10000)`,
  REPEAT STRIP_TAC THEN BEAL_RATES_TAC[]);;

type_invention_error := false;;
