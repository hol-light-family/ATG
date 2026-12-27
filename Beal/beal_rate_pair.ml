(* ========================================================================= *)
(* Interval arithmetic on the ladder of a rate. A box is a pair of signed    *)
(* bounds (Beal/beal_rate_upper.ml): a bound of -x and a bound of x;         *)
(* beal_rate_ladder_fits s x a says that the real x lies in the box a. One   *)
(* lemma for every operation of real and natural arithmetic that the         *)
(* tactic BEAL_RATES_TAC of Beal/beal_rate_tactic.ml understands, for the    *)
(* powers of the scale rate s and of other rates, and the helper lemmas      *)
(* for casts and comparisons.                                                *)
(*                                                                           *)
(*   :beal_rate_ladder_box             a box: the pair (l,u) of a bound l    *)
(*                                     of -x and a bound u of x (FST a,      *)
(*                                     SND a)                                *)
(*   beal_rate_ladder_box_any, _box_rung i, _box_zero, _box_one, _box_nn     *)
(*   beal_rate_ladder_box_inter a b, _box_above a, _box_below a              *)
(*   beal_rate_ladder_box_le a b, _box_lt a b                                *)
(*   beal_rate_ladder_box_neg, _box_add, _box_sub, _box_mul, _box_inv,       *)
(*   _box_div, _box_max, _box_min, _box_abs, _box_sq, _box_exp, _box_log_nn, *)
(*   _box_log, _box_sqrt, _box_floor, _box_ceil, _box_tiny, _box_lit n       *)
(*   beal_rate_ladder_box_home k, _box_home_ok k, _box_foreign k,            *)
(*   _box_smaller k, _box_larger k                                           *)
(*   beal_rate_ladder_fits s x a       x lies in the box a                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A box is a pair, without an invariant. beal_rate_ladder_box_le,         *)
(*   _box_lt and _box_home_ok are predicates.                                *)
(* - Natural numbers enter through their casts &x with x:num; powers are     *)
(*   pow for a natural exponent and zpow for an integer one; subtraction,    *)
(*   division, min, max of natural numbers are -, DIV, MIN, MAX (truncated   *)
(*   subtraction, and x DIV 0 = 0).                                          *)
(* - The logarithm is lib_rlog of Tensor/lib_real_log.ml                     *)
(*   (BEAL_RATE_LADDER_FITS_LOG, _FITS_LOG_NN, _FITS_LOG_BACK).              *)
(* - BEAL_RATE_LADDER_FITS_SQRT has the hypothesis &0 <= x (sqrt is odd; see *)
(*   Beal/beal_rate_upper.ml).                                               *)
(* - BEAL_RATE_LADDER_FITS_FLOOR and _FITS_CEIL have the hypothesis          *)
(*   &0 <= x; the natural numbers floor x and ceiling x are                  *)
(*   num_of_int(int_of_real(floor x)) and                                    *)
(*   num_of_int(int_of_real(--(floor(--x)))).                                *)
(* Inputs: Beal/beal_rate.ml, Beal/beal_rate_ladder.ml,                      *)
(* Beal/beal_rate_upper.ml.                                                  *)
(* The statements are proved from the statements of Beal/beal_rate_upper.ml  *)
(* and Beal/beal_rate_ladder.ml. Two lemmas serve                            *)
(* BEAL_RATE_LADDER_FITS_FLOOR, _FITS_CEIL and _FITS_NAT_DIV:                *)
(* BEAL_RATE_PAIR_NAT_FLOOR and BEAL_RATE_PAIR_NAT_CEIL (the casts of the    *)
(* natural numbers floor x and ceiling x are the reals floor x and           *)
(* --(floor(--x)) for &0 <= x).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_rate.ml";;
needs "Beal/beal_rate_ladder.ml";;
needs "Beal/beal_rate_upper.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Boxes: lower and upper bounds, the lower one encoded by bounding the      *)
(* negative.                                                                 *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_rate_ladder_box",
                `:beal_rate_ladder_u#beal_rate_ladder_u`);;

let beal_rate_ladder_box_any = new_definition
 `beal_rate_ladder_box_any:beal_rate_ladder_box =
    (Beal_rate_ladder_u_any,Beal_rate_ladder_u_any)`;;

let beal_rate_ladder_box_rung = new_definition
 `beal_rate_ladder_box_rung (i:int):beal_rate_ladder_box =
    (Beal_rate_ladder_u_neg i,Beal_rate_ladder_u_pos i)`;;

let beal_rate_ladder_box_zero = new_definition
 `beal_rate_ladder_box_zero:beal_rate_ladder_box =
    (Beal_rate_ladder_u_zero,Beal_rate_ladder_u_zero)`;;

let beal_rate_ladder_box_one = new_definition
 `beal_rate_ladder_box_one = beal_rate_ladder_box_rung (&0)`;;

let beal_rate_ladder_box_nn = new_definition
 `beal_rate_ladder_box_nn:beal_rate_ladder_box =
    (Beal_rate_ladder_u_zero,Beal_rate_ladder_u_any)`;;

let beal_rate_ladder_box_inter = new_definition
 `beal_rate_ladder_box_inter (a:beal_rate_ladder_box)
                            (b:beal_rate_ladder_box):beal_rate_ladder_box =
    (beal_rate_ladder_u_min (FST a) (FST b),
     beal_rate_ladder_u_min (SND a) (SND b))`;;

let beal_rate_ladder_box_above = new_definition
 `beal_rate_ladder_box_above (a:beal_rate_ladder_box):beal_rate_ladder_box =
    (FST a,Beal_rate_ladder_u_any)`;;

let beal_rate_ladder_box_below = new_definition
 `beal_rate_ladder_box_below (a:beal_rate_ladder_box):beal_rate_ladder_box =
    (Beal_rate_ladder_u_any,SND a)`;;

let beal_rate_ladder_box_le = new_definition
 `beal_rate_ladder_box_le (a:beal_rate_ladder_box) (b:beal_rate_ladder_box) <=>
    beal_rate_ladder_u_nonpos (SND a) (FST b)`;;

let beal_rate_ladder_box_lt = new_definition
 `beal_rate_ladder_box_lt (a:beal_rate_ladder_box) (b:beal_rate_ladder_box) <=>
    beal_rate_ladder_u_negative (beal_rate_ladder_u_add (SND a) (FST b))`;;

let beal_rate_ladder_box_neg = new_definition
 `beal_rate_ladder_box_neg (a:beal_rate_ladder_box):beal_rate_ladder_box =
    (SND a,FST a)`;;

let beal_rate_ladder_box_add = new_definition
 `beal_rate_ladder_box_add (a:beal_rate_ladder_box)
                          (b:beal_rate_ladder_box):beal_rate_ladder_box =
    (beal_rate_ladder_u_add (FST a) (FST b),
     beal_rate_ladder_u_add (SND a) (SND b))`;;

let beal_rate_ladder_box_sub = new_definition
 `beal_rate_ladder_box_sub (a:beal_rate_ladder_box) (b:beal_rate_ladder_box) =
    beal_rate_ladder_box_add a (beal_rate_ladder_box_neg b)`;;

let beal_rate_ladder_box_mul = new_definition
 `beal_rate_ladder_box_mul (a:beal_rate_ladder_box)
                          (b:beal_rate_ladder_box):beal_rate_ladder_box =
    (beal_rate_ladder_u_mul (FST a) (SND a) (SND b) (FST b),
     beal_rate_ladder_u_mul (FST a) (SND a) (FST b) (SND b))`;;

let beal_rate_ladder_box_inv = new_definition
 `beal_rate_ladder_box_inv (a:beal_rate_ladder_box):beal_rate_ladder_box =
    (beal_rate_ladder_u_inv (SND a) (FST a),
     beal_rate_ladder_u_inv (FST a) (SND a))`;;

let beal_rate_ladder_box_div = new_definition
 `beal_rate_ladder_box_div (a:beal_rate_ladder_box) (b:beal_rate_ladder_box) =
    beal_rate_ladder_box_mul a (beal_rate_ladder_box_inv b)`;;

let beal_rate_ladder_box_max = new_definition
 `beal_rate_ladder_box_max (a:beal_rate_ladder_box)
                          (b:beal_rate_ladder_box):beal_rate_ladder_box =
    (beal_rate_ladder_u_min (FST a) (FST b),
     beal_rate_ladder_u_max (SND a) (SND b))`;;

let beal_rate_ladder_box_min = new_definition
 `beal_rate_ladder_box_min (a:beal_rate_ladder_box)
                          (b:beal_rate_ladder_box):beal_rate_ladder_box =
    (beal_rate_ladder_u_max (FST a) (FST b),
     beal_rate_ladder_u_min (SND a) (SND b))`;;

let beal_rate_ladder_box_abs = new_definition
 `beal_rate_ladder_box_abs (a:beal_rate_ladder_box) =
    beal_rate_ladder_box_inter
      (beal_rate_ladder_box_max a (beal_rate_ladder_box_neg a))
      beal_rate_ladder_box_nn`;;

let beal_rate_ladder_box_sq = new_definition
 `beal_rate_ladder_box_sq (a:beal_rate_ladder_box) =
    beal_rate_ladder_box_inter (beal_rate_ladder_box_mul a a)
                               beal_rate_ladder_box_nn`;;

let beal_rate_ladder_box_exp = new_definition
 `beal_rate_ladder_box_exp (a:beal_rate_ladder_box):beal_rate_ladder_box =
    (beal_rate_ladder_u_exp_l (FST a),beal_rate_ladder_u_exp_u (SND a))`;;

let beal_rate_ladder_box_log_nn = new_definition
 `beal_rate_ladder_box_log_nn (a:beal_rate_ladder_box):beal_rate_ladder_box =
    (beal_rate_ladder_u_log_l (FST a) (SND a),
     beal_rate_ladder_u_log_u (FST a) (SND a))`;;

let beal_rate_ladder_box_log = new_definition
 `beal_rate_ladder_box_log (a:beal_rate_ladder_box) =
    beal_rate_ladder_box_log_nn (beal_rate_ladder_box_abs a)`;;

let beal_rate_ladder_box_sqrt = new_definition
 `beal_rate_ladder_box_sqrt (a:beal_rate_ladder_box):beal_rate_ladder_box =
    (beal_rate_ladder_u_sqrt_l (FST a),beal_rate_ladder_u_sqrt_u (SND a))`;;

(* ------------------------------------------------------------------------- *)
(* The denotation of a box, and the lemmas of real arithmetic.               *)
(* ------------------------------------------------------------------------- *)

let beal_rate_ladder_fits = new_definition
 `beal_rate_ladder_fits (s:beal_rate) (x:real) (a:beal_rate_ladder_box) <=>
    beal_rate_ladder_u_b s (--x) (FST a) /\ beal_rate_ladder_u_b s x (SND a)`;;

let BEAL_RATE_LADDER_FITS_ANY = prove
 (`!s x. beal_rate_ladder_fits s x beal_rate_ladder_box_any`,
  REWRITE_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_any;
               beal_rate_ladder_u_b]);;

let BEAL_RATE_LADDER_FITS_ZERO = prove
 (`!s. beal_rate_ladder_fits s (&0) beal_rate_ladder_box_zero`,
  REWRITE_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_zero;
               beal_rate_ladder_u_b; REAL_NEG_0; REAL_LE_REFL]);;

let BEAL_RATE_LADDER_FITS_RUNG = prove
 (`!s i. beal_rate_ladder_fits s (beal_rate_ladder_l s i)
           (beal_rate_ladder_box_rung i)`,
  REWRITE_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_rung;
               beal_rate_ladder_u_b; REAL_LE_REFL]);;

let BEAL_RATE_LADDER_FITS_ONE = prove
 (`!s. beal_rate_ladder_fits s (&1) beal_rate_ladder_box_one`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_FITS_RUNG; BEAL_RATE_LADDER_L_ZERO;
    beal_rate_ladder_box_one]);;

let BEAL_RATE_LADDER_FITS_NN = prove
 (`!s x. &0 <= x ==> beal_rate_ladder_fits s x beal_rate_ladder_box_nn`,
  ASM_SMT_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_nn;
    beal_rate_ladder_u_b]);;

let BEAL_RATE_LADDER_FITS_INTER = prove
 (`!s x a b. beal_rate_ladder_fits s x a /\ beal_rate_ladder_fits s x b
             ==> beal_rate_ladder_fits s x (beal_rate_ladder_box_inter a b)`,
  REWRITE_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_inter] THEN
   MESON_TAC[BEAL_RATE_LADDER_U_B_MIN_SAME]);;

let BEAL_RATE_LADDER_FITS_ABOVE = prove
 (`!s x y a. beal_rate_ladder_fits s x a /\ x <= y
             ==> beal_rate_ladder_fits s y (beal_rate_ladder_box_above a)`,
  ASM_SMT_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_above;
    beal_rate_ladder_u_b; BEAL_RATE_LADDER_U_B_MONO]);;

let BEAL_RATE_LADDER_FITS_BELOW = prove
 (`!s x y a. beal_rate_ladder_fits s y a /\ x <= y
             ==> beal_rate_ladder_fits s x (beal_rate_ladder_box_below a)`,
  ASM_SMT_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_below;
    beal_rate_ladder_u_b; BEAL_RATE_LADDER_U_B_MONO]);;

let BEAL_RATE_LADDER_FITS_LE = prove
 (`!s x y a b. beal_rate_ladder_fits s x a /\ beal_rate_ladder_fits s y b /\
               beal_rate_ladder_box_le a b
               ==> x <= y`,
  REWRITE_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_le] THEN
   MESON_TAC[BEAL_RATE_LADDER_U_B_NONPOS]);;

let BEAL_RATE_LADDER_FITS_LT = prove
 (`!s x y a b. beal_rate_ladder_fits s x a /\ beal_rate_ladder_fits s y b /\
               beal_rate_ladder_box_lt a b
               ==> x < y`,
  REWRITE_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_lt] THEN
   REPEAT STRIP_TAC THEN
   MP_TAC(SPECL [`s:beal_rate`; `x + --y:real`;
                 `beal_rate_ladder_u_add (SND(a:beal_rate_ladder_box))
                                         (FST(b:beal_rate_ladder_box))`]
     BEAL_RATE_LADDER_U_B_NEGATIVE) THEN
   ASM_SIMP_TAC[BEAL_RATE_LADDER_U_B_ADD] THEN REAL_ARITH_TAC);;

let BEAL_RATE_LADDER_FITS_NEG = prove
 (`!s x a. beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s (--x) (beal_rate_ladder_box_neg a)`,
  SIMP_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_neg; REAL_NEG_NEG]);;

let BEAL_RATE_LADDER_FITS_ADD = prove
 (`!s x y a b. beal_rate_ladder_fits s x a /\ beal_rate_ladder_fits s y b
               ==> beal_rate_ladder_fits s (x + y)
                     (beal_rate_ladder_box_add a b)`,
  ASM_SMT_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_add;
    BEAL_RATE_LADDER_U_B_ADD]);;

let BEAL_RATE_LADDER_FITS_SUB = prove
 (`!s x y a b. beal_rate_ladder_fits s x a /\ beal_rate_ladder_fits s y b
               ==> beal_rate_ladder_fits s (x - y)
                     (beal_rate_ladder_box_sub a b)`,
  REWRITE_TAC[beal_rate_ladder_box_sub; real_sub] THEN
   MESON_TAC[BEAL_RATE_LADDER_FITS_ADD; BEAL_RATE_LADDER_FITS_NEG]);;

let BEAL_RATE_LADDER_FITS_MUL = prove
 (`!s x y a b. beal_rate_ladder_fits s x a /\ beal_rate_ladder_fits s y b
               ==> beal_rate_ladder_fits s (x * y)
                     (beal_rate_ladder_box_mul a b)`,
  REWRITE_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_mul] THEN
   REPEAT STRIP_TAC THENL
    [ASM_SIMP_TAC[GSYM REAL_MUL_RNEG; BEAL_RATE_LADDER_U_MUL_B; REAL_NEG_NEG];
     MATCH_MP_TAC BEAL_RATE_LADDER_U_MUL_B THEN ASM_REWRITE_TAC[]]);;

let BEAL_RATE_LADDER_FITS_INV = prove
 (`!s x a. beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s (inv x) (beal_rate_ladder_box_inv a)`,
  ASM_SMT_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_inv; REAL_INV_NEG;
    BEAL_RATE_LADDER_U_INV_B]);;

let BEAL_RATE_LADDER_FITS_DIV = prove
 (`!s x y a b. beal_rate_ladder_fits s x a /\ beal_rate_ladder_fits s y b
               ==> beal_rate_ladder_fits s (x / y)
                     (beal_rate_ladder_box_div a b)`,
  REWRITE_TAC[beal_rate_ladder_box_div; real_div] THEN
   MESON_TAC[BEAL_RATE_LADDER_FITS_MUL; BEAL_RATE_LADDER_FITS_INV]);;

let BEAL_RATE_LADDER_FITS_MAX = prove
 (`!s x y a b. beal_rate_ladder_fits s x a /\ beal_rate_ladder_fits s y b
               ==> beal_rate_ladder_fits s (max x y)
                     (beal_rate_ladder_box_max a b)`,
  REWRITE_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_max] THEN
   ASM_SMT_TAC[BEAL_RATE_LADDER_U_B_MIN_SAME; BEAL_RATE_LADDER_U_B_MONO;
     BEAL_RATE_LADDER_U_B_MAX_LEFT; BEAL_RATE_LADDER_U_B_MAX_RIGHT]);;

let BEAL_RATE_LADDER_FITS_MIN = prove
 (`!s x y a b. beal_rate_ladder_fits s x a /\ beal_rate_ladder_fits s y b
               ==> beal_rate_ladder_fits s (min x y)
                     (beal_rate_ladder_box_min a b)`,
  REPEAT STRIP_TAC THEN
   MP_TAC(SPECL [`s:beal_rate`; `--x:real`; `--y:real`;
                 `beal_rate_ladder_box_neg a`; `beal_rate_ladder_box_neg b`]
     BEAL_RATE_LADDER_FITS_MAX) THEN
   ASM_SIMP_TAC[BEAL_RATE_LADDER_FITS_NEG] THEN
   DISCH_THEN(MP_TAC o MATCH_MP BEAL_RATE_LADDER_FITS_NEG) THEN
   REWRITE_TAC[REAL_ARITH `--(max (--x) (--y)) = min x y`;
               beal_rate_ladder_box_neg; beal_rate_ladder_box_max;
               beal_rate_ladder_box_min]);;

let BEAL_RATE_LADDER_FITS_ABS = prove
 (`!s x a. beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s (abs x) (beal_rate_ladder_box_abs a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_rate_ladder_box_abs] THEN
   MATCH_MP_TAC BEAL_RATE_LADDER_FITS_INTER THEN
   ASM_SIMP_TAC[BEAL_RATE_LADDER_FITS_NN; REAL_ABS_POS;
     REAL_ARITH `abs x = max x (--x)`; BEAL_RATE_LADDER_FITS_MAX;
     BEAL_RATE_LADDER_FITS_NEG]);;

let BEAL_RATE_LADDER_FITS_SQ = prove
 (`!s x a. beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s (x pow 2) (beal_rate_ladder_box_sq a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_rate_ladder_box_sq] THEN
   ASM_SMT_TAC[BEAL_RATE_LADDER_FITS_INTER; BEAL_RATE_LADDER_FITS_NN;
     REAL_LE_POW_2; BEAL_RATE_LADDER_FITS_MUL]);;

let BEAL_RATE_LADDER_FITS_EXP = prove
 (`!s x a. beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s (exp x) (beal_rate_ladder_box_exp a)`,
  SIMP_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_exp;
            BEAL_RATE_LADDER_U_B_EXP_U; BEAL_RATE_LADDER_U_B_EXP_L]);;

(* The logarithm of a nonnegative number (the logarithm is lib_rlog) *)
let BEAL_RATE_LADDER_FITS_LOG_NN = prove
 (`!s x a. beal_rate_ladder_fits s x a /\ &0 <= x
           ==> beal_rate_ladder_fits s (lib_rlog x)
                 (beal_rate_ladder_box_log_nn a)`,
  SIMP_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_log_nn;
            BEAL_RATE_LADDER_U_LOG_U_B; BEAL_RATE_LADDER_U_LOG_L_B]);;

let BEAL_RATE_LADDER_FITS_LOG = prove
 (`!s x a. beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s (lib_rlog x)
                 (beal_rate_ladder_box_log a)`,
  ASM_SMT_TAC[LIB_RLOG_ABS; beal_rate_ladder_box_log;
    BEAL_RATE_LADDER_FITS_LOG_NN; BEAL_RATE_LADDER_FITS_ABS]);;

(* The square root, with the hypothesis &0 <= x *)
let BEAL_RATE_LADDER_FITS_SQRT = prove
 (`!s x a. &0 <= x /\ beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s (sqrt x) (beal_rate_ladder_box_sqrt a)`,
  SIMP_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_sqrt;
            BEAL_RATE_LADDER_U_B_SQRT_U; BEAL_RATE_LADDER_U_B_SQRT_L]);;

let BEAL_RATE_LADDER_FITS_NEG_BACK = prove
 (`!s x a. beal_rate_ladder_fits s (--x) a
           ==> beal_rate_ladder_fits s x (beal_rate_ladder_box_neg a)`,
  MESON_TAC[BEAL_RATE_LADDER_FITS_NEG; REAL_NEG_NEG]);;

let BEAL_RATE_LADDER_FITS_ABS_BACK = prove
 (`!s x a. beal_rate_ladder_fits s (abs x) a
           ==> beal_rate_ladder_fits s x (SND a,SND a)`,
  ASM_SMT_TAC[beal_rate_ladder_fits; BEAL_RATE_LADDER_U_B_MONO]);;

let BEAL_RATE_LADDER_FITS_EXP_BACK = prove
 (`!s x a. beal_rate_ladder_fits s (exp x) a
           ==> beal_rate_ladder_fits s x (beal_rate_ladder_box_log a)`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_FITS_LOG; LIB_RLOG_EXP]);;

let BEAL_RATE_LADDER_FITS_INV_BACK = prove
 (`!s x a. beal_rate_ladder_fits s (inv x) a
           ==> beal_rate_ladder_fits s x (beal_rate_ladder_box_inv a)`,
  MESON_TAC[BEAL_RATE_LADDER_FITS_INV; REAL_INV_INV]);;

let BEAL_RATE_LADDER_FITS_LOG_BACK = prove
 (`!s x a. beal_rate_ladder_fits s (lib_rlog x) a
           ==> beal_rate_ladder_fits s x
                 (SND(beal_rate_ladder_box_exp a),
                  SND(beal_rate_ladder_box_exp a))`,
  REPEAT GEN_TAC THEN
   DISCH_THEN(MP_TAC o MATCH_MP BEAL_RATE_LADDER_FITS_EXP) THEN
   ASM_SMT_TAC[beal_rate_ladder_fits; lib_rlog; REAL_EXP_0; EXP_LOG;
     BEAL_RATE_LADDER_U_B_MONO]);;

(* Binary exponentiation for powers with a constant exponent *)
let BEAL_RATE_LADDER_FITS_POW_ZERO = prove
 (`!s x. beal_rate_ladder_fits s (x pow 0) beal_rate_ladder_box_one`,
  REWRITE_TAC[real_pow; BEAL_RATE_LADDER_FITS_ONE]);;

let BEAL_RATE_LADDER_FITS_POW_ONE = prove
 (`!s x a. beal_rate_ladder_fits s x a ==> beal_rate_ladder_fits s (x pow 1) a`,
  REWRITE_TAC[REAL_POW_1]);;

let BEAL_RATE_LADDER_FITS_POW_DOUBLE = prove
 (`!s x k a. beal_rate_ladder_fits s (x pow k) a
             ==> beal_rate_ladder_fits s (x pow (k * 2))
                   (beal_rate_ladder_box_sq a)`,
  REWRITE_TAC[GSYM REAL_POW_POW; BEAL_RATE_LADDER_FITS_SQ]);;

let BEAL_RATE_LADDER_FITS_POW_ODD = prove
 (`!s x k a b.
        beal_rate_ladder_fits s x a /\ beal_rate_ladder_fits s (x pow k) b
        ==> beal_rate_ladder_fits s (x pow (k * 2 + 1))
              (beal_rate_ladder_box_mul (beal_rate_ladder_box_sq b) a)`,
  REPEAT STRIP_TAC THEN
   ASM_SIMP_TAC[REAL_POW_ADD; REAL_POW_1; GSYM REAL_POW_POW;
     BEAL_RATE_LADDER_FITS_MUL; BEAL_RATE_LADDER_FITS_SQ]);;

let BEAL_RATE_LADDER_FITS_ZPOW_NAT = prove
 (`!s x (k:num) a. beal_rate_ladder_fits s (x pow k) a
                   ==> beal_rate_ladder_fits s (x zpow (&k)) a`,
  REWRITE_TAC[REAL_ZPOW_NUM]);;

let BEAL_RATE_LADDER_FITS_ZPOW_NEG = prove
 (`!s x (k:num) a.
        beal_rate_ladder_fits s (x pow k) a
        ==> beal_rate_ladder_fits s (x zpow (-- &k))
              (beal_rate_ladder_box_inv a)`,
  REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; BEAL_RATE_LADDER_FITS_INV]);;

(* ------------------------------------------------------------------------- *)
(* Floors, ceilings, literals and natural-number arithmetic.                 *)
(* ------------------------------------------------------------------------- *)

let beal_rate_ladder_box_floor = new_definition
 `beal_rate_ladder_box_floor (a:beal_rate_ladder_box):beal_rate_ladder_box =
    (FST(beal_rate_ladder_box_max
          (beal_rate_ladder_box_sub a beal_rate_ladder_box_one)
          beal_rate_ladder_box_zero),
     SND(beal_rate_ladder_box_max a beal_rate_ladder_box_zero))`;;

let beal_rate_ladder_box_ceil = new_definition
 `beal_rate_ladder_box_ceil (a:beal_rate_ladder_box):beal_rate_ladder_box =
    (FST(beal_rate_ladder_box_max a beal_rate_ladder_box_zero),
     SND(beal_rate_ladder_box_max
          (beal_rate_ladder_box_add a beal_rate_ladder_box_one)
          beal_rate_ladder_box_zero))`;;

(* The box for literals up to this scale *)
let beal_rate_ladder_box_tiny = new_definition
 `beal_rate_ladder_box_tiny:beal_rate_ladder_box =
    (Beal_rate_ladder_u_neg (&0),Beal_rate_ladder_u_pos (&1))`;;

let beal_rate_ladder_box_lit = new_definition
 `beal_rate_ladder_box_lit (n:num):beal_rate_ladder_box =
    if n = 0 then beal_rate_ladder_box_zero
    else if n = 1 then beal_rate_ladder_box_one
    else if n <= 1000000000000000000000000000000
    then beal_rate_ladder_box_tiny
    else (Beal_rate_ladder_u_neg (&0),Beal_rate_ladder_u_any)`;;

(* the natural numbers floor x and ceiling x of a nonnegative real, cast     *)
(* back to the reals (lemmas of the proofs below)                            *)
let BEAL_RATE_PAIR_NAT_FLOOR = prove
 (`!x. &0 <= x ==> &(num_of_int(int_of_real(floor x))) = floor x`,
  ASM_SMT_TAC[FLOOR_POS; int_of_num]);;

let BEAL_RATE_PAIR_NAT_CEIL = prove
 (`!x. &0 <= x
       ==> &(num_of_int(int_of_real(--(floor(--x))))) = --(floor(--x))`,
  ASM_SMT_TAC[INTEGER_POS; FLOOR; INTEGER_NEG; int_of_num]);;

(* The floor, with the hypothesis &0 <= x *)
let BEAL_RATE_LADDER_FITS_FLOOR = prove
 (`!s x a. &0 <= x /\ beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s (&(num_of_int(int_of_real(floor x))))
                 (beal_rate_ladder_box_floor a)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_RATE_PAIR_NAT_FLOOR] THEN
  SUBGOAL_THEN
   `beal_rate_ladder_fits s (max (x - &1) (&0))
      (beal_rate_ladder_box_max
        (beal_rate_ladder_box_sub a beal_rate_ladder_box_one)
        beal_rate_ladder_box_zero) /\
    beal_rate_ladder_fits s (max x (&0))
      (beal_rate_ladder_box_max a beal_rate_ladder_box_zero)`
  MP_TAC THENL
   [ASM_SIMP_TAC[BEAL_RATE_LADDER_FITS_MAX; BEAL_RATE_LADDER_FITS_SUB;
                 BEAL_RATE_LADDER_FITS_ONE; BEAL_RATE_LADDER_FITS_ZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_floor;
    BEAL_RATE_LADDER_U_B_MONO; FLOOR; FLOOR_POS_LE]);;

(* The ceiling, with the hypothesis &0 <= x *)
let BEAL_RATE_LADDER_FITS_CEIL = prove
 (`!s x a. &0 <= x /\ beal_rate_ladder_fits s x a
           ==> beal_rate_ladder_fits s
                 (&(num_of_int(int_of_real(--(floor(--x))))))
                 (beal_rate_ladder_box_ceil a)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_RATE_PAIR_NAT_CEIL] THEN
  SUBGOAL_THEN
   `beal_rate_ladder_fits s (max x (&0))
      (beal_rate_ladder_box_max a beal_rate_ladder_box_zero) /\
    beal_rate_ladder_fits s (max (x + &1) (&0))
      (beal_rate_ladder_box_max
        (beal_rate_ladder_box_add a beal_rate_ladder_box_one)
        beal_rate_ladder_box_zero)`
  MP_TAC THENL
   [ASM_SIMP_TAC[BEAL_RATE_LADDER_FITS_MAX; BEAL_RATE_LADDER_FITS_ADD;
                 BEAL_RATE_LADDER_FITS_ONE; BEAL_RATE_LADDER_FITS_ZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_rate_ladder_fits; beal_rate_ladder_box_ceil;
    BEAL_RATE_LADDER_U_B_MONO; FLOOR]);;

let BEAL_RATE_LADDER_FITS_NAT_NN = prove
 (`!s (k:num). beal_rate_ladder_fits s (&k) beal_rate_ladder_box_nn`,
  SIMP_TAC[BEAL_RATE_LADDER_FITS_NN; REAL_POS]);;

let BEAL_RATE_LADDER_FITS_LIT = prove
 (`!s (n:num). beal_rate_ladder_fits s (&n) (beal_rate_ladder_box_lit n)`,
  ASM_SMT_TAC[beal_rate_ladder_box_lit; BEAL_RATE_LADDER_FITS_ZERO;
    BEAL_RATE_LADDER_FITS_ONE; beal_rate_ladder_fits; beal_rate_ladder_box_tiny;
    beal_rate_ladder_u_b; BEAL_RATE_LADDER_L_ZERO;
      BEAL_RATE_LADDER_L_ONE_BIG]);;

let BEAL_RATE_LADDER_FITS_NAT_ADD = prove
 (`!s (x:num) (y:num) a b.
        beal_rate_ladder_fits s (&x) a /\ beal_rate_ladder_fits s (&y) b
        ==> beal_rate_ladder_fits s (&(x + y)) (beal_rate_ladder_box_add a b)`,
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; BEAL_RATE_LADDER_FITS_ADD]);;

let BEAL_RATE_LADDER_FITS_NAT_SUCC = prove
 (`!s (x:num) a.
        beal_rate_ladder_fits s (&x) a
        ==> beal_rate_ladder_fits s (&(SUC x))
              (beal_rate_ladder_box_add a beal_rate_ladder_box_one)`,
  SIMP_TAC[GSYM REAL_OF_NUM_SUC; BEAL_RATE_LADDER_FITS_ADD;
    BEAL_RATE_LADDER_FITS_ONE]);;

(* Subtraction of natural numbers (truncated) *)
let BEAL_RATE_LADDER_FITS_NAT_SUB = prove
 (`!s (x:num) (y:num) a b.
        beal_rate_ladder_fits s (&x) a /\ beal_rate_ladder_fits s (&y) b
        ==> beal_rate_ladder_fits s (&(x - y))
              (beal_rate_ladder_box_max (beal_rate_ladder_box_sub a b)
                                        beal_rate_ladder_box_zero)`,
  REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `&(x - y):real = max (&x - &y) (&0)` SUBST1_TAC THENL
    [ASM_SMT_TAC[];
     MATCH_MP_TAC BEAL_RATE_LADDER_FITS_MAX THEN
     ASM_SIMP_TAC[BEAL_RATE_LADDER_FITS_SUB; BEAL_RATE_LADDER_FITS_ZERO]]);;

let BEAL_RATE_LADDER_FITS_NAT_MUL = prove
 (`!s (x:num) (y:num) a b.
        beal_rate_ladder_fits s (&x) a /\ beal_rate_ladder_fits s (&y) b
        ==> beal_rate_ladder_fits s (&(x * y)) (beal_rate_ladder_box_mul a b)`,
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; BEAL_RATE_LADDER_FITS_MUL]);;

let BEAL_RATE_LADDER_FITS_NAT_MIN = prove
 (`!s (x:num) (y:num) a b.
        beal_rate_ladder_fits s (&x) a /\ beal_rate_ladder_fits s (&y) b
        ==> beal_rate_ladder_fits s (&(MIN x y))
              (beal_rate_ladder_box_min a b)`,
  REWRITE_TAC[GSYM REAL_OF_NUM_MIN; BEAL_RATE_LADDER_FITS_MIN]);;

let BEAL_RATE_LADDER_FITS_NAT_MAX = prove
 (`!s (x:num) (y:num) a b.
        beal_rate_ladder_fits s (&x) a /\ beal_rate_ladder_fits s (&y) b
        ==> beal_rate_ladder_fits s (&(MAX x y))
              (beal_rate_ladder_box_max a b)`,
  REWRITE_TAC[GSYM REAL_OF_NUM_MAX; BEAL_RATE_LADDER_FITS_MAX]);;

(* Division of natural numbers (x DIV 0 = 0) *)
let BEAL_RATE_LADDER_FITS_NAT_DIV = prove
 (`!s (x:num) (y:num) a b.
        beal_rate_ladder_fits s (&x) a /\ beal_rate_ladder_fits s (&y) b
        ==> beal_rate_ladder_fits s (&(x DIV y))
              (beal_rate_ladder_box_floor (beal_rate_ladder_box_div a b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:beal_rate`; `&x / &y`; `beal_rate_ladder_box_div a b`]
    BEAL_RATE_LADDER_FITS_FLOOR) THEN
  ASM_SMT_TAC[BEAL_RATE_LADDER_FITS_DIV; REAL_LE_DIV; FLOOR_NUM; FLOOR_DIV_DIV;
    int_of_num]);;

let BEAL_RATE_LADDER_FITS_NAT_POW = prove
 (`!s (x:num) k a.
        beal_rate_ladder_fits s (&x pow k) a
        ==> beal_rate_ladder_fits s (&(x EXP k)) a`,
  REWRITE_TAC[REAL_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* Powers of rates: the scale rate s and other rates t.                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_RATE_R_MONO = prove
 (`!s t k. beal_rate_le s t /\ &0 <= k
           ==> beal_rate_r s k <= beal_rate_r t k`,
  ASM_SMT_TAC[beal_rate_le; beal_rate_r; INT_OF_NUM_OF_INT; REAL_ZPOW_NUM;
    REAL_POW_LE2]);;

let BEAL_RATE_R_ANTI = prove
 (`!s t k. beal_rate_le s t /\ k <= &0
           ==> beal_rate_r t k <= beal_rate_r s k`,
  ASM_SMT_TAC[BEAL_RATE_R_MONO; BEAL_RATE_R_NEG; REAL_LE_INV2;
    BEAL_RATE_R_POS]);;

let beal_rate_ladder_box_home = new_definition
 `beal_rate_ladder_box_home (k:int) =
    beal_rate_ladder_box_rung (k * beal_rate_ladder_res)`;;

let beal_rate_ladder_box_home_ok = new_definition
 `beal_rate_ladder_box_home_ok (k:int) <=>
    abs(k * beal_rate_ladder_res) <= beal_rate_ladder_cap`;;

let beal_rate_ladder_box_foreign = new_definition
 `beal_rate_ladder_box_foreign (k:int):beal_rate_ladder_box =
    if &0 < k then (Beal_rate_ladder_u_neg (&0),Beal_rate_ladder_u_any)
    else if k < &0 then (Beal_rate_ladder_u_zero,Beal_rate_ladder_u_pos (&0))
    else beal_rate_ladder_box_one`;;

(* The powers of the scale are rungs *)
let BEAL_RATE_LADDER_FITS_HOME = prove
 (`!s k. beal_rate_ladder_box_home_ok k
         ==> beal_rate_ladder_fits s (beal_rate_r s k)
               (beal_rate_ladder_box_home k)`,
  SIMP_TAC[beal_rate_ladder_box_home_ok; beal_rate_ladder_box_home;
            BEAL_RATE_LADDER_L_RATE; BEAL_RATE_LADDER_FITS_RUNG]);;

(* The powers of any rate, by their signs *)
let BEAL_RATE_LADDER_FITS_FOREIGN = prove
 (`!s t k. beal_rate_ladder_fits s (beal_rate_r t k)
             (beal_rate_ladder_box_foreign k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_rate_ladder_box_foreign] THEN
   COND_CASES_TAC THENL
    [ASM_SMT_TAC[beal_rate_ladder_fits; beal_rate_ladder_u_b;
      BEAL_RATE_LADDER_L_ZERO; BEAL_RATE_R_MONOTONE;
      BEAL_RATE_R_ZERO];
     ALL_TAC] THEN
   ASM_SMT_TAC[beal_rate_ladder_fits; beal_rate_ladder_u_b;
     BEAL_RATE_LADDER_L_ZERO; BEAL_RATE_R_POS; BEAL_RATE_R_MONOTONE;
     BEAL_RATE_R_ZERO; BEAL_RATE_LADDER_FITS_ONE]);;

let beal_rate_ladder_box_smaller = new_definition
 `beal_rate_ladder_box_smaller (k:int) =
    beal_rate_ladder_box_inter (beal_rate_ladder_box_foreign k)
      (if k < &0
       then beal_rate_ladder_box_above (beal_rate_ladder_box_home k)
       else beal_rate_ladder_box_below (beal_rate_ladder_box_home k))`;;

let beal_rate_ladder_box_larger = new_definition
 `beal_rate_ladder_box_larger (k:int) =
    beal_rate_ladder_box_inter (beal_rate_ladder_box_foreign k)
      (if k < &0
       then beal_rate_ladder_box_below (beal_rate_ladder_box_home k)
       else beal_rate_ladder_box_above (beal_rate_ladder_box_home k))`;;

(* The powers of a rate t <= s *)
let BEAL_RATE_LADDER_FITS_SMALLER = prove
 (`!s t k. beal_rate_ladder_box_home_ok k /\ beal_rate_le t s
           ==> beal_rate_ladder_fits s (beal_rate_r t k)
                 (beal_rate_ladder_box_smaller k)`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[beal_rate_ladder_box_smaller;
    BEAL_RATE_LADDER_FITS_INTER; BEAL_RATE_LADDER_FITS_FOREIGN;
    BEAL_RATE_LADDER_FITS_ABOVE; BEAL_RATE_LADDER_FITS_HOME; BEAL_RATE_R_ANTI;
    BEAL_RATE_LADDER_FITS_BELOW; BEAL_RATE_R_MONO]);;

(* The powers of a rate t >= s *)
let BEAL_RATE_LADDER_FITS_LARGER = prove
 (`!s t k. beal_rate_ladder_box_home_ok k /\ beal_rate_le s t
           ==> beal_rate_ladder_fits s (beal_rate_r t k)
                 (beal_rate_ladder_box_larger k)`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[beal_rate_ladder_box_larger;
    BEAL_RATE_LADDER_FITS_INTER; BEAL_RATE_LADDER_FITS_FOREIGN;
    BEAL_RATE_LADDER_FITS_BELOW; BEAL_RATE_LADDER_FITS_HOME; BEAL_RATE_R_ANTI;
    BEAL_RATE_LADDER_FITS_ABOVE; BEAL_RATE_R_MONO]);;

let BEAL_RATE_LADDER_FITS_VIA_N = prove
 (`!s t (k:num) a.
        beal_rate_ladder_fits s (beal_rate_r t (&k)) a
        ==> beal_rate_ladder_fits s (&(beal_rate_n t k)) a`,
  REWRITE_TAC[BEAL_RATE_CAST_N]);;

let BEAL_RATE_LADDER_FITS_VIA_BASE = prove
 (`!s t a. beal_rate_ladder_fits s (beal_rate_r t (&1)) a
           ==> beal_rate_ladder_fits s (&(beal_rate_base t)) a`,
  REWRITE_TAC[BEAL_RATE_R_ONE]);;

(* ------------------------------------------------------------------------- *)
(* Helper lemmas: casts and comparisons (they are REAL_OF_NUM_LE,            *)
(* REAL_OF_NUM_LT, REAL_OF_NUM_EQ and linear arithmetic).                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_RATE_LADDER_HELPER_N_TO_LE = prove
 (`!x y:num. x <= y ==> &x <= &y`,
  REWRITE_TAC[REAL_OF_NUM_LE]);;

let BEAL_RATE_LADDER_HELPER_N_TO_EQ = prove
 (`!x y:num. x = y ==> &x = &y`,
  REWRITE_TAC[REAL_OF_NUM_EQ]);;

let BEAL_RATE_LADDER_HELPER_N_OF_LE = prove
 (`!x y:num. &x <= &y ==> x <= y`,
  REWRITE_TAC[REAL_OF_NUM_LE]);;

let BEAL_RATE_LADDER_HELPER_N_OF_LT = prove
 (`!x y:num. &x < &y ==> x < y`,
  REWRITE_TAC[REAL_OF_NUM_LT]);;

let BEAL_RATE_LADDER_HELPER_N_OF_EQ = prove
 (`!x y:num. &x = &y ==> x = y`,
  REWRITE_TAC[REAL_OF_NUM_EQ]);;

let BEAL_RATE_LADDER_HELPER_EQ_TO_GE = prove
 (`!x y:real. x = y ==> y <= x`,
  REAL_ARITH_TAC);;

let BEAL_RATE_LADDER_HELPER_EQ_OF_LE = prove
 (`!x y:real. x <= y /\ y <= x ==> x = y`,
  REAL_ARITH_TAC);;

type_invention_error := false;;
