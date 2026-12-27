(* ========================================================================= *)
(* The bridge (the files Beal/beal_cyclic_*.ml): the degree-six bound. For   *)
(* a primitive sum x, y, z with z cube-full, the cover of degree six at the  *)
(* cube root of (sy + sx)/(sy - sx), sx^2 = +-x, sy^2 = +-y, gives           *)
(* r log x + s log y <= max(beal_log_ht x y z / 3, 10) + 2.333 for the       *)
(* weights of the tables beal_short_weight, beal_long_weight.                *)
(*                                                                           *)
(* Main result: BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL,                            *)
(*   |- !x y z a b r s.                                                      *)
(*        beal_primitive_sum x y z /\                                        *)
(*        beal_short_weight a r /\ beal_long_weight b s /\                   *)
(*        beal_full a x /\ beal_full b y /\ beal_full 3 z                    *)
(*        ==> r * log(&x) + s * log(&y)                                      *)
(*            <= max (beal_log_ht x y z / &3) (&10) + &2333 / &1000          *)
(* (the weights are those of Beal/beal_cyclic_bounds.ml). Its proof applies  *)
(* the global inequality (the theorem BEAL_CYCLIC_BRIDGE) with the index     *)
(* set {0} to the one point (sy + sx) / (sy - sx), from                      *)
(* BEAL_CYCLIC_DEGREE_SIX_SIGNED, _ENVELOPE, _ARCH, _LOCAL_ESTIMATE,         *)
(* _OVERHEAD of this file and the prime sums.                                *)
(*                                                                           *)
(* The constants (representation: Beal/beal_cyclic_jets.ml).                 *)
(* - beal_cyclic_degree_six_w p, beal_cyclic_degree_six_cap p: 1 and 2/3     *)
(*   at p = 2, 0 otherwise.                                                  *)
(* - beal_cyclic_degree_six_rate s m i (s a boolean): the rates allowable    *)
(*   for multiplicity at least m.                                            *)
(* - beal_cyclic_degree_six_at p f r t g: the gain including the             *)
(*   common-factor correction.                                               *)
(* - beal_cyclic_degree_six_input p f x m: simultaneous coarse (integral)    *)
(*   and fine (multiplicity) bounds on a square root.                        *)
(* - The absolute value of an integer xx is num_of_int(abs xx); the          *)
(*   exponent of p in a is index p a; the natural numbers are x, y, z as in  *)
(*   the main result, the exponents a, b are ea, eb in the proofs, the       *)
(*   weights are r, s; the signed integers are xx, yy, their square roots    *)
(*   sx, sy.                                                                 *)
(*                                                                           *)
(* The statements.                                                           *)
(* - BEAL_CYCLIC_DEGREE_SIX_ARCH is stated for complex numbers sx, sy; the   *)
(*   exponent is written &2 / &(beal_cyclic_shape_n beal_cyclic_hex), the    *)
(*   form in which the global inequality needs it.                           *)
(* - BEAL_CYCLIC_DEGREE_SIX_ENVELOPE: R is a finite set of algebraic         *)
(*   numbers; the square roots are algebraic by their equations.             *)
(*                                                                           *)
(* The proofs.                                                               *)
(* - BEAL_CYCLIC_DEGREE_SIX_SHORT, _LONG, _OVERHEAD are proved by            *)
(*   BEAL_NUM_TAC of Beal/beal_numerics.ml after unfolding the definitions:  *)
(*   the eight inequalities for the score in beal_cyclic_degree_six_rate     *)
(*   have margins between 2.9e-6 (long, m = 7) and 1.4e-5; the overhead is   *)
(*   2.3325208... <= 2.333.                                                  *)
(* - BEAL_CYCLIC_DEGREE_SIX_ARCH: for the concavity of the power 2/3 the     *)
(*   polynomial inequality (a^2 + b^2)^3 <= 2 (a^3 + b^3)^2 for the cube     *)
(*   roots a, b of the two norms is used (_BOUND_CONCAVE).                   *)
(* - BEAL_CYCLIC_DEGREE_SIX_INPUT_TWO_DIV: the HOL term Cx(&2) * x / y is    *)
(*   2 (x / y), so the quotient is formed first and then multiplied by 2.    *)
(* - BEAL_CYCLIC_DEGREE_SIX_ACTIVE: the quotient (vd + 2 vf) / d is a        *)
(*   variable e with e d = vd + 2 vf.                                        *)
(* - BEAL_CYCLIC_DEGREE_SIX_LOCAL_ESTIMATE, the primes of y: index p x = 0   *)
(*   because p does not divide x.                                            *)
(*                                                                           *)
(* Lemmas and tools (prefix BEAL_CYCLIC_DEGREE_SIX_BOUND_): _JBOUND_VAL,     *)
(* _JEXACT_VAL (the first clauses of beal_jbound, beal_jexact),              *)
(* BEAL_PRIMITIVE_SUM_POS_COPRIME (those of beal_primitive_sum), the tactic  *)
(* _ARGS_TAC (the same predicate with real arguments equal by linear         *)
(* arithmetic), _HEX (the constants vd, wild, vf of the hex shape at a       *)
(* prime), _INDEX_COPRIME, _NORM2 (the norm of a square root of an           *)
(* integer), _PARALLELOGRAM, _CONCAVE, _ENV_MAP (an endomorphism of the      *)
(* algebraic numbers maps the ratio to itself or to its inverse).            *)
(*                                                                           *)
(* Inputs: BEAL_CYCLIC_BRIDGE, the jet algebra, BEAL_JEXACT_PEEL_SQ,         *)
(* BEAL_CYCLIC_SHAPE_LOCAL_SCALED, _LOCAL_INACTIVE, _LOCAL_LIGHT, the prime  *)
(* sums, BEAL_CYCLIC_SHAPE_EXISTS_ROOT; the numeric tool                     *)
(* Beal/beal_numerics.ml.                                                    *)
(* Used in Beal/beal_cyclic_degree_twelve_local.ml                           *)
(* (BEAL_CYCLIC_DEGREE_SIX_UNIT_FACTORS) and                                 *)
(* Beal/beal_cyclic_degree_twelve_bound.ml                                   *)
(* (BEAL_CYCLIC_DEGREE_SIX_INT_EXACT).                                       *)
(* Priority: num (integer, real and complex quantities are annotated).       *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m3_coeff_a.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_bounds.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_shape.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_valuation.ml";;
needs "Beal/beal_cyclic_jets_algebra.ml";;
needs "Beal/beal_cyclic_jets_cast.ml";;
needs "Beal/beal_cyclic_jets_peel.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_cyclic_score.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_prime_sum.ml";;
needs "Beal/beal_numerics.ml";;
needs "Beal/beal_cyclic_bridge.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Constants.                                                                *)
(* ------------------------------------------------------------------------- *)

let beal_cyclic_degree_six_w = new_definition
 `beal_cyclic_degree_six_w (p:num) = if p = 2 then &1 else &0`;;

let beal_cyclic_degree_six_cap = new_definition
 `beal_cyclic_degree_six_cap (p:num) =
        &2 / &3 * beal_cyclic_degree_six_w p`;;

let BEAL_CYCLIC_DEGREE_SIX_TWO = prove
 (`!p f. beal_pabs p f
         ==> beal_vexact p f (Cx(&2)) (beal_cyclic_degree_six_w p)`,
  REWRITE_TAC[beal_cyclic_degree_six_w; BEAL_VEXACT_TWO]);;

let BEAL_CYCLIC_DEGREE_SIX_W_BOUNDS = prove
 (`!p. &0 <= beal_cyclic_degree_six_w p /\
       beal_cyclic_degree_six_w p <= &1`,
  ASM_SMT_TAC[beal_cyclic_degree_six_w]);;

let BEAL_CYCLIC_DEGREE_SIX_WILD_HEX = prove
 (`!p. beal_cyclic_shape_wild beal_cyclic_hex p =
       &2 * beal_cyclic_shape_vd beal_cyclic_hex p`,
  REWRITE_TAC[beal_cyclic_shape_vd] THEN REAL_ARITH_TAC);;

(* Rates allowable for multiplicity at least m. *)

let beal_cyclic_degree_six_rate = new_definition
 `beal_cyclic_degree_six_rate (s:bool) (m:real) (i:real) <=>
        &4 <= m /\
        &2 * i <= &1 - &2 / m /\
        &2 * i <= beal_cyclic_shape_score (&4)
                    (beal_cyclic_shape_weight_log beal_cyclic_hex s)
                    (&1) (&1 - &2 / m)`;;

let BEAL_CYCLIC_DEGREE_SIX_SHORT = prove
 (`!ea r. beal_short_weight ea r
          ==> beal_cyclic_degree_six_rate T (&ea) r`,
  REWRITE_TAC[beal_short_weight] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_cyclic_degree_six_rate; beal_cyclic_shape_score;
                  beal_cyclic_shape_weight_log] THEN
  BEAL_NUM_TAC);;

let BEAL_CYCLIC_DEGREE_SIX_LONG = prove
 (`!eb s. beal_long_weight eb s
          ==> beal_cyclic_degree_six_rate F (&eb) s`,
  REWRITE_TAC[beal_long_weight] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_cyclic_degree_six_rate; beal_cyclic_shape_score;
                  beal_cyclic_shape_weight_log] THEN
  BEAL_NUM_TAC);;

(* Gain including the common-factor correction. *)

let beal_cyclic_degree_six_at = new_definition
 `beal_cyclic_degree_six_at (p:num) (f:complex->real) (r:complex)
                            (t:complex) (g:real) <=>
        beal_cyclic_shape_local beal_cyclic_hex p f (&4) (r / t)
          (g - beal_cyclic_shape_vd beal_cyclic_hex p -
           beal_cyclic_shape_pad_min beal_cyclic_hex p f r t) /\
        beal_cyclic_shape_pad_min beal_cyclic_hex p f r t <=
        beal_cyclic_degree_six_cap p`;;

(* ------------------------------------------------------------------------- *)
(* Tools of this file: the first clauses of beal_jbound, beal_jexact, of     *)
(* beal_primitive_sum, and a tactic for P x a d ==> P x a' d' when the real  *)
(* arguments agree by linear arithmetic from the assumptions.                *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_DEGREE_SIX_BOUND_JBOUND_VAL = prove
 (`!p (f:complex->real) x a d.
        beal_jbound p f x a d ==> beal_vbound p f x a`,
  SIMP_TAC[beal_jbound]);;

let BEAL_CYCLIC_DEGREE_SIX_BOUND_JEXACT_VAL = prove
 (`!p (f:complex->real) x a d.
        beal_jexact p f x a d ==> beal_vexact p f x a`,
  SIMP_TAC[beal_jexact]);;

(* The positivity and coprimality clauses of beal_primitive_sum              *)
let BEAL_PRIMITIVE_SUM_POS_COPRIME = prove
 (`!a b c. beal_primitive_sum a b c
           ==> 0 < a /\ 0 < b /\ 0 < c /\
               coprime(a,b) /\ coprime(b,c) /\ coprime(a,c)`,
  SIMP_TAC[beal_primitive_sum]);;

let BEAL_CYCLIC_DEGREE_SIX_BOUND_ARGS_TAC : tactic =
  MATCH_MP_TAC EQ_IMP THEN
  REPEAT(MK_COMB_TAC THENL [ALL_TAC; REFL_TAC ORELSE ASM_REAL_ARITH_TAC]) THEN
  REFL_TAC;;

(* The constants of the hex shape at a prime (for the proof of               *)
(* BEAL_CYCLIC_DEGREE_SIX_ACTIVE).                                           *)

let BEAL_CYCLIC_DEGREE_SIX_BOUND_HEX = prove
 (`!p s. &0 <= beal_cyclic_shape_vd beal_cyclic_hex p /\
         beal_cyclic_shape_vd beal_cyclic_hex p <= &1 / &2 /\
         beal_cyclic_shape_wild beal_cyclic_hex p =
         &2 * beal_cyclic_shape_vd beal_cyclic_hex p /\
         &0 <= beal_cyclic_shape_vf beal_cyclic_hex p s /\
         beal_cyclic_shape_vf beal_cyclic_hex p s <=
         beal_cyclic_shape_vd beal_cyclic_hex p`,
  ASM_SMT_TAC[beal_cyclic_shape_vf; beal_cyclic_shape_vd;
    beal_cyclic_shape_wild]);;

(* ------------------------------------------------------------------------- *)
(* Active primes, inactive primes, the primes of the cube.                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_DEGREE_SIX_ACTIVE = prove
 (`!p f s mm i m r t.
        beal_pabs p f /\ beal_cyclic_degree_six_rate s mm i /\ mm <= m /\
        beal_jbound p f (r / t - beal_cyclic_shape_eps s)
                    (m / &2) (m / &2 - &1) /\
        beal_vexact p f r (&0) /\ beal_vexact p f t (&0)
        ==> beal_cyclic_degree_six_at p f r t (i * m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_degree_six_rate] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cyclic_degree_six_at; beal_cyclic_shape_pad_min;
    BEAL_VEXACT_PAD_VAL; REAL_ARITH `min (&0) (&0) = &0`; REAL_MUL_RZERO;
    REAL_SUB_RZERO] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[beal_cyclic_degree_six_cap;
      BEAL_CYCLIC_DEGREE_SIX_W_BOUNDS]] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_SIX_BOUND_HEX) THEN
  ABBREV_TAC `vd = beal_cyclic_shape_vd beal_cyclic_hex p` THEN
  ABBREV_TAC `vf = beal_cyclic_shape_vf beal_cyclic_hex p s` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < mm /\ &0 <= m` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* The number 2 / mm. *)
  SUBGOAL_THEN
   `&0 < &2 / mm /\ &0 <= &2 / mm /\ &2 / mm <= &1 / &2 /\
    mm * &2 / mm = &2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_IMP_LE; REAL_OF_NUM_LT;
                 ARITH; REAL_LE_LDIV_EQ] THEN
    CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < mm` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  (* m/2 (1 - 2/mm) <= m/2 - 1, and i m <= m/2 (1 - 2/mm). *)
  SUBGOAL_THEN `m / &2 * (&1 - &2 / mm) <= m / &2 - &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`mm:real`; `m:real`; `&2 / mm`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `i * m <= m / &2 * (&1 - &2 / mm)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2 * i`; `&1 - &2 / mm`; `m:real`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = &1 - &2 / mm` THEN
  ASM_CASES_TAC `m / &2 * d <= vd + &2 * vf` THENL
   [MATCH_MP_TAC BEAL_CYCLIC_SHAPE_LOCAL_LIGHT THEN
    MAP_EVERY EXISTS_TAC [`s:bool`; `m / &2`] THEN
    ASM_REWRITE_TAC[beal_cyclic_shape_depth] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e = (vd + &2 * vf) / d` THEN
  SUBGOAL_THEN `e * d = vd + &2 * vf /\ &0 <= e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_DIV_RMUL; REAL_LE_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e * d <= e * &1 /\ e * (&2 * i) <= e * d /\ e <= m / &2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CYCLIC_SHAPE_LOCAL_SCALED THEN
  MAP_EVERY EXISTS_TAC
   [`s:bool`; `m / &2`; `m / &2 - e`; `d:real`; `&2 * i`] THEN
  ASM_REWRITE_TAC[beal_cyclic_shape_depth] THEN ASM_REAL_ARITH_TAC);;

let BEAL_CYCLIC_DEGREE_SIX_INACTIVE = prove
 (`!p f x y al be dl.
        beal_pabs p f /\
        beal_jexact p f (x / y) (al - be) (al - be - dl) /\
        beal_vexact p f x al /\ beal_vexact p f y be /\
        &0 <= dl /\ &3 * dl <= al + be /\
        &0 <= min al be /\ min al be <= beal_cyclic_degree_six_w p
        ==> beal_cyclic_degree_six_at p f x y (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cyclic_degree_six_at; beal_cyclic_shape_pad_min;
    beal_cyclic_shape_n; BEAL_VEXACT_PAD_VAL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CYCLIC_SHAPE_LOCAL_INACTIVE THEN
    ASM_SMT_TAC[BEAL_CYCLIC_DEGREE_SIX_WILD_HEX; beal_cyclic_shape_n];
    REWRITE_TAC[beal_cyclic_degree_six_cap] THEN ASM_REAL_ARITH_TAC]);;

let BEAL_CYCLIC_DEGREE_SIX_AT_C = prove
 (`!p f x y m.
        beal_pabs p f /\ &3 <= m /\
        beal_jexact p f (y pow 2 - x pow 2) m (m - &1) /\
        beal_jexact p f x (&0) (&0 - &1)
        ==> beal_cyclic_degree_six_at p f (y + x) (y - x) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_SIX_W_BOUNDS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `y:complex`; `x:complex`;
                `m:real`; `beal_cyclic_degree_six_w p`]
    BEAL_JEXACT_PEEL_SQ) THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_SIX_TWO] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC BEAL_CYCLIC_DEGREE_SIX_INACTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`beal_cyclic_degree_six_w p`; `m - beal_cyclic_degree_six_w p`;
      `&1`];
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_SIX_INACTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`m - beal_cyclic_degree_six_w p`; `beal_cyclic_degree_six_w p`;
      `&1`]] THEN
  ASM_SMT_TAC[BEAL_JEXACT_DIV_LOSS; BEAL_CYCLIC_DEGREE_SIX_BOUND_JEXACT_VAL]);;

(* ------------------------------------------------------------------------- *)
(* Local calculations. Simultaneous coarse (integral) and fine               *)
(* (multiplicity) bounds on a square root.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_cyclic_degree_six_input = new_definition
 `beal_cyclic_degree_six_input (p:num) (f:complex->real) (x:complex)
                               (m:real) <=>
        &0 <= m /\
        beal_jexact p f x (m / &2)
          (max (&0) (m / &2 - &1) - beal_cyclic_degree_six_w p)`;;

let BEAL_CYCLIC_DEGREE_SIX_INPUT_BOUND = prove
 (`!p f x m.
        beal_pabs p f /\ beal_cyclic_degree_six_input p f x m
        ==> beal_jbound p f x (&0) (--(beal_cyclic_degree_six_w p))`,
  ASM_SMT_TAC[beal_cyclic_degree_six_input; BEAL_JBOUND_MONO;
    BEAL_JEXACT_BOUND]);;

let BEAL_CYCLIC_DEGREE_SIX_INPUT_TWO_DIV = prove
 (`!p f x y m.
        beal_pabs p f /\ beal_cyclic_degree_six_input p f x m /\
        beal_jexact p f y (&0) (--(beal_cyclic_degree_six_w p))
        ==> beal_jbound p f (Cx(&2) * x / y) (m / &2)
                        (max (&0) (m / &2 - &1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_degree_six_input] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_SIX_W_BOUNDS) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_SIX_TWO) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = beal_cyclic_degree_six_w p` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_jexact p f (Cx(&2)) w (&0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JBOUND_EXACT; BEAL_JBOUND_NATCAST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jexact p f (x / y) (m / &2)
                (min (m / &2 - w) (max (&0) (m / &2 - &1) - w))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `x:complex`; `y:complex`;
                  `m / &2`; `&0`; `max (&0) (m / &2 - &1) - w`; `--w:real`]
      BEAL_JEXACT_DIV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; BEAL_CYCLIC_DEGREE_SIX_BOUND_ARGS_TAC]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `Cx(&2)`; `x / y:complex`;
                `w:real`; `m / &2`; `&0`;
                `min (m / &2 - w) (max (&0) (m / &2 - &1) - w)`]
    BEAL_JEXACT_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_JEXACT_BOUND) THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_JBOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`w + m / &2`;
    `min (w + min (m / &2 - w) (max (&0) (m / &2 - &1) - w))
         (m / &2 + &0)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* The multiplicity of a prime of a full number, as an inequality of reals.  *)

let BEAL_CYCLIC_DEGREE_SIX_BOUND_FULL_LE = prove
 (`!p k n. beal_full k n /\ prime p /\ p divides n
           ==> &k <= &(index p n)`,
  REWRITE_TAC[beal_full; REAL_OF_NUM_LE] THEN MESON_TAC[]);;

let BEAL_CYCLIC_DEGREE_SIX_INT_EXACT = prove
 (`!p f (xx:int) a.
        beal_pabs p f /\ num_of_int(abs xx) = a /\ 0 < a
        ==> beal_jexact p f (Cx(real_of_int xx))
                        (&(index p a)) (&(index p a) - &1)`,
  ASM_SMT_TAC[BEAL_JEXACT_INTCAST]);;

let BEAL_CYCLIC_DEGREE_SIX_INPUT = prove
 (`!p f (xx:int) a ea sx.
        beal_pabs p f /\ num_of_int(abs xx) = a /\ 0 < a /\
        beal_full ea a /\ &4 <= &ea /\
        sx pow 2 = Cx(real_of_int xx)
        ==> beal_cyclic_degree_six_input p f sx (&(index p a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cyclic_degree_six_input; REAL_POS] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_SIX_INT_EXACT) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_SIX_TWO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `p divides a` THENL
   [SUBGOAL_THEN `&ea <= &(index p a):real` ASSUME_TAC THENL
     [ASM_MESON_TAC[BEAL_CYCLIC_DEGREE_SIX_BOUND_FULL_LE; BEAL_PABS_PRIME];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `sx:complex`;
                  `&(index p a):real`; `beal_cyclic_degree_six_w p`; `&1`;
                  `2`] BEAL_JEXACT_OF_POW) THEN
    ASM_REWRITE_TAC[] THEN BEAL_CYCLIC_DEGREE_SIX_BOUND_ARGS_TAC;
    SUBGOAL_THEN `index p a = 0` SUBST_ALL_TAC THENL
     [ASM_SIMP_TAC[INDEX_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `beal_jexact p f (Cx(real_of_int xx)) (&0) (&0 - &0)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_JBOUND_EXACT; BEAL_JBOUND_INTCAST;
        BEAL_CYCLIC_DEGREE_SIX_BOUND_JEXACT_VAL];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `sx:complex`; `&0`;
                  `beal_cyclic_degree_six_w p`; `&0`; `2`]
      BEAL_JEXACT_OF_POW) THEN
    ASM_REWRITE_TAC[] THEN BEAL_CYCLIC_DEGREE_SIX_BOUND_ARGS_TAC]);;

let BEAL_CYCLIC_DEGREE_SIX_UNIT_FACTORS = prove
 (`!p f x y.
        beal_pabs p f /\ beal_vexact p f (x * y) (&0) /\
        beal_vbound p f x (&0) /\ beal_vbound p f y (&0)
        ==> beal_vexact p f x (&0) /\ beal_vexact p f y (&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_vexact; beal_vbound; REAL_NEG_0; RPOW_0] THEN
  STRIP_TAC THEN BEAL_JETS_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(f:complex->real) (x * y) = &1` THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`(f:complex->real) x`; `(f:complex->real) y`; `&1`]
    REAL_LE_LMUL) THEN
  ASM_SMT_TAC[]);;

(* A prime of one of two coprime numbers does not divide the other (for the  *)
(* proof of BEAL_CYCLIC_DEGREE_SIX_LOCAL_ESTIMATE).                          *)

let BEAL_CYCLIC_DEGREE_SIX_BOUND_INDEX_COPRIME = prove
 (`!p k n. prime p /\ p divides k /\ coprime(k,n) ==> index p n = 0`,
  ASM_SMT_TAC[INDEX_ZERO; coprime; PRIME_1]);;

let BEAL_CYCLIC_DEGREE_SIX_LOCAL_ESTIMATE = prove
 (`!p f x y z ea eb r s (xx:int) (yy:int) sx sy.
        beal_pabs p f /\
        beal_primitive_sum x y z /\
        beal_short_weight ea r /\ beal_long_weight eb s /\
        beal_full ea x /\ beal_full eb y /\ beal_full 3 z /\
        num_of_int(abs xx) = x /\ num_of_int(abs yy) = y /\
        yy - xx = &z /\
        sx pow 2 = Cx(real_of_int xx) /\ sy pow 2 = Cx(real_of_int yy)
        ==> beal_cyclic_degree_six_at p f (sy + sx) (sy - sx)
              (r * &(index p x) + s * &(index p y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PABS_PRIME) THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_SIX_W_BOUNDS) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PRIMITIVE_SUM_POS_COPRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_DEGREE_SIX_SHORT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_DEGREE_SIX_LONG) THEN
  SUBGOAL_THEN `&4 <= &ea /\ &4 <= &eb` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cyclic_degree_six_rate];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cyclic_degree_six_input p f sx (&(index p x)) /\
    beal_cyclic_degree_six_input p f sy (&(index p y))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_CYCLIC_DEGREE_SIX_INPUT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jexact p f (sy pow 2 - sx pow 2)
                (&(index p z)) (&(index p z) - &1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_DEGREE_SIX_INT_EXACT; CX_SUB; int_sub_th];
    ALL_TAC] THEN
  UNDISCH_THEN `sx pow 2 = Cx(real_of_int xx)` (K ALL_TAC) THEN
  UNDISCH_THEN `sy pow 2 = Cx(real_of_int yy)` (K ALL_TAC) THEN
  (* The primes of z. *)
  ASM_CASES_TAC `p divides z` THENL
   [SUBGOAL_THEN `index p x = 0 /\ index p y = 0`
     (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [ASM_MESON_TAC[BEAL_CYCLIC_DEGREE_SIX_BOUND_INDEX_COPRIME; COPRIME_SYM];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_SIX_AT_C THEN
    EXISTS_TAC `&(index p z):real` THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_SIX_BOUND_FULL_LE] THEN
    UNDISCH_TAC `beal_cyclic_degree_six_input p f sx (&0)` THEN
    REWRITE_TAC[beal_cyclic_degree_six_input] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC BEAL_JEXACT_MONO THEN
    EXISTS_TAC `max (&0) (&0 / &2 - &1) - beal_cyclic_degree_six_w p` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* Otherwise both factors are units. *)
  SUBGOAL_THEN `index p z = 0` SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[INDEX_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jbound p f sx (&0) (--(beal_cyclic_degree_six_w p)) /\
    beal_jbound p f sy (&0) (--(beal_cyclic_degree_six_w p))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_CYCLIC_DEGREE_SIX_INPUT_BOUND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jbound p f (sy + sx) (&0) (--(beal_cyclic_degree_six_w p)) /\
    beal_jbound p f (sy - sx) (&0) (--(beal_cyclic_degree_six_w p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JBOUND_ADD; BEAL_JBOUND_SUB]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `sy + sx:complex`;
                `sy - sx:complex`] BEAL_CYCLIC_DEGREE_SIX_UNIT_FACTORS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_RING
     `(sy + sx) * (sy - sx) = (sy:complex) pow 2 - sx pow 2`] THEN
    ASM_MESON_TAC[BEAL_CYCLIC_DEGREE_SIX_BOUND_JEXACT_VAL;
                  BEAL_CYCLIC_DEGREE_SIX_BOUND_JBOUND_VAL];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `beal_jexact p f (sy - sx) (&0) (--(beal_cyclic_degree_six_w p))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JBOUND_EXACT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(sy - sx = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_VEXACT_NE]; ALL_TAC] THEN
  (* The discrepancy of the ratio from 1 and from -1. *)
  SUBGOAL_THEN
   `beal_jbound p f ((sy + sx) / (sy - sx) - Cx(&1))
                (&(index p x) / &2) (max (&0) (&(index p x) / &2 - &1)) /\
    beal_jbound p f ((sy + sx) / (sy - sx) - --Cx(&1))
                (&(index p y) / &2) (max (&0) (&(index p y) / &2 - &1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `(sy + sx) / (sy - sx) - Cx(&1) = Cx(&2) * sx / (sy - sx)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `~(sy - sx = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
        ALL_TAC];
      SUBGOAL_THEN
       `(sy + sx) / (sy - sx) - --Cx(&1) = Cx(&2) * sy / (sy - sx)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `~(sy - sx = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
        ALL_TAC]] THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_SIX_INPUT_TWO_DIV];
    ALL_TAC] THEN
  (* The primes of x: the short flag. *)
  ASM_CASES_TAC `p divides x` THENL
   [SUBGOAL_THEN `index p y = 0` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[BEAL_CYCLIC_DEGREE_SIX_BOUND_INDEX_COPRIME]; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_SIX_ACTIVE THEN
    MAP_EVERY EXISTS_TAC [`T`; `&ea:real`] THEN
    ASM_SMT_TAC[beal_cyclic_shape_eps; BEAL_CYCLIC_DEGREE_SIX_BOUND_FULL_LE];
    ALL_TAC] THEN
  (* The primes of y: the long flag. *)
  ASM_CASES_TAC `p divides y` THENL
   [SUBGOAL_THEN `index p x = 0` SUBST_ALL_TAC THENL
     [ASM_SIMP_TAC[INDEX_ZERO]; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_SIX_ACTIVE THEN
    MAP_EVERY EXISTS_TAC [`F`; `&eb:real`] THEN
    ASM_SMT_TAC[beal_cyclic_shape_eps; BEAL_CYCLIC_DEGREE_SIX_BOUND_FULL_LE];
    ALL_TAC] THEN
  (* The other primes. *)
  SUBGOAL_THEN `index p x = 0 /\ index p y = 0`
   (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_SIMP_TAC[INDEX_ZERO]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
  MATCH_MP_TAC BEAL_CYCLIC_DEGREE_SIX_INACTIVE THEN
  MAP_EVERY EXISTS_TAC [`&0`; `&0`; `&0`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC BEAL_JBOUND_EXACT THEN EXISTS_TAC `&0` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(sy + sx) / (sy - sx) = ((sy + sx) / (sy - sx) - Cx(&1)) + Cx(&1)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_JBOUND_ADD; BEAL_JEXACT_BOUND;
      BEAL_JEXACT_ONE];
    MATCH_MP_TAC BEAL_VEXACT_DIV THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Archimedean estimate.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The norm of a square root of an integer, the parallelogram law, and the   *)
(* concavity of the power 2/3 in the form used (with a, b the cube roots of  *)
(* p, q it is (a^2 + b^2)^3 <= 2 (a^3 + b^3)^2, and the difference is        *)
(* (a - b)^2 (a^4 + 2 a^3 b + 2 a b^3 + b^4)).                               *)

let BEAL_CYCLIC_DEGREE_SIX_BOUND_NORM2 = prove
 (`!(xx:int) n (z:complex).
        num_of_int(abs xx) = n /\ z pow 2 = Cx(real_of_int xx)
        ==> norm z pow 2 = &n`,
  ASM_SMT_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX]);;

let BEAL_CYCLIC_DEGREE_SIX_BOUND_PARALLELOGRAM = prove
 (`!u v:complex.
        norm(u + v) pow 2 + norm(u - v) pow 2 =
        &2 * (norm u pow 2 + norm v pow 2)`,
  REWRITE_TAC[COMPLEX_SQNORM; RE_ADD; IM_ADD; RE_SUB; IM_SUB] THEN
  REAL_ARITH_TAC);;

let BEAL_CYCLIC_DEGREE_SIX_BOUND_CONCAVE = prove
 (`!p q m. &0 <= p /\ &0 <= q /\ &0 <= m /\ (p + q) pow 2 = &4 * m
           ==> p rpow (&2 / &3) + q rpow (&2 / &3)
               <= &2 * m rpow (&1 / &3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. &0 <= c
        ==> &0 <= c rpow (&1 / &3) /\ (c rpow (&1 / &3)) pow 3 = c /\
            c rpow (&2 / &3) = (c rpow (&1 / &3)) pow 2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RPOW_POS_LE; RPOW_POW; RPOW_RPOW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `p:real` th) THEN MP_TAC(SPEC `q:real` th) THEN
    MP_TAC(SPEC `m:real` th)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = p rpow (&1 / &3)` THEN
  ABBREV_TAC `b = q rpow (&1 / &3)` THEN
  ABBREV_TAC `c = m rpow (&1 / &3)` THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `3` THEN
  REWRITE_TAC[ARITH_EQ] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_POW_MUL] THEN
  MP_TAC(SPECL
   [`(a - b) pow 2`;
    `a pow 4 + &2 * a pow 3 * b + &2 * a * b pow 3 + b pow 4`]
   REAL_LE_MUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2; REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  UNDISCH_TAC `(p + q) pow 2 = &4 * m` THEN
  EXPAND_TAC "p" THEN EXPAND_TAC "q" THEN REAL_ARITH_TAC);;

let BEAL_CYCLIC_DEGREE_SIX_ARCH = prove
 (`!x y z (xx:int) (yy:int) (sx:complex) (sy:complex).
        beal_primitive_sum x y z /\
        num_of_int(abs xx) = x /\ num_of_int(abs yy) = y /\
        yy - xx = &z /\
        sx pow 2 = Cx(real_of_int xx) /\ sy pow 2 = Cx(real_of_int yy)
        ==> log(norm(sy + sx) rpow
                  (&2 / &(beal_cyclic_shape_n beal_cyclic_hex)) +
                norm(sy - sx) rpow
                  (&2 / &(beal_cyclic_shape_n beal_cyclic_hex)))
            <= log(&2) + beal_log_ht x y z / &3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cyclic_shape_n; beal_log_ht] THEN
  (* The norms of sx and sy, of (sy + sx) (sy - sx), the parallelogram law. *)
  MP_TAC(SPECL [`xx:int`; `x:num`; `sx:complex`]
    BEAL_CYCLIC_DEGREE_SIX_BOUND_NORM2) THEN
  MP_TAC(SPECL [`yy:int`; `y:num`; `sy:complex`]
    BEAL_CYCLIC_DEGREE_SIX_BOUND_NORM2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `norm(sy + sx:complex) * norm(sy - sx) = &z` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM COMPLEX_NORM_MUL;
      COMPLEX_RING `(sy + sx) * (sy - sx) = (sy:complex) pow 2 - sx pow 2`;
      GSYM CX_SUB; GSYM int_sub_th; COMPLEX_NORM_CX; int_of_num_th;
      REAL_ABS_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sy:complex`; `sx:complex`]
    BEAL_CYCLIC_DEGREE_SIX_BOUND_PARALLELOGRAM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `pp = norm(sy + sx:complex)` THEN
  ABBREV_TAC `qq = norm(sy - sx:complex)` THEN
  SUBGOAL_THEN `&0 <= pp /\ &0 <= qq` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["pp"; "qq"] THEN REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  (* The largest of the three is half the sum. *)
  ABBREV_TAC `mx = MAX x (MAX y z)` THEN
  SUBGOAL_THEN `0 < z /\ 0 < mx /\ x + y + z = 2 * mx` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_primitive_sum];
    ALL_TAC] THEN
  SUBGOAL_THEN `(pp + qq) pow 2 = &4 * &mx` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < pp` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_LE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* Concavity of the power 2/3 at the two norms. *)
  TRANS_TAC REAL_LE_TRANS `log(&2 * &mx rpow (&1 / &3))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LOG_MONO_LE_IMP; REAL_LTE_ADD; RPOW_POS_LT; RPOW_POS_LE;
      BEAL_CYCLIC_DEGREE_SIX_BOUND_CONCAVE; REAL_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; LOG_RPOW; RPOW_POS_LT; REAL_OF_NUM_LT; ARITH] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Envelope: the two ratios t, 1/t for the square roots of two integers.     *)
(* ------------------------------------------------------------------------- *)

(* An endomorphism of the algebraic numbers maps the ratio to itself or to   *)
(* its inverse (for the proof of BEAL_CYCLIC_DEGREE_SIX_ENVELOPE).           *)

let BEAL_CYCLIC_DEGREE_SIX_BOUND_ENV_MAP = prove
 (`!g sx sy (xx:int) (yy:int).
        ring_homomorphism(algebraic_numbers,algebraic_numbers) g /\
        sx pow 2 = Cx(real_of_int xx) /\ sy pow 2 = Cx(real_of_int yy) /\
        ~(sy + sx = Cx(&0)) /\ ~(sy - sx = Cx(&0))
        ==> g((sy + sx) / (sy - sx)) = (sy + sx) / (sy - sx) \/
            g((sy + sx) / (sy - sx)) = inv((sy + sx) / (sy - sx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sx IN ring_carrier algebraic_numbers /\
    sy IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M3_ALG_OF_POW; PBEAL_M3_ALG_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sy + sx IN ring_carrier algebraic_numbers /\
    sy - sx IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_QBAR_HOM_CLAUSES o
    MATCH_MP BEAL_QBAR_ENDO_HOM) THEN
  SUBGOAL_THEN
   `((g:complex->complex) sx = sx \/ g sx = --sx) /\
    (g sy = sy \/ g sy = --sy)`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_RING
     `(a:complex) = b \/ a = --b <=> a pow 2 = b pow 2`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISJ2_TAC; DISJ2_TAC; DISJ1_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(sy + sx = Cx(&0))`; `~(sy - sx = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

let BEAL_CYCLIC_DEGREE_SIX_ENVELOPE = prove
 (`!(xx:int) (yy:int) sx sy w.
        sx pow 2 = Cx(real_of_int xx) /\ sy pow 2 = Cx(real_of_int yy) /\
        ~(xx = &0) /\ ~(yy = &0) /\ ~(yy = xx)
        ==> ?r. FINITE r /\ r SUBSET ring_carrier algebraic_numbers /\
                CARD r = 2 /\ (sy + sx) / (sy - sx) IN r /\
                beal_cyclic_inverse_stable w r /\
                (!t. t IN r
                     ==> ~(t = Cx(&0)) /\ ~(t = Cx(&1)) /\
                         ~(t = --Cx(&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sx IN ring_carrier algebraic_numbers /\
    sy IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M3_ALG_OF_POW; PBEAL_M3_ALG_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(sx = Cx(&0)) /\ ~(sy = Cx(&0)) /\
    ~(sy + sx = Cx(&0)) /\ ~(sy - sx = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(xx:int = &0)`; `~(yy:int = &0)`; `~(yy:int = xx)`] THEN
    REWRITE_TAC[int_eq; GSYM CX_INJ; int_of_num_th] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  (* The ratio t and its images. *)
  SUBGOAL_THEN
   `(sy + sx) / (sy - sx) IN ring_carrier algebraic_numbers /\
    inv((sy + sx) / (sy - sx)) IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((sy + sx) / (sy - sx) = Cx(&0)) /\
    ~((sy + sx) / (sy - sx) = Cx(&1)) /\
    ~((sy + sx) / (sy - sx) = --Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(sx = Cx(&0))`; `~(sy = Cx(&0))`; `~(sy + sx = Cx(&0))`;
      `~(sy - sx = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `t:complex = (sy + sx) / (sy - sx)` THEN
  SUBGOAL_THEN
   `~(inv t = Cx(&0)) /\ ~(inv t = Cx(&1)) /\ ~(inv t = --Cx(&1)) /\
    ~(t = inv t)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(t = Cx(&0))`; `~(t = Cx(&1))`; `~(t = --Cx(&1))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC `{t:complex, inv t}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET;
              IN_INSERT; NOT_IN_EMPTY; beal_cyclic_inverse_stable] THEN
  ASM_SMT_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; BEAL_QBAR_HOM_CLAUSES;
    BEAL_QBAR_ENDO_HOM; COMPLEX_INV_INV;
      BEAL_CYCLIC_DEGREE_SIX_BOUND_ENV_MAP]);;

let BEAL_CYCLIC_DEGREE_SIX_SIGNED = prove
 (`!x y z. beal_primitive_sum x y z
           ==> ?(xx:int) (yy:int).
                  num_of_int(abs xx) = x /\ num_of_int(abs yy) = y /\
                  yy - xx = &z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_primitive_sum] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`--(&x):int`; `--(&y):int`];
    MAP_EVERY EXISTS_TAC [`&x:int`; `&y:int`];
    MAP_EVERY EXISTS_TAC [`--(&x):int`; `&y:int`]] THEN
  ASM_SMT_TAC[]);;

let BEAL_CYCLIC_DEGREE_SIX_OVERHEAD = prove
 (`log(&2) + beal_cyclic_shape_delta beal_cyclic_hex +
   max (&0) (log(&3) + beal_cyclic_budget(&4)) + log(&3) / &2
   <= &2333 / &1000`,
  REWRITE_TAC[beal_cyclic_shape_delta; beal_cyclic_shape_e;
              beal_cyclic_budget] THEN
  BEAL_NUM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The degree-six bound.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL = prove
 (`!x y z a b (r:real) (s:real).
        beal_primitive_sum x y z /\
        beal_short_weight a r /\ beal_long_weight b s /\
        beal_full a x /\ beal_full b y /\ beal_full 3 z
        ==> r * log(&x) + s * log(&y)
            <= max (beal_log_ht x y z / &3) (&10) + &2333 / &1000`,
  MAP_EVERY X_GEN_TAC
   [`x:num`; `y:num`; `z:num`; `ea:num`; `eb:num`; `r:real`; `s:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_SIX_SIGNED) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PRIMITIVE_SUM_POS_COPRIME) THEN
  SUBGOAL_THEN `~(xx:int = &0) /\ ~(yy:int = &0) /\ ~(yy:int = xx)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* The square roots, a root of the hex shape, the envelope. *)
  ABBREV_TAC `sx = csqrt(Cx(real_of_int xx))` THEN
  ABBREV_TAC `sy = csqrt(Cx(real_of_int yy))` THEN
  SUBGOAL_THEN
   `sx pow 2 = Cx(real_of_int xx) /\ sy pow 2 = Cx(real_of_int yy)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CSQRT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sx IN ring_carrier algebraic_numbers /\
    sy IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M3_ALG_OF_POW; PBEAL_M3_ALG_INT];
    ALL_TAC] THEN
  X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC
   (SPEC `beal_cyclic_hex` BEAL_CYCLIC_SHAPE_EXISTS_ROOT) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_SIX_ENVELOPE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:complex->bool` STRIP_ASSUME_TAC) THEN
  (* The two prime sums. *)
  SUBGOAL_THEN
   `beal_cyclic_has_prime_sum
      (\p. r * &(index p x) + s * &(index p y) -
           beal_cyclic_shape_vd beal_cyclic_hex p)
      (r * log(&x) + s * log(&y) - log(&3) / &2)`
  (LABEL_TAC "ps") THENL
   [MP_TAC(SPEC `x:num` BEAL_CYCLIC_HAS_PRIME_SUM_FACTORIZATION) THEN
    MP_TAC(SPEC `y:num` BEAL_CYCLIC_HAS_PRIME_SUM_FACTORIZATION) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < n ==> ~(n = 0)`;
      BEAL_CYCLIC_HAS_PRIME_SUM_CONST_MUL; BEAL_CYCLIC_HAS_PRIME_SUM_DIV_CONST;
      BEAL_CYCLIC_HAS_PRIME_SUM_THREE; BEAL_CYCLIC_HAS_PRIME_SUM_ADD;
        BEAL_CYCLIC_HAS_PRIME_SUM_SUB; beal_cyclic_shape_vd;
      beal_cyclic_shape_wild; beal_cyclic_shape_n];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cyclic_has_prime_sum beal_cyclic_degree_six_cap (&2 / &3 * log(&2))`
  (LABEL_TAC "cap") THENL
   [MP_TAC(SPEC `&2 / &3` (MATCH_MP BEAL_CYCLIC_HAS_PRIME_SUM_CONST_MUL
      BEAL_CYCLIC_HAS_PRIME_SUM_TWO)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; beal_cyclic_degree_six_cap;
                beal_cyclic_degree_six_w];
    ALL_TAC] THEN
  (* The global inequality for the one point (sy + sx) / (sy - sx). *)
  ABBREV_TAC `ll = max (beal_log_ht x y z / &3) (&10)` THEN
  MP_TAC(SPECL
   [`beal_cyclic_hex`; `w:complex`; `rr:complex->bool`; `{0}`;
    `\i:num. sy + sx:complex`; `\i:num. sy - sx:complex`; `&4`;
    `log(&2) + ll`;
    `\p. r * &(index p x) + s * &(index p y) -
         beal_cyclic_shape_vd beal_cyclic_hex p`;
    `beal_cyclic_degree_six_cap`]
    BEAL_CYCLIC_BRIDGE) THEN
  ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; IN_SING; CARD_SING;
                  SUM_SING; REAL_MUL_LID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]; ALL_TAC] THEN
    REPLICATE_TAC 2
     (CONJ_TAC THENL [ASM_SMT_TAC[beal_cyclic_has_prime_sum]; ALL_TAC]) THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_QBAR_HOM_CLAUSES) THEN
      MP_TAC(SPECL [`x:num`; `y:num`; `z:num`; `xx:int`; `yy:int`;
                    `(em:complex->complex) sx`; `(em:complex->complex) sy`]
        BEAL_CYCLIC_DEGREE_SIX_ARCH) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_SIX_LOCAL_ESTIMATE) THEN
      ASM_REWRITE_TAC[beal_cyclic_degree_six_at] THEN STRIP_TAC THEN
      EXISTS_TAC
       `\i:num. (r * &(index p x) + s * &(index p y)) -
                beal_cyclic_shape_vd beal_cyclic_hex p -
                beal_cyclic_shape_pad_min beal_cyclic_hex p f
                  (sy + sx) (sy - sx)` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_SMT_TAC[beal_cyclic_has_prime_sum; LOG_POS_LT]];
    ASM_SMT_TAC[beal_cyclic_has_prime_sum; beal_cyclic_shape_n;
      BEAL_CYCLIC_DEGREE_SIX_OVERHEAD]]);;
