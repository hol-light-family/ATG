(* ========================================================================= *)
(* Beal's conjecture, the bridge: the three fibre covers (Fermat-type covers *)
(* of degree 3, 4, 6) and the mean local gain on the two roots of a ratio    *)
(* X / Y of two almost coprime numbers whose difference is highly divisible  *)
(* (BEAL_CYCLIC_FIBER_INPUT_GAIN).                                           *)
(*                                                                           *)
(* The constants (representation: Beal/beal_cyclic_jets.ml).                 *)
(* - The type beal_cyclic_fiber with the constructors                        *)
(*   beal_cyclic_fiber_three, _four, _six (BEAL_CYCLIC_FIBER_DISTINCT,       *)
(*   beal_cyclic_fiber_INDUCT).                                              *)
(* - The constants of a fibre: beal_cyclic_fiber_s, _k, _d, _q, _loss,       *)
(*   _same, _min_m, _cap, _unit_gain, _mate, _u, _offset;                    *)
(*   beal_cyclic_fiber_same ff is a boolean.                                 *)
(* - beal_cyclic_fiber_valid ff m j (a conjunction).                         *)
(* - beal_cyclic_fiber_pays ff p f xx x tax and                              *)
(*   beal_cyclic_fiber_input ff p f m j xx yy g for algebraic numbers xx, yy *)
(*   and an absolute value f above p; in beal_cyclic_fiber_input the numbers *)
(*   t, x, y, tax are existentially quantified.                              *)
(*                                                                           *)
(* The proofs.                                                               *)
(* - BEAL_CYCLIC_FIBER_LOCAL_SAFE (a conjunction) is the table of seven      *)
(*   inequalities between the constants, by cases on the fibre and on        *)
(*   p = 2, 3. The two halves of the local estimate are                      *)
(*   BEAL_CYCLIC_FIBER_INACTIVE and _ACTIVE_SCALE, with the constants        *)
(*   beal_cyclic_fiber_u and beal_cyclic_fiber_offset they need.             *)
(* - BEAL_CYCLIC_FIBER_ACTIVE_SCALE: the two gains are a function            *)
(*   g:bool->real.                                                           *)
(* - BEAL_CYCLIC_FIBER_LOCAL_INACTIVE_ARITH is the real arithmetic at the    *)
(*   end of the proof of BEAL_CYCLIC_FIBER_INACTIVE, by cases on the fibre   *)
(*   and on p = 2, 3; BEAL_CYCLIC_FIBER_LOCAL_VEXACT_K is the valuation of   *)
(*   k.                                                                      *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_score.ml (BEAL_CYCLIC_SHAPE_LOCAL_SCALED),       *)
(* Beal/beal_cyclic_prime_sum.ml (BEAL_VEXACT_PAD_VAL),                      *)
(* Beal/beal_cyclic_jets_peel.ml (BEAL_JEXACT_PEEL_SQ_ONE),                  *)
(* Beal/beal_cyclic_jets_algebra.ml.                                         *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 33 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_valuation.ml";;
needs "Beal/beal_cyclic_jets_algebra.ml";;
needs "Beal/beal_cyclic_jets_cast.ml";;
needs "Beal/beal_cyclic_jets_peel.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_cyclic_score.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_prime_sum.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The fibres and their constants.                                           *)
(* ------------------------------------------------------------------------- *)

let beal_cyclic_fiber_INDUCT,beal_cyclic_fiber_RECURSION = define_type
 "beal_cyclic_fiber = beal_cyclic_fiber_three
                    | beal_cyclic_fiber_four
                    | beal_cyclic_fiber_six";;

let BEAL_CYCLIC_FIBER_DISTINCT = distinctness "beal_cyclic_fiber";;

let beal_cyclic_fiber_s = new_definition
 `beal_cyclic_fiber_s (ff:beal_cyclic_fiber) =
        if ff = beal_cyclic_fiber_four then beal_cyclic_square
        else beal_cyclic_hex`;;

let beal_cyclic_fiber_k = new_definition
 `beal_cyclic_fiber_k (ff:beal_cyclic_fiber) =
        if ff = beal_cyclic_fiber_three then 1 else 2`;;

let beal_cyclic_fiber_d = new_definition
 `beal_cyclic_fiber_d (ff:beal_cyclic_fiber) =
        &(beal_cyclic_fiber_k ff) *
        &(beal_cyclic_shape_n(beal_cyclic_fiber_s ff))`;;

let beal_cyclic_fiber_q = define
 `beal_cyclic_fiber_q beal_cyclic_fiber_three = &15 / &8 /\
  beal_cyclic_fiber_q beal_cyclic_fiber_four = &21 / &8 /\
  beal_cyclic_fiber_q beal_cyclic_fiber_six = &31 / &8`;;

let BEAL_CYCLIC_FIBER_K_POS = prove
 (`!ff. 0 < beal_cyclic_fiber_k ff`,
  ASM_SMT_TAC[beal_cyclic_fiber_k]);;

let BEAL_CYCLIC_FIBER_D_POS = prove
 (`!ff. &0 < beal_cyclic_fiber_d ff`,
  ASM_SMT_TAC[beal_cyclic_fiber_d; BEAL_CYCLIC_FIBER_K_POS;
    beal_cyclic_fiber_s; beal_cyclic_shape_n]);;

let BEAL_CYCLIC_FIBER_ONE_LT_Q = prove
 (`!ff. &1 < beal_cyclic_fiber_q ff`,
  ASM_SMT_TAC[beal_cyclic_fiber_INDUCT; beal_cyclic_fiber_q]);;

(* Baseline loss. *)

let beal_cyclic_fiber_loss = new_definition
 `beal_cyclic_fiber_loss (ff:beal_cyclic_fiber) (p:num) =
        beal_cyclic_shape_vd (beal_cyclic_fiber_s ff) p +
        (if ff = beal_cyclic_fiber_six /\ p = 2 then &1 else &0)`;;

(* Does the second root also see a short flag? *)

let beal_cyclic_fiber_same = new_definition
 `beal_cyclic_fiber_same (ff:beal_cyclic_fiber) <=>
        ff = beal_cyclic_fiber_three`;;

let beal_cyclic_fiber_min_m = new_definition
 `beal_cyclic_fiber_min_m (ff:beal_cyclic_fiber) =
        if ff = beal_cyclic_fiber_four then &4 else &3`;;

let beal_cyclic_fiber_cap = define
 `beal_cyclic_fiber_cap beal_cyclic_fiber_three = &1 /\
  beal_cyclic_fiber_cap beal_cyclic_fiber_four = &5 / &6 /\
  beal_cyclic_fiber_cap beal_cyclic_fiber_six = &2 / &3`;;

let beal_cyclic_fiber_unit_gain = new_definition
 `beal_cyclic_fiber_unit_gain (ff:beal_cyclic_fiber) (m:real) (short:bool) =
        beal_cyclic_shape_score (beal_cyclic_fiber_q ff)
          (beal_cyclic_shape_weight_log (beal_cyclic_fiber_s ff) short)
          (&1) ((m - &1) / m)`;;

(* A numeric criterion for (valuation threshold m, gain slope j). *)

let beal_cyclic_fiber_valid = new_definition
 `beal_cyclic_fiber_valid (ff:beal_cyclic_fiber) (m:real) (j:real) <=>
        beal_cyclic_fiber_min_m ff <= m /\
        j <= beal_cyclic_fiber_cap ff * ((m - &1) / m) /\
        &2 * j <= beal_cyclic_fiber_unit_gain ff m T +
                  beal_cyclic_fiber_unit_gain ff m
                    (beal_cyclic_fiber_same ff)`;;

(* The second root is the negative when k = 2; duplicated when k = 1. *)

let beal_cyclic_fiber_mate = new_definition
 `beal_cyclic_fiber_mate (ff:beal_cyclic_fiber) (a:complex) =
        if ff = beal_cyclic_fiber_three then a else --a`;;

let BEAL_CYCLIC_FIBER_MATE_POW = prove
 (`!ff a. beal_cyclic_fiber_mate ff a pow (beal_cyclic_fiber_k ff) =
          a pow (beal_cyclic_fiber_k ff)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_fiber_mate; beal_cyclic_fiber_k] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Local input data at a prime.                                              *)
(* ------------------------------------------------------------------------- *)

(* X has valuation x >= 0. Its relative jet loss is at most 1, and also at   *)
(* most tax + x / d.                                                         *)

let beal_cyclic_fiber_pays = new_definition
 `beal_cyclic_fiber_pays (ff:beal_cyclic_fiber) (p:num) (f:complex->real)
                         (xx:complex) (x:real) (tax:real) <=>
        &0 <= x /\
        beal_jexact p f xx x (x - &1) /\
        beal_jexact p f xx x (x - (tax + x / beal_cyclic_fiber_d ff))`;;

let BEAL_CYCLIC_FIBER_PAYS_MONO = prove
 (`!ff p f xx x c1 c2.
        beal_pabs p f /\ beal_cyclic_fiber_pays ff p f xx x c1 /\ c1 <= c2
        ==> beal_cyclic_fiber_pays ff p f xx x c2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_fiber_pays] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_JEXACT_MONO THEN
  ASM_SMT_TAC[]);;

(* Local input data: gain g, before subtracting the baseline loss. *)

let beal_cyclic_fiber_input = new_definition
 `beal_cyclic_fiber_input (ff:beal_cyclic_fiber) (p:num) (f:complex->real)
                          (m:real) (j:real) (xx:complex) (yy:complex)
                          (g:real) <=>
        ?t x y tax.
           beal_cyclic_fiber_pays ff p f xx x tax /\
           beal_cyclic_fiber_pays ff p f yy y tax /\
           min x y = &0 /\
           beal_jexact p f (xx - yy) t (t - &1) /\
           (t = &0 \/ m <= t) /\
           &0 <= tax /\ g <= j * t - tax`;;

let BEAL_CYCLIC_FIBER_INPUT_PAD_MIN = prove
 (`!ff p f m j xx yy g a b.
        beal_pabs p f /\ beal_cyclic_fiber_input ff p f m j xx yy g /\
        a pow (beal_cyclic_fiber_k ff) = xx /\
        b pow (beal_cyclic_fiber_k ff) = yy
        ==> beal_cyclic_shape_pad_min (beal_cyclic_fiber_s ff) p f a b = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_fiber_input; beal_cyclic_fiber_pays] THEN
  ASM_SMT_TAC[beal_jexact; beal_cyclic_shape_pad_min;
    REAL_ENTIRE; BEAL_VEXACT_PAD_VAL; BEAL_VEXACT_OF_POW;
    beal_cyclic_fiber_k]);;

(* ------------------------------------------------------------------------- *)
(* The valuation of k and the total wild depth loss in the worst branch,     *)
(* and the two halves of the local estimate.                                 *)
(* ------------------------------------------------------------------------- *)

let beal_cyclic_fiber_u = new_definition
 `beal_cyclic_fiber_u (ff:beal_cyclic_fiber) (p:num) =
        if ff = beal_cyclic_fiber_three then &0
        else if p = 2 then &1 else &0`;;

let beal_cyclic_fiber_offset = new_definition
 `beal_cyclic_fiber_offset (ff:beal_cyclic_fiber) (p:num) =
        beal_cyclic_fiber_u ff p +
        beal_cyclic_shape_wild (beal_cyclic_fiber_s ff) p +
        beal_cyclic_shape_vd (beal_cyclic_fiber_s ff) p`;;

(* The table of wild inequalities: cost bounds for inactive primes; depth    *)
(* loss bounds and the estimate compensating for the cost of using a smaller *)
(* test scale at active primes.                                              *)

let BEAL_CYCLIC_FIBER_LOCAL_SAFE = prove
 (`!ff p.
        &0 <= beal_cyclic_fiber_u ff p /\
        beal_cyclic_shape_vd (beal_cyclic_fiber_s ff) p <=
        beal_cyclic_fiber_loss ff p /\
        beal_cyclic_shape_wild (beal_cyclic_fiber_s ff) p +
        beal_cyclic_fiber_u ff p <=
        beal_cyclic_shape_vd (beal_cyclic_fiber_s ff) p +
        beal_cyclic_fiber_loss ff p /\
        (!b. beal_cyclic_shape_vf (beal_cyclic_fiber_s ff) p b <=
             beal_cyclic_shape_vd (beal_cyclic_fiber_s ff) p) /\
        &0 <= beal_cyclic_fiber_offset ff p /\
        beal_cyclic_fiber_offset ff p <= beal_cyclic_fiber_min_m ff - &1 /\
        beal_cyclic_fiber_cap ff * beal_cyclic_fiber_offset ff p <=
        beal_cyclic_fiber_loss ff p +
        beal_cyclic_shape_vf (beal_cyclic_fiber_s ff) p T +
        beal_cyclic_shape_vf (beal_cyclic_fiber_s ff) p
          (beal_cyclic_fiber_same ff)`,
  MATCH_MP_TAC beal_cyclic_fiber_INDUCT THEN
  REWRITE_TAC[beal_cyclic_fiber_u; beal_cyclic_fiber_offset;
    beal_cyclic_fiber_loss; beal_cyclic_fiber_s; beal_cyclic_fiber_same;
    beal_cyclic_fiber_min_m; beal_cyclic_fiber_cap; beal_cyclic_shape_vf;
    GSYM BEAL_CYCLIC_FIBER_DISTINCT; GSYM BEAL_CYCLIC_SHAPE_DISTINCT;
    beal_cyclic_shape_vd; beal_cyclic_shape_wild; beal_cyclic_shape_n] THEN
  ASM_SMT_TAC[]);;

(* The arithmetic of the inactive estimate, by cases on the fibre and on     *)
(* p = 2, 3 (it contains the first three entries of the table).              *)

let BEAL_CYCLIC_FIBER_LOCAL_INACTIVE_ARITH = prove
 (`!ff p x y tax.
        &0 <= x /\ &0 <= y /\ min x y = &0 /\ &0 <= tax
        ==> &0 <= tax + (x + y) / beal_cyclic_fiber_d ff +
                  beal_cyclic_fiber_u ff p /\
            --tax - beal_cyclic_fiber_loss ff p <=
            min (--(beal_cyclic_shape_vd (beal_cyclic_fiber_s ff) p))
                (beal_cyclic_shape_vd (beal_cyclic_fiber_s ff) p -
                 beal_cyclic_shape_wild (beal_cyclic_fiber_s ff) p -
                 (tax + (x + y) / beal_cyclic_fiber_d ff +
                  beal_cyclic_fiber_u ff p) +
                 abs((x - y) / &(beal_cyclic_fiber_k ff)) /
                 &(beal_cyclic_shape_n (beal_cyclic_fiber_s ff)))`,
  MATCH_MP_TAC beal_cyclic_fiber_INDUCT THEN
  REWRITE_TAC[beal_cyclic_fiber_u; beal_cyclic_fiber_d; beal_cyclic_fiber_k;
    beal_cyclic_fiber_loss; beal_cyclic_fiber_s;
    GSYM BEAL_CYCLIC_FIBER_DISTINCT; beal_cyclic_shape_vd;
    beal_cyclic_shape_wild; beal_cyclic_shape_n] THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[]);;

(* The valuation of k (for the proof of BEAL_CYCLIC_FIBER_INACTIVE). *)

let BEAL_CYCLIC_FIBER_LOCAL_VEXACT_K = prove
 (`!ff p f. beal_pabs p f
            ==> beal_vexact p f (Cx(&(beal_cyclic_fiber_k ff)))
                            (beal_cyclic_fiber_u ff p)`,
  ASM_SMT_TAC[beal_cyclic_fiber_k; beal_cyclic_fiber_u; BEAL_VEXACT_ONE;
    BEAL_VEXACT_TWO]);;

let BEAL_CYCLIC_FIBER_INACTIVE = prove
 (`!ff p f xx yy r x y tax.
        beal_pabs p f /\
        beal_cyclic_fiber_pays ff p f xx x tax /\
        beal_cyclic_fiber_pays ff p f yy y tax /\
        min x y = &0 /\ &0 <= tax /\
        r pow (beal_cyclic_fiber_k ff) = xx / yy
        ==> beal_cyclic_shape_local (beal_cyclic_fiber_s ff) p f
              (beal_cyclic_fiber_q ff) r
              (--tax - beal_cyclic_fiber_loss ff p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_fiber_pays] THEN STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL BEAL_CYCLIC_FIBER_D_POS) THEN
  SUBGOAL_THEN
   `beal_jexact p f (r pow (beal_cyclic_fiber_k ff)) (x - y)
      ((x - y) - (tax + (x + y) / beal_cyclic_fiber_d ff))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_JEXACT_DIV_LOSS THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&0 <= x * inv(beal_cyclic_fiber_d ff) /\
      &0 <= y * inv(beal_cyclic_fiber_d ff)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC BEAL_JEXACT_MONO THENL
     [EXISTS_TAC `x - (tax + x / beal_cyclic_fiber_d ff)`;
      EXISTS_TAC `y - (tax + y / beal_cyclic_fiber_d ff)`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`; `r:complex`; `x - y:real`;
    `beal_cyclic_fiber_u ff p`; `tax + (x + y) / beal_cyclic_fiber_d ff`;
    `beal_cyclic_fiber_k ff`] BEAL_JEXACT_OF_POW) THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_FIBER_LOCAL_VEXACT_K] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CYCLIC_SHAPE_LOCAL_INACTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`(x - y) / &(beal_cyclic_fiber_k ff)`;
    `tax + (x + y) / beal_cyclic_fiber_d ff + beal_cyclic_fiber_u ff p`] THEN
  ASM_SMT_TAC[BEAL_CYCLIC_FIBER_LOCAL_INACTIVE_ARITH]);;

let BEAL_CYCLIC_FIBER_VALID_MIN_THREE = prove
 (`!ff m j. beal_cyclic_fiber_valid ff m j ==> &3 <= m`,
  ASM_SMT_TAC[beal_cyclic_fiber_valid; beal_cyclic_fiber_min_m]);;

(* Scale the pair of unit score tests by z = t - offset/(1 - 1/m), so that   *)
(* even in the wild branches both tests fit their depth budgets.             *)

let BEAL_CYCLIC_FIBER_ACTIVE_SCALE = prove
 (`!ff p f m j t.
        beal_pabs p f /\ beal_cyclic_fiber_valid ff m j /\ m <= t
        ==> ?g:bool->real.
               (!b r. beal_jexact p f (r - beal_cyclic_shape_eps b)
                        (t - beal_cyclic_fiber_u ff p)
                        (t - beal_cyclic_fiber_u ff p - &1)
                      ==> beal_cyclic_shape_local (beal_cyclic_fiber_s ff)
                            p f (beal_cyclic_fiber_q ff) r (g b)) /\
               &2 * (j * t - beal_cyclic_fiber_loss ff p) <=
               g T + g(beal_cyclic_fiber_same ff)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_FIBER_VALID_MIN_THREE) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cyclic_fiber_valid]) THEN
  STRIP_ASSUME_TAC(SPEC_ALL BEAL_CYCLIC_FIBER_LOCAL_SAFE) THEN
  ABBREV_TAC `dd = (m - &1) / m` THEN
  ABBREV_TAC `oo = beal_cyclic_fiber_offset ff p` THEN
  ABBREV_TAC `c = oo / dd` THEN
  SUBGOAL_THEN `&0 < dd /\ dd <= &1 /\ m * dd = m - &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_DIV_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `c * dd = oo /\ &0 <= c` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_LE_DIV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `c <= t /\ oo <= c /\ t * dd <= t - &1` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`t - m:real`; `dd:real`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`c:real`; `&1 - dd`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`t - m:real`; `&1 - dd`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`c:real`; `t:real`; `dd:real`] REAL_LE_RMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `\b. &2 * beal_cyclic_shape_vf (beal_cyclic_fiber_s ff) p b +
        (t - c) * beal_cyclic_fiber_unit_gain ff m b` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_CYCLIC_SHAPE_LOCAL_SCALED THEN
    MAP_EVERY EXISTS_TAC
     [`b:bool`; `t - beal_cyclic_fiber_u ff p`; `t - c:real`; `dd:real`;
      `beal_cyclic_fiber_unit_gain ff m b`] THEN
    ASM_SMT_TAC[BEAL_JEXACT_BOUND; beal_cyclic_fiber_unit_gain;
      beal_cyclic_shape_depth;
      beal_cyclic_fiber_offset];
    MP_TAC(SPECL
     [`t - c:real`;
      `(beal_cyclic_fiber_unit_gain ff m T +
        beal_cyclic_fiber_unit_gain ff m (beal_cyclic_fiber_same ff)) -
       &2 * j`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`c:real`; `beal_cyclic_fiber_cap ff * dd - j`]
      REAL_LE_MUL) THEN
    SUBGOAL_THEN
     `beal_cyclic_fiber_cap ff * (c * dd) = beal_cyclic_fiber_cap ff * oo`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

(* Mean local gain on the two roots. *)

let BEAL_CYCLIC_FIBER_INPUT_GAIN = prove
 (`!ff p f m j xx yy r g.
        beal_pabs p f /\ beal_cyclic_fiber_valid ff m j /\
        beal_cyclic_fiber_input ff p f m j xx yy g /\
        r pow (beal_cyclic_fiber_k ff) = xx / yy
        ==> ?a b. beal_cyclic_shape_local (beal_cyclic_fiber_s ff) p f
                    (beal_cyclic_fiber_q ff) r a /\
                  beal_cyclic_shape_local (beal_cyclic_fiber_s ff) p f
                    (beal_cyclic_fiber_q ff)
                    (beal_cyclic_fiber_mate ff r) b /\
                  &2 * (g - beal_cyclic_fiber_loss ff p) <= a + b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_fiber_input] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `t = &0` THEN ASM_REWRITE_TAC[] THENL
   [(* No divisibility: both roots are inactive. *)
    MAP_EVERY EXISTS_TAC
     [`--tax - beal_cyclic_fiber_loss ff p`;
      `--tax - beal_cyclic_fiber_loss ff p`] THEN
    ASM_SMT_TAC[BEAL_CYCLIC_FIBER_INACTIVE; BEAL_CYCLIC_FIBER_MATE_POW];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_FIBER_VALID_MIN_THREE) THEN
  SUBGOAL_THEN
   `beal_vexact p f xx x /\ beal_vexact p f yy y /\
    beal_jexact p f yy y (y - &1) /\ beal_vexact p f (xx - yy) t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cyclic_fiber_pays; beal_jexact];
    ALL_TAC] THEN
  (* X and Y are units here. *)
  SUBGOAL_THEN `y = &0` SUBST_ALL_TAC THENL
   [ASM_CASES_TAC `x:real = y` THENL
     [UNDISCH_TAC `min x y = &0` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `xx:complex`; `yy:complex`;
                  `x:real`; `y:real`] BEAL_VEXACT_SUB_OF_NE) THEN
    ASM_SMT_TAC[BEAL_VEXACT_UNIQUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jexact p f (r pow (beal_cyclic_fiber_k ff) - Cx(&1)) t (t - &1)`
  (LABEL_TAC "jr") THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `xx - yy:complex`;
                  `yy:complex`; `t:real`; `&0`; `&1`]
      BEAL_JEXACT_DIV_LOSS) THEN
    ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `yy:complex`; `&0`]
      BEAL_VEXACT_NE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_FIBER_ACTIVE_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:bool->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "gl") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `&2 * (g - beal_cyclic_fiber_loss ff p) <=
    gg T + gg(beal_cyclic_fiber_same ff)`
  MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "jr" MP_TAC THEN REMOVE_THEN "gl" MP_TAC THEN
  REWRITE_TAC[beal_cyclic_fiber_k; beal_cyclic_fiber_u;
              beal_cyclic_fiber_same; beal_cyclic_fiber_mate] THEN
  ASM_CASES_TAC `ff = beal_cyclic_fiber_three` THEN ASM_REWRITE_TAC[] THENL
   [(* k = 1: the root is the ratio itself, taken twice. *)
    ASM_SMT_TAC[COMPLEX_POW_1; REAL_SUB_RZERO; beal_cyclic_shape_eps];
    ALL_TAC] THEN
  (* k = 2: one of r - 1, r + 1 carries the divisibility. *)
  ABBREV_TAC `w = if p = 2 then &1 else &0` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `r:complex`; `t:real`; `w:real`]
    BEAL_JEXACT_PEEL_SQ_ONE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_VEXACT_TWO];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`(gg:bool->real) T`; `(gg:bool->real) F`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[beal_cyclic_shape_eps; BEAL_JEXACT_NEG;
      COMPLEX_RING `--r - --Cx(&1) = --(r - Cx(&1))`];
    MAP_EVERY EXISTS_TAC [`(gg:bool->real) F`; `(gg:bool->real) T`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC; FIRST_X_ASSUM MATCH_MP_TAC;
      ASM_REAL_ARITH_TAC] THEN
    ASM_SIMP_TAC[beal_cyclic_shape_eps; BEAL_JEXACT_NEG; COMPLEX_RING
     `r - --Cx(&1) = r + Cx(&1) /\ --r - Cx(&1) = --(r + Cx(&1))`]]);;
