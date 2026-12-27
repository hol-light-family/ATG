(* ========================================================================= *)
(* The clock grid. A fan in the coordinates (ell, s) cuts the half plane     *)
(* ell > 0 into bins by the time s / ell; the end bins cover the output      *)
(* sector, and a closed bin can meet the open output sector only if it is    *)
(* an end bin.                                                               *)
(*                                                                           *)
(* Encoding (frames: RH/rh_clock_geometry_frame.ml; fans:                    *)
(* RH/rh_reflection_fan_basic.ml).                                           *)
(*  - Clock parameters p:rh_clock_params with rh_clock_params p; a frame     *)
(*    is a triple fr of sectors with rh_clock_geometry_frame p fr; L, H,     *)
(*    delta, rho are rh_clock_geometry_l, _h, _delta, _rho; the normal,      *)
(*    ell, lag, the open time and the close time are                         *)
(*    rh_clock_geometry_frame_normal fr, _ell fr, _lag fr, _open_time fr,    *)
(*    _close_time fr, and the interior of the output sector is               *)
(*    rh_clock_sector_interior (rh_clock_geometry_frame_iw fr). The first    *)
(*    coordinate of P is P$1, the axis is rh_axis.                           *)
(*  - A grid is the data n:num, cut:num->real (used on 0..n) with the        *)
(*    predicate rh_clock_geometry_grid p fr n cut: a bound for n, the cuts   *)
(*    are monotone, the first is rh_clock_geometry_l p and the last          *)
(*    rh_clock_geometry_h p, consecutive cuts differ by at most              *)
(*    rh_clock_geometry_delta p, and the open time and the close time of     *)
(*    the frame are cuts.                                                    *)
(*  - The fan of a grid is the data n (rh_clock_geometry_frame_normal fr)    *)
(*    rh_axis cut (RH_CLOCK_GEOMETRY_GRID_FAN: it is a fan); its bins are    *)
(*    rh_fan_bins n, its closed and open bins rh_fan_cover and               *)
(*    rh_fan_inside of that data.                                            *)
(*  - The time of a bin, the end bins and their set are                      *)
(*    rh_clock_geometry_grid_time p cut, rh_clock_geometry_grid_is_end fr    *)
(*    cut and rh_clock_geometry_grid_ends fr n cut (a set of bins).          *)
(*  - The theorems assume rh_clock_params p, the frame validity and the      *)
(*    grid predicate, and bins in rh_fan_bins n.                             *)
(*  - RH_CLOCK_GEOMETRY_GRID_RAMP, _LIP_LEMMA, _INTERPOLATE, _SIZE_LEMMA,    *)
(*    _SMALL_LEMMA are internal lemmas of the existence of a grid            *)
(*    (RH_CLOCK_GEOMETRY_FRAME_EXISTS_GRID).                                 *)
(*  - RH_CLOCK_GEOMETRY_PEEL_BASIC, _POWS and _PARAMS are inequalities of    *)
(*    the parameters alone (used by RH/rh_clock_geometry_peel.ml and by      *)
(*    RH/rh_clock_geometry_motion.ml).                                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_clock_geometry_frame.ml";;
needs "RH/rh_reflection_fan_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Parameter inequalities: q, B, m and M against each other, the powers of   *)
(* M that the peeling and the motion estimates use, and the rates.           *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_GEOMETRY_PEEL_BASIC = prove
 (`!p. rh_clock_params p
       ==> &1000000 <= &(rh_clock_params_q p) /\
           &(rh_clock_params_q p) <= &(rh_clock_params_big_b p) /\
           &(rh_clock_params_big_b p) <= &(rh_clock_params_m p) /\
           &1000 * &(rh_clock_params_q p) <= rh_clock_params_big_m p`,
  GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_PARAMS_LOWER) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
  TRANS_TAC LE_TRANS `rh_clock_params_big_b p EXP 500` THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
  REWRITE_TAC[LE_EXP; ARITH; COND_ID]);;

let RH_CLOCK_GEOMETRY_PEEL_POWS = prove
 (`!q B m M.
        &1000000 <= q /\ q <= B /\ B <= m /\ &1000 * q <= M
        ==> M pow 4 * (&1000 * q * (&4 * m * B)) <= (m * M) pow 60 /\
            &100 * q * M pow 4 <= M pow 10 /\
            &10 * M pow 3 <= (m * M) pow 60 /\
            &800 * q * m * B * M pow 4 <= (m * M) pow 60 /\
            &800 * q * m * B * M pow 4 * (&1 + M) <= (m * M) pow 40`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= m /\ &1 <= M /\ &0 <= M /\ &0 <= q /\ &0 <= B`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= q * m * B /\ m <= m pow 4 /\ &4000 * q * m * B <= m pow 4`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `(&4000 * q) * m * B <= (m * m) * m * m
        ==> &4000 * q * m * B <= m pow 4`) THEN
      ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d a b. &0 <= c /\ c <= m pow 4 /\ d <= 5 /\ 4 <= a /\ 5 <= b
              ==> c * M pow d <= m pow a * M pow b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; REAL_POW_LE; REAL_POW_MONO];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `(&4000 * q * m * B) * x <= z ==> x * (&1000 * q * (&4 * m * B)) <= z`);
    TRANS_TAC REAL_LE_TRANS `M pow 1 * M pow 4` THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_POW_LE; REAL_POW_ADD;
      REAL_POW_MONO];
    ALL_TAC;
    REWRITE_TAC[REAL_MUL_ASSOC];
    TRANS_TAC REAL_LE_TRANS `(&1600 * q * m * B) * M pow 5` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `&0 <= (q * m * B) * (&2 * M pow 5 - M pow 4 * (&1 + M))
        ==> &800 * q * m * B * M pow 4 * (&1 + M) <=
            (&1600 * q * m * B) * M pow 5`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`4`; `5`; `M:real`] REAL_POW_MONO) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
      ALL_TAC]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]);;

let RH_CLOCK_GEOMETRY_PEEL_PARAMS = prove
 (`!p. rh_clock_params p
       ==> &1000 <= rh_clock_params_big_m p /\
           rh_clock_params_big_m p pow 4 <=
           rh_clock_geometry_delta p * rh_clock_params_z p /\
           &100 * rh_clock_params_big_m p pow 4 <=
           rh_clock_geometry_rho p * rh_clock_params_big_m p pow 10 /\
           &10 * rh_clock_params_big_m p pow 3 <= rh_clock_params_z p /\
           &20 / rh_clock_params_a p * rh_clock_params_big_m p pow 4 <=
           rh_clock_params_z p /\
           &20 / rh_clock_params_a p * rh_clock_params_big_m p pow 4 *
           (&1 + rh_clock_params_big_m p) <= rh_clock_params_v p`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_GEOMETRY_PEEL_BASIC) THEN
  MP_TAC(SPECL [`&(rh_clock_params_q p)`; `&(rh_clock_params_big_b p)`;
                `&(rh_clock_params_m p)`; `rh_clock_params_big_m p`]
         RH_CLOCK_GEOMETRY_PEEL_POWS) THEN
  ASM_REWRITE_TAC[rh_clock_geometry_delta; rh_clock_params_a; rh_clock_params_z;
    rh_clock_params_v; rh_clock_geometry_rho; rh_clock_params_k;
    GSYM REAL_OF_NUM_MUL] THEN
  ABBREV_TAC `q = &(rh_clock_params_q p)` THEN
  ABBREV_TAC `B = &(rh_clock_params_big_b p)` THEN
  ABBREV_TAC `m = &(rh_clock_params_m p)` THEN
  ABBREV_TAC `M = rh_clock_params_big_m p` THEN
  SUBGOAL_THEN `&0 < q /\ &0 < B /\ &0 < m /\ &1000 <= M` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &10 * q * &4 * m * B` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `D = &10 * q * &4 * m * B` THEN
  SUBGOAL_THEN `&20 / (&1 / D) = &20 * D /\
                !x. &1 / D / &100 * x = x / (&100 * D) /\
                !x. &1 / q * x = x / q` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY GEN_TAC THEN
    UNDISCH_TAC `&0 < D` THEN UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Grids and their existence.                                                *)
(* ------------------------------------------------------------------------- *)

let rh_clock_geometry_grid = new_definition
 `rh_clock_geometry_grid (p:rh_clock_params)
                         (fr:(real#real)#(real#real)#(real#real)) (n:num)
                         (cut:num->real) <=>
    &n + &3 <= exp(&(rh_clock_params_big_b p) pow 4) /\
    (!i j. i <= j /\ j <= n ==> cut i <= cut j) /\
    cut 0 = rh_clock_geometry_l p /\
    cut n = rh_clock_geometry_h p /\
    (!i. i < n ==> cut (i + 1) - cut i <= rh_clock_geometry_delta p) /\
    (?i. i <= n /\ cut i = rh_clock_geometry_frame_open_time fr) /\
    (?i. i <= n /\ cut i = rh_clock_geometry_frame_close_time fr)`;;

let RH_CLOCK_GEOMETRY_GRID_RAMP = prove
 (`!x y. x <= y
         ==> &0 <= max (&0) (min (&1) y) - max (&0) (min (&1) x) /\
             max (&0) (min (&1) y) - max (&0) (min (&1) x) <= y - x`,
  REAL_ARITH_TAC);;

let RH_CLOCK_GEOMETRY_GRID_LIP_LEMMA = prove
 (`!c1 c2 c3 d1 d2 d3 e.
        &0 <= c1 /\ &0 <= c2 /\ &0 <= c3 /\
        &0 <= d1 /\ d1 <= e /\ &0 <= d2 /\ d2 <= e /\ &0 <= d3 /\ d3 <= e
        ==> &0 <= c1 * d1 + c2 * d2 + c3 * d3 /\
            c1 * d1 + c2 * d2 + c3 * d3 <= (c1 + c2 + c3) * e`,
  ASM_SMT_TAC[REAL_LE_MUL; REAL_ADD_RDISTRIB; REAL_LE_ADD2;
    REAL_LE_LMUL]);;

let RH_CLOCK_GEOMETRY_GRID_INTERPOLATE = prove
 (`!l a b h.
        l <= a /\ a <= b /\ b <= h
        ==> ?f:real->real.
              (!x y. x <= y ==> f x <= f y) /\
              f(&0) = l /\ f(&1) = a /\ f(&2) = b /\ f(&3) = h /\
              (!x y. x <= y ==> f y - f x <= (h - l) * (y - x))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `f = \x:real. l + (a - l) * max (&0) (min (&1) x) +
                          (b - a) * max (&0) (min (&1) (x - &1)) +
                          (h - b) * max (&0) (min (&1) (x - &2))` THEN
  EXISTS_TAC `f:real->real` THEN
  SUBGOAL_THEN
   `!x y. x <= y
          ==> &0 <= (f:real->real) y - f x /\ f y - f x <= (h - l) * (y - x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a - l:real`; `b - a:real`; `h - b:real`;
                   `max (&0) (min (&1) y) - max (&0) (min (&1) x)`;
                   `max (&0) (min (&1) (y - &1)) -
                    max (&0) (min (&1) (x - &1))`;
                   `max (&0) (min (&1) (y - &2)) -
                    max (&0) (min (&1) (x - &2))`;
                   `y - x:real`] RH_CLOCK_GEOMETRY_GRID_LIP_LEMMA) THEN
    MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_GRID_RAMP) THEN
    MP_TAC(SPECL [`x - &1`; `y - &1`] RH_CLOCK_GEOMETRY_GRID_RAMP) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= v - u ==> u <= v`] THEN
  EXPAND_TAC "f" THEN REAL_ARITH_TAC);;

let RH_CLOCK_GEOMETRY_GRID_SIZE_LEMMA = prove
 (`!p. rh_clock_params p
       ==> &(3 * rh_clock_params_m p EXP 2) + &3 <=
           exp(&(rh_clock_params_big_b p) pow 4)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_PARAMS_BOUNDS) THEN
  ABBREV_TAC `B = &(rh_clock_params_big_b p)` THEN
  ABBREV_TAC `m = &(rh_clock_params_m p)` THEN
  SUBGOAL_THEN `&1000000 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN `m pow 2 <= exp(&2 * B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_N; REAL_POW_LE2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= exp(&2 * B)` ASSUME_TAC THENL
   [MP_TAC(SPEC `&2 * B` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&6 * exp(&2 * B) <= exp(B pow 4)` ASSUME_TAC THENL
   [SUBGOAL_THEN `B pow 4 = &2 * B + (B pow 4 - &2 * B)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; REWRITE_TAC[REAL_EXP_ADD]] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 + (B pow 4 - &2 * B)` THEN REWRITE_TAC[REAL_EXP_LE_X] THEN
    SUBGOAL_THEN `B pow 2 <= B pow 4` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&1000000 * B <= B pow 2` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_CLOCK_GEOMETRY_GRID_SMALL_LEMMA = prove
 (`!p. rh_clock_params p
       ==> (rh_clock_geometry_h p - rh_clock_geometry_l p) *
           (&1 / &(rh_clock_params_m p EXP 2)) <= rh_clock_geometry_delta p`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_PARAMS_LOWER) THEN
  REWRITE_TAC[rh_clock_geometry_h; rh_clock_geometry_l; rh_clock_geometry_delta;
    rh_clock_geometry_rho; rh_clock_params_a; rh_clock_params_k;
    GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  ABBREV_TAC `B = &(rh_clock_params_big_b p)` THEN
  ABBREV_TAC `m = &(rh_clock_params_m p)` THEN
  ABBREV_TAC `q = &(rh_clock_params_q p)` THEN
  SUBGOAL_THEN `&1000000 <= q /\ q <= B /\ B pow 500 <= m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&16000 * B <= m` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `B pow 2` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
      TRANS_TAC REAL_LE_TRANS `B pow 500` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < q /\ &0 < B /\ &0 < m` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `(&1 + &3 * &1 / q) - (&1 - &1 / q) = &4 / q`;
    REAL_FIELD `&0 < q /\ &0 < B /\ &0 < m ==> &4 / q * &1 / m pow 2 = &4 / (q *
    m pow 2) /\ &1 / (&10 * q * &4 * m * B) / &100 = &1 / (&4000 * q * m * B)`]
    THEN
  SUBGOAL_THEN `&0 < q * m pow 2 /\ &0 < &4000 * q * m * B`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_POW_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `&1 / (&4000 * q * m * B) * q * m pow 2 =
                (q * m pow 2) / (&4000 * q * m * B)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &4000 * q * m * B` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ]] THEN
  SUBGOAL_THEN `&4 * &4000 * q * m * B = (q * m) * (&16000 * B) /\
                q * m pow 2 = (q * m) * m` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL]);;

let RH_CLOCK_GEOMETRY_FRAME_EXISTS_GRID = prove
 (`!p fr. rh_clock_params p /\ rh_clock_geometry_frame p fr
          ==> ?n cut. rh_clock_geometry_grid p fr n cut`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_clock_geometry_l p <= rh_clock_geometry_frame_open_time fr /\
    rh_clock_geometry_frame_open_time fr <=
    rh_clock_geometry_frame_close_time fr /\
    rh_clock_geometry_frame_close_time fr <= rh_clock_geometry_h p`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_GEOMETRY_RATES; RH_CLOCK_GEOMETRY_FRAME_OUTPUT_TIMES];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_CLOCK_GEOMETRY_GRID_INTERPOLATE) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "fm") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lip"))))))) THEN
  SUBGOAL_THEN `~(rh_clock_params_m p EXP 2 = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_PARAMS_LOWER; EXP_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC `N = rh_clock_params_m p EXP 2` THEN
  SUBGOAL_THEN `&0 < &(N:num)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`3 * N`; `\i:num. (f:real->real)(&i / &N)`] THEN
  REWRITE_TAC[rh_clock_geometry_grid] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SIMP_TAC[RH_CLOCK_GEOMETRY_GRID_SIZE_LEMMA];
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_OF_NUM_LE];
    ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO];
    SUBGOAL_THEN `&(3 * N) / &N = &3` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN UNDISCH_TAC `&0 < &(N:num)` THEN
      CONV_TAC REAL_FIELD;
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(rh_clock_geometry_h p - rh_clock_geometry_l p) *
      (&(i + 1) / &N - &i / &N)` THEN
    CONJ_TAC THENL
     [USE_THEN "lip" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_OF_NUM_LE] THEN ARITH_TAC;
      ASM_SMT_TAC[RH_CLOCK_GEOMETRY_GRID_SMALL_LEMMA]];
    EXISTS_TAC `N:num` THEN
    ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ] THEN ARITH_TAC;
    EXISTS_TAC `2 * N` THEN
    SUBGOAL_THEN `&(2 * N) / &N = &2` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN UNDISCH_TAC `&0 < &(N:num)` THEN
      CONV_TAC REAL_FIELD;
      ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The fan of a grid, bins and times.                                        *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_GEOMETRY_GRID_FAN = prove
 (`!p fr n cut.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr n cut
        ==> rh_fan n (rh_clock_geometry_frame_normal fr) rh_axis cut`,
  ASM_SMT_TAC[rh_clock_geometry_grid; rh_fan; RH_CLOCK_GEOMETRY_FRAME_NORMAL_NE;
    RH_CLOCK_GEOMETRY_FRAME_NORMAL_LAG_NE;
      rh_clock_geometry_frame_normal_lag]);;

let RH_CLOCK_GEOMETRY_GRID_CARD_LE = prove
 (`!p fr n cut.
        rh_clock_geometry_grid p fr n cut
        ==> FINITE (rh_fan_bins n) /\
            &(CARD (rh_fan_bins n)) <= exp(&(rh_clock_params_big_b p) pow 4)`,
  ASM_SMT_TAC[rh_clock_geometry_grid; RH_FAN_BIN_CARD]);;

let rh_clock_geometry_grid_time = define
 `(rh_clock_geometry_grid_time (p:rh_clock_params) (cut:num->real)
                               rh_fan_bin_back = rh_clock_geometry_l p) /\
  (rh_clock_geometry_grid_time p cut rh_fan_bin_low = rh_clock_geometry_l p) /\
  (rh_clock_geometry_grid_time p cut (rh_fan_bin_mid i) = cut i) /\
  (rh_clock_geometry_grid_time p cut rh_fan_bin_high = rh_clock_geometry_h p)`;;

let RH_CLOCK_GEOMETRY_GRID_BINS_CASES = prove
 (`!n i. i IN rh_fan_bins n <=>
         i = rh_fan_bin_back \/ i = rh_fan_bin_low \/ i = rh_fan_bin_high \/
         ?k. k < n /\ i = rh_fan_bin_mid k`,
  REWRITE_TAC[rh_fan_bins; IN_UNION; IN_INSERT; IN_IMAGE; NOT_IN_EMPTY;
              IN_ELIM_THM] THEN
  MESON_TAC[]);;

let RH_CLOCK_GEOMETRY_GRID_TIME_BOUNDS = prove
 (`!p fr n cut i.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr n cut /\ i IN rh_fan_bins n
        ==> rh_clock_geometry_l p <= rh_clock_geometry_grid_time p cut i /\
            rh_clock_geometry_grid_time p cut i <= rh_clock_geometry_h p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [RH_CLOCK_GEOMETRY_GRID_BINS_CASES]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_clock_geometry_grid]) THEN
  ASM_SMT_TAC[rh_clock_geometry_grid_time]);;

let RH_CLOCK_GEOMETRY_GRID_SPAN = prove
 (`!p fr n cut i j.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr n cut /\
        i IN rh_fan_bins n /\ j IN rh_fan_bins n
        ==> rh_clock_geometry_grid_time p cut i -
            rh_clock_geometry_grid_time p cut j <=
            &4 / &(rh_clock_params_q p)`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_GRID_TIME_BOUNDS; rh_clock_geometry_h;
    rh_clock_geometry_l; rh_clock_geometry_rho]);;

(* ------------------------------------------------------------------------- *)
(* End bins.                                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_clock_geometry_grid_is_end = define
 `(rh_clock_geometry_grid_is_end (fr:(real#real)#(real#real)#(real#real))
                                 (cut:num->real) rh_fan_bin_back <=> F) /\
  (rh_clock_geometry_grid_is_end fr cut rh_fan_bin_low <=> F) /\
  (rh_clock_geometry_grid_is_end fr cut (rh_fan_bin_mid i) <=>
     rh_clock_geometry_frame_open_time fr <= cut i /\
     cut (i + 1) <= rh_clock_geometry_frame_close_time fr) /\
  (rh_clock_geometry_grid_is_end fr cut rh_fan_bin_high <=> F)`;;

let rh_clock_geometry_grid_ends = new_definition
 `rh_clock_geometry_grid_ends (fr:(real#real)#(real#real)#(real#real))
                              (n:num) (cut:num->real) =
    {i | i IN rh_fan_bins n /\ rh_clock_geometry_grid_is_end fr cut i}`;;

let RH_CLOCK_GEOMETRY_GRID_MEM_ENDS = prove
 (`!fr n cut i.
        i IN rh_clock_geometry_grid_ends fr n cut <=>
        i IN rh_fan_bins n /\ rh_clock_geometry_grid_is_end fr cut i`,
  REWRITE_TAC[rh_clock_geometry_grid_ends; IN_ELIM_THM]);;

let RH_CLOCK_GEOMETRY_GRID_FRAME_FACTS = prove
 (`!p fr. rh_clock_params p /\ rh_clock_geometry_frame p fr
          ==> &0 < &1 - &2 * rh_clock_geometry_rho p /\
              rh_clock_geometry_l p <= rh_clock_geometry_frame_open_time fr /\
              rh_clock_geometry_frame_open_time fr <
              rh_clock_geometry_frame_close_time fr /\
              rh_clock_geometry_frame_close_time fr <= rh_clock_geometry_h p /\
              &0 < rh_clock_geometry_frame_open_time fr /\
              &1 + rh_clock_geometry_rho p / &2 <=
              rh_clock_geometry_frame_open_time fr /\
              &0 < rh_clock_geometry_delta p /\
              rh_clock_geometry_l p < rh_clock_geometry_h p`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_RATES; RH_CLOCK_GEOMETRY_FRAME_OUTPUT_TIMES]);;

let RH_CLOCK_GEOMETRY_GRID_BINS_MEMBER = prove
 (`!n. rh_fan_bin_back IN rh_fan_bins n /\
       rh_fan_bin_low IN rh_fan_bins n /\
       rh_fan_bin_high IN rh_fan_bins n /\
       (!k. rh_fan_bin_mid k IN rh_fan_bins n <=> k < n)`,
  REWRITE_TAC[rh_fan_bins; IN_UNION; IN_INSERT; IN_IMAGE; NOT_IN_EMPTY;
              IN_ELIM_THM; GSYM(distinctness "rh_fan_bin");
                injectivity "rh_fan_bin"] THEN
  MESON_TAC[]);;

let RH_CLOCK_GEOMETRY_GRID_END_TIME_GE = prove
 (`!p fr n cut i.
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr n cut /\
        i IN rh_clock_geometry_grid_ends fr n cut
        ==> &1 + rh_clock_geometry_rho p / &2 <=
            rh_clock_geometry_grid_time p cut i`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `i:rh_fan_bin` (cases "rh_fan_bin")) THEN
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_GRID_MEM_ENDS; rh_clock_geometry_grid_is_end;
    rh_clock_geometry_grid_time; RH_CLOCK_GEOMETRY_GRID_FRAME_FACTS]);;

let RH_CLOCK_GEOMETRY_GRID_END_OF_COVER = prove
 (`!p fr n cut i (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr n cut /\ i IN rh_fan_bins n /\
        P IN rh_fan_cover n (rh_clock_geometry_frame_normal fr) rh_axis cut i /\
        rh_clock_sector_interior (rh_clock_geometry_frame_iw fr) P
        ==> i IN rh_clock_geometry_grid_ends fr n cut`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RH_CLOCK_GEOMETRY_GRID_MEM_ENDS] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_GRID_FRAME_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (P:real^2)$1` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_clock_sector_interior]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < rh_clock_geometry_frame_ell fr (P:real^2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL;
      RH_CLOCK_GEOMETRY_FRAME_ELL_OUTPUT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_FRAME_INTERIOR_OUTPUT_IFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_clock_geometry_grid]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "mono")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `jo:num` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `jc:num` STRIP_ASSUME_TAC))))))) THEN
  UNDISCH_TAC
   `(P:real^2) IN rh_fan_cover n (rh_clock_geometry_frame_normal fr)
                    rh_axis cut i` THEN
  UNDISCH_TAC `i IN rh_fan_bins n` THEN
  MP_TAC(SPEC `i:rh_fan_bin` (cases "rh_fan_bin")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN SUBST1_TAC; DISCH_THEN SUBST1_TAC;
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC); DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[rh_fan_cover; IN_ELIM_THM; RH_AXIS_INNER;
                  GSYM rh_clock_geometry_frame_ell;
                  rh_clock_geometry_grid_is_end;
                  RH_CLOCK_GEOMETRY_GRID_BINS_MEMBER] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THENL
   [ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `rh_clock_geometry_l p * rh_clock_geometry_frame_ell fr (P:real^2) <=
      rh_clock_geometry_frame_open_time fr * rh_clock_geometry_frame_ell fr P`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN
     `rh_clock_geometry_frame_open_time fr < cut (k + 1) /\
      cut k < rh_clock_geometry_frame_close_time fr`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC REAL_LT_RCANCEL_IMP THEN
      EXISTS_TAC `rh_clock_geometry_frame_ell fr (P:real^2)` THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    SUBGOAL_THEN
     `rh_clock_geometry_frame_close_time fr *
      rh_clock_geometry_frame_ell fr (P:real^2) <=
      rh_clock_geometry_h p * rh_clock_geometry_frame_ell fr P`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let RH_CLOCK_GEOMETRY_GRID_END_INSIDE = prove
 (`!p fr n cut i (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr n cut /\
        i IN rh_clock_geometry_grid_ends fr n cut /\
        P IN rh_fan_inside n (rh_clock_geometry_frame_normal fr) rh_axis cut i
        ==> rh_clock_sector_interior (rh_clock_geometry_frame_iw fr) P`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `i:rh_fan_bin` (cases "rh_fan_bin")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN SUBST1_TAC; DISCH_THEN SUBST1_TAC;
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC); DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RH_CLOCK_GEOMETRY_GRID_MEM_ENDS; rh_clock_geometry_grid_is_end;
              rh_fan_inside; IN_ELIM_THM; RH_AXIS_INNER;
              GSYM rh_clock_geometry_frame_ell] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_clock_geometry_frame_open_time fr *
    rh_clock_geometry_frame_ell fr (P:real^2) <=
    cut k * rh_clock_geometry_frame_ell fr P /\
    cut (k + 1) * rh_clock_geometry_frame_ell fr P <=
    rh_clock_geometry_frame_close_time fr * rh_clock_geometry_frame_ell fr P`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < rh_clock_geometry_frame_open_time fr *
         rh_clock_geometry_frame_ell fr (P:real^2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; RH_CLOCK_GEOMETRY_GRID_FRAME_FACTS]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_FRAME_INTERIOR_OUTPUT_IFF]);;

(* ------------------------------------------------------------------------- *)
(* Timestamps and lags on closed bins.                                       *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_GEOMETRY_GRID_STAMP = prove
 (`!p fr n cut i (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr n cut /\ i IN rh_fan_bins n /\
        &0 < rh_clock_geometry_frame_ell fr P /\
        P IN rh_fan_cover n (rh_clock_geometry_frame_normal fr) rh_axis cut i
        ==> (rh_clock_geometry_grid_time p cut i = rh_clock_geometry_l p \/
             rh_clock_geometry_grid_time p cut i *
             rh_clock_geometry_frame_ell fr P <= P$1) /\
            (rh_clock_geometry_grid_time p cut i = rh_clock_geometry_h p \/
             P$1 <= (rh_clock_geometry_grid_time p cut i +
                     rh_clock_geometry_delta p) *
                    rh_clock_geometry_frame_ell fr P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_GEOMETRY_GRID_FRAME_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_clock_geometry_grid]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "mono")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "small") (K ALL_TAC)))))) THEN
  UNDISCH_TAC
   `(P:real^2) IN rh_fan_cover n (rh_clock_geometry_frame_normal fr)
                    rh_axis cut i` THEN
  UNDISCH_TAC `i IN rh_fan_bins n` THEN
  MP_TAC(SPEC `i:rh_fan_bin` (cases "rh_fan_bin")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN SUBST1_TAC; DISCH_THEN SUBST1_TAC;
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC); DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[rh_fan_cover; IN_ELIM_THM; RH_AXIS_INNER;
                  GSYM rh_clock_geometry_frame_ell;
                  rh_clock_geometry_grid_time;
                  RH_CLOCK_GEOMETRY_GRID_BINS_MEMBER] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THENL
   [ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[REAL_LE_MUL];
    CONJ_TAC THENL [DISJ2_TAC THEN ASM_REWRITE_TAC[]; DISJ2_TAC] THEN
    REMOVE_THEN "small" (MP_TAC o SPEC `k:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `cut (k + 1) * rh_clock_geometry_frame_ell fr (P:real^2) <=
      (cut k + rh_clock_geometry_delta p) * rh_clock_geometry_frame_ell fr P`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    DISJ2_TAC THEN ASM_REWRITE_TAC[]]);;

let RH_CLOCK_GEOMETRY_GRID_LAG_OF_COVER = prove
 (`!p fr n cut i (P:real^2).
        rh_clock_params p /\ rh_clock_geometry_frame p fr /\
        rh_clock_geometry_grid p fr n cut /\ i IN rh_fan_bins n /\
        &0 < rh_clock_geometry_frame_ell fr P /\
        P IN rh_fan_cover n (rh_clock_geometry_frame_normal fr) rh_axis cut i /\
        rh_clock_geometry_l p * rh_clock_geometry_frame_ell fr P <= P$1 /\
        P$1 <= rh_clock_geometry_h p * rh_clock_geometry_frame_ell fr P
        ==> &0 <= rh_clock_geometry_frame_lag fr
                    (rh_clock_geometry_grid_time p cut i) P /\
            rh_clock_geometry_frame_lag fr
              (rh_clock_geometry_grid_time p cut i) P <=
            rh_clock_geometry_delta p * rh_clock_geometry_frame_ell fr P`,
  ASM_SMT_TAC[RH_CLOCK_GEOMETRY_GRID_FRAME_FACTS; REAL_LE_MUL;
    RH_CLOCK_GEOMETRY_GRID_STAMP; rh_clock_geometry_frame_lag]);;
