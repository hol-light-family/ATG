(* ========================================================================= *)
(* Beal's conjecture, the bridge: the local estimates of the degree-twelve   *)
(* cover. The four points i (u' + v) / (u' - v), u' = u, i u, -u, -i u       *)
(* (u^4 = +-N, v^4 = +-Q, i^2 = -1) form a packet whose mean gain at a prime *)
(* p is at least rate * m - fee p, m the multiplicity of p in u^4 - v^4      *)
(* (BEAL_CYCLIC_DEGREE_TWELVE_PACKET_MARKED for m >= 3, _PACKET_UNMARKED for *)
(* m = 0).                                                                   *)
(*                                                                           *)
(* The constants (representation: Beal/beal_cyclic_jets.ml).                 *)
(* - beal_cyclic_degree_twelve_a i u v = i (u + v),                          *)
(*   beal_cyclic_degree_twelve_b u v = u - v (complex numbers).              *)
(* - The vector (u, i u, -u, -(i u)) is beal_cyclic_degree_twelve_rot i u j  *)
(*   for a natural number j, with the last value for every j >= 3; the index *)
(*   set is {j | j < 4}.                                                     *)
(* - The numbers of the estimate: beal_cyclic_degree_twelve_q, _rate, _e2 p, *)
(*   _e3 p, _fee p, _cap p, _truncation p m, _coef b, _active_gain p m b,    *)
(*   _inactive_gain p.                                                       *)
(* - The predicates: beal_cyclic_degree_twelve_good p f a b g (a lower bound *)
(*   on the local gain including the common-factor correction),              *)
(*   _point p f i u v g, _packet p f i u v m.                                *)
(*                                                                           *)
(* Notes on the statements.                                                  *)
(* - BEAL_CYCLIC_DEGREE_TWELVE_POINT_SCALE, _PACKET_SCALE: i and u are       *)
(*   assumed algebraic (the other hypotheses do not give it, and the         *)
(*   absolute value is multiplicative on algebraic numbers only).            *)
(* - BEAL_CYCLIC_DEGREE_TWELVE_PACKET_TO_FIN: the four gains are a function  *)
(*   g:num->real and the sum runs over 0..3.                                 *)
(* - The numerical step of BEAL_CYCLIC_DEGREE_TWELVE_AVG (4 rate <= coef T + *)
(*   coef F) is the separate statement BEAL_CYCLIC_DEGREE_TWELVE_COEF.       *)
(*   NUMERICAL: .8004 <= .8005238... (margin 1.2e-4), proved by BEAL_NUM_TAC *)
(*   of Beal/beal_numerics.ml; method as in                                  *)
(*   Beal/beal_cyclic_fiber_numbers.ml.                                      *)
(*                                                                           *)
(* Lemmas and tools of the proofs (prefix BEAL_CYCLIC_DEGREE_TWELVE_LOCAL_): *)
(* _DIV_SCALE ((x v) / (y v) = x / y for v nonzero, also for y = 0),         *)
(* _PAD_SCALE (the padded valuation is unchanged by a unit factor),          *)
(* and the tactic _ARGS_TAC (the goal is the antecedent up to real           *)
(* arithmetic in the arguments).                                             *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_local_root.ml (the jets of a root,               *)
(* BEAL_CYCLIC_SHAPE_EXACT_EPS), Beal/beal_cyclic_score.ml                   *)
(* (BEAL_CYCLIC_SHAPE_LOCAL_SCALED), Beal/beal_cyclic_prime_sum.ml           *)
(* (BEAL_JEXACT_PAD_VAL, BEAL_VEXACT_PAD_VAL), Beal/beal_cyclic_jets_peel.ml *)
(* (BEAL_JEXACT_PEEL_SQ_ONE, BEAL_JEXACT_TWO_OF),                            *)
(* Beal/beal_cyclic_degree_six_bound.ml (BEAL_CYCLIC_DEGREE_SIX_UNIT_FACTORS *)
(* only).                                                                    *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 41 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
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
needs "Beal/beal_cyclic_local_root.ml";;
needs "Beal/beal_cyclic_degree_six_bound.ml";;
needs "Beal/beal_numerics.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The packet.                                                               *)
(* ------------------------------------------------------------------------- *)

let beal_cyclic_degree_twelve_a = new_definition
 `beal_cyclic_degree_twelve_a (i:complex) (u:complex) (v:complex) =
        i * (u + v)`;;

let beal_cyclic_degree_twelve_b = new_definition
 `beal_cyclic_degree_twelve_b (u:complex) (v:complex) = u - v`;;

let beal_cyclic_degree_twelve_rot = new_definition
 `beal_cyclic_degree_twelve_rot (i:complex) (u:complex) (j:num) =
        if j = 0 then u
        else if j = 1 then i * u
        else if j = 2 then --u
        else --(i * u)`;;

let BEAL_CYCLIC_DEGREE_TWELVE_ROT_POW = prove
 (`!i u j. beal_cyclic_shape_root beal_cyclic_square i
           ==> beal_cyclic_degree_twelve_rot i u j pow 4 = u pow 4`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e;
              beal_cyclic_degree_twelve_rot] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  CONV_TAC COMPLEX_RING);;

let beal_cyclic_degree_twelve_q = new_definition
 `beal_cyclic_degree_twelve_q = &31 / &8`;;

let beal_cyclic_degree_twelve_e2 = new_definition
 `beal_cyclic_degree_twelve_e2 (p:num) = if p = 2 then &1 else &0`;;

let beal_cyclic_degree_twelve_e3 = new_definition
 `beal_cyclic_degree_twelve_e3 (p:num) = if p = 3 then &1 else &0`;;

let beal_cyclic_degree_twelve_rate = new_definition
 `beal_cyclic_degree_twelve_rate = &2001 / &10000`;;

let beal_cyclic_degree_twelve_fee = new_definition
 `beal_cyclic_degree_twelve_fee (p:num) =
        beal_cyclic_degree_twelve_e2 p +
        beal_cyclic_degree_twelve_e3 p / &2`;;

let beal_cyclic_degree_twelve_cap = new_definition
 `beal_cyclic_degree_twelve_cap (p:num) =
        &2 / &3 * beal_cyclic_degree_twelve_e2 p`;;

let BEAL_CYCLIC_DEGREE_TWELVE_ES = prove
 (`!p. &0 <= beal_cyclic_degree_twelve_e2 p /\
       &0 <= beal_cyclic_degree_twelve_e3 p /\
       beal_cyclic_degree_twelve_e2 p + beal_cyclic_degree_twelve_e3 p
       <= &1`,
  ASM_SMT_TAC[beal_cyclic_degree_twelve_e2; beal_cyclic_degree_twelve_e3]);;

let BEAL_CYCLIC_DEGREE_TWELVE_VD_HEX = prove
 (`!p. beal_cyclic_shape_vd beal_cyclic_hex p =
       beal_cyclic_degree_twelve_e3 p / &2`,
  REWRITE_TAC[beal_cyclic_shape_vd; beal_cyclic_shape_wild;
              beal_cyclic_shape_n; beal_cyclic_degree_twelve_e3]);;

let BEAL_CYCLIC_DEGREE_TWELVE_WILD_HEX = prove
 (`!p. beal_cyclic_shape_wild beal_cyclic_hex p =
       beal_cyclic_degree_twelve_e3 p`,
  REWRITE_TAC[beal_cyclic_shape_wild; beal_cyclic_shape_n;
              beal_cyclic_degree_twelve_e3]);;

let BEAL_CYCLIC_DEGREE_TWELVE_VD_SQUARE = prove
 (`!p. beal_cyclic_shape_vd beal_cyclic_square p =
       beal_cyclic_degree_twelve_e2 p`,
  REWRITE_TAC[beal_cyclic_shape_vd; beal_cyclic_shape_wild;
              beal_cyclic_shape_n; beal_cyclic_degree_twelve_e2]);;

(* A lower bound on the local gain including the common-factor correction. *)

let beal_cyclic_degree_twelve_good = new_definition
 `beal_cyclic_degree_twelve_good (p:num) (f:complex->real) (a:complex)
                                 (b:complex) (g:real) <=>
        beal_cyclic_shape_local beal_cyclic_hex p f
          beal_cyclic_degree_twelve_q (a / b)
          (g - beal_cyclic_shape_pad_min beal_cyclic_hex p f a b) /\
        beal_cyclic_shape_pad_min beal_cyclic_hex p f a b <=
        beal_cyclic_degree_twelve_cap p`;;

let beal_cyclic_degree_twelve_point = new_definition
 `beal_cyclic_degree_twelve_point (p:num) (f:complex->real) (i:complex)
                                  (u:complex) (v:complex) (g:real) <=>
        beal_cyclic_degree_twelve_good p f
          (beal_cyclic_degree_twelve_a i u v)
          (beal_cyclic_degree_twelve_b u v) g`;;

let beal_cyclic_degree_twelve_packet = new_definition
 `beal_cyclic_degree_twelve_packet (p:num) (f:complex->real) (i:complex)
                                   (u:complex) (v:complex) (m:real) <=>
        ?g0 g1 g2 g3.
           beal_cyclic_degree_twelve_point p f i u v g0 /\
           beal_cyclic_degree_twelve_point p f i (i * u) v g1 /\
           beal_cyclic_degree_twelve_point p f i (--u) v g2 /\
           beal_cyclic_degree_twelve_point p f i (--(i * u)) v g3 /\
           &4 * (beal_cyclic_degree_twelve_rate * m -
                 beal_cyclic_degree_twelve_fee p)
           <= g0 + g1 + g2 + g3`;;

let BEAL_CYCLIC_DEGREE_TWELVE_PACKET_TO_FIN = prove
 (`!p f i u v m.
        beal_cyclic_degree_twelve_packet p f i u v m
        ==> ?g:num->real.
               (!j. j < 4
                    ==> beal_cyclic_degree_twelve_point p f i
                          (beal_cyclic_degree_twelve_rot i u j) v (g j)) /\
               &4 * (beal_cyclic_degree_twelve_rate * m -
                     beal_cyclic_degree_twelve_fee p)
               <= sum (0..3) g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_degree_twelve_packet] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:real` (X_CHOOSE_THEN `g1:real`
   (X_CHOOSE_THEN `g2:real` (X_CHOOSE_THEN `g3:real` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC
   `\j:num. if j = 0 then g0:real else if j = 1 then g1
            else if j = 2 then g2 else g3` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[beal_cyclic_degree_twelve_rot];
    REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`;
                SUM_CLAUSES_NUMSEG; LE_0] THEN
    REWRITE_TAC[ARITH_EQ; ARITH_SUC] THEN
    ASM_REAL_ARITH_TAC]);;

let BEAL_CYCLIC_DEGREE_TWELVE_PACKET_OF_ROT = prove
 (`!p f i u v m.
        beal_cyclic_shape_root beal_cyclic_square i /\
        beal_cyclic_degree_twelve_packet p f i (i * u) v m
        ==> beal_cyclic_degree_twelve_packet p f i u v m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_degree_twelve_packet] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `i * i * u = --u:complex` SUBST1_TAC THENL
   [UNDISCH_TAC `beal_cyclic_shape_root beal_cyclic_square i` THEN
    REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NEG_NEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:real` (X_CHOOSE_THEN `g1:real`
   (X_CHOOSE_THEN `g2:real` (X_CHOOSE_THEN `g3:real` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`g3:real`; `g0:real`; `g1:real`; `g2:real`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let BEAL_CYCLIC_DEGREE_TWELVE_PACKET_OF_NEG = prove
 (`!p f i u v m.
        beal_cyclic_degree_twelve_packet p f i (--u) v m
        ==> beal_cyclic_degree_twelve_packet p f i u v m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_degree_twelve_packet;
    COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:real` (X_CHOOSE_THEN `g1:real`
   (X_CHOOSE_THEN `g2:real` (X_CHOOSE_THEN `g3:real` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`g2:real`; `g3:real`; `g0:real`; `g1:real`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let BEAL_CYCLIC_DEGREE_TWELVE_LOCAL_DIV_SCALE = prove
 (`!x y v:complex. ~(v = Cx(&0)) ==> (x * v) / (y * v) = x / y`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `y = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; complex_div; COMPLEX_INV_0;
                    COMPLEX_MUL_RZERO];
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD]);;

let BEAL_CYCLIC_DEGREE_TWELVE_LOCAL_PAD_SCALE = prove
 (`!p f x v.
        beal_pabs p f /\ x IN ring_carrier algebraic_numbers /\
        beal_vexact p f v (&0)
        ==> beal_cyclic_pad_val p f (x * v) = beal_cyclic_pad_val p f x`,
  REPEAT STRIP_TAC THEN BEAL_JETS_TAC THEN
  ASM_SMT_TAC[beal_vexact; REAL_NEG_0; RPOW_0;
    beal_cyclic_pad_val; COMPLEX_ENTIRE]);;

let BEAL_CYCLIC_DEGREE_TWELVE_POINT_SCALE = prove
 (`!p f i u v g.
        beal_pabs p f /\
        i IN ring_carrier algebraic_numbers /\
        u IN ring_carrier algebraic_numbers /\
        beal_cyclic_degree_twelve_point p f i u (Cx(&1)) g /\
        beal_vexact p f v (&0)
        ==> beal_cyclic_degree_twelve_point p f i (u * v) v g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `beal_cyclic_degree_twelve_point p f i u (Cx(&1)) g` THEN
  REWRITE_TAC[beal_cyclic_degree_twelve_point;
              beal_cyclic_degree_twelve_good; beal_cyclic_shape_pad_min] THEN
  SUBGOAL_THEN
   `beal_cyclic_degree_twelve_a i (u * v) v =
    beal_cyclic_degree_twelve_a i u (Cx(&1)) * v /\
    beal_cyclic_degree_twelve_b (u * v) v =
    beal_cyclic_degree_twelve_b u (Cx(&1)) * v`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[beal_cyclic_degree_twelve_a; beal_cyclic_degree_twelve_b] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_TWELVE_LOCAL_DIV_SCALE; BEAL_VEXACT_NE] THEN
  SUBGOAL_THEN
   `beal_cyclic_pad_val p f
      (beal_cyclic_degree_twelve_a i u (Cx(&1)) * v) =
    beal_cyclic_pad_val p f (beal_cyclic_degree_twelve_a i u (Cx(&1))) /\
    beal_cyclic_pad_val p f
      (beal_cyclic_degree_twelve_b u (Cx(&1)) * v) =
    beal_cyclic_pad_val p f (beal_cyclic_degree_twelve_b u (Cx(&1)))`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_LOCAL_PAD_SCALE THEN
    ASM_SIMP_TAC[beal_cyclic_degree_twelve_a;
                    beal_cyclic_degree_twelve_b] THEN
    PBEAL_M3_ALG_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[]);;

let BEAL_CYCLIC_DEGREE_TWELVE_PACKET_SCALE = prove
 (`!p f i u v m.
        beal_pabs p f /\
        i IN ring_carrier algebraic_numbers /\
        u IN ring_carrier algebraic_numbers /\
        beal_cyclic_degree_twelve_packet p f i (u / v) (Cx(&1)) m /\
        beal_vexact p f v (&0)
        ==> beal_cyclic_degree_twelve_packet p f i u v m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `v:complex`; `&0`]
    BEAL_VEXACT_NE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_VEXACT_ALG) THEN
  UNDISCH_TAC
   `beal_cyclic_degree_twelve_packet p f i (u / v) (Cx(&1)) m` THEN
  REWRITE_TAC[beal_cyclic_degree_twelve_packet] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:real` (X_CHOOSE_THEN `g1:real`
   (X_CHOOSE_THEN `g2:real` (X_CHOOSE_THEN `g3:real` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`g0:real`; `g1:real`; `g2:real`; `g3:real`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `u = (u / v) * v /\ i * u = (i * u / v) * v /\
    --u = --(u / v) * v /\ --(i * u) = --(i * u / v) * v:complex`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(v = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [th]) THEN
  MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_POINT_SCALE THEN
  ASM_REWRITE_TAC[] THEN PBEAL_M3_ALG_TAC);;

(* Inactive estimate. *)

let BEAL_CYCLIC_DEGREE_TWELVE_GOOD_INACTIVE = prove
 (`!p f a b r dl c.
        beal_pabs p f /\
        beal_jexact p f (a / b) r (r - dl) /\ &0 <= dl /\
        dl <= beal_cyclic_degree_twelve_e2 p + abs r / &3 /\
        min (beal_cyclic_pad_val p f a) (beal_cyclic_pad_val p f b) = c /\
        c <= beal_cyclic_degree_twelve_e2 p
        ==> beal_cyclic_degree_twelve_good p f a b
              (--(beal_cyclic_degree_twelve_fee p) + &2 / &3 * c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_cyclic_degree_twelve_good; beal_cyclic_shape_pad_min;
                  beal_cyclic_shape_n] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CYCLIC_SHAPE_LOCAL_INACTIVE THEN
    ASM_SMT_TAC[BEAL_CYCLIC_DEGREE_TWELVE_VD_HEX;
      BEAL_CYCLIC_DEGREE_TWELVE_WILD_HEX; beal_cyclic_shape_n;
      beal_cyclic_degree_twelve_fee; BEAL_CYCLIC_DEGREE_TWELVE_ES];
    REWRITE_TAC[beal_cyclic_degree_twelve_cap] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The marked shell.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_DEGREE_TWELVE_VAL_TWO = prove
 (`!p f. beal_pabs p f
         ==> beal_vexact p f (Cx(&2)) (beal_cyclic_degree_twelve_e2 p)`,
  REWRITE_TAC[beal_cyclic_degree_twelve_e2; BEAL_VEXACT_TWO]);;

let BEAL_CYCLIC_DEGREE_TWELVE_NEAR = prove
 (`!p f i j u b r.
        beal_pabs p f /\
        beal_cyclic_shape_root beal_cyclic_square i /\
        beal_cyclic_shape_root beal_cyclic_square j /\
        i = beal_cyclic_shape_eps b * j /\ &1 <= r /\
        beal_jexact p f (u - Cx(&1)) r (r - &1)
        ==> beal_jbound p f
              (beal_cyclic_degree_twelve_a i (j * u) (Cx(&1)) /
               beal_cyclic_degree_twelve_b (j * u) (Cx(&1)) -
               beal_cyclic_shape_eps b) r (r - &1) /\
            min (beal_cyclic_pad_val p f
                   (beal_cyclic_degree_twelve_a i (j * u) (Cx(&1))))
                (beal_cyclic_pad_val p f
                   (beal_cyclic_degree_twelve_b (j * u) (Cx(&1)))) =
            beal_cyclic_degree_twelve_e2 p / &2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_degree_twelve_a; beal_cyclic_degree_twelve_b] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_TWELVE_ES) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_TWELVE_VAL_TWO) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = beal_cyclic_degree_twelve_e2 p` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j pow 2 + Cx(&1) = Cx(&0)` ASSUME_TAC THENL
   [UNDISCH_TAC `beal_cyclic_shape_root beal_cyclic_square j` THEN
    REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jexact p f i (&0) (&0 - &1) /\
    beal_jexact p f j (&0) (&0 - &1) /\
    beal_vexact p f j (&0)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_CYCLIC_SHAPE_ROOT_LOSS;
                  BEAL_CYCLIC_SHAPE_ROOT_PADIC_UNIT];
    ALL_TAC] THEN
  (* The valuation of 1 - j: its square is -(2 j). *)
  SUBGOAL_THEN `beal_vexact p f (Cx(&1) - j) (e / &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_VEXACT_OF_POW THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    SUBGOAL_THEN `(Cx(&1) - j) pow 2 = --(Cx(&2) * j)` SUBST1_TAC THENL
     [UNDISCH_TAC `j pow 2 + Cx(&1) = Cx(&0)` THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VEXACT_NEG THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[BEAL_VEXACT_MUL; REAL_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jexact p f ((u - Cx(&1)) / Cx(&2)) (r - e) (r - e - &1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JEXACT_DIV_LOSS; BEAL_JEXACT_TWO_OF]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_jexact p f (Cx(&1)) (&0) (&0 - &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JEXACT_MONO THEN ASM_SMT_TAC[BEAL_JEXACT_ONE];
    ALL_TAC] THEN
  (* The denominator den = 1 + (1 - j) (u - 1) / 2 is a unit. *)
  SUBGOAL_THEN
   `beal_jexact p f (Cx(&1) + (Cx(&1) - j) * (u - Cx(&1)) / Cx(&2))
                (&0) (&0 - &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JEXACT_MONO THEN
    EXISTS_TAC
     `min (&0 - &1)
          (min (e / &2 + (r - e - &1)) ((r - e) + (&0 - &1)))` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC BEAL_JEXACT_ADD_OF_LT THEN
    EXISTS_TAC `e / &2 + (r - e)` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC BEAL_JEXACT_BOUND THEN
    MATCH_MP_TAC BEAL_JEXACT_MUL THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[BEAL_JBOUND_EXACT; BEAL_JBOUND_SUB; BEAL_JEXACT_BOUND];
    ALL_TAC] THEN
  ABBREV_TAC
   `den = Cx(&1) + (Cx(&1) - j) * (u - Cx(&1)) / Cx(&2)` THEN
  SUBGOAL_THEN `beal_vexact p f den (&0)` ASSUME_TAC THENL
   [UNDISCH_TAC `beal_jexact p f den (&0) (&0 - &1)` THEN
    SIMP_TAC[beal_jexact];
    ALL_TAC] THEN
  (* The valuation of B = (j - 1) den. *)
  SUBGOAL_THEN `beal_vexact p f (j * u - Cx(&1)) (e / &2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `j * u - Cx(&1) = --(Cx(&1) - j) * den` SUBST1_TAC THENL
     [EXPAND_TAC "den" THEN
      UNDISCH_TAC `j pow 2 + Cx(&1) = Cx(&0)` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    ASM_MESON_TAC[BEAL_VEXACT_MUL; BEAL_VEXACT_NEG; REAL_ADD_RID];
    ALL_TAC] THEN
  (* The jet of A / B - eps = i (u - 1) / den. *)
  SUBGOAL_THEN
   `beal_jexact p f ((i * (u - Cx(&1))) / den) r (r - &1)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `i * (u - Cx(&1))`;
                  `den:complex`; `r:real`; `&0`; `&1`]
      BEAL_JEXACT_DIV_LOSS) THEN
    ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[BEAL_JEXACT_MUL_LOSS; REAL_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(i * (j * u + Cx(&1))) / (j * u - Cx(&1)) - beal_cyclic_shape_eps b =
    (i * (u - Cx(&1))) / den`
  (LABEL_TAC "ab") THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `den:complex`; `&0`]
      BEAL_VEXACT_NE) THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `j * u - Cx(&1)`; `e / &2`]
      BEAL_VEXACT_NE) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "i" THEN
    REWRITE_TAC[beal_cyclic_shape_eps] THEN
    UNDISCH_TAC `j pow 2 + Cx(&1) = Cx(&0)` THEN
    COND_CASES_TAC THEN EXPAND_TAC "den" THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  (* The valuations of the ratio and of A. *)
  SUBGOAL_THEN
   `beal_vexact p f ((i * (j * u + Cx(&1))) / (j * u - Cx(&1))) (&0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `beal_cyclic_shape_eps b`;
                  `(i * (u - Cx(&1))) / den`; `&0`; `r:real`]
      BEAL_VEXACT_ADD_OF_LT) THEN
    ASM_SMT_TAC[COMPLEX_SUB_ADD2; BEAL_CYCLIC_SHAPE_EXACT_EPS; beal_jexact;
      BEAL_VEXACT_BOUND];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_vexact p f (i * (j * u + Cx(&1))) (e / &2)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`;
                  `(i * (j * u + Cx(&1))) / (j * u - Cx(&1))`;
                  `j * u - Cx(&1)`; `&0`; `e / &2`] BEAL_VEXACT_MUL) THEN
    ASM_SMT_TAC[COMPLEX_DIV_RMUL; BEAL_VEXACT_NE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JEXACT_BOUND; BEAL_VEXACT_PAD_VAL] THEN REAL_ARITH_TAC);;

let beal_cyclic_degree_twelve_truncation = new_definition
 `beal_cyclic_degree_twelve_truncation (p:num) (m:real) =
        m - &3 * beal_cyclic_degree_twelve_e2 p -
        &9 / &4 * beal_cyclic_degree_twelve_e3 p`;;

let beal_cyclic_degree_twelve_coef = new_definition
 `beal_cyclic_degree_twelve_coef (b:bool) =
        beal_cyclic_shape_score beal_cyclic_degree_twelve_q
          (beal_cyclic_shape_weight_log beal_cyclic_hex b) (&1) (&2 / &3)`;;

let beal_cyclic_degree_twelve_active_gain = new_definition
 `beal_cyclic_degree_twelve_active_gain (p:num) (m:real) (b:bool) =
        &2 * beal_cyclic_shape_vf beal_cyclic_hex p b +
        beal_cyclic_degree_twelve_truncation p m *
        beal_cyclic_degree_twelve_coef b +
        beal_cyclic_degree_twelve_e2 p / &3`;;

let BEAL_CYCLIC_DEGREE_TWELVE_ACTIVE = prove
 (`!p f i j u b m.
        beal_pabs p f /\
        beal_cyclic_shape_root beal_cyclic_square i /\
        beal_cyclic_shape_root beal_cyclic_square j /\
        i = beal_cyclic_shape_eps b * j /\ &3 <= m /\
        beal_jexact p f (u - Cx(&1))
          (m - &2 * beal_cyclic_degree_twelve_e2 p)
          (m - &2 * beal_cyclic_degree_twelve_e2 p - &1)
        ==> beal_cyclic_degree_twelve_point p f i (j * u) (Cx(&1))
              (beal_cyclic_degree_twelve_active_gain p m b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_TWELVE_ES) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `i:complex`; `j:complex`;
                `u:complex`; `b:bool`;
                `m - &2 * beal_cyclic_degree_twelve_e2 p`]
    BEAL_CYCLIC_DEGREE_TWELVE_NEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cyclic_degree_twelve_point;
                  beal_cyclic_degree_twelve_good; beal_cyclic_shape_pad_min;
                  beal_cyclic_shape_n] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CYCLIC_SHAPE_LOCAL_SCALED THEN
    MAP_EVERY EXISTS_TAC
     [`b:bool`; `m - &2 * beal_cyclic_degree_twelve_e2 p`;
      `beal_cyclic_degree_twelve_truncation p m`; `&2 / &3`;
      `beal_cyclic_degree_twelve_coef b`] THEN
    ASM_SMT_TAC[beal_cyclic_shape_depth; BEAL_CYCLIC_DEGREE_TWELVE_VD_HEX;
      BEAL_CYCLIC_DEGREE_TWELVE_WILD_HEX;
      beal_cyclic_degree_twelve_active_gain; beal_cyclic_degree_twelve_coef;
      beal_cyclic_degree_twelve_truncation; BEAL_CYCLIC_SHAPE_VF_LE];
    REWRITE_TAC[beal_cyclic_degree_twelve_cap] THEN ASM_REAL_ARITH_TAC]);;

let beal_cyclic_degree_twelve_inactive_gain = new_definition
 `beal_cyclic_degree_twelve_inactive_gain (p:num) =
        --(beal_cyclic_degree_twelve_fee p) +
        &2 / &3 * beal_cyclic_degree_twelve_e2 p`;;

let BEAL_CYCLIC_DEGREE_TWELVE_COEF = prove
 (`&4 * beal_cyclic_degree_twelve_rate <=
   beal_cyclic_degree_twelve_coef T + beal_cyclic_degree_twelve_coef F`,
  REWRITE_TAC[beal_cyclic_degree_twelve_rate; beal_cyclic_degree_twelve_coef;
              beal_cyclic_degree_twelve_q; beal_cyclic_shape_score;
              beal_cyclic_shape_weight_log] THEN
  BEAL_NUM_TAC);;

let BEAL_CYCLIC_DEGREE_TWELVE_AVG = prove
 (`!p m. &3 <= m
         ==> &4 * (beal_cyclic_degree_twelve_rate * m -
                   beal_cyclic_degree_twelve_fee p) <=
             beal_cyclic_degree_twelve_inactive_gain p +
             beal_cyclic_degree_twelve_active_gain p m T +
             beal_cyclic_degree_twelve_inactive_gain p +
             beal_cyclic_degree_twelve_active_gain p m F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`beal_cyclic_degree_twelve_truncation p m`;
    `&4 * beal_cyclic_degree_twelve_rate`;
    `beal_cyclic_degree_twelve_coef T + beal_cyclic_degree_twelve_coef F`]
   REAL_LE_LMUL) THEN
  ASM_SMT_TAC[BEAL_CYCLIC_DEGREE_TWELVE_COEF; BEAL_CYCLIC_DEGREE_TWELVE_ES;
    beal_cyclic_degree_twelve_active_gain;
    beal_cyclic_degree_twelve_inactive_gain; beal_cyclic_degree_twelve_fee;
    beal_cyclic_shape_vf; BEAL_CYCLIC_DEGREE_TWELVE_VD_HEX;
      beal_cyclic_degree_twelve_truncation;
    beal_cyclic_degree_twelve_rate]);;

let BEAL_CYCLIC_DEGREE_TWELVE_INACTIVE = prove
 (`!p f i u a b.
        beal_pabs p f /\
        beal_cyclic_shape_root beal_cyclic_square i /\
        beal_jexact p f (u + Cx(&1)) a (a - &1) /\
        beal_jexact p f (u - Cx(&1)) b (b - &1) /\
        &1 <= beal_cyclic_degree_twelve_e2 p + abs(a - b) / &3 /\
        min a b = beal_cyclic_degree_twelve_e2 p
        ==> beal_cyclic_degree_twelve_point p f i u (Cx(&1))
              (beal_cyclic_degree_twelve_inactive_gain p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_jexact p f (i * (u + Cx(&1))) a (a - &1)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `i:complex`; `u + Cx(&1)`;
                  `&0`; `a:real`; `&1`] BEAL_JEXACT_MUL_LOSS) THEN
    ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_ROOT_LOSS];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cyclic_degree_twelve_point;
              beal_cyclic_degree_twelve_inactive_gain;
              beal_cyclic_degree_twelve_a; beal_cyclic_degree_twelve_b] THEN
  MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_GOOD_INACTIVE THEN
  ASM_SMT_TAC[BEAL_JEXACT_DIV_LOSS;
    BEAL_JEXACT_PAD_VAL]);;

let BEAL_CYCLIC_DEGREE_TWELVE_PACKET_NEAR = prove
 (`!p f i u m.
        beal_pabs p f /\
        beal_cyclic_shape_root beal_cyclic_square i /\ &3 <= m /\
        beal_jexact p f (u - Cx(&1))
          (m - &2 * beal_cyclic_degree_twelve_e2 p)
          (m - &2 * beal_cyclic_degree_twelve_e2 p - &1) /\
        beal_jexact p f (u + Cx(&1))
          (beal_cyclic_degree_twelve_e2 p)
          (beal_cyclic_degree_twelve_e2 p - &1)
        ==> beal_cyclic_degree_twelve_packet p f i u (Cx(&1)) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_TWELVE_ES) THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cyclic_degree_twelve_packet] THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cyclic_degree_twelve_inactive_gain p`;
    `beal_cyclic_degree_twelve_active_gain p m T`;
    `beal_cyclic_degree_twelve_inactive_gain p`;
    `beal_cyclic_degree_twelve_active_gain p m F`] THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_TWELVE_AVG] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_INACTIVE THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_ACTIVE THEN
    ASM_REWRITE_TAC[beal_cyclic_shape_eps; COMPLEX_MUL_LID];
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_INACTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`m - &2 * beal_cyclic_degree_twelve_e2 p`;
      `beal_cyclic_degree_twelve_e2 p`] THEN
    ASM_SIMP_TAC[BEAL_JEXACT_NEG; COMPLEX_RING
     `--u + Cx(&1) = --(u - Cx(&1)) /\ --u - Cx(&1) = --(u + Cx(&1))`] THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `--(i * u) = (--i) * u:complex` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_ACTIVE THEN
    ASM_REWRITE_TAC[beal_cyclic_shape_eps] THEN CONJ_TAC THENL
     [UNDISCH_TAC `beal_cyclic_shape_root beal_cyclic_square i` THEN
      REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e] THEN
      CONV_TAC COMPLEX_RING;
      CONV_TAC COMPLEX_RING]]);;

let BEAL_CYCLIC_DEGREE_TWELVE_PACKET_SQ = prove
 (`!p f i u m.
        beal_pabs p f /\
        beal_cyclic_shape_root beal_cyclic_square i /\ &3 <= m /\
        beal_jexact p f (u pow 2 - Cx(&1))
          (m - beal_cyclic_degree_twelve_e2 p)
          (m - beal_cyclic_degree_twelve_e2 p - &1)
        ==> beal_cyclic_degree_twelve_packet p f i u (Cx(&1)) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_TWELVE_ES) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `u:complex`;
                `m - beal_cyclic_degree_twelve_e2 p`;
                `beal_cyclic_degree_twelve_e2 p`]
    BEAL_JEXACT_PEEL_SQ_ONE) THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_TWELVE_VAL_TWO;
    REAL_ARITH `m - e - e:real = m - &2 * e`] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_TWELVE_PACKET_NEAR];
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_PACKET_OF_NEG THEN
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_PACKET_NEAR THEN
    ASM_SIMP_TAC[BEAL_JEXACT_NEG; COMPLEX_RING
     `--u + Cx(&1) = --(u - Cx(&1)) /\ --u - Cx(&1) = --(u + Cx(&1))`]]);;

let BEAL_CYCLIC_DEGREE_TWELVE_PACKET_MARKED = prove
 (`!p f i u v m.
        beal_pabs p f /\
        beal_cyclic_shape_root beal_cyclic_square i /\ &3 <= m /\
        beal_jexact p f (u pow 4 - v pow 4) m (m - &1) /\
        beal_jexact p f (v pow 4) (&0) (&0 - &1)
        ==> beal_cyclic_degree_twelve_packet p f i u v m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_TWELVE_ES) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_vexact p f (v pow 4) (&0) /\
    (u pow 4 - v pow 4) IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jexact; beal_vexact];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `i IN ring_carrier algebraic_numbers /\
    v IN ring_carrier algebraic_numbers /\
    u IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_VEXACT_ALG) THEN
    CONJ_TAC THEN MATCH_MP_TAC PBEAL_M3_ALG_OF_POW THEN
    EXISTS_TAC `4` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    SUBGOAL_THEN `(u:complex) pow 4 = (u pow 4 - v pow 4) + v pow 4`
    SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; PBEAL_M3_ALG_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_vexact p f v (&0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_VEXACT_OF_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_PACKET_SCALE THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_jexact p f (((u / v) pow 2) pow 2 - Cx(&1)) m (m - &1)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`;
                  `(u:complex) pow 4 - v pow 4`; `(v:complex) pow 4`;
                  `m:real`; `&0`; `&1`]
      BEAL_JEXACT_DIV_LOSS) THEN
    ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `v:complex`; `&0`]
      BEAL_VEXACT_NE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`u / v:complex`,`w:complex`) THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `(w:complex) pow 2`; `m:real`;
                `beal_cyclic_degree_twelve_e2 p`]
    BEAL_JEXACT_PEEL_SQ_ONE) THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_TWELVE_VAL_TWO] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THENL
   [MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_PACKET_SQ THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_PACKET_OF_ROT THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_PACKET_SQ THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(i * w) pow 2 - Cx(&1) = --(w pow 2 + Cx(&1))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `beal_cyclic_shape_root beal_cyclic_square i` THEN
      REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_JEXACT_NEG THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The unmarked shell.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_DEGREE_TWELVE_LOCAL_ARGS_TAC : tactic =
  MATCH_MP_TAC EQ_IMP THEN
  REPEAT(MK_COMB_TAC THENL [ALL_TAC; REFL_TAC ORELSE ASM_REAL_ARITH_TAC]) THEN
  REFL_TAC;;

let BEAL_CYCLIC_DEGREE_TWELVE_UNMARKED = prove
 (`!p f i u v.
        beal_pabs p f /\
        beal_cyclic_shape_root beal_cyclic_square i /\
        beal_vexact p f (u pow 4 - v pow 4) (&0) /\
        beal_jbound p f u (&0) (-- &2 * beal_cyclic_degree_twelve_e2 p) /\
        beal_jbound p f v (&0) (-- &2 * beal_cyclic_degree_twelve_e2 p)
        ==> beal_cyclic_degree_twelve_point p f i u v
              (--(beal_cyclic_degree_twelve_fee p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_TWELVE_ES) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_TWELVE_VAL_TWO) THEN
  MP_TAC(SPECL [`beal_cyclic_square`; `p:num`; `f:complex->real`;
                `i:complex`] BEAL_CYCLIC_SHAPE_ROOT_JET) THEN
  MP_TAC(SPECL [`beal_cyclic_square`; `p:num`; `f:complex->real`;
                `i:complex`] BEAL_CYCLIC_SHAPE_ROOT_PADIC_UNIT) THEN
  ASM_REWRITE_TAC[BEAL_CYCLIC_DEGREE_TWELVE_VD_SQUARE] THEN
  ABBREV_TAC `e = beal_cyclic_degree_twelve_e2 p` THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_jbound p f (u + v) (&0) (-- &2 * e) /\
    beal_jbound p f (u - v) (&0) (-- &2 * e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JBOUND_ADD; BEAL_JBOUND_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_vbound p f u (&0) /\ beal_vbound p f v (&0) /\
    beal_vbound p f (u + v) (&0) /\ beal_vbound p f (u - v) (&0)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_CYCLIC_DEGREE_SIX_BOUND_JBOUND_VAL]; ALL_TAC] THEN
  (* The three factors of u^4 - v^4 are units. *)
  SUBGOAL_THEN `beal_vexact p f ((u + v) * (u - v)) (&0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `(u + v) * (u - v):complex`;
                  `(u:complex) pow 2 + v pow 2`]
      BEAL_CYCLIC_DEGREE_SIX_UNIT_FACTORS) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `beal_vexact p f (u pow 4 - v pow 4) (&0)` THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING;
      ASM_MESON_TAC[BEAL_VBOUND_MUL; REAL_ADD_LID];
      ASM_SMT_TAC[BEAL_VBOUND_ADD; BEAL_VBOUND_POW]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `u + v:complex`;
                `u - v:complex`] BEAL_CYCLIC_DEGREE_SIX_UNIT_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The jet of (u + v) / (u - v) = 1 + 2 (v / (u - v)). *)
  SUBGOAL_THEN `beal_jbound p f (v / (u - v)) (&0) (-- &2 * e)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `v:complex`; `u - v:complex`;
                  `&0`; `&0`; `-- &2 * e`; `-- &2 * e`] BEAL_JBOUND_DIV) THEN
    ASM_SMT_TAC[BEAL_JBOUND_EXACT];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_jbound p f (Cx(&2)) e (&0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JBOUND_TIGHTEN; BEAL_JBOUND_NATCAST; BEAL_VEXACT_BOUND];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_jexact p f ((u + v) / (u - v)) (&0) (&0 - e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JBOUND_EXACT THEN EXISTS_TAC `&0` THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_MESON_TAC[BEAL_VEXACT_DIV; REAL_SUB_REFL]] THEN
    SUBGOAL_THEN
     `(u + v) / (u - v) = Cx(&1) + Cx(&2) * v / (u - v)`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`p:num`; `f:complex->real`; `u - v:complex`; `&0`]
        BEAL_VEXACT_NE) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `Cx(&1)`;
                  `Cx(&2) * v / (u - v)`; `&0`; `e + &0`; `&0`;
                  `min (e + -- &2 * e) (&0 + &0)`] BEAL_JBOUND_ADD_MIN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_JEXACT_BOUND; BEAL_JEXACT_ONE; BEAL_JBOUND_MUL];
      BEAL_CYCLIC_DEGREE_TWELVE_LOCAL_ARGS_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_jexact p f i (&0) (&0 - e)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_SUB_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cyclic_degree_twelve_point; beal_cyclic_degree_twelve_a;
              beal_cyclic_degree_twelve_b] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `i * (u + v):complex`;
                `u - v:complex`; `&0`; `e:real`; `&0`]
    BEAL_CYCLIC_DEGREE_TWELVE_GOOD_INACTIVE) THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(i * (u + v)) / (u - v) = i * (u + v) / (u - v):complex`
    SUBST1_TAC THENL
     [REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC]; ALL_TAC] THEN
    ASM_MESON_TAC[BEAL_JEXACT_MUL_LOSS; REAL_ADD_LID];
    REAL_ARITH_TAC;
    SUBGOAL_THEN `beal_vexact p f (i * (u + v)) (&0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[BEAL_VEXACT_MUL; REAL_ADD_LID];
      ASM_SIMP_TAC[BEAL_VEXACT_PAD_VAL] THEN REAL_ARITH_TAC]]);;

let BEAL_CYCLIC_DEGREE_TWELVE_PACKET_UNMARKED = prove
 (`!p f i u v.
        beal_pabs p f /\
        beal_cyclic_shape_root beal_cyclic_square i /\
        beal_vexact p f (u pow 4 - v pow 4) (&0) /\
        beal_jbound p f u (&0) (-- &2 * beal_cyclic_degree_twelve_e2 p) /\
        beal_jbound p f v (&0) (-- &2 * beal_cyclic_degree_twelve_e2 p)
        ==> beal_cyclic_degree_twelve_packet p f i u v (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_TWELVE_ES) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_jbound p f (i * u) (&0) (-- &2 * beal_cyclic_degree_twelve_e2 p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JBOUND_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`&0 + &0`;
      `min (&0 + -- &2 * beal_cyclic_degree_twelve_e2 p)
           (&0 + --(beal_cyclic_degree_twelve_e2 p))`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC BEAL_JBOUND_MUL THEN ASM_SMT_TAC[BEAL_JEXACT_BOUND;
      BEAL_CYCLIC_SHAPE_ROOT_JET; BEAL_CYCLIC_DEGREE_TWELVE_VD_SQUARE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(i * u) pow 4 = (u:complex) pow 4 /\ (--u) pow 4 = u pow 4 /\
    (--(i * u)) pow 4 = u pow 4`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `beal_cyclic_shape_root beal_cyclic_square i` THEN
    REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[beal_cyclic_degree_twelve_packet] THEN
  REPEAT(EXISTS_TAC `--(beal_cyclic_degree_twelve_fee p)`) THEN
  ASM_SMT_TAC[BEAL_CYCLIC_DEGREE_TWELVE_UNMARKED; BEAL_JBOUND_NEG]);;
