(* ========================================================================= *)
(* The gradients of the width step: the input and output heights of a        *)
(* length-n convolution, the widening that compensates the angular loss, the *)
(* budgets and the loss function, the total gain of a setup, the parameters  *)
(* of one width step (a run) with its packets (old, large) and tests (base,  *)
(* core, reserve), and the claims beal_width_pricing about a cold price,     *)
(* from which the reduction to the laws beal_width_api of                    *)
(* Beal/beal_width_laws.ml starts.                                           *)
(*                                                                           *)
(*   beal_width_ig n s a, beal_width_og n s H r                              *)
(*                                 the input and the output gradient         *)
(*   beal_width_widen g x          the widening                              *)
(*   beal_width_cap g n H a        the widening of                           *)
(*                                 beal_width_ig n (&2 * H) a + H            *)
(*   beal_width_center n s         the height at middle degree               *)
(*     BEAL_WIDTH_IG_NONNEG, _IG_LB, _IG_HIGH, _CENTER_NONNEG,               *)
(*     _IG_REV, _OG_REV, _OG_ZERO, _IG_ZERO, _CORRECTION_LE, _LEADING_EQ,    *)
(*     BEAL_WIDTH_WIDEN_ZERO, _WIDEN_MONO, _LE_WIDEN, _WIDEN_COMPENSATES,    *)
(*     _LE_CAP, _CAP_NONNEG, BEAL_WIDTH_COEFF_REV                            *)
(*   beal_width_seg g n H h, beal_width_val g n H h,                         *)
(*   beal_width_spent g n H h, beal_width_gain g n H h                       *)
(*                                 the budgets                               *)
(*   beal_width_loss g u           the loss function                         *)
(*     BEAL_WIDTH_SUM_IG, _SPENT_EQ, _GAIN_EQ, _GAIN_LE_SEG                  *)
(*   beal_width_setup_total_gain k P H                                       *)
(*                                 the total gain of a setup                 *)
(*   :beal_width_run               the parameters of one width step: real#   *)
(*                                 (idx->beal_packet_leaf)#(idx->idx->K)#    *)
(*                                 (idx->real)#(idx->beal_packet_slot->num)# *)
(*                                 real, the tuple (H,l,B,h,s,top); validity *)
(*                                 beal_width_run k P A r                    *)
(*   beal_width_run_hh r           the common height H                       *)
(*   beal_width_run_h r            the depths h                              *)
(*   beal_width_run_l r, beal_width_run_b r, beal_width_run_s r,             *)
(*   beal_width_run_top r          the components l, B, s, top               *)
(*     BEAL_WIDTH_RUN_NONNEG, _UNIT, _DEPTH_LE, _TOP_LE                      *)
(*   beal_width_run_old k P r, beal_width_run_large k D P r                  *)
(*                                 the two packets of a run                  *)
(*   beal_width_run_base k P A r, beal_width_run_core k D P A r,             *)
(*   beal_width_run_reserve k D P A r                                        *)
(*                                 the three tests of a run                  *)
(*   beal_width_pricing k c        the claims about the price c              *)
(*     BEAL_WIDTH_PRICING_LAUNCH, _STEP, _RESERVE                            *)
(*                                                                           *)
(* Encoding (see Beal/beal_width_setup.ml, Beal/beal_width_laws.ml).         *)
(* - An index below n is a:num with a < n. The reversal of a < n is          *)
(*   n - 1 - a, and the reversal of r < 2 * n - 1 is 2 * n - 1 - 1 - r       *)
(*   (truncated subtraction). The casts of beal_width_wi and beal_width_wo   *)
(*   to the reals are explicit.                                              *)
(* - The sum in beal_width_spent is the sum over the set                     *)
(*   (:bool) CROSS {a | a < n} of pairs (b,a):bool#num.                      *)
(* - A run is a TUPLE (H,l,B,h,s,top) with the validity predicate            *)
(*   beal_width_run k P A r. The index set A is a set of idx; the first      *)
(*   conjunct of the predicate is FINITE A (a run exists for finite A only), *)
(*   then &0 <= H, the typing of l (leaves of batch length q on A) and of B  *)
(*   (integral on A), that B is a unit, h a <= H on A, the typing of s       *)
(*   (multisets of slots on A), and top <= H. That B is a unit is            *)
(*   ring_unit O (ring_det O A B) with O = ring_of_integers k, and the       *)
(*   matrix is not normalized, as in Beal/beal_width_laws.ml. The parameter  *)
(*   D of the setup is an argument of the operations whose definition uses   *)
(*   it (beal_width_run_large, beal_width_run_core, beal_width_run_reserve). *)
(* - beal_width_run_base, beal_width_run_core, beal_width_run_reserve are    *)
(*   tests on the environments of the packets beal_width_run_old and         *)
(*   beal_width_run_large: sums of tests are beal_wp_test_add, and the last  *)
(*   argument of beal_packet_taps is written out (0 in base and core,        *)
(*   D EXP 2 in reserve).                                                    *)
(* - beal_width_pricing k c is a predicate on ONE price c: the conjunction   *)
(*   of three claims (launch, step, reserve), with one projection per        *)
(*   conjunct, exactly as beal_width_api k c in Beal/beal_width_laws.ml.     *)
(*   The quantifiers over D, the setups, the index sets A and the runs       *)
(*   inside the claims are quantifiers over numbers, tuples and sets of idx  *)
(*   with the validity predicates as hypotheses. The claim reserve is word   *)
(*   for word the conjunct reserve of beal_width_api. The index set of       *)
(*   launch is the set {ixunit} of one code, and the unit matrix is the      *)
(*   term of Beal/beal_width_laws.ml. The predicate does not contain         *)
(*   number_field k: a statement that needs it has it as a hypothesis.       *)
(* - sqrt in beal_width_seg has the argument &2 * &n, nonnegative; in        *)
(*   beal_width_loss the argument u is nonnegative in every statement        *)
(*   (u = &2 * &n in BEAL_WIDTH_GAIN_EQ; positive in BEAL_WIDTH_LOSS_BOUND   *)
(*   of Beal/beal_width_reduction.ml). log in beal_width_setup_total_gain    *)
(*   and in the claim launch of beal_width_pricing is taken at the cardinal  *)
(*   of a residue field, finite and nonempty for a valid setup               *)
(*   (BEAL_WIDTH_RES_FINITE), as in BEAL_WIDTH_LOW_LOG_SUM and               *)
(*   beal_width_setup_static of the files below.                             *)
(* - BEAL_WIDTH_COEFF_REV is stated for a ring r:A ring (beal_segre_coeff of *)
(*   Beal/beal_segre_coefficients.ml); it needs no typing of x (both sides   *)
(*   are the same reindexed sum).                                            *)
(* Lemmas: BEAL_WIDTH_SUM_WI (the sum of the input weights, for              *)
(* BEAL_WIDTH_SUM_IG); BEAL_WIDTH_RUN_CLAUSES, _TUPLE (the components and    *)
(* the validity of an explicit tuple), BEAL_WIDTH_RUN_FINITE, _L, _B, _S     *)
(* (A is finite; the typing of the components); BEAL_WIDTH_RUN_OLD_CLAUSES,  *)
(* _LARGE_CLAUSES (the components of the two packets), BEAL_WIDTH_RUN_OLD,   *)
(* _LARGE (they are packets on A), BEAL_WIDTH_RUN_BASE, _CORE, _RESERVE      *)
(* (they are tests on the environments).                                     *)
(* Inputs: Beal/beal_width_algebra.ml (beal_width_wi, beal_width_wo,         *)
(* beal_width_setup_n; with it Beal/beal_width_setup.ml: the setup, its      *)
(* packets and the expansion of a leaf; Beal/beal_width_laws.ml:             *)
(* :beal_width_cost; Beal/beal_packet.ml: markers and taps;                  *)
(* Beal/beal_segre_coefficients.ml: beal_segre_coeff; Beal/beal_angle.ml).   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 66 of the 67 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_algebra.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The gradients.                                                            *)
(* ------------------------------------------------------------------------- *)

(* The input gradient *)
let beal_width_ig = new_definition
 `beal_width_ig (n:num) (s:real) (a:num) = &2 * s * &(beal_width_wi n a)`;;

(* The output gradient *)
let beal_width_og = new_definition
 `beal_width_og (n:num) (s:real) (H:real) (r:num) =
    &2 * s * &(beal_width_wo n r) + H`;;

let beal_width_widen = new_definition
 `beal_width_widen (g:beal_angle) (x:real) =
    (&1 + &2 * beal_angle_eta g) * x`;;

let beal_width_cap = new_definition
 `beal_width_cap (g:beal_angle) (n:num) (H:real) (a:num) =
    beal_width_widen g (beal_width_ig n (&2 * H) a + H)`;;

(* The height at middle degree *)
let beal_width_center = new_definition
 `beal_width_center (n:num) (s:real) = &2 * s * &n`;;

let BEAL_WIDTH_IG_NONNEG = prove
 (`!(n:num) s (a:num). &0 <= s ==> &0 <= beal_width_ig n s a`,
  ASM_SMT_TAC[beal_width_ig; REAL_LE_MUL]);;

let BEAL_WIDTH_IG_LB = prove
 (`!(n:num) s (a:num).
        &0 <= s /\ a < n ==> &2 * s <= beal_width_ig n s a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_ig; beal_width_wi] THEN
  SUBGOAL_THEN `&1 <= &(2 * n - 1 - 2 * a)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`&(2 * n - 1 - 2 * a)`,`w:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= s * (w - &1) ==> &2 * s <= &2 * s * w`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

let BEAL_WIDTH_IG_HIGH = prove
 (`!(n:num) s (a:num). n <= a ==> beal_width_ig n s a = &0`,
  ASM_SMT_TAC[beal_width_ig; beal_width_wi]);;

let BEAL_WIDTH_CENTER_NONNEG = prove
 (`!(n:num) s. &0 <= s ==> &0 <= beal_width_center n s`,
  ASM_SMT_TAC[beal_width_center; REAL_LE_MUL]);;

(* The reversal of a < n is n - 1 - a *)
let BEAL_WIDTH_IG_REV = prove
 (`!(n:num) s (a:num).
        a < n
        ==> beal_width_ig n s a + beal_width_ig n s (n - 1 - a) =
            &2 * beal_width_center n s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_width_ig; beal_width_wi; beal_width_center] THEN
  SUBGOAL_THEN
   `&(2 * n - 1 - 2 * a) + &(2 * n - 1 - 2 * (n - 1 - a)) = &2 * &n`
  MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
    ASM_ARITH_TAC;
    CONV_TAC REAL_RING]);;

(* The reversal of r < 2 * n - 1 is 2 * n - 1 - 1 - r *)
let BEAL_WIDTH_OG_REV = prove
 (`!(n:num) s H (r:num).
        r < 2 * n - 1
        ==> beal_width_og n s H r + beal_width_og n s H (2 * n - 1 - 1 - r) =
            &2 * (beal_width_center n s + H)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_width_og; beal_width_wo; beal_width_center] THEN
  SUBGOAL_THEN
   `&(2 * n - 1 - r) + &(2 * n - 1 - (2 * n - 1 - 1 - r)) = &2 * &n`
  MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
    ASM_ARITH_TAC;
    CONV_TAC REAL_RING]);;

let BEAL_WIDTH_OG_ZERO = prove
 (`!(n:num) H (r:num). beal_width_og n (&0) H r = H`,
  REWRITE_TAC[beal_width_og] THEN REAL_ARITH_TAC);;

let BEAL_WIDTH_IG_ZERO = prove
 (`!(n:num) (a:num). beal_width_ig n (&0) a = &0`,
  REWRITE_TAC[beal_width_ig] THEN REAL_ARITH_TAC);;

(* Correction terms at scale s >= H are covered by the input gradients *)
let BEAL_WIDTH_CORRECTION_LE = prove
 (`!(n:num) s H (a:num) (b:num) (r:num).
        &0 <= s /\ H <= s /\
        2 * beal_width_wo n r < beal_width_wi n a + beal_width_wi n b
        ==> &2 * beal_width_og n s H r <=
            beal_width_ig n s a + beal_width_ig n s b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_og; beal_width_ig] THEN
  SUBGOAL_THEN
   `&2 * &(beal_width_wo n r) + &1 <=
    &(beal_width_wi n a) + &(beal_width_wi n b)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`&(beal_width_wo n r)`,`wr:real`; `&(beal_width_wi n a)`,`wa:real`;
    `&(beal_width_wi n b)`,`wb:real`] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `H <= s /\ &0 <= s * (wa + wb - (&2 * wr + &1))
    ==> &2 * (&2 * s * wr + H) <= &2 * s * wa + &2 * s * wb`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

(* If the input gradients are bumped up by H, they cover the output height   *)
(* also on the leading terms                                                 *)
let BEAL_WIDTH_LEADING_EQ = prove
 (`!(n:num) s H (a:num) (b:num).
        a < n /\ b < n
        ==> &2 * beal_width_og n s H (a + b) =
            (beal_width_ig n s a + H) + (beal_width_ig n s b + H)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_width_og; beal_width_ig; beal_width_wi; beal_width_wo] THEN
  SUBGOAL_THEN
   `&(2 * n - 1 - 2 * a) + &(2 * n - 1 - 2 * b) =
    &2 * &(2 * n - 1 - (a + b))`
  MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
    ASM_ARITH_TAC;
    CONV_TAC REAL_RING]);;

let BEAL_WIDTH_WIDEN_ZERO = prove
 (`!g. beal_width_widen g (&0) = &0`,
  REWRITE_TAC[beal_width_widen; REAL_MUL_RZERO]);;

let BEAL_WIDTH_WIDEN_MONO = prove
 (`!g x y. x <= y ==> beal_width_widen g x <= beal_width_widen g y`,
  ASM_SMT_TAC[beal_width_widen; REAL_LE_LMUL; BEAL_ANGLE_POS]);;

let BEAL_WIDTH_LE_WIDEN = prove
 (`!g s. &0 <= s ==> s <= beal_width_widen g s`,
  ASM_SMT_TAC[beal_width_widen; REAL_LE_MUL; BEAL_ANGLE_POS]);;

(* Widening compensates for the angular loss *)
let BEAL_WIDTH_WIDEN_COMPENSATES = prove
 (`!g s. &0 <= s
         ==> s <= (&1 - beal_angle_eta g) * beal_width_widen g s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_widen] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (e * (&1 - &2 * e)) * s
    ==> s <= (&1 - e) * (&1 + &2 * e) * s`) THEN
  ASM_SMT_TAC[REAL_LE_MUL; BEAL_ANGLE_POS; BEAL_ANGLE_SMALL]);;

let BEAL_WIDTH_LE_CAP = prove
 (`!g (n:num) H (a:num).
        &0 <= H
        ==> beal_width_widen g (beal_width_ig n (&2 * H) a) <=
            beal_width_cap g n H a`,
  ASM_SMT_TAC[beal_width_cap; BEAL_WIDTH_WIDEN_MONO]);;

let BEAL_WIDTH_CAP_NONNEG = prove
 (`!g (n:num) H (a:num). &0 <= H ==> &0 <= beal_width_cap g n H a`,
  ASM_SMT_TAC[BEAL_WIDTH_LE_CAP; BEAL_WIDTH_IG_NONNEG;
    BEAL_WIDTH_LE_WIDEN]);;

(* Reverse both input strings to reverse the convolution output (the         *)
(* reversals are n - 1 - SND v and 2 * n - 1 - 1 - j)                        *)
let BEAL_WIDTH_COEFF_REV = prove
 (`!(r:A ring) (n:num) (x:bool#num->A) (j:num).
        j < 2 * n - 1
        ==> beal_segre_coeff r n (\v. x (FST v,n - 1 - SND v)) j =
            beal_segre_coeff r n x (2 * n - 1 - 1 - j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_segre_coeff] THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\i:num. n - 1 - i` THEN EXISTS_TAC `\i:num. n - 1 - i` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\i:num. n - 1 - i` THEN EXISTS_TAC `\i:num. n - 1 - i` THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Budgets.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* The pure output bound of Segre, length n and field log-cardinality h *)
let beal_width_seg = new_definition
 `beal_width_seg (g:beal_angle) (n:num) (H:real) (h:real) =
    H * beal_angle_omega g * h *
    (&2 * &n * (&1 - &10 * beal_angle_eta g) - sqrt(&2 * &n))`;;

(* The value expected at the input and output gradient, by reversal          *)
(* interpolation and translating a pure Segre tap                            *)
let beal_width_val = new_definition
 `beal_width_val (g:beal_angle) (n:num) (H:real) (h:real) =
    beal_width_seg g n H h +
    beal_width_center n H * beal_angle_omega g * (&2 * &n * h)`;;

(* The budget for the input taps at the right endpoint (the sum over the     *)
(* pairs (b,a):bool#num with a < n)                                          *)
let beal_width_spent = new_definition
 `beal_width_spent (g:beal_angle) (n:num) (H:real) (h:real) =
    sum ((:bool) CROSS {a | a < n})
        (\v:bool#num. beal_width_cap g n H (SND v) * beal_angle_omega g * h)`;;

(* The gain after interpolation, per prime in the low digits *)
let beal_width_gain = new_definition
 `beal_width_gain (g:beal_angle) (n:num) (H:real) (h:real) =
    &2 * beal_width_val g n H h - beal_width_spent g n H h`;;

(* The sum of the first input weights (for BEAL_WIDTH_SUM_IG) *)
let BEAL_WIDTH_SUM_WI = prove
 (`!(n:num) (m:num).
        m <= n
        ==> sum {a | a < m} (\a. &(beal_width_wi n a)) =
            &m * (&2 * &n - &m)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[SUM_CLAUSES_NUMSEG_LT;
    beal_width_wi]);;

let BEAL_WIDTH_SUM_IG = prove
 (`!(n:num) s.
        sum {a | a < n} (\a. beal_width_ig n s a) =
        &n * beal_width_center n s`,
  REPEAT GEN_TAC THEN SIMP_TAC[beal_width_ig; beal_width_center; SUM_LMUL;
    BEAL_WIDTH_SUM_WI; LE_REFL] THEN REAL_ARITH_TAC);;

let BEAL_WIDTH_SPENT_EQ = prove
 (`!g (n:num) H h.
        beal_width_spent g n H h =
        &2 * &n * H * (&4 * &n + &1) * (&1 + &2 * beal_angle_eta g) *
        beal_angle_omega g * h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_width_spent] THEN
  MP_TAC(ISPECL
   [`(:bool)`; `\b:bool. {a:num | a < n}`;
    `\(b:bool) (a:num).
        beal_width_cap g n H a * beal_angle_omega g * h`]
   SUM_SUM_PRODUCT) THEN
  REWRITE_TAC[FINITE_BOOL; FINITE_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `sum {i,j | i IN (:bool) /\ j IN {a:num | a < n}}
        (\(i,j). beal_width_cap g n H j * beal_angle_omega g * h) =
    sum ((:bool) CROSS {a | a < n})
        (\v:bool#num. beal_width_cap g n H (SND v) * beal_angle_omega g * h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CROSS] THEN MATCH_MP_TAC SUM_EQ THEN
    ASM_SMT_TAC[FORALL_PAIR_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SIMP_TAC[SUM_CONST; FINITE_BOOL; CARD_BOOL; SUM_RMUL; beal_width_cap;
    beal_width_widen; SUM_LMUL; SUM_ADD; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
    BEAL_WIDTH_SUM_IG; beal_width_center] THEN REAL_ARITH_TAC);;

(* The two losses, square-root and angular *)
let beal_width_loss = new_definition
 `beal_width_loss (g:beal_angle) (u:real) =
    (&22 * beal_angle_eta g + &4 * (beal_angle_eta g * u)) * u +
    &2 * sqrt u`;;

let BEAL_WIDTH_GAIN_EQ = prove
 (`!g (n:num) H h.
        beal_width_gain g n H h =
        beal_angle_omega g * h *
        (&2 * &n * H - H * beal_width_loss g (&2 * &n))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_width_gain; beal_width_val; beal_width_seg;
              beal_width_center; BEAL_WIDTH_SPENT_EQ; beal_width_loss] THEN
  CONV_TAC REAL_RING);;

let BEAL_WIDTH_GAIN_LE_SEG = prove
 (`!g (n:num) H h.
        &0 <= H /\ &0 <= h
        ==> beal_width_gain g n H h <= beal_width_seg g n H h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_WIDTH_GAIN_EQ; beal_width_seg; beal_width_loss] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (om * h * H) *
          (&24 * e * n + &16 * e * n * n + s)
    ==> om * h * (&2 * n * H -
                  H * ((&22 * e + &4 * (e * &2 * n)) * &2 * n + &2 * s)) <=
        H * om * h * (&2 * n * (&1 - &10 * e) - s)`) THEN
  ASM_SMT_TAC[REAL_LE_MUL; BEAL_ANGLE_OMEGA_POS; BEAL_ANGLE_POS; SQRT_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Price target.                                                             *)
(* ------------------------------------------------------------------------- *)

let beal_width_setup_total_gain = new_definition
 `beal_width_setup_total_gain (k:K ring) (P:beal_width_setup) (H:real) =
    sum (beal_width_low_iota (beal_width_setup_l P))
        (\i. beal_width_gain (beal_width_setup_angle P)
               (beal_width_setup_n P i) H
               (log(&(CARD(ring_carrier
                        (beal_width_res k
                           (beal_width_low_v (beal_width_setup_l P) i)))))))`;;

(* A run: the parameters for the width step, the tuple (H,l,B,h,s,top) *)
new_type_abbrev("beal_width_run",
 `:real#(idx->beal_packet_leaf)#(idx->idx->K)#(idx->real)#
   (idx->beal_packet_slot->num)#real`);;

(* The common height *)
let beal_width_run_hh = new_definition
 `beal_width_run_hh (r:beal_width_run) = FST r`;;

let beal_width_run_l = new_definition
 `beal_width_run_l (r:beal_width_run) = FST(SND r)`;;

let beal_width_run_b = new_definition
 `beal_width_run_b (r:beal_width_run) = FST(SND(SND r))`;;

(* The depths *)
let beal_width_run_h = new_definition
 `beal_width_run_h (r:beal_width_run) = FST(SND(SND(SND r)))`;;

let beal_width_run_s = new_definition
 `beal_width_run_s (r:beal_width_run) = FST(SND(SND(SND(SND r))))`;;

let beal_width_run_top = new_definition
 `beal_width_run_top (r:beal_width_run) = SND(SND(SND(SND(SND r))))`;;

(* The validity of a run r for the setup P on the index set A. The           *)
(* conjuncts: A is finite; H is not negative; the typing of l and B; B is a  *)
(* unit; the depths are at most H; the typing of s; top is at most H.        *)
let beal_width_run = new_definition
 `beal_width_run (k:K ring) (P:beal_width_setup) (A:idx->bool)
                 (r:beal_width_run) <=>
    FINITE A /\
    &0 <= beal_width_run_hh r /\
    (!a. a IN A
         ==> beal_packet_is_leaf k (beal_width_setup_q P)
                                   (beal_width_run_l r a)) /\
    (!a a'. a IN A /\ a' IN A
            ==> beal_width_run_b r a a' IN
                ring_carrier (ring_of_integers k)) /\
    ring_unit (ring_of_integers k)
              (ring_det (ring_of_integers k) A (beal_width_run_b r)) /\
    (!a. a IN A ==> beal_width_run_h r a <= beal_width_run_hh r) /\
    (!a. a IN A ==> beal_packet_slots k (beal_width_run_s r a)) /\
    beal_width_run_top r <= beal_width_run_hh r`;;

(* The components of an explicit run *)
let BEAL_WIDTH_RUN_CLAUSES = prove
 (`!(H:real) (l:idx->beal_packet_leaf) (B:idx->idx->K) (h:idx->real)
    (ss:idx->beal_packet_slot->num) (top:real).
        beal_width_run_hh (H,l,B,h,ss,top) = H /\
        beal_width_run_l (H,l,B,h,ss,top) = l /\
        beal_width_run_b (H,l,B,h,ss,top) = B /\
        beal_width_run_h (H,l,B,h,ss,top) = h /\
        beal_width_run_s (H,l,B,h,ss,top) = ss /\
        beal_width_run_top (H,l,B,h,ss,top) = top`,
  REWRITE_TAC[beal_width_run_hh; beal_width_run_l; beal_width_run_b;
              beal_width_run_h; beal_width_run_s; beal_width_run_top]);;

(* The validity of an explicit run *)
let BEAL_WIDTH_RUN_TUPLE = prove
 (`!(k:K ring) P A H l B h ss top.
        beal_width_run k P A (H,l,B,h,ss,top) <=>
        FINITE A /\ &0 <= H /\
        (!a. a IN A ==> beal_packet_is_leaf k (beal_width_setup_q P) (l a)) /\
        (!a a'. a IN A /\ a' IN A
                ==> B a a' IN ring_carrier (ring_of_integers k)) /\
        ring_unit (ring_of_integers k) (ring_det (ring_of_integers k) A B) /\
        (!a. a IN A ==> h a <= H) /\
        (!a. a IN A ==> beal_packet_slots k (ss a)) /\
        top <= H`,
  REWRITE_TAC[beal_width_run; BEAL_WIDTH_RUN_CLAUSES]);;

(* The index set of a run is finite *)
let BEAL_WIDTH_RUN_FINITE = prove
 (`!(k:K ring) P A r. beal_width_run k P A r ==> FINITE A`,
  SIMP_TAC[beal_width_run]);;

let BEAL_WIDTH_RUN_NONNEG = prove
 (`!(k:K ring) P A r. beal_width_run k P A r ==> &0 <= beal_width_run_hh r`,
  SIMP_TAC[beal_width_run]);;

(* The typing of the component l *)
let BEAL_WIDTH_RUN_L = prove
 (`!(k:K ring) P A r a.
        beal_width_run k P A r /\ a IN A
        ==> beal_packet_is_leaf k (beal_width_setup_q P)
                                  (beal_width_run_l r a)`,
  SIMP_TAC[beal_width_run]);;

(* The typing of the component B *)
let BEAL_WIDTH_RUN_B = prove
 (`!(k:K ring) P A r a a'.
        beal_width_run k P A r /\ a IN A /\ a' IN A
        ==> beal_width_run_b r a a' IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_width_run]);;

let BEAL_WIDTH_RUN_UNIT = prove
 (`!(k:K ring) P A r.
        beal_width_run k P A r
        ==> ring_unit (ring_of_integers k)
                      (ring_det (ring_of_integers k) A (beal_width_run_b r))`,
  SIMP_TAC[beal_width_run]);;

let BEAL_WIDTH_RUN_DEPTH_LE = prove
 (`!(k:K ring) P A r a.
        beal_width_run k P A r /\ a IN A
        ==> beal_width_run_h r a <= beal_width_run_hh r`,
  SIMP_TAC[beal_width_run]);;

(* The typing of the component s *)
let BEAL_WIDTH_RUN_S = prove
 (`!(k:K ring) P A r a.
        beal_width_run k P A r /\ a IN A
        ==> beal_packet_slots k (beal_width_run_s r a)`,
  SIMP_TAC[beal_width_run]);;

let BEAL_WIDTH_RUN_TOP_LE = prove
 (`!(k:K ring) P A r.
        beal_width_run k P A r
        ==> beal_width_run_top r <= beal_width_run_hh r`,
  SIMP_TAC[beal_width_run]);;

(* ------------------------------------------------------------------------- *)
(* The two packets and the three tests of a run.                             *)
(* ------------------------------------------------------------------------- *)

let beal_width_run_old = new_definition
 `beal_width_run_old (k:K ring) (P:beal_width_setup) (r:beal_width_run) =
    beal_width_setup_packet k P (beal_width_run_l r)`;;

let beal_width_run_large = new_definition
 `beal_width_run_large (k:K ring) (D:num) (P:beal_width_setup)
                       (r:beal_width_run) =
    beal_width_setup_packet k P
      (\a. beal_width_setup_expand k D P (beal_width_run_l r a))`;;

let beal_width_run_base = new_definition
 `beal_width_run_base (k:K ring) (P:beal_width_setup) (A:idx->bool)
                      (r:beal_width_run) =
    beal_wp_test_add
      (beal_packet_markers k (beal_width_setup_q P) A
         (beal_width_run_old k P r) (beal_width_run_s r)
         (beal_width_run_top r))
      (beal_packet_taps k (beal_width_setup_q P) A
         (beal_width_run_old k P r) (beal_width_run_b r)
         (beal_width_run_h r) 0)`;;

let beal_width_run_core = new_definition
 `beal_width_run_core (k:K ring) (D:num) (P:beal_width_setup)
                      (A:idx->bool) (r:beal_width_run) =
    beal_wp_test_add
      (beal_packet_markers k (beal_width_setup_q P) A
         (beal_width_run_large k D P r) (beal_width_run_s r)
         (beal_width_run_top r))
      (beal_packet_taps k (beal_width_setup_q P) A
         (beal_width_run_large k D P r) (beal_width_run_b r)
         (beal_width_run_h r) 0)`;;

let beal_width_run_reserve = new_definition
 `beal_width_run_reserve (k:K ring) (D:num) (P:beal_width_setup)
                         (A:idx->bool) (r:beal_width_run) =
    beal_packet_taps k (beal_width_setup_q P) A
      (beal_width_run_large k D P r) (beal_width_run_b r)
      (\a. beal_width_run_hh r) (D EXP 2)`;;

(* The components of the packet old *)
let BEAL_WIDTH_RUN_OLD_CLAUSES = prove
 (`!(k:K ring) P r.
        beal_packet_angle (beal_width_run_old k P r) =
        beal_width_setup_angle P /\
        beal_packet_stage (beal_width_run_old k P r) =
        beal_width_setup_stage k P /\
        beal_packet_leaf (beal_width_run_old k P r) = beal_width_run_l r`,
  REWRITE_TAC[beal_width_run_old; beal_width_setup_packet;
              BEAL_PACKET_CLAUSES]);;

(* The components of the packet large *)
let BEAL_WIDTH_RUN_LARGE_CLAUSES = prove
 (`!(k:K ring) D P r.
        beal_packet_angle (beal_width_run_large k D P r) =
        beal_width_setup_angle P /\
        beal_packet_stage (beal_width_run_large k D P r) =
        beal_width_setup_stage k P /\
        (!a. beal_packet_leaf (beal_width_run_large k D P r) a =
             beal_width_setup_expand k D P (beal_width_run_l r a))`,
  REWRITE_TAC[beal_width_run_large; beal_width_setup_packet;
              BEAL_PACKET_CLAUSES]);;

(* beal_width_run_old is a packet on A *)
let BEAL_WIDTH_RUN_OLD = prove
 (`!(k:K ring) D P A r.
        number_field k /\ beal_width_setup k D P /\ beal_width_run k P A r
        ==> beal_packet k (beal_width_setup_q P) A (beal_width_run_old k P r)`,
  ASM_SIMP_TAC[beal_width_run_old; BEAL_WIDTH_SETUP_PACKET; BEAL_WIDTH_RUN_L]);;

(* beal_width_run_large is a packet on A *)
let BEAL_WIDTH_RUN_LARGE = prove
 (`!(k:K ring) D P A r.
        number_field k /\ beal_width_setup k D P /\ beal_width_run k P A r
        ==> beal_packet k (beal_width_setup_q P) A
                        (beal_width_run_large k D P r)`,
  ASM_SIMP_TAC[beal_width_run_large; BEAL_WIDTH_SETUP_PACKET;
    BEAL_WIDTH_SETUP_EXPAND; BEAL_WIDTH_RUN_L]);;

(* beal_width_run_base: a test on the environment of old, for all arguments *)
let BEAL_WIDTH_RUN_BASE = prove
 (`!(k:K ring) P A r.
        beal_wp_test k (beal_packet_env A (beal_width_run_old k P r))
                     (beal_width_run_base k P A r)`,
  ASM_SMT_TAC[beal_width_run_base; BEAL_WP_TEST_ADD; BEAL_PACKET_MARKERS;
    BEAL_PACKET_TAPS]);;

(* beal_width_run_core: a test on the environment of large *)
let BEAL_WIDTH_RUN_CORE = prove
 (`!(k:K ring) D P A r.
        beal_wp_test k (beal_packet_env A (beal_width_run_large k D P r))
                     (beal_width_run_core k D P A r)`,
  ASM_SMT_TAC[beal_width_run_core; BEAL_WP_TEST_ADD; BEAL_PACKET_MARKERS;
    BEAL_PACKET_TAPS]);;

(* beal_width_run_reserve: a test on the environment of large *)
let BEAL_WIDTH_RUN_RESERVE = prove
 (`!(k:K ring) D P A r.
        beal_wp_test k (beal_packet_env A (beal_width_run_large k D P r))
                     (beal_width_run_reserve k D P A r)`,
  REWRITE_TAC[beal_width_run_reserve; BEAL_PACKET_TAPS]);;

(* ------------------------------------------------------------------------- *)
(* The pricing: claims about the genuine cold budgets; the remaining         *)
(* reduction to beal_width_api is elementary (a predicate on one price c:    *)
(* the conjunction of launch, step, reserve).                                *)
(* ------------------------------------------------------------------------- *)

let beal_width_pricing = new_definition
 `beal_width_pricing (k:K ring) (c:beal_width_cost) <=>
    (!D P t.
        beal_width_setup k D P /\ &0 <= t
        ==> beal_width_seg (beal_width_setup_angle P)
              (beal_width_shape_d (beal_width_setup_s P)) t
              (log(&(CARD(ring_carrier
                       (beal_width_res k (beal_width_setup_aux P)))))) <=
            c (beal_packet_env {ixunit}
                 (beal_width_setup_packet k P
                    (\a. beal_width_shape_leaf k (beal_width_setup_aux P)
                                               (beal_width_setup_s P))))
              (beal_packet_taps k (beal_width_setup_q P) {ixunit}
                 (beal_width_setup_packet k P
                    (\a. beal_width_shape_leaf k (beal_width_setup_aux P)
                                               (beal_width_setup_s P)))
                 (\a a'. if a = a' then ring_1 (ring_of_integers k)
                         else ring_0 (ring_of_integers k))
                 (\a. t) 0)) /\
    (!D P A r.
        beal_width_setup k D P /\ beal_width_run k P A r
        ==> c (beal_packet_env A (beal_width_run_old k P r))
              (beal_width_run_base k P A r) +
            &(CARD A) * beal_width_setup_total_gain k P (beal_width_run_hh r) <=
            c (beal_packet_env A (beal_width_run_large k D P r))
              (beal_wp_test_add (beal_width_run_core k D P A r)
                                (beal_width_run_reserve k D P A r))) /\
    (!q A P base B h H m.
        FINITE A /\ beal_packet k q A P /\
        beal_wp_test k (beal_packet_env A P) base /\
        (!a a'. a IN A /\ a' IN A
                ==> B a a' IN ring_carrier (ring_of_integers k)) /\
        (!a. a IN A ==> h a <= H) /\ ~(m = 0)
        ==> c (beal_packet_env A P)
              (beal_wp_test_add
                 (beal_wp_test_add base (beal_packet_taps k q A P B h 0))
                 (beal_packet_taps k q A P B (\a. H) m)) <=
            c (beal_packet_env A P)
              (beal_wp_test_add base (beal_packet_taps k q A P B h 0)) +
            beal_angle_omega (beal_packet_angle P) * &q *
            sum A (\a. (H - h a) *
                       (&(extension_degree (subfield_generated k {},k) I) *
                        log (&m))))`;;

let BEAL_WIDTH_PRICING_LAUNCH = prove
 (`!(k:K ring) c.
        beal_width_pricing k c
        ==> !D P t.
               beal_width_setup k D P /\ &0 <= t
               ==> beal_width_seg (beal_width_setup_angle P)
                     (beal_width_shape_d (beal_width_setup_s P)) t
                     (log(&(CARD(ring_carrier
                              (beal_width_res k
                                 (beal_width_setup_aux P)))))) <=
                   c (beal_packet_env {ixunit}
                        (beal_width_setup_packet k P
                           (\a. beal_width_shape_leaf k
                                  (beal_width_setup_aux P)
                                  (beal_width_setup_s P))))
                     (beal_packet_taps k (beal_width_setup_q P) {ixunit}
                        (beal_width_setup_packet k P
                           (\a. beal_width_shape_leaf k
                                  (beal_width_setup_aux P)
                                  (beal_width_setup_s P)))
                        (\a a'. if a = a' then ring_1 (ring_of_integers k)
                                else ring_0 (ring_of_integers k))
                        (\a. t) 0)`,
  ASM_SMT_TAC[beal_width_pricing]);;

let BEAL_WIDTH_PRICING_STEP = prove
 (`!(k:K ring) c.
        beal_width_pricing k c
        ==> !D P A r.
               beal_width_setup k D P /\ beal_width_run k P A r
               ==> c (beal_packet_env A (beal_width_run_old k P r))
                     (beal_width_run_base k P A r) +
                   &(CARD A) *
                   beal_width_setup_total_gain k P (beal_width_run_hh r) <=
                   c (beal_packet_env A (beal_width_run_large k D P r))
                     (beal_wp_test_add (beal_width_run_core k D P A r)
                                       (beal_width_run_reserve k D P A r))`,
  ASM_SMT_TAC[beal_width_pricing]);;

let BEAL_WIDTH_PRICING_RESERVE = prove
 (`!(k:K ring) c.
        beal_width_pricing k c
        ==> !q A P base B h H m.
               FINITE A /\ beal_packet k q A P /\
               beal_wp_test k (beal_packet_env A P) base /\
               (!a a'. a IN A /\ a' IN A
                       ==> B a a' IN ring_carrier (ring_of_integers k)) /\
               (!a. a IN A ==> h a <= H) /\ ~(m = 0)
               ==> c (beal_packet_env A P)
                     (beal_wp_test_add
                        (beal_wp_test_add base (beal_packet_taps k q A P B h 0))
                        (beal_packet_taps k q A P B (\a. H) m)) <=
                   c (beal_packet_env A P)
                     (beal_wp_test_add base (beal_packet_taps k q A P B h 0)) +
                   beal_angle_omega (beal_packet_angle P) * &q *
                   sum A (\a. (H - h a) *
                              (&(extension_degree (subfield_generated k {},k) I) *
                               log (&m)))`,
  ASM_SMT_TAC[beal_width_pricing]);;

type_invention_error := false;;
