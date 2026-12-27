(* ========================================================================= *)
(* The laws of the tests of a packet: markers are pure, taps are taps, the   *)
(* additivity of markers in the slots, scaling of markers; the two           *)
(* lemmas on expectations (evaluation at one coordinate of a product, Jensen *)
(* for the logarithm) and with them the size term of a marker window and the *)
(* bound of the fee of a marker for a shaped leaf; the length of the leaf    *)
(* band of an angle.                                                         *)
(*                                                                           *)
(* The theorems (the file has no definition; the vocabulary is that of       *)
(* Beal/beal_packet.ml):                                                     *)
(*   BEAL_PACKET_EXPECT_PI_EVAL, BEAL_PACKET_EXPECT_LOG_LE                   *)
(*                                   the two lemmas on expectations          *)
(*   BEAL_PACKET_EXPECT_LOG_SUM_LE   the second for the halved logarithms of *)
(*                                   1 + t i, i < q (the fee of a marker)    *)
(*   BEAL_ANGLE_LEAF_SCALE, _LEAF_LEN_GE, _LEAF_LEN_LE                       *)
(*                                   the leaf band of an angle               *)
(*   BEAL_PACKET_LEAF_WIDTH_NONNEG   the width of a leaf                     *)
(*   BEAL_PACKET_MARKER_PURE, _MARKERS_PURE                                  *)
(*                                   markers are pure                        *)
(*   BEAL_PACKET_TAP_TAPS, _TAPS_TAPS                                        *)
(*                                   taps are taps                           *)
(*   BEAL_PACKET_MARKERS_ADD, _MARKERS_ZERO                                  *)
(*                                   the additivity of markers in the slots  *)
(*   BEAL_PACKET_SCALE_MARKER, _SCALE_MARKERS                                *)
(*                                   scaling (beal_wp_test_scale)            *)
(*   BEAL_PACKET_EXPECT_SIG, BEAL_PACKET_SLOT_EMBEDDINGS,                    *)
(*   BEAL_PACKET_MARKER_WIN_RMS      the size term of a marker window        *)
(*   BEAL_PACKET_FEE_MARKER_LE       the bound of the fee of a marker for a  *)
(*                                   shaped leaf                             *)
(*                                                                           *)
(* Encoding (that of Beal/beal_packet.ml).                                   *)
(* - An expectation over a finite set s is sum s f / &(CARD s), as in        *)
(*   beal_wp_win_rms and beal_packet_leaf_shaped: over a set of any type I   *)
(*   (BEAL_PACKET_EXPECT_LOG_LE), over a product ixpi J X of finite nonempty *)
(*   sets of idx, the coordinate i of x being ixapp J x i                    *)
(*   (BEAL_PACKET_EXPECT_PI_EVAL; ixpi is polymorphic in the type of J, so   *)
(*   the lemma serves both products of beal_packet_assign, over A and over   *)
(*   ixnums 2), over beal_packet_assign A P, over the alphabet of a leaf,    *)
(*   over complex_embeddings k.                                              *)
(* - Families of multisets of slots are ss, tt:idx->beal_packet_slot->num;   *)
(*   their sum is \a z. ss a z + tt a z and the zero family is \a z. 0; the  *)
(*   sum of two tests is beal_wp_test_add and the zero test is               *)
(*   beal_wp_test_zero.                                                      *)
(* - The fee of a test on the environment of P is                            *)
(*   beal_wp_test_fee k (beal_packet_env A P).                               *)
(* - The typing is explicit: FINITE A, beal_packet k q A P, a IN A,          *)
(*   beal_packet_slot k s (for a family: !a. a IN A ==>                      *)
(*   beal_packet_slots k (ss a)), i < q, number_field k. These are the       *)
(*   hypotheses under which the sums of tests of Beal/beal_packet.ml are     *)
(*   sums of valid tests (BEAL_PACKET_MARKER_WIN, BEAL_PACKET_ROW_TAP).      *)
(* - Typing hypotheses are absent where the statement is proved without      *)
(*   them: BEAL_PACKET_TAP_TAPS, _TAPS_TAPS have FINITE A only (no validity  *)
(*   of P, u, B: the rows are integral for all arguments); _MARKERS_ZERO has *)
(*   FINITE A only; _MARKERS_ADD has FINITE A and beal_wp_multiset (ss a),   *)
(*   beal_wp_multiset (tt a) for a IN A (finite supports; the slots need not *)
(*   be valid); BEAL_PACKET_LEAF_WIDTH_NONNEG has the leaf but not           *)
(*   number_field k.                                                         *)
(* - BEAL_PACKET_EXPECT_SIG holds for every i:num and every f:K->real (the   *)
(*   signal is only applied), so it has no hypothesis i < q; it needs the    *)
(*   packet for the finite nonempty alphabets.                               *)
(* - BEAL_PACKET_SLOT_EMBEDDINGS: the average over complex_embeddings k of   *)
(*   a function of sg composed with the inverse of the automorphism of a     *)
(*   slot is the average of the function (used for                           *)
(*   BEAL_PACKET_MARKER_WIN_RMS; the general statement is                    *)
(*   BEAL_GAUSS_SUPPORT_EXPECT_COMP of Beal/beal_gauss_support_descent.ml,   *)
(*   which this file does not load). The composition is                      *)
(*   RESTRICTION (ring_carrier k) (sg o inverse sigma), the element of       *)
(*   complex_embeddings k (COMPLEX_EMBEDDINGS_COMPOSE).                      *)
(* - Degenerate arguments. log: in BEAL_PACKET_EXPECT_LOG_LE the arguments   *)
(*   are positive by hypothesis; in BEAL_PACKET_LEAF_WIDTH_NONNEG it is the  *)
(*   logarithm inside beal_packet_leaf_width;                                *)
(*   in BEAL_PACKET_MARKER_WIN_RMS and _FEE_MARKER_LE the arguments are at   *)
(*   least 1 or positive constants. CARD: every set under CARD is finite by  *)
(*   the hypotheses (ixpi of finite sets, the assignments and alphabets of a *)
(*   packet, complex_embeddings k of a number field). q = 0: both sides of   *)
(*   BEAL_PACKET_FEE_MARKER_LE are 0. Division by CARD of an empty set does  *)
(*   not occur (alphabets and products of nonempty sets are nonempty; in     *)
(*   BEAL_PACKET_EXPECT_LOG_LE s is nonempty).                               *)
(* Inputs: Beal/beal_packet.ml and through it                                *)
(* Beal/beal_window_price_test.ml, Beal/beal_angle.ml, Beal/beal_band.ml,    *)
(* Beal/beal_lib_log_root_disc.ml; Tensor/tr_basic.ml (ixpi, ixapp),         *)
(* complex_embeddings, and for the proofs                                    *)
(* RH_PRICE_ARCH_PRODUCT_SUM_IXPI_LEMMA (Tensor/rh_price_arch.ml: the        *)
(* product of sums as a sum over ixpi), REAL_CONVEX_ON_IMP_JENSEN with       *)
(* REAL_CONVEX_ON_LOG, COMPLEX_EMBEDDINGS_COMPOSE,                           *)
(* COMPLEX_EMBEDDINGS_HAS_SIZE, GALOIS_GROUP.                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_packet.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two lemmas on expectations over finite sets.                              *)
(* ------------------------------------------------------------------------- *)

(* The expectation over a product of finite nonempty sets of a function of   *)
(* the coordinate i is the expectation over the factor i                     *)
let BEAL_PACKET_EXPECT_PI_EVAL = prove
 (`!(J:I->bool) (X:I->idx->bool) i (f:idx->real).
        FINITE J /\ (!j. j IN J ==> FINITE (X j) /\ ~(X j = {})) /\ i IN J
        ==> sum (ixpi J X) (\x. f (ixapp J x i)) / &(CARD (ixpi J X)) =
            sum (X i) f / &(CARD (X i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`J:I->bool`; `X:I->idx->bool`;
    `\j:I. if j = i then (f:idx->real) else (\y. &1)`]
   RH_PRICE_ARCH_PRODUCT_SUM_IXPI_LEMMA) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!z. product J (\j:I. (if j = i then (f:idx->real) else (\y. &1))
                        (ixapp J z j)) =
        f (ixapp J z i)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `(\j:I. (if j = i then (f:idx->real) else (\y. &1)) (ixapp J z j)) =
      (\j. if j = i then f (ixapp J z i) else &1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[PRODUCT_DELTA]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[TR_BASIC_CARD_IXPI; REAL_OF_NUM_NPRODUCT] THEN
  MP_TAC(ISPECL
   [`\j:I. sum (X j) (if j = i then (f:idx->real) else (\y. &1))`;
    `J:I->bool`; `i:I`] PRODUCT_DELETE) THEN
  MP_TAC(ISPECL
   [`\j:I. &(CARD((X:I->idx->bool) j))`; `J:I->bool`; `i:I`]
   PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `product (J DELETE i)
            (\j:I. sum (X j) (if j = i then (f:idx->real) else (\y. &1))) =
    product (J DELETE i) (\j. &(CARD((X:I->idx->bool) j)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[PRODUCT_EQ; SUM_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(product (J DELETE i) (\j:I. &(CARD((X:I->idx->bool) j))) = &0) /\
    ~(&(CARD((X:I->idx->bool) i)) = &0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_EQ_0; FINITE_DELETE; REAL_OF_NUM_EQ; IN_DELETE] THEN
    ASM_MESON_TAC[CARD_EQ_0];
    CONV_TAC REAL_FIELD]);;

(* Jensen's inequality for the logarithm *)
let BEAL_PACKET_EXPECT_LOG_LE = prove
 (`!(s:I->bool) (f:I->real).
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> &0 < f i)
        ==> sum s (\i. log (f i)) / &(CARD s) <= log (sum s f / &(CARD s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. --log x`; `{x | &0 < x}`; `s:I->bool`;
    `\i:I. inv(&(CARD(s:I->bool)))`; `f:I->real`]
   REAL_CONVEX_ON_IMP_JENSEN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_CONVEX_ON_LOG; SUM_CONST;
     REAL_LE_INV_EQ; REAL_MUL_RINV; is_realinterval; CARD_EQ_0];
    REWRITE_TAC[SUM_LMUL; REAL_MUL_RNEG; SUM_NEG; REAL_LE_NEG2]] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The leaf band of an angle.                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_ANGLE_LEAF_SCALE = prove
 (`!g D c. &0 < c
           ==> beal_angle_leaf g (beal_band_scale D c) =
               beal_band_scale (beal_angle_leaf g D) c`,
  ASM_SMT_TAC[BEAL_BAND_EXT; BEAL_ANGLE_LEAF_LO; BEAL_ANGLE_LEAF_HI;
    BEAL_BAND_SCALE]);;

let BEAL_ANGLE_LEAF_LEN_GE = prove
 (`!g D. beal_band_len D <= beal_band_len (beal_angle_leaf g D)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_band_len; BEAL_ANGLE_LEAF_LO; BEAL_ANGLE_LEAF_HI] THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_POS) THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_SMALL) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_HI_POS) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < (&1 - beal_angle_eta g) / &2 * beal_band_lo D /\
    &0 < (&1 + beal_angle_eta g) / &2 * beal_band_hi D`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN
   `beal_band_hi D / beal_band_lo D *
    (&1 - beal_angle_eta g) / &2 * beal_band_lo D =
    (&1 - beal_angle_eta g) / &2 * beal_band_hi D`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < beal_band_lo D` THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]);;

let BEAL_ANGLE_LEAF_LEN_LE = prove
 (`!g D. beal_band_len (beal_angle_leaf g D) <=
         beal_band_len D + &3 * beal_angle_eta g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_band_len; BEAL_ANGLE_LEAF_LO; BEAL_ANGLE_LEAF_HI] THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_POS) THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_SMALL) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_HI_POS) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `((&1 + beal_angle_eta g) / &2 * beal_band_hi D) /
    ((&1 - beal_angle_eta g) / &2 * beal_band_lo D) =
    (&1 + &2 * beal_angle_eta g / (&1 - beal_angle_eta g)) *
    (beal_band_hi D / beal_band_lo D)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < beal_band_lo D` THEN
    UNDISCH_TAC `beal_angle_eta g <= &1 / &10` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= &2 * beal_angle_eta g / (&1 - beal_angle_eta g) /\
    &2 * beal_angle_eta g / (&1 - beal_angle_eta g) <= &3 * beal_angle_eta g`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &1 - beal_angle_eta g` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&2 * e / d = (&2 * e) / d`; REAL_LE_RDIV_EQ;
                 REAL_LE_LDIV_EQ] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= e * (&1 - &3 * e) ==> &2 * e <= (&3 * e) * (&1 - e)`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[LOG_MUL; REAL_LT_DIV; LOG_LE]);;

(* ------------------------------------------------------------------------- *)
(* The width of a leaf.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PACKET_LEAF_WIDTH_NONNEG = prove
 (`!(k:K ring) q R.
        beal_packet_is_leaf k q R ==> &0 <= beal_packet_leaf_width k q R`,
  ASM_SMT_TAC[beal_packet_is_leaf; beal_packet_leaf_width; REAL_LE_DIV; REAL_LE_MUL;
    LOG_POS; CARD_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Purity, additivity and scaling of the tests of a packet.                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PACKET_MARKER_PURE = prove
 (`!(k:K ring) q A P a s h.
        number_field k /\ FINITE A /\ beal_packet k q A P /\ a IN A /\
        beal_packet_slot k s
        ==> beal_wp_test_pure k (beal_packet_marker k q A P a s h)`,
  ASM_SMT_TAC[beal_wp_test_pure; beal_packet_marker; BEAL_WP_TEST_ALL_SUM;
    FINITE_BOOL; BEAL_WP_TEST_SUM; BEAL_WP_TEST_WIN; BEAL_PACKET_MARKER_WIN;
    FINITE_NUMSEG_LT; BEAL_WP_TEST_ALL_WIN; BEAL_PACKET_MARKER_WIN_CLAUSES]);;

let BEAL_PACKET_MARKERS_PURE = prove
 (`!(k:K ring) q A P ss h.
        number_field k /\ FINITE A /\ beal_packet k q A P /\
        (!a. a IN A ==> beal_packet_slots k (ss a))
        ==> beal_wp_test_pure k (beal_packet_markers k q A P ss h)`,
  ASM_SMT_TAC[beal_wp_test_pure; beal_packet_markers; BEAL_WP_TEST_BIND;
    BEAL_PACKET_MARKER; BEAL_PACKET_SLOTS_MULTISET; BEAL_WP_TEST_ALL_SUM;
    BEAL_WP_TEST_ALL_BIND; BEAL_PACKET_MARKER_PURE; BEAL_PACKET_SLOTS_MEM]);;

let BEAL_PACKET_TAP_TAPS = prove
 (`!(k:K ring) q A P u h m.
        FINITE A ==> beal_wp_test_taps (beal_packet_tap k q A P u h m)`,
  ASM_SMT_TAC[beal_wp_test_taps; beal_packet_tap; BEAL_WP_TEST_TAP;
    BEAL_PACKET_ROW_TAP; BEAL_WP_TEST_ALL_SUM; FINITE_NUMSEG_LT;
    BEAL_WP_TEST_ALL_TAP]);;

let BEAL_PACKET_TAPS_TAPS = prove
 (`!(k:K ring) q A P B h m.
        FINITE A ==> beal_wp_test_taps (beal_packet_taps k q A P B h m)`,
  ASM_SMT_TAC[beal_wp_test_taps; beal_packet_taps; BEAL_WP_TEST_ALL_SUM;
    BEAL_PACKET_TAP; BEAL_PACKET_TAP_TAPS]);;

let BEAL_PACKET_MARKERS_ADD = prove
 (`!(k:K ring) q A P ss tt h.
        FINITE A /\
        (!a. a IN A ==> beal_wp_multiset (ss a) /\ beal_wp_multiset (tt a))
        ==> beal_packet_markers k q A P (\a z. ss a z + tt a z) h =
            beal_wp_test_add (beal_packet_markers k q A P ss h)
                             (beal_packet_markers k q A P tt h)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_packet_markers; GSYM BEAL_WP_TEST_SUM_ADD;
    BEAL_WP_TEST_BIND; BEAL_PACKET_MARKER] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN ASM_SMT_TAC[beal_wp_test_add;
    BEAL_WP_MULTISET_BIND_ADD]);;

let BEAL_PACKET_MARKERS_ZERO = prove
 (`!(k:K ring) q A P h.
        FINITE A
        ==> beal_packet_markers k q A P (\a z. 0) h = beal_wp_test_zero`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_packet_markers; BEAL_WP_MULTISET_BIND_ZERO;
    GSYM beal_wp_test_zero; BEAL_WP_TEST_SUM_APPLY; BEAL_WP_TEST_ZERO] THEN
  REWRITE_TAC[beal_wp_test_zero; NSUM_0]);;

let BEAL_PACKET_SCALE_MARKER = prove
 (`!(k:K ring) q A P a s h g.
        number_field k /\ FINITE A /\ beal_packet k q A P /\ a IN A /\
        beal_packet_slot k s
        ==> beal_wp_test_scale g (beal_packet_marker k q A P a s h) =
            beal_packet_marker k q A P a s (g * h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_packet_marker] THEN
  SUBGOAL_THEN
   `!b i. i IN {i | i < q}
          ==> beal_wp_test (k:K ring) (beal_packet_env A P)
                (beal_wp_test_win (beal_packet_marker_win k A P a s b i)
                   (beal_angle_leaf (beal_packet_angle P)
                                    (beal_packet_slot_band s)) h)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_WIN; BEAL_PACKET_MARKER_WIN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SCALE_SUM; FINITE_BOOL; BEAL_WP_TEST_SUM;
    FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[beal_wp_test_win; BEAL_WP_TEST_SCALE_RUN]);;

let BEAL_PACKET_SCALE_MARKERS = prove
 (`!(k:K ring) q A P ss h g.
        number_field k /\ FINITE A /\ beal_packet k q A P /\
        (!a. a IN A ==> beal_packet_slots k (ss a))
        ==> beal_wp_test_scale g (beal_packet_markers k q A P ss h) =
            beal_packet_markers k q A P ss (g * h)`,
  ASM_SMT_TAC[beal_packet_markers; BEAL_WP_TEST_BIND; BEAL_PACKET_MARKER;
    BEAL_PACKET_SLOTS_MULTISET; BEAL_WP_TEST_SCALE_SUM; BEAL_WP_TEST_SUM_EQ;
    BEAL_WP_TEST_SCALE_BIND; BEAL_WP_TEST_MULTISET; BEAL_WP_MULTISET_BIND_CONGR;
    BEAL_PACKET_SCALE_MARKER; BEAL_PACKET_SLOTS_MEM]);;

(* ------------------------------------------------------------------------- *)
(* The size term and the fee of a marker.                                    *)
(* ------------------------------------------------------------------------- *)

(* The expectation over the assignments of a function of one signal is the   *)
(* expectation over the alphabet of its leaf (i is any number and f any      *)
(* function: the signal is only applied)                                     *)
let BEAL_PACKET_EXPECT_SIG = prove
 (`!(k:K ring) q A P a b (i:num) (f:K->real).
        FINITE A /\ beal_packet k q A P /\ a IN A
        ==> sum (beal_packet_assign A P)
                (\x. f (beal_packet_sig A P a b i x)) /
            &(CARD (beal_packet_assign A P)) =
            sum (beal_packet_leaf_alpha (beal_packet_leaf P a))
                (\y. f (beal_packet_leaf_sig (beal_packet_leaf P a) y i)) /
            &(CARD (beal_packet_leaf_alpha (beal_packet_leaf P a)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_packet_assign; beal_packet_sig; beal_packet_letter] THEN
  MP_TAC(ISPECL
   [`A:idx->bool`;
    `\a:idx. ixpi (ixnums 2)
       (\b:idx. beal_packet_leaf_alpha (beal_packet_leaf (P:beal_packet) a))`;
    `a:idx`;
    `\y:idx. (f:K->real)
        (beal_packet_leaf_sig (beal_packet_leaf (P:beal_packet) a)
           (ixapp (ixnums 2) y (if b then Ixn 1 else Ixn 0)) i)`]
   BEAL_PACKET_EXPECT_PI_EVAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPI_EQ_EMPTY; TR_BASIC_FINITE_IXPI;
     TR_BASIC_FINITE_IXNUMS; BEAL_PACKET_LEAF; beal_packet_is_leaf];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[BEAL_PACKET_EXPECT_PI_EVAL; TR_BASIC_FINITE_IXNUMS;
    BEAL_PACKET_BOOL_CODE; BEAL_PACKET_LEAF; beal_packet_is_leaf]);;

(* The average over the complex embeddings is invariant under composition    *)
(* with the inverse of the automorphism of a slot                            *)
let BEAL_PACKET_SLOT_EMBEDDINGS = prove
 (`!(k:K ring) s (ff:(K->complex)->real).
        number_field k /\ beal_packet_slot k s
        ==> sum (complex_embeddings k)
                (\sg. ff (RESTRICTION (ring_carrier k)
                            (sg o inverse (beal_packet_slot_sigma s)))) =
            sum (complex_embeddings k) ff`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_packet_slot] THEN STRIP_TAC THEN
  ABBREV_TAC `ta = beal_packet_slot_sigma (s:beal_packet_slot)` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_INV) THEN
  ASM_REWRITE_TAC[GALOIS_GROUP] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GALOIS_GROUP)] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ring_automorphism] o
    MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  UNDISCH_TAC
   `(ta:K->K) IN
    group_carrier (galois_group (subfield_generated (k:K ring) {},k) I)` THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  ABBREV_TAC
   `ph = \sg:K->complex. RESTRICTION (ring_carrier (k:K ring))
                            (sg o inverse (ta:K->K))` THEN
  SUBGOAL_THEN
   `(\sg:K->complex. (ff:(K->complex)->real)
        (RESTRICTION (ring_carrier (k:K ring)) (sg o inverse (ta:K->K)))) =
    ff o (ph:(K->complex)->(K->complex))`
  SUBST1_TAC THENL
   [EXPAND_TAC "ph" THEN REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:K->complex.
        x IN complex_embeddings (k:K ring) /\ y IN complex_embeddings k /\
        (ph:(K->complex)->(K->complex)) x = ph y
        ==> x = y`
  ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL;
      FUN_EQ_THM; RESTRICTION; o_THM] THEN
    ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP SUM_IMAGE th)]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "ph" THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_COMPOSE];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]]);;

(* The size term of a marker window (the right side is the term of           *)
(* beal_packet_leaf_shaped at the coordinate i)                              *)
let BEAL_PACKET_MARKER_WIN_RMS = prove
 (`!(k:K ring) q A P a s b (i:num).
        number_field k /\ FINITE A /\ beal_packet k q A P /\ a IN A /\ i < q /\
        beal_packet_slot k s
        ==> beal_wp_win_rms k (beal_packet_env A P)
                            (beal_packet_marker_win k A P a s b i) =
            log (&1 +
                 sum (complex_embeddings k)
                     (\sg. sum (beal_packet_leaf_alpha (beal_packet_leaf P a))
                               (\x. norm (sg (beal_packet_leaf_sig
                                                (beal_packet_leaf P a) x i))
                                    pow 2) /
                           &(CARD (beal_packet_leaf_alpha
                                     (beal_packet_leaf P a)))) /
                 &(CARD (complex_embeddings k))) / &2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_win_rms; BEAL_PACKET_MARKER_WIN_CLAUSES; BEAL_CUT_FULL_I;
    BEAL_CUT_FULL_J; REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_LID;
    BEAL_PACKET_ENV_CARRIER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) BEAL_PACKET_SLOT_EMBEDDINGS o
    rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(INST
   [`\y:K. norm ((sg:K->complex)
                 (inverse (beal_packet_slot_sigma (s:beal_packet_slot)) y))
           pow 2`,`f:K->real`] (SPEC_ALL BEAL_PACKET_EXPECT_SIG)) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `(a:real) = a' /\ (b:real) = b' ==> a' = b' ==> a = b`) THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[SUM_EQ; RESTRICTION; RING_DIV_1;
     RING_OF_INTEGERS_SUBSET; BEAL_PACKET_SLOT_INVERSE; BEAL_PACKET_SIG];
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[SUM_EQ; RESTRICTION; o_THM;
      RING_OF_INTEGERS_SUBSET; BEAL_PACKET_LEAF_SIG_INTEGER; BEAL_PACKET_LEAF]]);;

(* The sum of the halved logarithms of 1 + t i over i < q against the        *)
(* logarithm of 1 + the average of t (BEAL_PACKET_EXPECT_LOG_LE)             *)
let BEAL_PACKET_EXPECT_LOG_SUM_LE = prove
 (`!(q:num) (t:num->real) c.
        (!i. i < q ==> &0 <= t i) /\
        log (&1 + sum {i | i < q} t / &q) / &2 <= c
        ==> sum {i | i < q} (\i. log (&1 + t i) / &2) <= &q * c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `x / &2 = inv(&2) * x`; SUM_LMUL] THEN
  ASM_CASES_TAC `q = 0` THENL
   [ASM_REWRITE_TAC[CONJUNCT1 LT; EMPTY_GSPEC; SUM_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`{i:num | i < q}`; `\i:num. &1 + t i`]
    BEAL_PACKET_EXPECT_LOG_LE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    CONJ_TAC THENL [EXISTS_TAC `0` THEN ASM_ARITH_TAC; ASM_SMT_TAC[]];
    REWRITE_TAC[]] THEN
  SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT; REAL_MUL_RID] THEN
  SUBGOAL_THEN
   `(&q + sum {i:num | i < q} t) / &q = &1 + sum {i | i < q} t / &q`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;

(* The bound of the fee of a marker for a shaped leaf *)
let BEAL_PACKET_FEE_MARKER_LE = prove
 (`!(k:K ring) q A P a s h e.
        number_field k /\ FINITE A /\ beal_packet k q A P /\ a IN A /\
        beal_packet_slot k s /\
        beal_packet_leaf_shaped k q (beal_packet_leaf P a) e
        ==> beal_wp_test_fee k (beal_packet_env A P)
                             (beal_packet_marker k q A P a s h) <=
            &2 * beal_angle_omega (beal_packet_angle P) * &q *
            beal_band_width
              (beal_angle_leaf (beal_packet_angle P) (beal_packet_slot_band s)) *
            (beal_wp_psi
               (beal_band_lo (beal_angle_leaf (beal_packet_angle P)
                                              (beal_packet_slot_band s)) /
                beal_band_hi (beal_angle_leaf (beal_packet_angle P)
                                              (beal_packet_slot_band s))) +
             (beal_packet_leaf_width k q (beal_packet_leaf P a) +
              beal_log_root_disc k / &2 - log (&2 * pi * exp (&1)) / &2 + e))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_packet_marker; BEAL_WP_TEST_FEE_SUM;
    FINITE_BOOL; BEAL_WP_TEST_SUM; FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_WP_TEST_WIN;
    BEAL_PACKET_MARKER_WIN] THEN
  REWRITE_TAC[beal_wp_test_win; BEAL_WP_TEST_FEE_RUN; beal_wp_cmd_fee;
              BEAL_PACKET_MARKER_WIN_CLAUSES; BEAL_CUT_FULL_I;
              BEAL_ANGLE_MASS_SIDE] THEN
  ASM_SIMP_TAC[BEAL_PACKET_MARKER_WIN_RMS; SUM_CONST; FINITE_BOOL; CARD_BOOL;
               SUM_LMUL; SUM_ADD; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(a * w) * x <= (a * w) * (q * c)
    ==> a * w * (q * &2 * p + &2 * x) <= &2 * a * q * w * (p + c)`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  SIMP_TAC[REAL_LE_MUL; BEAL_ANGLE_OMEGA_POS; BEAL_BAND_WIDTH_POS;
           REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC BEAL_PACKET_EXPECT_LOG_SUM_LE THEN
  ASM_SMT_TAC[beal_packet_leaf_shaped; REAL_LE_DIV; SUM_POS_LE;
    REAL_LE_POW_2]);;

type_invention_error := false;;
