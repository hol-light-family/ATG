(* ========================================================================= *)
(* Clearing the denominators of a row; the window of a family of signals on  *)
(* an auxiliary row; the test star of the readings on all auxiliary rows of  *)
(* a family a:beal_ns_aux of auxiliary bands and rows, its discount and the  *)
(* bound of its fee.                                                         *)
(*                                                                           *)
(* The constants (prefix beal_ns_).                                          *)
(*   beal_ns_cleared k x c         the pair c = (d,num) : K#(K#K) clears the *)
(*                                 denominators of the row x                 *)
(*   beal_ns_cleared_d c, beal_ns_cleared_num c   the components d, num      *)
(*   beal_ns_clear_row k x         a chosen such pair (BEAL_NS_CLEAR_ROW)    *)
(*   beal_ns_signals_row_win k A Y j sg chi ta                               *)
(*                                 the reading on an auxiliary row; ta       *)
(*                                 controls the drop at infinity             *)
(*   beal_ns_signals_aux_win k A Y a d i n j sg                              *)
(*                                 the reading on the row n of the basis     *)
(*                                 chi i of a                                *)
(*   beal_ns_signals_star k A J Y a d m kappa                                *)
(*                                 the test star: the readings on the        *)
(*                                 auxiliary rows                            *)
(* Theorems: BEAL_NS_CLEARED_NONEMPTY, BEAL_NS_SIGNALS_ROW_WIN_VALUE,        *)
(* _ROW_WIN_RMS, BEAL_NS_SIGNALS_STAR_DISCOUNT, _STAR_FEE (for fixed number  *)
(* of bands and frequency ratio, the fee of the star tends to zero).         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_ns_cleared, beal_ns_clear_row, beal_ns_signals_row_win and its two *)
(*   theorems are for a field k:K ring of any type K (as                     *)
(*   Beal/beal_neutral_substitution_syntax.ml); beal_ns_signals_aux_win,     *)
(*   beal_ns_signals_star and their theorems take a family a:beal_ns_aux     *)
(*   (Beal/beal_neutral_substitution_auxiliary.ml) and are at the type       *)
(*   complex. Rows are pairs.                                                *)
(* - A cleared row is the pair (d,num) with the validity predicate           *)
(*   beal_ns_cleared k x c: d and the entries of num are integers of k,      *)
(*   d is not 0, num = d * x (ring operations of k). beal_ns_clear_row is    *)
(*   chosen by the selection operator, with the existence statement          *)
(*   BEAL_NS_CLEARED_NONEMPTY and BEAL_NS_CLEAR_ROW.                         *)
(* - An automorphism sg of K over Q is sg in group_carrier(galois_group      *)
(*   (subfield_generated k {},k) I), and it acts on an integer y as sg y;    *)
(*   the sum over the automorphisms in beal_ns_signals_star is the sum over  *)
(*   that carrier (finite for a number field).                               *)
(* - The windows are built with beal_wp_win_mk (the signal is restricted to  *)
(*   the carrier); the signal of beal_ns_signals_row_win is written in       *)
(*   ring_of_integers k (num 0 * sg (y j a 0) + num 1 * sg (y j a 1)). The   *)
(*   conditions &0 <= ta, &0 <= d and &0 < kappa are hypotheses of the       *)
(*   statements.                                                             *)
(* - The index of the two rows of the basis chi i is n:num (0 or 1; k is the *)
(*   field); d and m of beal_ns_aux k s ph S d p m a are arguments of        *)
(*   beal_ns_signals_aux_win (d) and beal_ns_signals_star (d, m).            *)
(* - Sums of tests are beal_wp_test_sum (valid tests for all arguments).     *)
(* Further statements: BEAL_NS_CLEARED_CLAUSES, BEAL_NS_CLEAR_ROW (the       *)
(* choice), BEAL_NS_SIGNALS_ROW_WIN_CLAUSES (the components of the row       *)
(* window), BEAL_NS_SIGNALS_ROW_WIN, _AUX_WIN (typing: windows), _STAR (a    *)
(* test). Lemmas: BEAL_NS_INT_MUL, BEAL_NS_ROW_WIN_FACTS, BEAL_NS_DIV_CLEAR, *)
(* BEAL_NS_AVG_LE, BEAL_NS_WIN_RMS_BOUNDS, BEAL_NS_FINITE_GALOIS (the Galois *)
(* group of a number field is finite), BEAL_NS_FEE_SUM_BOUND,                *)
(* BEAL_NS_STAR_FEE_TERM.                                                    *)
(* Inputs: Beal/beal_neutral_substitution_syntax.ml (signals),               *)
(* Beal/beal_neutral_substitution_auxiliary.ml (beal_ns_aux; with it         *)
(* beal_ns_admits of Beal/beal_neutral_substitution_local_boxes.ml).         *)
(* The proofs use NUMBER_FIELD_INTEGRAL_MULTIPLE (a common denominator),     *)
(* GALOIS_GROUP_RING_OF_INTEGERS, BEAL_WP_WIN_MK, BEAL_CONE_ENV_TYPED_POST,  *)
(* BEAL_WP_TEST_DISCOUNT_SUM, _DISCOUNT_RUN, BEAL_WP_TEST_FEE_SUM, _FEE_RUN, *)
(* BEAL_BAND_SCALE, BEAL_BAND_WIDTH_SCALE, BEAL_NS_ADMITS_SMALL,             *)
(* BEAL_NS_AUX_ADMITS. The common denominator of BEAL_NS_CLEARED_NONEMPTY is *)
(* the product of the integers of NUMBER_FIELD_INTEGRAL_MULTIPLE for the two *)
(* entries; BEAL_NS_SIGNALS_STAR_FEE does not use the sign of the mass of    *)
(* the sector (the file does not load the cone geometry): it bounds the fee  *)
(* of one window by abs(mass) * (abs(psi z) + abs C) / B, with               *)
(* 0 <= rms <= C (BEAL_NS_STAR_FEE_TERM).                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_syntax.ml";;
needs "Beal/beal_neutral_substitution_auxiliary.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Clearing denominators; the pair (d,num).                                  *)
(* ------------------------------------------------------------------------- *)

let beal_ns_cleared_d = new_definition
 `beal_ns_cleared_d (c:K#(K#K)) = FST c`;;

(* The pair (num 0,num 1) *)
let beal_ns_cleared_num = new_definition
 `beal_ns_cleared_num (c:K#(K#K)) = SND c`;;

(* c clears the denominators of the row x. The conjuncts: the types of d and *)
(* num (integers of K); d is not 0; num = d * x.                             *)
let beal_ns_cleared = new_definition
 `beal_ns_cleared (k:K ring) (x:K#K) (c:K#(K#K)) <=>
    beal_ns_cleared_d c IN ring_carrier (ring_of_integers k) /\
    FST(beal_ns_cleared_num c) IN ring_carrier (ring_of_integers k) /\
    SND(beal_ns_cleared_num c) IN ring_carrier (ring_of_integers k) /\
    ~(beal_ns_cleared_d c = ring_0 k) /\
    FST(beal_ns_cleared_num c) = ring_mul k (beal_ns_cleared_d c) (FST x) /\
    SND(beal_ns_cleared_num c) = ring_mul k (beal_ns_cleared_d c) (SND x)`;;

(* The components of an explicit pair *)
let BEAL_NS_CLEARED_CLAUSES = prove
 (`!(d:K) num. beal_ns_cleared_d (d,num) = d /\
               beal_ns_cleared_num (d,num) = num`,
  REWRITE_TAC[beal_ns_cleared_d; beal_ns_cleared_num]);;

(* The integers of K are closed under the operations of K *)
let BEAL_NS_INT_MUL = prove
 (`(!(k:K ring) a b.
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k)
        ==> ring_mul k a b IN ring_carrier(ring_of_integers k)) /\
   (!(k:K ring) a b.
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k)
        ==> ring_add k a b IN ring_carrier(ring_of_integers k))`,
  ASM_SMT_TAC[RING_MUL; RING_ADD; RING_OF_INTEGERS]);;

let BEAL_NS_CLEARED_NONEMPTY = prove
 (`!(k:K ring) x.
        number_field k /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k
        ==> ?c. beal_ns_cleared k x c`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:K ring`; `x1:K`; `x2:K`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `x1:K`] NUMBER_FIELD_INTEGRAL_MULTIPLE) THEN
  MP_TAC(ISPECL [`k:K ring`; `x2:K`] NUMBER_FIELD_INTEGRAL_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:int` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `(ring_of_int (k:K ring) (d1 * d2),
     (ring_mul k (ring_of_int k (d1 * d2)) x1,
      ring_mul k (ring_of_int k (d1 * d2)) x2))` THEN
  REWRITE_TAC[beal_ns_cleared; BEAL_NS_CLEARED_CLAUSES;
              RING_OF_INT_IN_RING_OF_INTEGERS] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_int (k:K ring) (d1 * d2)) x1 =
    ring_mul k (ring_of_int k d2) (ring_mul k (ring_of_int k d1) x1) /\
    ring_mul k (ring_of_int (k:K ring) (d1 * d2)) x2 =
    ring_mul k (ring_of_int k d1) (ring_mul k (ring_of_int k d2) x2)`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[RING_OF_INT_MUL] THEN
    MP_TAC(ISPECL [`k:K ring`; `d1:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:K ring`; `d2:int`] RING_OF_INT) THEN
    UNDISCH_TAC `(x1:K) IN ring_carrier k` THEN
    UNDISCH_TAC `(x2:K) IN ring_carrier k` THEN
    SPEC_TAC(`ring_of_int (k:K ring) d1`,`a:K`) THEN
    SPEC_TAC(`ring_of_int (k:K ring) d2`,`b:K`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_NS_INT_MUL; RING_OF_INT_IN_RING_OF_INTEGERS; number_field;
    RING_OF_INT_EQ_0_CHAR_0; INT_ENTIRE]);;

(* A cleared row for x, by the selection operator *)
let beal_ns_clear_row = new_definition
 `beal_ns_clear_row (k:K ring) (x:K#K) = @c. beal_ns_cleared k x c`;;

(* The chosen pair clears the denominators of the row *)
let BEAL_NS_CLEAR_ROW = prove
 (`!(k:K ring) x.
        number_field k /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k
        ==> beal_ns_cleared k x (beal_ns_clear_row k x)`,
  ASM_SMT_TAC[BEAL_NS_CLEARED_NONEMPTY; beal_ns_clear_row]);;

(* ------------------------------------------------------------------------- *)
(* The window on an auxiliary row.                                           *)
(* ------------------------------------------------------------------------- *)

(* Reading on an auxiliary row; ta controls the drop at infinity *)
let beal_ns_signals_row_win = new_definition
 `beal_ns_signals_row_win (k:K ring) (A:beal_env) (Y:beal_ns_signals)
                          (j:idx) (sg:K->K) (chi:K#K) (ta:real) =
    beal_wp_win_mk A (beal_ns_signals_cut Y)
      (\a. ring_add (ring_of_integers k)
             (ring_mul (ring_of_integers k)
                (FST(beal_ns_cleared_num (beal_ns_clear_row k chi)))
                (sg (FST(beal_ns_signals_y Y j a))))
             (ring_mul (ring_of_integers k)
                (SND(beal_ns_cleared_num (beal_ns_clear_row k chi)))
                (sg (SND(beal_ns_signals_y Y j a)))))
      (beal_ns_cleared_d (beal_ns_clear_row k chi)) ta`;;

(* The components of the row window *)
let BEAL_NS_SIGNALS_ROW_WIN_CLAUSES = prove
 (`!(k:K ring) A Y j sg chi ta.
        beal_wp_win_cut (beal_ns_signals_row_win k A Y j sg chi ta) =
        beal_ns_signals_cut Y /\
        beal_wp_win_x (beal_ns_signals_row_win k A Y j sg chi ta) =
        RESTRICTION (beal_cone_env_carrier A)
          (\a. ring_add (ring_of_integers k)
                 (ring_mul (ring_of_integers k)
                    (FST(beal_ns_cleared_num (beal_ns_clear_row k chi)))
                    (sg (FST(beal_ns_signals_y Y j a))))
                 (ring_mul (ring_of_integers k)
                    (SND(beal_ns_cleared_num (beal_ns_clear_row k chi)))
                    (sg (SND(beal_ns_signals_y Y j a))))) /\
        beal_wp_win_d (beal_ns_signals_row_win k A Y j sg chi ta) =
        beal_ns_cleared_d (beal_ns_clear_row k chi) /\
        beal_wp_win_tau (beal_ns_signals_row_win k A Y j sg chi ta) = ta`,
  REWRITE_TAC[beal_ns_signals_row_win; BEAL_WP_WIN_MK_CLAUSES]);;

(* The facts on a row window: the cleared row and the integrality of the     *)
(* conjugate signals                                                         *)
let BEAL_NS_ROW_WIN_FACTS = prove
 (`!(k:K ring) A J Y j sg chi.
        number_field k /\ beal_ns_signals k A J Y /\ j IN J /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        FST chi IN ring_carrier k /\ SND chi IN ring_carrier k
        ==> beal_ns_cleared k chi (beal_ns_clear_row k chi) /\
            !a. a IN beal_cone_env_carrier A
                ==> sg (FST(beal_ns_signals_y Y j a)) IN
                    ring_carrier(ring_of_integers k) /\
                    sg (SND(beal_ns_signals_y Y j a)) IN
                    ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC BEAL_NS_CLEAR_ROW THEN ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; BEAL_NS_SIGNALS_Y_INTEGER]);;

(* The row window is a window *)
let BEAL_NS_SIGNALS_ROW_WIN = prove
 (`!(k:K ring) A J Y j sg chi ta.
        number_field k /\ beal_ns_signals k A J Y /\ j IN J /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        FST chi IN ring_carrier k /\ SND chi IN ring_carrier k /\ &0 <= ta
        ==> beal_wp_win k A (beal_ns_signals_row_win k A Y j sg chi ta)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_ROW_WIN_FACTS) THEN
  ASM_REWRITE_TAC[beal_ns_cleared] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))))
   ASSUME_TAC) THEN
  REWRITE_TAC[beal_ns_signals_row_win] THEN
  MATCH_MP_TAC BEAL_WP_WIN_MK THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; BEAL_NS_INT_MUL];
    MP_TAC(SPEC_ALL BEAL_NS_SIGNALS_TYPED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPEC
     `\v:K#K. ring_add (ring_of_integers k)
                (ring_mul (ring_of_integers k)
                   (FST(beal_ns_cleared_num (beal_ns_clear_row k chi)))
                   ((sg:K->K) (FST v)))
                (ring_mul (ring_of_integers k)
                   (SND(beal_ns_cleared_num (beal_ns_clear_row k chi)))
                   (sg (SND v)))` o
      MATCH_MP BEAL_CONE_ENV_TYPED_POST) THEN
    REWRITE_TAC[]]);;

(* Division by the common denominator in a field *)
let BEAL_NS_DIV_CLEAR = prove
 (`!(k:K ring) d c0 c1 s0 s1.
        field k /\ d IN ring_carrier k /\ ~(d = ring_0 k) /\
        c0 IN ring_carrier k /\ c1 IN ring_carrier k /\
        s0 IN ring_carrier k /\ s1 IN ring_carrier k
        ==> ring_div k
              (ring_add k (ring_mul k (ring_mul k d c0) s0)
                          (ring_mul k (ring_mul k d c1) s1)) d =
            ring_add k (ring_mul k c0 s0) (ring_mul k c1 s1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:K ring`; `d:K`] FIELD_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `d:K`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv (k:K ring) d`,`i:K`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN RING_TAC);;

let BEAL_NS_SIGNALS_ROW_WIN_VALUE = prove
 (`!(k:K ring) A J Y j sg chi ta a.
        number_field k /\ beal_ns_signals k A J Y /\ j IN J /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        FST chi IN ring_carrier k /\ SND chi IN ring_carrier k /\
        a IN beal_cone_env_carrier A
        ==> ring_div k
              (beal_wp_win_x (beal_ns_signals_row_win k A Y j sg chi ta) a)
              (beal_wp_win_d (beal_ns_signals_row_win k A Y j sg chi ta)) =
            ring_add k
              (ring_mul k (FST chi) (sg (FST(beal_ns_signals_y Y j a))))
              (ring_mul k (SND chi) (sg (SND(beal_ns_signals_y Y j a))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_ROW_WIN_FACTS) THEN
  ASM_REWRITE_TAC[beal_ns_cleared] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (MP_TAC o SPEC `a:idx`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[BEAL_NS_SIGNALS_ROW_WIN_CLAUSES; RESTRICTION;
                  RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[BEAL_NS_DIV_CLEAR; NUMBER_FIELD_IMP_FIELD;
              RING_OF_INTEGERS_SUBSET]);;

(* An average of numbers that are at most c is at most c; the rms of a       *)
(* window is nonnegative and bounded when the squares of the conjugates of   *)
(* its values are                                                            *)
let BEAL_NS_AVG_LE = prove
 (`!(s:Z->bool) f c.
        FINITE s /\ &0 <= c /\ (!x. x IN s ==> f x <= c)
        ==> sum s f / &(CARD s) <= c`,
  ASM_SMT_TAC[REAL_LE_LDIV_EQ;
    LT_NZ; SUM_BOUND]);;

let BEAL_NS_WIN_RMS_BOUNDS = prove
 (`!(k:K ring) A w.
        &0 <= beal_wp_win_rms k A w /\
        (!c. FINITE(beal_cone_env_carrier A) /\
             FINITE(complex_embeddings k) /\ &0 <= c /\
             (!sg a. sg IN complex_embeddings k /\
                     a IN beal_cone_env_carrier A
                     ==> norm(sg(ring_div k (beal_wp_win_x w a)
                                              (beal_wp_win_d w))) pow 2 <=
                         exp(--(&2 * beal_wp_win_tau w)) * c)
             ==> beal_wp_win_rms k A w <= (&3 + c) / &2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_win_rms] THEN
  ABBREV_TAC
   `cc = if beal_cut_j (beal_wp_win_cut (w:beal_wp_win)) =
            beal_cut_i (beal_wp_win_cut w)
         then &1 else &3` THEN
  ABBREV_TAC
   `q = sum (complex_embeddings (k:K ring))
            (\sg. sum (beal_cone_env_carrier A)
                      (\a. norm (sg (ring_div k (beal_wp_win_x w a)
                                                (beal_wp_win_d w))) pow 2) /
                  &(CARD (beal_cone_env_carrier A))) /
        &(CARD (complex_embeddings k))` THEN
  SUBGOAL_THEN `&0 <= q` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; SUM_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= exp(&2 * beal_wp_win_tau (w:beal_wp_win)) * q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LOG_POS];
    ALL_TAC] THEN
  X_GEN_TAC `c:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `q <= exp(--(&2 * beal_wp_win_tau (w:beal_wp_win))) * c`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_NS_AVG_LE; REAL_LE_MUL; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&2 * beal_wp_win_tau (w:beal_wp_win)) * q <= c`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `exp(&2 * beal_wp_win_tau (w:beal_wp_win)) *
      exp(--(&2 * beal_wp_win_tau w)) * c` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE; REAL_MUL_ASSOC; REAL_EXP_ADD;
      REAL_ADD_RINV; REAL_EXP_0; REAL_MUL_LID; REAL_LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x / &2 <= y / &2`) THEN
  MP_TAC(SPEC
   `cc + exp(&2 * beal_wp_win_tau (w:beal_wp_win)) * q - &1` LOG_LE) THEN
  REWRITE_TAC[REAL_ARITH `&1 + (a + b - &1) = a + b`] THEN
  ASM_REAL_ARITH_TAC);;

(* The Galois group of a number field over its prime field is finite *)
let BEAL_NS_FINITE_GALOIS = prove
 (`!k:K ring.
        number_field k
        ==> FINITE(group_carrier
                    (galois_group (subfield_generated k {},k) I))`,
  SIMP_TAC[number_field; FINITE_GALOIS_GROUP]);;

let BEAL_NS_SIGNALS_ROW_WIN_RMS = prove
 (`!(k:K ring) A J Y.
        number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y
        ==> ?C. !j sg chi ta.
                  j IN J /\
                  sg IN group_carrier
                          (galois_group (subfield_generated k {},k) I) /\
                  FST chi IN ring_carrier k /\ SND chi IN ring_carrier k /\
                  &0 <= ta /\
                  (!v. v IN infinite_places k
                       ==> v (FST chi) <= exp(--ta) /\
                           v (SND chi) <= exp(--ta))
                  ==> beal_wp_win_rms k A
                        (beal_ns_signals_row_win k A Y j sg chi ta) <= C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_FINITE_GALOIS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV GEN_BETA_CONV)
   (REWRITE_RULE[FORALL_PAIR_THM; IN_CROSS] (ISPECL
     [`\(j:idx,a:idx,sg:K->K,sg':K->complex).
          norm(sg'(sg(FST(beal_ns_signals_y (Y:beal_ns_signals) j a)))) +
          norm(sg'(sg(SND(beal_ns_signals_y Y j a))))`;
      `(J:idx->bool) CROSS
       (beal_cone_env_carrier A CROSS
        (group_carrier(galois_group (subfield_generated (k:K ring) {},k) I)
         CROSS complex_embeddings k))`] UPPER_BOUND_FINITE_SET_REAL))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (LABEL_TAC "bd")) THEN
  EXISTS_TAC `(&3 + C0 pow 2) / &2` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `A:beal_env`;
    `beal_ns_signals_row_win (k:K ring) A Y j sg chi ta`]
   BEAL_NS_WIN_RMS_BOUNDS) THEN
  DISCH_THEN(MP_TAC o SPEC `C0 pow 2` o CONJUNCT2) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_NS_SIGNALS_ROW_WIN_VALUE; BEAL_NS_SIGNALS_ROW_WIN_CLAUSES] THEN
  MP_TAC(SPEC_ALL BEAL_NS_ROW_WIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:idx` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s0 = (sg:K->K) (FST(beal_ns_signals_y (Y:beal_ns_signals) j a))` THEN
  ABBREV_TAC `s1 = (sg:K->K) (SND(beal_ns_signals_y (Y:beal_ns_signals) j a))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(s0:K) IN ring_carrier k /\ (s1:K) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:K ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[complex_embeddings;
    IN_ELIM_THM] (ASSUME `(sg':K->complex) IN complex_embeddings k`)) THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(REWRITE_RULE[COMPLEX_RING_CLAUSES]
      (MATCH_MP RING_HOMOMORPHISM_ADD th)) THEN
    ASSUME_TAC(REWRITE_RULE[COMPLEX_RING_CLAUSES]
      (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\x:K. norm((sg':K->complex) x)`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[infinite_places; IN_IMAGE];
    REWRITE_TAC[] THEN STRIP_TAC] THEN
  USE_THEN "bd" (MP_TAC o SPECL
   [`j:idx`; `a:idx`; `sg:K->K`; `sg':K->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `exp(--(&2 * ta)) * C0 pow 2 = (exp(--ta) * C0) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N;
      REAL_ARITH `&2 * --ta = --(&2 * ta)`];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm((sg':K->complex) (FST(chi:K#K))) * norm(sg' (s0:K)) +
    norm(sg' (SND chi)) * norm(sg' (s1:K))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_MUL; NORM_TRIANGLE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `exp(--ta) * norm((sg':K->complex) (s0:K)) +
    exp(--ta) * norm(sg' (s1:K))` THEN
  ASM_SMT_TAC[REAL_LE_ADD2; NORM_POS_LE; REAL_ADD_LDISTRIB;
    REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The readings on the auxiliary rows of a family a:beal_ns_aux.             *)
(* ------------------------------------------------------------------------- *)

(* The reading on the row n (0 or 1) of the basis chi i of a *)
let beal_ns_signals_aux_win = new_definition
 `beal_ns_signals_aux_win
     (k:complex ring) (A:beal_env)
     (Y:beal_cut#(idx->idx->complex#complex)#(idx->real))
     (a:beal_ns_aux) (d:real) (i:num) (n:num) (j:idx)
     (sg:complex->complex) =
    beal_ns_signals_row_win k A Y j sg
      (if n = 0 then FST(beal_ns_aux_chi a i) else SND(beal_ns_aux_chi a i))
      (beal_band_hi (beal_ns_aux_d a i) * d)`;;

(* The reading on an auxiliary row of a is a window *)
let BEAL_NS_SIGNALS_AUX_WIN = prove
 (`!k s ph S d p m A J Y a i n j sg.
        beal_spectral_field k /\ beal_ns_signals k A J Y /\
        beal_ns_aux k s ph S d p m a /\ &0 <= d /\ i < m /\ j IN J /\
        sg IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> beal_wp_win k A (beal_ns_signals_aux_win k A Y a d i n j sg)`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[beal_ns_signals_aux_win;
    BEAL_NS_SIGNALS_ROW_WIN; BEAL_SPECTRAL_FIELD_NUMBER_FIELD; BEAL_NS_AUX_ADMITS;
    BEAL_NS_ADMITS_IN; REAL_LE_MUL; BEAL_BAND_HI_POS]);;

(* The test star: the readings on auxiliary rows *)
let beal_ns_signals_star = new_definition
 `beal_ns_signals_star
     (k:complex ring) (A:beal_env) (J:idx->bool)
     (Y:beal_cut#(idx->idx->complex#complex)#(idx->real))
     (a:beal_ns_aux) (d:real) (m:num) (kappa:real) =
    beal_wp_test_sum k A {i:num | i < m}
      (\i. beal_wp_test_sum k A {n:num | n < 2}
             (\n. beal_wp_test_sum k A J
                    (\j. beal_wp_test_sum k A
                           (group_carrier
                              (galois_group (subfield_generated k {},k) I))
                           (\sg. beal_wp_test_win
                                   (beal_ns_signals_aux_win k A Y a d i n j sg)
                                   (beal_band_scale (beal_ns_aux_d a i) kappa)
                                   (beal_ns_signals_t Y j)))))`;;

(* The star is a test, for all arguments *)
let BEAL_NS_SIGNALS_STAR = prove
 (`!k A J Y a d m kappa.
        beal_wp_test k A (beal_ns_signals_star k A J Y a d m kappa)`,
  REWRITE_TAC[beal_ns_signals_star; BEAL_WP_TEST_SUM]);;

let BEAL_NS_SIGNALS_STAR_DISCOUNT = prove
 (`!k s ph S d p m A J Y a kappa.
        beal_spectral_field k /\ FINITE J /\ beal_ns_signals k A J Y /\
        beal_ns_aux k s ph S d p m a /\ &0 <= d /\ &0 < kappa
        ==> beal_wp_test_discount kappa
              (beal_ns_signals_star k A J Y a d m kappa) =
            beal_wp_test_sum k A {i:num | i < m}
              (\i. beal_wp_test_sum k A {n:num | n < 2}
                     (\n. beal_wp_test_sum k A J
                            (\j. beal_wp_test_sum k A
                                   (group_carrier
                                      (galois_group
                                         (subfield_generated k {},k) I))
                                   (\sg. beal_wp_test_win
                                           (beal_ns_signals_aux_win
                                              k A Y a d i n j sg)
                                           (beal_band_scale
                                              (beal_ns_aux_d a i) kappa)
                                           (beal_ns_signals_t Y j - d)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_FINITE_GALOIS) THEN
  REWRITE_TAC[beal_ns_signals_star] THEN
  MAP_EVERY (fun v ->
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WP_TEST_DISCOUNT_SUM o
      lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; BEAL_WP_TEST_SUM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC v THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC)
   [`i:num`; `n:num`; `j:idx`] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_DISCOUNT_SUM; BEAL_WP_TEST_WIN;
    BEAL_NS_SIGNALS_AUX_WIN] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `sg:complex->complex` THEN
  DISCH_TAC THEN
  REWRITE_TAC[beal_wp_test_win; BEAL_WP_TEST_DISCOUNT_RUN;
              beal_wp_cmd_discount] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[beal_ns_signals_aux_win; BEAL_NS_SIGNALS_ROW_WIN_CLAUSES;
               BEAL_BAND_SCALE] THEN
  MP_TAC(SPEC `beal_ns_aux_d a (i:num)` BEAL_BAND_HI_POS) THEN
  UNDISCH_TAC `&0 < kappa` THEN CONV_TAC REAL_FIELD);;

(* The fee of a sum of tests with bounded fees; the fee of one window of the *)
(* star                                                                      *)
let BEAL_NS_FEE_SUM_BOUND = prove
 (`!(k:K ring) A (J:I->bool) t kappa c.
        FINITE J /\
        (!j. j IN J
             ==> beal_wp_test k A (t j) /\
                 kappa * beal_wp_test_fee k A (t j) <= c)
        ==> kappa * beal_wp_test_fee k A (beal_wp_test_sum k A J t) <=
            &(CARD J) * c`,
  ASM_SMT_TAC[BEAL_WP_TEST_FEE_SUM; SUM_LMUL; SUM_BOUND]);;

let BEAL_NS_STAR_FEE_TERM = prove
 (`!mu wi kappa ps r C B.
        &0 < kappa /\ &0 < wi /\ wi <= inv B /\ &0 < B /\
        &0 <= r /\ r <= C
        ==> kappa * (mu * wi / kappa * (ps + r)) <=
            (abs mu * (abs ps + abs C)) / B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `kappa * (mu * wi / kappa * (ps + r)) = wi * (mu * (ps + r))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < kappa` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  TRANS_TAC REAL_LE_TRANS `wi * (abs mu * (abs ps + abs C))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `abs mu * abs(ps + r)` THEN ASM_SMT_TAC[REAL_ABS_MUL;
      REAL_LE_LMUL];
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL]]);;

(* For fixed number of bands and frequency ratio, the fee of the star tends  *)
(* to zero                                                                   *)
let BEAL_NS_SIGNALS_STAR_FEE = prove
 (`!k s ph S p m A J Y d kappa z e.
        beal_spectral_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        &0 <= d /\ &0 < kappa /\ &0 < e
        ==> ?B. !a. beal_ns_aux k s ph S d p m a /\
                    (!i. i < m ==> B <= beal_band_lo (beal_ns_aux_d a i)) /\
                    (!i. i < m
                         ==> beal_band_lo (beal_ns_aux_d a i) /
                             beal_band_hi (beal_ns_aux_d a i) = z)
                    ==> kappa *
                        beal_wp_test_fee k A
                          (beal_ns_signals_star k A J Y a d m kappa) <= e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_FINITE_GALOIS) THEN
  ABBREV_TAC
   `G = group_carrier
          (galois_group (subfield_generated (k:complex ring) {},k) I)` THEN
  MP_TAC(ISPECL [`k:complex ring`; `A:beal_env`; `J:idx->bool`;
                 `Y:beal_cut#(idx->idx->complex#complex)#(idx->real)`]
    BEAL_NS_SIGNALS_ROW_WIN_RMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (LABEL_TAC "rms")) THEN
  ABBREV_TAC
   `M = abs(beal_cone_sector_mass
             (beal_cut_i (beal_ns_signals_cut
                (Y:beal_cut#(idx->idx->complex#complex)#(idx->real))))) *
        (abs(beal_wp_psi z) + abs C)` THEN
  ABBREV_TAC
   `tot = &m * (&2 * (&(CARD(J:idx->bool)) *
                      &(CARD(G:(complex->complex)->bool))))` THEN
  EXISTS_TAC `max (&1) ((tot * M) / e)` THEN
  ABBREV_TAC `B = max (&1) ((tot * M) / e)` THEN
  SUBGOAL_THEN `&0 < B /\ tot * M <= e * B` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `a:beal_ns_aux` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD {i:num | i < m}) *
    (&(CARD {n:num | n < 2}) *
     (&(CARD(J:idx->bool)) *
      (&(CARD(G:(complex->complex)->bool)) * (M / B))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[CARD_NUMSEG_LT; REAL_ARITH `a * (b * (c * (g * (M / B)))) = ((a *
      (b * (c * g))) * M) / B`; REAL_LE_LDIV_EQ]] THEN
  ASM_REWRITE_TAC[beal_ns_signals_star] THEN
  MATCH_MP_TAC BEAL_NS_FEE_SUM_BOUND THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_WP_TEST_SUM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_NS_FEE_SUM_BOUND THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_WP_TEST_SUM] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_NS_FEE_SUM_BOUND THEN
  ASM_REWRITE_TAC[BEAL_WP_TEST_SUM] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_NS_FEE_SUM_BOUND THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `sg:complex->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_WIN; BEAL_NS_SIGNALS_AUX_WIN; beal_wp_test_win;
    BEAL_WP_TEST_FEE_RUN; beal_wp_cmd_fee; beal_ns_signals_aux_win;
    BEAL_NS_SIGNALS_ROW_WIN_CLAUSES; BEAL_BAND_SCALE; BEAL_BAND_WIDTH_SCALE] THEN
  ABBREV_TAC `bd = beal_ns_aux_d a (i:num)` THEN
  SUBGOAL_THEN
   `(kappa * beal_band_lo bd) / (kappa * beal_band_hi bd) = z`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      free_in `z:real` (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPEC `bd:beal_band` BEAL_BAND_HI_POS) THEN
    UNDISCH_TAC `&0 < kappa` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  EXPAND_TAC "M" THEN MATCH_MP_TAC BEAL_NS_STAR_FEE_TERM THEN
  ASM_REWRITE_TAC[BEAL_BAND_WIDTH_POS; BEAL_NS_WIN_RMS_BOUNDS] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      free_in `B:real` (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `inv(beal_band_lo bd)` THEN
    ASM_SMT_TAC[beal_band_width; real_div; REAL_LE_INV_EQ;
      BEAL_BAND_HI_POS; REAL_LE_INV2];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_NS_AUX_ADMITS; BEAL_NS_ADMITS_IN; REAL_LE_MUL; BEAL_BAND_HI_POS;
    REAL_MUL_LNEG; BEAL_NS_ADMITS_SMALL]);;

type_invention_error := false;;
