(* ========================================================================= *)
(* Families of signal pairs with depths on an environment, for the neutral   *)
(* substitution: the exact taps of the two coordinates of every signal,      *)
(* lowered by a common offset, and the taps of the two rows of a flag.       *)
(*                                                                           *)
(*   :beal_ns_signals              = beal_cut#(idx->idx->K#K)#(idx->real),   *)
(*                                 the triple (cut,y,t); validity            *)
(*                                 beal_ns_signals k A J Y                   *)
(*   beal_ns_signals_cut Y, _y Y, _t Y                                       *)
(*                                 the components of Y                       *)
(*   beal_ns_signals_large k s J Y the depths are large for the input s      *)
(*   beal_ns_signals_arg A Y j i   the exact tap of the coordinate i of the  *)
(*                                 signal j                                  *)
(*   beal_ns_signals_flag_arg k A Y fl j i                                   *)
(*                                 the exact tap of the row i of the flag,   *)
(*                                 applied to the signal j                   *)
(*   beal_ns_signals_taps k A J Y d                                          *)
(*                                 the exact taps, lowered by a common       *)
(*                                 offset d                                  *)
(*   beal_ns_signals_flag_taps k A J Y fl                                    *)
(*                                 the flagged exact taps                    *)
(*                                                                           *)
(* Theorems: BEAL_NS_SIGNALS_CLAUSES, _TUPLE (the tuple), _Y_INTEGER,        *)
(* _TYPED (the two conditions of validity), _ARG_CLAUSES, _FLAG_ARG_CLAUSES  *)
(* (the components of the two taps), _ARG, _FLAG_ARG, _TAPS, _FLAG_TAPS      *)
(* (typing of the operations), _ONLY_TAPS (the sum of the exact taps is a    *)
(* test of taps only), BEAL_NS_TEST_ALL_SUM (a property of all the valid     *)
(* summands holds for the sum, for an arbitrary index set: a lemma on        *)
(* Beal/beal_window_price_test.ml).                                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - K is the TYPE of the number field, k:K ring with number_field k, as in  *)
(*   Beal/beal_window_price_test.ml (its type abbreviations and this one     *)
(*   contain the type variable K). With an input s:beal_input of             *)
(*   Beal/beal_spectral.ml the field is a subfield of the complex numbers,   *)
(*   and K is complex: beal_ns_signals_large is defined at that type only.   *)
(*   In a statement at the type complex the abbreviation cannot annotate a   *)
(*   variable; the type of Y is inferred from the constants.                 *)
(* - The environment is A:beal_env, with its carrier                         *)
(*   beal_cone_env_carrier A; the index set of a family is a set             *)
(*   J:idx->bool (FINITE J is a hypothesis where it is needed; no statement  *)
(*   of this file needs it).                                                 *)
(* - A signal is a PAIR, as the rows of Beal/beal_spectral.ml: the           *)
(*   component y is y:idx->idx->K#K, and y j a is the pair of the two        *)
(*   coordinates of the signal j at a. The index i of beal_ns_signals_arg    *)
(*   and beal_ns_signals_flag_arg is a number i:num (i < 2, as the batch     *)
(*   coordinate of Beal/beal_packet.ml): the coordinate i of a pair z is     *)
(*   (if i = 0 then FST z else SND z), and a sum over the two coordinates    *)
(*   is over the set {i | i < 2}.                                            *)
(* - A family is a TUPLE with a validity predicate (for an explicit triple:  *)
(*   BEAL_NS_SIGNALS_TUPLE). The conjuncts of the predicate are the type of  *)
(*   y (values in the integers of K, for j IN J and a in the carrier) and    *)
(*   the typing of y j by beal_cone_env_typed (BEAL_NS_SIGNALS_TYPED). The   *)
(*   tuple is NOT normalized: y and t are only applied, at j IN J and at     *)
(*   points of the carrier (the taps are built with beal_wp_tap_mk, which    *)
(*   restricts to the carrier).                                              *)
(* - The flag rows: the row i of a flag fl is beal_spectral_flag_alpha fl    *)
(*   for i = 0 and beal_spectral_flag_beta fl otherwise (pairs of            *)
(*   integers), and the signal of beal_ns_signals_flag_arg is written in     *)
(*   the ring O = ring_of_integers k with the casts ring_of_int O, as        *)
(*   beal_cal_flag_val of Beal/beal_calibration_primed.ml: for the row       *)
(*   (r0,r1) and the pair (y0,y1) = y j a it is                              *)
(*     ring_add O (ring_mul O (ring_of_int O r0) y0)                         *)
(*                (ring_mul O (ring_of_int O r1) y1).                        *)
(* - Sums of tests are beal_wp_test_sum k A J f: valid tests for all         *)
(*   arguments, the sums of the summands when J is finite and the summands   *)
(*   are valid (BEAL_NS_SIGNALS_ARG, _FLAG_ARG with BEAL_WP_TEST_TAP).       *)
(* - beal_ns_signals_large has the arguments k (for the set of the finite    *)
(*   places) and J.                                                          *)
(* - BEAL_NS_SIGNALS_ONLY_TAPS holds for ALL arguments (no validity of Y, no *)
(*   finiteness of J).                                                       *)
(* Inputs: Beal/beal_spectral.ml (:beal_flag, beal_spectral_flag_alpha,      *)
(* _beta, _w; :beal_input, beal_spectral_input_band, _flag),                 *)
(* Beal/beal_window_price_test.ml (taps, tests, their sums; with it          *)
(* Beal/beal_cut.ml, Beal/beal_band.ml, Beal/beal_cone_environment.ml).      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral.ml";;
needs "Beal/beal_window_price_test.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A family of signal pairs with depths: the triple (cut,y,t).               *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_ns_signals",`:beal_cut#(idx->idx->K#K)#(idx->real)`);;

let beal_ns_signals_cut = new_definition
 `beal_ns_signals_cut (Y:beal_ns_signals) = FST Y`;;

(* The signals: y j a is the pair of the two coordinates of the signal j *)
let beal_ns_signals_y = new_definition
 `beal_ns_signals_y (Y:beal_ns_signals) = FST(SND Y)`;;

let beal_ns_signals_t = new_definition
 `beal_ns_signals_t (Y:beal_ns_signals) = SND(SND Y)`;;

(* Y is a valid family. The conjuncts: the type of y (values in the          *)
(* integers of K); the typing of y j (beal_cone_env_typed).                  *)
let beal_ns_signals = new_definition
 `beal_ns_signals (k:K ring) (A:beal_env) (J:idx->bool) (Y:beal_ns_signals) <=>
    (!j a. j IN J /\ a IN beal_cone_env_carrier A
           ==> FST(beal_ns_signals_y Y j a) IN
               ring_carrier (ring_of_integers k) /\
               SND(beal_ns_signals_y Y j a) IN
               ring_carrier (ring_of_integers k)) /\
    (!j. j IN J
         ==> beal_cone_env_typed A (beal_cut_i (beal_ns_signals_cut Y))
                                   (beal_ns_signals_y Y j))`;;

(* The components of an explicit family *)
let BEAL_NS_SIGNALS_CLAUSES = prove
 (`!c (y:idx->idx->K#K) t.
        beal_ns_signals_cut (c,y,t) = c /\
        beal_ns_signals_y (c,y,t) = y /\
        beal_ns_signals_t (c,y,t) = t`,
  REWRITE_TAC[beal_ns_signals_cut; beal_ns_signals_y; beal_ns_signals_t]);;

(* The validity of an explicit family *)
let BEAL_NS_SIGNALS_TUPLE = prove
 (`!(k:K ring) A J c y t.
        beal_ns_signals k A J (c,y,t) <=>
        (!j a. j IN J /\ a IN beal_cone_env_carrier A
               ==> FST(y j a) IN ring_carrier (ring_of_integers k) /\
                   SND(y j a) IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN J ==> beal_cone_env_typed A (beal_cut_i c) (y j))`,
  REWRITE_TAC[beal_ns_signals; BEAL_NS_SIGNALS_CLAUSES]);;

(* The type of the component y: values in the integers of K *)
let BEAL_NS_SIGNALS_Y_INTEGER = prove
 (`!(k:K ring) A J Y j a.
        beal_ns_signals k A J Y /\ j IN J /\ a IN beal_cone_env_carrier A
        ==> FST(beal_ns_signals_y Y j a) IN
            ring_carrier (ring_of_integers k) /\
            SND(beal_ns_signals_y Y j a) IN
            ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_ns_signals]);;

let BEAL_NS_SIGNALS_TYPED = prove
 (`!(k:K ring) A J Y j.
        beal_ns_signals k A J Y /\ j IN J
        ==> beal_cone_env_typed A (beal_cut_i (beal_ns_signals_cut Y))
                                  (beal_ns_signals_y Y j)`,
  SIMP_TAC[beal_ns_signals]);;

(* ------------------------------------------------------------------------- *)
(* Large depths, the taps of the coordinates and of the rows of a flag.      *)
(* ------------------------------------------------------------------------- *)

(* The depths are large for the input s (s an input: the field is inside     *)
(* the complex numbers; v ranges over the finite places of k)                *)
let beal_ns_signals_large = new_definition
 `beal_ns_signals_large (k:complex ring) (s:beal_input) (J:idx->bool)
                        (Y:beal_cut#(idx->idx->complex#complex)#(idx->real)) <=>
    (!j. j IN J
         ==> beal_band_width (beal_spectral_input_band s) <=
             beal_ns_signals_t Y j) /\
    (!j v. j IN J /\ v IN tr_arith_fin_place k
           ==> beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <=
               beal_ns_signals_t Y j)`;;

(* The exact tap of the coordinate i of the signal j *)
let beal_ns_signals_arg = new_definition
 `beal_ns_signals_arg (A:beal_env) (Y:beal_ns_signals) (j:idx) (i:num) =
    beal_wp_tap_mk A (beal_ns_signals_cut Y)
      (\a. if i = 0 then FST(beal_ns_signals_y Y j a)
           else SND(beal_ns_signals_y Y j a)) 0`;;

(* The exact tap of the row i of the flag, applied to the signal j *)
let beal_ns_signals_flag_arg = new_definition
 `beal_ns_signals_flag_arg (k:K ring) (A:beal_env) (Y:beal_ns_signals)
                           (fl:beal_flag) (j:idx) (i:num) =
    beal_wp_tap_mk A (beal_ns_signals_cut Y)
      (\a. ring_add (ring_of_integers k)
             (ring_mul (ring_of_integers k)
                (ring_of_int (ring_of_integers k)
                   (FST(if i = 0 then beal_spectral_flag_alpha fl
                        else beal_spectral_flag_beta fl)))
                (FST(beal_ns_signals_y Y j a)))
             (ring_mul (ring_of_integers k)
                (ring_of_int (ring_of_integers k)
                   (SND(if i = 0 then beal_spectral_flag_alpha fl
                        else beal_spectral_flag_beta fl)))
                (SND(beal_ns_signals_y Y j a)))) 0`;;

(* The exact taps, lowered by a common offset d *)
let beal_ns_signals_taps = new_definition
 `beal_ns_signals_taps (k:K ring) (A:beal_env) (J:idx->bool)
                       (Y:beal_ns_signals) (d:real) =
    beal_wp_test_sum k A J
      (\j. beal_wp_test_sum k A {i:num | i < 2}
             (\i. beal_wp_test_tap (beal_ns_signals_arg A Y j i)
                                   (beal_ns_signals_t Y j - d)))`;;

(* The flagged exact taps *)
let beal_ns_signals_flag_taps = new_definition
 `beal_ns_signals_flag_taps (k:K ring) (A:beal_env) (J:idx->bool)
                            (Y:beal_ns_signals) (fl:beal_flag) =
    beal_wp_test_sum k A J
      (\j. beal_wp_test_sum k A {i:num | i < 2}
             (\i. beal_wp_test_tap (beal_ns_signals_flag_arg k A Y fl j i)
                    (beal_ns_signals_t Y j +
                     (if i = 0 then beal_spectral_flag_w fl / &2
                      else --(beal_spectral_flag_w fl / &2)))))`;;

(* The components of the tap beal_ns_signals_arg A Y j i *)
let BEAL_NS_SIGNALS_ARG_CLAUSES = prove
 (`!A (Y:beal_ns_signals) j i.
        beal_wp_tap_cut (beal_ns_signals_arg A Y j i) =
        beal_ns_signals_cut Y /\
        beal_wp_tap_x (beal_ns_signals_arg A Y j i) =
        RESTRICTION (beal_cone_env_carrier A)
          (\a. if i = 0 then FST(beal_ns_signals_y Y j a)
               else SND(beal_ns_signals_y Y j a)) /\
        beal_wp_tap_m (beal_ns_signals_arg A Y j i) = 0`,
  REWRITE_TAC[beal_ns_signals_arg; BEAL_WP_TAP_MK_CLAUSES]);;

(* The type of beal_ns_signals_arg: a tap, for every i *)
let BEAL_NS_SIGNALS_ARG = prove
 (`!(k:K ring) A J Y j i.
        beal_ns_signals k A J Y /\ j IN J
        ==> beal_wp_tap k A (beal_ns_signals_arg A Y j i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_ns_signals_arg] THEN
  ASM_SMT_TAC[BEAL_WP_TAP_MK; BEAL_NS_SIGNALS_Y_INTEGER; BEAL_NS_SIGNALS_TYPED;
    BEAL_CONE_ENV_TYPED_POST]);;

(* The components of the tap beal_ns_signals_flag_arg k A Y fl j i *)
let BEAL_NS_SIGNALS_FLAG_ARG_CLAUSES = prove
 (`!(k:K ring) A Y fl j i.
        beal_wp_tap_cut (beal_ns_signals_flag_arg k A Y fl j i) =
        beal_ns_signals_cut Y /\
        beal_wp_tap_x (beal_ns_signals_flag_arg k A Y fl j i) =
        RESTRICTION (beal_cone_env_carrier A)
          (\a. ring_add (ring_of_integers k)
                 (ring_mul (ring_of_integers k)
                    (ring_of_int (ring_of_integers k)
                       (FST(if i = 0 then beal_spectral_flag_alpha fl
                            else beal_spectral_flag_beta fl)))
                    (FST(beal_ns_signals_y Y j a)))
                 (ring_mul (ring_of_integers k)
                    (ring_of_int (ring_of_integers k)
                       (SND(if i = 0 then beal_spectral_flag_alpha fl
                            else beal_spectral_flag_beta fl)))
                    (SND(beal_ns_signals_y Y j a)))) /\
        beal_wp_tap_m (beal_ns_signals_flag_arg k A Y fl j i) = 0`,
  REWRITE_TAC[beal_ns_signals_flag_arg; BEAL_WP_TAP_MK_CLAUSES]);;

(* The type of beal_ns_signals_flag_arg: a tap, for every flag and every i *)
let BEAL_NS_SIGNALS_FLAG_ARG = prove
 (`!(k:K ring) A J Y fl j i.
        beal_ns_signals k A J Y /\ j IN J
        ==> beal_wp_tap k A (beal_ns_signals_flag_arg k A Y fl j i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_ns_signals_flag_arg] THEN
  MATCH_MP_TAC BEAL_WP_TAP_MK THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_NS_SIGNALS_Y_INTEGER; RING_ADD; RING_MUL; RING_OF_INT];
    MP_TAC(SPEC_ALL BEAL_NS_SIGNALS_TYPED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPEC
     `\v:K#K. ring_add (ring_of_integers k)
                (ring_mul (ring_of_integers k)
                   (ring_of_int (ring_of_integers k)
                      (FST(if i = 0 then beal_spectral_flag_alpha fl
                           else beal_spectral_flag_beta fl)))
                   (FST v))
                (ring_mul (ring_of_integers k)
                   (ring_of_int (ring_of_integers k)
                      (SND(if i = 0 then beal_spectral_flag_alpha fl
                           else beal_spectral_flag_beta fl)))
                   (SND v))` o
      MATCH_MP BEAL_CONE_ENV_TYPED_POST) THEN
    REWRITE_TAC[]]);;

(* The type of beal_ns_signals_taps: a test, for all arguments *)
let BEAL_NS_SIGNALS_TAPS = prove
 (`!(k:K ring) A J Y d. beal_wp_test k A (beal_ns_signals_taps k A J Y d)`,
  REWRITE_TAC[beal_ns_signals_taps; BEAL_WP_TEST_SUM]);;

(* The type of beal_ns_signals_flag_taps: a test, for all arguments *)
let BEAL_NS_SIGNALS_FLAG_TAPS = prove
 (`!(k:K ring) A J Y fl.
        beal_wp_test k A (beal_ns_signals_flag_taps k A J Y fl)`,
  REWRITE_TAC[beal_ns_signals_flag_taps; BEAL_WP_TEST_SUM]);;

(* For an arbitrary index set: a property of all the valid summands holds    *)
(* for the sum (a lemma on Beal/beal_window_price_test.ml;                   *)
(* BEAL_WP_TEST_ALL_SUM there needs a finite set of valid tests)             *)
let BEAL_NS_TEST_ALL_SUM = prove
 (`!(k:K ring) A p (J:I->bool) f.
        (!j. j IN J /\ beal_wp_test k A (f j) ==> beal_wp_test_all p (f j))
        ==> beal_wp_test_all p (beal_wp_test_sum k A J f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_test_sum; beal_wp_test_monoid; beal_cone_csum] THEN
  MP_TAC(SPEC_ALL BEAL_WP_TEST_MONOID) THEN
  REWRITE_TAC[beal_wp_test_monoid] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_CSUM_NEUTRAL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_CSUM_MONOIDAL) THEN
  DISCH_THEN(MP_TAC o ISPEC
    `\t:beal_wp_test. beal_wp_test k A t /\ beal_wp_test_all p t` o
    MATCH_MP (INST_TYPE [`:I`,`:A`] ITERATE_CLOSED)) THEN
  ASM_REWRITE_TAC[BEAL_WP_TEST_ZERO; BEAL_WP_TEST_ALL_ZERO] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_cone_csum_op; BEAL_WP_TEST_ADD;
     BEAL_WP_TEST_ALL_ADD];
    ASM_SMT_TAC[]]);;

(* The exact taps are a test of taps only (for all arguments) *)
let BEAL_NS_SIGNALS_ONLY_TAPS = prove
 (`!(k:K ring) A J Y d. beal_wp_test_taps (beal_ns_signals_taps k A J Y d)`,
  ASM_SMT_TAC[beal_wp_test_taps; beal_ns_signals_taps; BEAL_NS_TEST_ALL_SUM;
    BEAL_WP_TEST_ALL_TAP]);;

type_invention_error := false;;
