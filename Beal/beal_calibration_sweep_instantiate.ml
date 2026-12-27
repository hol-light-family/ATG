(* ========================================================================= *)
(* The instantiation of the sweep protocol: an unramified sweep prime, the   *)
(* tile noise (one residue class modulo the square of the prime, played by   *)
(* its reduced representative), the band that contains all slots, first      *)
(* consequences of the requirements beal_cal_sweep_data_valid, the norm      *)
(* bound for the noisy outputs, the error term and the noise estimate.       *)
(*                                                                           *)
(* The constants and theorems (prefix beal_cal_sweep_data).                  *)
(*   BEAL_CAL_SWEEP_DATA_PRIME_UNRAMIFIED   an unramified sweep prime, for   *)
(*                                          all sufficiently large rates     *)
(*   beal_cal_sweep_data_tile k v           the tile noise                   *)
(*   BEAL_CAL_SWEEP_DATA_TILE_CLAUSES       its components                   *)
(*   BEAL_CAL_SWEEP_DATA_TILE               it is a noise                    *)
(*   beal_cal_sweep_data_span g             the band that contains all slots *)
(*   BEAL_CAL_SWEEP_DATA_SPAN               its ends                         *)
(*   BEAL_CAL_SWEEP_DATA_SPAN_SIMPLE        its upper end is at most the     *)
(*                                          prime times its lower end        *)
(*   BEAL_CAL_SWEEP_DATA_VALID_SLOT_LE, _VALID_SLOT_DISJOINT,                *)
(*   _VALID_SLOT_INJECTIVE, _VALID_SPACIOUS, _VALID_BASE_LE_TOP              *)
(*                                          consequences of the requirements *)
(*   BEAL_CAL_SWEEP_DATA_VALID_MIX_NORM     the norm bound for the noisy     *)
(*                                          outputs                          *)
(*   beal_cal_sweep_data_error k J sd g c e   the error term                 *)
(*   beal_cal_sweep_data_noise_estimate (:A) (:I) k g                        *)
(*                                          the noise estimate               *)
(*   BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE_APPLY   its unfolding at a series    *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_sweep_protocol.ml,                *)
(* Beal/beal_calibration_sweep_prime.ml).                                    *)
(* - Generic in the field: k:K ring. A finite place is v IN                  *)
(*   tr_arith_fin_place k, its residue prime tr_arith_fin_place_res_prime k  *)
(*   v; the discriminant as an element of K is ring_of_int k                 *)
(*   (number_field_discriminant k) (the term of                              *)
(*   Beal/beal_jet_bounds_jet_laws.ml), and unramified is stated as: the     *)
(*   absolute value tr_arith_fin_place_abv k v of the discriminant is &1;    *)
(*   for all sufficiently large rates g is ?g0. !g. beal_rate_le g0 g ==> .. *)
(* - The tile noise is the pair (alpha,play) with alpha = ring_carrier       *)
(*   (beal_stap_mod_ring k (p EXP 2)), the residue ring on codes of the      *)
(*   sector tap files (it is ring_carrier (beal_sm_sweep_tile k v) after     *)
(*   unfolding the constant of Beal/beal_jet_bounds_jet_laws.ml), and        *)
(*   play = beal_stap_mod_rep k d w (p EXP 2), the representative of a coded *)
(*   class (Beal/beal_sector_tap_support_mod_rep.ml), with d the degree and  *)
(*   w the basis term of beal_cal_sweep_prime_ok (the @-term of              *)
(*   BEAL_CAL_SWEEP_BASIS): then BEAL_CAL_SWEEP_PRIME_OK_SMALL applies to    *)
(*   play through BEAL_STAP_MOD_REP_CLASS.                                   *)
(* - Slots: the band of the slot of the rebate of j is                       *)
(*   beal_packet_slot_band (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd *)
(*   j)); a band as a set is beal_band_set; the injectivity of the slot of   *)
(*   the rebate of j is stated on J.                                         *)
(* - An embedding of K into the complex numbers is sg IN                     *)
(*   complex_embeddings k (as in BEAL_CAL_SWEEP_PRIME_OK_SMALL and           *)
(*   beal_packet_stage_tame; the form in which                               *)
(*   Beal/beal_calibration_sweep_noise.ml needs                              *)
(*   BEAL_CAL_SWEEP_DATA_VALID_MIX_NORM).                                    *)
(* - beal_cal_sweep_data_error is literally the bracket of                   *)
(*   BEAL_CAL_SWEEP_DATA_DITHER_TEST_PRICE                                   *)
(*   (Beal/beal_calibration_sweep_bookkeeping.ml), so that                   *)
(*   Beal/beal_calibration_sweep_reduction.ml folds it with the definition.  *)
(* - beal_cal_sweep_data_noise_estimate quantifies over the series inside a  *)
(*   definition: the predicate has the two types of the series as phantom    *)
(*   arguments (the pattern of beal_stap_sweep_entropy (:A) (:I) k d, whose  *)
(*   types it shares in Beal/beal_calibration_sweep_noise.ml); the index     *)
(*   sets A, J are finite sets of idx. The series are those whose            *)
(*   ultrafilter is not closed under countable intersections:                *)
(*   ~beal_countable_inter_filter (FST L).                                   *)
(* - The consequences of the requirements have no typing hypothesis beyond   *)
(*   beal_cal_sweep_data_valid (BEAL_CAL_SWEEP_DATA_VALID_SLOT_LE,           *)
(*   _VALID_SLOT_DISJOINT, _VALID_SLOT_INJECTIVE for j IN J;                 *)
(*   _VALID_SPACIOUS, _VALID_BASE_LE_TOP), and _SPAN_SIMPLE has only         *)
(*   beal_cal_sweep_prime_ok. _VALID_MIX_NORM has the full typing:           *)
(*   number_field k, FINITE A, the sweep datum, the place.                   *)
(* - BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE_APPLY unfolds the definition; the    *)
(*   name BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE is that of a theorem of         *)
(*   Beal/beal_calibration_sweep_noise.ml.                                   *)
(* Inputs: Beal/beal_calibration_sweep_protocol.ml,                          *)
(* Beal/beal_calibration_sweep_prime.ml, the support file                    *)
(* Beal/beal_sector_tap_support_mod_rep.ml (beal_stap_mod_rep, the           *)
(* representative of a coded residue class: the encoding of the tile needs   *)
(* it), and Tensor/tr_arith_place_value.ml                                   *)
(* (TR_ARITH_FIN_PLACE_EVENTUALLY_ONE). Arithmetic priority: real.           *)
(* Natural-number binders (q, i) annotated.                                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_protocol.ml";;
needs "Beal/beal_calibration_sweep_prime.ml";;
needs "Beal/beal_sector_tap_support_mod_rep.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An unramified sweep prime.                                                *)
(* ------------------------------------------------------------------------- *)

(* We can insist on an unramified prime *)
let BEAL_CAL_SWEEP_DATA_PRIME_UNRAMIFIED = prove
 (`!k:K ring.
        number_field k
        ==> ?g0. !g. beal_rate_le g0 g
                     ==> ?v. v IN tr_arith_fin_place k /\
                             tr_arith_fin_place_abv k v
                               (ring_of_int k (number_field_discriminant k)) =
                             &1 /\
                             beal_cal_sweep_prime_ok k g v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `ring_of_int (k:K ring) (number_field_discriminant k)`]
    TR_ARITH_FIN_PLACE_EVENTUALLY_ONE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO; number_field;
     RING_OF_INT_EQ_0_CHAR_0];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPEC `tr_arith_fin_place_res_prime (k:K ring)` o
    MATCH_MP FINITE_IMAGE) THEN
  REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_CAL_SWEEP_PRIME_EXISTS]);;

(* ------------------------------------------------------------------------- *)
(* Tile noise.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The tile noise: one residue class mod the square; the representative is   *)
(* taken in the basis term of beal_cal_sweep_prime_ok                        *)
let beal_cal_sweep_data_tile = new_definition
 `beal_cal_sweep_data_tile (k:K ring) (v:K->bool) =
    ((ring_carrier
        (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)),
      beal_stap_mod_rep k
        (extension_degree (subfield_generated k {},k) I)
        (@w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
               (extension_degree (subfield_generated k {},k) I) w)
        (tr_arith_fin_place_res_prime k v EXP 2)):beal_cal_sweep_data_noise)`;;

(* The components of the tile noise *)
let BEAL_CAL_SWEEP_DATA_TILE_CLAUSES = prove
 (`!(k:K ring) v.
        beal_cal_sweep_data_noise_alpha (beal_cal_sweep_data_tile k v) =
        ring_carrier
          (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)) /\
        beal_cal_sweep_data_noise_play (beal_cal_sweep_data_tile k v) =
        beal_stap_mod_rep k
          (extension_degree (subfield_generated k {},k) I)
          (@w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                 (extension_degree (subfield_generated k {},k) I) w)
          (tr_arith_fin_place_res_prime k v EXP 2)`,
  REWRITE_TAC[beal_cal_sweep_data_tile; BEAL_CAL_SWEEP_DATA_NOISE_CLAUSES]);;

(* The tile noise is a noise *)
let BEAL_CAL_SWEEP_DATA_TILE = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> beal_cal_sweep_data_is_noise k (beal_cal_sweep_data_tile k v)`,
  ASM_SMT_TAC[EXP_EQ_0; TR_ARITH_FIN_PLACE_RES_PRIME; PRIME_0;
    beal_cal_sweep_data_is_noise; BEAL_CAL_SWEEP_DATA_TILE_CLAUSES;
    RING_CARRIER_NONEMPTY; BEAL_STAP_MOD_RING_FINITE; BEAL_STAP_MOD_REP;
    BEAL_CAL_SWEEP_BASIS]);;

(* ------------------------------------------------------------------------- *)
(* The containing band.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The span: the band that contains all slots *)
let beal_cal_sweep_data_span = new_definition
 `beal_cal_sweep_data_span (g:beal_rate) =
    beal_band_mk (exp (--(beal_rate_r g (&70000))))
                 (exp (beal_rate_r g (&70000)))`;;

(* The ends of the span *)
let BEAL_CAL_SWEEP_DATA_SPAN = prove
 (`!g. beal_band_lo (beal_cal_sweep_data_span g) =
       exp (--(beal_rate_r g (&70000))) /\
       beal_band_hi (beal_cal_sweep_data_span g) =
       exp (beal_rate_r g (&70000))`,
  ASM_SMT_TAC[beal_cal_sweep_data_span; BEAL_BAND_MK; REAL_EXP_POS_LT;
    REAL_EXP_MONO_LT; BEAL_RATE_R_POS]);;

let BEAL_CAL_SWEEP_DATA_SPAN_SIMPLE = prove
 (`!(k:K ring) g v.
        beal_cal_sweep_prime_ok k g v
        ==> beal_band_hi (beal_cal_sweep_data_span g) <=
            &(tr_arith_fin_place_res_prime k v) *
            beal_band_lo (beal_cal_sweep_data_span g)`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_PRIME_OK_HI; BEAL_CAL_SWEEP_DATA_SPAN]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the requirements beal_cal_sweep_data_valid.               *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_SWEEP_DATA_VALID_SLOT_LE = prove
 (`!(k:K ring) q A J sd g j.
        beal_cal_sweep_data_valid k q A J sd g /\ j IN J
        ==> beal_band_le
              (beal_packet_slot_band
                 (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)))
              (beal_cal_sweep_data_span g)`,
  ASM_SMT_TAC[BEAL_BAND_LE_IFF; BEAL_CAL_SWEEP_DATA_SPAN;
    BEAL_CAL_SWEEP_DATA_VALID_FREQ_LO; BEAL_CAL_SWEEP_DATA_VALID_FREQ_HI]);;

let BEAL_CAL_SWEEP_DATA_VALID_SLOT_DISJOINT = prove
 (`!(k:K ring) q A J sd g j j'.
        beal_cal_sweep_data_valid k q A J sd g /\
        j IN J /\ j' IN J /\ ~(j = j') /\
        beal_packet_slot_sigma
          (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j)) =
        beal_packet_slot_sigma
          (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j'))
        ==> DISJOINT
              (beal_band_set
                 (beal_packet_slot_band
                    (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j))))
              (beal_band_set
                 (beal_packet_slot_band
                    (beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j'))))`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_VALID_APART; DISJOINT; BEAL_BAND_MEM_IFF]);;

let BEAL_CAL_SWEEP_DATA_VALID_SLOT_INJECTIVE = prove
 (`!(k:K ring) q A J sd g j j'.
        beal_cal_sweep_data_valid k q A J sd g /\ j IN J /\ j' IN J /\
        beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j) =
        beal_cal_rebate_slot (beal_cal_sweep_data_reb sd j')
        ==> j = j'`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_VALID_SLOT_DISJOINT) THEN
  ASM_REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  MESON_TAC[BEAL_BAND_LO_MEM]);;

let BEAL_CAL_SWEEP_DATA_VALID_SPACIOUS = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> &4 * beal_rate_r g (&12000) <= beal_cal_sweep_data_top sd`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_TOP) THEN
  TRANS_TAC REAL_LE_TRANS
   `beal_rate_r g (&1) * beal_rate_r g (&12000)` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; BEAL_RATE_R_POS; BEAL_RATE_BIG;
    BEAL_RATE_R_ADD; BEAL_RATE_R_MONOTONE]);;

let BEAL_CAL_SWEEP_DATA_VALID_BASE_LE_TOP = prove
 (`!(k:K ring) q A J sd g.
        beal_cal_sweep_data_valid k q A J sd g
        ==> beal_cal_sweep_data_base sd <= beal_cal_sweep_data_top sd`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_VALID_TOP; BEAL_CAL_SWEEP_DATA_VALID_BASE;
    BEAL_RATE_R_MONOTONE]);;

let BEAL_CAL_SWEEP_DATA_VALID_MIX_NORM = prove
 (`!(k:K ring) q A J sd g v sg (i:num) y a.
        number_field k /\ FINITE A /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        v IN tr_arith_fin_place k /\ beal_cal_sweep_prime_ok k g v /\
        sg IN complex_embeddings k /\ i < q /\
        y IN beal_cal_sweep_data_assign q A sd (beal_cal_sweep_data_tile k v) /\
        a IN A
        ==> norm (sg (beal_cal_sweep_data_mix k q A sd
                        (beal_cal_sweep_data_tile k v) i y a)) <=
            exp (&2 * beal_packet_leaf_width k q
                        (beal_packet_leaf (beal_cal_sweep_data_p sd) a) +
                 (beal_rate_r g (&10) + &1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_sweep_data_mix] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND o
    REWRITE_RULE[beal_cal_sweep_data_assign]) THEN
  SUBGOAL_THEN `~(tr_arith_fin_place_res_prime (k:K ring) v EXP 2 = 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0; TR_ARITH_FIN_PLACE_RES_PRIME; PRIME_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `x1 = beal_cal_sweep_data_output (k:K ring) q A sd i (ixfst y) a` THEN
  ABBREV_TAC
   `x2 = beal_cal_sweep_data_noise_vec q A
           (beal_cal_sweep_data_tile (k:K ring) v) i (ixsnd y) a` THEN
  SUBGOAL_THEN
   `(x1:K) IN ring_carrier (ring_of_integers k) /\
    (x2:K) IN ring_carrier (ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_OUTPUT; BEAL_CAL_SWEEP_DATA_NOISE_VEC;
     BEAL_CAL_SWEEP_DATA_TILE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((sg:K->complex) x1) <=
    exp(&2 * beal_packet_leaf_width (k:K ring) q
               (beal_packet_leaf (beal_cal_sweep_data_p sd) a) +
        beal_rate_r g (&10))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cal_sweep_data_output; beal_packet_out;
     BEAL_PACKET_STAGE_TAME_OUTPUT; BEAL_CAL_SWEEP_DATA_VALID_TAME;
     BEAL_PACKET_LETTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((sg:K->complex) x2) <= exp(beal_rate_r g (&490000))`
  ASSUME_TAC THENL
   [EXPAND_TAC "x2" THEN
    REWRITE_TAC[beal_cal_sweep_data_noise_vec;
                BEAL_CAL_SWEEP_DATA_TILE_CLAUSES] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `extension_degree (subfield_generated (k:K ring) {},k) I`;
      `(@w. free_basis (integer_ring,ring_of_integers (k:K ring))
              (ring_of_int k)
              (extension_degree (subfield_generated k {},k) I) w)`;
      `tr_arith_fin_place_res_prime (k:K ring) v EXP 2`;
      `ixapp (ixprod (ixnums q) A) (ixsnd y) (ixpair (Ixn i) a)`]
     BEAL_STAP_MOD_REP_CLASS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`ixprod (ixnums q) A`;
        `\p:idx. beal_cal_sweep_data_noise_alpha
                   (beal_cal_sweep_data_tile (k:K ring) v)`;
        `ixsnd(y:idx)`; `ixpair (Ixn i) a`] TR_BASIC_IXAPP_IN_IXPI) THEN
      ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
        TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IN_IXNUMS;
        BEAL_CAL_SWEEP_DATA_TILE_CLAUSES];
      ASM_SMT_TAC[BEAL_CAL_SWEEP_PRIME_OK_SMALL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:K->complex)(ring_add (ring_of_integers k) x1 x2) = sg x1 + sg x2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES;
      RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:idx` o
    MATCH_MP BEAL_CAL_SWEEP_DATA_VALID_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `wd = beal_packet_leaf_width (k:K ring) q
           (beal_packet_leaf (beal_cal_sweep_data_p sd) a)` THEN
  SUBGOAL_THEN
   `exp (beal_rate_r g (&490000)) <= exp (&2 * wd + beal_rate_r g (&10))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_MONO_LE; BEAL_RATE_R_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `a + b + &1 = (a + b) + &1`] THEN
  ONCE_REWRITE_TAC[REAL_EXP_ADD] THEN
  MP_TAC(ISPECL [`(sg:K->complex) x1`; `(sg:K->complex) x2`]
    NORM_TRIANGLE) THEN
  SUBGOAL_THEN
   `&2 * exp (&2 * wd + beal_rate_r g (&10)) <=
    exp (&2 * wd + beal_rate_r g (&10)) * exp (&1)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The error and the noise estimate.                                         *)
(* ------------------------------------------------------------------------- *)

(* The error term (the bracket of BEAL_CAL_SWEEP_DATA_DITHER_TEST_PRICE) *)
let beal_cal_sweep_data_error = new_definition
 `beal_cal_sweep_data_error (k:K ring) (J:idx->bool)
                            (sd:beal_cal_sweep_data) (g:beal_rate)
                            (c:real) (e:real) =
    beal_rate_r g (-- &9000000) *
    (&(extension_degree (subfield_generated k {},k) I) *
     beal_rate_r g (&600000)) +
    (beal_rate_r g (&6000) + beal_rate_r g (-- &9000000)) * c +
    &(CARD J) *
    (&8 * beal_angle_eta (beal_packet_angle (beal_cal_sweep_data_p sd)) *
     (beal_cal_sweep_data_top sd - beal_cal_sweep_data_base sd)) +
    e / beal_angle_omega (beal_packet_angle (beal_cal_sweep_data_p sd))`;;

(* The noise estimate: the entropy part of the estimate: noisy taps with     *)
(* acceptable errors. The types of the series are phantom arguments.         *)
let beal_cal_sweep_data_noise_estimate = new_definition
 `beal_cal_sweep_data_noise_estimate (aty:A->bool) (ity:I->bool)
                                     (k:K ring) (g:beal_rate) <=>
    !(q:num) A J sd v (L:beal_series).
        FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        v IN tr_arith_fin_place k /\ beal_cal_sweep_prime_ok k g v /\
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L)
        ==> ?c e. &0 <= c /\
                  beal_cal_sweep_data_error k J sd g c e <=
                  beal_rate_r g (&7500) /\
                  beal_cal_sweep_data_noise_bound L k q A sd
                    (beal_cal_sweep_data_tile k v) c e`;;

(* The unfolding of beal_cal_sweep_data_noise_estimate at a series *)
let BEAL_CAL_SWEEP_DATA_NOISE_ESTIMATE_APPLY = prove
 (`!(k:K ring) g (q:num) A J sd v (L:beal_series).
        beal_cal_sweep_data_noise_estimate (:A) (:I) k g /\
        FINITE A /\ FINITE J /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_valid k q A J sd g /\
        v IN tr_arith_fin_place k /\ beal_cal_sweep_prime_ok k g v /\
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L)
        ==> ?c e. &0 <= c /\
                  beal_cal_sweep_data_error k J sd g c e <=
                  beal_rate_r g (&7500) /\
                  beal_cal_sweep_data_noise_bound L k q A sd
                    (beal_cal_sweep_data_tile k v) c e`,
  ASM_SMT_TAC[beal_cal_sweep_data_noise_estimate]);;

type_invention_error := false;;
