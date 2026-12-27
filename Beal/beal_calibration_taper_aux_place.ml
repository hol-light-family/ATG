(* ========================================================================= *)
(* The auxiliary place of the taper: a rational prime that does not divide   *)
(* the discriminant is a radical element of the integers; an unramified      *)
(* finite place with a large residue prime at which a coordinate of x is a   *)
(* unit exists for every input.                                              *)
(*                                                                           *)
(*   BEAL_CAL_TAPER_RADICAL_OF_UNRAMIFIED  a prime that does not divide the  *)
(*                                         discriminant is radical           *)
(*   beal_cal_taper_aux k s v y            v is an auxiliary place of s with *)
(*                                         the coordinate y                  *)
(*   BEAL_CAL_TAPER_AUX_UNRAM, _AUX_SIMPLE, _AUX_LARGE, _AUX_UNIT            *)
(*                                         its four conditions               *)
(*   BEAL_CAL_TAPER_AUX_RADICAL, _AUX_UNIT_SLOT                              *)
(*                                         consequences                      *)
(*   BEAL_CAL_TAPER_EXISTS_AUX             an auxiliary place exists         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_CAL_TAPER_RADICAL_OF_UNRAMIFIED is for every number field: k:K     *)
(*   ring over the type variable K. beal_cal_taper_aux and the statements    *)
(*   about it depend on an input s and are at the type complex               *)
(*   (Beal/beal_spectral.ml).                                                *)
(* - That y is radical (for all n and x, y | x ^ n implies y | x) is         *)
(*   written out with ring_divides and ring_pow in ring_of_integers k; the   *)
(*   prime p as an element of the integers of k is ring_of_num               *)
(*   (ring_of_integers k) p; that p does not divide the discriminant is      *)
(*   ~(&p divides number_field_discriminant k) over the integers.            *)
(* - A finite place is v IN tr_arith_fin_place k; its absolute value is      *)
(*   tr_arith_fin_place_abv k v; its residue prime is                        *)
(*   tr_arith_fin_place_res_prime k v; the discriminant as an element of k   *)
(*   is ring_of_int k (number_field_discriminant k) (as                      *)
(*   BEAL_LOG_ROOT_DISC_CAST of Beal/beal_lib_log_root_disc.ml).             *)
(* - y is a code y IN ixnums 2 (Ixn 0 or Ixn 1); it is used as an index of   *)
(*   a letter and as a column of the matrix beal_spectral_input_l_ix s. The  *)
(*   coordinate y of the pair beal_spectral_input_x s is beal_cal_mat_vec2   *)
(*   (beal_spectral_input_x s) y, and the entry of the matrix in the row i   *)
(*   and the column y is beal_cal_mat_vec2 (beal_spectral_input_l_ix s i) y  *)
(*   (Beal/beal_calibration_support_matrix.ml).                              *)
(* - beal_cal_taper_aux is a conjunction of four conditions, with one        *)
(*   projection per condition. The logarithm of the residue prime is log     *)
(*   (the prime of a finite place is at least 2; the predicate is used for   *)
(*   places only).                                                           *)
(* - The action of the inverse of an element ta of the Galois group on x is  *)
(*   inverse ta x (Beal/beal_packet.ml).                                     *)
(* Inputs: Beal/beal_spectral.ml, Beal/beal_calibration_support_matrix.ml    *)
(* (beal_cal_mat_vec2).                                                      *)
(* The proofs use NUMBER_FIELD_DISCRIMINANT_DIVIDES of ANT/ramification.ml   *)
(* (for BEAL_CAL_TAPER_RADICAL_OF_UNRAMIFIED: no nilpotent in the quotient   *)
(* by p), TR_ARITH_FIN_PLACE_EVENTUALLY_ONE of                               *)
(* Tensor/tr_arith_place_value.ml (abv x = 1 for almost all places),         *)
(* TR_ARITH_P_PLACES_NONEMPTY of Tensor/tr_arith_place_below.ml (a place     *)
(* above every rational prime), BEAL_SPECTRAL_INPUT_SLOT_IX,                 *)
(* BEAL_SPECTRAL_INPUT_X_NE_ZERO and the infinitude of the primes.           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral.ml";;
needs "Beal/beal_calibration_support_matrix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CAL_TAPER_RADICAL_OF_UNRAMIFIED = prove
 (`!(k:K ring) (p:num).
        number_field k /\ prime p /\
        ~(&p divides number_field_discriminant k)
        ==> !(n:num) x.
              x IN ring_carrier (ring_of_integers k) /\
              ring_divides (ring_of_integers k)
                (ring_of_num (ring_of_integers k) p)
                (ring_pow (ring_of_integers k) x n)
              ==> ring_divides (ring_of_integers k)
                    (ring_of_num (ring_of_integers k) p) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`] NUMBER_FIELD_DISCRIMINANT_DIVIDES) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM; el 7 (CONJUNCTS RING_OF_INTEGERS)] THEN
  ABBREV_TAC
   `j = ideal_generated (ring_of_integers k) {ring_of_num k p:K}` THEN
  DISCH_TAC THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_SMT_TAC[ring_pow; RING_DIVIDES_TRANS; RING_DIVIDES_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (j:K->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_coset (ring_of_integers k) j (x:K)`) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
  SUBGOAL_THEN
   `!y:K. ring_divides (ring_of_integers k) (ring_of_num k p) y <=> y IN j`
  ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN
    MP_TAC(ISPECL [`ring_of_integers k:K ring`; `p:num`] RING_OF_NUM) THEN
    SIMP_TAC[RING_OF_INTEGERS; IDEAL_GENERATED_SING; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ring_nilpotent] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN ASM_SMT_TAC[RING_HOMOMORPHISM_POW; QUOTIENT_RING_0;
    RING_COSET_EQ_IDEAL; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary place.                                                      *)
(* ------------------------------------------------------------------------- *)

(* v is unramified, its residue prime is large (two conditions on the band   *)
(* of s), and the coordinate y of x is a unit at v                           *)
let beal_cal_taper_aux = new_definition
 `beal_cal_taper_aux (k:complex ring) (s:beal_input) (v:complex->bool)
                     (y:idx) <=>
    tr_arith_fin_place_abv k v
      (ring_of_int k (number_field_discriminant k)) = &1 /\
    beal_band_hi (beal_spectral_input_band s) <=
    &(tr_arith_fin_place_res_prime k v) * beal_band_lo (beal_spectral_input_band s) /\
    beal_band_hi (beal_spectral_input_band s) <=
    log (&(tr_arith_fin_place_res_prime k v)) /\
    tr_arith_fin_place_abv k v
      (beal_cal_mat_vec2 (beal_spectral_input_x s) y) = &1`;;

let BEAL_CAL_TAPER_AUX_UNRAM = prove
 (`!k s v y.
        beal_cal_taper_aux k s v y
        ==> tr_arith_fin_place_abv k v
              (ring_of_int k (number_field_discriminant k)) = &1`,
  ASM_SMT_TAC[beal_cal_taper_aux]);;

let BEAL_CAL_TAPER_AUX_SIMPLE = prove
 (`!k s v y.
        beal_cal_taper_aux k s v y
        ==> beal_band_hi (beal_spectral_input_band s) <=
            &(tr_arith_fin_place_res_prime k v) * beal_band_lo (beal_spectral_input_band s)`,
  ASM_SMT_TAC[beal_cal_taper_aux]);;

let BEAL_CAL_TAPER_AUX_LARGE = prove
 (`!k s v y.
        beal_cal_taper_aux k s v y
        ==> beal_band_hi (beal_spectral_input_band s) <=
            log (&(tr_arith_fin_place_res_prime k v))`,
  ASM_SMT_TAC[beal_cal_taper_aux]);;

let BEAL_CAL_TAPER_AUX_UNIT = prove
 (`!k s v y.
        beal_cal_taper_aux k s v y
        ==> tr_arith_fin_place_abv k v
              (beal_cal_mat_vec2 (beal_spectral_input_x s) y) = &1`,
  ASM_SMT_TAC[beal_cal_taper_aux]);;

let BEAL_CAL_TAPER_AUX_RADICAL = prove
 (`!k emb s v y.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\ y IN ixnums 2 /\
        beal_cal_taper_aux k s v y
        ==> !(n:num) x.
              x IN ring_carrier (ring_of_integers k) /\
              ring_divides (ring_of_integers k)
                (ring_of_num (ring_of_integers k)
                   (tr_arith_fin_place_res_prime k v))
                (ring_pow (ring_of_integers k) x n)
              ==> ring_divides (ring_of_integers k)
                    (ring_of_num (ring_of_integers k)
                       (tr_arith_fin_place_res_prime k v)) x`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD; BEAL_CAL_TAPER_RADICAL_OF_UNRAMIFIED;
    TR_ARITH_FIN_PLACE_RES_PRIME; BEAL_CAL_TAPER_AUX_UNRAM;
    TR_ARITH_FIN_PLACE_ABV_EQ_ONE_IFF; RING_OF_INT; RING_OF_INTEGERS;
    TR_ARITH_FIN_PLACE_INT_CAST_MEM]);;

let BEAL_CAL_TAPER_AUX_UNIT_SLOT = prove
 (`!k emb s v y ta.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\ y IN ixnums 2 /\
        beal_cal_taper_aux k s v y /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> tr_arith_fin_place_abv k v
              (inverse ta
                 (beal_cal_mat_vec2
                    (beal_spectral_input_l_ix s
                       (beal_spectral_input_slot_ix s ta)) y)) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_INPUT_SLOT_IX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `!z:complex. inverse (ta:complex->complex) (ta z) = z`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ta IN group_carrier
              (galois_group (subfield_generated (k:complex ring) {},k) I)` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[PERMUTES_INVERSES];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CAL_TAPER_AUX_UNIT; beal_cal_mat_vec2]);;

let BEAL_CAL_TAPER_EXISTS_AUX = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> ?v y. v IN tr_arith_fin_place k /\ y IN ixnums 2 /\
                  beal_cal_taper_aux k s v y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `?y. y IN ixnums 2 /\
        beal_cal_mat_vec2 (beal_spectral_input_x s) y IN
        ring_carrier (k:complex ring) /\
        ~(beal_cal_mat_vec2 (beal_spectral_input_x s) y = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SPECTRAL_INPUT_X_INT; BEAL_SPECTRAL_INPUT_X_NE_ZERO;
      RING_OF_INTEGERS_SUBSET; SUBSET; BEAL_CAL_MAT_VEC2;
      TR_BASIC_IN_IXNUMS; beal_spectral_field; SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC
   `xy = beal_cal_mat_vec2 (beal_spectral_input_x (s:beal_input)) (y:idx)` THEN
  ABBREV_TAC
   `dk = ring_of_int (k:complex ring) (number_field_discriminant k)` THEN
  SUBGOAL_THEN
   `(dk:complex) IN ring_carrier k /\ ~(dk = ring_0 (k:complex ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INT; number_field; RING_OF_INT_EQ_0_CHAR_0;
     NUMBER_FIELD_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:complex ring`; `dk:complex`]
    TR_ARITH_FIN_PLACE_EVENTUALLY_ONE) THEN
  MP_TAC(ISPECL [`k:complex ring`; `xy:complex`]
    TR_ARITH_FIN_PLACE_EVENTUALLY_ONE) THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN
  DISCH_THEN(MP_TAC o ISPEC
    `tr_arith_fin_place_res_prime (k:complex ring)` o
    MATCH_MP FINITE_IMAGE) THEN
  REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE; IN_UNION; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  ABBREV_TAC `lo = beal_band_lo (beal_spectral_input_band (s:beal_input))` THEN
  ABBREV_TAC `hi = beal_band_hi (beal_spectral_input_band (s:beal_input))` THEN
  X_CHOOSE_TAC `M:num` (SPEC `(hi:real) / lo + exp hi` REAL_ARCH_SIMPLE) THEN
  X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC (SPEC `N + M:num` EUCLID) THEN
  MP_TAC(ISPECL [`k:complex ring`; `p:num`] TR_ARITH_P_PLACES_NONEMPTY) THEN
  ASM_SIMP_TAC[GSYM MEMBER_NOT_EMPTY; tr_arith_p_place; IN_ELIM_THM] THEN
  ASM_SMT_TAC[beal_cal_taper_aux; REAL_LT_DIV; REAL_EXP_POS_LT; REAL_LE_LDIV_EQ; LOG_EXP;
    LOG_MONO_LE_IMP; BEAL_BAND_POS; BEAL_BAND_HI_POS]);;

type_invention_error := false;;
