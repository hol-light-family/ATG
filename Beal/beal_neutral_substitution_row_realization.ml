(* ========================================================================= *)
(* A row chi of K^2 applied to a pair y of integral world values realizes a  *)
(* profile after clearing denominators (beal_ns_realizes_row); this follows  *)
(* from a K-linear combination of realized values                            *)
(* (BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION), from exact taps of the two  *)
(* coordinates, for integral rows or at temperature 0                        *)
(* (BEAL_NS_REALIZES_ROW_OF_TAPS), and from the taps of the rows of a flag,  *)
(* for rows in the flag box (BEAL_NS_REALIZES_ROW_OF_FLAG); at temperature   *)
(* 0, realization on a basis of rows gives realization of each coordinate    *)
(* (BEAL_NS_REALIZES_PROFILE_OF_BASIS). Before them: BEAL_NS_CLEAR_EQ        *)
(* (clearing denominators in the value of a row) and BEAL_NS_TAPPED_CONJ     *)
(* (the conjugate of an exactly tapped value is exactly tapped).             *)
(*                                                                           *)
(* Encoding (that of Beal/beal_scaled_model_profile_closure.ml).             *)
(* - The file is for a number field of any type: k:K ring. Z is the scaled   *)
(*   model, with beal_sm_scaled_model k v kappa Z in every statement; the    *)
(*   window laws are the hypothesis beal_sm_window_laws k v kappa Z          *)
(*   (Beal/beal_profile_rules.ml).                                           *)
(* - A world value is                                                        *)
(*   x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->K, integral at every   *)
(*   index and sample; the operations are those of k, written out pointwise  *)
(*   (\z w. ring_add k (x z w) (y z w), ...).                                *)
(* - A row is a pair chi:K#K, and y is the pair of two world values          *)
(*   y = (y 0,y 1) = (FST y,SND y); a hypothesis or conclusion on both is    *)
(*   the conjunction of the two. The conjugate of the pair by an             *)
(*   automorphism sg of K over Q is written out:                             *)
(*   ((\z w. sg (FST y z w)),(\z w. sg (SND y z w))); sg is a map K->K in    *)
(*   group_carrier (galois_group (subfield_generated k {},k) I). The value   *)
(*   of the row chi at y is                                                  *)
(*   ring_add k (ring_mul k (FST chi) (FST y z w))                           *)
(*              (ring_mul k (SND chi) (SND y z w)).                          *)
(* - beal_ns_realizes_row has the arguments k v kappa Z, then W c D t chi y. *)
(*   The slope, kappa times minus the logarithm of the absolute value at v   *)
(*   of the cleared denominator of chi, is written                           *)
(*     kappa * --(lib_rlog (tr_arith_fin_place_abv k v                       *)
(*                  (beal_ns_cleared_d (beal_ns_clear_row k chi))))          *)
(*   which is literally beal_wp_win_slope k w v kappa of the window          *)
(*   w = beal_ns_signals_row_win .. chi .. (Beal/beal_window_price_read.ml,  *)
(*   BEAL_NS_SIGNALS_ROW_WIN_CLAUSES), so that BEAL_WP_WIN_SEES_READ gives   *)
(*   beal_ns_realizes_row for the windows of the test star by rewriting.     *)
(*   lib_rlog (Tensor/lib_real_log.ml) is the logarithm of the absolute      *)
(*   value, 0 at 0 (the denominator is not 0 for a row of K^2).              *)
(* - The index set of BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION is a finite *)
(*   set s:J->bool of any type J (as in                                      *)
(*   BEAL_SM_REALIZES_PROFILE_LINEAR_COMBINATION); the coefficients a i are  *)
(*   elements of the field.                                                  *)
(* - A basis of rows is the pair of its rows b = (b 0,b 1) with entries in k *)
(*   and nonzero determinant (ring operations of k: this file is generic in  *)
(*   the field; for the bases chi i of                                       *)
(*   Beal/beal_neutral_substitution_auxiliary.ml, at the type complex, the   *)
(*   determinant is the complex one, equal under beal_spectral_field k).     *)
(* - Flags: the two rows of the flag fl are beal_spectral_flag_alpha fl and  *)
(*   beal_spectral_flag_beta fl (pairs of integers), cast by ring_of_int k;  *)
(*   the flag box is beal_ns_flag_box k fl D; the scaled band is             *)
(*   beal_band_scale D kappa, with &0 < kappa among the hypotheses.          *)
(* - Logarithms: under a i IN ring_carrier k and ~(a i = ring_0 k) the       *)
(*   logarithm of tr_arith_fin_place_abv k v (a i) is log (the argument is   *)
(*   positive).                                                              *)
(* - Typing is explicit: the row chi in k (not in                            *)
(*   BEAL_NS_REALIZES_ROW_OF_FLAG, where beal_ns_box_contains gives it),     *)
(*   the integrality of the two values of y wherever no hypothesis gives it  *)
(*   (BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION, _OF_FLAG,                  *)
(*   BEAL_NS_REALIZES_PROFILE_OF_BASIS; in BEAL_NS_REALIZES_ROW_OF_TAPS the  *)
(*   two taps give it), sg in the Galois group, the coefficients a i in k.   *)
(*   In BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION the world is a hypothesis *)
(*   (the index set may be empty, and beal_sm_realizes_profile contains the  *)
(*   world).                                                                 *)
(* - BEAL_NS_REALIZES_PROFILE_OF_BASIS: the conclusion is the conjunction    *)
(*   for FST y and SND y; kappa = &0 is a hypothesis.                        *)
(* Inputs: Beal/beal_neutral_substitution_star.ml (beal_ns_cleared,          *)
(* beal_ns_clear_row; with it the flag box of                                *)
(* Beal/beal_neutral_substitution_local_boxes.ml),                           *)
(* Beal/beal_scaled_model_profile_closure.ml                                 *)
(* (BEAL_SM_REALIZES_PROFILE_LINEAR_COMBINATION, _UP_OF_EXACT; through it    *)
(* beal_sm_realizes_profile, beal_band_lid, beal_band_up,                    *)
(* beal_sm_window_laws, beal_pc_world_has_tap_mod).                          *)
(* The proofs. BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION:                   *)
(* BEAL_SM_REALIZES_PROFILE_LINEAR_COMBINATION with the coefficients         *)
(* ring_mul k d (a i), d the denominator of BEAL_NS_CLEAR_ROW;               *)
(* BEAL_NS_CLEAR_EQ; BEAL_BAND_WINDOW_LID and BEAL_PROF_WINDOW_TO_RADIAL; on *)
(* the band the lid is max 0 (t + c / r) (BEAL_BAND_LID_OF_MEM,              *)
(* _LID_OF_NOT_MEM), the absolute value is multiplicative and lib_rlog of a  *)
(* product of positive numbers is the sum. BEAL_NS_REALIZES_ROW_OF_TAPS and  *)
(* _OF_FLAG: BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION at the index set     *)
(* {0,1} with BEAL_SM_REALIZES_PROFILE_UP_OF_EXACT and BEAL_NS_TAPPED_CONJ;  *)
(* an automorphism fixes ring_of_int k n; BEAL_BAND_UP_OF_MEM,               *)
(* BEAL_BAND_SCALE, BEAL_SM_NONNEG. BEAL_NS_REALIZES_PROFILE_OF_BASIS:       *)
(* Cramer's rule (the coefficients of the unit rows in the basis, divided by *)
(* the denominators), BEAL_BAND_LID_ZERO,                                    *)
(* BEAL_SM_REALIZES_PROFILE_LINEAR_COMBINATION again.                        *)
(* Lemmas of the proofs (names BEAL_NS_RR_...): _INT, _INT_IN                *)
(* (the integers of k under the operations of k), _ABV (the absolute value   *)
(* at a finite place), _GAL (the Galois group on the integers),              *)
(* _RING_SUM_2, _RING_SUM_3 (sums over two and three indices), _COMB2        *)
(* (BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION for two terms), _UP_CONJ      *)
(* (BEAL_NS_TAPPED_CONJ followed by BEAL_SM_REALIZES_PROFILE_UP_OF_EXACT),   *)
(* _CRAMER, _BASIS_COMB (Cramer's rule), _FLAG_RING and the real lemmas      *)
(* _LID_ARITH, _UP_ARITH, _LOG_NONPOS, _LOG_LE, _FLAG_ARITH1, _FLAG_ARITH2;  *)
(* the tactic beal_ns_rr_mem_tac.                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_star.ml";;
needs "Beal/beal_scaled_model_profile_closure.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Clearing denominators in the value of a row; conjugates of exact taps.    *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_CLEAR_EQ = prove
 (`!(k:K ring) chi y.
        number_field k /\
        FST chi IN ring_carrier k /\ SND chi IN ring_carrier k /\
        FST y IN ring_carrier (ring_of_integers k) /\
        SND y IN ring_carrier (ring_of_integers k)
        ==> ring_add k
              (ring_mul k (FST(beal_ns_cleared_num (beal_ns_clear_row k chi)))
                          (FST y))
              (ring_mul k (SND(beal_ns_cleared_num (beal_ns_clear_row k chi)))
                          (SND y)) =
            ring_mul k (beal_ns_cleared_d (beal_ns_clear_row k chi))
              (ring_add k (ring_mul k (FST chi) (FST y))
                          (ring_mul k (SND chi) (SND y)))`,
  ASM_SMT_TAC[BEAL_NS_CLEAR_ROW; beal_ns_cleared; RING_OF_INTEGERS_SUBSET;
    RING_ADD_LDISTRIB; RING_MUL; RING_MUL_ASSOC]);;

(* The conjugate of an exactly tapped value is exactly tapped *)
let BEAL_NS_TAPPED_CONJ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c sg y t.
        beal_sm_scaled_model k v kappa Z /\
        sg IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c t 0 y
        ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c t 0
              (\z w. sg (y z w))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MAP THEN ASM_SMT_TAC[BEAL_SM_SERIES;
    BEAL_SM_NUMBER_FIELD; NUMBER_FIELD_IMP_FIELD;
    GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
    GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The row chi applied to y realizes the specified profile after clearing    *)
(* denominators. y is the pair of the two world values.                      *)
(* ------------------------------------------------------------------------- *)

let beal_ns_realizes_row = new_definition
 `beal_ns_realizes_row
     (k:K ring) (v:K->bool) (kappa:real) (Z:beal_sm)
     (W:beal_sm_world) (c:beal_cut) (D:beal_band) (t:real)
     (chi:K#K)
     (y:(beal_sm_iota->beal_sm_samples->K)#
        (beal_sm_iota->beal_sm_samples->K)) <=>
    beal_sm_realizes_profile k Z W c
      (beal_band_lid D (&0) t
         (kappa *
          --(lib_rlog (tr_arith_fin_place_abv k v
                         (beal_ns_cleared_d (beal_ns_clear_row k chi))))))
      (\z w. ring_add k
               (ring_mul k
                  (FST(beal_ns_cleared_num (beal_ns_clear_row k chi)))
                  (FST y z w))
               (ring_mul k
                  (SND(beal_ns_cleared_num (beal_ns_clear_row k chi)))
                  (SND y z w)))`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs: the integers of k under the operations of k, the    *)
(* absolute value at a finite place, real arithmetic.                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_RR_INT = prove
 (`!(k:K ring) a b.
        a IN ring_carrier (ring_of_integers k) /\
        b IN ring_carrier (ring_of_integers k)
        ==> ring_add k a b IN ring_carrier (ring_of_integers k) /\
            ring_mul k a b IN ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[RING_ADD; RING_MUL; RING_OF_INTEGERS]);;

let BEAL_NS_RR_INT_IN = prove
 (`!(k:K ring) a.
        a IN ring_carrier (ring_of_integers k) ==> a IN ring_carrier k`,
  MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

(* The absolute value at a finite place: positive on nonzero elements,       *)
(* multiplicative, ultrametric, at most 1 on the rational integers.          *)
let BEAL_NS_RR_ABV = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> &0 < tr_arith_fin_place_abv k v x) /\
            (!x. x IN ring_carrier k ==> &0 <= tr_arith_fin_place_abv k v x) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> tr_arith_fin_place_abv k v (ring_mul k x y) =
                       tr_arith_fin_place_abv k v x *
                       tr_arith_fin_place_abv k v y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> tr_arith_fin_place_abv k v (ring_add k x y) <=
                       max (tr_arith_fin_place_abv k v x)
                           (tr_arith_fin_place_abv k v y)) /\
            (!n. tr_arith_fin_place_abv k v (ring_of_int k n) <= &1)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; ABSOLUTE_VALUE_POS_LT;
    ABSOLUTE_VALUE_POS; ABSOLUTE_VALUE_MUL;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT]);;

let BEAL_NS_RR_LID_ARITH = prove
 (`!t r kappa l1 l2 fr.
        &0 < r /\ t * r + kappa * l2 <= fr * r /\
        &0 < max (&0) (t + (kappa * --l1) / r)
        ==> max (&0) (t + (kappa * --l1) / r)
            <= fr + (kappa * --(l1 + l2)) / r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `t + (kappa * --l1) / r <= fr + (kappa * --(l1 + l2)) / r`
  MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN
   `t + (kappa * --l1) / r = (t * r + kappa * --l1) / r /\
    fr + (kappa * --(l1 + l2)) / r = (fr * r + kappa * --(l1 + l2)) / r`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC);;

(* Realization from a K-linear combination of realized values (the index     *)
(* type of the combination is J; the world is a hypothesis because s may be  *)
(* empty)                                                                    *)
let BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c D t chi y (s:J->bool) x a f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W /\
        FST chi IN ring_carrier k /\ SND chi IN ring_carrier k /\
        (!z w. FST y z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. SND y z w IN ring_carrier (ring_of_integers k)) /\
        FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier k) /\
        (!i. i IN s ==> beal_prof_window (&0) (f i)) /\
        (!i. i IN s ==> beal_sm_realizes_profile k Z W c (f i) (x i)) /\
        (!z w. ring_add k (ring_mul k (FST chi) (FST y z w))
                          (ring_mul k (SND chi) (SND y z w)) =
               ring_sum k s (\i. ring_mul k (a i) (x i z w))) /\
        (!i. i IN s /\ ~(a i = ring_0 k)
             ==> !r. r IN beal_band_set D
                     ==> t * r +
                         kappa * log(tr_arith_fin_place_abv k v (a i)) <=
                         f i r * r)
        ==> beal_ns_realizes_row k v kappa Z W c D t chi y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_ns_realizes_row] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_NS_RR_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(GEN `z:beal_sm_iota` (GEN `w:beal_sm_samples`
   (ISPECL [`k:K ring`; `chi:K#K`;
     `((FST (y:(beal_sm_iota->beal_sm_samples->K)#
               (beal_sm_iota->beal_sm_samples->K)) z w:K),
       (SND y z w:K))`]
     BEAL_NS_CLEAR_EQ))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `chi:K#K`] BEAL_NS_CLEAR_ROW) THEN
  ASM_REWRITE_TAC[beal_ns_cleared] THEN
  ABBREV_TAC `d = beal_ns_cleared_d (beal_ns_clear_row (k:K ring) chi)` THEN
  ABBREV_TAC
   `nm = beal_ns_cleared_num (beal_ns_clear_row (k:K ring) chi)` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
  SUBGOAL_THEN `(d:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_NS_RR_INT_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i z w. i IN s
            ==> (x:J->beal_sm_iota->beal_sm_samples->K) i z w
                IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_NS_RR_INT_IN; BEAL_SM_REALIZES_PROFILE_VAL];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_LINEAR_COMBINATION THEN
  MAP_EVERY EXISTS_TAC
   [`v:K->bool`; `kappa:real`; `s:J->bool`; `\i:J. ring_mul k d (a i):K`;
    `x:J->beal_sm_iota->beal_sm_samples->K`; `f:J->real->real`] THEN
  ASM_SIMP_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_BAND_WINDOW_LID; RING_MUL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_NS_RR_INT];
    ASM_SMT_TAC[RING_SUM_LMUL; RING_MUL; RING_SUM_EQ; RING_MUL_ASSOC];
    ASM_SMT_TAC[RING_MUL_RZERO; BEAL_BAND_LID_OF_MEM; BEAL_BAND_LID_OF_NOT_MEM;
      LIB_RLOG_POS; REAL_LT_MUL; LOG_MUL; BEAL_NS_RR_LID_ARITH]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: sums over two and three indices, the form of                      *)
(* BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION with two terms, the arithmetic *)
(* of BEAL_NS_REALIZES_ROW_OF_TAPS.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_RR_RING_SUM_2 = prove
 (`!(k:K ring) f.
        f 0 IN ring_carrier k /\ f 1 IN ring_carrier k
        ==> ring_sum k {0,1} f = ring_add k (f 0) (f 1)`,
  ASM_SMT_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; RING_ADD_RZERO]);;

let BEAL_NS_RR_RING_SUM_3 = prove
 (`!(k:K ring) f.
        f 0 IN ring_carrier k /\ f 1 IN ring_carrier k /\
        f 2 IN ring_carrier k
        ==> ring_sum k {0,1,2} f =
            ring_add k (f 0) (ring_add k (f 1) (f 2))`,
  ASM_SMT_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; RING_ADD_RZERO]);;

(* BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION for two terms *)
let BEAL_NS_RR_COMB2 = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c D t chi y x0 x1 a0 a1 f0 f1.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FST chi IN ring_carrier k /\ SND chi IN ring_carrier k /\
        (!z w. FST y z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. SND y z w IN ring_carrier (ring_of_integers k)) /\
        a0 IN ring_carrier k /\ a1 IN ring_carrier k /\
        beal_prof_window (&0) f0 /\ beal_prof_window (&0) f1 /\
        beal_sm_realizes_profile k Z W c f0 x0 /\
        beal_sm_realizes_profile k Z W c f1 x1 /\
        (!z w. ring_add k (ring_mul k (FST chi) (FST y z w))
                          (ring_mul k (SND chi) (SND y z w)) =
               ring_add k (ring_mul k a0 (x0 z w))
                          (ring_mul k a1 (x1 z w))) /\
        (~(a0 = ring_0 k)
         ==> !r. r IN beal_band_set D
                 ==> t * r + kappa * log(tr_arith_fin_place_abv k v a0) <=
                     f0 r * r) /\
        (~(a1 = ring_0 k)
         ==> !r. r IN beal_band_set D
                 ==> t * r + kappa * log(tr_arith_fin_place_abv k v a1) <=
                     f1 r * r)
        ==> beal_ns_realizes_row k v kappa Z W c D t chi y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:J`]
    BEAL_NS_REALIZES_ROW_OF_LINEAR_COMBINATION) THEN
  MAP_EVERY EXISTS_TAC
   [`{0,1}`;
    `\i:num. if i = 0 then x0 else (x1:beal_sm_iota->beal_sm_samples->K)`;
    `\i:num. if i = 0 then a0 else (a1:K)`;
    `\i:num. if i = 0 then f0 else (f1:real->real)`] THEN
  ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; BEAL_SM_REALIZES_PROFILE_WORLD;
    BEAL_NS_RR_RING_SUM_2; RING_MUL; BEAL_NS_RR_INT_IN;
      BEAL_SM_REALIZES_PROFILE_VAL]);;

let BEAL_NS_RR_UP_ARITH = prove
 (`!kappa l t r. &0 < r /\ kappa * l <= &0
                 ==> t * r + kappa * l <= max (&0) t * r`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b /\ c <= &0 ==> a + c <= b`) THEN
  ASM_SMT_TAC[REAL_LE_RMUL]);;

let BEAL_NS_RR_LOG_NONPOS = prove
 (`!kappa x. &0 <= kappa /\ &0 < x /\ (kappa = &0 \/ x <= &1)
             ==> kappa * log x <= &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a * --b ==> a * b <= &0`) THEN
  ASM_SMT_TAC[REAL_LE_MUL; LOG_MONO_LE_IMP; LOG_1]);;

(* the conjugate of an exactly tapped value realizes every band profile      *)
(* below its height                                                          *)
let BEAL_NS_RR_UP_CONJ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c sg y t.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        sg IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c t 0 y
        ==> !D. beal_sm_realizes_profile k Z W c (beal_band_up D (&0) t)
                  (\z w. sg (y z w))`,
  ASM_SIMP_TAC[BEAL_SM_REALIZES_PROFILE_UP_OF_EXACT; BEAL_NS_TAPPED_CONJ]);;

let BEAL_NS_REALIZES_ROW_OF_TAPS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c D t chi y sg.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FST chi IN ring_carrier k /\ SND chi IN ring_carrier k /\
        sg IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c t 0 (FST y) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c t 0 (SND y) /\
        (kappa = &0 \/
         tr_arith_fin_place_abv k v (FST chi) <= &1 /\
         tr_arith_fin_place_abv k v (SND chi) <= &1)
        ==> beal_ns_realizes_row k v kappa Z W c D t chi
              ((\z w. sg (FST y z w)),(\z w. sg (SND y z w)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NONNEG) THEN
  W(fun (asl,w) -> let x0,x1 = dest_pair(rand w) in
    MATCH_MP_TAC BEAL_NS_RR_COMB2 THEN MAP_EVERY EXISTS_TAC
     [x0; x1; `FST(chi:K#K)`; `SND(chi:K#K)`;
      `beal_band_up D (&0) t`; `beal_band_up D (&0) t`]) THEN
  ASM_SIMP_TAC[BEAL_BAND_WINDOW_UP; BEAL_NS_RR_UP_CONJ; ETA_AX] THEN
  ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; FUN_IN_IMAGE;
    BEAL_PC_WORLD_HAS_TAP_MOD_VAL; BEAL_NS_RR_ABV;
    BEAL_BAND_UP_OF_MEM; BEAL_NS_RR_UP_ARITH; BEAL_BAND_MEM_POS;
    BEAL_NS_RR_LOG_NONPOS]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the action of the Galois group on the integers, the ring identity *)
(* and the arithmetic of BEAL_NS_REALIZES_ROW_OF_FLAG.                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_RR_GAL = prove
 (`!(k:K ring) sg.
        sg IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> (!a. a IN ring_carrier (ring_of_integers k)
                 ==> sg a IN ring_carrier (ring_of_integers k)) /\
            (!a b. a IN ring_carrier (ring_of_integers k) /\
                   b IN ring_carrier (ring_of_integers k)
                   ==> sg (ring_add k a b) = ring_add k (sg a) (sg b)) /\
            (!a b. a IN ring_carrier (ring_of_integers k) /\
                   b IN ring_carrier (ring_of_integers k)
                   ==> sg (ring_mul k a b) = ring_mul k (sg a) (sg b)) /\
            (!n. sg (ring_of_int k n) = ring_of_int k n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th) THEN MP_TAC th) THEN
  ASM_SIMP_TAC[ring_homomorphism; RING_OF_INTEGERS; SUBSET; FORALL_IN_IMAGE]);;

let BEAL_NS_RR_FLAG_RING = prove
 (`!(r:A ring) c1 c2 a0 a1 b0 b1 u w.
        c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
        a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
        b0 IN ring_carrier r /\ b1 IN ring_carrier r /\
        u IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_add r
              (ring_mul r (ring_add r (ring_mul r c1 a0) (ring_mul r c2 b0)) u)
              (ring_mul r (ring_add r (ring_mul r c1 a1) (ring_mul r c2 b1))
                          w) =
            ring_add r
              (ring_mul r c1 (ring_add r (ring_mul r a0 u) (ring_mul r a1 w)))
              (ring_mul r c2 (ring_add r (ring_mul r b0 u) (ring_mul r b1 w)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let BEAL_NS_RR_FLAG_ARITH1 = prove
 (`!t r kappa l lo h.
        &0 < kappa /\ &0 <= h /\ kappa * lo <= r /\ &0 < r /\ l <= lo * h
        ==> t * r + kappa * l <= max (&0) (t + h) * r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`kappa:real`; `l:real`; `lo * h:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`kappa * lo:real`; `r:real`; `h:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`t + h:real`; `max (&0) (t + h)`; `r:real`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `x <= max (&0) x`] THEN
  REAL_ARITH_TAC);;

let BEAL_NS_RR_FLAG_ARITH2 = prove
 (`!t r kappa l hi h.
        &0 < kappa /\ &0 <= h /\ r <= kappa * hi /\ &0 < r /\ l <= --hi * h
        ==> t * r + kappa * l <= max (&0) (t + --h) * r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`kappa:real`; `l:real`; `--hi * h:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`r:real`; `kappa * hi:real`; `h:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`t + --h:real`; `max (&0) (t + --h)`; `r:real`]
    REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `x <= max (&0) x`] THEN
  REAL_ARITH_TAC);;

let BEAL_NS_RR_LOG_LE = prove
 (`!x c. &0 < x /\ x <= exp c ==> log x <= c`,
  ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_EXP]);;

(* From the taps of the rows of a flag (chi is in k by beal_ns_box_contains) *)
let BEAL_NS_REALIZES_ROW_OF_FLAG = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c D t chi y fl sg.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        sg IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        (!z w. FST y z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. SND y z w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
          (t + beal_spectral_flag_w fl / &2) 0
          (\z w. ring_add k
                   (ring_mul k
                      (ring_of_int k (FST(beal_spectral_flag_alpha fl)))
                      (FST y z w))
                   (ring_mul k
                      (ring_of_int k (SND(beal_spectral_flag_alpha fl)))
                      (SND y z w))) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
          (t + --(beal_spectral_flag_w fl / &2)) 0
          (\z w. ring_add k
                   (ring_mul k
                      (ring_of_int k (FST(beal_spectral_flag_beta fl)))
                      (FST y z w))
                   (ring_mul k
                      (ring_of_int k (SND(beal_spectral_flag_beta fl)))
                      (SND y z w))) /\
        beal_ns_box_contains k (beal_ns_flag_box k fl D) v chi
        ==> beal_ns_realizes_row k v kappa Z W c (beal_band_scale D kappa) t chi
              ((\z w. sg (FST y z w)),(\z w. sg (SND y z w)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_ns_box_contains; beal_ns_flag_box; BEAL_NS_BOX_CLAUSES;
              beal_ns_flag_rate; ARITH_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c1:K` (X_CHOOSE_THEN `c2:K`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  MP_TAC(SPEC_ALL BEAL_NS_RR_GAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `al0:K = ring_of_int k (FST(beal_spectral_flag_alpha fl))` THEN
  ABBREV_TAC `al1:K = ring_of_int k (SND(beal_spectral_flag_alpha fl))` THEN
  ABBREV_TAC `be0:K = ring_of_int k (FST(beal_spectral_flag_beta fl))` THEN
  ABBREV_TAC `be1:K = ring_of_int k (SND(beal_spectral_flag_beta fl))` THEN
  SUBGOAL_THEN
   `(al0:K) IN ring_carrier (ring_of_integers k) /\
    (al1:K) IN ring_carrier (ring_of_integers k) /\
    (be0:K) IN ring_carrier (ring_of_integers k) /\
    (be1:K) IN ring_carrier (ring_of_integers k) /\
    (sg:K->K) al0 = al0 /\ sg al1 = al1 /\ sg be0 = be0 /\ sg be1 = be1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al0"; "al1"; "be0"; "be1"] THEN
    ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(BETA_RULE(MATCH_MP BEAL_NS_RR_UP_CONJ
       (CONJ (ASSUME `beal_sm_scaled_model (k:K ring) v kappa (Z:beal_sm)`)
         (CONJ (ASSUME `beal_sm_window_laws (k:K ring) v kappa (Z:beal_sm)`)
           (CONJ (ASSUME `(sg:K->K) IN group_carrier
                    (galois_group (subfield_generated k {},k) I)`) th)))))
    with Failure _ -> ALL_TAC) THEN
  MATCH_MP_TAC BEAL_NS_RR_COMB2 THEN
  MAP_EVERY EXISTS_TAC
   [`\(z:beal_sm_iota) (w:beal_sm_samples). (sg:K->K)
       (ring_add k (ring_mul k al0 (FST y z w)) (ring_mul k al1 (SND y z w)))`;
    `\(z:beal_sm_iota) (w:beal_sm_samples). (sg:K->K)
       (ring_add k (ring_mul k be0 (FST y z w)) (ring_mul k be1 (SND y z w)))`;
    `c1:K`; `c2:K`;
    `beal_band_up (beal_band_scale D kappa) (&0)
       (t + beal_spectral_flag_w fl / &2)`;
    `beal_band_up (beal_band_scale D kappa) (&0)
       (t + --(beal_spectral_flag_w fl / &2))`] THEN
  ASM_REWRITE_TAC[BEAL_BAND_WINDOW_UP] THEN
  SUBGOAL_THEN
   `(al0:K) IN ring_carrier k /\ (al1:K) IN ring_carrier k /\
    (be0:K) IN ring_carrier k /\ (be1:K) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_NS_RR_INT_IN]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_NS_RR_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[BEAL_NS_RR_INT; BEAL_NS_RR_FLAG_RING; BEAL_NS_RR_INT_IN];
    ASM_SMT_TAC[BEAL_BAND_UP_OF_MEM; BEAL_NS_RR_FLAG_ARITH1; BEAL_BAND_MEM_POS;
      BEAL_BAND_MEM_IFF; BEAL_BAND_SCALE; BEAL_SPECTRAL_FLAG_W_NONNEG;
      BEAL_NS_RR_LOG_LE];
    ASM_SMT_TAC[BEAL_BAND_UP_OF_MEM; BEAL_NS_RR_FLAG_ARITH2; BEAL_BAND_MEM_POS;
      BEAL_BAND_MEM_IFF; BEAL_BAND_SCALE; BEAL_SPECTRAL_FLAG_W_NONNEG;
      BEAL_NS_RR_LOG_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: Cramer's rule for two rows with the cleared denominators, and the *)
(* combination of two realized values at temperature 0.                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_RR_CRAMER = prove
 (`!(r:A ring) b00 b01 b10 b11 d0 d1 u w.
        field r /\
        b00 IN ring_carrier r /\ b01 IN ring_carrier r /\
        b10 IN ring_carrier r /\ b11 IN ring_carrier r /\
        d0 IN ring_carrier r /\ d1 IN ring_carrier r /\
        u IN ring_carrier r /\ w IN ring_carrier r /\
        ~(d0 = ring_0 r) /\ ~(d1 = ring_0 r) /\
        ~(ring_sub r (ring_mul r b00 b11) (ring_mul r b01 b10) = ring_0 r)
        ==> ring_add r
             (ring_mul r
               (ring_div r b11
                 (ring_mul r
                   (ring_sub r (ring_mul r b00 b11) (ring_mul r b01 b10)) d0))
               (ring_add r (ring_mul r (ring_mul r d0 b00) u)
                           (ring_mul r (ring_mul r d0 b01) w)))
             (ring_mul r
               (ring_neg r
                 (ring_div r b01
                   (ring_mul r
                     (ring_sub r (ring_mul r b00 b11) (ring_mul r b01 b10))
                     d1)))
               (ring_add r (ring_mul r (ring_mul r d1 b10) u)
                           (ring_mul r (ring_mul r d1 b11) w))) = u /\
            ring_add r
             (ring_mul r
               (ring_neg r
                 (ring_div r b10
                   (ring_mul r
                     (ring_sub r (ring_mul r b00 b11) (ring_mul r b01 b10))
                     d0)))
               (ring_add r (ring_mul r (ring_mul r d0 b00) u)
                           (ring_mul r (ring_mul r d0 b01) w)))
             (ring_mul r
               (ring_div r b00
                 (ring_mul r
                   (ring_sub r (ring_mul r b00 b11) (ring_mul r b01 b10)) d1))
               (ring_add r (ring_mul r (ring_mul r d1 b10) u)
                           (ring_mul r (ring_mul r d1 b11) w))) = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN FIELD_TAC);;

let BEAL_NS_RR_BASIS_COMB = prove
 (`!(k:K ring) (Z:beal_sm) W c D t x0 x1.
        beal_sm_realizes_profile k Z W c (beal_band_up D (&0) t) x0 /\
        beal_sm_realizes_profile k Z W c (beal_band_up D (&0) t) x1
        ==> !v a0 a1 y0.
              beal_sm_scaled_model k v (&0) Z /\
              beal_sm_window_laws k v (&0) Z /\
              a0 IN ring_carrier k /\ a1 IN ring_carrier k /\
              (!z w. y0 z w IN ring_carrier (ring_of_integers k)) /\
              (!z w. y0 z w =
                     ring_add k (ring_mul k a0 (x0 z w))
                                (ring_mul k a1 (x1 z w)))
              ==> beal_sm_realizes_profile k Z W c (beal_band_up D (&0) t) y0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:J`]
    BEAL_SM_REALIZES_PROFILE_LINEAR_COMBINATION) THEN
  MAP_EVERY EXISTS_TAC
   [`v:K->bool`; `&0`; `{0,1}`;
    `\i:num. if i = 0 then a0 else (a1:K)`;
    `\i:num. if i = 0 then x0 else (x1:beal_sm_iota->beal_sm_samples->K)`;
    `\i:num. beal_band_up D (&0) t`] THEN
  ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; BEAL_PROF_WINDOW_TO_RADIAL;
    BEAL_BAND_WINDOW_UP;
    BEAL_SM_REALIZES_PROFILE_WORLD; BEAL_NS_RR_RING_SUM_2; RING_MUL;
      BEAL_NS_RR_INT_IN; BEAL_SM_REALIZES_PROFILE_VAL]);;

(* membership in the carrier of a term built from the ring operations *)
let beal_ns_rr_mem_tac =
  REPEAT(MATCH_MP_TAC RING_NEG ORELSE MATCH_MP_TAC RING_DIV ORELSE
         MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_SUB ORELSE
         MATCH_MP_TAC RING_ADD ORELSE CONJ_TAC) THEN
  ASM_REWRITE_TAC[];;

(* At zero temperature, realization on a basis of rows gives realization on  *)
(* each coordinate. b is the pair of the rows of the basis.                  *)
let BEAL_NS_REALIZES_PROFILE_OF_BASIS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c D t (b:(K#K)#(K#K)) y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        kappa = &0 /\
        FST(FST b) IN ring_carrier k /\ SND(FST b) IN ring_carrier k /\
        FST(SND b) IN ring_carrier k /\ SND(SND b) IN ring_carrier k /\
        ~(ring_sub k (ring_mul k (FST(FST b)) (SND(SND b)))
                     (ring_mul k (SND(FST b)) (FST(SND b))) = ring_0 k) /\
        (!z w. FST y z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. SND y z w IN ring_carrier (ring_of_integers k)) /\
        beal_ns_realizes_row k v kappa Z W c D t (FST b) y /\
        beal_ns_realizes_row k v kappa Z W c D t (SND b) y
        ==> beal_sm_realizes_profile k Z W c (beal_band_up D (&0) t) (FST y) /\
            beal_sm_realizes_profile k Z W c (beal_band_up D (&0) t) (SND y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ns_realizes_row] THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:K ring`; `FST(b:(K#K)#(K#K))`] BEAL_NS_CLEAR_ROW) THEN
  MP_TAC(ISPECL [`k:K ring`; `SND(b:(K#K)#(K#K))`] BEAL_NS_CLEAR_ROW) THEN
  ASM_REWRITE_TAC[beal_ns_cleared] THEN
  ABBREV_TAC
   `d0 = beal_ns_cleared_d (beal_ns_clear_row (k:K ring)
                              (FST(b:(K#K)#(K#K))))` THEN
  ABBREV_TAC
   `d1 = beal_ns_cleared_d (beal_ns_clear_row (k:K ring)
                              (SND(b:(K#K)#(K#K))))` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; BEAL_BAND_LID_ZERO] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_NS_RR_BASIS_COMB) THEN
  SUBGOAL_THEN `(d0:K) IN ring_carrier k /\ (d1:K) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_NS_RR_INT_IN]; ALL_TAC] THEN
  MP_TAC(GEN `z:beal_sm_iota` (GEN `w:beal_sm_samples` (ISPECL
    [`k:K ring`; `FST(FST(b:(K#K)#(K#K)))`; `SND(FST(b:(K#K)#(K#K)))`;
     `FST(SND(b:(K#K)#(K#K)))`; `SND(SND(b:(K#K)#(K#K)))`;
     `d0:K`; `d1:K`;
     `FST (y:(beal_sm_iota->beal_sm_samples->K)#
             (beal_sm_iota->beal_sm_samples->K)) z w`;
     `SND (y:(beal_sm_iota->beal_sm_samples->K)#
             (beal_sm_iota->beal_sm_samples->K)) z w`]
    BEAL_NS_RR_CRAMER))) THEN
  ASM_SIMP_TAC[BEAL_NS_RR_INT_IN; FORALL_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
  EXISTS_TAC `v:K->bool` THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_div k (SND(SND(b:(K#K)#(K#K))))
         (ring_mul k
           (ring_sub k (ring_mul k (FST(FST b)) (SND(SND b)))
                       (ring_mul k (SND(FST b)) (FST(SND b)))) d0)`;
      `ring_neg k
        (ring_div k (SND(FST(b:(K#K)#(K#K))))
         (ring_mul k
           (ring_sub k (ring_mul k (FST(FST b)) (SND(SND b)))
                       (ring_mul k (SND(FST b)) (FST(SND b)))) d1))`];
    MAP_EVERY EXISTS_TAC
     [`ring_neg k
        (ring_div k (FST(SND(b:(K#K)#(K#K))))
         (ring_mul k
           (ring_sub k (ring_mul k (FST(FST b)) (SND(SND b)))
                       (ring_mul k (SND(FST b)) (FST(SND b)))) d0))`;
      `ring_div k (FST(FST(b:(K#K)#(K#K))))
         (ring_mul k
           (ring_sub k (ring_mul k (FST(FST b)) (SND(SND b)))
                       (ring_mul k (SND(FST b)) (FST(SND b)))) d1)`]] THEN
  ASM_REWRITE_TAC[] THEN beal_ns_rr_mem_tac);;

type_invention_error := false;;
