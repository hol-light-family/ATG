(* ========================================================================= *)
(* Separating phases (RH_LOCAL_DATA_BALANCED_OF_SEPARATED). In the paired    *)
(* system the phase e(S^(a+b) x y) e(-uv) can be replaced by                 *)
(* e(-uv) e(S^a x v) e(S^b y u) without changing the pressure, given taps    *)
(* of x at the pairs of u and of y at the pair of v with intercepts          *)
(* improved by a beta and b beta: first scale u, v by S^a, S^b with the      *)
(* intercept adjustments, then translate by -x and -y.                       *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_paired.ml, RH/rh_pressure_tag_phase.ml,      *)
(* RH/rh_pressure_tag_charge.ml, RH/rh_pressure_tag_exp.ml,                  *)
(* RH/rh_pressure_bose_shift_basic.ml).                                      *)
(*  - The separated weight (a weight on the rows ixsum Xs (ixnums 2)) is     *)
(*    rh_local_data_separated r k Ls Xs D w a b x y (labels Ls, rows Xs):    *)
(*    the paired weight rh_local_data_paired_weight times the phases a of    *)
(*    (x on Xs) times v and b of (y on Xs) times u, with u, v the rows       *)
(*    ixinr (Ixn 0), ixinr (Ixn 1), the products in the weight ring over     *)
(*    ixsum Xs (ixnums 2) (left associated).                                 *)
(*  - RH_LOCAL_DATA_BALANCED_OF_SEPARATED: the paired system is              *)
(*    rh_bose_paired r TT pa pj pb; the pair of pa with the intercept        *)
(*    improved by a beta is rh_pair_mk (rh_pair_site pa)                     *)
(*    (rh_pair_b pa + a times rh_local_data_beta p D); the hypotheses        *)
(*    include ring_char k = 0, prime p, FINITE labels and rows, and the      *)
(*    validity of D, the system, the signals and the weight.                 *)
(*  - Internal lemmas: RH_TAG_SEPARATE_RESCALE_PHASE, _SHIFT_PHASE,          *)
(*    _CONJUGATE (the offsets are the conditional on Ixn 1 of the negated    *)
(*    signals), _PRESS_TRANSLATE (rescaling and shifting the weight leaves   *)
(*    the pressure of the paired system unchanged), _PRESS, with             *)
(*    _POWSER_INFINITE, _RESCALE_SUBST                                       *)
(*    (rh_mv_rescale commutes with rh_powser_subst),                         *)
(*    _RESCALE_CMUL, _FACTORS, _EIGEN_UV, _EIGEN_RENAME_VAR,                 *)
(*    _IMAGE_HOM, _IMAGE_UV, _IMAGE_RV, _ASSOC_LEMMA, _SHIFT_UV,             *)
(*    _ADJUST_TAP, _PAIRED_WEIGHT_IN, _SEPARATED_IN. They                    *)
(*    use RH_TAG_RESCALE_MV_HOM, _ALT, _IN and _FACTOR_IN of                 *)
(*    RH/rh_pressure_tag_rescale.ml; RH_TAG_SEPARATE_SIGNAL_POWSER and       *)
(*    _SIGNAL_MAP_EQ stand in RH/rh_pressure_bose_defs.ml and the ring       *)
(*    identities RH_TAG_SEPARATE_RING_LEMMA in RH/rh_pressure_tag_exp.ml.    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_tag_paired.ml";;
needs "RH/rh_pressure_tag_phase.ml";;
needs "RH/rh_pressure_tag_charge.ml";;
needs "RH/rh_pressure_tag_exp.ml";;
needs "RH/rh_pressure_bose_shift_basic.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_local_data_separated = new_definition
 `rh_local_data_separated (r:A ring) (k:B ring) (Ls:idx->bool) (Xs:idx->bool)
     (D:(A,B)rh_local_data) (w:idx->(idx->num)->B) (a:num) (b:num)
     (x:idx->(idx->num)->A) (y:idx->(idx->num)->A) =
    ring_mul (rh_bose_weight_ring k Ls (ixsum Xs (ixnums 2)))
      (ring_mul (rh_bose_weight_ring k Ls (ixsum Xs (ixnums 2)))
         (rh_local_data_paired_weight r k Ls Xs D w)
         (rh_local_data_phase k Ls D a
            (ring_mul (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
               (rh_signal_rename r Ls ixinl x)
               (rh_signal_var r Ls (ixinr (Ixn 1))))))
      (rh_local_data_phase k Ls D b
         (ring_mul (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
            (rh_signal_rename r Ls ixinl y)
            (rh_signal_var r Ls (ixinr (Ixn 0)))))`;;

let RH_TAG_SEPARATE_PAIRED_WEIGHT_IN = prove
 (`!(r:A ring) (k:B ring) p D (Ls:idx->bool) (Xs:idx->bool) w.
        rh_local_data_valid r k p D /\ FINITE Xs /\
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_local_data_paired_weight r k Ls Xs D w IN
            ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs (ixnums 2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_local_data_paired_weight] THEN
  MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_bose_weight_ring (k:B ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
    ASM_SMT_TAC[RH_BOSE_WEIGHT_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ASM_SMT_TAC[RH_LOCAL_DATA_PHASE_IN; RING_MUL; RING_NEG; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM;
      TR_BASIC_IN_IXNUMS]]);;

let RH_TAG_SEPARATE_SEPARATED_IN = prove
 (`!(r:A ring) (k:B ring) p D (Ls:idx->bool) (Xs:idx->bool) w a b x y.
        rh_local_data_valid r k p D /\ FINITE Xs /\
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs) /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        y IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_local_data_separated r k Ls Xs D w a b x y IN
            ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs (ixnums 2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_local_data_separated] THEN
  SUBGOAL_THEN
   `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool) IN {rh_signal_ring r Ls Xs} /\
    ring_homomorphism (rh_signal_ring r Ls Xs, rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
                      (rh_signal_rename r Ls ixinl)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL; RH_TAG_SEPARATE_PAIRED_WEIGHT_IN; RH_LOCAL_DATA_PHASE_IN;
    RING_HOMOMORPHISM_IN_CARRIER; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS]);;

let RH_TAG_SEPARATE_ADJUST_TAP = prove
 (`!(r:A ring) (k:B ring) (pr:pricing)
    TT z C s n t beta.
        rh_bose r TT /\ absolute_value k (rh_pricing_v pr) /\
        ~(ring_1 k = ring_0 k) /\ s IN ring_carrier k /\
        lib_rlog (rh_pricing_v pr s) * t <= beta /\
        rh_bose_taps r TT z (rh_pair_mk (rh_pair_site C) (rh_pair_b C + &n * beta))
        ==> rh_bose_taps r TT (ring_neg (rh_bose_signals r TT) z)
              (rh_pricing_adjust pr t (ring_pow k s n) C)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_pricing_adjust] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_LOWER_RULE THEN
  EXISTS_TAC `rh_pair_b C + &n * beta` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_TAPS_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; LIB_RLOG_POW] THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LADD; REAL_LE_LMUL]);;

let RH_TAG_SEPARATE_SHIFT_UV = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) zz.
        (!i. i IN ixnums 2 ==> zz i IN ring_carrier (rh_signal_ring r Ls Xs))
        ==> rh_signal_shift r Ls zz
              (ring_mul (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
                 (ring_neg (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
                    (rh_signal_var r Ls (ixinr (Ixn 0))))
                 (rh_signal_var r Ls (ixinr (Ixn 1)))) =
            ring_mul (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
              (ring_neg (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
                 (ring_add (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
                    (rh_signal_var r Ls (ixinr (Ixn 0)))
                    (rh_signal_rename r Ls ixinl (zz (Ixn 0)))))
              (ring_add (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
                 (rh_signal_var r Ls (ixinr (Ixn 1)))
                 (rh_signal_rename r Ls ixinl (zz (Ixn 1))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Ixn 0 IN ixnums 2 /\ Ixn 1 IN ixnums 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`; `ixnums 2`;
                 `zz:idx->idx->(idx->num)->A`] RH_SIGNAL_SHIFT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(LABEL_TAC "sh" o CONJUNCT1) THEN
  USE_THEN "sh" (fun th -> ASM_SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_NEG th; RING_NEG; RH_SIGNAL_VAR;
      TR_BASIC_IXINL_IN_IXSUM]) THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`; `ixnums 2`;
                 `zz:idx->idx->(idx->num)->A`; `ixinr (Ixn 0)`] RH_SIGNAL_SHIFT_VAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`; `ixnums 2`;
                 `zz:idx->idx->(idx->num)->A`; `ixinr (Ixn 1)`] RH_SIGNAL_SHIFT_VAR) THEN
  ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE; RH_SIGNAL_RING]);;

let RH_TAG_SEPARATE_ASSOC_LEMMA = prove
 (`(!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) c = ring_mul r a (ring_mul r b c)) /\
   (!(r:A ring) a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        d IN ring_carrier r
        ==> ring_mul r a (ring_mul r (ring_mul r b c) d) =
            ring_mul r (ring_mul r (ring_mul r a b) c) d)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC RING_RULE);;

let RH_TAG_SEPARATE_IMAGE_HOM = prove
 (`!(r:A ring) (k:B ring) p D (Ls:idx->bool) (Xs:idx->bool) l.
        rh_local_data_valid r k p D /\ l IN Ls
        ==> ring_homomorphism (rh_signal_ring r Ls Xs, poly_ring k Xs)
                              (rh_local_data_image D l)`,
  MATCH_ACCEPT_TAC RH_LOCAL_DATA_SIDES_IMAGE_HOM);;

let RH_TAG_SEPARATE_IMAGE_RV = prove
 (`!(r:A ring) (k:B ring) p D (Ls:idx->bool) (Xs:idx->bool) l x j.
        rh_local_data_valid r k p D /\ l IN Ls /\ FINITE Xs /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ j IN ixnums 2
        ==> rh_local_data_image D l
              (ring_mul (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
                 (rh_signal_rename r Ls ixinl x)
                 (rh_signal_var r Ls (ixinr j))) =
            poly_mul k (rh_mv_rename k ixinl (rh_local_data_image D l x))
                       (poly_var k (ixinr j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `Ls:idx->bool`; `ixsum (Xs:idx->bool) (ixnums 2)`; `l:idx`]
    RH_TAG_SEPARATE_IMAGE_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (Ls:idx->bool) ixinl (x:idx->(idx->num)->A) IN
      ring_carrier (rh_signal_ring r Ls (ixsum (Xs:idx->bool) (ixnums 2))) /\
    rh_signal_var r Ls (ixinr (j:idx)) IN
      ring_carrier (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
      ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
      MATCH_MP_TAC RH_SIGNAL_VAR THEN ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; POLY_RING_CLAUSES; RH_LOCAL_DATA_IMAGE_VAR;
    RH_LOCAL_DATA_IMAGE_RENAME]);;

let RH_TAG_SEPARATE_IMAGE_UV = prove
 (`!(r:A ring) (k:B ring) p D (Ls:idx->bool) (Xs:idx->bool) l.
        rh_local_data_valid r k p D /\ l IN Ls
        ==> rh_local_data_image D l
              (ring_mul (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
                 (ring_neg (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
                    (rh_signal_var r Ls (ixinr (Ixn 0))))
                 (rh_signal_var r Ls (ixinr (Ixn 1)))) =
            poly_mul k (poly_neg k (poly_var k (ixinr (Ixn 0))))
                       (poly_var k (ixinr (Ixn 1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `Ls:idx->bool`; `ixsum (Xs:idx->bool) (ixnums 2)`; `l:idx`]
    RH_TAG_SEPARATE_IMAGE_HOM) THEN
  ASM_SMT_TAC[RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_NEG; RING_NEG; POLY_RING_CLAUSES; RH_LOCAL_DATA_IMAGE_VAR]);;

let RH_TAG_SEPARATE_FACTORS = prove
 (`!(k:B ring) a b.
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> (!i. rh_paired_translation_factors k a b i IN ring_carrier k) /\
            rh_paired_translation_factors k a b (ixinr (Ixn 0)) = a /\
            rh_paired_translation_factors k a b (ixinr (Ixn 1)) = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_paired_translation_factors; TR_BASIC_IXCASE; TR_BASIC_IDX_INJ;
              ARITH_EQ] THEN
  ASM_SMT_TAC[ixcase; RING_1]);;

let RH_TAG_SEPARATE_EIGEN_RENAME_VAR = prove
 (`!(k:B ring) s a b (Xs:idx->bool) f j.
        s IN ring_carrier k /\ FINITE Xs /\ f IN ring_carrier (powser_ring k Xs)
        ==> rh_mv_rescale k
              (rh_paired_translation_factors k (ring_pow k s a) (ring_pow k s b))
              (poly_mul k (rh_mv_rename k ixinl f) (poly_var k (ixinr j))) =
            poly_mul k
              (poly_const k (rh_paired_translation_factors k (ring_pow k s a)
                               (ring_pow k s b) (ixinr j)))
              (poly_mul k (rh_mv_rename k ixinl f) (poly_var k (ixinr j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `ring_pow (k:B ring) s a`; `ring_pow (k:B ring) s b`]
    RH_TAG_SEPARATE_FACTORS) THEN
  ASM_SIMP_TAC[RING_POW] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `(:idx)`;
                 `rh_paired_translation_factors (k:B ring) (ring_pow k s a) (ring_pow k s b)`]
    RH_TAG_RESCALE_MV_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_mul (k:B ring) (rh_mv_rename k ixinl (f:(idx->num)->B)) (poly_var k (ixinr j)) =
    ring_mul (powser_ring k (:idx)) (rh_mv_rename k ixinl f) (poly_var k (ixinr j))`
  SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RH_PAIRED_TRANSLATION_RESCALE_X;
    RH_PAIRED_TRANSLATION_RESCALE_FACTORS_RENAME; RH_TAG_SEPARATE_RING_LEMMA; POWSER_RING_CLAUSES;
      POWSER_VAR; POWSER_CONST; RH_MV_RENAME_IN_POWSER]);;

let RH_TAG_SEPARATE_EIGEN_UV = prove
 (`!(k:B ring) s a b.
        s IN ring_carrier k
        ==> rh_mv_rescale k
              (rh_paired_translation_factors k (ring_pow k s a) (ring_pow k s b))
              (poly_mul k (poly_neg k (poly_var k (ixinr (Ixn 0))))
                          (poly_var k (ixinr (Ixn 1)))) =
            poly_mul k (poly_const k (ring_pow k s (a + b)))
              (poly_mul k (poly_neg k (poly_var k (ixinr (Ixn 0))))
                          (poly_var k (ixinr (Ixn 1))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `(:idx)`;
                 `rh_paired_translation_factors (k:B ring) (ring_pow k s a) (ring_pow k s b)`]
    RH_TAG_RESCALE_MV_HOM) THEN
  ASM_SIMP_TAC[RH_TAG_SEPARATE_FACTORS; RING_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_var (k:B ring) (ixinr (Ixn 0)) IN ring_carrier (powser_ring k (:idx)) /\
    poly_var k (ixinr (Ixn 1)) IN ring_carrier (powser_ring k (:idx)) /\
    poly_const k (ring_pow k s a) IN ring_carrier (powser_ring k (:idx)) /\
    poly_const k (ring_pow k s b) IN ring_carrier (powser_ring k (:idx))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_VAR; POWSER_CONST; IN_UNIV; RING_POW];
      ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul (k:B ring) (poly_neg k (poly_var k (ixinr (Ixn 0))))
               (poly_var k (ixinr (Ixn 1))) =
    ring_mul (powser_ring k (:idx))
      (ring_neg (powser_ring k (:idx)) (poly_var k (ixinr (Ixn 0))))
      (poly_var k (ixinr (Ixn 1)))`
  SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_NEG; RING_NEG;
    RH_PAIRED_TRANSLATION_RESCALE_X; RH_TAG_SEPARATE_RING_LEMMA; POWSER_RING_CLAUSES; RING_POW_ADD;
    POLY_CONST_MUL; RH_TAG_SEPARATE_FACTORS; RING_POW]);;

let RH_TAG_SEPARATE_SHIFT_PHASE = prove
 (`!(r:A ring) (k:B ring) p D (Ls:idx->bool) (Xs:idx->bool)
    (zz:idx->idx->(idx->num)->A) n z.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        FINITE Xs /\
        (!i. i IN ixnums 2 ==> zz i IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        (!i l. i IN ixnums 2 /\ l IN Ls ==> zz i l monomial_1 = ring_0 r) /\
        z IN ring_carrier (rh_signal_ring r Ls (ixsum Xs (ixnums 2))) /\
        rh_signal_vanishes r Ls z
        ==> rh_bose_weight_shift k Ls
              (\i. rh_signal_map Ls (rh_local_data_phi D) (zz i))
              (rh_local_data_phase k Ls D n z) =
            rh_local_data_phase k Ls D n (rh_signal_shift r Ls zz z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_local_data_phi D)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_local_data_valid]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN ixnums 2
        ==> rh_signal_map Ls (rh_local_data_phi (D:(A,B)rh_local_data))
              ((zz:idx->idx->(idx->num)->A) i) IN
            ring_carrier (rh_signal_ring (k:B ring) Ls Xs)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i l. i IN ixnums 2 /\ l IN Ls
          ==> rh_signal_map Ls (rh_local_data_phi (D:(A,B)rh_local_data))
                ((zz:idx->idx->(idx->num)->A) i) l monomial_1 = ring_0 (k:B ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_SIGNAL_MAP_APPLY; o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_signal_shift r Ls (zz:idx->idx->(idx->num)->A) z IN
      ring_carrier (rh_signal_ring (r:A ring) Ls (ixsum Xs (ixnums 2))) /\
    rh_signal_map Ls (rh_local_data_phi (D:(A,B)rh_local_data)) z IN
      ring_carrier (rh_signal_ring (k:B ring) Ls (ixsum Xs (ixnums 2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum Xs (ixnums 2))` THEN
      ASM_SIMP_TAC[RH_SIGNAL_SHIFT];
      EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum Xs (ixnums 2))` THEN
      ASM_SIMP_TAC[RH_SIGNAL_MAP]];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `Ls:idx->bool` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_weight_shift; RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[rh_local_data_phase; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_WEIGHT_SHIFT_APPLY] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`; `Ls:idx->bool`;
    `ixsum (Xs:idx->bool) (ixnums 2)`; `n:num`; `z:idx->(idx->num)->A`; `l:idx`;
    `\i. rh_signal_shift_var (k:B ring) (Ls:idx->bool)
           (\i. rh_signal_map Ls (rh_local_data_phi (D:(A,B)rh_local_data))
                  ((zz:idx->idx->(idx->num)->A) i)) i l`]
   RH_LOCAL_DATA_SUBST_PHASE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_SIGNAL_HAS_SUBST_SHIFT_VAR; TR_BASIC_FINITE_IXNUMS];
      X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_TAG_SEPARATE_SIGNAL_POWSER THEN
      MAP_EVERY EXISTS_TAC [`Ls:idx->bool`; `ixsum (Xs:idx->bool) (ixnums 2)`] THEN
      ASM_SMT_TAC[RH_BOSE_SHIFT_VAR_IN]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_PHASE_APPLY] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_IMAGE_APPLY] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `Ls:idx->bool`; `Xs:idx->bool`; `ixnums 2`;
    `\i. rh_signal_map Ls (rh_local_data_phi (D:(A,B)rh_local_data))
           ((zz:idx->idx->(idx->num)->A) i)`;
    `rh_signal_map Ls (rh_local_data_phi (D:(A,B)rh_local_data))
       (z:idx->(idx->num)->A)`; `l:idx`]
   RH_SIGNAL_SUBST_SHIFT_VAR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `Ls:idx->bool`; `Xs:idx->bool`; `ixnums 2`;
    `zz:idx->idx->(idx->num)->A`; `rh_local_data_phi (D:(A,B)rh_local_data)`;
    `z:idx->(idx->num)->A`] RH_SIGNAL_MAP_SHIFT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let RH_TAG_SEPARATE_RESCALE_CMUL = prove
 (`!(k:B ring) (c:idx->B) a (f:(idx->num)->B).
        a IN ring_carrier k /\ f IN ring_carrier (powser_ring k (:idx))
        ==> rh_mv_rescale k c (poly_mul k (poly_const k a) f) =
            poly_mul k (poly_const k a) (rh_mv_rescale k c f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries (k:B ring) (f:(idx->num)->B) /\
                ring_powerseries k (rh_mv_rescale k (c:idx->B) f)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `(:idx)`; `c:idx->B`; `f:(idx->num)->B`]
      RH_TAG_RESCALE_IN) THEN
    UNDISCH_TAC `(f:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST] THEN
  SUBGOAL_THEN `!m. (f:(idx->num)->B) m IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_powerseries]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TAG_RESCALE_ALT; RING_MUL; RH_TAG_SEPARATE_RING_LEMMA;
    RH_TAG_RESCALE_FACTOR_IN]);;

let RH_TAG_SEPARATE_POWSER_INFINITE = prove
 (`!(k:B ring) (s:V->bool) p m.
        p IN ring_carrier (powser_ring k s) /\ ~FINITE (monomial_vars m)
        ==> p m = ring_0 k`,
  ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries; INFINITE]);;

let RH_TAG_SEPARATE_RESCALE_SUBST = prove
 (`!(k:B ring) (c:idx->B) (h:(idx->num)->B) (E:(1->num)->B).
        (!i. c i IN ring_carrier k) /\
        h IN ring_carrier (powser_ring k (:idx)) /\ h monomial_1 = ring_0 k /\
        (!j. coeff j E IN ring_carrier k)
        ==> rh_mv_rescale k c (rh_powser_subst k h E) =
            rh_powser_subst k (rh_mv_rescale k c h) E`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `(:idx)`; `c:idx->B`] RH_TAG_RESCALE_MV_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC(MATCH_MP POWSER_RING_IMP_POWERSERIES (ASSUME
   `(h:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))`)) THEN
  SUBGOAL_THEN
   `rh_mv_rescale (k:B ring) (c:idx->B) h IN ring_carrier (powser_ring k (:idx)) /\
    rh_mv_rescale k c h monomial_1 = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; rh_mv_rescale];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP POWSER_RING_IMP_POWERSERIES (ASSUME
   `rh_mv_rescale (k:B ring) (c:idx->B) h IN ring_carrier (powser_ring k (:idx))`)) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:idx->num` THEN
  ASM_CASES_TAC `FINITE (monomial_vars (m:idx->num))` THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_TAG_SEPARATE_POWSER_INFINITE; RING_HOMOMORPHISM_IN_CARRIER;
      RH_LOCAL_DATA_SUBST_IN]] THEN
  MP_TAC(ISPECL [`k:B ring`; `c:idx->B`; `rh_powser_subst (k:B ring) (h:(idx->num)->B) E`]
    RH_TAG_RESCALE_ALT) THEN
  ANTS_TAC THENL [REWRITE_TAC[rh_powser_subst; RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
  BETA_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:(idx->num)->B`; `E:(1->num)->B`; `1`;
                 `monomial_deg (m:idx->num)`; `m:idx->num`] RH_POWSER_SUBST_TRUNC) THEN
  ASM_SIMP_TAC[RING_POW_1; RING_0; LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_mv_rescale (k:B ring) (c:idx->B) h`; `E:(1->num)->B`; `1`;
                 `monomial_deg (m:idx->num)`; `m:idx->num`] RH_POWSER_SUBST_TRUNC) THEN
  ASM_SIMP_TAC[RING_POW_1; RING_0; LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LT; RH_TAG_RESCALE_FACTOR_IN; RING_MUL; RH_POWSER_POW_COEFF_IN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `poly_pow (k:B ring) (rh_mv_rescale k (c:idx->B) h) a =
    rh_mv_rescale k c (poly_pow k h a)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[poly_pow; RING_HOMOMORPHISM_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TAG_RESCALE_ALT; RH_POWSER_POW_COEFF_IN; RH_TAG_SEPARATE_RING_LEMMA;
    RH_TAG_RESCALE_FACTOR_IN]);;

let RH_TAG_SEPARATE_RESCALE_PHASE = prove
 (`!(r:A ring) (k:B ring) p D (Ls:idx->bool) (Xs:idx->bool) (c:idx->B) n m z.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        (!i. c i IN ring_carrier k) /\
        z IN ring_carrier (rh_signal_ring r Ls Xs) /\ rh_signal_vanishes r Ls z /\
        (!l. l IN Ls
             ==> rh_mv_rescale k c (rh_local_data_image D l z) =
                 poly_mul k (poly_const k (ring_pow k (rh_local_data_s D) m))
                   (rh_local_data_image D l z))
        ==> rh_bose_weight_rescale k Ls c (rh_local_data_phase k Ls D n z) =
            rh_local_data_phase k Ls D (n + m) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_local_data_pi (D:(A,B)rh_local_data) IN ring_carrier k /\
    rh_local_data_s D IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_local_data_valid]; ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `Ls:idx->bool` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_weight_rescale; RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[rh_local_data_phase; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:idx`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_WEIGHT_RESCALE_APPLY] THEN
  MP_TAC(SPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                `Ls:idx->bool`; `Xs:idx->bool`; `n:num`; `z:idx->(idx->num)->A`;
                `l:idx`] RH_LOCAL_DATA_PHASE_EQ_EXP) THEN
  MP_TAC(SPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                `Ls:idx->bool`; `Xs:idx->bool`; `n + m:num`; `z:idx->(idx->num)->A`;
                `l:idx`] RH_LOCAL_DATA_PHASE_EQ_EXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `Ls:idx->bool`; `Xs:idx->bool`; `l:idx`; `z:idx->(idx->num)->A`]
    RH_LOCAL_DATA_IMAGE_POWSER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_local_data_image (D:(A,B)rh_local_data) l (z:idx->(idx->num)->A)
                  monomial_1 = ring_0 k` ASSUME_TAC THENL
   [REWRITE_TAC[rh_local_data_image; o_THM] THEN
    ASM_SMT_TAC[rh_signal_vanishes; RING_HOMOMORPHISM_0; rh_local_data_valid];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. coeff j (rh_powser_exp (k:B ring)) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[COEFF] THEN MP_TAC(SPEC_ALL RH_LOCAL_DATA_EXP_IN) THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  ABBREV_TAC `y = rh_local_data_image (D:(A,B)rh_local_data) l (z:idx->(idx->num)->A)` THEN
  ABBREV_TAC `e = ring_mul (k:B ring) (rh_local_data_pi (D:(A,B)rh_local_data))
                    (ring_pow k (rh_local_data_s D) n)` THEN
  SUBGOAL_THEN `(e:B) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP POWSER_RING_IMP_POWERSERIES (ASSUME
   `(y:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))`)) THEN
  MP_TAC(ISPECL [`k:B ring`; `c:idx->B`; `poly_mul (k:B ring) (poly_const k (e:B)) (y:(idx->num)->B)`;
                 `rh_powser_exp (k:B ring)`] RH_TAG_SEPARATE_RESCALE_SUBST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; RING_POWERSERIES_MUL;
        RING_POWERSERIES_CONST];
      ASM_SIMP_TAC[POWSER_MUL_CONST; RING_MUL_RZERO]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RH_TAG_SEPARATE_RESCALE_CMUL; POLY_CONST_MUL; RING_POW; POLY_MUL_ASSOC;
    RING_POWERSERIES_CONST; RING_POW_ADD; RING_MUL_ASSOC]);;

let RH_TAG_SEPARATE_CONJUGATE = prove
 (`!(r:A ring) (k:B ring) p D (Ls:idx->bool) (Xs:idx->bool) w a b x y.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D /\
        FINITE Xs /\
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs) /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\
        y IN ring_carrier (rh_signal_ring r Ls Xs) /\
        rh_signal_vanishes r Ls x /\ rh_signal_vanishes r Ls y
        ==> rh_bose_weight_shift k Ls
              (\i. rh_signal_map Ls (rh_local_data_phi D)
                     (if i = Ixn 1 then ring_neg (rh_signal_ring r Ls Xs) y
                      else ring_neg (rh_signal_ring r Ls Xs) x))
              (rh_bose_weight_rescale k Ls
                 (rh_paired_translation_factors k
                    (ring_pow k (rh_local_data_s D) a)
                    (ring_pow k (rh_local_data_s D) b))
                 (rh_local_data_paired_weight r k Ls Xs D
                    (ring_mul (rh_bose_weight_ring k Ls Xs) w
                       (rh_local_data_phase k Ls D (a + b)
                          (ring_mul (rh_signal_ring r Ls Xs) x y))))) =
            rh_bose_weight_rescale k Ls
              (rh_paired_translation_factors k
                 (ring_pow k (rh_local_data_s D) a)
                 (ring_pow k (rh_local_data_s D) b))
              (rh_local_data_separated r k Ls Xs D w a b x y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_local_data_s (D:(A,B)rh_local_data) IN ring_carrier k /\
    ring_homomorphism (r:A ring,k:B ring) (rh_local_data_phi D)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_local_data_valid]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `ring_pow (k:B ring) (rh_local_data_s (D:(A,B)rh_local_data)) a`;
                 `ring_pow (k:B ring) (rh_local_data_s (D:(A,B)rh_local_data)) b`;
                 `Ls:idx->bool`; `Xs:idx->bool`] RH_PAIRED_TRANSLATION_RESCALE_RENAME) THEN
  MP_TAC(ISPECL [`k:B ring`; `ring_pow (k:B ring) (rh_local_data_s (D:(A,B)rh_local_data)) a`;
                 `ring_pow (k:B ring) (rh_local_data_s (D:(A,B)rh_local_data)) b`]
    RH_TAG_SEPARATE_FACTORS) THEN
  ABBREV_TAC
   `c = rh_paired_translation_factors (k:B ring)
          (ring_pow k (rh_local_data_s (D:(A,B)rh_local_data)) a)
          (ring_pow k (rh_local_data_s D) b)` THEN
  ASM_SIMP_TAC[RING_POW] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `Ls:idx->bool`; `ixsum (Xs:idx->bool) (ixnums 2)`;
                 `c:idx->B`] RH_BOSE_WEIGHT_RESCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "resc") THEN
  MP_TAC(ISPECL [`k:B ring`; `Ls:idx->bool`; `Xs:idx->bool`;
                 `ixsum (Xs:idx->bool) (ixnums 2)`; `ixinl`] RH_BOSE_WEIGHT_RENAME) THEN
  ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`;
                 `ixsum (Xs:idx->bool) (ixnums 2)`; `ixinl`] RH_SIGNAL_RENAME) THEN
  REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN DISCH_THEN(LABEL_TAC "ren") THEN
  SUBGOAL_THEN
   `rh_signal_var (r:A ring) (Ls:idx->bool) (ixinr (Ixn 0)) IN
      ring_carrier (rh_signal_ring r Ls (ixsum (Xs:idx->bool) (ixnums 2))) /\
    rh_signal_var r Ls (ixinr (Ixn 1)) IN
      ring_carrier (rh_signal_ring r Ls (ixsum Xs (ixnums 2))) /\
    rh_signal_rename r Ls ixinl (x:idx->(idx->num)->A) IN
      ring_carrier (rh_signal_ring r Ls (ixsum Xs (ixnums 2))) /\
    rh_signal_rename r Ls ixinl (y:idx->(idx->num)->A) IN
      ring_carrier (rh_signal_ring r Ls (ixsum Xs (ixnums 2))) /\
    ring_mul (rh_signal_ring r Ls Xs) x y IN ring_carrier (rh_signal_ring r Ls Xs) /\
    rh_signal_vanishes r Ls (ring_mul (rh_signal_ring r Ls Xs) x y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS;
     RING_HOMOMORPHISM_IN_CARRIER; RING_MUL; RH_SIGNAL_VANISHES_MUL_RIGHT];
    ALL_TAC] THEN
  REWRITE_TAC[rh_local_data_paired_weight; rh_local_data_separated] THEN
  ABBREV_TAC
   `nuv = ring_mul (rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum (Xs:idx->bool) (ixnums 2)))
            (ring_neg (rh_signal_ring r Ls (ixsum Xs (ixnums 2)))
               (rh_signal_var r Ls (ixinr (Ixn 0))))
            (rh_signal_var r Ls (ixinr (Ixn 1)))` THEN
  ABBREV_TAC
   `xv = ring_mul (rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum (Xs:idx->bool) (ixnums 2)))
            (rh_signal_rename r Ls ixinl (x:idx->(idx->num)->A))
            (rh_signal_var r Ls (ixinr (Ixn 1)))` THEN
  ABBREV_TAC
   `yu = ring_mul (rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum (Xs:idx->bool) (ixnums 2)))
            (rh_signal_rename r Ls ixinl (y:idx->(idx->num)->A))
            (rh_signal_var r Ls (ixinr (Ixn 0)))` THEN
  SUBGOAL_THEN
   `(nuv:idx->(idx->num)->A) IN
      ring_carrier (rh_signal_ring r Ls (ixsum (Xs:idx->bool) (ixnums 2))) /\
    (xv:idx->(idx->num)->A) IN ring_carrier (rh_signal_ring r Ls (ixsum Xs (ixnums 2))) /\
    (yu:idx->(idx->num)->A) IN ring_carrier (rh_signal_ring r Ls (ixsum Xs (ixnums 2))) /\
    rh_signal_vanishes (r:A ring) (Ls:idx->bool) nuv /\
    rh_signal_vanishes r Ls xv /\ rh_signal_vanishes r Ls yu`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_NEG; RH_SIGNAL_VANISHES_VAR;
     RH_SIGNAL_VANISHES_MUL_LEFT];
    ALL_TAC] THEN
  SUBGOAL_THEN `Ixn 0 IN ixnums 2 /\ Ixn 1 IN ixnums 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] RH_LOCAL_DATA_PHASE_IN)) THEN
  SUBGOAL_THEN
   `rh_bose_weight_rename (k:B ring) (Ls:idx->bool) ixinl (w:idx->(idx->num)->B) IN
      ring_carrier (rh_bose_weight_ring k Ls (ixsum (Xs:idx->bool) (ixnums 2)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN Ls
        ==> rh_local_data_image (D:(A,B)rh_local_data) l (x:idx->(idx->num)->A) IN
              ring_carrier (powser_ring (k:B ring) Xs) /\
            rh_local_data_image D l (y:idx->(idx->num)->A) IN
              ring_carrier (powser_ring k Xs)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_IMAGE_POWSER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_weight_rescale (k:B ring) (Ls:idx->bool) c
      (rh_local_data_phase k Ls (D:(A,B)rh_local_data) 0 (nuv:idx->(idx->num)->A)) =
    rh_local_data_phase k Ls D (a + b) nuv /\
    rh_bose_weight_rescale k Ls c (rh_local_data_phase k Ls D a (xv:idx->(idx->num)->A)) =
    rh_local_data_phase k Ls D (a + b) xv /\
    rh_bose_weight_rescale k Ls c (rh_local_data_phase k Ls D b (yu:idx->(idx->num)->A)) =
    rh_local_data_phase k Ls D (a + b) yu`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                     `Ls:idx->bool`; `ixsum (Xs:idx->bool) (ixnums 2)`; `c:idx->B`;
                     `0`; `a + b:num`; `nuv:idx->(idx->num)->A`]
        RH_TAG_SEPARATE_RESCALE_PHASE) THEN
      ASM_SMT_TAC[RH_TAG_SEPARATE_IMAGE_UV; RH_TAG_SEPARATE_EIGEN_UV];
      ASM_SMT_TAC[RH_TAG_SEPARATE_RESCALE_PHASE; RH_TAG_SEPARATE_IMAGE_RV;
        RH_TAG_SEPARATE_EIGEN_RENAME_VAR];
      ASM_SMT_TAC[RH_TAG_SEPARATE_RESCALE_PHASE; RH_TAG_SEPARATE_IMAGE_RV;
        RH_TAG_SEPARATE_EIGEN_RENAME_VAR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (rh_bose_weight_ring (k:B ring) (Ls:idx->bool) (Xs:idx->bool))
      (w:idx->(idx->num)->B)
      (rh_local_data_phase k Ls (D:(A,B)rh_local_data) (a + b)
         (ring_mul (rh_signal_ring (r:A ring) Ls Xs) x y)) IN
    ring_carrier (rh_bose_weight_ring k Ls Xs)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `W' = ring_mul (rh_bose_weight_ring (k:B ring) (Ls:idx->bool) (Xs:idx->bool))
           (w:idx->(idx->num)->B)
           (rh_local_data_phase k Ls (D:(A,B)rh_local_data) (a + b)
              (ring_mul (rh_signal_ring (r:A ring) Ls Xs) x y))` THEN
  SUBGOAL_THEN
   `rh_bose_weight_rename (k:B ring) (Ls:idx->bool) ixinl (W':idx->(idx->num)->B) IN
      ring_carrier (rh_bose_weight_ring k Ls (ixsum (Xs:idx->bool) (ixnums 2)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (rh_bose_weight_ring (k:B ring) (Ls:idx->bool) (ixsum (Xs:idx->bool) (ixnums 2)))
      (rh_bose_weight_rename k Ls ixinl (w:idx->(idx->num)->B))
      (rh_local_data_phase k Ls (D:(A,B)rh_local_data) 0 (nuv:idx->(idx->num)->A)) IN
    ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs (ixnums 2))) /\
    ring_mul (rh_bose_weight_ring k Ls (ixsum Xs (ixnums 2)))
      (ring_mul (rh_bose_weight_ring k Ls (ixsum Xs (ixnums 2)))
        (rh_bose_weight_rename k Ls ixinl w)
        (rh_local_data_phase k Ls D 0 nuv))
      (rh_local_data_phase k Ls D a (xv:idx->(idx->num)->A)) IN
    ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs (ixnums 2)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL];
    ALL_TAC] THEN
  USE_THEN "resc" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  SUBGOAL_THEN
   `(!i. (if i = Ixn 1 then ring_neg (rh_signal_ring (r:A ring) Ls Xs) y
          else ring_neg (rh_signal_ring r Ls Xs) x) IN
         ring_carrier (rh_signal_ring r (Ls:idx->bool) (Xs:idx->bool))) /\
    (!i l. l IN Ls
           ==> (if i = Ixn 1 then ring_neg (rh_signal_ring r Ls Xs) y
                else ring_neg (rh_signal_ring r Ls Xs) x) l monomial_1 = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_NEG];
      ASM_SMT_TAC[RH_SIGNAL_VANISHES_NEG; rh_signal_vanishes]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. rh_signal_map Ls (rh_local_data_phi (D:(A,B)rh_local_data))
           (if i = Ixn 1 then ring_neg (rh_signal_ring (r:A ring) Ls Xs) y
            else ring_neg (rh_signal_ring r Ls Xs) x) IN
         ring_carrier (rh_signal_ring (k:B ring) (Ls:idx->bool) (Xs:idx->bool))) /\
    (!i l. l IN Ls
           ==> rh_signal_map Ls (rh_local_data_phi D)
                 (if i = Ixn 1 then ring_neg (rh_signal_ring r Ls Xs) y
                  else ring_neg (rh_signal_ring r Ls Xs) x) l monomial_1 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
      ASM_SIMP_TAC[RH_SIGNAL_MAP];
      DISCH_TAC THEN ASM_SIMP_TAC[RH_SIGNAL_MAP_APPLY; o_THM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_WEIGHT_SHIFT_MUL; TR_BASIC_FINITE_IXNUMS] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `Ls:idx->bool`; `Xs:idx->bool`; `ixnums 2`;
    `\i. rh_signal_map (Ls:idx->bool) (rh_local_data_phi (D:(A,B)rh_local_data))
           (if i = Ixn 1 then ring_neg (rh_signal_ring (r:A ring) Ls (Xs:idx->bool))
                                (y:idx->(idx->num)->A)
            else ring_neg (rh_signal_ring r Ls Xs) (x:idx->(idx->num)->A))`;
    `W':idx->(idx->num)->B`]
   RH_BOSE_WEIGHT_SHIFT_RENAME) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`; `Ls:idx->bool`;
    `Xs:idx->bool`;
    `\i. if i = Ixn 1 then ring_neg (rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool))
                              (y:idx->(idx->num)->A)
         else ring_neg (rh_signal_ring r Ls Xs) (x:idx->(idx->num)->A)`;
    `a + b:num`; `nuv:idx->(idx->num)->A`]
   RH_TAG_SEPARATE_SHIFT_PHASE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `rh_bose_weight_rename (k:B ring) (Ls:idx->bool) ixinl (W':idx->(idx->num)->B) =
    ring_mul (rh_bose_weight_ring k Ls (ixsum (Xs:idx->bool) (ixnums 2)))
      (rh_bose_weight_rename k Ls ixinl (w:idx->(idx->num)->B))
      (rh_local_data_phase k Ls (D:(A,B)rh_local_data) (a + b)
         (rh_signal_rename (r:A ring) Ls ixinl
            (ring_mul (rh_signal_ring r Ls Xs) x y)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RH_LOCAL_DATA_RENAME_PHASE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`;
    `\i. if i = Ixn 1 then ring_neg (rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool))
                              (y:idx->(idx->num)->A)
         else ring_neg (rh_signal_ring r Ls Xs) (x:idx->(idx->num)->A)`]
   RH_TAG_SEPARATE_SHIFT_UV) THEN
  ASM_REWRITE_TAC[TR_BASIC_IDX_INJ; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ren" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
  ABBREV_TAC `Zs = ixsum (Xs:idx->bool) (ixnums 2)` THEN
  ABBREV_TAC `u = rh_signal_var (r:A ring) (Ls:idx->bool) (ixinr (Ixn 0))` THEN
  ABBREV_TAC `v = rh_signal_var (r:A ring) (Ls:idx->bool) (ixinr (Ixn 1))` THEN
  ABBREV_TAC `rx = rh_signal_rename (r:A ring) (Ls:idx->bool) ixinl
                     (x:idx->(idx->num)->A)` THEN
  ABBREV_TAC `ry = rh_signal_rename (r:A ring) (Ls:idx->bool) ixinl
                     (y:idx->(idx->num)->A)` THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) Ls ixinl (ring_mul (rh_signal_ring r Ls Xs) x y) =
    ring_mul (rh_signal_ring r Ls (Zs:idx->bool)) rx ry /\
    rh_signal_vanishes r Ls (u:idx->(idx->num)->A) /\
    rh_signal_vanishes r Ls (v:idx->(idx->num)->A) /\
    rh_signal_vanishes r Ls rx /\ rh_signal_vanishes r Ls ry`
  (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RH_SIGNAL_VANISHES_VAR;
      RH_SIGNAL_VANISHES_RENAME];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul (rh_bose_weight_ring (k:B ring) (Ls:idx->bool) (Zs:idx->bool))
    (rh_bose_weight_rename k Ls ixinl (w:idx->(idx->num)->B)) (rh_local_data_phase k Ls
    (D:(A,B)rh_local_data) (a + b) (ring_add (rh_signal_ring (r:A ring) Ls Zs) (ring_add
    (rh_signal_ring r Ls Zs) nuv xv) (yu:idx->(idx->num)->A)))` THEN
  ASM_SMT_TAC[RH_LOCAL_DATA_PHASE_ADD; RH_TAG_SEPARATE_ASSOC_LEMMA;
    RH_TAG_SEPARATE_RING_LEMMA; RING_ADD; RING_NEG; RING_MUL;
    RH_SIGNAL_VANISHES_MUL_RIGHT; RH_SIGNAL_VANISHES_NEG; RH_SIGNAL_VANISHES_ADD]);;

let RH_TAG_SEPARATE_PRESS_TRANSLATE = prove
 (`!(r:A ring) (k:B ring) pr t TT pa pj pb a b z w w'.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        (!i. i IN ixnums 2 ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        (!i l. i IN ixnums 2 /\ l IN rh_bose_l TT ==> z i l monomial_1 = ring_0 r) /\
        rh_bose_taps r TT (z (Ixn 0)) (rh_pricing_adjust pr t a pa) /\
        rh_bose_taps r TT (z (Ixn 0)) (rh_pricing_adjust pr t a pj) /\
        rh_bose_taps r TT (z (Ixn 1)) (rh_pricing_adjust pr t b pb) /\
        w IN ring_carrier
               (rh_bose_weight_ring k (rh_bose_l TT) (ixsum (rh_bose_x TT) (ixnums 2))) /\
        w' IN ring_carrier
               (rh_bose_weight_ring k (rh_bose_l TT) (ixsum (rh_bose_x TT) (ixnums 2))) /\
        rh_bose_weight_shift k (rh_bose_l TT)
          (\i. rh_signal_map (rh_bose_l TT) (rh_pricing_map pr) (z i))
          (rh_bose_weight_rescale k (rh_bose_l TT)
             (rh_paired_translation_factors k a b) w) =
        rh_bose_weight_rescale k (rh_bose_l TT) (rh_paired_translation_factors k a b) w'
        ==> rh_bose_press k (rh_bose_paired r TT pa pj pb) pr t w =
            rh_bose_press k (rh_bose_paired r TT pa pj pb) pr t w'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(t = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(GEN `w:idx->(idx->num)->B` (SPEC_ALL RH_PAIRED_TRANSLATION_PRESS_RESCALE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RH_PAIRED_TRANSLATION_PRESS_SHIFT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_bose_weight_ring (k:B ring) (rh_bose_l (TT:(A)rh_bose))
                (ixsum (rh_bose_x TT) (ixnums 2))` THEN
  ASM_SIMP_TAC[RH_BOSE_WEIGHT_RESCALE; RH_TAG_SEPARATE_FACTORS]);;
let RH_TAG_SEPARATE_PRESS = prove
 (`!(r:A ring) (k:B ring) p D TT pa pj pb w a b x y
    (pr:pricing) t.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        rh_signal_vanishes r (rh_bose_l TT) x /\
        rh_signal_vanishes r (rh_bose_l TT) y /\
        rh_bose_taps r TT x
          (rh_pair_mk (rh_pair_site pa)
             (rh_pair_b pa + &a * rh_local_data_beta p D)) /\
        rh_bose_taps r TT x
          (rh_pair_mk (rh_pair_site pj)
             (rh_pair_b pj + &a * rh_local_data_beta p D)) /\
        rh_bose_taps r TT y
          (rh_pair_mk (rh_pair_site pb)
             (rh_pair_b pb + &b * rh_local_data_beta p D)) /\
        rh_pricing r k pr /\ &0 < t /\
        (!z. z IN ring_carrier r ==> rh_pricing_map pr z = rh_local_data_phi D z) /\
        lib_rlog (rh_pricing_v pr (rh_local_data_s D)) * t <= rh_local_data_beta p D
        ==> rh_bose_press k (rh_bose_paired r TT pa pj pb) pr t
              (rh_local_data_paired_weight r k (rh_bose_l TT) (rh_bose_x TT) D
                 (ring_mul (rh_bose_weights k TT) w
                    (rh_local_data_phase k (rh_bose_l TT) D (a + b)
                       (ring_mul (rh_bose_signals r TT) x y)))) =
            rh_bose_press k (rh_bose_paired r TT pa pj pb) pr t
              (rh_local_data_separated r k (rh_bose_l TT) (rh_bose_x TT) D w a b x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_local_data_s (D:(A,B)rh_local_data) IN ring_carrier k /\
    ~(rh_local_data_s D = ring_0 k) /\
    ring_homomorphism (r:A ring,k:B ring) (rh_local_data_phi D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_local_data_valid; RH_LOCAL_DATA_S_NE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `absolute_value (k:B ring) (rh_pricing_v (pr:pricing)) /\ ~(ring_1 k = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_pricing; rh_plane_price; rh_price; rh_flex_price;
     NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_TAG_SEPARATE_PRESS_TRANSLATE THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow k (rh_local_data_s (D:(A,B)rh_local_data)) a`;
    `ring_pow k (rh_local_data_s (D:(A,B)rh_local_data)) b`;
    `\i. if i = Ixn 1
         then ring_neg (rh_bose_signals (r:A ring) TT) (y:idx->(idx->num)->A)
         else ring_neg (rh_bose_signals r TT) x`] THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; RH_TAG_SEPARATE_ADJUST_TAP;
               TR_BASIC_IDX_INJ; ARITH_EQ] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_weights; rh_bose_signals]) THEN
  REWRITE_TAC[rh_bose_weights; rh_bose_signals] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] RH_LOCAL_DATA_PHASE_IN)) THEN
  ASM_SIMP_TAC[RH_TAG_SEPARATE_SEPARATED_IN] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_NEG];
    ASM_SMT_TAC[RH_SIGNAL_VANISHES_NEG; rh_signal_vanishes];
    ASM_SMT_TAC[RH_TAG_SEPARATE_PAIRED_WEIGHT_IN; RING_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_TAG_SEPARATE_CONJUGATE] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RH_TAG_SEPARATE_SIGNAL_MAP_EQ; RING_NEG]);;
let RH_LOCAL_DATA_BALANCED_OF_SEPARATED = prove
 (`!(r:A ring) (k:B ring) p D TT pa pj pb w a b x y.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        rh_signal_vanishes r (rh_bose_l TT) x /\
        rh_signal_vanishes r (rh_bose_l TT) y /\
        rh_bose_taps r TT x
          (rh_pair_mk (rh_pair_site pa)
             (rh_pair_b pa + &a * rh_local_data_beta p D)) /\
        rh_bose_taps r TT x
          (rh_pair_mk (rh_pair_site pj)
             (rh_pair_b pj + &a * rh_local_data_beta p D)) /\
        rh_bose_taps r TT y
          (rh_pair_mk (rh_pair_site pb)
             (rh_pair_b pb + &b * rh_local_data_beta p D)) /\
        rh_local_data_balanced r k p D (rh_bose_paired r TT pa pj pb)
          (rh_local_data_separated r k (rh_bose_l TT) (rh_bose_x TT) D w a b x y)
        ==> rh_local_data_balanced r k p D (rh_bose_paired r TT pa pj pb)
              (rh_local_data_paired_weight r k (rh_bose_l TT) (rh_bose_x TT) D
                 (ring_mul (rh_bose_weights k TT) w
                    (rh_local_data_phase k (rh_bose_l TT) D (a + b)
                       (ring_mul (rh_bose_signals r TT) x y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_local_data_balanced] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_LOCAL_DATA_REL_MONO) o
    GEN_REWRITE_RULE I [rh_local_data_balanced]) THEN
  ASM_SMT_TAC[rh_local_data_admissible; RH_LOCAL_DATA_ADMISSIBLE_ABS; RH_TAG_SEPARATE_PRESS;
    RH_LOCAL_DATA_ADMISSIBLE_HOT_S; ABSOLUTE_VALUE_POS_LT; LIB_RLOG_POS; REAL_DIV_RMUL;
    LIB_EREAL_LE_REFL; RH_LOCAL_DATA_ADMISSIBLE_COLD; rh_local_data_valid; RH_LOCAL_DATA_S_NE_ZERO;
      RH_LOCAL_DATA_BETA_POS]);;
