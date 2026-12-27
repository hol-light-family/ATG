(* ========================================================================= *)
(* Basic lemmas on the data of the spectral inequality: coordinates of a     *)
(* pair in the basis of a flag, scaling, the height delta of a pair at a     *)
(* finite place, what beal_spectral_flag_fits gives at a place, and the      *)
(* finiteness statements for an input.                                       *)
(*                                                                           *)
(*   beal_spectral_input_pivot s v    the pivot of x for the flag at v       *)
(* (the only definition; the vocabulary is that of Beal/beal_spectral.ml).   *)
(*                                                                           *)
(* Encoding (head of Beal/beal_spectral.ml).                                 *)
(* - A pair z is z:complex#complex and all arithmetic is complex arithmetic. *)
(*   BEAL_SPECTRAL_FLAG_DET_CAST, _FLAG_ALPHA_NE_ZERO, _FLAG_COORDS,         *)
(*   _FLAG_PIVOT_SMUL, _FLAG_CROSS_SMUL, _FLAG_SLOPE_SMUL are identities     *)
(*   between complex numbers WITHOUT typing hypotheses: they hold in every   *)
(*   subring of the complex numbers (k, its integers, the algebraic numbers, *)
(*   the complex numbers). The multiple a . z is (a * FST z,a * SND z).      *)
(* - A pair z in k is FST z IN ring_carrier k /\ SND z IN ring_carrier k;    *)
(*   z = 0 is z = (Cx(&0),Cx(&0)); a finite place is                         *)
(*   v IN tr_arith_fin_place k.                                              *)
(* - That a function f on the finite places has finite support is            *)
(*     FINITE {v | v IN tr_arith_fin_place k /\ ~(f v = &0)}                 *)
(*   (as in Beal/beal_weighted.ml); BEAL_SPECTRAL_EVENTUALLY_DELTA is        *)
(*   stated so.                                                              *)
(* - The logarithm of a positive quantity (a hypothesis makes it so) is log: *)
(*   BEAL_SPECTRAL_DELTA_SMUL (a nonzero), BEAL_SPECTRAL_FLAG_FITS_DELTA_EQ  *)
(*   and BEAL_SPECTRAL_INPUT_LOG_PIVOT (the pivot is nonzero).               *)
(* - BEAL_SPECTRAL_FLAG_MAP_PIVOT, _FLAG_MAP_CROSS are                       *)
(*   stated for a ring homomorphism g from a number field inside C to the    *)
(*   complex numbers: the complex embeddings and the elements of the Galois  *)
(*   group (BEAL_SPECTRAL_GAL_HOM).                                          *)
(* - BEAL_SPECTRAL_FLAG_FITS_IFF has no hypothesis (it unfolds the two       *)
(*   definitions). BEAL_SPECTRAL_FLAG_FITS_SMUL needs no typing: a is any    *)
(*   nonzero complex number.                                                 *)
(* - BEAL_SPECTRAL_INPUT_COE_PIVOT is the definition of                      *)
(*   beal_spectral_input_pivot.                                              *)
(* - BEAL_SPECTRAL_FLAG_V_BOUND_IFF is stated for the absolute value f of    *)
(*   beal_vbound and needs prime p only.                                     *)
(* - Typing hypotheses that the proofs do not need are omitted               *)
(*   (BEAL_SPECTRAL_INPUT_FINITE_W,                                          *)
(*   _INPUT_FINITE_PSI, _INPUT_EXISTS_BOUND_W,                               *)
(*   BEAL_SPECTRAL_FLAG_NULL_PSI_EQ_ZERO).                                   *)
(* - BEAL_SPECTRAL_FLAG_CLOSED, BEAL_SPECTRAL_FLAG_INT_CLOSED: cross, pivot, *)
(*   slope of a pair in k are in k; cross and pivot of a pair of integers    *)
(*   are integers. BEAL_SPECTRAL_FLAG_PSI_LOG: the integral psi in the       *)
(*   variable t = log u (head of Beal/beal_spectral.ml).                     *)
(* Inputs: Beal/beal_spectral.ml; Beal/beal_spectral_support_field.ml (the   *)
(* operations of k; the proofs cite BEAL_SPECTRAL_FIELD_CLOSED,              *)
(* _FIELD_INT_CLOSED, _FIELD_HOM_CLAUSES, _FIELD_CLAUSES, _ABV_CLAUSES); of  *)
(* the theory of the places the proofs cite                                  *)
(* TR_ARITH_FIN_PLACE_EVENTUALLY_ONE (Tensor/tr_arith_place_value.ml).       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 43 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral.ml";;
needs "Beal/beal_spectral_support_field.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The typing of cross, pivot and slope (in k for a pair in k; cross and     *)
(* pivot are integers for a pair of integers).                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_SPECTRAL_FLAG_CLOSED = prove
 (`!k fl z.
        beal_spectral_field k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k
        ==> beal_spectral_flag_pivot fl z IN ring_carrier k /\
            beal_spectral_flag_cross fl z IN ring_carrier k /\
            beal_spectral_flag_slope fl z IN ring_carrier k`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_CLOSED; beal_spectral_flag_pivot;
    beal_spectral_flag_cross; beal_spectral_flag_slope]);;

let BEAL_SPECTRAL_FLAG_INT_CLOSED = prove
 (`!k fl z.
        beal_spectral_field k /\
        FST z IN ring_carrier(ring_of_integers k) /\
        SND z IN ring_carrier(ring_of_integers k)
        ==> beal_spectral_flag_pivot fl z IN
            ring_carrier(ring_of_integers k) /\
            beal_spectral_flag_cross fl z IN
            ring_carrier(ring_of_integers k)`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_INT_CLOSED; beal_spectral_flag_pivot;
    beal_spectral_flag_cross]);;

(* ------------------------------------------------------------------------- *)
(* Flags under ring homomorphisms.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_SPECTRAL_FLAG_MAP_PIVOT = prove
 (`!k g fl z.
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) g /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k
        ==> g(beal_spectral_flag_pivot fl z) =
            beal_spectral_flag_pivot fl (g(FST z),g(SND z))`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_HOM_CLAUSES; BEAL_SPECTRAL_FIELD_CLOSED;
    beal_spectral_flag_pivot]);;

let BEAL_SPECTRAL_FLAG_MAP_CROSS = prove
 (`!k g fl z.
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) g /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k
        ==> g(beal_spectral_flag_cross fl z) =
            beal_spectral_flag_cross fl (g(FST z),g(SND z))`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_HOM_CLAUSES; BEAL_SPECTRAL_FIELD_CLOSED;
    beal_spectral_flag_cross]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates in the basis of a flag.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_SPECTRAL_FLAG_DET_CAST = prove
 (`!fl. Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) *
        Cx(real_of_int(SND(beal_spectral_flag_beta fl))) -
        Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) *
        Cx(real_of_int(FST(beal_spectral_flag_beta fl))) = Cx(&1)`,
  ASM_SMT_TAC[CX_MUL; CX_SUB; BEAL_SPECTRAL_FLAG_DET]);;

let BEAL_SPECTRAL_FLAG_ALPHA_NE_ZERO = prove
 (`!fl. ~((Cx(real_of_int(FST(beal_spectral_flag_alpha fl))),
           Cx(real_of_int(SND(beal_spectral_flag_alpha fl)))) =
          (Cx(&0),Cx(&0)))`,
  GEN_TAC THEN MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_DET_CAST) THEN
  REWRITE_TAC[PAIR_EQ] THEN CONV_TAC COMPLEX_RING);;

(* z = pivot * alpha + cross * beta, in both components *)
let BEAL_SPECTRAL_FLAG_COORDS = prove
 (`!fl z.
        FST z =
        beal_spectral_flag_pivot fl z *
        Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) +
        beal_spectral_flag_cross fl z *
        Cx(real_of_int(FST(beal_spectral_flag_beta fl))) /\
        SND z =
        beal_spectral_flag_pivot fl z *
        Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) +
        beal_spectral_flag_cross fl z *
        Cx(real_of_int(SND(beal_spectral_flag_beta fl)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_DET_CAST) THEN
  REWRITE_TAC[beal_spectral_flag_pivot; beal_spectral_flag_cross] THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_SPECTRAL_FLAG_PIVOT_SMUL = prove
 (`!fl a z.
        beal_spectral_flag_pivot fl (a * FST z,a * SND z) =
        a * beal_spectral_flag_pivot fl z`,
  REWRITE_TAC[beal_spectral_flag_pivot] THEN CONV_TAC COMPLEX_RING);;

let BEAL_SPECTRAL_FLAG_CROSS_SMUL = prove
 (`!fl a z.
        beal_spectral_flag_cross fl (a * FST z,a * SND z) =
        a * beal_spectral_flag_cross fl z`,
  REWRITE_TAC[beal_spectral_flag_cross] THEN CONV_TAC COMPLEX_RING);;

let BEAL_SPECTRAL_FLAG_SLOPE_SMUL = prove
 (`!fl z a.
        ~(a = Cx(&0))
        ==> beal_spectral_flag_slope fl (a * FST z,a * SND z) =
            beal_spectral_flag_slope fl z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_spectral_flag_slope; BEAL_SPECTRAL_FLAG_PIVOT_SMUL;
              BEAL_SPECTRAL_FLAG_CROSS_SMUL] THEN
  ASM_CASES_TAC `beal_spectral_flag_pivot fl z = Cx(&0)` THENL
   [ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_RZERO; COMPLEX_INV_0];
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* beal_spectral_flag_fits against beal_spectral_flag_fits_local, scaling,   *)
(* null flags.                                                               *)
(* ------------------------------------------------------------------------- *)

(* No hypothesis: the two definitions unfold to the same *)
let BEAL_SPECTRAL_FLAG_FITS_IFF = prove
 (`!k emb fl v z.
        beal_spectral_flag_fits k emb fl v z <=>
        beal_spectral_flag_fits_local (tr_arith_fin_place_res_prime k v)
                                      (emb v) fl z`,
  REWRITE_TAC[beal_spectral_flag_fits; beal_spectral_flag_fits_local]);;

(* No typing is needed: a is any nonzero complex number *)
let BEAL_SPECTRAL_FLAG_FITS_SMUL = prove
 (`!k emb fl v z a.
        beal_spectral_flag_fits k emb fl v z /\ ~(a = Cx(&0))
        ==> beal_spectral_flag_fits k emb fl v (a * FST z,a * SND z)`,
  SIMP_TAC[beal_spectral_flag_fits; BEAL_SPECTRAL_FLAG_PIVOT_SMUL;
           BEAL_SPECTRAL_FLAG_SLOPE_SMUL; COMPLEX_ENTIRE]);;

let BEAL_SPECTRAL_FLAG_NULL_PSI_EQ_ZERO = prove
 (`!fl bi. beal_spectral_flag_null fl ==> beal_spectral_flag_psi fl bi = &0`,
  SIMP_TAC[beal_spectral_flag_null; beal_spectral_flag_psi; real_div; REAL_MUL_LZERO;
    REAL_MUL_RZERO; REAL_SUB_REFL; REAL_ARITH `min (&0) (min (&0) (&0)) = &0`;
    REAL_INTEGRAL_0]);;

(* The integral psi in the variable t = log u *)
let BEAL_SPECTRAL_FLAG_PSI_LOG = prove
 (`!fl bi.
        beal_spectral_flag_psi fl bi =
        real_integral
          (real_interval[log(beal_band_lo bi),log(beal_band_hi bi)])
          (\t. min (beal_spectral_flag_w fl)
                   (min (&2 * beal_spectral_flag_c fl / exp t -
                         beal_spectral_flag_w fl)
                        (beal_spectral_flag_d fl / exp t)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_spectral_flag_psi] THEN
  MP_TAC(SPEC_ALL BEAL_BAND_POS) THEN
  MP_TAC(SPEC_ALL BEAL_BAND_LT) THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < beal_band_hi bi` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u. min (beal_spectral_flag_w fl)
             (min (&2 * beal_spectral_flag_c fl / u -
                   beal_spectral_flag_w fl)
                  (beal_spectral_flag_d fl / u)) / u`;
    `exp`; `exp`;
    `log(beal_band_lo bi)`; `log(beal_band_hi bi)`;
    `beal_band_lo bi`; `beal_band_hi bi`]
   REAL_INTEGRAL_SUBSTITUTION_SIMPLE) THEN
  ASM_SIMP_TAC[EXP_LOG; BEAL_SPECTRAL_FLAG_PSI_CONTINUOUS; REAL_LT_IMP_LE;
               LOG_MONO_LE_IMP] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; HAS_REAL_DERIVATIVE_EXP];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
      ASM_SMT_TAC[REAL_EXP_MONO_LE; EXP_LOG]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `t:real` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `t:real` REAL_EXP_NZ) THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The height delta of a pair at a finite place.                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_SPECTRAL_DELTA_SMUL = prove
 (`!k v z a.
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
        ~(z = (Cx(&0),Cx(&0))) /\
        a IN ring_carrier k /\ ~(a = Cx(&0))
        ==> beal_spectral_delta k v (a * FST z,a * SND z) =
            --(log(tr_arith_fin_place_abv k v a)) + beal_spectral_delta k v z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_spectral_delta; BEAL_SPECTRAL_ABV_CLAUSES] THEN
  ASM_SMT_TAC[real_max; REAL_LE_LMUL_EQ; LIB_RLOG_POS; REAL_LT_MUL; LOG_MUL;
    BEAL_SPECTRAL_ABV_CLAUSES]);;

(* For every z, also z = 0 *)
let BEAL_SPECTRAL_EVENTUALLY_DELTA = prove
 (`!k z.
        beal_spectral_field k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k
        ==> FINITE {v | v IN tr_arith_fin_place k /\
                        ~(beal_spectral_delta k v z = &0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{v | v IN tr_arith_fin_place (k:complex ring) /\
         ~(FST(z:complex#complex) = Cx(&0)) /\
         ~(tr_arith_fin_place_abv k v (FST z) = &1)} UNION
    {v | v IN tr_arith_fin_place k /\
         ~(SND z = Cx(&0)) /\
         ~(tr_arith_fin_place_abv k v (SND z) = &1)}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [ASM_CASES_TAC `FST(z:complex#complex) = Cx(&0)`;
      ASM_CASES_TAC `SND(z:complex#complex) = Cx(&0)`] THEN
    ASM_SIMP_TAC[EMPTY_GSPEC; FINITE_EMPTY; TR_ARITH_FIN_PLACE_EVENTUALLY_ONE];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_SPECTRAL_ABV_CLAUSES; beal_spectral_delta; LIB_RLOG_0; LIB_RLOG_1]);;

(* ------------------------------------------------------------------------- *)
(* Flags at a finite place.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_SPECTRAL_FLAG_ABV_INT_MUL_LE = prove
 (`!k v x i.
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        x IN ring_carrier k
        ==> tr_arith_fin_place_abv k v (x * Cx(real_of_int i)) <=
            tr_arith_fin_place_abv k v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  ASM_SIMP_TAC[BEAL_SPECTRAL_ABV_CLAUSES] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[BEAL_SPECTRAL_ABV_CLAUSES]);;

let BEAL_SPECTRAL_FLAG_ABV_PIVOT_LE = prove
 (`!k fl v z.
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k
        ==> tr_arith_fin_place_abv k v (beal_spectral_flag_pivot fl z) <=
            max (tr_arith_fin_place_abv k v (FST z))
                (tr_arith_fin_place_abv k v (SND z))`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[BEAL_SPECTRAL_ABV_CLAUSES; BEAL_SPECTRAL_FIELD_CLOSED;
    beal_spectral_flag_pivot; BEAL_SPECTRAL_FLAG_ABV_INT_MUL_LE]);;

let BEAL_SPECTRAL_FLAG_ABV_CROSS_LE = prove
 (`!k fl v z.
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k
        ==> tr_arith_fin_place_abv k v (beal_spectral_flag_cross fl z) <=
            max (tr_arith_fin_place_abv k v (FST z))
                (tr_arith_fin_place_abv k v (SND z))`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[BEAL_SPECTRAL_ABV_CLAUSES; BEAL_SPECTRAL_FIELD_CLOSED;
    beal_spectral_flag_cross; COMPLEX_MUL_SYM; BEAL_SPECTRAL_FLAG_ABV_INT_MUL_LE]);;

let BEAL_SPECTRAL_FLAG_MAX_ABV_EQ = prove
 (`!k fl v z.
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k
        ==> max (tr_arith_fin_place_abv k v (FST z))
                (tr_arith_fin_place_abv k v (SND z)) =
            max (tr_arith_fin_place_abv k v (beal_spectral_flag_pivot fl z))
                (tr_arith_fin_place_abv k v (beal_spectral_flag_cross fl z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_ABV_PIVOT_LE) THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_ABV_CROSS_LE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  SUBGOAL_THEN
   `tr_arith_fin_place_abv (k:complex ring) v (FST(z:complex#complex)) <=
    max (tr_arith_fin_place_abv k v (beal_spectral_flag_pivot fl z))
        (tr_arith_fin_place_abv k v (beal_spectral_flag_cross fl z)) /\
    tr_arith_fin_place_abv k v (SND z) <=
    max (tr_arith_fin_place_abv k v (beal_spectral_flag_pivot fl z))
        (tr_arith_fin_place_abv k v (beal_spectral_flag_cross fl z))`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [CONJUNCT1(SPEC_ALL BEAL_SPECTRAL_FLAG_COORDS)];
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [CONJUNCT2(SPEC_ALL BEAL_SPECTRAL_FLAG_COORDS)]] THEN
  ASM_SMT_TAC[BEAL_SPECTRAL_FLAG_ABV_INT_MUL_LE; BEAL_SPECTRAL_FLAG_CLOSED;
    BEAL_SPECTRAL_ABV_CLAUSES]);;

let BEAL_SPECTRAL_FLAG_V_BOUND_IFF = prove
 (`!p f x e.
        prime p
        ==> (beal_vbound p f x (e / log(&p)) <=>
             x IN ring_carrier algebraic_numbers /\ f x <= exp(--e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_vbound] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `&1 < &p` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &p /\ &0 < log(&p)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[rpow; REAL_FIELD `&0 < l ==> --(e / l) * l = --e`]);;

let BEAL_SPECTRAL_FLAG_FITS_ABV_SLOPE = prove
 (`!k emb fl v z.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        v IN tr_arith_fin_place k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
        beal_spectral_flag_fits k emb fl v z
        ==> tr_arith_fin_place_abv k v (beal_spectral_flag_slope fl z) <=
            exp(--(beal_spectral_flag_c fl))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_PLACE_EMB_PABS) THEN
  ASM_REWRITE_TAC[beal_pabs] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_SPECTRAL_PLACE_EMB_NORM; BEAL_SPECTRAL_FLAG_CLOSED] THEN
  ASM_SMT_TAC[beal_spectral_flag_fits; beal_jbound; BEAL_SPECTRAL_FLAG_V_BOUND_IFF]);;

let BEAL_SPECTRAL_FLAG_FITS_ABV_CROSS = prove
 (`!k emb fl v z.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        v IN tr_arith_fin_place k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
        beal_spectral_flag_fits k emb fl v z
        ==> tr_arith_fin_place_abv k v (beal_spectral_flag_cross fl z) <=
            exp(--(beal_spectral_flag_c fl)) *
            tr_arith_fin_place_abv k v (beal_spectral_flag_pivot fl z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_spectral_flag_cross fl z =
    beal_spectral_flag_slope fl z * beal_spectral_flag_pivot fl z`
  SUBST1_TAC THENL
   [UNDISCH_TAC `beal_spectral_flag_fits k emb fl v z` THEN
    REWRITE_TAC[beal_spectral_flag_fits; beal_spectral_flag_slope] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[BEAL_SPECTRAL_FLAG_FITS_ABV_SLOPE; BEAL_SPECTRAL_ABV_CLAUSES;
      REAL_LE_RMUL; BEAL_SPECTRAL_FLAG_CLOSED]]);;

let BEAL_SPECTRAL_FLAG_FITS_DELTA_EQ = prove
 (`!k emb fl v z.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        v IN tr_arith_fin_place k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
        beal_spectral_flag_fits k emb fl v z
        ==> beal_spectral_delta k v z =
            --(log(tr_arith_fin_place_abv k v
                     (beal_spectral_flag_pivot fl z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_FITS_ABV_CROSS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_spectral_delta] THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_MAX_ABV_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `&0 < tr_arith_fin_place_abv (k:complex ring) v
           (beal_spectral_flag_pivot fl z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_spectral_flag_fits; BEAL_SPECTRAL_FLAG_CLOSED;
      BEAL_SPECTRAL_ABV_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `max (tr_arith_fin_place_abv (k:complex ring) v
           (beal_spectral_flag_pivot fl z))
        (tr_arith_fin_place_abv k v (beal_spectral_flag_cross fl z)) =
    tr_arith_fin_place_abv k v (beal_spectral_flag_pivot fl z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `y <= x ==> max x y = x`) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `c <= e * p ==> e * p <= p ==> c <= p`)) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_0; REAL_EXP_MONO_LE;
      BEAL_SPECTRAL_FLAG_C_NONNEG];
    ASM_SIMP_TAC[LIB_RLOG_POS]]);;

(* ------------------------------------------------------------------------- *)
(* Inputs.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The pivot of an input *)
let beal_spectral_input_pivot = new_definition
 `beal_spectral_input_pivot (s:beal_input) (v:complex->bool) =
    beal_spectral_flag_pivot (beal_spectral_input_flag s v)
                             (beal_spectral_input_x s)`;;

(* The definition of beal_spectral_input_pivot as a theorem *)
let BEAL_SPECTRAL_INPUT_COE_PIVOT = prove
 (`!s v. beal_spectral_input_pivot s v =
         beal_spectral_flag_pivot (beal_spectral_input_flag s v)
                                  (beal_spectral_input_x s)`,
  REWRITE_TAC[beal_spectral_input_pivot]);;

let BEAL_SPECTRAL_INPUT_LOG_PIVOT = prove
 (`!k emb s v.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k
        ==> --(log(tr_arith_fin_place_abv k v
                     (beal_spectral_input_pivot s v))) =
            beal_spectral_input_delta k s v`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_spectral_input_pivot; beal_spectral_input_delta] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC BEAL_SPECTRAL_FLAG_FITS_DELTA_EQ THEN
  ASM_SMT_TAC[BEAL_SPECTRAL_INPUT_FITS; BEAL_SPECTRAL_INPUT_X_INT;
    BEAL_SPECTRAL_FIELD_INT_CLOSED]);;

let BEAL_SPECTRAL_INPUT_FINITE_DELTA = prove
 (`!k emb s.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> FINITE {v | v IN tr_arith_fin_place k /\
                        ~(beal_spectral_input_delta k s v = &0)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_spectral_input_delta] THEN
  ASM_SMT_TAC[BEAL_SPECTRAL_EVENTUALLY_DELTA; BEAL_SPECTRAL_INPUT_X_INT;
    BEAL_SPECTRAL_FIELD_INT_CLOSED]);;

(* From the finiteness condition of the input alone *)
let BEAL_SPECTRAL_INPUT_FINITE_W = prove
 (`!k emb s.
        beal_spectral_input k emb s
        ==> FINITE {v | v IN tr_arith_fin_place k /\
                        ~(beal_spectral_flag_w
                            (beal_spectral_input_flag s v) = &0)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_SPECTRAL_INPUT_FINITE) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  SIMP_TAC[SUBSET; IN_ELIM_THM; beal_spectral_flag_null]);;

(* From the finiteness condition of the input alone *)
let BEAL_SPECTRAL_INPUT_FINITE_PSI = prove
 (`!k emb s.
        beal_spectral_input k emb s
        ==> FINITE {v | v IN tr_arith_fin_place k /\
                        ~(beal_spectral_flag_psi
                            (beal_spectral_input_flag s v)
                            (beal_spectral_input_band s) = &0)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_SPECTRAL_INPUT_FINITE) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[BEAL_SPECTRAL_FLAG_NULL_PSI_EQ_ZERO]);;

(* From the finiteness condition of the input alone *)
let BEAL_SPECTRAL_INPUT_EXISTS_BOUND_W = prove
 (`!k emb s.
        beal_spectral_input k emb s
        ==> ?t. !v. v IN tr_arith_fin_place k
                    ==> beal_spectral_flag_w (beal_spectral_input_flag s v)
                        <= t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_SPECTRAL_INPUT_FINITE_W) THEN
  DISCH_THEN(MP_TAC o SPEC
    `\v:complex->bool. beal_spectral_flag_w (beal_spectral_input_flag s v)` o
    MATCH_MP UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SMT_TAC[]);;

type_invention_error := false;;
