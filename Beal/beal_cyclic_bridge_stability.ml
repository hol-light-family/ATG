(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: the global bound for          *)
(* admissible frame data with no stability hypothesis. Flags that fit a      *)
(* framed row y and are credible for gains g v either have small total       *)
(* weight, and then the gains are bounded directly, or are stable for the    *)
(* band [1/q,1), and then the stable frame bound applies; in both cases the  *)
(* total of the gains is at most H + max 0 (log L + budget q) for H >= 8,    *)
(* H >= ht y (BEAL_CYCLIC_BRIDGE_BOUND).                                     *)
(*                                                                           *)
(*   beal_cyclic_bridge_depth k fl y v    the depth of the flag fl at the    *)
(*                                        row y and the place v              *)
(*   beal_cyclic_bridge_admissible k emb s q y flag g                        *)
(*                                        admissible frame data              *)
(* Theorems: BEAL_CYCLIC_BRIDGE_EULER_LOWER, _LOG_LOWER, _BUDGET_LOWER,      *)
(* _WIDTH_EQ, _DEPTH_NONNEG, _TOTAL_DEPTH, _DEPTH_GE, _EXP_FACTOR, _LINE_LE, *)
(* _STABLE_OF_LARGE, _SMALL_BOUND, _BOUND.                                   *)
(*                                                                           *)
(* Encoding: as in Beal/beal_cyclic_bridge_frame.ml (the field k, the        *)
(* embeddings at the places emb, rows as pairs, flag : places -> beal_flag,  *)
(* g : places -> real, beal_weighted_total and beal_weighted_wsum of         *)
(* Beal/beal_weighted.ml). The real numbers H, L, G, W are written in        *)
(* capitals; the total of the depths in BEAL_CYCLIC_BRIDGE_TOTAL_DEPTH is    *)
(* dd.                                                                       *)
(* - beal_cyclic_bridge_admissible is a conjunction of four conditions (the  *)
(*   flags fit, the cross products do not vanish where the weight is         *)
(*   positive, the flags are credible, finitely many flags are not null),    *)
(*   each for the finite places of k only. That 1 < q is the hypothesis      *)
(*   &1 < q of the statements.                                               *)
(* - beal_cyclic_bridge_depth: the logarithm of the absolute value of the    *)
(*   cross product is lib_rlog (0 at 0); the statements about the depth      *)
(*   have the cross product nonzero.                                         *)
(* - Typing hypotheses: the rows y, z have their entries in k; emb is a      *)
(*   choice of embeddings (beal_spectral_place_emb k emb) wherever a flag    *)
(*   fits.                                                                   *)
(* - Numerical statements: BEAL_CYCLIC_BRIDGE_EULER_LOWER (from              *)
(*   EULER_MASCHERONI_APPROX_32), _LOG_LOWER (from PI_APPROX_32 and a lower  *)
(*   bound of log(&628318 / &100000): Beal/beal_numerics.ml).                *)
(*   _BUDGET_LOWER follows from the two by linear arithmetic after           *)
(*   unfolding (margin 9e-5).                                                *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_bridge_frame.ml (beal_cyclic_bridge_ht,          *)
(* beal_cyclic_bridge_framed, BEAL_CYCLIC_BRIDGE_STABLE_LE),                 *)
(* Beal/beal_cyclic_global.ml (beal_cyclic_budget),                          *)
(* Beal/beal_cyclic_local_bridge.ml (beal_cyclic_freq,                       *)
(* beal_cyclic_credible), Beal/beal_weighted.ml (the calculus of             *)
(* beal_weighted_total), Beal/beal_spectral_basic.ml                         *)
(* (BEAL_SPECTRAL_FLAG_FITS_ABV_CROSS, _FITS_DELTA_EQ).                      *)
(* The proofs.                                                               *)
(* - BEAL_CYCLIC_BRIDGE_LOG_LOWER: pi >= 13493037704 / 2^32 from             *)
(*   PI_APPROX_32 and the logarithm of the rational bound by BEAL_NUM_TAC    *)
(*   (hence the needs line for Beal/beal_numerics.ml).                       *)
(* - BEAL_CYCLIC_BRIDGE_TOTAL_DEPTH: the mean over the embeddings is         *)
(*   bounded by the lemma BEAL_CYCLIC_BRIDGE_STABILITY_MEAN_LE.              *)
(* - BEAL_CYCLIC_BRIDGE_DEPTH_GE: that z is a multiple of the row of fa,     *)
(*   and that row an integer multiple of the row of fb, is one identity of   *)
(*   complex numbers, BEAL_CYCLIC_BRIDGE_STABILITY_CROSS_LINE; the integer   *)
(*   multiple is absorbed by BEAL_SPECTRAL_FLAG_ABV_INT_MUL_LE.              *)
(* - BEAL_CYCLIC_BRIDGE_LINE_LE: the minimiser of the penalty is taken from  *)
(*   TR_TENSOR_FLAT_GEOMETRY_FINITE_ARGMIN.                                  *)
(* - BEAL_CYCLIC_BRIDGE_STABLE_OF_LARGE: the congruence of the totals is     *)
(*   BEAL_WEIGHTED_TOTAL_CONGR.                                              *)
(* - BEAL_CYCLIC_BRIDGE_BOUND: from the statements of this file and          *)
(*   BEAL_CYCLIC_BRIDGE_STABLE_LE.                                           *)
(* Further lemmas: BEAL_CYCLIC_BRIDGE_STABILITY_ABV_POS (the absolute value  *)
(* at a finite place is positive at a nonzero element).                      *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_bridge_frame.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_numerics.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* A numerical lower bound of the Euler-Mascheroni constant *)
let BEAL_CYCLIC_BRIDGE_EULER_LOWER = prove
 (`&57713 / &100000 <= euler_mascheroni`,
  ASM_SMT_TAC[EULER_MASCHERONI_APPROX_32]);;

(* A numerical lower bound of log(2 pi) *)
let BEAL_CYCLIC_BRIDGE_LOG_LOWER = prove
 (`&183787 / &100000 <= log(&2 * pi)`,
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `log(&2 * &13493037704 / &4294967296)` THEN CONJ_TAC THENL
   [BEAL_NUM_TAC;
    ASM_SMT_TAC[LOG_MONO_LE_IMP; PI_APPROX_32]]);;

let BEAL_CYCLIC_BRIDGE_BUDGET_LOWER = prove
 (`!q:real.
        &1 < q
        ==> &2 * beal_band_len (beal_cyclic_freq q) +
            &4 * beal_spectral_theta (beal_cyclic_freq q) <=
            beal_cyclic_budget q`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_band_len; beal_spectral_theta; beal_cyclic_budget;
               BEAL_CYCLIC_FREQ] THEN
  ASM_SMT_TAC[real_div; REAL_INV_INV; LOG_MUL;
    REAL_EXP_POS_LT; REAL_LT_MUL; PI_POS; LOG_EXP; BEAL_CYCLIC_BRIDGE_LOG_LOWER;
    BEAL_CYCLIC_BRIDGE_EULER_LOWER]);;

let BEAL_CYCLIC_BRIDGE_WIDTH_EQ = prove
 (`!q:real. &1 < q ==> beal_band_width (beal_cyclic_freq q) = q - &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_band_width; BEAL_CYCLIC_FREQ;
    real_div; REAL_MUL_LID; REAL_INV_INV; REAL_INV_1]);;

let beal_cyclic_bridge_depth = new_definition
 `beal_cyclic_bridge_depth (k:complex ring) (fl:beal_flag)
                           (y:complex#complex) (v:complex->bool) =
        --(lib_rlog(tr_arith_fin_place_abv k v
                      (beal_spectral_flag_cross fl y))) -
        beal_spectral_delta k v y`;;

(* The absolute value at a finite place is positive at a nonzero element     *)
let BEAL_CYCLIC_BRIDGE_STABILITY_ABV_POS = prove
 (`!(k:complex ring) (v:complex->bool) (x:complex).
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        x IN ring_carrier k /\ ~(x = Cx(&0))
        ==> &0 < tr_arith_fin_place_abv k v x`,
  ASM_SMT_TAC[BEAL_SPECTRAL_ABV_CLAUSES]);;

let BEAL_CYCLIC_BRIDGE_DEPTH_NONNEG = prove
 (`!(k:complex ring) (fl:beal_flag) (y:complex#complex) (v:complex->bool).
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        FST y IN ring_carrier k /\ SND y IN ring_carrier k /\
        ~(beal_spectral_flag_cross fl y = Cx(&0))
        ==> &0 <= beal_cyclic_bridge_depth k fl y v`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[beal_cyclic_bridge_depth; beal_spectral_delta; LIB_RLOG_MONO_LE;
    BEAL_CYCLIC_BRIDGE_STABILITY_ABV_POS; BEAL_SPECTRAL_FLAG_CLOSED;
    BEAL_SPECTRAL_FLAG_ABV_CROSS_LE]);;

(* The mean over the complex embeddings is monotone, in the form used for    *)
(* BEAL_CYCLIC_BRIDGE_TOTAL_DEPTH and BEAL_CYCLIC_BRIDGE_TOTAL_CORRECTION    *)
let BEAL_CYCLIC_BRIDGE_STABILITY_MEAN_LE = prove
 (`!(k:complex ring) (f:(complex->complex)->real)
    (g:(complex->complex)->real) (a:real) (c:real).
        beal_spectral_field k /\
        (!sg. sg IN complex_embeddings k ==> f sg <= a * g sg + c)
        ==> sum (complex_embeddings k) f / &(CARD(complex_embeddings k)) <=
            a * sum (complex_embeddings k) g / &(CARD(complex_embeddings k)) +
            c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  SUBGOAL_THEN `&0 < &(CARD(complex_embeddings (k:complex ring)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings (k:complex ring)) f <=
    a * sum (complex_embeddings k) g + &(CARD(complex_embeddings k)) * c`
  MP_TAC THENL
   [ASM_SMT_TAC[SUM_LE; SUM_ADD; SUM_LMUL; SUM_CONST];
    ALL_TAC] THEN
  SPEC_TAC(`sum (complex_embeddings (k:complex ring)) f`,`x:real`) THEN
  SPEC_TAC(`sum (complex_embeddings (k:complex ring)) g`,`y:real`) THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`&(CARD(complex_embeddings (k:complex ring))):real`,`n:real`) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `(a * y / n + c) * n = a * y + n * c` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD;
    ASM_REWRITE_TAC[]]);;

let BEAL_CYCLIC_BRIDGE_TOTAL_DEPTH = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (fl:beal_flag)
    (y:complex#complex).
        beal_spectral_field k /\
        FST y IN ring_carrier k /\ SND y IN ring_carrier k /\
        ~(beal_spectral_flag_cross fl y = Cx(&0)) /\
        ~(y = (Cx(&0),Cx(&0)))
        ==> ?dd:real.
                beal_weighted_total k
                  (\v. beal_cyclic_bridge_depth k fl y v) dd /\
                dd <= beal_cyclic_bridge_ht k s y / &2 +
                      beal_cyclic_shape_penalty s fl`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(SPECL [`k:complex ring`; `fl:beal_flag`; `y:complex#complex`]
    BEAL_SPECTRAL_FLAG_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `sum (complex_embeddings (k:complex ring))
        (\sg. lib_rlog(norm(sg(beal_spectral_flag_cross fl y)))) /
    &(CARD(complex_embeddings k)) -
    beal_weighted_wsum k (\v. beal_spectral_delta k v y)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[beal_cyclic_bridge_depth] THEN
    MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_SUB THEN
    ASM_SMT_TAC[BEAL_WEIGHTED_TOTAL_LOG; BEAL_WEIGHTED_TOTAL_NEG;
      BEAL_WEIGHTED_TOTAL_WSUM; BEAL_SPECTRAL_EVENTUALLY_DELTA];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cyclic_bridge_ht] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= inv(&2) * b + c ==> a - w <= (b - &2 * w) / &2 + c`) THEN
  MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_STABILITY_MEAN_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:complex->complex` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~((sg:complex->complex)(beal_spectral_flag_cross fl y) = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_HOM_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_SIZE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `norm((sg:complex->complex)(beal_spectral_flag_cross fl y)) pow 2 <=
    beal_cyclic_shape_q s
      (Cx(real_of_int(FST(beal_spectral_flag_alpha fl))),
       Cx(real_of_int(SND(beal_spectral_flag_alpha fl)))) *
    beal_cyclic_bridge_size s sg y`
  (LABEL_TAC "le") THENL
   [ASM_SMT_TAC[BEAL_SPECTRAL_FLAG_MAP_CROSS; beal_spectral_flag_cross;
     beal_cyclic_bridge_size; BEAL_CYCLIC_SHAPE_WEDGE_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; BEAL_CYCLIC_SHAPE_PENALTY_EQ; COMPLEX_NORM_NZ] THEN
  USE_THEN "le" (MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ_ALT] LOG_MONO_LE_IMP)) THEN
  ASM_SMT_TAC[REAL_POW_LT; LOG_POW; LOG_MUL; COMPLEX_NORM_NZ;
    BEAL_CYCLIC_SHAPE_Q_POS; BEAL_SPECTRAL_FLAG_ALPHA_NE_ZERO]);;

(* Two rows a, b (b completed to determinant 1 by c) that both annihilate a  *)
(* nonzero z: a is the multiple a0 c1 - a1 c0 of b (the algebra of           *)
(* BEAL_CYCLIC_BRIDGE_DEPTH_GE)                                              *)
let BEAL_CYCLIC_BRIDGE_STABILITY_CROSS_LINE = prove
 (`!(a0:complex) (a1:complex) (b0:complex) (b1:complex) (c0:complex)
    (c1:complex) (z0:complex) (z1:complex) (y0:complex) (y1:complex).
        b0 * c1 - b1 * c0 = Cx(&1) /\
        a0 * z1 - a1 * z0 = Cx(&0) /\ b0 * z1 - b1 * z0 = Cx(&0) /\
        ~(z0 = Cx(&0) /\ z1 = Cx(&0))
        ==> a0 * y1 - a1 * y0 =
            (b0 * y1 - b1 * y0) * (a0 * c1 - a1 * c0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `a0 * b1 - a1 * b0 = Cx(&0)` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD;
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_RING]);;

let BEAL_CYCLIC_BRIDGE_DEPTH_GE = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real) (fa:beal_flag)
    (fb:beal_flag) (y:complex#complex) (z:complex#complex)
    (v:complex->bool).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        v IN tr_arith_fin_place k /\
        FST y IN ring_carrier k /\ SND y IN ring_carrier k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
        ~(beal_spectral_flag_cross fa y = Cx(&0)) /\
        ~(z = (Cx(&0),Cx(&0))) /\
        beal_spectral_flag_cross fa z = Cx(&0) /\
        beal_spectral_flag_cross fb z = Cx(&0) /\
        beal_spectral_flag_fits k emb fb v y
        ==> beal_spectral_flag_c fb <= beal_cyclic_bridge_depth k fa y v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:complex ring`; `fa:beal_flag`; `y:complex#complex`]
    BEAL_SPECTRAL_FLAG_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `fb:beal_flag`; `y:complex#complex`]
    BEAL_SPECTRAL_FLAG_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the cross product of fa with y is an integer multiple of that of fb *)
  SUBGOAL_THEN
   `beal_spectral_flag_cross fa y =
    beal_spectral_flag_cross fb y *
    Cx(real_of_int
        (FST(beal_spectral_flag_alpha fa) * SND(beal_spectral_flag_beta fb) -
         SND(beal_spectral_flag_alpha fa) * FST(beal_spectral_flag_beta fb)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[int_sub_th; int_mul_th; CX_SUB; CX_MUL;
      beal_spectral_flag_cross; BEAL_CYCLIC_BRIDGE_STABILITY_CROSS_LINE;
      BEAL_SPECTRAL_FLAG_DET_CAST];
    ALL_TAC] THEN
  (* so its absolute value at v is at most that of the cross product of fb *)
  ASM_SMT_TAC[BEAL_SPECTRAL_FLAG_FITS_ABV_CROSS;
    BEAL_SPECTRAL_FLAG_FITS_DELTA_EQ; BEAL_CYCLIC_BRIDGE_STABILITY_ABV_POS;
    beal_spectral_flag_fits; beal_cyclic_bridge_depth; LIB_RLOG_POS;
    LOG_MONO_LE_IMP; LOG_MUL; REAL_EXP_POS_LT; LOG_EXP;
      BEAL_SPECTRAL_FLAG_ABV_INT_MUL_LE]);;

(* Admissible frame data: four conditions (fits, cross, credible, finite) *)
let beal_cyclic_bridge_admissible = new_definition
 `beal_cyclic_bridge_admissible (k:complex ring)
        (emb:(complex->bool)->complex->real) (s:beal_cyclic_shape) (q:real)
        (y:complex#complex) (flag:(complex->bool)->beal_flag)
        (g:(complex->bool)->real) <=>
        (!v. v IN tr_arith_fin_place k
             ==> beal_spectral_flag_fits k emb (flag v) v y) /\
        (!v. v IN tr_arith_fin_place k /\ &0 < beal_spectral_flag_w (flag v)
             ==> ~(beal_spectral_flag_cross (flag v) y = Cx(&0))) /\
        (!v. v IN tr_arith_fin_place k
             ==> beal_cyclic_credible (flag v)
                   (beal_cyclic_shape_penalty s (flag v)) q (g v)) /\
        FINITE {v | v IN tr_arith_fin_place k /\
                    ~beal_spectral_flag_null (flag v)}`;;

let BEAL_CYCLIC_BRIDGE_EXP_FACTOR = prove
 (`!(H:real) (sg:real).
        &8 <= H /\ &0 <= sg ==> exp(--sg / &2) * (H / &2 + sg) <= H / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `H / &2 + sg <= H / &2 * exp(sg / &2)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `H / &2 * (&1 + sg / &2)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH
       `H / &2 + sg <= H / &2 * (&1 + sg / &2) <=>
        &0 <= (H - &4) * sg`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_LE_X]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(--sg / &2) * H / &2 * exp(sg / &2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    REWRITE_TAC[REAL_ARITH `--sg / &2 = --(sg / &2)`; REAL_EXP_NEG] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MP_TAC(SPEC `sg / &2` REAL_EXP_NZ) THEN CONV_TAC REAL_FIELD]);;

(* The weight on a line is small *)
let BEAL_CYCLIC_BRIDGE_LINE_LE = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (q:real) (y:complex#complex)
    (flag:(complex->bool)->beal_flag) (g:(complex->bool)->real) (H:real)
    (z:complex#complex).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\ &1 < q /\
        FST y IN ring_carrier k /\ SND y IN ring_carrier k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
        beal_cyclic_bridge_admissible k emb s q y flag g /\
        ~(y = (Cx(&0),Cx(&0))) /\ &8 <= H /\
        beal_cyclic_bridge_ht k s y <= H /\
        ~(z = (Cx(&0),Cx(&0)))
        ==> ?l:real.
                l <= sqrt q * (H / &2) /\
                beal_weighted_total k
                  (\v. if beal_spectral_flag_cross (flag v) z = Cx(&0)
                       then beal_spectral_flag_w (flag v) else &0) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cyclic_bridge_admissible]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cred") ASSUME_TAC))) THEN
  ABBREV_TAC
   `f = \v:complex->bool.
          if beal_spectral_flag_cross (flag v) z = Cx(&0)
          then beal_spectral_flag_w ((flag:(complex->bool)->beal_flag) v)
          else &0` THEN
  SUBGOAL_THEN
   `beal_weighted_total k (f:(complex->bool)->real) (beal_weighted_wsum k f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_WSUM THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    ASM_SMT_TAC[beal_spectral_flag_null];
    ALL_TAC] THEN
  EXISTS_TAC `beal_weighted_wsum k (f:(complex->bool)->real)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= sqrt q` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:complex->bool.
        v IN tr_arith_fin_place k /\
        ~(beal_spectral_flag_cross (flag v) z = Cx(&0) /\
          &0 < beal_spectral_flag_w ((flag:(complex->bool)->beal_flag) v))
        ==> (f:(complex->bool)->real) v <= &0`
  (LABEL_TAC "ho") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `{v | v IN tr_arith_fin_place k /\
         beal_spectral_flag_cross (flag v) z = Cx(&0) /\
         &0 < beal_spectral_flag_w ((flag:(complex->bool)->beal_flag) v)} =
    {}`
  THENL
   [TRANS_TAC REAL_LE_TRANS `&0` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `k:complex ring` BEAL_WEIGHTED_TOTAL_LE) THEN
      MAP_EVERY EXISTS_TAC
       [`f:(complex->bool)->real`; `\v:complex->bool. &0`] THEN
      ASM_REWRITE_TAC[BEAL_WEIGHTED_TOTAL_ZERO] THEN ASM SET_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\v:complex->bool.
        beal_cyclic_shape_penalty s ((flag:(complex->bool)->beal_flag) v)`;
    `{v | v IN tr_arith_fin_place k /\
          beal_spectral_flag_cross (flag v) z = Cx(&0) /\
          &0 < beal_spectral_flag_w ((flag:(complex->bool)->beal_flag) v)}`]
   TR_TENSOR_FLAT_GEOMETRY_FINITE_ARGMIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    ASM_SMT_TAC[beal_spectral_flag_null];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:complex->bool`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "hmin"))) THEN
  SUBGOAL_THEN
   `~(beal_spectral_flag_cross
        ((flag:(complex->bool)->beal_flag) v0) y = Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:complex ring`; `s:beal_cyclic_shape`;
                `(flag:(complex->bool)->beal_flag) v0`; `y:complex#complex`]
    BEAL_CYCLIC_BRIDGE_TOTAL_DEPTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `sg0 = beal_cyclic_shape_penalty s
            ((flag:(complex->bool)->beal_flag) v0)` THEN
  SUBGOAL_THEN `&0 <= sg0` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cyclic_credible];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_weighted_wsum k (f:(complex->bool)->real) <=
    sqrt q * exp(--sg0 / &2) * dd`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `k:complex ring` BEAL_WEIGHTED_TOTAL_LE) THEN
    MAP_EVERY EXISTS_TAC
     [`f:(complex->bool)->real`;
      `\v:complex->bool.
          sqrt q * exp(--sg0 / &2) *
          beal_cyclic_bridge_depth k
            ((flag:(complex->bool)->beal_flag) v0) y v`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[BEAL_WEIGHTED_TOTAL_MUL];
      ALL_TAC] THEN
    X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:complex ring`; `(flag:(complex->bool)->beal_flag) v0`;
                  `y:complex#complex`; `v:complex->bool`]
      BEAL_CYCLIC_BRIDGE_DEPTH_NONNEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_CASES_TAC
     `beal_spectral_flag_cross (flag v) z = Cx(&0) /\
      &0 < beal_spectral_flag_w ((flag:(complex->bool)->beal_flag) v)`
    THENL
     [ALL_TAC;
      ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE]] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    EXPAND_TAC "f" THEN ASM_REWRITE_TAC[] THEN
    (* the bound of the weight in beal_cyclic_credible, at v *)
    REMOVE_THEN "cred" (MP_TAC o SPEC `v:complex->bool`) THEN
    ASM_REWRITE_TAC[beal_cyclic_credible] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_ARITH `(b:real) <= c ==> a <= b ==> a <= c`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL2; REAL_EXP_POS_LE;
      BEAL_SPECTRAL_FLAG_C_NONNEG; REAL_EXP_MONO_LE;
      BEAL_CYCLIC_BRIDGE_DEPTH_GE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `(a:real) <= b ==> b <= c ==> a <= c`)) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(--sg0 / &2) * (H / &2 + sg0)` THEN ASM_SMT_TAC[REAL_LE_LMUL;
    REAL_EXP_POS_LE; BEAL_CYCLIC_BRIDGE_EXP_FACTOR]);;

let BEAL_CYCLIC_BRIDGE_STABLE_OF_LARGE = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (q:real) (y:complex#complex)
    (flag:(complex->bool)->beal_flag) (g:(complex->bool)->real) (H:real)
    (W:real).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\ &1 < q /\
        FST y IN ring_carrier k /\ SND y IN ring_carrier k /\
        beal_cyclic_bridge_admissible k emb s q y flag g /\
        ~(y = (Cx(&0),Cx(&0))) /\ &8 <= H /\
        beal_cyclic_bridge_ht k s y <= H /\
        beal_weighted_total k (\v. beal_spectral_flag_w (flag v)) W /\
        sqrt q * H + &2 * (q - &1) < W
        ==> beal_spectral_stable k (beal_cyclic_freq q) flag`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[beal_spectral_stable] THEN
  EXISTS_TAC `W / &2 - sqrt q * (H / &2)` THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_BRIDGE_WIDTH_EQ] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex#complex` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_LINE_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
  TRANS_TAC REAL_LE_TRANS `W / &2 - l` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_weighted_total k
      (\v. if beal_spectral_flag_cross (flag v) z = Cx(&0)
           then --(beal_spectral_flag_w
                     ((flag:(complex->bool)->beal_flag) v)) / &2
           else beal_spectral_flag_w (flag v) / &2)
      (W / &2 - l)`
  MP_TAC THENL
   [MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_CONGR THEN
    EXISTS_TAC
     `\v:complex->bool.
         beal_spectral_flag_w ((flag:(complex->bool)->beal_flag) v) / &2 -
         (if beal_spectral_flag_cross (flag v) z = Cx(&0)
          then beal_spectral_flag_w (flag v) else &0)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_WEIGHTED_TOTAL_SUB; BEAL_WEIGHTED_TOTAL_DIV];
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[BEAL_WEIGHTED_TOTAL_EQ; beal_weighted_wsum]]);;

let BEAL_CYCLIC_BRIDGE_SMALL_BOUND = prove
 (`!(q:real) (H:real) (W:real).
        &1 < q /\ &8 <= H /\ W <= sqrt q * H + &2 * (q - &1)
        ==> &2 * (&1 - &1 / sqrt q) * W <= (q - &1) * H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = sqrt q` THEN
  SUBGOAL_THEN `&1 < r /\ q = r pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_RSQRT; SQRT_POW2];
    ALL_TAC] THEN
  UNDISCH_TAC `W <= r * H + &2 * (q - &1)` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < r /\ &0 < r - &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (&1 - &1 / r) * W = (&2 * (r - &1) * W) / r`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  (* the hypotheses on W, H, r times 2 (r - 1), (r - 1)^2 r, 4 (r - 1)^2 *)
  SUBGOAL_THEN `&0 <= &2 * (r - &1) * (r * H + &2 * (r pow 2 - &1) - W)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (r - &1) pow 2 * r * (H - &8)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &4 * (r - &1) pow 2 * (r - &1)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* The global bound for admissible frame data with no stability hypothesis   *)
let BEAL_CYCLIC_BRIDGE_BOUND = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (q:real) (y:complex#complex)
    (flag:(complex->bool)->beal_flag) (g:(complex->bool)->real) (H:real)
    (L:real) (G:real).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        real_embeddings k = {} /\
        beal_spectral_place_emb k emb /\ &1 < q /\
        beal_cyclic_bridge_admissible k emb s q y flag g /\
        beal_cyclic_bridge_framed k s y L /\
        &8 <= H /\ beal_cyclic_bridge_ht k s y <= H /\
        beal_weighted_total k g G
        ==> G <= H + max (&0) (log L + beal_cyclic_budget q)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cyclic_bridge_admissible]) THEN
  SUBGOAL_THEN `&0 < q - &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CYCLIC_BRIDGE_FRAMED_IN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_BRIDGE_FRAMED_NE_ZERO) THEN
  (* the total weight W *)
  SUBGOAL_THEN
   `beal_weighted_total k
      (\v. beal_spectral_flag_w ((flag:(complex->bool)->beal_flag) v))
      (beal_weighted_wsum k (\v. beal_spectral_flag_w (flag v)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_WSUM THEN ASM_SMT_TAC[FINITE_SUBSET;
     beal_spectral_flag_null];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = beal_weighted_wsum k
          (\v. beal_spectral_flag_w ((flag:(complex->bool)->beal_flag) v))` THEN
  ASM_CASES_TAC `W <= sqrt q * H + &2 * (q - &1)` THENL
   [(* small weight: beal_cyclic_credible bounds the gains by the weights *)
    MATCH_MP_TAC(REAL_ARITH `G <= H ==> G <= H + max (&0) x`) THEN
    MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `q - &1` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `&2 * (&1 - &1 / sqrt q) * W` THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_BRIDGE_SMALL_BOUND] THEN
    MATCH_MP_TAC(ISPEC `k:complex ring` BEAL_WEIGHTED_TOTAL_LE) THEN
    MAP_EVERY EXISTS_TAC
     [`\v:complex->bool. (q - &1) * (g:(complex->bool)->real) v`;
      `\v:complex->bool. &2 * (&1 - &1 / sqrt q) *
                         beal_spectral_flag_w
                           ((flag:(complex->bool)->beal_flag) v)`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_MUL THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[BEAL_WEIGHTED_TOTAL_MUL];
      ASM_SMT_TAC[beal_cyclic_credible]];
    ALL_TAC] THEN
  (* large weight: stable flags, and BEAL_CYCLIC_BRIDGE_STABLE_LE applies *)
  MP_TAC(SPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`;
    `s:beal_cyclic_shape`; `beal_cyclic_freq q`;
    `flag:(complex->bool)->beal_flag`; `y:complex#complex`; `L:real`]
   BEAL_CYCLIC_BRIDGE_STABLE_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_STABLE_OF_LARGE THEN
    MAP_EVERY EXISTS_TAC
     [`emb:(complex->bool)->complex->real`; `s:beal_cyclic_shape`;
      `y:complex#complex`; `g:(complex->bool)->real`; `H:real`; `W:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[BEAL_CYCLIC_BRIDGE_WIDTH_EQ] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `(q - &1) * G <=
    beal_weighted_wsum k
      (\v. beal_spectral_flag_psi ((flag:(complex->bool)->beal_flag) v)
             (beal_cyclic_freq q) -
           beal_spectral_flag_w (flag v) *
           beal_cyclic_shape_penalty s (flag v))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `k:complex ring` BEAL_WEIGHTED_TOTAL_LE) THEN
    MAP_EVERY EXISTS_TAC
     [`\v:complex->bool. (q - &1) * (g:(complex->bool)->real) v`;
      `\v. beal_spectral_flag_psi ((flag:(complex->bool)->beal_flag) v)
             (beal_cyclic_freq q) -
           beal_spectral_flag_w (flag v) *
           beal_cyclic_shape_penalty s (flag v)`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_WSUM THEN ASM_SMT_TAC[FINITE_SUBSET;
        BEAL_SPECTRAL_FLAG_NULL_PSI_EQ_ZERO;
        beal_spectral_flag_null];
      ASM_SMT_TAC[beal_cyclic_credible]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN ASM_SMT_TAC[REAL_LE_TRANS;
    REAL_LE_LMUL; BEAL_CYCLIC_BRIDGE_BUDGET_LOWER]);;

type_invention_error := false;;
