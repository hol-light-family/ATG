(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: the global bound over a       *)
(* number field with given frames (BEAL_CYCLIC_BRIDGE_FIELD_BOUND). At every *)
(* finite place the local bridge turns the local predicate into a flag; the  *)
(* flags are admissible for the row of the cover, and the bound of           *)
(* Beal/beal_cyclic_bridge_stability.ml, with the product formula for the    *)
(* corrections, gives the inequality of BEAL_CYCLIC_BRIDGE for points of a   *)
(* Galois number field whose rows are framed.                                *)
(*                                                                           *)
(*   beal_cyclic_bridge_lp k v           the logarithm of the residue prime  *)
(*                                       of the place v                      *)
(*   beal_cyclic_bridge_content k emb s a b v                                *)
(*                                       the common factor correction at v   *)
(*   beal_cyclic_bridge_corr emb s w z v the height correction at v          *)
(*   beal_cyclic_bridge_payment k emb s a b d v                              *)
(*                                       (d v + the content at v) * lp       *)
(*   beal_cyclic_bridge_jet_bounds k pay B                                   *)
(*                                       pay is positive at finitely many    *)
(*                                       places only, and every total of pay *)
(*                                       is at most B                        *)
(*                                                                           *)
(* BEAL_CYCLIC_BRIDGE_SINGLE_BOUND is proved from                            *)
(* BEAL_CYCLIC_BRIDGE_CHOOSE_FLAGS, _TOTAL_CORRECTION, _TOTAL_PRIMES,        *)
(* _TOTAL_VD, _DELTA_LE_ONE and BEAL_CYCLIC_BRIDGE_BOUND                     *)
(* (Beal/beal_cyclic_bridge_stability.ml); BEAL_CYCLIC_BRIDGE_FIELD_BOUND    *)
(* from BEAL_CYCLIC_BRIDGE_SINGLE_BOUND, _COMBINE, _TOTAL_PRIMES, _LP_POS.   *)
(*                                                                           *)
(* Encoding: as in Beal/beal_cyclic_bridge_frame.ml and                      *)
(* Beal/beal_cyclic_bridge_stability.ml. In addition:                        *)
(* - An element x of k at a place v is x itself, measured by emb v, so       *)
(*   beal_cyclic_bridge_content and beal_cyclic_bridge_corr are the          *)
(*   constants of the first half and of the local bridge at the absolute     *)
(*   value emb v: beal_cyclic_shape_pad_min s p (emb v) a b with p the       *)
(*   residue prime of v, and beal_cyclic_shape_corr s (emb v) w z.           *)
(* - A function on the primes is g:num->real; that its support is finite is  *)
(*   FINITE {p | prime p /\ ~(g p = &0)}; the prime sum is                   *)
(*   beal_cyclic_prime_sum (the sum of g p * log p over the primes), as in   *)
(*   Beal/beal_cyclic_global.ml.                                             *)
(* - The index set is a finite nonempty set ix of natural numbers, as in     *)
(*   BEAL_CYCLIC_BRIDGE.                                                     *)
(* - The spectral inequality and the local bridge are theorems: the first    *)
(*   is cited in Beal/beal_cyclic_bridge_frame.ml                            *)
(*   (BEAL_CYCLIC_BRIDGE_PADDED_LE), the second, BEAL_CYCLIC_LOCAL_BRIDGE    *)
(*   (Beal/beal_cyclic_local_estimate.ml), in the proof of                   *)
(*   BEAL_CYCLIC_BRIDGE_CHOOSE_FLAGS.                                        *)
(* - The embeddings at the places. BEAL_CYCLIC_BRIDGE_CORR_EQ, _CONTENT_EQ,  *)
(*   _TOTAL_CORRECTION, _EVENTUALLY_NORM, _CHOOSE_FLAGS, _SINGLE_BOUND hold  *)
(*   for every choice emb with beal_spectral_place_emb k emb and have it as  *)
(*   a hypothesis. BEAL_CYCLIC_BRIDGE_FIELD_BOUND has no emb: its local      *)
(*   hypothesis is, as in BEAL_CYCLIC_BRIDGE, for every prime p and every    *)
(*   absolute value f on the algebraic numbers above p, and its proof        *)
(*   applies it to f = emb v for a choice emb, which exists by               *)
(*   BEAL_SPECTRAL_PLACE_EMB_EXISTS (Beal/beal_spectral_support_field.ml).   *)
(* - That a property holds at almost all places is FINITE of the set of the  *)
(*   places where it fails.                                                  *)
(* - Logarithms. beal_cyclic_shape_corr has lib_rlog in its second term      *)
(*   (Beal/beal_cyclic_local_bridge.ml), so BEAL_CYCLIC_BRIDGE_CORR_EQ holds *)
(*   for all w, z of k. BEAL_CYCLIC_BRIDGE_CONTENT_EQ, _ARCH_EQ,             *)
(*   _TOTAL_CORRECTION have b /= 0 (and then a /= 0 or z = 0 is excluded),   *)
(*   which makes the arguments of log positive.                              *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_bridge_stability.ml                              *)
(* (beal_cyclic_bridge_admissible, BEAL_CYCLIC_BRIDGE_BOUND),                *)
(* Beal/beal_cyclic_local_estimate.ml (the theorem                           *)
(* BEAL_CYCLIC_LOCAL_BRIDGE), Beal/beal_cyclic_global.ml                     *)
(* (beal_cyclic_prime_sum, beal_cyclic_budget, beal_cyclic_shape_pad_min),   *)
(* Beal/beal_weighted.ml (beal_weighted_total, the product formula           *)
(* BEAL_WEIGHTED_TOTAL_LOG, BEAL_WEIGHTED_TOTAL_RES_PRIME),                  *)
(* Beal/beal_spectral_support_field.ml (BEAL_SPECTRAL_PLACE_EMB_EXISTS).     *)
(* Lemmas of the proofs: BEAL_CYCLIC_BRIDGE_BOUNDS_PAD_MIN, _LOG_MAX,        *)
(* _SIZE_ROW, _RPOW_POW, _CHOICE, and BEAL_CYCLIC_BRIDGE_BOUNDS_ROW_IN,      *)
(* _ROOT_MAP, _MAP_ROW of Beal/beal_cyclic_bridge_frame.ml.                  *)
(* The proofs.                                                               *)
(* - BEAL_CYCLIC_BRIDGE_TOTAL_VD: the sum over the primes is cut down to the *)
(*   prime n of the shape by SUM_SUPERSET, and the two shapes are checked by *)
(*   evaluation.                                                             *)
(* - BEAL_CYCLIC_BRIDGE_DELTA_LE_ONE: by BEAL_NUM_TAC for each shape.        *)
(* - BEAL_CYCLIC_BRIDGE_CONTENT_EQ: by the real lemma                        *)
(*   BEAL_CYCLIC_BRIDGE_BOUNDS_PAD_MIN, with log(max 1 x) = max 0 (log x)    *)
(*   (BEAL_CYCLIC_BRIDGE_BOUNDS_LOG_MAX).                                    *)
(* - BEAL_CYCLIC_BRIDGE_ARCH_EQ, _TOTAL_CORRECTION:                          *)
(*   BEAL_CYCLIC_SHAPE_ROOT_MAP for a homomorphism of k and the image of a   *)
(*   row of the cover under a homomorphism of k are the lemmas               *)
(*   BEAL_CYCLIC_BRIDGE_BOUNDS_ROOT_MAP, _BOUNDS_MAP_ROW of                  *)
(*   Beal/beal_cyclic_bridge_frame.ml; the size of a row of the cover is     *)
(*   _BOUNDS_SIZE_ROW; the mean over the embeddings is bounded by            *)
(*   BEAL_CYCLIC_BRIDGE_STABILITY_MEAN_LE.                                   *)
(* - BEAL_CYCLIC_BRIDGE_CHOOSE_FLAGS: the flags are chosen by the lemma      *)
(*   BEAL_CYCLIC_BRIDGE_BOUNDS_CHOICE; the five conditions that hold at      *)
(*   almost all places are the finiteness of the union ex of the five        *)
(*   exceptional sets, and the three conclusions are FINITE_SUBSET of ex     *)
(*   (and of ex united with the support of the payment).                     *)
(* - BEAL_CYCLIC_BRIDGE_COMBINE: that all members of the family vanish at    *)
(*   almost all places is the finiteness of a union over ix; a sum of        *)
(*   nonpositive terms that is nonnegative has all its terms 0 by            *)
(*   SUM_POS_EQ_0 for the negated terms.                                     *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_bridge_stability.ml";;
needs "Beal/beal_cyclic_local_estimate.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* The logarithm of the residue prime *)
let beal_cyclic_bridge_lp = new_definition
 `beal_cyclic_bridge_lp (k:complex ring) (v:complex->bool) =
        log(&(tr_arith_fin_place_res_prime k v))`;;

let BEAL_CYCLIC_BRIDGE_LP_POS = prove
 (`!(k:complex ring) (v:complex->bool).
        beal_spectral_field k /\ v IN tr_arith_fin_place k
        ==> &0 < beal_cyclic_bridge_lp k v`,
  ASM_SMT_TAC[beal_cyclic_bridge_lp; LOG_POS_LT; PRIME_GE_2;
    TR_ARITH_FIN_PLACE_RES_PRIME; BEAL_SPECTRAL_FIELD_NUMBER_FIELD]);;

let BEAL_CYCLIC_BRIDGE_TOTAL_PRIMES = prove
 (`!(k:complex ring) (g:num->real).
        beal_spectral_field k /\ FINITE {p | prime p /\ ~(g p = &0)}
        ==> beal_weighted_total k
              (\v. g(tr_arith_fin_place_res_prime k v) *
                   beal_cyclic_bridge_lp k v)
              (beal_cyclic_prime_sum g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:complex ring`; `\p:num. (g:num->real) p * log(&p)`]
    BEAL_WEIGHTED_TOTAL_RES_PRIME) THEN
  ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD; beal_cyclic_prime_sum;
    beal_cyclic_bridge_lp] THEN
  ASM_SMT_TAC[FINITE_SUBSET]);;

let BEAL_CYCLIC_BRIDGE_TOTAL_VD = prove
 (`!(k:complex ring) (s:beal_cyclic_shape).
        beal_spectral_field k
        ==> beal_weighted_total k
              (\v. beal_cyclic_shape_vd s (tr_arith_fin_place_res_prime k v) *
                   beal_cyclic_bridge_lp k v)
              (beal_cyclic_shape_delta s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p:num. ~(p = beal_cyclic_shape_n s) ==> beal_cyclic_shape_vd s p = &0`
  ASSUME_TAC THENL
   [SPEC_TAC(`s:beal_cyclic_shape`,`s:beal_cyclic_shape`) THEN
    MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
    SIMP_TAC[beal_cyclic_shape_vd; beal_cyclic_shape_wild; real_div;
      REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cyclic_prime_sum (beal_cyclic_shape_vd s) = beal_cyclic_shape_delta s`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[beal_cyclic_prime_sum] THEN
    TRANS_TAC EQ_TRANS `sum {beal_cyclic_shape_n s} (\p. beal_cyclic_shape_vd s
      p * log(&p))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_SUPERSET; BEAL_CYCLIC_SHAPE_N_PRIME];
      REWRITE_TAC[SUM_SING] THEN
      SPEC_TAC(`s:beal_cyclic_shape`,`s:beal_cyclic_shape`) THEN
      MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
      REWRITE_TAC[beal_cyclic_shape_vd; beal_cyclic_shape_wild;
                  beal_cyclic_shape_n; beal_cyclic_shape_delta;
                  beal_cyclic_shape_e] THEN
      ASM_SMT_TAC[LOG_SQRT; SQRT_UNIQUE]];
    MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_TOTAL_PRIMES THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{beal_cyclic_shape_n s}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[]]);;

let BEAL_CYCLIC_BRIDGE_DELTA_LE_ONE = prove
 (`!s:beal_cyclic_shape. beal_cyclic_shape_delta s <= &1`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_delta; beal_cyclic_shape_e] THEN
  CONJ_TAC THEN BEAL_NUM_TAC);;

(* The common factor correction at a place *)
let beal_cyclic_bridge_content = new_definition
 `beal_cyclic_bridge_content (k:complex ring)
        (emb:(complex->bool)->complex->real) (s:beal_cyclic_shape)
        (a:complex) (b:complex) (v:complex->bool) =
        beal_cyclic_shape_pad_min s (tr_arith_fin_place_res_prime k v)
                                  (emb v) a b`;;

(* The height correction at a place *)
let beal_cyclic_bridge_corr = new_definition
 `beal_cyclic_bridge_corr (emb:(complex->bool)->complex->real)
        (s:beal_cyclic_shape) (w:complex) (z:complex) (v:complex->bool) =
        beal_cyclic_shape_corr s (emb v) w z`;;

let BEAL_CYCLIC_BRIDGE_CORR_EQ = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (w:complex) (z:complex) (v:complex->bool).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        v IN tr_arith_fin_place k /\
        w IN ring_carrier k /\ z IN ring_carrier k
        ==> beal_cyclic_bridge_corr emb s w z v =
            log(max (&1) (tr_arith_fin_place_abv k v z)) +
            beal_spectral_delta k v (beal_cyclic_shape_row s w z)`,
  ASM_SMT_TAC[beal_cyclic_bridge_corr; beal_cyclic_shape_corr;
    beal_spectral_delta; BEAL_CYCLIC_BRIDGE_BOUNDS_ROW_IN;
    BEAL_SPECTRAL_PLACE_EMB_NORM]);;

(* The real arithmetic of BEAL_CYCLIC_BRIDGE_CONTENT_EQ, with lz, lb, lp for *)
(* the logarithms of the absolute values of z, b and of the residue prime    *)
let BEAL_CYCLIC_BRIDGE_BOUNDS_PAD_MIN = prove
 (`!(n:real) (lz:real) (lb:real) (lp:real).
        &0 < n /\ &0 < lp
        ==> &2 / n * min (--(n * lz + lb) / lp) (--lb / lp) * lp =
            --(&2 / n * lb) - &2 * max (&0) lz`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `min (--(n * lz + lb) / lp) (--lb / lp) * lp =
    --lb - n * max (&0) lz`
  SUBST1_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD] THEN
  DISJ_CASES_TAC(REAL_ARITH `&0 <= lz \/ lz <= &0`) THENL
   [SUBGOAL_THEN `--(n * lz + lb) / lp <= --lb / lp` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV2_EQ; REAL_LE_MUL];
      ASM_SIMP_TAC[REAL_ARITH `x <= y ==> min x y = x`;
                   REAL_ARITH `&0 <= x ==> max (&0) x = x`] THEN
      UNDISCH_TAC `&0 < lp` THEN CONV_TAC REAL_FIELD];
    SUBGOAL_THEN `--lb / lp <= --(n * lz + lb) / lp` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
      ASM_SMT_TAC[REAL_MUL_RNEG; REAL_LE_MUL];
      ASM_SIMP_TAC[REAL_ARITH `y <= x ==> min x y = y`;
                   REAL_ARITH `x <= &0 ==> max (&0) x = &0`] THEN
      UNDISCH_TAC `&0 < lp` THEN CONV_TAC REAL_FIELD]]);;

let BEAL_CYCLIC_BRIDGE_BOUNDS_LOG_MAX = prove
 (`!x:real. &0 < x ==> log(max (&1) x) = max (&0) (log x)`,
  ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_1]);;

let BEAL_CYCLIC_BRIDGE_CONTENT_EQ = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (z:complex) (a:complex) (b:complex)
    (v:complex->bool).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        v IN tr_arith_fin_place k /\
        z IN ring_carrier k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(b = Cx(&0)) /\ ~(z = Cx(&0)) /\
        z pow (beal_cyclic_shape_n s) * b = a
        ==> beal_cyclic_bridge_content k emb s a b v *
            beal_cyclic_bridge_lp k v =
            --(&2 / &(beal_cyclic_shape_n s) *
               log(tr_arith_fin_place_abv k v b)) -
            &2 * log(max (&1) (tr_arith_fin_place_abv k v z))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[beal_cyclic_bridge_content; beal_cyclic_shape_pad_min;
    beal_cyclic_pad_val; COMPLEX_ENTIRE; COMPLEX_POW_EQ_0] THEN
  MP_TAC(SPECL [`k:complex ring`; `emb:(complex->bool)->complex->real`;
                `v:complex->bool`] BEAL_SPECTRAL_PLACE_EMB_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  ASM_SIMP_TAC[BEAL_SPECTRAL_ABV_CLAUSES; LOG_MUL; REAL_POW_LT; LOG_POW;
    BEAL_CYCLIC_BRIDGE_BOUNDS_LOG_MAX; BEAL_CYCLIC_BRIDGE_STABILITY_ABV_POS]
    THEN
  ASM_SMT_TAC[beal_cyclic_bridge_lp; BEAL_CYCLIC_BRIDGE_BOUNDS_PAD_MIN;
    BEAL_CYCLIC_BRIDGE_LP_POS;
    BEAL_CYCLIC_SHAPE_N_POS]);;

(* The size of a row of the cover under a homomorphism of k (with            *)
(* BEAL_CYCLIC_BRIDGE_BOUNDS_ROOT_MAP and _MAP_ROW of                        *)
(* Beal/beal_cyclic_bridge_frame.ml)                                         *)
let BEAL_CYCLIC_BRIDGE_BOUNDS_SIZE_ROW = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (sg:complex->complex) (w:complex)
    (z:complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        w IN ring_carrier k /\ z IN ring_carrier k /\
        beal_cyclic_shape_root s w
        ==> beal_cyclic_bridge_size s sg (beal_cyclic_shape_row s w z) =
            beal_cyclic_shape_d s * (&1 + norm(sg z) pow 2) /\
            &0 < beal_cyclic_bridge_size s sg (beal_cyclic_shape_row s w z)`,
  ASM_SMT_TAC[beal_cyclic_bridge_size; BEAL_CYCLIC_BRIDGE_BOUNDS_MAP_ROW;
    BEAL_CYCLIC_SHAPE_Q_ROW; BEAL_CYCLIC_BRIDGE_BOUNDS_ROOT_MAP; REAL_LT_MUL;
    BEAL_CYCLIC_SHAPE_D_POS; REAL_LE_POW_2]);;

let BEAL_CYCLIC_BRIDGE_BOUNDS_RPOW_POW = prove
 (`!(x:real) (n:num).
        &0 <= x /\ 0 < n ==> (x pow n) rpow (&2 / &n) = x pow 2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `~(&n = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

let BEAL_CYCLIC_BRIDGE_ARCH_EQ = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex) (z:complex)
    (a:complex) (b:complex) (sg:complex->complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        w IN ring_carrier k /\ z IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        beal_cyclic_shape_root s w /\ ~(b = Cx(&0)) /\
        z pow (beal_cyclic_shape_n s) * b = a
        ==> log(beal_cyclic_bridge_size s sg (beal_cyclic_shape_row s w z)) +
            &2 / &(beal_cyclic_shape_n s) * log(norm(sg b)) =
            beal_cyclic_shape_delta s +
            log(norm(sg a) rpow (&2 / &(beal_cyclic_shape_n s)) +
                norm(sg b) rpow (&2 / &(beal_cyclic_shape_n s)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  (* the size of the row of the cover *)
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_BOUNDS_SIZE_ROW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; RPOW_MUL;
    BEAL_CYCLIC_BRIDGE_BOUNDS_RPOW_POW; NORM_POS_LE; BEAL_CYCLIC_SHAPE_N_POS;
    REAL_ARITH `x * y + y:real = (&1 + x) * y`] THEN
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_D_POS; REAL_LE_POW_2; LOG_MUL; RPOW_POS_LT;
    LOG_RPOW; BEAL_CYCLIC_SHAPE_DELTA_EQ; COMPLEX_NORM_NZ]);;

let BEAL_CYCLIC_BRIDGE_TOTAL_CORRECTION = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (w:complex) (z:complex) (a:complex) (b:complex)
    (h:real).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        w IN ring_carrier k /\ z IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        beal_cyclic_shape_root s w /\ ~(b = Cx(&0)) /\ ~(z = Cx(&0)) /\
        z pow (beal_cyclic_shape_n s) * b = a /\
        (!sg. ring_homomorphism (k,complex_ring) sg
              ==> log(norm(sg a) rpow (&2 / &(beal_cyclic_shape_n s)) +
                      norm(sg b) rpow (&2 / &(beal_cyclic_shape_n s))) <= h)
        ==> ?c:real.
                beal_weighted_total k
                  (\v. beal_cyclic_bridge_content k emb s a b v *
                       beal_cyclic_bridge_lp k v +
                       &2 * beal_cyclic_bridge_corr emb s w z v) c /\
                beal_cyclic_bridge_ht k s (beal_cyclic_shape_row s w z) <=
                h + beal_cyclic_shape_delta s - c`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_BOUNDS_ROW_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* c is the total of twice the delta terms minus 2 / n times the           *)
  (* logarithms of b                                                         *)
  MP_TAC(ISPECL [`k:complex ring`; `b:complex`] BEAL_WEIGHTED_TOTAL_LOG) THEN
  MP_TAC(ISPECL [`k:complex ring`; `beal_cyclic_shape_row s w z`]
    BEAL_SPECTRAL_EVENTUALLY_DELTA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun d -> DISCH_THEN(fun l ->
    MP_TAC(MATCH_MP BEAL_WEIGHTED_TOTAL_SUB (CONJ
     (SPEC `&2` (MATCH_MP BEAL_WEIGHTED_TOTAL_MUL
        (MATCH_MP BEAL_WEIGHTED_TOTAL_WSUM d)))
     (SPEC `&2 / &(beal_cyclic_shape_n s)`
        (MATCH_MP BEAL_WEIGHTED_TOTAL_MUL l)))))) THEN
  DISCH_THEN(fun th -> EXISTS_TAC(rand(concl th)) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_WEIGHTED_TOTAL_CONGR) th);
    ALL_TAC]) THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_CONTENT_EQ; BEAL_CYCLIC_BRIDGE_CORR_EQ;
     BEAL_CYCLIC_BRIDGE_STABILITY_ABV_POS; LIB_RLOG_POS];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cyclic_bridge_ht] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s1 <= --t * e + (h + d)
    ==> s1 - &2 * w <= h + d - (&2 * w - t * --e)`) THEN
  MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_STABILITY_MEAN_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:complex->complex` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_BOUNDS_SIZE_ROW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `&0 < norm((sg:complex->complex) b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_HOM_CLAUSES; COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_ARCH_EQ) THEN ASM_SMT_TAC[]);;

let beal_cyclic_bridge_payment = new_definition
 `beal_cyclic_bridge_payment (k:complex ring)
        (emb:(complex->bool)->complex->real) (s:beal_cyclic_shape)
        (a:complex) (b:complex) (d:(complex->bool)->real)
        (v:complex->bool) =
        (d v + beal_cyclic_bridge_content k emb s a b v) *
        beal_cyclic_bridge_lp k v`;;

let BEAL_CYCLIC_BRIDGE_EVENTUALLY_NORM = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real) (x:complex).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        x IN ring_carrier k /\ ~(x = Cx(&0))
        ==> FINITE {v | v IN tr_arith_fin_place k /\ ~(emb v x = &1)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:complex ring`; `x:complex`]
    TR_ARITH_FIN_PLACE_EVENTUALLY_ONE) THEN
  ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
               BEAL_SPECTRAL_FIELD_CLAUSES] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  ASM_SMT_TAC[BEAL_SPECTRAL_PLACE_EMB_NORM]);;

(* The choice of a family of flags from their existence at each place *)
let BEAL_CYCLIC_BRIDGE_BOUNDS_CHOICE = prove
 (`!(P:(complex->bool)->bool) (Q:(complex->bool)->bool)
    (R:(complex->bool)->beal_flag->bool).
        (!v. P v ==> Q v /\ ?fl. R v fl)
        ==> (!v. P v ==> Q v) /\ ?flag. !v. P v ==> R v (flag v)`,
  ASM_SMT_TAC[]);;

(* The local bridge at every finite place *)
let BEAL_CYCLIC_BRIDGE_CHOOSE_FLAGS = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (q:real) (w:complex) (z:complex) (a:complex)
    (b:complex) (d:(complex->bool)->real).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\ &1 < q /\
        w IN ring_carrier k /\ z IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        beal_cyclic_shape_root s w /\
        z pow (beal_cyclic_shape_n s) = a / b /\
        ~(a / b = Cx(&0)) /\ ~(a / b = Cx(&1)) /\ ~(a / b = --Cx(&1)) /\
        (!v. v IN tr_arith_fin_place k
             ==> beal_cyclic_shape_local s
                   (tr_arith_fin_place_res_prime k v) (emb v) q (a / b) (d v))
        ==> (!v. v IN tr_arith_fin_place k
                 ==> beal_cyclic_bridge_corr emb s w z v <=
                     beal_cyclic_shape_vd s
                       (tr_arith_fin_place_res_prime k v) *
                     beal_cyclic_bridge_lp k v) /\
            FINITE {v | v IN tr_arith_fin_place k /\
                        ~(beal_cyclic_bridge_payment k emb s a b d v <= &0)} /\
            (FINITE {v | v IN tr_arith_fin_place k /\
                         ~(beal_cyclic_bridge_payment k emb s a b d v = &0)}
             ==> ?flag:(complex->bool)->beal_flag.
                     beal_cyclic_bridge_admissible k emb s q
                       (beal_cyclic_shape_row s w z) flag
                       (\v. d v * beal_cyclic_bridge_lp k v -
                            &2 * beal_cyclic_bridge_corr emb s w z v))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  SUBGOAL_THEN `~(a = Cx(&0)) /\ ~(b = Cx(&0))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(a / b = Cx(&0))` THEN
    REWRITE_TAC[complex_div; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a / b IN ring_carrier k /\
    a / b - Cx(&1) IN ring_carrier k /\ a / b + Cx(&1) IN ring_carrier k /\
    ~(a / b - Cx(&1) = Cx(&0)) /\ ~(a / b + Cx(&1) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_SUB_0; COMPLEX_LNEG_UNIQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN tr_arith_fin_place k
        ==> beal_cyclic_bridge_corr emb s w z v <=
            beal_cyclic_shape_vd s (tr_arith_fin_place_res_prime k v) *
            beal_cyclic_bridge_lp k v /\
            ?fl. beal_spectral_flag_fits k emb fl v
                   (beal_cyclic_shape_row s w z) /\
                 beal_cyclic_credible fl (beal_cyclic_shape_penalty s fl) q
                   ((d:(complex->bool)->real) v * beal_cyclic_bridge_lp k v -
                    &2 * beal_cyclic_bridge_corr emb s w z v) /\
                 (&0 < beal_spectral_flag_w fl
                  ==> ~(beal_spectral_flag_cross fl
                          (beal_cyclic_shape_row s w z) = Cx(&0))) /\
                 (~(tr_arith_fin_place_res_prime k v =
                    beal_cyclic_shape_n s) /\
                  emb v (a / b - Cx(&1)) = &1 /\
                  emb v (a / b + Cx(&1)) = &1
                  ==> d v <= &0 /\
                      (d v = &0 ==> beal_spectral_flag_null fl))`
  MP_TAC THENL
   [ASM_SMT_TAC[beal_cyclic_bridge_corr; beal_cyclic_bridge_lp;
     BEAL_SPECTRAL_FLAG_FITS_IFF; BEAL_CYCLIC_LOCAL_BRIDGE;
     BEAL_SPECTRAL_PLACE_EMB_PABS; BEAL_SPECTRAL_FIELD_ALGEBRAIC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_CYCLIC_BRIDGE_BOUNDS_CHOICE) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `flag:(complex->bool)->beal_flag` (LABEL_TAC "hf"))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ex = tr_arith_p_place k (beal_cyclic_shape_n s) UNION
         {v | v IN tr_arith_fin_place k /\
              ~((emb:(complex->bool)->complex->real) v a = &1)} UNION
         {v | v IN tr_arith_fin_place k /\ ~(emb v b = &1)} UNION
         {v | v IN tr_arith_fin_place k /\
              ~(emb v (a / b - Cx(&1)) = &1)} UNION
         {v | v IN tr_arith_fin_place k /\
              ~(emb v (a / b + Cx(&1)) = &1)}` THEN
  SUBGOAL_THEN `FINITE(ex:(complex->bool)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; TR_ARITH_FIN_PLACE_FINITE_RES_PRIME;
     BEAL_SPECTRAL_FIELD_NUMBER_FIELD; BEAL_CYCLIC_BRIDGE_EVENTUALLY_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN tr_arith_fin_place k /\ ~(v IN ex)
        ==> beal_cyclic_bridge_payment k emb s a b d v =
            d v * beal_cyclic_bridge_lp k v /\
            d v <= &0 /\
            (d v = &0
             ==> beal_spectral_flag_null
                   ((flag:(complex->bool)->beal_flag) v))`
  (LABEL_TAC "hgood") THENL
   [X_GEN_TAC `v:complex->bool` THEN EXPAND_TAC "ex" THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; tr_arith_p_place] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[beal_cyclic_bridge_payment; beal_cyclic_bridge_content;
        beal_cyclic_shape_pad_min; beal_cyclic_pad_val; LOG_1; REAL_NEG_0;
        real_div; REAL_MUL_LZERO; REAL_ARITH `min (&0) (&0) = &0`;
        REAL_MUL_RZERO; REAL_ADD_RID];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ex:(complex->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `v:complex->bool` THEN
    REWRITE_TAC[TAUT `(a /\ ~b ==> c) <=> (a /\ ~c ==> b)`] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      USE_THEN "hgood" (fun hg -> STRIP_ASSUME_TAC(MATCH_MP hg th))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= --x * y ==> x * y <= &0`) THEN
    ASM_SMT_TAC[REAL_LE_MUL; BEAL_CYCLIC_BRIDGE_LP_POS];
    ALL_TAC] THEN
  DISCH_TAC THEN EXISTS_TAC `flag:(complex->bool)->beal_flag` THEN
  ASM_SIMP_TAC[beal_cyclic_bridge_admissible] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `(ex:(complex->bool)->bool) UNION
    {v | v IN tr_arith_fin_place k /\
         ~(beal_cyclic_bridge_payment k emb s a b d v = &0)}` THEN
  ASM_REWRITE_TAC[FINITE_UNION; SUBSET; IN_UNION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[REAL_ENTIRE; BEAL_CYCLIC_BRIDGE_LP_POS]);;

let beal_cyclic_bridge_jet_bounds = new_definition
 `beal_cyclic_bridge_jet_bounds (k:complex ring)
        (pay:(complex->bool)->real) (B:real) <=>
        FINITE {v | v IN tr_arith_fin_place k /\ ~(pay v <= &0)} /\
        (!G:real. beal_weighted_total k pay G ==> G <= B)`;;

let BEAL_CYCLIC_BRIDGE_SINGLE_BOUND = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (q:real) (w:complex) (z:complex) (a:complex)
    (b:complex) (L:real) (h:real) (d:(complex->bool)->real) (cap:num->real).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        real_embeddings k = {} /\
        beal_spectral_place_emb k emb /\ &1 < q /\
        w IN ring_carrier k /\ z IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        beal_cyclic_shape_root s w /\
        z pow (beal_cyclic_shape_n s) = a / b /\
        ~(a / b = Cx(&0)) /\ ~(a / b = Cx(&1)) /\ ~(a / b = --Cx(&1)) /\
        beal_cyclic_bridge_framed k s (beal_cyclic_shape_row s w z) L /\
        (!sg. ring_homomorphism (k,complex_ring) sg
              ==> log(norm(sg a) rpow (&2 / &(beal_cyclic_shape_n s)) +
                      norm(sg b) rpow (&2 / &(beal_cyclic_shape_n s))) <= h) /\
        (!v. v IN tr_arith_fin_place k
             ==> beal_cyclic_shape_local s
                   (tr_arith_fin_place_res_prime k v) (emb v) q (a / b)
                   (d v) /\
                 beal_cyclic_bridge_content k emb s a b v <=
                 cap(tr_arith_fin_place_res_prime k v)) /\
        FINITE {p | prime p /\ ~(cap p = &0)} /\
        &9 + beal_cyclic_prime_sum cap <= h
        ==> beal_cyclic_bridge_jet_bounds k
              (beal_cyclic_bridge_payment k emb s a b d)
              (h + beal_cyclic_shape_delta s +
               max (&0) (log L + beal_cyclic_budget q))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* the flags *)
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_CHOOSE_FLAGS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "he"))) THEN
  ASM_REWRITE_TAC[beal_cyclic_bridge_jet_bounds] THEN
  X_GEN_TAC `G:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WEIGHTED_TOTAL_FINITE) THEN
  REMOVE_THEN "he" (fun th -> FIRST_ASSUM
   (X_CHOOSE_TAC `flag:(complex->bool)->beal_flag` o MATCH_MP th)) THEN
  SUBGOAL_THEN
   `~(b = Cx(&0)) /\ ~(z = Cx(&0)) /\
    z pow (beal_cyclic_shape_n s) * b = a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_DIV_EQ_0; BEAL_CYCLIC_SHAPE_N_POS; COMPLEX_POW_EQ_0;
     COMPLEX_DIV_RMUL];
    ALL_TAC] THEN
  (* the corrections and their bound by the caps: the total of the caps and  *)
  (* of twice the vd terms is compared with the total c                      *)
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_TOTAL_CORRECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "c") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `c <= beal_cyclic_prime_sum cap + &2 * beal_cyclic_shape_delta s`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_TOTAL_VD) THEN
    MP_TAC(ISPECL [`k:complex ring`; `cap:num->real`]
      BEAL_CYCLIC_BRIDGE_TOTAL_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun p -> DISCH_THEN(fun d -> USE_THEN "c" (fun c ->
      MATCH_MP_TAC(MATCH_MP
       (MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_WEIGHTED_TOTAL_LE) c)
       (MATCH_MP BEAL_WEIGHTED_TOTAL_ADD
         (CONJ p (SPEC `&2` (MATCH_MP BEAL_WEIGHTED_TOTAL_MUL d)))))))) THEN
    ASM_SMT_TAC[REAL_LE_ADD2; BEAL_CYCLIC_BRIDGE_LP_POS; REAL_LE_LMUL];
    ALL_TAC] THEN
  (* the bound for admissible data (BEAL_CYCLIC_BRIDGE_BOUND) *)
  MP_TAC(SPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`;
    `s:beal_cyclic_shape`; `q:real`; `beal_cyclic_shape_row s w z`;
    `flag:(complex->bool)->beal_flag`;
    `\v. (d:(complex->bool)->real) v * beal_cyclic_bridge_lp k v -
         &2 * beal_cyclic_bridge_corr emb s w z v`;
    `h + beal_cyclic_shape_delta s - c`; `L:real`; `G - c:real`]
   BEAL_CYCLIC_BRIDGE_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_DELTA_LE_ONE) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_CONGR THEN
      EXISTS_TAC
       `\v. beal_cyclic_bridge_payment k emb s a b d v -
            (beal_cyclic_bridge_content k emb s a b v *
             beal_cyclic_bridge_lp k v +
             &2 * beal_cyclic_bridge_corr emb s w z v)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_WEIGHTED_TOTAL_SUB; ETA_AX];
        REWRITE_TAC[beal_cyclic_bridge_payment] THEN REAL_ARITH_TAC]];
    REAL_ARITH_TAC]);;

let BEAL_CYCLIC_BRIDGE_COMBINE = prove
 (`!(k:complex ring) (ix:num->bool) (fam:num->(complex->bool)->real)
    (g:(complex->bool)->real) (G:real) (B:real).
        beal_spectral_field k /\ FINITE ix /\ ~(ix = {}) /\
        (!i. i IN ix ==> beal_cyclic_bridge_jet_bounds k (fam i) B) /\
        beal_weighted_total k g G /\
        (!v. v IN tr_arith_fin_place k
             ==> &(CARD ix) * g v <= sum ix (\i. fam i v))
        ==> G <= B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_bridge_jet_bounds] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WEIGHTED_TOTAL_FINITE) THEN
  SUBGOAL_THEN `&0 < &(CARD(ix:num->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0]; ALL_TAC] THEN
  (* every fam i vanishes at almost all places: where g is 0 and no fam j is *)
  (* positive, the sum of the fam j is nonnegative and all its terms are 0   *)
  SUBGOAL_THEN
   `!i. i IN ix
        ==> beal_weighted_total k ((fam:num->(complex->bool)->real) i)
                                  (beal_weighted_wsum k (fam i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_WSUM THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{v | v IN tr_arith_fin_place k /\
           ~((g:(complex->bool)->real) v = &0)} UNION
      UNIONS (IMAGE (\j. {v | v IN tr_arith_fin_place k /\
                              ~((fam:num->(complex->bool)->real) j v
                                <= &0)}) ix)` THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_FINITE_UNIONS; FINITE_IMAGE;
                 FORALL_IN_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `v:complex->bool` THEN
    ASM_CASES_TAC `v IN tr_arith_fin_place (k:complex ring)` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[DE_MORGAN_THM; NOT_EXISTS_THM;
                TAUT `~(a /\ ~b) <=> a ==> b`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\j:num. --((fam:num->(complex->bool)->real) j v)`; `ix:num->bool`]
     SUM_POS_EQ_0) THEN
    ASM_SMT_TAC[REAL_NEG_GE0; SUM_NEG; REAL_LE_TRANS; SUM_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `&(CARD(ix:num->bool))` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `sum (ix:num->bool) (\i. beal_weighted_wsum k
    ((fam:num->(complex->bool)->real) i))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP] o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_WEIGHTED_TOTAL_LE) o
      SPEC `&(CARD(ix:num->bool))` o MATCH_MP BEAL_WEIGHTED_TOTAL_MUL) THEN
    ASM_SMT_TAC[BEAL_WEIGHTED_TOTAL_SUM];
    ASM_SMT_TAC[SUM_LE; SUM_CONST]]);;

(* The global bound over a number field, with given frames *)
let BEAL_CYCLIC_BRIDGE_FIELD_BOUND = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex) (ix:num->bool)
    (a:num->complex) (b:num->complex) (z:num->complex) (q:real) (h:real)
    (L:real) (g:num->real) (cap:num->real).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        real_embeddings k = {} /\
        FINITE ix /\ ~(ix = {}) /\ &1 < q /\
        w IN ring_carrier k /\ beal_cyclic_shape_root s w /\
        (!i. i IN ix
             ==> a i IN ring_carrier k /\ b i IN ring_carrier k /\
                 z i IN ring_carrier k /\
                 z i pow (beal_cyclic_shape_n s) = a i / b i /\
                 ~(a i / b i = Cx(&0)) /\ ~(a i / b i = Cx(&1)) /\
                 ~(a i / b i = --Cx(&1)) /\
                 beal_cyclic_bridge_framed k s
                   (beal_cyclic_shape_row s w (z i)) L) /\
        FINITE {p | prime p /\ ~(g p = &0)} /\
        FINITE {p | prime p /\ ~(cap p = &0)} /\
        (!i sg. i IN ix /\ ring_homomorphism (k,complex_ring) sg
                ==> log(norm(sg(a i)) rpow (&2 / &(beal_cyclic_shape_n s)) +
                        norm(sg(b i)) rpow (&2 / &(beal_cyclic_shape_n s)))
                    <= h) /\
        (!p f. beal_pabs p f
               ==> ?d:num->real.
                      (!i. i IN ix
                           ==> beal_cyclic_shape_local s p f q
                                 (a i / b i) (d i) /\
                               beal_cyclic_shape_pad_min s p f (a i) (b i)
                               <= cap p) /\
                      &(CARD ix) * g p <=
                      sum ix (\i. d i +
                                  beal_cyclic_shape_pad_min s p f
                                    (a i) (b i))) /\
        &9 + beal_cyclic_prime_sum cap <= h
        ==> beal_cyclic_prime_sum g <=
            h + beal_cyclic_shape_delta s +
            max (&0) (log L + beal_cyclic_budget q)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* a choice of embeddings at the places; the local hypothesis at emb v *)
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_PLACE_EMB_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `emb:(complex->bool)->complex->real`) THEN
  FIRST_X_ASSUM(MP_TAC o GEN `v:complex->bool` o
    DISCH `v IN tr_arith_fin_place (k:complex ring)` o
    SPECL [`tr_arith_fin_place_res_prime k (v:complex->bool)`;
           `(emb:(complex->bool)->complex->real) v`]) THEN
  ASM_SIMP_TAC[BEAL_SPECTRAL_PLACE_EMB_PABS; RIGHT_IMP_EXISTS_THM;
    SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `dv:(complex->bool)->num->real`) THEN
  (* combine the single bounds with the total of the primes *)
  MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_COMBINE THEN
  MAP_EVERY EXISTS_TAC
   [`k:complex ring`; `ix:num->bool`;
    `\i:num. beal_cyclic_bridge_payment k emb s
               ((a:num->complex) i) ((b:num->complex) i)
               (\v. (dv:(complex->bool)->num->real) v i)`;
    `\v:complex->bool. (g:num->real)(tr_arith_fin_place_res_prime k v) *
                       beal_cyclic_bridge_lp k v`] THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_BRIDGE_TOTAL_PRIMES] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_SINGLE_BOUND; beal_cyclic_bridge_content];
    X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[beal_cyclic_bridge_payment; beal_cyclic_bridge_content;
      SUM_RMUL; REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_LT_IMP_LE;
      BEAL_CYCLIC_BRIDGE_LP_POS]]);;

type_invention_error := false;;
