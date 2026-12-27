(* ========================================================================= *)
(* The archimedean bound of a batch: on a set of typical assignment words    *)
(* (every nonnegative payoff totals at most n (1 + eps) times its mean) the  *)
(* l1 norm of the total of the batch tape on a torus is bounded through the  *)
(* bounds of the gears, so that the archimedean hypothesis of a trial        *)
(* (beal_gauss_trial_arch) gives the hypothesis with sign copies             *)
(* (beal_gauss_sign_arch) for the polynomial tensor of the batch.            *)
(*                                                                           *)
(*   BEAL_GAUSS_TRIAL_DIM_CARD     at most exp (n * dim) indices carry the   *)
(*                                 batch                                     *)
(*   beal_gauss_trial_typical X n s eps                                      *)
(*                                 s is a set of typical words               *)
(*   BEAL_GAUSS_TRIAL_BATCH_BOUND  the bound of the l1 norm                  *)
(*   BEAL_GAUSS_TRIAL_ARCH_BATCH   from beal_gauss_trial_arch to             *)
(*                                 beal_gauss_sign_arch                      *)
(*                                                                           *)
(* Encoding (trials, beal_gauss_trial_arch, beal_gauss_trial_dim:            *)
(* Beal/beal_gauss_trial.ml; beal_gauss_trial_gears,                         *)
(* beal_gauss_trial_batch_tape: Beal/beal_gauss_tensor_trials.ml;            *)
(* beal_gauss_anorm: Beal/beal_gauss_arch.ml; beal_gauss_sign_arch:          *)
(* Beal/beal_gauss_sign.ml).                                                 *)
(* - Words of length n over X are codes w IN ixpow X n with letters          *)
(*   ixapp {i | i < n} w i (i:num); a set s of words is s SUBSET ixpow X n   *)
(*   (Beal/beal_cone_price.ml).                                              *)
(* - beal_gauss_trial_typical takes the carrier X and the length n first.    *)
(*   Its body is, letter for letter, the last conjunct of the law            *)
(*   BEAL_CONE_COSTS_CONCENTRATION of Beal/beal_cone.ml (payoffs f:idx->real *)
(*   nonnegative on X), so that the law gives                                *)
(*   beal_gauss_trial_typical X n s eps.                                     *)
(* - BEAL_GAUSS_TRIAL_DIM_CARD: the indices that carry the batch are the     *)
(*   codes of ixprod s (ixpow (ixpi (beal_gauss_trial_s tt)                  *)
(*   (beal_gauss_trial_idx tt)) n).                                          *)
(* - BEAL_GAUSS_TRIAL_BATCH_BOUND, _ARCH_BATCH: the embedding is sg with     *)
(*   ring_homomorphism (ka,complex_ring) sg; the point is z:idx->complex;    *)
(*   the polynomial tensor of the batch is                                   *)
(*   beal_cone_fam_total (poly_ring ka nu) s (batch tape) on the set         *)
(*   beal_cone_fam_idx (batch tape) (the explicit set argument of            *)
(*   beal_gauss_anorm and beal_gauss_sign_arch); the mean over X is          *)
(*   sum X b / &(CARD X); the index of the gears is kk.                      *)
(* - The index set J of the sign copies is a finite set J:Q->bool of any     *)
(*   type; the signs are sn; rho and M are functions on K->complex.          *)
(* - BEAL_GAUSS_TRIAL_ARCH_BATCH has no hypothesis on k and i: they enter    *)
(*   through RESTRICTION (ring_carrier k) (\x. sg (i x)) only, the argument  *)
(*   of rho and M, and the proof uses the hypothesis at the same sg.         *)
(* Inputs: Beal/beal_gauss_tensor_trials.ml (beal_gauss_trial_gears,         *)
(* BEAL_GAUSS_TRIAL_GEARS_UNIT, BEAL_GAUSS_TENSOR_TRIALS_LISTEN_ENCODE,      *)
(* beal_gauss_trial_batch_tape; through it Beal/beal_cone_batch.ml:          *)
(* BEAL_CONE_FAM_TOTAL_BATCH_ENCODE, _TOTAL_BATCH_NE),                       *)
(* Beal/beal_gauss_sign.ml (beal_gauss_signed, beal_gauss_sign_arch;         *)
(* through it Beal/beal_gauss_arch.ml: beal_gauss_anorm,                     *)
(* BEAL_GAUSS_ANORM_NONNEG).                                                 *)
(* Lemmas of the proofs (prefix BEAL_GAUSS_BATCH_ARCH_): _EXP_DIM, _ENCODE,  *)
(* _DECODE, _SUM_BOUND (the set of the encoded indices and the bound of the  *)
(* sum over it, stated for any family of a cone), _GEARS_NORM.               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_tensor_trials.ml";;
needs "Beal/beal_gauss_sign.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The exponential of the dimension of a trial is the number of the pairs    *)
(* of an assignment and an index of the gears                                *)
let BEAL_GAUSS_BATCH_ARCH_EXP_DIM = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial).
        beal_gauss_trial ka nu X tt /\ FINITE X /\ ~(X = {})
        ==> exp (beal_gauss_trial_dim tt) =
            &(CARD X) *
            &(CARD (ixpi (beal_gauss_trial_s tt) (beal_gauss_trial_idx tt)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_FIN_S) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_CARRIER) THEN
  ASM_REWRITE_TAC[beal_gauss_trial_dim; REAL_EXP_ADD] THEN
  SUBGOAL_THEN `!Y:idx->bool. FINITE Y /\ ~(Y = {})
                              ==> exp (lib_rlog (&(CARD Y))) = &(CARD Y)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0; LIB_RLOG_POS; EXP_LOG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_GAUSS_TRIAL_FIN_IDX; BEAL_GAUSS_TRIAL_IDX_NONEMPTY;
    REAL_EXP_SUM; TR_BASIC_CARD_IXPI; REAL_OF_NUM_NPRODUCT]);;

(* The number of indices that carry the batch is at most exp (n * dim)       *)
let BEAL_GAUSS_TRIAL_DIM_CARD = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) (n:num) s.
        beal_gauss_trial ka nu X tt /\ FINITE X /\ ~(X = {}) /\
        s SUBSET ixpow X n
        ==> &(CARD (ixprod s
                 (ixpow (ixpi (beal_gauss_trial_s tt)
                              (beal_gauss_trial_idx tt)) n))) <=
            exp (&n * beal_gauss_trial_dim tt)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_GAUSS_BATCH_ARCH_EXP_DIM; REAL_EXP_N] THEN
  ASM_SMT_TAC[FINITE_SUBSET; TR_BASIC_FINITE_IXPOW; TR_BASIC_CARD_IXPOW;
    CARD_SUBSET; TR_BASIC_CARD_IXPROD; REAL_OF_NUM_MUL; REAL_OF_NUM_POW;
    REAL_OF_NUM_LE; MULT_EXP; LE_MULT_RCANCEL; TR_BASIC_FINITE_IXPI;
      BEAL_GAUSS_TRIAL_FIN_S; BEAL_GAUSS_TRIAL_FIN_IDX]);;

(* A typical set s of words: every nonnegative payoff on the assignments     *)
(* totals at most n (1 + eps) times its mean on every word of s              *)
let beal_gauss_trial_typical = new_definition
 `beal_gauss_trial_typical (X:idx->bool) (n:num) (s:idx->bool) (eps:real) <=>
    !w f. w IN s /\ (!x. x IN X ==> &0 <= f x)
          ==> sum {i:num | i < n} (\i. f (ixapp {i:num | i < n} w i)) <=
              &n * (&1 + eps) * (sum X f / &(CARD X))`;;

(* The index of a batch built from a word and a word of indices, and the     *)
(* total there (BEAL_CONE_FAM_TOTAL_BATCH_ENCODE)                            *)
let BEAL_GAUSS_BATCH_ARCH_ENCODE = prove
 (`!(k:A ring) X V t (n:num) s w q.
        FINITE X /\ rh_view_carrier V = X /\ beal_cone_fam k X t /\
        rh_view_separates V /\ s SUBSET ixpow X n /\ w IN s /\
        q IN ixpow (beal_cone_fam_idx t) n
        ==> ixfun {i:num | i < n}
              (\i. ixpair (rh_view_encode V (ixapp {i:num | i < n} w i))
                          (ixapp {i:num | i < n} q i)) IN
            ixpow (ixprod (rh_view_space V) (beal_cone_fam_idx t)) n /\
            beal_cone_fam_total k s
              (beal_cone_fam_batch k
                 (beal_cone_fam_tmul k (beal_cone_fam_view k V) t) n)
              (ixfun {i:num | i < n}
                 (\i. ixpair (rh_view_encode V (ixapp {i:num | i < n} w i))
                             (ixapp {i:num | i < n} q i))) =
            ring_product k {i:num | i < n}
              (\i. beal_cone_fam_coeff t (ixapp {i:num | i < n} w i)
                                         (ixapp {i:num | i < n} q i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; BEAL_CONE_TAP_ENCODE;
      TR_TENSOR_PRICE_POWER_IXPOW_APP];
    ASM_SIMP_TAC[BEAL_CONE_FAM_TOTAL_BATCH_ENCODE;
      TR_TENSOR_PRICE_POWER_IXPOW_APP]]);;

(* An index where the total of a batch does not vanish is of that form       *)
(* (from BEAL_CONE_FAM_TOTAL_BATCH_NE)                                       *)
let BEAL_GAUSS_BATCH_ARCH_DECODE = prove
 (`!(k:A ring) X V t (n:num) s a.
        FINITE X /\ rh_view_carrier V = X /\ beal_cone_fam k X t /\
        s SUBSET ixpow X n /\
        a IN ixpow (ixprod (rh_view_space V) (beal_cone_fam_idx t)) n /\
        ~(beal_cone_fam_total k s
            (beal_cone_fam_batch k
               (beal_cone_fam_tmul k (beal_cone_fam_view k V) t) n) a =
          ring_0 k)
        ==> ?w q. w IN s /\ q IN ixpow (beal_cone_fam_idx t) n /\
                  a = ixfun {i:num | i < n}
                        (\i. ixpair
                               (rh_view_encode V (ixapp {i:num | i < n} w i))
                               (ixapp {i:num | i < n} q i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `X:idx->bool`; `V:(real^2)view`;
    `t:beal_fam`; `n:num`; `s:idx->bool`; `a:idx`]
   BEAL_CONE_FAM_TOTAL_BATCH_NE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:idx` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`w:idx`;
    `ixfun {i:num | i < n} (\i. ixsnd (ixapp {i:num | i < n} a i))`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_TENSOR_PRICE_POWER_IXPOW_APP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`;
    `\i:num. ixprod (rh_view_space (V:(real^2)view))
                    (beal_cone_fam_idx (t:beal_fam))`;
    `a:idx`] TR_BASIC_IXFUN_IXAPP) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; GSYM ixpow] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; TR_BASIC_IXPROD_FST_SND;
    TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

(* A sum over the indices of a batch of a function of the total that         *)
(* vanishes at 0 and is at most c at the products of coefficients is at      *)
(* most c times the number of the pairs                                      *)
let BEAL_GAUSS_BATCH_ARCH_SUM_BOUND = prove
 (`!(k:A ring) X V t (n:num) s (f:A->real) c.
        FINITE X /\ rh_view_carrier V = X /\ beal_cone_fam k X t /\
        rh_view_separates V /\ s SUBSET ixpow X n /\
        f (ring_0 k) = &0 /\ &0 <= c /\
        (!w q. w IN s /\ q IN ixpow (beal_cone_fam_idx t) n
               ==> f (ring_product k {i:num | i < n}
                        (\i. beal_cone_fam_coeff t
                               (ixapp {i:num | i < n} w i)
                               (ixapp {i:num | i < n} q i))) <= c)
        ==> sum (ixpow (ixprod (rh_view_space V) (beal_cone_fam_idx t)) n)
                (\a. f (beal_cone_fam_total k s
                          (beal_cone_fam_batch k
                             (beal_cone_fam_tmul k (beal_cone_fam_view k V) t)
                             n) a)) <=
            &(CARD (ixprod s (ixpow (beal_cone_fam_idx t) n))) * c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixprod s (ixpow (beal_cone_fam_idx (t:beal_fam)) n))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; FINITE_SUBSET; TR_BASIC_FINITE_IXPOW;
      beal_cone_fam_idx; TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  ABBREV_TAC
   `D = IMAGE
         (\p. ixfun {i:num | i < n}
                (\i. ixpair
                       (rh_view_encode (V:(real^2)view)
                          (ixapp {i:num | i < n} (ixfst p) i))
                       (ixapp {i:num | i < n} (ixsnd p) i)))
         (ixprod s
            (ixpow (beal_cone_fam_idx (t:beal_fam)) n))` THEN
  SUBGOAL_THEN
   `FINITE (D:idx->bool) /\
    CARD D <= CARD (ixprod s
      (ixpow (beal_cone_fam_idx (t:beal_fam)) n))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD (D:idx->bool)) * c` THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]] THEN
  SUBGOAL_THEN
   `sum (ixpow (ixprod (rh_view_space V) (beal_cone_fam_idx t)) n)
        (\a. (f:A->real) (beal_cone_fam_total k s
                (beal_cone_fam_batch k
                   (beal_cone_fam_tmul k (beal_cone_fam_view k V) t) n) a)) =
    sum D
        (\a. f (beal_cone_fam_total k s
                (beal_cone_fam_batch k
                   (beal_cone_fam_tmul k (beal_cone_fam_view k V) t) n) a))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL
     [EXPAND_TAC "D" THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; TR_BASIC_FORALL_IN_IXPROD;
        TR_BASIC_IXPAIR; BEAL_GAUSS_BATCH_ARCH_ENCODE];
      X_GEN_TAC `a:idx` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_CASES_TAC
       `beal_cone_fam_total (k:A ring) s
          (beal_cone_fam_batch k
             (beal_cone_fam_tmul k (beal_cone_fam_view k V) t) n) a =
        ring_0 k`
      THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC_ALL BEAL_GAUSS_BATCH_ARCH_DECODE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:idx` (X_CHOOSE_THEN `q:idx`
        STRIP_ASSUME_TAC)) THEN
      UNDISCH_TAC `~((a:idx) IN D)` THEN EXPAND_TAC "D" THEN
      REWRITE_TAC[IN_IMAGE] THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXISTS_TAC `ixpair (w:idx) (q:idx)` THEN
      ASM_REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "D" THEN
  ASM_SIMP_TAC[FORALL_IN_IMAGE; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
    BEAL_GAUSS_BATCH_ARCH_ENCODE]);;

let BEAL_GAUSS_TRIAL_BATCH_BOUND = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r (n:num) s sg z eps b.
        field ka /\ beal_gauss_trial ka nu X tt /\
        FINITE X /\ ~(X = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        s SUBSET ixpow X n /\
        ring_homomorphism (ka,complex_ring) sg /\
        beal_gauss_trial_typical X n s eps /\
        (!x kk. x IN X /\
                kk IN beal_cone_fam_idx (beal_gauss_trial_gears ka nu tt)
                ==> norm (poly_extend (ka,complex_ring) sg z
                            (beal_cone_fam_coeff
                               (beal_gauss_trial_gears ka nu tt) x kk)) <=
                    exp (b x))
        ==> beal_gauss_anorm ka
              (beal_cone_fam_idx (beal_gauss_trial_batch_tape ka nu tt R r n))
              sg z
              (beal_cone_fam_total (poly_ring ka nu) s
                 (beal_gauss_trial_batch_tape ka nu tt R r n)) <=
            exp (&n * beal_gauss_trial_dim tt +
                 &n * (&1 + eps) * (sum X b / &(CARD X)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fld trial finX neX rows carr sub hom typ bnd" THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TENSOR_TRIALS_LISTEN_ENCODE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TRIAL_GEARS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (ka:A ring) (nu:idx->bool),complex_ring)
      (poly_extend (ka,complex_ring) sg z)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:idx. x IN X ==> &0 <= b x` ASSUME_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_GAUSS_TRIAL_GEARS_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `kk:idx` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "bnd" (MP_TAC o SPECL [`x:idx`; `kk:idx`]) THEN
    ASM_SIMP_TAC[POLY_EXTEND_1; COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX;
                 REAL_ABS_NUM] THEN
    REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_gauss_trial_batch_tape; BEAL_GAUSS_TENSOR_TRIALS_BATCH_IDX;
    BEAL_GAUSS_TENSOR_TRIALS_TAPE_IDX] THEN
  REWRITE_TAC[beal_gauss_trial_tape; beal_gauss_anorm; REAL_EXP_ADD] THEN
  MP_TAC(ISPECL
   [`poly_ring (ka:A ring) (nu:idx->bool)`; `X:idx->bool`;
    `beal_gauss_trial_listen (tt:beal_gtrial) R r`;
    `beal_gauss_trial_gears (ka:A ring) nu tt`; `n:num`; `s:idx->bool`;
    `\P:(idx->num)->A. norm (poly_extend (ka,complex_ring) sg z P)`;
    `exp (&n * (&1 + eps) * sum X b / &(CARD (X:idx->bool)))`]
   BEAL_GAUSS_BATCH_ARCH_SUM_BOUND) THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[POLY_RING_CLAUSES; POLY_EXTEND_0; COMPLEX_RING_CLAUSES;
                   COMPLEX_NORM_CX; REAL_ABS_NUM];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`poly_ring (ka:A ring) (nu:idx->bool)`; `complex_ring`;
      `poly_extend (ka:A ring,complex_ring) sg (z:idx->complex)`]
     (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_PRODUCT)) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\i:num. beal_cone_fam_coeff (beal_gauss_trial_gears (ka:A ring) nu tt)
                 (ixapp {i:num | i < n} w i) (ixapp {i:num | i < n} q i)`;
      `{i:num | i < n}`]) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[beal_cone_fam; TR_TENSOR_PRICE_POWER_IXPOW_APP];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[COMPLEX_RING_PRODUCT; FINITE_NUMSEG_LT; NORM_CPRODUCT; o_DEF] THEN
    TRANS_TAC REAL_LE_TRANS
     `product {i:num | i < n} (\i. exp (b (ixapp {i:num | i < n} w i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; NORM_POS_LE] THEN
      ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP];
      SIMP_TAC[GSYM REAL_EXP_SUM; FINITE_NUMSEG_LT; REAL_EXP_MONO_LE] THEN
      UNDISCH_TAC `beal_gauss_trial_typical X n s eps` THEN
      ASM_SIMP_TAC[beal_gauss_trial_typical]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP (REAL_ARITH
    `a <= c ==> c <= d ==> a <= d`) th)) THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; BEAL_GAUSS_TENSOR_TRIALS_GEARS_IDX;
    BEAL_GAUSS_TRIAL_DIM_CARD]);;

(* The norm of the evaluation of a coefficient of the gears is the product   *)
(* of the norms over the sites                                               *)
let BEAL_GAUSS_BATCH_ARCH_GEARS_NORM = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) sg z x kk.
        beal_gauss_trial ka nu X tt /\
        ring_homomorphism (ka,complex_ring) sg /\ x IN X /\
        kk IN beal_cone_fam_idx (beal_gauss_trial_gears ka nu tt)
        ==> norm (poly_extend (ka,complex_ring) sg z
                   (beal_cone_fam_coeff (beal_gauss_trial_gears ka nu tt)
                                        x kk)) =
            product (beal_gauss_trial_s tt)
              (\s. norm (poly_extend (ka,complex_ring) sg z
                           (beal_gauss_trial_coeff tt s
                              (ixapp (beal_gauss_trial_s tt) kk s) x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_FIN_S) THEN
  REWRITE_TAC[BEAL_GAUSS_TENSOR_TRIALS_GEARS_COEFF] THEN
  MP_TAC(ISPECL
   [`poly_ring (ka:A ring) (nu:idx->bool)`; `complex_ring`;
    `poly_extend (ka:A ring,complex_ring) sg (z:idx->complex)`]
   (INST_TYPE [`:idx`,`:K`] RING_HOMOMORPHISM_PRODUCT)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\s. beal_gauss_trial_coeff (tt:beal_gtrial) s
           (ixapp (beal_gauss_trial_s tt) kk s) x`;
    `beal_gauss_trial_s (tt:beal_gtrial)`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_TRIAL_COEFF; TR_BASIC_IXAPP_IN_IXPI;
      BEAL_GAUSS_TENSOR_TRIALS_GEARS_IDX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_RING_PRODUCT; NORM_CPRODUCT; o_DEF]);;

let BEAL_GAUSS_TRIAL_ARCH_BATCH = prove
 (`!(k:K ring) (ka:A ring) nu X (J:Q->bool) (tt:beal_gtrial) i R r (n:num) s
    rho M sn eps.
        field ka /\ beal_gauss_trial ka nu X tt /\
        FINITE X /\ ~(X = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        s SUBSET ixpow X n /\ FINITE J /\
        beal_gauss_trial_arch k ka nu J tt i rho M sn /\
        &0 < eps /\ beal_gauss_trial_typical X n s eps
        ==> beal_gauss_sign_arch k ka nu
              (beal_cone_fam_idx (beal_gauss_trial_batch_tape ka nu tt R r n))
              J i
              (beal_cone_fam_total (poly_ring ka nu) s
                 (beal_gauss_trial_batch_tape ka nu tt R r n))
              rho
              (\sg. &n * ((&1 + eps) * M sg + beal_gauss_trial_dim tt))
              sn`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_sign_arch] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_CARRIER) THEN
  UNDISCH_TAC
   `beal_gauss_trial_arch (k:K ring) (ka:A ring) nu (J:Q->bool) tt i rho M sn` THEN
  REWRITE_TAC[beal_gauss_trial_arch] THEN
  DISCH_THEN(MP_TAC o SPECL [`sg:A->complex`; `z:idx->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:Q->idx->real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `m = (M:(K->complex)->real)
                    (RESTRICTION (ring_carrier (k:K ring))
                                 (\x. (sg:A->complex) (i x)))` THEN
  REWRITE_TAC[BEAL_GAUSS_SIGNED_COMPLEX] THEN
  TRANS_TAC REAL_LE_TRANS
   `product (J:Q->bool)
      (\j. exp (&n * beal_gauss_trial_dim (tt:beal_gtrial) +
                &n * (&1 + eps) * (sum X ((b:Q->idx->real) j) / &(CARD X))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN
    ASM_REWRITE_TAC[BEAL_GAUSS_ANORM_NONNEG] THEN
    X_GEN_TAC `j:Q` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_GAUSS_TRIAL_BATCH_BOUND THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_GAUSS_BATCH_ARCH_GEARS_NORM] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`j:Q`; `x:idx`;
      `\s:idx. ixapp (beal_gauss_trial_s (tt:beal_gtrial)) kk s`]) THEN
    ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; BEAL_GAUSS_TRIAL_FIN_S;
      BEAL_GAUSS_TENSOR_TRIALS_GEARS_IDX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_EXP_SUM; REAL_EXP_MONO_LE; SUM_ADD; SUM_CONST;
               SUM_LMUL] THEN
  SUBGOAL_THEN
   `sum (J:Q->bool) (\j. sum X ((b:Q->idx->real) j) / &(CARD (X:idx->bool))) <=
    &(CARD J) * m`
  MP_TAC THENL
   [ASM_CASES_TAC `J:Q->bool = {}` THENL
     [ASM_REWRITE_TAC[SUM_CLAUSES; CARD_CLAUSES; REAL_MUL_LZERO; REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &(CARD (J:Q->bool))` ASSUME_TAC THENL
     [ASM_SMT_TAC[CARD_EQ_0];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `m:real` (concl th) && is_binary "real_le" (concl th))) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; ETA_AX; REAL_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &n * (&1 + eps)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

type_invention_error := false;;
