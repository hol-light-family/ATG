(* ========================================================================= *)
(* The archimedean bound of the trial of a rig on a torus: the mean square   *)
(* condition beal_pp_rig_rms on the coefficients of a rig, the penalty       *)
(* weights of the marker variables (beal_pp_charges), the weights of the     *)
(* initial rig (beal_pp_wt, beal_pp_shift), and the existence of admissible  *)
(* torus bounds for the product formula step (BEAL_PP_ARCH_EXISTS), by       *)
(* averaging over all sign changes of the variables.                         *)
(*                                                                           *)
(*   beal_pp_rig_rms k ka S iota R e rho  the mean square condition          *)
(*   beal_pp_charges m alpha b eps s k    weights of the marker variables    *)
(*   beal_pp_signed z d j                 z j, the sign changed where d j    *)
(*   beal_pp_radius rho m alpha b         the exponents of the radii of the  *)
(*                                        torus                              *)
(*   beal_pp_wt Q b s i                   weights in the initial rig         *)
(*   beal_pp_shift Q kappa alpha rho s i  the weight numerators shifted with *)
(*                                        the torus radii                    *)
(*   BEAL_PP_SIGN_ENERGY                  the mean over all sign changes of  *)
(*                                        the square of a signed sum         *)
(*   BEAL_PP_CHARGES_ZERO                 the charge at k = 0                *)
(*   BEAL_PP_ENTRY, _ENERGY, _AVERAGE     the bounds for one embedding sg    *)
(*                                        and a point z of the torus         *)
(*   BEAL_PP_ARCH_EXISTS                  the admissible torus bounds        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Rigs, variables, trials: Beal/beal_power_price_power_sensors.ml and     *)
(*   Beal/beal_power_price_trial.ml. The number field is k:K ring, its map   *)
(*   into the field of the rig is e:K->A with ring_homomorphism (k,ka) e,    *)
(*   and an embedding of that field is sg with                               *)
(*   ring_homomorphism (ka,complex_ring) sg.                                 *)
(* - Functions of the embeddings of k (rho, the bound bd of                  *)
(*   beal_pp_rig_rms, M) are functions on K->complex whose values at the     *)
(*   elements of complex_embeddings k matter; the embedding of k under sg is *)
(*   RESTRICTION (ring_carrier k) (\x. sg (e x)) (as for                     *)
(*   beal_gauss_trial_arch in Beal/beal_gauss_trial.ml). So rho has the type *)
(*   (K->complex)->idx->idx->real.                                           *)
(* - A mean is the sum divided by the cardinal: over X (the carrier of the   *)
(*   rig), over complex_embeddings k, and over the sign functions, which     *)
(*   are the subsets d of the set of variables:                              *)
(*   {d | d SUBSET beal_pp_var X S iota} (a finite set of 2^CARD elements    *)
(*   when the variables are finite); d j is the application of the set d.    *)
(*   In BEAL_PP_ARCH_EXISTS the sign copies of beal_gauss_trial_arch are     *)
(*   indexed by this set, with the signs \d. d.                              *)
(* - The norm of a complex number is norm; sums of complex numbers are vsum. *)
(* - In the statement of BEAL_PP_ARCH_EXISTS the radius is written out, so   *)
(*   that it has literally the form                                          *)
(*   (w1 sg j - w j + q * (w2 sg j - w j)) / t of the hypothesis of          *)
(*   BEAL_GAUSS_SYSTEM_VALID_PF (Beal/beal_gauss_valid.ml).                  *)
(* - BEAL_PP_SIGN_ENERGY: the index sets are nu:V->bool and J:I->bool, with  *)
(*   v mapping J into nu, injective on J.                                    *)
(* - The hypothesis on the norms of z (BEAL_PP_ENTRY, _ENERGY, _AVERAGE) is  *)
(*   for the variables j IN beal_pp_var X S iota.                            *)
(* - The typing is explicit in BEAL_PP_ENTRY, _ENERGY, _AVERAGE and          *)
(*   BEAL_PP_ARCH_EXISTS (field ka, the rig, the finiteness of S, of the     *)
(*   iota s and of X, X nonempty, the homomorphisms).                        *)
(* Lemmas: BEAL_PP_SIGN_FLIP, BEAL_PP_SIGN_ENERGY_IN (BEAL_PP_SIGN_ENERGY    *)
(* with membership, without the division), BEAL_PP_AVG_SWAP,                 *)
(* BEAL_PP_AVG_SUM (exchange of finite means), BEAL_PP_VAR_CASES (the two    *)
(* kinds of variables), BEAL_PP_RADIUS_EQ (the radius of                     *)
(* BEAL_PP_ARCH_EXISTS is beal_pp_radius on the variables).                  *)
(* Proofs: BEAL_PP_SIGN_ENERGY_IN by induction on the index set (the cross   *)
(* terms vanish under the flip of one sign).                                 *)
(* Inputs: Beal/beal_power_price_trial.ml (through it: rigs, trials,         *)
(* beal_gauss_trial_arch), Beal/beal_power_price_penalty.ml (beal_pp_pen,    *)
(* BEAL_PP_POW_LE); complex_embeddings (ANT/complex_embeddings.ml) through   *)
(* the prelude.                                                              *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_power_price_trial.ml";;
needs "Beal/beal_power_price_penalty.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Lemmas for BEAL_PP_SIGN_ENERGY: a function on the subsets of nu that      *)
(* changes sign when the element a is flipped has sum 0; the sum of the      *)
(* squares of the signed sums, by induction on the index set                 *)
let BEAL_PP_SIGN_FLIP = prove
 (`!(nu:V->bool) a g.
        FINITE nu /\ a IN nu /\
        (!d. d SUBSET nu
             ==> g (if a IN d then d DELETE a else a INSERT d) = --(g d))
        ==> sum {d | d SUBSET nu} g = &0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `ph = \d:V->bool. if a IN d then d DELETE a else a INSERT d` THEN
  SUBGOAL_THEN `!d:V->bool. ph (ph d:V->bool) = d` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d:V->bool. d SUBSET nu ==> ph d SUBSET nu` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:(V->bool)->real`; `ph:(V->bool)->(V->bool)`;
    `{d:V->bool | d SUBSET nu}`] SUM_INJECTION) THEN
  ASM_SIMP_TAC[FINITE_POWERSET; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {d:V->bool | d SUBSET nu} (g o (ph:(V->bool)->(V->bool))) =
    sum {d | d SUBSET nu} (\d. --(g d))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    EXPAND_TAC "ph" THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SUM_NEG] THEN REAL_ARITH_TAC]);;

let BEAL_PP_SIGN_ENERGY_IN = prove
 (`!(nu:V->bool) (v:I->V) (z:I->complex) (J:I->bool).
        FINITE nu /\ FINITE J /\
        (!i. i IN J ==> v i IN nu) /\
        (!i j. i IN J /\ j IN J /\ v i = v j ==> i = j)
        ==> sum {d | d SUBSET nu}
                (\d. norm(vsum J (\i. if v i IN d then --(z i) else z i))
                     pow 2) =
            &(CARD {d:V->bool | d SUBSET nu}) * sum J (\i. norm(z i) pow 2)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `FINITE (nu:V->bool)` THEN ASM_REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; SUM_CLAUSES; NORM_0; REAL_MUL_RZERO] THEN
    ASM_SMT_TAC[SUM_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j0:I`; `J:I->bool`] THEN STRIP_TAC THEN
  DISCH_TAC THEN DISCH_THEN(fun vinj ->
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[vinj; IN_INSERT]; DISCH_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; SUM_CLAUSES] THEN
  REWRITE_TAC[NORM_POW_2; DOT_LADD; DOT_RADD] THEN
  REWRITE_TAC[GSYM NORM_POW_2] THEN
  SUBGOAL_THEN
   `sum {d:V->bool | d SUBSET nu}
        (\d. (if v (j0:I) IN d then --(z j0) else z j0:complex) dot
             vsum J (\i. if v i IN d then --(z i) else z i)) = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PP_SIGN_FLIP THEN EXISTS_TAC `(v:I->V) j0` THEN
    ASM_SIMP_TAC[IN_INSERT] THEN
    X_GEN_TAC `d:V->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `vsum J (\i:I. if v i IN (if v j0 IN d then d DELETE (v j0:V)
                              else v j0 INSERT d)
                    then --(z i) else z i:complex) =
      vsum J (\i. if v i IN d then --(z i) else z i)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `~((v:I->V) i = v j0)` ASSUME_TAC THENL
       [ASM_SMT_TAC[vinj]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(v:I->V) j0 IN d` THEN
    ASM_REWRITE_TAC[IN_DELETE; IN_INSERT; DOT_LNEG; REAL_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:V->bool.
      (norm (if v (j0:I) IN x then --z j0 else z j0:complex) pow 2 +
       (if v j0 IN x then --z j0 else z j0) dot
       vsum J (\i. if v i IN x then --z i else z i)) +
      vsum J (\i. if v i IN x then --z i else z i) dot
      (if v j0 IN x then --z j0 else z j0) +
      norm (vsum J (\i. if v i IN x then --z i else z i)) pow 2) =
    (\x. (norm(z j0) pow 2 +
          norm (vsum J (\i. if v i IN x then --z i else z i)) pow 2) +
         &2 * (if v j0 IN x then --z j0 else z j0) dot
              vsum J (\i. if v i IN x then --z i else z i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[NORM_NEG; DOT_SYM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; FINITE_POWERSET; SUM_CONST; SUM_LMUL; REAL_ADD_LDISTRIB;
    REAL_MUL_RZERO; REAL_ADD_RID]));;

(* The mean over all sign changes of the square of a signed sum is the sum   *)
(* of the squares                                                            *)
let BEAL_PP_SIGN_ENERGY = prove
 (`!(nu:V->bool) (J:I->bool) v (z:I->complex).
        FINITE nu /\ FINITE J /\
        (!i. i IN J ==> v i IN nu) /\
        (!i j. i IN J /\ j IN J /\ v i = v j ==> i = j)
        ==> sum {d | d SUBSET nu}
                (\d. norm(vsum J (\i. if d (v i) then --(z i) else z i))
                     pow 2) /
            &(CARD {d:V->bool | d SUBSET nu}) =
            sum J (\i. norm(z i) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PP_SIGN_ENERGY_IN) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CARD_POWERSET] THEN
  MATCH_MP_TAC(REAL_FIELD `~(c = &0) ==> (c * s) / c = s`) THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; EXP_EQ_0] THEN ARITH_TAC);;

(* Mean square bounds for the coefficients of a rig, weighted by the torus   *)
(* radii rho, with mean at most 1 over the embeddings                        *)
let beal_pp_rig_rms = new_definition
 `beal_pp_rig_rms (k:K ring) (ka:A ring) (S:idx->bool)
                  (iota:idx->idx->bool) (R:beal_prig) (e:K->A)
                  (rho:(K->complex)->idx->idx->real) <=>
    ?bd:(K->complex)->idx->real.
        (!sg s. ring_homomorphism (ka,complex_ring) sg /\ s IN S
                ==> sum (iota s)
                      (\i. exp(&2 * rho (RESTRICTION (ring_carrier k)
                                           (\x. sg (e x))) s i) *
                           sum (beal_pp_rig_carrier R)
                               (\x. norm(sg (beal_pp_rig_coeff R s i x))
                                    pow 2) /
                           &(CARD (beal_pp_rig_carrier R))) <=
                    bd (RESTRICTION (ring_carrier k) (\x. sg (e x))) s) /\
        (!s. s IN S
             ==> sum (complex_embeddings k) (\sg. bd sg s) /
                 &(CARD (complex_embeddings k)) <= &1)`;;

(* The charges: weights of the marker variables in the initial trial *)
let beal_pp_charges = new_definition
 `beal_pp_charges (m:idx->real) (alpha:real) (b:real) (eps:real)
                  (s:idx) (k:num) =
    eps * beal_pp_pen (m s * exp(-- &2 * alpha)) b k`;;

let BEAL_PP_CHARGES_ZERO = prove
 (`!m alpha b eps s. beal_pp_charges m alpha b eps s 0 = &0`,
  REWRITE_TAC[beal_pp_charges; BEAL_PP_PEN_ZERO; REAL_MUL_RZERO]);;

let beal_pp_signed = new_definition
 `beal_pp_signed (z:idx->complex) (d:idx->bool) (j:idx) =
    if d j then --(z j) else z j`;;

let beal_pp_radius = new_definition
 `beal_pp_radius (rho:idx->idx->real) (m:idx->real) (alpha:real) (b:real) =
    beal_pp_extend (\s i. alpha + rho s i) (beal_pp_charges m alpha b (--b))`;;

(* ------------------------------------------------------------------------- *)
(* One embedding sg and a point z of the torus.                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_PP_ENTRY = prove
 (`!(ka:A ring) X S iota (R:beal_prig) sg rho m alpha b z d x s (k:num).
        field ka /\ beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!t. t IN S ==> FINITE (iota t)) /\
        ring_homomorphism (ka,complex_ring) sg /\
        (!j. j IN beal_pp_var X S iota
             ==> norm(z j) = exp(beal_pp_radius rho m alpha b j)) /\
        x IN X /\ s IN S /\ k < CARD X /\ &0 < b /\ &0 < m s
        ==> norm(poly_extend (ka,complex_ring) sg (beal_pp_signed z d)
                   (beal_gauss_trial_coeff (beal_pp_rig_trial ka S iota R)
                                           s (Ixn k) x)) <=
            exp(b * (m s * exp(-- &2 * alpha)) / &2 *
                norm(beal_pp_rig_signal complex_ring iota R sg
                       (beal_pp_sig (beal_pp_signed z d)) s x) pow 2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PP_RIG_TRIAL_EVAL; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
    IN_UNIV; COMPLEX_RING_POW; COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
  SUBGOAL_THEN
   `norm(beal_pp_mark complex_ring (beal_pp_signed z d) s k) =
    exp(--b * beal_pp_pen (m s * exp(-- &2 * alpha)) b k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pp_mark] THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX; BEAL_PP_PEN_ZERO;
                      REAL_MUL_RZERO; REAL_EXP_0; REAL_ABS_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm((z:idx->complex) (ixinr (ixpair s (Ixn k)))) =
      exp(--b * beal_pp_pen (m s * exp(-- &2 * alpha)) b k)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[BEAL_PP_IN_VAR; beal_pp_radius; BEAL_PP_EXTEND;
        beal_pp_charges];
      ALL_TAC] THEN
    ASM_SMT_TAC[beal_pp_signed; NORM_NEG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PP_POW_LE; REAL_LT_MUL; REAL_EXP_POS_LT; NORM_POS_LE]);;

let BEAL_PP_ENERGY = prove
 (`!(ka:A ring) X S iota (R:beal_prig) sg rho m alpha b z x s.
        field ka /\ beal_pp_rig ka X S iota R /\
        FINITE S /\ (!t. t IN S ==> FINITE (iota t)) /\
        ring_homomorphism (ka,complex_ring) sg /\
        (!j. j IN beal_pp_var X S iota
             ==> norm(z j) = exp(beal_pp_radius rho m alpha b j)) /\
        x IN X /\ s IN S
        ==> sum {d | d SUBSET beal_pp_var X S iota}
                (\d. norm(beal_pp_rig_signal complex_ring iota R sg
                            (beal_pp_sig (beal_pp_signed z d)) s x) pow 2) /
            &(CARD {d | d SUBSET beal_pp_var X S iota}) =
            exp(&2 * alpha) *
            sum (iota s)
                (\i. exp(&2 * rho s i) *
                     norm(sg (beal_pp_rig_coeff R s i x)) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!d. beal_pp_rig_signal complex_ring iota (R:beal_prig) (sg:A->complex)
          (beal_pp_sig (beal_pp_signed z d)) s x =
        vsum (iota s)
          (\i. if d (ixinl (ixpair s i))
               then --(z (ixinl (ixpair s i)) *
                       sg (beal_pp_rig_coeff R s i x))
               else z (ixinl (ixpair s i)) * sg (beal_pp_rig_coeff R s i x))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[beal_pp_rig_signal; beal_pp_sig; beal_pp_signed; COMPLEX_RING_SUM;
     COMPLEX_RING_CLAUSES; VSUM_EQ; COMPLEX_MUL_LNEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_pp_var X S iota`; `(iota:idx->idx->bool) s`;
    `\i:idx. ixinl (ixpair s i)`;
    `\i:idx. (z:idx->complex) (ixinl (ixpair s i)) *
             (sg:A->complex) (beal_pp_rig_coeff (R:beal_prig) s i x)`]
   BEAL_PP_SIGN_ENERGY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PP_VAR_FINITE; BEAL_PP_IN_VAR] THEN
    REWRITE_TAC[TR_BASIC_IXSUM_INJ; TR_BASIC_IXPAIR] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ixinl (ixpair s i)`) THEN
  ASM_REWRITE_TAC[BEAL_PP_IN_VAR] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_pp_radius; BEAL_PP_EXTEND] THEN
  ASM_SMT_TAC[REAL_EXP_N; REAL_MUL_ASSOC; REAL_EXP_ADD]);;

(* The mean over P of the means over X of c f is c times the mean over X of  *)
(* the means over P of f                                                     *)
let BEAL_PP_AVG_SWAP = prove
 (`!(P:A->bool) (X:B->bool) c (f:A->B->real).
        FINITE P /\ FINITE X
        ==> sum P (\d. sum X (\x. c * f d x) / &(CARD X)) / &(CARD P) =
            c * sum X (\x. sum P (\d. f d x) / &(CARD P)) / &(CARD X)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[real_div; SUM_RMUL; SUM_LMUL] THEN
  MP_TAC(ISPECL [`f:A->B->real`; `P:A->bool`; `X:B->bool`] SUM_SWAP) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_AC]);;

let BEAL_PP_AVERAGE = prove
 (`!(ka:A ring) X S iota (R:beal_prig) sg rho m alpha b z s bd.
        field ka /\ beal_pp_rig ka X S iota R /\
        FINITE X /\ FINITE S /\ (!t. t IN S ==> FINITE (iota t)) /\
        ring_homomorphism (ka,complex_ring) sg /\
        (!j. j IN beal_pp_var X S iota
             ==> norm(z j) = exp(beal_pp_radius rho m alpha b j)) /\
        s IN S /\ &0 < b /\ &0 < m s /\
        sum (iota s)
            (\i. exp(&2 * rho s i) *
                 sum X (\x. norm(sg (beal_pp_rig_coeff R s i x)) pow 2) /
                 &(CARD X)) <= bd
        ==> sum {d | d SUBSET beal_pp_var X S iota}
                (\d. sum X
                       (\x. b * (m s * exp(-- &2 * alpha)) / &2 *
                            norm(beal_pp_rig_signal complex_ring iota R sg
                                   (beal_pp_sig (beal_pp_signed z d)) s x)
                            pow 2) /
                     &(CARD X)) /
            &(CARD {d | d SUBSET beal_pp_var X S iota}) <=
            b * (m s / &2 * bd)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{d | d SUBSET beal_pp_var X S iota}`; `X:idx->bool`;
    `b * (m (s:idx) * exp(-- &2 * alpha)) / &2`;
    `\d x. norm(beal_pp_rig_signal complex_ring iota (R:beal_prig)
                  (sg:A->complex) (beal_pp_sig (beal_pp_signed z d)) s x)
           pow 2`] BEAL_PP_AVG_SWAP) THEN
  ASM_SIMP_TAC[FINITE_POWERSET; BEAL_PP_VAR_FINITE] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `sum X (\x. sum {d | d SUBSET beal_pp_var X S iota}
                 (\d. norm(beal_pp_rig_signal complex_ring iota (R:beal_prig)
                             (sg:A->complex)
                             (beal_pp_sig (beal_pp_signed z d)) s x) pow 2) /
               &(CARD {d | d SUBSET beal_pp_var X S iota})) =
    exp(&2 * alpha) *
    sum (iota s)
        (\i. exp(&2 * rho s i) *
             sum X (\x. norm(sg (beal_pp_rig_coeff R s i x)) pow 2))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum X (\x. exp(&2 * alpha) *
                 sum (iota s)
                   (\i. exp(&2 * rho s i) *
                        norm((sg:A->complex)
                               (beal_pp_rig_coeff (R:beal_prig) s i x))
                        pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_PP_ENERGY THEN
      MAP_EVERY EXISTS_TAC [`ka:A ring`; `m:idx->real`; `b:real`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUM_LMUL] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL
       [`\x i. exp(&2 * rho (s:idx) i) *
               norm((sg:A->complex) (beal_pp_rig_coeff (R:beal_prig) s i x))
               pow 2`;
        `X:idx->bool`; `(iota:idx->idx->bool) s`] SUM_SWAP) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUM_LMUL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "real_le" (concl th))) THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC; SUM_RMUL] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  ABBREV_TAC
   `tt = sum (iota (s:idx))
          (\i. exp (&2 * rho s i) *
               sum X (\x. norm ((sg:A->complex)
                            (beal_pp_rig_coeff (R:beal_prig) s i x)) pow 2))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `b * m (s:idx) * exp (-- &2 * alpha) * inv (&2) * exp (&2 * alpha) * tt *
    inv (&(CARD (X:idx->bool))) =
    b * m s * inv (&2) * tt * inv (&(CARD X))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_NEG_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Weights, and the torus bounds.                                            *)
(* ------------------------------------------------------------------------- *)

(* Weights in the initial rig *)
let beal_pp_wt = new_definition
 `beal_pp_wt (Q:idx->idx->real) (b:real) (s:idx) (i:idx) = Q s i / b`;;

(* How the weight numerators shift with the torus radii *)
let beal_pp_shift = new_definition
 `beal_pp_shift (Q:idx->idx->real) (kappa:real) (alpha:real)
                (rho:idx->idx->real) (s:idx) (i:idx) =
    Q s i + kappa * (alpha + rho s i)`;;

(* Lemmas for BEAL_PP_ARCH_EXISTS: the two kinds of variables, and the       *)
(* radius of its statement (written out in the form of the hypothesis of     *)
(* BEAL_GAUSS_SYSTEM_VALID_PF) is beal_pp_radius                             *)
let BEAL_PP_VAR_CASES = prove
 (`!X S iota j.
        j IN beal_pp_var X S iota <=>
        (?s i. s IN S /\ i IN iota s /\ j = ixinl (ixpair s i)) \/
        (?s (n:num). s IN S /\ n < CARD X /\ j = ixinr (ixpair s (Ixn n)))`,
  ASM_SMT_TAC[beal_pp_var; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXSIGMA;
    TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS]);;

let BEAL_PP_RADIUS_EQ = prove
 (`!X S iota Q kappa alpha rho m b q j.
        &0 < kappa /\ &0 < b /\ &0 <= q /\ j IN beal_pp_var X S iota
        ==> (beal_pp_extend (beal_pp_wt (beal_pp_shift Q kappa alpha rho) b)
                            (\s (n:num). &0) j -
             beal_pp_extend (beal_pp_wt Q b)
                            (beal_pp_charges m alpha b (kappa / (&1 + q))) j +
             q * (beal_pp_extend (beal_pp_wt Q b) (\s (n:num). &0) j -
                  beal_pp_extend (beal_pp_wt Q b)
                    (beal_pp_charges m alpha b (kappa / (&1 + q))) j)) /
            (kappa / b) =
            beal_pp_radius rho m alpha b j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PP_VAR_CASES] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_pp_radius; BEAL_PP_EXTEND; beal_pp_wt; beal_pp_shift;
                  beal_pp_charges] THEN
  MAP_EVERY UNDISCH_TAC [`&0 <= q`; `&0 < b`; `&0 < kappa`] THEN
  CONV_TAC REAL_FIELD);;

(* The mean over P and X of a sum over S is the sum over S of the means *)
let BEAL_PP_AVG_SUM = prove
 (`!(P:A->bool) (X:B->bool) (S:C->bool) (f:A->B->C->real).
        FINITE P /\ FINITE X /\ FINITE S
        ==> sum P (\d. sum X (\x. sum S (\s. f d x s)) / &(CARD X)) /
            &(CARD P) =
            sum S (\s. sum P (\d. sum X (\x. f d x s) / &(CARD X)) /
                       &(CARD P))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div; GSYM SUM_RMUL] THEN
  TRANS_TAC EQ_TRANS
   `sum P (\d:A. sum S (\s:C. sum X (\x:B.
        (f d x s * inv(&(CARD X))) * inv(&(CARD P)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `d:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\(x:B) (s:C). ((f:A->B->C->real) d x s * inv(&(CARD (X:B->bool)))) *
                     inv(&(CARD (P:A->bool)))`;
      `X:B->bool`; `S:C->bool`] SUM_SWAP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`\(d:A) (s:C). sum X (\x:B.
         ((f:A->B->C->real) d x s * inv(&(CARD (X:B->bool)))) *
         inv(&(CARD (P:A->bool))))`;
      `P:A->bool`; `S:C->bool`] SUM_SWAP) THEN
    ASM_REWRITE_TAC[]]);;

(* Admissible torus bounds for the cancellation product formula step *)
let BEAL_PP_ARCH_EXISTS = prove
 (`!(k:K ring) (ka:A ring) X S iota (R:beal_prig) e Q alpha rho m
    kappa b q.
        number_field k /\ field ka /\ ring_homomorphism (k,ka) e /\
        beal_pp_rig ka X S iota R /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        FINITE X /\ ~(X = {}) /\
        beal_pp_rig_rms k ka S iota R e rho /\
        (!s. s IN S ==> &0 < m s) /\ &0 < kappa /\ &0 < b /\ &0 <= q
        ==> ?M. sum (complex_embeddings k) (\sg. M sg) /
                &(CARD (complex_embeddings k)) <=
                b * sum S (\s. m s / &2) /\
                beal_gauss_trial_arch k ka (beal_pp_var X S iota)
                  {d | d SUBSET beal_pp_var X S iota}
                  (beal_pp_rig_trial ka S iota R) e
                  (\sg j.
                     (beal_pp_extend
                        (beal_pp_wt (beal_pp_shift Q kappa alpha (rho sg)) b)
                        (\s (n:num). &0) j -
                      beal_pp_extend (beal_pp_wt Q b)
                        (beal_pp_charges m alpha b (kappa / (&1 + q))) j +
                      q * (beal_pp_extend (beal_pp_wt Q b)
                             (\s (n:num). &0) j -
                           beal_pp_extend (beal_pp_wt Q b)
                             (beal_pp_charges m alpha b (kappa / (&1 + q)))
                             j)) /
                     (kappa / b))
                  M (\d. d)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_pp_rig_rms]) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_PP_RIG_CARRIER) THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:(K->complex)->idx->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "hB") (LABEL_TAC "hmean"))) THEN
  EXISTS_TAC
   `\sg:K->complex. sum (S:idx->bool)
       (\s. b * ((m:idx->real) s / &2 *
                 (bd:(K->complex)->idx->real) sg s))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    MP_TAC(ISPECL
     [`\(sg:K->complex) (s:idx). b * ((m:idx->real) s / &2 *
            (bd:(K->complex)->idx->real) sg s)`;
      `complex_embeddings (k:K ring)`; `S:idx->bool`] SUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[real_div; GSYM SUM_RMUL; GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
    REMOVE_THEN "hmean" (MP_TAC o SPEC `s:idx`) THEN
    ASM_REWRITE_TAC[real_div] THEN DISCH_TAC THEN
    REWRITE_TAC[SUM_RMUL; SUM_LMUL; GSYM REAL_MUL_ASSOC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  REWRITE_TAC[beal_gauss_trial_arch; BEAL_PP_RIG_TRIAL_CLAUSES] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_PP_RIG_CARRIER) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hz0")) THEN
  ABBREV_TAC
   `sg':K->complex =
    RESTRICTION (ring_carrier k) (\x. (sg:A->complex) (e x))` THEN
  SUBGOAL_THEN
   `!j. j IN beal_pp_var X S iota
        ==> norm((z:idx->complex) j) =
            exp(beal_pp_radius ((rho:(K->complex)->idx->idx->real) sg')
                               m alpha b j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PP_RADIUS_EQ];
    REMOVE_THEN "hz0" (K ALL_TAC)] THEN
  EXISTS_TAC
   `\(d:idx->bool) (x:idx).
       sum (S:idx->bool)
         (\s. b * ((m:idx->real) s * exp(-- &2 * alpha)) / &2 *
              norm(beal_pp_rig_signal complex_ring iota (R:beal_prig)
                     (sg:A->complex)
                     (beal_pp_sig (beal_pp_signed (z:idx->complex) d)) s x)
              pow 2)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:idx->bool`; `x:idx`; `kk:idx->idx`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hkk"))) THEN
    SUBGOAL_THEN
     `(\v:idx. if d v then --(z v) else (z:idx->complex) v) =
      beal_pp_signed z d`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; beal_pp_signed]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_EXP_SUM] THEN MATCH_MP_TAC PRODUCT_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    REMOVE_THEN "hkk" (MP_TAC o SPEC `s:idx`) THEN
    ASM_REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_PP_ENTRY THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{d | d SUBSET beal_pp_var X S iota}`; `X:idx->bool`; `S:idx->bool`;
    `\(d:idx->bool) (x:idx) (s:idx).
        b * ((m:idx->real) s * exp(-- &2 * alpha)) / &2 *
        norm(beal_pp_rig_signal complex_ring iota (R:beal_prig)
               (sg:A->complex)
               (beal_pp_sig (beal_pp_signed (z:idx->complex) d)) s x)
        pow 2`] BEAL_PP_AVG_SUM) THEN
  ASM_SIMP_TAC[FINITE_POWERSET; BEAL_PP_VAR_FINITE] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PP_AVERAGE THEN
  MAP_EVERY EXISTS_TAC
   [`ka:A ring`; `(rho:(K->complex)->idx->idx->real) sg'`] THEN
  ASM_SIMP_TAC[] THEN
  REMOVE_THEN "hB" (MP_TAC o SPECL [`sg:A->complex`; `s:idx`]) THEN
  ASM_REWRITE_TAC[]);;

type_invention_error := false;;
