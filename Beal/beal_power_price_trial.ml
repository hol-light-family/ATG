(* ========================================================================= *)
(* The Gauss trial of a rig of power sensors: its variables are the signal   *)
(* variables (one for every coefficient function) and the marker variables   *)
(* (one for every sensor and every power below the number of assignments),   *)
(* and its tensors at sensor s are the marked powers of the signal.          *)
(*                                                                           *)
(*   beal_pp_var X S iota           the variables (a set of idx)             *)
(*   beal_pp_sig z s i              the signal variables of z                *)
(*   beal_pp_mark kc z s k          the marker variable, replaced by 1 at    *)
(*                                  k = 0                                    *)
(*   beal_pp_extend w f             the two sets of weights combined         *)
(*   beal_pp_vars X S iota a w      the signal variables of the arena a with *)
(*                                  the weights w                            *)
(*   beal_pp_rig_trial ka S iota R  the trial of the rig R                   *)
(*   BEAL_PP_RIG_TRIAL              it is a trial                            *)
(*   BEAL_PP_RIG_TRIAL_DIM          its dimension                            *)
(*   BEAL_PP_RIG_TRIAL_SCALE        the trial of the dilated rig             *)
(*   BEAL_PP_RIG_TRIAL_EVAL, _TRIAL_EVAL_GAUSS                               *)
(*                                  the values of its coefficients           *)
(*   BEAL_PP_SMUL_EXTEND            multiples of the combined weights        *)
(*   BEAL_PP_AV_VARS, BEAL_PP_RIG_AV_MARK                                    *)
(*                                  the absolute values of the signal and    *)
(*                                  the marker variables of a generic arena  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The variables are the set of codes beal_pp_var X S iota =               *)
(*   ixsum (ixsigma S iota) (ixprod S (ixnums (CARD X)))                     *)
(*   (Tensor/tr_basic.ml): the variables of a trial must be a set of idx     *)
(*   (Beal/beal_gauss_trial.ml). The signal variable of (s,i) is             *)
(*   ixinl (ixpair s i); the marker variable of (s,k) is                     *)
(*   ixinr (ixpair s (Ixn k)) with k:num, k < CARD X (BEAL_PP_IN_VAR).       *)
(*   The power k is a natural number k with k < CARD X in the arguments of   *)
(*   beal_pp_mark and in the statements; as an index of the trial (whose     *)
(*   index sets are sets of idx) it is the code Ixn k, an element of         *)
(*   ixnums (CARD X).                                                        *)
(* - Functions on the variables are functions on idx (only applied).         *)
(*   beal_pp_sig z s i = z (ixinl (ixpair s i)); beal_pp_mark takes the      *)
(*   ring kc:C ring of the values, for its 1 (a polynomial ring, the arena   *)
(*   field or complex_ring); beal_pp_extend w f = ixcase .. does not need    *)
(*   X. The weights are w:idx->idx->real, the penalties f:idx->num->real,    *)
(*   the zero penalties \s n. &0, and the multiple of u by g is              *)
(*   \j. g * u j as in Beal/beal_gauss_valid.ml.                             *)
(* - beal_pp_vars X S iota a w is beal_pp_sig of the generic variables       *)
(*   beal_gauss_arena_x (beal_pp_var X S iota) a                             *)
(*   (beal_pp_extend w (\s n. &0)); it needs the set of the variables (the   *)
(*   labels beal_gauss_arena_num are chosen for it).                         *)
(* - beal_pp_rig_trial is the tuple of Beal/beal_gauss_trial.ml with S = S,  *)
(*   idx s = ixnums (CARD X), site s = beal_cone_up (top s) and              *)
(*   coeff s (Ixn k) x = mark s k * (signal s x) ^ k in                      *)
(*   poly_ring ka (beal_pp_var X S iota), where mark and signal are          *)
(*   beal_pp_mark and beal_pp_rig_signal with the variables poly_var ka and  *)
(*   the constants poly_const ka. It takes the field ka (for the polynomial  *)
(*   operations) and S, iota; X is the carrier of the rig. Its validity is   *)
(*   BEAL_PP_RIG_TRIAL (it needs field ka, X finite and nonempty, S and the  *)
(*   iota s finite).                                                         *)
(* - The evaluation of polynomials at z along sg is                          *)
(*   poly_extend (ka,kb) sg z; the evaluation in an arena is                 *)
(*   beal_gauss_arena_eval ka kb nu a w with nu = beal_pp_var X S iota.      *)
(* - BEAL_PP_SMUL_EXTEND is an equation of functions on idx (true at all     *)
(*   codes).                                                                 *)
(* - BEAL_PP_RIG_TRIAL_SCALE is an equation of tuples without hypothesis.    *)
(* - BEAL_PP_RIG_TRIAL_EVAL: the typing of z on the variables is explicit.   *)
(* - BEAL_PP_AV_VARS, BEAL_PP_RIG_AV_MARK hold for all s, i, k (no           *)
(*   membership is needed); the second has the price model p (for the        *)
(*   absolute value of 1).                                                   *)
(* Lemmas: BEAL_PP_IN_VAR, BEAL_PP_VAR_FINITE (the codes of the variables;   *)
(* they are finite), BEAL_PP_EXTEND (the two cases of beal_pp_extend),       *)
(* BEAL_PP_SIG_VARS (the signal variables do not depend on the penalties;    *)
(* used by BEAL_PP_RIG_TRIAL_EVAL_GAUSS), BEAL_PP_RIG_TRIAL_CLAUSES (the     *)
(* components of the trial).                                                 *)
(* Inputs: Beal/beal_power_price_power_sensors.ml, Beal/beal_gauss_trial.ml  *)
(* (trials; through it Beal/beal_gauss_system.ml: arenas;                    *)
(* Beal/beal_gauss_integral.ml: beal_gauss_int_poly).                        *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_power_price_power_sensors.ml";;
needs "Beal/beal_gauss_trial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The variables.                                                            *)
(* ------------------------------------------------------------------------- *)

let beal_pp_var = new_definition
 `beal_pp_var (X:idx->bool) (S:idx->bool) (iota:idx->idx->bool) =
    ixsum (ixsigma S iota) (ixprod S (ixnums (CARD X)))`;;

(* The codes of the variables *)
let BEAL_PP_IN_VAR = prove
 (`(!X S iota s i.
        ixinl (ixpair s i) IN beal_pp_var X S iota <=> s IN S /\ i IN iota s) /\
   (!X S iota s (k:num).
        ixinr (ixpair s (Ixn k)) IN beal_pp_var X S iota <=>
        s IN S /\ k < CARD X)`,
  ASM_SMT_TAC[beal_pp_var; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA;
    TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IN_IXNUMS]);;

(* The variables are finite *)
let BEAL_PP_VAR_FINITE = prove
 (`!X S iota.
        FINITE S /\ (!s. s IN S ==> FINITE (iota s))
        ==> FINITE (beal_pp_var X S iota)`,
  ASM_SMT_TAC[beal_pp_var; TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS]);;

(* The signal variables of z *)
let beal_pp_sig = new_definition
 `beal_pp_sig (z:idx->C) (s:idx) (i:idx) = z (ixinl (ixpair s i))`;;

(* The marker variable, replaced by 1 at index zero *)
let beal_pp_mark = new_definition
 `beal_pp_mark (kc:C ring) (z:idx->C) (s:idx) (k:num) =
    if k = 0 then ring_1 kc else z (ixinr (ixpair s (Ixn k)))`;;

(* Combine the two sets of weights *)
let beal_pp_extend = new_definition
 `beal_pp_extend (w:idx->idx->real) (f:idx->num->real) =
    ixcase (\p. w (ixfst p) (ixsnd p))
           (\p. f (ixfst p) (@n. ixsnd p = Ixn n))`;;

(* The two cases of beal_pp_extend *)
let BEAL_PP_EXTEND = prove
 (`(!w f s i. beal_pp_extend w f (ixinl (ixpair s i)) = w s i) /\
   (!w f s (k:num). beal_pp_extend w f (ixinr (ixpair s (Ixn k))) = f s k)`,
  REWRITE_TAC[beal_pp_extend; TR_BASIC_IXCASE; TR_BASIC_IXPAIR;
              TR_BASIC_IDX_INJ] THEN
  ASM_SMT_TAC[]);;

let BEAL_PP_SMUL_EXTEND = prove
 (`!w g. (\j. g * beal_pp_extend w (\s (n:num). &0) j) =
         beal_pp_extend (\s i. g * w s i) (\s (n:num). &0)`,
  REWRITE_TAC[FUN_EQ_THM; beal_pp_extend; ixcase] THEN ASM_SMT_TAC[]);;

let beal_pp_vars = new_definition
 `beal_pp_vars (X:idx->bool) (S:idx->bool) (iota:idx->idx->bool)
               (a:beal_arena) (w:idx->idx->real) =
    beal_pp_sig (beal_gauss_arena_x (beal_pp_var X S iota) a
                   (beal_pp_extend w (\s (n:num). &0)))`;;

(* The signal variables do not depend on the penalties *)
let BEAL_PP_SIG_VARS = prove
 (`!X S iota (a:beal_arena) w f.
        beal_pp_sig (beal_gauss_arena_x (beal_pp_var X S iota) a
                       (beal_pp_extend w f)) =
        beal_pp_vars X S iota a w`,
  REWRITE_TAC[FUN_EQ_THM; beal_pp_vars; beal_pp_sig; beal_gauss_arena_x;
              BEAL_PP_EXTEND]);;

let BEAL_PP_AV_VARS = prove
 (`!X S iota (a:beal_arena) (p:beal_pmb) w s i.
        beal_gauss_arena_generic a p
        ==> beal_cone_pm_av p (beal_pp_vars X S iota a w s i) =
            exp(--(w s i))`,
  SIMP_TAC[beal_pp_vars; beal_pp_sig; BEAL_GAUSS_ARENA_GENERIC_AV_X;
           BEAL_PP_EXTEND]);;

(* ------------------------------------------------------------------------- *)
(* The trial of a rig.                                                       *)
(* ------------------------------------------------------------------------- *)

let beal_pp_rig_trial = new_definition
 `beal_pp_rig_trial (ka:A ring) (S:idx->bool) (iota:idx->idx->bool)
                    (R:beal_prig) =
    (beal_pp_rig_env R,
     beal_pp_rig_tap R,
     S,
     (\s:idx. ixnums (CARD (beal_pp_rig_carrier R))),
     (\s. beal_cone_up (beal_pp_rig_top R s)),
     (\s k x.
        ring_mul (poly_ring ka (beal_pp_var (beal_pp_rig_carrier R) S iota))
          (beal_pp_mark
             (poly_ring ka (beal_pp_var (beal_pp_rig_carrier R) S iota))
             (poly_var ka) s (@n. k = Ixn n))
          (ring_pow (poly_ring ka (beal_pp_var (beal_pp_rig_carrier R) S iota))
             (beal_pp_rig_signal
                (poly_ring ka (beal_pp_var (beal_pp_rig_carrier R) S iota))
                iota R (poly_const ka) (beal_pp_sig (poly_var ka)) s x)
             (@n. k = Ixn n))))`;;

(* The components of the trial *)
let BEAL_PP_RIG_TRIAL_CLAUSES = prove
 (`(!(ka:A ring) S iota (R:beal_prig).
        beal_gauss_trial_env (beal_pp_rig_trial ka S iota R) =
        beal_pp_rig_env R) /\
   (!(ka:A ring) S iota (R:beal_prig).
        beal_gauss_trial_tap (beal_pp_rig_trial ka S iota R) =
        beal_pp_rig_tap R) /\
   (!(ka:A ring) S iota (R:beal_prig).
        beal_gauss_trial_s (beal_pp_rig_trial ka S iota R) = S) /\
   (!(ka:A ring) S iota (R:beal_prig) s.
        beal_gauss_trial_idx (beal_pp_rig_trial ka S iota R) s =
        ixnums (CARD (beal_pp_rig_carrier R))) /\
   (!(ka:A ring) S iota (R:beal_prig) s.
        beal_gauss_trial_site (beal_pp_rig_trial ka S iota R) s =
        beal_cone_up (beal_pp_rig_top R s)) /\
   (!(ka:A ring) S iota (R:beal_prig) s (k:num) x.
        beal_gauss_trial_coeff (beal_pp_rig_trial ka S iota R) s (Ixn k) x =
        ring_mul (poly_ring ka (beal_pp_var (beal_pp_rig_carrier R) S iota))
          (beal_pp_mark
             (poly_ring ka (beal_pp_var (beal_pp_rig_carrier R) S iota))
             (poly_var ka) s k)
          (ring_pow (poly_ring ka (beal_pp_var (beal_pp_rig_carrier R) S iota))
             (beal_pp_rig_signal
                (poly_ring ka (beal_pp_var (beal_pp_rig_carrier R) S iota))
                iota R (poly_const ka) (beal_pp_sig (poly_var ka)) s x)
             k)) /\
   (!(ka:A ring) S iota (R:beal_prig).
        beal_gauss_trial_carrier (beal_pp_rig_trial ka S iota R) =
        beal_pp_rig_carrier R)`,
  REWRITE_TAC[beal_pp_rig_trial; beal_gauss_trial_env; beal_gauss_trial_tap;
              beal_gauss_trial_s; beal_gauss_trial_idx;
              beal_gauss_trial_site; beal_gauss_trial_coeff;
              beal_gauss_trial_carrier; beal_pp_rig_carrier] THEN
  ASM_SMT_TAC[]);;

(* The trial of a rig is a trial in the variables beal_pp_var X S iota on X *)
let BEAL_PP_RIG_TRIAL = prove
 (`!(ka:A ring) X S iota (R:beal_prig).
        field ka /\ beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!s. s IN S ==> FINITE (iota s))
        ==> beal_gauss_trial ka (beal_pp_var X S iota) X
                             (beal_pp_rig_trial ka S iota R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PP_RIG_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pp_rig]) THEN
  ABBREV_TAC `nu = beal_pp_var X S iota` THEN
  ABBREV_TAC `pr = poly_ring (ka:A ring) (nu:idx->bool)` THEN
  SUBGOAL_THEN
   `!s (k:num) x.
        s IN S /\ k < CARD (X:idx->bool) /\ x IN X
        ==> beal_gauss_trial_coeff (beal_pp_rig_trial ka S iota (R:beal_prig))
                                   s (Ixn k) x IN
            beal_gauss_int_poly ka nu`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_PP_RIG_TRIAL_CLAUSES] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SMT_TAC[beal_pp_mark; IN_SUBRING_1;
      BEAL_GAUSS_INT_POLY_X; BEAL_PP_IN_VAR; IN_SUBRING_POW; beal_pp_rig_signal;
      IN_SUBRING_SUM; beal_pp_sig; IN_SUBRING_MUL; BEAL_GAUSS_INT_POLY_C;
        BEAL_GAUSS_INT_POLY_SUBRING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_gauss_trial; BEAL_PP_RIG_TRIAL_CLAUSES;
    TR_BASIC_FINITE_IXNUMS] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_view_has];
    X_GEN_TAC `s:idx` THEN DISCH_TAC THEN EXISTS_TAC `Ixn 0` THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; CARD_EQ_0;
      BEAL_PP_RIG_TRIAL_CLAUSES; beal_pp_mark;
      ring_pow; RING_MUL_LID; RING_1; POLY_RING];
    ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]]);;

let BEAL_PP_RIG_TRIAL_DIM = prove
 (`!(ka:A ring) X S iota (R:beal_prig).
        beal_pp_rig ka X S iota R /\ FINITE X /\ ~(X = {}) /\ FINITE S
        ==> beal_gauss_trial_dim (beal_pp_rig_trial ka S iota R) =
            (&1 + &(CARD S)) * lib_rlog (&(CARD X))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_gauss_trial_dim; BEAL_PP_RIG_TRIAL_CLAUSES] THEN
  ASM_SMT_TAC[BEAL_PP_RIG_CARRIER; TR_BASIC_CARD_IXNUMS; SUM_CONST]);;

(* The trial of the dilated rig (an equation of tuples) *)
let BEAL_PP_RIG_TRIAL_SCALE = prove
 (`!(ka:A ring) S iota (R:beal_prig) g.
        beal_pp_rig_trial ka S iota (beal_pp_rig_scale R g) =
        beal_gauss_trial_scale (beal_pp_rig_trial ka S iota R) g`,
  ASM_SIMP_TAC[beal_gauss_trial_scale; beal_pp_rig_trial; beal_gauss_trial_env;
    beal_gauss_trial_tap; beal_gauss_trial_s; beal_gauss_trial_idx;
    beal_gauss_trial_site; beal_gauss_trial_coeff; BEAL_PP_RIG_SCALE_CLAUSES;
    beal_pp_rig_signal; BEAL_CONE_UP_MUL]);;

let BEAL_PP_RIG_TRIAL_EVAL = prove
 (`!(ka:A ring) (kb:B ring) X S iota (R:beal_prig) sg z s (k:num) x.
        field ka /\ field kb /\ beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!t. t IN S ==> FINITE (iota t)) /\
        ring_homomorphism (ka,kb) sg /\
        (!j. j IN beal_pp_var X S iota ==> z j IN ring_carrier kb) /\
        s IN S /\ k < CARD X /\ x IN X
        ==> poly_extend (ka,kb) sg z
              (beal_gauss_trial_coeff (beal_pp_rig_trial ka S iota R)
                                      s (Ixn k) x) =
            ring_mul kb (beal_pp_mark kb z s k)
              (ring_pow kb
                 (beal_pp_rig_signal kb iota R sg (beal_pp_sig z) s x) k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PP_RIG_CARRIER) THEN
  ASM_REWRITE_TAC[BEAL_PP_RIG_TRIAL_CLAUSES] THEN
  ABBREV_TAC `nu = beal_pp_var X S iota` THEN
  ABBREV_TAC `pr = poly_ring (ka:A ring) (nu:idx->bool)` THEN
  ABBREV_TAC `ff = poly_extend (ka:A ring,kb:B ring) sg (z:idx->B)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (pr:((idx->num)->A)ring,kb:B ring) ff`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN iota (s:idx)
         ==> poly_var (ka:A ring) (ixinl (ixpair s i)) IN ring_carrier pr /\
             ff (poly_var ka (ixinl (ixpair s i))) =
             (z:idx->B) (ixinl (ixpair s i))) /\
    (~(k = 0)
     ==> poly_var ka (ixinr (ixpair s (Ixn k))) IN ring_carrier pr /\
         ff (poly_var ka (ixinr (ixpair s (Ixn k)))) =
         z (ixinr (ixpair s (Ixn k))))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["pr"; "ff"] THEN ASM_SMT_TAC[POLY_VAR; BEAL_PP_IN_VAR;
     POLY_EXTEND_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ff (beal_pp_rig_signal pr iota (R:beal_prig) (poly_const (ka:A ring))
          (beal_pp_sig (poly_var ka)) s x) =
    beal_pp_rig_signal (kb:B ring) iota R sg (beal_pp_sig z) s x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ka:A ring`; `pr:((idx->num)->A)ring`; `kb:B ring`; `X:idx->bool`;
      `S:idx->bool`; `iota:idx->idx->bool`; `R:beal_prig`;
      `poly_const (ka:A ring):A->(idx->num)->A`;
      `beal_pp_sig (poly_var (ka:A ring)):idx->idx->(idx->num)->A`;
      `s:idx`; `x:idx`; `ff:((idx->num)->A)->B`] BEAL_PP_RIG_MAP_SIGNAL) THEN
    ASM_SIMP_TAC[beal_pp_sig] THEN ANTS_TAC THENL
     [EXPAND_TAC "pr" THEN REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[beal_pp_rig_signal; beal_pp_sig] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN BINOP_TAC THENL
     [ASM_SIMP_TAC[];
      EXPAND_TAC "ff" THEN ASM_SMT_TAC[POLY_EXTEND_CONST; BEAL_PP_RIG_COEFF]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_POW; BEAL_PP_RIG_SIGNAL;
    RING_HOMOMORPHISM_POW; beal_pp_mark; RING_1; RING_HOMOMORPHISM_1]);;

(* Proved from BEAL_PP_RIG_TRIAL_EVAL *)
let BEAL_PP_RIG_TRIAL_EVAL_GAUSS = prove
 (`!(ka:A ring) (kb:B ring) X S iota (R:beal_prig) (a:beal_arena) w f s
    (k:num) x.
        beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!t. t IN S ==> FINITE (iota t)) /\
        beal_gauss_arena ka kb a /\
        s IN S /\ k < CARD X /\ x IN X
        ==> beal_gauss_arena_eval ka kb (beal_pp_var X S iota) a
              (beal_pp_extend w f)
              (beal_gauss_trial_coeff (beal_pp_rig_trial ka S iota R)
                                      s (Ixn k) x) =
            ring_mul kb
              (beal_pp_mark kb
                 (beal_gauss_arena_x (beal_pp_var X S iota) a
                                     (beal_pp_extend w f)) s k)
              (ring_pow kb
                 (beal_pp_rig_signal kb iota R (beal_gauss_arena_emb a)
                    (beal_pp_vars X S iota a w) s x) k)`,
  ASM_SIMP_TAC[beal_gauss_arena_eval; BEAL_PP_SIG_VARS; BEAL_PP_RIG_TRIAL_EVAL;
    beal_gauss_arena; beal_gauss_arena_x]);;

let BEAL_PP_RIG_AV_MARK = prove
 (`!X S iota (a:beal_arena) (p:beal_pmb) w f s (k:num).
        beal_cone_price_model p /\ beal_gauss_arena_generic a p /\
        f s 0 = &0
        ==> beal_cone_pm_av p
              (beal_pp_mark (beal_cone_pm_ring p)
                 (beal_gauss_arena_x (beal_pp_var X S iota) a
                                     (beal_pp_extend w f)) s k) =
            exp(--(f s k))`,
  ASM_SMT_TAC[beal_pp_mark; REAL_EXP_0; ABSOLUTE_VALUE_1;
    BEAL_CONE_PM_ULTRA; BEAL_CONE_PM_FIELD; field; nonarchimedean_absolute_value;
    BEAL_GAUSS_ARENA_GENERIC_AV_X; BEAL_PP_EXTEND]);;

type_invention_error := false;;
