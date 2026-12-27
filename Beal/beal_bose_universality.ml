(* ========================================================================= *)
(* Bose universality. The potential of a local model is the limit of the     *)
(* prices of the seed trials (Gauss trials on the common seed with one       *)
(* generic variable), so it is a quantity of the price alone: it does not    *)
(* change when the price is dilated, and in a valid Gauss system every       *)
(* potential is below the limit of the potentials of the cold laboratories   *)
(* of a zoom, hence equal to it by conservation over the half plane. So      *)
(* the radial Bose measure is the same in all laboratories of a valid        *)
(* Gauss system (BEAL_LM_BOSE_IMPL_UNIVERSALITY: the two laws of Bose        *)
(* universality).                                                            *)
(*                                                                           *)
(*   beal_lm_bose_impl_trial ka si b h      the seed trial                   *)
(*   beal_lm_bose_impl_colder k i S Q v j   the cold laboratory of the zoom  *)
(*                                          at the index j                   *)
(*   beal_lm_bose_impl_limit_pot k i S Q v si h s                            *)
(*                                          the limit of the potentials of   *)
(*                                          the cold laboratories            *)
(*   BEAL_LM_BOSE_IMPL_TRIAL_CLAUSES        the components of the seed trial *)
(*   BEAL_LM_BOSE_IMPL_TRIAL                it is a trial in the variable    *)
(*                                          set {ixunit} on the seed letter  *)
(*   BEAL_LM_BOSE_IMPL_TRIAL_SCALE          scaled by g it is the seed trial *)
(*                                          at g * h                         *)
(*   BEAL_LM_BOSE_IMPL_TRIAL_BOUNDS         its price is at most the         *)
(*                                          potential and at least the       *)
(*                                          potential minus the seed loss    *)
(*   BEAL_LM_BOSE_IMPL_TRIAL_LIMIT          its price tends to the potential *)
(*                                          as b grows                       *)
(*   BEAL_LM_BOSE_IMPL_SCALE_EQ_POT, _SCALE_EQ                               *)
(*                                          the potential at score 1 and the *)
(*                                          measure do not change when the   *)
(*                                          price is dilated                 *)
(*   BEAL_LM_BOSE_IMPL_COLDER, _COLDER_PRICE                                 *)
(*                                          the cold laboratory is a local   *)
(*                                          model; its price                 *)
(*   BEAL_LM_BOSE_IMPL_TENDS_LIMIT_POT      the limit exists                 *)
(*   BEAL_LM_BOSE_IMPL_ANGULAR_LIMIT_POT    beal_lm_bose_impl_angular for    *)
(*                                          the limit, as a function of the  *)
(*                                          sector                           *)
(*   BEAL_LM_BOSE_IMPL_LE_LIMIT_POT         every potential in a valid       *)
(*                                          Gauss system is below the limit  *)
(*   BEAL_LM_BOSE_IMPL_MU_EQ_LIMIT_POT      at score 1 it is equal to the    *)
(*                                          limit                            *)
(*   BEAL_LM_BOSE_IMPL_UNIVERSALITY         the two laws                     *)
(*                                                                           *)
(* Encoding: local models, potentials, the Bose measure as in                *)
(* Beal/beal_bose.ml and the Bose files below; trials, arenas, systems,      *)
(* zooms as in Beal/beal_gauss_trial.ml, Beal/beal_gauss_system.ml,          *)
(* Beal/beal_gauss_valid.ml, Beal/beal_gauss_local_model.ml. Further:        *)
(* - The coefficients of the trials are polynomials over a field ka:A ring   *)
(*   with algebraically_closed_field ka /\ ring_char ka = 0.                 *)
(* - beal_lm_bose_impl_trial ka si b h is a tuple                            *)
(*   (env,tap,S,idx,site,coeff) of Beal/beal_gauss_trial.ml: the set of the  *)
(*   variables and the set S of the sites are {ixunit}; the carrier is the   *)
(*   seed letter beal_bose_seed b; env is beal_cone_env_atom si              *)
(*   (beal_bose_seed b); the tap is rh_view_copy (beal_bose_seed b) (vec 0)  *)
(*   (\x. x); idx is ixnums (CARD (beal_bose_seed b)) at every site; the     *)
(*   site is beal_cone_up h; the coefficient at the index i and the letter   *)
(*   x is the power, with the exponent the number coded by i, of the         *)
(*   polynomial poly_var ka ixunit times poly_const ka                       *)
(*   (beal_bose_seed_value ka b x) in the ring poly_ring ka {ixunit}. The    *)
(*   weights on the variables are \j:idx. s, and the price of the trial is   *)
(*   beal_gauss_trial_price ka {ixunit} (trial) a P (\j. s).                 *)
(* - A price is P:beal_pmb; the price of a local model is beal_lm_pm Lm,     *)
(*   and BEAL_LM_BOSE_IMPL_TRIAL_BOUNDS, _TRIAL_LIMIT have the hypothesis    *)
(*   beal_lm_pm Lm = P (BEAL_LM_BOSE_IMPL_SCALE_EQ_POT applies _TRIAL_LIMIT  *)
(*   with P a dilated price). A generic arena for P is a:beal_arena with     *)
(*   beal_gauss_arena ka (beal_cone_pm_ring P) a /\                          *)
(*   beal_gauss_arena_generic a P. The dilated price is beal_cone_pm_scale   *)
(*   (beal_lm_pm Lm) g with &0 < g (Beal/beal_gauss_price_at.ml).            *)
(* - A limit for the real number b tending to infinity is (.. ---> c)        *)
(*   at_posinfinity.                                                         *)
(* - A valid Gauss system, a zoom of it and a finite place are S:beal_gsys,  *)
(*   Q:beal_gzoom with beal_gauss_system k ka i S,                           *)
(*   beal_gauss_system_valid k ka i S, beal_gauss_zoom k S Q, v IN           *)
(*   tr_arith_fin_place k; a sample is z IN beal_gauss_system_omega S v' t   *)
(*   and its laboratory is beal_gauss_system_lab S v' t z. The index type    *)
(*   of the zoom is the type variable J of beal_gzoom, its net is            *)
(*   beal_gauss_zoom_u Q.                                                    *)
(* - beal_lm_bose_impl_colder k i S Q v j is beal_sm_lab                     *)
(*   (beal_gauss_zoom_cold_lab k i S Q v) j: a local model at the residue    *)
(*   characteristic tr_arith_fin_place_res_prime k v of the place            *)
(*   (BEAL_LM_BOSE_IMPL_COLDER) whose price is the laboratory price of the   *)
(*   system at the cold sample (BEAL_LM_BOSE_IMPL_COLDER_PRICE). The         *)
(*   definition takes k and i first, as beal_gauss_zoom_cold_lab does.       *)
(* - beal_lm_bose_impl_limit_pot is the limit along beal_gauss_zoom_u Q of   *)
(*   the potentials of the cold laboratories: the limit chosen by @ (the     *)
(*   value is unspecified where there is no limit). Its existence statement  *)
(*   is BEAL_LM_BOSE_IMPL_TENDS_LIMIT_POT (for 0 < s).                       *)
(* - Measures. That two local models have the same measures is               *)
(*   !si b. beal_meas_eq (beal_lm_mu Lm si b) (beal_lm_mu Lm' si b), the     *)
(*   form of the two laws of Bose universality (head of                      *)
(*   Beal/beal_bose_gauss.ml) and of the hypothesis of the congruence        *)
(*   theorems of the functionals of these measures                           *)
(*   (BEAL_WP_MUX_BASE_COST_CONGR). The proofs give the equality of the      *)
(*   POTENTIALS at score 1: these are the statements                         *)
(*   BEAL_LM_BOSE_IMPL_SCALE_EQ_POT and BEAL_LM_BOSE_IMPL_MU_EQ_LIMIT_POT,   *)
(*   from which BEAL_LM_BOSE_IMPL_SCALE_EQ and _UNIVERSALITY are proved.     *)
(* - BEAL_LM_BOSE_IMPL_UNIVERSALITY is the conjunction of the two laws: the  *)
(*   statement of BEAL_LM_BOSE_IMPL_SCALE_EQ, and the text of the law        *)
(*   BEAL_UNIV_BOSE_MU_EQ of Beal/beal_bose_existence.ml, which cites the    *)
(*   second conjunct.                                                        *)
(* - BEAL_LM_BOSE_IMPL_TRIAL_SCALE is an equation of tuples and holds for    *)
(*   every g (no hypothesis).                                                *)
(* - The typing of the Gauss data is explicit in                             *)
(*   BEAL_LM_BOSE_IMPL_TENDS_LIMIT_POT, _ANGULAR_LIMIT_POT, _LE_LIMIT_POT    *)
(*   (system, zoom, the field ka, the places).                               *)
(* Inputs: Beal/beal_cone_costs.ml and Beal/beal_cone_costs_b.ml,            *)
(* Beal/beal_bose_gauss.ml (through it Beal/beal_bose.ml and                 *)
(* Beal/beal_gauss_valid.ml), Beal/beal_bose_seed_test.ml (through it        *)
(* Beal/beal_bose_radial_bounds.ml, Beal/beal_bose_conservation.ml and       *)
(* Beal/beal_bose_laws.ml), Beal/beal_gauss_calm.ml (through it              *)
(* Beal/beal_gauss_zoom.ml), Beal/beal_gauss_local_model.ml,                 *)
(* Beal/beal_gauss_scale.ml, Beal/beal_cone.ml (the cost laws).              *)
(* The proofs (_TRIAL_LIMIT is BEAL_LM_BOSE_IMPL_TRIAL_LIMIT, and so on).    *)
(* BEAL_LM_BOSE_IMPL_TRIAL_BOUNDS: the leg of the seed trial is the power    *)
(* leg of the letter (BEAL_GAUSS_TRIAL_GEN_LEG, the evaluation of the        *)
(* coefficients by the ring homomorphism BEAL_GAUSS_ARENA_EVAL, then         *)
(* BEAL_CONE_LEG_GEN_CONGR and BEAL_CONE_LEG_GEN_REINDEX from the codes      *)
(* ixnums (CARD (beal_bose_seed b)) to the numbers below the cardinal,       *)
(* BEAL_CONE_LEG_GEN_POWER_CARD and BEAL_CONE_LEG_GEN_UNIQUE); its body is   *)
(* the tap at 0 plus that leg at the site;                                   *)
(* BEAL_LM_QUERY_LAWS_REALIZES_READ_ASK with BEAL_PC_READ_REALIZES_COST      *)
(* gives the cost of the request on the seed letter as the price of the      *)
(* trial; _ASK_SEED, _CAP_ASK_EQ, _COST_REQUEST_LE give the two bounds. Its  *)
(* five lemmas: BEAL_BOSE_UNIVERSALITY_SEED_INTEGRAL, _EVAL_COEFF,           *)
(* _TRIAL_LEG, _BODY_SUM_SING, _TRIAL_BODY.                                  *)
(* The others: _TRIAL_LIMIT from _TRIAL_BOUNDS and _TENDS_SEED_LOSS;         *)
(* _SCALE_EQ_POT from _TRIAL_LIMIT at the dilated price (the arena of the    *)
(* scale elements beal_cone_pm_scl over algebraic_numbers),                  *)
(* BEAL_GAUSS_TRIAL_PRICE_SCALE, _TRIAL_SCALE, _POT_SCALE;                   *)
(* _TENDS_LIMIT_POT from BEAL_NETS_ULTRAFILTER_REAL_LIMIT with               *)
(* _POT_NONNEG, _POT_LE; _ANGULAR_LIMIT_POT from _ANGULAR_POT;               *)
(* _LE_LIMIT_POT from _TRIAL_LIMIT along BEAL_GAUSS_ZOOM_TENDSTO_B_REAL,     *)
(* BEAL_GAUSS_ZOOM_LOSS_COLD, BEAL_GAUSS_SYSTEM_VALID_DOMINATED and          *)
(* _TRIAL_BOUNDS at the cold laboratories; _MU_EQ_LIMIT_POT from             *)
(* _LE_LIMIT_POT, _ANGULAR_LIMIT_POT and _ANGULAR_LE_OF_TENDSTO with         *)
(* _TENDS_POT; _UNIVERSALITY from _SCALE_EQ, _MU_EQ_LIMIT_POT and            *)
(* BEAL_GAUSS_EXISTS_ZOOM.                                                   *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 26 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone_costs_b.ml";;
needs "Beal/beal_bose_gauss.ml";;
needs "Beal/beal_bose_seed_test.ml";;
needs "Beal/beal_gauss_calm.ml";;
needs "Beal/beal_gauss_local_model.ml";;
needs "Beal/beal_gauss_scale.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The seed trials.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The seed trial: the Gauss trial on the common seed, with one variable;    *)
(* its coefficients are the powers of the variable times the constant        *)
(* beal_bose_seed_value ka b x                                               *)
let beal_lm_bose_impl_trial = new_definition
 `beal_lm_bose_impl_trial (ka:A ring) (si:beal_sector) (b:real) (h:real) =
    (beal_cone_env_atom si (beal_bose_seed b),
     rh_view_copy (beal_bose_seed b) (vec 0:real^2) (\x:idx. x),
     {ixunit},
     (\s:idx. ixnums (CARD (beal_bose_seed b))),
     (\s:idx. beal_cone_up h),
     (\(s:idx) (i:idx) (x:idx).
        ring_pow (poly_ring ka {ixunit})
          (ring_mul (poly_ring ka {ixunit})
             (poly_var ka ixunit)
             (poly_const ka (beal_bose_seed_value ka b x)))
          (@n. i = Ixn n)))`;;

(* The components of the trial *)
let BEAL_LM_BOSE_IMPL_TRIAL_CLAUSES = prove
 (`(!(ka:A ring) si b h.
        beal_gauss_trial_env (beal_lm_bose_impl_trial ka si b h) =
        beal_cone_env_atom si (beal_bose_seed b)) /\
   (!(ka:A ring) si b h.
        beal_gauss_trial_tap (beal_lm_bose_impl_trial ka si b h) =
        rh_view_copy (beal_bose_seed b) (vec 0:real^2) (\x:idx. x)) /\
   (!(ka:A ring) si b h.
        beal_gauss_trial_s (beal_lm_bose_impl_trial ka si b h) = {ixunit}) /\
   (!(ka:A ring) si b h s.
        beal_gauss_trial_idx (beal_lm_bose_impl_trial ka si b h) s =
        ixnums (CARD (beal_bose_seed b))) /\
   (!(ka:A ring) si b h s.
        beal_gauss_trial_site (beal_lm_bose_impl_trial ka si b h) s =
        beal_cone_up h) /\
   (!(ka:A ring) si b h s (n:num) x.
        beal_gauss_trial_coeff (beal_lm_bose_impl_trial ka si b h) s (Ixn n) x =
        ring_pow (poly_ring ka {ixunit})
          (ring_mul (poly_ring ka {ixunit})
             (poly_var ka ixunit)
             (poly_const ka (beal_bose_seed_value ka b x))) n) /\
   (!(ka:A ring) si b h.
        beal_gauss_trial_carrier (beal_lm_bose_impl_trial ka si b h) =
        beal_bose_seed b)`,
  REWRITE_TAC[beal_lm_bose_impl_trial; beal_gauss_trial_env;
              beal_gauss_trial_tap; beal_gauss_trial_s; beal_gauss_trial_idx;
              beal_gauss_trial_site; beal_gauss_trial_coeff;
              beal_gauss_trial_carrier; BEAL_CONE_ENV_ATOM] THEN
  ASM_SMT_TAC[]);;

(* Typing: the tuple is a trial in the variable set {ixunit} on the seed     *)
(* letter                                                                    *)
let BEAL_LM_BOSE_IMPL_TRIAL = prove
 (`!(ka:A ring) si b h.
        algebraically_closed_field ka /\ ring_char ka = 0
        ==> beal_gauss_trial ka {ixunit} (beal_bose_seed b)
                             (beal_lm_bose_impl_trial ka si b h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ABBREV_TAC `pr = poly_ring (ka:A ring) {ixunit}` THEN
  REWRITE_TAC[beal_gauss_trial; BEAL_LM_BOSE_IMPL_TRIAL_CLAUSES; BEAL_CONE_ENV_ATOM;
    RH_VIEW_REL_COPY; FINITE_SING; TR_BASIC_FINITE_IXNUMS] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[];
    X_GEN_TAC `s:idx` THEN DISCH_TAC THEN EXISTS_TAC `Ixn 0` THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; CARD_EQ_0; BEAL_BOSE_SEED_FINITE;
      BEAL_BOSE_SEED_NONEMPTY; BEAL_LM_BOSE_IMPL_TRIAL_CLAUSES;
      ring_pow; POLY_RING];
    ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; BEAL_LM_BOSE_IMPL_TRIAL_CLAUSES; IN_SUBRING_POW;
      IN_SUBRING_MUL; BEAL_GAUSS_INT_POLY_X; BEAL_GAUSS_INT_POLY_C;
      BEAL_BOSE_SEED_VALUE_INTEGRAL; BEAL_GAUSS_INT_POLY_SUBRING]]);;

(* The seed trial scaled by g (an equation of tuples) *)
let BEAL_LM_BOSE_IMPL_TRIAL_SCALE = prove
 (`!(ka:A ring) si b h g.
        beal_gauss_trial_scale (beal_lm_bose_impl_trial ka si b h) g =
        beal_lm_bose_impl_trial ka si b (g * h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_gauss_trial_scale; beal_lm_bose_impl_trial;
    beal_gauss_trial_env; beal_gauss_trial_tap; beal_gauss_trial_s; beal_gauss_trial_idx;
    beal_gauss_trial_site; beal_gauss_trial_coeff] THEN
  ASM_SMT_TAC[PAIR_EQ; BEAL_CONE_UP_MUL; RH_VIEW_EXT; RH_VIEW_REL_MAP; RH_VIEW_REL_COPY;
    VECTOR_MUL_RZERO]);;

(* Auxiliary facts for BEAL_LM_BOSE_IMPL_TRIAL_BOUNDS: the letters of the    *)
(* seed are integral in the laboratory; the evaluation of the coefficients   *)
(* of the seed trial in an arena; the leg of the seed trial at its site is   *)
(* the power leg of the letter (BEAL_CONE_LEG_GEN_POWER_CARD after           *)
(* reindexing the generating family from the codes                           *)
(* ixnums (CARD (beal_bose_seed b)) to the numbers below the cardinal); the  *)
(* body of the seed trial.                                                   *)
let BEAL_BOSE_UNIVERSALITY_SEED_INTEGRAL = prove
 (`!(ka:A ring) (kb:B ring) emb b x.
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (ka,kb) emb
        ==> integral_element (integer_ring,kb) (ring_of_int kb)
              (emb (beal_bose_seed_value ka b x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `ka:A ring`; `kb:B ring`; `ring_of_int (ka:A ring)`;
    `emb:A->B`; `beal_bose_seed_value (ka:A ring) b x`]
   INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; BEAL_BOSE_SEED_VALUE_INTEGRAL;
    INTEGRAL_ELEMENT_EQ_MAP; o_THM; RING_HOMOMORPHISM_RING_OF_INT]);;

let BEAL_BOSE_UNIVERSALITY_EVAL_COEFF = prove
 (`!(ka:A ring) (kb:B ring) a w c (n:num).
        beal_gauss_arena ka kb a /\ c IN ring_carrier ka
        ==> beal_gauss_arena_eval ka kb {ixunit} a w
              (ring_pow (poly_ring ka {ixunit})
                 (ring_mul (poly_ring ka {ixunit})
                    (poly_var ka ixunit) (poly_const ka c)) n) =
            ring_pow kb
              (ring_mul kb (beal_gauss_arena_x {ixunit} a w ixunit)
                           (beal_gauss_arena_emb a c)) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ka:A ring`; `kb:B ring`; `{ixunit}`; `a:beal_arena`;
                 `w:idx->real`] BEAL_GAUSS_ARENA_EVAL) THEN
  ASM_SMT_TAC[POLY_VAR; POLY_CONST; RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_MUL;
    RING_MUL; BEAL_GAUSS_ARENA_EVAL_X; BEAL_GAUSS_ARENA_EVAL_C]);;

let BEAL_BOSE_UNIVERSALITY_TRIAL_LEG = prove
 (`!(P:beal_pmb) (ka:A ring) a si b h w.
        beal_cone_price_model P /\
        beal_gauss_arena ka (beal_cone_pm_ring P) a /\
        (!x. ring_mul (beal_cone_pm_ring P)
               (beal_gauss_arena_x {ixunit} a w ixunit)
               (beal_gauss_arena_emb a (beal_bose_seed_value ka b x)) IN
             beal_cone_pm_int P)
        ==> beal_gauss_trial_leg ka {ixunit}
              (beal_lm_bose_impl_trial ka si b h) a P w ixunit =
            beal_cone_leg_power P (beal_bose_seed b)
              (\x. ring_mul (beal_cone_pm_ring P)
                     (beal_gauss_arena_x {ixunit} a w ixunit)
                     (beal_gauss_arena_emb a (beal_bose_seed_value ka b x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`P:beal_pmb`; `beal_bose_seed b`;
    `beal_gauss_trial_leg (ka:A ring) {ixunit}
       (beal_lm_bose_impl_trial ka si b h) a (P:beal_pmb) w ixunit`;
    `beal_cone_leg_power (P:beal_pmb) (beal_bose_seed b)
       (\x. ring_mul (beal_cone_pm_ring P)
              (beal_gauss_arena_x {ixunit} a w ixunit)
              (beal_gauss_arena_emb a (beal_bose_seed_value (ka:A ring) b x)))`;
    `{j:num | j < CARD (beal_bose_seed b)}`;
    `\(j:num) (x:idx).
        ring_pow (beal_cone_pm_ring (P:beal_pmb))
          (ring_mul (beal_cone_pm_ring P)
             (beal_gauss_arena_x {ixunit} a w ixunit)
             (beal_gauss_arena_emb a (beal_bose_seed_value (ka:A ring) b x)))
          j`] BEAL_CONE_LEG_GEN_UNIQUE) THEN
  ASM_SMT_TAC[BEAL_GAUSS_TRIAL_GEN_LEG; BEAL_LM_BOSE_IMPL_TRIAL_CLAUSES; TR_BASIC_IN_IXNUMS;
    BEAL_BOSE_UNIVERSALITY_EVAL_COEFF; BEAL_BOSE_SEED_VALUE; BEAL_CONE_LEG_GEN_REINDEX;
    BEAL_CONE_LEG_GEN_POWER_CARD; BEAL_BOSE_SEED_FINITE]);;

let BEAL_BOSE_UNIVERSALITY_BODY_SUM_SING = prove
 (`!(L:beal_pm) X (j:K) b.
        beal_cone_price_model L /\ beal_cone_body L X (b j)
        ==> beal_cone_body_sum L X {j} b = b j`,
  ASM_SMT_TAC[BEAL_CONE_BODY_SUM_CLAUSES; FINITE_EMPTY; BEAL_CONE_BODY_ADD_RZERO]);;
let BEAL_BOSE_UNIVERSALITY_TRIAL_BODY = prove
 (`!(P:beal_pmb) (ka:A ring) a si b h w.
        beal_cone_price_model P /\
        beal_gauss_arena ka (beal_cone_pm_ring P) a /\
        (!x. ring_mul (beal_cone_pm_ring P)
               (beal_gauss_arena_x {ixunit} a w ixunit)
               (beal_gauss_arena_emb a (beal_bose_seed_value ka b x)) IN
             beal_cone_pm_int P)
        ==> beal_gauss_trial_body ka {ixunit}
              (beal_lm_bose_impl_trial ka si b h) a P w =
            beal_cone_body_add P (beal_bose_seed b)
              (beal_cone_body_tap P (beal_bose_seed b) (vec 0) (\x:idx. x))
              (beal_cone_leg_at_site P (beal_bose_seed b)
                 (beal_cone_leg_power P (beal_bose_seed b)
                    (\x. ring_mul (beal_cone_pm_ring P)
                           (beal_gauss_arena_x {ixunit} a w ixunit)
                           (beal_gauss_arena_emb a
                              (beal_bose_seed_value ka b x))))
                 (beal_cone_up h))`,
  ASM_SIMP_TAC[beal_gauss_trial_body; BEAL_LM_BOSE_IMPL_TRIAL_CLAUSES; beal_cone_body_tap;
    BEAL_BOSE_UNIVERSALITY_BODY_SUM_SING; BEAL_BOSE_UNIVERSALITY_TRIAL_LEG;
    BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER; BEAL_BOSE_SEED_FINITE]);;

let BEAL_LM_BOSE_IMPL_TRIAL_BOUNDS = prove
 (`!p (Lm:beal_lm) (P:beal_pmb) (ka:A ring) a si b h s.
        beal_lm_local_model p Lm /\ beal_lm_pm Lm = P /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_arena ka (beal_cone_pm_ring P) a /\
        beal_gauss_arena_generic a P /\ &0 < s
        ==> beal_lm_pot Lm si h s - beal_bose_seed_loss p h b s <=
            beal_gauss_trial_price ka {ixunit}
              (beal_lm_bose_impl_trial ka si b h) a P (\j:idx. s) /\
            beal_gauss_trial_price ka {ixunit}
              (beal_lm_bose_impl_trial ka si b h) a P (\j:idx. s) <=
            beal_lm_pot Lm si h s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[nonarchimedean_absolute_value] o
    MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  SUBGOAL_THEN
   `ring_homomorphism (ka:A ring,beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
                      (beal_gauss_arena_emb a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_gauss_arena];
    ALL_TAC] THEN
  ABBREV_TAC `u = beal_gauss_arena_x {ixunit} (a:beal_arena) (\j:idx. (s:real)) ixunit` THEN
  SUBGOAL_THEN
   `(u:B) IN ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) /\
    beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_gauss_arena; beal_gauss_arena_x; BEAL_GAUSS_ARENA_GENERIC_AV_X];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:idx. beal_gauss_arena_emb a (beal_bose_seed_value (ka:A ring) b x) IN
            beal_lm_o (Lm:beal_lm)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_MEM_O_OF_IS_INTEGRAL; BEAL_BOSE_UNIVERSALITY_SEED_INTEGRAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:idx. beal_gauss_arena_emb a (beal_bose_seed_value (ka:A ring) b x) IN
            ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; BEAL_BOSE_SEED_VALUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:idx. ring_mul (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) u
              (beal_gauss_arena_emb a (beal_bose_seed_value (ka:A ring) b x)) IN
            beal_cone_pm_int (beal_lm_pm Lm)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_CONE_PM_MEM_INT; RING_MUL; ABSOLUTE_VALUE_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= e /\ e <= &1 /\ &0 <= c /\ c <= &1 /\ e * c <= e * &1
      ==> e * c <= &1`) THEN
    ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE; ABSOLUTE_VALUE_POS;
      BEAL_LM_AV_LE_ONE; REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:(B)beal_lm_iota. beal_cone_env_atom si (beal_bose_seed b))`
  ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_PC_ENVS_ATOM; BEAL_BOSE_SEED_FINITE;
                BEAL_BOSE_SEED_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_QUERY_LAWS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`si:beal_sector`; `beal_cone_up h`; `s:real`; `u:B`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (beal_bose_seed b)`;
    `\(i:(B)beal_lm_iota) (x:idx).
        beal_gauss_arena_emb a (beal_bose_seed_value (ka:A ring) b x):B`] o
   MATCH_MP BEAL_LM_QUERY_LAWS_REALIZES_READ_ASK) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_CONE_ENV_ATOM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[EVENTUALLY_AND; BEAL_LM_BOSE_IMPL_ETYPE; EVENTUALLY_FORALL;
      BEAL_BOSE_SEED_FINITE; BEAL_BOSE_SEED_NONEMPTY; BEAL_LM_EVENTUALLY_MEM_S];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
     (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c /\ d <=> (a /\ b /\ c) /\ d`]
        BEAL_PC_READ_REALIZES_COST))) THEN
  REWRITE_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM; IMP_IMP] THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER; BEAL_BOSE_SEED_FINITE;
      BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_LM_ASK;
      BEAL_LM_RED];
     ALL_TAC] THEN
  REWRITE_TAC[beal_gauss_trial_price; BEAL_LM_BOSE_IMPL_TRIAL_CLAUSES] THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`; `ka:A ring`; `a:beal_arena`;
    `si:beal_sector`; `b:real`; `h:real`; `\j:idx. (s:real)`]
   BEAL_BOSE_UNIVERSALITY_TRIAL_BODY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  (* the labels of the request, under one name in the three bounds *)
  ABBREV_TAC
   `y = \(i:(B)beal_lm_iota) (x:idx).
          beal_lm_red (Lm:beal_lm) i
            (beal_gauss_arena_emb a (beal_bose_seed_value (ka:A ring) b x))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `h:real`; `b:real`; `s:real`;
    `ka:A ring`; `beal_gauss_arena_emb a:A->B`]
   BEAL_LM_BOSE_IMPL_ASK_SEED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `vec 0:real^2`;
                 `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_CAP_ASK_EQ) THEN
  ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_bose_seed b`;
    `\(i:(B)beal_lm_iota) (x:idx).
        beal_lm_red (Lm:beal_lm) i
          (beal_gauss_arena_emb a (beal_bose_seed_value (ka:A ring) b x))`;
    `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_COST_REQUEST_LE) THEN
  ASM_REWRITE_TAC[BEAL_BOSE_SEED_FINITE; BEAL_BOSE_SEED_NONEMPTY;
                  beal_lm_bose_impl_request; beal_lm_bose_impl_radial_ask] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[BEAL_LM_RED]; DISCH_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_LM_BOSE_IMPL_TRIAL_LIMIT = prove
 (`!p (Lm:beal_lm) (P:beal_pmb) (ka:A ring) a si h s.
        beal_lm_local_model p Lm /\ beal_lm_pm Lm = P /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_arena ka (beal_cone_pm_ring P) a /\
        beal_gauss_arena_generic a P /\ &0 < s
        ==> ((\b. beal_gauss_trial_price ka {ixunit}
                    (beal_lm_bose_impl_trial ka si b h) a P (\j:idx. s)) --->
             beal_lm_pot Lm si h s) at_posinfinity`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\b. beal_bose_seed_loss p h b s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `b:real` THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_TRIAL_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC BEAL_LM_BOSE_IMPL_TENDS_SEED_LOSS THEN EXISTS_TAC `s:real` THEN
    ASM_REWRITE_TAC[LIB_TENDSTO_ID] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_LM_PRIME];
      REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&1` THEN
      ASM_SMT_TAC[REAL_LE_RMUL]]]);;

(* ------------------------------------------------------------------------- *)
(* The potential does not change when the price is dilated.                  *)
(* ------------------------------------------------------------------------- *)

(* The potential at score 1 does not change when the price is dilated *)
let BEAL_LM_BOSE_IMPL_SCALE_EQ_POT = prove
 (`!p p' (Lm:beal_lm) Lm' g.
        beal_lm_local_model p Lm /\ beal_lm_local_model p' Lm' /\
        &0 < g /\ beal_lm_pm Lm' = beal_cone_pm_scale (beal_lm_pm Lm) g
        ==> !si h. beal_lm_pot Lm si h (&1) = beal_lm_pot Lm' si h (&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_HAS_QBAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `emb:complex->B`) THEN
  MP_TAC(SPEC_ALL BEAL_LM_PM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `P = beal_lm_pm (Lm:beal_lm)` THEN
  ABBREV_TAC
   `a:(complex->B)#(real->num->B) =
    emb,(\(r:real) (n:num). beal_cone_pm_scl (P:beal_pmb) r)` THEN
  SUBGOAL_THEN
   `beal_gauss_arena algebraic_numbers (beal_cone_pm_ring (P:beal_pmb)) a /\
    beal_gauss_arena_generic a P`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[beal_gauss_arena; beal_gauss_arena_generic; beal_gauss_arena_emb;
      beal_gauss_arena_var; FIELD_ALGEBRAIC_NUMBERS; BEAL_CONE_PM_FIELD; BEAL_CONE_PM_SCL;
      BEAL_CONE_PM_AV_SCL];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\b. inv g *
        beal_gauss_trial_price algebraic_numbers {ixunit}
          (beal_lm_bose_impl_trial algebraic_numbers si b (g * h))
          (a:(complex->B)#(real->num->B)) P (\j:idx. g)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `P:beal_pmb`; `algebraic_numbers`;
      `a:(complex->B)#(real->num->B)`; `si:beal_sector`; `g * h`; `g:real`]
     BEAL_LM_BOSE_IMPL_TRIAL_LIMIT) THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS;
                    RING_CHAR_ALGEBRAIC_NUMBERS] THEN
    DISCH_THEN(MP_TAC o SPEC `inv g` o MATCH_MP REALLIM_LMUL) THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `h:real`; `&1`;
                   `g:real`] BEAL_LM_BOSE_IMPL_POT_SCALE) THEN
    ASM_REWRITE_TAC[REAL_LT_01; REAL_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
                 REAL_MUL_LID];
    MP_TAC(ISPECL
     [`p':num`; `Lm':beal_lm`; `beal_cone_pm_scale (P:beal_pmb) g`;
      `algebraic_numbers`;
      `beal_gauss_arena_scale (a:(complex->B)#(real->num->B)) g`;
      `si:beal_sector`; `h:real`; `&1`]
     BEAL_LM_BOSE_IMPL_TRIAL_LIMIT) THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS;
                    RING_CHAR_ALGEBRAIC_NUMBERS; REAL_LT_01;
                    BEAL_CONE_PM_SCALE_RING] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_GAUSS_ARENA_SCALE; BEAL_GAUSS_ARENA_GENERIC_SCALE];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN
    MP_TAC(ISPECL
     [`algebraic_numbers`; `{ixunit}`; `beal_bose_seed b`;
      `beal_lm_bose_impl_trial algebraic_numbers si b h`;
      `a:(complex->B)#(real->num->B)`; `P:beal_pmb`; `\j:idx. &1`; `g:real`]
     BEAL_GAUSS_TRIAL_PRICE_SCALE) THEN
    ASM_SIMP_TAC[FINITE_SING; BEAL_BOSE_SEED_FINITE; BEAL_BOSE_SEED_NONEMPTY;
      BEAL_LM_BOSE_IMPL_TRIAL_SCALE; REAL_MUL_RID; BEAL_LM_BOSE_IMPL_TRIAL;
      ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS; RING_CHAR_ALGEBRAIC_NUMBERS]]);;

(* The measure does not change when the price is dilated                     *)
let BEAL_LM_BOSE_IMPL_SCALE_EQ = prove
 (`!p p' (Lm:beal_lm) Lm' g.
        beal_lm_local_model p Lm /\ beal_lm_local_model p' Lm' /\
        &0 < g /\ beal_lm_pm Lm' = beal_cone_pm_scale (beal_lm_pm Lm) g
        ==> !si b. beal_meas_eq (beal_lm_mu Lm si b) (beal_lm_mu Lm' si b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SCALE_EQ_POT) THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[beal_lm_mu; BEAL_MEAS_EQ_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The limit of the potentials of the cold laboratories of a zoom.           *)
(* ------------------------------------------------------------------------- *)

(* The cold laboratory of the zoom at the index j *)
let beal_lm_bose_impl_colder = new_definition
 `beal_lm_bose_impl_colder (k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom)
                           (v:K->bool) (j:J) =
    beal_sm_lab (beal_gauss_zoom_cold_lab k i S Q v) j`;;

(* It is a local model at the residue characteristic of the place *)
let BEAL_LM_BOSE_IMPL_COLDER = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v j.
        beal_gauss_system k ka i S /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_zoom k S Q /\ v IN tr_arith_fin_place k
        ==> beal_lm_local_model (tr_arith_fin_place_res_prime k v)
                                (beal_lm_bose_impl_colder k i S Q v j)`,
  ASM_SMT_TAC[beal_lm_bose_impl_colder; BEAL_SM_LAB; BEAL_GAUSS_ZOOM_COLD_LAB]);;

(* Its price is the laboratory price of the system at the cold sample *)
let BEAL_LM_BOSE_IMPL_COLDER_PRICE = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) v j.
        beal_lm_pm (beal_lm_bose_impl_colder k i S Q v j) =
        beal_gauss_system_lab S v (beal_gauss_zoom_t Q j)
                              (beal_gauss_zoom_cold Q v j)`,
  REWRITE_TAC[beal_lm_bose_impl_colder; BEAL_GAUSS_ZOOM_COLD_LAB_PRICE]);;

(* The potential for the limit of the cold laboratories of the zoom (the     *)
(* limit chosen by @)                                                        *)
let beal_lm_bose_impl_limit_pot = new_definition
 `beal_lm_bose_impl_limit_pot (k:K ring) (i:K->A) (S:beal_gsys)
                              (Q:beal_gzoom) (v:K->bool) (si:beal_sector)
                              (h:real) (s:real) =
    @l. ((\j. beal_lm_pot (beal_lm_bose_impl_colder k i S Q v j) si h s) --->
         l) (beal_gauss_zoom_u Q)`;;

(* The existence statement of the choice *)
let BEAL_LM_BOSE_IMPL_TENDS_LIMIT_POT = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v si h s.
        beal_gauss_system k ka i S /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_zoom k S Q /\ v IN tr_arith_fin_place k /\ &0 < s
        ==> ((\j. beal_lm_pot (beal_lm_bose_impl_colder k i S Q v j) si h s)
             ---> beal_lm_bose_impl_limit_pot k i S Q v si h s)
            (beal_gauss_zoom_u Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_limit_pot] THEN
  CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPECL
   [`beal_gauss_zoom_u (Q:beal_gzoom)`;
    `\j:J. beal_lm_pot (beal_lm_bose_impl_colder (k:K ring) (i:K->A)
                          (S:beal_gsys) (Q:beal_gzoom) v j) si h s`;
    `&0`; `beal_bose_cost h s`] BEAL_NETS_ULTRAFILTER_REAL_LIMIT) THEN
  ASM_SMT_TAC[beal_gauss_zoom; ALWAYS_EVENTUALLY; BEAL_LM_BOSE_IMPL_COLDER;
    BEAL_LM_BOSE_IMPL_POT_NONNEG; BEAL_LM_BOSE_IMPL_POT_LE]);;

let BEAL_LM_BOSE_IMPL_ANGULAR_LIMIT_POT = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v h s.
        beal_gauss_system k ka i S /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_zoom k S Q /\ v IN tr_arith_fin_place k /\ &0 < s
        ==> beal_lm_bose_impl_angular
              (\si. beal_lm_bose_impl_limit_pot k i S Q v si h s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_angular] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `beal_gauss_zoom_u (Q:beal_gzoom)` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\j:J. beal_lm_pot (beal_lm_bose_impl_colder (k:K ring) (i:K->A)
                         (S:beal_gsys) (Q:beal_gzoom) v j) si h s` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_gauss_zoom; lib_ultrafilter];
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TENDS_LIMIT_POT];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\j:J. beal_lm_pot (beal_lm_bose_impl_colder (k:K ring) (i:K->A)
                         (S:beal_gsys) (Q:beal_gzoom) v j) sj h s +
          beal_lm_pot (beal_lm_bose_impl_colder k i S Q v j) sk h s` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_LM_BOSE_IMPL_COLDER; BEAL_LM_BOSE_IMPL_ANGULAR_POT;
     beal_lm_bose_impl_angular];
    ASM_SIMP_TAC[REALLIM_ADD; BEAL_LM_BOSE_IMPL_TENDS_LIMIT_POT]]);;

let BEAL_LM_BOSE_IMPL_LE_LIMIT_POT_COMP = prove
 (`!(f:real->real) l (g:J->real) (u:(J)net).
      (f ---> l) at_posinfinity /\ lib_tendsto g u at_posinfinity
      ==> ((\j. f (g j)) ---> l) u`,
  ASM_SMT_TAC[tendsto_real; lib_tendsto]);;

(* Every potential in a valid Gauss system is under the limiting potential   *)
(* (domination for trials and the cold emulation)                            *)
let BEAL_LM_BOSE_IMPL_LE_LIMIT_POT = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v v' t z p
    (Lm:beal_lm) si h s.
        beal_gauss_system k ka i S /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system_valid k ka i S /\
        beal_gauss_zoom k S Q /\ v IN tr_arith_fin_place k /\
        v' IN tr_arith_fin_place k /\ &0 < t /\
        z IN beal_gauss_system_omega S v' t /\
        beal_lm_local_model p Lm /\
        beal_lm_pm Lm = beal_gauss_system_lab S v' t z /\ &0 < s
        ==> beal_lm_pot Lm si h s <=
            beal_lm_bose_impl_limit_pot k i S Q v si h s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_ARENA) THEN
  MATCH_MP_TAC(ISPEC `beal_gauss_zoom_u (Q:beal_gzoom)` REALLIM_LE) THEN
  EXISTS_TAC
   `\j:J. beal_gauss_trial_price (ka:A ring) {ixunit}
            (beal_lm_bose_impl_trial ka si (&(beal_gauss_zoom_b (Q:beal_gzoom) j)) h)
            (beal_gauss_system_arena (S:beal_gsys))
            (beal_gauss_system_lab S v' t z) (\j:idx. s)` THEN
  EXISTS_TAC
   `\j:J. beal_lm_pot (beal_lm_bose_impl_colder (k:K ring) (i:K->A)
                         (S:beal_gsys) (Q:beal_gzoom) v j) si h s +
          beal_gauss_system_loss (ka:A ring) {ixunit} S
            (beal_lm_bose_impl_trial ka si (&(beal_gauss_zoom_b Q j)) h)
            (\j:idx. s) v (beal_gauss_zoom_t Q j)
            (beal_gauss_zoom_cold Q v j)` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\b. beal_gauss_trial_price (ka:A ring) {ixunit}
             (beal_lm_bose_impl_trial ka si b h)
             (beal_gauss_system_arena (S:beal_gsys))
             (beal_gauss_system_lab S v' t z) (\j:idx. s)`;
      `beal_lm_pot (Lm:beal_lm) si h s`;
      `\j:J. &(beal_gauss_zoom_b (Q:beal_gzoom) j)`;
      `beal_gauss_zoom_u (Q:beal_gzoom)`] BEAL_LM_BOSE_IMPL_LE_LIMIT_POT_COMP) THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TRIAL_LIMIT; BEAL_GAUSS_SYSTEM_LAB;
      BEAL_GAUSS_SYSTEM_GENERIC_LAB; BEAL_GAUSS_ZOOM_TENDSTO_B_REAL];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ADD_RID] THEN
    MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TENDS_LIMIT_POT];
      MP_TAC(ISPECL
       [`k:K ring`; `ka:A ring`; `i:K->A`; `S:beal_gsys`; `Q:beal_gzoom`;
        `v:K->bool`; `\n:num. {ixunit}`; `\n:num. beal_bose_seed (&n)`;
        `\n:num. beal_lm_bose_impl_trial (ka:A ring) si (&n) h`;
        `\(n:num) (j:idx). (s:real)`] BEAL_GAUSS_ZOOM_LOSS_COLD) THEN
      ASM_SIMP_TAC[FINITE_SING; BEAL_BOSE_SEED_FINITE; BEAL_BOSE_SEED_NONEMPTY;
        BEAL_LM_BOSE_IMPL_TRIAL]];
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_GAUSS_ZOOM_U) THEN
    SIMP_TAC[lib_ultrafilter];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `j:J` THEN
    REWRITE_TAC[beal_gauss_system_loss] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `ka:A ring`; `i:K->A`; `S:beal_gsys`; `{ixunit}`;
      `beal_bose_seed (&(beal_gauss_zoom_b (Q:beal_gzoom) (j:J)))`;
      `beal_lm_bose_impl_trial (ka:A ring) si
         (&(beal_gauss_zoom_b (Q:beal_gzoom) (j:J))) h`;
      `\j:idx. (s:real)`; `v':K->bool`; `t:real`; `z:W`]
     BEAL_GAUSS_SYSTEM_VALID_DOMINATED) THEN
    ASM_SIMP_TAC[FINITE_SING; BEAL_BOSE_SEED_FINITE; BEAL_BOSE_SEED_NONEMPTY;
      BEAL_LM_BOSE_IMPL_TRIAL] THEN
    MP_TAC(ISPECL
     [`tr_arith_fin_place_res_prime (k:K ring) v`;
      `beal_lm_bose_impl_colder (k:K ring) (i:K->A) (S:beal_gsys)
                                (Q:beal_gzoom) v j`;
      `beal_gauss_system_lab (S:beal_gsys) v (beal_gauss_zoom_t (Q:beal_gzoom) j)
                             (beal_gauss_zoom_cold Q v (j:J))`;
      `ka:A ring`; `beal_gauss_system_arena (S:beal_gsys)`; `si:beal_sector`;
      `&(beal_gauss_zoom_b (Q:beal_gzoom) (j:J))`; `h:real`; `s:real`]
     BEAL_LM_BOSE_IMPL_TRIAL_BOUNDS) THEN
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_COLDER_PRICE; BEAL_GAUSS_ZOOM_COLD; BEAL_GAUSS_SYSTEM_LAB;
      BEAL_GAUSS_SYSTEM_GENERIC_LAB; BEAL_LM_BOSE_IMPL_COLDER]]);;

(* The equality of the potentials at score 1: domination forces equality by  *)
(* semicircle conservation                                                   *)
let BEAL_LM_BOSE_IMPL_MU_EQ_LIMIT_POT = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v v' t z p
    (Lm:beal_lm).
        beal_gauss_system k ka i S /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system_valid k ka i S /\
        beal_gauss_zoom k S Q /\ v IN tr_arith_fin_place k /\
        v' IN tr_arith_fin_place k /\ &0 < t /\
        z IN beal_gauss_system_omega S v' t /\
        beal_lm_local_model p Lm /\
        beal_lm_pm Lm = beal_gauss_system_lab S v' t z
        ==> !si h. beal_lm_pot Lm si h (&1) =
                   beal_lm_bose_impl_limit_pot k i S Q v si h (&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_LE_ANTISYM; BEAL_LM_BOSE_IMPL_LE_LIMIT_POT; REAL_LT_01] THEN
  MATCH_MP_TAC(REAL_ARITH `a - b <= &0 ==> a <= b`) THEN
  MP_TAC(ISPECL
   [`\sj. beal_lm_bose_impl_limit_pot (k:K ring) (i:K->A) (S:beal_gsys)
                                      (Q:beal_gzoom) v sj h (&1) -
          beal_lm_pot (Lm:beal_lm) sj h (&1)`;
    `\sj. beal_bose_cost h (&1) - beal_lm_pot (Lm:beal_lm) sj h (&1)`;
    `&0`; `si:beal_sector`] BEAL_LM_BOSE_IMPL_ANGULAR_LE_OF_TENDSTO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_ANGULAR_SUB; BEAL_LM_BOSE_IMPL_ANGULAR_LIMIT_POT;
      REAL_LT_01; BEAL_LM_BOSE_IMPL_ANGULAR_POT];
    ASM_SIMP_TAC[REAL_SUB_LE; BEAL_LM_BOSE_IMPL_LE_LIMIT_POT; REAL_LT_01];
    X_GEN_TAC `sj:beal_sector` THEN
    REWRITE_TAC[REAL_ARITH `a - c <= b - c <=> a <= b`] THEN
    ASM_SMT_TAC[REALLIM_UBOUND; BEAL_LM_BOSE_IMPL_TENDS_LIMIT_POT; beal_gauss_zoom;
      lib_ultrafilter; ALWAYS_EVENTUALLY; BEAL_LM_BOSE_IMPL_POT_LE;
      BEAL_LM_BOSE_IMPL_COLDER];
    SUBST1_TAC(REAL_ARITH
     `&0 = beal_bose_cost h (&1) - beal_bose_cost h (&1)`) THEN
    ASM_SIMP_TAC[REALLIM_SUB; REALLIM_CONST; BEAL_LM_BOSE_IMPL_TENDS_POT; REAL_LT_01]]);;

let BEAL_LM_BOSE_IMPL_UNIVERSALITY_LEMMA_1 = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom).
      beal_gauss_zoom k S Q
      ==> !(ka:A ring) i v v' t t' s s' p p' (Lm:beal_lm) Lm'.
              beal_gauss_system k ka i S /\ algebraically_closed_field ka /\
              ring_char ka = 0 /\ beal_gauss_system_valid k ka i S /\
              v IN tr_arith_fin_place k /\ v' IN tr_arith_fin_place k /\
              &0 < t /\ &0 < t' /\ s IN beal_gauss_system_omega S v t /\
              s' IN beal_gauss_system_omega S v' t' /\
              beal_lm_local_model p Lm /\ beal_lm_local_model p' Lm' /\
              beal_lm_pm Lm = beal_gauss_system_lab S v t s /\
              beal_lm_pm Lm' = beal_gauss_system_lab S v' t' s'
              ==> !si h. beal_lm_pot Lm si h (&1) =
                         beal_lm_pot Lm' si h (&1)`,
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_MU_EQ_LIMIT_POT]);;

(* ------------------------------------------------------------------------- *)
(* Universality: the two laws of Bose universality.                          *)
(* ------------------------------------------------------------------------- *)

(* The two laws: the statement of BEAL_LM_BOSE_IMPL_SCALE_EQ and the text of *)
(* the law BEAL_UNIV_BOSE_MU_EQ of Beal/beal_bose_existence.ml               *)
let BEAL_LM_BOSE_IMPL_UNIVERSALITY = prove
 (`(!p p' (Lm:beal_lm) Lm' g.
        beal_lm_local_model p Lm /\ beal_lm_local_model p' Lm' /\
        &0 < g /\ beal_lm_pm Lm' = beal_cone_pm_scale (beal_lm_pm Lm) g
        ==> !si b. beal_meas_eq (beal_lm_mu Lm si b) (beal_lm_mu Lm' si b)) /\
   (!(k:K ring) (ka:A ring) i (S:beal_gsys) v v' t t' s s' p p'
     (Lm:beal_lm) Lm'.
        beal_gauss_system k ka i S /\ algebraically_closed_field ka /\
        ring_char ka = 0 /\ beal_gauss_system_valid k ka i S /\
        v IN tr_arith_fin_place k /\ v' IN tr_arith_fin_place k /\
        &0 < t /\ &0 < t' /\ s IN beal_gauss_system_omega S v t /\
        s' IN beal_gauss_system_omega S v' t' /\
        beal_lm_local_model p Lm /\ beal_lm_local_model p' Lm' /\
        beal_lm_pm Lm = beal_gauss_system_lab S v t s /\
        beal_lm_pm Lm' = beal_gauss_system_lab S v' t' s'
        ==> !si b. beal_meas_eq (beal_lm_mu Lm si b) (beal_lm_mu Lm' si b))`,
  CONJ_TAC THENL [MATCH_ACCEPT_TAC BEAL_LM_BOSE_IMPL_SCALE_EQ; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_EXISTS_ZOOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN (MP_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_UNIVERSALITY_LEMMA_1)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ka:A ring`; `i:K->A`; `v:K->bool`; `v':K->bool`; `t:real`; `t':real`;
    `s:W`; `s':W`; `p:num`; `p':num`; `Lm:beal_lm`; `Lm':beal_lm`]) THEN
  ASM_SIMP_TAC[beal_lm_mu; BEAL_MEAS_EQ_REFL]);;

type_invention_error := false;;
