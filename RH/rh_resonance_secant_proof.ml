(* ========================================================================= *)
(* The price secant for pulse saturation. A two-cost argument with the       *)
(* probe rules: a conditioning probe on the input Y enables propagation      *)
(* and depth transfer; the output is probed at a varying scale t, free over  *)
(* the conditioning probe at the base scale c, while at c (1 + sigma) the    *)
(* boosted depth is transmitted to b on the target region, where the mirror  *)
(* budget makes it expensive; extrapolation (the price secant,               *)
(* RH_RESONANCE_SECANT_PRICE_SECANT of                                       *)
(* RH/rh_resonance_secant_accounting.ml) gives the lower bound at the        *)
(* scale tau, hence on the finite read cost.                                 *)
(*                                                                           *)
(*   RH_RESONANCE_PULSE_SATURATION   pulse saturation (the statement is      *)
(*                         written out with the constants of                 *)
(*                         RH/rh_resonance_secant_spec.ml; no constant       *)
(*                         names it)                                         *)
(*                                                                           *)
(* Encoding (RH/rh_resonance_secant_spec.ml,                                 *)
(* RH/rh_resonance_propagate_probe_spec.ml,                                  *)
(* RH/rh_resonance_tangent_api.ml, RH/rh_reflection_probes_api.ml).          *)
(* - The proof of RH_RESONANCE_PULSE_SATURATION takes the probe rules from   *)
(*   the theorem RH_PROBES_RULEBOOK (RH/rh_reflection_probes_main.ml),       *)
(*   which states them at one type of depth algebras; in that proof the      *)
(*   type is written out where the lemmas of this file have the type         *)
(*   variable A. The statement of RH_RESONANCE_PULSE_SATURATION has no       *)
(*   type variable.                                                          *)
(* - Where propagation and depth transfer are used, the proofs cite the      *)
(*   theorems RH_RESONANCE_PROBE_PROPAGATION                                 *)
(*   (RH/rh_resonance_propagate_probe.ml) and RH_RESONANCE_DEPTH_TRANSFER    *)
(*   (RH/rh_resonance_tangent_transfer.ml) at the type A of the depth        *)
(*   algebras. RH_RESONANCE_SECANT_PROOF_SEEDED, _OUTPUT_DEPTH and           *)
(*   _TRANSMITTED are stated under the binder aty:A->bool, which their       *)
(*   bodies do not name (the proofs pass it on to these two theorems).       *)
(* - The lemmas RH_RESONANCE_SECANT_PROOF_... are internal.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_secant_spec.ml";;
needs "RH/rh_resonance_tangent_api.ml";;
needs "RH/rh_reflection_probes_api.ml";;
needs "RH/rh_resonance_secant_accounting.ml";;
needs "RH/rh_resonance_propagate_supports.ml";;
needs "RH/rh_resonance_tangent_psi_pl.ml";;
needs "RH/rh_resonance_derived.ml";;
needs "RH/rh_resonance_geometry_support.ml";;
needs "RH/rh_resonance_tangent_transfer.ml";;
needs "RH/rh_resonance_propagate_probe.ml";;
needs "RH/rh_reflection_probes_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RESONANCE_SECANT_PROOF_COORD = prove
 (`(!P:real^2. rh_pl_fun (rh_pl_mk (\P:real^2. P$1)) P = P$1) /\
   (!P:real^2. rh_pl_fun (rh_pl_mk (\P:real^2. P$2)) P = P$2)`,
  CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC RH_PL_MK_APPLY THEN
  MATCH_MP_TAC RH_IS_PL_CONGR THENL
   [EXISTS_TAC `rh_pair_eval (rh_pair_mk (basis 1:real^2) (&0))`;
    EXISTS_TAC `rh_pair_eval (rh_pair_mk (basis 2:real^2) (&0))`] THEN
  SIMP_TAC[RH_IS_PL_PAIR; RH_PAIR_MK_APPLY; REAL_ADD_RID; DOT_BASIS; DIMINDEX_2;
    ARITH]);;

let RH_RESONANCE_SECANT_PROOF_TAPER = prove
 (`!q p a (f:pl) P.
        rh_resonance_params q p
        ==> rh_pl_fun (rh_pl_sup (rh_pl_inf (rh_resonance_params_psi_pl q p f)
          (rh_pl_smul (rh_resonance_params_b p pow 4) (rh_pl_inf (rh_pl_sub f
          (rh_pl_const (&1 + a))) (rh_pl_sub (rh_pl_const (&q - a)) f))))
          rh_pl_zero) P =
            rh_resonance_secant_taper q p a (rh_pl_fun f P)`,
  ASM_SMT_TAC[RH_PL_SUP_APPLY; RH_PL_INF_APPLY; RH_PL_SMUL_APPLY; RH_PL_SUB_APPLY;
              RH_PL_CONST_APPLY; RH_PL_ZERO_APPLY;
              RH_RESONANCE_PARAMS_PSI_PL_APPLY; rh_resonance_secant_taper]);;

let RH_RESONANCE_SECANT_PROOF_XPROF = prove
 (`!q p (P:real^2).
        rh_resonance_params q p
        ==> rh_pl_fun (rh_pl_smul (rh_resonance_params_c p) (rh_pl_sup
          (rh_pl_inf (rh_resonance_params_psi_pl q p (rh_pl_mk (\P:real^2.
          P$1))) (rh_pl_smul (rh_resonance_params_b p pow 4) (rh_pl_inf
          (rh_pl_sub (rh_pl_mk (\P:real^2. P$1)) (rh_pl_const (&1 + &0)))
          (rh_pl_sub (rh_pl_const (&q - &0)) (rh_pl_mk (\P:real^2. P$1))))))
          rh_pl_zero)) P = rh_resonance_secant_seed q p P`,
  SIMP_TAC[RH_PL_SMUL_APPLY; RH_RESONANCE_SECANT_PROOF_TAPER;
           RH_RESONANCE_SECANT_PROOF_COORD; rh_resonance_secant_seed]);;

let RH_RESONANCE_SECANT_PROOF_WAVE = prove
 (`!q p (Fp:rh_profile) (P:real^2).
        rh_resonance_params q p
        ==> rh_pl_fun (rh_pl_inf (rh_profile_to_pl Fp) (rh_pl_smul
          (&(rh_resonance_params_k p)) (rh_pl_sup (rh_pl_inf
          (rh_resonance_params_psi_pl q p (rh_pl_smul
          (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2. P$1))))
          (rh_pl_smul (rh_resonance_params_b p pow 4) (rh_pl_inf (rh_pl_sub
          (rh_pl_smul (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2.
          P$1))) (rh_pl_const (&1 + (rh_resonance_params_eta p)))) (rh_pl_sub
          (rh_pl_const (&q - (rh_resonance_params_eta p))) (rh_pl_smul
          (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2. P$1)))))))
          rh_pl_zero))) P =
            min (rh_profile_fun Fp P)
                (&(rh_resonance_params_k p) *
                 rh_resonance_secant_taper q p (rh_resonance_params_eta p)
                   (P$1 / &(rh_resonance_params_k p)))`,
  SIMP_TAC[RH_PL_INF_APPLY; RH_PL_SMUL_APPLY; RH_RESONANCE_SECANT_PROOF_TAPER;
    RH_RESONANCE_SECANT_PROOF_COORD; RH_PROFILE_TO_PL_APPLY; real_div;
    REAL_MUL_SYM]);;

let RH_RESONANCE_SECANT_PROOF_RHO = prove
 (`!q p (P:real^2).
        rh_resonance_params q p
        ==> rh_pl_fun (rh_pl_smul (inv(&(rh_resonance_params_k p))) (rh_pl_sup
          (rh_pl_sup (rh_pl_mk (\P:real^2. P$1)) (rh_pl_neg (rh_pl_mk
          (\P:real^2. P$1)))) (rh_pl_smul (inv(rh_resonance_params_t p + &1))
          (rh_pl_sup (rh_pl_mk (\P:real^2. P$2)) (rh_pl_neg (rh_pl_mk
          (\P:real^2. P$2))))))) P = rh_resonance_secant_rho p P`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_PL_SMUL_APPLY; RH_PL_SUP_APPLY; RH_PL_NEG_APPLY;
    RH_RESONANCE_SECANT_PROOF_COORD; rh_resonance_secant_rho;
    REAL_ARITH `!x. max x (--x) = abs x`; real_div; REAL_MUL_AC]);;

let RH_RESONANCE_SECANT_PROOF_PROBE_TAPER = prove
 (`!q p a (f:pl).
        rh_resonance_params q p /\ &0 <= a /\ rh_pl_fun f (vec 0) = &0
        ==> rh_probes_is_probe (rh_pl_sup (rh_pl_inf (rh_resonance_params_psi_pl
          q p f) (rh_pl_smul (rh_resonance_params_b p pow 4) (rh_pl_inf
          (rh_pl_sub f (rh_pl_const (&1 + a))) (rh_pl_sub (rh_pl_const (&q - a))
          f)))) rh_pl_zero)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_probes_is_probe; RH_RESONANCE_SECANT_PROOF_TAPER;
               RH_RESONANCE_SECANT_TAPER_NONNEG] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `&q` THEN ASM_SIMP_TAC[RH_RESONANCE_SECANT_TAPER_BDD];
    ALL_TAC] THEN
  X_CHOOSE_THEN `lip_r:real` STRIP_ASSUME_TAC
    (SPEC `f:pl` RH_PL_EXISTS_LIPSCHITZ) THEN
  EXISTS_TAC `(&1 + a) / (lip_r + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_pl_fun f (P:real^2) < &1 + a` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`P:real^2`; `vec 0:real^2`]) THEN
    ASM_SMT_TAC[VECTOR_SUB_RZERO; NORM_POS_LE; REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `a:real`; `rh_pl_fun f (P:real^2)`]
    RH_RESONANCE_SECANT_TAPER_NONNEG) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `a:real`; `rh_pl_fun f (P:real^2)`]
    RH_RESONANCE_SECANT_TAPER_POS) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_PROOF_PROBE_X = prove
 (`!q p. rh_resonance_params q p ==> rh_probes_is_probe (rh_pl_smul
   (rh_resonance_params_c p) (rh_pl_sup (rh_pl_inf (rh_resonance_params_psi_pl q
   p (rh_pl_mk (\P:real^2. P$1))) (rh_pl_smul (rh_resonance_params_b p pow 4)
   (rh_pl_inf (rh_pl_sub (rh_pl_mk (\P:real^2. P$1)) (rh_pl_const (&1 + &0)))
   (rh_pl_sub (rh_pl_const (&q - &0)) (rh_pl_mk (\P:real^2. P$1))))))
   rh_pl_zero))`,
  ASM_SMT_TAC[RH_PROBES_IS_PROBE_SMUL; RH_RESONANCE_PARAMS_C_POS;
    RH_RESONANCE_SECANT_PROOF_PROBE_TAPER; RH_RESONANCE_SECANT_PROOF_COORD;
    VEC_COMPONENT]);;

let RH_RESONANCE_SECANT_PROOF_PROBE_WAVE = prove
 (`!q p (Fp:rh_profile).
        rh_resonance_params q p ==> rh_probes_is_probe (rh_pl_inf
          (rh_profile_to_pl Fp) (rh_pl_smul (&(rh_resonance_params_k p))
          (rh_pl_sup (rh_pl_inf (rh_resonance_params_psi_pl q p (rh_pl_smul
          (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2. P$1))))
          (rh_pl_smul (rh_resonance_params_b p pow 4) (rh_pl_inf (rh_pl_sub
          (rh_pl_smul (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2.
          P$1))) (rh_pl_const (&1 + (rh_resonance_params_eta p)))) (rh_pl_sub
          (rh_pl_const (&q - (rh_resonance_params_eta p))) (rh_pl_smul
          (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2. P$1)))))))
          rh_pl_zero)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `rh_resonance_params_eta p`;
                `(rh_pl_smul (inv(&(rh_resonance_params_k p))) (rh_pl_mk
                  (\P:real^2. P$1)))`] RH_RESONANCE_SECANT_PROOF_PROBE_TAPER)
                  THEN
  ASM_SIMP_TAC[RH_RESONANCE_PARAMS_ETA_POS; REAL_LT_IMP_LE; RH_PL_SMUL_APPLY;
    RH_RESONANCE_SECANT_PROOF_COORD; VEC_COMPONENT; REAL_MUL_RZERO;
    rh_probes_is_probe] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_KPOS) THEN
  REWRITE_TAC[RH_PL_INF_APPLY; RH_PL_SMUL_APPLY; RH_PROFILE_TO_PL_APPLY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PROFILE_APPLY_NONNEG; REAL_LE_MUL];
    EXISTS_TAC `&(rh_resonance_params_k p) * c` THEN GEN_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> min x y <= z`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    EXISTS_TAC `e:real` THEN
    ASM_SMT_TAC[RH_PROFILE_APPLY_NONNEG]]);;

let RH_RESONANCE_SECANT_PROOF_X_GE_BASE = prove
 (`!q p (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_params_seed_base q p P <= rh_pl_fun (rh_pl_smul
          (rh_resonance_params_c p) (rh_pl_sup (rh_pl_inf
          (rh_resonance_params_psi_pl q p (rh_pl_mk (\P:real^2. P$1)))
          (rh_pl_smul (rh_resonance_params_b p pow 4) (rh_pl_inf (rh_pl_sub
          (rh_pl_mk (\P:real^2. P$1)) (rh_pl_const (&1 + &0))) (rh_pl_sub
          (rh_pl_const (&q - &0)) (rh_pl_mk (\P:real^2. P$1)))))) rh_pl_zero))
          P`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_SECANT_PROOF_XPROF; rh_resonance_secant_seed;
               rh_resonance_params_seed_base] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_RESONANCE_SECANT_TAPER_EQ THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_MUL; RH_RESONANCE_PARAMS_C_POS; REAL_LT_IMP_LE;
                 RH_RESONANCE_SECANT_TAPER_NONNEG]]);;

let RH_RESONANCE_SECANT_PROOF_WAVE_LE_SEED = prove
 (`!q p (Fp:rh_profile) (P:real^2).
        rh_resonance_params q p
        ==> rh_pl_fun (rh_pl_smul (rh_resonance_params_c p) (rh_pl_inf
          (rh_profile_to_pl Fp) (rh_pl_smul (&(rh_resonance_params_k p))
          (rh_pl_sup (rh_pl_inf (rh_resonance_params_psi_pl q p (rh_pl_smul
          (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2. P$1))))
          (rh_pl_smul (rh_resonance_params_b p pow 4) (rh_pl_inf (rh_pl_sub
          (rh_pl_smul (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2.
          P$1))) (rh_pl_const (&1 + (rh_resonance_params_eta p)))) (rh_pl_sub
          (rh_pl_const (&q - (rh_resonance_params_eta p))) (rh_pl_smul
          (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2. P$1)))))))
          rh_pl_zero)))) P <=
            max (rh_resonance_params_seed_dep q p (rh_resonance_params_k p) P)
                (&0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_PL_SMUL_APPLY; RH_RESONANCE_SECANT_PROOF_WAVE] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_C_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_KPOS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_ETA_POS) THEN
  TRANS_TAC REAL_LE_TRANS
   `rh_resonance_params_c p *
    (&(rh_resonance_params_k p) *
     rh_resonance_secant_taper q p (rh_resonance_params_eta p)
       ((P:real^2)$1 / &(rh_resonance_params_k p)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `&0 < rh_resonance_secant_taper q p (rh_resonance_params_eta p)
           ((P:real^2)$1 / &(rh_resonance_params_k p))` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`q:num`; `p:num#real`; `rh_resonance_params_eta p`;
                  `(P:real^2)$1 / &(rh_resonance_params_k p)`]
      RH_RESONANCE_SECANT_TAPER_NONNEG) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `rh_resonance_secant_taper q p (rh_resonance_params_eta p)
                    ((P:real^2)$1 / &(rh_resonance_params_k p)) = &0` SUBST1_TAC
                      THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= max y (&0)`) THEN
  REWRITE_TAC[rh_resonance_params_seed_dep] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; RH_RESONANCE_SECANT_TAPER_POS]);;

let RH_RESONANCE_SECANT_PROOF_TARGET_LE = prove
 (`!q p (Fp:rh_profile) (P:real^2).
        rh_resonance_params q p /\ rh_aperture_profile (rh_profile_fun Fp) /\
        P IN rh_resonance_secant_target q p
        ==> rh_resonance_secant_depth q p P <=
            min (rh_pl_fun (rh_pl_smul (rh_resonance_params_c p * (&1 +
              rh_resonance_params_sigma p)) (rh_pl_inf (rh_profile_to_pl Fp)
              (rh_pl_smul (&(rh_resonance_params_k p)) (rh_pl_sup (rh_pl_inf
              (rh_resonance_params_psi_pl q p (rh_pl_smul
              (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2. P$1))))
              (rh_pl_smul (rh_resonance_params_b p pow 4) (rh_pl_inf (rh_pl_sub
              (rh_pl_smul (inv(&(rh_resonance_params_k p))) (rh_pl_mk
              (\P:real^2. P$1))) (rh_pl_const (&1 + (rh_resonance_params_eta
              p)))) (rh_pl_sub (rh_pl_const (&q - (rh_resonance_params_eta p)))
              (rh_pl_smul (inv(&(rh_resonance_params_k p))) (rh_pl_mk
              (\P:real^2. P$1))))))) rh_pl_zero)))) P)
                (rh_resonance_params_boost_dep q p P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_KPOS) THEN
  SUBGOAL_THEN `(P:real^2) IN rh_aperture` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_resonance_secant_target; IN_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:real^2) IN rh_resonance_params_boost_region q p`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_TARGET_BAND) THEN
    MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_T_GE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rh_aperture; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[rh_resonance_params_boost_region; IN_ELIM_THM;
                    rh_resonance_secant_band; rh_resonance_slope;
                    IN_REAL_INTERVAL] THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(rh_resonance_params_k p) *
    rh_resonance_params_psi q p ((P:real^2)$1 / &(rh_resonance_params_k p)) <=
      P$1`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_aperture; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[RH_RESONANCE_PARAMS_PSI_UPPER; REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PL_SMUL_APPLY; RH_RESONANCE_SECANT_PROOF_WAVE;
               RH_RESONANCE_SECANT_TAPER_BAND; RH_RESONANCE_PARAMS_ETA_POS;
               REAL_LT_IMP_LE; REAL_LE_REFL] THEN
  SUBGOAL_THEN `rh_profile_fun Fp (P:real^2) = P$1` SUBST1_TAC THENL
   [ASM_MESON_TAC[rh_aperture_profile]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_resonance_params_boost_dep;
    REAL_ARITH `y <= x ==> min x y = y`] THEN
  ASM_SMT_TAC[RH_RESONANCE_SECANT_DEPTH_BOOSTED]);;

let RH_RESONANCE_SECANT_PROOF_Y_WALL_LE = prove
 (`!q p (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_secant_y_wall p P <=
            rh_pl_fun (rh_cell_support (rh_resonance_params_kin p)) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_W_GE) THEN
  SUBGOAL_THEN
   `rh_resonance_params_w p * rh_resonance_secant_y_wall p P <=
    rh_pl_fun (rh_cell_support (rh_resonance_params_kin p)) P`
  MP_TAC THENL
   [ASM_SMT_TAC[rh_resonance_secant_y_wall; REAL_MAX_LMUL_POS;
     RH_RESONANCE_PARAMS_KIN_DIAGONAL; RH_RESONANCE_PARAMS_KCOM_LOWER;
     RH_CELL_SUPPORT_MONO;
     RH_RESONANCE_PARAMS_CELLS; RH_RESONANCE_PARAMS_KCOM_LE_KIN; rh_pl_le;
     RH_CELL_SUPPORT_NONNEG_APPLY];
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= y /\ y <= w * y ==> w * y <= s ==> y <= s`) THEN
    CONJ_TAC THENL [REWRITE_TAC[rh_resonance_secant_y_wall] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; rh_resonance_secant_y_wall]]);;

let RH_RESONANCE_SECANT_PROOF_SIGNAL_IN = prove
 (`!q (Es:idx->bool) (x:idx->int).
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q))
        ==> RESTRICTION Es x IN ring_carrier (rh_probes_signal_ring q Es)`,
  REWRITE_TAC[rh_probes_signal_ring; PRODUCT_RING;
              RESTRICTION_IN_CARTESIAN_PRODUCT]);;

let RH_RESONANCE_SECANT_PROOF_IOTA_IN = prove
 (`!q (Es:idx->bool) (r:A ring) iota has x.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_probes_signal_ring q Es)
        ==> iota x IN ring_carrier r`,
  ASM_SIMP_TAC[rh_probes_depth; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let RH_RESONANCE_SECANT_PROOF_SUB_CANCEL = prove
 (`!q (Es:idx->bool) (x:idx->int) y.
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q) /\
                         y e IN ring_carrier (integer_mod_ring q))
        ==> ring_sub (rh_probes_signal_ring q Es) (RESTRICTION Es x)
              (RESTRICTION Es (\e. ring_sub (integer_mod_ring q) (x e) (y e))) =
            RESTRICTION Es y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_probes_signal_ring; ring_sub; PRODUCT_RING; FUN_EQ_THM;
    RESTRICTION] THEN X_GEN_TAC `e:idx` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(RING_RULE
   `!r x y:int. x IN ring_carrier r /\ y IN ring_carrier r
                ==> ring_add r x (ring_neg r (ring_add r x (ring_neg r y))) =
                  y`) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* Apply an implication whose first hypothesis is one of the assumptions.    *)

let RH_RESONANCE_SECANT_PROOF_ASM_TAC th =
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] th));;

let RH_RESONANCE_SECANT_PROOF_IOTA_RESTRICTION = prove
 (`!q (Es:idx->bool) (r:A ring) iota has (x:idx->int).
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q))
        ==> iota (RESTRICTION Es x) IN ring_carrier r`,
  MESON_TAC[RH_RESONANCE_SECANT_PROOF_IOTA_IN;
            RH_RESONANCE_SECANT_PROOF_SIGNAL_IN]);;

let RH_RESONANCE_SECANT_PROOF_SUPPORT_DEPTH = prove
 (`!q (V:(real^2)view) (r:A ring) iota has K (x:idx->int).
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V /\ rh_cell K /\
        (!e. e IN rh_view_carrier V ==> x e IN ring_carrier (integer_mod_ring
          q)) /\
        rh_view_holds_on (rh_view_center V) K x
        ==> has (iota (RESTRICTION (rh_view_carrier V) x))
                (rh_pl_fun (rh_cell_support K))`,
  ASM_SMT_TAC[rh_probes_depth_supports; RH_RESONANCE_SECANT_PROOF_SIGNAL_IN;
    RH_VIEW_HOLDS_ON_CONGR; RESTRICTION; RH_VIEW_REL_CENTER]);;

let RH_RESONANCE_SECANT_PROOF_TYPED = prove
 (`!q p (V:(real^2)view) n s out.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_resonance_pulse (integer_mod_ring q) p V n s out
        ==> !a e. a < n /\ e IN rh_view_carrier V
                  ==> rh_resonance_setup_y s a e IN
                      ring_carrier (integer_mod_ring q) /\
                      rh_resonance_setup_b s a e IN
                      ring_carrier (integer_mod_ring q) /\
                      out a e IN ring_carrier (integer_mod_ring q)`,
  MESON_TAC[RH_RESONANCE_DERIVED_TYPED_LEMMA; RH_RESONANCE_PULSE_DERIVED;
            RH_RESONANCE_SETUP_DERIVED_B; rh_resonance_setup]);;

let RH_RESONANCE_SECANT_PROOF_SEEDED = prove
 (`!(aty:A->bool) q p (V:(real^2)view) n s (r:A ring) iota has.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V /\
        (!j. j < n
             ==> has (iota (RESTRICTION (rh_view_carrier V)
                                        (rh_resonance_setup_y s j)))
                     (rh_pl_fun (rh_pl_smul (rh_resonance_params_c p) (rh_pl_sup
                       (rh_pl_inf (rh_resonance_params_psi_pl q p (rh_pl_mk
                       (\P:real^2. P$1))) (rh_pl_smul (rh_resonance_params_b p
                       pow 4) (rh_pl_inf (rh_pl_sub (rh_pl_mk (\P:real^2. P$1))
                       (rh_pl_const (&1 + &0))) (rh_pl_sub (rh_pl_const (&q -
                       &0)) (rh_pl_mk (\P:real^2. P$1)))))) rh_pl_zero))))
        ==> rh_resonance_setup_seeded q p V n s iota has`,
  ASM_SMT_TAC[RH_RESONANCE_PROBE_PROPAGATION; RH_PROBES_DEPTH_HAS_MONO;
    RH_RESONANCE_SECANT_PROOF_X_GE_BASE;
    RH_RESONANCE_SECANT_PROOF_IOTA_RESTRICTION; rh_resonance_setup]);;

let RH_RESONANCE_SECANT_PROOF_OUTPUT_DEPTH = prove
 (`!(aty:A->bool) q p (V:(real^2)view) n s (r:A ring) iota has out
    (Fp:rh_profile).
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V /\
        (!j. j < n
             ==> has (iota (RESTRICTION (rh_view_carrier V)
                                        (rh_resonance_setup_y s j)))
                     (rh_pl_fun (rh_pl_smul (rh_resonance_params_c p) (rh_pl_sup
                       (rh_pl_inf (rh_resonance_params_psi_pl q p (rh_pl_mk
                       (\P:real^2. P$1))) (rh_pl_smul (rh_resonance_params_b p
                       pow 4) (rh_pl_inf (rh_pl_sub (rh_pl_mk (\P:real^2. P$1))
                       (rh_pl_const (&1 + &0))) (rh_pl_sub (rh_pl_const (&q -
                       &0)) (rh_pl_mk (\P:real^2. P$1)))))) rh_pl_zero)))) /\
        rh_resonance_pulse (integer_mod_ring q) p V n s out
        ==> !j. j < n
                ==> has (iota (RESTRICTION (rh_view_carrier V) (out j)))
                        (rh_pl_fun (rh_pl_smul (rh_resonance_params_c p)
                          (rh_pl_inf (rh_profile_to_pl Fp) (rh_pl_smul
                          (&(rh_resonance_params_k p)) (rh_pl_sup (rh_pl_inf
                          (rh_resonance_params_psi_pl q p (rh_pl_smul
                          (inv(&(rh_resonance_params_k p))) (rh_pl_mk
                          (\P:real^2. P$1)))) (rh_pl_smul (rh_resonance_params_b
                          p pow 4) (rh_pl_inf (rh_pl_sub (rh_pl_smul
                          (inv(&(rh_resonance_params_k p))) (rh_pl_mk
                          (\P:real^2. P$1))) (rh_pl_const (&1 +
                          (rh_resonance_params_eta p)))) (rh_pl_sub (rh_pl_const
                          (&q - (rh_resonance_params_eta p))) (rh_pl_smul
                          (inv(&(rh_resonance_params_k p))) (rh_pl_mk
                          (\P:real^2. P$1))))))) rh_pl_zero)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_PROOF_SEEDED) THEN
  ASM_REWRITE_TAC[rh_resonance_setup_seeded] THEN
  DISCH_THEN(MP_TAC o SPECL [`rh_resonance_params_k p`;
    `3 * rh_resonance_params_k p`; `out:num->idx->int`]) THEN
  ASM_SIMP_TAC[RH_RESONANCE_PULSE_DERIVED; LE_REFL;
               ARITH_RULE `3 * k <= 4 * k`] THEN
  ASM_SMT_TAC[RH_RESONANCE_SECANT_PROOF_IOTA_RESTRICTION;
    RH_PROBES_DEPTH_HAS_MONO; RH_RESONANCE_SECANT_PROOF_WAVE_LE_SEED;
    RH_RESONANCE_SECANT_PROOF_TYPED; RH_PROBES_DEPTH_HAS_NONNEG]);;

let RH_RESONANCE_SECANT_PROOF_TRANSMITTED = prove
 (`!(aty:A->bool) q p (V:(real^2)view) n s (r:A ring) iota has out
    (Fp:rh_profile).
        prime q /\ rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V /\
        (!j. j < n
             ==> has (iota (RESTRICTION (rh_view_carrier V)
                                        (rh_resonance_setup_y s j)))
                     (rh_pl_fun (rh_pl_smul (rh_resonance_params_c p) (rh_pl_sup
                       (rh_pl_inf (rh_resonance_params_psi_pl q p (rh_pl_mk
                       (\P:real^2. P$1))) (rh_pl_smul (rh_resonance_params_b p
                       pow 4) (rh_pl_inf (rh_pl_sub (rh_pl_mk (\P:real^2. P$1))
                       (rh_pl_const (&1 + &0))) (rh_pl_sub (rh_pl_const (&q -
                       &0)) (rh_pl_mk (\P:real^2. P$1)))))) rh_pl_zero)))) /\
        rh_resonance_pulse (integer_mod_ring q) p V n s out /\
        rh_aperture_profile (rh_profile_fun Fp) /\
        (!j. j < n
             ==> has (iota (RESTRICTION (rh_view_carrier V) (out j)))
                     (rh_pl_fun (rh_pl_smul (rh_resonance_params_c p * (&1 +
                       rh_resonance_params_sigma p)) (rh_pl_inf
                       (rh_profile_to_pl Fp) (rh_pl_smul
                       (&(rh_resonance_params_k p)) (rh_pl_sup (rh_pl_inf
                       (rh_resonance_params_psi_pl q p (rh_pl_smul
                       (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2.
                       P$1)))) (rh_pl_smul (rh_resonance_params_b p pow 4)
                       (rh_pl_inf (rh_pl_sub (rh_pl_smul
                       (inv(&(rh_resonance_params_k p))) (rh_pl_mk (\P:real^2.
                       P$1))) (rh_pl_const (&1 + (rh_resonance_params_eta p))))
                       (rh_pl_sub (rh_pl_const (&q - (rh_resonance_params_eta
                       p))) (rh_pl_smul (inv(&(rh_resonance_params_k p)))
                       (rh_pl_mk (\P:real^2. P$1))))))) rh_pl_zero))))))
        ==> !j. j < n
                ==> has (iota (RESTRICTION (rh_view_carrier V)
                                           (rh_resonance_setup_b s j)))
                        (rh_resonance_secant_depth q p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the difference of the output and b has the boosted depth *)
  MP_TAC(SPEC_ALL RH_RESONANCE_DEPTH_TRANSFER) THEN
  ASM_SIMP_TAC[RH_RESONANCE_SECANT_PROOF_SEEDED] THEN
  DISCH_THEN(LABEL_TAC "diff") THEN
  (* the baseline *)
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `V:(real^2)view`; `n:num`;
    `s:(int)rh_resonance_setup`; `r:A ring`; `iota:(idx->int)->A`;
    `has:A->(real^2->real)->bool`; `rh_resonance_secant_taper q p (&0)`]
    (CONJUNCT1 (SPEC_ALL RH_RESONANCE_PROBE_PROPAGATION))) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[ETA_AX; GSYM rh_resonance_secant_baseline;
    GSYM(REWRITE_RULE[rh_resonance_secant_seed]
          (MATCH_MP RH_RESONANCE_SECANT_PROOF_XPROF th))]) THEN
  ASM_SIMP_TAC[RH_RESONANCE_SECANT_TAPER_LIPSCHITZ;
               REAL_ARITH `abs(x - y) <= b ==> x - y <= b`] THEN
  DISCH_THEN(LABEL_TAC "base") THEN
  (* a name for the depth of the output *)
  MP_TAC(SPECL [`q:num`; `p:num#real`; `Fp:rh_profile`]
    RH_RESONANCE_SECANT_PROOF_TARGET_LE) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_PROOF_PROBE_WAVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ABBREV_TAC(mk_eq(`W:pl`,rand(concl th)))) THEN
  ABBREV_TAC `G = rh_pl_fun (rh_pl_smul
    (rh_resonance_params_c p * (&1 + rh_resonance_params_sigma p)) W)` THEN
  DISCH_THEN(LABEL_TAC "target") THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_PROOF_TYPED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
    RH_RESONANCE_SECANT_PROOF_IOTA_RESTRICTION)) THEN
  (* combine *)
  RH_RESONANCE_SECANT_PROOF_ASM_TAC RH_PROBES_DEPTH_HAS_MONO THEN
  EXISTS_TAC
   `\P. max (max (rh_pl_fun (rh_cell_support (rh_resonance_params_kcom p)) P)
                 (rh_resonance_secant_baseline q p P))
            (min ((G:real^2->real) P)
                 (rh_resonance_params_boost_dep q p P))` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [RH_RESONANCE_SECANT_PROOF_ASM_TAC RH_PROBES_DEPTH_HAS_SUP THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [(* the common wall and the baseline *)
      RH_RESONANCE_SECANT_PROOF_ASM_TAC RH_PROBES_DEPTH_HAS_SUP THEN
      ASM_SIMP_TAC[ETA_AX] THEN
      ASM_SMT_TAC[RH_RESONANCE_SECANT_PROOF_SUPPORT_DEPTH;
        RH_RESONANCE_PARAMS_CELLS; RH_RESONANCE_SETUP_HELD_B; rh_resonance_held];
      (* the transmitted depth *)
      MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`;
        `(out:num->idx->int) j`;
        `rh_resonance_setup_b (s:(int)rh_resonance_setup) j`]
        RH_RESONANCE_SECANT_PROOF_SUB_CANCEL) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUB (el 2 (CONJUNCTS
          (GEN_REWRITE_RULE I [rh_probes_depth] th)))) o
        rand o rator o snd)) THEN
      ASM_SIMP_TAC[RH_RESONANCE_SECANT_PROOF_SIGNAL_IN; RING_SUB] THEN
      DISCH_THEN SUBST1_TAC THEN
      RH_RESONANCE_SECANT_PROOF_ASM_TAC RH_PROBES_DEPTH_HAS_SUB THEN
      ASM_SIMP_TAC[RING_SUB; ETA_AX]];
    ASM_SMT_TAC[RH_RESONANCE_SECANT_DEPTH_WALL; rh_resonance_secant_wall;
      RH_RESONANCE_PARAMS_KCOM_HORIZONTAL; RH_CELL_SUPPORT_NONNEG_APPLY;
      RH_RESONANCE_PARAMS_CELLS; RH_RESONANCE_SECANT_DEPTH_BASELINE]]);;

let RH_RESONANCE_SECANT_PROOF_LANE_GROUP = prove
 (`!q n. rh_probes_vector_group q {i:num | i < n} = rh_resonance_lane_group q
   n`,
  REWRITE_TAC[rh_probes_vector_group; rh_resonance_lane_group;
              rh_reflection_mirror_words; ixpow; rh_reflection_mirror_word_code;
              rh_reflection_mirror_word_of]);;

let RH_RESONANCE_SECANT_PROOF_LANE_SIGNAL = prove
 (`!n (x:idx->num->int).
        rh_probes_vector_signal {i:num | i < n} x =
        (\e. rh_resonance_lane_code n (\i. x e i))`,
  REWRITE_TAC[rh_probes_vector_signal; rh_resonance_lane_code;
              rh_reflection_mirror_word_code]);;

let RH_RESONANCE_SECANT_PROOF_BATCH_UNION = prove
 (`!q (Es:idx->bool) X Y.
        X IN rh_probes_batch q Es /\ Y IN rh_probes_batch q Es
        ==> X UNION Y IN rh_probes_batch q Es`,
  REWRITE_TAC[rh_probes_batch; IN_ELIM_THM; IN_UNION] THEN MESON_TAC[]);;

let RH_RESONANCE_SECANT_PROOF_BATCH_EMPTY = prove
 (`!q (Es:idx->bool). {} IN rh_probes_batch q Es`,
  REWRITE_TAC[rh_probes_batch; IN_ELIM_THM; NOT_IN_EMPTY]);;

let RH_RESONANCE_SECANT_PROOF_RADIAL_ZERO = prove
 (`rh_radial_integral (\P:real^2. &0) = &0`,
  REWRITE_TAC[rh_radial_integral; REAL_MUL_RZERO; LIFT_NUM; INTEGRAL_0;
              DROP_VEC; COND_ID]);;

let RH_RESONANCE_SECANT_PROOF_ADD_X = prove
 (`!q p (V:(real^2)view) n s (dr:(((idx->int)#pl)->bool)->A ring)
   (di:(((idx->int)#pl)->bool)->(idx->int)->A)
   (dh:(((idx->int)#pl)->bool)->A->(real^2->real)->bool)
   (cost:(((idx->int)#pl)->bool)->real) B.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_tariff q V dr di dh cost /\
        B IN rh_probes_batch q (rh_view_carrier (V:(real^2)view)) /\
          rh_probes_good B
        ==> cost ((rh_probes_single_band (rh_view_carrier (V:(real^2)view))
          {i:num | i < n} (\e:idx i:num. rh_resonance_setup_y
          (s:(int)rh_resonance_setup) i e) (rh_pl_smul (rh_resonance_params_c p)
          (rh_pl_sup (rh_pl_inf (rh_resonance_params_psi_pl q p (rh_pl_mk
          (\P:real^2. P$1))) (rh_pl_smul (rh_resonance_params_b p pow 4)
          (rh_pl_inf (rh_pl_sub (rh_pl_mk (\P:real^2. P$1)) (rh_pl_const (&1 +
          &0))) (rh_pl_sub (rh_pl_const (&q - &0)) (rh_pl_mk (\P:real^2.
          P$1)))))) rh_pl_zero))) UNION B) <= cost B + &n *
          rh_resonance_secant_charge q p`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[UNION_COMM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_resonance_setup]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_PROOF_XPROF) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_PROOF_PROBE_X) THEN
  FIRST_ASSUM(fun th -> ABBREV_TAC(mk_eq(`X0:pl`,
    rand(concl(MATCH_MP RH_RESONANCE_SECANT_PROOF_PROBE_X th))))) THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`B:((idx->int)#pl)->bool`; `X0:pl`; `rh_resonance_secant_y_wall p`;
    `{i:num | i < n}`;
    `\e:idx i:num. rh_resonance_setup_y (s:(int)rh_resonance_setup) i e`] o
   MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_PROBES_TARIFF_INC_BAND)) THEN
  ASM_REWRITE_TAC[CARD_NUMSEG_LT; GSYM rh_resonance_secant_bill; ETA_AX;
                  GSYM rh_resonance_secant_charge] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM;
               RH_RESONANCE_SECANT_MEASURABLE_Y_WALL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_resonance_secant_y_wall] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `B:((idx->int)#pl)->bool` o CONJUNCT1 o
    GEN_REWRITE_RULE I [rh_probes_tariff]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
    RH_RESONANCE_SECANT_PROOF_IOTA_RESTRICTION)) THEN
  RH_RESONANCE_SECANT_PROOF_ASM_TAC RH_PROBES_DEPTH_HAS_MONO THEN
  EXISTS_TAC `rh_pl_fun (rh_cell_support (rh_resonance_params_kin p))` THEN
  ASM_SMT_TAC[RH_RESONANCE_SECANT_PROOF_Y_WALL_LE;
    RH_RESONANCE_SECANT_PROOF_SUPPORT_DEPTH; rh_resonance_held;
    RH_RESONANCE_PARAMS_CELLS; RH_PROBES_TARIFF_SUPPORTS]);;

let RH_RESONANCE_SECANT_PROOF_PROBE_NONNEG = prove
 (`!f:pl. rh_probes_is_probe f ==> !P. &0 <= rh_pl_fun f P`,
  SIMP_TAC[rh_probes_is_probe]);;

let RH_RESONANCE_SECANT_PROOF_REQ = prove
 (`!q (V:(real^2)view) (dr:(((idx->int)#pl)->bool)->A ring)
   (di:(((idx->int)#pl)->bool)->(idx->int)->A)
   (dh:(((idx->int)#pl)->bool)->A->(real^2->real)->bool)
   (cost:(((idx->int)#pl)->bool)->real) X (x:num->idx->int) f n.
        rh_probes_tariff q V dr di dh cost /\
        X IN rh_probes_batch q (rh_view_carrier V) /\
        rh_probes_single_band (rh_view_carrier V) {i:num | i < n}
          (\e:idx i:num. x i e) f SUBSET X
        ==> !j. j < n
                ==> dh X (di X (RESTRICTION (rh_view_carrier V) (x j)))
                       (rh_pl_fun f)`,
  ASM_SMT_TAC[RH_PROBES_TARIFF_REQUEST_BAND; ETA_AX]);;

let RH_RESONANCE_SECANT_PROOF_FINISH = prove
 (`!q p. rh_radial_integral
          (\P. if &1 <= rh_resonance_secant_rho p P /\
                  rh_resonance_secant_rho p P <= &q
               then max ((vector[-- &1; &1]:real^2) dot P -
                         rh_resonance_secant_depth q p P) (&0)
               else &0) =
         rh_resonance_secant_finish q p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_secant_finish] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `P:real^2` THEN
  REWRITE_TAC[rh_resonance_secant_shell; IN_ELIM_THM; IN_REAL_INTERVAL;
              rh_resonance_secant_deficit; DOT_2; VECTOR_2] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let RH_RESONANCE_PULSE_SATURATION = prove
 (`!q (p:num#real) tau n (V:(real^2)view) s (out:num->idx->int)
     (J:plane_price_int) prof.
        prime q /\ rh_resonance_params q p /\
        &1000 * &q pow 2 <= rh_resonance_params_b p /\
        inv(rh_resonance_params_b p) <= tau /\ tau <= &1 /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_resonance_pulse (integer_mod_ring q) p V n s out /\
        rh_cold_price (integer_mod_ring q) J /\
        rh_resonance_setup_mirror_budget q p V n s J /\
        rh_aperture_profile (rh_profile_fun prof)
        ==> &n * ((tau * rh_aperture_mass) * log(&q) -
                  inv(rh_resonance_params_b p)) <=
            rh_cold_price_read_cost (integer_mod_ring q) J
              (rh_resonance_lane_group q n) V
              (\e. rh_resonance_lane_code n (\i. out i e))
              (rh_profile_scale tau prof)`,
  MAP_EVERY X_GEN_TAC [`q:num`; `p:num#real`; `tu:real`; `n:num`;
    `V:(real^2)view`; `s:(int)rh_resonance_setup`; `out:num->idx->int`;
    `J:plane_price_int`; `Fp:rh_profile`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `J:plane_price_int`;
                `V:(real^2)view`] RH_PROBES_RULEBOOK) THEN
  ASM_REWRITE_TAC[rh_probes_rules; LEFT_IMP_EXISTS_THM] THEN
  REPLICATE_TAC 3 GEN_TAC THEN
  X_GEN_TAC `cost:(((idx->int)#pl)->bool)->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tariff")
    (CONJUNCTS_THEN2 (LABEL_TAC "read") (LABEL_TAC "budget"))) THEN
  USE_THEN "tariff" (fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [rh_probes_tariff] th) in
    LABEL_TAC "depth" (el 0 l) THEN ASSUME_TAC(el 4 l) THEN
    LABEL_TAC "convex" (el 7 l)) THEN
  USE_THEN "tariff" (ASSUME_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] RH_PROBES_TARIFF_SUPPORTS)) THEN
  SUBGOAL_THEN
   `&0 <= rh_resonance_params_c p /\
    &0 <= rh_resonance_params_c p * (&1 + rh_resonance_params_sigma p) /\
    &0 <= tu`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_C_POS; RH_RESONANCE_PARAMS_SIGMA_POS;
     REAL_LE_MUL; REAL_LE_INV_EQ];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_PROOF_TYPED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the lemmas about the two probes, then names for the probes: X0 for the  *)
  (* conditioning probe, WI for the taper of the wave, BX for the batch of   *)
  (* the conditioning probes                                                 *)
  MAP_EVERY (fun th -> MP_TAC(SPECL [`q:num`; `p:num#real`; `V:(real^2)view`;
                                     `n:num`; `s:(int)rh_resonance_setup`] th))
   [INST_TYPE [`:((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)`,`:A`]
      RH_RESONANCE_SECANT_PROOF_ADD_X;
    ISPEC `(:((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int))`
      RH_RESONANCE_SECANT_PROOF_OUTPUT_DEPTH;
    ISPEC `(:((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int))`
      RH_RESONANCE_SECANT_PROOF_TRANSMITTED] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_PROOF_PROBE_WAVE) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_PROOF_PROBE_X) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ABBREV_TAC(mk_eq(`X0:pl`,rand(concl th)))) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ABBREV_TAC(mk_eq(`WI:pl`,rand(rand(concl th))))) THEN
  ABBREV_TAC `BX = rh_probes_single_band (rh_view_carrier (V:(real^2)view))
    {i:num | i < n} (\e:idx i:num. rh_resonance_setup_y
    (s:(int)rh_resonance_setup) i e) X0` THEN
  DISCH_THEN(LABEL_TAC "trans") THEN DISCH_THEN(LABEL_TAC "outD") THEN
  DISCH_THEN(fun th -> USE_THEN "tariff" (LABEL_TAC "addX" o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] th))) THEN
  SUBGOAL_THEN
   `BX IN rh_probes_batch q (rh_view_carrier (V:(real^2)view)) /\
    rh_probes_good BX`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "BX" THEN
    ASM_SIMP_TAC[RH_PROBES_SINGLE_BAND_BATCH; RH_PROBES_GOOD_SINGLE_BAND;
                 FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "depth" (MP_TAC o SPEC `BX:((idx->int)#pl)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC RH_RESONANCE_SECANT_PRICE_SECANT THEN
  EXISTS_TAC `\t. (cost:(((idx->int)#pl)->bool)->real) (BX UNION
    rh_probes_single_band (rh_view_carrier (V:(real^2)view)) {i:num | i < n}
    (\e:idx i:num. (out:num->idx->int) i e)
    (rh_pl_smul t (rh_pl_inf (rh_profile_to_pl Fp) WI)))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    (* the base scale is free over the conditioning probe *)
    TRANS_TAC REAL_LE_TRANS `(cost:(((idx->int)#pl)->bool)->real) BX` THEN
    CONJ_TAC THENL
     [USE_THEN "tariff" (fun th -> MP_TAC(ISPECL
       [`BX:((idx->int)#pl)->bool`;
        `rh_pl_smul (rh_resonance_params_c p)
           (rh_pl_inf (rh_profile_to_pl Fp) WI)`;
        `rh_pl_fun (rh_pl_smul (rh_resonance_params_c p)
           (rh_pl_inf (rh_profile_to_pl Fp) WI))`;
        `{i:num | i < n}`; `\e:idx i:num. (out:num->idx->int) i e`]
       (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_PROBES_TARIFF_INC_BAND)
                 th))) THEN
      REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_ADD_RID;
                  REAL_ARITH `max (&0) (&0) = &0`;
                  RH_RESONANCE_SECANT_PROOF_RADIAL_ZERO] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; RH_PROBES_IS_PROBE_SMUL; IN_ELIM_THM;
                   ETA_AX; RH_RESONANCE_SECANT_PROOF_PROBE_NONNEG;
                   RH_RESONANCE_SECANT_ACCOUNTING_MEAS; RH_PL_CONTINUOUS] THEN
      USE_THEN "outD" RH_RESONANCE_SECANT_PROOF_ASM_TAC THEN
      ASM_SIMP_TAC[] THEN
      RH_RESONANCE_SECANT_PROOF_ASM_TAC RH_RESONANCE_SECANT_PROOF_REQ THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ASM_SMT_TAC[UNION_EMPTY; RH_RESONANCE_SECANT_PROOF_BATCH_EMPTY;
                  RH_PROBES_GOOD_EMPTY]];
    (* the completion at the boosted scale *)
    ABBREV_TAC `Z = BX UNION
      rh_probes_single_band (rh_view_carrier (V:(real^2)view)) {i:num | i < n}
      (\e:idx i:num. (out:num->idx->int) i e)
      (rh_pl_smul (rh_resonance_params_c p * (&1 + rh_resonance_params_sigma p))
                  (rh_pl_inf (rh_profile_to_pl Fp) WI))` THEN
    SUBGOAL_THEN
     `Z IN rh_probes_batch q (rh_view_carrier (V:(real^2)view)) /\
      rh_probes_good Z`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "Z" THEN
      ASM_SIMP_TAC[RH_RESONANCE_SECANT_PROOF_BATCH_UNION; RH_PROBES_GOOD_UNION;
                   RH_PROBES_SINGLE_BAND_BATCH; RH_PROBES_GOOD_SINGLE_BAND;
                   RH_PROBES_IS_PROBE_SMUL; FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "depth" (MP_TAC o SPEC `Z:((idx->int)#pl)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [rh_resonance_setup_mirror_budget]) THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    REMOVE_THEN "budget" (MP_TAC o SPECL
     [`Z:((idx->int)#pl)->bool`; `{i:num | i < n}`;
      `\e:idx i:num. rh_resonance_setup_b (s:(int)rh_resonance_setup) i e`;
      `rh_resonance_secant_depth q p`; `vector[-- &1; &1]:real^2`;
      `rh_pl_smul (inv(&(rh_resonance_params_k p))) (rh_pl_sup (rh_pl_sup
        (rh_pl_mk (\P:real^2. P$1)) (rh_pl_neg (rh_pl_mk (\P:real^2. P$1))))
        (rh_pl_smul (inv(rh_resonance_params_t p + &1)) (rh_pl_sup (rh_pl_mk
        (\P:real^2. P$2)) (rh_pl_neg (rh_pl_mk (\P:real^2. P$2))))))`]) THEN
    ASM_SIMP_TAC[RH_RESONANCE_SECANT_PROOF_LANE_SIGNAL; CARD_NUMSEG_LT;
                 RH_RESONANCE_SECANT_PROOF_RHO;
                 RH_RESONANCE_SECANT_PROOF_FINISH;
                 FINITE_NUMSEG_LT; RH_RESONANCE_SECANT_MEASURABLE_DEPTH;
                 RH_RESONANCE_SECANT_DEPTH_NONNEG; IN_ELIM_THM; ETA_AX;
                 rh_pl_homog; RH_RESONANCE_SECANT_RHO_SMUL;
                 RH_RESONANCE_SECANT_RHO_POS] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "trans" RH_RESONANCE_SECANT_PROOF_ASM_TAC THEN
    MAP_EVERY EXISTS_TAC [`out:num->idx->int`; `Fp:rh_profile`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN
    RH_RESONANCE_SECANT_PROOF_ASM_TAC RH_RESONANCE_SECANT_PROOF_REQ THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Z" THEN REWRITE_TAC[SUBSET_UNION];
    (* the finite read pays for the unconditioned output probes *)
    USE_THEN "addX" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_PROBES_SINGLE_BAND_BATCH; RH_PROBES_GOOD_SINGLE_BAND;
                   RH_PROBES_IS_PROBE_SMUL; FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= r ==> a <= b + c ==> a <= r + c`) THEN
    REWRITE_TAC[GSYM RH_RESONANCE_SECANT_PROOF_LANE_GROUP;
                GSYM RH_RESONANCE_SECANT_PROOF_LANE_SIGNAL] THEN
    USE_THEN "read" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RH_PROBES_IS_PROBE_SMUL;
                 RH_PL_SMUL_APPLY; RH_PL_INF_APPLY; RH_PROFILE_TO_PL_APPLY;
                 RH_PROFILE_SCALE_APPLY] THEN
    ASM_SMT_TAC[REAL_LE_LMUL]]);;
