(* ========================================================================= *)
(* The two stages of a scaled model that are quotients of a shape (the ghost *)
(* stage R / p^n at the frequencies kappa p^s, the main stage W_k(R / p) at  *)
(* the frequency kappa / p^(2n)), the base probe on the main stage, the      *)
(* ghost reading supplied by a main reading, and the action of Teichmuller   *)
(* elements of sections on the base probe.                                   *)
(*                                                                           *)
(*   BEAL_JETS_BUILD_ENOUGH, BEAL_JETS_BUILD_LOW_ENOUGH                      *)
(*                               bounds for the energy of a budget           *)
(*   BEAL_JETS_BUILD_HIGH        the ghost stage looks at higher frequencies *)
(*                               than the main stage                         *)
(*   BEAL_JETS_BUILD_DEEP        before coefficient extension, the main      *)
(*                               frame at an intermediate precision m        *)
(*   beal_jets_build_base k v kappa Z b si g                                 *)
(*                               the base probe (BEAL_JETS_BUILD_BASE: a     *)
(*                               bounded probe)                              *)
(*   BEAL_JETS_BUILD_HAS_LATE    a main reading supplies a ghost reading     *)
(*   BEAL_JETS_BUILD_BASE_TEICH  the action of Teichmuller elements of       *)
(*                               sections on the base probe                  *)
(*                                                                           *)
(* Encoding (Beal/beal_jets_stage_rings.ml, Beal/beal_jets_project.ml).      *)
(* - A scaled model is Z:beal_sm with the hypotheses beal_sm_scaled_model k  *)
(*   v kappa Z, beal_sm_window_laws k v kappa Z and &0 < kappa; p is         *)
(*   tr_arith_fin_place_res_prime k v; a budget of p is b:beal_budget, with  *)
(*   the hypothesis beal_jets_budget p b where one of its conditions is      *)
(*   used.                                                                   *)
(* - A precision (a natural number) is m (k is the field).                   *)
(* - BEAL_JETS_BUILD_HIGH and BEAL_JETS_BUILD_DEEP state that the predicate  *)
(*   beal_jets_build_project holds of the data: the shape Beal_shape_id      *)
(*   resp. Beal_shape_witt p m, the family as the partial application        *)
(*   beal_jets_build_q k v Z b resp. beal_jets_build_t k v Z m, and the map  *)
(*   beal_jets_build_mk k v Z b resp. beal_jets_build_wmap k v Z m. The      *)
(*   heights of the two stages are beal_jets_build_project_heights of these  *)
(*   data.                                                                   *)
(* - beal_jets_build_base is the heights of the main stage at the precision  *)
(*   beal_jets_budget_n b: a constant, with kappa as an argument (it enters  *)
(*   the frequency).                                                         *)
(* - C_p and the place datum (e,av): as Beal/beal_jets_witt_scale.ml; the    *)
(*   element of C_p in BEAL_JETS_BUILD_BASE_TEICH is zz. The additive map    *)
(*   of that theorem, the multiplication by the Teichmuller element of a     *)
(*   section, is \z y. ring_mul T (beal_jets_build_teich k v Z n z (sec)) y  *)
(*   (n is beal_jets_budget_n b, T the ring beal_jets_build_t k v Z n z,     *)
(*   sec the section beal_sm_sec k v e av Z zz z).                           *)
(* - In BEAL_JETS_BUILD_BASE_TEICH the strip g is f lowered by (&p pow (2 *  *)
(*   n) * --(log (pbeal_cnorm av zz))) / r and cut off at &0 (log: zz is not *)
(*   zero).                                                                  *)
(* - BEAL_JETS_BUILD_ENOUGH and BEAL_JETS_BUILD_LOW_ENOUGH are stated for    *)
(*   every prime p and budget of p (no place is involved).                   *)
(* Lemmas: BEAL_JETS_BASE_HAS_TAP (what a tap supplies), _MUL_HOM,           *)
(* _HOM_COMPOSE,                                                             *)
(* _RING_GROUPS, _PROJECT_PULL_MAP (the pull of the heights of a stage       *)
(* along the descent of an additive map of the shape).                       *)
(* Inputs: Beal/beal_jets_stage_rings.ml, Beal/beal_jets_project.ml,         *)
(* Beal/beal_jets_witt_scale.ml.                                             *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_stage_rings.ml";;
needs "Beal/beal_jets_project.ml";;
needs "Beal/beal_jets_witt_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: what a tap or a window supplies, multipliers as additive maps,    *)
(* the family of additive groups of a family of finite rings.                *)
(* ------------------------------------------------------------------------- *)

(* a value supplied by a tap is typed and sits at the site of the tap *)
let BEAL_JETS_BASE_HAS_TAP = prove
 (`!(L:beal_series) si X a W x.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_world_has W (beal_pc_probe_tap L si X a) x
        ==> beal_pc_world L W /\
            beal_pc_val (\i. group_carrier (X i)) x /\
            beal_pc_world_typed L W si x /\
            beal_pc_world_at L W a x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_WITT_VIEW_HAS_TAP) THEN
  ASM_SIMP_TAC[beal_pc_val]);;

(* the multiplication by c on the left is an additive map *)
let BEAL_JETS_BASE_MUL_HOM = prove
 (`!(r:A ring) c.
        c IN ring_carrier r
        ==> group_homomorphism (ring_additive_group r,ring_additive_group r)
                               (\y. ring_mul r c y)`,
  SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
           RING_MUL; RING_ADD_LDISTRIB]);;

(* the composition of additive maps, written with a lambda *)
let BEAL_JETS_BASE_HOM_COMPOSE = prove
 (`!(G1:A group) (G2:B group) (G3:C group) f g.
        group_homomorphism (G1,G2) f /\ group_homomorphism (G2,G3) g
        ==> group_homomorphism (G1,G3) (\c. g (f c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF]);;

(* the additive groups of a family of finite rings *)
let BEAL_JETS_BASE_RING_GROUPS = prove
 (`!(Y:I->(idx)ring).
        (!z. FINITE (ring_carrier (Y z)))
        ==> beal_pc_groups (\z. ring_additive_group (Y z))`,
  SIMP_TAC[beal_pc_groups; RING_ADDITIVE_GROUP;
           ABELIAN_RING_ADDITIVE_GROUP]);;

(* The pull of the heights of a stage along an additive map h that is the    *)
(* descent of an additive map h' of the shape (the first half of the proof   *)
(* of BEAL_JETS_BUILD_BASE_TEICH).                                           *)
let BEAL_JETS_BASE_PROJECT_PULL_MAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q si f g h h'.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q /\
        beal_jets_strip b f /\ beal_jets_strip b g /\
        (!z. group_homomorphism
               (ring_additive_group (Y z),ring_additive_group (Y z)) (h z)) /\
        (!z. group_homomorphism
               (beal_prof_shape_xgroup S (beal_sm_r Z z),
                beal_prof_shape_xgroup S (beal_sm_r Z z)) (h' z)) /\
        (!z c. c IN beal_prof_shape_x S (beal_sm_r Z z)
               ==> h z (q z c) = q z (h' z c)) /\
        beal_pc_probe_pull (beal_sm_series Z) si
          (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
          (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
          (beal_sm_win Z si S (&0) (\r. f (r / a))) (vec 0) h' =
        beal_sm_win Z si S (&0) (\r. g (r / a))
        ==> beal_pc_b_probe_pull (beal_sm_series Z) si
              (\z. ring_additive_group (Y z))
              (\z. ring_additive_group (Y z))
              (beal_jets_build_project_heights Z a S Y q si f) h =
            beal_jets_build_project_heights Z a S Y q si g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `\z:beal_sm_iota. ring_additive_group (Y z:(idx)ring)`;
    `beal_pc_b_probe_pull (beal_sm_series (Z:beal_sm)) si
       (\z. ring_additive_group (Y z)) (\z. ring_additive_group (Y z))
       (beal_jets_build_project_heights Z a S Y q si f) h`;
    `beal_jets_build_project_heights (Z:beal_sm) a S Y q si g`;
    `q:beal_sm_iota->idx->idx`] BEAL_PC_B_PROBE_PULL_INJ) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL; BEAL_JETS_BUILD_PROJECT_HEIGHTS;
               EVENTUALLY_TRUE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_PULL; BEAL_JETS_BUILD_PROJECT_HEIGHTS] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `\z:beal_sm_iota. ring_additive_group (Y z:(idx)ring)`;
    `beal_jets_build_project_heights (Z:beal_sm) a S Y q si f`;
    `\z c. (h:beal_sm_iota->idx->idx) z ((q:beal_sm_iota->idx->idx) z c)`;
    `\z c. (q:beal_sm_iota->idx->idx) z ((h':beal_sm_iota->idx->idx) z c)`]
    BEAL_PC_B_PROBE_PULL_CONGR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_BUILD_PROJECT_HEIGHTS] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_BASE_HOM_COMPOSE THEN
      EXISTS_TAC `ring_additive_group ((Y:beal_sm_iota->(idx)ring) i)` THEN
      ASM_REWRITE_TAC[ETA_AX];
      GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_BASE_HOM_COMPOSE THEN
      EXISTS_TAC
       `beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) i)` THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
      ASM_SIMP_TAC[BEAL_PROF_SHAPE_XGROUP]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `\z:beal_sm_iota. ring_additive_group (Y z:(idx)ring)`;
    `beal_jets_build_project_heights (Z:beal_sm) a S Y q si f`;
    `q:beal_sm_iota->idx->idx`;
    `h':beal_sm_iota->idx->idx`] BEAL_PC_B_PROBE_PULL_PULL) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_PROJECT_HEIGHTS;
               BEAL_JETS_BUILD_PROJECT_PULL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[beal_pc_b_probe_pull]);;

(* ------------------------------------------------------------------------- *)
(* The two stages, the base probe, the action of Teichmuller elements.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_BUILD_ENOUGH = prove
 (`!(p:num) b (s:num).
        prime p /\ beal_jets_budget p b /\ s <= beal_jets_budget_shifts b
        ==> &p pow s * beal_jets_budget_energy b <=
            &(beal_jets_budget_n b) * log(&p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_BUDGET_ENOUGH) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_LOG_PRIME_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `&p pow (beal_jets_budget_shifts b) * beal_jets_budget_energy b` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&d * log(&p)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LE]]);;

(* The ghost stage looks at higher frequencies than the main stage *)
let BEAL_JETS_BUILD_HIGH = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        s <= beal_jets_budget_shifts b
        ==> beal_jets_build_project Z b
              (kappa * &(tr_arith_fin_place_res_prime k v) pow s)
              Beal_shape_id
              (beal_jets_build_q k v Z b) (beal_jets_build_mk k v Z b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  SUBGOAL_THEN
   `&0 < kappa * &(tr_arith_fin_place_res_prime (k:K ring) v) pow s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_BUILD_MK) THEN
  ASM_REWRITE_TAC[beal_jets_build_project; BEAL_PROF_SHAPE_ID_X] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_MESON_TAC[ring_epimorphism];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:beal_sm_iota`) THEN
    REWRITE_TAC[ring_epimorphism] THEN ASM SET_TAC[];
    EXISTS_TAC `Beal_shape_bilin_mul` THEN
    REWRITE_TAC[BEAL_PROF_SHAPE_MUL; BEAL_PROF_SHAPE_ID_XOPS] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:beal_sm_iota`) THEN
    REWRITE_TAC[ring_epimorphism; ring_homomorphism] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP BEAL_SM_VIEW_FULL th)]) THEN
  MATCH_MP_TAC BEAL_SM_HAS_VIEW_SCALAR_KERNEL THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`; `beal_jets_budget_n b`] THEN
  ASM_REWRITE_TAC[BEAL_CUT_FULL_I; BEAL_CONE_UP_ZERO] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_BUILD_RADIAL_STRIP THEN ASM_SMT_TAC[];
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_JETS_BUILD_ENERGY_STRIP THEN
    EXISTS_TAC `beal_jets_budget_energy b` THEN
    ASM_REWRITE_TAC[beal_jets_strip_low] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_JETS_STRIP_LOW]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC BEAL_JETS_BUILD_ENOUGH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_WITT_VIEW_HAS_TAP) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES; BEAL_JETS_WITT_VIEW_GROUPS_ID;
               RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN ASM_SMT_TAC[BEAL_JETS_BUILD_MK_EQ_ZERO]);;

let BEAL_JETS_BUILD_LOW_ENOUGH = prove
 (`!(p:num) kappa b (m:num).
        prime p /\ &0 < kappa /\ beal_jets_budget p b /\
        m <= beal_jets_budget_n b
        ==> kappa / &p pow (2 * beal_jets_budget_n b) *
            beal_jets_budget_energy b <=
            kappa * (log(&p) / &p pow m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b:beal_budget`; `0`] BEAL_JETS_BUILD_ENOUGH) THEN
  ASM_REWRITE_TAC[LE_0; real_pow; REAL_MUL_LID] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_LOG_PRIME_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  SUBGOAL_THEN `&(beal_jets_budget_n b) <= &p pow (beal_jets_budget_n b)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC LT_IMP_LE THEN MATCH_MP_TAC LTE_TRANS THEN
    EXISTS_TAC `2 EXP (beal_jets_budget_n b)` THEN
    REWRITE_TAC[LT_POW2_REFL] THEN
    MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_SIMP_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &p pow m /\ &0 < &p pow (beal_jets_budget_n b) /\
                &p pow m <= &p pow (beal_jets_budget_n b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_POW_MONO; REAL_LT_IMP_LE;
                 REAL_ARITH `&1 < x ==> &0 < x`];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `a / b * c:real = a * (c / b)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  ASM_SIMP_TAC[RAT_LEMMA4; REAL_POW_LT; REAL_ARITH `&1 < x ==> &0 < x`] THEN
  REWRITE_TAC[MULT_2; REAL_POW_ADD] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&p pow (beal_jets_budget_n b) * log(&p)) *
              &p pow (beal_jets_budget_n b)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(beal_jets_budget_n b) * log(&p)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* Before coefficient extension, the main frame at an intermediate           *)
(* precision m                                                               *)
let BEAL_JETS_BUILD_DEEP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (m:num).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        m <= beal_jets_budget_n b
        ==> beal_jets_build_project Z b
              (kappa / &(tr_arith_fin_place_res_prime k v) pow
                       (2 * beal_jets_budget_n b))
              (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m)
              (beal_jets_build_t k v Z m) (beal_jets_build_wmap k v Z m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  SUBGOAL_THEN
   `&0 < kappa / &(tr_arith_fin_place_res_prime (k:K ring) v) pow
                 (2 * beal_jets_budget_n b)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_jets_build_project] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_BUILD_WMAP];
    ASM_SMT_TAC[BEAL_JETS_BUILD_WMAP_SURJ];
    EXISTS_TAC
     `Beal_shape_bilin_witt_mul (tr_arith_fin_place_res_prime (k:K ring) v)
                                m` THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_MUL_OP] THEN
    ASM_SMT_TAC[BEAL_JETS_BUILD_WMAP_MUL];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP BEAL_SM_VIEW_FULL th)]) THEN
  MATCH_MP_TAC BEAL_SM_HAS_VIEW_WITT_KERNEL THEN
  EXISTS_TAC `kappa:real` THEN
  ASM_REWRITE_TAC[BEAL_CUT_FULL_I; BEAL_CONE_UP_ZERO] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_BUILD_RADIAL_STRIP THEN ASM_SMT_TAC[];
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_JETS_BUILD_ENERGY_STRIP THEN
    EXISTS_TAC `beal_jets_budget_energy b` THEN
    ASM_REWRITE_TAC[beal_jets_strip_low] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_JETS_STRIP_LOW]; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_JETS_BUILD_LOW_ENOUGH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_WITT_VIEW_HAS_TAP) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES; BEAL_SM_SHAPE_GROUPS;
               BEAL_PROF_SHAPE_XGROUP] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `m:num`; `z:beal_sm_iota`] BEAL_JETS_BUILD_WMAP_EQ_ZERO) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]));;

(* The base probe: the heights of the main stage (BEAL_JETS_BUILD_DEEP) at   *)
(* the precision beal_jets_budget_n b                                        *)
let beal_jets_build_base = new_definition
 `beal_jets_build_base (k:K ring) (v:K->bool) (kappa:real) (Z:beal_sm)
                       (b:beal_budget) (si:beal_sector) (g:real->real) =
    beal_jets_build_project_heights Z
      (kappa / &(tr_arith_fin_place_res_prime k v) pow
               (2 * beal_jets_budget_n b))
      (Beal_shape_witt (tr_arith_fin_place_res_prime k v)
                       (beal_jets_budget_n b))
      (beal_jets_build_t k v Z (beal_jets_budget_n b))
      (beal_jets_build_wmap k v Z (beal_jets_budget_n b)) si g`;;

(* the base probe is a bounded probe *)
let BEAL_JETS_BUILD_BASE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe (beal_sm_series Z) si
              (\z. ring_additive_group
                     (beal_jets_build_t k v Z (beal_jets_budget_n b) z))
              (beal_jets_build_base k v kappa Z b si g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_build_base] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_PROJECT_HEIGHTS THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`] THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_DEEP; LE_REFL] THEN
  ASM_MESON_TAC[BEAL_JETS_BUILD_T]);;

(* A main reading supplies a ghost reading *)
let BEAL_JETS_BUILD_HAS_LATE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) si g W x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g /\
        beal_pc_world_has W (beal_jets_build_base k v kappa Z b si g) x
        ==> beal_pc_world_has W
              (beal_jets_build_project_heights Z
                 (kappa * &(tr_arith_fin_place_res_prime k v) pow s)
                 Beal_shape_id
                 (beal_jets_build_q k v Z b) (beal_jets_build_mk k v Z b)
                 si g)
              (\z w. beal_jets_build_late k v Z b s z (x z w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_base] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `b:beal_budget`; `beal_jets_budget_n b`]
        BEAL_JETS_BUILD_DEEP) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_HIGH) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  REPEAT(DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP BEAL_JETS_BUILD_PROJECT_POS th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `x:beal_sm_value` o concl)) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_PROJECT_HAS; BEAL_JETS_BUILD_T;
               BEAL_JETS_BUILD_Q] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:beal_sm_value`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `W:beal_sm_world`; `beal_cut_full si`; `&0`;
    `\r. (g:real->real)
         (r / (kappa / &(tr_arith_fin_place_res_prime (k:K ring) v) pow
                       (2 * beal_jets_budget_n b)))`;
    `tr_arith_fin_place_res_prime (k:K ring) v`;
    `beal_jets_budget_n b`; `2 * beal_jets_budget_n b + s + 1`;
    `y:beal_sm_value`] BEAL_SM_HAS_TRUNC_LIFT) THEN
  ASM_SIMP_TAC[BEAL_SM_VIEW_FULL; BEAL_JETS_BUILD_RADIAL_STRIP;
               BEAL_PROF_WINDOW_LOG_INTEGRABLE; BEAL_JETS_PROJECT_WINDOW_STRIP;
               ARITH_RULE `n <= 2 * n + s + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `y':beal_sm_value`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  EXISTS_TAC
   `\z w. beal_prof_shape_unary_xf
            (Beal_shape_witt (tr_arith_fin_place_res_prime (k:K ring) v)
               (2 * beal_jets_budget_n b + s + 1))
            Beal_shape_id
            (Beal_shape_unary_ghost (tr_arith_fin_place_res_prime k v)
               (2 * beal_jets_budget_n b + s))
            (beal_sm_r (Z:beal_sm) z)
            ((y':beal_sm_value) z w)` THEN
  ASM_SIMP_TAC[FUN_EQ_THM; BEAL_JETS_BUILD_LATE_TRUNC;
               BEAL_JETS_PROJECT_WIN_VAL] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP BEAL_SM_VIEW_FULL th)]) THEN
  REWRITE_TAC[ADD_ASSOC] THEN MATCH_MP_TAC BEAL_SM_HAS_VIEW_GHOST THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  SUBGOAL_THEN
   `!r. (&(tr_arith_fin_place_res_prime (k:K ring) v EXP
           (2 * beal_jets_budget_n b + s)) * r) /
        (kappa * &(tr_arith_fin_place_res_prime k v) pow s) =
        r / (kappa / &(tr_arith_fin_place_res_prime k v) pow
                     (2 * beal_jets_budget_n b))`
   (fun th -> ASM_SIMP_TAC[th; BEAL_JETS_BUILD_RADIAL_STRIP;
                           BEAL_SM_VIEW_FULL; GSYM ADD_ASSOC]) THEN
  GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_POW; REAL_POW_ADD] THEN
  SUBGOAL_THEN `~(&(tr_arith_fin_place_res_prime (k:K ring) v) pow s = &0)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let BEAL_JETS_BUILD_BASE_TEICH = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b si zz f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_place_abs_emb k v e av /\
        zz IN ring_carrier (pbeal_cp av) /\ pbeal_cnorm av zz <= &1 /\
        ~(zz = ring_0 (pbeal_cp av)) /\
        beal_jets_strip b f /\ beal_jets_strip b g /\
        (!r. &0 < r
             ==> g r =
                 max (&0)
                     (f r -
                      (&(tr_arith_fin_place_res_prime k v) pow
                         (2 * beal_jets_budget_n b) *
                       --(log (pbeal_cnorm av zz))) / r))
        ==> beal_pc_b_probe_pull (beal_sm_series Z) si
              (\z. ring_additive_group
                     (beal_jets_build_t k v Z (beal_jets_budget_n b) z))
              (\z. ring_additive_group
                     (beal_jets_build_t k v Z (beal_jets_budget_n b) z))
              (beal_jets_build_base k v kappa Z b si f)
              (\z y. ring_mul
                       (beal_jets_build_t k v Z (beal_jets_budget_n b) z)
                       (beal_jets_build_teich k v Z (beal_jets_budget_n b) z
                          (beal_sm_sec k v e av Z zz z))
                       y) =
            beal_jets_build_base k v kappa Z b si g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_base] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `b:beal_budget`; `beal_jets_budget_n b`]
        BEAL_JETS_BUILD_DEEP) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUILD_PROJECT_POS) THEN
  MATCH_MP_TAC BEAL_JETS_BASE_PROJECT_PULL_MAP THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`;
    `\z. beal_prof_shape_xscale
           (Beal_shape_witt (tr_arith_fin_place_res_prime (k:K ring) v)
                            (beal_jets_budget_n b))
           (beal_sm_r (Z:beal_sm) z) (beal_sm_sec k v e av Z zz z)`] THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_T; BEAL_JETS_BASE_MUL_HOM;
               BEAL_JETS_BUILD_TEICH; BEAL_SM_SEC; BEAL_PROF_SHAPE_XSCALE;
               BEAL_JETS_BUILD_WMAP_SCALE] THEN
  SUBGOAL_THEN
   `&0 <= kappa * --(log (pbeal_cnorm av (zz:cp)))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[REAL_NEG_GE0] THEN
    MP_TAC(ISPEC `inv(pbeal_cnorm av (zz:cp))` LOG_POS) THEN
    SUBGOAL_THEN `&0 < pbeal_cnorm av (zz:cp)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PBEAL_M4_CP_NORM_POS_LT; BEAL_JETS_WITT_SCALE_PABS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_INV; REAL_INV_1_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `e:K->complex`;
    `av:complex->real`; `Z:beal_sm`; `beal_cut_full si`; `&0`;
    `\r. (f:real->real)
         (r / (kappa / &(tr_arith_fin_place_res_prime (k:K ring) v) pow
                       (2 * beal_jets_budget_n b)))`;
    `beal_jets_budget_n b`; `zz:cp`] BEAL_SM_VIEW_PULL_WITT_SEC) THEN
  ASM_SIMP_TAC[BEAL_SM_VIEW_FULL; BEAL_CUT_FULL_I; BEAL_CONE_UP_ZERO;
               BEAL_JETS_BUILD_RADIAL_STRIP] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC BEAL_SM_WIN_CONGR THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_RADIAL_STRIP; BEAL_PROF_RADIAL_TILT;
               REAL_LT_DIV] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `&0 < &(tr_arith_fin_place_res_prime (k:K ring) v) pow
         (2 * beal_jets_budget_n b)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 < r` THEN UNDISCH_TAC `&0 < kappa` THEN
  CONV_TAC REAL_FIELD);;

type_invention_error := false;;
