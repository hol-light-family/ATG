(* ========================================================================= *)
(* The hinge reading on a common seed: the length of a hinge window is paid  *)
(* in full by its reading on the seed letter (the bound BEAL_SM_WIN_SEED;    *)
(* the only error, the seed shortfall, vanishes under zoom).                 *)
(*                                                                           *)
(* Theorems (no definition).                                                 *)
(*   BEAL_SM_LOSS      the seed loss at s / beal_sm_b Z i tends to 0 along   *)
(*                     beal_sm_u Z                                           *)
(*   BEAL_SM_WIN_SEED  the bound                                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z; the  *)
(*   seed parameter is b:I->real, and the hypothesis that it agrees with the *)
(*   zoom up to a positive factor is                                         *)
(*   ?g. &0 < g /\ !i. beal_sm_b Z i = g * b i, written out in both          *)
(*   statements. The residue prime of v is tr_arith_fin_place_res_prime k v. *)
(* - The seed loss is beal_bose_seed_loss p h b s (Beal/beal_bose.ml); that  *)
(*   it tends to 0 is (.. ---> &0) (beal_sm_u Z).                            *)
(* - The field of the seed values is ka:A ring with                          *)
(*   algebraically_closed_field ka /\ ring_char ka = 0 (as in                *)
(*   Beal/beal_bose_seed_basic.ml); its map into the ring of Z is sg:A->B    *)
(*   with ring_homomorphism (ka,beal_sm_ring Z) sg.                          *)
(* - The hinge window is                                                     *)
(*   beal_sm_win Z si Beal_shape_id (&0) (\r. max (&0) (h - s / r)), a probe *)
(*   of beal_sm_series Z on the family \z. ring_additive_group (beal_sm_r Z  *)
(*   z) (the form for Beal_shape_id: BEAL_SM_WIN_ID).                        *)
(* - The family of environments is                                           *)
(*   \z. beal_cone_env_atom si (beal_bose_seed (b (FST z))) (z the total     *)
(*   index; the seed alphabets are finite and nonempty for every b:          *)
(*   BEAL_BOSE_SEED_FINITE, _NONEMPTY); the map of the reading is            *)
(*   \z x. beal_sm_red Z z (sg (beal_bose_seed_value ka (b (FST z)) x)),     *)
(*   typed at every z and x (BEAL_SM_RED). The reading of a probe is         *)
(*   beal_pc_probe_read.                                                     *)
(* - That the length is at most the cost is beal_asym_le (beal_sm_uu Z)      *)
(*   between the sequences on beal_sm_iota.                                  *)
(* The laws.                                                                 *)
(* - The window laws (BEAL_SM_WIN_SEED) are the hypothesis                   *)
(*   beal_sm_window_laws k v kappa Z.                                        *)
(* - The Bose laws: the hypotheses are the typing only. The laws used are    *)
(*   BEAL_BOSE_TENDS_SEED_LOSS (in BEAL_SM_LOSS) and the seed law,           *)
(*   BEAL_LM_BOSE_LAWS_ASK_SEED of BEAL_BOSE_LAWS_ASK_SEED at the type A, at *)
(*   every laboratory beal_sm_lab Z i (in BEAL_SM_WIN_SEED), of              *)
(*   Beal/beal_bose_existence.ml.                                            *)
(* Proofs. BEAL_SM_LOSS: b tends to infinity along beal_sm_u Z because       *)
(* beal_sm_b Z does (BEAL_SM_TENDSTO_B) and beal_sm_b Z i = g * b i; then    *)
(* BEAL_BOSE_TENDS_SEED_LOSS with c = s / g. BEAL_SM_WIN_SEED: rewrite the   *)
(* window by BEAL_SM_WINDOW_LAWS_WIN_HINGE into the pack of the queries of   *)
(* the laboratories; then BEAL_SENS_SEED_PACK, with the losses of            *)
(* BEAL_SM_LOSS and the seed law in each laboratory at s / beal_sm_b Z i.    *)
(* Lemmas (prefix BEAL_SENS_SEED_): _CHAIN (the linear arithmetic of         *)
(* BEAL_SM_WIN_SEED for beal_asym_le and beal_asym_eq), _PACK (the pack      *)
(* step for arbitrary families: lengths paid by the readings up to a loss    *)
(* that tends to 0 along the outer net; the reading by                       *)
(* BEAL_PC_READ_PACK_READ, the length and the cost by                        *)
(* BEAL_PC_PROBE_LEN_PACK, BEAL_PC_READ_COST_PACK, the loss by               *)
(* BEAL_ASYM_OUTER_CONG, then BEAL_ASYM_MONOTONE_PACK).                      *)
(* Inputs: Beal/beal_profile_rules.ml (beal_sm_window_laws and its           *)
(* projection BEAL_SM_WINDOW_LAWS_WIN_HINGE; through it beal_sm_win,         *)
(* Beal/beal_bose.ml with beal_bose_seed_loss, the seed alphabet of          *)
(* Beal/beal_bose_seed_basic.ml, the pack laws of the probe calculus),       *)
(* Beal/beal_bose_existence.ml (the Bose laws).                              *)
(* Used in Beal/beal_sensor_noise_cost.ml (BEAL_WP_MUX_RUN_FILL:             *)
(* BEAL_SM_WIN_SEED at the sector of a piece, sg = beal_wp_mux_run_sigma R,  *)
(* h = beal_sens_curve_h c - beal_sens_curve_level c j,                      *)
(* s = beal_sens_curve_q c + beal_sens_curve_slope c j).                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_bose_existence.ml";;          (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The seed loss at s / beal_sm_b Z i tends to 0 along beal_sm_u Z *)
let BEAL_SM_LOSS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b h s.
        beal_sm_scaled_model k v kappa Z /\
        (?g. &0 < g /\ !i. beal_sm_b Z i = g * b i) /\
        &0 < s
        ==> ((\i. beal_bose_seed_loss (tr_arith_fin_place_res_prime k v) h
                    (b i) (s / beal_sm_b Z i)) ---> &0) (beal_sm_u Z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `g:real` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MATCH_MP_TAC BEAL_BOSE_TENDS_SEED_LOSS THEN EXISTS_TAC `s / g:real` THEN
  SUBGOAL_THEN `!i:I. &0 < b i` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_B_POS; REAL_LT_MUL_EQ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_SM_RES_PRIME];
    REWRITE_TAC[BEAL_COUNTABLE_TENDSTO_POSINFINITY] THEN
    X_GEN_TAC `c:real` THEN
    FIRST_ASSUM(MP_TAC o SPEC `g * c:real` o
      REWRITE_RULE[BEAL_COUNTABLE_TENDSTO_POSINFINITY] o
      MATCH_MP BEAL_SM_TENDSTO_B) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; REAL_LE_LMUL_EQ];
    ASM_SIMP_TAC[REAL_LT_DIV];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN
    UNDISCH_TAC `&0 < g` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Two lemmas for BEAL_SM_WIN_SEED. The first is the linear arithmetic of    *)
(* the proof for beal_asym_le and beal_asym_eq; the second is the pack step  *)
(* in general: if in every laboratory the length of a probe is paid by the   *)
(* cost of its reading up to a loss d i that tends to 0 along the outer      *)
(* net, then the length of the packed probe is paid by its reading on the    *)
(* packed series (BEAL_PC_READ_PACK_READ, BEAL_PC_PROBE_LEN_PACK,            *)
(* BEAL_PC_READ_COST_PACK, BEAL_ASYM_OUTER_CONG, BEAL_ASYM_MONOTONE_PACK).   *)
(* ------------------------------------------------------------------------- *)

let BEAL_SENS_SEED_CHAIN = prove
 (`!(u:(I)net) len pl pc dd cost.
        beal_asym_eq u len pl /\
        beal_asym_le u pl (\z. pc z + dd z) /\
        beal_asym_eq u dd (\z. &0) /\
        beal_asym_eq u cost pc
        ==> beal_asym_le u len cost`,
  REPEAT STRIP_TAC THEN
  BEAL_ASYM_LINARITH_TAC
   [ASSUME `beal_asym_eq (u:(I)net) len pl`;
    ASSUME `beal_asym_le (u:(I)net) pl (\z. pc z + dd z)`;
    ASSUME `beal_asym_eq (u:(I)net) dd (\z. &0)`;
    ASSUME `beal_asym_eq (u:(I)net) cost pc`]);;

let BEAL_SENS_SEED_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si Y A P f d.
        lib_ultrafilter u /\
        (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_envs (A i)) /\
        (!i. beal_pc_probe (v,lab i) si (Y i) (P i)) /\
        (!i j x. x IN beal_cone_env_carrier (A i j)
                 ==> f i j x IN group_carrier (Y i j)) /\
        eventually
          (\i. eventually (\j. beal_cone_env_typed (A i j) si (f i j)) v) u /\
        (!i. beal_asym_le v
               (beal_pc_probe_len (v,lab i) si (Y i) (P i))
               (\j. beal_pc_read_cost (v,lab i) (A i)
                      (beal_pc_probe_read (v,lab i) si (Y i) (A i) (P i)
                                          (f i)) j + d i)) /\
        (d ---> &0) u
        ==> beal_asym_le (beal_asym_tensor u v)
              (beal_pc_probe_len (beal_pc_series_pack u v lab) si
                 (\z. Y (FST z) (SND z))
                 (beal_pc_probe_pack u v lab si Y P))
              (beal_pc_read_cost (beal_pc_series_pack u v lab)
                 (\z. A (FST z) (SND z))
                 (beal_pc_probe_read (beal_pc_series_pack u v lab) si
                    (\z. Y (FST z) (SND z)) (\z. A (FST z) (SND z))
                    (beal_pc_probe_pack u v lab si Y P)
                    (\z. f (FST z) (SND z))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PC_READ_PACK_READ] THEN
  MATCH_MP_TAC BEAL_SENS_SEED_CHAIN THEN
  EXISTS_TAC
   `beal_asym_pack
      (\i:I. beal_pc_probe_len ((v:(J)net),(lab:I->J->beal_pm) i) si
               (Y i) (P i))` THEN
  EXISTS_TAC
   `beal_asym_pack
      (\i:I. beal_pc_read_cost ((v:(J)net),(lab:I->J->beal_pm) i) (A i)
               (beal_pc_probe_read (v,lab i) si (Y i) (A i) (P i)
                                   (f i)))` THEN
  EXISTS_TAC `beal_asym_outer (d:I->real):I#J->real` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_LEN_PACK THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o ISPECL [`u:(I)net`] o MATCH_MP
      BEAL_ASYM_MONOTONE_PACK) THEN
    ASM_REWRITE_TAC[beal_asym_pack; beal_asym_outer];
    ASM_SMT_TAC[BEAL_ASYM_OUTER_CONG; BEAL_ASYM_EQ_CONST; beal_asym_outer];
    ASM_SMT_TAC[BEAL_PC_READ_COST_PACK; BEAL_PC_PROBE_READ]]);;

(* The length of a hinge window is paid by its reading on the seed letter *)
let BEAL_SM_WIN_SEED = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si (ka:A ring) sg h s.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (?g. &0 < g /\ !i. beal_sm_b Z i = g * b i) /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (ka,beal_sm_ring Z) sg /\
        &0 < s
        ==> beal_asym_le (beal_sm_uu Z)
              (beal_pc_probe_len (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (beal_sm_win Z si Beal_shape_id (&0)
                    (\r. max (&0) (h - s / r))))
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_cone_env_atom si (beal_bose_seed (b (FST z))))
                 (beal_pc_probe_read (beal_sm_series Z) si
                    (\z. ring_additive_group (beal_sm_r Z z))
                    (\z. beal_cone_env_atom si (beal_bose_seed (b (FST z))))
                    (beal_sm_win Z si Beal_shape_id (&0)
                       (\r. max (&0) (h - s / r)))
                    (\z x. beal_sm_red Z z
                             (sg (beal_bose_seed_value ka (b (FST z)) x)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_LOSS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `g:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN `!i:I. beal_sm_b (Z:beal_sm) i = g * b i` (K ALL_TAC) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_HINGE th]) THEN
  REWRITE_TAC[BEAL_SM_SERIES_PACK; beal_sm_uu; BEAL_PROF_SHAPE_ID_X;
              BEAL_CONE_UP_ZERO; GSYM beal_lm_ask; beal_sm_r; beal_sm_red] THEN
  MP_TAC(ISPECL
   [`beal_sm_u (Z:beal_sm)`; `beal_lm_u:((B)beal_lm_iota)net`;
    `\(i:I) (j:(B)beal_lm_iota). beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`;
    `si:beal_sector`;
    `\(i:I) (j:(B)beal_lm_iota).
        ring_additive_group (beal_lm_r (beal_sm_lab (Z:beal_sm) i) j)`;
    `\(i:I) (j:(B)beal_lm_iota).
        beal_cone_env_atom si (beal_bose_seed (b i))`;
    `\i:I. beal_lm_ask (beal_sm_lab (Z:beal_sm) i) si (vec 0)
             (beal_cone_up h) (s / beal_sm_b Z i)`;
    `\(i:I) (j:(B)beal_lm_iota) x.
        beal_lm_red (beal_sm_lab (Z:beal_sm) i) j
          ((sg:A->B) (beal_bose_seed_value ka (b i) x))`;
    `\i:I. beal_bose_seed_loss (tr_arith_fin_place_res_prime (k:K ring) v) h
             (b i) (s / beal_sm_b (Z:beal_sm) i)`]
   BEAL_SENS_SEED_PACK) THEN
  REWRITE_TAC[GSYM beal_lm_series] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[beal_pc_envs; BEAL_CONE_ENV_ATOM; BEAL_BOSE_SEED_FINITE;
                  BEAL_BOSE_SEED_NONEMPTY; RING_ADDITIVE_GROUP;
                  BEAL_CONE_ENV_TYPED_ATOM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_U];
    ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_SM_LAB];
    ASM_SMT_TAC[BEAL_LM_ASK; BEAL_SM_LAB];
    ASM_SMT_TAC[BEAL_LM_RED; BEAL_SM_LAB];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_LAWS_ASK_SEED; BEAL_BOSE_LAWS_ASK_SEED;
    BEAL_SM_LAB_RING; REAL_LT_DIV; BEAL_SM_B_POS; BEAL_PC_PROBE_CAP_ZERO;
    BEAL_LM_SERIES; BEAL_LM_ASK_GROUPS; beal_lm_series; beal_asym_eq;
    BEAL_ASYM_LE_TRANS; BEAL_SM_LAB]);;

type_invention_error := false;;
