(* ========================================================================= *)
(* The reading of a bounded probe on an atomic alphabet preserves bot and    *)
(* sups; its cost is at most the capacity, with defect bounds; paying above  *)
(* a tap floor is paying for the cooled probe; saturation of the read cost   *)
(* extends from tiny rectangles to strips on a period; the read cost of the  *)
(* literal pull of a probe below a block is its capacity (saturation on      *)
(* lifted tiles).                                                            *)
(*                                                                           *)
(* The theorems.                                                             *)
(*   BEAL_PC_B_PROBE_READ_BOT, _READ_SUP, _READ_FINSET_SUP                   *)
(*                                 the reading preserves bot and sups        *)
(*   BEAL_PC_B_PROBE_COST_READ_SUB, _COST_READ_LE, _COST_READ_EQ_OF_LE       *)
(*                                 the cost of a reading, the capacity and   *)
(*                                 the defect                                *)
(*   BEAL_PC_B_PROBE_RAISE_COOL    paying above a tap floor                  *)
(*   BEAL_JETS_CURVED_COST_SAT     saturation, from tiny rectangles to       *)
(*                                 strips on a period                        *)
(*   BEAL_JETS_FRAME_COST_TILE     saturation on lifted tiles                *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_curved.ml: beal_pc_b_probe_read L si X Y   *)
(* P g, the reading of P on the atoms \i. beal_cone_env_atom si (Y i)).      *)
(* - The alphabets are Y:I->idx->bool with                                   *)
(*   !i. FINITE (Y i) /\ ~(Y i = {}); g:I->idx->idx maps Y i into the        *)
(*   carrier of X i.                                                         *)
(* - The bottom, the sup and the finite sup of readings are                  *)
(*   beal_pc_read_bot L A, beal_pc_read_sup, beal_pc_read_fsup L A d at the  *)
(*   atoms A; the reading R raised by t is beal_pc_read_raise L A R t; the   *)
(*   tap floor at t is beal_pc_read_tap L A (beal_cone_up t) (\i y. y).      *)
(* - Costs are asymptotic values: = and <= between costs and scaled          *)
(*   capacities are beal_asym_eq (FST L), beal_asym_le (FST L); the          *)
(*   difference of two costs is the pointwise difference of the sequences;   *)
(*   the scaling of r is beal_pc_b_probe_scale (FST L) si r.                 *)
(* - BEAL_JETS_FRAME_COST_TILE: the alphabet is the constant family of the   *)
(*   carrier of the ring modulo p^j, beal_stap_mod_ring k (p EXP j); the     *)
(*   section of the reduction modulo p^j is y:idx->K, integral on that       *)
(*   carrier with beal_stap_mod_map k (p EXP j) (y x) = x; the reading map   *)
(*   is \i x. beal_stap_mod_map k (p EXP beal_jets_budget_n b) (y x).        *)
(* - beal_pc_groups X is a hypothesis where no bounded probe on X is given   *)
(*   (BEAL_PC_B_PROBE_READ_BOT, _READ_FINSET_SUP).                           *)
(* Inputs: Beal/beal_jet_bounds_jet.ml (beal_jets_frame_block; through it    *)
(* Beal/beal_jet_bounds_curved.ml: beal_pc_b_probe_read,                     *)
(* BEAL_JETS_CURVED_PULL, BEAL_JETS_CAP_TAP_PRIME,                           *)
(* BEAL_PC_B_PROBE_COST_READ_ID, _READ_PULL;                                 *)
(* Beal/beal_jet_bounds_full_rank.ml: beal_jets_down, beal_jets_threshold;   *)
(* the strips; the laws of readings).                                        *)
(* Lemma of the proofs: BEAL_JB_TILE_COST_SAT_ASYM (the asymptotic           *)
(* arithmetic of BEAL_JETS_CURVED_COST_SAT, from the test                    *)
(* BEAL_ASYM_TEST_SCALED of Beal/beal_asymptotic.ml). In                     *)
(* BEAL_JETS_FRAME_COST_TILE, that the reading map followed by               *)
(* beal_jets_down is the identity on the carrier of the alphabet is used     *)
(* through BEAL_PC_PROBE_READ_AGREE.                                         *)
(* Arithmetic priority: real. The natural-number binders m, j are            *)
(* annotated; p is annotated or fixed by the predicates.                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_jet.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Readings of bounded probes: lattice and cost.                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_B_PROBE_READ_BOT = prove
 (`!(L:beal_series) si X Y g.
        beal_pc_series L /\ beal_pc_groups X /\
        (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i y. y IN Y i ==> g i y IN group_carrier (X i))
        ==> beal_pc_b_probe_read L si X Y (beal_pc_b_probe_bot L si X) g =
            beal_pc_read_bot L (\i. beal_cone_env_atom si (Y i))`,
  ASM_SIMP_TAC[beal_pc_b_probe_read; beal_pc_b_probe_bot; BEAL_PC_PROBE_READ_TAP; BEAL_PC_ENVS_ATOM;
    BEAL_CONE_ENV_ATOM; BEAL_PC_B_PROBE_ATOM_TYPED; BEAL_PC_READ_TAP_ZERO]);;

let BEAL_PC_B_PROBE_READ_SUP = prove
 (`!(L:beal_series) si X Y g P Q.
        beal_pc_series L /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i y. y IN Y i ==> g i y IN group_carrier (X i)) /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_pc_b_probe_read L si X Y (beal_pc_probe_sup P Q) g =
            beal_pc_read_sup (beal_pc_b_probe_read L si X Y P g)
                             (beal_pc_b_probe_read L si X Y Q g)`,
  ASM_SIMP_TAC[beal_pc_b_probe_read; BEAL_PC_PROBE_READ_SUP; BEAL_PC_ENVS_ATOM; BEAL_CONE_ENV_ATOM;
    BEAL_PC_B_PROBE_ATOM_TYPED; BEAL_PC_B_PROBE_RAW]);;

let BEAL_PC_B_PROBE_READ_FINSET_SUP = prove
 (`!(L:beal_series) si X Y g (d:D->bool) p.
        beal_pc_series L /\ beal_pc_groups X /\
        (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i y. y IN Y i ==> g i y IN group_carrier (X i)) /\
        FINITE d /\ (!j. j IN d ==> beal_pc_b_probe L si X (p j))
        ==> beal_pc_b_probe_read L si X Y (beal_pc_b_probe_fsup L si X d p) g =
            beal_pc_read_fsup L (\i. beal_cone_env_atom si (Y i)) d
              (\j. beal_pc_b_probe_read L si X Y (p j) g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `d:D->bool`;
    `p:D->beal_probe`;
    `\P:beal_probe. beal_pc_b_probe_read (L:beal_series) si X Y P g`;
    `beal_pc_read_sup:beal_probe->beal_probe->beal_probe`;
    `beal_pc_read_bot (L:beal_series) (\i. beal_cone_env_atom si (Y i))`;
    `\e:D->bool. beal_pc_read_fsup (L:beal_series)
                   (\i. beal_cone_env_atom si (Y i)) e
                   (\j. beal_pc_b_probe_read L si X Y (p j) g)`]
   BEAL_PC_B_PROBE_THROUGH_SUP) THEN
  ASM_SMT_TAC[BEAL_PC_READ_FSUP_CLAUSES; BEAL_PC_B_PROBE_READ_SUP; BEAL_PC_B_PROBE_READ_BOT]);;

let BEAL_PC_B_PROBE_COST_READ_SUB = prove
 (`!(L:beal_series) si X Y g P Q.
        beal_pc_series L /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i y. y IN Y i ==> g i y IN group_carrier (X i)) /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_asym_le (FST L)
              (\i. beal_pc_read_cost L (\i. beal_cone_env_atom si (Y i))
                     (beal_pc_b_probe_read L si X Y P g) i -
                   beal_pc_read_cost L (\i. beal_cone_env_atom si (Y i))
                     (beal_pc_b_probe_read L si X Y Q g) i)
              (beal_pc_b_probe_scale (FST L) si
                 (beal_pc_b_probe_defect L si X P Q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
    `\i:I. beal_cone_env_atom si ((Y:I->idx->bool) i)`;
    `P:beal_probe`; `Q:beal_probe`; `g:I->idx->idx`] BEAL_PC_PROBE_READ_UB) THEN
  ASM_SIMP_TAC[BEAL_PC_ENVS_ATOM; BEAL_CONE_ENV_ATOM; BEAL_PC_B_PROBE_ATOM_TYPED;
    BEAL_PC_B_PROBE_RAW; GSYM beal_pc_b_probe_read] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. beal_cone_env_atom si ((Y:I->idx->bool) i)`;
    `beal_pc_b_probe_read (L:beal_series) si X Y P g`;
    `beal_pc_b_probe_read (L:beal_series) si X Y Q g`;
    `beal_pc_probe_defect (L:beal_series) si X P Q`] BEAL_PC_READ_UB_COST) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_READ] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_COST_READ_LE = prove
 (`!(L:beal_series) si X Y g P.
        beal_pc_series L /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i y. y IN Y i ==> g i y IN group_carrier (X i)) /\
        beal_pc_b_probe L si X P
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_atom si (Y i))
                 (beal_pc_b_probe_read L si X Y P g))
              (beal_pc_b_probe_scale (FST L) si (beal_pc_b_probe_cap L si X P))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `Y:I->idx->bool`;
    `g:I->idx->idx`; `P:beal_probe`;
    `beal_pc_b_probe_bot (L:beal_series) si (X:I->(idx)group)`]
   BEAL_PC_B_PROBE_COST_READ_SUB) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_BOT; BEAL_PC_B_PROBE_READ_BOT;
               BEAL_PC_B_PROBE_DEFECT_BOT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. beal_cone_env_atom si ((Y:I->idx->bool) i)`]
   BEAL_PC_READ_COST_BOT) THEN
  ASM_REWRITE_TAC[BEAL_PC_ENVS_ATOM] THEN DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_COST_READ_EQ_OF_LE = prove
 (`!(L:beal_series) si X Y g P Q.
        beal_pc_series L /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i y. y IN Y i ==> g i y IN group_carrier (X i)) /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q /\
        beal_pc_probe_le P Q /\
        beal_asym_eq (FST L)
          (beal_pc_read_cost L (\i. beal_cone_env_atom si (Y i))
             (beal_pc_b_probe_read L si X Y Q g))
          (beal_pc_b_probe_scale (FST L) si (beal_pc_b_probe_cap L si X Q))
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_atom si (Y i))
                 (beal_pc_b_probe_read L si X Y P g))
              (beal_pc_b_probe_scale (FST L) si (beal_pc_b_probe_cap L si X P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_COST_READ_LE) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `Y:I->idx->bool`;
    `g:I->idx->idx`; `Q:beal_probe`; `P:beal_probe`]
   BEAL_PC_B_PROBE_COST_READ_SUB) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_DEFECT_OF_GE; BEAL_PC_B_PROBE_SCALE_SUB] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* Paying above a tap floor is equivalent to paying for the cooled probe     *)
let BEAL_PC_B_PROBE_RAISE_COOL = prove
 (`!(L:beal_series) si X Y g P t.
        beal_pc_series L /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i y. y IN Y i ==> g i y IN group_carrier (X i)) /\
        beal_pc_b_probe L si X P /\ &0 <= t
        ==> beal_pc_read_raise L (\i. beal_cone_env_atom si (Y i))
              (beal_pc_b_probe_read L si X Y (beal_pc_b_probe_cool L si X P t) g) t =
            beal_pc_read_sup
              (beal_pc_read_tap L (\i. beal_cone_env_atom si (Y i))
                 (beal_cone_up t) (\i (y:idx). y))
              (beal_pc_b_probe_read L si X Y P g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `\i:I. beal_cone_env_atom si ((Y:I->idx->bool) i)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_RAISE THEN ASM_SIMP_TAC[BEAL_PC_B_PROBE_COOL; BEAL_PC_B_PROBE_READ];
    ASM_SMT_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_TAP; BEAL_PC_ENVS_ATOM; BEAL_PC_B_PROBE_READ];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_CONE_ENV_ATOM] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_val (Y:I->idx->bool) (x:beal_val)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    ASM_SIMP_TAC[beal_pc_val]; ALL_TAC] THEN
  ABBREV_TAC
   `W' = beal_pc_world_shift (W:beal_pc_world) (--(beal_cone_up t))` THEN
  SUBGOAL_THEN `beal_pc_world (L:beal_series) W'` ASSUME_TAC THENL
   [EXPAND_TAC "W'" THEN ASM_SIMP_TAC[BEAL_PC_WORLD_SHIFT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_val (\i:I. group_carrier ((X:I->(idx)group) i))
      (\i w. (g:I->idx->idx) i ((x:beal_val) i w))` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    ASM_SIMP_TAC[beal_pc_val]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_RAISE; BEAL_PC_B_PROBE_COOL; BEAL_PC_B_PROBE_READ;
    BEAL_PC_WORLD_ASSIGNS_ATOM; BEAL_PC_B_PROBE_SEES_READ; BEAL_PC_B_PROBE_RAW_COOL;
    BEAL_PC_WORLD_HAS_SUP; BEAL_PC_WORLD_HAS_TAP] THEN
  EXPAND_TAC "W'" THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SHIFT_TYPED; BEAL_PC_WORLD_SHIFT_AT; BEAL_PC_WORLD_HAS_SHIFT;
    VECTOR_ARITH `vec 0 - --a:real^2 = a`; BEAL_PC_WORLD_SEES_SUP; BEAL_PC_WORLD_SEES_TAP;
    BEAL_PC_ENVS_ATOM; BEAL_CONE_ENV_ATOM; ETA_AX] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_SEES_READ; BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP;
    BEAL_PC_B_PROBE_COOL; BEAL_PC_B_PROBE_READ; BEAL_PC_WORLD_ASSIGNS_ATOM]);;

(* ------------------------------------------------------------------------- *)
(* Saturation of the read cost.                                              *)
(* ------------------------------------------------------------------------- *)

(* The asymptotic arithmetic of BEAL_JETS_CURVED_COST_SAT (kh, kf, kg the    *)
(* read costs at the blend and at the two ends of the chord, sf, sg, sh the  *)
(* scaled capacities; one strict inequality)                                 *)
let BEAL_JB_TILE_COST_SAT_ASYM = prove
 (`!(u:(I)net) kh kf kg sf sg sh t.
        lib_ultrafilter u /\ &0 < t /\ t <= &1 /\
        beal_asym_le u kh (\i. (&1 - t) * kf i + t * kg i) /\
        beal_asym_le u kf sf /\ beal_asym_le u kg sg /\
        beal_asym_eq u kh sh /\
        (!i. sh i = (&1 - t) * sf i + t * sg i)
        ==> beal_asym_eq u kg sg`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_asym_eq] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_TEST_SCALED THEN MAP_EVERY EXISTS_TAC [`u:(I)net`; `kh:I->real`;
    `kf:I->real`; `kg:I->real`; `sf:I->real`; `sg:I->real`; `t:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_ASYM_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC BEAL_ASYM_LT_LMUL THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\i:I. (&1 - t) * sf i + t * sg i) = sh` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM]; ASM_REWRITE_TAC[]]]);;

(* Read cost saturation extends from tiny rectangles *)
let BEAL_JETS_CURVED_COST_SAT = prove
 (`!(p:num) b (L:beal_series) si X Y (A:(real->real)->beal_probe) c y E g.
        beal_pc_series L /\ prime p /\ beal_jets_budget p b /\
        (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si X (A g)) /\
        beal_jets_curved b L si X A /\
        (!g. beal_jets_strip b g
             ==> beal_pc_b_probe_cap L si X (A g) =
                 c * beal_jets_strip_area g) /\
        (!i z. z IN Y i ==> y i z IN group_carrier (X i)) /\
        &0 < E /\
        (!g D t. beal_jets_strip b g /\ beal_jets_period p D /\
                 beal_jets_strip_flat g D t /\ beal_jets_strip_low g E
                 ==> beal_asym_eq (FST L)
                       (beal_pc_read_cost L (\i. beal_cone_env_atom si (Y i))
                          (beal_pc_b_probe_read L si X Y (A g) y))
                       (beal_pc_b_probe_scale (FST L) si
                          (beal_pc_b_probe_cap L si X (A g)))) /\
        beal_jets_strip b g /\ beal_jets_strip_simple p g
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_atom si (Y i))
                 (beal_pc_b_probe_read L si X Y (A g) y))
              (beal_pc_b_probe_scale (FST L) si (beal_pc_b_probe_cap L si X (A g)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `D:beal_band` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_jets_strip_simple]) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_STRIP_REFLECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real->real` (X_CHOOSE_THEN `h:real->real`
   (X_CHOOSE_THEN `t:real` (X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `lib_ultrafilter (FST (L:beal_series))` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_series]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t /\ t <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jets_strip_chord; IN_REAL_INTERVAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_b_probe (L:beal_series) si X (A (f:real->real)) /\
    beal_pc_b_probe L si X (A (g:real->real)) /\
    beal_pc_b_probe L si X (A (h:real->real))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JB_TILE_COST_SAT_ASYM THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_read_cost (L:beal_series) (\i. beal_cone_env_atom si (Y i))
       (beal_pc_b_probe_read L si X Y (A (h:real->real)) y)`;
    `beal_pc_read_cost (L:beal_series) (\i. beal_cone_env_atom si (Y i))
       (beal_pc_b_probe_read L si X Y (A (f:real->real)) y)`;
    `beal_pc_b_probe_scale (FST (L:beal_series)) si
       (beal_pc_b_probe_cap L si X (A (f:real->real)))`;
    `beal_pc_b_probe_scale (FST (L:beal_series)) si
       (beal_pc_b_probe_cap L si X (A (h:real->real)))`;
    `t:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_jets_curved; beal_pc_b_probe_read; BEAL_PC_READ_INTERP_COST;
     BEAL_PC_B_PROBE_READ];
    MATCH_MP_TAC BEAL_PC_B_PROBE_COST_READ_LE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_PC_B_PROBE_COST_READ_LE THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`D:beal_band`; `u:real`] THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[beal_pc_b_probe_scale] THEN ASM_SMT_TAC[BEAL_JETS_STRIP_CHORD_AREA]]);;

(* Saturation on lifted tiles *)
let BEAL_JETS_FRAME_COST_TILE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) (y:idx->K) g A.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\ j <= 2 /\
        (!x. x IN ring_carrier (beal_stap_mod_ring k (p EXP j))
             ==> y x IN ring_carrier (ring_of_integers k) /\
                 beal_stap_mod_map k (p EXP j) (y x) = x) /\
        beal_jets_strip b g /\ beal_jets_strip_simple p g /\
        beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        beal_pc_probe_le A (beal_jets_frame_block L P b tt si m j g)
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L
                 (\i. beal_cone_env_atom si (ring_carrier (beal_stap_mod_ring k (p EXP j))))
                 (beal_pc_b_probe_read L si
                    (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                    (\i. ring_carrier (beal_stap_mod_ring k (p EXP j)))
                    (beal_pc_b_probe_pull L si
                       (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                       (\i. ring_additive_group (beal_jets_frame_x tt i))
                       A (beal_jets_frame_literal tt))
                    (\i x. beal_stap_mod_map k (p EXP beal_jets_budget_n b) (y x))))
              (beal_pc_b_probe_scale (FST L) si
                 (beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_LIT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_BIG) THEN
  SUBGOAL_THEN `~(p EXP j = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ring_carrier (beal_stap_mod_ring (k:K ring) (p EXP j))) /\
    ~(ring_carrier (beal_stap_mod_ring (k:K ring) (p EXP j)) = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_STAP_MOD_RING_FINITE; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_groups
     (\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) (p EXP j)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pc_groups; RING_ADDITIVE_GROUP;
                 ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_READ_PULL; RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN] THEN
  SUBGOAL_THEN
   `!(i:I) z. z IN ring_carrier (beal_stap_mod_ring (k:K ring) (p EXP j))
        ==> beal_jets_frame_literal (tt:beal_frame) i
              (beal_stap_mod_map k (p EXP beal_jets_budget_n b)
                 ((y:idx->K) z)) IN
            ring_carrier (beal_jets_frame_x tt i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:I` o MATCH_MP BEAL_JETS_FRAME_LITERAL) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; BEAL_STAP_MOD_MAP_IN]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_COST_READ_EQ_OF_LE THEN
  EXISTS_TAC `beal_jets_frame_block (L:beal_series) (P:beal_prism) b (tt:beal_frame) si m j g` THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; BEAL_JETS_FRAME_BLOCK] THEN
  MATCH_MP_TAC BEAL_JETS_CURVED_COST_SAT THEN MAP_EVERY EXISTS_TAC [`p:num`; `b:beal_budget`;
    `&j * &(extension_degree (subfield_generated (k:K ring) {},k) I)`;
    `beal_jets_threshold p m`] THEN ASM_SIMP_TAC[RING_ADDITIVE_GROUP; BEAL_JETS_THRESHOLD_POS;
      BEAL_JETS_FRAME_BLOCK] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
    REWRITE_TAC[beal_jets_frame_block; beal_jets_coeff_star] THEN
    MATCH_MP_TAC BEAL_JETS_CURVED_PULL THEN REWRITE_TAC[ETA_AX] THEN
    BEAL_JETS_FRAME_SIMP_TAC[beal_jets_coeff_act; BEAL_JB_CURVED_MUL_HOM;
      BEAL_JETS_COEFF_REP; BEAL_JETS_FRAME_INTERP_F];
    ASM_SMT_TAC[BEAL_JETS_FRAME_CAP_BLOCK];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:real->real`; `D:beal_band`; `t:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= t` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jets_strip_flat]; ALL_TAC] THEN
  SUBGOAL_THEN
   `j <= beal_jets_budget_n b /\
    (p EXP j) divides (p EXP beal_jets_budget_n b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_EXP_LE_IMP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group
             (beal_stap_mod_ring (k:K ring) (p EXP beal_jets_budget_n b))`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    `\i:I. ring_carrier (beal_stap_mod_ring (k:K ring) (p EXP j))`;
    `beal_jets_frame_block (L:beal_series) (P:beal_prism) b
       (tt:beal_frame) si m j f`;
    `beal_jets_frame_literal (tt:beal_frame)`;
    `\(i:I) x. beal_stap_mod_map (k:K ring) (p EXP beal_jets_budget_n b)
                 ((y:idx->K) x)`] BEAL_PC_B_PROBE_READ_PULL) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN; BEAL_JETS_FRAME_BLOCK] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_LIT_BLOCK; BEAL_PC_B_PROBE_READ_PULL; RING_ADDITIVE_GROUP;
    BEAL_PC_B_PROBE_TAP; BEAL_JETS_DOWN; BEAL_STAP_MOD_MAP_IN] THEN
  SUBGOAL_THEN
   `beal_pc_b_probe_read (L:beal_series) si
      (\i. ring_additive_group (beal_stap_mod_ring (k:K ring) (p EXP j)))
      (\i. ring_carrier (beal_stap_mod_ring k (p EXP j)))
      (beal_pc_b_probe_tap L si
         (ring_additive_group (beal_stap_mod_ring k (p EXP j))) t)
      (\i z. beal_jets_down k (p EXP j) (p EXP beal_jets_budget_n b) i
               (beal_stap_mod_map k (p EXP beal_jets_budget_n b)
                  ((y:idx->K) z))) =
    beal_pc_b_probe_read L si
      (\i. ring_additive_group (beal_stap_mod_ring k (p EXP j)))
      (\i. ring_carrier (beal_stap_mod_ring k (p EXP j)))
      (beal_pc_b_probe_tap L si
         (ring_additive_group (beal_stap_mod_ring k (p EXP j))) t)
      (\i x. x)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_pc_b_probe_read; BEAL_PC_PROBE_READ_AGREE; BEAL_CONE_ENV_ATOM;
     BEAL_JETS_DOWN_MOD_O];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) (p EXP j))`;
    `beal_pc_b_probe_tap (L:beal_series) si
       (ring_additive_group (beal_stap_mod_ring (k:K ring) (p EXP j))) t`]
   BEAL_PC_B_PROBE_COST_READ_ID) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_TAP; RING_ADDITIVE_GROUP; BEAL_JETS_CAP_TAP_PRIME;
    BEAL_JETS_FRAME_CAP_BLOCK; BEAL_JETS_STRIP_FLAT_AREA; BEAL_JETS_PERIOD_LEN]);;

type_invention_error := false;;
