(* ========================================================================= *)
(* THE SWEEP PACK. Rectangles in a simple absolute band (a chart turns       *)
(* absolute frequencies into the relative ones of the frame); the second     *)
(* jets of the rectangles of the slots of a sweep, on literals; their        *)
(* capacities and defects; the joint capacity of the cooled jets of slots    *)
(* that are apart (separation of the branches and of disjoint bands); the    *)
(* joint read cost on a lift of the sweep tile; and from a ready frame the   *)
(* sweep pack of the jet laws (the law sweep of beal_jb_jet_api, here with   *)
(* the hypothesis beal_jets_lower).                                          *)
(*                                                                           *)
(*   BEAL_JETS_STRIP_FLAT_COOL, _COOL_MONO                                   *)
(*                                 cooled strips                             *)
(*   beal_jets_need kappa B H      the energy requirement for height H on an *)
(*                                 absolute band                             *)
(*   beal_jets_chart p b kappa B H a chart for taking rectangles in a simple *)
(*                                 absolute band: four conditions, with the  *)
(*                                 projections BEAL_JETS_CHART_POS, _HEIGHT  *)
(*                                 (the prime p is an argument: the          *)
(*                                 condition that the band is short          *)
(*                                 mentions it)                              *)
(*   beal_jets_chart_rel kappa D   the band in the relative frequencies of   *)
(*                                 the frame (of the chart only kappa        *)
(*                                 enters); BEAL_JETS_CHART_MEM, _REL_MONO,  *)
(*                                 _SIMPLE, _LEN                             *)
(*   beal_jets_chart_rect b kappa D t                                        *)
(*                                 the rectangle on an absolute band         *)
(*                                 (BEAL_JETS_CHART_RECT: a strip);          *)
(*                                 BEAL_JETS_CHART_FLAT, _FULL, _MONO,       *)
(*                                 _WANTS, _AREA, _AREA_COOL                 *)
(*   beal_jets_sweep_jet L k e P b tt kappa c i t                            *)
(*                                 the second jet of the rectangle of a      *)
(*                                 slot, at the branch of its automorphism   *)
(*                                 (BEAL_JETS_SWEEP_JET: a bounded probe)    *)
(*   beal_jets_sweep_probe L k p e P b tt kappa c i t                        *)
(*                                 the same on literals                      *)
(*                                 (BEAL_JETS_SWEEP_PROBE);                  *)
(*                                 BEAL_JETS_SWEEP_CAP, _DEFECT              *)
(*   beal_jets_sweep_cooled L k e P b tt kappa H c s d                       *)
(*                                 the join of the cooled jets of a set of   *)
(*                                 slots at the height H of the chart        *)
(*                                 (BEAL_JETS_SWEEP_COOLED);                 *)
(*                                 BEAL_JETS_SWEEP_COOLED_LE, _CAP_COOLED,   *)
(*                                 _JOINT, _STABLE                           *)
(*   beal_jets_sweep_pack L k p e P b tt kappa c                             *)
(*                                 the pair (N,jet) of the pack;             *)
(*                                 BEAL_JETS_SWEEP_PACK says that it is a    *)
(*                                 sweep pack                                *)
(*   BEAL_JETS_SWEEP               the law sweep                             *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_jet_laws.ml for the pack;                  *)
(* Beal/beal_jet_bounds_bridge.ml; Beal/beal_jet_bounds_curved.ml).          *)
(* - Rectangles: the prime is p:num (with prime p where the proof uses it),  *)
(*   the budget is b with beal_jets_budget p b where the rectangle is used   *)
(*   as a strip; a chart is the hypothesis beal_jets_chart p b kappa B H;    *)
(*   beal_jets_chart_rel kappa D is the band D scaled by inv kappa           *)
(*   (beal_band_scale D (inv kappa)); the order of bands is beal_band_le.    *)
(* - THE DEFINITIONS OF THE SWEEP (beal_jets_sweep_jet,                      *)
(*   beal_jets_sweep_probe, beal_jets_sweep_cooled, beal_jets_sweep_pack)    *)
(*   ARE FOR AN ARBITRARY SERIES L:beal_series and a frame tt:beal_frame on  *)
(*   it (BEAL_JETS_SWEEP_PACK takes L = beal_sm_series Z and p =             *)
(*   tr_arith_fin_place_res_prime k v). Arguments: the series, then what the *)
(*   definition needs of the context (k, the prime p where the alphabet of   *)
(*   the integers of k modulo p EXP beal_jets_budget_n b occurs, the         *)
(*   embedding e of the place datum, the prism P, the budget b), then the    *)
(*   frame tt, the chart (kappa; for beal_jets_sweep_cooled also H), the cut *)
(*   c, the slot i, the heights.                                             *)
(* - A slot is i:beal_packet_slot with beal_packet_slot k i (the             *)
(*   automorphism in the Galois group); its branch is                        *)
(*   (0,beal_jets_emb k e (beal_packet_slot_sigma i)). A finite set of slots *)
(*   is s with FINITE s and all elements slots; that the slots are apart is  *)
(*   written out as in BEAL_SM_SWEEP_PACK_JOINT                              *)
(*   (Beal/beal_jet_bounds_jet_laws.ml).                                     *)
(* - beal_jets_sweep_probe is the pull of the jet along the literal map, a   *)
(*   bounded probe on \z. ring_additive_group (beal_stap_mod_ring k (p EXP   *)
(*   beal_jets_budget_n b)); that it is stable is beal_pc_b_probe_stable at  *)
(*   the rings \z. beal_stap_mod_ring k (p EXP beal_jets_budget_n b);        *)
(*   beal_jets_sweep_cooled is the finite sup beal_pc_b_probe_fsup of the    *)
(*   cooled jets at height H.                                                *)
(* - The statements BEAL_JETS_SWEEP_CAP, _DEFECT, _COOLED_LE, _CAP_COOLED,   *)
(*   _JOINT, _STABLE have THE PLACE FRAME BLOCK (header of                   *)
(*   Beal/beal_jet_bounds_frobenius.ml: an arbitrary series, the place       *)
(*   datum, prism, budget and frame at the residue prime of v) and, except   *)
(*   the last, the chart; costs and capacities as in                         *)
(*   Beal/beal_jet_bounds_tile.ml: the equation of costs in                  *)
(*   BEAL_JETS_SWEEP_JOINT is beal_asym_eq (FST L), the reading of a probe   *)
(*   is beal_pc_b_probe_read on the alphabet ring_carrier                    *)
(*   (beal_sm_sweep_tile k v), the tap at height d is beal_pc_read_tap L     *)
(*   (the atomic family) (beal_cone_up d) (\z x. x), written out at both     *)
(*   places.                                                                 *)
(* - beal_jets_sweep_pack is the pair of N = p EXP beal_jets_budget_n b and  *)
(*   the jet function (\i t. the probe); BEAL_JETS_SWEEP_PACK: for a READY   *)
(*   frame of a scaled model (the model block of                             *)
(*   Beal/beal_jet_bounds_bridge.ml), a chart and an unramified place, the   *)
(*   pair satisfies beal_sm_sweep_pack k v Z c B H. BEAL_JETS_SWEEP has the  *)
(*   conclusion ?r. beal_sm_sweep_pack k v Z c B H r, the form of the law    *)
(*   sweep of beal_jb_jet_api (BEAL_JB_JET_API_SWEEP), which                 *)
(*   Beal/beal_jet_bounds_local_jets.ml proves from BEAL_JETS_SWEEP.         *)
(* - BEAL_JETS_SWEEP has the hypothesis beal_jets_lower (:R) (:B) (:I) k; no *)
(*   statement of the file has a Galois hypothesis.                          *)
(* - The profile laws: BEAL_JETS_SWEEP_PACK and BEAL_JETS_SWEEP have no      *)
(*   hypothesis for them; the file needs Beal/beal_profile_existence.ml.     *)
(* - BEAL_JETS_STRIP_FLAT_COOL and BEAL_JETS_STRIP_COOL_MONO are facts about *)
(*   functions (no hypothesis beal_jets_strip).                              *)
(* - The validity of the slots (beal_packet_slot k i) and the finiteness of  *)
(*   the set of slots are hypotheses.                                        *)
(* - BEAL_JETS_SWEEP_JOINT: the hypothesis on the lift y is stated on the    *)
(*   carrier of the tile ring with the integrality of y x, as in             *)
(*   BEAL_SM_SWEEP_PACK_JOINT.                                               *)
(* Lemmas: BEAL_JETS_STRIP_RECT_ON_CEIL (a rectangle is supported on its     *)
(* band and lies below its height), BEAL_JB_SWEEP_COOL_FSUP_PROBE (the       *)
(* cooled join of the probes is the pull of the cooled join of the jets      *)
(* along the literal map; a step of BEAL_JETS_SWEEP_JOINT) and               *)
(* BEAL_JB_SWEEP_ASYM_ADD_CONST (arithmetic of asymptotic values).           *)
(* Inputs: Beal/beal_jet_bounds_tile.ml (BEAL_JETS_FRAME_COST_TILE,          *)
(* BEAL_PC_B_PROBE_RAISE_COOL, _READ_FINSET_SUP; through it                  *)
(* Beal/beal_jet_bounds_jet.ml, Beal/beal_jet_bounds_full_rank.ml,           *)
(* Beal/beal_jet_bounds_curved.ml), Beal/beal_jet_bounds_requests.ml         *)
(* (beal_jets_strip_wants, BEAL_JETS_READY_FEEDS; through it                 *)
(* Beal/beal_jet_bounds_bridge.ml: BEAL_JETS_AVAILABLE,                      *)
(* BEAL_JETS_FRAME_SUPPLY_LIT), Beal/beal_jet_bounds_separation.ml           *)
(* (BEAL_JETS_FRAME_ADDITIVE_SLOTS), Beal/beal_profile_existence.ml (the     *)
(* profile laws).                                                            *)
(* Arithmetic priority: real. The natural-number binder p is annotated.      *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 40 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_tile.ml";;
needs "Beal/beal_jet_bounds_requests.ml";;
needs "Beal/beal_jet_bounds_separation.ml";;
needs "Beal/beal_profile_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rectangles.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_STRIP_FLAT_COOL = prove
 (`!g D t d.
        beal_jets_strip_flat g D t /\ &0 <= d
        ==> beal_jets_strip_flat (beal_jets_strip_cool g d) D
                                 (max (t - d) (&0))`,
  REWRITE_TAC[beal_jets_strip_flat; beal_jets_strip_cool; BEAL_BAND_UP] THEN
  ASM_SMT_TAC[]);;

let BEAL_JETS_STRIP_COOL_MONO = prove
 (`!f g d.
        beal_jets_strip_le f g /\ &0 <= d
        ==> beal_jets_strip_le (beal_jets_strip_cool f d)
                               (beal_jets_strip_cool g d)`,
  ASM_SMT_TAC[beal_jets_strip_le; beal_jets_strip_cool]);;

(* A rectangle is supported on its band and lies below its height *)
let BEAL_JETS_STRIP_RECT_ON_CEIL = prove
 (`!(p:num) b D t.
        beal_jets_budget p b /\ &0 <= t
        ==> beal_jets_strip_on (beal_jets_strip_rect b D t) D /\
            beal_jets_strip_ceil (beal_jets_strip_rect b D t) t`,
  ASM_SMT_TAC[BEAL_JETS_STRIP_LE_RECT; BEAL_JETS_STRIP_LE_REFL; BEAL_JETS_STRIP_RECT]);;

(* The energy requirement for height H on an absolute band *)
let beal_jets_need = new_definition
 `beal_jets_need (kappa:real) (B:beal_band) (H:real) =
    (inv kappa * beal_band_hi B) * H`;;

(* A chart for taking rectangles in a simple absolute band: four conditions  *)
(* (projections: BEAL_JETS_CHART_POS, _HEIGHT)                               *)
let beal_jets_chart = new_definition
 `beal_jets_chart (p:num) (b:beal_budget) (kappa:real) (B:beal_band)
                  (H:real) <=>
    &0 < kappa /\
    beal_band_hi B <= &p * beal_band_lo B /\
    &0 <= H /\
    beal_jets_need kappa B H <= beal_jets_budget_energy b`;;

let BEAL_JETS_CHART_POS = prove
 (`!(p:num) b kappa B H. beal_jets_chart p b kappa B H ==> &0 < kappa`,
  SIMP_TAC[beal_jets_chart]);;

let BEAL_JETS_CHART_HEIGHT = prove
 (`!(p:num) b kappa B H. beal_jets_chart p b kappa B H ==> &0 <= H`,
  SIMP_TAC[beal_jets_chart]);;

(* The band in the relative frequencies of the frame *)
let beal_jets_chart_rel = new_definition
 `beal_jets_chart_rel (kappa:real) (D:beal_band) =
    beal_band_scale D (inv kappa)`;;

let BEAL_JETS_CHART_MEM = prove
 (`!(p:num) b kappa B H D r.
        beal_jets_chart p b kappa B H
        ==> (r IN beal_band_set (beal_jets_chart_rel kappa D) <=>
             kappa * r IN beal_band_set D)`,
  ASM_SMT_TAC[BEAL_JETS_CHART_POS; beal_jets_chart_rel; BEAL_BAND_MEM_SCALE; REAL_LT_INV_EQ;
    real_div; REAL_INV_INV]);;

let BEAL_JETS_CHART_REL_MONO = prove
 (`!(p:num) b kappa B H D D'.
        beal_jets_chart p b kappa B H /\ beal_band_le D D'
        ==> beal_band_le (beal_jets_chart_rel kappa D)
                         (beal_jets_chart_rel kappa D')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_band_le; SUBSET] THEN ASM_SMT_TAC[BEAL_JETS_CHART_MEM]);;

let BEAL_JETS_CHART_SIMPLE = prove
 (`!(p:num) b kappa B H g.
        prime p /\ beal_jets_chart p b kappa B H /\
        beal_jets_strip b g /\
        beal_jets_strip_on g (beal_jets_chart_rel kappa B)
        ==> beal_jets_strip_simple p g`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[beal_jets_chart; beal_jets_chart_rel; BEAL_JETS_STRIP_ON_SIMPLE; BEAL_BAND_SCALE;
              REAL_LT_INV_EQ; REAL_LE_LMUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE]);;

let BEAL_JETS_CHART_LEN = prove
 (`!(p:num) b kappa B H D.
        beal_jets_chart p b kappa B H
        ==> beal_band_len (beal_jets_chart_rel kappa D) = beal_band_len D`,
  ASM_SMT_TAC[BEAL_JETS_CHART_POS; beal_jets_chart_rel; BEAL_BAND_LEN_SCALE; REAL_LT_INV_EQ]);;

(* The rectangle on an absolute band *)
let beal_jets_chart_rect = new_definition
 `beal_jets_chart_rect (b:beal_budget) (kappa:real) (D:beal_band) (t:real) =
    beal_jets_strip_rect b (beal_jets_chart_rel kappa D) t`;;

(* The rectangle is a strip *)
let BEAL_JETS_CHART_RECT = prove
 (`!(p:num) b kappa D t.
        beal_jets_budget p b
        ==> beal_jets_strip b (beal_jets_chart_rect b kappa D t)`,
  REWRITE_TAC[beal_jets_chart_rect] THEN MESON_TAC[BEAL_JETS_STRIP_RECT]);;

let BEAL_JETS_CHART_FLAT = prove
 (`!(p:num) b kappa B H D t.
        beal_jets_budget p b /\ beal_jets_chart p b kappa B H /\
        beal_band_le D B /\ &0 <= t /\ t <= H
        ==> beal_jets_strip_flat (beal_jets_chart_rect b kappa D t)
                                 (beal_jets_chart_rel kappa D) t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_chart_rect] THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_RECT_FLAT THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jets_chart]) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `n <= e ==> x <= n ==> x <= e`)) THEN
  ASM_SMT_TAC[beal_jets_chart_rel; BEAL_BAND_HI_SCALE; REAL_LT_INV_EQ; beal_jets_need; REAL_LE_MUL2;
    BEAL_BAND_LE_IFF; BEAL_BAND_HI_POS]);;

let BEAL_JETS_CHART_FULL = prove
 (`!(p:num) b kappa B H.
        prime p /\ beal_jets_budget p b /\ beal_jets_chart p b kappa B H
        ==> beal_jets_strip_simple p (beal_jets_chart_rect b kappa B H)`,
  MESON_TAC[BEAL_JETS_CHART_SIMPLE; BEAL_JETS_CHART_HEIGHT; BEAL_JETS_CHART_RECT;
            BEAL_JETS_STRIP_FLAT_ON_BAND; BEAL_JETS_CHART_FLAT; BEAL_BAND_LE_REFL; REAL_LE_REFL]);;

let BEAL_JETS_CHART_MONO = prove
 (`!(p:num) b kappa B H D D' t u.
        beal_jets_budget p b /\ beal_jets_chart p b kappa B H /\
        beal_band_le D D' /\ &0 <= t /\ t <= u
        ==> beal_jets_strip_le (beal_jets_chart_rect b kappa D t)
                               (beal_jets_chart_rect b kappa D' u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_chart_rect] THEN
  SUBGOAL_THEN `&0 <= u` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `b:beal_budget`;
    `beal_jets_strip_rect b (beal_jets_chart_rel kappa D) t`;
    `beal_jets_chart_rel kappa D'`; `u:real`] BEAL_JETS_STRIP_LE_RECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[BEAL_JETS_STRIP_RECT]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`p:num`; `b:beal_budget`; `beal_jets_chart_rel kappa D`;
                 `t:real`] BEAL_JETS_STRIP_RECT_ON_CEIL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_STRIP_ON_MONO THEN
    EXISTS_TAC `beal_jets_chart_rel kappa D` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[BEAL_JETS_CHART_REL_MONO];
    ASM_SIMP_TAC[BEAL_JETS_STRIP_CEIL_MONO]]);;

let BEAL_JETS_CHART_WANTS = prove
 (`!(p:num) b kappa B H D t.
        beal_jets_budget p b /\ beal_jets_chart p b kappa B H /\ &0 <= t
        ==> beal_jets_strip_wants (beal_jets_chart_rect b kappa D t)
                                  kappa D t`,
  ASM_SMT_TAC[beal_jets_strip_wants; beal_jets_chart_rect; BEAL_JETS_STRIP_RECT_ON_CEIL;
    beal_jets_strip_on; BEAL_JETS_CHART_MEM]);;

let BEAL_JETS_CHART_AREA = prove
 (`!(p:num) b kappa B H D t.
        beal_jets_budget p b /\ beal_jets_chart p b kappa B H /\
        beal_band_le D B /\ &0 <= t /\ t <= H
        ==> beal_jets_strip_area (beal_jets_chart_rect b kappa D t) =
            beal_band_len D * t`,
  ASM_SMT_TAC[BEAL_JETS_CHART_FLAT; BEAL_JETS_STRIP_FLAT_AREA; BEAL_JETS_CHART_RECT;
    BEAL_JETS_CHART_LEN]);;

let BEAL_JETS_CHART_AREA_COOL = prove
 (`!(p:num) b kappa B H D t d.
        beal_jets_budget p b /\ beal_jets_chart p b kappa B H /\
        beal_band_le D B /\ &0 <= t /\ t <= H /\ &0 <= d
        ==> beal_jets_strip_area
              (beal_jets_strip_cool (beal_jets_chart_rect b kappa D t) d) =
            beal_band_len D * max (t - d) (&0)`,
  MESON_TAC[BEAL_JETS_CHART_FLAT; BEAL_JETS_STRIP_FLAT_COOL; BEAL_JETS_STRIP_FLAT_AREA;
            BEAL_JETS_STRIP_COOL; BEAL_JETS_CHART_RECT; BEAL_JETS_CHART_LEN]);;

(* ------------------------------------------------------------------------- *)
(* Sweep pack: the jets of the slots.                                        *)
(* ------------------------------------------------------------------------- *)

(* The second jet of the rectangle of a slot, at the branch of its           *)
(* automorphism                                                              *)
let beal_jets_sweep_jet = new_definition
 `beal_jets_sweep_jet (L:beal_series) (k:K ring) (e:K->complex)
                      (P:beal_prism) (b:beal_budget) (tt:beal_frame)
                      (kappa:real) (c:beal_cut) (i:beal_packet_slot)
                      (t:real) =
    beal_jets_frame_jet L k P b tt (beal_cut_j c)
      (0,beal_jets_emb k e (beal_packet_slot_sigma i)) 2
      (beal_jets_chart_rect b kappa (beal_packet_slot_band i) t)`;;

(* The jet of a slot is a bounded probe *)
let BEAL_JETS_SWEEP_JET = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    c i t.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_packet_slot k i
        ==> beal_pc_b_probe L (beal_cut_j c)
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_jets_sweep_jet L k e P b tt kappa c i t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_sweep_jet] THEN
  MATCH_MP_TAC BEAL_JETS_FRAME_JET THEN
  MAP_EVERY EXISTS_TAC
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`] THEN
  ASM_REWRITE_TAC[beal_jets_slot; IN_ELIM_THM] THEN ASM_SMT_TAC[BEAL_JETS_EMB; beal_packet_slot;
    BEAL_JETS_CHART_RECT]);;

(* The probe of a slot: the jet on literals *)
let beal_jets_sweep_probe = new_definition
 `beal_jets_sweep_probe (L:beal_series) (k:K ring) (p:num) (e:K->complex)
                        (P:beal_prism) (b:beal_budget) (tt:beal_frame)
                        (kappa:real) (c:beal_cut) (i:beal_packet_slot)
                        (t:real) =
    beal_pc_b_probe_pull L (beal_cut_j c)
      (\z. ring_additive_group
             (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
      (\z. ring_additive_group (beal_jets_frame_x tt z))
      (beal_jets_sweep_jet L k e P b tt kappa c i t)
      (beal_jets_frame_literal tt)`;;

(* The probe of a slot is a bounded probe on the literals *)
let BEAL_JETS_SWEEP_PROBE = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    c i t.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_packet_slot k i
        ==> beal_pc_b_probe L (beal_cut_j c)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_sweep_probe L k (tr_arith_fin_place_res_prime k v) e P b tt
                 kappa c i t)`,
  ASM_SMT_TAC[beal_jets_sweep_probe; BEAL_PC_B_PROBE_PULL; BEAL_JETS_FRAME_TYPING;
    BEAL_JETS_SWEEP_JET; BEAL_JETS_FRAME_LIT]);;

(* Proof helpers (OCaml values, no statements): under the place frame block  *)
(* add to the assumptions the typing of the frame (BEAL_JETS_FRAME_TYPING),  *)
(* the strips of all rectangles and the slots of the packet slots at shift   *)
(* 0; and discharge the frame block of a frame statement at the residue      *)
(* prime.                                                                    *)
let BEAL_JETS_SWEEP_SETUP_TAC =
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ_ALT] BEAL_JETS_FRAME_TYPING)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!D t. beal_jets_strip b (beal_jets_chart_rect b kappa D t)`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_JETS_CHART_RECT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. beal_packet_slot (k:K ring) i
        ==> (0,beal_jets_emb k e (beal_packet_slot_sigma i)) IN
            beal_jets_slot k`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_jets_slot; IN_ELIM_THM; beal_packet_slot] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_EMB THEN
    MAP_EVERY EXISTS_TAC [`v:K->bool`; `av:complex->real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let BEAL_JETS_SWEEP_FRAME_TAC =
  MAP_EVERY EXISTS_TAC
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`] THEN
  ASM_SIMP_TAC[];;

let BEAL_JETS_SWEEP_CAP = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    B H c i t.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_chart (tr_arith_fin_place_res_prime k v) b kappa B H /\
        beal_packet_slot k i /\
        beal_band_le (beal_packet_slot_band i) B /\ &0 <= t /\ t <= H
        ==> beal_pc_b_probe_cap L (beal_cut_j c)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_sweep_probe L k (tr_arith_fin_place_res_prime k v) e P b tt
                 kappa c i t) =
            &2 * (beal_band_len (beal_packet_slot_band i) * t)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_SWEEP_SETUP_TAC THEN
  REWRITE_TAC[beal_jets_sweep_probe] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `tr_arith_fin_place_res_prime (k:K ring) v`;
    `av:complex->real`; `P:beal_prism`; `b:beal_budget`; `tt:beal_frame`;
    `beal_cut_j c`; `beal_jets_chart_rect b kappa B H`;
    `beal_jets_sweep_jet L (k:K ring) e (P:beal_prism) b (tt:beal_frame)
       kappa c i t`] BEAL_JETS_FRAME_CAP_LIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_CHART_FULL THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[BEAL_JETS_SWEEP_JET];
      REWRITE_TAC[beal_jets_sweep_jet] THEN
      MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
      EXISTS_TAC
       `beal_jets_frame_f (tt:beal_frame) (beal_cut_j c)
          (beal_jets_chart_rect b kappa
             (beal_packet_slot_band (i:beal_packet_slot)) t)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_JETS_FRAME_JET_LE THEN BEAL_JETS_SWEEP_FRAME_TAC;
        MATCH_MP_TAC BEAL_JETS_FRAME_F_MONO THEN
        MAP_EVERY EXISTS_TAC
         [`L:beal_series`; `k:K ring`;
          `tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
          `P:beal_prism`; `b:beal_budget`] THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[BEAL_JETS_CHART_MONO]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_jets_sweep_jet; BEAL_JETS_FRAME_CAP_TWO; BEAL_JETS_CHART_AREA]);;

let BEAL_JETS_SWEEP_DEFECT = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    B H c i t d.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_chart (tr_arith_fin_place_res_prime k v) b kappa B H /\
        beal_packet_slot k i /\
        beal_band_le (beal_packet_slot_band i) B /\
        &0 <= d /\ d <= t /\ t <= H
        ==> beal_pc_b_probe_defect L (beal_cut_j c)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_sweep_probe L k (tr_arith_fin_place_res_prime k v) e P b tt
                 kappa c i t)
              (beal_jets_sweep_probe L k (tr_arith_fin_place_res_prime k v) e P b tt
                 kappa c i d) =
            &2 * (beal_band_len (beal_packet_slot_band i) * (t - d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `v:K->bool`; `e:K->complex`;
    `av:complex->real`; `P:beal_prism`; `b:beal_budget`; `tt:beal_frame`;
    `kappa:real`; `B:beal_band`; `H:real`; `c:beal_cut`;
    `i:beal_packet_slot`] BEAL_JETS_SWEEP_CAP) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `t:real` th) THEN MP_TAC(SPEC `d:real` th)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  BEAL_JETS_SWEEP_SETUP_TAC THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_DEFECT_OF_GE; beal_jets_sweep_probe; BEAL_PC_B_PROBE_PULL_MONO;
    BEAL_JETS_SWEEP_JET; BEAL_JETS_FRAME_LIT; beal_jets_sweep_jet; BEAL_JETS_FRAME_JET_MONO;
    BEAL_JETS_CHART_MONO; BEAL_BAND_LE_REFL]);;

(* The join of the cooled jets of a set of slots at the height H of the      *)
(* chart                                                                     *)
let beal_jets_sweep_cooled = new_definition
 `beal_jets_sweep_cooled (L:beal_series) (k:K ring) (e:K->complex)
                         (P:beal_prism) (b:beal_budget) (tt:beal_frame)
                         (kappa:real) (H:real) (c:beal_cut)
                         (s:beal_packet_slot->bool) (d:real) =
    beal_pc_b_probe_fsup L (beal_cut_j c)
      (\z. ring_additive_group (beal_jets_frame_x tt z)) s
      (\i. beal_pc_b_probe_cool L (beal_cut_j c)
             (\z. ring_additive_group (beal_jets_frame_x tt z))
             (beal_jets_sweep_jet L k e P b tt kappa c i H) d)`;;

(* The cooled join is a bounded probe *)
let BEAL_JETS_SWEEP_COOLED = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    H c s d.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        FINITE s /\ (!i. i IN s ==> beal_packet_slot k i)
        ==> beal_pc_b_probe L (beal_cut_j c)
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_jets_sweep_cooled L k e P b tt kappa H c s d)`,
  ASM_SMT_TAC[beal_jets_sweep_cooled; BEAL_PC_B_PROBE_FSUP; BEAL_JETS_FRAME_TYPING;
    BEAL_PC_B_PROBE_COOL; BEAL_JETS_SWEEP_JET]);;

let BEAL_JETS_SWEEP_COOLED_LE = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    B H c s d.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_chart (tr_arith_fin_place_res_prime k v) b kappa B H /\
        FINITE s /\ (!i. i IN s ==> beal_packet_slot k i) /\
        (!i. i IN s ==> beal_band_le (beal_packet_slot_band i) B)
        ==> beal_pc_probe_le
              (beal_jets_sweep_cooled L k e P b tt kappa H c s d)
              (beal_jets_frame_block L P b tt (beal_cut_j c) 0 2
                 (beal_jets_chart_rect b kappa B H))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_SWEEP_SETUP_TAC THEN
  REWRITE_TAC[beal_jets_sweep_cooled] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_B_PROBE_FSUP_LE o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_BLOCK];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `i:beal_packet_slot` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `&0 <= H` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_CHART_HEIGHT]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC
   `beal_jets_sweep_jet L (k:K ring) e (P:beal_prism) b (tt:beal_frame)
      kappa c i H` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_COOL_LE; BEAL_JETS_SWEEP_JET];
    ALL_TAC] THEN
  REWRITE_TAC[beal_jets_sweep_jet] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC
   `beal_jets_frame_block L (P:beal_prism) b (tt:beal_frame) (beal_cut_j c)
      0 2
      (beal_jets_chart_rect b kappa
         (beal_packet_slot_band (i:beal_packet_slot)) H)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FRAME_JET_LE_BLOCK];
    MATCH_MP_TAC BEAL_JETS_FRAME_BLOCK_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `tr_arith_fin_place_res_prime (k:K ring) v`;
      `av:complex->real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[BEAL_JETS_CHART_MONO; REAL_LE_REFL]]);;

let BEAL_JETS_SWEEP_CAP_COOLED = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    B H c s d.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_chart (tr_arith_fin_place_res_prime k v) b kappa B H /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1 /\
        FINITE s /\ (!i. i IN s ==> beal_packet_slot k i) /\
        (!i. i IN s ==> beal_band_le (beal_packet_slot_band i) B) /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) /\
               beal_packet_slot_sigma i = beal_packet_slot_sigma j
               ==> DISJOINT (beal_band_set (beal_packet_slot_band i))
                            (beal_band_set (beal_packet_slot_band j))) /\
        &0 <= d /\ d <= H
        ==> beal_pc_b_probe_cap L (beal_cut_j c)
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_jets_sweep_cooled L k e P b tt kappa H c s d) =
            &2 * (sum s (\i. beal_band_len (beal_packet_slot_band i)) *
                  (H - d))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_SWEEP_SETUP_TAC THEN
  REWRITE_TAC[beal_jets_sweep_cooled] THEN
  SUBGOAL_THEN `&0 <= H` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `tr_arith_fin_place_res_prime (k:K ring) v`;
    `av:complex->real`; `P:beal_prism`; `b:beal_budget`; `tt:beal_frame`;
    `beal_cut_j c`; `0`; `2`; `s:beal_packet_slot->bool`;
    `\i:beal_packet_slot.
        beal_jets_emb (k:K ring) e (beal_packet_slot_sigma i)`;
    `\i:beal_packet_slot.
        beal_jets_chart_rect b kappa (beal_packet_slot_band i) H`;
    `\i:beal_packet_slot.
        beal_pc_b_probe_cool (L:beal_series) (beal_cut_j c)
          (\z. ring_additive_group (beal_jets_frame_x (tt:beal_frame) z))
          (beal_jets_sweep_jet L (k:K ring) e (P:beal_prism) b tt kappa c i
             H) d`]
   BEAL_JETS_FRAME_ADDITIVE_SLOTS) THEN
  ASM_REWRITE_TAC[LE_0; ARITH] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_JETS_DISCR_NORM];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_EMB; GSYM beal_packet_slot];
      ASM_SMT_TAC[BEAL_PC_B_PROBE_COOL; BEAL_JETS_SWEEP_JET];
      ASM_SMT_TAC[beal_jets_sweep_jet; BEAL_PC_B_PROBE_COOL_LE; BEAL_JETS_SWEEP_JET];
      ALL_TAC] THEN
    REWRITE_TAC[pairwise] THEN
    MAP_EVERY X_GEN_TAC [`i:beal_packet_slot`; `j:beal_packet_slot`] THEN
    STRIP_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_JETS_STRIP_ON_DISJOINT THEN
    MAP_EVERY EXISTS_TAC
     [`b:beal_budget`;
      `beal_jets_chart_rel kappa
         (beal_packet_slot_band (i:beal_packet_slot))`;
      `beal_jets_chart_rel kappa
         (beal_packet_slot_band (j:beal_packet_slot))`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[beal_jets_chart_rect] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_JETS_STRIP_RECT_ON_CEIL];
      ASM_SMT_TAC[BEAL_JETS_STRIP_RECT_ON_CEIL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `DISJOINT (beal_band_set (beal_packet_slot_band (i:beal_packet_slot)))
               (beal_band_set (beal_packet_slot_band (j:beal_packet_slot)))`
    MP_TAC THENL
     [ASM_MESON_TAC[BEAL_JETS_EMB_INJ; beal_packet_slot]; ALL_TAC] THEN
    ASM_SIMP_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                 BEAL_JETS_CHART_MEM] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM SUM_RMUL; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:beal_packet_slot` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_jets_sweep_jet] THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_JET_COOL; BEAL_JETS_FRAME_CAP_TWO; LE_0;
               BEAL_JETS_STRIP_COOL] THEN
  MP_TAC(SPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `b:beal_budget`;
    `kappa:real`; `B:beal_band`; `H:real`;
    `beal_packet_slot_band (i:beal_packet_slot)`; `H:real`; `d:real`]
   BEAL_JETS_CHART_AREA_COOL) THEN
  ASM_SMT_TAC[]);;

(* Two lemmas for BEAL_JETS_SWEEP_JOINT. The first: the cooled join of the   *)
(* probes is the pull of the cooled join of the jets along the literal map.  *)
(* The second is the arithmetic of asymptotic values in that proof.          *)
let BEAL_JB_SWEEP_COOL_FSUP_PROBE = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    H c s d.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        FINITE s /\ (!i. i IN s ==> beal_packet_slot k i)
        ==> beal_pc_b_probe_cool L (beal_cut_j c)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_pc_b_probe_fsup L (beal_cut_j c)
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
                 s
                 (\i. beal_jets_sweep_probe L k
                        (tr_arith_fin_place_res_prime k v) e P b tt kappa c i
                        H))
              d =
            beal_pc_b_probe_pull L (beal_cut_j c)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_jets_sweep_cooled L k e P b tt kappa H c s d)
              (beal_jets_frame_literal tt)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_SWEEP_SETUP_TAC THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_LIT; BEAL_JETS_SWEEP_JET; beal_jets_sweep_cooled;
    BEAL_PC_B_PROBE_PULL_FINSET_SUP; BEAL_PC_B_PROBE_COOL; BEAL_PC_B_PROBE_COOL_FINSET_SUP;
    BEAL_JETS_SWEEP_PROBE; BEAL_PC_B_PROBE_FSUP_AGREE; beal_jets_sweep_probe;
    BEAL_PC_B_PROBE_COOL_PULL]);;

let BEAL_JB_SWEEP_ASYM_ADD_CONST = prove
 (`!(u:(I)net) x y z c.
        beal_asym_eq u x (\i. y i + z i) /\ beal_asym_eq u y (\i. c)
        ==> beal_asym_eq u x (\i. z i + c)`,
  REPEAT STRIP_TAC THEN
  BEAL_ASYM_ARITH_TAC
   [ASSUME `beal_asym_eq (u:(I)net) x (\i. y i + z i)`;
    ASSUME `beal_asym_eq (u:(I)net) y (\i. c)`]);;

(* The joint read cost of the probes at height H on a lift y of the sweep    *)
(* tile, above the tap at height d                                           *)
let BEAL_JETS_SWEEP_JOINT = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    B H c s d (y:idx->K).
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_chart (tr_arith_fin_place_res_prime k v) b kappa B H /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1 /\
        FINITE s /\ (!i. i IN s ==> beal_packet_slot k i) /\
        (!i. i IN s ==> beal_band_le (beal_packet_slot_band i) B) /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) /\
               beal_packet_slot_sigma i = beal_packet_slot_sigma j
               ==> DISJOINT (beal_band_set (beal_packet_slot_band i))
                            (beal_band_set (beal_packet_slot_band j))) /\
        &0 <= d /\ d <= H /\
        (!x. x IN ring_carrier (beal_sm_sweep_tile k v)
             ==> y x IN ring_carrier (ring_of_integers k) /\
                 beal_stap_mod_map k ((tr_arith_fin_place_res_prime k v) EXP 2)
                                   (y x) = x)
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L
                 (\z. beal_cone_env_atom (beal_cut_j c)
                        (ring_carrier (beal_sm_sweep_tile k v)))
                 (beal_pc_read_sup
                    (beal_pc_read_tap L
                       (\z. beal_cone_env_atom (beal_cut_j c)
                              (ring_carrier (beal_sm_sweep_tile k v)))
                       (beal_cone_up d) (\z x. x))
                    (beal_pc_read_fsup L
                       (\z. beal_cone_env_atom (beal_cut_j c)
                              (ring_carrier (beal_sm_sweep_tile k v)))
                       s
                       (\i. beal_pc_b_probe_read L (beal_cut_j c)
                              (\z. ring_additive_group
                                     (beal_stap_mod_ring k
                                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
                              (\z. ring_carrier (beal_sm_sweep_tile k v))
                              (beal_jets_sweep_probe L k
                                 (tr_arith_fin_place_res_prime k v) e P b tt
                                 kappa c i H)
                              (\z x. beal_stap_mod_map k
                                       (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                                       (y x))))))
              (\z. beal_pc_read_cost L
                     (\z. beal_cone_env_atom (beal_cut_j c)
                            (ring_carrier (beal_sm_sweep_tile k v)))
                     (beal_pc_read_tap L
                        (\z. beal_cone_env_atom (beal_cut_j c)
                               (ring_carrier (beal_sm_sweep_tile k v)))
                        (beal_cone_up d) (\z x. x)) z +
                   beal_cone_sector_mass (beal_cut_j c) * &2 *
                   sum s (\i. beal_band_len (beal_packet_slot_band i)) *
                   (H - d))`,
  REWRITE_TAC[beal_sm_sweep_tile] THEN REPEAT STRIP_TAC THEN
  BEAL_JETS_SWEEP_SETUP_TAC THEN
  SUBGOAL_THEN `&0 <= H` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(tr_arith_fin_place_res_prime (k:K ring) v EXP 2 = 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0; PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:I. FINITE (ring_carrier (beal_stap_mod_ring (k:K ring)
                    (tr_arith_fin_place_res_prime k v EXP 2))) /\
          ~(ring_carrier (beal_stap_mod_ring k
                    (tr_arith_fin_place_res_prime k v EXP 2)) = {})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_STAP_MOD_RING_FINITE; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(i:I) x. x IN ring_carrier (beal_stap_mod_ring (k:K ring)
                    (tr_arith_fin_place_res_prime k v EXP 2))
        ==> beal_stap_mod_map k
              (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
              ((y:idx->K) x) IN
            group_carrier (ring_additive_group (beal_stap_mod_ring k
              (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> beal_pc_b_probe (L:beal_series) (beal_cut_j c)
              (\z. ring_additive_group
                     (beal_stap_mod_ring (k:K ring)
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_sweep_probe L k (tr_arith_fin_place_res_prime k v) e
                 (P:beal_prism) b (tt:beal_frame) kappa c i H)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_SWEEP_PROBE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_PC_B_PROBE_READ_FINSET_SUP; GSYM BEAL_PC_B_PROBE_RAISE_COOL;
               BEAL_PC_B_PROBE_FSUP] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_READ_COST_RAISE o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_PC_B_PROBE_READ THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_COOL; BEAL_PC_B_PROBE_FSUP];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] BEAL_JB_SWEEP_ASYM_ADD_CONST)) THEN
  ASM_SIMP_TAC[BEAL_JB_SWEEP_COOL_FSUP_PROBE] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `tr_arith_fin_place_res_prime (k:K ring) v`;
    `av:complex->real`; `P:beal_prism`; `b:beal_budget`; `tt:beal_frame`;
    `beal_cut_j c`; `0`; `2`; `y:idx->K`;
    `beal_jets_chart_rect b kappa B H`;
    `beal_jets_sweep_cooled (L:beal_series) (k:K ring) e (P:beal_prism) b
       (tt:beal_frame) kappa H c s d`]
   BEAL_JETS_FRAME_COST_TILE) THEN
  ASM_REWRITE_TAC[LE_0; LE_REFL] THEN
  CONV_TAC(RAND_CONV(LAND_CONV ETA_CONV)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_CHART_FULL; BEAL_JETS_SWEEP_COOLED; BEAL_JETS_SWEEP_COOLED_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_SWEEP_CAP_COOLED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_pc_b_probe_scale]);;

let BEAL_JETS_SWEEP_STABLE = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    c i t.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_packet_slot k i
        ==> beal_pc_b_probe_stable L (beal_cut_j c)
              (\z. beal_stap_mod_ring k
                     (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))
              (beal_jets_sweep_probe L k (tr_arith_fin_place_res_prime k v) e P b tt
                 kappa c i t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_sweep_probe] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `tr_arith_fin_place_res_prime (k:K ring) v`;
    `av:complex->real`; `P:beal_prism`; `b:beal_budget`; `tt:beal_frame`]
   BEAL_JETS_FRAME_TYPING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `beal_cut_j c`; `beal_jets_frame_x (tt:beal_frame)`;
    `\z:I. beal_stap_mod_ring (k:K ring)
             (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`;
    `beal_jets_sweep_jet L (k:K ring) e (P:beal_prism) b (tt:beal_frame)
       kappa c i t`;
    `beal_jets_frame_literal (tt:beal_frame)`]
   BEAL_PC_B_PROBE_STABLE_PULL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_STAP_MOD_RING_FINITE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_SWEEP_JET];
    REWRITE_TAC[beal_jets_sweep_jet] THEN
    MATCH_MP_TAC BEAL_JETS_FRAME_STABLE_JET THEN
    MAP_EVERY EXISTS_TAC
     [`tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`] THEN
    ASM_REWRITE_TAC[beal_jets_slot; IN_ELIM_THM] THEN ASM_SMT_TAC[BEAL_JETS_EMB; beal_packet_slot;
      BEAL_JETS_CHART_RECT];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_jets_frame]) THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pack, and the law sweep.                                              *)
(* ------------------------------------------------------------------------- *)

(* The data of the pack: the pair of N = p EXP beal_jets_budget_n b and the  *)
(* jet function                                                              *)
let beal_jets_sweep_pack = new_definition
 `beal_jets_sweep_pack (L:beal_series) (k:K ring) (p:num) (e:K->complex)
                       (P:beal_prism) (b:beal_budget) (tt:beal_frame)
                       (kappa:real) (c:beal_cut) =
    (p EXP beal_jets_budget_n b,
     (\(i:beal_packet_slot) (t:real).
          beal_jets_sweep_probe L k p e P b tt kappa c i t))`;;

(* For a ready frame, a chart and an unramified place it is a sweep pack *)
let BEAL_JETS_SWEEP_PACK = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt B H c.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        beal_jets_chart (tr_arith_fin_place_res_prime k v) b kappa B H /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1
        ==> beal_sm_sweep_pack k v Z c B H
              (beal_jets_sweep_pack (beal_sm_series Z) k
                 (tr_arith_fin_place_res_prime k v) e P b tt kappa c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  BEAL_JETS_SWEEP_SETUP_TAC THEN
  SUBGOAL_THEN `&0 <= H` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_CHART_HEIGHT]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_LIT) THEN
  REWRITE_TAC[beal_sm_sweep_pack; beal_jets_sweep_pack; beal_sm_sweep_pack_n;
              beal_sm_sweep_pack_jet] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* the type of the component jet *)
    ASM_SMT_TAC[BEAL_PC_B_PROBE_RAW; BEAL_JETS_SWEEP_PROBE];
    (* floor *)
    ASM_SMT_TAC[BEAL_PC_B_PROBE_FLOOR; BEAL_JETS_SWEEP_PROBE];
    (* ceil *)
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM beal_pc_b_probe_ceil; beal_jets_sweep_probe] THEN
    MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_PULL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_JETS_SWEEP_JET];
      REWRITE_TAC[beal_jets_sweep_jet] THEN
      MATCH_MP_TAC BEAL_JETS_FRAME_CEIL_JET THEN
      ASM_SMT_TAC[beal_jets_chart_rect; BEAL_JETS_STRIP_RECT_ON_CEIL]];
    (* stable *)
    MAP_EVERY X_GEN_TAC [`i:beal_packet_slot`; `t:real`; `a:idx`] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL(ISPEC `beal_sm_series (Z:beal_sm)`
      BEAL_JETS_SWEEP_STABLE)) THEN
    ASM_REWRITE_TAC[beal_pc_b_probe_stable] THEN
    DISCH_THEN(MP_TAC o SPEC `\z:beal_sm_iota. (a:idx)`) THEN
    ASM_REWRITE_TAC[beal_pc_b_probe_pull];
    (* supply *)
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FEEDS_SLOT) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FEEDS_VAL) THEN
    REWRITE_TAC[GSYM beal_pc_world_supplies; beal_jets_sweep_probe] THEN
    MATCH_MP_TAC BEAL_JETS_FRAME_SUPPLY_LIT THEN
    MAP_EVERY EXISTS_TAC [`av:complex->real`; `P:beal_prism`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_JETS_SWEEP_JET];
      ASM_SMT_TAC[BEAL_SM_FEEDS_TYPED];
      ASM_SMT_TAC[BEAL_SM_FEEDS_FLOOR];
      REWRITE_TAC[beal_jets_sweep_jet] THEN
      MATCH_MP_TAC BEAL_JETS_READY_FEEDS THEN
      MAP_EVERY EXISTS_TAC [`av:complex->real`; `kappa:real`; `t:real`] THEN
      ASM_REWRITE_TAC[LE_0; BEAL_JETS_FREQ_ZERO] THEN
      ASM_SIMP_TAC[BEAL_JETS_CHART_WANTS]];
    (* defect *)
    MAP_EVERY X_GEN_TAC [`i:beal_packet_slot`; `t:real`; `d:real`] THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM BEAL_SM_SERIES_U] THEN
    MP_TAC(SPEC_ALL(ISPEC `beal_sm_series (Z:beal_sm)`
      BEAL_JETS_SWEEP_DEFECT)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_DEFECT_RAW; BEAL_JETS_SWEEP_PROBE];
    (* joint *)
    MAP_EVERY X_GEN_TAC
     [`s:beal_packet_slot->bool`; `d:real`; `y:idx->K`] THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM BEAL_SM_SERIES_U] THEN
    MP_TAC(SPEC_ALL(ISPEC `beal_sm_series (Z:beal_sm)`
      BEAL_JETS_SWEEP_JOINT)) THEN
    ASM_REWRITE_TAC[beal_pc_b_probe_read]]);;

(* The law sweep: a sweep pack exists *)
let BEAL_JETS_SWEEP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c B H.
        beal_jets_lower (:R) (:B) (:I) k /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_band_hi B <= &(tr_arith_fin_place_res_prime k v) * beal_band_lo B /\
        &0 < H
        ==> ?r. beal_sm_sweep_pack k v Z c B H r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `number_field (k:K ring) /\ v IN tr_arith_fin_place k`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_sm_scaled_model]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PLACE_ABS_EMB_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:K->complex`
    (X_CHOOSE_TAC `av:complex->real`)) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_LOWER_PRISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:beal_prism` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `e:K->complex`; `av:complex->real`;
    `P:beal_prism`; `kappa:real`; `Z:beal_sm`; `beal_jets_need kappa B H`;
    `0`; `0`] BEAL_JETS_AVAILABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `beal_jets_sweep_pack (beal_sm_series (Z:beal_sm)) (k:K ring)
      (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa c` THEN
  ASM_SIMP_TAC[BEAL_JETS_SWEEP_PACK; beal_jets_chart; REAL_LT_IMP_LE]);;

type_invention_error := false;;
