(* ========================================================================= *)
(* THE TAPER PACK. On one low-energy band of a ready frame at an unramified  *)
(* place: the mixed probe (a first jet at height t joined with a second jet  *)
(* at height u, at a conjugate), which is killed by p^2; so its pull to the  *)
(* literals descends to the residues modulo p^2 and from there to any        *)
(* modulus N divisible by p^2; the supply of the product of two leaf windows *)
(* through the gate of an angle; the joint capacity over the conjugates; and *)
(* the taper pack of the jet laws (the law taper of beal_jb_jet_api, here    *)
(* with the hypothesis beal_jets_lower).                                     *)
(*                                                                           *)
(*   BEAL_JETS_COEFF_STAR_MERGE    a lemma on coefficient maps               *)
(*   beal_jets_taper k v e kappa Z b tt a D H N                              *)
(*                                 a taper: five conditions                  *)
(*   beal_jets_taper_fits H t u    &0 <= u /\ u <= t /\ t <= H               *)
(*   beal_jets_taper_layer L k e P b tt kappa a D ta j t                     *)
(*                                 the j-th jet of the rectangle of height t *)
(*                                 at the branch of ta, at the middle sector *)
(*                                 (BEAL_JETS_TAPER_LAYER: a bounded probe)  *)
(*   beal_jets_taper_mixed L k e P b tt kappa a D ta t u                     *)
(*                                 the mixed probe: request height t in the  *)
(*                                 first jet, u in both                      *)
(*                                 (BEAL_JETS_TAPER_MIXED);                  *)
(*                                 BEAL_JETS_TAPER_STABLE, _MIXED_LE,        *)
(*                                 _CEILING, _FULL_LOW, _WRAP, _KILLED,      *)
(*                                 _UNIT                                     *)
(*   BEAL_JETS_TAPER_TWO_DVD                                                 *)
(*   beal_jets_taper_low_pred L k p e P b tt kappa a D ta t u Q              *)
(*                                 the predicate under the choice of the low *)
(*                                 probe                                     *)
(*   beal_jets_taper_low_probe L k p e P b tt kappa a D ta t u               *)
(*                                 the low probe: the descent of the mixed   *)
(*                                 probe on literals to the residues modulo  *)
(*                                 p^2 (BEAL_JETS_TAPER_LOW_PROBE: a bounded *)
(*                                 probe, for ALL t, u);                     *)
(*                                 BEAL_JETS_TAPER_LOW_SPEC                  *)
(*   beal_jets_taper_probe L k p e P b tt kappa a D N ta t u                 *)
(*                                 the pull of the low probe to the residues *)
(*                                 modulo N (BEAL_JETS_TAPER_PROBE);         *)
(*                                 BEAL_JETS_TAPER_CEIL_PROBE,               *)
(*                                 _STABLE_PROBE, _UNIT_PROBE,               *)
(*                                 _SUPPLY_PROBE, _SUPPLY, _CAP_COOL,        *)
(*                                 _CAP_JOINT                                *)
(*   beal_jets_taper_pack L k p e P b tt kappa a D N                         *)
(*                                 the jet function of the pack;             *)
(*                                 BEAL_JETS_TAPER_PACK says that it is a    *)
(*                                 taper pack                                *)
(*   BEAL_JETS_TAPER               the law taper                             *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_sweep.ml for charts and the conventions of *)
(* the definitions; Beal/beal_jet_bounds_jet_laws.ml for the pack).          *)
(* - A taper is a conjunction of conditions on a frame tt of a scaled model: *)
(*   the predicate beal_jets_taper k v e kappa Z b tt a D H N (the type of   *)
(*   tt written out as in beal_jets_ready; a is a parameter that no          *)
(*   condition mentions). Its chart is                                       *)
(*   beal_jets_chart (tr_arith_fin_place_res_prime k v) b kappa D H; its     *)
(*   last condition is                                                       *)
(*   tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant    *)
(*   k)) = &1. The theorems on tapers have THE TAPER BLOCK of hypotheses     *)
(*       beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\  *)
(*       beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\        *)
(*       beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\            *)
(*       beal_jets_frame (beal_sm_series Z) k                                *)
(*                       (tr_arith_fin_place_res_prime k v) av P b tt /\     *)
(*       beal_jets_taper k v e kappa Z b tt a D H N                          *)
(*   (the model block of Beal/beal_jet_bounds_bridge.ml with beal_jets_ready *)
(*   inside the taper), binder                                               *)
(*   !(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num). *)
(*   That ta is in the Galois group is ta IN group_carrier (galois_group     *)
(*   (subfield_generated k {},k) I); ~(N = 0) is a hypothesis of             *)
(*   BEAL_JETS_TAPER_PROBE, _CEIL_PROBE, _STABLE_PROBE, _UNIT_PROBE,         *)
(*   _SUPPLY_PROBE, _SUPPLY, _CAP_JOINT, BEAL_JETS_TAPER_PACK and            *)
(*   BEAL_JETS_TAPER (not of BEAL_JETS_TAPER_CAP_COOL).                      *)
(* - THE DEFINITIONS beal_jets_taper_layer, beal_jets_taper_mixed,           *)
(*   beal_jets_taper_low_probe, beal_jets_taper_probe, beal_jets_taper_pack  *)
(*   ARE FOR AN ARBITRARY SERIES L:beal_series and a frame tt:beal_frame on  *)
(*   it, with the arguments of the context first (the series, k, the prime p *)
(*   where residue rings occur, the embedding e of the place datum, the      *)
(*   prism P, the budget b) and then the data of the taper (the frame tt,    *)
(*   kappa, a, D, and N for beal_jets_taper_probe and beal_jets_taper_pack), *)
(*   then ta and the heights. The statements take L = beal_sm_series Z and   *)
(*   p = the residue prime of v.                                             *)
(* - Residue rings: the integers of k modulo n are beal_stap_mod_ring k n;   *)
(*   the reduction for m | n is beal_jets_down k m n (from the ring modulo n *)
(*   to the ring modulo m; Beal/beal_jet_bounds_full_rank.ml); the           *)
(*   multiplication by c is beal_jets_mul_by k N c; the literal map is       *)
(*   beal_jets_frame_literal tt; p in the ring of the prism is ring_of_num   *)
(*   (beal_jets_prism_ring P) p; the pull of a probe A by a coefficient c is *)
(*   beal_jets_coeff_star (the series) (beal_angle_mid a) (beal_jets_frame_x *)
(*   tt) (beal_jets_frame_c tt) c A; that p divides c in the integers of k   *)
(*   is ring_divides (ring_of_integers k) (ring_of_num k p) c, as in         *)
(*   BEAL_SM_TAPER_PACK_SUPPLY (Beal/beal_jet_bounds_jet_laws.ml).           *)
(* - beal_jets_taper_low_probe is a choice among the bounded probes on the   *)
(*   residues modulo p^2 (as beal_frob of Beal/beal_frobenius.ml): the       *)
(*   chosen bounded probe with the property if one exists, the bottom probe  *)
(*   otherwise, so that beal_jets_taper_low_probe and beal_jets_taper_probe  *)
(*   are bounded probes for ALL heights t, u (the jet function of the pack   *)
(*   is a probe at all heights). The property is the constant                *)
(*   beal_jets_taper_low_pred (it includes that Q is a bounded probe).       *)
(* - beal_jets_taper_pack is the function \ta t u. the probe;                *)
(*   BEAL_JETS_TAPER_PACK: under the taper block and ~(N = 0) it satisfies   *)
(*   beal_sm_taper_pack k v Z a D H N. BEAL_JETS_TAPER has the conclusion    *)
(*   ?J. beal_sm_taper_pack k v Z a D H N J, the form of the law taper of    *)
(*   beal_jb_jet_api (BEAL_JB_JET_API_TAPER), which                          *)
(*   Beal/beal_jet_bounds_local_jets.ml proves from BEAL_JETS_TAPER.         *)
(* - BEAL_JETS_TAPER has the hypothesis beal_jets_lower (:R) (:B) (:I) k; no *)
(*   statement of the file asks that k is a Galois extension.                *)
(* - The profile laws: BEAL_JETS_TAPER_SUPPLY, BEAL_JETS_TAPER_PACK and      *)
(*   BEAL_JETS_TAPER have no hypothesis for them; the file needs             *)
(*   Beal/beal_profile_existence.ml.                                         *)
(* - BEAL_JETS_COEFF_STAR_MERGE has the typing of a coefficient map and of   *)
(*   the four bounded probes (the block of the statements of                 *)
(*   Beal/beal_jet_bounds_coefficients.ml).                                  *)
(* - Typing is explicit: c in the integers of k (BEAL_JETS_TAPER_UNIT,       *)
(*   _STABLE_PROBE, _UNIT_PROBE, _SUPPLY); the integrality of the world      *)
(*   values x, y (BEAL_JETS_TAPER_SUPPLY_PROBE, _SUPPLY; as in               *)
(*   BEAL_SM_TAPER_PACK_SUPPLY); the set s of BEAL_JETS_TAPER_CAP_JOINT is a *)
(*   finite subset of the Galois group.                                      *)
(* - BEAL_JETS_TAPER_TWO_DVD is stated for the residue prime of a place (it  *)
(*   holds for every p).                                                     *)
(* Lemmas (prefix BEAL_JB_TAPER_): BEAL_JB_TAPER_EV_OF_NORM (the norm of the *)
(* value of an integer at the branch of an automorphism), _LOW_MUL_BY,       *)
(* _LOW_STABLE, _LOW_UNIT (the low probe under the multipliers, for          *)
(* BEAL_JETS_TAPER_STABLE_PROBE and BEAL_JETS_TAPER_UNIT_PROBE),             *)
(* BEAL_JB_TAPER_INTEGER_MUL, _FSUP_LOW (for BEAL_JETS_TAPER_CAP_JOINT), and *)
(* the OCaml proof helpers BEAL_JB_TAPER_FRAME_THEN, beal_jb_taper_inst,     *)
(* beal_jb_taper_coeff, beal_jb_taper_coeff_inst, beal_jb_taper_fact,        *)
(* beal_jb_taper_model_inst, BEAL_JB_TAPER_FACTS_TAC, _LOW_TAC, _MOD_N_TAC,  *)
(* _BLOCK_TAC.                                                               *)
(* Inputs: Beal/beal_jet_bounds_sweep.ml (beal_jets_chart,                   *)
(* beal_jets_chart_rect, beal_jets_need; through it                          *)
(* Beal/beal_jet_bounds_requests.ml: BEAL_JETS_READY_MUL_ONE, _MUL_TWO,      *)
(* beal_jets_strip_wants; Beal/beal_jet_bounds_bridge.ml:                    *)
(* BEAL_JETS_FRAME_SUPPLY_LIT, _SUPPLY_SMUL, _SUPPLY_STAR,                   *)
(* BEAL_JETS_AVAILABLE; Beal/beal_jet_bounds_separation.ml:                  *)
(* BEAL_JETS_FRAME_ADDITIVE_SLOTS; Beal/beal_jet_bounds_tile.ml),            *)
(* Beal/beal_jet_bounds_lowering.ml (BEAL_JETS_FRAME_LOWER,                  *)
(* BEAL_JETS_DOWN_MUL_BY, BEAL_JETS_FRAME_LIT_MUL_BY; through it             *)
(* Beal/beal_jet_bounds_full_rank.ml: BEAL_JETS_FRAME_STAR_P,                *)
(* beal_jets_down), Beal/beal_profile_existence.ml (the profile laws).       *)
(* Arithmetic priority: real. The natural-number binders N, j, p are         *)
(* annotated.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 42 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_sweep.ml";;
needs "Beal/beal_jet_bounds_lowering.ml";;
needs "Beal/beal_profile_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A lemma on coefficient maps.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_COEFF_STAR_MERGE = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a m x y z.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) m /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) x /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) y /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) z /\
        m = beal_pc_probe_sup x y /\
        beal_jets_coeff_star L si X C a x =
        beal_pc_b_probe_bot L si (\i. ring_additive_group (X i)) /\
        beal_jets_coeff_star L si X C a y = z
        ==> beal_pc_probe_le (beal_jets_coeff_star L si X C a m) z`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_SUP; BEAL_PC_B_PROBE_BOT_SUP; BEAL_PC_PROBE_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Tapers.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* A taper: five conditions *)
let beal_jets_taper = new_definition
 `beal_jets_taper
    (k:K ring) (v:K->bool) (e:K->complex) (kappa:real) (Z:beal_sm)
    (b:beal_budget)
    (tt:(beal_sm_iota->(idx)ring)#(beal_sm_iota->idx->idx)#
        (R->beal_sm_iota->idx)#
        (beal_sector->(real->real)->
         beal_sm_world->
         beal_sm_value->bool)#
        (num#(K->complex)->beal_sector->(real->real)->
         beal_sm_world->
         beal_sm_value->bool))
    (a:beal_angle) (D:beal_band) (H:real) (N:num) <=>
    beal_jets_ready k v e kappa Z b tt /\
    beal_jets_chart (tr_arith_fin_place_res_prime k v) b kappa D H /\
    H * beal_band_hi D <= kappa * log(&(tr_arith_fin_place_res_prime k v)) /\
    ((tr_arith_fin_place_res_prime k v) EXP 2) divides N /\
    tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1`;;

let beal_jets_taper_fits = new_definition
 `beal_jets_taper_fits (H:real) (t:real) (u:real) <=>
    &0 <= u /\ u <= t /\ t <= H`;;

(* The j-th jet of the rectangle of height t at the branch of ta, at the     *)
(* middle sector                                                             *)
let beal_jets_taper_layer = new_definition
 `beal_jets_taper_layer (L:beal_series) (k:K ring) (e:K->complex)
                        (P:beal_prism) (b:beal_budget) (tt:beal_frame)
                        (kappa:real) (a:beal_angle) (D:beal_band) (ta:K->K)
                        (j:num) (t:real) =
    beal_jets_frame_jet L k P b tt (beal_angle_mid a)
      (0,beal_jets_emb k e ta) j (beal_jets_chart_rect b kappa D t)`;;

(* The layer is a bounded probe *)
let BEAL_JETS_TAPER_LAYER = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    a D ta (j:num) t.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_b_probe L (beal_angle_mid a)
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_jets_taper_layer L k e P b tt kappa a D ta j t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_taper_layer] THEN
  MATCH_MP_TAC BEAL_JETS_FRAME_JET THEN
  MAP_EVERY EXISTS_TAC
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`] THEN
  ASM_REWRITE_TAC[beal_jets_slot; IN_ELIM_THM] THEN ASM_SMT_TAC[BEAL_JETS_EMB;
    BEAL_JETS_CHART_RECT]);;

(* The mixed probe: request height t in the first jet, u in both *)
let beal_jets_taper_mixed = new_definition
 `beal_jets_taper_mixed (L:beal_series) (k:K ring) (e:K->complex)
                        (P:beal_prism) (b:beal_budget) (tt:beal_frame)
                        (kappa:real) (a:beal_angle) (D:beal_band) (ta:K->K)
                        (t:real) (u:real) =
    beal_pc_probe_sup
      (beal_jets_taper_layer L k e P b tt kappa a D ta 1 t)
      (beal_jets_taper_layer L k e P b tt kappa a D ta 2 u)`;;

(* The mixed probe is a bounded probe *)
let BEAL_JETS_TAPER_MIXED = prove
 (`!(L:beal_series) (k:K ring) v e av (P:beal_prism) b (tt:beal_frame) kappa
    a D ta t u.
        beal_pc_series L /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) av P b tt /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_b_probe L (beal_angle_mid a)
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_jets_taper_mixed L k e P b tt kappa a D ta t u)`,
  ASM_SMT_TAC[beal_jets_taper_mixed; BEAL_PC_B_PROBE_SUP; BEAL_JETS_TAPER_LAYER]);;

(* Proof helpers (OCaml values, no statements): under the taper block and    *)
(* ta in the Galois group, add to the assumptions the conditions of the      *)
(* taper, the series, the typing of the frame (BEAL_JETS_FRAME_TYPING), the  *)
(* strips of all rectangles and the slot of ta at shift 0; and discharge the *)
(* frame block of a frame statement at the residue prime.                    *)
let BEAL_JETS_TAPER_SETUP_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jets_taper]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ_ALT] BEAL_JETS_FRAME_TYPING)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!D t. beal_jets_strip b (beal_jets_chart_rect b kappa D t)`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_JETS_CHART_RECT]; ALL_TAC] THEN
  SUBGOAL_THEN `(0,beal_jets_emb (k:K ring) e ta) IN beal_jets_slot k`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_jets_slot; IN_ELIM_THM] THEN
    MATCH_MP_TAC BEAL_JETS_EMB THEN
    MAP_EVERY EXISTS_TAC [`v:K->bool`; `av:complex->real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let BEAL_JETS_TAPER_FRAME_TAC =
  MAP_EVERY EXISTS_TAC
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`] THEN
  ASM_REWRITE_TAC[];;

let BEAL_JETS_TAPER_STABLE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_b_probe_stable (beal_sm_series Z) (beal_angle_mid a)
              (beal_jets_frame_x tt)
              (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_TAPER_SETUP_TAC THEN
  ASM_SMT_TAC[beal_jets_taper_mixed; beal_jets_taper_layer; BEAL_PC_B_PROBE_STABLE_SUP;
    BEAL_JETS_FRAME_JET; BEAL_JETS_FRAME_STABLE_JET]);;

let BEAL_JETS_TAPER_MIXED_LE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u
        ==> beal_pc_probe_le
              (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u)
              (beal_jets_taper_layer (beal_sm_series Z) k e P b tt kappa a D ta 2 H)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_taper_fits] THEN STRIP_TAC THEN
  BEAL_JETS_TAPER_SETUP_TAC THEN
  REWRITE_TAC[beal_jets_taper_mixed; beal_jets_taper_layer] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC
     `beal_jets_frame_jet (beal_sm_series (Z:beal_sm)) (k:K ring)
        (P:beal_prism) b tt (beal_angle_mid a) (0,beal_jets_emb k e ta) 2
        (beal_jets_chart_rect b kappa D t)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_FRAME_ONE_LE_TWO THEN BEAL_JETS_TAPER_FRAME_TAC;
      ALL_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_FRAME_JET_MONO THEN BEAL_JETS_TAPER_FRAME_TAC THEN
  MATCH_MP_TAC BEAL_JETS_CHART_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `D:beal_band`; `H:real`] THEN
  ASM_REWRITE_TAC[BEAL_BAND_LE_REFL] THEN ASM_REAL_ARITH_TAC);;

let BEAL_JETS_TAPER_CEILING = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u
        ==> beal_pc_b_probe_ceil (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_taper_fits] THEN STRIP_TAC THEN
  BEAL_JETS_TAPER_SETUP_TAC THEN
  REWRITE_TAC[beal_jets_taper_mixed; beal_jets_taper_layer] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_SUP THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_JETS_FRAME_CEIL_JET THEN BEAL_JETS_TAPER_FRAME_TAC THEN
  REWRITE_TAC[beal_jets_chart_rect] THENL
   [ASM_SMT_TAC[BEAL_JETS_STRIP_RECT_ON_CEIL];
    MATCH_MP_TAC BEAL_JETS_STRIP_CEIL_MONO THEN EXISTS_TAC `u:real` THEN
    ASM_SMT_TAC[BEAL_JETS_STRIP_RECT_ON_CEIL]]);;

let BEAL_JETS_TAPER_FULL_LOW = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num).
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N
        ==> beal_jets_strip_low (beal_jets_chart_rect b kappa D H)
              (beal_jets_threshold (tr_arith_fin_place_res_prime k v) 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jets_taper]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jets_chart]) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  MP_TAC(SPECL [`p:num`; `b:beal_budget`; `kappa:real`; `D:beal_band`;
                `H:real`; `D:beal_band`; `H:real`] BEAL_JETS_CHART_FLAT) THEN
  ASM_REWRITE_TAC[BEAL_BAND_LE_REFL; REAL_LE_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `beal_jets_strip b (beal_jets_chart_rect b kappa D H)`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_JETS_CHART_RECT]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_LOW_MONO THEN
  EXISTS_TAC `beal_band_hi (beal_jets_chart_rel kappa D) * H` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_STRIP_ON_LOW THEN EXISTS_TAC `b:beal_budget` THEN
    ASM_SMT_TAC[BEAL_JETS_STRIP_FLAT_ON_BAND; BEAL_JETS_STRIP_FLAT_CEIL];
    ASM_SIMP_TAC[beal_jets_chart_rel; BEAL_BAND_HI_SCALE; REAL_LT_INV_EQ;
                 beal_jets_threshold; real_pow; REAL_DIV_1] THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ]]);;

(* Proof helpers (OCaml values, no statements). The frame variable tt of the *)
(* goal (its type is long: it is never written in a quotation); a frame      *)
(* statement at the frame of the taper block and the middle sector of the    *)
(* angle a, with its hypotheses rewritten by the assumptions; a law of the   *)
(* coefficient calculus there (by matching, or at given further arguments);  *)
(* a theorem rewritten by the assumptions, added to them; and the common     *)
(* facts under the taper block with ta in the Galois group: those of         *)
(* BEAL_JETS_TAPER_SETUP_TAC, the stability of the mixed probes, the low     *)
(* rectangle, the types of the layers and of the mixed probes at all         *)
(* heights, the divisor eta of xi at the branch of ta.                       *)
let BEAL_JB_TAPER_FRAME_THEN (ttac:term->tactic) : tactic =
  fun (asl,w) ->
    let fvs = itlist (fun (_,th) -> union (frees (concl th))) asl (frees w) in
    let tt = find (fun v -> fst(dest_var v) = "tt") fvs in
    ttac tt (asl,w);;

let beal_jb_taper_inst (tms:term list) (th:thm) : tactic =
  BEAL_JB_TAPER_FRAME_THEN(fun tt ->
    MP_TAC(ISPECL
     ([`beal_sm_series (Z:beal_sm)`; `k:K ring`;
       `tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
       `P:beal_prism`; `b:beal_budget`; tt; `beal_angle_mid a`] @ tms)
     th)) THEN
  ASM_REWRITE_TAC[ARITH; LE_0];;

let beal_jb_taper_coeff (th:thm) : tactic =
  BEAL_JB_TAPER_FRAME_THEN(fun tt ->
    MATCH_MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `beal_angle_mid a`;
      mk_icomb(`beal_jets_frame_x:beal_frame->I->(idx)ring`,tt);
      `beal_jets_prism_ring (P:beal_prism)`] th)) THEN
  ASM_REWRITE_TAC[];;

let beal_jb_taper_coeff_inst (tms:term list) (th:thm) : tactic =
  BEAL_JB_TAPER_FRAME_THEN(fun tt ->
    MP_TAC(ISPECL
     ([`beal_sm_series (Z:beal_sm)`; `beal_angle_mid a`;
       mk_icomb(`beal_jets_frame_x:beal_frame->I->(idx)ring`,tt);
       `beal_jets_prism_ring (P:beal_prism)`;
       mk_icomb(`beal_jets_frame_c:beal_frame->R->I->idx`,tt)] @ tms)
     th)) THEN
  ASM_REWRITE_TAC[];;

let beal_jb_taper_fact (th:thm) : tactic =
  W(fun (asl,w) -> STRIP_ASSUME_TAC(REWRITE_RULE (map snd asl) th));;

let BEAL_JB_TAPER_FACTS_TAC : tactic =
  beal_jb_taper_fact
   (GENL [`t:real`; `u:real`] (SPEC_ALL BEAL_JETS_TAPER_STABLE)) THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_FULL_LOW) THEN
  BEAL_JETS_TAPER_SETUP_TAC THEN
  SUBGOAL_THEN
   `!(j:num) t'.
        beal_pc_b_probe (beal_sm_series (Z:beal_sm)) (beal_angle_mid a)
          (\z. ring_additive_group (beal_jets_frame_x tt z))
          (beal_jets_taper_layer (beal_sm_series Z) (k:K ring) e
             (P:beal_prism) b tt kappa a D ta j t')`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_TAPER_LAYER THEN
    MAP_EVERY EXISTS_TAC [`v:K->bool`; `av:complex->real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t' u'.
        beal_pc_b_probe (beal_sm_series (Z:beal_sm)) (beal_angle_mid a)
          (\z. ring_additive_group (beal_jets_frame_x tt z))
          (beal_jets_taper_mixed (beal_sm_series Z) (k:K ring) e
             (P:beal_prism) b tt kappa a D ta t' u')`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_TAPER_MIXED THEN
    MAP_EVERY EXISTS_TAC [`v:K->bool`; `av:complex->real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_eta (P:beal_prism) (0,beal_jets_emb (k:K ring) e ta) IN
    ring_carrier (beal_jets_prism_ring P) /\
    beal_jets_prism_xi P 0 IN ring_carrier (beal_jets_prism_ring P) /\
    ring_divides (beal_jets_prism_ring P)
      (beal_jets_prism_eta P (0,beal_jets_emb k e ta))
      (beal_jets_prism_xi P 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `tr_arith_fin_place_res_prime (k:K ring) v`;
      `av:complex->real`; `P:beal_prism`;
      `0,beal_jets_emb (k:K ring) e ta`] BEAL_JETS_PRISM_ETA_DVD_XI) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[BEAL_JETS_PRISM_XI; BEAL_JETS_PRISM_ETA];
    ALL_TAC];;

let BEAL_JETS_TAPER_WRAP = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u
        ==> beal_pc_probe_le
              (beal_jets_coeff_star (beal_sm_series Z) (beal_angle_mid a)
                (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 (ring_of_num (beal_jets_prism_ring P)
                              (tr_arith_fin_place_res_prime k v))
                 (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u))
              (beal_jets_taper_layer (beal_sm_series Z) k e P b tt kappa a D ta 1 u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_MIXED_LE) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN
  beal_jb_taper_inst
   [`0`; `beal_jets_chart_rect b kappa D H`;
    `beal_jets_taper_mixed (beal_sm_series (Z:beal_sm)) (k:K ring) e
       (P:beal_prism) b tt kappa a D ta t u`]
   BEAL_JETS_FRAME_STAR_P THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC
     `beal_jets_taper_layer (beal_sm_series (Z:beal_sm)) (k:K ring) e
        (P:beal_prism) b tt kappa a D ta 2 H` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[beal_jets_taper_layer] THEN
    MATCH_MP_TAC BEAL_JETS_FRAME_JET_LE THEN BEAL_JETS_TAPER_FRAME_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC
   `beal_jets_coeff_star (beal_sm_series (Z:beal_sm)) (beal_angle_mid a)
      (beal_jets_frame_x tt) (beal_jets_frame_c tt)
      (beal_jets_prism_eta (P:beal_prism) (0,beal_jets_emb (k:K ring) e ta))
      (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t
         u)` THEN
  CONJ_TAC THENL
   [beal_jb_taper_coeff BEAL_JETS_COEFF_STAR_ANTI;
    beal_jb_taper_coeff BEAL_JETS_COEFF_STAR_MERGE] THEN
  MAP_EVERY EXISTS_TAC
   [`beal_jets_taper_layer (beal_sm_series (Z:beal_sm)) (k:K ring) e
      (P:beal_prism) b tt kappa a D ta 1 t`;
    `beal_jets_taper_layer (beal_sm_series (Z:beal_sm)) (k:K ring) e
      (P:beal_prism) b tt kappa a D ta 2 u`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[beal_jets_taper_mixed; beal_jets_taper_layer] THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_KILL_ONE; FST; LE_0; BEAL_JETS_FRAME_CANCEL]);;

let BEAL_JETS_TAPER_KILLED = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u
        ==> beal_jets_coeff_star (beal_sm_series Z) (beal_angle_mid a)
          (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_pow (beal_jets_prism_ring P)
                 (ring_of_num (beal_jets_prism_ring P)
                              (tr_arith_fin_place_res_prime k v)) 2)
              (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u) =
            beal_pc_b_probe_bot (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group (beal_jets_frame_x tt z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_WRAP) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jets_taper_fits]) THEN
  SUBGOAL_THEN
   `ring_of_num (beal_jets_prism_ring (P:beal_prism))
      (tr_arith_fin_place_res_prime (k:K ring) v) IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_2] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_JETS_COEFF_STAR_MUL o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  beal_jb_taper_coeff BEAL_JETS_COEFF_KILL_DOWN THEN
  EXISTS_TAC
   `beal_jets_taper_layer (beal_sm_series (Z:beal_sm)) (k:K ring) e
      (P:beal_prism) b tt kappa a D ta 1 u` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [beal_jb_taper_coeff BEAL_JETS_COEFF_STAR; ALL_TAC] THEN
  beal_jb_taper_inst
   [`0`; `beal_jets_chart_rect b kappa D H`;
    `beal_jets_taper_layer (beal_sm_series (Z:beal_sm)) (k:K ring) e
       (P:beal_prism) b tt kappa a D ta 1 u`]
   BEAL_JETS_FRAME_STAR_P THEN
  ANTS_TAC THENL
   [REWRITE_TAC[beal_jets_taper_layer] THEN
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC
     `beal_jets_frame_jet (beal_sm_series (Z:beal_sm)) (k:K ring)
        (P:beal_prism) b tt (beal_angle_mid a) (0,beal_jets_emb k e ta) 1
        (beal_jets_chart_rect b kappa D H)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_FRAME_JET_MONO THEN
      BEAL_JETS_TAPER_FRAME_TAC THEN
      MATCH_MP_TAC BEAL_JETS_CHART_MONO THEN
      MAP_EVERY EXISTS_TAC
       [`tr_arith_fin_place_res_prime (k:K ring) v`; `D:beal_band`;
        `H:real`] THEN
      ASM_REWRITE_TAC[BEAL_BAND_LE_REFL] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC BEAL_JETS_FRAME_JET_LE THEN BEAL_JETS_TAPER_FRAME_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  beal_jb_taper_coeff BEAL_JETS_COEFF_KILL_DVD THEN
  EXISTS_TAC
   `beal_jets_prism_eta (P:beal_prism) (0,beal_jets_emb (k:K ring) e ta)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[beal_jets_taper_layer] THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_KILL_ONE; FST; LE_0]);;

(* A lemma for BEAL_JETS_TAPER_UNIT: the norm of the value at the branch of  *)
(* ta of the image of an integer c of k in the prism is the absolute value   *)
(* at v of the conjugate of c.                                               *)
let BEAL_JB_TAPER_EV_OF_NORM = prove
 (`!(k:K ring) v e av (P:beal_prism) ta c.
        beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        c IN ring_carrier (ring_of_integers k)
        ==> pbeal_cnorm av
              (beal_jets_prism_ev P (0,beal_jets_emb k e ta)
                 (beal_jets_prism_of P c)) =
            tr_arith_fin_place_abv k v (inverse ta c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_jets_emb (k:K ring) e ta IN complex_embeddings k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_EMB];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `tr_arith_fin_place_res_prime (k:K ring) v`;
    `av:complex->real`; `P:beal_prism`; `0,beal_jets_emb (k:K ring) e ta`;
    `c:K`] BEAL_JETS_PRISM_EV_OF) THEN
  ASM_REWRITE_TAC[beal_jets_slot; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS] o
    MATCH_MP BEAL_PLACE_ABS_EMB_PABS) THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
    `beal_jets_emb (k:K ring) e ta c`] PBEAL_M4_CP_CEMB_NORM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_EMB_APPLY] THEN
    MATCH_MP_TAC BEAL_PLACE_ABS_EMB_ALGEBRAIC THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `av:complex->real`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(ta:K->K) IN
      group_carrier (galois_group (subfield_generated k {},k) I)` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[PERMUTES_INVERSE;
      PERMUTES_IN_IMAGE];
    ASM_SMT_TAC[BEAL_JETS_EMB_NORM]]);;

let BEAL_JETS_TAPER_UNIT = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta c t u.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        c IN ring_carrier (ring_of_integers k) /\
        tr_arith_fin_place_abv k v (inverse ta c) = &1
        ==> beal_jets_coeff_star (beal_sm_series Z) (beal_angle_mid a)
          (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_of P c)
              (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u) =
            beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_JB_TAPER_FACTS_TAC THEN
  SUBGOAL_THEN
   `beal_jets_prism_of (P:beal_prism) (c:K) IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_PRISM_OF) THEN
    ASM_REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JB_TAPER_EV_OF_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_jets_taper_mixed] THEN
  beal_jb_taper_coeff_inst
   [`beal_jets_prism_of (P:beal_prism) (c:K)`;
    `beal_jets_taper_layer (beal_sm_series (Z:beal_sm)) (k:K ring) e
       (P:beal_prism) b tt kappa a D ta 1 t`;
    `beal_jets_taper_layer (beal_sm_series (Z:beal_sm)) (k:K ring) e
       (P:beal_prism) b tt kappa a D ta 2 u`]
   BEAL_JETS_COEFF_STAR_SUP THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_jets_taper_layer] THEN
  BINOP_TAC THEN MATCH_MP_TAC BEAL_JETS_FRAME_JET_UNIT THEN
  BEAL_JETS_TAPER_FRAME_TAC THEN REWRITE_TAC[LE_0; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Lowering precision.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_TAPER_TWO_DVD = prove
 (`!(k:K ring) v b.
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b
        ==> ((tr_arith_fin_place_res_prime k v) EXP 2) divides
            (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`,
  ASM_SMT_TAC[DIVIDES_EXP_LE_IMP; BEAL_JETS_BUDGET_BIG]);;

(* The predicate under the choice of beal_jets_taper_low_probe: Q is a       *)
(* bounded probe on the residues modulo p^2 whose pull along the reduction   *)
(* is the mixed probe on literals, below the ceiling t                       *)
let beal_jets_taper_low_pred = new_definition
 `beal_jets_taper_low_pred (L:beal_series) (k:K ring) (p:num) (e:K->complex)
                           (P:beal_prism) (b:beal_budget) (tt:beal_frame)
                           (kappa:real) (a:beal_angle) (D:beal_band)
                           (ta:K->K) (t:real) (u:real) (Q:beal_probe) <=>
    beal_pc_b_probe L (beal_angle_mid a)
      (\z. ring_additive_group (beal_stap_mod_ring k (p EXP 2))) Q /\
    beal_pc_b_probe_pull L (beal_angle_mid a)
      (\z. ring_additive_group
             (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
      (\z. ring_additive_group (beal_stap_mod_ring k (p EXP 2)))
      Q (beal_jets_down k (p EXP 2) (p EXP beal_jets_budget_n b)) =
    beal_pc_b_probe_pull L (beal_angle_mid a)
      (\z. ring_additive_group
             (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
      (\z. ring_additive_group (beal_jets_frame_x tt z))
      (beal_jets_taper_mixed L k e P b tt kappa a D ta t u)
      (beal_jets_frame_literal tt) /\
    beal_pc_b_probe_ceil L (beal_angle_mid a)
      (\z. ring_additive_group (beal_stap_mod_ring k (p EXP 2))) Q t`;;

(* The low probe: the descent of the mixed probe on literals to the residues *)
(* modulo p^2 (the bottom probe if there is none)                            *)
let beal_jets_taper_low_probe = new_definition
 `beal_jets_taper_low_probe (L:beal_series) (k:K ring) (p:num)
                            (e:K->complex) (P:beal_prism) (b:beal_budget)
                            (tt:beal_frame) (kappa:real) (a:beal_angle)
                            (D:beal_band) (ta:K->K) (t:real) (u:real) =
    if ?Q. beal_jets_taper_low_pred L k p e P b tt kappa a D ta t u Q
    then @Q. beal_jets_taper_low_pred L k p e P b tt kappa a D ta t u Q
    else beal_pc_b_probe_bot L (beal_angle_mid a)
           (\z. ring_additive_group (beal_stap_mod_ring k (p EXP 2)))`;;

(* The low probe is a bounded probe on the residues modulo p^2, for all      *)
(* heights                                                                   *)
let BEAL_JETS_TAPER_LOW_PROBE = prove
 (`!(L:beal_series) (k:K ring) (p:num) e (P:beal_prism) b (tt:beal_frame)
    kappa a D ta t u.
        beal_pc_series L /\ number_field k /\ prime p
        ==> beal_pc_b_probe L (beal_angle_mid a)
              (\z. ring_additive_group (beal_stap_mod_ring k (p EXP 2)))
              (beal_jets_taper_low_probe L k p e P b tt kappa a D ta t u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_taper_low_probe] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[beal_jets_taper_low_pred];
    MATCH_MP_TAC BEAL_PC_B_PROBE_BOT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `\z:I. p EXP 2`]
      BEAL_STAP_MOD_RING_GROUPS) THEN
    ASM_SMT_TAC[EXP_EQ_0; PRIME_0]]);;

let BEAL_JETS_TAPER_LOW_SPEC = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u
        ==> beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (\z. ring_additive_group
                     (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
              (beal_jets_taper_low_probe (beal_sm_series Z) k
                (tr_arith_fin_place_res_prime k v) e P b tt kappa a D ta t u)
              (beal_jets_down k ((tr_arith_fin_place_res_prime k v) EXP 2)
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)) =
            beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u)
              (beal_jets_frame_literal tt) /\
            beal_pc_b_probe_ceil (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
              (beal_jets_taper_low_probe (beal_sm_series Z) k
                (tr_arith_fin_place_res_prime k v) e P b tt kappa a D ta t u) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_KILLED) THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_CEILING) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jets_taper_fits]) THEN
  SUBGOAL_THEN `&0 <= t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(tr_arith_fin_place_res_prime (k:K ring) v EXP 2 = 0) /\
    (tr_arith_fin_place_res_prime k v EXP 2) divides
    (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0; PRIME_0; BEAL_JETS_TAPER_TWO_DVD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Q. beal_jets_taper_low_pred (beal_sm_series (Z:beal_sm)) (k:K ring)
          (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa a D
          ta t u Q`
  MP_TAC THENL
   [REWRITE_TAC[beal_jets_taper_low_pred] THEN
    beal_jb_taper_inst
     [`beal_jets_taper_mixed (beal_sm_series (Z:beal_sm)) (k:K ring) e
         (P:beal_prism) b tt kappa a D ta t u`;
      `tr_arith_fin_place_res_prime (k:K ring) v EXP 2`; `t:real`]
     BEAL_JETS_FRAME_LOWER THEN
    REWRITE_TAC[RING_OF_NUM_EXP] THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  REWRITE_TAC[beal_jets_taper_low_probe] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
  GEN_REWRITE_TAC LAND_CONV [beal_jets_taper_low_pred] THEN SIMP_TAC[]);;

(* The probe: the pull of the low probe to the residues modulo N *)
let beal_jets_taper_probe = new_definition
 `beal_jets_taper_probe (L:beal_series) (k:K ring) (p:num) (e:K->complex)
                        (P:beal_prism) (b:beal_budget) (tt:beal_frame)
                        (kappa:real) (a:beal_angle) (D:beal_band) (N:num)
                        (ta:K->K) (t:real) (u:real) =
    beal_pc_b_probe_pull L (beal_angle_mid a)
      (\z. ring_additive_group (beal_stap_mod_ring k N))
      (\z. ring_additive_group (beal_stap_mod_ring k (p EXP 2)))
      (beal_jets_taper_low_probe L k p e P b tt kappa a D ta t u)
      (beal_jets_down k (p EXP 2) N)`;;

(* The probe is a bounded probe on the residues modulo N, for all heights *)
let BEAL_JETS_TAPER_PROBE = prove
 (`!(L:beal_series) (k:K ring) (p:num) e (P:beal_prism) b (tt:beal_frame)
    kappa a D (N:num) ta t u.
        beal_pc_series L /\ number_field k /\ prime p /\
        ~(N = 0) /\ (p EXP 2) divides N
        ==> beal_pc_b_probe L (beal_angle_mid a)
              (\z. ring_additive_group (beal_stap_mod_ring k N))
              (beal_jets_taper_probe L k p e P b tt kappa a D N ta t u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_taper_probe] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN
  ASM_SIMP_TAC[BEAL_JETS_TAPER_LOW_PROBE; BEAL_JETS_DOWN] THEN
  ASM_SIMP_TAC[BEAL_STAP_MOD_RING_GROUPS]);;

(* Proof helper (an OCaml value, no statement): under the taper block, after *)
(* BEAL_JB_TAPER_FACTS_TAC (or the series and BEAL_JETS_FRAME_TYPING), the   *)
(* facts on the residues modulo p^2: the modulus, the groups, the type of    *)
(* the low probe at all automorphisms and heights, the reduction from the    *)
(* literals and its surjectivity.                                            *)
let BEAL_JB_TAPER_LOW_TAC : tactic =
  SUBGOAL_THEN
   `~(tr_arith_fin_place_res_prime (k:K ring) v EXP 2 = 0) /\
    (tr_arith_fin_place_res_prime k v EXP 2) divides
    (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      MATCH_MP_TAC BEAL_JETS_TAPER_TWO_DVD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_groups
     (\z:beal_sm_iota. ring_additive_group
        (beal_stap_mod_ring (k:K ring)
           (tr_arith_fin_place_res_prime k v EXP 2)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`;
      `\z:beal_sm_iota. tr_arith_fin_place_res_prime (k:K ring) v EXP 2`]
     BEAL_STAP_MOD_RING_GROUPS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ta t' u'.
        beal_pc_b_probe (beal_sm_series (Z:beal_sm)) (beal_angle_mid a)
          (\z. ring_additive_group
                 (beal_stap_mod_ring (k:K ring)
                    (tr_arith_fin_place_res_prime k v EXP 2)))
          (beal_jets_taper_low_probe (beal_sm_series Z) k
             (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa
             a D ta t' u')`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_TAPER_LOW_PROBE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:beal_sm_iota.
        group_homomorphism
         (ring_additive_group
            (beal_stap_mod_ring (k:K ring)
               (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)),
          ring_additive_group
            (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
         (beal_jets_down k (tr_arith_fin_place_res_prime k v EXP 2)
            (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b) i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_DOWN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST (beal_sm_series (Z:beal_sm))`; `k:K ring`;
    `tr_arith_fin_place_res_prime (k:K ring) v EXP 2`;
    `tr_arith_fin_place_res_prime (k:K ring) v EXP beal_jets_budget_n b`]
   BEAL_JETS_SURJ_DOWN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* Proof helper (an OCaml value): with ~(N = 0), after the two tactics above, *)
(* the facts on the residues modulo N: the groups, the reduction to the      *)
(* residues modulo p^2 and its surjectivity.                                 *)
let BEAL_JB_TAPER_MOD_N_TAC : tactic =
  SUBGOAL_THEN
   `beal_pc_groups
     (\z:beal_sm_iota. ring_additive_group (beal_stap_mod_ring (k:K ring) N))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `\z:beal_sm_iota. N:num`]
      BEAL_STAP_MOD_RING_GROUPS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:beal_sm_iota.
        group_homomorphism
         (ring_additive_group (beal_stap_mod_ring (k:K ring) N),
          ring_additive_group
            (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
         (beal_jets_down k (tr_arith_fin_place_res_prime k v EXP 2) N i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_DOWN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST (beal_sm_series (Z:beal_sm))`; `k:K ring`;
    `tr_arith_fin_place_res_prime (k:K ring) v EXP 2`; `N:num`]
   BEAL_JETS_SURJ_DOWN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* A lemma for BEAL_JETS_TAPER_STABLE_PROBE and BEAL_JETS_TAPER_UNIT_PROBE:  *)
(* on the residues modulo p^2 the multiplication by an integer c acts on the *)
(* low probe as the coefficient action of c on the mixed probe.              *)
let BEAL_JB_TAPER_LOW_MUL_BY = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u c.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u /\
        c IN ring_carrier (ring_of_integers k)
        ==> beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (\z. ring_additive_group
                     (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
              (beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
                 (beal_jets_taper_low_probe (beal_sm_series Z) k
                    (tr_arith_fin_place_res_prime k v) e P b tt kappa a D ta t u)
                 (beal_jets_mul_by k (tr_arith_fin_place_res_prime k v EXP 2) c))
              (beal_jets_down k (tr_arith_fin_place_res_prime k v EXP 2)
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)) =
            beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_jets_coeff_star (beal_sm_series Z) (beal_angle_mid a)
                 (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 (beal_jets_prism_of P c)
                 (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u))
              (beal_jets_frame_literal tt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_LOW_SPEC) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN BEAL_JB_TAPER_LOW_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_angle_mid a`; `k:K ring`;
    `tr_arith_fin_place_res_prime (k:K ring) v EXP 2`;
    `tr_arith_fin_place_res_prime (k:K ring) v EXP beal_jets_budget_n b`;
    `beal_jets_taper_low_probe (beal_sm_series (Z:beal_sm)) (k:K ring)
       (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa a D ta
       t u`;
    `c:K`] BEAL_JETS_DOWN_MUL_BY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  beal_jb_taper_inst
   [`beal_jets_taper_mixed (beal_sm_series (Z:beal_sm)) (k:K ring) e
       (P:beal_prism) b tt kappa a D ta t u`; `c:K`]
   BEAL_JETS_FRAME_LIT_MUL_BY THEN
  DISCH_THEN ACCEPT_TAC);;

let BEAL_JETS_TAPER_CEIL_PROBE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ~(N = 0) /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u
        ==> beal_pc_b_probe_ceil (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group (beal_stap_mod_ring k N))
              (beal_jets_taper_probe (beal_sm_series Z) k
                (tr_arith_fin_place_res_prime k v) e P b tt kappa a D N ta t u) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_LOW_SPEC) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jets_taper_fits]) THEN
  REWRITE_TAC[beal_jets_taper_probe] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_PULL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[BEAL_JETS_TAPER_LOW_PROBE; BEAL_JETS_DOWN] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_STAP_MOD_RING_GROUPS];
    ASM_REAL_ARITH_TAC]);;

(* Two lemmas (BEAL_JETS_TAPER_STABLE_PROBE and BEAL_JETS_TAPER_UNIT_PROBE   *)
(* on the residues modulo p^2): the low probe is stable under the            *)
(* multipliers, and fixed by the multiplier of an integer whose conjugate is *)
(* a unit at v.                                                              *)
let BEAL_JB_TAPER_LOW_STABLE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u c.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u /\
        c IN ring_carrier (ring_of_integers k)
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
                 (beal_jets_taper_low_probe (beal_sm_series Z) k
                    (tr_arith_fin_place_res_prime k v) e P b tt kappa a D ta t u)
                 (beal_jets_mul_by k (tr_arith_fin_place_res_prime k v EXP 2) c))
              (beal_jets_taper_low_probe (beal_sm_series Z) k
                 (tr_arith_fin_place_res_prime k v) e P b tt kappa a D ta t u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_LOW_SPEC) THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JB_TAPER_LOW_MUL_BY) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN BEAL_JB_TAPER_LOW_TAC THEN
  SUBGOAL_THEN
   `!i:beal_sm_iota.
        group_homomorphism
         (ring_additive_group
            (beal_stap_mod_ring (k:K ring)
               (tr_arith_fin_place_res_prime k v EXP 2)),
          ring_additive_group
            (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
         (beal_jets_mul_by k (tr_arith_fin_place_res_prime k v EXP 2) c i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_MUL_BY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_angle_mid a`;
    `\z:beal_sm_iota. ring_additive_group
        (beal_stap_mod_ring (k:K ring)
           (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))`;
    `\z:beal_sm_iota. ring_additive_group
        (beal_stap_mod_ring (k:K ring)
           (tr_arith_fin_place_res_prime k v EXP 2))`;
    lhand w; rand w;
    `beal_jets_down (k:K ring) (tr_arith_fin_place_res_prime k v EXP 2)
       (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b):
     beal_sm_iota->idx->idx`]
   BEAL_PC_B_PROBE_PULL_LE_IFF)) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `beal_jets_prism_of (P:beal_prism) (c:K) IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_PRISM_OF) THEN
    ASM_REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL_MONO; BEAL_JETS_COEFF_STAR; BEAL_JETS_FRAME_LIT;
    BEAL_JETS_COEFF_STAR_LE; BEAL_PC_B_PROBE_PULL]);;

let BEAL_JB_TAPER_LOW_UNIT = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u c.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u /\
        c IN ring_carrier (ring_of_integers k) /\
        tr_arith_fin_place_abv k v (inverse ta c) = &1
        ==> (beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
                 (beal_jets_taper_low_probe (beal_sm_series Z) k
                    (tr_arith_fin_place_res_prime k v) e P b tt kappa a D ta t u)
                 (beal_jets_mul_by k (tr_arith_fin_place_res_prime k v EXP 2) c)) =
            (beal_jets_taper_low_probe (beal_sm_series Z) k
                 (tr_arith_fin_place_res_prime k v) e P b tt kappa a D ta t u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_UNIT) THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_LOW_SPEC) THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JB_TAPER_LOW_MUL_BY) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN BEAL_JB_TAPER_LOW_TAC THEN
  SUBGOAL_THEN
   `!i:beal_sm_iota.
        group_homomorphism
         (ring_additive_group
            (beal_stap_mod_ring (k:K ring)
               (tr_arith_fin_place_res_prime k v EXP 2)),
          ring_additive_group
            (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
         (beal_jets_mul_by k (tr_arith_fin_place_res_prime k v EXP 2) c i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_MUL_BY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL; BEAL_PC_B_PROBE_PULL_INJ]);;

let BEAL_JETS_TAPER_STABLE_PROBE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u c.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ~(N = 0) /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u /\
        c IN ring_carrier (ring_of_integers k)
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_jets_taper_probe (beal_sm_series Z) k
                   (tr_arith_fin_place_res_prime k v) e P b tt kappa a D N ta t u)
                 (beal_jets_mul_by k N c))
              (beal_jets_taper_probe (beal_sm_series Z) k
                (tr_arith_fin_place_res_prime k v) e P b tt kappa a D N ta t u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JB_TAPER_LOW_STABLE) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN BEAL_JB_TAPER_LOW_TAC THEN
  BEAL_JB_TAPER_MOD_N_TAC THEN
  REWRITE_TAC[beal_jets_taper_probe] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_angle_mid a`; `k:K ring`;
    `tr_arith_fin_place_res_prime (k:K ring) v EXP 2`; `N:num`;
    `beal_jets_taper_low_probe (beal_sm_series (Z:beal_sm)) (k:K ring)
       (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa a D ta
       t u`;
    `c:K`] BEAL_JETS_DOWN_MUL_BY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_MONO THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_MUL_BY THEN ASM_REWRITE_TAC[]);;

let BEAL_JETS_TAPER_UNIT_PROBE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u c.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ~(N = 0) /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u /\
        c IN ring_carrier (ring_of_integers k) /\
        tr_arith_fin_place_abv k v (inverse ta c) = &1
        ==> beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group (beal_stap_mod_ring k N))
              (\z. ring_additive_group (beal_stap_mod_ring k N))
              (beal_jets_taper_probe (beal_sm_series Z) k
                (tr_arith_fin_place_res_prime k v) e P b tt kappa a D N ta t u)
              (beal_jets_mul_by k N c) =
            beal_jets_taper_probe (beal_sm_series Z) k
              (tr_arith_fin_place_res_prime k v) e P b tt kappa a D N ta t u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JB_TAPER_LOW_UNIT) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN BEAL_JB_TAPER_LOW_TAC THEN
  BEAL_JB_TAPER_MOD_N_TAC THEN
  REWRITE_TAC[beal_jets_taper_probe] THEN
  ASM_SIMP_TAC[BEAL_JETS_DOWN_MUL_BY]);;

let BEAL_JETS_TAPER_SUPPLY_PROBE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    W ta t u x.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ~(N = 0) /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_angle_all a) x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x /\
        beal_pc_world_supplies (beal_sm_series Z)
          (\z. ring_additive_group (beal_jets_frame_x tt z)) W (beal_angle_cut a)
          (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u)
          (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b tt x)
        ==> beal_pc_world_supplies (beal_sm_series Z)
              (\z. ring_additive_group (beal_stap_mod_ring k N)) W (beal_angle_cut a)
              (beal_jets_taper_probe (beal_sm_series Z) k
                (tr_arith_fin_place_res_prime k v) e P b tt kappa a D N ta t u)
              (\z w. beal_stap_mod_map k N (x z w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_LOW_SPEC) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN BEAL_JB_TAPER_LOW_TAC THEN
  BEAL_JB_TAPER_MOD_N_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`]
   BEAL_PC_WORLD_SUPPLIES_NORMAL)) THEN
  ASM_REWRITE_TAC[BEAL_ANGLE_CUT_J] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world_supplies (beal_sm_series (Z:beal_sm))
      (\z. ring_additive_group
             (beal_stap_mod_ring (k:K ring)
                (tr_arith_fin_place_res_prime k v EXP 2)))
      W (beal_angle_cut a)
      (beal_jets_taper_low_probe (beal_sm_series Z) k
         (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa a D
         ta t u)
      (\z w. beal_stap_mod_map k (tr_arith_fin_place_res_prime k v EXP 2)
               (x z w))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`;
      `\z:beal_sm_iota. ring_additive_group
          (beal_stap_mod_ring (k:K ring)
             (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))`;
      `\z:beal_sm_iota. ring_additive_group
          (beal_stap_mod_ring (k:K ring)
             (tr_arith_fin_place_res_prime k v EXP 2))`;
      `W:beal_sm_world`; `beal_angle_cut a`;
      `beal_jets_taper_low_probe (beal_sm_series (Z:beal_sm)) (k:K ring)
         (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa a D
         ta t u`;
      `beal_jets_down (k:K ring) (tr_arith_fin_place_res_prime k v EXP 2)
         (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b):
       beal_sm_iota->idx->idx`;
      `\(z:beal_sm_iota) (w:beal_sm_samples).
          beal_stap_mod_map (k:K ring)
            (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
            (x z w)`]
     BEAL_PC_WORLD_SUPPLIES_IMAGE) THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_CUT_J] THEN
    ASM_SIMP_TAC[BEAL_JETS_DOWN_MOD_O] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    BEAL_JB_TAPER_FRAME_THEN(fun tt -> MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `k:K ring`;
      `tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
      `P:beal_prism`; `b:beal_budget`; tt;
      `W:beal_sm_world`; `beal_angle_cut a`;
      `beal_jets_taper_mixed (beal_sm_series (Z:beal_sm)) (k:K ring) e
         (P:beal_prism) b tt kappa a D ta t u`;
      `x:beal_sm_iota->beal_sm_samples->K`] BEAL_JETS_FRAME_SUPPLY_LIT)) THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_CUT_J; BEAL_ANGLE_CUT_I];
    ALL_TAC] THEN
  REWRITE_TAC[beal_jets_taper_probe] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `\z:beal_sm_iota. ring_additive_group (beal_stap_mod_ring (k:K ring) N)`;
    `\z:beal_sm_iota. ring_additive_group
        (beal_stap_mod_ring (k:K ring)
           (tr_arith_fin_place_res_prime k v EXP 2))`;
    `W:beal_sm_world`; `beal_angle_cut a`;
    `beal_jets_taper_low_probe (beal_sm_series (Z:beal_sm)) (k:K ring)
       (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa a D
       ta t u`;
    `beal_jets_down (k:K ring) (tr_arith_fin_place_res_prime k v EXP 2) N:
     beal_sm_iota->idx->idx`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        beal_stap_mod_map (k:K ring) N (x z w)`]
   BEAL_PC_WORLD_SUPPLIES_PULL) THEN
  ASM_REWRITE_TAC[BEAL_ANGLE_CUT_J] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_DOWN_MOD_O] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `\z:beal_sm_iota. ring_additive_group (beal_stap_mod_ring (k:K ring) N)`;
    `W:beal_sm_world`; `beal_angle_cut a`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        beal_stap_mod_map (k:K ring) N (x z w)`]
   BEAL_PC_WORLD_SUPPLIES_BOT) THEN
  ASM_REWRITE_TAC[BEAL_ANGLE_CUT_J; BEAL_ANGLE_CUT_I] THEN
  DISCH_THEN SUBST1_TAC THEN
  BEAL_PC_SIMP_TAC[RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP]]);;

(* ------------------------------------------------------------------------- *)
(* Gate supply.                                                              *)
(* ------------------------------------------------------------------------- *)

(* Proof helper (an OCaml value, no statement): a statement with the model   *)
(* block at the names of the goal and the given further arguments; and a     *)
(* lemma: the integers of k are closed under the multiplication of k.        *)
let beal_jb_taper_model_inst (tms:term list) (th:thm) : tactic =
  BEAL_JB_TAPER_FRAME_THEN(fun tt ->
    MP_TAC(ISPECL
     ([`k:K ring`; `v:K->bool`; `e:K->complex`; `av:complex->real`;
       `kappa:real`; `Z:beal_sm`; `P:beal_prism`; `b:beal_budget`; tt] @ tms)
     th)) THEN
  ASM_REWRITE_TAC[LE_0];;

let BEAL_JB_TAPER_INTEGER_MUL = prove
 (`!(k:K ring) a b.
        a IN ring_carrier (ring_of_integers k) /\
        b IN ring_carrier (ring_of_integers k)
        ==> ring_mul k a b IN ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS]);;

let BEAL_JETS_TAPER_SUPPLY = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    W ta t u l r c x y.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ~(N = 0) /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        c IN ring_carrier (ring_of_integers k) /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. y z w IN ring_carrier (ring_of_integers k)) /\
        beal_sm_realizes_profile k Z W (beal_cut_full (beal_angle_left a))
          (beal_band_up (beal_angle_leaf a D) (&0) l)
          (\z w. inverse ta (x z w)) /\
        beal_sm_realizes_profile k Z W (beal_cut_full (beal_angle_right a))
          (beal_band_up (beal_angle_leaf a D) (&0) r)
          (\z w. inverse ta (y z w)) /\
        beal_jets_taper_fits H t u /\ &0 <= l /\ &0 <= r /\
        (t <= (&1 - beal_angle_eta a) / &2 * (l + r) /\
         u <= (&1 - beal_angle_eta a) / &2 * min l r \/
         ring_divides (ring_of_integers k)
           (ring_of_num k (tr_arith_fin_place_res_prime k v)) c /\
         u <= (&1 - beal_angle_eta a) / &2 * (l + r))
        ==> beal_pc_world_supplies (beal_sm_series Z)
              (\z. ring_additive_group (beal_stap_mod_ring k N)) W (beal_angle_cut a)
              (beal_jets_taper_probe (beal_sm_series Z) k
                (tr_arith_fin_place_res_prime k v) e P b tt kappa a D N ta t u)
              (\z w. beal_stap_mod_map k N
                       (ring_mul k c (ring_mul k (x z w) (y z w))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JETS_TAPER_WRAP) THEN
  BEAL_JB_TAPER_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jets_taper_fits]) THEN
  SUBGOAL_THEN `&0 <= t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_world (beal_sm_series (Z:beal_sm)) (W:beal_sm_world)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_REALIZES_PROFILE_WORLD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:beal_sm_iota) (w:beal_sm_samples).
        ring_mul (k:K ring) (x z w) (y z w) IN
        ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JB_TAPER_INTEGER_MUL]; ALL_TAC] THEN
  MP_TAC(SPEC
   `\(z:beal_sm_iota) (w:beal_sm_samples).
        ring_mul (k:K ring) c (ring_mul k (x z w) (y z w))`
   (GEN `x:beal_sm_iota->beal_sm_samples->K`
     (SPEC_ALL BEAL_JETS_TAPER_SUPPLY_PROBE))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_JB_TAPER_INTEGER_MUL] THEN
  SUBGOAL_THEN
   `beal_pc_world_typed (beal_sm_series (Z:beal_sm))
      (W:beal_sm_world) (beal_angle_all a)
      (x:beal_sm_iota->beal_sm_samples->K) /\
    beal_pc_world_typed (beal_sm_series Z) W (beal_angle_all a)
      (y:beal_sm_iota->beal_sm_samples->K) /\
    beal_pc_world_at (beal_sm_series Z) W (vec 0) x /\
    beal_pc_world_at (beal_sm_series Z) W (vec 0) y`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_WORLD_TYPED_MONO THEN
      EXISTS_TAC `beal_angle_left a` THEN
      REWRITE_TAC[BEAL_ANGLE_LEFT_LE] THEN
      ONCE_REWRITE_TAC[GSYM BEAL_CUT_FULL_I] THEN
      MATCH_MP_TAC BEAL_JETS_READY_TYPED THEN ASM_MESON_TAC[];
      MATCH_MP_TAC BEAL_PC_WORLD_TYPED_MONO THEN
      EXISTS_TAC `beal_angle_right a` THEN
      REWRITE_TAC[BEAL_ANGLE_RIGHT_LE] THEN
      ONCE_REWRITE_TAC[GSYM BEAL_CUT_FULL_I] THEN
      MATCH_MP_TAC BEAL_JETS_READY_TYPED THEN ASM_MESON_TAC[];
      MATCH_MP_TAC BEAL_JETS_READY_FLOOR THEN ASM_MESON_TAC[];
      MATCH_MP_TAC BEAL_JETS_READY_FLOOR THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
      `beal_angle_all a`; `\z:beal_sm_iota. ring_mul (k:K ring)`;
      `x:beal_sm_iota->beal_sm_samples->K`;
      `y:beal_sm_iota->beal_sm_samples->K`] BEAL_PC_WORLD_TYPED_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPEC
     `\(z:beal_sm_iota) (y:K). ring_mul (k:K ring) c y` o
     MATCH_MP BEAL_PC_WORLD_TYPED_MAP) THEN
    REWRITE_TAC[];
    MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
      `(vec 0):real^2`; `\z:beal_sm_iota. ring_mul (k:K ring)`;
      `x:beal_sm_iota->beal_sm_samples->K`;
      `y:beal_sm_iota->beal_sm_samples->K`] BEAL_PC_WORLD_AT_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    BEAL_PC_MAP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_strip_wants (beal_jets_chart_rect b kappa D t)
      (beal_jets_freq (k:K ring) v kappa 0) D t /\
    beal_jets_strip_wants (beal_jets_chart_rect b kappa D u)
      (beal_jets_freq k v kappa 0) D u`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_JETS_FREQ_ZERO] THEN CONJ_TAC THEN
    MATCH_MP_TAC BEAL_JETS_CHART_WANTS THEN
    MAP_EVERY EXISTS_TAC
     [`tr_arith_fin_place_res_prime (k:K ring) v`; `D:beal_band`;
      `H:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [BEAL_JB_TAPER_FRAME_THEN(fun tt -> MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `k:K ring`;
      `tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
      `P:beal_prism`; `b:beal_budget`; tt;
      `W:beal_sm_world`; `beal_angle_cut a`;
      `beal_jets_taper_mixed (beal_sm_series (Z:beal_sm)) (k:K ring) e
         (P:beal_prism) b tt kappa a D ta t u`;
      `\(z:beal_sm_iota) (w:beal_sm_samples).
          ring_mul (k:K ring) (x z w) (y z w)`;
      `c:K`] BEAL_JETS_FRAME_SUPPLY_SMUL)) THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_CUT_J] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[beal_jets_taper_mixed] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_WORLD_SUPPLIES_SUP o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[BEAL_ANGLE_CUT_J]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[beal_jets_taper_layer] THEN CONJ_TAC THENL
     [beal_jb_taper_model_inst
       [`W:beal_sm_world`; `0`; `ta:K->K`; `a:beal_angle`;
        `D:beal_band`; `beal_jets_chart_rect b kappa D t`; `t:real`; `l:real`;
        `r:real`; `x:beal_sm_iota->beal_sm_samples->K`;
        `y:beal_sm_iota->beal_sm_samples->K`] BEAL_JETS_READY_MUL_ONE;
      beal_jb_taper_model_inst
       [`W:beal_sm_world`; `0`; `ta:K->K`; `a:beal_angle`;
        `D:beal_band`; `beal_jets_chart_rect b kappa D u`; `u:real`; `l:real`;
        `r:real`; `x:beal_sm_iota->beal_sm_samples->K`;
        `y:beal_sm_iota->beal_sm_samples->K`] BEAL_JETS_READY_MUL_TWO];
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_PRISM_OF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `beal_jets_prism_of (P:beal_prism) (c:K) IN
      ring_carrier (beal_jets_prism_ring P) /\
      ring_of_num (beal_jets_prism_ring P)
        (tr_arith_fin_place_res_prime (k:K ring) v) IN
      ring_carrier (beal_jets_prism_ring P) /\
      ring_divides (beal_jets_prism_ring P)
        (ring_of_num (beal_jets_prism_ring P)
           (tr_arith_fin_place_res_prime k v))
        (beal_jets_prism_of P c)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_NUM] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
        ASM SET_TAC[];
        MP_TAC(ISPECL
         [`ring_of_integers (k:K ring)`; `beal_jets_prism_ring (P:beal_prism)`;
          `beal_jets_prism_of (P:beal_prism)`;
          `ring_of_num (k:K ring) (tr_arith_fin_place_res_prime k v)`; `c:K`]
         RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[RING_OF_INTEGERS]
          (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)])];
      ALL_TAC] THEN
  BEAL_JB_TAPER_FRAME_THEN(fun tt -> MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `k:K ring`;
      `tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
      `P:beal_prism`; `b:beal_budget`; tt;
      `W:beal_sm_world`; `beal_angle_cut a`;
      `beal_jets_taper_mixed (beal_sm_series (Z:beal_sm)) (k:K ring) e
         (P:beal_prism) b tt kappa a D ta t u`;
      `\(z:beal_sm_iota) (w:beal_sm_samples).
          ring_mul (k:K ring) (x z w) (y z w)`;
      `c:K`] BEAL_JETS_FRAME_SUPPLY_STAR)) THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_CUT_J] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC BEAL_PC_WORLD_SUPPLIES_MONO THEN
    EXISTS_TAC
     `beal_jets_taper_layer (beal_sm_series (Z:beal_sm)) (k:K ring) e
        (P:beal_prism) b tt kappa a D ta 1 u` THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_CUT_J] THEN REPEAT CONJ_TAC THENL
     [beal_jb_taper_coeff BEAL_JETS_COEFF_STAR;
      REWRITE_TAC[beal_jets_taper_layer] THEN
      beal_jb_taper_model_inst
       [`W:beal_sm_world`; `0`; `ta:K->K`; `a:beal_angle`;
        `D:beal_band`; `beal_jets_chart_rect b kappa D u`; `u:real`; `l:real`;
        `r:real`; `x:beal_sm_iota->beal_sm_samples->K`;
        `y:beal_sm_iota->beal_sm_samples->K`] BEAL_JETS_READY_MUL_ONE;
      MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
      EXISTS_TAC
       `beal_jets_coeff_star (beal_sm_series (Z:beal_sm)) (beal_angle_mid a)
          (beal_jets_frame_x tt) (beal_jets_frame_c tt)
          (ring_of_num (beal_jets_prism_ring (P:beal_prism))
             (tr_arith_fin_place_res_prime (k:K ring) v))
          (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t
             u)` THEN
      ASM_REWRITE_TAC[] THEN
      beal_jb_taper_coeff BEAL_JETS_COEFF_STAR_ANTI]]);;

(* ------------------------------------------------------------------------- *)
(* Joint capacities.                                                         *)
(* ------------------------------------------------------------------------- *)

(* Without the hypothesis ~(N = 0) *)
let BEAL_JETS_TAPER_CAP_COOL = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    ta t u d.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_taper_fits H t u /\ &0 <= d
        ==> beal_pc_b_probe_cap (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_pc_b_probe_cool (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_jets_frame_x tt z))
                 (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa a D ta t u) d) =
            beal_band_len D * (max (t - d) (&0) + max (u - d) (&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_taper_fits] THEN STRIP_TAC THEN
  BEAL_JETS_TAPER_SETUP_TAC THEN
  SUBGOAL_THEN `&0 <= t /\ u <= H` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[beal_jets_taper_mixed; beal_jets_taper_layer] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_B_PROBE_COOL_SUP o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FRAME_JET];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `k:K ring`;
    `tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
    `P:beal_prism`; `b:beal_budget`] BEAL_JETS_FRAME_JET_COOL) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SMT_TAC[BEAL_JETS_STRIP_COOL_MONO; BEAL_JETS_CHART_MONO; BEAL_BAND_LE_REFL;
    BEAL_JETS_FRAME_CAP_MIXED; BEAL_JETS_STRIP_COOL; BEAL_JETS_CHART_AREA_COOL]);;

(* Proof helper (an OCaml value, no statement): the setup under the taper    *)
(* block without a fixed automorphism (the conditions of the taper, the      *)
(* series, BEAL_JETS_FRAME_TYPING, the strips of the rectangles, the literal *)
(* map).                                                                     *)
let BEAL_JB_TAPER_BLOCK_TAC : tactic =
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jets_taper]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ_ALT] BEAL_JETS_FRAME_TYPING)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!D t. beal_jets_strip b (beal_jets_chart_rect b kappa D t)`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_JETS_CHART_RECT]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_LIT);;

(* A lemma for BEAL_JETS_TAPER_CAP_JOINT: the join of the low probes, pulled *)
(* to the literals, is the pull of the join of the mixed probes.             *)
let BEAL_JB_TAPER_FSUP_LOW = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    s (t:(K->K)->real) (u:(K->K)->real).
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        FINITE s /\
        s SUBSET group_carrier (galois_group (subfield_generated k {},k) I) /\
        (!ta. ta IN s ==> beal_jets_taper_fits H (t ta) (u ta))
        ==> beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (\z. ring_additive_group
                     (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
              (beal_pc_b_probe_fsup (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)))
                 s
                 (\ta. beal_jets_taper_low_probe (beal_sm_series Z) k
                         (tr_arith_fin_place_res_prime k v) e P b tt kappa a D
                         ta (t ta) (u ta)))
              (beal_jets_down k (tr_arith_fin_place_res_prime k v EXP 2)
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)) =
            beal_pc_b_probe_pull (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_pc_b_probe_fsup (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_jets_frame_x tt z)) s
                 (\ta. beal_jets_taper_mixed (beal_sm_series Z) k e P b tt
                         kappa a D ta (t ta) (u ta)))
              (beal_jets_frame_literal tt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_JB_TAPER_BLOCK_TAC THEN BEAL_JB_TAPER_LOW_TAC THEN
  SUBGOAL_THEN
   `!ta. ta IN s
         ==> ta IN group_carrier
                    (galois_group (subfield_generated (k:K ring) {},k) I)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_B_PROBE_PULL_FINSET_SUP o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL_FINSET_SUP; BEAL_JETS_TAPER_MIXED;
    BEAL_PC_B_PROBE_FSUP_AGREE; BEAL_JETS_TAPER_LOW_SPEC]);;

let BEAL_JETS_TAPER_CAP_JOINT = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num)
    s (t:(K->K)->real) (u:(K->K)->real) d.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ~(N = 0) /\
        FINITE s /\
        s SUBSET group_carrier (galois_group (subfield_generated k {},k) I) /\
        (!ta. ta IN s ==> beal_jets_taper_fits H (t ta) (u ta)) /\
        &0 <= d
        ==> beal_pc_b_probe_cap (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group (beal_stap_mod_ring k N))
              (beal_pc_b_probe_cool (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_pc_b_probe_fsup (beal_sm_series Z) (beal_angle_mid a)
                    (\z. ring_additive_group (beal_stap_mod_ring k N)) s
                    (\ta. beal_jets_taper_probe (beal_sm_series Z) k
                      (tr_arith_fin_place_res_prime k v) e P b tt kappa a D N ta (t ta) (u ta)))
                 d) =
            beal_band_len D *
            sum s (\ta. max (t ta - d) (&0) + max (u ta - d) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  beal_jb_taper_fact (SPEC_ALL BEAL_JB_TAPER_FSUP_LOW) THEN
  BEAL_JB_TAPER_BLOCK_TAC THEN BEAL_JB_TAPER_LOW_TAC THEN
  BEAL_JB_TAPER_MOD_N_TAC THEN
  SUBGOAL_THEN
   `!ta. ta IN s
         ==> ta IN group_carrier
                    (galois_group (subfield_generated (k:K ring) {},k) I)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!ta t' u'.
        ta IN s
        ==> beal_pc_b_probe (beal_sm_series (Z:beal_sm)) (beal_angle_mid a)
              (\z. ring_additive_group (beal_jets_frame_x tt z))
              (beal_jets_taper_mixed (beal_sm_series Z) (k:K ring) e
                 (P:beal_prism) b tt kappa a D ta t' u')`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_TAPER_MIXED];
    ALL_TAC] THEN
  REWRITE_TAC[beal_jets_taper_probe] THEN
  ASM_SIMP_TAC[GSYM BEAL_PC_B_PROBE_PULL_FINSET_SUP] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_B_PROBE_COOL_PULL o
    rand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_B_PROBE_CAP_PULL o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_B_PROBE_COOL; BEAL_PC_B_PROBE_FSUP];
    DISCH_THEN SUBST1_TAC] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_angle_mid a`;
    `\z:beal_sm_iota. ring_additive_group
        (beal_stap_mod_ring (k:K ring)
           (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))`;
    `\z:beal_sm_iota. ring_additive_group
        (beal_stap_mod_ring (k:K ring)
           (tr_arith_fin_place_res_prime k v EXP 2))`;
    rand(lhand w);
    `beal_jets_down (k:K ring) (tr_arith_fin_place_res_prime k v EXP 2)
       (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b):
     beal_sm_iota->idx->idx`]
   BEAL_PC_B_PROBE_CAP_PULL)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_COOL THEN ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (rand o rand) BEAL_PC_B_PROBE_COOL_PULL o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_B_PROBE_COOL_PULL o
    rand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_B_PROBE_COOL_FINSET_SUP o
    rand o rator o rand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!ta. ta IN s
         ==> beal_jets_emb (k:K ring) e ta IN complex_embeddings k /\
             (0,beal_jets_emb k e ta) IN beal_jets_slot k`
  ASSUME_TAC THENL
   [X_GEN_TAC `ta:K->K` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_jets_slot; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[BEAL_JETS_EMB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ta. ta IN s
         ==> beal_pc_b_probe (beal_sm_series (Z:beal_sm)) (beal_angle_mid a)
               (\z. ring_additive_group (beal_jets_frame_x tt z))
               (beal_pc_b_probe_cool (beal_sm_series Z) (beal_angle_mid a)
                  (\z. ring_additive_group (beal_jets_frame_x tt z))
                  (beal_jets_taper_mixed (beal_sm_series Z) (k:K ring) e
                     (P:beal_prism) b tt kappa a D ta (t ta) (u ta)) d) /\
             beal_pc_probe_le
               (beal_pc_b_probe_cool (beal_sm_series Z) (beal_angle_mid a)
                  (\z. ring_additive_group (beal_jets_frame_x tt z))
                  (beal_jets_taper_mixed (beal_sm_series Z) k e P b tt kappa
                     a D ta (t ta) (u ta)) d)
               (beal_jets_taper_layer (beal_sm_series Z) k e P b tt kappa a D
                  ta 2 H)`
  ASSUME_TAC THENL
   [X_GEN_TAC `ta:K->K` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_B_PROBE_COOL THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
      EXISTS_TAC
       `beal_jets_taper_mixed (beal_sm_series (Z:beal_sm)) (k:K ring) e
          (P:beal_prism) b tt kappa a D ta (t ta) (u ta)` THEN
      ASM_SMT_TAC[BEAL_PC_B_PROBE_COOL_LE; BEAL_JETS_TAPER_MIXED_LE]];
    ALL_TAC] THEN
  BEAL_JB_TAPER_FRAME_THEN(fun tt -> W(fun (asl,w) -> MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `k:K ring`;
    `tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
    `P:beal_prism`; `b:beal_budget`; tt; `beal_angle_mid a`;
    `beal_jets_chart_rect b kappa D H`; rand(rator(rand(lhand w)))]
   BEAL_JETS_FRAME_CAP_LIT))) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_CHART_FULL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_B_PROBE_FSUP_LE o snd) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FRAME_F) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `ta:K->K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC
     `beal_jets_taper_layer (beal_sm_series (Z:beal_sm)) (k:K ring) e
        (P:beal_prism) b tt kappa a D ta 2 H` THEN
    ASM_SMT_TAC[beal_jets_taper_layer; BEAL_JETS_FRAME_JET_LE];
    DISCH_THEN SUBST1_TAC] THEN
  BEAL_JB_TAPER_FRAME_THEN(fun tt -> MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `k:K ring`;
    `tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`;
    `P:beal_prism`; `b:beal_budget`; tt; `beal_angle_mid a`; `0`; `2`;
    `s:(K->K)->bool`;
    `\ta:K->K. beal_jets_emb (k:K ring) e ta`;
    `\ta:K->K. beal_jets_chart_rect b kappa D H`;
    `\j:K->K. beal_pc_b_probe_cool (beal_sm_series (Z:beal_sm))
        (beal_angle_mid a)
        (\z. ring_additive_group (beal_jets_frame_x tt z))
        (beal_jets_taper_mixed (beal_sm_series Z) (k:K ring) e
           (P:beal_prism) b tt kappa a D j (t j) (u j)) d`]
   BEAL_JETS_FRAME_ADDITIVE_SLOTS)) THEN
  REWRITE_TAC[GSYM beal_jets_taper_layer] THEN
  ASM_SIMP_TAC[LE_0; ARITH] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[BEAL_JETS_DISCR_NORM]; ALL_TAC] THEN
    REWRITE_TAC[pairwise] THEN
    MAP_EVERY X_GEN_TAC [`ta:K->K`; `ta':K->K`] THEN STRIP_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ta:K->K = ta'` (fun th -> ASM_SMT_TAC[th]) THEN
    MATCH_MP_TAC BEAL_JETS_EMB_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `v:K->bool`; `e:K->complex`; `av:complex->real`] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `ta:K->K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(t:(K->K)->real) ta`; `(u:(K->K)->real) ta`]
   (GENL [`t:real`; `u:real`] (SPEC_ALL BEAL_JETS_TAPER_CAP_COOL))) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pack, and the law taper.                                              *)
(* ------------------------------------------------------------------------- *)

(* The data of the pack, its jet function *)
let beal_jets_taper_pack = new_definition
 `beal_jets_taper_pack (L:beal_series) (k:K ring) (p:num) (e:K->complex)
                       (P:beal_prism) (b:beal_budget) (tt:beal_frame)
                       (kappa:real) (a:beal_angle) (D:beal_band) (N:num) =
    (\(ta:K->K) (t:real) (u:real).
        beal_jets_taper_probe L k p e P b tt kappa a D N ta t u)`;;

(* For a taper it is a taper pack *)
let BEAL_JETS_TAPER_PACK = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt a D H (N:num).
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_taper k v e kappa Z b tt a D H N /\
        ~(N = 0)
        ==> beal_sm_taper_pack k v Z a D H N
              (beal_jets_taper_pack (beal_sm_series Z) k
                 (tr_arith_fin_place_res_prime k v) e P b tt kappa a D N)`,
  REPEAT STRIP_TAC THEN
  BEAL_JB_TAPER_BLOCK_TAC THEN
  REWRITE_TAC[beal_sm_taper_pack; beal_jets_taper_pack] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!ta t u.
        beal_pc_b_probe (beal_sm_series (Z:beal_sm)) (beal_angle_mid a)
          (\z. ring_additive_group (beal_stap_mod_ring (k:K ring) N))
          (beal_jets_taper_probe (beal_sm_series Z) k
             (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa
             a D N ta t u)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_TAPER_PROBE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the type of the jet function *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_B_PROBE_RAW THEN
    ASM_REWRITE_TAC[];
    (* floor *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_B_PROBE_FLOOR THEN
    ASM_REWRITE_TAC[];
    (* ceil *)
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM beal_pc_b_probe_ceil] THEN
    ASM_SIMP_TAC[BEAL_JETS_TAPER_CEIL_PROBE; beal_jets_taper_fits];
    (* stable *)
    MAP_EVERY X_GEN_TAC [`ta:K->K`; `t:real`; `u:real`; `c':idx`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `N:num`; `c':idx`]
      BEAL_STAP_MOD_MAP_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:K`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    MP_TAC(SPEC_ALL BEAL_JETS_TAPER_STABLE_PROBE) THEN
    ASM_REWRITE_TAC[beal_jets_taper_fits; beal_jets_mul_by;
                    beal_pc_b_probe_pull];
    (* unit *)
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_JETS_TAPER_UNIT_PROBE) THEN
    ASM_REWRITE_TAC[beal_jets_taper_fits; beal_jets_mul_by;
                    beal_pc_b_probe_pull];
    (* supply *)
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL BEAL_JETS_TAPER_SUPPLY) THEN
    ASM_REWRITE_TAC[beal_jets_taper_fits; beal_pc_world_supplies;
                    BEAL_ANGLE_CUT_J; BEAL_ANGLE_CUT_I];
    (* joint *)
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM BEAL_SM_SERIES_U] THEN
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `beal_angle_mid a`;
      `\z:beal_sm_iota. ring_additive_group (beal_stap_mod_ring (k:K ring) N)`;
      `s:(K->K)->bool`;
      `\ta:K->K. beal_jets_taper_probe (beal_sm_series (Z:beal_sm)) (k:K ring)
          (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa a D N
          ta (t ta) (u ta)`]
     BEAL_PC_B_PROBE_RAW_FINSET_SUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_B_PROBE_DEFECT_UP o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[BEAL_STAP_MOD_RING_GROUPS];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL BEAL_JETS_TAPER_CAP_JOINT) THEN
    ASM_REWRITE_TAC[beal_jets_taper_fits] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[beal_pc_b_probe_scale; BEAL_ANGLE_MASS_MID]]);;

(* The law taper: a taper pack exists *)
let BEAL_JETS_TAPER = prove
 (`!(k:K ring) v kappa (Z:beal_sm) a D H (N:num).
        beal_jets_lower (:R) (:B) (:I) k /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_band_hi D <= &(tr_arith_fin_place_res_prime k v) * beal_band_lo D /\
        &0 < H /\
        H * beal_band_hi D <= kappa * log(&(tr_arith_fin_place_res_prime k v)) /\
        ~(N = 0) /\
        ((tr_arith_fin_place_res_prime k v) EXP 2) divides N
        ==> ?J. beal_sm_taper_pack k v Z a D H N J`,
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
    `P:beal_prism`; `kappa:real`; `Z:beal_sm`; `beal_jets_need kappa D H`;
    `0`; `0`] BEAL_JETS_AVAILABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `beal_jets_taper_pack (beal_sm_series (Z:beal_sm)) (k:K ring)
      (tr_arith_fin_place_res_prime k v) e (P:beal_prism) b tt kappa a D
      N` THEN
  ASM_SIMP_TAC[BEAL_JETS_TAPER_PACK; beal_jets_taper; beal_jets_chart; REAL_LT_IMP_LE]);;

type_invention_error := false;;
