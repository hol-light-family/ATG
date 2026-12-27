(* ========================================================================= *)
(* The jet interface: the supply predicate beal_sm_feeds of two jet layers,  *)
(* the four packs of probes that the local jet theory hands to the           *)
(* calibration (beal_sm_taper_pack, beal_sm_sweep_pack, beal_sm_leaf_pack,   *)
(* beal_sm_flag_overlap), and the jet laws: the six laws that produce them,  *)
(* stated as the two predicates beal_jb_jet_api and                          *)
(* beal_jb_jet_api_flag_overlap.                                             *)
(*                                                                           *)
(*   beal_sm_feeds k Z W c s t x     the supply predicate (inductive:        *)
(*                                   BEAL_SM_FEEDS_RULES, _FEEDS_INDUCT,     *)
(*                                   _FEEDS_CASES; the four rules:           *)
(*                                   BEAL_SM_FEEDS_EXACT, _FEEDS_ADD,        *)
(*                                   _FEEDS_SMUL, _FEEDS_MUL)                *)
(*   beal_sm_taper_pack k v Z a D H N J                                      *)
(*                                   J is a taper pack (the pack is its jet  *)
(*                                   function: J ta t u)                     *)
(*   beal_sm_sweep_tile k v          the sweep tile (a ring on codes)        *)
(*   beal_sm_sweep_pack k v Z c P H r                                        *)
(*                                   r is a sweep pack (the pack is the pair *)
(*                                   r = (N,jet))                            *)
(*   beal_sm_sweep_pack_n r, beal_sm_sweep_pack_jet r s t                    *)
(*                                   its components                          *)
(*   beal_sm_overlap_coords s        the overlap coordinates (a set of idx)  *)
(*   beal_sm_leaf_pack k Z kappa s si t loss lp                              *)
(*                                   lp is a leaf pack (the pack is the pair *)
(*                                   lp = (N,probe))                         *)
(*   beal_sm_leaf_pack_n lp, beal_sm_leaf_pack_probe lp                      *)
(*                                   its components                          *)
(*   beal_sm_flag_overlap k v Z kappa s c d U0 U loss N P                    *)
(*                                   P is a flag overlap (the overlap is its *)
(*                                   probe)                                  *)
(*   beal_jb_jet_api k v kappa Z     the five jet laws for ONE scaled model  *)
(*   beal_jb_jet_api_flag_overlap (:B) (:I) k emb                            *)
(*                                   the sixth jet law (it quantifies over   *)
(*                                   ALL scaled models inside)               *)
(*   BEAL_SM_TAPER_PACK_..., BEAL_SM_SWEEP_PACK_..., BEAL_SM_LEAF_PACK_...,  *)
(*   BEAL_SM_FLAG_OVERLAP_..., BEAL_JB_JET_API_...                           *)
(*                                   the projections                         *)
(*                                                                           *)
(* THE JET LAWS THEMSELVES are theorems of                                   *)
(* Beal/beal_jet_bounds_local_jets.ml:                                       *)
(*   BEAL_JETS_JETS              !(k:K ring) v kappa (Z:beal_sm).            *)
(*                                 galois_extension                          *)
(*                                   (subfield_generated k {},k) I /\        *)
(*                                 beal_sm_scaled_model k v kappa Z          *)
(*                                 ==> beal_jb_jet_api k v kappa Z           *)
(*   BEAL_JETS_JETS_FLAG_OVERLAP !k emb. beal_spectral_field k /\            *)
(*                                 galois_extension                          *)
(*                                   (subfield_generated k {},k) I /\        *)
(*                                 beal_spectral_place_emb k emb             *)
(*                                 ==> beal_jb_jet_api_flag_overlap          *)
(*                                       (:B) (:I) k emb                     *)
(* They are about all scaled models at the places of k, hence about all      *)
(* types B (arena) and I (outer index). This file has no statement that the  *)
(* laws hold.                                                                *)
(* HOW A FILE ABOVE USES THEM:                                               *)
(*  1. Its statements have the typing hypotheses only: number_field k (or    *)
(*     beal_spectral_field k), galois_extension (subfield_generated k {},k)  *)
(*     I, the scaled models. beal_jb_jet_api and                             *)
(*     beal_jb_jet_api_flag_overlap are not among their hypotheses (but      *)
(*     see 4).                                                               *)
(*  2. In a proof the law of the taper packs is BEAL_JB_JET_API_TAPER        *)
(*     (MATCH_MP BEAL_JETS_JETS typing) applied to the hypotheses; likewise  *)
(*     _SWEEP, _REALIZES_PROFILE_FROB, _FEEDS_FROB, _COVERS. The sixth law   *)
(*     is BEAL_JB_JET_API_FLAG_OVERLAP (MATCH_MP BEAL_JETS_JETS_FLAG_OVERLAP *)
(*     typing) at the types B, I of the scaled models of that file.          *)
(*  3. The file needs Beal/beal_jet_bounds_jet_laws.ml and                   *)
(*     Beal/beal_jet_bounds_local_jets.ml. No load cycle arises: no file     *)
(*     below Beal/beal_jet_bounds_local_jets.ml uses the jet laws.           *)
(*  4. Some statements are proved through an auxiliary lemma with the        *)
(*     explicit hypothesis beal_jb_jet_api k v kappa Z for the models it     *)
(*     uses (if the statement quantifies over models: !kappa Z.              *)
(*     beal_sm_scaled_model k v kappa Z ==> beal_jb_jet_api k v kappa Z), or *)
(*     beal_jb_jet_api_flag_overlap (:B) (:I) k emb, from which the          *)
(*     statement follows by MATCH_MP with BEAL_JETS_JETS (for instance       *)
(*     BEAL_CAL_TAPER_THERMAL_OF_LAWS of                                     *)
(*     Beal/beal_calibration_taper_thermal.ml).                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The field type. beal_sm_feeds, beal_sm_taper_pack, beal_sm_sweep_tile,  *)
(*   beal_sm_sweep_pack and beal_jb_jet_api are over the type variable K:    *)
(*   the number field is k:K ring, O_K is ring_carrier (ring_of_integers k), *)
(*   a finite place is v with v IN tr_arith_fin_place k, its residue         *)
(*   characteristic p is tr_arith_fin_place_res_prime k v, its absolute      *)
(*   value is tr_arith_fin_place_abv k v, the Galois group is group_carrier  *)
(*   (galois_group (subfield_generated k {},k) I) (elements ta, sg: maps     *)
(*   K->K), the action of ta^-1 on a value is inverse ta (x z w), the        *)
(*   discriminant as an element of K is ring_of_int k                        *)
(*   (number_field_discriminant k), the degree of K over Q is                *)
(*   extension_degree (subfield_generated k {},k) I. What depends on an      *)
(*   input s (beal_sm_overlap_coords, beal_sm_leaf_pack,                     *)
(*   beal_sm_flag_overlap, beal_jb_jet_api_flag_overlap) is at the type      *)
(*   COMPLEX: k:complex ring, s:beal_input (Beal/beal_spectral.ml), and a    *)
(*   scaled model there is annotated                                         *)
(*   (Z:(complex->B)#(I)net#(I->beal_lm)#(I->real)#(I->real)) (the           *)
(*   abbreviation beal_sm has the type variable K). All arithmetic of values *)
(*   in O_K is written in the ring operations of k (ring_add k, ring_mul k,  *)
(*   ring_sub k, ring_of_int k), also at the type complex.                   *)
(* - A scaled model is Z:beal_sm with the hypothesis beal_sm_scaled_model k  *)
(*   v kappa Z in the statements (never inside the predicates of this file,  *)
(*   except under the quantifiers of beal_jb_jet_api_flag_overlap); its      *)
(*   series is beal_sm_series Z, on the index type beal_sm_iota (total       *)
(*   indices z), and a constant asymptotic quantity a is \z. a with          *)
(*   beal_asym_eq, beal_asym_le (beal_sm_uu Z).                              *)
(* - A world value x in O_K is                                               *)
(*   x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->K with                 *)
(*   !z w. x z w IN ring_carrier (ring_of_integers k); x + y, a . x, x * y   *)
(*   are pointwise: \z w. ring_add k (x z w) (y z w), ... (as in             *)
(*   Beal/beal_sector_tap_basic.ml). A family of such values over a finite   *)
(*   index set J (beal_spectral_input_rows s, beal_sm_overlap_coords s) is   *)
(*   x:idx->..., used on J only.                                             *)
(* - The residue ring of O_K modulo N, on codes, is beal_stap_mod_ring k N,  *)
(*   and the residue of a is beal_stap_mod_map k N a                         *)
(*   (Beal/beal_sector_tap_support_mod_o.ml). As the value group of a probe  *)
(*   it is the family \z. ring_additive_group (beal_stap_mod_ring k N); the  *)
(*   multiplication by c is \z x. ring_mul (beal_stap_mod_ring k N) c x. The *)
(*   probes of beal_sm_leaf_pack and beal_sm_flag_overlap have as values the *)
(*   functions from an index set J to that ring: the family                  *)
(*   \z. beal_ix_pi_group J (\j. ring_additive_group (beal_stap_mod_ring k   *)
(*   N)) (Beal/beal_lib_ix.ml), and the value with the components the        *)
(*   residues of x j is \z w. ixfun J (\j. beal_stap_mod_map k N (x j z w)). *)
(* - Probes: the pull of P (on the family X) at 0 by f is beal_pc_probe_pull *)
(*   L si X X P (vec 0) f; the focus of P (on the sector sj) on si at 0 is   *)
(*   beal_pc_probe_focus L sj X P si (vec 0); the order of probes is         *)
(*   beal_pc_probe_le P Q; the sup over a finite nonempty index set is       *)
(*   beal_pc_probe_fsup; the defect and the cap of a probe                   *)
(*   (beal_pc_probe_defect, beal_pc_probe_cap) are sequences. Readings: the  *)
(*   atom environment of the sector beal_cut_j c with the values of the      *)
(*   sweep tile is the constant family \z. beal_cone_env_atom (beal_cut_j c) *)
(*   (ring_carrier (beal_sm_sweep_tile k v)).                                *)
(* - beal_sm_feeds is an inductive predicate with the parameters k, Z, W. It *)
(*   is NORMALIZED like beal_pc_world_has_tap_mod and                        *)
(*   beal_sm_realizes_profile: every rule has the typing of its arguments    *)
(*   (the slot s is a slot of k: beal_packet_slot k s; the scalar a of       *)
(*   BEAL_SM_FEEDS_SMUL and the values x, y of BEAL_SM_FEEDS_MUL are         *)
(*   integral), so beal_sm_feeds implies that W is a world of the series,    *)
(*   that s is a slot and that x is integral (BEAL_SM_FEEDS_WORLD,           *)
(*   _FEEDS_SLOT, _FEEDS_VAL, proved by induction), and a statement with a   *)
(*   hypothesis beal_sm_feeds needs none of the three.                       *)
(* - The packs are DATA with a validity predicate. A taper pack is its jet   *)
(*   function J:(K->K)->real->real->probe; a sweep pack the pair (N,jet); a  *)
(*   leaf pack the pair (N,probe); a flag overlap its probe. That there is a *)
(*   taper pack is ?J. beal_sm_taper_pack k v Z a D H N J. The conjuncts of  *)
(*   the predicates are, in this order: the conditions on the PARAMETERS     *)
(*   (~(N = 0): BEAL_SM_TAPER_PACK_NE_ZERO; &0 < kappa), that the N of a     *)
(*   pair is not 0                                                           *)
(*   (BEAL_SM_SWEEP_PACK_NE, BEAL_SM_LEAF_PACK_NE), the TYPE of the data     *)
(*   (jet ta t u is a probe for ta in the Galois group, jet s t for a slot   *)
(*   s: BEAL_SM_TAPER_PACK_JET, BEAL_SM_SWEEP_PACK_JET,                      *)
(*   BEAL_SM_LEAF_PACK_PROBE, BEAL_SM_FLAG_OVERLAP_PROBE), and the           *)
(*   conditions of the pack (the floor, BEAL_SM_TAPER_PACK_CEIL, _STABLE,    *)
(*   _UNIT, _SUPPLY, _JOINT; the floor, BEAL_SM_SWEEP_PACK_CEIL, _STABLE,    *)
(*   _SUPPLY, _DEFECT, _JOINT; BEAL_SM_LEAF_PACK_FLOOR, _CAP, _SUPPLY;       *)
(*   the floor, BEAL_SM_FLAG_OVERLAP_CEIL, _LE_CAP, _BY_MARKER, _BY_TAPS).   *)
(*   The packs are not normalized: nothing is said about jet at maps outside *)
(*   the Galois group or at invalid slots. The predicates do not contain the *)
(*   validity of Z or of s.                                                  *)
(* - Slots: s:beal_packet_slot = (sigma,band) (Beal/beal_packet.ml); the     *)
(*   slot of ta with the scaled band of the input s is the pair              *)
(*   (ta,beal_band_scale (beal_spectral_input_band s) kappa). The order of   *)
(*   bands is beal_band_le; a band as a set is beal_band_set.                *)
(* - Rows: the rows of the input s are beal_spectral_input_rows s, and       *)
(*   beal_sm_overlap_coords s is their ixsum with ixnums 2 (Ixn 0, Ixn 1),   *)
(*   with the injections ixinl, ixinr; the slot of ta as a row is            *)
(*   beal_spectral_input_slot_ix s ta; the two entries of the row i are FST  *)
(*   and SND of beal_spectral_input_l_ix s i; the sums over the two columns  *)
(*   are written out with ring_add k; the two entries of alpha of the flag   *)
(*   are FST and SND of beal_spectral_flag_alpha (integers, cast by          *)
(*   ring_of_int k), likewise beal_spectral_flag_beta.                       *)
(* - Logarithms: the logarithm of the residue characteristic is              *)
(*   log(&(tr_arith_fin_place_res_prime k v)) (a prime, under the typing of  *)
(*   the laws); the logarithm of the absolute value of the discriminant in   *)
(*   BEAL_SM_FLAG_OVERLAP_LE_CAP is lib_rlog (the predicate has no           *)
(*   hypothesis that makes the argument positive).                           *)
(* - The law BEAL_JB_JET_API_COVERS quantifies over a finite index set: a    *)
(*   finite set Y of idx with D:idx->beal_band used on Y; p^n for an integer *)
(*   n is zpow. In the laws the windows are beal_prof_window (&0) g.         *)
(* - The law beal_jb_jet_api_flag_overlap: loss, the threshold of t, the     *)
(*   threshold of U and q are chosen BEFORE the scaled models (they are      *)
(*   uniform in kappa and Z). A HOL formula cannot quantify over types, so   *)
(*   the predicate has the types B and I of the models as phantom arguments  *)
(*   (as beal_lm_bose_laws_ask_seed of Beal/beal_bose.ml): the definition    *)
(*   has two set variables bty:B->bool, ity:I->bool, which it does not use,  *)
(*   and every use is at the universal sets (:B) (:I). The predicates        *)
(*   beal_sb_leaf_ready, beal_sb_has_overlap, beal_sb_prepared of            *)
(*   Beal/beal_spectral_bound_setup.ml quantify over all scaled models in    *)
(*   the same way and have the same phantom types. emb is the family of      *)
(*   absolute values of the input (Beal/beal_spectral.ml): the law is for    *)
(*   every valid input for emb.                                              *)
(* - Typing is explicit: in beal_sm_feeds (above); in                        *)
(*   BEAL_SM_TAPER_PACK_UNIT and BEAL_SM_TAPER_PACK_SUPPLY c is in O_K; in   *)
(*   BEAL_SM_TAPER_PACK_SUPPLY x and y are integral (it also follows from    *)
(*   the two realizations, which give it for the conjugates); in             *)
(*   BEAL_SM_LEAF_PACK_SUPPLY the x i are integral (that W is a world        *)
(*   follows from the hypothesis on the probe, a probe being normalized);    *)
(*   BEAL_SM_FLAG_OVERLAP_BY_MARKER and BEAL_SM_FLAG_OVERLAP_BY_TAPS have no *)
(*   typing hypothesis: their first hypothesis, beal_pc_world_has_tap_mod at *)
(*   all coordinates, gives the world and the integrality of every x i       *)
(*   (beal_pc_world_has_tap_mod is normalized, and the set of coordinates is *)
(*   not empty); in the law BEAL_JB_JET_API_COVERS x is integral (it also    *)
(*   follows from the hypothesis at the unit of the Galois group).           *)
(* - In BEAL_SM_TAPER_PACK_JOINT and BEAL_SM_SWEEP_PACK_JOINT the index set  *)
(*   is a finite set of elements of the Galois group (of slots of k).        *)
(* - BEAL_SM_SWEEP_PACK_JOINT: the hypothesis that y is a lift is stated on  *)
(*   the carrier of the tile ring, with the integrality of y x.              *)
(* - That k is Galois over Q is a hypothesis of BEAL_JETS_JETS and           *)
(*   BEAL_JETS_JETS_FLAG_OVERLAP, not a part of the predicates.              *)
(* The theorems of this file: the four rules of beal_sm_feeds as separate    *)
(* theorems and its normalization; projections of the conjuncts of the four  *)
(* packs, with the components of an explicit pair                            *)
(* (BEAL_SM_LEAF_PACK_CLAUSES); BEAL_SM_OVERLAP_COORDS and                   *)
(* BEAL_SM_OVERLAP_COORDS_FINITE; the six laws as projections of the two     *)
(* predicates. All are proved by unfolding or by rule induction.             *)
(* Inputs: Beal/beal_packet.ml (slots, beal_angle_leaf, beal_angle_cut;      *)
(* through it Beal/beal_angle.ml, Beal/beal_band.ml, Beal/beal_cut.ml),      *)
(* Beal/beal_spectral.ml (inputs, flags, rows), Beal/beal_frobenius.ml       *)
(* (beal_frob), Beal/beal_scaled_model_profile_realization.ml                *)
(* (beal_sm_realizes_profile; through it Beal/beal_profile_band.ml:          *)
(* beal_band_up, and the series of a scaled model),                          *)
(* Beal/beal_sector_tap_definitions.ml (beal_pc_world_has_tap_mod; through   *)
(* it the residue rings on codes and the constants of the probe calculus).   *)
(* Arithmetic priority: real. Natural-number binders (N:num, q:num) and the  *)
(* integer n of the law BEAL_JB_JET_API_COVERS are annotated where the       *)
(* context does not fix them.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 55 of the 63 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_packet.ml";;
needs "Beal/beal_spectral.ml";;
needs "Beal/beal_frobenius.ml";;
needs "Beal/beal_scaled_model_profile_realization.ml";;
needs "Beal/beal_sector_tap_definitions.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Marker propagation: the supply of two jet layers.                         *)
(* ------------------------------------------------------------------------- *)

(* The supply predicate beal_sm_feeds: syntactic supply of two jet layers on *)
(* the band of the slot, through height t from floor zero, across the sector *)
(* beal_cut_j c. Slot action: reads sigma^-1 . x. Parameters: k, Z, W.       *)
let BEAL_SM_FEEDS_RULES,BEAL_SM_FEEDS_INDUCT,BEAL_SM_FEEDS_CASES =
  new_inductive_definition
  `(!c s t x.
        beal_packet_slot k s /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c t 0 x
        ==> beal_sm_feeds (k:K ring) (Z:beal_sm) W c s t x) /\
   (!c s t x y.
        beal_sm_feeds k Z W c s t x /\ beal_sm_feeds k Z W c s t y
        ==> beal_sm_feeds k Z W c s t (\z w. ring_add k (x z w) (y z w))) /\
   (!c s t x a.
        beal_sm_feeds k Z W c s t x /\
        a IN ring_carrier (ring_of_integers k)
        ==> beal_sm_feeds k Z W c s t (\z w. ring_mul k a (x z w))) /\
   (!a s t h x y.
        beal_packet_slot k s /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. y z w IN ring_carrier (ring_of_integers k)) /\
        &4 * t <= h /\
        beal_sm_realizes_profile k Z W (beal_cut_full (beal_angle_left a))
          (beal_band_up (beal_angle_leaf a (beal_packet_slot_band s)) (&0) h)
          (\z w. inverse (beal_packet_slot_sigma s) (x z w)) /\
        beal_sm_realizes_profile k Z W (beal_cut_full (beal_angle_right a))
          (beal_band_up (beal_angle_leaf a (beal_packet_slot_band s)) (&0) h)
          (\z w. inverse (beal_packet_slot_sigma s) (y z w))
        ==> beal_sm_feeds k Z W (beal_angle_cut a) s t
              (\z w. ring_mul k (x z w) (y z w)))`;;

(* The four rules as separate theorems *)
let BEAL_SM_FEEDS_EXACT = prove
 (`!(k:K ring) (Z:beal_sm) W c s t x.
        beal_packet_slot k s /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c t 0 x
        ==> beal_sm_feeds k Z W c s t x`,
  REWRITE_TAC[BEAL_SM_FEEDS_RULES]);;

let BEAL_SM_FEEDS_ADD = prove
 (`!(k:K ring) (Z:beal_sm) W c s t x y.
        beal_sm_feeds k Z W c s t x /\ beal_sm_feeds k Z W c s t y
        ==> beal_sm_feeds k Z W c s t (\z w. ring_add k (x z w) (y z w))`,
  REWRITE_TAC[BEAL_SM_FEEDS_RULES]);;

let BEAL_SM_FEEDS_SMUL = prove
 (`!(k:K ring) (Z:beal_sm) W c s t x a.
        beal_sm_feeds k Z W c s t x /\
        a IN ring_carrier (ring_of_integers k)
        ==> beal_sm_feeds k Z W c s t (\z w. ring_mul k a (x z w))`,
  REWRITE_TAC[BEAL_SM_FEEDS_RULES]);;

let BEAL_SM_FEEDS_MUL = prove
 (`!(k:K ring) (Z:beal_sm) W a s t h x y.
        beal_packet_slot k s /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        (!z w. y z w IN ring_carrier (ring_of_integers k)) /\
        &4 * t <= h /\
        beal_sm_realizes_profile k Z W (beal_cut_full (beal_angle_left a))
          (beal_band_up (beal_angle_leaf a (beal_packet_slot_band s)) (&0) h)
          (\z w. inverse (beal_packet_slot_sigma s) (x z w)) /\
        beal_sm_realizes_profile k Z W (beal_cut_full (beal_angle_right a))
          (beal_band_up (beal_angle_leaf a (beal_packet_slot_band s)) (&0) h)
          (\z w. inverse (beal_packet_slot_sigma s) (y z w))
        ==> beal_sm_feeds k Z W (beal_angle_cut a) s t
              (\z w. ring_mul k (x z w) (y z w))`,
  REWRITE_TAC[BEAL_SM_FEEDS_RULES]);;

(* The normalization of beal_sm_feeds: W is a world of the series *)
let BEAL_SM_FEEDS_WORLD = prove
 (`!(k:K ring) (Z:beal_sm) W c s t x.
        beal_sm_feeds k Z W c s t x ==> beal_pc_world (beal_sm_series Z) W`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_SM_FEEDS_INDUCT THEN
  SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_WORLD; BEAL_SM_REALIZES_PROFILE_WORLD]);;

(* s is a slot of k *)
let BEAL_SM_FEEDS_SLOT = prove
 (`!(k:K ring) (Z:beal_sm) W c s t x.
        beal_sm_feeds k Z W c s t x ==> beal_packet_slot k s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_SM_FEEDS_INDUCT THEN SIMP_TAC[]);;

(* x is integral *)
let BEAL_SM_FEEDS_VAL = prove
 (`!(k:K ring) (Z:beal_sm) W c s t x.
        beal_sm_feeds k Z W c s t x
        ==> !z w. x z w IN ring_carrier (ring_of_integers k)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_SM_FEEDS_INDUCT THEN ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_VAL;
    RING_OF_INTEGERS; RING_ADD; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Unramified taper.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The taper pack: one low-energy band, a one-layer and a two-layer jet at   *)
(* given heights jointly (first height: one layer; second height: both       *)
(* layers). The pack is its jet function J.                                  *)
let beal_sm_taper_pack = new_definition
 `beal_sm_taper_pack (k:K ring) (v:K->bool) (Z:beal_sm) (a:beal_angle)
                     (D:beal_band) (H:real) (N:num)
                     (J:(K->K)->real->real->
                        beal_sm_world->
                        beal_sm_value->
                        bool) <=>
    ~(N = 0) /\
    (!ta t u.
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_probe (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group (beal_stap_mod_ring k N)) (J ta t u)) /\
    (!ta t u.
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        &0 <= u /\ u <= t /\ t <= H
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N)) (vec 0))
              (J ta t u)) /\
    (!ta t u.
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        &0 <= u /\ u <= t /\ t <= H
        ==> beal_pc_probe_le (J ta t u)
              (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_cone_up t))) /\
    (!ta t u c.
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        c IN ring_carrier (beal_stap_mod_ring k N) /\
        &0 <= u /\ u <= t /\ t <= H
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (J ta t u) (vec 0)
                 (\z x. ring_mul (beal_stap_mod_ring k N) c x))
              (J ta t u)) /\
    (!ta t u c.
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        c IN ring_carrier (ring_of_integers k) /\
        tr_arith_fin_place_abv k v (inverse ta c) = &1 /\
        &0 <= u /\ u <= t /\ t <= H
        ==> beal_pc_probe_pull (beal_sm_series Z) (beal_angle_mid a)
              (\z. ring_additive_group (beal_stap_mod_ring k N))
              (\z. ring_additive_group (beal_stap_mod_ring k N))
              (J ta t u) (vec 0)
              (\z x. ring_mul (beal_stap_mod_ring k N)
                              (beal_stap_mod_map k N c) x) =
            J ta t u) /\
    (!W ta t u l r c x y.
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
        &0 <= u /\ u <= t /\ t <= H /\ &0 <= l /\ &0 <= r /\
        (t <= (&1 - beal_angle_eta a) / &2 * (l + r) /\
         u <= (&1 - beal_angle_eta a) / &2 * min l r \/
         ring_divides (ring_of_integers k)
           (ring_of_num k (tr_arith_fin_place_res_prime k v)) c /\
         u <= (&1 - beal_angle_eta a) / &2 * (l + r))
        ==> beal_pc_world_has W
              (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (J ta t u) (beal_angle_all a) (vec 0))
              (\z w. beal_stap_mod_map k N
                       (ring_mul k c (ring_mul k (x z w) (y z w))))) /\
    (!s t u d.
        FINITE s /\ ~(s = {}) /\
        s SUBSET group_carrier (galois_group (subfield_generated k {},k) I) /\
        (!ta. ta IN s ==> &0 <= u ta /\ u ta <= t ta /\ t ta <= H) /\
        &0 <= d
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_defect (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_stap_mod_ring k N))
                 (beal_pc_probe_fsup s (\ta. J ta (t ta) (u ta)))
                 (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid a)
                    (\z. ring_additive_group (beal_stap_mod_ring k N))
                    (beal_cone_up d)))
              (\z. beal_angle_omega a * beal_band_len D *
                   sum s (\ta. max (t ta - d) (&0) + max (u ta - d) (&0))))`;;

(* The projections of beal_sm_taper_pack: the condition on N *)
let BEAL_SM_TAPER_PACK_NE_ZERO = prove
 (`!(k:K ring) v (Z:beal_sm) a D H N J.
        beal_sm_taper_pack k v Z a D H N J
        ==> ~(N = 0)`,
  SIMP_TAC[beal_sm_taper_pack]);;

(* the type of the jet *)
let BEAL_SM_TAPER_PACK_JET = prove
 (`!(k:K ring) v (Z:beal_sm) a D H N J.
        beal_sm_taper_pack k v Z a D H N J
        ==> (!ta t u.
                ta IN group_carrier (galois_group (subfield_generated k {},k) I)
                ==> beal_pc_probe (beal_sm_series Z) (beal_angle_mid a)
                      (\z. ring_additive_group (beal_stap_mod_ring k N)) (J ta t u))`,
  ASM_SMT_TAC[beal_sm_taper_pack]);;

let BEAL_SM_TAPER_PACK_CEIL = prove
 (`!(k:K ring) v (Z:beal_sm) a D H N J.
        beal_sm_taper_pack k v Z a D H N J
        ==> (!ta t u.
                ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
                &0 <= u /\ u <= t /\ t <= H
                ==> beal_pc_probe_le (J ta t u)
                      (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid a)
                         (\z. ring_additive_group (beal_stap_mod_ring k N))
                         (beal_cone_up t)))`,
  ASM_SMT_TAC[beal_sm_taper_pack]);;

let BEAL_SM_TAPER_PACK_STABLE = prove
 (`!(k:K ring) v (Z:beal_sm) a D H N J.
        beal_sm_taper_pack k v Z a D H N J
        ==> (!ta t u c.
                ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
                c IN ring_carrier (beal_stap_mod_ring k N) /\
                &0 <= u /\ u <= t /\ t <= H
                ==> beal_pc_probe_le
                      (beal_pc_probe_pull (beal_sm_series Z) (beal_angle_mid a)
                         (\z. ring_additive_group (beal_stap_mod_ring k N))
                         (\z. ring_additive_group (beal_stap_mod_ring k N))
                         (J ta t u) (vec 0)
                         (\z x. ring_mul (beal_stap_mod_ring k N) c x))
                      (J ta t u))`,
  ASM_SMT_TAC[beal_sm_taper_pack]);;

let BEAL_SM_TAPER_PACK_UNIT = prove
 (`!(k:K ring) v (Z:beal_sm) a D H N J.
        beal_sm_taper_pack k v Z a D H N J
        ==> (!ta t u c.
                ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
                c IN ring_carrier (ring_of_integers k) /\
                tr_arith_fin_place_abv k v (inverse ta c) = &1 /\
                &0 <= u /\ u <= t /\ t <= H
                ==> beal_pc_probe_pull (beal_sm_series Z) (beal_angle_mid a)
                      (\z. ring_additive_group (beal_stap_mod_ring k N))
                      (\z. ring_additive_group (beal_stap_mod_ring k N))
                      (J ta t u) (vec 0)
                      (\z x. ring_mul (beal_stap_mod_ring k N)
                                      (beal_stap_mod_map k N c) x) =
                    J ta t u)`,
  ASM_SMT_TAC[beal_sm_taper_pack]);;

let BEAL_SM_TAPER_PACK_SUPPLY = prove
 (`!(k:K ring) v (Z:beal_sm) a D H N J.
        beal_sm_taper_pack k v Z a D H N J
        ==> (!W ta t u l r c x y.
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
                &0 <= u /\ u <= t /\ t <= H /\ &0 <= l /\ &0 <= r /\
                (t <= (&1 - beal_angle_eta a) / &2 * (l + r) /\
                 u <= (&1 - beal_angle_eta a) / &2 * min l r \/
                 ring_divides (ring_of_integers k)
                   (ring_of_num k (tr_arith_fin_place_res_prime k v)) c /\
                 u <= (&1 - beal_angle_eta a) / &2 * (l + r))
                ==> beal_pc_world_has W
                      (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid a)
                         (\z. ring_additive_group (beal_stap_mod_ring k N))
                         (J ta t u) (beal_angle_all a) (vec 0))
                      (\z w. beal_stap_mod_map k N
                               (ring_mul k c (ring_mul k (x z w) (y z w)))))`,
  ASM_SMT_TAC[beal_sm_taper_pack]);;

let BEAL_SM_TAPER_PACK_JOINT = prove
 (`!(k:K ring) v (Z:beal_sm) a D H N J.
        beal_sm_taper_pack k v Z a D H N J
        ==> (!s t u d.
                FINITE s /\ ~(s = {}) /\
                s SUBSET group_carrier (galois_group (subfield_generated k {},k) I) /\
                (!ta. ta IN s ==> &0 <= u ta /\ u ta <= t ta /\ t ta <= H) /\
                &0 <= d
                ==> beal_asym_eq (beal_sm_uu Z)
                      (beal_pc_probe_defect (beal_sm_series Z) (beal_angle_mid a)
                         (\z. ring_additive_group (beal_stap_mod_ring k N))
                         (beal_pc_probe_fsup s (\ta. J ta (t ta) (u ta)))
                         (beal_pc_probe_tap (beal_sm_series Z) (beal_angle_mid a)
                            (\z. ring_additive_group (beal_stap_mod_ring k N))
                            (beal_cone_up d)))
                      (\z. beal_angle_omega a * beal_band_len D *
                           sum s (\ta. max (t ta - d) (&0) + max (u ta - d) (&0))))`,
  ASM_SMT_TAC[beal_sm_taper_pack]);;
(* ------------------------------------------------------------------------- *)
(* Unramified dither during sweeps.                                          *)
(* ------------------------------------------------------------------------- *)

(* The sweep tile of v: the residue ring modulo p^2, as a ring on codes *)
let beal_sm_sweep_tile = new_definition
 `beal_sm_sweep_tile (k:K ring) (v:K->bool) =
    beal_stap_mod_ring k (tr_arith_fin_place_res_prime k v EXP 2)`;;

(* A sweep pack is the pair (N,jet): its components *)
let beal_sm_sweep_pack_n = new_definition
 `beal_sm_sweep_pack_n
    (r:num#(beal_packet_slot->real->
            beal_sm_world->
            beal_sm_value->bool)) =
    FST r`;;

let beal_sm_sweep_pack_jet = new_definition
 `beal_sm_sweep_pack_jet
    (r:num#(beal_packet_slot->real->
            beal_sm_world->
            beal_sm_value->bool)) =
    SND r`;;

(* The sweep pack: several possibly high-energy slots. The precision is no   *)
(* longer fixed in advance; we get saturation on any lift of a fresh tile.   *)
let beal_sm_sweep_pack = new_definition
 `beal_sm_sweep_pack (k:K ring) (v:K->bool) (Z:beal_sm) (c:beal_cut)
                     (P:beal_band) (H:real) r <=>
    ~(beal_sm_sweep_pack_n r = 0) /\
    (!s t.
        beal_packet_slot k s
        ==> beal_pc_probe (beal_sm_series Z) (beal_cut_j c)
              (\z. ring_additive_group
                     (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
              (beal_sm_sweep_pack_jet r s t)) /\
    (!s t.
        beal_packet_slot k s /\
        beal_band_le (beal_packet_slot_band s) P /\ &0 <= t /\ t <= H
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_j c)
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                 (vec 0))
              (beal_sm_sweep_pack_jet r s t)) /\
    (!s t.
        beal_packet_slot k s /\
        beal_band_le (beal_packet_slot_band s) P /\ &0 <= t /\ t <= H
        ==> beal_pc_probe_le (beal_sm_sweep_pack_jet r s t)
              (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_j c)
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                 (beal_cone_up t))) /\
    (!s t a.
        beal_packet_slot k s /\
        a IN ring_carrier (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)) /\
        beal_band_le (beal_packet_slot_band s) P /\ &0 <= t /\ t <= H
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_sm_series Z) (beal_cut_j c)
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                 (beal_sm_sweep_pack_jet r s t) (vec 0)
                 (\z x. ring_mul
                          (beal_stap_mod_ring k (beal_sm_sweep_pack_n r))
                          a x))
              (beal_sm_sweep_pack_jet r s t)) /\
    (!W s t x.
        beal_sm_feeds k Z W c s t x /\
        beal_band_le (beal_packet_slot_band s) P /\ &0 <= t /\ t <= H
        ==> beal_pc_world_has W
              (beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                 (beal_sm_sweep_pack_jet r s t) (beal_cut_i c) (vec 0))
              (\z w. beal_stap_mod_map k (beal_sm_sweep_pack_n r) (x z w))) /\
    (!s t u.
        beal_packet_slot k s /\
        beal_band_le (beal_packet_slot_band s) P /\
        &0 <= u /\ u <= t /\ t <= H
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_defect (beal_sm_series Z) (beal_cut_j c)
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                 (beal_sm_sweep_pack_jet r s t)
                 (beal_sm_sweep_pack_jet r s u))
              (\z. beal_cone_sector_mass (beal_cut_j c) * &2 *
                   beal_band_len (beal_packet_slot_band s) * (t - u))) /\
    (!ss h y.
        FINITE ss /\
        (!i. i IN ss ==> beal_packet_slot k i) /\
        (!x. x IN ring_carrier (beal_sm_sweep_tile k v)
             ==> y x IN ring_carrier (ring_of_integers k) /\
                 beal_stap_mod_map k (tr_arith_fin_place_res_prime k v EXP 2)
                                   (y x) = x) /\
        (!i. i IN ss ==> beal_band_le (beal_packet_slot_band i) P) /\
        (!i j. i IN ss /\ j IN ss /\ ~(i = j) /\
               beal_packet_slot_sigma i = beal_packet_slot_sigma j
               ==> DISJOINT (beal_band_set (beal_packet_slot_band i))
                            (beal_band_set (beal_packet_slot_band j))) /\
        &0 <= h /\ h <= H
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_cone_env_atom (beal_cut_j c)
                        (ring_carrier (beal_sm_sweep_tile k v)))
                 (beal_pc_read_sup
                    (beal_pc_read_tap (beal_sm_series Z)
                       (\z. beal_cone_env_atom (beal_cut_j c)
                              (ring_carrier (beal_sm_sweep_tile k v)))
                       (beal_cone_up h) (\z x. x))
                    (beal_pc_read_fsup (beal_sm_series Z)
                       (\z. beal_cone_env_atom (beal_cut_j c)
                              (ring_carrier (beal_sm_sweep_tile k v)))
                       ss
                       (\i. beal_pc_probe_read (beal_sm_series Z)
                              (beal_cut_j c)
                              (\z. ring_additive_group
                                     (beal_stap_mod_ring k
                                        (beal_sm_sweep_pack_n r)))
                              (\z. beal_cone_env_atom (beal_cut_j c)
                                     (ring_carrier (beal_sm_sweep_tile k v)))
                              (beal_sm_sweep_pack_jet r i H)
                              (\z x. beal_stap_mod_map k
                                       (beal_sm_sweep_pack_n r) (y x))))))
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (\z. beal_cone_env_atom (beal_cut_j c)
                            (ring_carrier (beal_sm_sweep_tile k v)))
                     (beal_pc_read_tap (beal_sm_series Z)
                        (\z. beal_cone_env_atom (beal_cut_j c)
                               (ring_carrier (beal_sm_sweep_tile k v)))
                        (beal_cone_up h) (\z x. x)) z +
                   beal_cone_sector_mass (beal_cut_j c) * &2 *
                   sum ss (\i. beal_band_len (beal_packet_slot_band i)) *
                   (H - h)))`;;

let BEAL_SM_SWEEP_PACK_NE = prove
 (`!(k:K ring) v (Z:beal_sm) c P H r.
        beal_sm_sweep_pack k v Z c P H r
        ==> ~(beal_sm_sweep_pack_n r = 0)`,
  SIMP_TAC[beal_sm_sweep_pack]);;

(* the type of the jet *)
let BEAL_SM_SWEEP_PACK_JET = prove
 (`!(k:K ring) v (Z:beal_sm) c P H r.
        beal_sm_sweep_pack k v Z c P H r
        ==> (!s t.
                beal_packet_slot k s
                ==> beal_pc_probe (beal_sm_series Z) (beal_cut_j c)
                      (\z. ring_additive_group
                             (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                      (beal_sm_sweep_pack_jet r s t))`,
  ASM_SMT_TAC[beal_sm_sweep_pack]);;

let BEAL_SM_SWEEP_PACK_CEIL = prove
 (`!(k:K ring) v (Z:beal_sm) c P H r.
        beal_sm_sweep_pack k v Z c P H r
        ==> (!s t.
                beal_packet_slot k s /\
                beal_band_le (beal_packet_slot_band s) P /\ &0 <= t /\ t <= H
                ==> beal_pc_probe_le (beal_sm_sweep_pack_jet r s t)
                      (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_j c)
                         (\z. ring_additive_group
                                (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                         (beal_cone_up t)))`,
  ASM_SMT_TAC[beal_sm_sweep_pack]);;

let BEAL_SM_SWEEP_PACK_STABLE = prove
 (`!(k:K ring) v (Z:beal_sm) c P H r.
        beal_sm_sweep_pack k v Z c P H r
        ==> (!s t a.
                beal_packet_slot k s /\
                a IN ring_carrier (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)) /\
                beal_band_le (beal_packet_slot_band s) P /\ &0 <= t /\ t <= H
                ==> beal_pc_probe_le
                      (beal_pc_probe_pull (beal_sm_series Z) (beal_cut_j c)
                         (\z. ring_additive_group
                                (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                         (\z. ring_additive_group
                                (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                         (beal_sm_sweep_pack_jet r s t) (vec 0)
                         (\z x. ring_mul
                                  (beal_stap_mod_ring k (beal_sm_sweep_pack_n r))
                                  a x))
                      (beal_sm_sweep_pack_jet r s t))`,
  ASM_SMT_TAC[beal_sm_sweep_pack]);;

let BEAL_SM_SWEEP_PACK_SUPPLY = prove
 (`!(k:K ring) v (Z:beal_sm) c P H r.
        beal_sm_sweep_pack k v Z c P H r
        ==> (!W s t x.
                beal_sm_feeds k Z W c s t x /\
                beal_band_le (beal_packet_slot_band s) P /\ &0 <= t /\ t <= H
                ==> beal_pc_world_has W
                      (beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
                         (\z. ring_additive_group
                                (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                         (beal_sm_sweep_pack_jet r s t) (beal_cut_i c) (vec 0))
                      (\z w. beal_stap_mod_map k (beal_sm_sweep_pack_n r) (x z w)))`,
  ASM_SMT_TAC[beal_sm_sweep_pack]);;

let BEAL_SM_SWEEP_PACK_DEFECT = prove
 (`!(k:K ring) v (Z:beal_sm) c P H r.
        beal_sm_sweep_pack k v Z c P H r
        ==> (!s t u.
                beal_packet_slot k s /\
                beal_band_le (beal_packet_slot_band s) P /\
                &0 <= u /\ u <= t /\ t <= H
                ==> beal_asym_eq (beal_sm_uu Z)
                      (beal_pc_probe_defect (beal_sm_series Z) (beal_cut_j c)
                         (\z. ring_additive_group
                                (beal_stap_mod_ring k (beal_sm_sweep_pack_n r)))
                         (beal_sm_sweep_pack_jet r s t)
                         (beal_sm_sweep_pack_jet r s u))
                      (\z. beal_cone_sector_mass (beal_cut_j c) * &2 *
                           beal_band_len (beal_packet_slot_band s) * (t - u)))`,
  ASM_SMT_TAC[beal_sm_sweep_pack]);;

let BEAL_SM_SWEEP_PACK_JOINT = prove
 (`!(k:K ring) v (Z:beal_sm) c P H r.
        beal_sm_sweep_pack k v Z c P H r
        ==> (!ss h y.
                FINITE ss /\
                (!i. i IN ss ==> beal_packet_slot k i) /\
                (!x. x IN ring_carrier (beal_sm_sweep_tile k v)
                     ==> y x IN ring_carrier (ring_of_integers k) /\
                         beal_stap_mod_map k (tr_arith_fin_place_res_prime k v EXP 2)
                                           (y x) = x) /\
                (!i. i IN ss ==> beal_band_le (beal_packet_slot_band i) P) /\
                (!i j. i IN ss /\ j IN ss /\ ~(i = j) /\
                       beal_packet_slot_sigma i = beal_packet_slot_sigma j
                       ==> DISJOINT (beal_band_set (beal_packet_slot_band i))
                                    (beal_band_set (beal_packet_slot_band j))) /\
                &0 <= h /\ h <= H
                ==> beal_asym_eq (beal_sm_uu Z)
                      (beal_pc_read_cost (beal_sm_series Z)
                         (\z. beal_cone_env_atom (beal_cut_j c)
                                (ring_carrier (beal_sm_sweep_tile k v)))
                         (beal_pc_read_sup
                            (beal_pc_read_tap (beal_sm_series Z)
                               (\z. beal_cone_env_atom (beal_cut_j c)
                                      (ring_carrier (beal_sm_sweep_tile k v)))
                               (beal_cone_up h) (\z x. x))
                            (beal_pc_read_fsup (beal_sm_series Z)
                               (\z. beal_cone_env_atom (beal_cut_j c)
                                      (ring_carrier (beal_sm_sweep_tile k v)))
                               ss
                               (\i. beal_pc_probe_read (beal_sm_series Z)
                                      (beal_cut_j c)
                                      (\z. ring_additive_group
                                             (beal_stap_mod_ring k
                                                (beal_sm_sweep_pack_n r)))
                                      (\z. beal_cone_env_atom (beal_cut_j c)
                                             (ring_carrier (beal_sm_sweep_tile k v)))
                                      (beal_sm_sweep_pack_jet r i H)
                                      (\z x. beal_stap_mod_map k
                                               (beal_sm_sweep_pack_n r) (y x))))))
                      (\z. beal_pc_read_cost (beal_sm_series Z)
                             (\z. beal_cone_env_atom (beal_cut_j c)
                                    (ring_carrier (beal_sm_sweep_tile k v)))
                             (beal_pc_read_tap (beal_sm_series Z)
                                (\z. beal_cone_env_atom (beal_cut_j c)
                                       (ring_carrier (beal_sm_sweep_tile k v)))
                                (beal_cone_up h) (\z x. x)) z +
                           beal_cone_sector_mass (beal_cut_j c) * &2 *
                           sum ss (\i. beal_band_len (beal_packet_slot_band i)) *
                           (H - h)))`,
  ASM_SMT_TAC[beal_sm_sweep_pack]);;
(* ------------------------------------------------------------------------- *)
(* Portal.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The overlap coordinates of s: the sum of the rows of s and ixnums 2 *)
let beal_sm_overlap_coords = new_definition
 `beal_sm_overlap_coords (s:beal_input) =
    ixsum (beal_spectral_input_rows s) (ixnums 2)`;;

(* the coordinates: the rows and the two columns *)
let BEAL_SM_OVERLAP_COORDS = prove
 (`!s i. i IN beal_sm_overlap_coords s <=>
         (?r. r IN beal_spectral_input_rows s /\ i = ixinl r) \/
         i = ixinr (Ixn 0) \/ i = ixinr (Ixn 1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_sm_overlap_coords; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS;
    ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN MESON_TAC[]);;

(* The set of the coordinates is finite and not empty *)
let BEAL_SM_OVERLAP_COORDS_FINITE = prove
 (`!s. FINITE (beal_sm_overlap_coords s) /\
       ~(beal_sm_overlap_coords s = {})`,
  GEN_TAC THEN
  SIMP_TAC[beal_sm_overlap_coords; TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXNUMS;
    BEAL_SPECTRAL_INPUT_ROWS_FINITE; GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `ixinr (Ixn 0)` THEN
  REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS] THEN
  EXISTS_TAC `0` THEN REWRITE_TAC[] THEN ARITH_TAC);;

(* A leaf pack is the pair (N,probe): its components *)
let beal_sm_leaf_pack_n = new_definition
 `beal_sm_leaf_pack_n (lp:num#(beal_sm_world-> beal_sm_value->bool)) = FST lp`;;

let beal_sm_leaf_pack_probe = new_definition
 `beal_sm_leaf_pack_probe
    (lp:num#(beal_sm_world->
             beal_sm_value->bool)) =
    SND lp`;;

(* The components of an explicit pack *)
let BEAL_SM_LEAF_PACK_CLAUSES = prove
 (`!(N:num)
    (P:beal_sm_world->
       beal_sm_value->bool).
        beal_sm_leaf_pack_n (N,P) = N /\
        beal_sm_leaf_pack_probe (N,P) = P`,
  REWRITE_TAC[beal_sm_leaf_pack_n; beal_sm_leaf_pack_probe]);;

(* The leaf pack: ordinary markers (one leaf family) and capacity accounting *)
(* for self-overlap among all slots simultaneously (at the type complex).    *)
let beal_sm_leaf_pack = new_definition
 `beal_sm_leaf_pack (k:complex ring)
                    (Z:beal_sm_cx)
                    (kappa:real) (s:beal_input)
                    (si:beal_sector) (t:real) (loss:real) lp <=>
    &0 < kappa /\
    ~(beal_sm_leaf_pack_n lp = 0) /\
    beal_pc_probe (beal_sm_series Z) si
      (\z. beal_ix_pi_group (beal_spectral_input_rows s)
             (\j. ring_additive_group
                    (beal_stap_mod_ring k (beal_sm_leaf_pack_n lp))))
      (beal_sm_leaf_pack_probe lp) /\
    beal_pc_probe_le
      (beal_pc_probe_tap (beal_sm_series Z) si
         (\z. beal_ix_pi_group (beal_spectral_input_rows s)
                (\j. ring_additive_group
                       (beal_stap_mod_ring k (beal_sm_leaf_pack_n lp))))
         (vec 0))
      (beal_sm_leaf_pack_probe lp) /\
    beal_asym_eq (beal_sm_uu Z)
      (beal_pc_probe_cap (beal_sm_series Z) si
         (\z. beal_ix_pi_group (beal_spectral_input_rows s)
                (\j. ring_additive_group
                       (beal_stap_mod_ring k (beal_sm_leaf_pack_n lp))))
         (beal_sm_leaf_pack_probe lp) (vec 0))
      (\z. beal_cone_sector_mass si *
           (&(extension_degree (subfield_generated k {},k) I) *
            beal_band_len (beal_spectral_input_band s) * t - &2 * loss)) /\
    (!W x ta.
        (!i z w. i IN beal_spectral_input_rows s
                 ==> x i z w IN ring_carrier (ring_of_integers k)) /\
        (!i. i IN beal_spectral_input_rows s
             ==> beal_pc_world_typed (beal_sm_series Z) W si (x i)) /\
        (!i. i IN beal_spectral_input_rows s
             ==> beal_pc_world_at (beal_sm_series Z) W (vec 0) (x i)) /\
        beal_pc_world_has W (beal_sm_leaf_pack_probe lp)
          (\z w. ixfun (beal_spectral_input_rows s)
                   (\j. beal_stap_mod_map k (beal_sm_leaf_pack_n lp)
                                          (x j z w))) /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_sm_realizes_profile k Z W (beal_cut_full si)
              (beal_band_up
                 (beal_band_scale (beal_spectral_input_band s) (kappa / &2))
                 (&0) t)
              (\z w. inverse ta
                       (x (beal_spectral_input_slot_ix s ta) z w)))`;;

let BEAL_SM_LEAF_PACK_NE = prove
 (`!(k:complex ring)
    (Z:beal_sm_cx)
    kappa s si t loss lp.
        beal_sm_leaf_pack k Z kappa s si t loss lp
        ==> ~(beal_sm_leaf_pack_n lp = 0)`,
  ASM_SMT_TAC[beal_sm_leaf_pack]);;

(* the type of the probe *)
let BEAL_SM_LEAF_PACK_PROBE = prove
 (`!(k:complex ring)
    (Z:beal_sm_cx)
    kappa s si t loss lp.
        beal_sm_leaf_pack k Z kappa s si t loss lp
        ==> beal_pc_probe (beal_sm_series Z) si
              (\z. beal_ix_pi_group (beal_spectral_input_rows s)
                     (\j. ring_additive_group
                            (beal_stap_mod_ring k (beal_sm_leaf_pack_n lp))))
              (beal_sm_leaf_pack_probe lp)`,
  ASM_SMT_TAC[beal_sm_leaf_pack]);;

let BEAL_SM_LEAF_PACK_FLOOR = prove
 (`!(k:complex ring)
    (Z:beal_sm_cx)
    kappa s si t loss lp.
        beal_sm_leaf_pack k Z kappa s si t loss lp
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_sm_series Z) si
                 (\z. beal_ix_pi_group (beal_spectral_input_rows s)
                        (\j. ring_additive_group
                               (beal_stap_mod_ring k (beal_sm_leaf_pack_n lp))))
                 (vec 0))
              (beal_sm_leaf_pack_probe lp)`,
  ASM_SMT_TAC[beal_sm_leaf_pack]);;

let BEAL_SM_LEAF_PACK_CAP = prove
 (`!(k:complex ring)
    (Z:beal_sm_cx)
    kappa s si t loss lp.
        beal_sm_leaf_pack k Z kappa s si t loss lp
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) si
                 (\z. beal_ix_pi_group (beal_spectral_input_rows s)
                        (\j. ring_additive_group
                               (beal_stap_mod_ring k (beal_sm_leaf_pack_n lp))))
                 (beal_sm_leaf_pack_probe lp) (vec 0))
              (\z. beal_cone_sector_mass si *
                   (&(extension_degree (subfield_generated k {},k) I) *
                    beal_band_len (beal_spectral_input_band s) * t - &2 * loss))`,
  ASM_SMT_TAC[beal_sm_leaf_pack]);;

let BEAL_SM_LEAF_PACK_SUPPLY = prove
 (`!(k:complex ring)
    (Z:beal_sm_cx)
    kappa s si t loss lp.
        beal_sm_leaf_pack k Z kappa s si t loss lp
        ==> (!W x ta.
                (!i z w. i IN beal_spectral_input_rows s
                         ==> x i z w IN ring_carrier (ring_of_integers k)) /\
                (!i. i IN beal_spectral_input_rows s
                     ==> beal_pc_world_typed (beal_sm_series Z) W si (x i)) /\
                (!i. i IN beal_spectral_input_rows s
                     ==> beal_pc_world_at (beal_sm_series Z) W (vec 0) (x i)) /\
                beal_pc_world_has W (beal_sm_leaf_pack_probe lp)
                  (\z w. ixfun (beal_spectral_input_rows s)
                           (\j. beal_stap_mod_map k (beal_sm_leaf_pack_n lp)
                                                  (x j z w))) /\
                ta IN group_carrier (galois_group (subfield_generated k {},k) I)
                ==> beal_sm_realizes_profile k Z W (beal_cut_full si)
                      (beal_band_up
                         (beal_band_scale (beal_spectral_input_band s) (kappa / &2))
                         (&0) t)
                      (\z w. inverse ta
                               (x (beal_spectral_input_slot_ix s ta) z w)))`,
  ASM_SMT_TAC[beal_sm_leaf_pack]);;
(* The flag overlap: overlap between the jet supplied by leaf markers, and   *)
(* flag basis taps. The overlap is its probe P (at the type complex).        *)
let beal_sm_flag_overlap = new_definition
 `beal_sm_flag_overlap (k:complex ring) (v:complex->bool)
                       (Z:beal_sm_cx)
                       (kappa:real)
                       (s:beal_input) (c:beal_cut) (d:real) (U0:real)
                       (U:real) (loss:real) (N:num) P <=>
    &0 < kappa /\
    ~(N = 0) /\
    beal_pc_probe (beal_sm_series Z) (beal_cut_j c)
      (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
             (\j. ring_additive_group (beal_stap_mod_ring k N))) P /\
    beal_pc_probe_le
      (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_j c)
         (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
                (\j. ring_additive_group (beal_stap_mod_ring k N)))
         (beal_cone_up d)) P /\
    beal_pc_probe_le P
      (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_j c)
         (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
                (\j. ring_additive_group (beal_stap_mod_ring k N)))
         (beal_cone_up (d + U))) /\
    beal_asym_le (beal_sm_uu Z)
      (\z. beal_cone_sector_mass (beal_cut_j c) *
           (&(extension_degree (subfield_generated k {},k) I) *
            (&2 * beal_band_len (beal_spectral_input_band s) * U0 +
             beal_spectral_flag_psi (beal_spectral_input_flag s v)
                                    (beal_spectral_input_band s) +
             &2 * beal_band_width (beal_spectral_input_band s) *
             beal_spectral_input_delta k s v) -
            &2 * beal_band_width (beal_spectral_input_band s) *
            lib_rlog (tr_arith_fin_place_abv k v
                        (ring_of_int k (number_field_discriminant k))) -
            &4 * loss))
      (beal_pc_probe_cap (beal_sm_series Z) (beal_cut_j c)
         (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
                (\j. ring_additive_group (beal_stap_mod_ring k N)))
         P (beal_cone_up d)) /\
    (!W x.
        (!i. i IN beal_sm_overlap_coords s
             ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c d 0
                                           (x i)) /\
        (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
              ==> beal_sm_feeds k Z W c
                    (ta,beal_band_scale (beal_spectral_input_band s) kappa)
                    (d + U)
                    (x (ixinl (beal_spectral_input_slot_ix s ta))))
        ==> beal_pc_world_has W
              (beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
                 (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
                        (\j. ring_additive_group (beal_stap_mod_ring k N)))
                 P (beal_cut_i c) (vec 0))
              (\z w. ixfun (beal_sm_overlap_coords s)
                       (\j. beal_stap_mod_map k N (x j z w)))) /\
    (!W x.
        (!i. i IN beal_sm_overlap_coords s
             ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c d 0
                                           (x i)) /\
        (!i. i IN beal_spectral_input_rows s
             ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c (d + U) 0
                   (\z w. ring_sub k (x (ixinl i) z w)
                            (ring_add k
                               (ring_mul k
                                  (FST (beal_spectral_input_l_ix s i))
                                  (x (ixinr (Ixn 0)) z w))
                               (ring_mul k
                                  (SND (beal_spectral_input_l_ix s i))
                                  (x (ixinr (Ixn 1)) z w))))) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
          (d + (U0 + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2))
          0
          (\z w. ring_add k
                   (ring_mul k
                      (ring_of_int k
                         (FST (beal_spectral_flag_alpha
                                 (beal_spectral_input_flag s v))))
                      (x (ixinr (Ixn 0)) z w))
                   (ring_mul k
                      (ring_of_int k
                         (SND (beal_spectral_flag_alpha
                                 (beal_spectral_input_flag s v))))
                      (x (ixinr (Ixn 1)) z w))) /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
          (d + (U0 - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2))
          0
          (\z w. ring_add k
                   (ring_mul k
                      (ring_of_int k
                         (FST (beal_spectral_flag_beta
                                 (beal_spectral_input_flag s v))))
                      (x (ixinr (Ixn 0)) z w))
                   (ring_mul k
                      (ring_of_int k
                         (SND (beal_spectral_flag_beta
                                 (beal_spectral_input_flag s v))))
                      (x (ixinr (Ixn 1)) z w)))
        ==> beal_pc_world_has W
              (beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
                 (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
                        (\j. ring_additive_group (beal_stap_mod_ring k N)))
                 P (beal_cut_i c) (vec 0))
              (\z w. ixfun (beal_sm_overlap_coords s)
                       (\j. beal_stap_mod_map k N (x j z w))))`;;

(* the type of the probe *)
let BEAL_SM_FLAG_OVERLAP_PROBE = prove
 (`!(k:complex ring) v
    (Z:beal_sm_cx)
    kappa s c d U0 U loss N P.
        beal_sm_flag_overlap k v Z kappa s c d U0 U loss N P
        ==> beal_pc_probe (beal_sm_series Z) (beal_cut_j c)
              (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
                     (\j. ring_additive_group (beal_stap_mod_ring k N))) P`,
  ASM_SMT_TAC[beal_sm_flag_overlap]);;

let BEAL_SM_FLAG_OVERLAP_CEIL = prove
 (`!(k:complex ring) v
    (Z:beal_sm_cx)
    kappa s c d U0 U loss N P.
        beal_sm_flag_overlap k v Z kappa s c d U0 U loss N P
        ==> beal_pc_probe_le P
              (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_j c)
                 (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
                        (\j. ring_additive_group (beal_stap_mod_ring k N)))
                 (beal_cone_up (d + U)))`,
  ASM_SMT_TAC[beal_sm_flag_overlap]);;

let BEAL_SM_FLAG_OVERLAP_LE_CAP = prove
 (`!(k:complex ring) v
    (Z:beal_sm_cx)
    kappa s c d U0 U loss N P.
        beal_sm_flag_overlap k v Z kappa s c d U0 U loss N P
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. beal_cone_sector_mass (beal_cut_j c) *
                   (&(extension_degree (subfield_generated k {},k) I) *
                    (&2 * beal_band_len (beal_spectral_input_band s) * U0 +
                     beal_spectral_flag_psi (beal_spectral_input_flag s v)
                                            (beal_spectral_input_band s) +
                     &2 * beal_band_width (beal_spectral_input_band s) *
                     beal_spectral_input_delta k s v) -
                    &2 * beal_band_width (beal_spectral_input_band s) *
                    lib_rlog (tr_arith_fin_place_abv k v
                                (ring_of_int k (number_field_discriminant k))) -
                    &4 * loss))
              (beal_pc_probe_cap (beal_sm_series Z) (beal_cut_j c)
                 (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
                        (\j. ring_additive_group (beal_stap_mod_ring k N)))
                 P (beal_cone_up d))`,
  ASM_SMT_TAC[beal_sm_flag_overlap]);;

let BEAL_SM_FLAG_OVERLAP_BY_MARKER = prove
 (`!(k:complex ring) v
    (Z:beal_sm_cx)
    kappa s c d U0 U loss N P.
        beal_sm_flag_overlap k v Z kappa s c d U0 U loss N P
        ==> (!W x.
                (!i. i IN beal_sm_overlap_coords s
                     ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c d 0
                                                   (x i)) /\
                (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
                      ==> beal_sm_feeds k Z W c
                            (ta,beal_band_scale (beal_spectral_input_band s) kappa)
                            (d + U)
                            (x (ixinl (beal_spectral_input_slot_ix s ta))))
                ==> beal_pc_world_has W
                      (beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
                         (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
                                (\j. ring_additive_group (beal_stap_mod_ring k N)))
                         P (beal_cut_i c) (vec 0))
                      (\z w. ixfun (beal_sm_overlap_coords s)
                               (\j. beal_stap_mod_map k N (x j z w))))`,
  ASM_SMT_TAC[beal_sm_flag_overlap]);;

let BEAL_SM_FLAG_OVERLAP_BY_TAPS = prove
 (`!(k:complex ring) v
    (Z:beal_sm_cx)
    kappa s c d U0 U loss N P.
        beal_sm_flag_overlap k v Z kappa s c d U0 U loss N P
        ==> (!W x.
                (!i. i IN beal_sm_overlap_coords s
                     ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c d 0
                                                   (x i)) /\
                (!i. i IN beal_spectral_input_rows s
                     ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c (d + U) 0
                           (\z w. ring_sub k (x (ixinl i) z w)
                                    (ring_add k
                                       (ring_mul k
                                          (FST (beal_spectral_input_l_ix s i))
                                          (x (ixinr (Ixn 0)) z w))
                                       (ring_mul k
                                          (SND (beal_spectral_input_l_ix s i))
                                          (x (ixinr (Ixn 1)) z w))))) /\
                beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
                  (d + (U0 + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2))
                  0
                  (\z w. ring_add k
                           (ring_mul k
                              (ring_of_int k
                                 (FST (beal_spectral_flag_alpha
                                         (beal_spectral_input_flag s v))))
                              (x (ixinr (Ixn 0)) z w))
                           (ring_mul k
                              (ring_of_int k
                                 (SND (beal_spectral_flag_alpha
                                         (beal_spectral_input_flag s v))))
                              (x (ixinr (Ixn 1)) z w))) /\
                beal_pc_world_has_tap_mod (beal_sm_series Z) k W c
                  (d + (U0 - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2))
                  0
                  (\z w. ring_add k
                           (ring_mul k
                              (ring_of_int k
                                 (FST (beal_spectral_flag_beta
                                         (beal_spectral_input_flag s v))))
                              (x (ixinr (Ixn 0)) z w))
                           (ring_mul k
                              (ring_of_int k
                                 (SND (beal_spectral_flag_beta
                                         (beal_spectral_input_flag s v))))
                              (x (ixinr (Ixn 1)) z w)))
                ==> beal_pc_world_has W
                      (beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
                         (\z. beal_ix_pi_group (beal_sm_overlap_coords s)
                                (\j. ring_additive_group (beal_stap_mod_ring k N)))
                         P (beal_cut_i c) (vec 0))
                      (\z w. ixfun (beal_sm_overlap_coords s)
                               (\j. beal_stap_mod_map k N (x j z w))))`,
  ASM_SMT_TAC[beal_sm_flag_overlap]);;
(* ------------------------------------------------------------------------- *)
(* Interface: the jet laws (see the head comment).                           *)
(* ------------------------------------------------------------------------- *)

(* The five jet laws for ONE scaled model Z at the place v with the          *)
(* temperature kappa: there is a taper pack, there is a sweep pack, the      *)
(* Frobenius shift of ordinary windows at low energy, the Frobenius shift of *)
(* marker supplies (twice the energy budget), the saturation of ordinary     *)
(* windows on conjugates.                                                    *)
let beal_jb_jet_api = new_definition
 `beal_jb_jet_api (k:K ring) (v:K->bool) (kappa:real) (Z:beal_sm) <=>
    (!a D H N.
        &0 < kappa /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_band_hi D <=
        &(tr_arith_fin_place_res_prime k v) * beal_band_lo D /\
        &0 < H /\
        H * beal_band_hi D <=
        kappa * log(&(tr_arith_fin_place_res_prime k v)) /\
        ~(N = 0) /\
        (tr_arith_fin_place_res_prime k v EXP 2) divides N
        ==> ?J. beal_sm_taper_pack k v Z a D H N J) /\
    (!c P H.
        &0 < kappa /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_band_hi P <=
        &(tr_arith_fin_place_res_prime k v) * beal_band_lo P /\
        &0 < H
        ==> ?r. beal_sm_sweep_pack k v Z c P H r) /\
    (!g W c x.
        &0 < kappa /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_prof_window (&0) g /\
        (!r. &0 < r
             ==> r * g r <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
        beal_sm_realizes_profile k Z W c
          (\r. g (&(tr_arith_fin_place_res_prime k v) * r)) x
        ==> beal_sm_realizes_profile k Z W c g
              (\z w. beal_frob k v (x z w))) /\
    (!g s a t W c x.
        &0 < kappa /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        beal_prof_window (&0) g /\
        &0 <= a /\ a <= t /\
        (!r. &0 < r
             ==> r * (g r - a) <=
                 kappa * (&2 * log(&(tr_arith_fin_place_res_prime k v)))) /\
        (!r. &0 < r
             ==> g (&(tr_arith_fin_place_res_prime k v) * r) <=
                 beal_band_up (beal_packet_slot_band s) a t r) /\
        beal_sm_feeds k Z W c s t x /\
        beal_pc_world_has_tap_mod (beal_sm_series Z) k W c a 0 x
        ==> beal_sm_realizes_profile k Z W c g
              (\z w. beal_frob k v
                       (inverse (beal_packet_slot_sigma s) (x z w)))) /\
    (!(Y:idx->bool) (D:idx->beal_band) t W si x.
        &0 < kappa /\
        tr_arith_fin_place_abv k v
          (ring_of_int k (number_field_discriminant k)) = &1 /\
        FINITE Y /\
        &0 <= t /\
        (!r. &0 < r
             ==> ?i (n:int).
                    i IN Y /\
                    &(tr_arith_fin_place_res_prime k v) zpow n * r IN
                    beal_band_set (D i)) /\
        (!i. i IN Y
             ==> t * beal_band_hi (D i) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        (!sg i.
            sg IN group_carrier (galois_group (subfield_generated k {},k) I) /\
            i IN Y
            ==> beal_sm_realizes_profile k Z W (beal_cut_full si)
                  (beal_band_up (D i) (&0) t) (\z w. sg (x z w)))
        ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t)
              (\z w. beal_stap_mod_map k (tr_arith_fin_place_res_prime k v)
                                       (x z w)))`;;

let BEAL_JB_JET_API_TAPER = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_jb_jet_api k v kappa Z
        ==> (!a D H N.
                &0 < kappa /\
                tr_arith_fin_place_abv k v
                  (ring_of_int k (number_field_discriminant k)) = &1 /\
                beal_band_hi D <=
                &(tr_arith_fin_place_res_prime k v) * beal_band_lo D /\
                &0 < H /\
                H * beal_band_hi D <=
                kappa * log(&(tr_arith_fin_place_res_prime k v)) /\
                ~(N = 0) /\
                (tr_arith_fin_place_res_prime k v EXP 2) divides N
                ==> ?J. beal_sm_taper_pack k v Z a D H N J)`,
  ASM_SMT_TAC[beal_jb_jet_api]);;

let BEAL_JB_JET_API_SWEEP = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_jb_jet_api k v kappa Z
        ==> (!c P H.
                &0 < kappa /\
                tr_arith_fin_place_abv k v
                  (ring_of_int k (number_field_discriminant k)) = &1 /\
                beal_band_hi P <=
                &(tr_arith_fin_place_res_prime k v) * beal_band_lo P /\
                &0 < H
                ==> ?r. beal_sm_sweep_pack k v Z c P H r)`,
  ASM_SMT_TAC[beal_jb_jet_api]);;

let BEAL_JB_JET_API_REALIZES_PROFILE_FROB = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_jb_jet_api k v kappa Z
        ==> (!g W c x.
                &0 < kappa /\
                tr_arith_fin_place_abv k v
                  (ring_of_int k (number_field_discriminant k)) = &1 /\
                beal_prof_window (&0) g /\
                (!r. &0 < r
                     ==> r * g r <=
                         kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
                beal_sm_realizes_profile k Z W c
                  (\r. g (&(tr_arith_fin_place_res_prime k v) * r)) x
                ==> beal_sm_realizes_profile k Z W c g
                      (\z w. beal_frob k v (x z w)))`,
  ASM_SMT_TAC[beal_jb_jet_api]);;

let BEAL_JB_JET_API_FEEDS_FROB = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_jb_jet_api k v kappa Z
        ==> (!g s a t W c x.
                &0 < kappa /\
                tr_arith_fin_place_abv k v
                  (ring_of_int k (number_field_discriminant k)) = &1 /\
                beal_prof_window (&0) g /\
                &0 <= a /\ a <= t /\
                (!r. &0 < r
                     ==> r * (g r - a) <=
                         kappa * (&2 * log(&(tr_arith_fin_place_res_prime k v)))) /\
                (!r. &0 < r
                     ==> g (&(tr_arith_fin_place_res_prime k v) * r) <=
                         beal_band_up (beal_packet_slot_band s) a t r) /\
                beal_sm_feeds k Z W c s t x /\
                beal_pc_world_has_tap_mod (beal_sm_series Z) k W c a 0 x
                ==> beal_sm_realizes_profile k Z W c g
                      (\z w. beal_frob k v
                               (inverse (beal_packet_slot_sigma s) (x z w))))`,
  ASM_SMT_TAC[beal_jb_jet_api]);;

let BEAL_JB_JET_API_COVERS = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_jb_jet_api k v kappa Z
        ==> (!(Y:idx->bool) (D:idx->beal_band) t W si x.
                &0 < kappa /\
                tr_arith_fin_place_abv k v
                  (ring_of_int k (number_field_discriminant k)) = &1 /\
                FINITE Y /\
                &0 <= t /\
                (!r. &0 < r
                     ==> ?i (n:int).
                            i IN Y /\
                            &(tr_arith_fin_place_res_prime k v) zpow n * r IN
                            beal_band_set (D i)) /\
                (!i. i IN Y
                     ==> t * beal_band_hi (D i) <=
                         kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
                (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
                (!sg i.
                    sg IN group_carrier (galois_group (subfield_generated k {},k) I) /\
                    i IN Y
                    ==> beal_sm_realizes_profile k Z W (beal_cut_full si)
                          (beal_band_up (D i) (&0) t) (\z w. sg (x z w)))
                ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t)
                      (\z w. beal_stap_mod_map k (tr_arith_fin_place_res_prime k v)
                                               (x z w)))`,
  ASM_SMT_TAC[beal_jb_jet_api]);;
(* The sixth jet law: there are leaf packs and flag overlaps. It quantifies  *)
(* over all scaled models INSIDE the existential quantifier of loss, so the  *)
(* types B and I of the models are phantom arguments (at the type complex).  *)
let beal_jb_jet_api_flag_overlap = new_definition
 `beal_jb_jet_api_flag_overlap (bty:B->bool) (ity:I->bool)
                               (k:complex ring)
                               (emb:(complex->bool)->complex->real) <=>
    !s v U0.
        beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\
        beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U0
        ==> ?loss.
              &0 <= loss /\
              eventually
               (\t. !kappa
                     (Z:beal_sm_cx)
                     si.
                        beal_sm_scaled_model k v kappa Z /\ &0 < kappa
                        ==> ?lp. beal_sm_leaf_pack k Z kappa s si t loss lp)
               at_posinfinity /\
              eventually
               (\U. ?q. 0 < q /\
                        !kappa
                         (Z:beal_sm_cx)
                         N c d.
                            beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
                            ~(N = 0) /\ q divides N /\ &0 <= d
                            ==> ?P. beal_sm_flag_overlap k v Z kappa s c d
                                                         U0 U loss N P)
               at_posinfinity`;;

let BEAL_JB_JET_API_FLAG_OVERLAP = prove
 (`!(k:complex ring) emb.
        beal_jb_jet_api_flag_overlap (:B) (:I) k emb
        ==> !s v U0.
                beal_spectral_input k emb s /\
                v IN tr_arith_fin_place k /\
                beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= U0
                ==> ?loss.
                      &0 <= loss /\
                      eventually
                       (\t. !kappa
                             (Z:beal_sm_cx)
                             si.
                                beal_sm_scaled_model k v kappa Z /\ &0 < kappa
                                ==> ?lp. beal_sm_leaf_pack k Z kappa s si t
                                                           loss lp)
                       at_posinfinity /\
                      eventually
                       (\U. ?q. 0 < q /\
                                !kappa
                                 (Z:beal_sm_cx)
                                 N c d.
                                    beal_sm_scaled_model k v kappa Z /\
                                    &0 < kappa /\
                                    ~(N = 0) /\ q divides N /\ &0 <= d
                                    ==> ?P. beal_sm_flag_overlap k v Z kappa
                                              s c d U0 U loss N P)
                       at_posinfinity`,
  REWRITE_TAC[beal_jb_jet_api_flag_overlap]);;

type_invention_error := false;;
