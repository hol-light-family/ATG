(* ========================================================================= *)
(* THE OVERLAP MEET. On the tuples of literal residues indexed by the        *)
(* overlap coordinates of an input (its rows and the two columns) there are  *)
(* two bounded probes: the MARKER (for every folded piece D, shift m and     *)
(* automorphism ta the second jet at the branch of (m,ta) on the rectangle   *)
(* of height U over D, read on the row of the slot of ta) and the TAPS (the  *)
(* ciphers of all rows through U, the flag forms alpha through A + w/2 and   *)
(* beta through A - w/2). Their meet at floor zero has capacity at least the *)
(* target overlap beal_jets_flag_overlap_gain, for every large U and every   *)
(* ample budget, uniformly in the frame.                                     *)
(*                                                                           *)
(*   beal_jets_flag_overlap_coord k s N                                      *)
(*       the alphabet: the group of the tuples of residues modulo N indexed  *)
(*       by the overlap coordinates (BEAL_JETS_FLAG_OVERLAP_COORD: finite    *)
(*       abelian groups)                                                     *)
(*   beal_jets_flag_overlap_entry s r                                        *)
(*       the component at the row r (BEAL_JETS_FLAG_OVERLAP_ENTRY: additive) *)
(*   beal_jets_flag_overlap_rows s                                           *)
(*       the components at all rows (BEAL_JETS_FLAG_OVERLAP_ROWS: additive;  *)
(*       BEAL_JETS_FLAG_OVERLAP_ROWS_SURJ: surjective)                       *)
(*   beal_jets_flag_overlap_cipher k s N r                                   *)
(*       the cipher of the row r (BEAL_JETS_FLAG_OVERLAP_CIPHER: additive)   *)
(*   beal_jets_flag_overlap_flag k s N f                                     *)
(*       the flag form of the pair of integers f                             *)
(*       (BEAL_JETS_FLAG_OVERLAP_FLAG: additive)                             *)
(*   beal_jets_flag_overlap_alpha k s v N,                                   *)
(*   beal_jets_flag_overlap_beta k s v N                                     *)
(*       the flag forms of alpha and beta of the flag of s at v              *)
(*   BEAL_JETS_FLAG_OVERLAP_SLOT_EQ                                          *)
(*       the component at the row of the slot of ta is the cipher of that    *)
(*       row plus hot * alpha + cold * beta (beal_jets_hot, beal_jets_cold)  *)
(*   beal_jets_flag_overlap_listen L k s N si t f                            *)
(*       the tap at t pulled back along f (BEAL_JETS_FLAG_OVERLAP_LISTEN: a  *)
(*       bounded probe)                                                      *)
(*   beal_jets_flag_overlap_taps L k s v N si A U                            *)
(*       the taps (BEAL_JETS_FLAG_OVERLAP_TAPS: a bounded probe)             *)
(*   beal_jets_flag_overlap_lit tt f                                         *)
(*       the literal map of the frame after f (BEAL_JETS_FLAG_OVERLAP_LIT:   *)
(*       additive)                                                           *)
(*   BEAL_JETS_FLAG_OVERLAP_COVERS                                           *)
(*       beal_jets_frame_covers for the literal map after f and a probe      *)
(*       above the tap at t pulled back along f                              *)
(*   beal_jets_flag_overlap_want L k s v P b tt si U D m ta                  *)
(*       the second jet at the branch of (m,ta) on the rectangle of height U *)
(*       over D, read on the row of the slot of ta                           *)
(*       (BEAL_JETS_FLAG_OVERLAP_WANT: a bounded probe)                      *)
(*   beal_jets_flag_overlap_marker L k s v P b tt ff si U                    *)
(*       the marker (BEAL_JETS_FLAG_OVERLAP_MARKER: a bounded probe)         *)
(*   BEAL_JETS_FLAG_OVERLAP_MARKER_CEIL, _CAP_MARKER                         *)
(*       beal_pc_b_probe_ceil of the marker at U; the capacity of the marker *)
(*       is that of the marker of the rows (beal_jets_frame_mark)            *)
(*   beal_jets_flag_overlap_meet L k s v P b tt ff si A U                    *)
(*       the meet of the marker and the taps (BEAL_JETS_FLAG_OVERLAP_MEET: a *)
(*       bounded probe)                                                      *)
(*   BEAL_JETS_FLAG_OVERLAP_SUPPLY_SLOT                                      *)
(*       for a piece D and a shift m the sup over ta of the probes           *)
(*       beal_jets_flag_overlap_want lies below the sup of the taps and the  *)
(*       requests (beal_jets_frame_requests)                                 *)
(*   BEAL_JETS_FLAG_OVERLAP_DEFECT_SUM                                       *)
(*       the defect of a finite sup is at most the sum of the defects        *)
(*   BEAL_JETS_FLAG_OVERLAP_DEFECT_MARKER                                    *)
(*       if all pieces D and shifts m of the fold are priced                 *)
(*       (beal_jets_priced), the defect of the marker against the taps is at *)
(*       most beal_jets_remainder                                            *)
(*   beal_jets_flag_overlap_gain k s v A loss                                *)
(*       the target overlap                                                  *)
(*   BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_GAIN                                  *)
(*       the capacity of the meet is at least the target overlap             *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_mark.ml and                                *)
(* Beal/beal_jet_bounds_savings.ml for the complex block, the frame block at *)
(* the place, folds, the marker of the rows and the requests).               *)
(* - The input s puts the file at the type complex with THE PLACE DATUM OF   *)
(*   THE INPUT (\x. x, emb v): the prime is tr_arith_fin_place_res_prime k   *)
(*   v, the absolute value emb v, the branch of (m,ta) is beal_jets_branch k *)
(*   (\x. x) m ta. The definitions of this file take the place v (not the    *)
(*   prime).                                                                 *)
(* - THE ALPHABET. The overlap coordinates of s are the finite set of codes  *)
(*   beal_sm_overlap_coords s = ixsum (rows) (ixnums 2) of                   *)
(*   Beal/beal_jet_bounds_jet_laws.ml: a row r is the coordinate ixinl r,    *)
(*   the two columns are ixinr (Ixn 0), ixinr (Ixn 1). The alphabet is the   *)
(*   group of tuples beal_jets_flag_overlap_coord k s N = beal_ix_pi_group   *)
(*   (beal_sm_overlap_coords s) (\j. ring_additive_group (beal_stap_mod_ring *)
(*   k N)), for a budget b at N = p EXP beal_jets_budget_n b. The constant   *)
(*   has the modulus N as its argument, so that the alphabets of the files   *)
(*   above (the descent to p^(e*2), beal_sm_flag_overlap at any N) are the   *)
(*   same constant; unfolded it is literally the family of                   *)
(*   beal_sm_flag_overlap.                                                   *)
(*   A tuple x is a code, x j is ixapp (beal_sm_overlap_coords s) x j; a     *)
(*   tuple given by its components is ixfun (beal_sm_overlap_coords s)       *)
(*   (\j. ..).                                                               *)
(* - The additive maps (the component at a row, the components at all rows,  *)
(*   the ciphers, the flag forms) are functions idx->idx with a statement    *)
(*   group_homomorphism each. They take the modulus N like the alphabet. The *)
(*   sums over the two columns are written out with ring_add; the two        *)
(*   entries of the row r are FST and SND of beal_spectral_input_l_ix s r,   *)
(*   cast by beal_stap_mod_map k N; the pair of integers of a flag form is   *)
(*   f:int#int, cast by ring_of_int of the residue ring; alpha of the flag   *)
(*   of s at v is beal_spectral_flag_alpha (beal_spectral_input_flag s v).   *)
(* - Bounded probes on the alphabet are bounded probes on the constant       *)
(*   family \i. beal_jets_flag_overlap_coord k s N; the tap at t pulled back *)
(*   along f is beal_pc_b_probe_pull .. (beal_pc_b_probe_tap L si            *)
(*   (ring_additive_group (beal_stap_mod_ring k N)) t) (\i. f); sup, inf and *)
(*   the finite sup are beal_pc_probe_sup, beal_pc_probe_inf,                *)
(*   beal_pc_b_probe_fsup; the set of all rows is beal_spectral_input_rows   *)
(*   s, the set of all automorphisms the carrier of galois_group             *)
(*   (subfield_generated k {},k) I; capacity and defect are the real numbers *)
(*   beal_pc_b_probe_cap, beal_pc_b_probe_defect.                            *)
(* - beal_jets_flag_overlap_lit tt f is \i x. beal_jets_frame_literal tt i   *)
(*   (f x); beal_jets_frame_covers, beal_jets_frame_requests,                *)
(*   beal_jets_frame_mark, beal_jets_priced, beal_jets_remainder,            *)
(*   beal_jets_fold_loss are the constants of                                *)
(*   Beal/beal_jet_bounds_savings.ml and Beal/beal_jet_bounds_mark.ml with   *)
(*   the family Y := \i. beal_jets_flag_overlap_coord k s N.                 *)
(* - beal_jets_flag_overlap_gain: the degree of the field is                 *)
(*   extension_degree (subfield_generated k {},k) I; the logarithm of the    *)
(*   absolute value of the discriminant is taken with lib_rlog; the          *)
(*   expression is the lower bound of BEAL_SM_FLAG_OVERLAP_LE_CAP            *)
(*   (Beal/beal_jet_bounds_jet_laws.ml), without the mass of the sector.     *)
(* - BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_GAIN is polymorphic in the types A, I *)
(*   of the series: for every pair of types the thresholds exist (as in      *)
(*   BEAL_JETS_EVENTUALLY_PRICED; an application uses one pair of types).    *)
(*   The budget under the net beal_jets_ample is tested at valid budgets     *)
(*   only (BEAL_JETS_AMPLE_EVENTUALLY), so the inner statement has the       *)
(*   series and the frame as hypotheses and not the budget.                  *)
(* - The typing is explicit: number_field k and ~(N = 0) for the residue     *)
(*   ring on codes; the complex block, the frame block and the fold;         *)
(*   membership of rows and of automorphisms; x in the carrier of the        *)
(*   alphabet in BEAL_JETS_FLAG_OVERLAP_SLOT_EQ;                             *)
(*   BEAL_JETS_FLAG_OVERLAP_ROWS_SURJ is relative to the carriers.           *)
(* - beal_jets_flag_overlap_lit, BEAL_JETS_FLAG_OVERLAP_COVERS and           *)
(*   BEAL_JETS_FLAG_OVERLAP_LIT are stated for the frame block of            *)
(*   Beal/beal_jet_bounds_curved.ml at the type complex with an arbitrary    *)
(*   prime p and absolute value av (they do not use the place);              *)
(*   BEAL_JETS_FLAG_OVERLAP_LIT is typed for an additive map from an         *)
(*   arbitrary group G.                                                      *)
(* - BEAL_JETS_FLAG_OVERLAP_DEFECT_SUM: FINITE d, the family typed on d.     *)
(* Inputs: Beal/beal_jet_bounds_mark.ml (beal_jets_frame_mark,               *)
(* BEAL_JETS_FRAME_CAP_MARK, BEAL_JETS_FOLD_EVENTUALLY_ACTIVE,               *)
(* BEAL_JETS_FOLD_ACTIVE_POS, beal_jets_fold_loss, BEAL_JETS_DOUBLE_FINSET), *)
(* Beal/beal_jet_bounds_savings.ml (beal_jets_frame_requests,                *)
(* beal_jets_frame_covers, beal_jets_priced, BEAL_JETS_EVENTUALLY_PRICED,    *)
(* beal_jets_remainder, BEAL_JETS_SUM_REMAINDER, beal_jets_coeff_row),       *)
(* Beal/beal_jet_bounds_jet_laws.ml (beal_sm_overlap_coords).                *)
(* The lemmas and tactics of the proofs are named BEAL_JB_OVERLAP_MEET_...;  *)
(* beal_jb_overlap_meet_at_budget puts a lemma with the modulus N as a       *)
(* variable at the modulus of the budget b.                                  *)
(* Arithmetic priority: real. The natural-number binders N, m are annotated. *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_mark.ml";;
needs "Beal/beal_jet_bounds_savings.ml";;
needs "Beal/beal_jet_bounds_jet_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Coordinates and taps.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The alphabet: the tuples of residues modulo N indexed by the overlap      *)
(* coordinates (for a budget b at N = p EXP beal_jets_budget_n b)            *)
let beal_jets_flag_overlap_coord = new_definition
 `beal_jets_flag_overlap_coord (k:complex ring) (s:beal_input) (N:num) =
    beal_ix_pi_group (beal_sm_overlap_coords s)
      (\j:idx. ring_additive_group (beal_stap_mod_ring k N))`;;

(* the alphabet is a family of finite abelian groups *)
let BEAL_JETS_FLAG_OVERLAP_COORD = prove
 (`!k s (N:num).
        number_field k /\ ~(N = 0)
        ==> beal_pc_groups (\i:I. beal_jets_flag_overlap_coord k s N)`,
  ASM_SMT_TAC[beal_pc_groups; beal_jets_flag_overlap_coord; BEAL_IX_PI_GROUP;
    BEAL_SM_OVERLAP_COORDS_FINITE; ABELIAN_RING_ADDITIVE_GROUP; TR_BASIC_FINITE_IXPI;
    RING_ADDITIVE_GROUP; BEAL_STAP_MOD_RING_FINITE]);;

(* The component at the row r *)
let beal_jets_flag_overlap_entry = new_definition
 `beal_jets_flag_overlap_entry (s:beal_input) (r:idx) =
    \x:idx. ixapp (beal_sm_overlap_coords s) x (ixinl r)`;;

(* the coordinates of the overlap alphabet *)
let BEAL_JB_OVERLAP_MEET_COORDS_MEM = prove
 (`!s. (!r. ixinl r IN beal_sm_overlap_coords s <=>
            r IN beal_spectral_input_rows s) /\
       ixinr (Ixn 0) IN beal_sm_overlap_coords s /\
       ixinr (Ixn 1) IN beal_sm_overlap_coords s`,
  REWRITE_TAC[BEAL_SM_OVERLAP_COORDS; TR_BASIC_IXSUM_INJ] THEN MESON_TAC[]);;

(* a map of tuples given coordinatewise by an additive map and a reindexing *)
let BEAL_JB_OVERLAP_MEET_PI_HOM = prove
 (`!J R (G:(idx)group) (H:(idx)group) (h:idx->idx) f.
        FINITE J /\ FINITE R /\ (!r. r IN R ==> h r IN J) /\
        group_homomorphism (G,H) f
        ==> group_homomorphism
              (beal_ix_pi_group J (\j. G),beal_ix_pi_group R (\r. H))
              (\x. ixfun R (\r. f (ixapp J x (h r))))`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; BEAL_IX_PI_GROUP_COMPONENTS;
    TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXAPP_IN_IXPI]);;

let BEAL_JB_OVERLAP_MEET_COORD_APP = prove
 (`!k s (N:num).
        (!x j. x IN group_carrier (beal_jets_flag_overlap_coord k s N) /\
               j IN beal_sm_overlap_coords s
               ==> ixapp (beal_sm_overlap_coords s) x j IN
                   ring_carrier (beal_stap_mod_ring k N)) /\
        (!x y j. x IN group_carrier (beal_jets_flag_overlap_coord k s N) /\
                 y IN group_carrier (beal_jets_flag_overlap_coord k s N) /\
                 j IN beal_sm_overlap_coords s
                 ==> ixapp (beal_sm_overlap_coords s)
                       (group_mul (beal_jets_flag_overlap_coord k s N) x y) j =
                     ring_add (beal_stap_mod_ring k N)
                       (ixapp (beal_sm_overlap_coords s) x j)
                       (ixapp (beal_sm_overlap_coords s) y j))`,
  ASM_SIMP_TAC[beal_jets_flag_overlap_coord; BEAL_IX_PI_GROUP; BEAL_SM_OVERLAP_COORDS_FINITE;
    RING_ADDITIVE_GROUP; TR_BASIC_IXAPP_IN_IXPI]);;

let BEAL_JB_OVERLAP_MEET_COORD_IN = prove
 (`!k s (N:num) x.
        x IN group_carrier (beal_jets_flag_overlap_coord k s N)
        ==> ixapp (beal_sm_overlap_coords s) x (ixinr (Ixn 0)) IN
            ring_carrier (beal_stap_mod_ring k N) /\
            ixapp (beal_sm_overlap_coords s) x (ixinr (Ixn 1)) IN
            ring_carrier (beal_stap_mod_ring k N) /\
            (!r. r IN beal_spectral_input_rows s
                 ==> ixapp (beal_sm_overlap_coords s) x (ixinl r) IN
                     ring_carrier (beal_stap_mod_ring k N))`,
  SIMP_TAC[BEAL_JB_OVERLAP_MEET_COORD_APP; BEAL_JB_OVERLAP_MEET_COORDS_MEM]);;

(* the components of the elements of the alphabet among the assumptions *)
let BEAL_JB_OVERLAP_MEET_COORD_TAC : tactic =
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP BEAL_JB_OVERLAP_MEET_COORD_IN th)
    with Failure _ -> ALL_TAC);;

(* ring identities in the residue ring: RING_TAC wants the ring as a variable *)
let BEAL_JB_OVERLAP_MEET_RING_TAC : tactic =
  W(fun (asl,w) ->
     let rs = find_terms (fun t ->
        is_comb t && is_comb(rator t) && is_const(rator(rator t)) &&
        fst(dest_const(rator(rator t))) = "beal_stap_mod_ring") w in
     EVERY (map (fun r ->
        let v = genvar(type_of r) in
        ABBREV_TAC(mk_eq(v,r)) THEN POP_ASSUM(K ALL_TAC)) (setify rs))) THEN
  RING_TAC THEN ASM_SIMP_TAC[RING_OF_INT];;

(* the component at a row is additive *)
let BEAL_JETS_FLAG_OVERLAP_ENTRY = prove
 (`!k s (N:num) r.
        number_field k /\ ~(N = 0) /\ r IN beal_spectral_input_rows s
        ==> group_homomorphism
              (beal_jets_flag_overlap_coord k s N,
               ring_additive_group (beal_stap_mod_ring k N))
              (beal_jets_flag_overlap_entry s r)`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; beal_jets_flag_overlap_entry;
    RING_ADDITIVE_GROUP; BEAL_JB_OVERLAP_MEET_COORD_APP; BEAL_JB_OVERLAP_MEET_COORDS_MEM]);;

(* The components at all rows *)
let beal_jets_flag_overlap_rows = new_definition
 `beal_jets_flag_overlap_rows (s:beal_input) =
    \x:idx. ixfun (beal_spectral_input_rows s)
              (\r. ixapp (beal_sm_overlap_coords s) x (ixinl r))`;;

(* the map to the components at all rows is additive *)
let BEAL_JETS_FLAG_OVERLAP_ROWS = prove
 (`!k s (N:num).
        number_field k /\ ~(N = 0)
        ==> group_homomorphism
              (beal_jets_flag_overlap_coord k s N,
               beal_ix_pi_group (beal_spectral_input_rows s)
                 (\r. ring_additive_group (beal_stap_mod_ring k N)))
              (beal_jets_flag_overlap_rows s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_flag_overlap_coord; beal_jets_flag_overlap_rows] THEN
  MP_TAC(ISPECL
   [`beal_sm_overlap_coords s`; `beal_spectral_input_rows s`;
    `ring_additive_group (beal_stap_mod_ring (k:complex ring) N)`;
    `ring_additive_group (beal_stap_mod_ring (k:complex ring) N)`;
    `ixinl`; `\a:idx. a`] BEAL_JB_OVERLAP_MEET_PI_HOM) THEN
  REWRITE_TAC[BEAL_SM_OVERLAP_COORDS_FINITE; BEAL_SPECTRAL_INPUT_ROWS_FINITE;
              BEAL_JB_OVERLAP_MEET_COORDS_MEM; GROUP_HOMOMORPHISM_ID]);;

(* and surjective (relative to the carriers) *)
let BEAL_JETS_FLAG_OVERLAP_ROWS_SURJ = prove
 (`!k s (N:num) y.
        number_field k /\ ~(N = 0) /\
        y IN group_carrier
               (beal_ix_pi_group (beal_spectral_input_rows s)
                  (\r. ring_additive_group (beal_stap_mod_ring k N)))
        ==> ?x. x IN group_carrier (beal_jets_flag_overlap_coord k s N) /\
                beal_jets_flag_overlap_rows s x = y`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[beal_jets_flag_overlap_coord; BEAL_IX_PI_GROUP_COMPONENTS;
           BEAL_SM_OVERLAP_COORDS_FINITE; BEAL_SPECTRAL_INPUT_ROWS_FINITE;
           RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `ixfun (beal_sm_overlap_coords s)
          (ixcase (\r. ixapp (beal_spectral_input_rows s) y r)
                  (\c:idx. ring_0 (beal_stap_mod_ring (k:complex ring) N)))` THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; BEAL_SM_OVERLAP_COORDS_FINITE; BEAL_SM_OVERLAP_COORDS;
    TR_BASIC_IXCASE; RING_0; BEAL_SPECTRAL_INPUT_ROWS_FINITE;
    beal_jets_flag_overlap_rows; TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_EQ]);;

(* The cipher of the row r: x (ixinl r) minus the sum over the two columns i *)
(* of (L r i) * x (ixinr (Ixn i)), L r i the entries of the row              *)
(* (beal_spectral_input_l_ix s r) modulo N                                   *)
let beal_jets_flag_overlap_cipher = new_definition
 `beal_jets_flag_overlap_cipher (k:complex ring) (s:beal_input) (N:num)
                                (r:idx) =
    \x:idx. ring_sub (beal_stap_mod_ring k N)
              (ixapp (beal_sm_overlap_coords s) x (ixinl r))
              (ring_add (beal_stap_mod_ring k N)
                 (ring_mul (beal_stap_mod_ring k N)
                    (beal_stap_mod_map k N
                       (FST (beal_spectral_input_l_ix s r)))
                    (ixapp (beal_sm_overlap_coords s) x (ixinr (Ixn 0))))
                 (ring_mul (beal_stap_mod_ring k N)
                    (beal_stap_mod_map k N
                       (SND (beal_spectral_input_l_ix s r)))
                    (ixapp (beal_sm_overlap_coords s) x (ixinr (Ixn 1)))))`;;

(* the cipher of a row is additive *)
let BEAL_JETS_FLAG_OVERLAP_CIPHER = prove
 (`!k emb s (N:num) r.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        ~(N = 0) /\ r IN beal_spectral_input_rows s
        ==> group_homomorphism
              (beal_jets_flag_overlap_coord k s N,
               ring_additive_group (beal_stap_mod_ring k N))
              (beal_jets_flag_overlap_cipher k s N r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `beal_stap_mod_map k N (FST (beal_spectral_input_l_ix s r)) IN
    ring_carrier (beal_stap_mod_ring k N) /\
    beal_stap_mod_map k N (SND (beal_spectral_input_l_ix s r)) IN
    ring_carrier (beal_stap_mod_ring k N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC BEAL_STAP_MOD_MAP_IN THEN ASM_SIMP_TAC[BEAL_SPECTRAL_INPUT_L_IX_INT];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              beal_jets_flag_overlap_cipher; RING_ADDITIVE_GROUP] THEN
  REPEAT STRIP_TAC THEN BEAL_JB_OVERLAP_MEET_COORD_TAC THEN
  ASM_SIMP_TAC[BEAL_JB_OVERLAP_MEET_COORD_APP;
               BEAL_JB_OVERLAP_MEET_COORDS_MEM; RING_SUB; RING_ADD;
               RING_MUL] THEN
  BEAL_JB_OVERLAP_MEET_RING_TAC);;

(* The flag form of a pair of integers f: the sum over the two columns i of  *)
(* (f i) * x (ixinr (Ixn i))                                                 *)
let beal_jets_flag_overlap_flag = new_definition
 `beal_jets_flag_overlap_flag (k:complex ring) (s:beal_input) (N:num)
                              (f:int#int) =
    \x:idx. ring_add (beal_stap_mod_ring k N)
              (ring_mul (beal_stap_mod_ring k N)
                 (ring_of_int (beal_stap_mod_ring k N) (FST f))
                 (ixapp (beal_sm_overlap_coords s) x (ixinr (Ixn 0))))
              (ring_mul (beal_stap_mod_ring k N)
                 (ring_of_int (beal_stap_mod_ring k N) (SND f))
                 (ixapp (beal_sm_overlap_coords s) x (ixinr (Ixn 1))))`;;

(* the flag form is additive *)
let BEAL_JETS_FLAG_OVERLAP_FLAG = prove
 (`!k s (N:num) f.
        number_field k /\ ~(N = 0)
        ==> group_homomorphism
              (beal_jets_flag_overlap_coord k s N,
               ring_additive_group (beal_stap_mod_ring k N))
              (beal_jets_flag_overlap_flag k s N f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              beal_jets_flag_overlap_flag; RING_ADDITIVE_GROUP] THEN
  REPEAT STRIP_TAC THEN BEAL_JB_OVERLAP_MEET_COORD_TAC THEN
  ASM_SIMP_TAC[BEAL_JB_OVERLAP_MEET_COORD_APP;
               BEAL_JB_OVERLAP_MEET_COORDS_MEM; RING_OF_INT; RING_ADD;
               RING_MUL] THEN
  BEAL_JB_OVERLAP_MEET_RING_TAC);;

(* The flag form of alpha of the flag of s at v *)
let beal_jets_flag_overlap_alpha = new_definition
 `beal_jets_flag_overlap_alpha (k:complex ring) (s:beal_input)
                               (v:complex->bool) (N:num) =
    beal_jets_flag_overlap_flag k s N
      (beal_spectral_flag_alpha (beal_spectral_input_flag s v))`;;

(* The flag form of beta of the flag of s at v *)
let beal_jets_flag_overlap_beta = new_definition
 `beal_jets_flag_overlap_beta (k:complex ring) (s:beal_input)
                              (v:complex->bool) (N:num) =
    beal_jets_flag_overlap_flag k s N
      (beal_spectral_flag_beta (beal_spectral_input_flag s v))`;;

(* the reduction modulo N of an integral combination of two integers of k *)
let BEAL_JB_OVERLAP_MEET_MOD_LIN = prove
 (`!k (N:num) h c a b.
        beal_spectral_field k /\ ~(N = 0) /\
        h IN ring_carrier (ring_of_integers k) /\
        c IN ring_carrier (ring_of_integers k)
        ==> beal_stap_mod_map k N
              (h * Cx (real_of_int a) + c * Cx (real_of_int b)) =
            ring_add (beal_stap_mod_ring k N)
              (ring_mul (beal_stap_mod_ring k N) (beal_stap_mod_map k N h)
                 (ring_of_int (beal_stap_mod_ring k N) a))
              (ring_mul (beal_stap_mod_ring k N) (beal_stap_mod_map k N c)
                 (ring_of_int (beal_stap_mod_ring k N) b))`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD; BEAL_STAP_MOD_MAP; RING_HOMOMORPHISM_RING_OF_INT;
    ring_of_integers; SUBRING_GENERATED; RING_OF_INT_SUBRING_GENERATED; BEAL_SPECTRAL_FIELD_CLAUSES;
    ring_homomorphism; RING_MUL; RING_OF_INT]);;

let BEAL_JETS_FLAG_OVERLAP_SLOT_EQ = prove
 (`!k emb s v (N:num) ta x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\ ~(N = 0) /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        x IN group_carrier (beal_jets_flag_overlap_coord k s N)
        ==> beal_jets_flag_overlap_entry s (beal_spectral_input_slot_ix s ta)
                                         x =
            ring_add (beal_stap_mod_ring k N)
              (beal_jets_flag_overlap_cipher k s N
                 (beal_spectral_input_slot_ix s ta) x)
              (ring_add (beal_stap_mod_ring k N)
                 (ring_mul (beal_stap_mod_ring k N)
                    (beal_stap_mod_map k N (beal_jets_hot s v ta))
                    (beal_jets_flag_overlap_alpha k s v N x))
                 (ring_mul (beal_stap_mod_ring k N)
                    (beal_stap_mod_map k N (beal_jets_cold s v ta))
                    (beal_jets_flag_overlap_beta k s v N x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_INPUT_SLOT_IX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_HOT) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_COLD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_stap_mod_map k N (beal_jets_hot s v ta) IN
    ring_carrier (beal_stap_mod_ring k N) /\
    beal_stap_mod_map k N (beal_jets_cold s v ta) IN
    ring_carrier (beal_stap_mod_ring k N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC BEAL_STAP_MOD_MAP_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  BEAL_JB_OVERLAP_MEET_COORD_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `beal_spectral_input_slot_ix s ta`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_jets_flag_overlap_entry; beal_jets_flag_overlap_cipher;
              beal_jets_flag_overlap_alpha; beal_jets_flag_overlap_beta;
              beal_jets_flag_overlap_flag] THEN
  MP_TAC(SPECL
   [`beal_spectral_input_flag s v`;
    `beal_spectral_input_l s (beal_spectral_input_slot s ta)`]
   BEAL_SPECTRAL_FLAG_COORDS) THEN
  REWRITE_TAC[GSYM beal_jets_hot; GSYM beal_jets_cold] THEN
  SUBGOAL_THEN
   `beal_spectral_input_l_ix s (beal_spectral_input_slot_ix s ta) =
    beal_spectral_input_l s (beal_spectral_input_slot s ta)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_spectral_input_slot_ix; BEAL_SPECTRAL_INPUT_L_IX];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> GEN_REWRITE_TAC
       (RAND_CONV o LAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV)
       [th])
    (fun th -> GEN_REWRITE_TAC
       (RAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
       [th])) THEN
  ASM_SIMP_TAC[BEAL_JB_OVERLAP_MEET_MOD_LIN] THEN
  BEAL_JB_OVERLAP_MEET_RING_TAC);;

(* The tap at t pulled back along f *)
let beal_jets_flag_overlap_listen = new_definition
 `beal_jets_flag_overlap_listen (L:beal_series) (k:complex ring)
                                (s:beal_input) (N:num) (si:beal_sector)
                                (t:real) (f:idx->idx) =
    beal_pc_b_probe_pull L si
      (\i:I. beal_jets_flag_overlap_coord k s N)
      (\i:I. ring_additive_group (beal_stap_mod_ring k N))
      (beal_pc_b_probe_tap L si
         (ring_additive_group (beal_stap_mod_ring k N)) t)
      (\i:I. f)`;;

(* for an additive map f it is a bounded probe on the alphabet *)
let BEAL_JETS_FLAG_OVERLAP_LISTEN = prove
 (`!(L:beal_series) k s (N:num) si t f.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        group_homomorphism
          (beal_jets_flag_overlap_coord k s N,
           ring_additive_group (beal_stap_mod_ring k N)) f
        ==> beal_pc_b_probe L si (\i. beal_jets_flag_overlap_coord k s N)
              (beal_jets_flag_overlap_listen L k s N si t f)`,
  ASM_SMT_TAC[beal_jets_flag_overlap_listen; BEAL_PC_B_PROBE_PULL; BEAL_JETS_FLAG_OVERLAP_COORD;
    BEAL_PC_B_PROBE_TAP; beal_pc_groups; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
    BEAL_STAP_MOD_RING_FINITE]);;

(* The taps: the ciphers of all rows through U, alpha through A + w/2 and    *)
(* beta through A - w/2                                                      *)
let beal_jets_flag_overlap_taps = new_definition
 `beal_jets_flag_overlap_taps (L:beal_series) (k:complex ring)
                              (s:beal_input) (v:complex->bool) (N:num)
                              (si:beal_sector) (A:real) (U:real) =
    beal_pc_probe_sup
      (beal_pc_b_probe_fsup L si (\i:I. beal_jets_flag_overlap_coord k s N)
         (beal_spectral_input_rows s)
         (\r. beal_jets_flag_overlap_listen L k s N si U
                (beal_jets_flag_overlap_cipher k s N r)))
      (beal_pc_probe_sup
         (beal_jets_flag_overlap_listen L k s N si
            (A + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2)
            (beal_jets_flag_overlap_alpha k s v N))
         (beal_jets_flag_overlap_listen L k s N si
            (A - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2)
            (beal_jets_flag_overlap_beta k s v N)))`;;

(* the taps are a bounded probe on the alphabet *)
let BEAL_JETS_FLAG_OVERLAP_TAPS = prove
 (`!(L:beal_series) k emb s v (N:num) si A U.
        beal_pc_series L /\
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\ ~(N = 0)
        ==> beal_pc_b_probe L si (\i. beal_jets_flag_overlap_coord k s N)
              (beal_jets_flag_overlap_taps L k s v N si A U)`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD; beal_jets_flag_overlap_taps;
    beal_jets_flag_overlap_alpha; beal_jets_flag_overlap_beta; BEAL_PC_B_PROBE_SUP;
    BEAL_PC_B_PROBE_FSUP; BEAL_JETS_FLAG_OVERLAP_COORD; BEAL_SPECTRAL_INPUT_ROWS_FINITE;
    BEAL_JETS_FLAG_OVERLAP_LISTEN; BEAL_JETS_FLAG_OVERLAP_CIPHER; BEAL_JETS_FLAG_OVERLAP_FLAG]);;

(* ------------------------------------------------------------------------- *)
(* Markers.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* The literal map of the frame after f *)
let beal_jets_flag_overlap_lit = new_definition
 `beal_jets_flag_overlap_lit (tt:beal_frame) (f:idx->idx) =
    \(i:I) (x:idx). beal_jets_frame_literal tt i (f x)`;;

(* the literal map after an additive map f is additive (G any group) *)
let BEAL_JETS_FLAG_OVERLAP_LIT = prove
 (`!(L:beal_series) k (p:num) av
    (P:beal_prism_cx)
    b tt (G:(idx)group) f.
        beal_jets_prism k p av P /\ beal_jets_frame L k p av P b tt /\
        group_homomorphism
          (G,ring_additive_group
               (beal_stap_mod_ring k (p EXP beal_jets_budget_n b))) f
        ==> !i. group_homomorphism
                  (G,ring_additive_group (beal_jets_frame_x tt i))
                  (beal_jets_flag_overlap_lit tt f i)`,
  ASM_SMT_TAC[BEAL_JETS_FRAME_LIT; GROUP_HOMOMORPHISM_COMPOSE; beal_jets_flag_overlap_lit;
    o_DEF]);;

(* a term with the frame variable tt:beal_frame, at the type complex *)
let beal_jb_overlap_meet_cx = inst [`:complex`,`:K`];;

let BEAL_JETS_FLAG_OVERLAP_COVERS = prove
 (`!(L:beal_series) k (p:num) av
    (P:beal_prism_cx)
    b tt s si Q f t.
        beal_pc_series L /\ beal_jets_prism k p av P /\
        beal_jets_budget p b /\ beal_jets_frame L k p av P b tt /\
        beal_pc_b_probe L si
          (\i. beal_jets_flag_overlap_coord k s
                 (p EXP beal_jets_budget_n b)) Q /\
        group_homomorphism
          (beal_jets_flag_overlap_coord k s (p EXP beal_jets_budget_n b),
           ring_additive_group
             (beal_stap_mod_ring k (p EXP beal_jets_budget_n b))) f /\
        &0 <= t /\
        beal_pc_probe_le
          (beal_jets_flag_overlap_listen L k s (p EXP beal_jets_budget_n b)
             si t f) Q
        ==> beal_jets_frame_covers L tt
              (\i. beal_jets_flag_overlap_coord k s
                     (p EXP beal_jets_budget_n b))
              si (beal_jets_flag_overlap_lit tt f) Q t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[beal_pabs] o
    MATCH_MP BEAL_JETS_PRISM_PABS) THEN
  SUBGOAL_THEN `~(p EXP beal_jets_budget_n b = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_LIT) THEN
  MP_TAC(ISPECL [`k:complex ring`; `\i:I. p EXP beal_jets_budget_n b`]
    BEAL_STAP_MOD_RING_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_jets_frame_covers] THEN
  X_GEN_TAC `Q':beal_probe` THEN STRIP_TAC THEN
  TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_jets_flag_overlap_listen (L:beal_series) k s (p EXP
    beal_jets_budget_n b) si t f` THEN
  ASM_REWRITE_TAC[beal_jets_flag_overlap_listen; beal_jets_flag_overlap_lit] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. beal_jets_flag_overlap_coord k s (p EXP beal_jets_budget_n b)`;
    `\i:I. ring_additive_group
             (beal_stap_mod_ring (k:complex ring)
                (p EXP beal_jets_budget_n b))`;
    beal_jb_overlap_meet_cx
     `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    `Q':beal_probe`;
    beal_jb_overlap_meet_cx `beal_jets_frame_literal (tt:beal_frame)`;
    `\i:I. (f:idx->idx)`] BEAL_PC_B_PROBE_PULL_PULL) THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL_MONO; BEAL_JETS_FLAG_OVERLAP_COORD; BEAL_PC_B_PROBE_PULL;
    BEAL_PC_B_PROBE_TAP; BEAL_PC_B_PROBE_LE_TAP; BEAL_PC_B_PROBE_CEIL_PULL]);;

(* The probe want: the second jet at the branch of (m,ta) on the rectangle   *)
(* of height U over D, read on the row of the slot of ta                     *)
let beal_jets_flag_overlap_want = new_definition
 `beal_jets_flag_overlap_want (L:beal_series) (k:complex ring)
                              (s:beal_input) (v:complex->bool)
                              (P:beal_prism_cx)
                              (b:beal_budget) tt (si:beal_sector) (U:real)
                              (D:beal_band) (m:num) (ta:complex->complex) =
    beal_pc_b_probe_pull L si
      (\i:I. beal_jets_flag_overlap_coord k s
               (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))
      (\i. ring_additive_group (beal_jets_frame_x tt i))
      (beal_jets_frame_jet L k P b tt si (beal_jets_branch k (\x. x) m ta) 2
         (beal_jets_strip_rect b D U))
      (beal_jets_flag_overlap_lit tt
         (beal_jets_flag_overlap_entry s
            (beal_spectral_input_slot_ix s ta)))`;;

(* the common first steps at the complex block and the frame block at the place *)
let BEAL_JB_OVERLAP_MEET_SETUP_TAC : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  SUBGOAL_THEN `prime (tr_arith_fin_place_res_prime (k:complex ring) v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_ARITH_FIN_PLACE_RES_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(tr_arith_fin_place_res_prime (k:complex ring) v EXP
      beal_jets_budget_n b = 0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_place_abs_emb k v (\x:complex. x) (emb v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PLACE_ABS_EMB_ID THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `beal_spectral_field k` THEN
    UNDISCH_TAC `beal_spectral_place_emb k emb` THEN
    REWRITE_TAC[beal_spectral_field; beal_spectral_place_emb] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (group_carrier
             (galois_group (subfield_generated (k:complex ring) {},k) I))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_MESON_TAC[number_field];
    ALL_TAC];;

(* the probe want is a bounded probe on the alphabet *)
let BEAL_JETS_FLAG_OVERLAP_WANT = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt si U D (m:num) ta.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_pc_b_probe L si
              (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_flag_overlap_want L k s v P b tt si U D m ta)`,
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  REWRITE_TAC[beal_jets_flag_overlap_want] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_JET; BEAL_JETS_BRANCH; BEAL_JETS_STRIP_RECT];
    ASM_SMT_TAC[BEAL_JETS_FLAG_OVERLAP_LIT; BEAL_JETS_FLAG_OVERLAP_ENTRY;
      BEAL_SPECTRAL_INPUT_SLOT_IX]]);;

(* The marker: the sup of the probes want over the folded pieces D, the      *)
(* shifts m and the automorphisms ta                                         *)
let beal_jets_flag_overlap_marker = new_definition
 `beal_jets_flag_overlap_marker (L:beal_series) (k:complex ring)
                                (s:beal_input) (v:complex->bool)
                                (P:beal_prism_cx)
                                (b:beal_budget) tt (ff:beal_fold)
                                (si:beal_sector) (U:real) =
    beal_pc_b_probe_fsup L si
      (\i:I. beal_jets_flag_overlap_coord k s
               (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))
      (beal_jets_fold_parts ff)
      (\D. beal_pc_b_probe_fsup L si
             (\i:I. beal_jets_flag_overlap_coord k s
                      (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))
             (beal_jets_fold_shifts ff D)
             (\m. beal_pc_b_probe_fsup L si
                    (\i:I. beal_jets_flag_overlap_coord k s
                             (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))
                    (group_carrier (galois_group (subfield_generated k {},k) I))
                    (\ta. beal_jets_flag_overlap_want L k s v P b tt si U D m
                            ta)))`;;

(* the parts of the probe want: the slot, the profile, the jet, the map *)
let BEAL_JB_OVERLAP_MEET_WANT_PARTS = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt si U D (m:num) ta.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_jets_branch k (\x. x) m ta IN beal_jets_slot k /\
            FST (beal_jets_branch k (\x. x) m ta) = m /\
            beal_spectral_input_slot_ix s ta IN beal_spectral_input_rows s /\
            beal_jets_strip b (beal_jets_strip_rect b D U) /\
            beal_pc_b_probe L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_jet L k P b tt si
                 (beal_jets_branch k (\x. x) m ta) 2
                 (beal_jets_strip_rect b D U)) /\
            (!i. group_homomorphism
                   (beal_jets_flag_overlap_coord k s
                      (tr_arith_fin_place_res_prime k v EXP
                       beal_jets_budget_n b),
                    ring_additive_group (beal_jets_frame_x tt i))
                   (beal_jets_flag_overlap_lit tt
                      (beal_jets_flag_overlap_entry s
                         (beal_spectral_input_slot_ix s ta)) i)) /\
            (&0 <= U
             ==> beal_pc_b_probe_ceil L si
                   (\i. ring_additive_group (beal_jets_frame_x tt i))
                   (beal_jets_frame_jet L k P b tt si
                      (beal_jets_branch k (\x. x) m ta) 2
                      (beal_jets_strip_rect b D U)) U)`,
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  SUBGOAL_THEN
   `beal_spectral_input_slot_ix s ta IN beal_spectral_input_rows s`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_SPECTRAL_INPUT_SLOT_IX]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_BRANCH; BEAL_JETS_STRIP_RECT] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_JET; BEAL_JETS_BRANCH; BEAL_JETS_STRIP_RECT];
    ASM_SMT_TAC[BEAL_JETS_FLAG_OVERLAP_LIT; BEAL_JETS_FLAG_OVERLAP_ENTRY];
    DISCH_TAC THEN MATCH_MP_TAC BEAL_JETS_FRAME_CEIL_JET THEN
    ASM_SMT_TAC[BEAL_JETS_STRIP_LE_RECT; BEAL_JETS_STRIP_LE_REFL; BEAL_JETS_BRANCH;
      BEAL_JETS_STRIP_RECT]]);;

(* the parts of want at given further arguments, as assumptions *)
let BEAL_JB_OVERLAP_MEET_PARTS_TAC (tms:term list) : tactic =
  MP_TAC(ISPECL
   ([`L:beal_series`; `k:complex ring`; `emb:(complex->bool)->complex->real`;
     `s:beal_input`; `v:complex->bool`;
     `P:(R)ring#(complex->R)#(num#(complex->complex)->R->cp)#(R->bool)#
       (num->cp->R)#(num->R)#(num#(complex->complex)->R)#(complex->cp)`;
     `b:beal_budget`; beal_jb_overlap_meet_cx `tt:beal_frame`] @ tms)
   BEAL_JB_OVERLAP_MEET_WANT_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* the marker is a bounded probe on the alphabet *)
let BEAL_JETS_FLAG_OVERLAP_MARKER = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt ff si U.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff
        ==> beal_pc_b_probe L si
              (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_flag_overlap_marker L k s v P b tt ff si U)`,
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  ASM_SMT_TAC[BEAL_JETS_FOLD_FINITE_PARTS; BEAL_JETS_FOLD_FINITE_SHIFTS;
    beal_jets_flag_overlap_marker; BEAL_PC_B_PROBE_FSUP; BEAL_JETS_FLAG_OVERLAP_COORD;
    BEAL_JETS_FLAG_OVERLAP_WANT]);;

let BEAL_JETS_FLAG_OVERLAP_MARKER_CEIL = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt ff si U.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        &0 <= U
        ==> beal_pc_b_probe_ceil L si
              (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_flag_overlap_marker L k s v P b tt ff si U) U`,
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  REWRITE_TAC[beal_jets_flag_overlap_marker] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_FINSET_SUP THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN
  X_GEN_TAC `D:beal_band` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_FINSET_SUP THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_FINSET_SUP THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN
  X_GEN_TAC `ta:complex->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_jets_flag_overlap_want] THEN
  BEAL_JB_OVERLAP_MEET_PARTS_TAC
   [`si:beal_sector`; `U:real`; `D:beal_band`; `m:num`;
    `ta:complex->complex`] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_CEIL_PULL; BEAL_JETS_FLAG_OVERLAP_COORD]);;

(* the tuples over the rows: a family of finite abelian groups *)
let BEAL_JB_OVERLAP_MEET_ROWS_GROUPS = prove
 (`!(k:K ring) s (N:num).
        number_field k /\ ~(N = 0)
        ==> beal_pc_groups
              (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                       (\r. ring_additive_group (beal_stap_mod_ring k N)))`,
  ASM_SMT_TAC[beal_pc_groups; BEAL_IX_PI_GROUP; BEAL_SPECTRAL_INPUT_ROWS_FINITE;
    ABELIAN_RING_ADDITIVE_GROUP; TR_BASIC_FINITE_IXPI; RING_ADDITIVE_GROUP;
    BEAL_STAP_MOD_RING_FINITE]);;

let BEAL_JETS_FLAG_OVERLAP_CAP_MARKER = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt ff si U.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff
        ==> beal_pc_b_probe_cap L si
              (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_flag_overlap_marker L k s v P b tt ff si U) =
            beal_pc_b_probe_cap L si
              (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                       (\r. ring_additive_group
                              (beal_stap_mod_ring k
                                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))))
              (beal_jets_frame_mark L k (tr_arith_fin_place_res_prime k v) s P b tt ff si 2
                 (\D. beal_jets_strip_rect b D U))`,
  (* the jets and the row maps of the marker of the rows *)
  let jet_tac : tactic =
    MATCH_MP_TAC BEAL_JETS_FRAME_JET THEN
    MAP_EVERY EXISTS_TAC
     [`tr_arith_fin_place_res_prime (k:complex ring) v`;
      `(emb:(complex->bool)->complex->real) v`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_JETS_BRANCH];
      ASM_SIMP_TAC[BEAL_JETS_STRIP_RECT]]
  and fentry_tac : tactic =
    FIRST_ASSUM(fun pr -> FIRST_ASSUM(fun fr ->
      MATCH_MP_TAC(MATCH_MP (MATCH_MP
        (REWRITE_RULE[IMP_CONJ] BEAL_JETS_FRAME_ENTRY) pr) fr))) THEN
    ASM_SMT_TAC[BEAL_SPECTRAL_INPUT_SLOT_IX] in
  (* the typing of the finite sups inside the marker of the rows *)
  let typm_tac : tactic =
    REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN
           ASM_SIMP_TAC[BEAL_JB_OVERLAP_MEET_ROWS_GROUPS] THEN
           REPEAT STRIP_TAC) THEN
    MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN
    ASM_SIMP_TAC[BEAL_JB_OVERLAP_MEET_ROWS_GROUPS] THEN
    CONJ_TAC THENL [jet_tac; fentry_tac] in
  (* a pull law at the left side of the goal: its typing, then the rewrite *)
  let pull_tac th (typ:tactic) : tactic =
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) th (lhand w))) THEN
    ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD;
                 BEAL_JB_OVERLAP_MEET_ROWS_GROUPS;
                 BEAL_JETS_FLAG_OVERLAP_ROWS] THEN
    ANTS_TAC THENL [typ; DISCH_THEN SUBST1_TAC] in
  (* the pull of one finite sup: BEAL_PC_B_PROBE_PULL_FINSET_SUP *)
  let pfs_tac v : tactic =
    pull_tac BEAL_PC_B_PROBE_PULL_FINSET_SUP
     (REPEAT STRIP_TAC THEN typm_tac) THEN
    MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP_AGREE THEN X_GEN_TAC v THEN
    DISCH_TAC THEN REWRITE_TAC[] in
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  MP_TAC(INST
   [`2`,`j:num`; `\D. beal_jets_strip_rect b D U`,`g:beal_band->real->real`]
   (SPEC_ALL BEAL_JETS_FRAME_MARK)) THEN
  ASM_SIMP_TAC[BEAL_JETS_STRIP_RECT] THEN DISCH_TAC THEN
  (* BEAL_PC_B_PROBE_CAP_PULL for the marker of the rows and the map rows *)
  FIRST_ASSUM(fun th ->
    let c = concl th in
    let h,args = strip_comb c in
    if is_const h && fst(dest_const h) = "beal_pc_b_probe" &&
       fst(dest_const(fst(strip_comb(rand c)))) = "beal_jets_frame_mark"
    then MP_TAC(ISPECL
     [`L:beal_series`; `si:beal_sector`;
      `\i:I. beal_jets_flag_overlap_coord k s
              (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`;
      el 2 args; el 3 args; `\i:I. beal_jets_flag_overlap_rows s`]
     BEAL_PC_B_PROBE_CAP_PULL)
    else failwith "") THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD; BEAL_JETS_FLAG_OVERLAP_ROWS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_JETS_FLAG_OVERLAP_ROWS_SURJ];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  (* unfold the marker of the rows; the pull of finite sups and of a pull *)
  REWRITE_TAC[beal_jets_frame_mark; beal_jets_flag_overlap_marker] THEN
  pfs_tac `D:beal_band` THEN pfs_tac `m:num` THEN
  pfs_tac `ta:complex->complex` THEN
  REWRITE_TAC[beal_jets_flag_overlap_want] THEN
  pull_tac BEAL_PC_B_PROBE_PULL_PULL (CONJ_TAC THENL [jet_tac; fentry_tac]) THEN
  ASM_SIMP_TAC[beal_jets_frame_entry; beal_jets_flag_overlap_lit;
    beal_jets_flag_overlap_entry; beal_jets_flag_overlap_rows; TR_BASIC_IXAPP_IXFUN;
    BEAL_SPECTRAL_INPUT_ROWS_FINITE; BEAL_SPECTRAL_INPUT_SLOT_IX]);;

(* The overlap meet over the high-precision alphabet, at floor zero *)
let beal_jets_flag_overlap_meet = new_definition
 `beal_jets_flag_overlap_meet (L:beal_series) (k:complex ring)
                              (s:beal_input) (v:complex->bool)
                              (P:beal_prism_cx)
                              (b:beal_budget) tt (ff:beal_fold)
                              (si:beal_sector) (A:real) (U:real) =
    beal_pc_probe_inf
      (\i:I. beal_jets_flag_overlap_coord k s
               (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))
      (beal_jets_flag_overlap_marker L k s v P b tt ff si U)
      (beal_jets_flag_overlap_taps L k s v
         (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b) si A U)`;;

(* the overlap meet is a bounded probe on the alphabet *)
let BEAL_JETS_FLAG_OVERLAP_MEET = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt ff si A U.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff
        ==> beal_pc_b_probe L si
              (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_flag_overlap_meet L k s v P b tt ff si A U)`,
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  ASM_SIMP_TAC[beal_jets_flag_overlap_meet; BEAL_PC_B_PROBE_INF; BEAL_JETS_FLAG_OVERLAP_MARKER;
    BEAL_JETS_FLAG_OVERLAP_TAPS]);;

(* ------------------------------------------------------------------------- *)
(* Defect.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* the flag forms alpha and beta are additive *)
let BEAL_JB_OVERLAP_MEET_ALPHA_BETA = prove
 (`!k s v (N:num).
        number_field k /\ ~(N = 0)
        ==> group_homomorphism
              (beal_jets_flag_overlap_coord k s N,
               ring_additive_group (beal_stap_mod_ring k N))
              (beal_jets_flag_overlap_alpha k s v N) /\
            group_homomorphism
              (beal_jets_flag_overlap_coord k s N,
               ring_additive_group (beal_stap_mod_ring k N))
              (beal_jets_flag_overlap_beta k s v N)`,
  SIMP_TAC[beal_jets_flag_overlap_alpha; beal_jets_flag_overlap_beta;
           BEAL_JETS_FLAG_OVERLAP_FLAG]);;

(* a lemma with the modulus N as a variable, at the modulus of the budget b  *)
let beal_jb_overlap_meet_at_budget =
  let i =
   [`tr_arith_fin_place_res_prime (k:complex ring) v EXP beal_jets_budget_n b`,
    `N:num`] in
  fun th -> INST i (SPEC_ALL th);;

let BEAL_JETS_FLAG_OVERLAP_SUPPLY_SLOT = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt si A U D (m:num).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        &0 <= U
        ==> beal_pc_probe_le
              (beal_pc_b_probe_fsup L si
                 (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
                 (group_carrier (galois_group (subfield_generated k {},k) I))
                 (\ta. beal_jets_flag_overlap_want L k s v P b tt si U D m
                         ta))
              (beal_pc_probe_sup
                 (beal_jets_flag_overlap_taps L k s v
                    (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b) si A U)
                 (beal_jets_frame_requests L k P b tt
                    (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
                    (beal_jets_flag_overlap_lit tt
                       (beal_jets_flag_overlap_alpha k s v
                          (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
                    (beal_jets_flag_overlap_lit tt
                       (beal_jets_flag_overlap_beta k s v
                          (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
                    si s v D m U))`,
  let cx = beal_jb_overlap_meet_cx in
  let coordf =
   `\i:I. beal_jets_flag_overlap_coord k s
            (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`
  and frameg =
    cx `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`
  and lit_al =
    cx `beal_jets_flag_overlap_lit (tt:beal_frame)
          (beal_jets_flag_overlap_alpha k s v
             (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))`
  and lit_be =
    cx `beal_jets_flag_overlap_lit (tt:beal_frame)
          (beal_jets_flag_overlap_beta k s v
             (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))`
  and lit_ci =
    cx `beal_jets_flag_overlap_lit (tt:beal_frame)
          (beal_jets_flag_overlap_cipher k s
             (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
             (beal_spectral_input_slot_ix s ta))`
  and lit_en =
    cx `beal_jets_flag_overlap_lit (tt:beal_frame)
          (beal_jets_flag_overlap_entry s
             (beal_spectral_input_slot_ix s ta))`
  and of_hot = `beal_jets_prism_of (P:beal_prism_cx) (beal_jets_hot s v ta)`
  and of_cold = `beal_jets_prism_of (P:beal_prism_cx) (beal_jets_cold s v ta)` in
  (* beal_jets_coeff_row at the literal maps after alpha, beta; hot, cold *)
  let rowt = list_mk_icomb "beal_jets_coeff_row"
   [cx `beal_jets_frame_x (tt:beal_frame)`;
    cx `beal_jets_frame_c (tt:beal_frame)`; lit_al; lit_be; of_hot; of_cold] in
  let th_add jett =
    ISPECL [`L:beal_series`; `si:beal_sector`; coordf; frameg; jett;
            lit_ci; rowt] BEAL_PC_B_PROBE_PULL_ADD_LE in
  let th_congr jett =
    ISPECL [`L:beal_series`; `si:beal_sector`; coordf; frameg; jett;
            lit_en; rand(lhand(rand(concl(th_add jett))))]
           BEAL_PC_B_PROBE_PULL_CONGR in
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  (* the typing of the taps, of alpha and beta and of the requests *)
  MP_TAC(beal_jb_overlap_meet_at_budget BEAL_JETS_FLAG_OVERLAP_TAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(beal_jb_overlap_meet_at_budget BEAL_JB_OVERLAP_MEET_ALPHA_BETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ha") (LABEL_TAC "hb")) THEN
  FIRST_ASSUM(fun pr -> FIRST_ASSUM(fun fr ->
    let th = MATCH_MP (MATCH_MP
      (REWRITE_RULE[IMP_CONJ] BEAL_JETS_FLAG_OVERLAP_LIT) pr) fr in
    LABEL_TAC "lit" th THEN
    USE_THEN "ha" (LABEL_TAC "la" o MATCH_MP th) THEN
    USE_THEN "hb" (LABEL_TAC "lb" o MATCH_MP th))) THEN
  W(fun (asl,w) ->
    SUBGOAL_THEN
     (mk_comb(`beal_pc_b_probe (L:beal_series) si
        (\i. beal_jets_flag_overlap_coord k s
               (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))`,
              rand(rand w)))
    ASSUME_TAC) THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_REQUESTS; BEAL_JETS_FLAG_OVERLAP_COORD];
    ALL_TAC] THEN
  (* BEAL_PC_B_PROBE_FSUP_LE; let ta be an automorphism *)
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
      BEAL_PC_B_PROBE_FSUP_LE w)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_SUP THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `ta:complex->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  BEAL_JB_OVERLAP_MEET_PARTS_TAC
   [`si:beal_sector`; `U:real`; `D:beal_band`; `m:num`;
    `ta:complex->complex`] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_HOT) THEN MP_TAC(SPEC_ALL BEAL_JETS_COLD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cold") THEN DISCH_THEN(LABEL_TAC "hot") THEN
  (* the cipher of the row of the slot of ta is additive *)
  MP_TAC(INST [`beal_spectral_input_slot_ix s ta`,`r:idx`]
    (beal_jb_overlap_meet_at_budget BEAL_JETS_FLAG_OVERLAP_CIPHER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hc") THEN
  USE_THEN "lit" (fun th -> USE_THEN "hc" (LABEL_TAC "lc" o MATCH_MP th)) THEN
  SUBGOAL_THEN
   `beal_jets_prism_of P (beal_jets_hot s v ta) IN
    ring_carrier (beal_jets_prism_ring
      (P:beal_prism_cx)) /\
    beal_jets_prism_of P (beal_jets_cold s v ta) IN
    ring_carrier (beal_jets_prism_ring P)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_PRISM_OF) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_C) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_GROUPS) THEN
  MP_TAC(ISPECL
   [`FST (L:beal_series)`; `beal_jets_prism_ring (P:beal_prism_cx)`;
    cx `beal_jets_frame_x (tt:beal_frame)`;
    cx `beal_jets_frame_c (tt:beal_frame)`; coordf; lit_al; lit_be;
    of_hot; of_cold] BEAL_JETS_COEFF_ROW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lg") THEN
  (* BEAL_PC_B_PROBE_PULL_CONGR: the entry is the cipher plus the row map *)
  REWRITE_TAC[beal_jets_flag_overlap_want] THEN
  W(fun (asl,w) -> MP_TAC(th_congr (rand(rator(lhand w))))) THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL; ABELIAN_RING_ADDITIVE_GROUP; ETA_AX];
      ALL_TAC] THEN
    (* BEAL_JETS_FRAME_COMPATIBLE at hot and at cold *)
    FIRST_ASSUM(fun fr ->
      USE_THEN "hot"
       (MP_TAC o MATCH_MP (MATCH_MP BEAL_JETS_FRAME_COMPATIBLE fr)) THEN
      USE_THEN "cold"
       (MP_TAC o MATCH_MP (MATCH_MP BEAL_JETS_FRAME_COMPATIBLE fr))) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[beal_jets_flag_overlap_lit; BEAL_JETS_COEFF_ROW_APPLY; RING_ADDITIVE_GROUP;
      BEAL_JETS_FLAG_OVERLAP_SLOT_EQ] THEN
    USE_THEN "hc" MP_TAC THEN USE_THEN "ha" MP_TAC THEN
    USE_THEN "hb" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[BEAL_STAP_MOD_MAP_IN; BEAL_JETS_FRAME_LITERAL;
      ring_homomorphism; RING_ADD; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  (* BEAL_PC_B_PROBE_PULL_ADD_LE, then BEAL_PC_PROBE_SUP_MONO *)
  W(fun (asl,w) -> MP_TAC(th_add (rand(rator(lhand w))))) THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN
  MATCH_MP_TAC(MESON[BEAL_PC_PROBE_LE_TRANS]
   `beal_pc_probe_le (Q:beal_probe) R
    ==> beal_pc_probe_le P Q ==> beal_pc_probe_le P R`) THEN
  MATCH_MP_TAC BEAL_PC_PROBE_SUP_MONO THEN CONJ_TAC THENL
   [(* BEAL_JETS_FLAG_OVERLAP_COVERS for the cipher, which is among the taps *)
    MP_TAC(INST
     [`tr_arith_fin_place_res_prime (k:complex ring) v`,`p:num`;
      `(emb:(complex->bool)->complex->real) v`,`av:complex->real`;
      `beal_jets_flag_overlap_taps (L:beal_series) k s v
         (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b) si A U`,
      `Q:beal_probe`;
      `beal_jets_flag_overlap_cipher k s
         (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
         (beal_spectral_input_slot_ix s ta)`,`f:idx->idx`; `U:real`,`t:real`]
     (SPEC_ALL BEAL_JETS_FLAG_OVERLAP_COVERS)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[beal_jets_flag_overlap_taps] THEN
      ASM_SMT_TAC[BEAL_PC_PROBE_LE_TRANS; BEAL_PC_PROBE_LE_SUP_LEFT;
        BEAL_PC_B_PROBE_LE_FSUP];
      ASM_SMT_TAC[beal_jets_frame_covers]];
    (* unfold beal_jets_frame_requests; BEAL_PC_B_PROBE_LE_FSUP at ta *)
    REWRITE_TAC[beal_jets_frame_requests] THEN
    W(fun (asl,w) ->
       let _,args = strip_comb(rand w) in
       MP_TAC(ISPECL (args @ [`ta:complex->complex`])
                     BEAL_PC_B_PROBE_LE_FSUP)) THEN
    ASM_REWRITE_TAC[]]);;

(* The defect of a finite sup is at most the sum of the defects: X any       *)
(* family of finite abelian groups, d a finite set of any type               *)
let BEAL_JETS_FLAG_OVERLAP_DEFECT_SUM = prove
 (`!(L:beal_series) si X (d:J->bool) f Q.
        beal_pc_series L /\ FINITE d /\
        (!j. j IN d ==> beal_pc_b_probe L si X (f j)) /\
        beal_pc_b_probe L si X Q
        ==> beal_pc_b_probe_defect L si X (beal_pc_b_probe_fsup L si X d f) Q <=
            sum d (\j. beal_pc_b_probe_defect L si X (f j) Q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  TRANS_TAC REAL_LE_TRANS `beal_pc_b_probe_defect (L:beal_series) si X (beal_pc_b_probe_fsup L si X
    (d:J->bool) f) (beal_pc_b_probe_fsup L si X d (\j. Q))` THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_DEFECT_MONO; BEAL_PC_PROBE_LE_REFL; BEAL_PC_B_PROBE_FSUP;
    BEAL_PC_B_PROBE_FSUP_LE; BEAL_PC_B_PROBE_DEFECT_FINSET_SUP]);;

let BEAL_JETS_FLAG_OVERLAP_DEFECT_MARKER_SUP_LEMMA = prove
 (`!(P:beal_probe) Q.
        beal_pc_probe_sup (beal_pc_probe_sup P Q) P = beal_pc_probe_sup Q P`,
  REWRITE_TAC[beal_pc_probe_sup; FUN_EQ_THM] THEN MESON_TAC[]);;

let BEAL_JETS_FLAG_OVERLAP_DEFECT_MARKER = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt ff si A U.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= A /\
        &0 <= U /\
        (!D (m:num).
            D IN beal_jets_fold_parts ff /\ m IN beal_jets_fold_shifts ff D
            ==> beal_jets_priced (:A) (:I) k emb s v P b A U D m)
        ==> beal_pc_b_probe_defect L si
              (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_flag_overlap_marker L k s v P b tt ff si U)
              (beal_jets_flag_overlap_taps L k s v
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b) si A U) <=
            beal_jets_remainder k s v A U (beal_spectral_input_band s)`,
  let embtm = `emb:(complex->bool)->complex->real` in
  let head s tm =
    let h,_ = strip_comb tm in is_const h && fst(dest_const h) = s in
  (* the typing of the finite sups of the probes want *)
  let TYP_TAC : tactic =
    REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN
           ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN
           REPEAT STRIP_TAC) THEN
    MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_WANT THEN
    EXISTS_TAC embtm THEN ASM_REWRITE_TAC[] in
  (* BEAL_JETS_FLAG_OVERLAP_DEFECT_SUM, then the sums termwise (SUM_LE) *)
  let DSUM_TAC : tactic = fun (asl,w) ->
    let l = lhand w in
    let q = rand l and fs = rand(rator l) in
    let f = rand fs and d = rand(rator fs) in
    let x = rand(rator(rator fs)) in
    let si = rand(rator(rator(rator fs))) in
    let ll = rand(rator(rator(rator(rator fs)))) in
    let th = ISPECL [ll; si; x; d; f; q] BEAL_JETS_FLAG_OVERLAP_DEFECT_SUM in
    (MATCH_MP_TAC REAL_LE_TRANS THEN
     EXISTS_TAC (rand(snd(dest_imp(concl th)))) THEN CONJ_TAC THENL
      [MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
        [REPEAT STRIP_TAC THEN TYP_TAC;
         ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_TAPS]];
       MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[]]) (asl,w) in
  (* BEAL_JETS_FLAG_OVERLAP_COVERS for alpha and beta *)
  let COV_TAC lab : tactic =
    let cov = REWRITE_RULE[IMP_CONJ] BEAL_JETS_FLAG_OVERLAP_COVERS in
    FIRST_ASSUM(fun se -> let t1 = MATCH_MP cov se in
    FIRST_ASSUM(fun pr -> let t2 = MATCH_MP t1 pr in
    FIRST_ASSUM(fun bu -> let t3 = MATCH_MP t2 bu in
    FIRST_ASSUM(fun fr -> let t4 = MATCH_MP t3 fr in
    FIRST_ASSUM(fun bp -> let t5 = MATCH_MP t4 bp in
    USE_THEN lab (fun hm ->
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (MATCH_MP t5 hm)))))))) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_SPECTRAL_FLAG_W_NONNEG];
      ASM_SMT_TAC[beal_jets_flag_overlap_taps; beal_pc_probe_le; beal_pc_probe_sup]] in
  (* one tile: BEAL_JETS_FLAG_OVERLAP_SUPPLY_SLOT, then beal_jets_priced *)
  (* at Y := the alphabet, G := the taps (BEAL_JETS_PRICED_DEFECT) *)
  let TILE_TAC : tactic = fun (asl,w) ->
    let l = lhand w in
    let pf = rand(rator l) and taps = rand l in
    let leth = snd(find (fun (_,th) ->
       let c = concl th in
       head "beal_pc_probe_le" c && rand(rator c) = pf) asl) in
    let supt = rand(concl leth) in
    let req = rand supt in
    let tyth = snd(find (fun (_,th) ->
       let c = concl th in
       head "beal_pc_b_probe" c && rand c = taps) asl) in
    let breq = mk_comb(rator(concl tyth),req) in
    (SUBGOAL_THEN breq ASSUME_TAC THENL
      [ASM_SIMP_TAC[BEAL_JETS_FRAME_REQUESTS; BEAL_JETS_FLAG_OVERLAP_COORD];
       ALL_TAC] THEN
     MATCH_MP_TAC REAL_LE_TRANS THEN
     EXISTS_TAC (mk_comb(mk_comb(rator(rator l),supt),taps)) THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC BEAL_PC_B_PROBE_DEFECT_MONO THEN
       ASM_REWRITE_TAC[BEAL_PC_PROBE_LE_REFL] THEN CONJ_TAC THENL
        [TYP_TAC;
         MATCH_MP_TAC BEAL_PC_B_PROBE_SUP THEN ASM_REWRITE_TAC[]];
       REWRITE_TAC[beal_pc_b_probe_defect; BEAL_JETS_FLAG_OVERLAP_DEFECT_MARKER_SUP_LEMMA] THEN
       REWRITE_TAC[GSYM beal_pc_b_probe_defect] THEN
       MATCH_MP_TAC BEAL_JETS_PRICED_DEFECT THEN
       EXISTS_TAC embtm THEN
       ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN CONJ_TAC THENL
        [COV_TAC "ha"; COV_TAC "hb"]]) (asl,w) in
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  (* BEAL_JETS_SUM_REMAINDER, then BEAL_JETS_FLAG_OVERLAP_DEFECT_SUM twice *)
  MP_TAC(INST [`beal_spectral_input_band s`,`bi:beal_band`]
    (SPEC_ALL BEAL_JETS_SUM_REMAINDER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[beal_jets_flag_overlap_marker] THEN
  DSUM_TAC THEN X_GEN_TAC `D:beal_band` THEN DISCH_TAC THEN
  DSUM_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  (* BEAL_JETS_FLAG_OVERLAP_SUPPLY_SLOT at D and m *)
  MP_TAC(SPEC_ALL BEAL_JETS_FLAG_OVERLAP_SUPPLY_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(beal_jb_overlap_meet_at_budget BEAL_JETS_FLAG_OVERLAP_TAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the additive maps alpha, beta and their literal forms *)
  MP_TAC(beal_jb_overlap_meet_at_budget BEAL_JB_OVERLAP_MEET_ALPHA_BETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ha") (LABEL_TAC "hb")) THEN
  FIRST_ASSUM(fun pr -> FIRST_ASSUM(fun fr ->
    let th = MATCH_MP (MATCH_MP
      (REWRITE_RULE[IMP_CONJ] BEAL_JETS_FLAG_OVERLAP_LIT) pr) fr in
    USE_THEN "ha" (LABEL_TAC "la" o MATCH_MP th) THEN
    USE_THEN "hb" (LABEL_TAC "lb" o MATCH_MP th))) THEN
  TILE_TAC);;

(* The target overlap *)
let beal_jets_flag_overlap_gain = new_definition
 `beal_jets_flag_overlap_gain (k:complex ring) (s:beal_input)
                              (v:complex->bool) (A:real) (loss:real) =
    &(extension_degree (subfield_generated k {},k) I) *
    (&2 * beal_band_len (beal_spectral_input_band s) * A +
     beal_spectral_flag_psi (beal_spectral_input_flag s v)
                            (beal_spectral_input_band s) +
     &2 * beal_band_width (beal_spectral_input_band s) *
     beal_spectral_input_delta k s v) -
    &2 * beal_band_width (beal_spectral_input_band s) *
    lib_rlog (tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k))) -
    &4 * loss`;;

(* The meet has capacity at least the target overlap, for every large U and  *)
(* every ample budget (for every pair of types A, I of the series)           *)
let BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_GAIN = prove
 (`!k emb s v
    (P:beal_prism_cx)
    ff A.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        galois_extension (subfield_generated k {},k) I /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= A
        ==> eventually
             (\U. eventually
                   (\b. !(L:beal_series) tt si.
                           beal_pc_series L /\
                           beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt
                           ==> beal_jets_flag_overlap_gain k s v A
                                 (beal_jets_fold_loss k (tr_arith_fin_place_res_prime k v) (emb v) s ff P) <=
                               beal_pc_b_probe_cap L si
                                 (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
                                 (beal_jets_flag_overlap_meet L k s v P b tt
                                    ff si A U))
                   (beal_jets_ample (tr_arith_fin_place_res_prime k v)))
             at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`k:complex ring`; `v:complex->bool`]
    TR_ARITH_FIN_PLACE_RES_PRIME) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  (* BEAL_JETS_DOUBLE_FINSET twice and BEAL_JETS_EVENTUALLY_PRICED *)
  SUBGOAL_THEN
   `eventually
     (\U. eventually
           (\b. !D. D IN beal_jets_fold_parts ff
                    ==> !m:num. m IN beal_jets_fold_shifts ff D
                                ==> beal_jets_priced (:A) (:I) k emb s v
       (P:beal_prism_cx)
                                      b A U D m)
           (beal_jets_ample (tr_arith_fin_place_res_prime k v)))
     at_posinfinity`
  MP_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_DOUBLE_FINSET; BEAL_JETS_EVENTUALLY_PRICED];
    ALL_TAC] THEN
  (* with BEAL_JETS_FOLD_EVENTUALLY_ACTIVE at 2 and &1 *)
  MP_TAC(INST [`2`,`j:num`; `&1`,`x:real`]
    (SPEC_ALL BEAL_JETS_FOLD_EVENTUALLY_ACTIVE)) THEN
  ASM_REWRITE_TAC[REAL_LT_01; BEAL_BAND_SCALE_ONE; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `U:real` THEN REWRITE_TAC[BEAL_JETS_AMPLE_EVENTUALLY] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `E0:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m0:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN
  DISCH_TAC THEN X_GEN_TAC `b:beal_budget` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:beal_budget`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* BEAL_JETS_FLAG_OVERLAP_DEFECT_MARKER, with BEAL_JETS_FOLD_ACTIVE_POS *)
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_ACTIVE_POS) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FLAG_OVERLAP_DEFECT_MARKER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* rewrite with BEAL_PC_B_PROBE_DEFECT_INF, *)
  (* BEAL_JETS_FLAG_OVERLAP_CAP_MARKER and BEAL_JETS_FRAME_CAP_MARK *)
  MP_TAC(SPEC_ALL BEAL_JETS_FLAG_OVERLAP_MARKER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "bm") THEN
  MP_TAC(beal_jb_overlap_meet_at_budget BEAL_JETS_FLAG_OVERLAP_TAPS) THEN
  ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN DISCH_THEN(LABEL_TAC "bt") THEN
  USE_THEN "bm" (fun bm -> USE_THEN "bt" (fun bt -> FIRST_ASSUM(fun se ->
    SUBST1_TAC(MATCH_MP BEAL_PC_B_PROBE_DEFECT_INF
                 (CONJ se (CONJ bm bt)))))) THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_CAP_MARKER] THEN
  MP_TAC(SPECL [`2`; `\D. beal_jets_strip_rect b D U`; `U:real`; `&1`]
   (funpow 10 (fun th -> SPEC (fst(dest_forall(concl th))) th)
      BEAL_JETS_FRAME_CAP_MARK)) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_STRIP_RECT];
    DISCH_THEN SUBST1_TAC] THEN
  (* unfold the gain and the meet; linear arithmetic *)
  ASM_SMT_TAC[beal_jets_flag_overlap_meet; beal_jets_flag_overlap_gain; beal_jets_remainder]);;

type_invention_error := false;;
