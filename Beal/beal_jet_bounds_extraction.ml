(* ========================================================================= *)
(* EXTRACTION FROM THE OVERLAP MEET. A value gets a bounded probe through a  *)
(* cut above the basal height d (beal_jets_flag_overlap_gets) when it has    *)
(* the probe shifted up by d, focused with floor zero. The rules of this     *)
(* relation (monotone, sup, bot, finite sup, pull, cooling), the reduction   *)
(* of a tuple of global values to a tuple of residues, and the two ways in   *)
(* which a world gets the overlap meet at the tuple of residues: BY TAPS     *)
(* (exact taps of the ciphers of the rows through d + U and of the flag      *)
(* forms alpha, beta through d + A + w/2, d + A - w/2) and BY MARKER (the    *)
(* rows of the slots are fed through d + U by two jet layers on the band of  *)
(* the input scaled by kappa).                                               *)
(*                                                                           *)
(* The constants, each with its theorems (prefix BEAL_JETS_FLAG_OVERLAP):    *)
(*   beal_jets_flag_overlap_gets L X W c d P x                               *)
(*         the rules _GETS_MONO, _GETS_SUP, _GETS_BOT, _GETS_ALL,            *)
(*         _GETS_PULL, _GETS_COOL                                            *)
(*   beal_jets_flag_overlap_reduce_tuple k J n x                             *)
(*         the tuple of residues (the world is not an argument;              *)
(*         _REDUCE_TUPLE: it is a value in the tuples of residues); _BASAL,  *)
(*         _GETS_LOWER, _GETS_LISTEN, _GETS_FLAG, _BY_TAPS                   *)
(*   beal_jets_flag_overlap_sized ff b d U                                   *)
(*         a conjunction of two conditions (_SIZED_SHIFTS, _SIZED_FLAT);     *)
(*         _EVENTUALLY_SIZED, _BY_MARKER                                     *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_overlap_meet.ml and _overlap_descent.ml    *)
(* for the alphabet, the taps, the meet and lower;                           *)
(* Beal/beal_jet_bounds_gate.ml for beal_pc_world_supplies;                  *)
(* Beal/beal_jet_bounds_requests.ml for BEAL_JETS_READY_FEEDS).              *)
(* - The first section is generic: L:beal_series, X, Y:I->(idx)group         *)
(*   families of finite abelian groups, P, Q bounded probes on X at the      *)
(*   sector beal_cut_j c, G one on Y, x:beal_val.                            *)
(*   beal_jets_flag_overlap_gets takes the series and the family first (as   *)
(*   beal_pc_world_supplies); the probe shifted up by d and focused with     *)
(*   floor zero is beal_pc_probe_focus L (beal_cut_j c) X                    *)
(*   (beal_pc_probe_shift L (beal_cut_j c) X P (beal_cone_up d))             *)
(*   (beal_cut_i c) (vec 0). The relation is normalized (a focus is a        *)
(*   probe): it implies the world and the typing of the value. The mask of   *)
(*   BEAL_JETS_FLAG_OVERLAP_GETS_BOT is beal_pc_probe_mask L (beal_cut_i c)  *)
(*   X (beal_cut_j c) (vec 0) (beal_cone_up d), the probe of                 *)
(*   beal_pc_world_has_tap_mod.                                              *)
(* - beal_jets_flag_overlap_reduce_tuple, BEAL_JETS_FLAG_OVERLAP_BASAL,      *)
(*   _GETS_LOWER: generic field k:K ring; the index set is a finite set J    *)
(*   of idx, x:idx->I->beal_pc_samples->K is used on J only; the tuple of    *)
(*   residues is \i w. ixfun J (\j. beal_stap_mod_map k n (x j i w)),        *)
(*   literally the value in the two conditions (by marker, by taps) of       *)
(*   beal_sm_flag_overlap at J = beal_sm_overlap_coords s; its family is     *)
(*   \i. beal_ix_pi_group J (\j. ring_additive_group (beal_stap_mod_ring k   *)
(*   n)). The exact taps of the x j are beal_pc_world_has_tap_mod L k W c d  *)
(*   0 (x j).                                                                *)
(* - BEAL_JETS_FLAG_OVERLAP_GETS_LISTEN, _GETS_FLAG, _BY_TAPS are stated for *)
(*   an ARBITRARY series L (it is used at L = beal_sm_series Z), at the type *)
(*   complex; _GETS_LISTEN and _GETS_FLAG for an arbitrary modulus N of      *)
(*   beal_jets_flag_overlap_coord. The values of the taps are written        *)
(*   pointwise in the ring operations of k, exactly as in the condition by   *)
(*   taps of beal_sm_flag_overlap: the combination with the pair f of        *)
(*   integer coefficients is                                                 *)
(*   \i w. ring_add k (ring_mul k (ring_of_int k (FST f)) (x (ixinr (Ixn 0)) *)
(*   i w)) (ring_mul k (ring_of_int k (SND f)) (x (ixinr (Ixn 1)) i w)).     *)
(* - BEAL_JETS_FLAG_OVERLAP_BY_MARKER has the complex block and the model    *)
(*   block at the datum of the input (Beal/beal_jet_bounds_leaf.ml); the     *)
(*   slot of ta with the band of the input scaled by kappa is the pair       *)
(*   (ta,beal_band_scale (beal_spectral_input_band s) kappa).                *)
(* - beal_jets_flag_overlap_sized does not mention the prime;                *)
(*   BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_SIZED is for an arbitrary fold of a   *)
(*   band at a prime p.                                                      *)
(* - The profile laws: the proof of BEAL_JETS_FLAG_OVERLAP_BY_MARKER uses    *)
(*   them only through BEAL_JETS_READY_FEEDS of                              *)
(*   Beal/beal_jet_bounds_requests.ml, which loads                           *)
(*   Beal/beal_profile_existence.ml.                                         *)
(* - Typing: beal_pc_series L; beal_pc_b_probe for the probe variables;      *)
(*   beal_pc_groups X where no probe on X gives it                           *)
(*   (BEAL_JETS_FLAG_OVERLAP_GETS_BOT, _GETS_ALL, the domain X of            *)
(*   _GETS_PULL); FINITE for the index sets; additive maps typed at every i; *)
(*   number_field k and nonzero moduli.                                      *)
(* - BEAL_JETS_FLAG_OVERLAP_BASAL, _GETS_LOWER: beal_pc_world L W is a       *)
(*   hypothesis (the index set J may be empty, and the relation is           *)
(*   normalized). In _GETS_LISTEN, _GETS_FLAG, _BY_TAPS, _BY_MARKER the      *)
(*   exact tap y, resp. the nonempty set of coordinates, gives the world.    *)
(* Inputs: Beal/beal_jet_bounds_overlap_descent.ml                           *)
(* (beal_jets_flag_overlap_lower, BEAL_JETS_FLAG_OVERLAP_LOWER_MOD_O;        *)
(* through it the meet, the taps, listen, flag, cipher, the marker, want),   *)
(* Beal/beal_jet_bounds_requests.ml (beal_jets_strip_wants,                  *)
(* BEAL_JETS_READY_FEEDS; through it the bridge, the gates, and the profile  *)
(* laws).                                                                    *)
(* Lemmas of the proofs: BEAL_JB_EXTRACTION_PI_GROUPS,                       *)
(* BEAL_JB_EXTRACTION_MOD_MAP_CLAUSES. The proofs use the lemmas and tactics *)
(* BEAL_JB_OVERLAP_MEET_... of Beal/beal_jet_bounds_overlap_meet.ml.         *)
(* Arithmetic priority: real. The natural-number binders m, n, N, p are      *)
(* annotated.                                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_overlap_descent.ml";;
needs "Beal/beal_jet_bounds_requests.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Supply above the basal height.                                            *)
(* ------------------------------------------------------------------------- *)

(* The value has the probe shifted up by d, focused with floor zero          *)
let beal_jets_flag_overlap_gets = new_definition
 `beal_jets_flag_overlap_gets (L:beal_series) (X:I->(idx)group)
                              (W:beal_pc_world) (c:beal_cut) (d:real)
                              (P:beal_probe) (x:beal_val) <=>
    beal_pc_world_has W
      (beal_pc_probe_focus L (beal_cut_j c) X
         (beal_pc_probe_shift L (beal_cut_j c) X P (beal_cone_up d))
         (beal_cut_i c) (vec 0)) x`;;

let BEAL_JETS_FLAG_OVERLAP_GETS_MONO = prove
 (`!(L:beal_series) X W c d P Q x.
        beal_pc_series L /\
        beal_pc_b_probe L (beal_cut_j c) X P /\
        beal_pc_b_probe L (beal_cut_j c) X Q /\
        beal_jets_flag_overlap_gets L X W c d P x /\ beal_pc_probe_le Q P
        ==> beal_jets_flag_overlap_gets L X W c d Q x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_jets_flag_overlap_gets; beal_pc_world_has] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_RAW; BEAL_PC_PROBE_FOCUS_MONO; BEAL_CUT_LE; BEAL_PC_PROBE_SHIFT;
    BEAL_PC_PROBE_SHIFT_LE_SHIFT_IFF; beal_pc_probe_le]);;

let BEAL_JETS_FLAG_OVERLAP_GETS_SUP = prove
 (`!(L:beal_series) X W c d P Q x.
        beal_pc_series L /\
        beal_pc_b_probe L (beal_cut_j c) X P /\
        beal_pc_b_probe L (beal_cut_j c) X Q
        ==> (beal_jets_flag_overlap_gets L X W c d (beal_pc_probe_sup P Q) x <=>
             beal_jets_flag_overlap_gets L X W c d P x /\
             beal_jets_flag_overlap_gets L X W c d Q x)`,
  ASM_SMT_TAC[beal_jets_flag_overlap_gets; BEAL_PC_WORLD_HAS_SUP; BEAL_PC_B_PROBE_RAW;
    BEAL_PC_PROBE_SHIFT_SUP; BEAL_PC_PROBE_FOCUS_SUP; BEAL_CUT_LE; BEAL_PC_PROBE_SHIFT]);;

let BEAL_JETS_FLAG_OVERLAP_GETS_BOT = prove
 (`!(L:beal_series) X W c d x.
        beal_pc_series L /\ beal_pc_groups X
        ==> (beal_jets_flag_overlap_gets L X W c d
               (beal_pc_b_probe_bot L (beal_cut_j c) X) x <=>
             beal_pc_world_has W
               (beal_pc_probe_mask L (beal_cut_i c) X (beal_cut_j c)
                                   (vec 0) (beal_cone_up d)) x)`,
  ASM_SMT_TAC[beal_jets_flag_overlap_gets; beal_pc_b_probe_bot; beal_pc_probe_mask;
    BEAL_PC_PROBE_SHIFT_TAP; VECTOR_ADD_LID]);;

(* The rule for a finite sup (over a finite set ss of any type) *)
let BEAL_JETS_FLAG_OVERLAP_GETS_ALL = prove
 (`!(L:beal_series) X W c d (ss:J->bool) f x.
        beal_pc_series L /\ beal_pc_groups X /\ FINITE ss /\
        (!j. j IN ss ==> beal_pc_b_probe L (beal_cut_j c) X (f j)) /\
        beal_jets_flag_overlap_gets L X W c d
          (beal_pc_b_probe_bot L (beal_cut_j c) X) x /\
        (!j. j IN ss ==> beal_jets_flag_overlap_gets L X W c d (f j) x)
        ==> beal_jets_flag_overlap_gets L X W c d
              (beal_pc_b_probe_fsup L (beal_cut_j c) X ss f) x`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; BEAL_PC_B_PROBE_FSUP_EMPTY; BEAL_PC_B_PROBE_FSUP_INSERT;
    BEAL_JETS_FLAG_OVERLAP_GETS_SUP; BEAL_PC_B_PROBE_FSUP]);;

(* The rule for a pull (G on Y, f additive from X to Y, x a value in X) *)
let BEAL_JETS_FLAG_OVERLAP_GETS_PULL = prove
 (`!(L:beal_series) X Y W c d G f x.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L (beal_cut_j c) Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        &0 <= d /\
        beal_jets_flag_overlap_gets L X W c d
          (beal_pc_b_probe_bot L (beal_cut_j c) X) x
        ==> (beal_jets_flag_overlap_gets L X W c d
               (beal_pc_b_probe_pull L (beal_cut_j c) X Y G f) x <=>
             beal_jets_flag_overlap_gets L Y W c d G (\i w. f i (x i w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `beal_pc_b_probe_bot (L:beal_series) (beal_cut_j c) X` (concl th))) THEN
  ASM_SIMP_TAC[beal_jets_flag_overlap_gets; beal_pc_b_probe_bot; beal_pc_b_probe_pull;
    BEAL_PC_PROBE_SHIFT_TAP; BEAL_PC_PROBE_SHIFT_PULL; VECTOR_ADD_LID] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `beal_cut_j c`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `beal_pc_probe_shift (L:beal_series) (beal_cut_j c) Y G (beal_cone_up d)`;
    `f:I->idx->idx`; `(vec 0):real^2`; `beal_cone_up d`]
   BEAL_PC_PROBE_PULL_RAISE) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SHIFT; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_FOCUS_SUP; BEAL_CUT_LE; BEAL_PC_PROBE_PULL;
               BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SHIFT] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_PULL_FOCUS; BEAL_CUT_LE; BEAL_PC_PROBE_SHIFT; BEAL_PC_WORLD_HAS_SUP;
    BEAL_PC_WORLD_HAS_PULL; BEAL_PC_PROBE_FOCUS; BEAL_PC_PROBE_TAP_LE_MASK; beal_pc_probe_mask;
    beal_pc_probe_le; beal_pc_world_has; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO]);;

let BEAL_JETS_FLAG_OVERLAP_GETS_COOL = prove
 (`!(L:beal_series) X W c d P x.
        beal_pc_series L /\ beal_pc_b_probe L (beal_cut_j c) X P /\
        &0 <= d /\
        beal_jets_flag_overlap_gets L X W c d
          (beal_pc_b_probe_bot L (beal_cut_j c) X) x /\
        beal_pc_world_supplies L X W c P x
        ==> beal_jets_flag_overlap_gets L X W c d
              (beal_pc_b_probe_cool L (beal_cut_j c) X P d) x`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_GROUPS; beal_jets_flag_overlap_gets;
    beal_pc_world_supplies; beal_pc_b_probe_bot; BEAL_PC_B_PROBE_SHIFT_COOL;
    BEAL_PC_PROBE_SHIFT_TAP; VECTOR_ADD_LID; BEAL_PC_PROBE_FOCUS_SUP; BEAL_CUT_LE;
    BEAL_PC_PROBE_TAP; BEAL_PC_WORLD_HAS_SUP]);;

(* The tuple of the residues modulo n of a tuple of global values (over a    *)
(* finite set J of codes)                                                    *)
let beal_jets_flag_overlap_reduce_tuple = new_definition
 `beal_jets_flag_overlap_reduce_tuple
    (k:K ring) (J:idx->bool) (n:num)
    (x:idx->I->(A,I)beal_pc_samples->K) =
    \i w. ixfun J (\j. beal_stap_mod_map k n (x j i w))`;;

(* It is a value in the tuples of residues *)
let BEAL_JETS_FLAG_OVERLAP_REDUCE_TUPLE = prove
 (`!(k:K ring) J (n:num) (x:idx->I->(A,I)beal_pc_samples->K).
        number_field k /\ FINITE J /\ ~(n = 0) /\
        (!j i w. j IN J ==> x j i w IN ring_carrier (ring_of_integers k))
        ==> beal_pc_val
              (\i. group_carrier
                     (beal_ix_pi_group J
                        (\j. ring_additive_group (beal_stap_mod_ring k n))))
              (beal_jets_flag_overlap_reduce_tuple k J n x)`,
  ASM_SMT_TAC[beal_pc_val; beal_jets_flag_overlap_reduce_tuple; BEAL_IX_PI_GROUP;
    TR_BASIC_IXFUN_IN_IXPI; RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN]);;

(* the tuples of residues over a finite set of codes: a family of finite     *)
(* abelian groups                                                            *)
let BEAL_JB_EXTRACTION_PI_GROUPS = prove
 (`!(k:K ring) J (n:num).
        number_field k /\ FINITE J /\ ~(n = 0)
        ==> beal_pc_groups
              (\i:I. beal_ix_pi_group J
                       (\j. ring_additive_group (beal_stap_mod_ring k n)))`,
  ASM_SMT_TAC[beal_pc_groups; BEAL_IX_PI_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
    TR_BASIC_FINITE_IXPI; RING_ADDITIVE_GROUP; BEAL_STAP_MOD_RING_FINITE]);;

(* the reduction modulo n respects the ring operations of k on the integers  *)
let BEAL_JB_EXTRACTION_MOD_MAP_CLAUSES = prove
 (`!(k:K ring) (n:num).
        number_field k /\ ~(n = 0)
        ==> (!a b. a IN ring_carrier (ring_of_integers k) /\
                   b IN ring_carrier (ring_of_integers k)
                   ==> ring_add k a b IN ring_carrier (ring_of_integers k) /\
                       ring_mul k a b IN ring_carrier (ring_of_integers k) /\
                       ring_sub k a b IN ring_carrier (ring_of_integers k) /\
                       beal_stap_mod_map k n (ring_add k a b) =
                       ring_add (beal_stap_mod_ring k n)
                         (beal_stap_mod_map k n a) (beal_stap_mod_map k n b) /\
                       beal_stap_mod_map k n (ring_mul k a b) =
                       ring_mul (beal_stap_mod_ring k n)
                         (beal_stap_mod_map k n a) (beal_stap_mod_map k n b) /\
                       beal_stap_mod_map k n (ring_sub k a b) =
                       ring_sub (beal_stap_mod_ring k n)
                         (beal_stap_mod_map k n a) (beal_stap_mod_map k n b)) /\
            (!c. ring_of_int k c IN ring_carrier (ring_of_integers k) /\
                 beal_stap_mod_map k n (ring_of_int k c) =
                 ring_of_int (beal_stap_mod_ring k n) c)`,
  ASM_SMT_TAC[BEAL_STAP_MOD_MAP; RING_HOMOMORPHISM_RING_OF_INT; ring_homomorphism; RING_OF_INT;
    RING_ADD; RING_MUL; ring_sub; RING_NEG; ring_of_integers; RING_OF_INT_SUBRING_GENERATED;
    SUBRING_GENERATED]);;

let BEAL_JETS_FLAG_OVERLAP_BASAL = prove
 (`!(L:beal_series) (k:K ring) J W c d x (n:num).
        beal_pc_series L /\ number_field k /\ FINITE J /\ ~(n = 0) /\
        beal_pc_world L W /\
        (!j. j IN J ==> beal_pc_world_has_tap_mod L k W c d 0 (x j))
        ==> beal_jets_flag_overlap_gets L
              (\i. beal_ix_pi_group J
                    (\j. ring_additive_group (beal_stap_mod_ring k n)))
              W c d
              (beal_pc_b_probe_bot L (beal_cut_j c)
                 (\i. beal_ix_pi_group J
                    (\j. ring_additive_group (beal_stap_mod_ring k n))))
              (beal_jets_flag_overlap_reduce_tuple k J n x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_GETS_BOT; BEAL_JB_EXTRACTION_PI_GROUPS] THEN
  SUBGOAL_THEN
   `!j i w. j IN J
            ==> (x:idx->I->(A,I)beal_pc_samples->K) j i w IN
                ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_world_has_tap_mod];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[] (BETA_RULE(ISPECL
   [`L:beal_series`; `W:(A,I)beal_pc_world`; `beal_cut_i c`; `beal_cut_j c`;
    `J:idx->bool`;
    `\(j:idx) (i:I). ring_additive_group (beal_stap_mod_ring (k:K ring) n)`;
    `(vec 0):real^2`; `beal_cone_up d`;
    `beal_jets_flag_overlap_reduce_tuple (k:K ring) J n
       (x:idx->I->(A,I)beal_pc_samples->K)`]
   BEAL_PC_WORLD_HAS_MASK_PI))) THEN
  ASM_REWRITE_TAC[BEAL_CUT_LE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[beal_pc_groups; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
       BEAL_STAP_MOD_RING_FINITE];
      MP_TAC(SPEC_ALL BEAL_JETS_FLAG_OVERLAP_REDUCE_TUPLE) THEN
      ASM_SIMP_TAC[BEAL_IX_PI_GROUP_COMPONENTS]];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_jets_flag_overlap_reduce_tuple; TR_BASIC_IXAPP_IXFUN] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `W:(A,I)beal_pc_world`; `c:beal_cut`;
    `d:real`; `(x:idx->I->(A,I)beal_pc_samples->K) j`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) n)`;
    `\i:I. beal_stap_mod_map (k:K ring) n`]
   BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; BEAL_STAP_MOD_MAP_ADDITIVE;
               beal_pc_groups; RING_ADDITIVE_GROUP;
               ABELIAN_RING_ADDITIVE_GROUP; BEAL_STAP_MOD_RING_FINITE]);;

(* Lowering the modulus (P on the tuples modulo m, m dividing n) *)
let BEAL_JETS_FLAG_OVERLAP_GETS_LOWER = prove
 (`!(L:beal_series) (k:K ring) J W c d x (m:num) (n:num) P.
        beal_pc_series L /\ number_field k /\ FINITE J /\
        ~(m = 0) /\ ~(n = 0) /\
        beal_pc_world L W /\
        beal_pc_b_probe L (beal_cut_j c)
          (\i. beal_ix_pi_group J
                    (\j. ring_additive_group (beal_stap_mod_ring k m))) P /\
        &0 <= d /\
        (!j. j IN J ==> beal_pc_world_has_tap_mod L k W c d 0 (x j)) /\
        m divides n
        ==> (beal_jets_flag_overlap_gets L
               (\i. beal_ix_pi_group J
                    (\j. ring_additive_group (beal_stap_mod_ring k n)))
               W c d
               (beal_pc_b_probe_pull L (beal_cut_j c)
                  (\i. beal_ix_pi_group J
                    (\j. ring_additive_group (beal_stap_mod_ring k n)))
                  (\i. beal_ix_pi_group J
                    (\j. ring_additive_group (beal_stap_mod_ring k m)))
                  P (beal_jets_flag_overlap_lower k J m n))
               (beal_jets_flag_overlap_reduce_tuple k J n x) <=>
             beal_jets_flag_overlap_gets L
               (\i. beal_ix_pi_group J
                    (\j. ring_additive_group (beal_stap_mod_ring k m)))
               W c d P
               (beal_jets_flag_overlap_reduce_tuple k J m x))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_GETS_PULL; BEAL_JB_EXTRACTION_PI_GROUPS;
    BEAL_JETS_FLAG_OVERLAP_LOWER; BEAL_JETS_FLAG_OVERLAP_BASAL] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; beal_jets_flag_overlap_reduce_tuple] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `w:(A,I)beal_pc_samples`] THEN
  MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_LOWER_MOD_O THEN
  ASM_SMT_TAC[beal_pc_world_has_tap_mod]);;

(* ------------------------------------------------------------------------- *)
(* Taps.                                                                     *)
(* ------------------------------------------------------------------------- *)

(* Getting beal_jets_flag_overlap_listen (any series, any modulus N) *)
let BEAL_JETS_FLAG_OVERLAP_GETS_LISTEN = prove
 (`!(L:beal_series) k s (N:num) W c d x t f y.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\ &0 <= d /\
        (!j. j IN beal_sm_overlap_coords s
             ==> beal_pc_world_has_tap_mod L k W c d 0 (x j)) /\
        &0 <= t /\
        group_homomorphism
          (beal_jets_flag_overlap_coord k s N,
           ring_additive_group (beal_stap_mod_ring k N)) f /\
        beal_pc_world_has_tap_mod L k W c (d + t) 0 y /\
        (!i w. f (beal_jets_flag_overlap_reduce_tuple k (beal_sm_overlap_coords s) N x i w) =
               beal_stap_mod_map k N (y i w))
        ==> beal_jets_flag_overlap_gets L
              (\i. beal_jets_flag_overlap_coord k s N) W c d
              (beal_jets_flag_overlap_listen L k s N (beal_cut_j c) t f)
              (beal_jets_flag_overlap_reduce_tuple k (beal_sm_overlap_coords s) N x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_WORLD) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_jets_flag_overlap_coord]) THEN
  ASM_SIMP_TAC[beal_jets_flag_overlap_listen; beal_jets_flag_overlap_coord;
    BEAL_JETS_FLAG_OVERLAP_GETS_PULL; BEAL_JB_EXTRACTION_PI_GROUPS;
    BEAL_SM_OVERLAP_COORDS_FINITE; BEAL_PC_B_PROBE_TAP; BEAL_JETS_FLAG_OVERLAP_BASAL;
    BEAL_STAP_MOD_RING_GROUPS] THEN
  REWRITE_TAC[beal_jets_flag_overlap_gets] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW_TAP; BEAL_PC_PROBE_SHIFT_TAP; BEAL_STAP_MOD_RING_GROUPS] THEN
  REWRITE_TAC[GSYM BEAL_CONE_UP_ADD; GSYM beal_pc_probe_mask] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:complex ring`; `W:(A,I)beal_pc_world`; `c:beal_cut`;
    `d + t:real`; `y:I->(A,I)beal_pc_samples->complex`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:complex ring) N)`;
    `\i:I. beal_stap_mod_map (k:complex ring) N`]
   BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; BEAL_STAP_MOD_MAP_ADDITIVE; BEAL_STAP_MOD_RING_GROUPS;
    REAL_ADD_SYM]);;

(* Getting it at a flag form (an arbitrary series, any modulus N) *)
let BEAL_JETS_FLAG_OVERLAP_GETS_FLAG = prove
 (`!(L:beal_series) k s (N:num) W c d x t f.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\ &0 <= d /\
        (!j. j IN beal_sm_overlap_coords s
             ==> beal_pc_world_has_tap_mod L k W c d 0 (x j)) /\
        &0 <= t /\
        beal_pc_world_has_tap_mod L k W c (d + t) 0
          (\i w. ring_add k
                   (ring_mul k (ring_of_int k (FST f))
                               (x (ixinr (Ixn 0)) i w))
                   (ring_mul k (ring_of_int k (SND f))
                               (x (ixinr (Ixn 1)) i w)))
        ==> beal_jets_flag_overlap_gets L
              (\i. beal_jets_flag_overlap_coord k s N) W c d
              (beal_jets_flag_overlap_listen L k s N (beal_cut_j c) t
                 (beal_jets_flag_overlap_flag k s N f))
              (beal_jets_flag_overlap_reduce_tuple k (beal_sm_overlap_coords s) N x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_GETS_LISTEN THEN
  EXISTS_TAC
   `\(i:I) (w:(A,I)beal_pc_samples).
        ring_add (k:complex ring)
          (ring_mul k (ring_of_int k (FST (f:int#int)))
                      (x (ixinr (Ixn 0)) i w))
          (ring_mul k (ring_of_int k (SND f)) (x (ixinr (Ixn 1)) i w))` THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_FLAG] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_jets_flag_overlap_flag;
              beal_jets_flag_overlap_reduce_tuple] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; BEAL_SM_OVERLAP_COORDS_FINITE;
    BEAL_JB_OVERLAP_MEET_COORDS_MEM; beal_pc_world_has_tap_mod;
    BEAL_JB_EXTRACTION_MOD_MAP_CLAUSES]);;

(* The overlap meet by taps (an arbitrary series) *)
let BEAL_JETS_FLAG_OVERLAP_BY_TAPS = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt ff W c d A U x.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        &0 <= d /\ &0 <= U /\
        beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= A /\
        (!j. j IN beal_sm_overlap_coords s
             ==> beal_pc_world_has_tap_mod L k W c d 0 (x j)) /\
        (!r. r IN beal_spectral_input_rows s
             ==> beal_pc_world_has_tap_mod L k W c (d + U) 0
                   (\i w. ring_sub k (x (ixinl r) i w)
                            (ring_add k
                               (ring_mul k
                                  (FST (beal_spectral_input_l_ix s r))
                                  (x (ixinr (Ixn 0)) i w))
                               (ring_mul k
                                  (SND (beal_spectral_input_l_ix s r))
                                  (x (ixinr (Ixn 1)) i w))))) /\
        beal_pc_world_has_tap_mod L k W c
          (d + (A + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2))
          0
          (\i w. ring_add k
                   (ring_mul k
                      (ring_of_int k
                         (FST (beal_spectral_flag_alpha
                                 (beal_spectral_input_flag s v))))
                      (x (ixinr (Ixn 0)) i w))
                   (ring_mul k
                      (ring_of_int k
                         (SND (beal_spectral_flag_alpha
                                 (beal_spectral_input_flag s v))))
                      (x (ixinr (Ixn 1)) i w))) /\
        beal_pc_world_has_tap_mod L k W c
          (d + (A - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2))
          0
          (\i w. ring_add k
                   (ring_mul k
                      (ring_of_int k
                         (FST (beal_spectral_flag_beta
                                 (beal_spectral_input_flag s v))))
                      (x (ixinr (Ixn 0)) i w))
                   (ring_mul k
                      (ring_of_int k
                         (SND (beal_spectral_flag_beta
                                 (beal_spectral_input_flag s v))))
                      (x (ixinr (Ixn 1)) i w)))
        ==> beal_jets_flag_overlap_gets L
              (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              W c d
              (beal_jets_flag_overlap_meet L k s v P b tt ff (beal_cut_j c)
                 A U)
              (beal_jets_flag_overlap_reduce_tuple k (beal_sm_overlap_coords s)
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b) x)`,
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "hx" o check (fun th ->
    is_forall(concl th) && free_in `beal_sm_overlap_coords s` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "hc" o check (fun th ->
    is_forall(concl th) && free_in `beal_spectral_input_rows s` (concl th))) THEN
  ABBREV_TAC
   `N = tr_arith_fin_place_res_prime (k:complex ring) v EXP
        beal_jets_budget_n b` THEN
  MP_TAC(INST [`beal_cut_j c`,`si:beal_sector`]
    (SPEC_ALL BEAL_JETS_FLAG_OVERLAP_MEET)) THEN
  MP_TAC(INST [`beal_cut_j c`,`si:beal_sector`]
    (SPEC_ALL BEAL_JETS_FLAG_OVERLAP_MARKER)) THEN
  MP_TAC(INST [`beal_cut_j c`,`si:beal_sector`]
    (SPEC_ALL BEAL_JETS_FLAG_OVERLAP_TAPS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "tp") THEN DISCH_THEN(LABEL_TAC "mk") THEN
  DISCH_THEN(LABEL_TAC "mt") THEN
  SUBGOAL_THEN
   `beal_pc_world (L:beal_series) W /\
    (!j i w. j IN beal_sm_overlap_coords s
             ==> (x:idx->I->(A,I)beal_pc_samples->complex) j i w IN
                 ring_carrier (ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_world_has_tap_mod];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_GETS_MONO THEN
  EXISTS_TAC
   `beal_jets_flag_overlap_taps (L:beal_series) k s v N (beal_cut_j c) A U` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[beal_jets_flag_overlap_meet] THEN
    ASM_SMT_TAC[BEAL_PC_PROBE_INF_LE_RIGHT; BEAL_PC_B_PROBE_RAW]] THEN
  MP_TAC(GEN `r:idx` (SPEC_ALL BEAL_JETS_FLAG_OVERLAP_CIPHER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ci") THEN
  SUBGOAL_THEN
   `!r. r IN beal_spectral_input_rows s
        ==> beal_pc_b_probe (L:beal_series) (beal_cut_j c)
              (\i. beal_jets_flag_overlap_coord k s N)
              (beal_jets_flag_overlap_listen L k s N (beal_cut_j c) U
                 (beal_jets_flag_overlap_cipher k s N r))`
  (LABEL_TAC "lc") THENL
   [ASM_SMT_TAC[BEAL_JETS_FLAG_OVERLAP_LISTEN];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JB_OVERLAP_MEET_ALPHA_BETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_jets_flag_overlap_taps; BEAL_JETS_FLAG_OVERLAP_GETS_SUP; BEAL_PC_B_PROBE_SUP;
    BEAL_PC_B_PROBE_FSUP; BEAL_JETS_FLAG_OVERLAP_COORD; BEAL_SPECTRAL_INPUT_ROWS_FINITE;
    BEAL_JETS_FLAG_OVERLAP_LISTEN] THEN
  MP_TAC(INST [`N:num`,`n:num`] (SPEC_ALL (ISPECL
   [`L:beal_series`; `k:complex ring`; `beal_sm_overlap_coords s`]
   BEAL_JETS_FLAG_OVERLAP_BASAL))) THEN
  ASM_REWRITE_TAC[BEAL_SM_OVERLAP_COORDS_FINITE;
                  GSYM beal_jets_flag_overlap_coord] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [(* the ciphers of the rows *)
    MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_GETS_ALL THEN
      ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD;
                   BEAL_SPECTRAL_INPUT_ROWS_FINITE] THEN
      X_GEN_TAC `r:idx` THEN DISCH_TAC THEN
      MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_GETS_LISTEN THEN
      EXISTS_TAC
       `\(i:I) (w:(A,I)beal_pc_samples).
            ring_sub (k:complex ring) (x (ixinl r) i w)
              (ring_add k
                 (ring_mul k (FST (beal_spectral_input_l_ix s r))
                             (x (ixinr (Ixn 0)) i w))
                 (ring_mul k (SND (beal_spectral_input_l_ix s r))
                             (x (ixinr (Ixn 1)) i w)))` THEN
      ASM_SMT_TAC[beal_jets_flag_overlap_cipher; beal_jets_flag_overlap_reduce_tuple;
        TR_BASIC_IXAPP_IXFUN; BEAL_SM_OVERLAP_COORDS_FINITE; BEAL_JB_OVERLAP_MEET_COORDS_MEM;
        BEAL_SPECTRAL_INPUT_L_IX_INT; BEAL_JB_EXTRACTION_MOD_MAP_CLAUSES];
    (* the flag form alpha *)
    REWRITE_TAC[beal_jets_flag_overlap_alpha] THEN
      MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_GETS_FLAG THEN
      ASM_SMT_TAC[BEAL_SPECTRAL_FLAG_W_NONNEG];
    (* the flag form beta *)
    REWRITE_TAC[beal_jets_flag_overlap_beta] THEN
      MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_GETS_FLAG THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Markers.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* The size conditions: shifts, flat *)
let beal_jets_flag_overlap_sized = new_definition
 `beal_jets_flag_overlap_sized (ff:beal_fold) (b:beal_budget) (d:real)
                               (U:real) <=>
    (!D (m:num).
        D IN beal_jets_fold_parts ff /\ m IN beal_jets_fold_shifts ff D
        ==> m <= beal_jets_budget_shifts b) /\
    (!D. D IN beal_jets_fold_parts ff
         ==> beal_jets_strip_flat (beal_jets_strip_rect b D (d + U)) D
                                  (d + U))`;;

let BEAL_JETS_FLAG_OVERLAP_SIZED_SHIFTS = prove
 (`!ff b d U.
        beal_jets_flag_overlap_sized ff b d U
        ==> (!D (m:num).
                D IN beal_jets_fold_parts ff /\
                m IN beal_jets_fold_shifts ff D
                ==> m <= beal_jets_budget_shifts b)`,
  ASM_SMT_TAC[beal_jets_flag_overlap_sized]);;

let BEAL_JETS_FLAG_OVERLAP_SIZED_FLAT = prove
 (`!ff b d U.
        beal_jets_flag_overlap_sized ff b d U
        ==> (!D. D IN beal_jets_fold_parts ff
                 ==> beal_jets_strip_flat (beal_jets_strip_rect b D (d + U))
                                          D (d + U))`,
  ASM_SMT_TAC[beal_jets_flag_overlap_sized]);;

let BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_SIZED_LEMMA_1 = prove
 (`!(net:(X)net) (q:Y->X->bool) s.
        FINITE s /\ (!a. a IN s ==> eventually (q a) net)
        ==> eventually (\x. !a. a IN s ==> q a x) net`,
  MATCH_ACCEPT_TAC BEAL_PCI_EVENTUALLY_FORALL);;

(* The size conditions hold eventually (bi is the band) *)
let BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_SIZED = prove
 (`!(p:num) bi ff d U.
        prime p /\ beal_jets_fold p bi ff /\ &0 <= d /\ &0 <= U
        ==> eventually (\b. beal_jets_flag_overlap_sized ff b d U)
                       (beal_jets_ample p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  REWRITE_TAC[beal_jets_flag_overlap_sized; EVENTUALLY_AND; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_SIZED_LEMMA_1 THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `D:beal_band` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_SIZED_LEMMA_1; BEAL_JETS_AMPLE_SHIFTS];
    MATCH_MP_TAC BEAL_JETS_AMPLE_RECT THEN ASM_REAL_ARITH_TAC]);;

(* The overlap meet by marker *)
let BEAL_JETS_FLAG_OVERLAP_BY_MARKER = prove
 (`!k emb s v kappa
    (Z:beal_sm_cx)
    (P:beal_prism_cx)
    b tt ff W c d A U x.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_sm_scaled_model k v kappa Z /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_ready k v (\x. x) kappa Z b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        &0 <= d /\ &0 <= U /\
        beal_jets_flag_overlap_sized ff b d U /\
        (!j. j IN beal_sm_overlap_coords s
             ==> beal_pc_world_has_tap_mod (beal_sm_series Z) k W c d 0
                                           (x j)) /\
        (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
              ==> beal_sm_feeds k Z W c
                    (ta,beal_band_scale (beal_spectral_input_band s) kappa)
                    (d + U)
                    (x (ixinl (beal_spectral_input_slot_ix s ta))))
        ==> beal_jets_flag_overlap_gets (beal_sm_series Z)
              (\z. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              W c d
              (beal_jets_flag_overlap_meet (beal_sm_series Z) k s v P b tt ff
                 (beal_cut_j c) A U)
              (beal_jets_flag_overlap_reduce_tuple k (beal_sm_overlap_coords s)
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b) x)`,
  let embtm = `emb:(complex->bool)->complex->real` in
  (* the arguments L k p av P b tt of the frame among the assumptions *)
  let frame_then (ttac:term list -> tactic) : tactic =
    FIRST_ASSUM(fun th ->
      let h,args = strip_comb(concl th) in
      if is_const h && fst(dest_const h) = "beal_jets_frame" then ttac args
      else failwith "frame_then") in
  (* the typing of the finite sups of the probes want *)
  let typ_tac : tactic =
    REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN
           ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN
           REPEAT STRIP_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = "N")) THEN
    MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_WANT THEN
    EXISTS_TAC embtm THEN ASM_REWRITE_TAC[] in
  let all_tac v : tactic =
    MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_GETS_ALL THEN
    ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN typ_tac;
      X_GEN_TAC v THEN DISCH_TAC] in
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_jets_ready]) THEN
  FIRST_X_ASSUM(LABEL_TAC "hx" o check (fun th ->
    is_forall(concl th) && free_in `beal_sm_overlap_coords s` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "hf" o check (fun th ->
    is_forall(concl th) && free_in `beal_spectral_input_slot_ix s` (concl th))) THEN
  ABBREV_TAC
   `N = tr_arith_fin_place_res_prime (k:complex ring) v EXP
        beal_jets_budget_n b` THEN
  MAP_EVERY (fun th -> MP_TAC(INST [`beal_cut_j c`,`si:beal_sector`]
     (SPEC_ALL (ISPEC `beal_sm_series (Z:beal_sm_cx)` th))))
   [BEAL_JETS_FLAG_OVERLAP_MEET; BEAL_JETS_FLAG_OVERLAP_MARKER;
    BEAL_JETS_FLAG_OVERLAP_TAPS] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "tp") THEN DISCH_THEN(LABEL_TAC "mk") THEN
  DISCH_THEN(LABEL_TAC "mt") THEN
  USE_THEN "hx" (ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_WORLD o
    REWRITE_RULE[BEAL_JB_OVERLAP_MEET_COORDS_MEM] o SPEC `ixinr (Ixn 0)`) THEN
  MP_TAC(INST [`N:num`,`n:num`] (SPEC_ALL (ISPECL [`beal_sm_series (Z:beal_sm_cx)`;
    `k:complex ring`; `beal_sm_overlap_coords s`]
   BEAL_JETS_FLAG_OVERLAP_BASAL))) THEN
  ASM_REWRITE_TAC[BEAL_SM_OVERLAP_COORDS_FINITE;
                  GSYM beal_jets_flag_overlap_coord] THEN
  DISCH_THEN(LABEL_TAC "h0") THEN
  MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_GETS_MONO THEN
  USE_THEN "mk" (fun th -> EXISTS_TAC(rand(concl th))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[beal_jets_flag_overlap_meet] THEN
    ASM_SMT_TAC[BEAL_PC_PROBE_INF_LE_LEFT; BEAL_PC_B_PROBE_RAW]] THEN
  ASM_REWRITE_TAC[beal_jets_flag_overlap_marker] THEN
  all_tac `D:beal_band` THEN all_tac `m:num` THEN
  all_tac `ta:complex->complex` THEN
  frame_then (fun fa ->
    MP_TAC(ISPECL
     [el 0 fa; el 1 fa; embtm; `s:beal_input`; `v:complex->bool`; el 4 fa;
      el 5 fa; el 6 fa; `beal_cut_j c`; `U:real`; `D:beal_band`; `m:num`;
      `ta:complex->complex`] BEAL_JB_OVERLAP_MEET_WANT_PARTS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ju") (CONJUNCTS_THEN2 (LABEL_TAC "le")
      (K ALL_TAC))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_GROUPS) THEN
  ASM_REWRITE_TAC[beal_jets_flag_overlap_want] THEN
  W(fun (asl,w) ->
     let ga = snd(strip_comb w) in
     let pa = snd(strip_comb(el 5 ga)) in
     MP_TAC(ISPECL
      [el 0 ga; el 1 ga; el 3 pa; el 2 ga; el 3 ga; el 4 ga; el 4 pa;
       el 5 pa; el 6 ga] BEAL_JETS_FLAG_OVERLAP_GETS_PULL)) THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(fun (asl,w) -> frame_then (fun fa ->
     let xv = find_term (fun t -> is_var t && fst(dest_var t) = "x" &&
                                  can dest_fun_ty (type_of t)) w in
     let y = mk_comb(xv,`ixinl (beal_spectral_input_slot_ix s ta)`) in
     let rhs = list_mk_icomb "beal_jets_frame_push"
                [el 1 fa; el 2 fa; el 5 fa; el 6 fa; y] in
     SUBGOAL_THEN (mk_eq(rand w,rhs)) SUBST1_TAC)) THENL
   [ASM_SIMP_TAC[beal_jets_flag_overlap_lit; beal_jets_flag_overlap_entry;
      beal_jets_flag_overlap_reduce_tuple; beal_jets_frame_push; beal_jets_frame_global;
      TR_BASIC_IXAPP_IXFUN; BEAL_SM_OVERLAP_COORDS_FINITE; BEAL_JB_OVERLAP_MEET_COORDS_MEM];
    ALL_TAC] THEN
  USE_THEN "hx" (MP_TAC o SPEC `ixinl (beal_spectral_input_slot_ix s ta)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_JB_OVERLAP_MEET_COORDS_MEM];
    DISCH_THEN(LABEL_TAC "hy")] THEN
  W(fun (asl,w) ->
     let hd,ga = strip_comb w in
     let bot = list_mk_icomb "beal_pc_b_probe_bot"
                [el 0 ga; `beal_cut_j c`; el 1 ga] in
     SUBGOAL_THEN
      (list_mk_comb(hd,[el 0 ga; el 1 ga; el 2 ga; el 3 ga; el 4 ga; bot;
                        el 6 ga]))
      (LABEL_TAC "g0") THENL
      [ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_GETS_BOT; beal_jets_frame_push] THEN
       frame_then (fun fa ->
         let y = rand(el 6 ga) in
         let gl = list_mk_icomb "beal_jets_frame_global"
                   [el 1 fa; el 2 fa; el 5 fa; el 6 fa] in
         MP_TAC(ISPECL
          [el 0 ga; el 1 fa; el 2 ga; el 3 ga; el 4 ga; y; el 1 ga; gl]
          BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT)) THEN
       ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
         BEAL_JETS_FRAME_GLOBAL];
       ALL_TAC]) THEN
  SUBGOAL_THEN `beal_jets_strip b (beal_jets_strip_rect b D (d + U))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_STRIP_RECT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_strip_flat (beal_jets_strip_rect b D (d + U)) D (d + U) /\
    m <= beal_jets_budget_shifts b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FLAG_OVERLAP_SIZED_FLAT; BEAL_JETS_FLAG_OVERLAP_SIZED_SHIFTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < &(tr_arith_fin_place_res_prime (k:complex ring) v) pow m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_strip_wants (beal_jets_strip_rect b D (d + U))
      (beal_jets_freq (k:complex ring) v kappa m)
      (beal_band_scale (beal_spectral_input_band s) kappa) (d + U)`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_jets_strip_wants] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_JETS_STRIP_FLAT_CEIL];
      X_GEN_TAC `r:real` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      MP_TAC(SPECL
       [`b:beal_budget`; `beal_jets_strip_rect b D (d + U)`; `D:beal_band`;
        `d + U:real`] BEAL_JETS_STRIP_FLAT_ON_BAND) THEN
      ASM_REWRITE_TAC[beal_jets_strip_on] THEN
      DISCH_THEN(fun th -> DISCH_TAC THEN MATCH_MP_TAC th) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_SIMP_TAC[CONTRAPOS_THM; beal_jets_freq; GSYM REAL_MUL_ASSOC;
        BEAL_BAND_MUL_MEM_SCALE] THEN DISCH_TAC THEN
      MP_TAC(SPECL
       [`tr_arith_fin_place_res_prime (k:complex ring) v`;
        `beal_spectral_input_band s`; `ff:beal_fold`; `D:beal_band`; `m:num`]
       BEAL_JETS_FOLD_TILE_LE) THEN
      ASM_REWRITE_TAC[beal_band_le; SUBSET; beal_jets_tile;
                      beal_jets_factor] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[BEAL_BAND_MUL_MEM_SCALE]];
    ALL_TAC] THEN
  frame_then (fun fa -> W(fun (asl,w) ->
    let ga = snd(strip_comb w) in
    MP_TAC(ISPECL
     [el 1 fa; `v:complex->bool`; `\x:complex. x`;
      `(emb:(complex->bool)->complex->real) v`; `kappa:real`; `Z:beal_sm_cx`;
      el 4 fa; el 5 fa; el 6 fa; el 2 ga; `m:num`; el 3 ga;
      `(ta:complex->complex,
        beal_band_scale (beal_spectral_input_band s) kappa)`;
      `beal_jets_strip_rect b D (d + U)`; `d + U:real`; rand(el 6 ga)]
     BEAL_JETS_READY_FEEDS))) THEN
  ASM_SIMP_TAC[beal_packet_slot_band; beal_packet_slot_sigma; GSYM beal_jets_branch] THEN
  DISCH_THEN(LABEL_TAC "sup") THEN
  USE_THEN "sup" (fun sup ->
    let sa = snd(strip_comb(concl sup)) in
    SUBGOAL_THEN
     (list_mk_icomb "beal_pc_b_probe"
        [el 0 sa; `beal_cut_j c`; el 1 sa; el 4 sa])
     (LABEL_TAC "jg") THENL
     [ASM_SIMP_TAC[BEAL_JETS_FRAME_JET];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [el 0 sa; el 1 sa; el 2 sa; el 3 sa; `d:real`; el 4 sa; el 5 sa]
     BEAL_JETS_FLAG_OVERLAP_GETS_COOL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gc") THEN
  MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_GETS_MONO THEN
  USE_THEN "gc" (fun gc -> EXISTS_TAC(el 5 (snd(strip_comb(concl gc))))) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_COOL] THEN
  USE_THEN "jg" (fun jg ->
    let ja = snd(strip_comb(rand(concl jg))) in
    MP_TAC(ISPECL
     [el 0 ja; el 1 ja; `tr_arith_fin_place_res_prime (k:complex ring) v`;
      `(emb:(complex->bool)->complex->real) v`; el 2 ja; el 3 ja; el 4 ja;
      el 5 ja; el 6 ja; el 7 ja; el 8 ja; `d:real`]
     BEAL_JETS_FRAME_JET_COOL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC BEAL_JETS_FRAME_JET_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_arith_fin_place_res_prime (k:complex ring) v`;
    `(emb:(complex->bool)->complex->real) v`] THEN
  ASM_SIMP_TAC[BEAL_JETS_STRIP_COOL] THEN
  MP_TAC(SPECL
   [`tr_arith_fin_place_res_prime (k:complex ring) v`; `b:beal_budget`;
    `beal_jets_strip_rect b D U`; `D:beal_band`; `U:real`]
   BEAL_JETS_STRIP_LE_RECT) THEN
  ASM_REWRITE_TAC[BEAL_JETS_STRIP_LE_REFL; beal_jets_strip_on;
                  beal_jets_strip_ceil] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_LE_OF_POS THEN EXISTS_TAC `b:beal_budget` THEN
  ASM_SIMP_TAC[BEAL_JETS_STRIP_COOL; BEAL_JETS_STRIP_COOL_APPLY] THEN
  ASM_SMT_TAC[BEAL_JETS_STRIP_FLAT_OF_MEM]);;

type_invention_error := false;;
