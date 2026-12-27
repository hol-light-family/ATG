(* ========================================================================= *)
(* The marker of a frame at a fold of the band of an input. For every folded *)
(* piece D, every shift m of D and every automorphism ta, the jet of depth j *)
(* at the branch of (m,ta) with the profile g D is read on the row of the    *)
(* slot of ta; the marker is the sup of these readings on the tuples of      *)
(* literal residues indexed by the rows. Regrouped by rows it is a sup of    *)
(* batches (joints of the channels that occupy one row on one piece); under  *)
(* the conditions beal_jets_fold_active (flat high profiles on the scaled    *)
(* pieces) its capacity is j [K:Q] len t minus the contact loss.             *)
(*                                                                           *)
(*   beal_jets_frame_entry s tt r    the literal map at the row r of a tuple *)
(*                                   (BEAL_JETS_FRAME_ENTRY: additive)       *)
(*   beal_jets_frame_mark L k p s P b tt ff si j g                           *)
(*                                   the marker of depth j, a profile for    *)
(*                                   each folded piece                       *)
(*                                   (BEAL_JETS_FRAME_MARK: a bounded probe; *)
(*                                   BEAL_JETS_FRAME_MARK_LE)                *)
(*   beal_jets_fold_group k s ff D r the channels occupying a row on a       *)
(*                                   folded piece (BEAL_JETS_FOLD_GROUP_MEM, *)
(*                                   _GROUP_CARD)                            *)
(*   beal_jets_fold_channel k e c    the slot of a channel                   *)
(*                                   (BEAL_JETS_FOLD_CHANNEL_INJ)            *)
(*   beal_jets_fold_collisions k p av s ff P D r                             *)
(*                                   the contacts of the channels of a row   *)
(*                                   on a piece                              *)
(*   beal_jets_fold_loss k p av s ff P                                       *)
(*                                   the contact loss at scale 1, depth 1    *)
(*                                   (BEAL_JETS_FOLD_LOSS_NONNEG)            *)
(*   beal_jets_frame_batch L k s P b tt ff si j g D r                        *)
(*                                   the joint of the channels of one row on *)
(*                                   one piece (BEAL_JETS_FRAME_BATCH: a     *)
(*                                   bounded probe)                          *)
(*   beal_jets_fold_active k p av s ff P b j g t x                           *)
(*                                   the conditions on the profiles          *)
(*                                   (BEAL_JETS_FOLD_ACTIVE_X_POS, _POS,     *)
(*                                   _SHIFTS_OK, _FLAT)                      *)
(*   BEAL_JETS_DOUBLE_FINSET, BEAL_JETS_CAP_TUPLE                            *)
(*                                   preliminaries                           *)
(*   BEAL_JETS_FRAME_REGROUP         the marker regrouped by rows            *)
(*   BEAL_JETS_FOLD_EVENTUALLY_ACTIVE                                        *)
(*                                   the conditions hold eventually          *)
(*   BEAL_JETS_FOLD_ACTIVE_SEPARATED, _ACTIVE_BOUND, _ACTIVE_SIMPLE          *)
(*                                   what the conditions give for the strips *)
(*   BEAL_JETS_FRAME_SUM_BATCH, _CAP_BATCH, _CAP_MARK                        *)
(*                                   the capacity of the marker              *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_envelope.ml for the complex block and the  *)
(* frame block at the place; Beal/beal_jet_bounds_optimization.ml for        *)
(* beal_jets_ample).                                                         *)
(* - The input s puts the file at the type complex, with THE PLACE DATUM OF  *)
(*   THE INPUT, (\x. x, emb v): the branch of (m,ta) is beal_jets_branch k   *)
(*   (\x. x) m ta, the prime is tr_arith_fin_place_res_prime k v (the        *)
(*   argument p of the definitions), the absolute value emb v (the argument  *)
(*   av). The fold is ff:beal_fold with beal_jets_fold                       *)
(*   (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff.     *)
(* - The rows are the finite set of codes beal_spectral_input_rows s, a row  *)
(*   is r:idx, the row of the slot of ta is beal_spectral_input_slot_ix s    *)
(*   ta, the Galois group is galois_group (subfield_generated k {},k) I, and *)
(*   a sup or a sum over the automorphisms is over its carrier               *)
(*   (Beal/beal_spectral.ml).                                                *)
(* - THE ALPHABET of the marker is the group of tuples beal_ix_pi_group      *)
(*   (beal_spectral_input_rows s) (\r. ring_additive_group                   *)
(*   (beal_stap_mod_ring k (p EXP beal_jets_budget_n b))) (the family of     *)
(*   beal_sm_leaf_pack of Beal/beal_jet_bounds_jet_laws.ml); the ring        *)
(*   beal_stap_mod_ring k (p EXP beal_jets_budget_n b) is written out as in  *)
(*   the files below; the evaluation of a tuple at the row r is \x. ixapp    *)
(*   (beal_spectral_input_rows s) x r; beal_jets_frame_entry s tt r is the   *)
(*   literal map of the frame at the component r. In BEAL_JETS_CAP_TUPLE the *)
(*   index set is a finite set J of idx and the group a finite abelian group *)
(*   G on codes.                                                             *)
(* - A family of strips is g:beal_band->real->real with the strips typed on  *)
(*   the parts of the fold. Finite sups of bounded probes are                *)
(*   beal_pc_b_probe_fsup, of strips beal_jets_strip_fsup; sums are sum,     *)
(*   cardinals CARD; j^2 is &j pow 2; the scaled piece is beal_band_scale D  *)
(*   x with &0 < x (in beal_jets_fold_active: the conjunct                   *)
(*   BEAL_JETS_FOLD_ACTIVE_X_POS).                                           *)
(* - beal_jets_fold_group k s ff D r is the set of the pairs c = (m,ta) with *)
(*   m a shift of D, ta in the Galois group and row r; the channel of c is   *)
(*   its branch. beal_jets_fold_channel and its statement are generic        *)
(*   in the field, with a place datum (e,av).                                *)
(* - THE ORDER. beal_jets_fold_collisions fixes a linear order on the pairs  *)
(*   (m,ta): beal_jb_order_lt of Beal/beal_jet_bounds_support_order.ml, a    *)
(*   strict linear order on every set (BEAL_JB_ORDER_LT), passed to          *)
(*   beal_jets_prism_contacts; the proofs of BEAL_JETS_FOLD_LOSS_NONNEG and  *)
(*   BEAL_JETS_FRAME_CAP_BATCH pass the same order to the statements of      *)
(*   Beal/beal_jet_bounds_aligned.ml.                                        *)
(* - Nets: Beal/beal_jet_bounds_optimization.ml; BEAL_JETS_DOUBLE_FINSET is  *)
(*   for arbitrary nets l, l'.                                               *)
(* - That k is Galois over Q (BEAL_JETS_FOLD_GROUP_CARD,                     *)
(*   BEAL_JETS_FRAME_CAP_MARK) is galois_extension (subfield_generated k     *)
(*   {},k) I.                                                                *)
(* - Typing is explicit: the complex block, the frame block, the fold, the   *)
(*   strips g D for D in the parts.                                          *)
(* - BEAL_JETS_FRAME_MARK_LE needs only the typing of Q;                     *)
(*   BEAL_JETS_FOLD_GROUP_MEM has the membership of the automorphism in the  *)
(*   Galois group.                                                           *)
(* - beal_jets_fold_active contains &0 < x and not the typing of g.          *)
(* - BEAL_JETS_CAP_TUPLE has the hypothesis beal_pc_groups (\i. G) (the sum  *)
(*   may be empty).                                                          *)
(* Auxiliary (prefix BEAL_JB_MARK_): a type abbreviation for the quotations  *)
(* of the proofs (beal_jb_mark_frame: removed again at the end of the file)  *)
(* and the lemmas BEAL_JB_MARK_PI_GROUPS,                                    *)
(* _HOM_COMPOSE, _SETUP, _ALPHABET, _GROUP_FINITE,                           *)
(* _GROUP_SLOT, _REGROUP_ROW, _LE_FSUP, _ACTIVE_ON, _BATCH_LE.               *)
(* Inputs: Beal/beal_jet_bounds_optimization.ml (beal_jets_ample),           *)
(* Beal/beal_jet_bounds_clear.ml (beal_jets_branch),                         *)
(* Beal/beal_jet_bounds_separation.ml (BEAL_JETS_FRAME_LE_F_SUP,             *)
(* BEAL_JETS_FRAME_ADDITIVE_SPLIT, the finite sup of strips, the chosen      *)
(* order), Beal/beal_jet_bounds_bridge.ml (BEAL_JETS_EMB_INJ).               *)
(* Arithmetic priority: real. The natural-number binders p, m, j are         *)
(* annotated.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 43 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_optimization.ml";;
needs "Beal/beal_jet_bounds_clear.ml";;
needs "Beal/beal_jet_bounds_separation.ml";;
needs "Beal/beal_jet_bounds_bridge.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Preliminaries.                                                            *)
(* ------------------------------------------------------------------------- *)

(* l, l' arbitrary nets *)
let BEAL_JETS_DOUBLE_FINSET = prove
 (`!(l:(A)net) (l':(B)net) (d:C->bool) (R:A->B->C->bool).
        FINITE d /\
        (!i. i IN d ==> eventually (\a. eventually (\b. R a b i) l') l)
        ==> eventually (\a. eventually (\b. !i. i IN d ==> R a b i) l') l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`d:C->bool`,`d:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; EVENTUALLY_TRUE; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_AND] THEN ASM_SIMP_TAC[]);;

(* An abbreviation for the type of the frame at the field complex, for the   *)
(* quotations in the proofs of this file; it is removed again at the end of  *)
(* the file.                                                                 *)

new_type_abbrev("beal_jb_mark_frame",
 `:(I->(idx)ring)#(I->idx->idx)#(R->I->idx)#
   (beal_sector->(real->real)->beal_probe)#
   (num#(complex->complex)->beal_sector->(real->real)->beal_probe)`);;

(* the tuples over a finite set of codes with values in finite abelian       *)
(* groups: a family of finite abelian groups                                 *)
let BEAL_JB_MARK_PI_GROUPS = prove
 (`!(J:idx->bool) (G:idx->(idx)group).
        FINITE J /\
        (!j. j IN J ==> FINITE (group_carrier (G j)) /\ abelian_group (G j))
        ==> beal_pc_groups (\i:I. beal_ix_pi_group J G)`,
  ASM_SMT_TAC[beal_pc_groups; BEAL_IX_PI_GROUP; TR_BASIC_FINITE_IXPI]);;

(* The capacity of the sup over J of the probes Q j, pulled along the        *)
(* evaluations, is the sum of their capacities (J a finite set of codes, G a *)
(* finite abelian group on codes; the tuples are beal_ix_pi_group J (\j. G)) *)
let BEAL_JETS_CAP_TUPLE = prove
 (`!(L:beal_series) si (J:idx->bool) (G:(idx)group) (Q:idx->beal_probe).
        beal_pc_series L /\ FINITE J /\ beal_pc_groups (\i:I. G) /\
        (!j. j IN J ==> beal_pc_b_probe L si (\i. G) (Q j))
        ==> beal_pc_b_probe_cap L si (\i. beal_ix_pi_group J (\j. G))
              (beal_pc_b_probe_fsup L si (\i. beal_ix_pi_group J (\j. G)) J
                 (\j. beal_pc_b_probe_pull L si
                        (\i. beal_ix_pi_group J (\j. G)) (\i. G) (Q j)
                        (\i x. ixapp J x j))) =
            sum J (\j. beal_pc_b_probe_cap L si (\i. G) (Q j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_groups (\i:I. beal_ix_pi_group (J:idx->bool) (\j:idx. (G:(idx)group)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JB_MARK_PI_GROUPS; beal_pc_groups];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:idx. j IN J
        ==> !i:I. group_homomorphism
                   (beal_ix_pi_group (J:idx->bool) (\j:idx. (G:(idx)group)),G)
                   (\x. ixapp J x j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_MASKS_HOM_APP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:idx. j IN J
        ==> beal_pc_b_probe (L:beal_series) si
              (\i. beal_ix_pi_group J (\j. G))
              (beal_pc_b_probe_pull L si (\i. beal_ix_pi_group J (\j. G))
                 (\i. G) (Q j) (\i x. ixapp J x j))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = beal_pc_b_probe_fsup (L:beal_series) si
          (\i. beal_ix_pi_group (J:idx->bool) (\j. G)) J
          (\j. beal_pc_b_probe_pull L si (\i. beal_ix_pi_group J (\j. G))
                 (\i. G) (Q j) (\i x. ixapp J x j))` THEN
  SUBGOAL_THEN
   `beal_pc_b_probe (L:beal_series) si (\i. beal_ix_pi_group (J:idx->bool) (\j. G)) S`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_FSUP];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum (J:idx->bool) (\j. beal_pc_b_probe_cap (L:beal_series) si
                   (\i. beal_ix_pi_group J (\j. G))
                   (beal_pc_b_probe_pull L si (\i. beal_ix_pi_group J (\j. G))
                      (\i. G) (Q j) (\i x. ixapp J x j)))` THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_CAP_FINSET_SUP_LE; SUM_LE; BEAL_PC_B_PROBE_CAP_PULL_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pc_series]) THEN
  MP_TAC(ISPECL
   [`FST(L:beal_series)`; `si:beal_sector`;
    `sum (J:idx->bool) (\j. beal_pc_b_probe_cap (L:beal_series) si (\i. G) (Q j))`;
    `beal_pc_b_probe_cap (L:beal_series) si
       (\i. beal_ix_pi_group (J:idx->bool) (\j. G)) S`] BEAL_PC_B_PROBE_SCALE_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BEAL_PC_B_PROBE_SCALE_SUM] THEN
  SUBGOAL_THEN
   `!j:idx. j IN J ==> beal_pc_probe (L:beal_series) si (\i. G) (Q j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_RAW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `J:idx->bool`;
    `\(j:idx) (i:I). (G:(idx)group)`; `Q:idx->beal_probe`]
   BEAL_PC_PROBE_LEN_PI) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `J:idx->bool`;
    `\(j:idx) (i:I). (G:(idx)group)`; `Q:idx->beal_probe`]
   BEAL_PC_PROBE_PI) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_LE_TRANS THEN
  EXISTS_TAC
   `beal_pc_probe_len (L:beal_series) si (\i. beal_ix_pi_group (J:idx->bool) (\j. G))
      (beal_pc_probe_pi L si J (\j i. G) Q)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[BEAL_ASYM_EQ_TRANS; BEAL_ASYM_EQ_SYM; beal_asym_eq]
     `!u x y z:I->real. beal_asym_eq u z y /\ beal_asym_eq u x y
              ==> beal_asym_le u x z`) THEN
    EXISTS_TAC
     `\i. sum (J:idx->bool) (\j. beal_pc_probe_len (L:beal_series) si (\i. G) (Q j) i)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`FST(L:beal_series)`; `J:idx->bool`;
      `\j:idx. beal_pc_b_probe_scale (FST(L:beal_series)) si
                 (beal_pc_b_probe_cap L si (\i. G) (Q j))`;
      `\j:idx. beal_pc_probe_len (L:beal_series) si (\i. G) (Q j)`]
     BEAL_ASYM_EQ_SUM) THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_SCALE_CAP];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_ASYM_LE_TRANS THEN
  EXISTS_TAC
   `beal_pc_probe_len (L:beal_series) si (\i. beal_ix_pi_group (J:idx->bool) (\j. G)) S` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_PC_B_PROBE_SCALE_CAP; beal_asym_eq]] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LEN_MONO THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[BEAL_PC_B_PROBE_RAW]; ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC [`W:(A,I)beal_pc_world`; `x:beal_val`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. beal_ix_pi_group (J:idx->bool) (\j:idx. (G:(idx)group))`;
    `S:beal_probe`; `W:(A,I)beal_pc_world`; `x:beal_val`] BEAL_PC_PROBE_NORMAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_RAW; beal_pc_world_has];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_IX_PI_GROUP] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PI] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:(A,I)beal_pc_world`; `si:beal_sector`;
    `\i:I. beal_ix_pi_group (J:idx->bool) (\j:idx. (G:(idx)group))`;
    `\i:I. (G:(idx)group)`; `(Q:idx->beal_probe) j`;
    `\(i:I) (x:idx). ixapp (J:idx->bool) x (j:idx)`;
    `x:beal_val`] BEAL_PC_B_PROBE_HAS_PULL) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC `S:beal_probe` THEN ASM_SMT_TAC[BEAL_PC_B_PROBE_LE_FSUP]);;

(* ------------------------------------------------------------------------- *)
(* The marker.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The literal map at the row r of a tuple *)
let beal_jets_frame_entry = new_definition
 `beal_jets_frame_entry (s:beal_input) (tt:beal_frame) (r:idx) =
    \(i:I) (x:idx).
        beal_jets_frame_literal tt i
          (ixapp (beal_spectral_input_rows s) x r)`;;

(* composition of group homomorphisms in lambda form *)
let BEAL_JB_MARK_HOM_COMPOSE = prove
 (`!(G1:A group) (G2:B group) (G3:C group) f g.
        group_homomorphism (G1,G2) f /\ group_homomorphism (G2,G3) g
        ==> group_homomorphism (G1,G3) (\x. g (f x))`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; o_DEF]);;

(* the entry is additive, from the tuples to the ring of the frame at i *)
let BEAL_JETS_FRAME_ENTRY = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) s r.
        beal_jets_prism k p av P /\ beal_jets_frame L k p av P b tt /\
        r IN beal_spectral_input_rows s
        ==> !i. group_homomorphism
                 (beal_ix_pi_group (beal_spectral_input_rows s)
                    (\r. ring_additive_group
                           (beal_stap_mod_ring k
                              (p EXP beal_jets_budget_n b))),
                  ring_additive_group (beal_jets_frame_x tt i))
                 (beal_jets_frame_entry s tt r i)`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[beal_jets_frame_entry; BEAL_JB_MARK_HOM_COMPOSE; BEAL_PCI_MASKS_HOM_APP;
              BEAL_SPECTRAL_INPUT_ROWS_FINITE; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
              BEAL_JETS_FRAME_LITERAL]);;

(* The marker of depth j, a profile for each folded piece *)
let beal_jets_frame_mark = new_definition
 `beal_jets_frame_mark (L:beal_series) (k:complex ring) (p:num)
                       (s:beal_input)
                       (P:beal_prism_cx)
                       (b:beal_budget) tt (ff:beal_fold) (si:beal_sector)
                       (j:num) (g:beal_band->real->real) =
    beal_pc_b_probe_fsup L si
      (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
               (\r. ring_additive_group
                      (beal_stap_mod_ring k (p EXP beal_jets_budget_n b))))
      (beal_jets_fold_parts ff)
      (\D. beal_pc_b_probe_fsup L si
             (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                      (\r. ring_additive_group
                             (beal_stap_mod_ring k
                                (p EXP beal_jets_budget_n b))))
             (beal_jets_fold_shifts ff D)
             (\m. beal_pc_b_probe_fsup L si
                    (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                             (\r. ring_additive_group
                                    (beal_stap_mod_ring k
                                       (p EXP beal_jets_budget_n b))))
                    (group_carrier (galois_group (subfield_generated k {},k) I))
                    (\ta. beal_pc_b_probe_pull L si
                            (\i:I. beal_ix_pi_group
                                     (beal_spectral_input_rows s)
                                     (\r. ring_additive_group
                                            (beal_stap_mod_ring k
                                               (p EXP beal_jets_budget_n b))))
                            (\i. ring_additive_group (beal_jets_frame_x tt i))
                            (beal_jets_frame_jet L k P b tt si
                               (beal_jets_branch k (\x. x) m ta) j (g D))
                            (beal_jets_frame_entry s tt
                               (beal_spectral_input_slot_ix s ta)))))`;;

(* what the complex block gives: the number field, the residue prime, the    *)
(* place datum of the input, the finiteness of the Galois group and the      *)
(* branches as slots                                                         *)
let BEAL_JB_MARK_SETUP = prove
 (`!k emb v.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        v IN tr_arith_fin_place k
        ==> number_field k /\
            prime (tr_arith_fin_place_res_prime k v) /\
            beal_place_abs_emb k v (\x. x) (emb v) /\
            FINITE (group_carrier
                     (galois_group (subfield_generated k {},k) I)) /\
            (!(m:num) ta.
                ta IN group_carrier
                       (galois_group (subfield_generated k {},k) I)
                ==> beal_jets_branch k (\x. x) m ta IN beal_jets_slot k /\
                    FST (beal_jets_branch k (\x. x) m ta) = m)`,
  ASM_SMT_TAC[beal_spectral_field; BEAL_PLACE_ABS_EMB_ID; beal_spectral_place_emb;
    TR_ARITH_FIN_PLACE_RES_PRIME; FINITE_GALOIS_GROUP; number_field; BEAL_JETS_BRANCH]);;

(* the alphabet of the marker: a family of finite abelian groups *)
let BEAL_JB_MARK_ALPHABET = prove
 (`!(k:K ring) (p:num) (n:num) (J:idx->bool).
        number_field k /\ prime p /\ FINITE J
        ==> beal_pc_groups
              (\i:I. beal_ix_pi_group J
                       (\r. ring_additive_group
                              (beal_stap_mod_ring k (p EXP n)))) /\
            beal_pc_groups
              (\i:I. ring_additive_group (beal_stap_mod_ring k (p EXP n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `\i:I. p EXP n`] BEAL_STAP_MOD_RING_GROUPS) THEN
  ASM_SMT_TAC[EXP_EQ_0; PRIME_0; BEAL_JB_MARK_PI_GROUPS; beal_pc_groups]);;

(* the marker is a bounded probe on the tuples *)
let BEAL_JETS_FRAME_MARK = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt ff si (j:num) g.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D))
        ==> beal_pc_b_probe L si
              (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                 (\r. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b))))
              (beal_jets_frame_mark L k (tr_arith_fin_place_res_prime k v) s P b tt
                 ff si j g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_MARK_SETUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  REWRITE_TAC[beal_jets_frame_mark] THEN
  REPEAT(MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN
         ASM_SIMP_TAC[BEAL_JB_MARK_ALPHABET; BEAL_SPECTRAL_INPUT_ROWS_FINITE] THEN
         GEN_TAC THEN DISCH_TAC) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL; BEAL_JB_MARK_ALPHABET;
    BEAL_SPECTRAL_INPUT_ROWS_FINITE; BEAL_JETS_FRAME_JET; BEAL_JETS_FRAME_ENTRY;
    BEAL_SPECTRAL_INPUT_SLOT_IX]);;

let BEAL_JETS_FRAME_MARK_LE = prove
 (`!(L:beal_series) k (p:num) s (P:beal_prism_cx)
    b tt ff si (j:num) g Q.
        beal_pc_b_probe L si
          (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                   (\r. ring_additive_group
                          (beal_stap_mod_ring k (p EXP beal_jets_budget_n b))))
          Q
        ==> (beal_pc_probe_le (beal_jets_frame_mark L k p s P b tt ff si j g) Q <=>
             !D (m:num) ta.
                D IN beal_jets_fold_parts ff /\
                m IN beal_jets_fold_shifts ff D /\
                ta IN group_carrier (galois_group (subfield_generated k {},k) I)
                ==> beal_pc_probe_le
                      (beal_pc_b_probe_pull L si
                         (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                                  (\r. ring_additive_group
                                         (beal_stap_mod_ring k
                                            (p EXP beal_jets_budget_n b))))
                         (\i. ring_additive_group (beal_jets_frame_x tt i))
                         (beal_jets_frame_jet L k P b tt si
                            (beal_jets_branch k (\x. x) m ta) j (g D))
                         (beal_jets_frame_entry s tt
                            (beal_spectral_input_slot_ix s ta)))
                      Q)`,
  ASM_SMT_TAC[beal_jets_frame_mark; BEAL_PC_B_PROBE_FSUP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Regrouping by rows.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The channels occupying a row on a folded piece *)
let beal_jets_fold_group = new_definition
 `beal_jets_fold_group (k:complex ring) (s:beal_input) (ff:beal_fold)
                       (D:beal_band) (r:idx) =
    {c:num#(complex->complex) |
        FST c IN beal_jets_fold_shifts ff D /\
        SND c IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_spectral_input_slot_ix s (SND c) = r}`;;

let BEAL_JETS_FOLD_GROUP_MEM = prove
 (`!k s ff D r c.
        c IN beal_jets_fold_group k s ff D r <=>
        FST c IN beal_jets_fold_shifts ff D /\
        SND c IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_spectral_input_slot_ix s (SND c) = r`,
  REWRITE_TAC[beal_jets_fold_group; IN_ELIM_THM]);;

let BEAL_JETS_FOLD_GROUP_CARD = prove
 (`!k emb s (p:num) ff D.
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_spectral_input k emb s /\
        beal_jets_fold p (beal_spectral_input_band s) ff
        ==> sum (beal_spectral_input_rows s)
                (\r. &(CARD (beal_jets_fold_group k s ff D r))) =
            &(CARD (beal_jets_fold_shifts ff D)) *
            &(extension_degree (subfield_generated k {},k) I)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [beal_spectral_field]) THEN
  SUBGOAL_THEN
   `finite_extension (subfield_generated (k:complex ring) {},k) I`
  ASSUME_TAC THENL [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_GALOIS_GROUP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `FINITE (beal_jets_fold_shifts ff D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_FOLD_FINITE_SHIFTS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\c:num#(complex->complex). beal_spectral_input_slot_ix s (SND c)`;
    `\c:num#(complex->complex). &1`;
    `(beal_jets_fold_shifts ff D) CROSS
     group_carrier (galois_group (subfield_generated (k:complex ring) {},k) I)`;
    `beal_spectral_input_rows s`] SUM_GROUP) THEN
  ASM_SIMP_TAC[FINITE_CROSS; SUM_CONST; CARD_CROSS; SUBSET; FORALL_IN_IMAGE;
               FORALL_PAIR_THM; IN_CROSS; FINITE_RESTRICT] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[BEAL_SPECTRAL_INPUT_SLOT_IX]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RID; GSYM REAL_OF_NUM_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `r:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; BEAL_JETS_FOLD_GROUP_MEM;
              FORALL_PAIR_THM; IN_CROSS; CONJ_ASSOC]);;

(* The slot of a channel (generic field; e the embedding of a place datum)   *)
let beal_jets_fold_channel = new_definition
 `beal_jets_fold_channel (k:K ring) (e:K->complex) (c:num#(K->K)) =
    beal_jets_branch k e (FST c) (SND c)`;;

(* the slot of a channel determines the channel *)
let BEAL_JETS_FOLD_CHANNEL_INJ = prove
 (`!(k:K ring) v e av c c'.
        beal_place_abs_emb k v e av /\
        SND c IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        SND c' IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_fold_channel k e c = beal_jets_fold_channel k e c'
        ==> c = c'`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[beal_jets_fold_channel; beal_jets_branch; PAIR_EQ; BEAL_JETS_EMB_INJ]);;

(* The contacts of the channels of a row on a piece, for the chosen linear   *)
(* order of the pairs (m,ta)                                                 *)
let beal_jets_fold_collisions = new_definition
 `beal_jets_fold_collisions (k:complex ring) (p:num) (av:complex->real)
                            (s:beal_input) (ff:beal_fold)
                            (P:beal_prism_cx)
                            (D:beal_band) (r:idx) =
    beal_jets_prism_contacts p av P beal_jb_order_lt
      (beal_jets_fold_group k s ff D r) (beal_jets_fold_channel k (\x. x))`;;

(* The contact loss at scale 1, depth 1 *)
let beal_jets_fold_loss = new_definition
 `beal_jets_fold_loss (k:complex ring) (p:num) (av:complex->real)
                      (s:beal_input) (ff:beal_fold)
                      (P:beal_prism_cx) =
    sum (beal_jets_fold_parts ff)
        (\D. beal_band_width D *
             sum (beal_spectral_input_rows s)
                 (\r. beal_jets_fold_collisions k p av s ff P D r))`;;

(* the groups of channels are finite sets *)
let BEAL_JB_MARK_GROUP_FINITE = prove
 (`!k (p:num) bi s ff D r.
        number_field k /\ beal_jets_fold p bi ff
        ==> FINITE (beal_jets_fold_group k s ff D r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `(beal_jets_fold_shifts ff D) CROSS
    group_carrier (galois_group (subfield_generated (k:complex ring) {},k) I)` THEN
  ASM_SMT_TAC[FINITE_CROSS; BEAL_JETS_FOLD_FINITE_SHIFTS; FINITE_GALOIS_GROUP; number_field;
    IN_CROSS; BEAL_JETS_FOLD_GROUP_MEM]);;

(* the channels of a group are slots of the prism at the place datum of the  *)
(* input                                                                     *)
let BEAL_JB_MARK_GROUP_SLOT = prove
 (`!k emb v s ff D r c.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        v IN tr_arith_fin_place k /\
        c IN beal_jets_fold_group k s ff D r
        ==> beal_jets_fold_channel k (\x. x) c IN beal_jets_slot k /\
            FST (beal_jets_fold_channel k (\x. x) c) = FST c /\
            FST c IN beal_jets_fold_shifts ff D`,
  ASM_SMT_TAC[BEAL_JETS_FOLD_GROUP_MEM; BEAL_JB_MARK_SETUP; beal_jets_fold_channel]);;

let BEAL_JETS_FOLD_LOSS_NONNEG = prove
 (`!k emb s v (P:beal_prism_cx)
    ff.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff
        ==> &0 <= beal_jets_fold_loss k (tr_arith_fin_place_res_prime k v) (emb v) s ff P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_MARK_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_jets_fold_loss] THEN MATCH_MP_TAC SUM_POS_LE THEN
  X_GEN_TAC `D:beal_band` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  SIMP_TAC[REAL_LT_IMP_LE; BEAL_BAND_WIDTH_POS] THEN
  MATCH_MP_TAC SUM_POS_LE THEN
  X_GEN_TAC `r:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_jets_fold_collisions] THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_CONTACTS_NONNEG THEN
  EXISTS_TAC `k:complex ring` THEN
  ASM_SMT_TAC[BEAL_JB_MARK_GROUP_FINITE; BEAL_JB_MARK_GROUP_SLOT]);;

(* The batch: the joint of the channels of one row on one piece *)
let beal_jets_frame_batch = new_definition
 `beal_jets_frame_batch (L:beal_series) (k:complex ring) (s:beal_input)
                        (P:beal_prism_cx)
                        (b:beal_budget) tt (ff:beal_fold) (si:beal_sector)
                        (j:num) (g:beal_band->real->real) (D:beal_band)
                        (r:idx) =
    beal_jets_frame_joint L k P b tt si j (beal_jets_fold_group k s ff D r)
      (beal_jets_fold_channel k (\x. x)) (g D)`;;

(* the batch is a bounded probe on the rings of the frame *)
let BEAL_JETS_FRAME_BATCH = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt ff si (j:num) g D r.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        beal_jets_strip b (g D)
        ==> beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_batch L k s P b tt ff si j g D r)`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[beal_spectral_field; beal_jets_frame_batch; BEAL_JETS_FRAME_JOINT;
              BEAL_JB_MARK_GROUP_FINITE; BEAL_JB_MARK_GROUP_SLOT]);;

(* one row of the regrouped marker: the pulls of the sup of the batches of a *)
(* row along the literal map and the evaluation at the row are the sup of    *)
(* the entries of the channels of that row                                   *)
let BEAL_JB_MARK_REGROUP_ROW = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt ff si (j:num) g r.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D)) /\
        r IN beal_spectral_input_rows s
        ==> beal_pc_b_probe L si
              (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                 (\r. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b))))
              (beal_pc_b_probe_pull L si
              (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                 (\r. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b))))
              (\i. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP
                         beal_jets_budget_n b)))
              (beal_pc_b_probe_pull L si
                 (\i. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b)))
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (beal_pc_b_probe_fsup L si
                    (\i. ring_additive_group (beal_jets_frame_x tt i))
                    (beal_jets_fold_parts ff)
                    (\D. beal_jets_frame_batch L k s P b tt ff si j g D r))
                 (beal_jets_frame_literal tt))
              (\i x. ixapp (beal_spectral_input_rows s) x r)) /\
            beal_pc_b_probe_pull L si
              (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                 (\r. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b))))
              (\i. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP
                         beal_jets_budget_n b)))
              (beal_pc_b_probe_pull L si
                 (\i. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b)))
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (beal_pc_b_probe_fsup L si
                    (\i. ring_additive_group (beal_jets_frame_x tt i))
                    (beal_jets_fold_parts ff)
                    (\D. beal_jets_frame_batch L k s P b tt ff si j g D r))
                 (beal_jets_frame_literal tt))
              (\i x. ixapp (beal_spectral_input_rows s) x r) =
            beal_pc_b_probe_fsup L si
              (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                 (\r. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b))))
              (beal_jets_fold_parts ff)
              (\D. beal_pc_b_probe_fsup L si
                     (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                        (\r. ring_additive_group
                               (beal_stap_mod_ring k
                                  (tr_arith_fin_place_res_prime k v EXP
                                   beal_jets_budget_n b))))
                     (beal_jets_fold_group k s ff D r)
                     (\c. beal_pc_b_probe_pull L si
                            (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                               (\r. ring_additive_group
                                      (beal_stap_mod_ring k
                                         (tr_arith_fin_place_res_prime k v EXP
                                          beal_jets_budget_n b))))
                            (\i. ring_additive_group (beal_jets_frame_x tt i))
                            (beal_jets_frame_jet L k P b tt si
                               (beal_jets_fold_channel k (\x. x) c) j (g D))
                            (beal_jets_frame_entry s tt r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_MARK_SETUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  SUBGOAL_THEN
   `!D. D IN beal_jets_fold_parts ff
        ==> beal_pc_b_probe (L:beal_series) si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_batch L k s (P:beal_prism_cx) b tt ff si j g D r)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_JETS_FRAME_BATCH]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_PULL; BEAL_PC_B_PROBE_FSUP; BEAL_JB_MARK_ALPHABET;
    BEAL_SPECTRAL_INPUT_ROWS_FINITE; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
    BEAL_JETS_FRAME_LITERAL; BEAL_PCI_MASKS_HOM_APP] THEN
  REWRITE_TAC[GSYM beal_jets_frame_entry] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_FINSET_SUP; BEAL_JETS_FRAME_ENTRY; BEAL_JB_MARK_ALPHABET;
    BEAL_SPECTRAL_INPUT_ROWS_FINITE; BEAL_PC_B_PROBE_FSUP; BEAL_PC_B_PROBE_PULL] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP_AGREE THEN
  X_GEN_TAC `D:beal_band` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_jets_frame_batch; beal_jets_frame_joint] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_FINSET_SUP; BEAL_JETS_FRAME_ENTRY; BEAL_JB_MARK_ALPHABET;
    BEAL_SPECTRAL_INPUT_ROWS_FINITE; BEAL_JETS_FRAME_JET; BEAL_JB_MARK_GROUP_SLOT;
    BEAL_JB_MARK_GROUP_FINITE]);;

(* a probe under a member of a finite sup lies under the sup *)
let BEAL_JB_MARK_LE_FSUP = prove
 (`!(L:beal_series) si X (d:B->bool) p j Q.
        j IN d /\ beal_pc_probe_le Q (p j)
        ==> beal_pc_probe_le Q (beal_pc_b_probe_fsup L si X d p)`,
  MESON_TAC[BEAL_PC_B_PROBE_LE_FSUP; BEAL_PC_PROBE_LE_TRANS]);;

let BEAL_JETS_FRAME_REGROUP = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt ff si (j:num) g.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D))
        ==> beal_jets_frame_mark L k (tr_arith_fin_place_res_prime k v) s P b tt
              ff si j g =
            beal_pc_b_probe_fsup L si
              (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                 (\r. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b))))
              (beal_spectral_input_rows s)
              (\r. beal_pc_b_probe_pull L si
                     (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                 (\r. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b))))
                     (\i. ring_additive_group
                            (beal_stap_mod_ring k
                               (tr_arith_fin_place_res_prime k v EXP
                                beal_jets_budget_n b)))
                     (beal_pc_b_probe_pull L si
                        (\i. ring_additive_group
                               (beal_stap_mod_ring k
                                  (tr_arith_fin_place_res_prime k v EXP
                                   beal_jets_budget_n b)))
                        (\i. ring_additive_group (beal_jets_frame_x tt i))
                        (beal_pc_b_probe_fsup L si
                           (\i. ring_additive_group (beal_jets_frame_x tt i))
                           (beal_jets_fold_parts ff)
                           (\D. beal_jets_frame_batch L k s P b tt ff si j g
                                  D r))
                        (beal_jets_frame_literal tt))
                     (\i x. ixapp (beal_spectral_input_rows s) x r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FRAME_MARK) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_MARK_SETUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(GEN `r:idx` (SPEC_ALL BEAL_JB_MARK_REGROUP_ROW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) BEAL_JETS_FRAME_MARK_LE o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN
      ASM_REWRITE_TAC[BEAL_SPECTRAL_INPUT_ROWS_FINITE] THEN
      ASM_SIMP_TAC[BEAL_JB_MARK_ALPHABET; BEAL_SPECTRAL_INPUT_ROWS_FINITE];
      DISCH_THEN SUBST1_TAC] THEN
    MAP_EVERY X_GEN_TAC [`D:beal_band`; `m:num`; `ta:complex->complex`] THEN
    STRIP_TAC THEN MATCH_MP_TAC BEAL_JB_MARK_LE_FSUP THEN
    EXISTS_TAC `beal_spectral_input_slot_ix s ta` THEN
    SUBGOAL_THEN
     `beal_spectral_input_slot_ix s ta IN beal_spectral_input_rows s`
    ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_SPECTRAL_INPUT_SLOT_IX]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BEAL_JB_MARK_LE_FSUP THEN EXISTS_TAC `D:beal_band` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_JB_MARK_LE_FSUP THEN
    EXISTS_TAC `(m:num,ta:complex->complex)` THEN
    ASM_REWRITE_TAC[BEAL_JETS_FOLD_GROUP_MEM; beal_jets_fold_channel;
                    BEAL_PC_PROBE_LE_REFL];
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP_LE] THEN
    X_GEN_TAC `r:idx` THEN DISCH_TAC THEN X_GEN_TAC `D:beal_band` THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_PAIR_THM; BEAL_JETS_FOLD_GROUP_MEM; beal_jets_fold_channel] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `ta:complex->complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[beal_jets_frame_mark] THEN
    MATCH_MP_TAC BEAL_JB_MARK_LE_FSUP THEN EXISTS_TAC `D:beal_band` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_JB_MARK_LE_FSUP THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_JB_MARK_LE_FSUP THEN EXISTS_TAC `ta:complex->complex` THEN
    ASM_REWRITE_TAC[BEAL_PC_PROBE_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Height and budget thresholds.                                             *)
(* ------------------------------------------------------------------------- *)

(* The conditions on the fold, the budget and the profiles at the height t   *)
(* and the scale x. The conjuncts: &0 < x, &0 <= t, the shifts are within    *)
(* the budget, the profiles are flat and high on the scaled pieces           *)
let beal_jets_fold_active = new_definition
 `beal_jets_fold_active (k:complex ring) (p:num) (av:complex->real)
                        (s:beal_input) (ff:beal_fold)
                        (P:beal_prism_cx)
                        (b:beal_budget) (j:num) (g:beal_band->real->real)
                        (t:real) (x:real) <=>
    &0 < x /\
    &0 <= t /\
    (!D (m:num). D IN beal_jets_fold_parts ff /\
                 m IN beal_jets_fold_shifts ff D
                 ==> m <= beal_jets_budget_shifts b) /\
    (!D. D IN beal_jets_fold_parts ff
         ==> beal_jets_strip_flat (g D) (beal_band_scale D x) t) /\
    (!D r. D IN beal_jets_fold_parts ff /\ r IN beal_spectral_input_rows s
           ==> beal_jets_strip_high (g D) (beal_band_scale D x)
                 (&j pow 2 * beal_jets_fold_collisions k p av s ff P D r))`;;

(* The five projections *)
let BEAL_JETS_FOLD_ACTIVE_X_POS = prove
 (`!k (p:num) av s ff (P:beal_prism_cx)
    b (j:num) g t x.
        beal_jets_fold_active k p av s ff P b j g t x ==> &0 < x`,
  ASM_SMT_TAC[beal_jets_fold_active]);;

let BEAL_JETS_FOLD_ACTIVE_POS = prove
 (`!k (p:num) av s ff (P:beal_prism_cx)
    b (j:num) g t x.
        beal_jets_fold_active k p av s ff P b j g t x ==> &0 <= t`,
  ASM_SMT_TAC[beal_jets_fold_active]);;

let BEAL_JETS_FOLD_ACTIVE_SHIFTS_OK = prove
 (`!k (p:num) av s ff (P:beal_prism_cx)
    b (j:num) g t x.
        beal_jets_fold_active k p av s ff P b j g t x
        ==> (!D (m:num). D IN beal_jets_fold_parts ff /\
                         m IN beal_jets_fold_shifts ff D
                         ==> m <= beal_jets_budget_shifts b)`,
  ASM_SMT_TAC[beal_jets_fold_active]);;

let BEAL_JETS_FOLD_ACTIVE_FLAT = prove
 (`!k (p:num) av s ff (P:beal_prism_cx)
    b (j:num) g t x.
        beal_jets_fold_active k p av s ff P b j g t x
        ==> (!D. D IN beal_jets_fold_parts ff
                 ==> beal_jets_strip_flat (g D) (beal_band_scale D x) t)`,
  ASM_SMT_TAC[beal_jets_fold_active]);;

let BEAL_JETS_FOLD_EVENTUALLY_ACTIVE = prove
 (`!k emb s v (P:beal_prism_cx)
    ff (j:num) x.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        &0 < x
        ==> eventually
             (\t. eventually
                   (\b. beal_jets_fold_active k (tr_arith_fin_place_res_prime k v) (emb v) s ff P b j
                          (\D. beal_jets_strip_rect b (beal_band_scale D x) t)
                          t x)
                   (beal_jets_ample (tr_arith_fin_place_res_prime k v)))
             at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  MP_TAC(ISPECL
   [`\z:beal_band#idx.
        (&j pow 2 *
         beal_jets_fold_collisions k (tr_arith_fin_place_res_prime k v) (emb v)
           s ff (P:beal_prism_cx) (FST z) (SND z)) /
        beal_band_lo (beal_band_scale (FST z) x)`;
    `(beal_jets_fold_parts ff) CROSS (beal_spectral_input_rows s)`]
   UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_CROSS; BEAL_SPECTRAL_INPUT_ROWS_FINITE;
               FORALL_PAIR_THM; IN_CROSS] THEN
  DISCH_THEN(X_CHOOSE_TAC `T1:real`) THEN
  EXISTS_TAC `max (&0) T1` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= t /\ T1 <= t` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[BEAL_JETS_AMPLE_EVENTUALLY] THEN
  MP_TAC(ISPECL
   [`\D:beal_band. beal_band_hi (beal_band_scale D x) * t`;
    `beal_jets_fold_parts ff`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `E:real`) THEN
  MP_TAC(ISPECL
   [`\z:beal_band#num. SND z`;
    `{D,m | D IN beal_jets_fold_parts ff /\ m IN beal_jets_fold_shifts ff D}`]
   UPPER_BOUND_FINITE_SET) THEN
  ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; FORALL_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  MAP_EVERY EXISTS_TAC [`E:real`; `M:num`; `0`] THEN
  X_GEN_TAC `b:beal_budget` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!D. D IN beal_jets_fold_parts ff
        ==> beal_jets_strip_flat
              (beal_jets_strip_rect b (beal_band_scale D x) t)
              (beal_band_scale D x) t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_STRIP_RECT_FLAT THEN
    EXISTS_TAC `tr_arith_fin_place_res_prime (k:complex ring) v` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `E:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_jets_fold_active] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LE_TRANS]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`D:beal_band`; `r:idx`] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_jets_strip_high] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_STRIP_FLAT_ON_BAND; BEAL_JETS_STRIP_RECT];
    ALL_TAC] THEN
  X_GEN_TAC `q:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_jets_strip_rect b (beal_band_scale D x) t q = t`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_STRIP_FLAT_OF_MEM THEN
    EXISTS_TAC `beal_band_scale D x` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`D:beal_band`; `r:idx`] o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `beal_band_scale D x` BEAL_BAND_POS) THEN
  UNDISCH_TAC `q IN beal_band_set (beal_band_scale D x)` THEN
  REWRITE_TAC[BEAL_BAND_MEM_IFF] THEN
  ABBREV_TAC `l = beal_band_lo (beal_band_scale D x)` THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `t * l:real` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `T1:real` THEN
    ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* the profile of an active piece is supported on the scaled piece *)
let BEAL_JB_MARK_ACTIVE_ON = prove
 (`!k (p:num) av s ff (P:beal_prism_cx) b (j:num) g t x D.
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D)) /\
        beal_jets_fold_active k p av s ff P b j g t x /\
        D IN beal_jets_fold_parts ff
        ==> beal_jets_strip_on (g D) (beal_band_scale D x) /\
            beal_jets_strip_ceil (g D) t /\ &0 <= t /\ &0 < x`,
  REWRITE_TAC[beal_jets_fold_active] THEN
  MESON_TAC[BEAL_JETS_STRIP_FLAT_ON_BAND; BEAL_JETS_STRIP_FLAT_CEIL]);;

let BEAL_JETS_FOLD_ACTIVE_SEPARATED = prove
 (`!k emb s v (P:beal_prism_cx)
    ff b (j:num) g t x.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D)) /\
        beal_jets_fold_active k (tr_arith_fin_place_res_prime k v) (emb v) s ff P b j g t x
        ==> pairwise (\D E. beal_jets_strip_disjoint (g D) (g E))
                     (beal_jets_fold_parts ff)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pairwise] THEN
  MAP_EVERY X_GEN_TAC [`D:beal_band`; `E:beal_band`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_jets_strip_on (g D) (beal_band_scale D x) /\
    beal_jets_strip_on (g E) (beal_band_scale E x) /\ &0 < x`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_JB_MARK_ACTIVE_ON]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_ON_DISJOINT THEN
  MAP_EVERY EXISTS_TAC
   [`b:beal_budget`; `beal_band_scale D x`; `beal_band_scale E x`] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`D:beal_band`; `E:beal_band`] o
    REWRITE_RULE[pairwise] o MATCH_MP BEAL_JETS_FOLD_DISJOINT) THEN
  ASM_SIMP_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
               BEAL_BAND_MEM_SCALE] THEN
  MESON_TAC[]);;

let BEAL_JETS_FOLD_ACTIVE_BOUND = prove
 (`!k emb s v (P:beal_prism_cx)
    ff b (j:num) g t x D.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D)) /\
        beal_jets_fold_active k (tr_arith_fin_place_res_prime k v) (emb v) s ff P b j g t x /\
        D IN beal_jets_fold_parts ff
        ==> beal_jets_strip_le (g D)
              (beal_jets_strip_rect b
                 (beal_band_scale
                    (beal_jets_base (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s)) x)
                 t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_jets_strip_on (g D) (beal_band_scale D x) /\
    beal_jets_strip_ceil (g D) t /\ &0 <= t /\ &0 < x`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_JB_MARK_ACTIVE_ON]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_STRIP_LE_RECT] THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_ON_MONO THEN
  EXISTS_TAC `beal_band_scale D x` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `D:beal_band` o MATCH_MP BEAL_JETS_FOLD_SUB) THEN
  ASM_SIMP_TAC[beal_band_le; SUBSET; BEAL_BAND_MEM_SCALE]);;

let BEAL_JETS_FOLD_ACTIVE_SIMPLE = prove
 (`!k emb s v (P:beal_prism_cx)
    ff b (j:num) g t x.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D)) /\
        beal_jets_fold_active k (tr_arith_fin_place_res_prime k v) (emb v) s ff P b j g t x
        ==> beal_jets_strip_simple (tr_arith_fin_place_res_prime k v)
              (beal_jets_strip_fsup (beal_jets_fold_parts ff) g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_MARK_SETUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_ACTIVE_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_ACTIVE_X_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  REWRITE_TAC[beal_jets_strip_simple] THEN
  EXISTS_TAC
   `beal_band_scale
      (beal_jets_base (tr_arith_fin_place_res_prime (k:complex ring) v)
                      (beal_spectral_input_band s)) x` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_jets_period; BEAL_BAND_LO_SCALE; BEAL_BAND_HI_SCALE;
                 BEAL_JETS_BASE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(GEN `D:beal_band` (SPEC_ALL BEAL_JETS_FOLD_ACTIVE_BOUND)) THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand)
     (ISPEC `b:beal_budget` BEAL_JETS_STRIP_FSUP_LE) o lhand o snd) THEN
  ASM_SIMP_TAC[BEAL_JETS_STRIP_RECT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_JETS_STRIP_LE_RECT; BEAL_JETS_STRIP_FSUP]);;

(* ------------------------------------------------------------------------- *)
(* Capacity.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* a batch lies under the main probe of its profile                          *)
(* (BEAL_JETS_FRAME_JOINT_LE at the batch)                                   *)
let BEAL_JB_MARK_BATCH_LE = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx) b tt ff si (j:num) g D r.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        beal_jets_strip b (g D)
        ==> beal_pc_probe_le
              (beal_jets_frame_batch L k s P b tt ff si j g D r)
              (beal_jets_frame_f tt si (g D))`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[beal_jets_frame_batch; beal_spectral_field; BEAL_JETS_FRAME_JOINT_LE;
              BEAL_JB_MARK_GROUP_FINITE; BEAL_JB_MARK_GROUP_SLOT]);;

let BEAL_JETS_FRAME_SUM_BATCH = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt ff si (j:num) g t x.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D)) /\
        beal_jets_fold_active k (tr_arith_fin_place_res_prime k v) (emb v) s ff P b j g t x
        ==> beal_pc_b_probe_cap L si
              (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                 (\r. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b))))
              (beal_jets_frame_mark L k (tr_arith_fin_place_res_prime k v) s P b tt
                 ff si j g) =
            sum (beal_jets_fold_parts ff)
                (\D. sum (beal_spectral_input_rows s)
                         (\r. beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
                                (beal_jets_frame_batch L k s P b tt ff si j g
                                   D r)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FRAME_REGROUP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_MARK_SETUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FOLD_ACTIVE_SIMPLE) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FOLD_ACTIVE_SEPARATED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!D r. D IN beal_jets_fold_parts ff
          ==> beal_pc_b_probe (L:beal_series) si
                (\i. ring_additive_group (beal_jets_frame_x tt i))
                (beal_jets_frame_batch L k s (P:beal_prism_cx) b tt ff
                   si j g D r) /\
              beal_pc_probe_le
                (beal_jets_frame_batch L k s P b tt ff si j g D r)
                (beal_jets_frame_f tt si (g D))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FRAME_BATCH; BEAL_JB_MARK_BATCH_LE]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_JETS_CAP_TUPLE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_SPECTRAL_INPUT_ROWS_FINITE; BEAL_JB_MARK_ALPHABET;
      BEAL_PC_B_PROBE_PULL; BEAL_PC_B_PROBE_FSUP;
      GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; BEAL_JETS_FRAME_LITERAL];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o rand o snd) THEN
  ASM_REWRITE_TAC[BEAL_SPECTRAL_INPUT_ROWS_FINITE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `r:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `beal_pc_b_probe_cap (L:beal_series) si
      (\i. ring_additive_group (beal_jets_frame_x tt i))
      (beal_pc_b_probe_fsup L si
         (\i. ring_additive_group (beal_jets_frame_x tt i))
         (beal_jets_fold_parts ff)
         (\D. beal_jets_frame_batch L k s (P:beal_prism_cx) b tt ff
                si j g D r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_FRAME_CAP_LIT THEN
    MAP_EVERY EXISTS_TAC [`(emb:(complex->bool)->complex->real) v`; `P:beal_prism_cx`;
      `beal_jets_strip_fsup (beal_jets_fold_parts ff)
                            (g:beal_band->real->real)`] THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_JETS_STRIP_FSUP];
      MATCH_MP_TAC BEAL_JETS_FRAME_LE_F_SUP THEN
      MAP_EVERY EXISTS_TAC
       [`k:complex ring`; `tr_arith_fin_place_res_prime (k:complex ring) v`;
        `(emb:(complex->bool)->complex->real) v`; `P:beal_prism_cx`; `b:beal_budget`]];
    MATCH_MP_TAC BEAL_JETS_FRAME_ADDITIVE_SPLIT THEN
    MAP_EVERY EXISTS_TAC
     [`k:complex ring`; `tr_arith_fin_place_res_prime (k:complex ring) v`;
      `(emb:(complex->bool)->complex->real) v`; `P:beal_prism_cx`;
      `b:beal_budget`; `g:beal_band->real->real`]] THEN
  ASM_SIMP_TAC[]);;

let BEAL_JETS_FRAME_CAP_BATCH = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt ff si (j:num) g t x D r.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D)) /\
        beal_jets_fold_active k (tr_arith_fin_place_res_prime k v) (emb v) s ff P b j g t x /\
        1 <= j /\ j <= 2 /\
        D IN beal_jets_fold_parts ff /\ r IN beal_spectral_input_rows s
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_batch L k s P b tt ff si j g D r) =
            &j * &(CARD (beal_jets_fold_group k s ff D r)) *
            (beal_band_len D * t) -
            (&j pow 2 / x) *
            (beal_band_width D *
             beal_jets_fold_collisions k (tr_arith_fin_place_res_prime k v) (emb v) s ff P D r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_MARK_SETUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jets_fold_active]) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:complex ring`;
    `tr_arith_fin_place_res_prime (k:complex ring) v`;
    `(emb:(complex->bool)->complex->real) v`; `P:beal_prism_cx`;
    `b:beal_budget`; `tt:beal_jb_mark_frame`; `si:beal_sector`; `j:num`;
    `beal_jb_order_lt:num#(complex->complex)->num#(complex->complex)->bool`;
    `beal_jets_fold_group k s ff D r`;
    `beal_jets_fold_channel (k:complex ring) (\x. x)`;
    `(g:beal_band->real->real) D`; `beal_band_scale D x`]
   BEAL_JETS_FRAME_CAP_JOINT) THEN
  ASM_SIMP_TAC[BEAL_JB_ORDER_LT; GSYM beal_jets_fold_collisions;
               GSYM beal_jets_frame_batch] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_JB_MARK_GROUP_FINITE; BEAL_JB_MARK_GROUP_SLOT;
      BEAL_JETS_FOLD_CHANNEL_INJ; BEAL_JETS_FOLD_GROUP_MEM];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`b:beal_budget`; `(g:beal_band->real->real) D`; `beal_band_scale D x`;
    `t:real`] BEAL_JETS_STRIP_FLAT_AREA) THEN
  ASM_SIMP_TAC[BEAL_BAND_LEN_SCALE; BEAL_BAND_WIDTH_SCALE] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let BEAL_JETS_FRAME_CAP_MARK = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt ff si (j:num) g t x.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        galois_extension (subfield_generated k {},k) I /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        (!D. D IN beal_jets_fold_parts ff ==> beal_jets_strip b (g D)) /\
        beal_jets_fold_active k (tr_arith_fin_place_res_prime k v) (emb v) s ff P b j g t x /\
        1 <= j /\ j <= 2
        ==> beal_pc_b_probe_cap L si
              (\i:I. beal_ix_pi_group (beal_spectral_input_rows s)
                 (\r. ring_additive_group
                        (beal_stap_mod_ring k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b))))
              (beal_jets_frame_mark L k (tr_arith_fin_place_res_prime k v) s P b tt
                 ff si j g) =
            &j * &(extension_degree (subfield_generated k {},k) I) *
            beal_band_len (beal_spectral_input_band s) * t -
            (&j pow 2 / x) *
            beal_jets_fold_loss k (tr_arith_fin_place_res_prime k v) (emb v) s ff P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FRAME_SUM_BATCH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_MARK_SETUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  REWRITE_TAC[beal_jets_fold_loss] THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:complex ring) v`;
    `beal_spectral_input_band s`; `ff:beal_fold`] BEAL_JETS_FOLD_SUM_LEN_P) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM SUM_RMUL; GSYM SUM_LMUL] THEN
  ASM_SIMP_TAC[GSYM SUM_SUB] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `D:beal_band` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_CAP_BATCH; SUM_SUB; BEAL_SPECTRAL_INPUT_ROWS_FINITE;
               SUM_LMUL; SUM_RMUL; BEAL_JETS_FOLD_GROUP_CARD] THEN
  REAL_ARITH_TAC);;

(* The type abbreviation of the proofs is removed again *)
remove_type_abbrev "beal_jb_mark_frame";;

type_invention_error := false;;
