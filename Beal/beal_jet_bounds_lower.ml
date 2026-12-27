(* ========================================================================= *)
(* The lower jet interface: the embedding for the markers that apply an      *)
(* inverse automorphism (beal_jets_emb), the property beal_jets_realized of  *)
(* a frame (ghost windows on global literals are the ordinary windows at     *)
(* shifted frequencies), and the two predicates beal_jets_available and      *)
(* beal_jets_lower.                                                          *)
(*                                                                           *)
(*   beal_jets_emb k e ta          the embedding (a complex embedding of k:  *)
(*                                 BEAL_JETS_EMB; BEAL_JETS_EMB_APPLY)       *)
(*   beal_jets_realized k v e kappa Z b tt                                   *)
(*                                 the frame tt is realized                  *)
(*                                 (unfolded: BEAL_JETS_REALIZED_IFF)        *)
(*   beal_jets_available (:B) (:I) k v e av P                                *)
(*                                 realizations for a fixed place and prism  *)
(*                                 (projection: BEAL_JETS_AVAILABLE_FRAME)   *)
(*   beal_jets_lower (:R) (:B) (:I) k                                        *)
(*                                 the lower jet interface                   *)
(*                                 (projection: BEAL_JETS_LOWER_PRISM)       *)
(* BEAL_JETS_REALIZED_IFF, BEAL_JETS_AVAILABLE_FRAME, BEAL_JETS_LOWER_PRISM  *)
(* are the three predicates unfolded, in the form in which they are applied. *)
(* BEAL_JETS_LOWER (Beal/beal_jets_lower.ml) and BEAL_JETS_AVAILABLE         *)
(* (Beal/beal_jet_bounds_bridge.ml) are theorems of other files about these  *)
(* predicates, not statements of this file.                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - THE PLACE DATUM. The embedding of k at the place v is DATA: a pair      *)
(*   (e,av) with beal_place_abs_emb k v e av (Beal/beal_lib_place_abs.ml: e  *)
(*   a ring homomorphism of k into the algebraic numbers, av an absolute     *)
(*   value on them above the residue prime of v, av (e x) = the absolute     *)
(*   value of v at x). Every statement is for every such pair. At the type   *)
(*   complex, for the field of the spectral inequality, e = \x. x and av =   *)
(*   emb v (BEAL_PLACE_ABS_EMB_ID).                                          *)
(* - beal_jets_emb k e ta is the branch x |-> e (ta^-1 x). A branch is a     *)
(*   complex embedding of k (Beal/beal_jets_prism.ml: it stands for          *)
(*   pbeal_cemb av o g): beal_jets_emb k e ta is the RESTRICTION to the      *)
(*   carrier of k of \x. e (inverse ta x) (the elements of                   *)
(*   complex_embeddings k are in EXTENSIONAL of the carrier), for ta in      *)
(*   group_carrier (galois_group (subfield_generated k {},k) I). The place v *)
(*   is not an argument (e carries it).                                      *)
(* - beal_jets_realized: the frame is tt (a frame over the series            *)
(*   beal_sm_series Z: its type is written out, the abbreviation beal_frame  *)
(*   being over a series on the type variables A, I). The predicate does not *)
(*   mention the prism. The slot of n and ta is the pair                     *)
(*   (n,beal_jets_emb k e ta); the ghost on the sector beal_cut_j c focused  *)
(*   to beal_cut_i c at floor zero is beal_pc_probe_focus (beal_sm_series Z) *)
(*   (beal_cut_j c) .. (beal_cut_i c) (vec 0); the value of the literals at  *)
(*   the residues of x is \z w. beal_jets_frame_literal tt z                 *)
(*   (beal_stap_mod_map k (p EXP beal_jets_budget_n b) (x z w)); ta^-1 . x   *)
(*   is \z w. inverse ta (x z w); p^n in the frequency is &p pow n.          *)
(* - The world of W, the integrality of x and beal_jets_strip b g are        *)
(*   hypotheses of the equivalence of beal_jets_realized (both sides of the  *)
(*   equivalence are normalized, so they do not weaken it).                  *)
(* - beal_jets_available and beal_jets_lower quantify over ALL scaled models *)
(*   (and beal_jets_lower over the prisms): over the types B, I of the       *)
(*   models and the type R of the ring of the prism. A HOL formula cannot    *)
(*   quantify over types, so the predicates have these types as PHANTOM      *)
(*   arguments (as beal_jb_jet_api_flag_overlap of                           *)
(*   Beal/beal_jet_bounds_jet_laws.ml): the definitions have set variables   *)
(*   bty:B->bool, ity:I->bool, rty:R->bool, which they do not use, and every *)
(*   use is at the universal sets. beal_jets_lower is: for every finite      *)
(*   place v and every place datum (e,av) at v there is a prism P for av     *)
(*   with beal_jets_available. (BEAL_JETS_LOWER gives it for every datum,    *)
(*   and the files above at the type complex need it for the datum of the    *)
(*   input.)                                                                 *)
(* - beal_jets_available: the validity of the budget, beal_jets_budget p b,  *)
(*   is a hypothesis.                                                        *)
(* - BEAL_JETS_EMB_APPLY holds on the carrier of k.                          *)
(* HOW A FILE ABOVE USES THEM. A theorem that uses the lower jet interface   *)
(* or an available prism has the hypothesis beal_jets_lower (:R) (:B) (:I)   *)
(* k, or beal_jets_available (:B) (:I) k v e av P with beal_place_abs_emb k  *)
(* v e av, at the types of the scaled models of its statement (R stays a     *)
(* type variable): beal_jets_lower in Beal/beal_jet_bounds_taper.ml,         *)
(* _sweep.ml, _frobenius.ml, _cover.ml, _flag_overlap.ml;                    *)
(* beal_jets_available in Beal/beal_jet_bounds_leaf.ml, _bridge.ml,          *)
(* _frobenius.ml. In a proof the prism of a place is from                    *)
(* BEAL_JETS_LOWER_PRISM at a datum of v (one exists:                        *)
(* BEAL_PLACE_ABS_EMB_EXISTS; at the type complex take the datum of the      *)
(* input), and the frame of a scaled model and a budget from                 *)
(* BEAL_JETS_AVAILABLE_FRAME. The hypothesis beal_jets_lower is discharged   *)
(* in Beal/beal_jet_bounds_local_jets.ml by the theorem BEAL_JETS_LOWER of   *)
(* Beal/beal_jets_lower.ml at the type R of the constructed prism.           *)
(* Inputs: Beal/beal_jet_bounds_frame.ml (frames, budgets, strips),          *)
(* Beal/beal_scaled_model_profile_realization.ml (beal_sm_realizes_profile), *)
(* Beal/beal_lib_place_abs.ml (the place datum).                             *)
(* Arithmetic priority: real. The natural-number binder n is annotated.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_frame.ml";;
needs "Beal/beal_scaled_model_profile_realization.ml";;
needs "Beal/beal_lib_place_abs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The embedding for markers that apply ta^-1.                               *)
(* ------------------------------------------------------------------------- *)

(* The branch x |-> e (ta^-1 x) *)
let beal_jets_emb = new_definition
 `beal_jets_emb (k:K ring) (e:K->complex) (ta:K->K) =
    RESTRICTION (ring_carrier k) (\x. e (inverse ta x))`;;

let BEAL_JETS_EMB_APPLY = prove
 (`!(k:K ring) (e:K->complex) ta x.
        x IN ring_carrier k ==> beal_jets_emb k e ta x = e (inverse ta x)`,
  SIMP_TAC[beal_jets_emb; RESTRICTION]);;

(* beal_jets_emb k e ta is a branch: a complex embedding of k *)
let BEAL_JETS_EMB = prove
 (`!(k:K ring) v e av ta.
        beal_place_abs_emb k v e av /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_jets_emb k e ta IN complex_embeddings k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM; beal_jets_emb;
              RESTRICTION_IN_EXTENSIONAL] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `(e:K->complex) o (inverse (ta:K->K))` THEN
  SIMP_TAC[RESTRICTION; o_THM] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:K ring` THEN
  ASM_SMT_TAC[GROUP_INV; GALOIS_GROUP; GALOIS_GROUP_RING_AUTOMORPHISM;
    ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
    BEAL_PLACE_ABS_EMB_HOM; algebraic_numbers;
    RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]);;

(* ------------------------------------------------------------------------- *)
(* Realized frames.                                                          *)
(* ------------------------------------------------------------------------- *)

(* Realized frames: ghost windows on global literals are the ordinary        *)
(* windows at shifted frequencies                                            *)
let beal_jets_realized = new_definition
 `beal_jets_realized
    (k:K ring) (v:K->bool) (e:K->complex) (kappa:real) (Z:beal_sm)
    (b:beal_budget)
    (tt:(beal_sm_iota->(idx)ring)#(beal_sm_iota->idx->idx)#
        (R->beal_sm_iota->idx)#
        (beal_sector->(real->real)->
         beal_sm_world->
         beal_sm_value->bool)#
        (num#(K->complex)->beal_sector->(real->real)->
         beal_sm_world->
         beal_sm_value->bool)) <=>
    !(n:num) ta g W c x.
        n <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_strip b g /\
        beal_pc_world (beal_sm_series Z) W /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x
        ==> (beal_pc_world_has W
               (beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
                  (\z. ring_additive_group (beal_jets_frame_x tt z))
                  (beal_jets_frame_ghost tt (n,beal_jets_emb k e ta)
                                         (beal_cut_j c) g)
                  (beal_cut_i c) (vec 0))
               (\z w. beal_jets_frame_literal tt z
                        (beal_stap_mod_map k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b)
                           (x z w))) <=>
             beal_sm_realizes_profile k Z W c
               (\r. g (r / (kappa *
                            &(tr_arith_fin_place_res_prime k v) pow n)))
               (\z w. inverse ta (x z w)))`;;

(* beal_jets_realized, unfolded *)
let BEAL_JETS_REALIZED_IFF = prove
 (`!(k:K ring) v e kappa (Z:beal_sm) b
    (tt:(beal_sm_iota->(idx)ring)#(beal_sm_iota->idx->idx)#
        (R->beal_sm_iota->idx)#
        (beal_sector->(real->real)->
         beal_sm_world->
         beal_sm_value->bool)#
        (num#(K->complex)->beal_sector->(real->real)->
         beal_sm_world->
         beal_sm_value->bool))
    (n:num) ta g W c x.
        beal_jets_realized k v e kappa Z b tt /\
        n <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_strip b g /\
        beal_pc_world (beal_sm_series Z) W /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x
        ==> (beal_pc_world_has W
               (beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
                  (\z. ring_additive_group (beal_jets_frame_x tt z))
                  (beal_jets_frame_ghost tt (n,beal_jets_emb k e ta)
                                         (beal_cut_j c) g)
                  (beal_cut_i c) (vec 0))
               (\z w. beal_jets_frame_literal tt z
                        (beal_stap_mod_map k
                           (tr_arith_fin_place_res_prime k v EXP
                            beal_jets_budget_n b)
                           (x z w))) <=>
             beal_sm_realizes_profile k Z W c
               (\r. g (r / (kappa *
                            &(tr_arith_fin_place_res_prime k v) pow n)))
               (\z w. inverse ta (x z w)))`,
  ASM_SMT_TAC[beal_jets_realized]);;

(* ------------------------------------------------------------------------- *)
(* The lower jet interface.                                                  *)
(* ------------------------------------------------------------------------- *)

(* Realizations for a fixed place and prism. The predicate quantifies over   *)
(* all scaled models: the types B, I are phantom arguments.                  *)
let beal_jets_available = new_definition
 `beal_jets_available (bty:B->bool) (ity:I->bool) (k:K ring) (v:K->bool)
                      (e:K->complex) (av:complex->real) (P:beal_prism) <=>
    !kappa (Z:beal_sm) b.
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b
        ==> ?tt. beal_jets_frame (beal_sm_series Z) k
                   (tr_arith_fin_place_res_prime k v) av P b tt /\
                 beal_jets_realized k v e kappa Z b tt`;;

(* beal_jets_available, unfolded *)
let BEAL_JETS_AVAILABLE_FRAME = prove
 (`!(k:K ring) v e av (P:beal_prism) kappa (Z:beal_sm) b.
        beal_jets_available (:B) (:I) k v e av P /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b
        ==> ?tt. beal_jets_frame (beal_sm_series Z) k
                   (tr_arith_fin_place_res_prime k v) av P b tt /\
                 beal_jets_realized k v e kappa Z b tt`,
  ASM_SMT_TAC[beal_jets_available]);;

(* The lower jet interface. It quantifies over the prisms and over all       *)
(* scaled models: the types R, B, I are phantom arguments.                   *)
let beal_jets_lower = new_definition
 `beal_jets_lower (rty:R->bool) (bty:B->bool) (ity:I->bool) (k:K ring) <=>
    !v e av.
        beal_place_abs_emb k v e av
        ==> ?P:beal_prism.
                beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
                beal_jets_available (:B) (:I) k v e av P`;;

(* beal_jets_lower, unfolded *)
let BEAL_JETS_LOWER_PRISM = prove
 (`!(k:K ring) v e av.
        beal_jets_lower (:R) (:B) (:I) k /\ beal_place_abs_emb k v e av
        ==> ?P:beal_prism.
                beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
                beal_jets_available (:B) (:I) k v e av P`,
  ASM_SMT_TAC[beal_jets_lower]);;

type_invention_error := false;;
