(* ========================================================================= *)
(* THE INTERFACE WITH REALIZED FRAMES. Budgets of any size exist; a frame    *)
(* of a scaled model is ready when the slope is positive and the frame is    *)
(* realized; an available prism gives ready frames with budgets of any       *)
(* size; the norms of the embeddings beal_jets_emb k e ta; the global        *)
(* values of a frame (the literal map on the global integers) and the push   *)
(* of world values with its supply rules; the shifted frequencies; and the   *)
(* bridge of a ready frame: a first-order jet supplied at a pushed global    *)
(* value is the ordinary window profile of the scaled model at the shifted   *)
(* frequency.                                                                *)
(*                                                                           *)
(*   beal_jets_ready k v e kappa Z b tt   the frame tt is ready              *)
(*                               (BEAL_JETS_READY_POS, _READY_REAL)          *)
(*   beal_jets_frame_global k p b tt i    the literal map on the global      *)
(*                               integers (BEAL_JETS_FRAME_GLOBAL: a ring    *)
(*                               homomorphism from the integers of k)        *)
(*   beal_jets_frame_push k p b tt x      the push of a world value in the   *)
(*                               global integers to the rings of the frame   *)
(*                               (BEAL_JETS_FRAME_PUSH: it is a value;       *)
(*                               _FRAME_PUSH_MUL, _ADD)                      *)
(*   beal_jets_freq k v kappa m           the shifted frequency              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The file is generic in the field: k:K ring. THE PLACE DATUM (header of  *)
(*   Beal/beal_jet_bounds_lower.ml): the embedding at the place v is a pair  *)
(*   (e,av) with beal_place_abs_emb k v e av, and every statement that       *)
(*   mentions beal_jets_emb k e ta or beal_jets_ready is for every such      *)
(*   pair; the prism P has                                                   *)
(*   beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P. At the type  *)
(*   complex, for an input s, the users take (e,av) = (\x. x, emb v)         *)
(*   (BEAL_PLACE_ABS_EMB_ID), the datum of Beal/beal_jet_bounds_clear.ml.    *)
(* - A scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z, its  *)
(*   series beal_sm_series Z (a series by BEAL_SM_SERIES); a frame of it is  *)
(*   tt with beal_jets_frame (beal_sm_series Z) k                            *)
(*   (tr_arith_fin_place_res_prime k v) av P b tt (the type of tt is that    *)
(*   of beal_jets_realized; in statements it is inferred). THE MODEL BLOCK   *)
(*   of hypotheses of the statements on beal_jets_ready:                     *)
(*       beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\  *)
(*       beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\        *)
(*       beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\            *)
(*       beal_jets_frame (beal_sm_series Z) k                                *)
(*                       (tr_arith_fin_place_res_prime k v) av P b tt /\     *)
(*       beal_jets_ready k v e kappa Z b tt                                  *)
(* - beal_jets_frame_global, beal_jets_frame_push and the five statements    *)
(*   BEAL_JETS_FRAME_PUSH_SMUL, _SUPPLY_SMUL, _SUPPLY_STAR, _SUPPLY_EXACT,   *)
(*   _SUPPLY_LIT use only the series: they are stated for an arbitrary       *)
(*   series L:beal_series and prime p with the frame block of                *)
(*   Beal/beal_jet_bounds_curved.ml. beal_jets_frame_global k p b tt i a is  *)
(*   the literal map at the class of a modulo p EXP beal_jets_budget_n b;    *)
(*   beal_jets_frame_push k p b tt x is                                      *)
(*   \i w. beal_jets_frame_global k p b tt i (x i w) for                     *)
(*   x:I->beal_pc_samples->K with integral values; multiples, products and   *)
(*   sums of global values are pointwise with ring_mul k, ring_add k (as     *)
(*   Beal/beal_jet_bounds_jet_laws.ml).                                      *)
(* - That a world supplies a value is beal_pc_world_supplies L X W c A x     *)
(*   (Beal/beal_jet_bounds_gate.ml) with X the family of the frame groups;   *)
(*   a tap is beal_pc_world_has_tap_mod L k W c t 0 x; the pull of a probe   *)
(*   along the literal map is the pull along beal_jets_frame_literal tt, a   *)
(*   probe on \i. ring_additive_group (beal_stap_mod_ring k (p EXP           *)
(*   beal_jets_budget_n b)); the classes of a value x are                    *)
(*   \i w. beal_stap_mod_map k (p EXP ..) (x i w).                           *)
(* - The Galois group is galois_group (subfield_generated k {},k) I; the     *)
(*   action of the inverse of ta on a value x is \z w. inverse ta (x z w)    *)
(*   (as in beal_jets_realized); the slot of m and ta is                     *)
(*   (m,beal_jets_emb k e ta); the norm of a value of a branch is av of the  *)
(*   complex number (Beal/beal_jets_prism.ml), so in BEAL_JETS_DISCR_NORM    *)
(*   the norm of the discriminant is                                         *)
(*   av (Cx (real_of_int (number_field_discriminant k))) and its absolute    *)
(*   value at v is tr_arith_fin_place_abv k v (ring_of_int k                 *)
(*   (number_field_discriminant k)).                                         *)
(* - That k is a Galois extension of the rationals (BEAL_JETS_EMB_SURJ) is   *)
(*   galois_extension (subfield_generated k {},k) I; that beal_jets_emb k e  *)
(*   is injective and surjective is written out, the branches being          *)
(*   complex_embeddings k.                                                   *)
(* - THE PROFILE LAWS (BEAL_JETS_READY_OF_REALIZES_PROFILE,                  *)
(*   _READY_REALIZES_PROFILE): the statements have the typing only; their    *)
(*   proofs take the window laws of Z from the profile laws                  *)
(*   (BEAL_PROFILES_LAWS of Beal/beal_profile_existence.ml, which is loaded  *)
(*   by the needs line below; no load cycle: its needs closure has no file   *)
(*   of the jet bounds or of the jets).                                      *)
(*   BEAL_JETS_READY_OF_REALIZES_PROFILE_OF_LAWS and                         *)
(*   BEAL_JETS_READY_REALIZES_PROFILE_OF_LAWS are the same statements with   *)
(*   the explicit hypothesis beal_sm_window_laws k v kappa Z; the two above  *)
(*   follow from them with BEAL_PROFILES_LAWS.                               *)
(* - BEAL_JETS_EXISTS_BUDGET has the hypothesis prime p; in                  *)
(*   BEAL_JETS_AVAILABLE the prime is that of the place datum, and the       *)
(*   frame predicate is part of the conclusion.                              *)
(* - The integrality of the global values x and of a is a hypothesis         *)
(*   wherever a value is pushed; BEAL_JETS_READY_IFF_REALIZES_PROFILE has    *)
(*   the world as in beal_jets_realized.                                     *)
(* - BEAL_JETS_READY_TYPED, _READY_FLOOR: stated for every f, without the    *)
(*   hypothesis beal_jets_ready.                                             *)
(* - BEAL_JETS_EMB_NORM: x in the carrier of k.                              *)
(* Inputs: Beal/beal_jet_bounds_lower.ml (beal_jets_emb,                     *)
(* beal_jets_realized, beal_jets_available), Beal/beal_jet_bounds_gate.ml    *)
(* (beal_pc_world_supplies and its rules; through it jets and frames),       *)
(* Beal/beal_scaled_model_profile_closure.ml (beal_sm_realizes_profile and   *)
(* its closure rules; through it the sector taps with residues),             *)
(* Beal/beal_profile_existence.ml (the profile laws: BEAL_PROFILES_LAWS).    *)
(* The proofs. BEAL_JETS_EMB_INJ: through the injectivity of e on the field  *)
(* and the inverse of a permutation of the carrier; BEAL_JETS_EMB_SURJ: by   *)
(* counting (the image of the Galois group under beal_jets_emb k e is a      *)
(* subset of the complex embeddings of the same cardinal:                    *)
(* GALOIS_EXTENSION_EQ_CARD, COMPLEX_EMBEDDINGS_HAS_SIZE); the supply rules  *)
(* from the rules of beal_pc_world_supplies of Beal/beal_jet_bounds_gate.ml  *)
(* and the laws of the probe calculus. Auxiliary lemma:                      *)
(* BEAL_PC_WORLD_SUPPLIES_NORMAL (a supplied value lives in a world of the   *)
(* series and is typed).                                                     *)
(* Arithmetic priority: real. The natural-number binders s, n, m are         *)
(* annotated; p is fixed by the predicates or annotated.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 34 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_lower.ml";;
needs "Beal/beal_jet_bounds_gate.ml";;
needs "Beal/beal_scaled_model_profile_closure.ml";;
needs "Beal/beal_profile_existence.ml";;      (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Choosing the budget.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_EXISTS_BUDGET = prove
 (`!(p:num) E (s:num) (n:num).
        prime p
        ==> ?b. beal_jets_budget p b /\
                E <= beal_jets_budget_energy b /\
                s <= beal_jets_budget_shifts b /\
                n <= beal_jets_budget_n b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log(&p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_LOG_PRIME_POS]; ALL_TAC] THEN
  MP_TAC(SPEC `(&p pow s * max E (&1)) / log(&p)` REAL_ARCH_SIMPLE) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
  ABBREV_TAC `mm = p EXP d * FACT d` THEN
  SUBGOAL_THEN `1 <= mm` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_EQ_0; EXP_EQ_0; FACT_NZ; PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:num. x <= 4 + n + d ==> x <= mm * (4 + n + d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `1 * (4 + n + d)` THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL; MULT_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `(max E (&1),(s:num),mm * (4 + n + d))` THEN
  REWRITE_TAC[beal_jets_budget; BEAL_JETS_BUDGET_CLAUSES; LE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      EXPAND_TAC "mm" THEN CONV_TAC NUMBER_RULE];
    REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

(* A ready frame: the interface with realized frames (the slope is positive  *)
(* and the frame is realized)                                                *)
let beal_jets_ready = new_definition
 `beal_jets_ready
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
    &0 < kappa /\ beal_jets_realized k v e kappa Z b tt`;;

let BEAL_JETS_READY_POS = prove
 (`!(k:K ring) v e kappa (Z:beal_sm) b
    (tt:(beal_sm_iota->(idx)ring)#(beal_sm_iota->idx->idx)#
        (R->beal_sm_iota->idx)#
        (beal_sector->(real->real)->
         beal_sm_world->
         beal_sm_value->bool)#
        (num#(K->complex)->beal_sector->(real->real)->
         beal_sm_world->
         beal_sm_value->bool)).
        beal_jets_ready k v e kappa Z b tt ==> &0 < kappa`,
  SIMP_TAC[beal_jets_ready]);;

let BEAL_JETS_READY_REAL = prove
 (`!(k:K ring) v e kappa (Z:beal_sm) b
    (tt:(beal_sm_iota->(idx)ring)#(beal_sm_iota->idx->idx)#
        (R->beal_sm_iota->idx)#
        (beal_sector->(real->real)->
         beal_sm_world->
         beal_sm_value->bool)#
        (num#(K->complex)->beal_sector->(real->real)->
         beal_sm_world->
         beal_sm_value->bool)).
        beal_jets_ready k v e kappa Z b tt
        ==> beal_jets_realized k v e kappa Z b tt`,
  SIMP_TAC[beal_jets_ready]);;

(* An available prism gives ready frames of the scaled model with budgets    *)
(* of any size                                                               *)
let BEAL_JETS_AVAILABLE = prove
 (`!(k:K ring) v e av (P:beal_prism) kappa (Z:beal_sm) E (s:num) (n:num).
        beal_place_abs_emb k v e av /\
        beal_jets_available (:B) (:I) k v e av P /\
        beal_sm_scaled_model k v kappa Z /\ &0 < kappa
        ==> ?b tt. beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
                   beal_jets_frame (beal_sm_series Z) k
                     (tr_arith_fin_place_res_prime k v) av P b tt /\
                   beal_jets_ready k v e kappa Z b tt /\
                   E <= beal_jets_budget_energy b /\
                   s <= beal_jets_budget_shifts b /\
                   n <= beal_jets_budget_n b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `E:real`; `s:num`; `n:num`]
   BEAL_JETS_EXISTS_BUDGET) THEN
  ASM_SMT_TAC[BEAL_JETS_AVAILABLE_FRAME; beal_jets_ready;
    TR_ARITH_FIN_PLACE_RES_PRIME; BEAL_PLACE_ABS_EMB_NUMBER_FIELD;
    BEAL_PLACE_ABS_EMB_FIN_PLACE]);;

(* ------------------------------------------------------------------------- *)
(* Embeddings.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_EMB_NORM = prove
 (`!(k:K ring) v e av ta x.
        beal_place_abs_emb k v e av /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        x IN ring_carrier k
        ==> av (beal_jets_emb k e ta x) =
            tr_arith_fin_place_abv k v (inverse ta x)`,
  ASM_SIMP_TAC[BEAL_JETS_EMB_APPLY; BEAL_PLACE_ABS_EMB_NORM; GALOIS_GROUP;
    IN_ELIM_THM; PERMUTES_INVERSE; PERMUTES_IN_IMAGE]);;

let BEAL_JETS_DISCR_NORM = prove
 (`!(k:K ring) v e av.
        beal_place_abs_emb k v e av
        ==> av (Cx (real_of_int (number_field_discriminant k))) =
            tr_arith_fin_place_abv k v
              (ring_of_int k (number_field_discriminant k))`,
  ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_HOM; BEAL_PLACE_ABS_EMB_NORM; RING_OF_INT;
    RING_HOMOMORPHISM_RING_OF_INT; algebraic_numbers;
    RING_OF_INT_SUBRING_GENERATED; COMPLEX_RING_OF_INT]);;

(* beal_jets_emb k e is injective on the Galois group *)
let BEAL_JETS_EMB_INJ = prove
 (`!(k:K ring) v e av ta ta'.
        beal_place_abs_emb k v e av /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        ta' IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_emb k e ta = beal_jets_emb k e ta'
        ==> ta = ta'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\ (e:K->complex) x = e y
          ==> x = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM; ring_monomorphism;
     FIELD_IMP_NONTRIVIAL_RING; FIELD_ALGEBRAIC_NUMBERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ta:K->K) permutes ring_carrier k /\ (ta':K->K) permutes ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(ta:K->K) IN
      group_carrier (galois_group (subfield_generated k {},k) I)` THEN
    UNDISCH_TAC
     `(ta':K->K) IN
      group_carrier (galois_group (subfield_generated k {},k) I)` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `inverse (ta:K->K) = inverse (ta':K->K)` MP_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[PERMUTES_INVERSE_INVERSE]] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:K` THEN
  ASM_CASES_TAC `(x:K) IN ring_carrier k` THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE; BEAL_JETS_EMB_APPLY; PERMUTES_INVERSE];
    ASM_SMT_TAC[permutes; PERMUTES_INVERSE]]);;

(* beal_jets_emb k e is surjective onto the branches *)
let BEAL_JETS_EMB_SURJ = prove
 (`!(k:K ring) v e av sg.
        beal_place_abs_emb k v e av /\
        galois_extension (subfield_generated k {},k) I /\
        sg IN complex_embeddings k
        ==> ?ta. ta IN group_carrier
                   (galois_group (subfield_generated k {},k) I) /\
                 beal_jets_emb k e ta = sg`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  SUBGOAL_THEN
   `IMAGE (\ta:K->K. beal_jets_emb (k:K ring) e ta)
          (group_carrier (galois_group (subfield_generated k {},k) I)) =
    complex_embeddings k`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; BEAL_JETS_EMB];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_EMB_INJ THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `e:K->complex`; `av:complex->real`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Global values.                                                            *)
(* ------------------------------------------------------------------------- *)

(* The literal map on the global integers *)
let beal_jets_frame_global = new_definition
 `beal_jets_frame_global (k:K ring) (p:num) (b:beal_budget) (tt:beal_frame) =
    \(i:I) (a:K).
        beal_jets_frame_literal tt i
          (beal_stap_mod_map k (p EXP beal_jets_budget_n b) a)`;;

(* A ring homomorphism from the integers of k to the rings of the frame *)
let BEAL_JETS_FRAME_GLOBAL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_prism k p av P /\ beal_jets_frame L k p av P b tt
        ==> !i. ring_homomorphism
                 (ring_of_integers k,beal_jets_frame_x tt i)
                 (beal_jets_frame_global k p b tt i)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  SUBGOAL_THEN
   `beal_jets_frame_global (k:K ring) p b (tt:beal_frame) i =
    beal_jets_frame_literal tt i o
    beal_stap_mod_map k (p EXP beal_jets_budget_n b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_jets_frame_global; FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `beal_stap_mod_ring (k:K ring) (p EXP beal_jets_budget_n b)` THEN
  ASM_SMT_TAC[BEAL_STAP_MOD_MAP; BEAL_JETS_FRAME_LITERAL]);;

(* The push of a world value in the global integers to the rings of the      *)
(* frame                                                                     *)
let beal_jets_frame_push = new_definition
 `beal_jets_frame_push (k:K ring) (p:num) (b:beal_budget) (tt:beal_frame)
                       (x:I->(A,I)beal_pc_samples->K) =
    \i w. beal_jets_frame_global k p b tt i (x i w)`;;

(* The push of an integral value is a value in the rings of the frame *)
let BEAL_JETS_FRAME_PUSH = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) x.
        beal_jets_prism k p av P /\ beal_jets_frame L k p av P b tt /\
        (!i w. x i w IN ring_carrier (ring_of_integers k))
        ==> beal_pc_val (\i. ring_carrier (beal_jets_frame_x tt i))
                        (beal_jets_frame_push k p b tt x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_val; beal_jets_frame_push] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FRAME_GLOBAL) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let BEAL_JETS_FRAME_PUSH_MUL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) x y.
        beal_jets_prism k p av P /\ beal_jets_frame L k p av P b tt /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        (!i w. y i w IN ring_carrier (ring_of_integers k))
        ==> beal_jets_frame_push k p b tt
              (\i w. ring_mul k (x i w) (y i w)) =
            (\i w. ring_mul (beal_jets_frame_x tt i)
                     (beal_jets_frame_push k p b tt x i w)
                     (beal_jets_frame_push k p b tt y i w))`,
  REWRITE_TAC[beal_jets_frame_push; FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_GLOBAL; ring_homomorphism; RING_OF_INTEGERS]);;

let BEAL_JETS_FRAME_PUSH_ADD = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) x y.
        beal_jets_prism k p av P /\ beal_jets_frame L k p av P b tt /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        (!i w. y i w IN ring_carrier (ring_of_integers k))
        ==> beal_jets_frame_push k p b tt
              (\i w. ring_add k (x i w) (y i w)) =
            (\i w. ring_add (beal_jets_frame_x tt i)
                     (beal_jets_frame_push k p b tt x i w)
                     (beal_jets_frame_push k p b tt y i w))`,
  REWRITE_TAC[beal_jets_frame_push; FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_GLOBAL; ring_homomorphism; RING_OF_INTEGERS]);;

let BEAL_JETS_FRAME_PUSH_SMUL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) x a.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        a IN ring_carrier (ring_of_integers k)
        ==> beal_jets_frame_push k p b tt (\i w. ring_mul k a (x i w)) =
            (\i w. ring_mul (beal_jets_frame_x tt i)
                     (beal_jets_frame_global k p b tt i a)
                     (beal_jets_frame_push k p b tt x i w))`,
  REWRITE_TAC[beal_jets_frame_push; FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_GLOBAL; ring_homomorphism; RING_OF_INTEGERS]);;

(* A supplied value lives in a world of the series and is typed (the focus   *)
(* of a probe is a normalized probe)                                         *)
let BEAL_PC_WORLD_SUPPLIES_NORMAL = prove
 (`!(L:beal_series) X W c P x.
        beal_pc_series L /\ beal_pc_b_probe L (beal_cut_j c) X P /\
        beal_pc_world_supplies L X W c P x
        ==> beal_pc_world L W /\ beal_pc_val (\i. group_carrier (X i)) x`,
  ASM_SMT_TAC[beal_pc_world_supplies; beal_pc_world_has; BEAL_PC_PROBE_NORMAL;
    BEAL_PC_PROBE_FOCUS; BEAL_PC_B_PROBE_RAW]);;

let BEAL_JETS_FRAME_SUPPLY_SMUL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W c A
    x a.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_pc_b_probe L (beal_cut_j c)
          (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        beal_pc_b_probe_stable L (beal_cut_j c) (beal_jets_frame_x tt) A /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        a IN ring_carrier (ring_of_integers k) /\
        beal_pc_world_supplies L
          (\i. ring_additive_group (beal_jets_frame_x tt i)) W c A
          (beal_jets_frame_push k p b tt x)
        ==> beal_pc_world_supplies L
              (\i. ring_additive_group (beal_jets_frame_x tt i)) W c A
              (beal_jets_frame_push k p b tt (\i w. ring_mul k a (x i w)))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_PUSH_SMUL] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `beal_jets_frame_x (tt:beal_frame)`;
    `W:beal_pc_world`; `c:beal_cut`; `A:beal_probe`;
    `beal_jets_frame_push (k:K ring) p b (tt:beal_frame) x`;
    `\i:I. beal_jets_frame_global (k:K ring) p b (tt:beal_frame) i a`]
   BEAL_PC_WORLD_SUPPLIES_MUL_CONST) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FRAME_GLOBAL) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let BEAL_JETS_FRAME_SUPPLY_STAR = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W c A
    x a.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_pc_b_probe L (beal_cut_j c)
          (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        a IN ring_carrier (ring_of_integers k) /\
        beal_pc_world_supplies L
          (\i. ring_additive_group (beal_jets_frame_x tt i)) W c
          (beal_jets_coeff_star L (beal_cut_j c) (beal_jets_frame_x tt)
             (beal_jets_frame_c tt) (beal_jets_prism_of P a) A)
          (beal_jets_frame_push k p b tt x)
        ==> beal_pc_world_supplies L
              (\i. ring_additive_group (beal_jets_frame_x tt i)) W c A
              (beal_jets_frame_push k p b tt (\i w. ring_mul k a (x i w)))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  SUBGOAL_THEN
   `beal_jets_prism_of (P:beal_prism) (a:K) IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_PRISM_OF) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    `W:beal_pc_world`; `c:beal_cut`; `A:beal_probe`;
    `beal_jets_coeff_act (beal_jets_frame_x (tt:beal_frame))
       (beal_jets_frame_c tt) (beal_jets_prism_of (P:beal_prism) (a:K))`;
    `beal_jets_frame_push (k:K ring) p b (tt:beal_frame)
       (x:I->(A,I)beal_pc_samples->K)`] BEAL_PC_WORLD_SUPPLIES_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_jets_coeff_star; beal_jets_coeff_act;
     BEAL_JB_COEFFICIENTS_MUL_HOM; BEAL_JETS_COEFF_REP];
    DISCH_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_SUPPLIES_CONGR THEN
  EXISTS_TAC
   `\(i:I) (w:(A,I)beal_pc_samples).
        beal_jets_coeff_act (beal_jets_frame_x (tt:beal_frame))
          (beal_jets_frame_c tt) (beal_jets_prism_of (P:beal_prism) (a:K)) i
          (beal_jets_frame_push (k:K ring) p b tt x i w)` THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_FRAME_PUSH THEN
    MAP_EVERY EXISTS_TAC
     [`L:beal_series`; `av:complex->real`; `P:beal_prism`] THEN
    ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_PUSH_SMUL] THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:K` o MATCH_MP BEAL_JETS_FRAME_COMPATIBLE) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; beal_jets_coeff_act; beal_jets_frame_global]);;

let BEAL_JETS_FRAME_SUPPLY_EXACT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W c A
    x t.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_pc_b_probe L (beal_cut_j c)
          (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        beal_pc_b_probe_ceil L (beal_cut_j c)
          (\i. ring_additive_group (beal_jets_frame_x tt i)) A t /\
        beal_pc_world_has_tap_mod L k W c t 0 x
        ==> beal_pc_world_supplies L
              (\i. ring_additive_group (beal_jets_frame_x tt i)) W c A
              (beal_jets_frame_push k p b tt x)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  REWRITE_TAC[beal_pc_world_supplies] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_pc_probe_mask (L:beal_series) (beal_cut_i c)
      (\i. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i))
      (beal_cut_j c) (vec 0) (beal_cone_up t)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[beal_jets_frame_push] THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT THEN
    ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
      BEAL_JETS_FRAME_GLOBAL];
    ASM_SMT_TAC[beal_pc_probe_mask; BEAL_PC_PROBE_FOCUS_MONO; BEAL_CUT_LE;
      BEAL_PC_PROBE_TAP; BEAL_PC_B_PROBE_RAW; beal_pc_b_probe_ceil]]);;

let BEAL_JETS_FRAME_SUPPLY_LIT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) W c A
    x.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_pc_b_probe L (beal_cut_j c)
          (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed L W (beal_cut_i c) x /\
        beal_pc_world_at L W (vec 0) x /\
        beal_pc_world_supplies L
          (\i. ring_additive_group (beal_jets_frame_x tt i)) W c A
          (beal_jets_frame_push k p b tt x)
        ==> beal_pc_world_supplies L
              (\i. ring_additive_group
                     (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              W c
              (beal_pc_b_probe_pull L (beal_cut_j c)
                 (\i. ring_additive_group
                        (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 A (beal_jets_frame_literal tt))
              (\i w. beal_stap_mod_map k (p EXP beal_jets_budget_n b)
                       (x i w))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`;
    `\i:I. ring_additive_group
             (beal_stap_mod_ring (k:K ring) (p EXP beal_jets_budget_n b))`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    `W:beal_pc_world`; `c:beal_cut`; `A:beal_probe`;
    `beal_jets_frame_literal (tt:beal_frame)`;
    `\(i:I) (w:(A,I)beal_pc_samples).
        beal_stap_mod_map (k:K ring) (p EXP beal_jets_budget_n b)
          ((x:I->(A,I)beal_pc_samples->K) i w)`]
   BEAL_PC_WORLD_SUPPLIES_PULL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_LIT];
    DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_SUPPLIES_BOT; BEAL_PC_WORLD_HAS_TAP;
     beal_pc_val; RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN;
     BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP;
     BEAL_PC_WORLD_SUPPLIES_NORMAL];
    FIRST_X_ASSUM(MP_TAC o check
     (free_in `beal_jets_frame_push (k:K ring) p b (tt:beal_frame)
                 (x:I->(A,I)beal_pc_samples->K)` o concl)) THEN
    REWRITE_TAC[beal_jets_frame_push; beal_jets_frame_global]]);;

(* ------------------------------------------------------------------------- *)
(* Shifted frequencies.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_jets_freq = new_definition
 `beal_jets_freq (k:K ring) (v:K->bool) (kappa:real) (m:num) =
    kappa * &(tr_arith_fin_place_res_prime k v) pow m`;;

let BEAL_JETS_FREQ_ZERO = prove
 (`!(k:K ring) v kappa. beal_jets_freq k v kappa 0 = kappa`,
  REWRITE_TAC[beal_jets_freq; real_pow; REAL_MUL_RID]);;

let BEAL_JETS_FREQ_POS = prove
 (`!(k:K ring) v kappa (m:num).
        number_field k /\ v IN tr_arith_fin_place k /\ &0 < kappa
        ==> &0 < beal_jets_freq k v kappa m`,
  ASM_SMT_TAC[beal_jets_freq; REAL_LT_MUL; REAL_POW_LT;
    TR_ARITH_FIN_PLACE_RES_PRIME_POS]);;

let BEAL_JETS_SCALED_WIN = prove
 (`!(k:K ring) v kappa b (m:num) g.
        number_field k /\ v IN tr_arith_fin_place k /\ &0 < kappa /\
        beal_jets_strip b g
        ==> beal_prof_window (&0) (\r. g (r / beal_jets_freq k v kappa m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&0`; `g:real->real`; `inv(beal_jets_freq (k:K ring) v kappa m)`]
   BEAL_PROF_WINDOW_DILATE) THEN
  REWRITE_TAC[real_div] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [REAL_MUL_SYM] THEN
  ASM_SMT_TAC[BEAL_JETS_STRIP_WIN; REAL_LT_INV; BEAL_JETS_FREQ_POS]);;

(* ------------------------------------------------------------------------- *)
(* Ready frames: the bridge between jets and window profiles.                *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_READY_IFF_REALIZES_PROFILE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt W c (m:num) ta
    g x.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        m <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_strip b g /\
        beal_pc_world (beal_sm_series Z) W /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x
        ==> (beal_pc_world_supplies (beal_sm_series Z)
               (\z. ring_additive_group (beal_jets_frame_x tt z)) W c
               (beal_jets_frame_jet (beal_sm_series Z) k P b tt (beal_cut_j c)
                  (m,beal_jets_emb k e ta) 1 g)
               (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b
                  tt x) <=>
             beal_sm_realizes_profile k Z W c
               (\r. g (r / beal_jets_freq k v kappa m))
               (\z w. inverse ta (x z w)))`,
  ASM_SIMP_TAC[BEAL_JETS_READY_REAL; beal_pc_world_supplies;
    BEAL_JETS_FRAME_ONE_EQ_GHOST; BEAL_JETS_SLOT; BEAL_SM_SERIES;
    BEAL_JETS_EMB; beal_jets_frame_push; beal_jets_frame_global;
    beal_jets_freq; BEAL_JETS_REALIZED_IFF]);;

(* No hypothesis beal_jets_ready is needed *)
let BEAL_JETS_READY_TYPED = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f ta x.
        beal_sm_scaled_model k v kappa Z /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_sm_realizes_profile k Z W c f (\z w. inverse ta (x z w))
        ==> beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!y:K. (ta:K->K) (inverse ta y) = y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [GALOIS_GROUP]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[PERMUTES_INVERSES];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_REALIZES_PROFILE_TYPED) THEN
  DISCH_THEN(MP_TAC o ISPEC `\(z:beal_sm_iota) (y:K). (ta:K->K) y` o
    MATCH_MP BEAL_PC_WORLD_TYPED_MAP) THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* No hypothesis beal_jets_ready is needed *)
let BEAL_JETS_READY_FLOOR = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f ta x.
        beal_sm_scaled_model k v kappa Z /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_sm_realizes_profile k Z W c f (\z w. inverse ta (x z w))
        ==> beal_pc_world_at (beal_sm_series Z) W (vec 0) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!y:K. (ta:K->K) (inverse ta y) = y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [GALOIS_GROUP]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[PERMUTES_INVERSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`; `(vec 0):real^2`;
    `\(z:beal_sm_iota) (w:beal_sm_samples). inverse (ta:K->K) (x z w)`;
    `\(z:beal_sm_iota) (y:K). (ta:K->K) y`] BEAL_PC_WORLD_AT_MAP) THEN
  ASM_SIMP_TAC[ETA_AX; BEAL_SM_SERIES; BEAL_SM_REALIZES_PROFILE_WORLD;
    BEAL_SM_REALIZES_PROFILE_FLOOR]);;

(* BEAL_JETS_READY_OF_REALIZES_PROFILE in the hypothesis form: the window    *)
(* laws of the model are a hypothesis                                        *)
let BEAL_JETS_READY_OF_REALIZES_PROFILE_OF_LAWS = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt W c (m:num) ta
    g f x.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        m <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_strip b g /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        beal_sm_realizes_profile k Z W c f (\z w. inverse ta (x z w)) /\
        beal_prof_window (&0) f /\
        (!r. &0 < r ==> g r <= f (beal_jets_freq k v kappa m * r))
        ==> beal_pc_world_supplies (beal_sm_series Z)
              (\z. ring_additive_group (beal_jets_frame_x tt z)) W c
              (beal_jets_frame_jet (beal_sm_series Z) k P b tt (beal_cut_j c)
                 (m,beal_jets_emb k e ta) 1 g)
              (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b
                 tt x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_READY_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_FIN_PLACE) THEN
  ASM_SIMP_TAC[BEAL_JETS_READY_IFF_REALIZES_PROFILE;
    BEAL_SM_REALIZES_PROFILE_WORLD; BEAL_JETS_READY_TYPED;
    BEAL_JETS_READY_FLOOR] THEN
  MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_MONO THEN
  MAP_EVERY EXISTS_TAC [`v:K->bool`; `kappa:real`; `f:real->real`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_WINDOW_TO_RADIAL];
    ASM_SIMP_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_JETS_SCALED_WIN];
    ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_LMUL; BEAL_JETS_FREQ_POS]]);;

(* The window laws of the model come from BEAL_PROFILES_LAWS *)
let BEAL_JETS_READY_OF_REALIZES_PROFILE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt W c (m:num) ta
    g f x.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        m <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_strip b g /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        beal_sm_realizes_profile k Z W c f (\z w. inverse ta (x z w)) /\
        beal_prof_window (&0) f /\
        (!r. &0 < r ==> g r <= f (beal_jets_freq k v kappa m * r))
        ==> beal_pc_world_supplies (beal_sm_series Z)
              (\z. ring_additive_group (beal_jets_frame_x tt z)) W c
              (beal_jets_frame_jet (beal_sm_series Z) k P b tt (beal_cut_j c)
                 (m,beal_jets_emb k e ta) 1 g)
              (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b
                 tt x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_READY_OF_REALIZES_PROFILE_OF_LAWS) THEN
  ASM_SMT_TAC[BEAL_PROFILES_LAWS]);;

(* BEAL_JETS_READY_REALIZES_PROFILE in the hypothesis form: the window laws  *)
(* of the model are a hypothesis                                             *)
let BEAL_JETS_READY_REALIZES_PROFILE_OF_LAWS = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt W c (m:num) ta
    g f x.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        m <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_strip b g /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x /\
        beal_pc_world_supplies (beal_sm_series Z)
          (\z. ring_additive_group (beal_jets_frame_x tt z)) W c
          (beal_jets_frame_jet (beal_sm_series Z) k P b tt (beal_cut_j c)
             (m,beal_jets_emb k e ta) 1 g)
          (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b
             tt x) /\
        beal_prof_window (&0) f /\
        (!r. &0 < r ==> f (beal_jets_freq k v kappa m * r) <= g r)
        ==> beal_sm_realizes_profile k Z W c f (\z w. inverse ta (x z w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_READY_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `beal_pc_world (beal_sm_series (Z:beal_sm)) W` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (MESON[BEAL_PC_WORLD_SUPPLIES_NORMAL]
     `!(L:beal_series) X W c P x.
        beal_pc_world_supplies L X W c P x
        ==> beal_pc_series L /\ beal_pc_b_probe L (beal_cut_j c) X P
            ==> beal_pc_world L W`)) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC BEAL_JETS_FRAME_JET THEN
    MAP_EVERY EXISTS_TAC
     [`tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`] THEN
    ASM_SMT_TAC[BEAL_JETS_SLOT; BEAL_JETS_EMB];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_READY_IFF_REALIZES_PROFILE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_SM_REALIZES_PROFILE_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`v:K->bool`; `kappa:real`;
    `\r. (g:real->real) (r / beal_jets_freq (k:K ring) v kappa m)`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_JETS_SCALED_WIN];
    ASM_SMT_TAC[BEAL_PROF_WINDOW_TO_RADIAL];
    ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_LMUL; BEAL_JETS_FREQ_POS]]);;

(* The window laws of the model come from BEAL_PROFILES_LAWS *)
let BEAL_JETS_READY_REALIZES_PROFILE = prove
 (`!(k:K ring) v e av kappa (Z:beal_sm) (P:beal_prism) b tt W c (m:num) ta
    g f x.
        beal_place_abs_emb k v e av /\ beal_sm_scaled_model k v kappa Z /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k
          (tr_arith_fin_place_res_prime k v) av P b tt /\
        beal_jets_ready k v e kappa Z b tt /\
        m <= beal_jets_budget_shifts b /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        beal_jets_strip b g /\
        (!z w. x z w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x /\
        beal_pc_world_supplies (beal_sm_series Z)
          (\z. ring_additive_group (beal_jets_frame_x tt z)) W c
          (beal_jets_frame_jet (beal_sm_series Z) k P b tt (beal_cut_j c)
             (m,beal_jets_emb k e ta) 1 g)
          (beal_jets_frame_push k (tr_arith_fin_place_res_prime k v) b
             tt x) /\
        beal_prof_window (&0) f /\
        (!r. &0 < r ==> f (beal_jets_freq k v kappa m * r) <= g r)
        ==> beal_sm_realizes_profile k Z W c f (\z w. inverse ta (x z w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_READY_REALIZES_PROFILE_OF_LAWS) THEN
  ASM_SMT_TAC[BEAL_PROFILES_LAWS]);;

type_invention_error := false;;
