(* ========================================================================= *)
(* The pricing system. Cold prices C, warm prices W v kappa by place and     *)
(* temperature, a base place v0; the cold prices are simulated (for affine   *)
(* inequalities) by the test prices of the scaled models at v0 and           *)
(* temperature 0 that agree with C on tap-only tests, the warm prices by     *)
(* those of the scaled models at v and kappa; homogeneity, domination and    *)
(* the product formula.                                                      *)
(*                                                                           *)
(*   beal_wp_test_price_at (:B) (:I) k b v kappa                             *)
(*                                 the test price b is simulated by the      *)
(*                                 scaled models at the place v and the      *)
(*                                 temperature kappa                         *)
(*   :beal_wp_system               the triple (C,W,v0) of type               *)
(*                                 beal_wp_test_price#                       *)
(*                                 ((K->bool)->real->beal_wp_test_price)#    *)
(*                                 (K->bool); validity                       *)
(*                                 beal_wp_system (:B) (:I) k P              *)
(*   beal_wp_system_c P,           the cold prices, the warm prices, the     *)
(*   beal_wp_system_w P v kappa,   base place                                *)
(*   beal_wp_system_v0 P                                                     *)
(*   BEAL_WP_SYSTEM_C_TRANSFER_P, _W_TRANSFER, _C_SCALE, _DOM, _PF           *)
(*                                 the five conditions of a system           *)
(*   BEAL_SM_TEST_PRICE_AT,                                                  *)
(*   BEAL_WP_SYSTEM_C_TRANSFER, _PF_PURE, _PF_SINGLE, _TAPS                  *)
(*                                 the theorems                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - HOW A FILE ABOVE WRITES A SYSTEM. A system is a variable                *)
(*   P:beal_wp_system with the HYPOTHESIS beal_wp_system (:B) (:I) k P (a    *)
(*   tuple with a validity predicate). The predicate contains                *)
(*   number_field k (BEAL_WP_SYSTEM_NUMBER_FIELD) and beal_wp_system_v0 P IN *)
(*   tr_arith_fin_place k, as beal_sm_scaled_model does, so a                *)
(*   statement about a system needs no separate number_field k. The cold     *)
(*   price of a test t is beal_wp_system_c P A t, the warm price is          *)
(*   beal_wp_system_w P v kappa A t; the conditions are the projections of   *)
(*   the table, each with its typing (FINITE nonempty carrier of A,          *)
(*   beal_wp_test k A t, v IN tr_arith_fin_place k, FINITE s /\ s SUBSET     *)
(*   tr_arith_fin_place k). A system is BUILT as the triple (C,W,v0):        *)
(*   BEAL_WP_SYSTEM_TUPLE.                                                   *)
(* - THE PHANTOM TYPES. beal_wp_test_price_at and the two simulation         *)
(*   conditions quantify over all scaled models at a place and temperature.  *)
(*   A scaled model is Z:beal_sm over the type variables K, B (the arena     *)
(*   field), I (the outer index type), and the quantifier ranges over the    *)
(*   scaled models of ONE pair of types B, I, which the constants take as    *)
(*   the phantom arguments (:B) (:I) (first; they are not used by the        *)
(*   definitions). A statement about systems is polymorphic in B and I. The  *)
(*   existence theorem of a system (Beal/beal_window_price_existence.ml)     *)
(*   names the types that its proof builds.                                  *)
(* - Transfer is over the SET of the oracles                                 *)
(*   (Beal/beal_window_price_test_price.ml): the sets are written with the   *)
(*   binder list, {beal_sm_test_price k v kappa Z | Z | ...}, so that only   *)
(*   Z is bound. A transfer from a hypothesis th of this form is             *)
(*   BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at] th of                *)
(*   Beal/beal_window_price_transfer.ml.                                     *)
(* - In the cold simulation the agreement with C on tap-only tests           *)
(*   (beal_wp_test_price_same_taps) is a condition inside the set.           *)
(* - A finite set of finite places is a set s with FINITE s and s SUBSET     *)
(*   tr_arith_fin_place k; the weight of the place v is                      *)
(*   tr_arith_place_weight k (INR v) (Tensor/tr_arith_place_defs.ml),        *)
(*   positive at a finite place of a number field                            *)
(*   (TR_ARITH_PLACE_WEIGHT_POS).                                            *)
(* - At a pair of types B, I without a scaled model at (v, kappa) the        *)
(*   predicate beal_wp_test_price_at is false (a transfer from the empty     *)
(*   set).                                                                   *)
(* Inputs: Beal/beal_window_price_read.ml (beal_sm_test_price),              *)
(* Beal/beal_window_price_transfer.ml (through it                            *)
(* beal_wp_test_price_transfer, beal_wp_test_price_same_taps).               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_read.ml";;
needs "Beal/beal_window_price_transfer.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Simulation by the laboratories at a place and a temperature.              *)
(* ------------------------------------------------------------------------- *)

(* Affine simulation by labs at a given place and temperature. The           *)
(* arguments ub, ui are phantoms: (:B) and (:I), the arena type and the      *)
(* outer index type of the scaled models.                                    *)
let beal_wp_test_price_at = new_definition
 `beal_wp_test_price_at (ub:B->bool) (ui:I->bool) (k:K ring)
                        (b:beal_wp_test_price) (v:K->bool) (kappa:real) <=>
    beal_wp_test_price_transfer k b
      {beal_sm_test_price k v kappa Z | Z |
       beal_sm_scaled_model k v kappa (Z:beal_sm)}`;;

(* ------------------------------------------------------------------------- *)
(* The pricing system.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The type of a pricing system: the triple (C, W, v0) of the cold prices,   *)
(* the warm prices by place and temperature (meaningful for kappa > 0) and   *)
(* the base place                                                            *)
new_type_abbrev("beal_wp_system",
 `:beal_wp_test_price#((K->bool)->real->beal_wp_test_price)#(K->bool)`);;

(* Cold prices *)
let beal_wp_system_c = new_definition
 `beal_wp_system_c (P:beal_wp_system) = FST P`;;

(* Warm prices by place and temperature *)
let beal_wp_system_w = new_definition
 `beal_wp_system_w (P:beal_wp_system) = FST(SND P)`;;

(* The base place *)
let beal_wp_system_v0 = new_definition
 `beal_wp_system_v0 (P:beal_wp_system) = SND(SND P)`;;

(* The validity of a system. The conjuncts: the typing (number_field k; the  *)
(* base place is a finite place), then cold simulation, even by labs         *)
(* agreeing exactly on tap-only tests, warm simulation, positive             *)
(* homogeneity, domination, the product formula. ub, ui are the phantoms     *)
(* (:B), (:I) of the scaled models.                                          *)
let beal_wp_system = new_definition
 `beal_wp_system (ub:B->bool) (ui:I->bool) (k:K ring) (P:beal_wp_system) <=>
    number_field k /\
    beal_wp_system_v0 P IN tr_arith_fin_place k /\
    beal_wp_test_price_transfer k (beal_wp_system_c P)
      {beal_sm_test_price k (beal_wp_system_v0 P) (&0) Z | Z |
       beal_sm_scaled_model k (beal_wp_system_v0 P) (&0) (Z:beal_sm) /\
       beal_wp_test_price_same_taps k
         (beal_sm_test_price k (beal_wp_system_v0 P) (&0) Z)
         (beal_wp_system_c P)} /\
    (!v kappa.
        v IN tr_arith_fin_place k /\ &0 < kappa
        ==> beal_wp_test_price_at ub ui k (beal_wp_system_w P v kappa)
                                  v kappa) /\
    (!A g t.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        &0 < g /\ beal_wp_test k A t
        ==> beal_wp_system_c P A (beal_wp_test_scale g t) =
            g * beal_wp_system_c P A t) /\
    (!A v kappa t.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        beal_wp_test k A t /\ beal_wp_test_pure k t
        ==> beal_wp_system_w P v kappa A t <= beal_wp_system_c P A t) /\
    (!A kappa s t.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        &0 < kappa /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        beal_wp_test k A t /\ beal_wp_test_covered k s t
        ==> sum s (\v. tr_arith_place_weight k (INR v) *
                       (beal_wp_system_c P A t -
                        beal_wp_system_w P v kappa A t)) <=
            beal_wp_system_c P A (beal_wp_test_discount kappa t) -
            beal_wp_system_c P A t + kappa * beal_wp_test_fee k A t)`;;

(* The components of an explicit triple (for the constructions) *)
let BEAL_WP_SYSTEM_TUPLE = prove
 (`!(C:beal_wp_test_price) W v0.
        beal_wp_system_c (C,W,v0) = C /\
        beal_wp_system_w (C,W,v0) = W /\
        beal_wp_system_v0 (C,W,v0) = v0`,
  REWRITE_TAC[beal_wp_system_c; beal_wp_system_w; beal_wp_system_v0]);;

(* ------------------------------------------------------------------------- *)
(* The typing and the conditions of a system (projections).                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_SYSTEM_NUMBER_FIELD = prove
 (`!(k:K ring) P. beal_wp_system (:B) (:I) k P ==> number_field k`,
  SIMP_TAC[beal_wp_system]);;

let BEAL_WP_SYSTEM_C_TRANSFER_P = prove
 (`!(k:K ring) P.
        beal_wp_system (:B) (:I) k P
        ==> beal_wp_test_price_transfer k (beal_wp_system_c P)
              {beal_sm_test_price k (beal_wp_system_v0 P) (&0) Z | Z |
               beal_sm_scaled_model k (beal_wp_system_v0 P) (&0)
                                    (Z:beal_sm) /\
               beal_wp_test_price_same_taps k
                 (beal_sm_test_price k (beal_wp_system_v0 P) (&0) Z)
                 (beal_wp_system_c P)}`,
  SIMP_TAC[beal_wp_system]);;

let BEAL_WP_SYSTEM_W_TRANSFER = prove
 (`!(k:K ring) P v kappa.
        beal_wp_system (:B) (:I) k P /\
        v IN tr_arith_fin_place k /\ &0 < kappa
        ==> beal_wp_test_price_at (:B) (:I) k (beal_wp_system_w P v kappa)
                                  v kappa`,
  SIMP_TAC[beal_wp_system]);;

let BEAL_WP_SYSTEM_C_SCALE = prove
 (`!(k:K ring) P A g t.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        &0 < g /\ beal_wp_test k A t
        ==> beal_wp_system_c P A (beal_wp_test_scale g t) =
            g * beal_wp_system_c P A t`,
  SIMP_TAC[beal_wp_system]);;

let BEAL_WP_SYSTEM_DOM = prove
 (`!(k:K ring) P A v kappa t.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        beal_wp_test k A t /\ beal_wp_test_pure k t
        ==> beal_wp_system_w P v kappa A t <= beal_wp_system_c P A t`,
  SIMP_TAC[beal_wp_system]);;

let BEAL_WP_SYSTEM_PF = prove
 (`!(k:K ring) P A kappa s t.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        &0 < kappa /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        beal_wp_test k A t /\ beal_wp_test_covered k s t
        ==> sum s (\v. tr_arith_place_weight k (INR v) *
                       (beal_wp_system_c P A t -
                        beal_wp_system_w P v kappa A t)) <=
            beal_wp_system_c P A (beal_wp_test_discount kappa t) -
            beal_wp_system_c P A t + kappa * beal_wp_test_fee k A t`,
  SIMP_TAC[beal_wp_system]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_TEST_PRICE_AT = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> beal_wp_test_price_at (:B) (:I) k (beal_sm_test_price k v kappa Z)
                                  v kappa`,
  ASM_SMT_TAC[beal_wp_test_price_at; BEAL_WP_TEST_PRICE_TRANSFER_OF_MEM]);;

let BEAL_WP_SYSTEM_C_TRANSFER = prove
 (`!(k:K ring) P.
        beal_wp_system (:B) (:I) k P
        ==> beal_wp_test_price_at (:B) (:I) k (beal_wp_system_c P)
                                  (beal_wp_system_v0 P) (&0)`,
  ASM_SMT_TAC[BEAL_WP_SYSTEM_C_TRANSFER_P; beal_wp_test_price_at;
    BEAL_WP_TEST_PRICE_TRANSFER_MONO]);;

let BEAL_WP_SYSTEM_PF_PURE = prove
 (`!(k:K ring) P A kappa s t.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        &0 < kappa /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        beal_wp_test k A t /\ beal_wp_test_pure k t
        ==> sum s (\v. tr_arith_place_weight k (INR v) *
                       (beal_wp_system_c P A t -
                        beal_wp_system_w P v kappa A t)) <=
            kappa * beal_wp_test_fee k A t`,
  ASM_SMT_TAC[BEAL_WP_SYSTEM_PF; BEAL_WP_TEST_PURE_DISCOUNT;
    BEAL_WP_TEST_PURE_COVERED; BEAL_WP_SYSTEM_NUMBER_FIELD]);;

let BEAL_WP_SYSTEM_PF_SINGLE = prove
 (`!(k:K ring) P A v kappa t.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        beal_wp_test k A t /\ beal_wp_test_pure k t
        ==> beal_wp_system_c P A t - beal_wp_system_w P v kappa A t <=
            kappa * (beal_wp_test_fee k A t /
                     tr_arith_place_weight k (INR v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`{v:K->bool}`,`s:(K->bool)->bool`]
    (SPEC_ALL BEAL_WP_SYSTEM_PF_PURE)) THEN
  ASM_SMT_TAC[FINITE_SING; SUM_SING; TR_ARITH_PLACE_WEIGHT_POS;
    BEAL_WP_SYSTEM_NUMBER_FIELD; tr_arith_place; FUN_IN_IMAGE;
    REAL_LE_RDIV_EQ]);;

let BEAL_WP_SYSTEM_TAPS = prove
 (`!(k:K ring) P A v kappa t.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        beal_wp_test k A t /\ beal_wp_test_taps t
        ==> beal_wp_system_w P v kappa A t = beal_wp_system_c P A t`,
  ASM_SMT_TAC[BEAL_WP_TEST_TAPS_PURE; BEAL_WP_SYSTEM_DOM;
    BEAL_WP_SYSTEM_PF_SINGLE; BEAL_WP_TEST_TAPS_FEE]);;

type_invention_error := false;;
