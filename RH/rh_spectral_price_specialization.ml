(* ========================================================================= *)
(* Polynomial degeneration after extension of scalars. If, over an infinite  *)
(* field extension, a polynomial family of tensors is a restriction of TT    *)
(* at every nonzero parameter and specializes to U at 0, then the price of   *)
(* U is at most the price of TT (RH_PRICE_VAL_SPECIALIZE).                   *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml and                      *)
(* Tensor/rh_price_basic.ml).                                                *)
(* - The price is its value function P with rh_price k W (rh_triv_av k) P    *)
(*   (k:A ring is the field).                                                *)
(* - The extension field is a ring l:B ring with field l and                 *)
(*   INFINITE (ring_carrier l); the ring homomorphism from k to l is         *)
(*   sg:A->B with ring_homomorphism (k,l) sg.                                *)
(* - The polynomials over l are the carrier of poly_ring l (:1), with        *)
(*   evaluation poly_eval l (as in RH/rh_marginal_kernel.ml); the family     *)
(*   is f:idx->(1->num)->B with polynomial values on the format of M.        *)
(* - That the family at the parameter t is a restriction of TT is            *)
(*   tr_tensor_layout_res l L (\x. sg (TT x)) M (\y. poly_eval l (f y) t),   *)
(*   for t in the carrier of l with t not zero; the specialization at 0 is   *)
(*   stated on the format of M. TT and U have values in the carrier of k.    *)
(* The statement needs only Tensor/rh_price_basic.ml; the other needs lines  *)
(* are for the proof.                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_basic.ml";;
needs "RH/rh_spectral_price_tensor_price.ml";;
needs "Tensor/rh_tensor_rate_base_change.ml";;
needs "RH/rh_spectral_price_polynomial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_SPECTRAL_PRICE_SPECIALIZATION_COST = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price)
    (l:B ring) (sg:A->B) q (N:(S)layout) (V:idx->A).
     rh_price k W (rh_triv_av k) P /\ ring_homomorphism (k,l) sg /\
     rh_tensor_rate_price_lift k l sg (:S) (rh_price_to_rates k P) q /\
     (!y. y IN tr_tensor_layout_fmt N ==> V y IN ring_carrier k)
     ==> q (tr_schanuel_tensor_price_raw_obj l (N,\y. sg (V y))) =
         rh_flex_price_real P N V / log(&2)`,
  MATCH_ACCEPT_TAC RH_SPECTRAL_PRICE_REVEAL_COST);;

let RH_PRICE_VAL_SPECIALIZE = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price)
    (l:B ring) (sg:A->B) (L:(S)layout) (TT:idx->A) (M:(S)layout)
    (U:idx->A) (f:idx->(1->num)->B).
     rh_price k W (rh_triv_av k) P /\
     field l /\ INFINITE (ring_carrier l) /\ ring_homomorphism (k,l) sg /\
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k) /\
     (!y. y IN tr_tensor_layout_fmt M
          ==> f y IN ring_carrier (poly_ring l (:1))) /\
     (!t. t IN ring_carrier l /\ ~(t = ring_0 l)
          ==> tr_tensor_layout_res l L (\x. sg (TT x)) M
                (\y. poly_eval l (f y) t)) /\
     (!y. y IN tr_tensor_layout_fmt M
          ==> poly_eval l (f y) (ring_0 l) = sg (U y))
     ==> rh_bot_le (P M U) (P L TT)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) (rh_triv_av k)
                  (P:flex_price)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_FLEX_PRICE]; ALL_TAC] THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_flex_price]; ALL_TAC] THEN
  ASM_CASES_TAC `!y. y IN tr_tensor_layout_fmt (M:(S)layout)
                     ==> (U:idx->A) y = ring_0 k` THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; rh_bot_le];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` RH_TENSOR_RATE_EXISTS_BIG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `bf:(((real->num)->B)#((real->num)->B)->bool) ring`
    (X_CHOOSE_THEN `tu:B->(((real->num)->B)#((real->num)->B)->bool)`
      STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_homomorphism (k,bf)
                  ((tu:B->(((real->num)->B)#((real->num)->B)->bool)) o
                   (sg:A->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `bf:(((real->num)->B)#((real->num)->B)->bool) ring`;
                 `(tu:B->(((real->num)->B)#((real->num)->B)->bool)) o (sg:A->B)`;
                 `rh_price_to_rates (k:A ring) (P:flex_price)`]
    RH_TENSOR_RATE_IS_RATES_LIFT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_TO_RATES]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC
    `q:(S)layout#(idx->(((real->num)->B)#((real->num)->B)->bool))->real`) THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier l /\ b IN ring_carrier l /\
          (tu:B->(((real->num)->B)#((real->num)->B)->bool)) a = tu b
          ==> a = b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; ring_monomorphism; RING_1;
     RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier k ==> (sg:A->B) a IN ring_carrier l) /\
    (!b. b IN ring_carrier l
         ==> (tu:B->(((real->num)->B)#((real->num)->B)->bool)) b IN ring_carrier bf) /\
    (!a. a IN ring_carrier k ==> (tu o sg) a IN ring_carrier bf)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N (V:idx->A).
      (!y. y IN tr_tensor_layout_fmt N ==> V y IN ring_carrier k)
      ==> q (tr_schanuel_tensor_price_raw_obj bf
               (N:(S)layout,
                \y. ((tu:B->(((real->num)->B)#((real->num)->B)->bool)) o
                     (sg:A->B)) (V y))) =
          rh_flex_price_real (P:flex_price) N V /
          log(&2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SPECTRAL_PRICE_SPECIALIZATION_COST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN ring_carrier l
        ==> tr_schanuel_tensor_price_raw_obj bf
              (M:(S)layout,
               \x. poly_eval bf
                     ((tu:B->(((real->num)->B)#((real->num)->B)->bool)) o
                      (f:idx->(1->num)->B) x) (tu e)) =
            tr_schanuel_tensor_price_raw_obj bf
              (M,\x. tu (poly_eval l (f x) e))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR;
     POLY_EVAL_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`bf:(((real->num)->B)#((real->num)->B)->bool) ring`;
    `q:(S)layout#(idx->(((real->num)->B)#((real->num)->B)->bool))->real`;
    `tr_schanuel_tensor_price_raw_obj
       (bf:(((real->num)->B)#((real->num)->B)->bool) ring)
       (L:(S)layout,
        \x. ((tu:B->(((real->num)->B)#((real->num)->B)->bool)) o (sg:A->B))
              ((TT:idx->A) x))`;
    `M:(S)layout`;
    `\y. (tu:B->(((real->num)->B)#((real->num)->B)->bool)) o
         (f:idx->(1->num)->B) y`]
   RH_SPECTRAL_PRICE_POLYNOMIAL_CURVE) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj bf
      (M:(S)layout,
       \x. poly_eval bf
             ((tu:B->(((real->num)->B)#((real->num)->B)->bool)) o
              (f:idx->(1->num)->B) x) (ring_0 bf)) =
    tr_schanuel_tensor_price_raw_obj bf
      (M,\y. ((tu:B->(((real->num)->B)#((real->num)->B)->bool)) o (sg:A->B))
               ((U:idx->A) y))`
  SUBST1_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME `ring_homomorphism (l,bf)
      (tu:B->(((real->num)->B)#((real->num)->B)->bool))`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SMT_TAC[RING_0;
      TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR; o_THM];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[rh_tensor_rate_price_lift];
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw];
      ASM_SMT_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_COMPOSE];
      MATCH_MP_TAC INFINITE_SUPERSET THEN
      EXISTS_TAC `IMAGE (tu:B->(((real->num)->B)#((real->num)->B)->bool))
                    (ring_carrier l DELETE ring_0 l)` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[INFINITE_IMAGE; INFINITE; FINITE_DELETE];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE; IN_ELIM_THM] THEN
      X_GEN_TAC `e:B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; tr_schanuel_tensor_price_raw;
                   POLY_EVAL] THEN
      REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`l:B ring`;
                     `bf:(((real->num)->B)#((real->num)->B)->bool) ring`;
                     `L:(S)layout`; `M:(S)layout`; `\x. (sg:A->B) ((TT:idx->A) x)`;
                     `\y. poly_eval l ((f:idx->(1->num)->B) y) e`;
                     `tu:B->(((real->num)->B)#((real->num)->B)->bool)`]
        TR_TENSOR_LAYOUT_RES_HOM) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`;
                     `bf:(((real->num)->B)#((real->num)->B)->bool) ring`;
                     `(tu:B->(((real->num)->B)#((real->num)->B)->bool)) o
                      (sg:A->B)`; `(M:(S)layout),(U:idx->A)`]
        TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ) THEN
      ASM_SIMP_TAC[tr_schanuel_tensor_price_raw; tr_schanuel_tensor_price_raw_base] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_EQ_ZERO;
                   TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
                   tr_schanuel_tensor_price_raw] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE; REAL_LE_DIV2_EQ; LOG_POS_LT;
    RH_FLEX_PRICE_VAL_EQ_REAL; rh_bot_le; RING_HOMOMORPHISM_0]);;
