(* ========================================================================= *)
(* Picking a residue for activation. All dimensions depending on the prime   *)
(* are polynomially bounded, so for a fixed integral tensor (the focus of    *)
(* the activation) and a width budget one prime gives at once decoding (a    *)
(* residue), price recovery on that tensor with a wire of dimension          *)
(* (#B)^n, and the size bound needed for the midpoint rule on the error      *)
(* tensor (ABC_COST_DATA_SELECT_RESIDUE).                                    *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_cost_data.ml, ABC/abc_cost_tail.ml and   *)
(* ABC/abc_cost_upper_defs.ml).                                              *)
(* - The number field is k:A ring (field k, number_field k), the scale is    *)
(*   sc:real#num (abc_scale sc), the data d satisfy abc_cost_data k sc on    *)
(*   the labels i < abc_scale_big_n sc and abc_cost_data_decodable k sc d;   *)
(*   the cold price H with recovery is                                       *)
(*   rh_cold_price k H /\ abc_cost_recovery k H; the tensor is FF, integral  *)
(*   on the format of L (F is a HOL constant); the width budget is w.        *)
(* - The conclusion is ?p res cheap b with abc_cost_data_residue k sc d p    *)
(*   res (which includes prime p) and abc_cost_upper_price                   *)
(*   (integer_mod_ring p) cheap; the recovery is                             *)
(*   abc_cost_upper_price_recovers (integer_mod_ring p) cheap w b k H        *)
(*   (abc_cost_data_residue_red res) L FF; the size bounds are               *)
(*   CARD (tr_tensor_layout_fmt L) * CARD (ixpow B n) EXP 2 <= b and         *)
(*   CARD (abc_cost_tail_idx n (ixnums N) D B V) <= b, with                  *)
(*   n = abc_scale_n sc, N = abc_scale_big_n sc, D of d and B, V of res.     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_upper_defs.ml";;
needs "ABC/abc_cost_data.ml";;
needs "ABC/abc_cost_tail.ml";;
needs "ABC/abc_cost_data_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_DATA_SELECT_RESIDUE = prove
 (`!(k:A ring) (sc:real#num) (d:(A,num)abc_cost_data)
    (H:plane_price) (w:real)
    (L:(real^2)layout) (FF:idx->A).
        field k /\ number_field k /\ abc_scale sc /\
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        abc_cost_data_decodable k sc d /\
        rh_cold_price k H /\ abc_cost_recovery k H /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> FF x IN ring_carrier (ring_of_integers k))
        ==> ?p res cheap b.
              abc_cost_data_residue k sc d p res /\
              abc_cost_upper_price (integer_mod_ring p) cheap /\
              abc_cost_upper_price_recovers (integer_mod_ring p) cheap w b k H
                (abc_cost_data_residue_red res) L FF /\
              CARD (tr_tensor_layout_fmt L) *
              CARD (ixpow (abc_cost_data_residue_b res) (abc_scale_n sc))
              EXP 2 <= b /\
              CARD (abc_cost_tail_idx (abc_scale_n sc)
                      (ixnums (abc_scale_big_n sc)) (abc_cost_data_d d)
                      (abc_cost_data_residue_b res)
                      (abc_cost_data_residue_v res)) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `e:num` o
    GEN_REWRITE_RULE I [abc_cost_data_decodable]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`L:(real^2)layout`; `FF:idx->A`; `w:real`;
                                `1 + 2 * (e * abc_scale_n sc)`] o
    GEN_REWRITE_RULE I [abc_cost_recovery]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `N1 + CARD(tr_tensor_layout_fmt (L:(real^2)layout)) +
    abc_scale_big_n sc *
    (CARD(abc_cost_data_d (d:(A,num)abc_cost_data)) EXP abc_scale_n sc) EXP 2` o
    check (fun th -> is_forall(concl th) &&
                     is_exists(snd(dest_forall(concl th))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `res:(A)abc_cost_data_residue` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `prime p /\
    ring_homomorphism (ring_of_integers k,integer_mod_ring p)
      (abc_cost_data_residue_red (res:(A)abc_cost_data_residue)) /\
    FINITE (abc_cost_data_residue_v res) /\
    FINITE (abc_cost_data_residue_b res)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[abc_cost_data_residue]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC
      `abc_cost_data_residue_red (res:(A)abc_cost_data_residue)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cheap:(real^2)layout->(idx->int)->real->bool`
      STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `res:(A)abc_cost_data_residue`;
    `cheap:(real^2)layout->(idx->int)->real->bool`;
    `p EXP (1 + 2 * e * abc_scale_n sc)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `p EXP (1 + 2 * e * abc_scale_n sc) =
    p * ((p EXP e) EXP (abc_scale_n sc)) EXP 2`
  SUBST1_TAC THENL [ASM_SMT_TAC[EXP_ADD; EXP_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD (abc_cost_data_residue_b (res:(A)abc_cost_data_residue)) <= p EXP e`
  ASSUME_TAC THENL [ASM_SMT_TAC[ABC_COST_DATA_RESIDUE_CARD_B_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (abc_cost_data_d (d:(A,num)abc_cost_data))`
  ASSUME_TAC THENL [ASM_SMT_TAC[abc_cost_data]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ixpow (abc_cost_data_residue_b (res:(A)abc_cost_data_residue))
                  (abc_scale_n sc)) /\
    FINITE (ixpow (abc_cost_data_d (d:(A,num)abc_cost_data)) (abc_scale_n sc)) /\
    FINITE (ixpow (abc_cost_data_residue_v res) (abc_scale_n sc)) /\
    FINITE (ixnums (abc_scale_big_n sc))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXNUMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ixprod (ixnums (abc_scale_big_n sc))
              (ixpow (abc_cost_data_d (d:(A,num)abc_cost_data))
                     (abc_scale_n sc)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD]; ALL_TAC] THEN
  ASM_SIMP_TAC[abc_cost_tail_idx; TR_BASIC_CARD_IXPROD; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_CARD_IXPOW; TR_BASIC_CARD_IXNUMS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[EXP_MONO_LE]];
    ALL_TAC] THEN
  W(fun (_,w) -> SUBGOAL_THEN (mk_eq(lhand w,
   `(abc_scale_big_n sc *
     (CARD (abc_cost_data_d (d:(A,num)abc_cost_data)) EXP abc_scale_n sc)
     EXP 2) *
    (CARD (abc_cost_data_residue_b (res:(A)abc_cost_data_residue)) EXP
     abc_scale_n sc *
     CARD (abc_cost_data_residue_v res) EXP abc_scale_n sc)`))
   SUBST1_TAC THENL [CONV_TAC NUM_RING; ALL_TAC]) THEN
  ASM_SMT_TAC[LE_MULT2; EXP_2; EXP_MONO_LE]);;
