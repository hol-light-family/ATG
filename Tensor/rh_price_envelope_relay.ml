(* ========================================================================= *)
(* From wire tightness to shared-label tightness. The planar relays of       *)
(* Tensor/tr_tensor_flat_upgrade.ml have kernels with integer entries and a  *)
(* controlled TP cost; for a price below cost the kernels cost at most       *)
(* their TP bound (rh_cold_price_tp_upper), so for a wire-tight price the    *)
(* slack of a shared label does not decrease along a cap chain; growing the  *)
(* site set by two far opposite points and dropping to a wire bounds it by   *)
(* the slack of a wire plus any epsilon. Hence a below-cost, wire-tight      *)
(* flexible price is at least the cold price of every shared label           *)
(* (RH_ENVELOPE_LE_SHARED).                                                  *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_envelope_wire.ml,                *)
(* Tensor/rh_price_envelope_admissible.ml and                                *)
(* Tensor/rh_price_height_spec.ml).                                          *)
(* - The field is the ring subfield_generated complex_ring Kc for a set Kc   *)
(*   of complex numbers (every subfield of C is of this form), as in         *)
(*   Tensor/rh_price_product_formula.ml; a tensor over it is the complex     *)
(*   tensor TT itself. A cold price is rh_cold_price k H, a flexible price   *)
(*   rh_flex_price k v P, the TP upper bound of a cold price                 *)
(*   rh_cold_price_tp_upper k H; below cost and wire-tight are               *)
(*   rh_envelope_below_cost k v H P and rh_envelope_wire_tight k H P.        *)
(* - RH_ENVELOPE_LE_SHARED: the alphabet is a FINITE nonempty set J of       *)
(*   idx; the site set s is FINITE and nonempty; the shared layout and the   *)
(*   shared label are tr_tensor_layout_shared s (\a. a) J and                *)
(*   tr_tensor_shared k s (as in Tensor/rh_price_direct.ml); the width of s  *)
(*   and the logarithm of the size of the alphabet are                       *)
(*   tr_tensor_flat_width s and log(&(CARD J)).                              *)
(* - The steps of the proof are the internal lemmas RH_ENVELOPE_RELAY_...    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_envelope_wire.ml";;
needs "Tensor/tr_tensor_flat_upgrade.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ENVELOPE_RELAY_OPS = prove
 (`(!Kc. tr_tensor_tmul (subfield_generated complex_ring Kc) =
         tr_tensor_tmul complex_ring) /\
   (!Kc. tr_tensor_wire (subfield_generated complex_ring Kc) =
         tr_tensor_wire complex_ring) /\
   (!Kc s. tr_tensor_shared (subfield_generated complex_ring Kc) s =
           tr_tensor_shared complex_ring (s:real^2->bool))`,
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_tmul; tr_tensor_wire; tr_tensor_shared;
              SUBFIELD_GENERATED]);;

let RH_ENVELOPE_RELAY_SFG = prove
 (`!Kc. ring_0 (subfield_generated complex_ring Kc) = Cx(&0) /\
        ring_1 (subfield_generated complex_ring Kc) = Cx(&1) /\
        ring_add (subfield_generated complex_ring Kc) = (+) /\
        ring_mul (subfield_generated complex_ring Kc) = ( * )`,
  MATCH_ACCEPT_TAC RH_PRICE_HEIGHT_PROFILE_SFG_OPS);;

let RH_ENVELOPE_RELAY_PRODUCT = prove
 (`!Kc (t:K->bool) g.
        FINITE t /\
        (!i. i IN t ==> g i IN ring_carrier (subfield_generated complex_ring Kc))
        ==> ring_product (subfield_generated complex_ring Kc) t g =
            ring_product complex_ring t g`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_PRODUCT; RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
              I_THM; I_O_ID]);;

let RH_ENVELOPE_RELAY_PRICED_MUL = prove
 (`!Kc v P (A:(real^2)layout#(idx->complex)) B x y.
        rh_flex_price (subfield_generated complex_ring Kc) v P /\
        (!i. i IN tr_tensor_layout_fmt (FST A)
             ==> SND A i IN ring_carrier (subfield_generated complex_ring Kc)) /\
        P (FST A) (SND A) = SOME(x * log(&2)) /\
        (!i. i IN tr_tensor_layout_fmt (FST B)
             ==> SND B i IN ring_carrier (subfield_generated complex_ring Kc)) /\
        P (FST B) (SND B) = SOME(y * log(&2))
        ==> (!i. i IN tr_tensor_layout_fmt (FST (tr_tensor_flat_reso_mul A B))
                 ==> SND (tr_tensor_flat_reso_mul A B) i IN
                     ring_carrier (subfield_generated complex_ring Kc)) /\
            P (FST (tr_tensor_flat_reso_mul A B))
              (SND (tr_tensor_flat_reso_mul A B)) = SOME((x + y) * log(&2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_reso_mul] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD);
                TR_BASIC_FORALL_IN_IXPROD; CONJUNCT2 TR_TENSOR_TMUL_APPLY] THEN
    ASM_SMT_TAC[RING_MUL; RH_ENVELOPE_RELAY_SFG; COMPLEX_RING_CLAUSES];
    ASM_SMT_TAC[RH_ENVELOPE_RELAY_OPS; RH_FLEX_PRICE_VAL_TMUL; RH_BOT_ADD;
      REAL_ADD_RDISTRIB]]);;

let RH_ENVELOPE_RELAY_PRICED_POW = prove
 (`!Kc v P (A:(real^2)layout#(idx->complex)) x n.
        rh_flex_price (subfield_generated complex_ring Kc) v P /\
        (!i. i IN tr_tensor_layout_fmt (FST A)
             ==> SND A i IN ring_carrier (subfield_generated complex_ring Kc)) /\
        P (FST A) (SND A) = SOME(x * log(&2))
        ==> (!i. i IN tr_tensor_layout_fmt (FST (tr_tensor_flat_reso_pow A n))
                 ==> SND (tr_tensor_flat_reso_pow A n) i IN
                     ring_carrier (subfield_generated complex_ring Kc)) /\
            P (FST (tr_tensor_flat_reso_pow A n))
              (SND (tr_tensor_flat_reso_pow A n)) = SOME((x * &n) * log(&2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_reso_pow] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN tr_tensor_layout_fmt
               (tr_tensor_layout_pow (FST (A:(real^2)layout#(idx->complex))) n)
        ==> tr_tensor_tpow (subfield_generated complex_ring Kc) (SND A) n z =
            tr_tensor_tpow complex_ring (SND A) n z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; ixpow; TR_TENSOR_TPOW_APPLY;
      RH_ENVELOPE_RELAY_PRODUCT; FINITE_NUMSEG_LT; TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:(real^2)layout->(idx->complex)->real option)
      (tr_tensor_layout_pow (FST (A:(real^2)layout#(idx->complex))) n)
      (tr_tensor_tpow complex_ring (SND A) n) =
    P (tr_tensor_layout_pow (FST A) n)
      (tr_tensor_tpow (subfield_generated complex_ring Kc) (SND A) n)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; TR_TENSOR_TPOW_APPLY; RING_PRODUCT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_TPOW; rh_bot_sum; option_DISTINCT; rh_bot_unbot;
    option_INJ; SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN REAL_ARITH_TAC);;

let RH_ENVELOPE_RELAY_LOG_TWO = prove
 (`&0 < log(&2)`,
  MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC);;

let RH_ENVELOPE_RELAY_LE = prove
 (`!Kc (H:(real^2)layout->(idx->complex)->real option) v P
    (A:(real^2)layout#(idx->complex)) B x y r b.
        rh_cold_price_tp_upper (subfield_generated complex_ring Kc) H /\
        rh_flex_price (subfield_generated complex_ring Kc) v P /\
        rh_envelope_below_cost (subfield_generated complex_ring Kc) v H P /\
        (!i. i IN tr_tensor_layout_fmt (FST A)
             ==> SND A i IN ring_carrier (subfield_generated complex_ring Kc)) /\
        P (FST A) (SND A) = SOME(x * log(&2)) /\
        (!i. i IN tr_tensor_layout_fmt (FST B)
             ==> SND B i IN ring_carrier (subfield_generated complex_ring Kc)) /\
        P (FST B) (SND B) = SOME(y * log(&2)) /\
        tr_tensor_flat_reso_gives A B r b
        ==> y <= x + r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_flat_reso_gives; tr_tensor_flat_reso_relay] THEN
  ABBREV_TAC `LA = FST(A:(real^2)layout#(idx->complex))` THEN
  ABBREV_TAC `LB = FST(B:(real^2)layout#(idx->complex))` THEN
  ABBREV_TAC `TA = SND(A:(real^2)layout#(idx->complex))` THEN
  ABBREV_TAC `TB = SND(B:(real^2)layout#(idx->complex))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field (subfield_generated complex_ring Kc) /\
    nonarchimedean_absolute_value (subfield_generated complex_ring Kc) v`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_flex_price]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!z. z IN ixprod (tr_tensor_layout_fmt (LA:(real^2)layout))
                    (tr_tensor_layout_fmt (LB:(real^2)layout))
        ==> (k:idx->complex) z IN
              ring_carrier (subfield_generated complex_ring Kc) /\
            v (k z) <= &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_TENSOR_FLAT_UPG_INTS; RING_OF_INT_SUBFIELD_GENERATED;
                COMPLEX_RING_OF_INT; RING_OF_INT;
                NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bot_le ((P:(real^2)layout->(idx->complex)->real option)
                 (tr_tensor_layout_prod LA LB) (k:idx->complex))
              (SOME(r * log(&2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_BOT_LE_TRANS THEN
    ASM_SMT_TAC[RH_ENVELOPE_UPPER; TR_TENSOR_LAYOUT_REL_PROD;
                rh_cold_price_tp_upper];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN tr_tensor_layout_fmt
               (tr_tensor_layout_prod (LA:(real^2)layout)
                  (tr_tensor_layout_prod LA LB))
        ==> tr_tensor_tmul (subfield_generated complex_ring Kc) TA
              (k:idx->complex) z IN
            ring_carrier (subfield_generated complex_ring Kc)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD);
                TR_BASIC_FORALL_IN_IXPROD; CONJUNCT2 TR_TENSOR_TMUL_APPLY] THEN
    ASM_SMT_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bot_le ((P:(real^2)layout->(idx->complex)->real option) LB TB)
              (P (tr_tensor_layout_prod LA (tr_tensor_layout_prod LA LB))
                 (tr_tensor_tmul (subfield_generated complex_ring Kc) TA
                    (k:idx->complex)))`
  MP_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT THEN
    MAP_EVERY EXISTS_TAC
     [`subfield_generated complex_ring Kc`; `v:complex->real`;
      `LA:(real^2)layout`;
      `\w. ixpair (ixsnd w) (ixpair (ixsnd w) (ixfst w))`;
      `\w:idx. ring_1 (subfield_generated complex_ring Kc)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [TR_TENSOR_LAYOUT_LOCAL_TAC;
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONST THEN REWRITE_TAC[RING_1];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL; REAL_LE_REFL];
      X_GEN_TAC `y':idx` THEN DISCH_TAC THEN
      REWRITE_TAC[TR_BASIC_IXPAIR; CONJUNCT2 TR_TENSOR_TMUL_APPLY] THEN
      W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_SUM_SUBFIELD_GENERATED
                                (rand w))) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_1;
                    TR_BASIC_IXPAIR_IN_IXPROD];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_RING_SUM; TR_TENSOR_LAYOUT_FINITE; RH_ENVELOPE_RELAY_SFG;
        COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated complex_ring Kc`; `v:complex->real`;
                 `P:(real^2)layout->(idx->complex)->real option`;
                 `LA:(real^2)layout`; `tr_tensor_layout_prod LA LB:(real^2)layout`;
                 `TA:idx->complex`; `k:idx->complex`] RH_FLEX_PRICE_VAL_TMUL) THEN
  ASM_SIMP_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD)] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_bot_le (SOME(y * log(&2))) (SOME(x * log(&2) + r * log(&2)))`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_BOT_LE_TRANS; RH_BOT_ADD; RH_BOT_LE_ADD2; RH_BOT_LE_REFL];
    ALL_TAC] THEN
  SIMP_TAC[RH_BOT_LE; GSYM REAL_ADD_RDISTRIB; REAL_LE_RMUL_EQ;
    RH_ENVELOPE_RELAY_LOG_TWO]);;

let RH_ENVELOPE_RELAY_LABEL = prove
 (`!Kc v (P:(real^2)layout->(idx->complex)->real option) s (J:idx->bool).
        rh_flex_price (subfield_generated complex_ring Kc) v P /\
        FINITE s /\ FINITE J /\ ~(J = {})
        ==> (!i. i IN tr_tensor_layout_fmt (FST (tr_tensor_flat_cap_label s J))
                 ==> SND (tr_tensor_flat_cap_label s J) i IN
                     ring_carrier (subfield_generated complex_ring Kc)) /\
            P (FST (tr_tensor_flat_cap_label s J))
              (SND (tr_tensor_flat_cap_label s J)) =
            SOME((rh_flex_price_real P (tr_tensor_flat_sh s J)
                    (tr_tensor_shared complex_ring s) / log(&2)) * log(&2))`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[tr_tensor_flat_cap_label; RH_ENVELOPE_RELAY_OPS;
    tr_tensor_shared; RING_0; RING_1; REAL_DIV_RMUL; RH_ENVELOPE_RELAY_LOG_TWO;
    RH_FLEX_PRICE_VAL_EQ_REAL; TR_TENSOR_FLAT_PROFILE_SHARED_NE;
    RH_ENVELOPE_RELAY_SFG]);;

let RH_ENVELOPE_RELAY_EDGE = prove
 (`!Kc (H:(real^2)layout->(idx->complex)->real option) v P a b (J:idx->bool).
        rh_cold_price (subfield_generated complex_ring Kc) H /\
        rh_flex_price (subfield_generated complex_ring Kc) v P /\
        rh_envelope_wire_tight (subfield_generated complex_ring Kc) H P /\
        FINITE J /\ ~(J = {})
        ==> (!i. i IN tr_tensor_layout_fmt (FST (tr_tensor_flat_cap_edge a b J))
                 ==> SND (tr_tensor_flat_cap_edge a b J) i IN
                     ring_carrier (subfield_generated complex_ring Kc)) /\
            P (FST (tr_tensor_flat_cap_edge a b J))
              (SND (tr_tensor_flat_cap_edge a b J)) =
            SOME((dist(a,b) * tr_tensor_bits J) * log(&2))`,
  ASM_SMT_TAC[tr_tensor_flat_cap_edge; RH_ENVELOPE_RELAY_OPS; RH_WIRE_IN_CARRIER;
    rh_envelope_wire_tight; RH_ENVELOPE_VAL_WIRE; tr_tensor_bits; REAL_MUL_ASSOC;
    REAL_DIV_RMUL; RH_ENVELOPE_RELAY_LOG_TWO]);;

let RH_ENVELOPE_RELAY_STEP = prove
 (`!Kc (H:(real^2)layout->(idx->complex)->real option) v P (J:idx->bool)
    s t a b c.
        rh_cold_price (subfield_generated complex_ring Kc) H /\
        rh_cold_price_tp_upper (subfield_generated complex_ring Kc) H /\
        rh_flex_price (subfield_generated complex_ring Kc) v P /\
        rh_envelope_below_cost (subfield_generated complex_ring Kc) v H P /\
        rh_envelope_wire_tight (subfield_generated complex_ring Kc) H P /\
        FINITE J /\ ~(J = {}) /\ tr_tensor_flat_cap_step s t a b c
        ==> tr_tensor_flat_width s * tr_tensor_bits J -
            rh_flex_price_real P (tr_tensor_flat_sh s J)
              (tr_tensor_shared complex_ring s) / log(&2) <=
            tr_tensor_flat_width t * tr_tensor_bits J -
            rh_flex_price_real P (tr_tensor_flat_sh t J)
              (tr_tensor_shared complex_ring t) / log(&2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `ps = rh_flex_price_real (P:(real^2)layout->(idx->complex)->real option)
           (tr_tensor_flat_sh s (J:idx->bool))
           (tr_tensor_shared complex_ring s) / log(&2)` THEN
  ABBREV_TAC
   `pt = rh_flex_price_real (P:(real^2)layout->(idx->complex)->real option)
           (tr_tensor_flat_sh t (J:idx->bool))
           (tr_tensor_shared complex_ring t) / log(&2)` THEN
  SUBGOAL_THEN
   `!e. &0 < e
        ==> tr_tensor_flat_width s * tr_tensor_bits (J:idx->bool) - ps <=
            (tr_tensor_flat_width t * tr_tensor_bits J - pt) + e`
  MP_TAC THENL
   [ALL_TAC;
    MESON_TAC[REAL_ARITH `q < p ==> &0 < (p - q) / &2 /\ ~(p <= q + (p - q) / &2)`;
              REAL_NOT_LT]] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `t:real^2->bool`; `a:real^2`; `b:real^2`;
                 `c:real^2`; `J:idx->bool`; `e:real`]
         TR_TENSOR_FLAT_CAP_STEP_RELAY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`)) THEN
  REWRITE_TAC[LE_ADD] THEN DISCH_TAC THEN
  UNDISCH_TAC `tr_tensor_flat_cap_step (s:real^2->bool) t a b c` THEN
  REWRITE_TAC[tr_tensor_flat_cap_step] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Kc:complex->bool`; `H:(real^2)layout->(idx->complex)->real option`;
    `v:complex->real`; `P:(real^2)layout->(idx->complex)->real option`;
    `tr_tensor_flat_reso_pow (tr_tensor_flat_cap_label s (J:idx->bool)) (N + 1)`;
    `tr_tensor_flat_reso_mul
       (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_label t (J:idx->bool)) (N + 1))
       (tr_tensor_flat_reso_pow (tr_tensor_flat_cap_edge a b J) (N + 1))`;
    `ps * &(N + 1)`;
    `pt * &(N + 1) + (dist(a:real^2,b) * tr_tensor_bits (J:idx->bool)) * &(N + 1)`;
    `(tr_tensor_perim3 dist (a:real^2) b c * tr_tensor_bits (J:idx->bool) + e) *
     &(N + 1)`;
    `&3 * tr_tensor_bits (J:idx->bool) * &(N + 1)`] RH_ENVELOPE_RELAY_LE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ENVELOPE_RELAY_LABEL; RH_ENVELOPE_RELAY_EDGE;
                RH_ENVELOPE_RELAY_PRICED_POW; RH_ENVELOPE_RELAY_PRICED_MUL;
                  FINITE_SUBSET; FINITE_INSERT];
    ALL_TAC] THEN
  SIMP_TAC[GSYM REAL_ADD_RDISTRIB; REAL_LE_RMUL_EQ; REAL_OF_NUM_LT;
    ARITH_RULE `0 < N + 1`] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `tr_tensor_bits (J:idx->bool)` o
    AP_TERM `( * ):real->real->real` o
    check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "tr_tensor_perim3")) (concl th))) THEN
  REAL_ARITH_TAC);;

let RH_ENVELOPE_RELAY_CHAIN = prove
 (`!Kc (H:(real^2)layout->(idx->complex)->real option) v P (J:idx->bool)
    s t n.
        rh_cold_price (subfield_generated complex_ring Kc) H /\
        rh_cold_price_tp_upper (subfield_generated complex_ring Kc) H /\
        rh_flex_price (subfield_generated complex_ring Kc) v P /\
        rh_envelope_below_cost (subfield_generated complex_ring Kc) v H P /\
        rh_envelope_wire_tight (subfield_generated complex_ring Kc) H P /\
        FINITE J /\ ~(J = {}) /\ tr_tensor_flat_cap_chain s t n
        ==> tr_tensor_flat_width s * tr_tensor_bits J -
            rh_flex_price_real P (tr_tensor_flat_sh s J)
              (tr_tensor_shared complex_ring s) / log(&2) <=
            tr_tensor_flat_width t * tr_tensor_bits J -
            rh_flex_price_real P (tr_tensor_flat_sh t J)
              (tr_tensor_shared complex_ring t) / log(&2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 7 DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN SPEC_TAC(`t:real^2->bool`,`t:real^2->bool`) THEN
  SPEC_TAC(`s:real^2->bool`,`s:real^2->bool`) THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_CAP_CHAIN_INDUCT THEN
  REWRITE_TAC[REAL_LE_REFL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  ASM_SMT_TAC[RH_ENVELOPE_RELAY_STEP]);;

let RH_ENVELOPE_LE_SHARED = prove
 (`!(Kc:complex->bool) (H:(real^2)layout->(idx->complex)->real option) v P s
    (J:idx->bool).
        rh_cold_price (subfield_generated complex_ring Kc) H /\
        rh_cold_price_tp_upper (subfield_generated complex_ring Kc) H /\
        rh_flex_price (subfield_generated complex_ring Kc) v P /\
        rh_envelope_below_cost (subfield_generated complex_ring Kc) v H P /\
        rh_envelope_wire_tight (subfield_generated complex_ring Kc) H P /\
        FINITE J /\ ~(J = {}) /\ FINITE s /\ ~(s = {})
        ==> rh_bot_le (SOME(tr_tensor_flat_width s * log(&(CARD J))))
                      (P (tr_tensor_layout_shared s (\a. a) J)
                         (tr_tensor_shared (subfield_generated complex_ring Kc) s))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 RH_ENVELOPE_RELAY_OPS); GSYM tr_tensor_flat_sh] THEN
  MP_TAC(SPEC_ALL RH_ENVELOPE_RELAY_LABEL) THEN
  ASM_REWRITE_TAC[tr_tensor_flat_cap_label] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[RH_BOT_LE] THEN
  SUBGOAL_THEN `log(&(CARD(J:idx->bool))) = tr_tensor_bits J * log(&2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_bits; REAL_DIV_RMUL; REAL_LT_IMP_NZ;
                 RH_ENVELOPE_RELAY_LOG_TWO];
    ALL_TAC] THEN
  SIMP_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL_EQ; RH_ENVELOPE_RELAY_LOG_TWO] THEN
  SUBGOAL_THEN
   `!d. &0 < d
        ==> tr_tensor_flat_width s * tr_tensor_bits (J:idx->bool) -
            rh_flex_price_real (P:(real^2)layout->(idx->complex)->real option)
              (tr_tensor_flat_sh s J) (tr_tensor_shared complex_ring s) /
            log(&2) <= d`
  MP_TAC THENL
   [ALL_TAC;
    MESON_TAC[REAL_ARITH `y < x ==> &0 < (x - y) / &2 /\ ~(x - y <= (x - y) / &2)`;
              REAL_NOT_LT]] THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `J:idx->bool` TR_TENSOR_BITS_NONNEG) THEN DISCH_TAC THEN
  ABBREV_TAC `ep = d / (&1 + tr_tensor_bits (J:idx->bool))` THEN
  SUBGOAL_THEN `&0 < ep /\ ep * (&1 + tr_tensor_bits (J:idx->bool)) = d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_RMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `ep:real`] TR_TENSOR_FLAT_CAP_FAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `z:real^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_FLAT_CAP_CHAIN) THEN
  MP_TAC(ISPECL
   [`Kc:complex->bool`; `H:(real^2)layout->(idx->complex)->real option`;
    `v:complex->real`; `P:(real^2)layout->(idx->complex)->real option`;
    `tr_tensor_flat_cap_label (--z INSERT (z:real^2) INSERT s) J`;
    `tr_tensor_flat_cap_edge (--z:real^2) z J`;
    `rh_flex_price_real (P:(real^2)layout->(idx->complex)->real option)
       (tr_tensor_flat_sh (--z INSERT (z:real^2) INSERT s) J)
       (tr_tensor_shared complex_ring (--z INSERT z INSERT s)) / log(&2)`;
    `dist(--z:real^2,z) * tr_tensor_bits (J:idx->bool)`; `&0`; `&0`]
   RH_ENVELOPE_RELAY_LE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ENVELOPE_RELAY_LABEL; RH_ENVELOPE_RELAY_EDGE;
                TR_TENSOR_FLAT_RESO_GIVES_PUSH; tr_tensor_flat_cap_label;
                tr_tensor_flat_cap_edge; TR_TENSOR_FLAT_PUSH_SH_WIRE;
                FINITE_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_flat_width (--z INSERT (z:real^2) INSERT s) *
    tr_tensor_bits (J:idx->bool) <=
    (dist(--z,z) + ep) * tr_tensor_bits J`
  MP_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_ENVELOPE_RELAY_CHAIN; TR_TENSOR_FLAT_CAP_CHAIN; FINITE_INSERT;
              NORM_NEG]);;
