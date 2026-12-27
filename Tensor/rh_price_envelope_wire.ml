(* ========================================================================= *)
(* Wire calibration by concatenation. Given a nonzero integral test tensor,  *)
(* a point of the compact space of the setting wins on it (the product       *)
(* formula inequality) and at the same time attains the cold prices of all   *)
(* wires at all places of the setting                                        *)
(* (RH_ENVELOPE_SETTING_EXISTS_WIRE_TIGHT), by the spending trick of the     *)
(* compact selection lemma: the space is acted on by the translations of     *)
(* the plane (pulling prices back along the sites), and the nonpositive      *)
(* balance of a wire is spendable since n wires placed end to end dominate   *)
(* one long wire (concatenation and additivity of distance) up to a bounded  *)
(* archimedean cost.                                                         *)
(*                                                                           *)
(*   rh_flex_price_on_sites P f     the price P pulled back along the map    *)
(*                                  f of the sites                           *)
(*   rh_envelope_wire_tight k H P   P has the cold price H on all wires      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_envelope_score.ml,               *)
(* Tensor/rh_price_envelope_admissible.ml, and                               *)
(* Tensor/tr_schanuel_thermal_price_compact_selection.ml).                   *)
(* - Flexible prices are value functions with rh_flex_price k v P;           *)
(*   rh_flex_price_on_sites P f is the value function                        *)
(*   \L TT. P (tr_tensor_layout_map L f) TT, again a flexible price          *)
(*   (RH_FLEX_PRICE_ON_SITES).                                               *)
(* - A wire alphabet is a FINITE nonempty set X of idx; the wire is          *)
(*   tr_tensor_wire k on the format ixprod X X of                            *)
(*   tr_tensor_layout_wire a b X; that it is not zero is the existence of a  *)
(*   point of ixprod X X where it is not ring_0 k (for a field k:            *)
(*   RH_WIRE_NE_ZERO). The cold price of the wire is                         *)
(*   SOME(dist(a,b) * log(&(CARD X))) (RH_ENVELOPE_VAL_WIRE).                *)
(* - rh_envelope_wire_tight quantifies over the FINITE nonempty sets X of    *)
(*   idx.                                                                    *)
(* - RH_ENVELOPE_SETTING_EXISTS_WIRE_TIGHT: the point is a point p of the    *)
(*   topspace of rh_envelope_setting_space k H s t, with the price p P at    *)
(*   the place P IN s.                                                       *)
(* - The action on the points (the shift of the sites by a vector), the      *)
(*   score system and the wire penalties are the internal lemmas             *)
(*   RH_ENVELOPE_WIRE_...                                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_envelope_score.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/rh_price_joint_convex.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
needs "Tensor/tr_schanuel_thermal_price_compact_selection.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Wires and pulled back prices.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_WIRE_NE_ZERO = prove
 (`!(k:A ring) (X:idx->bool).
        field k /\ FINITE X /\ ~(X = {})
        ==> ?x. x IN ixprod X X /\ ~(tr_tensor_wire k x = ring_0 k)`,
  ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_WIRE_APPLY; FIELD_NONTRIVIAL]);;

let rh_flex_price_on_sites = new_definition
 `rh_flex_price_on_sites (P:flex_price) (f:R->S) =
    \(L:(R)layout) TT. P (tr_tensor_layout_map L f) TT`;;

let RH_FLEX_PRICE_ON_SITES = prove
 (`!(k:A ring) v (P:flex_price) (f:R->S).
        rh_flex_price k v P ==> rh_flex_price k v (rh_flex_price_on_sites P f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_flex_price; rh_flex_price_on_sites] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_REL_MAP];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP];
    MAP_EVERY X_GEN_TAC [`L:(R)layout`; `M:(R)layout`; `TT:idx->A`;
                         `U:idx->A`; `g:idx->A`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `g:idx->A` THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP; GSYM TR_TENSOR_LAYOUT_MAP_PROD] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MAP THEN ASM_REWRITE_TAC[]]);;

let RH_WIRE_IN_CARRIER = prove
 (`!(k:A ring) x. tr_tensor_wire k x IN ring_carrier k`,
  ASM_SMT_TAC[TR_TENSOR_WIRE_APPLY; RING_0; RING_1]);;

let RH_FLEX_PRICE_VAL_WIRE = prove
 (`!(k:A ring) v (P:flex_price) a b X.
        rh_flex_price k v P /\ FINITE X /\ ~(X = {})
        ==> P (tr_tensor_layout_wire a b X) (tr_tensor_wire k) =
            SOME(rh_flex_price_real P (tr_tensor_layout_wire a b X)
                   (tr_tensor_wire k))`,
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL; RH_WIRE_IN_CARRIER;
    TR_TENSOR_LAYOUT_REL_WIRE; RH_WIRE_NE_ZERO; RH_FLEX_PRICE_FIELD]);;

let RH_FLEX_PRICE_WIRE_TRIANGLE = prove
 (`!(k:A ring) v (P:flex_price) a b c X.
        rh_flex_price k v P /\ FINITE X /\ ~(X = {})
        ==> rh_flex_price_real P (tr_tensor_layout_wire a c X)
              (tr_tensor_wire k) <=
            rh_flex_price_real P (tr_tensor_layout_wire a b X)
              (tr_tensor_wire k) +
            rh_flex_price_real P (tr_tensor_layout_wire b c X)
              (tr_tensor_wire k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ nonarchimedean_absolute_value k v`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_flex_price]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `e:idx` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  ASSUME_TAC(ISPEC `k:A ring` RH_WIRE_IN_CARRIER) THEN
  MP_TAC(SPEC_ALL RH_WIRE_NE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?p. p IN tr_tensor_layout_fmt
               (tr_tensor_layout_prod (tr_tensor_layout_wire (a:S) b X)
                                      (tr_tensor_layout_wire b c X)) /\
        ~(tr_tensor_tmul (k:A ring) (tr_tensor_wire k) (tr_tensor_wire k) p =
          ring_0 k)`
  ASSUME_TAC THENL
   [EXISTS_TAC `ixpair (ixpair (e:idx) e) (ixpair e e)` THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD;
                TR_TENSOR_TMUL_APPLY; TR_TENSOR_WIRE_APPLY; RING_MUL_LID;
                  TR_TENSOR_LAYOUT_REL_WIRE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_wire (a:S) b X`;
                 `tr_tensor_layout_wire (b:S) c X`;
                 `tr_tensor_wire (k:A ring)`; `tr_tensor_wire (k:A ring)`]
         RH_FLEX_PRICE_REAL_TMUL) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_WIRE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `rh_bot_le ((P:flex_price)
                 (tr_tensor_layout_wire a c X) (tr_tensor_wire k))
              (P (tr_tensor_layout_prod (tr_tensor_layout_wire (a:S) b X)
                                        (tr_tensor_layout_wire b c X))
                 (tr_tensor_tmul (k:A ring) (tr_tensor_wire k)
                    (tr_tensor_wire k)))`
  MP_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL; RH_BOT_LE; TR_TENSOR_TMUL_APPLY;
      RING_MUL; TR_TENSOR_LAYOUT_REL_WIRE]] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `v:A->real`; `tr_tensor_layout_atom (b:S) X`;
    `\p. ixpair (ixpair (ixfst (ixfst p)) (ixsnd p))
                (ixpair (ixsnd p) (ixsnd (ixfst p)))`;
    `\p:idx. ring_1 (k:A ring)`] THEN
  ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL; TR_TENSOR_LAYOUT_REL_WIRE] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_layout_wire] THEN TR_TENSOR_LAYOUT_LOCAL_TAC;
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONST THEN REWRITE_TAC[RING_1];
    ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL; REAL_LE_REFL];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FORALL_IN_IXPROD] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `z:idx`] THEN STRIP_TAC THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; TR_TENSOR_WIRE_APPLY] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (X:idx->bool)
        (\w:idx. if w = x then (if x = z then ring_1 k else ring_0 k)
                 else ring_0 (k:A ring))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SMT_TAC[RING_1];
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO; RING_0; RING_1]]]);;

(* ------------------------------------------------------------------------- *)
(* Wire tightness.                                                           *)
(* ------------------------------------------------------------------------- *)

let rh_envelope_wire_tight = new_definition
 `rh_envelope_wire_tight (k:A ring)
      (H:plane_price)
      (P:plane_price) <=>
    !a b (X:idx->bool).
        FINITE X /\ ~(X = {})
        ==> P (tr_tensor_layout_wire a b X) (tr_tensor_wire k) =
            H (tr_tensor_layout_wire a b X) (tr_tensor_wire k)`;;

let RH_ENVELOPE_VAL_WIRE = prove
 (`!(k:A ring) (H:plane_price) a b (X:idx->bool).
        rh_cold_price k H /\ FINITE X /\ ~(X = {})
        ==> H (tr_tensor_layout_wire a b X) (tr_tensor_wire k) =
            SOME(dist(a,b) * log(&(CARD X)))`,
  ASM_SMT_TAC[RH_COLD_PRICE_PRICE; TR_TENSOR_FLAT_CAP_WIDTH_PAIR;
    RH_PRICE_VAL_WIRE]);;

let RH_ENVELOPE_WIRE_ADMISSIBLE_SHIFT = prove
 (`!(k:A ring) v (H:plane_price) P (z:real^2).
        rh_cold_price k H /\ P IN rh_envelope_points k v H
        ==> rh_flex_price_on_sites P (\x. x + z) IN rh_envelope_points k v H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_envelope_points; IN_ELIM_THM;
    rh_envelope_admissible] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_ON_SITES THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[GSYM rh_envelope_admissible] THEN
  MATCH_MP_TAC RH_ENVELOPE_ADMISSIBLE_OF_CRUDE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_envelope_below_cost; rh_flex_price_on_sites] THEN
    ASM_SMT_TAC[rh_envelope_below_cost; TR_TENSOR_LAYOUT_REL_MAP;
      RH_PRICE_VAL_TRANSLATION];
    ALL_TAC] THEN
  X_GEN_TAC `s:real^2->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_FLEX_PRICE_FOLD_CRUDE THEN
  EXISTS_TAC `tr_tensor_flat_width (IMAGE (\x:real^2. x + z) s)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RH_PRICE_WIDTH_NONNEG; FINITE_IMAGE; IMAGE_EQ_EMPTY]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (\x:real^2. x + z) s`) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; rh_flex_price_fold;
    rh_flex_price_on_sites] THEN
  DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_SUPP_MAP; TR_TENSOR_LAYOUT_REL_MAP] THEN
  ASM SET_TAC[]);;

let RH_ENVELOPE_WIRE_WEIGHT_POS = prove
 (`!(k:B ring) H s t P.
        rh_envelope_setting k H s t /\ P IN s
        ==> &0 < tr_arith_place_weight k (INR P)`,
  ASM_SMT_TAC[rh_envelope_setting; TR_ARITH_PLACE_WEIGHT_POS; tr_arith_place;
    IN_IMAGE]);;

let RH_ENVELOPE_WIRE_BALANCE_SHIFT = prove
 (`!(k:B ring) H s t L TT p (z:real^2).
        rh_envelope_setting k H s t /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> rh_envelope_setting_balance k H s L TT
              (RESTRICTION s (\P. rh_flex_price_on_sites (p P) (\x. x + z))) =
            rh_envelope_setting_balance k H s
              (tr_tensor_layout_map L (\x. x + z)) TT p`,
  ASM_SMT_TAC[rh_envelope_setting; RH_COLD_PRICE_PRICE; rh_envelope_setting_balance;
    rh_envelope_setting_gap; SUM_EQ; RESTRICTION; rh_flex_price_real;
    rh_flex_price_on_sites; RH_PRICE_TRANSLATION]);;

let RH_ENVELOPE_WIRE_SCORE_SHIFT = prove
 (`!(k:B ring) H s t L TT p (z:real^2).
        rh_envelope_setting k H s t /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> rh_envelope_setting_score k H s t L TT
              (RESTRICTION s (\P. rh_flex_price_on_sites (p P) (\x. x + z))) =
            rh_envelope_setting_score k H s t
              (tr_tensor_layout_map L (\x. x + z)) TT p`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_envelope_setting_score;
    RH_ENVELOPE_WIRE_BALANCE_SHIFT; TR_TENSOR_LAYOUT_REL_MAP]);;

let RH_ENVELOPE_WIRE_SHIFT_IN = prove
 (`!(k:B ring) H s t p (z:real^2).
        rh_envelope_setting k H s t /\
        p IN topspace (rh_envelope_setting_space k H s t)
        ==> RESTRICTION s (\P. rh_flex_price_on_sites (p P) (\x. x + z)) IN
            topspace (rh_envelope_setting_space k H s t)`,
  ASM_SMT_TAC[RH_ENVELOPE_SETTING_IN_TOPSPACE; IN; RESTRICTION_IN_EXTENSIONAL;
    RESTRICTION; RH_ENVELOPE_WIRE_ADMISSIBLE_SHIFT; rh_envelope_setting]);;

let RH_ENVELOPE_WIRE_SCORE_SYSTEM = prove
 (`!(k:B ring) H s t.
        rh_envelope_setting k H s t
        ==> tr_schanuel_thermal_price_score_system ((+):real^2->real^2->real^2)
              (topspace (rh_envelope_setting_space k H s t))
              (\z p. RESTRICTION s
                       (\P. rh_flex_price_on_sites (p P) (\x. x + z)))
              (rh_envelope_setting_scores k H s t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ENVELOPE_SETTING_SCORES) THEN
  ASM_SIMP_TAC[tr_schanuel_thermal_price_score_system; MONOIDAL_VECTOR_ADD;
    NEUTRAL_VECTOR_ADD; RH_ENVELOPE_WIRE_SHIFT_IN] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:(B->bool)->plane_price_b` THEN
    REWRITE_TAC[RH_ENVELOPE_SETTING_IN_TOPSPACE] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[RESTRICTION] THEN
    X_GEN_TAC `P:B->bool` THEN COND_CASES_TAC THENL
     [REWRITE_TAC[rh_flex_price_on_sites; VECTOR_ADD_RID;
                  TR_TENSOR_LAYOUT_MAP_ID; ETA_AX];
      ASM_SMT_TAC[IN; IN_EXTENSIONAL]];
    MAP_EVERY X_GEN_TAC
     [`z1:real^2`; `z2:real^2`; `p:(B->bool)->plane_price_b`] THEN
    DISCH_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[RESTRICTION] THEN
    X_GEN_TAC `P:B->bool` THEN COND_CASES_TAC THEN
    REWRITE_TAC[rh_flex_price_on_sites; GSYM(CONJUNCT1(SPEC_ALL
      TR_TENSOR_LAYOUT_MAP_COMP)); VECTOR_ADD_ASSOC];
    MAP_EVERY X_GEN_TAC [`f:((B->bool)->plane_price_b)->real`; `z:real^2`] THEN
    REWRITE_TAC[rh_envelope_setting_scores; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:(real^2)layout` (X_CHOOSE_THEN `TT:idx->B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`tr_tensor_layout_map L (\x:real^2. x + z)`; `TT:idx->B`] THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN
    X_GEN_TAC `p:(B->bool)->plane_price_b` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RH_ENVELOPE_WIRE_SHIFT_IN] THEN
    MATCH_MP_TAC RH_ENVELOPE_WIRE_SCORE_SHIFT THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET];
    ASM_SMT_TAC[RH_ENVELOPE_SETTING_WIN]]);;

let RH_ENVELOPE_WIRE_GAP_NONPOS = prove
 (`!(k:B ring) H s t p P a b (X:idx->bool).
        rh_envelope_setting k H s t /\
        p IN topspace (rh_envelope_setting_space k H s t) /\
        P IN s /\ FINITE X /\ ~(X = {})
        ==> rh_flex_price_real (p P) (tr_tensor_layout_wire a b X)
              (tr_tensor_wire k) <=
            rh_flex_price_real H (tr_tensor_layout_wire a b X)
              (tr_tensor_wire k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RH_ENVELOPE_SETTING_IN_TOPSPACE] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ENVELOPE_SETTING_ULTRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[rh_envelope_points;
    IN_ELIM_THM; rh_envelope_admissible] THEN
  ASM_SMT_TAC[rh_envelope_setting; RH_COLD_PRICE_PRICE; RH_ENVELOPE_UPPER;
              RH_WIRE_IN_CARRIER; TR_TENSOR_WIRE_APPLY; ABSOLUTE_VALUE_1;
              ABSOLUTE_VALUE_0; RH_FLEX_PRICE_VAL_WIRE; RH_BOT_LE]);;

let RH_ENVELOPE_WIRE_BAL_NONPOS = prove
 (`!(k:B ring) H s t p a b (X:idx->bool).
        rh_envelope_setting k H s t /\
        p IN topspace (rh_envelope_setting_space k H s t) /\
        FINITE X /\ ~(X = {})
        ==> rh_envelope_setting_balance k H s (tr_tensor_layout_wire a b X)
              (tr_tensor_wire k) p <= &0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_envelope_setting_balance; rh_envelope_setting_gap] THEN
  ONCE_REWRITE_TAC[GSYM REAL_NEG_GE0] THEN REWRITE_TAC[GSYM SUM_NEG] THEN
  MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ARITH `--(w * (a - b)) = w * (b - a)`] THEN
  ASM_SMT_TAC[REAL_LE_MUL; RH_ENVELOPE_WIRE_WEIGHT_POS; REAL_SUB_LE;
    RH_ENVELOPE_WIRE_GAP_NONPOS]);;

let RH_ENVELOPE_WIRE_BAL_TRIANGLE = prove
 (`!(k:B ring) H s t p a b c (X:idx->bool).
        rh_envelope_setting k H s t /\
        p IN topspace (rh_envelope_setting_space k H s t) /\
        FINITE X /\ ~(X = {}) /\ dist(a,c) = dist(a,b) + dist(b,c)
        ==> rh_envelope_setting_balance k H s (tr_tensor_layout_wire a c X)
              (tr_tensor_wire k) p <=
            rh_envelope_setting_balance k H s (tr_tensor_layout_wire a b X)
              (tr_tensor_wire k) p +
            rh_envelope_setting_balance k H s (tr_tensor_layout_wire b c X)
              (tr_tensor_wire k) p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_envelope_setting]) THEN
  SUBGOAL_THEN
   `!x y. rh_flex_price_real (H:plane_price_b)
            (tr_tensor_layout_wire x y X) (tr_tensor_wire k) =
          dist(x,y) * log(&(CARD(X:idx->bool)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_flex_price_real; RH_ENVELOPE_VAL_WIRE; rh_bot_unbot];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_envelope_setting_balance; rh_envelope_setting_gap;
    GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; RH_ENVELOPE_WIRE_WEIGHT_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_envelope_setting_av (k:B ring) t P`;
                 `(p:(B->bool)->plane_price_b) P`;
                 `a:real^2`; `b:real^2`; `c:real^2`; `X:idx->bool`]
         RH_FLEX_PRICE_WIRE_TRIANGLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `p IN topspace (rh_envelope_setting_space (k:B ring) H s t)` THEN
    ASM_SIMP_TAC[RH_ENVELOPE_SETTING_IN_TOPSPACE; rh_envelope_points; IN_ELIM_THM];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

let RH_ENVELOPE_WIRE_CHAIN = prove
 (`!(k:B ring) H s t p a d (X:idx->bool) n.
        rh_envelope_setting k H s t /\
        p IN topspace (rh_envelope_setting_space k H s t) /\
        FINITE X /\ ~(X = {})
        ==> rh_envelope_setting_balance k H s
              (tr_tensor_layout_wire a (a + &n % d) X) (tr_tensor_wire k) p <=
            sum {i | i < n}
              (\i. rh_envelope_setting_balance k H s
                     (tr_tensor_layout_wire a (a + d) X) (tr_tensor_wire k)
                     (RESTRICTION s
                        (\P. rh_flex_price_on_sites (p P) (\x. x + &i % d))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(ISPEC `k:B ring` RH_WIRE_IN_CARRIER) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[NUMSEG_CLAUSES_LT; SUM_CLAUSES; RH_ENVELOPE_WIRE_BAL_NONPOS];
    ALL_TAC] THEN
  SIMP_TAC[NUMSEG_CLAUSES_LT; SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
    LT_REFL] THEN
  TRANS_TAC REAL_LE_TRANS `rh_envelope_setting_balance (k:B ring) H s
    (tr_tensor_layout_wire a (a + &n % d) X) (tr_tensor_wire k) p +
    rh_envelope_setting_balance k H s (tr_tensor_layout_wire (a + &n % d) (a + &(SUC
    n) % d) X) (tr_tensor_wire k) p` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_ENVELOPE_WIRE_BAL_TRIANGLE THEN EXISTS_TAC `t:real` THEN
    ASM_REWRITE_TAC[dist; NORM_ARITH `norm(a - (a + x:real^N)) = norm x`;
      NORM_ARITH `norm((a + x) - (a + y):real^N) = norm(x - y)`;
      GSYM VECTOR_SUB_RDISTRIB; NORM_MUL; REAL_ABS_NUM; GSYM REAL_OF_NUM_SUC;
      REAL_ARITH `abs(n - (n + &1)) = &1`; REAL_MUL_LID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= s /\ y = c ==> x + y <= c + s`) THEN
  ASM_SIMP_TAC[RH_ENVELOPE_WIRE_BALANCE_SHIFT] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_MAP_PROD;
    TR_TENSOR_LAYOUT_MAP_ATOM; GSYM REAL_OF_NUM_SUC; VECTOR_ADD_RDISTRIB;
    VECTOR_MUL_LID] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN VECTOR_ARITH_TAC);;

let RH_ENVELOPE_WIRE_PENALTY = prove
 (`!(k:B ring) H s t a b (X:idx->bool).
        rh_envelope_setting k H s t /\ FINITE X /\ ~(X = {})
        ==> rh_envelope_setting_balance k H s (tr_tensor_layout_wire a b X)
              (tr_tensor_wire k) IN
            tr_schanuel_thermal_price_score_system_penalties
              ((+):real^2->real^2->real^2) (rh_envelope_setting_space k H s t)
              (\z p. RESTRICTION s
                       (\P. rh_flex_price_on_sites (p P) (\x. x + z)))
              (rh_envelope_setting_scores k H s t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_envelope_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASSUME_TAC(ISPEC `k:B ring` RH_WIRE_IN_CARRIER) THEN
  REWRITE_TAC[tr_schanuel_thermal_price_score_system_penalties; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_ENVELOPE_SETTING_CONTINUOUS_BALANCE];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_ENVELOPE_WIRE_BAL_NONPOS]] THEN
  REWRITE_TAC[tr_schanuel_thermal_price_score_system_score_approx] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `C = t * rh_price_arch (k:B ring) (ixprod X X) (tr_tensor_wire k)` THEN
  MP_TAC(SPEC `C / e` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN `C < &(N + 1) * e` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`{i | i < N + 1}`; `\i. &i % (b - a:real^2)`;
    `rh_envelope_setting_score (k:B ring) H s t
       (tr_tensor_layout_wire a (a + &(N + 1) % (b - a)) X)
       (tr_tensor_wire k)`] THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `0` THEN ARITH_TAC;
    ASM_SMT_TAC[RH_ENVELOPE_SETTING_SCORE_MEM; TR_TENSOR_LAYOUT_REL_WIRE;
      TR_TENSOR_WIRE_APPLY; RING_1; RING_0; RING_OF_INTEGERS; RH_WIRE_NE_ZERO];
    X_GEN_TAC `p:(B->bool)->plane_price_b` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[rh_envelope_setting_score;
      TR_TENSOR_LAYOUT_REL_WIRE; SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST;
      CARD_NUMSEG_LT] THEN
    MP_TAC(ISPECL [`k:B ring`; `H:plane_price_b`;
                   `s:(B->bool)->bool`; `t:real`; `p:(B->bool)->plane_price_b`;
                   `a:real^2`; `b - a:real^2`; `X:idx->bool`; `N + 1`]
           RH_ENVELOPE_WIRE_CHAIN) THEN
    ASM_REWRITE_TAC[VECTOR_ARITH `a + (b - a):real^N = b`] THEN
    ASM_REAL_ARITH_TAC]);;

let RH_ENVELOPE_SETTING_EXISTS_WIRE_TIGHT = prove
 (`!(k:B ring) H s t L TT.
        rh_envelope_setting k H s t /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
        ==> ?p. p IN topspace (rh_envelope_setting_space k H s t) /\
                &0 <= rh_envelope_setting_score k H s t L TT p /\
                !P. P IN s ==> rh_envelope_wire_tight k H (p P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_envelope_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MP_TAC(ISPECL
   [`(+):real^2->real^2->real^2`;
    `rh_envelope_setting_space (k:B ring) H s t`;
    `\z p. RESTRICTION s
             (\P. rh_flex_price_on_sites
                    ((p:(B->bool)->plane_price_b) P)
                    (\x:real^2. x + z))`;
    `rh_envelope_setting_scores (k:B ring) H s t`;
    `rh_envelope_setting_score (k:B ring) H s t L TT`]
   TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_SATURATE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ENVELOPE_WIRE_SCORE_SYSTEM;
                RH_ENVELOPE_SETTING_SPACE_COMPACT;
                RH_ENVELOPE_SETTING_CONTINUOUS_SCORE;
                TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_SCORE_APPROX;
                RH_ENVELOPE_SETTING_SCORE_MEM; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `p:(B->bool)->plane_price_b` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_envelope_wire_tight] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `rh_envelope_setting_balance (k:B ring) H s
      (tr_tensor_layout_wire a b X) (tr_tensor_wire k)`) THEN
  ASM_SIMP_TAC[RH_ENVELOPE_WIRE_PENALTY; rh_envelope_setting_balance] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\P. --(tr_arith_place_weight (k:B ring) (INR P) *
            rh_envelope_setting_gap (H:plane_price_b)
              (tr_tensor_layout_wire a b X) (tr_tensor_wire k) P p)`;
    `s:(B->bool)->bool`] SUM_POS_EQ_0) THEN
  ASM_REWRITE_TAC[SUM_NEG; REAL_NEG_EQ_0] THEN ANTS_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[rh_envelope_setting_gap;
                REAL_ARITH `&0 <= --(w * (a - b)) <=> &0 <= w * (b - a)`] THEN
    ASM_SMT_TAC[REAL_LE_MUL; RH_ENVELOPE_WIRE_WEIGHT_POS;
      REAL_SUB_LE; RH_ENVELOPE_WIRE_GAP_NONPOS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ENTIRE; rh_envelope_setting_gap; RH_ENVELOPE_WIRE_WEIGHT_POS;
    REAL_LT_IMP_NZ; REAL_SUB_0] THEN
  UNDISCH_TAC `p IN topspace (rh_envelope_setting_space (k:B ring) H s t)` THEN
  REWRITE_TAC[RH_ENVELOPE_SETTING_IN_TOPSPACE] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[rh_envelope_points; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_WIRE]);;
