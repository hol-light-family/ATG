(* ========================================================================= *)
(* The price bound for local choices. A cold price with the purely           *)
(* archimedean obstruction rh_price_height_arch_only satisfies the menu      *)
(* bound abc_height_price_menu (application of ABC_HEIGHT_PRICE_HEIGHT by    *)
(* expansion to powers, with a uniform threshold and a crude price           *)
(* summation bound: the toll is linear, rather than logarithmic, in the      *)
(* reciprocal of the saving fraction).                                       *)
(*                                                                           *)
(*   ABC_HEIGHT_PRICE_MENU         the menu bound                            *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_height_price_spec.ml and                 *)
(* ABC/abc_height_price_offers.ml): the archimedean obstruction is           *)
(* rh_price_height_arch_only k H, the menu bound is                          *)
(* abc_height_price_menu k H; rh_cold_price k H and number_field k are       *)
(* hypotheses.                                                               *)
(* The internal lemmas are ABC_HEIGHT_PRICE_BOUND_ENTRIES (entry bounds)     *)
(* and ABC_HEIGHT_PRICE_GAP_TEST (the gap test).                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_height_price_spec.ml";;
needs "Tensor/rh_price_height_arch_only.ml";;
needs "ABC/abc_height_price_height.ml";;
needs "Tensor/rh_price_arch.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/tr_arith_place_value.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The menu bound from the archimedean obstruction.                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: entry bounds and the gap test.                           *)
(* ------------------------------------------------------------------------- *)

let ABC_HEIGHT_PRICE_BOUND_ENTRIES = prove
 (`!(k:A ring) v (X:idx->bool) (TT:idx->A) a e.
        number_field k /\ v IN tr_arith_place k /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!x. x IN X ==> tr_arith_place_abv k v (TT x) <= exp a) /\
        &0 <= e /\ lib_rlog(&(CARD X)) <= e
        ==> abc_height_price_bound k v X TT (a + tr_arith_gauge_arch v e)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_SUM_THM; ABC_HEIGHT_PRICE_PLACE_LEMMA;
              abc_height_price_bound; ABC_HEIGHT_PRICE_GA_INF;
              ABC_HEIGHT_PRICE_GA_FIN; REAL_ADD_RID; TR_ARITH_PLACE_ABV_INF;
              TR_ARITH_PLACE_ABV_FIN] THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`w:A->real`; `X:idx->bool`; `TT:idx->A`; `a:real`;
                       `e:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRICE_ARCH_PLACE_FACTS) THEN
  REWRITE_TAC[rh_price_arch_eu] THEN MATCH_MP_TAC REAL_LE_LSQRT THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN
  TRANS_TAC REAL_LE_TRANS `sum (X:idx->bool) (\x. exp a pow 2)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE; REAL_POW_LE2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST; REAL_EXP_ADD; REAL_POW_MUL] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_POW_2; LIB_RLOG_POS; EXP_LOG; REAL_EXP_MONO_LE;
    REAL_POW_2; REAL_EXP_ADD]);;

let ABC_HEIGHT_PRICE_GAP_TEST = prove
 (`!(k:A ring) (H:plane_price) s L TT p g theta a b
    mu.
        number_field k /\ rh_cold_price k H /\ rh_price_height_arch_only k H /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        (!v. v IN tr_arith_place k
             ==> abc_height_price_bound k v (tr_tensor_layout_fmt L) TT (b v)) /\
        (!v. v IN tr_arith_place k
             ==> ?Y. (!x. x IN tr_tensor_layout_fmt L
                          ==> Y x IN ring_carrier k) /\
                     rh_bot_le (H L Y) (SOME p) /\
                     abc_height_price_bound k v (tr_tensor_layout_fmt L)
                       (\x. ring_sub k (TT x) (Y x)) (a v)) /\
        &0 < theta /\ theta <= &1 /\
        &2 * rh_price_height_toll s + &1 <= theta * g /\
        tr_arith_gauge_has_mean k
          (\v. abc_height_price_blend v theta (a v) (b v)) mu /\
        mu < &0
        ==> rh_bot_le (H L TT) (SOME(p + g))`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_HEIGHT_OBSTRUCTION_FLEX) THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (TT:idx->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (TT:idx->A) x = ring_0 k` THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; RH_BOT_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  DISCH_TAC THEN
  ABBREV_TAC `rT = rh_flex_price_real (H:plane_price) L TT` THEN
  SUBGOAL_THEN `(H:plane_price) L TT = SOME rT` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RH_BOT_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `~(p + g < rT) ==> rT <= p + g`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `H:plane_price`;
                 `s:real^2->bool`; `L:(real^2)layout`; `TT:idx->A`;
                 `rT:real`;
                 `\v. abc_height_price_blend v theta
                        ((a:(A->real)+(A->bool)->real) v)
                        ((b:(A->real)+(A->bool)->real) v)`;
                 `mu:real`; `&1`] ABC_HEIGHT_PRICE_HEIGHT) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
  REWRITE_TAC[LE_REFL; REAL_MUL_RID] THEN
  X_GEN_TAC `v:(A->real)+(A->bool)` THEN DISCH_TAC) THEN
  (DISJ_CASES_TAC(REAL_ARITH
    `(a:(A->real)+(A->bool)->real) v <= b v \/ b v <= a v`) THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `v:(A->real)+(A->bool)` o
      check (fun th -> is_forall(concl th) &&
             can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "rh_bot_le")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Y:idx->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `abc_height_price_cut k (TT:idx->A) Y N theta` THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW; abc_height_price_cut;
                RH_PRICE_HEIGHT_OBSTRUCTION_LOW_HIGH_CARRIER] THEN
    REWRITE_TAC[GSYM abc_height_price_cut] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ABC_HEIGHT_PRICE_CUT_FEE; RH_BOT_LE_TRANS;
        RH_BOT_LE];
      ASM_SIMP_TAC[ABC_HEIGHT_PRICE_CUT_BOUND; TR_TENSOR_LAYOUT_FINITE]];
    EXISTS_TAC `\x:idx. ring_0 k:A` THEN
    REWRITE_TAC[RING_0; TR_TENSOR_LAYOUT_REL_POW] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; RING_0; RH_BOT_LE];
      ALL_TAC] THEN
    SIMP_TAC[RING_SUB_RZERO; RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_CARRIER;
             ETA_AX] THEN
    MATCH_MP_TAC ABC_HEIGHT_PRICE_BOUND_MONO THEN
    EXISTS_TAC `&N * (b:(A->real)+(A->bool)->real) v` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_HEIGHT_PRICE_BOUND_POW; TR_TENSOR_LAYOUT_FINITE];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS;
        abc_height_price_blend] THEN
      MP_TAC(ISPECL [`v:(A->real)+(A->bool)`; `&2`]
             TR_ARITH_GAUGE_ARCH_NONNEG) THEN
      SUBGOAL_THEN `&0 <= (&1 - theta) * ((a:(A->real)+(A->bool)->real) v - b v)`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC]]));;

let ABC_HEIGHT_PRICE_MENU = prove
 (`!(k:A ring) (H:plane_price).
        number_field k /\ rh_cold_price k H /\ rh_price_height_arch_only k H
        ==> abc_height_price_menu k H`,
  (REPEAT STRIP_TAC THEN REWRITE_TAC[abc_height_price_menu] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= zeta * h / &8` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(tr_tensor_layout_fmt (L:(real^2)layout))` ASSUME_TAC
  THENL [REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE]; ALL_TAC] THEN
  MATCH_MP_TAC ABC_HEIGHT_PRICE_GAP_TEST THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `s:real^2->bool`; `zeta / &100`;
    `\v. (a:(A->real)+(A->bool)->real) v +
         tr_arith_gauge_arch v (zeta * h / &8)`;
    `\v:(A->real)+(A->bool). tr_arith_gauge_arch v (&10 * h) +
                             tr_arith_gauge_arch v (zeta * h / &8)`;
    `(&1 - zeta / &100) *
       (tr_arith_gauge_mean (k:A ring) a + zeta * h / &8) +
     zeta / &100 * (&10 * h + zeta * h / &8) + &2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC) THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_IS_INTEGRAL_IFF; ABC_HEIGHT_PRICE_PLACE_LEMMA;
     TR_ARITH_PLACE_ABV_FIN; ABC_HEIGHT_PRICE_GA_FIN; REAL_EXP_0];
    ASM_SMT_TAC[ABC_HEIGHT_PRICE_BOUND_ENTRIES];
    ASM_SMT_TAC[ABC_HEIGHT_PRICE_BOUND_ENTRIES; RING_SUB];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_FIELD
     `&0 < z ==> z / &100 * a * &300 / z = &3 * a`] THEN
  SUBGOAL_THEN `&0 <= tr_tensor_flat_width s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_COLD_PRICE_PRICE; RH_PRICE_WIDTH_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_price_height_toll s <= tr_tensor_flat_width s`
  MP_TAC THENL
   [REWRITE_TAC[rh_price_height_toll] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[ABC_HEIGHT_PRICE_LOG2_LEMMA];
    ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[ABC_HEIGHT_PRICE_BLEND_MEAN; TR_ARITH_GAUGE_HAS_MEAN_ADD;
      TR_ARITH_GAUGE_HAS_MEAN_ARCH; TR_ARITH_GAUGE_LIGHT_HAS_MEAN];
    SUBGOAL_THEN
   `(&1 - zeta / &100) * tr_arith_gauge_mean (k:A ring) a <=
    (&1 - zeta / &100) * (--zeta * h / &2)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `zeta * (zeta * h) <= &1 * (zeta * h)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC]);;
