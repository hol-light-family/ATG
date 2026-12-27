(* ========================================================================= *)
(* Proof of the marked tensor bound of section 11.3 of the abc paper         *)
(* (statement: ABC/abc_cost_marked_spec.ml). A marked tensor with a probe    *)
(* difference at the distinguished position is no dearer than the m-fold     *)
(* product at the next step (one local restriction); with the                *)
(* distinguished probe its absolute values are bounded at each place         *)
(* (transport entries are integral); the threshold bounds the number of      *)
(* entries; the placewise choice rule (abc_height_price_menu) with the       *)
(* decomposition difference + small probe at each place, and the price       *)
(* increment at the target, give the bound.                                  *)
(*                                                                           *)
(*   ABC_COST_MARKED_BOUND                the marked tensor bound            *)
(*                                                                           *)
(* Encoding: as in ABC/abc_cost_marked_spec.ml.                              *)
(* - The marked tensor bound has no constant of its own:                     *)
(*   ABC_COST_MARKED_BOUND states it. It is about all number fields: the     *)
(*   theorem is polymorphic in A and quantifies over the rings k:A ring      *)
(*   with field k and number_field k. The typing is in the hypotheses: the   *)
(*   data d with abc_cost_data k sc on the labels i < N, the price H with    *)
(*   rh_cold_price k H, the label i with i < abc_scale_big_n sc. That the    *)
(*   data are tall, the menu, and that the data win at i are                 *)
(*   abc_cost_data_tall, abc_height_price_menu and                           *)
(*   abc_loose_probe_data_wins of the loose probe data                       *)
(*   abc_cost_data_to_loose_probe_data d. The tensors are                    *)
(*   abc_cost_data_u k sc d j and abc_cost_data_c k sc d i (over k); the     *)
(*   real price is rh_flex_price_real H and the price is H; the bound is     *)
(*   rh_bot_le (...) (SOME ...).                                             *)
(* - Lemmas (prefix ABC_COST_MARKED_RESULT_): _PRICE_DIFFERENCE (the tag     *)
(*   change is a local map, _LOCAL_LEMMA, with _OLD_TAG and _NEW_TAG),       *)
(*   _DIFF_ABV, _INT_ABV, _TRANSPORT_ABV, _STACK_ABV, _DIST_ABV (for the     *)
(*   stack of the spike at (i, first) with the probe at a), _U_ABV,          *)
(*   _OLD_ABV, _MARKED_COST, _SIZE_BOUND, _PRICE_FIRST. Helpers:             *)
(*   _OI_SUBSET, _PD (the facts of the probe data used), _IXAPP_IN,          *)
(*   _IXPROD_RULE, _LABEL_LT, _SPIKE_BLOCKS, _OLD_BLOCKS, _STACK_CARRIER,    *)
(*   _FINITE, _LAYOUT_FMT, _COND_SUB, _IXPOW, _IXNUMS,                       *)
(*   _LOG_CARD_IXPROD2, _LOG_CARD_IXPOW, _LOG_X, _LOG_CARD_POS, _RLOG,       *)
(*   _SUB_SUB, _WAVE_TAC; _LAYOUT_FINITE stands at the end of                *)
(*   ABC/abc_cost_stack.ml.                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 45 phrases of this file are kept.   *)

type_invention_error := false;;
needs "ABC/abc_cost_marked_spec.ml";;
needs "ABC/abc_cost_marked_tools.ml";;
needs "ABC/abc_cost_log_card.ml";;
needs "ABC/abc_scale_bounds.ml";;
needs "Tensor/tr_arith_gauge_defs.ml";;
needs "Tensor/tr_arith_place_defs.ml";;
needs "Tensor/tr_arith_gauge_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: absolute values at the places.                           *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_MARKED_RESULT_OI_SUBSET = prove
 (`!(k:A ring) x. x IN ring_carrier (ring_of_integers k)
                  ==> x IN ring_carrier k`,
  REWRITE_TAC[GSYM SUBSET; RING_OF_INTEGERS_SUBSET]);;

let ABC_COST_MARKED_RESULT_INT_ABV = prove
 (`!(k:A ring) v m r.
        number_field k /\ v IN tr_arith_place k /\ abs(real_of_int m) <= exp r
        ==> tr_arith_place_abv k v (ring_of_int k m) <=
            exp(tr_arith_gauge_arch v r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_ARITH_IN_PLACE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [SIMP_TAC[TR_ARITH_PLACE_ABV_INF; TR_ARITH_GAUGE_ARCH_EQ; tr_arith_place_is_inf] THEN
    UNDISCH_TAC `(w:A->real) IN infinite_places k` THEN
    REWRITE_TAC[infinite_places; IN_IMAGE; complex_embeddings; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; COMPLEX_RING_OF_INT; COMPLEX_NORM_CX];
    ASM_SMT_TAC[TR_ARITH_GAUGE_ARCH_EQ_ZERO; tr_arith_place_is_inf; REAL_EXP_0;
      NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT; TR_ARITH_PLACE_IS_NONARCHIMEDEAN;
      TR_ARITH_IN_PLACE]]);;

let ABC_COST_MARKED_RESULT_PD = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data).
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d
        ==> (!i. i < abc_scale_big_n sc
                 ==> &0 < abc_loose_probe_data_h
                            (abc_cost_data_to_loose_probe_data d) i) /\
            (!i l r c.
               i < abc_scale_big_n sc /\
               l IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
               r IN abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d) /\
               c IN abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d)
               ==> abc_loose_probe_data_probe
                     (abc_cost_data_to_loose_probe_data d) i l r c IN
                   ring_carrier (ring_of_integers k)) /\
            (!i l v r c.
               i < abc_scale_big_n sc /\
               l IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
               v IN tr_arith_place k /\
               r IN abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d) /\
               c IN abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d)
               ==> tr_arith_place_abv k v
                     (abc_loose_probe_data_probe
                        (abc_cost_data_to_loose_probe_data d) i l r c) <=
                   exp(tr_arith_gauge_arch v
                         (&3 * abc_loose_probe_data_h
                                 (abc_cost_data_to_loose_probe_data d) i))) /\
            (!i l r c c'.
               i < abc_scale_big_n sc /\
               l IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
               ~(l = abc_loose_probe_data_first
                       (abc_cost_data_to_loose_probe_data d)) /\
               r IN abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d) /\
               c IN abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d) /\
               c' IN abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d) /\
               ~(abc_loose_probe_data_probe (abc_cost_data_to_loose_probe_data d) i
                   (abc_loose_probe_data_first
                      (abc_cost_data_to_loose_probe_data d)) r c = ring_0 k)
               ==> abc_loose_probe_data_probe
                     (abc_cost_data_to_loose_probe_data d) i l r c' =
                   ring_0 k) /\
            abc_loose_probe_data_first (abc_cost_data_to_loose_probe_data d) IN
            abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
            (!i j y x.
               i < abc_scale_big_n sc /\ j < abc_scale_n sc /\
               y IN abc_cost_data_d d /\ x IN abc_cost_data_d d
               ==> abs(real_of_int(abc_cost_data_r d i j y x)) <=
                   exp((abc_scale_zeta sc *
                        abc_loose_probe_data_h
                          (abc_cost_data_to_loose_probe_data d) i) /
                       (&4 * &(abc_scale_n sc))))`,
  ASM_SMT_TAC[abc_cost_data; abc_loose_probe_data]);;

let ABC_COST_MARKED_RESULT_DIFF_ABV = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) i a v r c.
        number_field k /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        i < abc_scale_big_n sc /\
        a IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
        v IN tr_arith_place k /\
        r IN abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d) /\
        c IN abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d)
        ==> tr_arith_place_abv k v
              (ring_sub k
                 (abc_loose_probe_data_probe
                    (abc_cost_data_to_loose_probe_data d) i
                    (abc_loose_probe_data_first
                       (abc_cost_data_to_loose_probe_data d)) r c)
                 (abc_loose_probe_data_probe
                    (abc_cost_data_to_loose_probe_data d) i a r c)) <=
            exp(tr_arith_gauge_arch v
                  (&3 * abc_loose_probe_data_h
                          (abc_cost_data_to_loose_probe_data d) i))`,
  ASM_SMT_TAC[ABC_COST_MARKED_RESULT_PD; TR_ARITH_PLACE_ABSOLUTE_VALUE;
    ABC_COST_MARKED_RESULT_OI_SUBSET; RING_SUB_REFL; ABSOLUTE_VALUE_0; REAL_EXP_POS_LE;
    RING_SUB_LZERO; ABSOLUTE_VALUE_NEG; RING_SUB_RZERO]);;

let ABC_COST_MARKED_RESULT_IXAPP_IN = prove
 (`!X n x i. x IN ixpow X n /\ i < n ==> ixapp {j | j < n} x i IN X`,
  MATCH_ACCEPT_TAC TR_BASIC_IXAPP_IN_IXPOW);;

let ABC_COST_MARKED_RESULT_TRANSPORT_ABV = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) i v y x.
        number_field k /\ abc_scale sc /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        i < abc_scale_big_n sc /\ v IN tr_arith_place k /\
        y IN ixpow (abc_cost_data_d d) (abc_scale_n sc) /\
        x IN ixpow (abc_cost_data_d d) (abc_scale_n sc)
        ==> tr_arith_place_abv k v
              (ring_product k {j | j < abc_scale_n sc}
                 (\j. ring_of_int k
                        (abc_cost_data_r d i j
                           (ixapp {j | j < abc_scale_n sc} y j)
                           (ixapp {j | j < abc_scale_n sc} x j)))) <=
            exp(tr_arith_gauge_arch v
                  (abc_scale_zeta sc *
                   abc_loose_probe_data_h
                     (abc_cost_data_to_loose_probe_data d) i / &4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NUMBER_FIELD_ALT]) THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
    (ISPECL [`k:A ring`; `tr_arith_place_abv (k:A ring) v`]
       ABSOLUTE_VALUE_RING_PRODUCT) (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT; FINITE_NUMSEG_LT; FIELD_NONTRIVIAL; TR_ARITH_PLACE_ABSOLUTE_VALUE];
    DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC
   `q = abc_scale_zeta sc *
        abc_loose_probe_data_h
          (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i /
        (&4 * &(abc_scale_n sc))` THEN
  TRANS_TAC REAL_LE_TRANS `product {j | j < abc_scale_n sc} (\j:num. exp(tr_arith_gauge_arch
    (v:(A->real)+(A->bool)) q))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_POS; RING_OF_INT; TR_ARITH_PLACE_ABSOLUTE_VALUE];
      MATCH_MP_TAC ABC_COST_MARKED_RESULT_INT_ABV THEN
      EXPAND_TAC "q" THEN REWRITE_TAC[REAL_ARITH `a * b / c = (a * b) / c`] THEN
      ASM_SIMP_TAC[ABC_COST_MARKED_RESULT_IXAPP_IN]];
    SIMP_TAC[PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; GSYM REAL_EXP_N; REAL_EXP_MONO_LE;
      GSYM TR_ARITH_GAUGE_ARCH_CONST_MUL] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN EXPAND_TAC "q" THEN
    SUBGOAL_THEN `~(&(abc_scale_n sc) = &0)` MP_TAC THENL
     [ASM_SMT_TAC[ABC_SCALE_N_POS];
      CONV_TAC REAL_FIELD]]);;

let ABC_COST_MARKED_RESULT_IXPROD_RULE =
  let rec rule th =
    try let th1 = MATCH_MP TR_BASIC_IXPROD_FST_SND th in
        let ths = CONJUNCTS th1 in
        th :: (rule (el 0 ths) @ rule (el 1 ths))
    with Failure _ -> [th] in
  rule;;

let ABC_COST_MARKED_RESULT_LABEL_LT = prove
 (`!c N. c IN ixnums N ==> abc_cost_data_label c < N`,
  MATCH_ACCEPT_TAC ABC_COST_STACK_BOUND_INTERFACE_LABEL_LT);;

let ABC_COST_MARKED_RESULT_STACK_ABV = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) z v cost x.
        number_field k /\ abc_scale sc /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        abc_cost_data_blocks k sc d z /\ v IN tr_arith_place k /\
        (!i a r c.
           i < abc_scale_big_n sc /\
           a IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
           r IN abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d) /\
           c IN abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d)
           ==> tr_arith_place_abv k v (z i a r c) <=
               exp(cost - tr_arith_gauge_arch v
                            (abc_scale_zeta sc *
                             abc_loose_probe_data_h
                               (abc_cost_data_to_loose_probe_data d) i / &4))) /\
        x IN abc_cost_data_x sc d
        ==> tr_arith_place_abv k v (abc_cost_data_stack k sc d z x) <=
            exp cost`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NUMBER_FIELD_ALT]) THEN
  MP_TAC(SPEC_ALL TR_ARITH_PLACE_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `x IN abc_cost_data_x sc (d:(A,num)abc_cost_data)` THEN
  REWRITE_TAC[abc_cost_data_x; abc_cost_data_base; abc_cost_data_m_leg;
              abc_cost_data_minus_n; abc_cost_data_plus_n; abc_cost_data_dn] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o ABC_COST_MARKED_RESULT_IXPROD_RULE) THEN
  ABBREV_TAC `i0 = abc_cost_data_label (ixfst(ixfst(ixsnd(ixsnd(ixfst x)))))` THEN
  SUBGOAL_THEN `i0 < abc_scale_big_n sc` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COST_MARKED_RESULT_LABEL_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[abc_cost_data_stack] THEN
  COND_CASES_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `exp(tr_arith_gauge_arch (v:(A->real)+(A->bool)) (abc_scale_zeta sc *
      abc_loose_probe_data_h (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i0 / &4))
      * exp(cost - tr_arith_gauge_arch v (abc_scale_zeta sc * abc_loose_probe_data_h
      (abc_cost_data_to_loose_probe_data d) i0 / &4))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN
      ASM_REWRITE_TAC[RING_PRODUCT] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[ABC_COST_MARKED_RESULT_OI_SUBSET; abc_cost_data_blocks];
        MATCH_MP_TAC ABC_COST_MARKED_RESULT_TRANSPORT_ABV THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ARITH `a + (c - a) = c`; REAL_LE_REFL]];
    ASM_SMT_TAC[ABSOLUTE_VALUE_0; REAL_EXP_POS_LE]]);;

let ABC_COST_MARKED_RESULT_SPIKE_BLOCKS = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) t (zm:idx->idx->A).
        (!r c. r IN abc_loose_probe_data_row
                      (abc_cost_data_to_loose_probe_data d) /\
               c IN abc_loose_probe_data_col
                      (abc_cost_data_to_loose_probe_data d)
               ==> zm r c IN ring_carrier (ring_of_integers k))
        ==> abc_cost_data_blocks k sc d (abc_cost_data_spike k d t zm)`,
  MATCH_ACCEPT_TAC ABC_COST_STACK_BOUND_INTERFACE_SPIKE_BLOCKS);;

let ABC_COST_MARKED_RESULT_OLD_BLOCKS = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) j.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d
        ==> abc_cost_data_blocks k sc d (abc_cost_data_old k d j)`,
  MATCH_ACCEPT_TAC ABC_COST_STACK_BOUND_INTERFACE_OLD_BLOCKS);;

let ABC_COST_MARKED_RESULT_DIST_ABV = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) i a v g x.
        number_field k /\ abc_scale sc /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        i < abc_scale_big_n sc /\
        a IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
        v IN tr_arith_place k /\
        (!r c. r IN abc_loose_probe_data_row
                      (abc_cost_data_to_loose_probe_data d) /\
               c IN abc_loose_probe_data_col
                      (abc_cost_data_to_loose_probe_data d)
               ==> tr_arith_place_abv k v
                     (abc_loose_probe_data_probe
                        (abc_cost_data_to_loose_probe_data d) i a r c) <=
                   exp g) /\
        x IN abc_cost_data_x sc d
        ==> tr_arith_place_abv k v
              (abc_cost_data_stack k sc d
                 (abc_cost_data_spike k d i
                    (abc_loose_probe_data_probe
                       (abc_cost_data_to_loose_probe_data d) i a)) x) <=
            exp(g + tr_arith_gauge_arch v
                      (abc_scale_zeta sc *
                       abc_loose_probe_data_h
                         (abc_cost_data_to_loose_probe_data d) i / &4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
  MATCH_MP_TAC ABC_COST_MARKED_RESULT_STACK_ABV THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_COST_MARKED_RESULT_SPIKE_BLOCKS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[abc_cost_data_spike] THEN ASM_SMT_TAC[ABSOLUTE_VALUE_0; TR_ARITH_PLACE_ABSOLUTE_VALUE;
    REAL_EXP_POS_LE]);;

let ABC_COST_MARKED_RESULT_U_ABV = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) nn v b x.
        number_field k /\ abc_scale sc /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        v IN tr_arith_place k /\
        (!j. j < nn /\ j < abc_scale_big_n sc
             ==> &4 * abc_loose_probe_data_h
                        (abc_cost_data_to_loose_probe_data d) j <= b) /\
        x IN abc_cost_data_x sc d
        ==> tr_arith_place_abv k v (abc_cost_data_u k sc d nn x) <=
            exp(tr_arith_gauge_arch v b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
  REWRITE_TAC[abc_cost_data_u] THEN
  MATCH_MP_TAC ABC_COST_MARKED_RESULT_STACK_ABV THEN
  ASM_SIMP_TAC[ABC_COST_MARKED_RESULT_OLD_BLOCKS] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `l:idx`; `r:idx`; `c:idx`] THEN STRIP_TAC THEN
  REWRITE_TAC[abc_cost_data_old] THEN COND_CASES_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `exp(tr_arith_gauge_arch (v:(A->real)+(A->bool)) (&3 *
      abc_loose_probe_data_h (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) j))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_COST_MARKED_RESULT_DIFF_ABV];
      REWRITE_TAC[REAL_EXP_MONO_LE; GSYM TR_ARITH_GAUGE_ARCH_SUB] THEN
      MATCH_MP_TAC TR_ARITH_GAUGE_ARCH_MONO THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (free_in `b:real` o concl)) THEN
      MP_TAC(SPEC `sc:real#num` ABC_SCALE_ZETA_LE_ONE) THEN
      MP_TAC(SPEC `sc:real#num` ABC_SCALE_ZETA_POS) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall (concl th) &&
        length (fst(strip_forall (concl th))) = 1 &&
        can (find_term ((=) `&0:real`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `hj = abc_loose_probe_data_h
                        (abc_cost_data_to_loose_probe_data
                           (d:(A,num)abc_cost_data)) j` THEN
      ABBREV_TAC `z = abc_scale_zeta sc` THEN
      REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `z * hj <= hj` MP_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ASM_SMT_TAC[ABSOLUTE_VALUE_0; TR_ARITH_PLACE_ABSOLUTE_VALUE; REAL_EXP_POS_LE]]);;

let ABC_COST_MARKED_RESULT_STACK_CARRIER = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) z x.
        abc_cost_data_blocks k sc d z /\ x IN abc_cost_data_x sc d
        ==> abc_cost_data_stack k sc d z x IN ring_carrier k`,
  MESON_TAC[ABC_COST_STACK_BOUND_INTERFACE_STACK_INTEGRAL;
            ABC_COST_MARKED_RESULT_OI_SUBSET]);;

let ABC_COST_MARKED_RESULT_OLD_ABV = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) i v m x.
        number_field k /\ abc_scale sc /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        i < abc_scale_big_n sc /\
        abc_loose_probe_data_wins k sc (abc_cost_data_to_loose_probe_data d) i /\
        1 <= m /\ m <= abc_scale_mstar sc /\ v IN tr_arith_place k /\
        x IN abc_cost_data_x sc d
        ==> tr_arith_place_abv k v (abc_cost_data_u k sc d i x) <=
            exp(tr_arith_gauge_arch v
                  (abc_scale_zeta sc *
                   abc_loose_probe_data_h
                     (abc_cost_data_to_loose_probe_data d) i / &4 / &m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
  MATCH_MP_TAC ABC_COST_MARKED_RESULT_U_ABV THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:num` o CONJUNCT1 o
    GEN_REWRITE_RULE I [abc_loose_probe_data_wins]) THEN
  ASM_REWRITE_TAC[abc_scale_separation] THEN
  MP_TAC(SPEC `sc:real#num` ABC_SCALE_ZETA_POS) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&0 < abc_loose_probe_data_h
           (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) j /\
    &0 < abc_loose_probe_data_h (abc_cost_data_to_loose_probe_data d) i`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &m /\ &m <= &(abc_scale_mstar sc)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  ABBREV_TAC `hj = abc_loose_probe_data_h
                     (abc_cost_data_to_loose_probe_data
                        (d:(A,num)abc_cost_data)) j` THEN
  ABBREV_TAC `hi = abc_loose_probe_data_h
                     (abc_cost_data_to_loose_probe_data
                        (d:(A,num)abc_cost_data)) i` THEN
  ABBREV_TAC `z = abc_scale_zeta sc` THEN
  ABBREV_TAC `mm = &m:real` THEN
  ABBREV_TAC `M = &(abc_scale_mstar sc):real` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(z + &64 * M) * hj <= z * hi` ASSUME_TAC THENL
   [SUBGOAL_THEN `z + &64 * M = z * (&1 + &64 * M / z)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < z` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `mm * hj <= M * hj /\ &0 <= z * hj /\ &0 <= M * hj`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < mm` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `z * hi / &4 / mm = (z * hi) / (&4 * mm)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < mm` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ]);;

let ABC_COST_MARKED_RESULT_MARKED_COST = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) i v m a g z.
        number_field k /\ abc_scale sc /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        i < abc_scale_big_n sc /\
        abc_loose_probe_data_wins k sc (abc_cost_data_to_loose_probe_data d) i /\
        1 <= m /\ m <= abc_scale_mstar sc /\ v IN tr_arith_place k /\
        a IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
        (!r c. r IN abc_loose_probe_data_row
                      (abc_cost_data_to_loose_probe_data d) /\
               c IN abc_loose_probe_data_col
                      (abc_cost_data_to_loose_probe_data d)
               ==> tr_arith_place_abv k v
                     (abc_loose_probe_data_probe
                        (abc_cost_data_to_loose_probe_data d) i a r c) <=
                   exp g) /\
        z IN ixprod (ixnums m) (ixpow (abc_cost_data_x sc d) m)
        ==> tr_arith_place_abv k v
              (abc_cost_marked_tensor k m (abc_cost_data_u k sc d i)
                 (abc_cost_data_stack k sc d
                    (abc_cost_data_spike k d i
                       (abc_loose_probe_data_probe
                          (abc_cost_data_to_loose_probe_data d) i a))) z) <=
            exp(g + tr_arith_gauge_arch v
                      (abc_scale_zeta sc *
                       abc_loose_probe_data_h
                         (abc_cost_data_to_loose_probe_data d) i / &2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NUMBER_FIELD_ALT]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `tr_arith_place_abv (k:A ring) v`; `m:num`;
    `abc_cost_data_u (k:A ring) sc d i`;
    `abc_cost_data_stack (k:A ring) sc d
       (abc_cost_data_spike k d i
          (abc_loose_probe_data_probe
             (abc_cost_data_to_loose_probe_data d) i a))`;
    `abc_cost_data_x sc (d:(A,num)abc_cost_data)`;
    `tr_arith_gauge_arch (v:(A->real)+(A->bool))
       (abc_scale_zeta sc *
        abc_loose_probe_data_h
          (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i /
        &4 / &m)`;
    `g + tr_arith_gauge_arch (v:(A->real)+(A->bool))
           (abc_scale_zeta sc *
            abc_loose_probe_data_h
              (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i /
            &4)`;
    `z:idx`] ABC_COST_MARKED_TENSOR_ABV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_ARITH_PLACE_ABSOLUTE_VALUE] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_ARITH_GAUGE_ARCH_NONNEG; REAL_LE_DIV; REAL_LE_MUL; ABC_SCALE_ZETA_POS];
      ASM_SIMP_TAC[abc_cost_data_u; ABC_COST_MARKED_RESULT_STACK_CARRIER;
        ABC_COST_MARKED_RESULT_OLD_BLOCKS; ABC_COST_MARKED_RESULT_OLD_ABV];
      ASM_SMT_TAC[ABC_COST_MARKED_RESULT_STACK_CARRIER; ABC_COST_MARKED_RESULT_SPIKE_BLOCKS;
        ABC_COST_MARKED_RESULT_DIST_ABV]];
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM TR_ARITH_GAUGE_ARCH_CONST_MUL; GSYM REAL_ADD_ASSOC;
                GSYM TR_ARITH_GAUGE_ARCH_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(&m = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; CONV_TAC REAL_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the probe difference costs no more                       *)
(* (ABC_COST_MARKED_RESULT_PRICE_DIFFERENCE).                                *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_MARKED_RESULT_OLD_TAG = prove
 (`!(k:A ring) (d:(A,num)abc_cost_data) i j l r c.
        abc_loose_probe_data_probe (abc_cost_data_to_loose_probe_data d) j
          (abc_loose_probe_data_first (abc_cost_data_to_loose_probe_data d))
          r c IN ring_carrier k
        ==> abc_cost_data_old k d (i + 1) j
              (if j < i then l
               else abc_loose_probe_data_first
                      (abc_cost_data_to_loose_probe_data d)) r c =
            abc_cost_data_old k d i j l r c`,
  REWRITE_TAC[abc_cost_data_old] THEN
  ASM_SMT_TAC[RING_SUB_REFL]);;

let ABC_COST_MARKED_RESULT_NEW_TAG = prove
 (`!(k:A ring) (d:(A,num)abc_cost_data) i a j l r c.
        abc_loose_probe_data_probe (abc_cost_data_to_loose_probe_data d) j
          (abc_loose_probe_data_first (abc_cost_data_to_loose_probe_data d))
          r c IN ring_carrier k
        ==> abc_cost_data_old k d (i + 1) j
              (if j = i /\
                  l = abc_loose_probe_data_first
                        (abc_cost_data_to_loose_probe_data d)
               then a
               else abc_loose_probe_data_first
                      (abc_cost_data_to_loose_probe_data d)) r c =
            ring_sub k
              (abc_cost_data_spike k d i
                 (abc_loose_probe_data_probe
                    (abc_cost_data_to_loose_probe_data d) i
                    (abc_loose_probe_data_first
                       (abc_cost_data_to_loose_probe_data d))) j l r c)
              (abc_cost_data_spike k d i
                 (abc_loose_probe_data_probe
                    (abc_cost_data_to_loose_probe_data d) i a) j l r c)`,
  REWRITE_TAC[abc_cost_data_old; abc_cost_data_spike] THEN
  ASM_SMT_TAC[RING_SUB_REFL; RING_0]);;

let ABC_COST_MARKED_RESULT_FINITE = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> FINITE (abc_cost_data_d d) /\ ~(abc_cost_data_d d = {}) /\
            FINITE (abc_cost_data_minus_set d) /\
            ~(abc_cost_data_minus_set d = {}) /\
            FINITE (abc_cost_data_plus_set d) /\
            ~(abc_cost_data_plus_set d = {}) /\
            FINITE (abc_loose_probe_data_row
                      (abc_cost_data_to_loose_probe_data d)) /\
            ~(abc_loose_probe_data_row
                (abc_cost_data_to_loose_probe_data d) = {}) /\
            FINITE (abc_loose_probe_data_col
                      (abc_cost_data_to_loose_probe_data d)) /\
            ~(abc_loose_probe_data_col
                (abc_cost_data_to_loose_probe_data d) = {}) /\
            FINITE (abc_loose_probe_data_alt
                      (abc_cost_data_to_loose_probe_data d))`,
  MATCH_ACCEPT_TAC ABC_COST_STACK_BOUND_INTERFACE_FINITE);;

let ABC_COST_MARKED_RESULT_LAYOUT_FMT = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> tr_tensor_layout_fmt (abc_cost_data_layout sc d) =
            abc_cost_data_x sc d`,
  MESON_TAC[ABC_COST_STACK_BOUND_INTERFACE_LAYOUT_FMT]);;

let ABC_COST_MARKED_RESULT_LOCAL_LEMMA = prove
 (`!(sa:real^2) sl sm st (al:idx->bool) (D:idx->bool) (V:idx->bool)
    (de:idx->bool) (R:idx->bool) (B2:idx->bool) g.
     FINITE al /\ FINITE D /\ FINITE V /\ FINITE de /\ FINITE R /\ FINITE B2 /\
     (!w. w IN ixprod B2 (ixprod (ixprod al (ixprod D (ixprod V de))) R)
          ==> g w IN V) /\
     (!w w'. ixfst w = ixfst w' /\
             ixfst(ixsnd(ixsnd(ixfst(ixsnd w)))) =
             ixfst(ixsnd(ixsnd(ixfst(ixsnd w'))))
             ==> g w = g w')
     ==> tr_tensor_layout_local
           (tr_tensor_layout_prod (tr_tensor_layout_atom sm B2)
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod (tr_tensor_layout_atom sa al)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom sl D)
                       (tr_tensor_layout_prod (tr_tensor_layout_atom sm V)
                          (tr_tensor_layout_atom st de))))
                 (tr_tensor_layout_atom st R)))
           (tr_tensor_layout_prod
              (tr_tensor_layout_prod (tr_tensor_layout_atom sa al)
                 (tr_tensor_layout_prod (tr_tensor_layout_atom sl D)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom sm V)
                       (tr_tensor_layout_atom st de))))
              (tr_tensor_layout_atom st R))
           (\w. ixpair
                  (ixpair (ixfst(ixfst(ixsnd w)))
                     (ixpair (ixfst(ixsnd(ixfst(ixsnd w))))
                        (ixpair (g w) (ixsnd(ixsnd(ixsnd(ixfst(ixsnd w))))))))
                  (ixsnd(ixsnd w)))`,
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ASM_SMT_TAC[]);;

let ABC_COST_MARKED_RESULT_COND_SUB = prove
 (`!(r:A ring) b x y z.
        (b ==> ring_sub r x y = z)
        ==> ring_sub r (if b then x else ring_0 r) (if b then y else ring_0 r) =
            (if b then z else ring_0 r)`,
  ASM_SMT_TAC[RING_SUB_REFL; RING_0]);;

let ABC_COST_MARKED_RESULT_PRICE_DIFFERENCE = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) H i a m.
        field k /\ number_field k /\ abc_scale sc /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        rh_cold_price k H /\ i < abc_scale_big_n sc /\
        a IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d)
        ==> rh_bot_le
              (H (abc_cost_wave (abc_cost_data_layout sc d)
                    (abc_cost_scene_m (abc_scale_scene sc)) m)
                 (abc_cost_marked_tensor k m (abc_cost_data_u k sc d i)
                    (\x. ring_sub k
                           (abc_cost_data_stack k sc d
                              (abc_cost_data_spike k d i
                                 (abc_loose_probe_data_probe
                                    (abc_cost_data_to_loose_probe_data d) i
                                    (abc_loose_probe_data_first
                                       (abc_cost_data_to_loose_probe_data d)))) x)
                           (abc_cost_data_stack k sc d
                              (abc_cost_data_spike k d i
                                 (abc_loose_probe_data_probe
                                    (abc_cost_data_to_loose_probe_data d) i a)) x))))
              (SOME(&m * rh_flex_price_real H (abc_cost_data_layout sc d)
                           (abc_cost_data_u k sc d (i + 1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_COST_MARKED_TENSOR_PRICE_LE THEN
  EXISTS_TAC
   `\w. ixpair
          (ixpair (ixfst(ixfst(ixsnd w)))
             (ixpair (ixfst(ixsnd(ixfst(ixsnd w))))
                (ixpair
                   (ixpair (ixfst(ixfst(ixsnd(ixsnd(ixfst(ixsnd w))))))
                      (ixpair
                         (if ixfst w = Ixn 1
                          then if abc_cost_data_label
                                    (ixfst(ixfst(ixsnd(ixsnd(ixfst(ixsnd w)))))) = i /\
                                  ixfst(ixsnd(ixfst(ixsnd(ixsnd(ixfst(ixsnd w)))))) =
                                  abc_loose_probe_data_first
                                    (abc_cost_data_to_loose_probe_data
                                       (d:(A,num)abc_cost_data))
                               then a
                               else abc_loose_probe_data_first
                                      (abc_cost_data_to_loose_probe_data d)
                          else if abc_cost_data_label
                                    (ixfst(ixfst(ixsnd(ixsnd(ixfst(ixsnd w)))))) < i
                               then ixfst(ixsnd(ixfst(ixsnd(ixsnd(ixfst(ixsnd w))))))
                               else abc_loose_probe_data_first
                                      (abc_cost_data_to_loose_probe_data d))
                         (ixsnd(ixsnd(ixfst(ixsnd(ixsnd(ixfst(ixsnd w)))))))))
                   (ixsnd(ixsnd(ixsnd(ixfst(ixsnd w))))))))
          (ixsnd(ixsnd w))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_COST_MARKED_RESULT_LAYOUT_FMT; abc_cost_data_u;
     ABC_COST_MARKED_RESULT_STACK_CARRIER; ABC_COST_MARKED_RESULT_OLD_BLOCKS];
    REWRITE_TAC[abc_cost_data_layout; abc_cost_data_base_layout] THEN
      MATCH_MP_TAC ABC_COST_MARKED_RESULT_LOCAL_LEMMA THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_FINITE) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_LAYOUT_FINITE) THEN
      ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS] THEN CONJ_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
        REWRITE_TAC[abc_cost_data_m_leg] THEN GEN_TAC THEN
        DISCH_THEN(MAP_EVERY ASSUME_TAC o ABC_COST_MARKED_RESULT_IXPROD_RULE) THEN
        ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]];
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ABC_COST_MARKED_RESULT_LAYOUT_FMT th]) THEN
      X_GEN_TAC `x:idx` THEN
      REWRITE_TAC[abc_cost_data_x; abc_cost_data_base; abc_cost_data_m_leg] THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o ABC_COST_MARKED_RESULT_IXPROD_RULE) THEN
      REWRITE_TAC[abc_cost_data_u; abc_cost_data_stack; TR_BASIC_IXPAIR;
                  TR_BASIC_IDX_INJ; ARITH_RULE `~(0 = 1)`] THEN
      ASM_SMT_TAC[ABC_COST_MARKED_RESULT_OLD_TAG; ABC_COST_MARKED_RESULT_OI_SUBSET;
        ABC_COST_MARKED_RESULT_LABEL_LT];
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ABC_COST_MARKED_RESULT_LAYOUT_FMT th]) THEN
      X_GEN_TAC `x:idx` THEN
      REWRITE_TAC[abc_cost_data_x; abc_cost_data_base; abc_cost_data_m_leg] THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o ABC_COST_MARKED_RESULT_IXPROD_RULE) THEN
      REWRITE_TAC[abc_cost_data_u; abc_cost_data_stack; TR_BASIC_IXPAIR] THEN
      MATCH_MP_TAC ABC_COST_MARKED_RESULT_COND_SUB THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!j l r c.
          j < abc_scale_big_n sc /\
          l IN abc_loose_probe_data_alt
                 (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) /\
          r IN abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d) /\
          c IN abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d)
          ==> abc_loose_probe_data_probe (abc_cost_data_to_loose_probe_data d)
                j l r c IN ring_carrier (k:A ring)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[ABC_COST_MARKED_RESULT_OI_SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[ABC_COST_MARKED_RESULT_NEW_TAG; ABC_COST_MARKED_RESULT_LABEL_LT] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_LDISTRIB THEN
      REWRITE_TAC[RING_PRODUCT; abc_cost_data_spike] THEN
      ASM_SMT_TAC[RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: layout sizes (ABC_COST_MARKED_RESULT_SIZE_BOUND).        *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_MARKED_RESULT_IXPOW = prove
 (`!X n. FINITE X /\ ~(X = {}) ==> FINITE (ixpow X n) /\ ~(ixpow X n = {})`,
  SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_BASIC_IXPOW_EQ_EMPTY]);;

let ABC_COST_MARKED_RESULT_IXNUMS = prove
 (`!N. 0 < N ==> FINITE (ixnums N) /\ ~(ixnums N = {}) /\
                 log(&(CARD (ixnums N))) = log(&N)`,
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; TR_BASIC_IN_IXNUMS]);;

let ABC_COST_MARKED_RESULT_LOG_CARD_IXPROD2 = prove
 (`!(X:idx->bool) (Y:idx->bool).
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {})
        ==> FINITE (ixprod X Y) /\ ~(ixprod X Y = {}) /\
            log(&(CARD (ixprod X Y))) = log(&(CARD X)) + log(&(CARD Y))`,
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY; ABC_COST_LOG_NAT_CARD_PROD]);;

let ABC_COST_MARKED_RESULT_LOG_CARD_IXPOW = prove
 (`!(X:idx->bool) n.
        FINITE X /\ ~(X = {})
        ==> FINITE (ixpow X n) /\ ~(ixpow X n = {}) /\
            log(&(CARD (ixpow X n))) = &n * log(&(CARD X))`,
  ASM_SMT_TAC[ABC_COST_MARKED_RESULT_IXPOW; ABC_COST_LOG_CARD_FUN_POS]);;

let ABC_COST_MARKED_RESULT_LOG_X = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data).
        abc_scale sc /\ abc_cost_data k sc {j | j < abc_scale_big_n sc} d
        ==> FINITE (abc_cost_data_x sc d) /\ ~(abc_cost_data_x sc d = {}) /\
            log(&(CARD (abc_cost_data_x sc d))) =
            (&(abc_scale_n sc) * log(&(CARD (abc_cost_data_minus_set d))) +
             (&(abc_scale_n sc) * log(&(CARD (abc_cost_data_d d))) +
              ((log(&(abc_scale_big_n sc)) +
                (log(&(CARD (abc_loose_probe_data_alt
                               (abc_cost_data_to_loose_probe_data d)))) +
                 (&(abc_scale_n sc) * log(&(CARD (abc_cost_data_d d))) +
                  log(&(CARD (abc_loose_probe_data_col
                                (abc_cost_data_to_loose_probe_data d))))))) +
               &(abc_scale_n sc) * log(&(CARD (abc_cost_data_plus_set d)))))) +
            log(&(CARD (abc_loose_probe_data_row
                          (abc_cost_data_to_loose_probe_data d))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_FINITE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
  MP_TAC(SPEC `abc_scale_big_n sc` ABC_COST_MARKED_RESULT_IXNUMS) THEN
  ASM_SMT_TAC[ABC_SCALE_BIG_N_POS; ABC_COST_MARKED_RESULT_LOG_CARD_IXPOW;
      ABC_COST_MARKED_RESULT_LOG_CARD_IXPROD2; abc_cost_data_x; abc_cost_data_base;
      abc_cost_data_m_leg; abc_cost_data_minus_n; abc_cost_data_plus_n; abc_cost_data_dn]);;

let ABC_COST_MARKED_RESULT_LOG_CARD_POS = prove
 (`!X:idx->bool. FINITE X /\ ~(X = {}) ==> &0 <= log(&(CARD X))`,
  ASM_SMT_TAC[LOG_POS; CARD_EQ_0]);;

let ABC_COST_MARKED_RESULT_SIZE_BOUND = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) i m.
        abc_scale sc /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        abc_cost_data_tall {j | j < abc_scale_big_n sc} d (abc_cost_threshold sc) /\
        i < abc_scale_big_n sc /\ 1 <= m /\ m <= abc_scale_mstar sc
        ==> &16 + &8 * log(&(CARD (tr_tensor_layout_fmt
                                     (abc_cost_wave (abc_cost_data_layout sc d)
                                        (abc_cost_scene_m (abc_scale_scene sc))
                                        m)))) <=
            abc_scale_zeta sc *
            abc_loose_probe_data_h (abc_cost_data_to_loose_probe_data d) i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_FINITE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
  REWRITE_TAC[ABC_COST_WAVE_FMT] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ABC_COST_MARKED_RESULT_LAYOUT_FMT th]) THEN
  MP_TAC(SPEC `m:num` ABC_COST_MARKED_RESULT_IXNUMS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_SIMP_TAC[ABC_COST_MARKED_RESULT_LOG_CARD_IXPROD2; ABC_COST_MARKED_RESULT_LOG_CARD_IXPOW;
    ABC_COST_MARKED_RESULT_LOG_X] THEN
  SUBGOAL_THEN
   `log(&(CARD (abc_cost_data_minus_set (d:(A,num)abc_cost_data)))) <=
    abc_scale_b sc /\
    log(&(CARD (abc_cost_data_plus_set d))) <=
    abc_scale_cmask sc * abc_scale_b sc /\
    &(CARD (abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d))) <=
    abc_scale_s sc /\
    abc_cost_threshold sc *
    (&1 + log(&(CARD (abc_loose_probe_data_row
                         (abc_cost_data_to_loose_probe_data d)))) +
     log(&(CARD (abc_loose_probe_data_col
                   (abc_cost_data_to_loose_probe_data d)))) +
     log(&(CARD (abc_cost_data_d d)))) <=
    abc_loose_probe_data_h (abc_cost_data_to_loose_probe_data d) i`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `abc_cost_data_tall {j | j < abc_scale_big_n sc}
                   (d:(A,num)abc_cost_data) (abc_cost_threshold sc)` THEN
    UNDISCH_TAC `abc_cost_data (k:A ring) sc {j | j < abc_scale_big_n sc}
                   (d:(A,num)abc_cost_data)` THEN
    ASM_SIMP_TAC[abc_cost_data; abc_loose_probe_data; abc_cost_data_tall; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC `sc:real#num` ABC_SCALE_ZETA_POS) THEN
  MP_TAC(SPEC `sc:real#num` ABC_SCALE_S_GT_ONE) THEN
  MP_TAC(SPEC `sc:real#num` ABC_SCALE_B_POS) THEN
  MP_TAC(SPEC `sc:real#num` ABC_SCALE_CMASK_POS) THEN
  MP_TAC(SPEC `sc:real#num` ABC_SCALE_N_POS) THEN
  MP_TAC(SPEC `sc:real#num` ABC_SCALE_BIG_N_POS) THEN
  MP_TAC(SPEC `sc:real#num` ABC_SCALE_MSTAR_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_cost_threshold; abc_cost_intercept]) THEN
  SUBGOAL_THEN
   `&0 <= log(&(CARD (abc_cost_data_minus_set (d:(A,num)abc_cost_data)))) /\
    &0 <= log(&(CARD (abc_cost_data_d d))) /\
    &0 <= log(&(CARD (abc_cost_data_plus_set d))) /\
    &0 <= log(&(CARD (abc_loose_probe_data_alt
                        (abc_cost_data_to_loose_probe_data d)))) /\
    &0 <= log(&(CARD (abc_loose_probe_data_col
                        (abc_cost_data_to_loose_probe_data d)))) /\
    &0 <= log(&(CARD (abc_loose_probe_data_row
                        (abc_cost_data_to_loose_probe_data d))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COST_MARKED_RESULT_LOG_CARD_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(&(abc_scale_big_n sc)) /\ &0 <= log(abc_scale_s sc) /\
    &0 <= log(&(abc_scale_mstar sc)) /\
    log(&m) <= log(&(abc_scale_mstar sc)) /\
    log(&(CARD (abc_loose_probe_data_alt
                  (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))))) <=
    log(abc_scale_s sc)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `lM = log(&(CARD (abc_cost_data_minus_set (d:(A,num)abc_cost_data))))` THEN
  ABBREV_TAC `lD = log(&(CARD (abc_cost_data_d (d:(A,num)abc_cost_data))))` THEN
  ABBREV_TAC `lP = log(&(CARD (abc_cost_data_plus_set (d:(A,num)abc_cost_data))))` THEN
  ABBREV_TAC `lA = log(&(CARD (abc_loose_probe_data_alt
                   (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)))))` THEN
  ABBREV_TAC `lC = log(&(CARD (abc_loose_probe_data_col
                   (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)))))` THEN
  ABBREV_TAC `lR = log(&(CARD (abc_loose_probe_data_row
                   (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)))))` THEN
  ABBREV_TAC `lN = log(&(abc_scale_big_n sc))` THEN
  ABBREV_TAC `lS = log(abc_scale_s sc)` THEN
  ABBREV_TAC `lm = log(&m)` THEN
  ABBREV_TAC `lMs = log(&(abc_scale_mstar sc))` THEN
  ABBREV_TAC `nn = &(abc_scale_n sc)` THEN
  ABBREV_TAC `mm = &m` THEN
  ABBREV_TAC `MM = &(abc_scale_mstar sc)` THEN
  ABBREV_TAC `b = abc_scale_b sc` THEN
  ABBREV_TAC `cm = abc_scale_cmask sc` THEN
  ABBREV_TAC `z = abc_scale_zeta sc` THEN
  ABBREV_TAC `hi = abc_loose_probe_data_h
                     (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i` THEN
  SUBGOAL_THEN `&1 <= nn /\ &1 <= mm /\ mm <= MM` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `I0 = nn * b + lN + lS + nn * cm * b` THEN
  ABBREV_TAC `R0 = lR + lC + lD` THEN
  ABBREV_TAC `X0 = (nn * lM + nn * lD + (lN + lA + nn * lD + lC) + nn * lP) + lR` THEN
  SUBGOAL_THEN `nn * lM <= nn * b /\ nn * lP <= nn * (cm * b) /\
                lC + lR <= (&2 * nn) * (lC + lR) /\ &0 <= nn * lD`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `X0 <= I0 + &2 * nn * R0 /\ &0 <= X0` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `mm * X0 <= MM * (I0 + &2 * nn * R0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&16 + &8 * lMs + &8 * MM * I0) * R0 /\ &0 <= MM * nn`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_LE_LMUL o
    CONJ (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < z`)) o check (let tm = `hi:real` in fun th ->
    can (find_term ((=) tm)) (concl th) &&
    not (is_eq (concl th)))) THEN
  ASM_SIMP_TAC[REAL_FIELD `&0 < z ==> z * (a / z * b) = a * b`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Internal lemma: applying the menu (ABC_COST_MARKED_RESULT_PRICE_FIRST).   *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_MARKED_RESULT_RLOG = prove
 (`!X:idx->bool. FINITE X /\ ~(X = {})
                 ==> lib_rlog(&(CARD X)) = log(&(CARD X))`,
  ASM_SMT_TAC[lib_rlog; CARD_EQ_0]);;
let ABC_COST_MARKED_RESULT_SUB_SUB = prove
 (`!(r:A ring) x y. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r x (ring_sub r x y) = y`,
  RING_TAC);;
let ABC_COST_MARKED_RESULT_WAVE_TAC =
  SUBGOAL_THEN
   `FINITE (tr_tensor_layout_fmt
              (abc_cost_wave (abc_cost_data_layout sc (d:(A,num)abc_cost_data))
                 (abc_cost_scene_m (abc_scale_scene sc)) m)) /\
    ~(tr_tensor_layout_fmt
        (abc_cost_wave (abc_cost_data_layout sc d)
           (abc_cost_scene_m (abc_scale_scene sc)) m) = {})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ABC_COST_WAVE_FMT] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP ABC_COST_MARKED_RESULT_LAYOUT_FMT th]) THEN
    MP_TAC(SPECL [`k:A ring`; `sc:real#num`; `d:(A,num)abc_cost_data`]
      ABC_COST_MARKED_RESULT_LOG_X) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `m:num` ABC_COST_MARKED_RESULT_IXNUMS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`abc_cost_data_x sc (d:(A,num)abc_cost_data)`; `m:num`]
      ABC_COST_MARKED_RESULT_LOG_CARD_IXPOW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ixnums m`;
                   `ixpow (abc_cost_data_x sc (d:(A,num)abc_cost_data)) m`]
      ABC_COST_MARKED_RESULT_LOG_CARD_IXPROD2) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `tr_tensor_layout_fmt
                  (abc_cost_wave (abc_cost_data_layout sc (d:(A,num)abc_cost_data))
                     (abc_cost_scene_m (abc_scale_scene sc)) m)`
    ABC_COST_MARKED_RESULT_LOG_CARD_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let ABC_COST_MARKED_RESULT_PRICE_FIRST = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) H i m.
        abc_scale sc /\ field k /\ number_field k /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        rh_cold_price k H /\ i < abc_scale_big_n sc /\
        abc_cost_data_tall {j | j < abc_scale_big_n sc} d
          (abc_cost_threshold sc) /\
        abc_height_price_menu k H /\
        abc_loose_probe_data_wins k sc (abc_cost_data_to_loose_probe_data d) i /\
        1 <= m /\ m <= abc_scale_mstar sc
        ==> rh_bot_le
              (H (abc_cost_wave (abc_cost_data_layout sc d)
                    (abc_cost_scene_m (abc_scale_scene sc)) m)
                 (abc_cost_marked_tensor k m (abc_cost_data_u k sc d i)
                    (abc_cost_data_c k sc d i)))
              (SOME(&m * rh_flex_price_real H (abc_cost_data_layout sc d)
                           (abc_cost_data_u k sc d (i + 1)) +
                    (tr_tensor_flat_width
                       (abc_cost_scene_sites (abc_scale_scene sc)) + &1) *
                    &300 / abc_scale_zeta sc))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_MARKED_RESULT_PD) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [abc_loose_probe_data_wins]) THEN
  REWRITE_TAC[abc_loose_probe_data_saves] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(A->real)+(A->bool)->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ABC_COST_MARKED_RESULT_SIZE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abc_height_price_menu]) THEN
  EXISTS_TAC `abc_loose_probe_data_h
                (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i` THEN
  EXISTS_TAC `\v:(A->real)+(A->bool).
                 (f:(A->real)+(A->bool)->real) v +
                 tr_arith_gauge_arch v
                   (abc_scale_zeta sc *
                    abc_loose_probe_data_h
                      (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i /
                    &2)` THEN
  REWRITE_TAC[ABC_COST_SCENE_SITES_FINITE; ABC_COST_SCENE_SITES_NONEMPTY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_COST_WAVE_SUPP; ABC_COST_SCENE_M_MEM; ABC_COST_DATA_LAYOUT_SUPP];
    REWRITE_TAC[abc_cost_marked_tensor; RING_PRODUCT];
    ASM_SIMP_TAC[ABC_SCALE_ZETA_POS];
    ASM_SIMP_TAC[ABC_SCALE_ZETA_LE_ONE];
    ABC_COST_MARKED_RESULT_WAVE_TAC THEN ASM_REAL_ARITH_TAC;
    ABC_COST_MARKED_RESULT_WAVE_TAC THEN
      ASM_SIMP_TAC[ABC_COST_MARKED_RESULT_RLOG] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[TR_ARITH_GAUGE_LIGHT_ADD; TR_ARITH_GAUGE_LIGHT_ARCH];
    MP_TAC(BETA_RULE(ISPECL
       [`k:A ring`; `f:(A->real)+(A->bool)->real`;
        `\v:(A->real)+(A->bool). tr_arith_gauge_arch v
           (abc_scale_zeta sc *
            abc_loose_probe_data_h
              (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i / &2)`]
       TR_ARITH_GAUGE_MEAN_ADD)) THEN
      ASM_SIMP_TAC[TR_ARITH_GAUGE_LIGHT_ARCH; TR_ARITH_GAUGE_MEAN_ARCH] THEN
      DISCH_THEN(K ALL_TAC) THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[abc_cost_data_c] THEN
      TRANS_TAC REAL_LE_TRANS `exp(tr_arith_gauge_arch (v:(A->real)+(A->bool)) (&3 *
        abc_loose_probe_data_h (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i) +
        tr_arith_gauge_arch v (abc_scale_zeta sc * abc_loose_probe_data_h
        (abc_cost_data_to_loose_probe_data d) i / &2))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[ABC_COST_MARKED_RESULT_MARKED_COST; ABC_COST_WAVE_FMT;
         ABC_COST_MARKED_RESULT_LAYOUT_FMT];
        REWRITE_TAC[REAL_EXP_MONO_LE; GSYM TR_ARITH_GAUGE_ARCH_ADD] THEN
        MATCH_MP_TAC TR_ARITH_GAUGE_ARCH_MONO THEN
        SUBGOAL_THEN
         `abc_scale_zeta sc *
          abc_loose_probe_data_h
            (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i <=
          abc_loose_probe_data_h (abc_cost_data_to_loose_probe_data d) i /\
          &0 < abc_loose_probe_data_h (abc_cost_data_to_loose_probe_data d) i`
        MP_TAC THENL
         [ASM_SIMP_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
          ASM_SIMP_TAC[REAL_LE_RMUL; ABC_SCALE_ZETA_LE_ONE; REAL_LT_IMP_LE];
          REAL_ARITH_TAC]];
    X_GEN_TAC `v:(A->real)+(A->bool)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:(A->real)+(A->bool)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:idx` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `abc_cost_marked_tensor (k:A ring) m (abc_cost_data_u k sc d i)
          (\x. ring_sub k
                 (abc_cost_data_stack k sc d
                    (abc_cost_data_spike k d i
                       (abc_loose_probe_data_probe
                          (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i
                          (abc_loose_probe_data_first
                             (abc_cost_data_to_loose_probe_data d)))) x)
                 (abc_cost_data_stack k sc d
                    (abc_cost_data_spike k d i
                       (abc_loose_probe_data_probe
                          (abc_cost_data_to_loose_probe_data d) i l)) x))` THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[abc_cost_marked_tensor; RING_PRODUCT];
        MATCH_MP_TAC ABC_COST_MARKED_RESULT_PRICE_DIFFERENCE THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:idx` THEN REWRITE_TAC[ABC_COST_WAVE_FMT] THEN
          FIRST_ASSUM(fun th ->
            REWRITE_TAC[MATCH_MP ABC_COST_MARKED_RESULT_LAYOUT_FMT th]) THEN
          DISCH_TAC THEN REWRITE_TAC[abc_cost_data_c] THEN
          MP_TAC(ISPECL
           [`k:A ring`; `m:num`; `abc_cost_data_u (k:A ring) sc d i`;
            `abc_cost_data_stack (k:A ring) sc d
               (abc_cost_data_spike k d i
                  (abc_loose_probe_data_probe
                     (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i
                     (abc_loose_probe_data_first
                        (abc_cost_data_to_loose_probe_data d))))`;
            `abc_cost_data_stack (k:A ring) sc d
               (abc_cost_data_spike k d i
                  (abc_loose_probe_data_probe
                     (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i l))`;
            `abc_cost_data_x sc (d:(A,num)abc_cost_data)`; `x:idx`]
           ABC_COST_MARKED_TENSOR_SUB) THEN
          ANTS_TAC THENL
           [ASM_SIMP_TAC[abc_cost_data_u; ABC_COST_MARKED_RESULT_STACK_CARRIER;
              ABC_COST_MARKED_RESULT_OLD_BLOCKS; ABC_COST_MARKED_RESULT_SPIKE_BLOCKS];
            DISCH_THEN SUBST1_TAC] THEN
          W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
             ABC_COST_MARKED_RESULT_SUB_SUB (rand(lhand w)))) THEN
          ANTS_TAC THENL
           [REWRITE_TAC[abc_cost_marked_tensor; RING_PRODUCT]; DISCH_THEN SUBST1_TAC] THEN
          MATCH_MP_TAC ABC_COST_MARKED_RESULT_MARKED_COST THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The marked tensor bound.                                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_MARKED_BOUND = prove
 (`!(sc:real#num) (k:A ring) (d:(A,num)abc_cost_data)
     (H:plane_price) (i:num).
        abc_scale sc /\ field k /\ number_field k /\
        abc_cost_data k sc {j | j < abc_scale_big_n sc} d /\
        rh_cold_price k H /\ i < abc_scale_big_n sc /\
        abc_cost_data_tall {j | j < abc_scale_big_n sc} d
          (abc_cost_threshold sc) /\
        abc_height_price_menu k H /\
        abc_loose_probe_data_wins k sc
          (abc_cost_data_to_loose_probe_data d) i /\
        rh_flex_price_real H (abc_cost_data_layout sc d)
          (abc_cost_data_u k sc d (i + 1)) <=
        rh_flex_price_real H (abc_cost_data_layout sc d)
          (abc_cost_data_u k sc d i) + &1 / &(abc_scale_mstar sc)
        ==> !m. 1 <= m /\ m <= abc_scale_mstar sc
                ==> rh_bot_le
                      (H (abc_cost_wave (abc_cost_data_layout sc d)
                            (abc_cost_scene_m (abc_scale_scene sc)) m)
                         (abc_cost_marked_tensor k m (abc_cost_data_u k sc d i)
                            (abc_cost_data_c k sc d i)))
                      (SOME(&m * rh_flex_price_real H
                                   (abc_cost_data_layout sc d)
                                   (abc_cost_data_u k sc d i) +
                            abc_cost_marking_cost sc))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COST_MARKED_RESULT_PRICE_FIRST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BOT_LE_TRANS)) THEN
  ASM_REWRITE_TAC[RH_BOT_LE; abc_cost_marking_cost] THEN
  MP_TAC(SPEC `sc:real#num` ABC_SCALE_MSTAR_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= &m /\ &m * (&1 / &(abc_scale_mstar sc)) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POS; REAL_FIELD `&0 < y ==> x * (&1 / y) = x / y`; REAL_LE_LDIV_EQ;
      REAL_OF_NUM_LT; REAL_MUL_LID; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_LE_LMUL o
    CONJ (ASSUME `&0 <= &m`) o check (let tm = `i + 1` in fun th ->
      can (find_term (fun t -> t = tm)) (concl th) &&
      not (can (find_term (fun t -> is_const t &&
                            fst(dest_const t) = "rh_bot_le")) (concl th)))) THEN
  ASM_REAL_ARITH_TAC);;
