(* ========================================================================= *)
(* Finite comparisons for probes (the vector version of parts (3) and (4)    *)
(* of the theorem on the probe rules of the ERH paper). For a tariff         *)
(* realizing the supremum of implementation rates                            *)
(* (rh_probes_tariff_realizes q J Tv cost): a dominating finite read pays    *)
(* for the cost of a single band of probes (RH_PROBES_COMPARISON_COMPARE),   *)
(* and if probes give depth g for all components of a vector signal, an      *)
(* exact copy costs at most the probe cost plus the deficits of depth on     *)
(* one shell (RH_PROBES_COMPARISON_COMPLETE, by a probe band filling the     *)
(* deficit and Frobenius read extraction). So the tariff extends to rules    *)
(* (RH_PROBES_TARIFF_EXTEND).                                                *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_probes_api.ml,                                 *)
(* RH/rh_reflection_probes_implementation.ml,                                *)
(* RH/rh_reflection_probes_tariff.ml).                                       *)
(* - The finite read law is no hypothesis (the theorem RH_FINITE_READ of     *)
(*   RH/rh_read_cost_bounds.ml, cited at the type int of Z/q); the           *)
(*   hypotheses on q and the labels are prime q and a FINITE nonempty        *)
(*   carrier of the view Tv; the cold price is J with rh_cold_price.         *)
(* - A tariff is the tariff data (dr, di, dh, cost) with rh_probes_tariff,   *)
(*   polymorphic in the type A of its depth algebras; that it extends to     *)
(*   rules is rh_probes_rules on the same data.                              *)
(* - The lemmas RH_PROBES_COMPARISON_READ_SPAN, _READ_LANE, _ADD_BASELINE,   *)
(*   _COMPARE, _LE_OF_COVER and _COMPLETE are internal to the proof.         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_reflection_probes_api.ml";;
needs "RH/rh_reflection_probes_implementation.ml";;
needs "RH/rh_activation_mask_price_change.ml";;
needs "RH/rh_activation_mask_price_join.ml";;
needs "RH/rh_activation_mask_price_read.ml";;
needs "RH/rh_angular_radial.ml";;
needs "RH/rh_read_representation.ml";;
needs "RH/rh_pressure_mask_envelope.ml";;
needs "RH/rh_reflection_frob_read_mask_price.ml";;
needs "RH/rh_reflection_probes_comparison_sector.ml";;
needs "RH/rh_reflection_probes_comparison_taper.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas. The vector group operations and the lanes of its words (a lane    *)
(* is additive into Z/q); constant signals of sums; the read on the          *)
(* profile of a span and the read of a lane on a read view                   *)
(* (RH_PROBES_COMPARISON_READ_SPAN, _READ_LANE); a mask price plus the       *)
(* baseline is below the mask price on the read view                         *)
(* (RH_PROBES_COMPARISON_ADD_BASELINE); a mask price on a read view is       *)
(* below its center when every mask is read there; the comparison            *)
(* (RH_PROBES_COMPARISON_COMPARE); the copy of a vector signal is the join   *)
(* of its lane copies; a limit as t tends to infinity; under rh_frob_cover   *)
(* the copy price increment is below the cost of a single band               *)
(* (RH_PROBES_COMPARISON_LE_OF_COVER), and the completion                    *)
(* (RH_PROBES_COMPARISON_COMPLETE).                                          *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_COMPARISON_C_CONGR = prove
 (`!(r:A ring) (Ls:idx->bool) (f:idx->A) g.
        (!l. l IN Ls ==> f l = g l)
        ==> (rh_signal_c r Ls f:idx->(idx->num)->A) = rh_signal_c r Ls g`,
  SIMP_TAC[rh_signal_c; RESTRICTION_EXTENSION]);;

let RH_PROBES_COMPARISON_POLY_CONST_SUM = prove
 (`!(r:A ring) (Xs:idx->bool) (A0:B->bool) (c:B->A).
        FINITE A0 /\ (!a. a IN A0 ==> c a IN ring_carrier r)
        ==> (poly_const r (ring_sum r A0 c):(idx->num)->A) =
            ring_sum (poly_ring r Xs) A0 (\a. poly_const r (c a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:B->A`; `A0:B->bool`]
    (MATCH_MP RING_HOMOMORPHISM_SUM
      (ISPECL [`r:A ring`; `Xs:idx->bool`] RING_HOMOMORPHISM_POLY_CONST))) THEN
  ASM_SMT_TAC[FUN_EQ_THM; o_THM]);;

let RH_PROBES_COMPARISON_VECTOR_OPS = prove
 (`!q (Is:I->bool).
        ~(q = 0) /\ FINITE Is
        ==> group_id (rh_probes_vector_group q Is) = ixfun Is (\a. Ixn 0) /\
            (!v w. group_mul (rh_probes_vector_group q Is) v w =
                   ixfun Is (\a. Ixn (((@j. ixapp Is v a = Ixn j) +
                                       (@j. ixapp Is w a = Ixn j)) MOD q)))`,
  SIMP_TAC[group_id; group_mul; RH_PROBES_VECTOR_GROUP_OPERATIONS]);;

let RH_PROBES_COMPARISON_LANE_SUM = prove
 (`!q (Is:I->bool) k (J:B->bool) p.
        ~(q = 0) /\ FINITE Is /\ k IN Is /\ FINITE J /\
        (!i. i IN J ==> p i IN group_carrier (rh_probes_vector_group q Is))
        ==> &(@j. ixapp Is (group_sum (rh_probes_vector_group q Is) J p) k =
                  Ixn j) =
            ring_sum (integer_mod_ring q) J
              (\i. &(@j. ixapp Is (p i) k = Ixn j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_PROBES_COMPARISON_VECTOR_OPS) THEN
  STRIP_TAC THEN
  SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_SUM_CLAUSES_EXISTS; RING_SUM_CLAUSES; RH_PROBES_API_VAL_LEMMA;
      INTEGER_MOD_RING];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:B`; `J:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; RH_PROBES_VECTOR_GROUP] THEN
  SUBGOAL_THEN
   `!w. w IN ixpi (Is:I->bool) (\a. ixnums q)
        ==> (@j. ixapp Is w k = Ixn j) < q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_PROBES_API_CODE_LEMMA) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PROBES_API_VAL_LEMMA; RING_SUM_CLAUSES] THEN
  SUBGOAL_THEN
   `&(@j. ixapp (Is:I->bool) ((p:B->idx) b) k = Ixn j) IN
    ring_carrier (integer_mod_ring q)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[IN_INTEGER_MOD_RING_CARRIER; RH_PROBES_VECTOR_GROUP];
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[INTEGER_MOD_RING; GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD]);;

let RH_PROBES_COMPARISON_LANE_SIGNAL = prove
 (`!q (Is:I->bool) (x:idx->I->int) e k.
        ~(q = 0) /\ FINITE Is /\ k IN Is /\
        (!a. a IN Is ==> x e a IN ring_carrier (integer_mod_ring q))
        ==> &(@j. ixapp Is (rh_probes_vector_signal Is x e) k = Ixn j) =
            x e k`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_probes_vector_signal; RH_PROBES_API_VAL_LEMMA] THEN
  ASM_SMT_TAC[IN_INTEGER_MOD_RING_CARRIER]);;

let RH_PROBES_COMPARISON_READ_SPAN = prove
 (`!(r:A ring) (TT:(A)rh_bose) (s:real^2->bool) (z:idx->A).
        FINITE s /\
        (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r) /\
        (!v. v IN s ==> rh_view_has (rh_view_center (rh_bose_label TT)) v z)
        ==> rh_bose_read r TT (rh_signal_c r (rh_bose_l TT) z)
              (rh_profile_to_pl (rh_profile_span s))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_MASK_READ_MONO THEN
  EXISTS_TAC `rh_pl_finset_sup (vec 0 INSERT s)
                (\v:real^2. rh_pair_pl (rh_pair_mk v (&0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_READ_SUP_PRIME THEN
    ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; FORALL_IN_INSERT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(SPEC_ALL RH_BOSE_READ_RULES)) THEN
      MATCH_MP_TAC RH_BOSE_TAPS_HAS_RULE THEN
      ASM_REWRITE_TAC[RH_VIEW_HAS_CENTER_ZERO];
      X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC(CONJUNCT1(SPEC_ALL RH_BOSE_READ_RULES)) THEN
      MATCH_MP_TAC RH_BOSE_TAPS_HAS_RULE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[rh_pl_le] THEN X_GEN_TAC `P:real^2` THEN
  ASM_SIMP_TAC[rh_profile_span; RH_CELL_PROFILE_TO_PL; RH_CELL_HULL; RH_CELL_SUPPORT_HULL_LE;
    RH_PL_SUP_PRIME_APPLY; FINITE_INSERT; NOT_INSERT_EMPTY; REAL_LE_SUP_FINITE; FINITE_IMAGE;
    IMAGE_EQ_EMPTY; EXISTS_IN_IMAGE; EXISTS_IN_INSERT; RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY;
    DOT_LZERO; REAL_ADD_RID; REAL_LE_REFL] THEN
  ASM_SMT_TAC[]);;

let RH_PROBES_COMPARISON_C_SUM = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (A0:B->bool) (d:B->idx->A).
        FINITE A0 /\ (!a e. a IN A0 /\ e IN Ls ==> d a e IN ring_carrier r)
        ==> (rh_signal_c r Ls (\e. ring_sum r A0 (\a. d a e))
             :idx->(idx->num)->A) =
            ring_sum (rh_signal_ring r Ls Xs) A0 (\a. rh_signal_c r Ls (d a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_signal_ring] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_signal_ring; RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_signal_c; RESTRICTION_EXTENSION] THEN X_GEN_TAC `l:idx` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RH_PROBES_COMPARISON_POLY_CONST_SUM THEN ASM_SIMP_TAC[]);;

let RH_PROBES_COMPARISON_READ_LANE = prove
 (`!q (Tv:(real^2)view) (Is:num->bool) (x:idx->num->int) (J0:num->bool)
    (s0:num->real^2->bool) k.
        ~(q = 0) /\ FINITE Is /\ k IN Is /\
        (!e a. e IN rh_view_carrier Tv /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q)) /\
        FINITE J0 /\ (!i. i IN J0 ==> FINITE (s0 i))
        ==> rh_bose_read (integer_mod_ring q)
              (rh_bose_empty
                 (rh_view_read J0 (rh_probes_vector_group q Is) Tv
                    (rh_probes_vector_signal Is x) s0):(int)rh_bose)
              (rh_signal_c (integer_mod_ring q)
                 (rh_view_carrier
                    (rh_view_read J0 (rh_probes_vector_group q Is) Tv
                       (rh_probes_vector_signal Is x) s0))
                 (\l. x (rh_shares_base l) k))
              (rh_profile_to_pl (rh_profile_mask J0 s0))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = rh_probes_vector_group q (Is:num->bool)` THEN
  ABBREV_TAC `xv = rh_probes_vector_signal (Is:num->bool) (x:idx->num->int)` THEN
  ABBREV_TAC `RV = rh_view_read (J0:num->bool) G (Tv:(real^2)view) xv s0` THEN
  MP_TAC(ISPECL [`q:num`; `Is:num->bool`] RH_PROBES_VECTOR_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_view_carrier (RV:(real^2)view) =
    rh_shares (J0:num->bool) G (rh_view_carrier (Tv:(real^2)view)) xv`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_READ];
    ALL_TAC] THEN
  ABBREV_TAC `lane = \w:idx. &(@j. ixapp (Is:num->bool) w k = Ixn j):int` THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier (G:idx group) ==> (lane:idx->int) w IN ring_carrier (integer_mod_ring q)`
  ASSUME_TAC THENL
   [EXPAND_TAC "lane" THEN X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT] THEN
    ASM_SMT_TAC[RH_PROBES_API_CODE_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN rh_shares (J0:num->bool) G (rh_view_carrier (Tv:(real^2)view)) xv
        ==> (!i. i IN J0 ==> rh_shares_part J0 l i IN group_carrier G) /\
            (x:idx->num->int) (rh_shares_base l) k =
            ring_sum (integer_mod_ring q) J0
              (\i. (lane:idx->int) (rh_shares_part J0 l i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`J0:num->bool`; `G:idx group`;
                   `rh_view_carrier (Tv:(real^2)view)`; `xv:idx->idx`; `l:idx`]
      RH_SHARES_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`q:num`; `Is:num->bool`; `x:idx->num->int`;
                   `rh_shares_base l`; `k:num`] RH_PROBES_COMPARISON_LANE_SIGNAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "group_sum"))
          (lhs(concl th)))) THEN
    EXPAND_TAC "lane" THEN ASM_SMT_TAC[RH_PROBES_COMPARISON_LANE_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rh_signal_c (integer_mod_ring q) (rh_view_carrier (RV:(real^2)view))
      (\l. (x:idx->num->int) (rh_shares_base l) k):idx->(idx->num)->int) =
    ring_sum (rh_bose_signals (integer_mod_ring q) (rh_bose_empty RV:(int)rh_bose))
      (J0:num->bool) (\i. rh_signal_c (integer_mod_ring q) (rh_view_carrier RV)
                (\l. (lane:idx->int) (rh_shares_part J0 l i)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(rh_signal_c (integer_mod_ring q) (rh_view_carrier (RV:(real^2)view))
        (\l. ring_sum (integer_mod_ring q) (J0:num->bool)
               (\i. (lane:idx->int) (rh_shares_part J0 l i)))
       :idx->(idx->num)->int)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_PROBES_COMPARISON_C_CONGR THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY] THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `rh_view_carrier (RV:(real^2)view)`;
                   `{}:idx->bool`; `J0:num->bool`;
                   `\i:num l:idx. (lane:idx->int) (rh_shares_part (J0:num->bool) l i)`]
      RH_PROBES_COMPARISON_C_SUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_READ_SUM THEN
  ASM_REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_MASK_READ_MONO THEN
  EXISTS_TAC `rh_profile_to_pl (rh_profile_span ((s0:num->real^2->bool) i))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring q`; `rh_bose_empty RV:(int)rh_bose`;
                   `(s0:num->real^2->bool) i`;
                   `\l. (lane:idx->int) (rh_shares_part (J0:num->bool) l i)`]
      RH_PROBES_COMPARISON_READ_SPAN) THEN
    ASM_REWRITE_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[rh_bose_empty; rh_bose_label] THEN
    X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_VIEW_HAS_CENTER THEN
    MATCH_MP_TAC RH_VIEW_HAS_COMP THEN ASM_SMT_TAC[RH_VIEW_HAS_READ_PART];
    ASM_SMT_TAC[RH_PROFILE_MASK_LE; rh_profile_le; rh_pl_le; RH_PROFILE_TO_PL_APPLY]]);;

let RH_PROBES_COMPARISON_ADD_BASELINE = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view) t
    (As:idx->bool) (M:idx->rh_mask) (x:idx->idx->int) (J0:num->bool)
    (G:idx group) (z:idx->idx) (s0:num->real^2->bool).
        rh_cold_price (integer_mod_ring q) J /\ &0 < t /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier Tv
               ==> x i l IN ring_carrier (integer_mod_ring q)) /\
        abelian_group G /\ FINITE (group_carrier G) /\
        (!e. e IN rh_view_carrier Tv ==> z e IN group_carrier G) /\
        FINITE J0 /\ ~(J0 = {}) /\ (!i. i IN J0 ==> FINITE (s0 i))
        ==> rh_pricing_mask_price (integer_mod_ring q) (integer_mod_ring q)
              (rh_cold_price_pricing (integer_mod_ring q) J) t Tv As M x +
            rh_price_baseline (integer_mod_ring q) J J0 G s0 <=
            rh_pricing_mask_price (integer_mod_ring q) (integer_mod_ring q)
              (rh_cold_price_pricing (integer_mod_ring q) J) t
              (rh_view_read J0 G Tv z s0) As M
              (\i l. x i (rh_shares_base l))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Sh = rh_shares (J0:num->bool) G (rh_view_carrier (Tv:(real^2)view)) z` THEN
  SUBGOAL_THEN
   `FINITE (Sh:idx->bool) /\ ~(Sh = {}) /\
    (!l. l IN Sh ==> rh_shares_base l IN rh_view_carrier (Tv:(real^2)view))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SHARES_FINITE; RH_SHARES_NONEMPTY; RH_SHARES_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `Tv:(real^2)view`; `As:idx->bool`;
                 `M:idx->rh_mask`; `x:idx->idx->int`]
    RH_ACTIVATION_MASK_PRICE_CHANGE_BOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `J:plane_price_int`;
    `rh_view_mask_bose (integer_mod_ring q) (Tv:(real^2)view) As M
       (x:idx->idx->int)`;
    `J0:num->bool`; `G:idx group`; `z:idx->idx`; `s0:num->real^2->bool`;
    `t:real`] RH_BOSE_PRESS_ADD_BASELINE_LE) THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `Tv:(real^2)view`; `Tv:(real^2)view`;
                 `As:idx->bool`; `M:idx->rh_mask`; `x:idx->idx->int`]
    RH_PRICING_MASK_PRICE_FROB_LABEL) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `rh_bose_set_label
      (rh_bose_comap
         (rh_view_mask_bose (integer_mod_ring q) (Tv:(real^2)view) As M
            (x:idx->idx->int)) Sh rh_shares_base)
      (rh_view_read (J0:num->bool) G Tv z s0) =
    rh_view_mask_bose (integer_mod_ring q) (rh_view_read J0 G Tv z s0) As M
      (\i l. x i (rh_shares_base l))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_COMAP_MASK_BOSE] THEN
    MP_TAC(ISPECL [`integer_mod_ring q`;
                   `rh_view_comap Sh (Tv:(real^2)view) rh_shares_base`;
                   `rh_view_read (J0:num->bool) G (Tv:(real^2)view) z s0`;
                   `As:idx->bool`; `M:idx->rh_mask`;
                   `\i l. (x:idx->idx->int) i (rh_shares_base l)`]
      RH_PRICING_MASK_PRICE_FROB_LABEL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_VIEW_REL_COMAP; RH_VIEW_REL_READ] THEN ASM SET_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICING_PRESS_MASK_BOSE; RH_COLD_PRICE_PRICING; RH_VIEW_REL_READ; lib_ereal_add;
    lib_ereal_le] THEN REAL_ARITH_TAC);;

let RH_PROBES_COMPARISON_PRICE_LE_CENTER = prove
 (`!q (J:plane_price_int) (V:(real^2)view) t
    (As:idx->bool) (M:idx->rh_mask) (y:idx->idx->int).
        rh_cold_price (integer_mod_ring q) J /\
        &0 < t /\ FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V
               ==> y i l IN ring_carrier (integer_mod_ring q)) /\
        (!i. i IN As
             ==> ?g. rh_bose_read (integer_mod_ring q)
                       (rh_bose_empty V:(int)rh_bose)
                       (rh_signal_c (integer_mod_ring q) (rh_view_carrier V)
                          (y i)) g /\
                     rh_pl_fun (rh_mask_profile (M i)) (vec 0) <
                     rh_pl_fun g (vec 0) /\
                     rh_pl_le (rh_mask_profile (M i)) g)
        ==> rh_pricing_mask_price (integer_mod_ring q) (integer_mod_ring q)
              (rh_cold_price_pricing (integer_mod_ring q) J) t V As M y <=
            rh_price_center (integer_mod_ring q) J V`,
  ASM_SMT_TAC[lib_ereal_le; RH_PRICING_COE_MASK_PRICE; RH_COLD_PRICE_PRICING;
    RH_BOSE_NORM_PRESS_LE_BASE_OF_READ; RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; FINITE_EMPTY; RING_1;
    RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; RH_ACTIVATION_MASK_PRICE_BASIC_PRESS_EMPTY;
    rh_pricing_price; rh_cold_price_pricing]);;

let RH_PROBES_COMPARISON_COMPARE = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view)
    (cost:(((idx->int)#pl)->bool)->real) (Is:num->bool) (x:idx->num->int)
    (f:pl) (Fp:rh_profile).
        prime q /\
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        rh_probes_tariff_realizes q J Tv cost /\
        FINITE Is /\
        (!e a. e IN rh_view_carrier Tv /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q)) /\
        rh_probes_is_probe f /\ (!P. rh_pl_fun f P <= rh_profile_fun Fp P)
        ==> cost (rh_probes_single_band (rh_view_carrier Tv) Is x f) <=
            rh_cold_price_read_cost (integer_mod_ring q) J
              (rh_probes_vector_group q Is) Tv
              (rh_probes_vector_signal Is x) Fp`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPEC `Fp:rh_profile` RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `J0:num->bool` (X_CHOOSE_THEN `s0:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ABBREV_TAC `G = rh_probes_vector_group q (Is:num->bool)` THEN
  ABBREV_TAC `xv = rh_probes_vector_signal (Is:num->bool) (x:idx->num->int)` THEN
  MP_TAC(ISPECL [`q:num`; `Is:num->bool`] RH_PROBES_VECTOR_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view) ==> (xv:idx->idx) e IN group_carrier (G:idx group)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_VECTOR_SIGNAL_IN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 RH_FINITE_READ)] THEN
  ABBREV_TAC `band = rh_probes_single_band (rh_view_carrier (Tv:(real^2)view))
                       (Is:num->bool) (x:idx->num->int) f` THEN
  SUBGOAL_THEN
   `band IN rh_probes_batch q (rh_view_carrier (Tv:(real^2)view)) /\
    rh_probes_good (band:((idx->int)#pl)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_SINGLE_BAND_BATCH; RH_PROBES_GOOD_SINGLE_BAND];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `band:((idx->int)#pl)->bool` o
    GEN_REWRITE_RULE I [rh_probes_tariff_realizes]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  X_GEN_TAC `w:real` THEN REWRITE_TAC[rh_probes_rates; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` (X_CHOOSE_THEN `As:idx->bool`
    (X_CHOOSE_THEN `M:idx->rh_mask` (X_CHOOSE_THEN `x':idx->idx->int`
      STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN
   `!i. i IN As ==> rh_pl_fun (rh_mask_profile ((M:idx->rh_mask) i)) (vec 0) < &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_IMPLEMENTS_NEG];
    ALL_TAC] THEN
  ABBREV_TAC `RV = rh_view_read (J0:num->bool) G (Tv:(real^2)view) xv s0` THEN
  SUBGOAL_THEN
   `rh_view_carrier (RV:(real^2)view) =
    rh_shares (J0:num->bool) G (rh_view_carrier (Tv:(real^2)view)) xv`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_READ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN rh_view_carrier (RV:(real^2)view)
        ==> rh_shares_base l IN rh_view_carrier (Tv:(real^2)view)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SHARES_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (rh_view_carrier (RV:(real^2)view)) /\ ~(rh_view_carrier RV = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SHARES_FINITE; RH_SHARES_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(INST [`x':idx->idx->int`,`x:idx->idx->int`; `xv:idx->idx`,`z:idx->idx`]
    (SPEC_ALL RH_PROBES_COMPARISON_ADD_BASELINE)) THEN
  ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:num`; `J:plane_price_int`;
                 `RV:(real^2)view`; `t:real`; `As:idx->bool`; `M:idx->rh_mask`;
                 `\i l. (x':idx->idx->int) i (rh_shares_base l)`]
    RH_PROBES_COMPARISON_PRICE_LE_CENTER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    UNDISCH_TAC `rh_probes_implements band As M (x':idx->idx->int)` THEN
    REWRITE_TAC[rh_probes_implements] THEN
    DISCH_THEN(MP_TAC o SPEC `i:idx`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:pl` (CONJUNCTS_THEN2 MP_TAC
      (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC))) THEN
    EXPAND_TAC "band" THEN
    REWRITE_TAC[rh_probes_single_band; IN_IMAGE; PAIR_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) ASSUME_TAC)) THEN
    EXISTS_TAC `rh_profile_to_pl (rh_profile_mask (J0:num->bool) s0)` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(INST [`a:num`,`k:num`] (SPEC_ALL RH_PROBES_COMPARISON_READ_LANE)) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[RH_PROBES_COMPARISON_C_CONGR; RESTRICTION];
      ASM_SMT_TAC[RH_PROFILE_NONNEG_LEMMA];
      ASM_SMT_TAC[rh_pl_le; RH_PROFILE_TO_PL_APPLY]];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_price_mask_cost]);;

let RH_PROBES_COMPARISON_LE_OF_TENDS = prove
 (`!L C K. &0 <= K /\ (!t. &0 < t ==> L <= C + K / t) ==> L <= C`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(K + &1) / (L - C)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `K / ((K + &1) / (L - C)) = (K * (L - C)) / (K + &1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `~(e = &0) /\ ~(K + &1 = &0)
      ==> K / ((K + &1) / e) = (K * e) / (K + &1)`) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(K * (L - C)) / (K + &1) < L - C` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LDIV_EQ];
    REAL_ARITH_TAC]);;

let RH_PROBES_COMPARISON_COPY_JOIN = prove
 (`!q D (V:real^2) (Is:num->bool) (x:idx->num->int).
        ~(q = 0) /\ FINITE Is /\
        (!e a. e IN D /\ a IN Is ==> x e a IN ring_carrier (integer_mod_ring q))
        ==> rh_view_copy D V (rh_probes_vector_signal Is x) =
            rh_view_join D Is (\a. rh_view_copy D V (\e. x e a))`,
  ASM_SMT_TAC[IN_INTEGER_MOD_RING_CARRIER; RH_VIEW_EXT; RH_VIEW_REL_COPY; RH_VIEW_REL_JOIN;
    rh_probes_vector_signal; TR_BASIC_IXFUN_EQ]);;

let RH_PROBES_COMPARISON_LE_OF_COVER = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view)
    (cost:(((idx->int)#pl)->bool)->real) (Is:num->bool) (x:idx->num->int)
    (f:pl) d A (V:real^2).
        prime q /\
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        rh_probes_tariff_realizes q J Tv cost /\
        FINITE Is /\
        (!e a. e IN rh_view_carrier Tv /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q)) /\
        rh_probes_is_probe f /\ &0 < d /\ &0 < A /\
        rh_frob_cover q (\X. rh_pl_fun f X - d) V A
        ==> rh_price_center (integer_mod_ring q) J
              (rh_view_sup Tv
                 (rh_view_copy (rh_view_carrier Tv) V
                    (rh_probes_vector_signal Is x))) -
            rh_price_center (integer_mod_ring q) J Tv <=
            cost (rh_probes_single_band (rh_view_carrier Tv) Is x f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ABBREV_TAC `D = rh_view_carrier (Tv:(real^2)view)` THEN
  MP_TAC(ISPECL [`f:pl`; `d:real`] RH_PROBES_EXISTS_MASK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:rh_mask` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "lo") (X_CHOOSE_THEN `d':real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hi")))))) THEN
  SUBGOAL_THEN `rh_frob_cover q (rh_pl_fun (rh_mask_profile m)) V A`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FROB_COVER_MONO];
    ALL_TAC] THEN
  ABBREV_TAC `As = IMAGE Ixn (Is:num->bool)` THEN
  ABBREV_TAC `Mm = \c:idx. (m:rh_mask)` THEN
  ABBREV_TAC `z = \c:idx. RESTRICTION (D:idx->bool)
                           (\e. (x:idx->num->int) e (@a. Ixn a = c))` THEN
  SUBGOAL_THEN `!a. (z:idx->idx->int) (Ixn a) = RESTRICTION D (\e. x e a)`
  (LABEL_TAC "zeq") THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[TR_BASIC_IDX_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (As:idx->bool) /\ (!i. i IN As ==> rh_mask_valid ((Mm:idx->rh_mask) i)) /\
    (!i e. i IN As /\ e IN D
           ==> (z:idx->idx->int) i e IN ring_carrier (integer_mod_ring q)) /\
    (!i. i IN As
         ==> rh_pl_fun (rh_mask_profile ((Mm:idx->rh_mask) i)) (vec 0) < &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "As" THEN MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "Mm" THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "As" THEN REWRITE_TAC[IN_IMAGE] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) ASSUME_TAC) THEN
      ASM_SMT_TAC[RESTRICTION];
      ASM_SMT_TAC[RH_PROBES_IS_PROBE_ZERO]];
    ALL_TAC] THEN
  ABBREV_TAC `band = rh_probes_single_band (D:idx->bool) (Is:num->bool)
                       (x:idx->num->int) f` THEN
  SUBGOAL_THEN `rh_probes_implements band As (Mm:idx->rh_mask) (z:idx->idx->int)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["As"; "Mm"] THEN
    REWRITE_TAC[rh_probes_implements; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN EXISTS_TAC `f:pl` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "band" THEN ASM_SIMP_TAC[RH_PROBES_SINGLE_BAND_MEM];
      EXISTS_TAC `d':real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `band IN rh_probes_batch q (D:idx->bool) /\
    rh_probes_good (band:((idx->int)#pl)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_SINGLE_BAND_BATCH; RH_PROBES_GOOD_SINGLE_BAND];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PROBES_COMPARISON_LE_OF_TENDS THEN
  EXISTS_TAC `&(CARD (Is:num->bool)) * A * &q` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `gW = \W:(real^2)view.
           rh_pricing_mask_price (integer_mod_ring q) (integer_mod_ring q)
             (rh_cold_price_pricing (integer_mod_ring q) J) t W As
             (Mm:idx->rh_mask) (z:idx->idx->int)` THEN
  SUBGOAL_THEN
   `rh_price_center (integer_mod_ring q) J
      (rh_view_sup (Tv:(real^2)view) (rh_view_copy (D:idx->bool) (V:real^2) (rh_probes_vector_signal (Is:num->bool) (x:idx->num->int)))) <=
    (gW:(real^2)view->real)
      (rh_view_sup (Tv:(real^2)view) (rh_view_copy (D:idx->bool) (V:real^2) (rh_probes_vector_signal (Is:num->bool) (x:idx->num->int))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "gW" THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `integer_mod_ring q`;
                   `rh_cold_price_pricing (integer_mod_ring q) J`; `t:real`;
                   `rh_view_sup (Tv:(real^2)view) (rh_view_copy (D:idx->bool) (V:real^2)
                      (rh_probes_vector_signal (Is:num->bool) (x:idx->num->int)))`;
                   `As:idx->bool`; `Mm:idx->rh_mask`; `z:idx->idx->int`]
      RH_PRICING_CENTER_LE_MASK_PRICE) THEN
    REWRITE_TAC[rh_pricing_price; rh_cold_price_pricing] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GSYM rh_cold_price_pricing; RH_COLD_PRICE_PRICING; RH_VIEW_REL_SUP;
      RH_VIEW_REL_COPY; SET_RULE `(D:idx->bool) INTER D = D`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gW:(real^2)view->real)
      (rh_view_sup (Tv:(real^2)view) (rh_view_copy (D:idx->bool) (V:real^2) (rh_probes_vector_signal (Is:num->bool) (x:idx->num->int)))) <=
    gW Tv + sum Is (\a:num. (A * &q) / t)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RH_PROBES_COMPARISON_COPY_JOIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RH_VIEW_PRICE_JOIN_LE_ADD THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_COPY] THEN
    MAP_EVERY X_GEN_TAC [`W:(real^2)view`; `a:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wd") ASSUME_TAC)) THEN
    EXPAND_TAC "gW" THEN USE_THEN "wd" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_PRICING_MASK_PRICE_FROB THEN
    EXISTS_TAC `rh_mask_profile m` THEN
    USE_THEN "wd" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RH_COLD_PRICE_PRICING THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `W:(real^2)view`; `As:idx->bool`;
                   `Mm:idx->rh_mask`; `z:idx->idx->int`; `Ixn a`]
      RH_VIEW_READ_MASK_BOSE) THEN
    USE_THEN "wd" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FUN_IN_IMAGE];
      ALL_TAC] THEN
    EXPAND_TAC "Mm" THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RH_PROBES_COMPARISON_C_CONGR THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gW:(real^2)view->real) Tv - rh_price_center (integer_mod_ring q) J Tv <=
    cost (band:((idx->int)#pl)->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_probes_tariff_realizes; RH_PROBES_RATE_MEM];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_CONST; real_div; REAL_MUL_ASSOC]);;

let RH_PROBES_COMPARISON_COMPLETE = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view)
    (dr:(((idx->int)#pl)->bool)->A ring)
    (di:(((idx->int)#pl)->bool)->(idx->int)->A)
    (dh:(((idx->int)#pl)->bool)->A->(real^2->real)->bool)
    (cost:(((idx->int)#pl)->bool)->real) X (Is:num->bool) (x:idx->num->int)
    (g:real^2->real) (V:real^2) (rho:pl).
        prime q /\
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        rh_probes_tariff q Tv dr di dh cost /\
        rh_probes_tariff_realizes q J Tv cost /\
        X IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good X /\
        FINITE Is /\
        (!e a. e IN rh_view_carrier Tv /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q)) /\
        (lift o g) measurable_on (:real^2) /\ (!P. &0 <= g P) /\
        (!a. a IN Is
             ==> dh X (di X (RESTRICTION (rh_view_carrier Tv) (\e. x e a))) g) /\
        rh_pl_homog rho /\ (!P. ~(P = vec 0) ==> &0 < rh_pl_fun rho P)
        ==> rh_price_center (integer_mod_ring q) J
              (rh_view_sup Tv
                 (rh_view_copy (rh_view_carrier Tv) V
                    (rh_probes_vector_signal Is x))) -
            rh_price_center (integer_mod_ring q) J Tv <=
            cost X +
            &(CARD Is) *
            rh_radial_integral
              (\P. if &1 <= rh_pl_fun rho P /\ rh_pl_fun rho P <= &q
                   then max (V dot P - g P) (&0) else &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!P:real^2. max (V dot P - g P) (&0) = max (&0) (V dot P - g P)`
  (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RH_PROBES_LE_SHELL_OF_LE_PROBE_RADIAL THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    UNDISCH_TAC `(lift o (g:real^2->real)) measurable_on (:real^2)` THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  X_GEN_TAC `f:pl` THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`d:real`; `Am:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_probes_is_probe f` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_probes_is_probe]; ALL_TAC] THEN
  ABBREV_TAC `band = rh_probes_single_band (rh_view_carrier (Tv:(real^2)view))
                       (Is:num->bool) (x:idx->num->int) f` THEN
  SUBGOAL_THEN
   `rh_price_center (integer_mod_ring q) J
      (rh_view_sup (Tv:(real^2)view)
         (rh_view_copy (rh_view_carrier Tv) V
            (rh_probes_vector_signal (Is:num->bool) (x:idx->num->int)))) -
    rh_price_center (integer_mod_ring q) J Tv <=
    cost (band:((idx->int)#pl)->bool)`
  MP_TAC THENL
   [EXPAND_TAC "band" THEN ASM_SIMP_TAC[RH_PROBES_COMPARISON_LE_OF_COVER];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_probes_tariff]) THEN
  SUBGOAL_THEN
   `(X:((idx->int)#pl)->bool) UNION band IN
      rh_probes_batch q (rh_view_carrier (Tv:(real^2)view)) /\
    rh_probes_good (X UNION band)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_BATCH_UNION; RH_PROBES_SINGLE_BAND_BATCH; RH_PROBES_GOOD_UNION;
      RH_PROBES_GOOD_SINGLE_BAND];
    ALL_TAC] THEN
  SUBGOAL_THEN `cost (band:((idx->int)#pl)->bool) <= cost ((X:((idx->int)#pl)->bool) UNION band)`
  MP_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`X:((idx->int)#pl)->bool`; `f:pl`; `g:real^2->real`;
      `Is:num->bool`; `x:idx->num->int`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_PROBES_TARIFF_INC_BAND_LEMMA)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `Is:num->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\a. (RESTRICTION (rh_view_carrier (Tv:(real^2)view))
                  (\e. (x:idx->num->int) e a),(f:pl))) (Is:num->bool) =
    (band:((idx->int)#pl)->bool)`
  SUBST1_TAC THENL
   [EXPAND_TAC "band" THEN REWRITE_TAC[rh_probes_single_band]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_radial_integral (\P. max (rh_pl_fun f P - (g:real^2->real) P) (&0)) =
    rh_radial_integral (\P. max (&0) (rh_pl_fun f P - g P))`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

let RH_PROBES_TARIFF_EXTEND = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view)
    (dr:(((idx->int)#pl)->bool)->A ring)
    (di:(((idx->int)#pl)->bool)->(idx->int)->A)
    (dh:(((idx->int)#pl)->bool)->A->(real^2->real)->bool)
    (cost:(((idx->int)#pl)->bool)->real).
        prime q /\
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        rh_probes_tariff q Tv dr di dh cost /\
        rh_probes_tariff_realizes q J Tv cost
        ==> rh_probes_rules q J Tv dr di dh cost`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_rules] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_COMPARISON_COMPARE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PROBES_COMPARISON_COMPLETE THEN
    ASM_SMT_TAC[]]);;
