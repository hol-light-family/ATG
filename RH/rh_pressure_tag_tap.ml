(* ========================================================================= *)
(* Validity for actual taps. A matching tap in the system allows inserting   *)
(* and removing a phase: tap the signal and let the score of the tap pay for *)
(* the coefficients of the exponential (a contraction of the new tap).       *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_valid.ml, RH/rh_pressure_bose_law.ml,        *)
(* RH/rh_pressure_tag_charge.ml, RH/rh_pressure_tag_contraction.ml,          *)
(* RH/rh_pressure_bose_api.ml, RH/rh_pressure_bose_coeff.ml,                 *)
(* RH/rh_pressure_bose_split.ml, Tensor/rh_price_view_pure.ml,               *)
(* RH/rh_pressure_tag_separate.ml).                                          *)
(*  - Validity is rh_local_data_tag_valid r k p D TT n x (rh_pair_pl a), the *)
(*    conclusion of RH_LOCAL_DATA_TAG_VALID_TAP. The Bose law is not a       *)
(*    hypothesis (RH_TAG_TAP_LAW takes the laws at a pricing from the        *)
(*    theorems RH_BOSE_LAW and RH_GRADED_LAW); characteristic zero, the      *)
(*    finiteness of the label set and the primality of p are                 *)
(*    ring_char k = 0, FINITE (rh_bose_l TT) and prime p; D, the system and  *)
(*    the signal are typed.                                                  *)
(*  - The lemmas are internal (prefix RH_TAG_TAP_):                          *)
(*    RH_TAG_TAP_MUL_SUBST_COEFF (finite support and the coefficient sum, by *)
(*    truncation), _CONTRACTION (through RH_GRADED_LAWS_CONTRACT with the    *)
(*    split of the new tap degree), _INSERT_LE, _INSERTION, with             *)
(*    _POLY_MUL_LOCAL, _MUL_POW_ZERO, _GRADED_HAS, _SIGNAL_MUL_POW,          *)
(*    _SIGNAL_POWSER, _WEIGHT_POWSER, _EXP_COEFF_IN, _LAW, _SIGNAL_MAP_EQ    *)
(*    and _MAP_FIELDS (_SIGNAL_MAP_EQ and _SIGNAL_POWSER are the lemmas      *)
(*    RH_TAG_SEPARATE_SIGNAL_MAP_EQ and _SIGNAL_POWSER of                    *)
(*    RH/rh_pressure_bose_defs.ml).                                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_tag_valid.ml";;
needs "RH/rh_pressure_bose_law.ml";;
needs "RH/rh_pressure_tag_charge.ml";;
needs "RH/rh_pressure_tag_contraction.ml";;
needs "RH/rh_pressure_bose_api.ml";;
needs "RH/rh_pressure_bose_coeff.ml";;
needs "RH/rh_pressure_bose_split.ml";;
needs "Tensor/rh_price_view_pure.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TAG_TAP_MAP_FIELDS = prove
 (`!(TT:(A)rh_bose) (h:A->B).
        rh_bose_l (rh_bose_map TT h) = rh_bose_l TT /\
        rh_bose_x (rh_bose_map TT h) = rh_bose_x TT`,
  REWRITE_TAC[RH_EXCHANGE_PRESSURE_MAP_FIELDS]);;

let RH_TAG_TAP_SIGNAL_MAP_EQ = prove
 (`!(r:A ring) (f:A->B) g (Ls:idx->bool) (Xs:idx->bool) z.
        (!a. a IN ring_carrier r ==> f a = g a) /\
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_signal_map Ls f z = rh_signal_map Ls g z`,
  MATCH_ACCEPT_TAC RH_TAG_SEPARATE_SIGNAL_MAP_EQ);;

let RH_TAG_TAP_LAW = prove
 (`!(r:A ring) (k:B ring) pr t.
        rh_pricing r k pr /\ &0 < t
        ==> rh_graded_laws k (rh_pricing_v pr) (rh_pricing_price pr) /\
            rh_bose_law_at r k pr t`,
  ASM_SMT_TAC[RH_BOSE_LAW; RH_GRADED_LAW; rh_pricing]);;

let RH_TAG_TAP_EXP_COEFF_IN = prove
 (`!(r:A ring) (k:B ring) p D n j.
        field k /\ ring_char k = 0 /\ rh_local_data_valid r k p D
        ==> coeff j (rh_local_data_exp k D n) IN ring_carrier k`,
  ASM_SIMP_TAC[RH_LOCAL_DATA_COEFF_EXP; rh_local_data_valid; RING_MUL; RING_POW;
    rh_local_data_coeff; RING_DIV; RING_OF_NUM]);;

let RH_TAG_TAP_WEIGHT_POWSER = prove
 (`!(k:B ring) (Ls:idx->bool) (Xs:idx->bool) w l.
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs) /\ l IN Ls
        ==> w l IN ring_carrier (powser_ring k (:idx))`,
  ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM; POWSER_RING_CLAUSES; SUBSET_UNIV]);;

let RH_TAG_TAP_SIGNAL_POWSER = prove
 (`!(k:B ring) (Ls:idx->bool) (Xs:idx->bool) z l.
        z IN ring_carrier (rh_signal_ring k Ls Xs) /\ l IN Ls
        ==> z l IN ring_carrier (powser_ring k (:idx))`,
  MATCH_ACCEPT_TAC RH_TAG_SEPARATE_SIGNAL_POWSER);;

let RH_TAG_TAP_SIGNAL_MUL_POW = prove
 (`!(k:B ring) (Ls:idx->bool) (Xs:idx->bool) x y n l.
        x IN ring_carrier (rh_signal_ring k Ls Xs) /\
        y IN ring_carrier (rh_signal_ring k Ls Xs) /\ l IN Ls
        ==> ring_mul (rh_signal_ring k Ls Xs) x y l = poly_mul k (x l) (y l) /\
            ring_pow (rh_signal_ring k Ls Xs) y n l = poly_pow k (y l) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(\l:idx. poly_ring (k:B ring) (Xs:idx->bool))`; `Ls:idx->bool`; `l:idx`]
    RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ASM_SMT_TAC[rh_signal_ring; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; POLY_RING_CLAUSES]);;

let RH_TAG_TAP_GRADED_HAS = prove
 (`!(a:(B)rh_graded) s (g:(idx->num)#(idx->num)->C).
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        (!d e. d IN rh_graded_degrees a /\ e IN rh_graded_degrees a /\
               rh_graded_deg_rel a s d e ==> g d = g e)
        ==> rh_view_has (rh_graded_degree_view a) s (\c. g (rh_graded_decode a c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_view_has] THEN
  MAP_EVERY X_GEN_TAC [`z1:idx`; `z2:idx`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_VIEW_REL_IN) THEN
  MP_TAC(ISPECL [`a:(B)rh_graded`; `s:real^2`; `ARB:(idx->num)#(idx->num)`;
                 `ARB:(idx->num)#(idx->num)`] RH_GRADED_DEGREE_VIEW_REL) THEN
  ASM_SMT_TAC[IN_IMAGE; RH_GRADED_DEGREE_VIEW_REL; rh_graded_decode; rh_graded_code;
    rh_graded_degrees; RH_GRADED_DEG_CODE]);;

let RH_TAG_TAP_MUL_POW_ZERO = prove
 (`!(k:B ring) (G:(V->num)->B) z j m.
        ring_powerseries k G /\ ring_powerseries k z /\ z monomial_1 = ring_0 k /\
        FINITE (monomial_vars m) /\ monomial_deg m < j
        ==> poly_mul k G (poly_pow k z j) m = ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[RH_BOSE_MV_SUBST_MUL_DIVIDES; RH_POWSER_ORDER_POW; RING_MUL_RZERO;
    ring_powerseries]);;

let RH_TAG_TAP_POLY_MUL_LOCAL = prove
 (`!(r:A ring) p q1 q2 (m:V->num).
        (!m1 m2. monomial_mul m1 m2 = m ==> q1 m2 = q2 m2)
        ==> poly_mul r p q1 m = poly_mul r p q2 m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM]);;

let RH_TAG_TAP_MUL_SUBST_COEFF = prove
 (`!(k:B ring) (G:(idx->num)->B) z (f:(1->num)->B) m.
        G IN ring_carrier (powser_ring k (:idx)) /\
        z IN ring_carrier (powser_ring k (:idx)) /\ z monomial_1 = ring_0 k /\
        (!j. coeff j f IN ring_carrier k) /\ FINITE (monomial_vars m)
        ==> FINITE {j | ~(ring_mul k (poly_mul k G (poly_pow k z j) m) (coeff j f) =
                          ring_0 k)} /\
            poly_mul k G (rh_powser_subst k z f) m =
            ring_sum k (:num)
              (\j. ring_mul k (poly_mul k G (poly_pow k z j) m) (coeff j f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries (k:B ring) (G:(idx->num)->B) /\
                ring_powerseries k (z:(idx->num)->B)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(G:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))` THEN
    UNDISCH_TAC `(z:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `D = monomial_deg (m:idx->num)` THEN
  SUBGOAL_THEN
   `!j. ~(j < 1 + D)
        ==> ring_mul (k:B ring) (poly_mul k (G:(idx->num)->B) (poly_pow k z j) m)
                     (coeff j (f:(1->num)->B)) = ring_0 k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TAG_TAP_MUL_POW_ZERO; RING_MUL_LZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < 1 + D}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`;
                 `\j. ring_mul (k:B ring) (poly_mul k (G:(idx->num)->B) (poly_pow k z j) m)
                        (coeff j (f:(1->num)->B))`;
                 `{j:num | j < 1 + D}`; `(:num)`] RING_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC
   `TR = ring_sum (powser_ring (k:B ring) (:idx)) {a | a < 1 + D}
           (\a. ring_mul (powser_ring k (:idx)) (poly_const k (coeff a (f:(1->num)->B)))
                  (ring_pow (powser_ring k (:idx)) (z:(idx->num)->B) a))` THEN
  SUBGOAL_THEN
   `poly_mul (k:B ring) (G:(idx->num)->B) (rh_powser_subst k z (f:(1->num)->B)) m =
    poly_mul k G TR m`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_TAG_TAP_POLY_MUL_LOCAL THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `z:(idx->num)->B`; `f:(1->num)->B`; `1`; `D:num`;
                   `m2:idx->num`] RH_POWSER_SUBST_TRUNC) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_POW_1; RING_0; RH_BOSE_MV_SUBST_MUL_DIVIDES]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "TR" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_POWSER_RING_SUM_COEFF o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[RING_MUL; POWSER_CONST; RING_POW];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[POWSER_RING_CLAUSES; POWSER_MUL_CONST; RING_POWERSERIES_POW];
    ALL_TAC] THEN
  EXPAND_TAC "TR" THEN
  SUBGOAL_THEN
   `poly_mul (k:B ring) (G:(idx->num)->B) =
    ring_mul (powser_ring k (:idx)) G`
  SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rator o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[RING_MUL; POWSER_CONST; RING_POW];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_POWSER_RING_SUM_COEFF o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[RING_MUL; POWSER_CONST; RING_POW];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`powser_ring (k:B ring) (:idx)`; `G:(idx->num)->B`;
                 `poly_const (k:B ring) (coeff a (f:(1->num)->B)):(idx->num)->B`;
                 `ring_pow (powser_ring (k:B ring) (:idx)) (z:(idx->num)->B) a`]
    (CONJUNCT1(CONJUNCT2 RH_TAG_SEPARATE_RING_LEMMA))) THEN
  ASM_SIMP_TAC[POWSER_CONST; RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT2 POWSER_RING_CLAUSES] THEN
  SUBGOAL_THEN `ring_powerseries (k:B ring) (poly_mul k (G:(idx->num)->B)
                  (poly_pow k (z:(idx->num)->B) a))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POWERSERIES_MUL THEN ASM_SIMP_TAC[RING_POWERSERIES_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST] THEN
  ASM_SMT_TAC[RING_MUL_SYM; poly_mul; RING_SUM]);;

let RH_TAG_TAP_CONTRACTION = prove
 (`!(k:B ring) v P (TT:(B)rh_bose) a z (f:(1->num)->B) t w w'.
        rh_plane_price k v P /\ rh_graded_laws k v P /\
        rh_bose k TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        z IN ring_carrier (rh_bose_signals k TT) /\
        (!l. l IN rh_bose_l TT ==> z l monomial_1 = ring_0 k) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        (!j. coeff j f IN ring_carrier k) /\
        (!l. l IN rh_bose_l TT
             ==> w' l = poly_mul k (w l) (rh_powser_subst k (z l) f)) /\
        (!j. ~(coeff j f = ring_0 k)
             ==> log (v (coeff j f)) <= (&j * rh_pair_b a) / t)
        ==> lib_ereal_le (rh_graded_pressure k (rh_bose_graded k TT t w') P)
                         (rh_graded_pressure k
                            (rh_bose_graded k (rh_bose_add_tap TT a z) t w) P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(B)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_label (rh_bose_add_tap (TT:(B)rh_bose) a z) = rh_bose_label TT /\
    rh_bose_l (rh_bose_add_tap TT a z) = rh_bose_l TT /\
    rh_bose_x (rh_bose_add_tap TT a z) = rh_bose_x TT /\
    rh_bose_row (rh_bose_add_tap TT a z) = rh_bose_row TT /\
    rh_bose_i (rh_bose_add_tap TT a z) = ixsum (rh_bose_i TT) {ixunit} /\
    (!i. i IN rh_bose_i TT
         ==> rh_bose_loc (rh_bose_add_tap TT a z) (ixinl i) = rh_bose_loc TT i) /\
    rh_bose_loc (rh_bose_add_tap TT a z) (ixinr ixunit) = a`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[rh_bose_add_tap; rh_bose_add_taps; rh_bose_label; rh_bose_l; rh_bose_x; rh_bose_row;
      rh_bose_i; rh_bose_loc; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; IN_SING; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:A`; `:num`,`:B`] RH_GRADED_LAWS_CONTRACT) THEN
  MAP_EVERY EXISTS_TAC
   [`v:B->real`; `rh_graded_split_tap`; `rh_graded_split_tap_symm (rh_bose_i (TT:(B)rh_bose))`;
    `\d:(idx->num)#(idx->num). coeff (SND d (ixinr ixunit)) (f:(1->num)->B)`] THEN
  ASM_SIMP_TAC[RH_BOSE_GRADED; RH_BOSE_ADD_TAP] THEN
  REWRITE_TAC[rh_bose_graded; rh_graded_l; rh_graded_label; rh_graded_degrees;
              rh_graded_x; rh_graded_i; rh_graded_score; rh_graded_coeff] THEN
  ASM_REWRITE_TAC[GSYM rh_bose_l] THEN
  MP_TAC(ISPECL [`rh_bose_x (TT:(B)rh_bose)`; `rh_bose_i (TT:(B)rh_bose)`]
    RH_GRADED_SPLIT_TAP) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!e j. SND (rh_graded_split_tap_symm (rh_bose_i (TT:(B)rh_bose)) (e,j)) (ixinr ixunit) = j`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_graded_split_tap_symm; RH_BOSE_SUM_ELIM_IXCASE; IN_SING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RH_VIEW_LE_REFL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
    EXISTS_TAC `rh_pair_site (a:real^(2,1)finite_sum)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RH_TAG_TAP_GRADED_HAS THEN
    ASM_SMT_TAC[rh_graded_x; rh_graded_i; TR_BASIC_FINITE_IXSUM; FINITE_SING; rh_graded_deg_rel;
      rh_graded_tap; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_graded_deg_rel; rh_graded_x; rh_graded_row; rh_graded_i; rh_graded_tap;
     RH_GRADED_SPLIT_TAP_ROW; RH_GRADED_SPLIT_TAP_TAP; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[rh_graded_split_tap_symm; RH_BOSE_POWERS_ADD_TAP; rh_bose_signals] THEN
    SUBGOAL_THEN
     `rh_bose_powers (k:B ring) (TT:(B)rh_bose) (SND (e:(idx->num)#(idx->num))) IN
        ring_carrier (rh_signal_ring k (rh_bose_l TT) (rh_bose_x TT)) /\
      (z:idx->(idx->num)->B) IN ring_carrier (rh_signal_ring k (rh_bose_l TT) (rh_bose_x TT))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM rh_bose_signals; RH_BOSE_POWERS_IN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_TAG_TAP_SIGNAL_MUL_POW; RING_POW] THEN
    SUBGOAL_THEN
     `(w:idx->(idx->num)->B) l IN ring_carrier (powser_ring (k:B ring) (:idx)) /\
      rh_bose_powers k (TT:(B)rh_bose) (SND (e:(idx->num)#(idx->num))) l IN
        ring_carrier (powser_ring k (:idx)) /\
      (z:idx->(idx->num)->B) l IN ring_carrier (powser_ring k (:idx))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_TAG_TAP_WEIGHT_POWSER; rh_bose_weights; RH_TAG_TAP_SIGNAL_POWSER];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:idx->(idx->num)->B) l monomial_1 = ring_0 (k:B ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `W0 = (w:idx->(idx->num)->B) l` THEN
    ABBREV_TAC `P0 = rh_bose_powers (k:B ring) (TT:(B)rh_bose)
                       (SND (e:(idx->num)#(idx->num))) l` THEN
    ABBREV_TAC `Z0 = (z:idx->(idx->num)->B) l` THEN
    SUBGOAL_THEN
     `!i. poly_mul (k:B ring) (W0:(idx->num)->B)
            (poly_mul k (P0:(idx->num)->B) (poly_pow k (Z0:(idx->num)->B) i)) =
          poly_mul k (poly_mul k W0 P0) (poly_pow k Z0 i)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC POLY_MUL_ASSOC THEN
      UNDISCH_TAC `(W0:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))` THEN
      UNDISCH_TAC `(P0:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))` THEN
      UNDISCH_TAC `(Z0:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))` THEN
      SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; RING_POWERSERIES_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_mul (k:B ring) (poly_mul k (W0:(idx->num)->B)
         (rh_powser_subst k (Z0:(idx->num)->B) (f:(1->num)->B))) (P0:(idx->num)->B) =
      poly_mul k (poly_mul k W0 P0) (rh_powser_subst k Z0 f)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_TAG_VALID_MUL_RIGHT_COMM; POWSER_RING_CLAUSES; RH_LOCAL_DATA_SUBST_IN];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_TAG_TAP_MUL_SUBST_COEFF THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `poly_mul (k:B ring) (W0:(idx->num)->B) P0 =
        ring_mul (powser_ring k (:idx)) W0 P0`
      SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ASM_SIMP_TAC[RING_MUL]];
      UNDISCH_TAC `(e:(idx->num)#(idx->num)) IN
                   rh_graded_degs (rh_bose_x (TT:(B)rh_bose)) (rh_bose_i TT)` THEN
      REWRITE_TAC[rh_graded_degs; IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `rh_bose_x (TT:(B)rh_bose)` THEN
      ASM_REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_SCORE_ADD_TAP]);;
let RH_TAG_TAP_INSERT_LE = prove
 (`!(r:A ring) (k:B ring) p D TT
    (pr:pricing) t n w z a.
        field k /\ ring_char k = 0 /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        rh_pricing r k pr /\ &0 < t /\
        (!x. x IN ring_carrier r ==> rh_pricing_map pr x = rh_local_data_phi D x) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        z IN ring_carrier (rh_bose_signals r TT) /\ rh_bose_taps r TT z a /\
        rh_signal_vanishes r (rh_bose_l TT) z /\
        (!j. ~(coeff j (rh_local_data_exp k D n) = ring_0 k)
             ==> log (rh_pricing_v pr (coeff j (rh_local_data_exp k D n))) <=
                 (&j * rh_pair_b a) / t)
        ==> lib_ereal_le
              (rh_bose_press k TT pr t
                 (ring_mul (rh_bose_weights k TT) w
                    (rh_local_data_phase k (rh_bose_l TT) D n z)))
              (rh_bose_press k TT pr t w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr) /\
                rh_plane_price k (rh_pricing_v pr) (rh_pricing_price pr)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_TAG_TAP_LAW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`; `TT:(A)rh_bose`; `{ixunit}`;
                 `\j:idx. (a:real^(2,1)finite_sum)`; `\j:idx. (z:idx->(idx->num)->A)`;
                 `w:idx->(idx->num)->B`] RH_BOSE_LAW_AT_PRESS_ADD_TAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_SING]; ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_bose_add_tap] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rh_bose_press; RH_BOSE_MAP_ADD_TAP] THEN
  MATCH_MP_TAC RH_TAG_TAP_CONTRACTION THEN
  MAP_EVERY EXISTS_TAC [`rh_pricing_v (pr:pricing)`;
    `rh_local_data_exp (k:B ring) (D:(A,B)rh_local_data) n`] THEN
  ASM_REWRITE_TAC[RH_TAG_TAP_MAP_FIELDS; rh_bose_signals; rh_bose_weights] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_signals; rh_bose_weights]) THEN
  SUBGOAL_THEN
   `rh_signal_map (rh_bose_l (TT:(A)rh_bose)) (rh_pricing_map pr) z =
    rh_signal_map (rh_bose_l TT) (rh_local_data_phi (D:(A,B)rh_local_data))
      (z:idx->(idx->num)->A)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_TAG_TAP_SIGNAL_MAP_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_local_data_phi D)` ASSUME_TAC
  THENL [ASM_SMT_TAC[rh_local_data_valid]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_MAP];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_MAP];
    X_GEN_TAC `l:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[RH_SIGNAL_MAP_APPLY; o_THM] THEN
    ASM_SMT_TAC[rh_signal_vanishes; RING_HOMOMORPHISM_0];
    ASM_REWRITE_TAC[];
    GEN_TAC THEN ASM_SIMP_TAC[RH_TAG_TAP_EXP_COEFF_IN];
    ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; RESTRICTION; rh_local_data_phase]]);;
let RH_TAG_TAP_INSERTION = prove
 (`!(r:A ring) (k:B ring) p D TT w z a n.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        rh_local_data_balanced r k p D TT w /\
        z IN ring_carrier (rh_bose_signals r TT) /\ rh_bose_taps r TT z a /\
        rh_signal_vanishes r (rh_bose_l TT) z /\
        &n * rh_local_data_beta p D <= rh_pair_b a
        ==> rh_local_data_balanced r k p D TT
              (ring_mul (rh_bose_weights k TT) w
                 (rh_local_data_phase k (rh_bose_l TT) D n z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_local_data_balanced] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_LOCAL_DATA_REL_MONO) o
    GEN_REWRITE_RULE I [rh_local_data_balanced]) THEN
  SUBGOAL_THEN
   `rh_local_data_s (D:(A,B)rh_local_data) IN ring_carrier k /\
    ~(rh_local_data_s D = ring_0 k) /\ &0 < rh_local_data_beta p D /\
    rh_local_data_pi D IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_local_data_valid; RH_LOCAL_DATA_S_NE_ZERO; RH_LOCAL_DATA_BETA_POS];
    ALL_TAC] THEN
  CONJ_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rh_local_data_admissible]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_LOCAL_DATA_ADMISSIBLE_ABS) THEN
  BETA_TAC THENL
   [MATCH_MP_TAC RH_TAG_TAP_INSERT_LE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `p:num`; `a:real^(2,1)finite_sum`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RH_LOCAL_DATA_COEFF_EXP] THEN
    SUBGOAL_THEN
     `rh_local_data_coeff (k:B ring) (D:(A,B)rh_local_data) j IN ring_carrier k /\
      ~(rh_local_data_coeff k D j = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[rh_local_data_coeff; RING_DIV; RING_POW; RING_OF_NUM;
       RH_LOCAL_DATA_COEFF_NE_ZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW; ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL] THEN
    SUBGOAL_THEN
     `&0 < rh_pricing_v (P:pricing)
             (rh_local_data_coeff (k:B ring) (D:(A,B)rh_local_data) j) /\
      &0 < rh_pricing_v P (rh_local_data_s D)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_POS_LT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_POW_LT; LOG_POW; RH_LOCAL_DATA_ADMISSIBLE_HOT_S] THEN
    MATCH_MP_TAC(REAL_ARITH
     `x <= &0 /\ y <= z ==> x + y <= z`) THEN
    ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_LE_RMUL;
      REAL_LE_INV_EQ; LOG_1; LOG_MONO_LE_IMP; RH_LOCAL_DATA_ADMISSIBLE_COEFF_LE_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`; `TT:(A)rh_bose`;
                 `H:pricing`; `t:real`; `n:num`;
                 `ring_mul (rh_bose_weights (k:B ring) (TT:(A)rh_bose)) (w:idx->(idx->num)->B)
                    (rh_local_data_phase k (rh_bose_l TT) (D:(A,B)rh_local_data) n
                       (z:idx->(idx->num)->A))`;
                 `ring_neg (rh_bose_signals (r:A ring) (TT:(A)rh_bose)) (z:idx->(idx->num)->A)`;
                 `a:real^(2,1)finite_sum`] RH_TAG_TAP_INSERT_LE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; rh_bose_weights; RH_LOCAL_DATA_PHASE_IN; rh_bose_signals; RING_NEG;
     RH_BOSE_TAPS_NEG; RH_SIGNAL_VANISHES_NEG; RH_TAG_TAP_EXP_COEFF_IN; rh_triv_av; LOG_1;
     REAL_LE_DIV; REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_bose_weights; rh_bose_signals; RH_LOCAL_DATA_PHASE_IN; RING_MUL_ASSOC;
    RH_LOCAL_DATA_PHASE_MUL_NEG; RING_MUL_RID; RING_NEG]);;
let RH_LOCAL_DATA_TAG_VALID_TAP = prove
 (`!(r:A ring) (k:B ring) p D TT x a n.
        field k /\ ring_char k = 0 /\ prime p /\
        rh_local_data_valid r k p D /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\ rh_bose_taps r TT x a
        ==> rh_local_data_tag_valid r k p D TT n x (rh_pair_pl a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_local_data_tag_valid] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `y:idx->(idx->num)->A` THEN STRIP_TAC THEN
  X_GEN_TAC `w:idx->(idx->num)->B` THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC o
    MATCH_MP RH_LOCAL_DATA_TEST_OF_PAIR) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TAG_VALID_EMBEDS_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TAG_VALID_EMBEDS_L) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_local_data_test]) THEN
  MATCH_MP_TAC RH_TAG_TAP_INSERTION THEN
  EXISTS_TAC `rh_pair_mk (rh_pair_site a) (rh_pair_b a + b)` THEN
  ASM_SMT_TAC[RH_PAIR_MK_PROJ; RH_LOCAL_DATA_GOOD_BALANCED; RING_MUL;
    RING_HOMOMORPHISM_IN_CARRIER; RH_BOSE_TAPS_MUL_RULE; RH_BOSE_EMBEDS_TAPS;
    rh_bose_signals; RH_SIGNAL_VANISHES_MUL_LEFT]);;
