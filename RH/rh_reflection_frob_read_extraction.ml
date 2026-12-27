(* ========================================================================= *)
(* Extracting a basis label via a tap (for the Frobenius read extraction of  *)
(* the ERH paper). Over a finite coefficient field, copying a label signal   *)
(* z to a site v costs, in Bose pressure, at most a tap of the constant      *)
(* signal z at v with intercept -A, plus A times the size of the field over  *)
(* the scale t (finite interpolation by a Vandermonde inverse, through a     *)
(* sector kernel): RH_BOSE_PRESS_COPY_LE_TAP.                                *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_defs.ml, RH/rh_pressure_bose_press.ml,      *)
(* RH/rh_pressure_bose_pricing.ml, RH/rh_pressure_sector_law.ml).            *)
(* - The finite coefficient field is a ring k:A ring with field k and        *)
(*   FINITE (ring_carrier k); the pricing field is kk:B ring; the system is  *)
(*   TT:(A)rh_bose with rh_bose k TT and FINITE label and row sets; the      *)
(*   pricing is a triple pr with rh_pricing k kk pr; the weight w is an      *)
(*   element of rh_bose_weights kk TT; z is z:idx->A with values in the      *)
(*   carrier on the labels; the intercept A is Am.                           *)
(* - The system with the copy is rh_bose_set_label of TT to the sup          *)
(*   (rh_view_sup) of rh_bose_label TT and rh_view_copy (label set) v z;     *)
(*   the system with the tap is rh_bose_add_tap of the pair                  *)
(*   rh_pair_mk v (--Am) and the signal rh_signal_c k (label set) z; the     *)
(*   pressure is rh_bose_press kk TT pr t w. Pressures are extended reals    *)
(*   (Tensor/lib_ereal.ml): <= and + are lib_ereal_le and lib_ereal_add, and *)
(*   the real term is lib_ereal of Am times &(CARD (ring_carrier k)), over   *)
(*   t.                                                                      *)
(* - The graded law is not a hypothesis: the proof cites the theorem         *)
(*   RH_GRADED_LAW (RH/rh_pressure_sector_proof.ml) at the type of the       *)
(*   pricing field. The lemmas RH_REFLECTION_FROB_READ_EXTRACTION_... are    *)
(*   internal to the proof.                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_press.ml";;
needs "RH/rh_pressure_sector_law.ml";;
needs "Tensor/rh_price_view_pure.ml";;
needs "RH/rh_pressure_bose_split.ml";;
needs "RH/rh_pressure_sector_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_REFLECTION_FROB_READ_EXTRACTION_FERMAT = prove
 (`!k:A ring y.
        field k /\ FINITE (ring_carrier k) /\ y IN ring_carrier k /\
        ~(y = ring_0 k)
        ==> ring_pow k y (CARD (ring_carrier k) - 1) = ring_1 k`,
  ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_POW_CARD; FIELD_IMP_INTEGRAL_DOMAIN;
    ring_pow; INTEGRAL_DOMAIN_MUL_LCANCEL; RING_POW; RING_1; RING_MUL_RID]);;

let RH_REFLECTION_FROB_READ_EXTRACTION_VANDER = prove
 (`!k:A ring.
        field k /\ FINITE (ring_carrier k)
        ==> ?L. (!j n. j IN ring_carrier k ==> L j n IN ring_carrier k) /\
                (!j n. ~(L j n = ring_0 k) ==> n < CARD (ring_carrier k)) /\
                (!j x. j IN ring_carrier k /\ x IN ring_carrier k
                       ==> ring_sum k {n | n < CARD (ring_carrier k)}
                             (\n. ring_mul k (L j n) (ring_pow k x n)) =
                           if x = j then ring_1 k else ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_FIELD_CARD_GE_2 o
    CONJ (ASSUME `field (k:A ring)`)) THEN
  ABBREV_TAC `q = CARD (ring_carrier (k:A ring))` THEN
  EXISTS_TAC
   `\j n. if n < q
          then ring_sub k (if n = 0 then ring_1 k else ring_0 k)
                 (ring_mul k (ring_of_num k (binom(q - 1,n)))
                    (ring_pow k (ring_neg k j) (q - 1 - n)))
          else ring_0 (k:A ring)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN RING_CARRIER_TAC;
    MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `{n | n < q} = 0..(q - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[NUMSEG_LT] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (0..(q - 1))
      (\n. ring_sub k (if n = 0 then ring_1 k else ring_0 k)
             (ring_mul k (ring_of_num k (binom(q - 1,n)))
                (ring_mul k (ring_pow k x n)
                   (ring_pow k (ring_neg k j) (q - 1 - n)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(n:num) < q` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_POW_0] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN
    REWRITE_TAC[TAUT `a ==> b <=> ~a \/ b`] THEN
    RING_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    TRY COND_CASES_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `q - 1`; `x:A`; `ring_neg k (j:A)`]
    RING_BINOMIAL_THEOREM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[ring_sub; RING_POW_ZERO; RING_SUB_RZERO; RING_1;
    RH_REFLECTION_FROB_READ_EXTRACTION_FERMAT; RING_SUB; RING_SUB_EQ_0]);;

let RH_REFLECTION_FROB_READ_EXTRACTION_POWSER_MUL =
  CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 POWSER_RING))));;

let RH_REFLECTION_FROB_READ_EXTRACTION_COEFF = prove
 (`!(kk:B ring) (TT:(B)rh_bose) pa (c:idx->B) t (w:idx->(idx->num)->B) l e n.
        field kk /\ rh_bose kk TT /\
        w IN ring_carrier (rh_bose_weights kk TT) /\
        (!l. l IN rh_bose_l TT ==> c l IN ring_carrier kk) /\
        l IN rh_bose_l TT /\ e IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT)
        ==> rh_graded_coeff
              (rh_bose_graded kk
                 (rh_bose_add_tap TT pa (rh_signal_c kk (rh_bose_l TT) c)) t w)
              l (rh_graded_split_tap_symm (rh_bose_i TT) (e,n)) =
            ring_mul kk (rh_graded_coeff (rh_bose_graded kk TT t w) l e)
              (ring_pow kk (c l) n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_signal_c kk (rh_bose_l TT) (c:idx->B) IN
    ring_carrier (rh_bose_signals kk (TT:(B)rh_bose))`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM; rh_signal_c] THEN
    ASM_SMT_TAC[RESTRICTION_IN_EXTENSIONAL; IN; RESTRICTION; POLY_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_graded; rh_graded_coeff; rh_graded_split_tap_symm; RH_BOSE_POWERS_ADD_TAP;
    rh_bose_signals; rh_signal_ring; PRODUCT_RING; RING_POW_PRODUCT_RING; RESTRICTION;
    RH_SIGNAL_C_APPLY] THEN
  ABBREV_TAC `Xs = rh_bose_x (TT:(B)rh_bose)` THEN
  ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW (SPEC_ALL RING_HOMOMORPHISM_POLY_CONST));
    POLY_RING] THEN
  ABBREV_TAC `P = rh_bose_powers kk (TT:(B)rh_bose) (SND (e:(idx->num)#(idx->num))) l` THEN
  ABBREV_TAC `y = ring_pow kk ((c:idx->B) l) n` THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier kk` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:idx->(idx->num)->B) l IN ring_carrier (powser_ring kk (Xs:idx->bool)) /\
    (P:(idx->num)->B) IN ring_carrier (powser_ring kk Xs) /\
    poly_const kk (y:B) IN ring_carrier (powser_ring kk Xs)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(w:idx->(idx->num)->B) IN ring_carrier (rh_bose_weights kk (TT:(B)rh_bose))` THEN
      ASM_SIMP_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING; IN_ELIM_THM];
      SUBGOAL_THEN
       `rh_bose_powers kk (TT:(B)rh_bose) (SND (e:(idx->num)#(idx->num))) IN
        ring_carrier (rh_bose_signals kk TT)` MP_TAC THENL
       [REWRITE_TAC[rh_bose_powers; RING_PRODUCT]; ALL_TAC] THEN
      ASM_REWRITE_TAC[rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `l:idx` o CONJUNCT2) THEN ASM_SIMP_TAC[POLY_RING; POWSER_RING;
        IN_ELIM_THM; RING_POLYNOMIAL_IMP_POWERSERIES];
      ASM_REWRITE_TAC[POWSER_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul kk ((w:idx->(idx->num)->B) l) (poly_mul kk P (poly_const kk y)) =
    poly_mul kk (poly_const kk y) (poly_mul kk (w l) P)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_MUL_ASSOC; RH_REFLECTION_FROB_READ_EXTRACTION_POWSER_MUL; RING_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries kk (poly_mul kk ((w:idx->(idx->num)->B) l) P)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `poly_mul kk ((w:idx->(idx->num)->B) l) P IN
      ring_carrier (powser_ring kk (Xs:idx->bool))` MP_TAC THENL
     [ASM_SMT_TAC[RH_REFLECTION_FROB_READ_EXTRACTION_POWSER_MUL; RING_MUL];
      SIMP_TAC[POWSER_RING; IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_SMT_TAC[POWSER_MUL_CONST; RING_MUL_SYM; ring_powerseries]);;

let RH_BOSE_PRESS_COPY_LE_TAP = prove
 (`!(k:A ring) (kk:B ring) (TT:(A)rh_bose)
    (pr:pricing)
    (t:real) (w:idx->(idx->num)->B) (z:idx->A) (v:real^2) (Am:real).
        field k /\ FINITE (ring_carrier k) /\ field kk /\
        rh_bose k TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        rh_pricing k kk pr /\ &0 < t /\
        w IN ring_carrier (rh_bose_weights kk TT) /\
        (!l. l IN rh_bose_l TT ==> z l IN ring_carrier k) /\
        &0 <= Am
        ==> lib_ereal_le
              (rh_bose_press kk
                 (rh_bose_set_label TT
                    (rh_view_sup (rh_bose_label TT)
                       (rh_view_copy (rh_bose_l TT) v z)))
                 pr t w)
              (lib_ereal_add
                 (rh_bose_press kk
                    (rh_bose_add_tap TT (rh_pair_mk v (--Am))
                       (rh_signal_c k (rh_bose_l TT) z))
                    pr t w)
                 (lib_ereal ((Am * &(CARD (ring_carrier k))) / t)))`,
  ((REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_pricing]) THEN
  ABBREV_TAC `h = rh_pricing_map (pr:pricing)` THEN
  ABBREV_TAC `P = rh_pricing_price (pr:pricing)` THEN
  ABBREV_TAC `vv = rh_pricing_v (pr:pricing)` THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier kk` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o funpow 7 CONJUNCT2 o
    REWRITE_RULE[rh_graded_laws] o MATCH_MP RH_GRADED_LAW))
  THEN (MP_TAC(SPEC_ALL RH_REFLECTION_FROB_READ_EXTRACTION_VANDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:A->num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `ring_carrier (k:A ring)`
         TR_TENSOR_SENSOR_TWO_IDX_CODE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `code:A->idx` (X_CHOOSE_THEN `dec:idx->A` ASSUME_TAC)) THEN
  ABBREV_TAC `TU = rh_bose_map (TT:(A)rh_bose) (h:A->B)` THEN
  SUBGOAL_THEN `rh_bose (kk:B ring) TU` ASSUME_TAC THENL
   [EXPAND_TAC "TU" THEN ASM_SIMP_TAC[RH_BOSE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_l (TU:(B)rh_bose) = rh_bose_l (TT:(A)rh_bose) /\
    rh_bose_x TU = rh_bose_x TT /\ rh_bose_i TU = rh_bose_i TT /\
    rh_bose_label TU = rh_bose_label TT /\ rh_bose_row TU = rh_bose_row TT /\
    rh_bose_loc TU = rh_bose_loc TT`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_map; rh_bose_l; rh_bose_x; rh_bose_i; rh_bose_label; rh_bose_row;
     rh_bose_loc];
    ALL_TAC] THEN
  ABBREV_TAC `V = rh_view_sup (rh_bose_label (TT:(A)rh_bose))
                    (rh_view_copy (rh_bose_l TT) (v:real^2) (z:idx->A))` THEN
  SUBGOAL_THEN `rh_view_carrier (V:(real^2)view) = rh_bose_l (TT:(A)rh_bose)`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN
    REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; rh_bose_l; INTER_IDEMPOT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_bose_press] THEN
  SUBGOAL_THEN
   `rh_bose_map (rh_bose_set_label (TT:(A)rh_bose) V) (h:A->B) =
    rh_bose_set_label TU V`
  SUBST1_TAC THENL
   [EXPAND_TAC "TU" THEN
    REWRITE_TAC[rh_bose_map; rh_bose_set_label; rh_bose_l; rh_bose_label;
                rh_bose_x; rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap] THEN
    ASM_SIMP_TAC[rh_bose_l];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RH_BOSE_MAP_ADD_TAP; MATCH_MP RH_SIGNAL_MAP_C (ASSUME `ring_homomorphism (k:A
    ring,kk:B ring) (h:A->B)`)] THEN
  FIRST_X_ASSUM MATCH_MP_TAC)
  THEN (SUBGOAL_THEN
   `rh_signal_c kk (rh_bose_l (TT:(A)rh_bose)) ((h:A->B) o (z:idx->A)) IN
    ring_carrier (rh_bose_signals kk (TU:(B)rh_bose))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM; rh_signal_c] THEN
   ASM_SMT_TAC[RESTRICTION_IN_EXTENSIONAL; IN; RESTRICTION; POLY_CONST; o_THM];
    ALL_TAC] THEN
  ABBREV_TAC `(c':idx->(idx->num)->B) = rh_signal_c kk (rh_bose_l (TT:(A)rh_bose)) ((h:A->B) o (z:idx->A))` THEN
  ABBREV_TAC `pa = rh_pair_mk (v:real^2) (--Am)` THEN
  ABBREV_TAC `a = rh_bose_graded (kk:B ring) (rh_bose_add_tap TU pa c') t w` THEN
  ABBREV_TAC `b = rh_bose_graded (kk:B ring) (rh_bose_set_label TU V) t w` THEN
  SUBGOAL_THEN `rh_graded kk (a:(B)rh_graded) /\ rh_graded kk (b:(B)rh_graded)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_GRADED; RH_BOSE_ADD_TAP; rh_bose_add_tap; rh_bose_add_taps; rh_bose_l;
     rh_bose_label; rh_bose_x; RH_BOSE_SET_LABEL; rh_bose_set_label];
    ALL_TAC])
  THEN (SUBGOAL_THEN
   `rh_graded_label (a:(B)rh_graded) = rh_bose_label (TT:(A)rh_bose) /\
    rh_graded_l a = rh_bose_l TT /\
    rh_graded_x a = rh_bose_x TT /\
    rh_graded_i a = ixsum (rh_bose_i TT) {ixunit} /\
    rh_graded_row a = (\x. rh_pair_site (rh_bose_row TT x)) /\
    (!i. i IN rh_bose_i TT
         ==> rh_graded_tap a (ixinl i) = rh_pair_site (rh_bose_loc TT i)) /\
    rh_graded_tap a (ixinr ixunit) = v /\
    rh_graded_label (b:(B)rh_graded) = V /\
    rh_graded_l b = rh_bose_l TT /\
    rh_graded_x b = rh_bose_x TT /\
    rh_graded_i b = rh_bose_i TT /\
    rh_graded_row b = (\x. rh_pair_site (rh_bose_row TT x)) /\
    rh_graded_tap b = (\i. rh_pair_site (rh_bose_loc TT i))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[rh_bose_graded; rh_graded_label; rh_graded_l; rh_graded_x;
                rh_graded_i; rh_graded_row; rh_graded_tap; rh_bose_add_tap;
                rh_bose_add_taps; rh_bose_set_label; rh_bose_label; rh_bose_x;
                rh_bose_i; rh_bose_row; rh_bose_loc] THEN
    ASM_SMT_TAC[rh_bose_l; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE;
      RH_PAIR_MK_PROJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l d. l IN rh_bose_l (TT:(A)rh_bose) /\ d IN rh_graded_degrees (a:(B)rh_graded)
          ==> rh_graded_coeff a l d IN ring_carrier kk`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded; rh_graded_degrees];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN rh_graded_degrees (a:(B)rh_graded)
        ==> rh_graded_split_tap_symm (rh_bose_i (TT:(A)rh_bose))
              (FST (rh_graded_split_tap d),SND (rh_graded_split_tap d)) = d`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_graded_degrees; RH_GRADED_SPLIT_TAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l e c d. l IN rh_bose_l (TT:(A)rh_bose) /\ d IN rh_graded_degrees (a:(B)rh_graded) /\
              ~(ring_mul kk (rh_graded_coeff a l d)
                  (if FST (rh_graded_split_tap d) = e
                   then (h:A->B) ((L:A->num->A) c (SND (rh_graded_split_tap d)))
                   else ring_0 kk) = ring_0 kk)
              ==> d IN IMAGE (\n. rh_graded_split_tap_symm (rh_bose_i TT) (e,n))
                             {n | n < CARD (ring_carrier (k:A ring))}`
  (LABEL_TAC "nz") THENL
   [ASM_SMT_TAC[IN_IMAGE; RING_MUL_RZERO; RING_HOMOMORPHISM_0];
    ALL_TAC])
  THEN (MAP_EVERY EXISTS_TAC
   [`IMAGE (h:A->B) (ring_carrier k)`;
    `\l:idx. l`;
    `rh_view_center (rh_bose_label (TT:(A)rh_bose))`;
    `v:real^2`;
    `IMAGE (code:A->idx) (ring_carrier k)`;
    `\l:idx. (code:A->idx) ((z:idx->A) l)`;
    `\(l:idx) (d:(idx->num)#(idx->num)) (e:(idx->num)#(idx->num)) (j:idx).
       if FST (rh_graded_split_tap d) = e
       then (h:A->B) ((L:A->num->A) ((dec:idx->A) j) (SND (rh_graded_split_tap d)))
       else ring_0 (kk:B ring)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC))
  THENL
  [((ASM_SIMP_TAC[FORALL_IN_IMAGE]));
   ((REWRITE_TAC[RH_VIEW_REL_CENTER; rh_bose_l]));
   ((REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP] THEN
  SMT_TAC[RH_VIEW_REL_IN; RH_VIEW_REL_CENTER; rh_bose_l]));
   ((REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]));
   ((SUBST1_TAC(SYM(ASSUME `rh_view_sup (rh_bose_label (TT:(A)rh_bose))
                   (rh_view_copy (rh_bose_l TT) (v:real^2) (z:idx->A)) = V`)) THEN
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_CENTER; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(code:A->idx) ((z:idx->A) x) = code (z y)` MP_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `dec:idx->A`) THEN ASM_SIMP_TAC[]));
   (((SUBGOAL_THEN
   `FINITE (rh_graded_x (a:(B)rh_graded)) /\ FINITE (rh_graded_i a) /\
    FINITE (rh_graded_x (b:(B)rh_graded)) /\ FINITE (rh_graded_i b)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_graded]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!d. d IN rh_graded_degrees (a:(B)rh_graded)
         ==> rh_graded_decode a (rh_graded_code a d) = d) /\
    (!d. d IN rh_graded_degrees (b:(B)rh_graded)
         ==> rh_graded_decode b (rh_graded_code b d) = d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_decode; rh_graded_code; rh_graded_degrees; RH_GRADED_DEG_CODE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN IMAGE (rh_graded_code b) (rh_graded_degrees (b:(B)rh_graded))
        ==> rh_graded_code b (rh_graded_decode b c) = c`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s c0 cc. c0 IN rh_view_carrier (rh_graded_degree_view (a:(B)rh_graded)) /\
             cc IN rh_view_carrier (rh_graded_degree_view a) /\
             rh_view_rel (rh_graded_degree_view a) s c0 cc
             ==> rh_view_rel (rh_graded_degree_view (b:(B)rh_graded)) s
                   (rh_graded_code b
                      (FST (rh_graded_split_tap (rh_graded_decode a c0))))
                   (rh_graded_code b
                      (FST (rh_graded_split_tap (rh_graded_decode a cc)))) /\
                 (s = v ==> SND (rh_graded_split_tap (rh_graded_decode a c0)) =
                            SND (rh_graded_split_tap (rh_graded_decode a cc)))`
  (LABEL_TAC "dvp") THENL
   [REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `d:(idx->num)#(idx->num)` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `dd:(idx->num)#(idx->num)` STRIP_ASSUME_TAC) MP_TAC)) THEN
    ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL] THEN
    ASM_SMT_TAC[rh_graded_degrees; RH_GRADED_SPLIT_TAP; RH_GRADED_DEGREE_VIEW_REL;
      rh_graded_deg_rel; RH_GRADED_SPLIT_TAP_ROW; RH_GRADED_SPLIT_TAP_TAP; RH_GRADED_SPLIT_TAP_NEW;
      TR_BASIC_IXINL_IN_IXSUM; IN_SING];
    ALL_TAC])
  THEN (ABBREV_TAC `K9 = subring_generated (kk:B ring) (IMAGE (h:A->B) (ring_carrier k))` THEN
  ABBREV_TAC
   `V9 = rh_view_prod (rh_view_center (rh_bose_label (TT:(A)rh_bose)))
           (rh_view_prod (rh_graded_degree_view (a:(B)rh_graded))
              (rh_view_prod (rh_graded_degree_view (b:(B)rh_graded))
                 (rh_view_atom (v:real^2) (IMAGE (code:A->idx) (ring_carrier k)))))` THEN
  SUBGOAL_THEN
   `!z. z IN rh_view_carrier (V9:(real^2)view)
        ==> ixfst (ixsnd z) IN rh_view_carrier (rh_graded_degree_view (a:(B)rh_graded)) /\
            ixfst (ixsnd (ixsnd z)) IN
              rh_view_carrier (rh_graded_degree_view (b:(B)rh_graded)) /\
            (dec:idx->A) (ixsnd (ixsnd (ixsnd z))) IN ring_carrier k`
  (LABEL_TAC "carr") THENL
   [ASM_SMT_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_ATOM; TR_BASIC_IXPROD_FST_SND; IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s z z'. rh_view_rel (V9:(real^2)view) s z z'
             ==> rh_view_rel (rh_graded_degree_view (a:(B)rh_graded)) s
                   (ixfst (ixsnd z)) (ixfst (ixsnd z')) /\
                 rh_view_rel (rh_graded_degree_view (b:(B)rh_graded)) s
                   (ixfst (ixsnd (ixsnd z))) (ixfst (ixsnd (ixsnd z'))) /\
                 (s = v ==> ixsnd (ixsnd (ixsnd z)) = ixsnd (ixsnd (ixsnd z')))`
  (LABEL_TAC "proj") THENL
   [EXPAND_TAC "V9" THEN ASM_SIMP_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_ATOM];
    ALL_TAC])
  THEN (MATCH_MP_TAC RH_VIEW_PURE_CONGR THEN
  EXISTS_TAC
   `\z. ring_mul (K9:B ring)
          ((\z. if ixfst (ixsnd (ixsnd z)) =
                   rh_graded_code (b:(B)rh_graded)
                     (FST (rh_graded_split_tap
                       (rh_graded_decode (a:(B)rh_graded) (ixfst (ixsnd z)))))
                then ring_1 K9 else ring_0 K9) z)
          ((\z. (h:A->B) ((L:A->num->A) ((dec:idx->A) (ixsnd (ixsnd (ixsnd z))))
                  (SND (rh_graded_split_tap
                     (rh_graded_decode a (ixfst (ixsnd z))))))) z)` THEN
  CONJ_TAC))
  THENL
  [(((MATCH_MP_TAC RH_VIEW_PURE_MUL THEN CONJ_TAC))
  THENL
  [((MATCH_MP_TAC RH_VIEW_PURE_EQ THEN
  EXISTS_TAC `rh_graded_degree_view (b:(B)rh_graded)` THEN
  ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_SEPARATES] THEN
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_VIEW_REL_IN) THEN
  ASM_SIMP_TAC[]));
   ((MATCH_MP_TAC RH_VIEW_HAS_PURE THEN EXISTS_TAC `v:real^2` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_IN];
    ALL_TAC])
  THEN (X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "carr" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  EXPAND_TAC "K9" THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism];
    ASM_SMT_TAC[IN_IMAGE]]))]);
   ((X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "carr" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  ABBREV_TAC `ee = FST (rh_graded_split_tap
                    (rh_graded_decode (a:(B)rh_graded) (ixfst (ixsnd x))))` THEN
  SUBGOAL_THEN
   `ixfst (ixsnd (ixsnd x)) = rh_graded_code (b:(B)rh_graded) ee <=>
    ee = rh_graded_decode b (ixfst (ixsnd (ixsnd x)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_DEGREE_VIEW_REL; RH_GRADED_DECODE_IN; rh_graded_degrees;
      RH_GRADED_SPLIT_TAP];
    ALL_TAC] THEN
  EXPAND_TAC "K9" THEN REWRITE_TAC[SUBRING_GENERATED] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO]))]);
   ((REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\n. rh_graded_split_tap_symm (rh_bose_i (TT:(A)rh_bose)) (e,n))
                    {n | n < CARD (ring_carrier (k:A ring))}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `d:(idx->num)#(idx->num)` THEN STRIP_TAC THEN
  USE_THEN "nz" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`l:idx`; `(dec:idx->A) j`] THEN ASM_REWRITE_TAC[]));
   (((SUBGOAL_THEN
   `!l e. rh_graded_coeff (b:(B)rh_graded) l e =
          rh_graded_coeff (rh_bose_graded kk (TU:(B)rh_bose) t w) l e`
  ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    REWRITE_TAC[rh_bose_graded; rh_graded_coeff; rh_bose_powers; rh_bose_signals; rh_bose_set_label;
      rh_bose_l; rh_bose_i; rh_bose_tap; rh_bose_x; rh_bose_label] THEN
    ASM_SIMP_TAC[rh_bose_l];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN `{l | l IN rh_bose_l (TT:(A)rh_bose) /\ l = l'} = {l'}` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_SING; RING_SUM] THEN
  SUBGOAL_THEN `(z:idx->A) l' IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(code:A->idx) ((z:idx->A) l') = code y <=> z l' = y`
  SUBST1_TAC THENL
   [EQ_TAC THENL [DISCH_THEN(MP_TAC o AP_TERM `dec:idx->A`) THEN ASM_SIMP_TAC[];
                  SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[])
  THEN (SUBGOAL_THEN `e IN rh_graded_degs (rh_bose_x (TT:(A)rh_bose)) (rh_bose_i TT)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(e:(idx->num)#(idx->num)) IN rh_graded_degrees (b:(B)rh_graded)` THEN
    ASM_REWRITE_TAC[rh_graded_degrees];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT2(ISPECL [`rh_bose_x (TT:(A)rh_bose)`; `rh_bose_i (TT:(A)rh_bose)`]
    RH_GRADED_SPLIT_TAP)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!n. rh_graded_split_tap_symm (rh_bose_i (TT:(A)rh_bose)) (e,n) IN
        rh_graded_degrees (a:(B)rh_graded) /\
        rh_graded_split_tap (rh_graded_split_tap_symm (rh_bose_i TT) (e,n)) = (e,n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_degrees];
    ALL_TAC] THEN
  W(fun (asl,w) ->
     let f = rand(rand w) in
     MP_TAC(ISPECL [`kk:B ring`; f;
       `IMAGE (\n. rh_graded_split_tap_symm (rh_bose_i (TT:(A)rh_bose)) (e,n))
              {n | n < CARD (ring_carrier (k:A ring))}`;
       `rh_graded_degrees (a:(B)rh_graded)`] RING_SUM_SUPERSET)))
  THEN (ANTS_TAC))
  THENL
  [((CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    X_GEN_TAC `d:(idx->num)#(idx->num)` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    REMOVE_THEN "nz" (MP_TAC o SPECL
     [`l':idx`; `e:(idx->num)#(idx->num)`; `y:A`; `d:(idx->num)#(idx->num)`]) THEN
    ASM_REWRITE_TAC[]));
   (((DISCH_THEN SUBST1_TAC THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhs o rand) RING_SUM_IMAGE (rand w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[o_DEF])
  THEN (SUBGOAL_THEN `rh_bose_weights (kk:B ring) (TU:(B)rh_bose) = rh_bose_weights kk (TT:(A)rh_bose)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[rh_bose_weights]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. rh_graded_coeff (a:(B)rh_graded) l'
          (rh_graded_split_tap_symm (rh_bose_i (TT:(A)rh_bose)) (e,n)) =
        ring_mul kk (rh_graded_coeff (rh_bose_graded kk (TU:(B)rh_bose) t w) l' e)
          (ring_pow kk ((h:A->B) ((z:idx->A) l')) n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_FROB_READ_EXTRACTION_COEFF; o_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[])
  THEN (SUBGOAL_THEN
   `rh_graded_coeff (rh_bose_graded kk (TU:(B)rh_bose) t w) l' e IN ring_carrier kk`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded];
    ALL_TAC] THEN
  ABBREV_TAC `C = rh_graded_coeff (rh_bose_graded kk (TU:(B)rh_bose) t w) l' e` THEN
  SUBGOAL_THEN
   `!n. ring_mul kk (ring_mul kk C (ring_pow kk ((h:A->B) ((z:idx->A) l')) n))
          (h ((L:A->num->A) y n)) =
        ring_mul kk C (h (ring_mul k (L y n) (ring_pow k (z l') n)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_POW; RING_MUL_ASSOC;
     RING_MUL_SYM];
    ALL_TAC])
  THEN (MP_TAC(ISPECL [`kk:B ring`;
     `\n. (h:A->B) (ring_mul k ((L:A->num->A) y n) (ring_pow k ((z:idx->A) l') n))`;
     `C:B`; `{n | n < CARD (ring_carrier (k:A ring))}`] RING_SUM_LMUL) THEN
  REWRITE_TAC[])
  THEN (ANTS_TAC))
  THENL
  [((ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; RING_POW]));
   ((DISCH_THEN SUBST1_TAC)
  THEN (MP_TAC(ISPECL
    [`\n. ring_mul k ((L:A->num->A) y n) (ring_pow k ((z:idx->A) l') n)`;
     `{n | n < CARD (ring_carrier (k:A ring))}`]
    (MATCH_MP RING_HOMOMORPHISM_SUM
      (ASSUME `ring_homomorphism (k:A ring,kk:B ring) (h:A->B)`))) THEN
  REWRITE_TAC[o_DEF; FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_POW];
    DISCH_THEN(SUBST1_TAC o SYM)])
  THEN (COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0; RING_MUL_RID;
               RING_MUL_RZERO]))])]);
   ((REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REMOVE_THEN "nz" (MP_TAC o SPECL
   [`l:idx`; `e:(idx->num)#(idx->num)`; `(dec:idx->A) j`; `d:(idx->num)#(idx->num)`]) THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `e IN rh_graded_degs (rh_bose_x (TT:(A)rh_bose)) (rh_bose_i TT)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(e:(idx->num)#(idx->num)) IN rh_graded_degrees (b:(B)rh_graded)` THEN
    ASM_REWRITE_TAC[rh_graded_degrees];
    ALL_TAC])
  THEN (SUBGOAL_THEN
   `rh_graded_score (a:(B)rh_graded)
      (rh_graded_split_tap_symm (rh_bose_i (TT:(A)rh_bose)) (e,n)) =
    rh_graded_score (b:(B)rh_graded) e + (&n * --Am) / t`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[rh_bose_graded; rh_graded_score] THEN
    SUBGOAL_THEN
     `rh_bose_score (rh_bose_set_label (TU:(B)rh_bose) V) t = rh_bose_score TU t`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; rh_bose_score; rh_bose_set_label; rh_bose_i;
                  rh_bose_loc; rh_bose_x; rh_bose_row];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_BOSE_SCORE_ADD_TAP; RH_PAIR_MK_PROJ];
    ALL_TAC])
  THEN (SUBGOAL_THEN `&0 <= (Am * (&(CARD (ring_carrier (k:A ring))) - &n)) / t`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_MUL];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]))]);;
