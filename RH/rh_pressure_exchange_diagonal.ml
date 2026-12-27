(* ========================================================================= *)
(* Lossless diagonal maps. If the diagonal factors are invertible and the    *)
(* scores exact, the diagonal law gives equality of pressures                *)
(* (RH_GRADED_LAWS_DIAGONAL_EQ).                                             *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_law.ml).                                  *)
(*  - The laws of the pressure for the plane price are the hypothesis        *)
(*    rh_graded_laws k v P, with the typing rh_plane_price k v P.            *)
(*  - The map r is an additive bijection from the degree set of b to that    *)
(*    of a; the diagonal factors u d are not ring_0 k on the degrees of a;   *)
(*    the degree relations of b and a correspond under r                     *)
(*    (rh_graded_deg_rel); the centers of the label views are equal (an      *)
(*    equality of views); the arrays have the same label set.                *)
(*  - The logarithm of the absolute value of a factor is log (v (u (r e))).  *)
(*  - The proof applies the diagonal law of the hypothesis                   *)
(*    rh_graded_laws k v P (RH_BOSE_MONO_DIAGONAL_FIELD,                     *)
(*    RH/rh_pressure_sector_law.ml), in both directions.                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_law.ml";;
needs "Tensor/rh_price_view_pure.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_LAWS_DEG_ADD_IN = prove
 (`!(a:(A)rh_graded) d e.
        d IN rh_graded_degrees a /\ e IN rh_graded_degrees a
        ==> rh_graded_deg_add d e IN rh_graded_degrees a`,
  SIMP_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM; rh_graded_deg_add;
    rh_graded_prod_op; rh_graded_fun_op; ADD_CLAUSES]);;

let RH_GRADED_LAWS_DIAGONAL_EQ = prove
 (`!(k:A ring) v P a b r u.
        rh_plane_price k v P /\ rh_graded_laws k v P /\
        rh_graded k a /\ rh_graded k b /\ rh_graded_l b = rh_graded_l a /\
        BIJ r (rh_graded_degrees b) (rh_graded_degrees a) /\
        (!d e. d IN rh_graded_degrees b /\ e IN rh_graded_degrees b
               ==> r (rh_graded_deg_add d e) = rh_graded_deg_add (r d) (r e)) /\
        (!d. d IN rh_graded_degrees a ==> ~(u d = ring_0 k)) /\
        rh_view_pure k (rh_graded_degree_view a) (\c. u (rh_graded_decode a c)) /\
        (!s d e. d IN rh_graded_degrees b /\ e IN rh_graded_degrees b
                 ==> (rh_graded_deg_rel b s d e <=>
                      rh_graded_deg_rel a s (r d) (r e))) /\
        rh_view_center (rh_graded_label b) = rh_view_center (rh_graded_label a) /\
        (!l e. l IN rh_graded_l b /\ e IN rh_graded_degrees b
               ==> rh_graded_coeff b l e =
                   ring_mul k (rh_graded_coeff a l (r e)) (u (r e))) /\
        (!e. e IN rh_graded_degrees b
             ==> rh_graded_score b e + log (v (u (r e))) =
                 rh_graded_score a (r e))
        ==> rh_graded_pressure k b P = rh_graded_pressure k a P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "coeff")) (LABEL_TAC "score")) THEN
  SUBGOAL_THEN `field (k:A ring) /\ absolute_value k v` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_plane_price; rh_price; rh_flex_price; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (rh_graded_x (a:(A)rh_graded)) /\ FINITE (rh_graded_i a) /\
    FINITE (rh_graded_x (b:(A)rh_graded)) /\ FINITE (rh_graded_i b)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_graded]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN rh_graded_degrees (a:(A)rh_graded)
        ==> (u:(idx->num)#(idx->num)->A) d IN ring_carrier k`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:(idx->num)#(idx->num)` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `rh_graded_code (a:(A)rh_graded) d` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_VIEW_PURE_IN_CARRIER_LEMMA)) THEN
    ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL; FUN_IN_IMAGE; RH_GRADED_PRES_DECODE_CODE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LIB_EREAL_LE_ANTISYM] THEN
  GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV) [GSYM(CONJUNCT2(SPEC_ALL LIB_EREAL_ADD_LID))] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_MONO_DIAGONAL_FIELD; RH_VIEW_LE_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  REWRITE_TAC[INJ; SURJ; SURJECTIVE_ON_RIGHT_INVERSE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `rinv:(idx->num)#(idx->num)->(idx->num)#(idx->num)`))) THEN
  SUBGOAL_THEN
   `!d e. d IN rh_graded_degrees (a:(A)rh_graded) /\ e IN rh_graded_degrees a
          ==> rinv (rh_graded_deg_add d e) IN rh_graded_degrees (b:(A)rh_graded) /\
              rinv (rh_graded_deg_add d e) = rh_graded_deg_add (rinv d) (rinv e)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_LAWS_DEG_ADD_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l e. l IN rh_graded_l (a:(A)rh_graded) /\ e IN rh_graded_degrees a
          ==> rh_graded_coeff a l e IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_MESON_TAC[rh_graded; rh_graded_degrees]; ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RH_BOSE_MONO_DIAGONAL_FIELD) THEN
  MAP_EVERY EXISTS_TAC
   [`rinv:(idx->num)#(idx->num)->(idx->num)#(idx->num)`;
    `\e. ring_inv (k:A ring) (u ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e))`] THEN
  ASM_SIMP_TAC[RH_VIEW_LE_REFL; REAL_ADD_RID; GSYM RING_MUL_ASSOC; RING_INV;
               FIELD_MUL_RINV; RING_MUL_RID] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC RH_VIEW_PURE_HOM THEN EXISTS_TAC `k:A ring` THEN
    REWRITE_TAC[RING_INV; RING_INV_1; RING_INV_MUL] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`rh_graded_degree_view (b:(A)rh_graded)`;
      `\c. rh_graded_code (a:(A)rh_graded) (r (rh_graded_decode (b:(A)rh_graded) c))`] o
     MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_VIEW_PURE_PULL)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP] THEN
      MAP_EVERY X_GEN_TAC [`s:real^2`; `y:idx`; `y':idx`] THEN
      DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(MATCH_MP RH_VIEW_REL_IN th)) THEN
      ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL; IN_IMAGE] THEN
      ASM_SMT_TAC[RH_GRADED_DEGREE_VIEW_REL; RH_GRADED_PRES_DECODE_CODE];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_VIEW_PURE_CONGR) th)) THEN
    ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL; FORALL_IN_IMAGE; RH_GRADED_PRES_DECODE_CODE];
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; ABSOLUTE_VALUE_INV; LOG_INV]]);;
