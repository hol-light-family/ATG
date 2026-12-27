(* ========================================================================= *)
(* From obstructions on finite site sets to the planar height bound. The     *)
(* height obstruction of a planar price on all finite site sets gives it on  *)
(* the plane (TR_SCHANUEL_TENSOR_HEIGHT_FENCE_PLANE); a planar obstruction   *)
(* of a price matching a profile gives the height input of the profile       *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_HEIGHT_OF_FENCE).                              *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_height_defect.ml,                     *)
(* Tensor/tr_schanuel_thermal_price_height.ml and                            *)
(* Tensor/tr_schanuel_thermal_price_defs.ml).                                *)
(* - The height obstruction is tr_schanuel_tensor_height_finite_obstruction  *)
(*   on site sets of the plane: TR_SCHANUEL_TENSOR_HEIGHT_FENCE_PLANE        *)
(*   assumes it for every finite nonempty site set s0 of real^2 and the      *)
(*   price H itself (the obstruction on s0 is about the layouts supported in *)
(*   s0) and concludes it for the site set UNIV. The finite site set that    *)
(*   its proof takes is the support of the layout with vec 0 added.          *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_HEIGHT_OF_FENCE: the number field is          *)
(*   subfield_generated complex_ring Kc; the profile is rho with             *)
(*   tr_tensor_flat_profile rho; that the price H matches rho is assumed     *)
(*   for the layouts with a nonempty format and v with values in the         *)
(*   carrier.                                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_defect.ml";;
needs "Tensor/tr_schanuel_thermal_price_height.ml";;
needs "Tensor/tr_tensor_tropical_laws.ml";;
needs "Tensor/tr_schanuel_thermal_price_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_SCHANUEL_TENSOR_HEIGHT_FENCE_PLANE = prove
 (`!(k:A ring) (H:(real^2)layout#(idx->A)->real).
        number_field k /\ tr_schanuel_tensor_price_is_price k H /\
        (!s0. FINITE s0 /\ ~(s0 = {})
              ==> tr_schanuel_tensor_height_finite_obstruction k s0 H)
        ==> tr_schanuel_tensor_height_finite_obstruction k (:real^2) H`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_finite_obstruction; SUBSET_UNIV] THEN
  ASM_SMT_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_FINITE_SUPP;
    tr_schanuel_tensor_height_finite_obstruction]);;

let TR_SCHANUEL_TENSOR_HEIGHT_PLANE_SUBFIELD_LEMMA = prove
 (`!Kc. ring_0 (subfield_generated complex_ring Kc) = Cx(&0) /\
        (!x y. ring_sub (subfield_generated complex_ring Kc) x y = x - y)`,
  REWRITE_TAC[ring_sub; SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES; complex_sub]);;

let TR_SCHANUEL_TENSOR_HEIGHT_PLANE_TPOW_LEMMA = prove
 (`!Kc (L:(real^2)layout) TT n x.
        (!y. y IN tr_tensor_layout_fmt L
             ==> TT y IN ring_carrier (subfield_generated complex_ring Kc)) /\
        x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
        ==> tr_tensor_tpow (subfield_generated complex_ring Kc) TT n x =
            tr_tensor_tpow complex_ring TT n x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_TPOW_APPLY] THEN
  STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:num`,`:K`] (ISPECL [`subfield_generated complex_ring Kc`;
                 `complex_ring`; `I:complex->complex`] RING_HOMOMORPHISM_PRODUCT)) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_THM; I_O_ID; FINITE_NUMSEG_LT;
    IN_ELIM_THM; TR_SCHANUEL_TENSOR_HEIGHT_IXPOW_APP]);;

let TR_SCHANUEL_TENSOR_HEIGHT_PLANE_TWO_RPOW_LEMMA = prove
 (`!y. &2 rpow y = exp(y * log(&2))`,
  REWRITE_TAC[rpow; REAL_ARITH `&0 < &2`]);;

let TR_SCHANUEL_TENSOR_HEIGHT_PLANE_CHEAP_LEMMA = prove
 (`!Kc (H:(real^2)layout#(idx->complex)->real)
    (rho:(real^2)layout->(idx->complex)->real) L TT n E h0 d.
        tr_schanuel_tensor_price_is_price (subfield_generated complex_ring Kc) H /\
        (!(L:(real^2)layout) (v:idx->complex).
            ~(tr_tensor_layout_fmt L = {}) /\
            (!x. x IN tr_tensor_layout_fmt L
                 ==> v x IN ring_carrier (subfield_generated complex_ring Kc))
            ==> rho L v =
                tr_schanuel_tensor_price_price_rho
                  (subfield_generated complex_ring Kc) H
                  (tr_schanuel_tensor_price_raw_obj
                     (subfield_generated complex_ring Kc) (L,v))) /\
        ~(tr_tensor_layout_fmt L = {}) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (subfield_generated complex_ring Kc)) /\
        (!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
             ==> E x IN ring_carrier (subfield_generated complex_ring Kc)) /\
        tr_schanuel_thermal_price_ice rho L TT = h0 * log(&2) /\
        rho (tr_tensor_layout_pow L n)
            (\x. tr_tensor_tpow complex_ring TT n x - E x) <=
        exp(&n * (tr_schanuel_thermal_price_ice rho L TT - d))
        ==> tr_schanuel_tensor_height_at_most
              (subfield_generated complex_ring Kc) H
              (tr_schanuel_tensor_price_raw_obj (subfield_generated complex_ring Kc)
                 (tr_tensor_layout_pow L n,
                  (\x. ring_sub (subfield_generated complex_ring Kc)
                         (tr_tensor_tpow (subfield_generated complex_ring Kc) TT n x)
                         (E x))))
              (&n * (h0 - d / log(&2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "match")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `&0 < log(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(real^2)layout) n)
        ==> ring_sub (subfield_generated complex_ring Kc)
              (tr_tensor_tpow (subfield_generated complex_ring Kc) TT n x) (E x) =
            tr_tensor_tpow complex_ring TT n x - E x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_PLANE_SUBFIELD_LEMMA;
      TR_SCHANUEL_TENSOR_HEIGHT_PLANE_TPOW_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj (subfield_generated complex_ring Kc)
      (tr_tensor_layout_pow (L:(real^2)layout) n,
       (\x. ring_sub (subfield_generated complex_ring Kc)
              (tr_tensor_tpow (subfield_generated complex_ring Kc) TT n x) (E x))) =
    tr_schanuel_tensor_price_raw_obj (subfield_generated complex_ring Kc)
      (tr_tensor_layout_pow L n,(\x. tr_tensor_tpow complex_ring TT n x - E x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_height_at_most] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `rho (tr_tensor_layout_pow (L:(real^2)layout) n)
        (\x. tr_tensor_tpow complex_ring TT n x - E x) <=
    exp(&n * (tr_schanuel_thermal_price_ice rho L TT - d))` THEN
  USE_THEN "match" (MP_TAC o SPECL
   [`tr_tensor_layout_pow (L:(real^2)layout) n`;
    `\x. tr_tensor_tpow complex_ring TT n x - (E:idx->complex) x`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_FLAT_PROFILE_IXPOW_NE;
     TR_TENSOR_LAYOUT_FINITE; RING_SUB; TR_TENSOR_TPOW_APPLY; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_price_rho;
                  TR_SCHANUEL_TENSOR_HEIGHT_PLANE_TWO_RPOW_LEMMA; REAL_EXP_MONO_LE] THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_RMUL_EQ (ASSUME `&0 < log(&2)`))] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_binary "real_le" o concl)) THEN
  MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
  UNDISCH_TAC `&0 < log(&2)` THEN CONV_TAC REAL_FIELD);;

let TR_SCHANUEL_TENSOR_HEIGHT_PLANE_SELECT_LEMMA = prove
 (`!g:complex->complex. (@g'. SOME g = SOME g') = g`,
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_HEIGHT_OF_FENCE = prove
 (`!(Kc:complex->bool) (H:(real^2)layout#(idx->complex)->real)
    (rho:(real^2)layout->(idx->complex)->real).
        number_field (subfield_generated complex_ring Kc) /\
        tr_schanuel_tensor_price_is_price (subfield_generated complex_ring Kc) H /\
        tr_tensor_flat_profile rho /\
        (!(L:(real^2)layout) (v:idx->complex).
            ~(tr_tensor_layout_fmt L = {}) /\
            (!x. x IN tr_tensor_layout_fmt L
                 ==> v x IN ring_carrier (subfield_generated complex_ring Kc))
            ==> rho L v =
                tr_schanuel_tensor_price_price_rho
                  (subfield_generated complex_ring Kc) H
                  (tr_schanuel_tensor_price_raw_obj
                     (subfield_generated complex_ring Kc) (L,v))) /\
        tr_schanuel_tensor_height_finite_obstruction
          (subfield_generated complex_ring Kc) (:real^2) H
        ==> tr_schanuel_thermal_price_height (subfield_generated complex_ring Kc) rho`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "match")
      (LABEL_TAC "fence"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  SUBGOAL_THEN `&0 < log(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_thermal_price_height] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `x1:idx` STRIP_ASSUME_TAC) ASSUME_TAC))) THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ABBREV_TAC `h0 = H (tr_schanuel_tensor_price_raw_obj
                       (subfield_generated complex_ring Kc)
                       (L:(real^2)layout,(TT:idx->complex))):real` THEN
  SUBGOAL_THEN `tr_schanuel_thermal_price_ice rho L TT = h0 * log(&2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_thermal_price_ice; tr_schanuel_tensor_price_price_rho; LIB_RLOG_POS;
     RPOW_POS_LT; LOG_RPOW; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF;
       TR_SCHANUEL_TENSOR_HEIGHT_PLANE_SUBFIELD_LEMMA];
    ALL_TAC] THEN
  USE_THEN "fence" (MP_TAC o SPECL [`L:(real^2)layout`; `TT:idx->complex`] o
    REWRITE_RULE[tr_schanuel_tensor_height_finite_obstruction; SUBSET_UNIV]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw; tr_schanuel_tensor_height_integral_entries;
     TR_SCHANUEL_TENSOR_HEIGHT_PLANE_SUBFIELD_LEMMA];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\t:(complex->complex)option.
        if t = NONE then b / log(&2)
        else (a:(complex->complex)->real) (@g. t = SOME g) / log(&2)`) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated complex_ring Kc`;
      `\t:(complex->complex)option.
          if t = NONE then b / log(&2)
          else (a:(complex->complex)->real) (@g. t = SOME g) / log(&2)`]
     TR_SCHANUEL_TENSOR_HEIGHT_TAX_NEG_IFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM(distinctness "option"); TR_SCHANUEL_TENSOR_HEIGHT_PLANE_SELECT_LEMMA;
      REAL_ARITH `x / l + y / l = (x + y) / l:real`] THEN
    REWRITE_TAC[real_div; SUM_RMUL] THEN ASM_SMT_TAC[real_div; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d / log(&2)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "fail")) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "fail" (MP_TAC o C MATCH_MP (ASSUME `N:num <= n`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "emb")
    (X_CHOOSE_THEN `E0:idx->complex` STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `t:(complex->complex)option` THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `g:complex->complex` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THENL
   [EXISTS_TAC `E0:idx->complex` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_schanuel_tensor_height_local_bound; distinctness "option"] THEN
      X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
      REWRITE_TAC[tr_schanuel_tensor_height_dyadic_bound] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `tr_schanuel_thermal_price_dyadic_norm_bound (subfield_generated complex_ring Kc)
          (tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(real^2)layout) n)) E0
          (exp(&n * b))` THEN
      REWRITE_TAC[tr_schanuel_thermal_price_dyadic_norm_bound] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `dd:num` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`--j:int`; `dd:num`] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_PLANE_TWO_RPOW_LEMMA; REAL_EXP_MONO_LE;
        REAL_LE_RDIV_EQ];
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_PLANE_CHEAP_LEMMA THEN
      EXISTS_TAC `rho:(real^2)layout->(idx->complex)->real` THEN
      ASM_REWRITE_TAC[]];
    USE_THEN "emb" (MP_TAC o C MATCH_MP (ASSUME
      `(g:complex->complex) IN complex_embeddings (subfield_generated complex_ring Kc)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `E1:idx->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `E1:idx->complex` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_schanuel_tensor_height_local_bound; GSYM(distinctness "option");
                  injectivity "option"; TR_SCHANUEL_TENSOR_HEIGHT_PLANE_SELECT_LEMMA] THEN
      X_GEN_TAC `g':complex->complex` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_PLANE_TWO_RPOW_LEMMA] THEN
      SUBGOAL_THEN
       `(&n * ((a:(complex->complex)->real) g / log(&2))) * log(&2) = &n * a g`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < log(&2)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SMT_TAC[tr_schanuel_thermal_price_eu; REAL_LE_POW_2; SQRT_POW_2;
        REAL_POW_LE2; SQRT_POS_LE];
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_PLANE_CHEAP_LEMMA THEN
      EXISTS_TAC `rho:(real^2)layout->(idx->complex)->real` THEN
      ASM_REWRITE_TAC[]]]);;
