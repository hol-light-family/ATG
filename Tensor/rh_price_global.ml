(* ========================================================================= *)
(* The arithmetic price comparison (finite form): one cold price on the      *)
(* algebraic closure of Q with the product formula estimate for all number   *)
(* fields in it and all nonzero placed integral tensors                      *)
(* (RH_COLD_PRICE_EXISTS_PF, by the ultralimit of                            *)
(* Tensor/rh_price_descent.ml). Its input is the arithmetic price input over *)
(* a single number field inside C containing i (from the height input and    *)
(* the thermalization of Tensor/rh_price_envelope_close.ml).                 *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_product_formula.ml and           *)
(* Tensor/rh_price_descent.ml).                                              *)
(* - A cold price H on a field a and its product formula are                 *)
(*   rh_cold_price a H and rh_cold_price_product_formula a H.                *)
(* - The arithmetic price input has no theorem in this file: it is           *)
(*   RH_PRICE_LOCAL_PRODUCT_FORMULA of Tensor/rh_price_envelope_close.ml,    *)
(*   where the height input is cited inside the proof.                       *)
(* - RH_COLD_PRICE_EXISTS_PF is stated for the field algebraic_numbers of    *)
(*   the algebraic numbers inside C (the case used in                        *)
(*   RH/rh_activation_theorem.ml). Subfields of C of algebraic numbers are   *)
(*   covered by RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL (its encoding: the     *)
(*   head of Tensor/rh_price_descent.ml, which has its steps). It stands in  *)
(*   this file because its proof cites RH_PRICE_LOCAL_PRODUCT_FORMULA, the   *)
(*   local input, which is no hypothesis of it.                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/algebraic_numbers.ml";;
needs "Tensor/rh_price_product_formula.ml";;
needs "Tensor/rh_price_descent.ml";;
needs "Tensor/rh_price_height_close.ml";;
needs "Tensor/rh_price_envelope_close.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_GLOBAL_SUBFIELD_QBAR = prove
 (`subfield_generated complex_ring (ring_carrier algebraic_numbers) =
   algebraic_numbers`,
  ASM_SMT_TAC[RINGS_EQ; SUBFIELD_GENERATED; CARRIER_SUBFIELD_GENERATED_SUBFIELD; ALGEBRAIC_NUMBERS;
    ALGEBRAIC_NUMBERS_SUBFIELD_OF; COMPLEX_RING_CLAUSES]);;

let RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL = prove
 (`!Ac:complex->bool.
        Ac SUBSET ring_carrier algebraic_numbers
        ==> ?H:(real^2)layout->(idx->complex)->real option.
              rh_cold_price (subfield_generated complex_ring Ac) H /\
              rh_cold_price_product_formula
                (subfield_generated complex_ring Ac) H`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `rh_price_descent_net` LIB_ULTRAFILTER_EXISTS) THEN
  REWRITE_TAC[RH_PRICE_DESCENT_NET_NONTRIVIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(complex->bool)net` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~trivial_limit (u:(complex->bool)net)` ASSUME_TAC THENL
   [ASM_MESON_TAC[lib_ultrafilter]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?Pf:(complex->bool)->(real^2)layout->(idx->complex)->real option.
      !S. rh_cold_price (rh_price_descent_field S) (Pf S) /\
          rh_cold_price_product_formula_at (rh_price_descent_field S) (Pf S)
            (rh_price_descent_field S) (\x. x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[RH_PRICE_LOCAL_PRODUCT_FORMULA;
     rh_price_descent_field; RH_PRICE_DESCENT_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRICE_DESCENT_MODEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated complex_ring Ac`; `rh_price_descent_field`;
                 `u:(complex->bool)net`; `rh_price_descent_proj`;
                 `Pf:(complex->bool)->(real^2)layout->(idx->complex)->real option`]
         RH_PRICE_MODEL_COLD_LIMIT) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_COMPLEX_RING] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `H:(real^2)layout->(idx->complex)->real option` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_cold_price_product_formula] THEN
  MAP_EVERY X_GEN_TAC [`Kc:complex->bool`; `j:complex->complex`] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_cold_price_product_formula_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `eventually (\S. rh_price_descent_stage S /\
                    IMAGE (j:complex->complex)
                      (ring_carrier (subfield_generated complex_ring Kc)) SUBSET
                    ring_carrier (rh_price_descent_field S)) u`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[lib_tendsto; RH_PRICE_DESCENT_GROWS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!S. absolute_value (rh_price_descent_field S)
          (rh_triv_av (rh_price_descent_field S))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; RH_TRIV_AV; FIELD_IMP_INTEGRAL_DOMAIN;
     NUMBER_FIELD_IMP_FIELD; RH_PRICE_DESCENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?(W:(complex->bool)->(complex->bool)->complex->bool)
     (AV:(complex->bool)->(complex->bool)->complex->real)
     (PR:(complex->bool)->(complex->bool)->(real^2)layout->(idx->complex)->real option).
      !S. (!v. absolute_value (rh_price_descent_field S) (AV S v) /\
               rh_price (rh_price_descent_field S) tr_tensor_flat_width
                 (AV S v) (PR S v)) /\
          (rh_price_descent_stage S /\
           IMAGE (j:complex->complex)
             (ring_carrier (subfield_generated complex_ring Kc)) SUBSET
           ring_carrier (rh_price_descent_field S)
           ==> (!v. v IN s
                    ==> W S v IN tr_arith_fin_place (rh_price_descent_field S) /\
                        rh_cold_price_sample (rh_price_descent_field S) (Pf S)
                          (rh_price_descent_field S) (\x. x) t (W S v) (AV S v)
                          (PR S v) /\
                        (!x. x IN ring_carrier (subfield_generated complex_ring Kc)
                             ==> AV S v (rh_price_descent_proj S (j x)) =
                                 tr_arith_fin_place_abv
                                   (subfield_generated complex_ring Kc) v x rpow t)) /\
               &0 <= sum s (\v. tr_arith_place_weight
                                  (subfield_generated complex_ring Kc) (INR v) *
                                (rh_flex_price_real (PR S v) L
                                   (\x. rh_price_descent_proj S (j (TT x))) -
                                 rh_flex_price_real (Pf S) L
                                   (\x. rh_price_descent_proj S (j (TT x))))) +
                     t * rh_price_arch (subfield_generated complex_ring Kc)
                           (tr_tensor_layout_fmt L) TT)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `S:complex->bool` THEN
    ASM_CASES_TAC
     `rh_price_descent_stage S /\
      IMAGE (j:complex->complex)
        (ring_carrier (subfield_generated complex_ring Kc)) SUBSET
      ring_carrier (rh_price_descent_field S)` THEN
    ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      MAP_EVERY EXISTS_TAC
       [`\v:complex->bool. rh_triv_av (rh_price_descent_field S)`;
        `\v:complex->bool.
           (Pf:(complex->bool)->(real^2)layout->(idx->complex)->real option) S`] THEN
      ASM_SMT_TAC[RH_COLD_PRICE_PRICE]] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`rh_price_descent_field S`;
      `(Pf:(complex->bool)->(real^2)layout->(idx->complex)->real option) S`;
      `rh_price_descent_field S`; `\x:complex. x`;
      `subfield_generated complex_ring Kc`;
      `\x. rh_price_descent_proj S ((j:complex->complex) x)`;
      `L:(real^2)layout`; `TT:idx->complex`; `s:(complex->bool)->bool`;
      `t:real`] RH_PRICE_DESCENT_FROM_SUBFIELD) THEN
    ASM_SIMP_TAC[RH_PRICE_DESCENT_FIELD; RH_PRICE_DESCENT_STAGE_HOM] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:(complex->bool)->complex->bool`
     (X_CHOOSE_THEN `av0:(complex->bool)->complex->real`
      (X_CHOOSE_THEN
        `pr0:(complex->bool)->(real^2)layout->(idx->complex)->real option`
        STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`w0:(complex->bool)->complex->bool`;
      `\v. if v IN s then (av0:(complex->bool)->complex->real) v
           else rh_triv_av (rh_price_descent_field S)`;
      `\v. if v IN s
           then (pr0:(complex->bool)->(real^2)layout->(idx->complex)->real option) v
           else (Pf:(complex->bool)->(real^2)layout->(idx->complex)->real option) S`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_COLD_PRICE_PRICE; rh_cold_price_sample; rh_plane_price; RH_PRICE_FLEX_PRICE;
       rh_flex_price; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[SUM_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?(AVL:(complex->bool)->complex->real) (QQ:(complex->bool)->(real^2)layout->(idx->complex)->real option).
      !v. v IN s
          ==> rh_cold_price_sample (subfield_generated complex_ring Ac) H
                (subfield_generated complex_ring Kc) j t v (AVL v) (QQ v) /\
              rh_price_converges (subfield_generated complex_ring Ac) u
                rh_price_descent_proj (\S. (PR:(complex->bool)->(complex->bool)->(real^2)layout->(idx->complex)->real option) S v) (QQ v)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_PRICE_DESCENT_SAMPLE_LIMIT THEN
    MAP_EVERY EXISTS_TAC
     [`(Pf:(complex->bool)->(real^2)layout->(idx->complex)->real option)`;
      `\S. (W:(complex->bool)->(complex->bool)->complex->bool) S v`;
      `\S. (AV:(complex->bool)->(complex->bool)->complex->real) S v`] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN s
        ==> rh_flex_price (subfield_generated complex_ring Ac)
              ((AVL:(complex->bool)->complex->real) v)
              ((QQ:(complex->bool)->(real^2)layout->(idx->complex)->real option) v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_FLEX_PRICE; rh_plane_price; rh_cold_price_sample];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(AVL:(complex->bool)->complex->real)`; `(QQ:(complex->bool)->(real^2)layout->(idx->complex)->real option)`] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (j:complex->complex) (TT x) IN
            ring_carrier (subfield_generated complex_ring Ac)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `u:(complex->bool)net` REALLIM_LBOUND) THEN
  EXISTS_TAC
   `\S. sum s (\v. tr_arith_place_weight (subfield_generated complex_ring Kc) (INR v) *
                   (rh_flex_price_real ((PR:(complex->bool)->(complex->bool)->(real^2)layout->(idx->complex)->real option) S v) L
                      (\x. rh_price_descent_proj S ((j:complex->complex) (TT x))) -
                    rh_flex_price_real ((Pf:(complex->bool)->(real^2)layout->(idx->complex)->real option) S) L
                      (\x. rh_price_descent_proj S (j (TT x))))) +
        t * rh_price_arch (subfield_generated complex_ring Kc)
              (tr_tensor_layout_fmt L) (TT:idx->complex)` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
    MATCH_MP_TAC REALLIM_SUM THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_SUB THEN
    REWRITE_TAC[tendsto_real_def] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL
       [`subfield_generated complex_ring Ac`; `rh_price_descent_field`;
        `u:(complex->bool)net`; `rh_price_descent_proj`;
        `\S:complex->bool. (AV:(complex->bool)->(complex->bool)->complex->real) S v`; `(AVL:(complex->bool)->complex->real) v`; `\S:complex->bool. (PR:(complex->bool)->(complex->bool)->(real^2)layout->(idx->complex)->real option) S v`;
        `(QQ:(complex->bool)->(real^2)layout->(idx->complex)->real option) v`; `L:(real^2)layout`; `\x:idx. (j:complex->complex) (TT x)`]
       RH_PRICE_CONVERGES_REAL));
      MATCH_MP_TAC(BETA_RULE(ISPECL
       [`subfield_generated complex_ring Ac`; `rh_price_descent_field`;
        `u:(complex->bool)net`; `rh_price_descent_proj`;
        `\S:complex->bool. rh_triv_av (rh_price_descent_field S)`;
        `rh_triv_av (subfield_generated complex_ring Ac)`; `(Pf:(complex->bool)->(real^2)layout->(idx->complex)->real option)`;
        `H:(real^2)layout->(idx->complex)->real option`;
        `L:(real^2)layout`; `\x:idx. (j:complex->complex) (TT x)`]
       RH_PRICE_CONVERGES_REAL))] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_COMPLEX_RING; RH_COLD_PRICE_PRICE;
      RH_PRICE_FLEX_PRICE];
    ASM_SMT_TAC[EVENTUALLY_MONO]]);;

let RH_COLD_PRICE_EXISTS_PF = prove
 (`?H:(real^2)layout->(idx->complex)->real option.
        rh_cold_price algebraic_numbers H /\
        rh_cold_price_product_formula algebraic_numbers H`,
  ASM_SMT_TAC[RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL; RH_PRICE_GLOBAL_SUBFIELD_QBAR]);;
