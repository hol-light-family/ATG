(* ========================================================================= *)
(* The fitting step adding a new point, RH_REFLECTION_MIRROR_ADD_POINT (the  *)
(* first application of the fitting argument, in the capacity lemma of the   *)
(* ERH paper): the lower bounds are the old-site prices, the upper bounds    *)
(* add the bounds of the binary shared label on the controls with the new    *)
(* point (width of S) and of the binary wire from the new point to tip (M);  *)
(* one page (the plane under SOME) is anchored at the wire from the origin   *)
(* to tip, and sharpness gives the width bound.                              *)
(*                                                                           *)
(* Encoding: no proposition names the statement of                           *)
(* RH_REFLECTION_MIRROR_ADD_POINT (the notes on its encoding are in          *)
(* RH/rh_reflection_mirror_fit_add_point.ml); it is stated for every         *)
(* coefficient type A. The proof applies RH_REFLECTION_MIRROR_FIT_FIT_PRICES *)
(* on the site set UNIV of (real^2)option with pages on real^2.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_fit_add_point.ml";;
needs "RH/rh_reflection_mirror_fit_theorem.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_REFLECTION_MIRROR_ADD_POINT = prove
 (`!(k:A ring) (S:real^2->bool) (p:(real^2)layout#(idx->A)->real) M.
        field k /\ ~(number_field k) /\ rh_reflection_mirror_controls S /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        (!x y a b.
            x IN tr_schanuel_tensor_price_obj k /\
            y IN tr_schanuel_tensor_price_obj k /\
            ~(x = tr_schanuel_tensor_price_obj_zero k) /\
            ~(y = tr_schanuel_tensor_price_obj_zero k) /\
            tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_obj_mul k
                    (tr_schanuel_tensor_price_obj_map k SOME y)
                    (tr_schanuel_tensor_price_obj_pow k
                       (tr_schanuel_tensor_price_raw_obj k
                          (tr_schanuel_tensor_price_raw_label k
                             (NONE INSERT IMAGE SOME S)
                             (\i:(real^2)option. i) (ixnums 2))) a))
                 (tr_schanuel_tensor_price_obj_pow k
                    (tr_schanuel_tensor_price_raw_obj k
                       (tr_schanuel_tensor_price_raw_edge k NONE
                          (SOME rh_reflection_mirror_tip) (ixnums 2))) b))
              (tr_schanuel_tensor_price_obj_map k SOME x)
            ==> p x <= p y + &a * rh_reflection_mirror_wid k p S + &b * M)
        ==> ?q:((real^2)option)layout#(idx->A)->real.
              tr_schanuel_tensor_price_is_price k q /\
              tr_schanuel_tensor_price_price_pull k q SOME = p /\
              rh_reflection_mirror_wid k q (NONE INSERT IMAGE SOME S) <=
              rh_reflection_mirror_wid k p S /\
              tr_schanuel_tensor_price_price_d k q NONE
                (SOME rh_reflection_mirror_tip) <= M`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (S:real^2->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_reflection_mirror_controls]; ALL_TAC] THEN
  ABBREV_TAC `D = tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (tr_schanuel_tensor_price_raw_label k
                       (NONE INSERT IMAGE SOME (S:real^2->bool))
                       (\i:(real^2)option. i) (ixnums 2))` THEN
  ABBREV_TAC `T0 = tr_schanuel_tensor_price_raw_obj (k:A ring)
                     (tr_schanuel_tensor_price_raw_edge k NONE
                        (SOME rh_reflection_mirror_tip) (ixnums 2))` THEN
  SUBGOAL_THEN
   `(D:((real^2)option)layout#(idx->A)) IN rh_tensor_rate_objs k (:(real^2)option) /\
    ~(D = tr_schanuel_tensor_price_obj_zero k) /\
    (T0:((real^2)option)layout#(idx->A)) IN rh_tensor_rate_objs k (:(real^2)option) /\
    ~(T0 = tr_schanuel_tensor_price_obj_zero k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_UNIV; TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN;
     TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE;
     TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_NE; TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2;
     FINITE_INSERT; FINITE_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `LL = rh_reflection_mirror_fit_bounds_priced (k:A ring)
                     (p:(real^2)layout#(idx->A)->real) SOME` THEN
  ABBREV_TAC `B1 = rh_reflection_mirror_fit_bounds_single (k:A ring)
                     (D:((real^2)option)layout#(idx->A))
                     (rh_reflection_mirror_wid k (p:(real^2)layout#(idx->A)->real) S)` THEN
  ABBREV_TAC `B2 = rh_reflection_mirror_fit_bounds_single (k:A ring)
                     (T0:((real^2)option)layout#(idx->A)) M` THEN
  ABBREV_TAC `UU = rh_reflection_mirror_fit_bounds_join (k:A ring)
                     (rh_reflection_mirror_fit_bounds_join k LL B1)
                     (B2:((real^2)option)layout#(idx->A)->real->bool)` THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_fit_bounds (k:A ring) (:(real^2)option)
      (LL:((real^2)option)layout#(idx->A)->real->bool) /\
    rh_reflection_mirror_fit_bounds k (:(real^2)option) B1 /\
    rh_reflection_mirror_fit_bounds k (:(real^2)option) B2 /\
    rh_reflection_mirror_fit_bounds k (:(real^2)option)
      (rh_reflection_mirror_fit_bounds_join k LL B1) /\
    rh_reflection_mirror_fit_bounds k (:(real^2)option) UU /\
    B1 D (rh_reflection_mirror_wid k (p:(real^2)layout#(idx->A)->real) S) /\ B2 T0 M`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_FIT_BOUNDS_PRICED;
     RH_REFLECTION_MIRROR_FIT_BOUNDS_SINGLE; RH_REFLECTION_MIRROR_FIT_BOUNDS_JOIN;
     RH_REFLECTION_MIRROR_FIT_BOUNDS_HAS_SINGLE; RH_TENSOR_RATE_OBJS_OBJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_fit_consistent (k:A ring)
      (LL:((real^2)option)layout#(idx->A)->real->bool) UU`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["UU"; "B2"; "B1"; "LL"] THEN
    REWRITE_TAC[rh_reflection_mirror_fit_consistent;
                rh_reflection_mirror_fit_bounds_join;
                rh_reflection_mirror_fit_bounds_single;
                rh_reflection_mirror_fit_bounds_priced] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `A0 = tr_schanuel_tensor_price_raw_obj (k:A ring)
                     (tr_schanuel_tensor_price_raw_edge k (vec 0:real^2)
                        rh_reflection_mirror_tip (ixnums 2))` THEN
  SUBGOAL_THEN
   `(A0:(real^2)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    ~(A0 = tr_schanuel_tensor_price_obj_zero k) /\
    &0 < (p:(real^2)layout#(idx->A)->real) A0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_FIT_THEOREM_EDGE_NZ; tr_schanuel_tensor_price_price_d;
     DIST_0; RH_REFLECTION_MIRROR_NORM_TIP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> (LL:((real^2)option)layout#(idx->A)->real->bool)
              (tr_schanuel_tensor_price_obj_map k SOME x)
              ((p:(real^2)layout#(idx->A)->real) x) /\
            (UU:((real^2)option)layout#(idx->A)->real->bool)
              (tr_schanuel_tensor_price_obj_map k SOME x) (p x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_REFLECTION_MIRROR_FIT_BOUNDS_HAS_PRICED];
      DISCH_TAC THEN EXPAND_TAC "UU" THEN
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_FIT_BOUNDS_LEFT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_fit_page (k:A ring) (:(real^2)option)
      (LL:((real^2)option)layout#(idx->A)->real->bool) UU
      (tr_schanuel_tensor_price_obj_map k SOME (A0:(real^2)layout#(idx->A)))
      ((p:(real^2)layout#(idx->A)->real) A0) p SOME`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_reflection_mirror_fit_page];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:(real^2)option)`;
                 `LL:((real^2)option)layout#(idx->A)->real->bool`;
                 `UU:((real^2)option)layout#(idx->A)->real->bool`;
                 `tr_schanuel_tensor_price_obj_map (k:A ring) SOME
                    (A0:(real^2)layout#(idx->A))`;
                 `T0:((real^2)option)layout#(idx->A)`;
                 `(p:(real^2)layout#(idx->A)->real) A0`; `M:real`;
                 `SOME rh_reflection_mirror_tip`]
    (INST_TYPE [`:real^2`,`:X`] RH_REFLECTION_MIRROR_FIT_FIT_PRICES)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[option_INDUCT; RH_REFLECTION_MIRROR_FIT_BOUNDS_RIGHT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((real^2)option)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:((real^2)option)layout#(idx->A)->real` THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_price_pull (k:A ring)
                  (q:((real^2)option)layout#(idx->A)->real) SOME = p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[tr_schanuel_tensor_price_price_d]] THEN
  ABBREV_TAC `old = tr_schanuel_tensor_price_raw_obj (k:A ring)
                      (tr_schanuel_tensor_price_raw_label k (S:real^2->bool)
                         (\i:real^2. i) (ixnums 2))` THEN
  SUBGOAL_THEN `(old:(real^2)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
                ~(old = tr_schanuel_tensor_price_obj_zero k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN;
     TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE; TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(q:((real^2)option)layout#(idx->A)->real) D =
    q (tr_schanuel_tensor_price_obj_map k SOME (old:(real^2)layout#(idx->A)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `rh_reflection_mirror_wid (k:A ring)
                  (p:(real^2)layout#(idx->A)->real) S` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[rh_reflection_mirror_wid; tr_schanuel_tensor_price_price_width];
      EXPAND_TAC "UU" THEN ASM_SIMP_TAC[RH_REFLECTION_MIRROR_FIT_BOUNDS_LEFT;
                                        RH_REFLECTION_MIRROR_FIT_BOUNDS_RIGHT];
      EXPAND_TAC "D" THEN EXPAND_TAC "old" THEN
      SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
        TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_LABEL; TR_BASIC_FINITE_IXNUMS;
        ASSUME `FINITE (S:real^2->bool)`] THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_DROP THEN
      ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_reflection_mirror_wid; tr_schanuel_tensor_price_price_width;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY]);;
