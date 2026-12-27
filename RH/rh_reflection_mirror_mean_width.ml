(* ========================================================================= *)
(* The width law of the mirror argument (rh_reflection_mirror_width_law of   *)
(* RH/rh_reflection_mirror_width_law.ml), proved from the theorems on        *)
(* rates. The widths of finite site sets of a log price are the widths of    *)
(* its rates (rh_tensor_rate_rates_width), so they agree with widths over    *)
(* any finite index type, are monotone and submodular on intersecting sets,  *)
(* give the distance on pairs (the placement rules), satisfy the             *)
(* semiperimeter bound on triples (the triangle width law) and the flat law. *)
(*                                                                           *)
(*   RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW     the width law                   *)
(*   RH_REFLECTION_MIRROR_WIDTH_LAW_IMAGE    the width of an image           *)
(*   RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE_IMAGE  the width of an isometric   *)
(*                                           image of a set of the plane     *)
(*   RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE    the width on the plane          *)
(*   RH_REFLECTION_MIRROR_WIDTH_LAW_INCREMENT  diminishing increments        *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_width_law.ml; a law is a conjunction    *)
(* of predicates with phantom type arguments, as in                          *)
(* Tensor/rh_tensor_rate_price_laws.ml).                                     *)
(* RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW states                                *)
(* rh_reflection_mirror_width_law (:A) (:S) (:B), for the coefficient type A *)
(* and the site type S of the width law and every index type B, without      *)
(* hypotheses. Its proof cites                                               *)
(* - for the flat law, RH_TENSOR_RATE_FLAT_LAW_OF_JOINT_CONVEXITY of         *)
(*   RH/rh_tensor_rate_flat_law.ml, on the plane;                            *)
(* - for the placement rules, RH_TENSOR_RATE_RATES_RULES of                  *)
(*   RH/rh_tensor_rate_distance.ml;                                          *)
(* - that a price is rates, RH_TENSOR_RATE_FULL_RATES of                     *)
(*   Tensor/rh_tensor_rate_full_width.ml;                                    *)
(* - for the triangle width law, RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW of        *)
(*   Tensor/rh_tensor_rate_triangle.ml.                                      *)
(* The lemmas RH_REFLECTION_MIRROR_MEAN_WIDTH_... are internal.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_width_law.ml";;
needs "RH/rh_tensor_rate_patch.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
needs "Tensor/rh_tensor_rate_copy_law.ml";;
needs "RH/rh_tensor_rate_placement.ml";;
needs "RH/rh_tensor_rate_flat_law.ml";;
needs "RH/rh_tensor_rate_distance.ml";;
needs "Tensor/rh_tensor_rate_full_width.ml";;
needs "Tensor/rh_tensor_rate_triangle.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: widths of the mirror are rates widths.                   *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_MEAN_WIDTH_WID = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (As:S->bool).
     rh_reflection_mirror_wid k p As = rh_tensor_rate_rates_width k p As (\i:S. i)`,
  REWRITE_TAC[rh_reflection_mirror_wid; tr_schanuel_tensor_price_price_width;
              rh_tensor_rate_rates_width]);;

let RH_REFLECTION_MIRROR_MEAN_WIDTH_PRICE_WIDTH = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) (f:B->S).
     tr_schanuel_tensor_price_price_width k p Is f =
     rh_tensor_rate_rates_width k p Is f`,
  REWRITE_TAC[tr_schanuel_tensor_price_price_width; rh_tensor_rate_rates_width]);;

let RH_REFLECTION_MIRROR_MEAN_WIDTH_PRICE_D = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (a:S) (b:S).
     tr_schanuel_tensor_price_price_d k p a b = rh_tensor_rate_rates_d k p a b`,
  REWRITE_TAC[tr_schanuel_tensor_price_price_d; rh_tensor_rate_rates_d]);;

let RH_REFLECTION_MIRROR_MEAN_WIDTH_IMAGE_BOOL = prove
 (`!a b:S. IMAGE (\x. if x then a else b) (:bool) = {a,b}`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
  MESON_TAC[]);;

let RH_REFLECTION_MIRROR_MEAN_WIDTH_IMAGE_THREE = prove
 (`!x y z:S. IMAGE (\i. if i = 0 then x else if i = 1 then y else z)
                   {i:num | i < 3} = {x,y,z}`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC THENL
     [EXISTS_TAC `0`; EXISTS_TAC `1`; EXISTS_TAC `2`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

let RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW = prove
 (`rh_reflection_mirror_width_law (:A) (:S) (:B)`,
  SUBGOAL_THEN
   `!(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p
        ==> field k /\ rh_tensor_rate_is_rates k (:S) p`
  (LABEL_TAC "fr") THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_FULL_RATES; tr_schanuel_tensor_price_is_price];
    ALL_TAC] THEN
  REWRITE_TAC[rh_reflection_mirror_width_law] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_reflection_mirror_width_law_eq_width;
                RH_REFLECTION_MIRROR_MEAN_WIDTH_WID;
                RH_REFLECTION_MIRROR_MEAN_WIDTH_PRICE_WIDTH] THEN
    ASM_SMT_TAC[RH_TENSOR_RATE_RATES_WIDTH_CONGR; FINITE_IMAGE; IMAGE_ID];
    REWRITE_TAC[rh_reflection_mirror_width_law_pair;
                RH_REFLECTION_MIRROR_MEAN_WIDTH_WID;
                RH_REFLECTION_MIRROR_MEAN_WIDTH_PRICE_D] THEN
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "fr" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    MP_TAC RH_TENSOR_RATE_RATES_RULES THEN
    DISCH_THEN(MP_TAC o SPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`]) THEN
    ASM_REWRITE_TAC[rh_tensor_rate_placement_rules] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:S`; `y:S`] o el 7 o CONJUNCTS) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_TENSOR_RATE_RATES_WIDTH_CONGR THEN
    ASM_REWRITE_TAC[FINITE_BOOL; FINITE_INSERT; FINITE_EMPTY; IMAGE_ID;
      RH_REFLECTION_MIRROR_MEAN_WIDTH_IMAGE_BOOL];
    REWRITE_TAC[rh_reflection_mirror_width_law_triple;
                RH_REFLECTION_MIRROR_MEAN_WIDTH_WID;
                RH_REFLECTION_MIRROR_MEAN_WIDTH_PRICE_D] THEN
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "fr" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    MP_TAC RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW THEN
    REWRITE_TAC[rh_tensor_rate_triangle_width_law] THEN
    DISCH_THEN(MP_TAC o SPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
       `\i:num. if i = 0 then (x:S) else if i = 1 then y else z`]) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN
     `rh_tensor_rate_rates_width (k:A ring) (p:(S)layout#(idx->A)->real)
        {x,y,z} (\i:S. i) =
      rh_tensor_rate_rates_width k p {i:num | i < 3}
        (\i:num. if i = 0 then (x:S) else if i = 1 then y else z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RH_TENSOR_RATE_RATES_WIDTH_CONGR THEN
      ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IMAGE_ID; FINITE_NUMSEG_LT;
        RH_REFLECTION_MIRROR_MEAN_WIDTH_IMAGE_THREE];
      REAL_ARITH_TAC];
    ASM_SMT_TAC[rh_reflection_mirror_width_law_mono;
      RH_REFLECTION_MIRROR_MEAN_WIDTH_WID; RH_TENSOR_RATE_RATES_WID_MONO;
      rh_tensor_rate_rates_wid];
    REWRITE_TAC[rh_reflection_mirror_width_law_submod;
                RH_REFLECTION_MIRROR_MEAN_WIDTH_WID] THEN
    ASM_SMT_TAC[RH_TENSOR_RATE_RATES_WID_SUBMODULAR;
      oai_linear_algebra_spectral_books_intersecting_submodular;
      rh_tensor_rate_rates_wid];
    REWRITE_TAC[rh_reflection_mirror_width_law_flat;
                RH_REFLECTION_MIRROR_MEAN_WIDTH_WID;
                RH_REFLECTION_MIRROR_MEAN_WIDTH_PRICE_D] THEN
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "fr" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    MP_TAC(ISPEC `As:real^2->bool` RH_TENSOR_RATE_FLAT_LAW_ENUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `J:idx->bool`
      (X_CHOOSE_THEN `g:idx->real^2` STRIP_ASSUME_TAC)) THEN
    MP_TAC RH_TENSOR_RATE_FLAT_LAW_OF_JOINT_CONVEXITY THEN
    ASM_SMT_TAC[rh_tensor_rate_flat_law; FUN_IN_IMAGE;
      RH_TENSOR_RATE_RATES_WIDTH_CONGR; FINITE_IMAGE; IMAGE_o; o_DEF;
      tr_tensor_flat_width; RH_TENSOR_RATE_W_EMPTY; RH_TENSOR_RATE_W_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The width of an image (derived from the width law: the proof cites the    *)
(* conjunct rh_reflection_mirror_width_law_eq_width of the theorem above).   *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_WIDTH_LAW_IMAGE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (As:B->bool) (f:B->S).
        tr_schanuel_tensor_price_is_price k p /\ FINITE As
        ==> rh_reflection_mirror_wid k p (IMAGE f As) =
            rh_reflection_mirror_wid k
              (tr_schanuel_tensor_price_price_pull k p f) As`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
                `IMAGE (f:B->S) As`; `As:B->bool`; `f:B->S`]
    (REWRITE_RULE[rh_reflection_mirror_width_law_eq_width]
      (CONJUNCT1(PURE_ONCE_REWRITE_RULE[rh_reflection_mirror_width_law]
         RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW)))) THEN
  ASM_SMT_TAC[rh_reflection_mirror_wid; TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_PULL;
    ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The width of an isometric image of a finite set of the plane, and the     *)
(* width on the plane itself (derived from the width law:                    *)
(* RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE_IMAGE cites the conjunct             *)
(* rh_reflection_mirror_width_law_flat of                                    *)
(* RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW, and                                  *)
(* RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE cites the former).                   *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE_IMAGE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (f:real^2->S) (As:real^2->bool).
        tr_schanuel_tensor_price_is_price k p /\
        (!x y. tr_schanuel_tensor_price_price_d k p (f x) (f y) = dist(x,y)) /\
        FINITE As
        ==> rh_reflection_mirror_wid k p (IMAGE f As) =
            tr_tensor_flat_width As`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[rh_reflection_mirror_width_law_flat]
    (el 5 (CONJUNCTS(REWRITE_RULE[rh_reflection_mirror_width_law]
      RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW)))) THEN
  EXISTS_TAC `(:real^2)` THEN
  ASM_REWRITE_TAC[CONVEX_UNIV; SUBSET_UNIV]);;

let RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (As:real^2->bool).
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        FINITE As
        ==> rh_reflection_mirror_wid k p As = tr_tensor_flat_width As`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WIDTH_LAW_PLANE_IMAGE; IMAGE_ID]);;

(* ------------------------------------------------------------------------- *)
(* Diminishing increments (derived from the width law: the proof cites the   *)
(* conjuncts rh_reflection_mirror_width_law_mono and                         *)
(* rh_reflection_mirror_width_law_submod of                                  *)
(* RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW).                                     *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_WIDTH_LAW_INCREMENT = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (As:S->bool) (Bs:S->bool) x.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Bs /\ ~(As = {}) /\ As SUBSET Bs
        ==> rh_reflection_mirror_wid k p (x INSERT Bs) -
            rh_reflection_mirror_wid k p Bs <=
            rh_reflection_mirror_wid k p (x INSERT As) -
            rh_reflection_mirror_wid k p As`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
                `(x:S) INSERT As`; `Bs:S->bool`]
    (REWRITE_RULE[rh_reflection_mirror_width_law_submod]
      (el 4 (CONJUNCTS(REWRITE_RULE[rh_reflection_mirror_width_law]
        RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW))))) THEN
  MP_TAC(SPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
                `As:S->bool`; `((x:S) INSERT As) INTER Bs`]
    (REWRITE_RULE[rh_reflection_mirror_width_law_mono]
      (el 3 (CONJUNCTS(REWRITE_RULE[rh_reflection_mirror_width_law]
        RH_REFLECTION_MIRROR_MAIN_WIDTH_LAW))))) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_SUBSET] THEN
  SUBGOAL_THEN `FINITE(((x:S) INSERT As) INTER Bs) /\
                (As:S->bool) SUBSET (x INSERT As) INTER Bs /\
                ~((x INSERT As) INTER Bs = {}) /\
                (x INSERT As) UNION Bs = x INSERT Bs`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTER] THEN ASM SET_TAC[];
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC]);;
