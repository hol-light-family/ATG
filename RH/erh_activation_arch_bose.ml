(* ========================================================================= *)
(* Product formula on a Bose system with budgets for the rows and taps       *)
(* (general number field K).                                                 *)
(*                                                                           *)
(* General version of RH/rh_activation_arch_bose.ml, whose Bose systems had  *)
(* integer coefficients (O_K = Z).                                           *)
(*                                                                           *)
(*   ERH_ACTIVATION_ARCH_NORM_INTEGRAL  an infinite place of K is an         *)
(*                                       absolute value on O_K               *)
(*   rh_activation_arch_damp TT ra rb c the damped system, the constant of   *)
(*                                       RH/rh_activation_arch_bose.ml       *)
(*                                       (polymorphic in the coefficient     *)
(*                                       type)                               *)
(*   ERH_ACTIVATION_ARCH_PF_BOSE        the product formula estimate         *)
(*                                                                           *)
(* Encoding (RH/rh_activation_arch_bose.ml,                                  *)
(* RH/erh_activation_arch_product_formula.ml,                                *)
(* RH/rh_pressure_bose_press.ml).                                            *)
(*  - The number field K is k:B ring with number_field k and O_K is          *)
(*    ring_of_integers k, a subring of k on the same type B. The Bose        *)
(*    system over O_K is TT:(B)rh_bose with rh_bose (ring_of_integers k) TT; *)
(*    its label set and its rows are finite: FINITE (rh_bose_l TT) and       *)
(*    FINITE (rh_bose_x TT).                                                 *)
(*  - The restriction to O_K of an infinite place of K is the place          *)
(*    w IN infinite_places k itself, a function on B (no new constant):      *)
(*    ERH_ACTIVATION_ARCH_NORM_INTEGRAL states that it is an absolute_value  *)
(*    on ring_of_integers k, and the l1 norm of a polynomial p at the radii  *)
(*    rad is tr_mv_polynomial_l1 (ring_of_integers k) w rad p.               *)
(*  - The map of the coefficients is i itself (the inclusion of O_K in K is  *)
(*    the identity on B), so the mapped system is rh_bose_map TT i.          *)
(*  - The budgets of the rows and of the taps are ra, rb:idx->real; the      *)
(*    radii are \x. rh_activation_arch_radius (ra x); the weight is the unit *)
(*    ring_1 (rh_bose_weights a TT). Cold prices, the product formula,       *)
(*    places, samples and families of samples are as in                      *)
(*    RH/erh_activation_arch_product_formula.ml.                             *)
(* The lemmas ERH_ACTIVATION_ARCH_BOSE_... are internal.                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
needs "RH/rh_pressure_bose_press.ml";;
needs "RH/rh_activation_arch_summable.ml";;
needs "RH/erh_activation_arch_product_formula.ml";;
needs "RH/rh_pressure_bose_coeff.ml";;
needs "RH/rh_activation_arch_bose.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Infinite places on the integers.                                          *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_ARCH_NORM_INTEGRAL = prove
 (`!(k:B ring) (w:B->real).
        number_field k /\ w IN infinite_places k
        ==> absolute_value (ring_of_integers k) w`,
  ASM_SMT_TAC[infinite_places; IN_IMAGE; COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE;
    NUMBER_FIELD_IMP_FIELD; absolute_value; RING_OF_INTEGERS;
    RING_OF_INTEGERS_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Product formula estimate for a Bose system over O_K with l1 budgets.      *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_ARCH_BOSE_POWERS_APPLY = prove
 (`!(r:A ring) (TT:(A)rh_bose) d l.
        rh_bose r TT /\ l IN rh_bose_l TT
        ==> poly_mul r (ring_1 (rh_bose_weights r TT) l)
              (rh_bose_powers r TT d l) =
            ring_product (poly_ring r (rh_bose_x TT)) (rh_bose_i TT)
              (\j. ring_pow (poly_ring r (rh_bose_x TT))
                     (rh_bose_tap TT j l) (d j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING; RESTRICTION] THEN
  SUBGOAL_THEN
   `rh_bose_powers r (TT:(A)rh_bose) d l IN
    ring_carrier (poly_ring r (rh_bose_x TT))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rh_bose_signals r (TT:(A)rh_bose)`;
                   `rh_bose_i (TT:(A)rh_bose)`;
                   `\i. ring_pow (rh_bose_signals r (TT:(A)rh_bose))
                          (rh_bose_tap TT i) (d i)`] RING_PRODUCT) THEN
    ASM_SIMP_TAC[rh_bose_powers; rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries r
      (rh_bose_powers r (TT:(A)rh_bose) d l)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `rh_bose_powers r (TT:(A)rh_bose) d l IN
      ring_carrier (poly_ring r (rh_bose_x TT))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_MUL_LID; rh_bose_powers] THEN ASM_SMT_TAC[rh_bose_signals;
    RH_ACTIVATION_ARCH_BOSE_SIGNAL_PRODUCT; RING_POW; rh_bose; RING_PRODUCT_EQ;
    RH_ACTIVATION_ARCH_BOSE_SIGNAL_POW]);;

let ERH_ACTIVATION_ARCH_BOSE_WEIGHT_ONE_MAP = prove
 (`!(r:B ring) (TT:(B)rh_bose) (a:A ring) h.
        ring_homomorphism (r,a) h
        ==> rh_bose_weight_map (rh_bose_l TT) h
              (ring_1 (rh_bose_weights r TT)) =
            ring_1 (rh_bose_weights a TT)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_weight_map; rh_bose_weights; RH_BOSE_WEIGHT_RING;
              RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[RESTRICTION; FUN_EQ_THM; o_THM; poly_1; poly_const;
    RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0]);;

let ERH_ACTIVATION_ARCH_BOSE_SECTOR_VIEW = prove
 (`!(r:B ring) (a:A ring) (TT:(B)rh_bose) ra rb c (f:B->A) t w w' n d.
        rh_bose r TT
        ==> rh_graded_sector_view
              (rh_bose_graded a (rh_bose_map (rh_activation_arch_damp TT ra rb c) f)
                 t w) n d =
            rh_graded_sector_view (rh_bose_graded a (rh_bose_map TT f) t w') n d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_graded_sector_view; rh_graded_degree_view; rh_bose_graded;
              rh_graded_label; rh_graded_x; rh_graded_i; rh_graded_row;
              rh_graded_tap; rh_bose_map; rh_bose_label; rh_bose_x; rh_bose_i;
              rh_bose_row; rh_bose_loc] THEN
  REWRITE_TAC[rh_activation_arch_damp; rh_bose_place; rh_bose_label; rh_bose_x;
              rh_bose_i; rh_bose_row; rh_bose_loc] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rh_bose]) THEN
  SUBGOAL_THEN
   `(\x. rh_pair_site (RESTRICTION (rh_bose_x (TT:(B)rh_bose))
          (\x. rh_pair_mk (rh_pair_site (rh_bose_row TT x))
                          (rh_pair_b (rh_bose_row TT x) - c * ra x)) x)) =
    (\x. rh_pair_site (rh_bose_row TT x)) /\
    (\j. rh_pair_site (RESTRICTION (rh_bose_i (TT:(B)rh_bose))
          (\j. rh_pair_mk (rh_pair_site (rh_bose_loc TT j))
                          (rh_pair_b (rh_bose_loc TT j) - c * rb j)) j)) =
    (\j. rh_pair_site (rh_bose_loc TT j))`
  (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN CONJ_TAC THEN X_GEN_TAC `z:idx` THEN
  COND_CASES_TAC THEN REWRITE_TAC[RH_PAIR_MK_PROJ] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN ASM_SIMP_TAC[]);;

let ERH_ACTIVATION_ARCH_BOSE_LABEL_SUMMABLE = prove
 (`!(TT:(B)rh_bose) ra rb (k:B ring) w l.
        rh_bose (ring_of_integers k) TT /\ FINITE (rh_bose_x TT) /\
        number_field k /\ w IN infinite_places k /\ l IN rh_bose_l TT /\
        (!j. j IN rh_bose_i TT
             ==> tr_mv_polynomial_l1 (ring_of_integers k) w
                   (\x. rh_activation_arch_radius (ra x))
                   (rh_bose_tap TT j l) < exp(rb j))
        ==> family_summable (rh_graded_degs (rh_bose_x TT) (rh_bose_i TT))
              (\d. lift (w (poly_mul (ring_of_integers k)
                        (ring_1 (rh_bose_weights (ring_of_integers k) TT) l)
                        (rh_bose_powers (ring_of_integers k) TT (SND d) l)
                        (FST d)) *
                         exp (--(sum (rh_bose_i TT) (\j. &(SND d j) * rb j) -
                                 sum (rh_bose_x TT) (\x. &(FST d x) * ra x)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:B ring)`; `w:B->real`;
                 `rh_bose_x (TT:(B)rh_bose)`; `rh_bose_i (TT:(B)rh_bose)`;
                 `ra:idx->real`; `rb:idx->real`;
                 `\j. rh_bose_tap (TT:(B)rh_bose) j l`]
         RH_ACTIVATION_ARCH_SUMMABLE_WEIGHTED) THEN
  ASM_SIMP_TAC[ERH_ACTIVATION_ARCH_NORM_INTEGRAL] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `rh_bose (ring_of_integers k) (TT:(B)rh_bose)` THEN
    ASM_SIMP_TAC[rh_bose; rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_ACTIVATION_ARCH_BOSE_DEGS_CROSS; FAMILY_SUMMABLE_EQ;
    ERH_ACTIVATION_ARCH_BOSE_POWERS_APPLY]);;

let ERH_ACTIVATION_ARCH_PF_BOSE = prove
 (`!(TT:(B)rh_bose) (ra:idx->real) (rb:idx->real) (a:A ring)
    (H:plane_price) (k:B ring) (i:B->A).
        number_field k /\ rh_bose (ring_of_integers k) TT /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        ring_homomorphism (k,a) i /\ rh_cold_price a H /\
        rh_cold_price_product_formula_at a H k i /\
        (!w j l. w IN infinite_places k /\ j IN rh_bose_i TT /\
                 l IN rh_bose_l TT
                 ==> tr_mv_polynomial_l1 (ring_of_integers k) w
                       (\x. rh_activation_arch_radius (ra x))
                       (rh_bose_tap TT j l) < exp(rb j))
        ==> ?C. !(s:(B->bool)->bool) M c t tau r
                 (q:(B->bool)->(A->real)->
                    plane_price->real).
                  FINITE s /\ s SUBSET tr_arith_fin_place k /\
                  M = sum s (\v. tr_arith_place_weight k (INR v)) /\ &0 < M /\
                  tau = (M * c) / t /\ &0 < tau /\
                  rh_graded_pressure a
                    (rh_bose_graded a
                       (rh_bose_map (rh_activation_arch_damp TT ra rb c) i)
                       t (ring_1 (rh_bose_weights a TT))) H = lib_ereal r /\
                  (!v av price.
                     v IN s /\ rh_cold_price_sample a H k i tau v av price
                     ==> rh_graded_pressure a
                           (rh_bose_graded a (rh_bose_map TT i)
                              t (ring_1 (rh_bose_weights a TT))) price =
                         lib_ereal (q v av price))
                  ==> ?(av:(B->bool)->A->real)
                       (price:(B->bool)->plane_price).
                        (!v. v IN s
                             ==> rh_cold_price_sample a H k i tau v (av v)
                                   (price v)) /\
                        M * r <= sum s (\v. tr_arith_place_weight k (INR v) *
                                            q v (av v) (price v)) +
                                 tau * C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (ring_of_integers (k:B ring),a:A ring) i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_of_integers; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(B)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `H:plane_price`;
    `k:B ring`; `i:B->A`; `rh_bose_l (TT:(B)rh_bose)`;
    `rh_bose_x (TT:(B)rh_bose)`; `rh_bose_i (TT:(B)rh_bose)`;
    `\l d. poly_mul (ring_of_integers (k:B ring))
             (ring_1 (rh_bose_weights (ring_of_integers k) (TT:(B)rh_bose)) l)
             (rh_bose_powers (ring_of_integers k) TT (SND d) l) (FST d)`;
    `\d:(idx->num)#(idx->num).
        sum (rh_bose_i (TT:(B)rh_bose)) (\j. &(SND d j) * rb j) -
        sum (rh_bose_x TT) (\x. &(FST d x) * ra x)`]
    ERH_ACTIVATION_ARCH_PF_PRESSURE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:B ring)`; `TT:(B)rh_bose`; `&1`;
        `ring_1 (rh_bose_weights (ring_of_integers (k:B ring)) (TT:(B)rh_bose))`]
        RH_BOSE_GRADED) THEN
      ASM_SMT_TAC[rh_graded; RH_BOSE_GRADED_COEFF; rh_graded_l; rh_bose_graded;
        rh_graded_label; rh_graded_x; rh_graded_i; rh_bose_l];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RH_GRADED_DEG_ADD_MONOIDAL; rh_graded_prod_op; rh_graded_fun_op;
        GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB; SUM_ADD;
        REAL_ARITH `!a b c d:real. (a + b) - (c + d) = a - c + b - d`];
      X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_ACTIVATION_ARCH_BOSE_CROSS_SUMMABLE THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ERH_ACTIVATION_ARCH_BOSE_LABEL_SUMMABLE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (LABEL_TAC "C")) THEN EXISTS_TAC `C:real` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "C" (MP_TAC o SPECL
   [`s:(B->bool)->bool`; `M:real`; `tau':real`;
    `rh_bose_graded (a:A ring)
       (rh_bose_map (rh_activation_arch_damp (TT:(B)rh_bose) ra rb c) i) t
       (ring_1 (rh_bose_weights a TT))`;
    `rh_bose_graded (a:A ring) (rh_bose_map (TT:(B)rh_bose) i) t
       (ring_1 (rh_bose_weights a TT))`;
    `r:real`; `q:(B->bool)->(A->real)->plane_price->real`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rh_bose (ring_of_integers k) (rh_activation_arch_damp (TT:(B)rh_bose) ra rb c)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_arch_damp; RH_BOSE_PLACE];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_GRADED; RH_BOSE_MAP; rh_bose_map; rh_bose_l; rh_bose_label;
       rh_bose_x; RH_ACTIVATION_ARCH_BOSE_DAMP];
      ASM_SMT_TAC[RH_BOSE_GRADED; RH_BOSE_MAP; rh_bose_map; rh_bose_l; rh_bose_label;
        rh_bose_x];
      ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
      ASM_SMT_TAC[ERH_ACTIVATION_ARCH_BOSE_SECTOR_VIEW];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM ERH_ACTIVATION_ARCH_BOSE_WEIGHT_ONE_MAP] THEN
      MP_TAC(ISPECL [`ring_of_integers (k:B ring)`; `a:A ring`;
        `rh_activation_arch_damp (TT:(B)rh_bose) ra rb c`; `i:B->A`; `t:real`;
        `ring_1 (rh_bose_weights (ring_of_integers (k:B ring))
           (rh_activation_arch_damp (TT:(B)rh_bose) ra rb c))`;
        `l:idx`; `d:(idx->num)#(idx->num)`] RH_BOSE_GRADED_MAP_COEFF) THEN
      ASM_REWRITE_TAC[RH_ACTIVATION_ARCH_BOSE_DAMP; RING_1] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[RH_BOSE_GRADED_COEFF; RH_ACTIVATION_ARCH_BOSE_DAMP];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM ERH_ACTIVATION_ARCH_BOSE_WEIGHT_ONE_MAP] THEN
      MP_TAC(ISPECL [`ring_of_integers (k:B ring)`; `a:A ring`; `TT:(B)rh_bose`;
        `i:B->A`; `t:real`;
        `ring_1 (rh_bose_weights (ring_of_integers (k:B ring)) (TT:(B)rh_bose))`;
        `l:idx`; `d:(idx->num)#(idx->num)`] RH_BOSE_GRADED_MAP_COEFF) THEN
      ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[RH_BOSE_GRADED_COEFF];
      X_GEN_TAC `d:(idx->num)#(idx->num)` THEN DISCH_TAC THEN
      REWRITE_TAC[rh_bose_graded; rh_graded_score] THEN
      SUBGOAL_THEN `!(TT':(B)rh_bose) (h:B->A).
                      rh_bose_score (rh_bose_map TT' h) t = rh_bose_score TT' t`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[rh_bose_score; rh_bose_map; rh_bose_i; rh_bose_x; rh_bose_row;
                    rh_bose_loc; FUN_EQ_THM];
        ALL_TAC] THEN
      ASM_SMT_TAC[RH_ACTIVATION_ARCH_BOSE_SCORE_DAMP]] THEN
    ASM_SMT_TAC[rh_graded_l; rh_bose_graded; rh_graded_label; rh_graded_x;
      rh_graded_i; rh_bose_map; rh_bose_label; rh_bose_x; rh_bose_i; rh_bose_l;
      RH_ACTIVATION_ARCH_BOSE_DAMP];
    REWRITE_TAC[]]);;
