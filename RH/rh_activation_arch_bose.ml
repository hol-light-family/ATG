(* ========================================================================= *)
(* The product formula on a Bose system with budgets for the rows and taps   *)
(* (K = Q: Bose systems with integer coefficients). If every tap polynomial  *)
(* has weighted l1 norm (at row radii exp of the row budgets) below exp of   *)
(* its tap budget at every infinite place, the cold pressure of the damped   *)
(* system (intercepts lowered by c times the budgets) is bounded by the      *)
(* thermal pressures of the original system, up to tau C.                    *)
(*                                                                           *)
(*   rh_activation_arch_norm_integral k w   the restriction of an infinite   *)
(*                                          place w of K to the integers     *)
(*   RH_ACTIVATION_ARCH_NORM_INTEGRAL       it is an absolute value on the   *)
(*                                          integers                         *)
(*   rh_activation_arch_damp TT ra rb c     the damped system                *)
(*   RH_ACTIVATION_ARCH_PF_BOSE             the product formula estimate     *)
(*                                                                           *)
(* Encoding (RH/rh_activation_arch_product_formula.ml,                       *)
(* RH/rh_pressure_bose_press.ml, RH/rh_activation_arch_summable.ml).         *)
(*  - K = Q: the Bose system over the integers is TT:(int)rh_bose with       *)
(*    rh_bose integer_ring TT; its label set and its rows are finite:        *)
(*    FINITE (rh_bose_l TT) and FINITE (rh_bose_x TT). The map of the        *)
(*    coefficients is \n. i (ring_of_int k n), and the restriction of an     *)
(*    infinite place w IN infinite_places k to the integers is               *)
(*    rh_activation_arch_norm_integral k w = \n. w (ring_of_int k n), an     *)
(*    absolute_value on integer_ring (RH_ACTIVATION_ARCH_NORM_INTEGRAL).     *)
(*  - The budgets of the rows and of the taps are ra, rb:idx->real. The      *)
(*    damped system is rh_bose_place of TT with the pairs rh_pair_mk of the  *)
(*    old sites (rh_pair_site) and the intercepts rh_pair_b lowered by       *)
(*    c times ra x on the rows and c times rb j on the taps. The mapped      *)
(*    system is rh_bose_map, the graded system rh_bose_graded, and the tap   *)
(*    polynomials are rh_bose_tap TT j l; the l1 norm of a polynomial p at   *)
(*    the radii rad is tr_mv_polynomial_l1 integer_ring v rad p, the radii   *)
(*    are \x. rh_activation_arch_radius (ra x), and the weight is the unit   *)
(*    ring_1 (rh_bose_weights a TT) (only labels and rows matter).           *)
(*  - Cold prices, product formula, places, samples: as in                   *)
(*    RH/rh_activation_arch_product_formula.ml.                              *)
(* The lemmas RH_ACTIVATION_ARCH_BOSE_... are auxiliary.                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
needs "RH/rh_pressure_bose_press.ml";;
needs "RH/rh_activation_arch_summable.ml";;
needs "RH/rh_activation_arch_product_formula.ml";;
needs "RH/rh_pressure_bose_coeff.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Absolute values on the integers, damping.                                 *)
(* ------------------------------------------------------------------------- *)

let rh_activation_arch_norm_integral = new_definition
 `rh_activation_arch_norm_integral (k:B ring) (w:B->real) =
    \n:int. w (ring_of_int k n)`;;

let RH_ACTIVATION_ARCH_NORM_INTEGRAL = prove
 (`!(k:B ring) w.
        number_field k /\ w IN infinite_places k
        ==> absolute_value integer_ring (rh_activation_arch_norm_integral k w)`,
  ASM_SMT_TAC[infinite_places; IN_IMAGE; COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE;
    NUMBER_FIELD_IMP_FIELD; number_field; absolute_value; rh_activation_arch_norm_integral;
    INTEGER_RING; RING_OF_INT_MUL; RING_OF_INT_ADD; RING_OF_INT; RING_OF_INT_EQ_0_CHAR_0]);;

let rh_activation_arch_damp = new_definition
 `rh_activation_arch_damp (TT:(A)rh_bose) (ra:idx->real) (rb:idx->real)
                          (c:real) =
    rh_bose_place TT
      (\x. rh_pair_mk (rh_pair_site (rh_bose_row TT x))
                      (rh_pair_b (rh_bose_row TT x) - c * ra x))
      (\j. rh_pair_mk (rh_pair_site (rh_bose_loc TT j))
                      (rh_pair_b (rh_bose_loc TT j) - c * rb j))`;;

(* ------------------------------------------------------------------------- *)
(* Product formula estimate for a Bose system with l1 budgets.               *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_ARCH_BOSE_SIGNAL_PRODUCT = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (J:B->bool) f l.
        FINITE J /\
        (!j. j IN J ==> f j IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        l IN Ls
        ==> ring_product (rh_signal_ring r Ls Xs) J f l =
            ring_product (poly_ring r Xs) J (\j. f j l)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FORALL_IN_INSERT; RH_SIGNAL_RING; POLY_RING;
    RESTRICTION; IN_ELIM_THM]);;

let RH_ACTIVATION_ARCH_BOSE_SIGNAL_POW = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) x n l.
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> ring_pow (rh_signal_ring r Ls Xs) x n l =
            ring_pow (poly_ring r Xs) ((x:idx->(idx->num)->A) l) n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; RH_SIGNAL_RING; POLY_RING; RESTRICTION]);;

let RH_ACTIVATION_ARCH_BOSE_CROSS_SUMMABLE = prove
 (`!(Ls:L->bool) (D:D->bool) (G:L#D->real^1).
        FINITE Ls /\ (!l. l IN Ls ==> family_summable D (\d. G (l,d)))
        ==> family_summable (Ls CROSS D) G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(Ls:L->bool) CROSS (D:D->bool) =
                UNIONS {IMAGE (\d. (l,d)) D | l IN Ls}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_UNIONS;
                EXISTS_IN_GSPEC; IN_IMAGE; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMMABLE_UNIONS THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[SET_RULE `{x:L | x IN s} = s`];
    ALL_TAC] THEN
  ASM_SMT_TAC[FAMILY_SUMMABLE_REINDEX; o_DEF]);;

let RH_ACTIVATION_ARCH_BOSE_DEGS_CROSS = prove
 (`!(Xs:idx->bool) (Is:idx->bool).
        rh_graded_degs Xs Is =
        {d | monomial_vars d SUBSET Xs} CROSS {k | monomial_vars k SUBSET Is}`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; rh_graded_degs;
              monomial_vars; SUBSET] THEN
  MESON_TAC[]);;

let RH_ACTIVATION_ARCH_BOSE_POWERS_APPLY = prove
 (`!(TT:(int)rh_bose) d l.
        rh_bose integer_ring TT /\ l IN rh_bose_l TT
        ==> poly_mul integer_ring (ring_1 (rh_bose_weights integer_ring TT) l)
              (rh_bose_powers integer_ring TT d l) =
            ring_product (poly_ring integer_ring (rh_bose_x TT)) (rh_bose_i TT)
              (\j. ring_pow (poly_ring integer_ring (rh_bose_x TT))
                     (rh_bose_tap TT j l) (d j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING; RESTRICTION] THEN
  SUBGOAL_THEN
   `rh_bose_powers integer_ring (TT:(int)rh_bose) d l IN
    ring_carrier (poly_ring integer_ring (rh_bose_x TT))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rh_bose_signals integer_ring (TT:(int)rh_bose)`;
                   `rh_bose_i (TT:(int)rh_bose)`;
                   `\i. ring_pow (rh_bose_signals integer_ring (TT:(int)rh_bose))
                          (rh_bose_tap TT i) (d i)`] RING_PRODUCT) THEN
    ASM_SIMP_TAC[rh_bose_powers; rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries integer_ring
      (rh_bose_powers integer_ring (TT:(int)rh_bose) d l)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `rh_bose_powers integer_ring (TT:(int)rh_bose) d l IN
      ring_carrier (poly_ring integer_ring (rh_bose_x TT))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_MUL_LID; rh_bose_powers] THEN
  ASM_SMT_TAC[RH_ACTIVATION_ARCH_BOSE_SIGNAL_PRODUCT;
    RING_POW; rh_bose; rh_bose_signals; RING_PRODUCT_EQ;
      RH_ACTIVATION_ARCH_BOSE_SIGNAL_POW]);;

let RH_ACTIVATION_ARCH_BOSE_LABEL_SUMMABLE = prove
 (`!(TT:(int)rh_bose) ra rb (k:B ring) w l.
        rh_bose integer_ring TT /\ FINITE (rh_bose_x TT) /\
        number_field k /\ w IN infinite_places k /\ l IN rh_bose_l TT /\
        (!j. j IN rh_bose_i TT
             ==> tr_mv_polynomial_l1 integer_ring
                   (rh_activation_arch_norm_integral k w)
                   (\x. rh_activation_arch_radius (ra x))
                   (rh_bose_tap TT j l) < exp(rb j))
        ==> family_summable (rh_graded_degs (rh_bose_x TT) (rh_bose_i TT))
              (\d. lift (w (ring_of_int k
                     (poly_mul integer_ring
                        (ring_1 (rh_bose_weights integer_ring TT) l)
                        (rh_bose_powers integer_ring TT (SND d) l) (FST d))) *
                         exp (--(sum (rh_bose_i TT) (\j. &(SND d j) * rb j) -
                                 sum (rh_bose_x TT) (\x. &(FST d x) * ra x)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `rh_activation_arch_norm_integral (k:B ring) w`;
                 `rh_bose_x (TT:(int)rh_bose)`; `rh_bose_i (TT:(int)rh_bose)`;
                 `ra:idx->real`; `rb:idx->real`;
                 `\j. rh_bose_tap (TT:(int)rh_bose) j l`]
         RH_ACTIVATION_ARCH_SUMMABLE_WEIGHTED) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_ARCH_NORM_INTEGRAL] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `rh_bose integer_ring (TT:(int)rh_bose)` THEN
    ASM_SIMP_TAC[rh_bose; rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_ACTIVATION_ARCH_BOSE_DEGS_CROSS; FAMILY_SUMMABLE_EQ;
    RH_ACTIVATION_ARCH_BOSE_POWERS_APPLY; rh_activation_arch_norm_integral]);;

let RH_ACTIVATION_ARCH_BOSE_FHOM = prove
 (`!(k:B ring) (a:A ring) i.
        ring_homomorphism (k,a) i
        ==> ring_homomorphism (integer_ring,a) (\n. i (ring_of_int k n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `k:B ring`; `a:A ring`; `ring_of_int (k:B ring)`;
                 `i:B->A`] RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; o_DEF]);;

let RH_ACTIVATION_ARCH_BOSE_WEIGHT_ONE_MAP = prove
 (`!(TT:(int)rh_bose) (a:A ring) h.
        ring_homomorphism (integer_ring,a) h
        ==> rh_bose_weight_map (rh_bose_l TT) h
              (ring_1 (rh_bose_weights integer_ring TT)) =
            ring_1 (rh_bose_weights a TT)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_weight_map; rh_bose_weights; RH_BOSE_WEIGHT_RING;
              RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[RESTRICTION; FUN_EQ_THM; o_THM; poly_1; poly_const; RING_HOMOMORPHISM_1;
    RING_HOMOMORPHISM_0]);;

let RH_ACTIVATION_ARCH_BOSE_DAMP = prove
 (`!(r:A ring) (kw:C ring) (TT:(A)rh_bose) ra rb c.
        rh_bose_label (rh_activation_arch_damp TT ra rb c) = rh_bose_label TT /\
        rh_bose_l (rh_activation_arch_damp TT ra rb c) = rh_bose_l TT /\
        rh_bose_x (rh_activation_arch_damp TT ra rb c) = rh_bose_x TT /\
        rh_bose_i (rh_activation_arch_damp TT ra rb c) = rh_bose_i TT /\
        rh_bose_tap (rh_activation_arch_damp TT ra rb c) = rh_bose_tap TT /\
        rh_bose_weights kw (rh_activation_arch_damp TT ra rb c) =
        rh_bose_weights kw TT /\
        rh_bose_powers r (rh_activation_arch_damp TT ra rb c) =
        rh_bose_powers r TT`,
  ASM_SIMP_TAC[rh_activation_arch_damp; rh_bose_place; rh_bose_label; rh_bose_l; rh_bose_x;
    rh_bose_i; rh_bose_tap; rh_bose_weights; FUN_EQ_THM; rh_bose_powers; rh_bose_signals]);;

let RH_ACTIVATION_ARCH_BOSE_SECTOR_VIEW = prove
 (`!(a:A ring) (TT:(int)rh_bose) ra rb c (f:int->A) t w w' n d.
        rh_bose integer_ring TT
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
   `(\x. rh_pair_site (RESTRICTION (rh_bose_x (TT:(int)rh_bose))
          (\x. rh_pair_mk (rh_pair_site (rh_bose_row TT x))
                          (rh_pair_b (rh_bose_row TT x) - c * ra x)) x)) =
    (\x. rh_pair_site (rh_bose_row TT x)) /\
    (\j. rh_pair_site (RESTRICTION (rh_bose_i (TT:(int)rh_bose))
          (\j. rh_pair_mk (rh_pair_site (rh_bose_loc TT j))
                          (rh_pair_b (rh_bose_loc TT j) - c * rb j)) j)) =
    (\j. rh_pair_site (rh_bose_loc TT j))`
  (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN CONJ_TAC THEN X_GEN_TAC `z:idx` THEN
  COND_CASES_TAC THEN REWRITE_TAC[RH_PAIR_MK_PROJ] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN ASM_SIMP_TAC[]);;

let RH_ACTIVATION_ARCH_BOSE_SUM_FILTER = prove
 (`!(s:A->bool) (m:A->num) (g:A->real).
        FINITE s
        ==> sum {i | i IN s /\ ~(m i = 0)} (\i. &(m i) * g i) =
            sum s (\i. &(m i) * g i)`,
  ASM_SMT_TAC[SUM_SUPERSET]);;

let RH_ACTIVATION_ARCH_BOSE_SCORE_DAMP = prove
 (`!(TT:(A)rh_bose) ra rb c t d.
        FINITE (rh_bose_i TT) /\ FINITE (rh_bose_x TT)
        ==> rh_bose_score TT t d -
            rh_bose_score (rh_activation_arch_damp TT ra rb c) t d =
            c * (sum (rh_bose_i TT) (\j. &(SND d j) * rb j) -
                 sum (rh_bose_x TT) (\x. &(FST d x) * ra x)) / t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_score; rh_activation_arch_damp; rh_bose_place;
    rh_bose_i; rh_bose_x; rh_bose_row; rh_bose_loc] THEN
  SUBGOAL_THEN
   `!(s:idx->bool) (m:idx->num) (p:idx->real^(2,1)finite_sum) (q:idx->real).
        FINITE s
        ==> sum {i | i IN s /\ ~(m i = 0)}
              (\i. &(m i) * rh_pair_b (RESTRICTION s
                     (\j. rh_pair_mk (rh_pair_site (p j)) (rh_pair_b (p j) - c * q j)) i)) =
            sum {i | i IN s /\ ~(m i = 0)} (\i. &(m i) * rh_pair_b (p i)) -
            c * sum s (\i. &(m i) * q i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RH_ACTIVATION_ARCH_BOSE_SUM_FILTER] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN
    SUBGOAL_THEN `FINITE {i | i IN s /\ ~((m:idx->num) i = 0)}` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_SMT_TAC[SUM_SUB; SUM_EQ; RESTRICTION; RH_PAIR_MK_PROJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `!a b c p q t. (a - b) / t - ((a - c * p) - (b - c * q)) / t = c *
    (p - q) / t`]);;

let RH_ACTIVATION_ARCH_PF_BOSE = prove
 (`!(TT:(int)rh_bose) (ra:idx->real) (rb:idx->real) (a:A ring)
    (H:plane_price) (k:B ring) (i:B->A).
        rh_bose integer_ring TT /\ FINITE (rh_bose_l TT) /\
        FINITE (rh_bose_x TT) /\
        number_field k /\ ring_homomorphism (k,a) i /\ rh_cold_price a H /\
        rh_cold_price_product_formula_at a H k i /\
        (!w j l. w IN infinite_places k /\ j IN rh_bose_i TT /\
                 l IN rh_bose_l TT
                 ==> tr_mv_polynomial_l1 integer_ring
                       (rh_activation_arch_norm_integral k w)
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
                       (rh_bose_map (rh_activation_arch_damp TT ra rb c)
                          (\n. i (ring_of_int k n)))
                       t (ring_1 (rh_bose_weights a TT))) H = lib_ereal r /\
                  (!v av price.
                     v IN s /\ rh_cold_price_sample a H k i tau v av price
                     ==> rh_graded_pressure a
                           (rh_bose_graded a
                              (rh_bose_map TT (\n. i (ring_of_int k n)))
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
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_ACTIVATION_ARCH_BOSE_FHOM) THEN
  ABBREV_TAC `f = \n. (i:B->A) (ring_of_int (k:B ring) n)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(int)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `H:plane_price`;
    `k:B ring`; `i:B->A`; `rh_bose_l (TT:(int)rh_bose)`;
    `rh_bose_x (TT:(int)rh_bose)`; `rh_bose_i (TT:(int)rh_bose)`;
    `\l d. poly_mul integer_ring
             (ring_1 (rh_bose_weights integer_ring (TT:(int)rh_bose)) l)
             (rh_bose_powers integer_ring TT (SND d) l) (FST d)`;
    `\d:(idx->num)#(idx->num).
        sum (rh_bose_i (TT:(int)rh_bose)) (\j. &(SND d j) * rb j) -
        sum (rh_bose_x TT) (\x. &(FST d x) * ra x)`]
    RH_ACTIVATION_ARCH_PF_PRESSURE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RH_GRADED_DEG_ADD_MONOIDAL; rh_graded_prod_op; rh_graded_fun_op;
        GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB; SUM_ADD;
        REAL_ARITH `!a b c d:real. (a + b) - (c + d) = a - c + b - d`];
      X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_ACTIVATION_ARCH_BOSE_CROSS_SUMMABLE THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RH_ACTIVATION_ARCH_BOSE_LABEL_SUMMABLE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (LABEL_TAC "C")) THEN EXISTS_TAC `C:real` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "C" (MP_TAC o SPECL
   [`s:(B->bool)->bool`; `M:real`; `tau':real`;
    `rh_bose_graded (a:A ring)
       (rh_bose_map (rh_activation_arch_damp (TT:(int)rh_bose) ra rb c) f) t
       (ring_1 (rh_bose_weights a TT))`;
    `rh_bose_graded (a:A ring) (rh_bose_map (TT:(int)rh_bose) f) t
       (ring_1 (rh_bose_weights a TT))`;
    `r:real`; `q:(B->bool)->(A->real)->plane_price->real`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rh_bose integer_ring (rh_activation_arch_damp (TT:(int)rh_bose) ra rb c)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_activation_arch_damp; RH_BOSE_PLACE]; ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_GRADED; RH_BOSE_MAP; rh_bose_map; rh_bose_l; rh_bose_label;
                  rh_bose_x; RH_ACTIVATION_ARCH_BOSE_DAMP];
      ASM_SMT_TAC[RH_BOSE_GRADED; RH_BOSE_MAP; rh_bose_map; rh_bose_l; rh_bose_label;
                  rh_bose_x];
      ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
      ASM_SMT_TAC[RH_ACTIVATION_ARCH_BOSE_SECTOR_VIEW];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM RH_ACTIVATION_ARCH_BOSE_WEIGHT_ONE_MAP] THEN
      MP_TAC(ISPECL [`integer_ring`; `a:A ring`;
        `rh_activation_arch_damp (TT:(int)rh_bose) ra rb c`; `f:int->A`; `t:real`;
        `ring_1 (rh_bose_weights integer_ring
           (rh_activation_arch_damp (TT:(int)rh_bose) ra rb c))`;
        `l:idx`; `d:(idx->num)#(idx->num)`] RH_BOSE_GRADED_MAP_COEFF) THEN
      ASM_REWRITE_TAC[RH_ACTIVATION_ARCH_BOSE_DAMP; RING_1; RH_BOSE_GRADED_COEFF] THEN
      EXPAND_TAC "f" THEN REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM RH_ACTIVATION_ARCH_BOSE_WEIGHT_ONE_MAP] THEN
      ASM_SMT_TAC[RH_BOSE_GRADED_MAP_COEFF; RING_1; RH_BOSE_GRADED_COEFF];
      X_GEN_TAC `d:(idx->num)#(idx->num)` THEN DISCH_TAC THEN
      REWRITE_TAC[rh_bose_graded; rh_graded_score] THEN
      SUBGOAL_THEN `!(TT':(int)rh_bose) (h:int->A).
                      rh_bose_score (rh_bose_map TT' h) t = rh_bose_score TT' t`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[rh_bose_score; rh_bose_map; rh_bose_i; rh_bose_x; rh_bose_row;
                    rh_bose_loc; FUN_EQ_THM];
        ALL_TAC] THEN
      ASM_SMT_TAC[RH_ACTIVATION_ARCH_BOSE_SCORE_DAMP]] THEN
    ASM_SMT_TAC[rh_graded_l; rh_bose_graded; rh_graded_label; rh_graded_x; rh_graded_i;
      rh_bose_map; rh_bose_label; rh_bose_x; rh_bose_i; rh_bose_l;
      RH_ACTIVATION_ARCH_BOSE_DAMP];
    REWRITE_TAC[]]);;
