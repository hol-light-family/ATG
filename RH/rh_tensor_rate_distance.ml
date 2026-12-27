(* ========================================================================= *)
(* Prices of placements. The wire distance of a tensor price is a            *)
(* pseudometric; base change of sums of tensors; the cost laws of all rate   *)
(* systems (through a tensor price over a larger field).                     *)
(*                                                                           *)
(*   RH_TENSOR_RATE_PLACEMENT_METRIC_D_SELF, _TRIANGLE                       *)
(*                                  the pseudometric                         *)
(*   RH_TENSOR_RATE_BASE_SUM        base change of sums                      *)
(*   RH_TENSOR_RATE_DISTANCE_LIFT   what a price lift over a field l gives   *)
(*                                  for the rates: distance, widths, values  *)
(*                                  and zero tests at raw tensors and sums   *)
(*   RH_TENSOR_RATE_RATES_RULES     the cost laws of a rate system           *)
(*                                                                           *)
(* Encoding (RH/rh_tensor_rate_placement.ml and                              *)
(* Tensor/rh_tensor_rate_base_change.ml).                                    *)
(* - A price is tr_schanuel_tensor_price_is_price k p, with field k; its     *)
(*   wire distance is tr_schanuel_tensor_price_price_d k p.                  *)
(* - RH_TENSOR_RATE_BASE_SUM: the index set J is a finite set of any type;   *)
(*   the sum of the tensors t j is \x. ring_sum k J (\j. t j x), and sg is   *)
(*   applied to t j as \x. sg (t j x).                                       *)
(* - RH_TENSOR_RATE_RATES_RULES: a rate system is                            *)
(*   rh_tensor_rate_is_rates k (:S) p, and its cost laws are                 *)
(*   rh_tensor_rate_placement_rules k p.                                     *)
(* - RH_TENSOR_RATE_RATES_RULES is RH_TENSOR_RATE_DISTANCE_LIFT_RULES (the   *)
(*   cost laws from a price lift over a field l of any type) at the big      *)
(*   field of RH_TENSOR_RATE_RATES_BIG.                                      *)
(* - The other lemmas RH_TENSOR_RATE_DISTANCE_... are internal; the base     *)
(*   change of a raw tensor is taken from                                    *)
(*   TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ                                   *)
(*   (Tensor/tr_schanuel_tensor_price_tensor.ml).                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/metric.ml";;
needs "RH/rh_tensor_rate_placement.ml";;
needs "RH/rh_tensor_rate_restriction.ml";;
needs "Tensor/rh_tensor_rate_base_change.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The wire pseudometric of a price.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_PLACEMENT_METRIC_D_SELF = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) a.
        field k /\ tr_schanuel_tensor_price_is_price k p
        ==> tr_schanuel_tensor_price_price_d k p a a = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_d] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
                 `tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (tr_schanuel_tensor_price_raw_edge k (a:S) a (ixnums 2))`; `a:S`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_FIX; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_LABEL;
    TR_BASIC_FINITE_IXNUMS; TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_LABEL; FINITE_BOOL; IN_IMAGE]);;

let RH_TENSOR_RATE_PLACEMENT_METRIC_TRIANGLE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) a b c.
        field k /\ tr_schanuel_tensor_price_is_price k p
        ==> tr_schanuel_tensor_price_price_d k p a c <=
            tr_schanuel_tensor_price_price_d k p a b +
            tr_schanuel_tensor_price_price_d k p b c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_d] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:S`; `b:S`; `c:S`; `ixnums 2`] o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2 o REWRITE_RULE[rh_tensor_rate_wiring] o MATCH_MP RH_TENSOR_RATE_WIRING) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2; TR_SCHANUEL_TENSOR_PRICE_PRICE_RES;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE]);;

(* ------------------------------------------------------------------------- *)
(* Base change of sums.                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_BASE_SUM = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (L:(S)layout) (J:C->bool)
    (t:C->idx->A).
        field k /\ field l /\ ring_homomorphism (k,l) sg /\ FINITE J /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k)
        ==> tr_schanuel_tensor_price_obj_base l sg
              (tr_schanuel_tensor_price_raw_obj k
                 (L,\x. ring_sum k J (\j. t j x))) =
            tr_schanuel_tensor_price_raw_obj l
              (L,\x. ring_sum l J (\j. sg (t j x)))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ; tr_schanuel_tensor_price_raw; RING_SUM;
    tr_schanuel_tensor_price_raw_base; TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR;
    RING_HOMOMORPHISM_SUM; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Cost laws of rate systems.                                                *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_DISTANCE_RELAY = prove
 (`!(k:A ring) (t:idx->A) (L:(S)layout) (M:(S)layout) (Is:B->bool)
    (c:B->idx->idx) a b (Y:B->idx->bool).
        field k /\ tr_tensor_layout_fmt M = tr_tensor_layout_fmt L /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        FINITE Is /\ (!i. i IN Is ==> FINITE (Y i)) /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L ==> c i x IN Y i) /\
        (!i. i IN Is ==> tr_tensor_layout_at L (b i) (c i)) /\
        (!i. i IN Is ==> tr_tensor_layout_at M (a i) (c i)) /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
               (!i. i IN Is ==> c i x = c i y)
               ==> x = y)
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_raw_obj k (L,t))
                 (tr_schanuel_tensor_price_obj_product k Is
                    (\i. tr_schanuel_tensor_price_raw_obj k
                           (tr_schanuel_tensor_price_raw_edge k (a i) (b i) (Y i)))))
              (tr_schanuel_tensor_price_raw_obj k (M,t))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW;
    GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW;
    tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; tr_schanuel_tensor_price_raw_pi;
              tr_schanuel_tensor_price_raw_edge] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC
   `\y. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
          (\z. ring_mul k
                 (tr_tensor_tmul k (t:idx->A)
                    (tr_tensor_tpi k (Is:B->bool) (\i. tr_tensor_wire k))
                    ((\p. ixpair (ixsnd p)
                            (ixfun Is (\i. ixpair ((c:B->idx->idx) i (ixfst p))
                                                  (c i (ixsnd p))))) (ixpair y z)))
                 ((\p:idx. ring_1 k) (ixpair y z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_PULL_CONTRACT THEN CONJ_TAC THENL
     [REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
                   TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR] THEN
      ASM_SMT_TAC[RING_MUL; RING_PRODUCT; TR_TENSOR_TPI_APPLY];
      ALL_TAC] THEN
    SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; RING_1] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_layout_wire] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
      EXISTS_TAC `M:(S)layout` THEN REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST];
      MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
      EXISTS_TAC `L:(S)layout` THEN REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND]] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_LOCAL_ATOM THEN ASM_SIMP_TAC[];
    ALL_TAC]
 THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY] THEN
  ASM_SIMP_TAC[TR_TENSOR_TPI_APPLY; TR_TENSOR_WIRE_APPLY;
    TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_SINGLE THEN EXISTS_TAC `y:idx` THEN
  ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_0]);;

let RH_TENSOR_RATE_DISTANCE_EDGE_LE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) a b (X:idx->bool).
        tr_schanuel_tensor_price_is_price k p /\ FINITE X
        ==> p (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k a b X)) =
            tr_schanuel_tensor_price_price_d k p a b * tr_tensor_bits X`,
  ASM_SMT_TAC[tr_tensor_bits; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF;
    tr_schanuel_tensor_price_raw_edge; TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IN_IXPROD;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_EDGE]);;

let RH_TENSOR_RATE_DISTANCE_MOVE_LE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:idx->bool) (D:idx->idx->bool)
    (t:idx->A) (f:idx->S) (g:idx->S).
     tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\
     (!i. i IN Is ==> FINITE (D i)) /\
     (!x. x IN ixpi Is D ==> t x IN ring_carrier k)
     ==> p (rh_tensor_rate_deployed k Is D t f) <=
         p (rh_tensor_rate_deployed k Is D t g) +
         sum Is (\i. tr_schanuel_tensor_price_price_d k p (f i) (g i) *
                     tr_tensor_bits (D i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  REWRITE_TAC[rh_tensor_rate_deployed] THEN
  ABBREV_TAC `L = tr_tensor_layout_pi (Is:idx->bool)
                    (\i. tr_tensor_layout_atom ((g:idx->S) i) ((D:idx->idx->bool) i))` THEN
  ABBREV_TAC `M = tr_tensor_layout_pi (Is:idx->bool)
                    (\i. tr_tensor_layout_atom ((f:idx->S) i) ((D:idx->idx->bool) i))` THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt (L:(S)layout) = ixpi Is (D:idx->idx->bool) /\
    tr_tensor_layout_fmt (M:(S)layout) = ixpi Is D /\
    (!s x y. tr_tensor_layout_rel L s x y <=>
             x IN ixpi Is D /\ y IN ixpi Is D /\
             (!i. i IN Is /\ s = (g:idx->S) i ==> ixapp Is x i = ixapp Is y i)) /\
    (!s x y. tr_tensor_layout_rel M s x y <=>
             x IN ixpi Is D /\ y IN ixpi Is D /\
             (!i. i IN Is /\ s = (f:idx->S) i ==> ixapp Is x i = ixapp Is y i))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "M"] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_ATOM] THEN
    ASM_SMT_TAC[TR_BASIC_IXPI_EQ; TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:idx->A`; `L:(S)layout`; `M:(S)layout`;
                 `Is:idx->bool`; `\i:idx x:idx. ixapp (Is:idx->bool) x i`;
                 `f:idx->S`; `g:idx->S`; `D:idx->idx->bool`]
    RH_TENSOR_RATE_DISTANCE_RELAY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_at; TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_IXPI_EXT];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:(S)layout#(idx->A)->real` o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
   TR_SCHANUEL_TENSOR_PRICE_PRICE_RES)) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
               tr_schanuel_tensor_price_raw] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE o
    rand o lhand o snd) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
               tr_schanuel_tensor_price_raw] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= s ==> x <= a + b ==> y <= x ==> y <= a + s`) THEN
  TRANS_TAC REAL_LE_TRANS `sum (Is:idx->bool) (\i. (p:(S)layout#(idx->A)->real)
    (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_edge k ((f:idx->S) i)
    ((g:idx->S) i) ((D:idx->idx->bool) i))))` THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PROD_LE; SUM_EQ; RH_TENSOR_RATE_DISTANCE_EDGE_LE;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN]);;

let RH_TENSOR_RATE_DISTANCE_MOVE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:idx->bool) (D:idx->idx->bool)
    (t:idx->A) (f:idx->S) (g:idx->S).
     tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\
     (!i. i IN Is ==> FINITE (D i)) /\
     (!x. x IN ixpi Is D ==> t x IN ring_carrier k)
     ==> abs(p (rh_tensor_rate_deployed k Is D t f) -
             p (rh_tensor_rate_deployed k Is D t g)) <=
         sum Is (\i. tr_schanuel_tensor_price_price_d k p (f i) (g i) *
                     tr_tensor_bits (D i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_DISTANCE_MOVE_LE) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `Is:idx->bool`;
                 `D:idx->idx->bool`; `t:idx->A`; `g:idx->S`; `f:idx->S`]
    RH_TENSOR_RATE_DISTANCE_MOVE_LE) THEN
  ASM_SMT_TAC[SUM_EQ; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM]);;

let RH_TENSOR_RATE_DISTANCE_SOFT_EQ_CONGR = prove
 (`!(J:B->bool) w y (x:B->real) x'.
        (!j. j IN J ==> x j = x' j)
        ==> (rh_tensor_rate_soft_eq J w y x <=> rh_tensor_rate_soft_eq J w y x')`,
  ASM_SMT_TAC[rh_tensor_rate_soft_eq; SUM_EQ]);;

(* The transfer along a lift: a price q over a field l that lifts the rates  *)
(* p gives the distance, the widths and the values of p at raw tensors and   *)
(* at their sums (with the zero tests).                                      *)

let RH_TENSOR_RATE_DISTANCE_LIFT = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (p:(S)layout#(idx->A)->real) q.
        rh_tensor_rate_price_lift k l sg (:S) p q /\
        field k /\ field l /\ ring_homomorphism (k,l) sg
        ==> tr_schanuel_tensor_price_is_price l q /\
            (!x. x IN ring_carrier k ==> sg x IN ring_carrier l) /\
            (!a b. rh_tensor_rate_rates_d k p a b =
                   tr_schanuel_tensor_price_price_d l q a b) /\
            (!(Is:idx->bool) f.
                FINITE Is
                ==> rh_tensor_rate_rates_width k p Is f =
                    tr_schanuel_tensor_price_price_width l q Is f) /\
            (!L t. (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k)
                   ==> p (tr_schanuel_tensor_price_raw_obj k (L,t)) =
                       q (tr_schanuel_tensor_price_raw_obj l (L,\x. sg (t x))) /\
                       (tr_schanuel_tensor_price_raw_obj l (L,\x. sg (t x)) =
                        tr_schanuel_tensor_price_obj_zero l <=>
                        tr_schanuel_tensor_price_raw_obj k (L,t) =
                        tr_schanuel_tensor_price_obj_zero k)) /\
            (!L (J:idx->bool) t.
                FINITE J /\
                (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k)
                ==> p (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))) =
                    q (tr_schanuel_tensor_price_raw_obj l
                         (L,\x. ring_sum l J (\j. sg (t j x)))) /\
                    (tr_schanuel_tensor_price_raw_obj l
                       (L,\x. ring_sum l J (\j. sg (t j x))) =
                     tr_schanuel_tensor_price_obj_zero l <=>
                     tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x)) =
                     tr_schanuel_tensor_price_obj_zero k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC
    (REWRITE_RULE[rh_tensor_rate_price_lift; RH_TENSOR_RATE_OBJS_UNIV] th))
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!r. tr_schanuel_tensor_price_raw (k:A ring) (r:(S)layout#(idx->A))
        ==> p (tr_schanuel_tensor_price_raw_obj k r) =
            (q:(S)layout#(idx->B)->real)
              (tr_schanuel_tensor_price_raw_obj l (tr_schanuel_tensor_price_raw_base sg r)) /\
            (tr_schanuel_tensor_price_raw_obj l (tr_schanuel_tensor_price_raw_base sg r) =
             tr_schanuel_tensor_price_obj_zero l <=>
             tr_schanuel_tensor_price_raw_obj k r = tr_schanuel_tensor_price_obj_zero k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ_ZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM; SUBSET; IN_IMAGE];
    ASM_SMT_TAC[RH_TENSOR_RATE_PRICE_LIFT_D];
    ASM_SMT_TAC[RH_TENSOR_RATE_PRICE_LIFT_WIDTH];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(L:(S)layout),(t:idx->A)`) THEN
    ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw; tr_schanuel_tensor_price_raw_base];
    ASM_SMT_TAC[tr_schanuel_tensor_price_raw; RING_SUM; RH_TENSOR_RATE_BASE_SUM;
      TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ]]);;

let RH_TENSOR_RATE_DISTANCE_LIFT_RULES = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (p:(S)layout#(idx->A)->real) q.
        rh_tensor_rate_price_lift k l sg (:S) p q /\
        field k /\ field l /\ ring_homomorphism (k,l) sg
        ==> rh_tensor_rate_placement_rules k p`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP RH_TENSOR_RATE_DISTANCE_LIFT th)) THEN
  SUBGOAL_THEN
   `!f. rh_tensor_rate_rates_width k (p:(S)layout#(idx->A)->real) (:bool) f =
        tr_schanuel_tensor_price_price_width l (q:(S)layout#(idx->B)->real) (:bool) f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_PRICE_LIFT_WIDTH; FINITE_BOOL]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_tensor_rate_placement_rules; rh_tensor_rate_rates_rho] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_PLACEMENT_METRIC_D_SELF];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG];
    ASM_SMT_TAC[RH_TENSOR_RATE_PLACEMENT_METRIC_TRIANGLE];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO];
    ASM_SMT_TAC[rh_tensor_rate_price_lift; RH_TENSOR_RATE_OBJS_UNIV;
      TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; RH_TENSOR_RATE_BASE_CHANGE_OBJ_BASE_LABEL;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL];
    ASM_SMT_TAC[rh_tensor_rate_price_lift; RH_TENSOR_RATE_OBJS_UNIV;
      TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_MASK_EDGE_BASE;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_EDGE];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM; tr_schanuel_tensor_price_price_d;
      tr_schanuel_tensor_price_price_width; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_LABEL;
      TR_BASIC_FINITE_IXNUMS];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_WIDTH];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[tr_schanuel_tensor_price_price_width; tr_schanuel_tensor_price_price_d] THEN
    W(MP_TAC o PART_MATCH (rand o rand) (ISPECL
      [`l:B ring`; `q:(S)layout#(idx->B)->real`; `J:idx->bool`]
      TR_SCHANUEL_TENSOR_PRICE_PRICE_PROD_LE) o rand o snd) THEN
    ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= z ==> x <= z`) THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_RES THEN EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN;
                 TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN;
                 TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o REWRITE_RULE[rh_tensor_rate_wiring] o
      MATCH_MP RH_TENSOR_RATE_WIRING) THEN
    ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2];
    REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_deployed] THEN
    SUBGOAL_THEN
     `!h:idx->S. tr_tensor_layout_fmt
                   (tr_tensor_layout_pi (Is:idx->bool)
                      (\i. tr_tensor_layout_atom (h i) ((D:idx->idx->bool) i))) =
                 ixpi Is D`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXPI_EQ; TR_TENSOR_LAYOUT_REL_ATOM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[rh_tensor_rate_deployed] RH_TENSOR_RATE_DISTANCE_MOVE) THEN
    ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `q:(S)layout#(idx->B)->real`; `L:(S)layout`; `J:idx->bool`;
                   `\j x. (sg:A->B) ((t:idx->idx->A) j x)`; `Is:idx->bool`; `f:idx->S`]
      TR_SCHANUEL_TENSOR_PRICE_PRICE_SUM_HIT) THEN
    ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE] THEN
    ASM_SMT_TAC[RING_SUM_CLAUSES; RING_HOMOMORPHISM_0];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `q:(S)layout#(idx->B)->real`; `Is:idx->bool`; `f:idx->S`;
                   `J:idx->bool`; `L:(S)layout`; `\j x. (sg:A->B) ((t:idx->idx->A) j x)`]
      RH_TENSOR_RATE_FULL_DIRECT) THEN
    ASM_SMT_TAC[tr_schanuel_tensor_price_price_rho; rh_tensor_rate_reads; RING_HOMOMORPHISM_0;
      RH_TENSOR_RATE_DISTANCE_SOFT_EQ_CONGR]]);;

let RH_TENSOR_RATE_RATES_RULES = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        field k /\ rh_tensor_rate_is_rates k (:S) p
        ==> rh_tensor_rate_placement_rules k p`,
  ASM_SMT_TAC[RH_TENSOR_RATE_RATES_BIG; RH_TENSOR_RATE_DISTANCE_LIFT_RULES]);;
