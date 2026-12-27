(* ========================================================================= *)
(* The internal axiomatic interface for parts (1) and (2) of the theorem on  *)
(* the radial probe rules of the ERH paper: costs of probe requests and the  *)
(* resulting state of knowledge (a depth model for every batch), with the    *)
(* convexity bound for probing a vector at varying common scales;            *)
(* increments for bands of probes at one profile                             *)
(* (RH_PROBES_TARIFF_INC_BAND).                                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Views on the plane: the view is Tv:(real^2)view                        *)
(*    (Tensor/rh_price_view_defs.ml; T is a HOL constant); the labels are    *)
(*    its carrier Es = rh_view_carrier Tv, the signals with values in Z/q    *)
(*    are x:idx->int in the signal ring rh_probes_signal_ring q Es           *)
(*    (RH/rh_reflection_probes_depth.ml). The holding relation at the        *)
(*    center is rh_view_holds (rh_view_center Tv) V x                        *)
(*    (RH/rh_label_holds.ml).                                                *)
(*  - Batches, probes, good batches and single bands: rh_probes_batch q Es,  *)
(*    rh_probes_is_probe, rh_probes_good, rh_probes_single_band              *)
(*    (RH/rh_reflection_probes_batch.ml); the component signal of a band     *)
(*    at a is RESTRICTION Es (\e. x e a).                                    *)
(*  - A depth model is given by the polymorphic predicate                    *)
(*    rh_probes_depth q Es r iota has (RH/rh_reflection_probes_depth.ml).    *)
(*    A tariff is given by the polymorphic predicate                         *)
(*    rh_probes_tariff q Tv dr di dh cost on its data: the depth model of a  *)
(*    batch X is (dr X, di X, dh X) (its ring, its interpretation and its    *)
(*    relation has), all on one type A; cost is a real function of batches.  *)
(*    The conjuncts are, in order: the typing (each (dr X, di X, dh X) is a  *)
(*    depth model) and the laws of requests, of what holds at the center,    *)
(*    of persistence, of the empty batch, of monotonicity, of the increment  *)
(*    and of convexity.                                                      *)
(*  - The law of convexity quantifies over index sets Is:num->bool with      *)
(*    FINITE Is (single bands of any finite family are single bands of a     *)
(*    family indexed by num). RH_PROBES_TARIFF_INC_BAND and                  *)
(*    RH_PROBES_TARIFF_REQUEST_BAND take an index set of any type I.         *)
(*  - The integral against the radial measure is rh_radial_integral          *)
(*    (RH/rh_angular_defs.ml); that g is measurable is                       *)
(*    (lift o g) measurable_on (:real^2); convexity is real_convex_on the    *)
(*    open half line (the set of t with 0 < t); the profile f scaled by t    *)
(*    is rh_pl_smul t f; the number of the probes of a band is CARD Is.      *)
(*  - The signals x in the laws of what holds, of persistence and of the     *)
(*    increment are in the signal ring; the values of band signals are       *)
(*    residues on Es; batches are in rh_probes_batch q Es.                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_depth.ml";;
needs "RH/rh_reflection_probes_batch.ml";;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_angular_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_probes_tariff = new_definition
 `rh_probes_tariff (q:num) (Tv:(real^2)view)
                   (dr:(((idx->int)#pl)->bool)->A ring)
                   (di:(((idx->int)#pl)->bool)->(idx->int)->A)
                   (dh:(((idx->int)#pl)->bool)->A->(real^2->real)->bool)
                   (cost:(((idx->int)#pl)->bool)->real) <=>
    (!X. X IN rh_probes_batch q (rh_view_carrier Tv)
         ==> rh_probes_depth q (rh_view_carrier Tv) (dr X) (di X) (dh X)) /\
    (!X x f. X IN rh_probes_batch q (rh_view_carrier Tv) /\ (x,f) IN X
             ==> dh X (di X x) (rh_pl_fun f)) /\
    (!X V x. X IN rh_probes_batch q (rh_view_carrier Tv) /\
             x IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv)) /\
             rh_view_holds (rh_view_center Tv) V x
             ==> dh X (di X x) (\P. V dot P)) /\
    (!X Y x g. X IN rh_probes_batch q (rh_view_carrier Tv) /\
               Y IN rh_probes_batch q (rh_view_carrier Tv) /\ X SUBSET Y /\
               x IN
               ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv)) /\
               dh X (di X x) g
               ==> dh Y (di Y x) g) /\
    cost {} = &0 /\
    (!X Y. Y IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good Y /\
           X SUBSET Y
           ==> cost X <= cost Y) /\
    (!X x f g. X IN rh_probes_batch q (rh_view_carrier Tv) /\
               rh_probes_good X /\
               rh_probes_is_probe f /\
               x IN
               ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv)) /\
               (lift o g) measurable_on (:real^2) /\ (!P. &0 <= g P) /\
               dh X (di X x) g
               ==> cost ((x,f) INSERT X) <=
                   cost X +
                   rh_radial_integral (\P. max (rh_pl_fun f P - g P) (&0))) /\
    (!X f (Is:num->bool) x.
        X IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good X /\
        rh_probes_is_probe f /\ FINITE Is /\
        (!e a. e IN rh_view_carrier Tv /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q))
        ==> (\t. cost (X UNION
                       rh_probes_single_band (rh_view_carrier Tv) Is x
                         (rh_pl_smul t f)))
            real_convex_on {t | &0 < t})`;;

let RH_PROBES_TARIFF_SIGNAL_LEMMA = prove
 (`!q (Es:idx->bool) (Is:I->bool) (x:idx->I->int) a.
        (!e a. e IN Es /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q)) /\
        a IN Is
        ==> RESTRICTION Es (\e. x e a) IN
            ring_carrier (rh_probes_signal_ring q Es)`,
  SIMP_TAC[rh_probes_signal_ring; PRODUCT_RING; cartesian_product; IN_ELIM_THM;
    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION]);;

let RH_PROBES_TARIFF_BATCH_LEMMA = prove
 (`!q (Es:idx->bool) X (s:I->bool) (z:I->idx->int) (f:pl).
        X IN rh_probes_batch q Es /\
        (!a. a IN s ==> z a IN ring_carrier (rh_probes_signal_ring q Es))
        ==> X UNION IMAGE (\a. (z a,f)) s IN rh_probes_batch q Es`,
  REWRITE_TAC[rh_probes_batch; IN_ELIM_THM; IN_UNION; IN_IMAGE;
              rh_probes_signal_ring] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let RH_PROBES_TARIFF_FIELDS = prove
 (`!q (Tv:(real^2)view) (dr:(((idx->int)#pl)->bool)->A ring) di dh cost.
        rh_probes_tariff q Tv dr di dh cost
        ==> (!X Y x g. X IN rh_probes_batch q (rh_view_carrier Tv) /\
                       Y IN rh_probes_batch q (rh_view_carrier Tv) /\
                       X SUBSET Y /\
                       x IN ring_carrier
                              (rh_probes_signal_ring q (rh_view_carrier Tv)) /\
                       dh X (di X x) g
                       ==> dh Y (di Y x) g) /\
            (!X x f g. X IN rh_probes_batch q (rh_view_carrier Tv) /\
                       rh_probes_good X /\ rh_probes_is_probe f /\
                       x IN ring_carrier
                              (rh_probes_signal_ring q (rh_view_carrier Tv)) /\
                       (lift o g) measurable_on (:real^2) /\
                       (!P. &0 <= g P) /\ dh X (di X x) g
                       ==> cost ((x,f) INSERT X) <=
                           cost X +
                           rh_radial_integral
                             (\P. max (rh_pl_fun f P - g P) (&0)))`,
  ASM_SMT_TAC[rh_probes_tariff]);;

let RH_PROBES_TARIFF_INC_BAND_LEMMA = prove
 (`!q (Tv:(real^2)view) (dr:(((idx->int)#pl)->bool)->A ring) di dh cost X f g
    (Is:I->bool) x.
        rh_probes_tariff q Tv dr di dh cost /\
        X IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good X /\
        rh_probes_is_probe f /\
        (!e a. e IN rh_view_carrier Tv /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q)) /\
        (lift o g) measurable_on (:real^2) /\ (!P. &0 <= g P) /\
        (!a. a IN Is
             ==> dh X (di X (RESTRICTION (rh_view_carrier Tv) (\e. x e a))) g)
        ==> !s. FINITE s /\ s SUBSET Is
                ==> cost (X UNION
                          IMAGE (\a. (RESTRICTION (rh_view_carrier Tv)
                                                  (\e. x e a),f)) s) <=
                    cost X +
                    &(CARD s) *
                    rh_radial_integral (\P. max (rh_pl_fun f P - g P) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PROBES_TARIFF_FIELDS) THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNION_EMPTY; CARD_CLAUSES; REAL_MUL_LZERO;
              REAL_ADD_RID; REAL_LE_REFL] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `s:I->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CARD_CLAUSES; GSYM REAL_OF_NUM_SUC;
    SET_RULE `(X:A->bool) UNION (a INSERT t) = a INSERT (X UNION t)`] THEN
  MP_TAC(ISPECL [`q:num`; `rh_view_carrier (Tv:(real^2)view)`;
                 `X:((idx->int)#pl)->bool`; `s:I->bool`;
                 `\b. RESTRICTION (rh_view_carrier (Tv:(real^2)view))
                                  (\e. (x:idx->I->int) e b)`;
                 `f:pl`] RH_PROBES_TARIFF_BATCH_LEMMA) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RH_PROBES_TARIFF_SIGNAL_LEMMA]; REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `cost (X UNION IMAGE (\a. (RESTRICTION (rh_view_carrier
    (Tv:(real^2)view)) (\e. (x:idx->I->int) e a),f:pl)) s) + rh_radial_integral (\P.
    max (rh_pl_fun f P - (g:real^2->real) P) (&0))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th) THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_PROBES_GOOD_UNION; rh_probes_good; FINITE_IMAGE;
      FORALL_IN_IMAGE];
    ASM_SMT_TAC[RH_PROBES_TARIFF_SIGNAL_LEMMA]]);;

let RH_PROBES_TARIFF_INC_BAND = prove
 (`!q (Tv:(real^2)view) (dr:(((idx->int)#pl)->bool)->A ring) di dh cost X f g
    (Is:I->bool) x.
        rh_probes_tariff q Tv dr di dh cost /\
        X IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good X /\
        rh_probes_is_probe f /\ FINITE Is /\
        (!e a. e IN rh_view_carrier Tv /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q)) /\
        (lift o g) measurable_on (:real^2) /\ (!P. &0 <= g P) /\
        (!a. a IN Is
             ==> dh X (di X (RESTRICTION (rh_view_carrier Tv) (\e. x e a))) g)
        ==> cost (X UNION rh_probes_single_band (rh_view_carrier Tv) Is x f) <=
            cost X +
            &(CARD Is) *
            rh_radial_integral (\P. max (rh_pl_fun f P - g P) (&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_single_band] THEN
  MP_TAC(SPEC_ALL RH_PROBES_TARIFF_INC_BAND_LEMMA) THEN
  ASM_SMT_TAC[]);;

let RH_PROBES_TARIFF_REQUEST_BAND = prove
 (`!q (Tv:(real^2)view) (dr:(((idx->int)#pl)->bool)->A ring) di dh cost X f
    (Is:I->bool) x a.
        rh_probes_tariff q Tv dr di dh cost /\
        X IN rh_probes_batch q (rh_view_carrier Tv) /\
        rh_probes_single_band (rh_view_carrier Tv) Is x f SUBSET X /\ a IN Is
        ==> dh X (di X (RESTRICTION (rh_view_carrier Tv) (\e. x e a)))
               (rh_pl_fun f)`,
  ASM_SIMP_TAC[rh_probes_tariff; SUBSET; RH_PROBES_SINGLE_BAND_MEM]);;
