(* ========================================================================= *)
(* Price models: a plane price for an absolute value with value group all    *)
(* positive reals, bundled with its field, and the ring of integers.         *)
(*                                                                           *)
(*   beal_cone_price_model L           L is a price model (validity)         *)
(*   beal_cone_pm_ring L               the field                             *)
(*   beal_cone_pm_av L                 the absolute value                    *)
(*   beal_cone_pm_price L              the value function of the price       *)
(*   beal_cone_pm_int L                the integers (the carrier)            *)
(*   beal_cone_pm_int_ring L           the integers as a ring                *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml).                        *)
(* - A price model is a triple L = (k,v,P): the field k:A ring, the absolute *)
(*   value v:A->real and the value function P of a plane price, with the     *)
(*   validity predicate beal_cone_price_model (rh_plane_price k v P, and     *)
(*   every positive real is a value of v). A family of price models is a     *)
(*   family of triples on one type A, as the families of fields of           *)
(*   Tensor/rh_price_limit.ml.                                               *)
(* - The integers are the set beal_cone_pm_int L (a subring:                 *)
(*   BEAL_CONE_PM_INT_SUBRING); as a ring of scalars they are                *)
(*   beal_cone_pm_int_ring L = subring_generated k (int).                    *)
(* - What the later files need of a price model stands here once:            *)
(*   BEAL_CONE_SLIDE_AV (its ring is a field with an absolute value that is  *)
(*   1 at 1, and 1 is not 0) and BEAL_CONE_ORDINARY_FLEX (its price is a     *)
(*   flexible price and a price).                                            *)
(* Inputs: Tensor/rh_price_defs.ml (rh_plane_price) through                  *)
(* Beal/beal_prelude.ml.                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The type of a price model: beal_pm over the type variable A, beal_pmb     *)
(* over B.                                                                   *)
new_type_abbrev("beal_pm",
 `:(A ring)#(A->real)#((real^2)layout->(idx->A)->real option)`);;
new_type_abbrev("beal_pmb",
 `:(B ring)#(B->real)#((real^2)layout->(idx->B)->real option)`);;

let beal_cone_pm_ring = new_definition
 `beal_cone_pm_ring
    (L:beal_pm) = FST L`;;

let beal_cone_pm_av = new_definition
 `beal_cone_pm_av
    (L:beal_pm) =
    FST(SND L)`;;

let beal_cone_pm_price = new_definition
 `beal_cone_pm_price
    (L:beal_pm) =
    SND(SND L)`;;

(* A price model: a plane price with absolute value onto the positive reals *)
let beal_cone_price_model = new_definition
 `beal_cone_price_model
    (L:beal_pm) <=>
    rh_plane_price (beal_cone_pm_ring L) (beal_cone_pm_av L)
                   (beal_cone_pm_price L) /\
    (!x. &0 < x
         ==> ?a. a IN ring_carrier (beal_cone_pm_ring L) /\
                 beal_cone_pm_av L a = x)`;;

let beal_cone_pm_int = new_definition
 `beal_cone_pm_int
    (L:beal_pm) =
    {a | a IN ring_carrier (beal_cone_pm_ring L) /\
         beal_cone_pm_av L a <= &1}`;;

let beal_cone_pm_int_ring = new_definition
 `beal_cone_pm_int_ring
    (L:beal_pm) =
    subring_generated (beal_cone_pm_ring L) (beal_cone_pm_int L)`;;

(* Consequences of the validity predicate *)
let BEAL_CONE_PM_PLANE_PRICE = prove
 (`!L:beal_pm.
        beal_cone_price_model L
        ==> rh_plane_price (beal_cone_pm_ring L) (beal_cone_pm_av L)
                           (beal_cone_pm_price L)`,
  SIMP_TAC[beal_cone_price_model]);;

let BEAL_CONE_PM_FIELD = prove
 (`!L:beal_pm.
        beal_cone_price_model L ==> field (beal_cone_pm_ring L)`,
  REWRITE_TAC[beal_cone_price_model; rh_plane_price] THEN
  MESON_TAC[RH_PRICE_FLEX_PRICE; RH_FLEX_PRICE_FIELD]);;

let BEAL_CONE_PM_ULTRA = prove
 (`!L:beal_pm.
        beal_cone_price_model L
        ==> nonarchimedean_absolute_value (beal_cone_pm_ring L)
                                          (beal_cone_pm_av L)`,
  REWRITE_TAC[beal_cone_price_model; rh_plane_price] THEN
  MESON_TAC[RH_PRICE_FLEX_PRICE; RH_FLEX_PRICE_ULTRA]);;

(* The price of a price model is a flexible price and a price *)
let BEAL_CONE_ORDINARY_FLEX = prove
 (`!L:beal_pm.
        beal_cone_price_model L
        ==> rh_flex_price (beal_cone_pm_ring L) (beal_cone_pm_av L)
                          (beal_cone_pm_price L) /\
            rh_price (beal_cone_pm_ring L) tr_tensor_flat_width
                     (beal_cone_pm_av L) (beal_cone_pm_price L)`,
  MESON_TAC[BEAL_CONE_PM_PLANE_PRICE; rh_plane_price; RH_PRICE_FLEX_PRICE]);;

(* What the proofs need of a price model: a field with an absolute value *)
let BEAL_CONE_SLIDE_AV = prove
 (`!L:beal_pm.
        beal_cone_price_model L
        ==> field (beal_cone_pm_ring L) /\
            absolute_value (beal_cone_pm_ring L) (beal_cone_pm_av L) /\
            ~(ring_1 (beal_cone_pm_ring L) = ring_0 (beal_cone_pm_ring L)) /\
            beal_cone_pm_av L (ring_1 (beal_cone_pm_ring L)) = &1`,
  ASM_SMT_TAC[BEAL_CONE_PM_FIELD; BEAL_CONE_PM_ULTRA;
    nonarchimedean_absolute_value; field; ABSOLUTE_VALUE_1]);;

let BEAL_CONE_PM_ONTO = prove
 (`!(L:beal_pm) x.
        beal_cone_price_model L /\ &0 < x
        ==> ?a. a IN ring_carrier (beal_cone_pm_ring L) /\
                beal_cone_pm_av L a = x`,
  SIMP_TAC[beal_cone_price_model]);;

let BEAL_CONE_PM_MEM_INT = prove
 (`!(L:beal_pm) a.
        a IN beal_cone_pm_int L <=>
        a IN ring_carrier (beal_cone_pm_ring L) /\ beal_cone_pm_av L a <= &1`,
  REWRITE_TAC[beal_cone_pm_int; IN_ELIM_THM]);;

(* The integers are a subring *)
let BEAL_CONE_PM_INT_SUBRING = prove
 (`!L:beal_pm.
        beal_cone_price_model L
        ==> (beal_cone_pm_int L) subring_of (beal_cone_pm_ring L)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_SLIDE_AV) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  REWRITE_TAC[nonarchimedean_absolute_value] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[subring_of; beal_cone_pm_int; IN_ELIM_THM; SUBSET; RING_0;
    RING_1; RING_NEG; RING_ADD; RING_MUL; ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_NEG;
      ABSOLUTE_VALUE_MUL; REAL_POS; REAL_LE_REFL] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_LE_MUL2; ABSOLUTE_VALUE_POS]]);;

let BEAL_CONE_PM_INT_RING_CARRIER = prove
 (`!L:beal_pm.
        beal_cone_price_model L
        ==> ring_carrier (beal_cone_pm_int_ring L) = beal_cone_pm_int L`,
  SIMP_TAC[beal_cone_pm_int_ring; BEAL_CONE_PM_INT_SUBRING;
           CARRIER_SUBRING_GENERATED_SUBRING]);;

type_invention_error := false;;
