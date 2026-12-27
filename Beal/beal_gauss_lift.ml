(* ========================================================================= *)
(* Coefficient tensors of a polynomial tensor; good prices on an arena       *)
(* (generic variables, and extraction of a coefficient from a polynomial     *)
(* tensor is cheap); arenas to which every plane price extends with bounded  *)
(* absolute values.                                                          *)
(*                                                                           *)
(*   beal_gauss_coeff P d            the coefficient tensor of P at d        *)
(*   beal_gauss_good ka a p          p is a good price on the arena a; its   *)
(*                                   conditions BEAL_GAUSS_GOOD_INJ,         *)
(*                                   _GOOD_GENERIC, _GOOD_LOWER              *)
(*   beal_gauss_extending ka kb a    every plane price extends to the arena  *)
(*                                   a, with bounded absolute values         *)
(*   BEAL_GAUSS_COEFF_APPLY, BEAL_GAUSS_EVAL_NE                              *)
(*                                   lemmas on coefficient tensors and on    *)
(*                                   evaluations                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Arenas, prices, polynomials: Beal/beal_gauss_system.ml. A polynomial    *)
(*   tensor is P:idx->(V->num)->A with P x IN ring_carrier (poly_ring ka nu) *)
(*   for x in the format; an ordinary tensor is TT:idx->A; the index set is  *)
(*   the format tr_tensor_layout_fmt L of the layout (a finite set of idx).  *)
(*   That a tensor is not zero is an existential statement on the format.    *)
(* - beal_gauss_good ka a p is the conjunction of three conditions on the    *)
(*   pair (a,p); the typing of a and p is not part of it. The second field   *)
(*   of the arena is the ring of the price, beal_cone_pm_ring p. The         *)
(*   conditions BEAL_GAUSS_GOOD_INJ and _GOOD_LOWER quantify over all FINITE *)
(*   sets nu:idx->bool, so inside beal_gauss_good the variables of the       *)
(*   polynomials are codes in idx. The weights are any w:idx->real.          *)
(* - BEAL_GAUSS_GOOD_LOWER: s is a finite nonempty set of points of the      *)
(*   plane with tr_tensor_layout_supp L SUBSET s; D is a finite set of       *)
(*   multi-indices of nu containing the supports of the P x; the logarithm   *)
(*   of its size is log (&(CARD D)) (D contains d, so CARD D >= 1); the      *)
(*   width is tr_tensor_flat_width.                                          *)
(* - beal_gauss_extending: an absolute value v with a plane price P is a     *)
(*   pair v, P with rh_plane_price ka v P; a price on the second field is    *)
(*   p:beal_pmb with beal_cone_price_model p and beal_cone_pm_ring p = kb;   *)
(*   that the values log (v x) at the units are dense is written out as in   *)
(*   Beal/beal_gauss_generic.ml; bounds on absolute values are stated on the *)
(*   carriers.                                                               *)
(* - The last hypothesis of BEAL_GAUSS_GOOD_LOWER, that the coefficient      *)
(*   tensor at d is not zero, does not need d to be a multi-index of nu: it  *)
(*   follows.                                                                *)
(* - BEAL_GAUSS_EVAL_NE is stated for a set of variables of any type V and a *)
(*   set X of any indices (it is a theorem, not part of a definition).       *)
(* Inputs: Beal/beal_gauss_system.ml, Beal/beal_gauss_monomial.ml;           *)
(* Tensor/rh_price_defs.ml, Tensor/tr_tensor_flat_defs.ml through the        *)
(* prelude. Arithmetic priority: real.                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_system.ml";;
needs "Beal/beal_gauss_monomial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Coefficient tensors.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_coeff = new_definition
 `beal_gauss_coeff (P:idx->(V->num)->A) (d:V->num) = \x. P x d`;;

(* The definition applied *)
let BEAL_GAUSS_COEFF_APPLY = prove
 (`!(P:idx->(V->num)->A) d x. beal_gauss_coeff P d x = P x d`,
  REWRITE_TAC[beal_gauss_coeff]);;

(* ------------------------------------------------------------------------- *)
(* Good prices on an arena.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The three conditions: BEAL_GAUSS_GOOD_INJ, _GOOD_GENERIC, _GOOD_LOWER *)
let beal_gauss_good = new_definition
 `beal_gauss_good (ka:A ring) (a:beal_arena) (p:beal_pmb) <=>
    (!(nu:idx->bool) w f g.
        FINITE nu /\
        f IN ring_carrier (poly_ring ka nu) /\
        g IN ring_carrier (poly_ring ka nu) /\
        beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w f =
        beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w g
        ==> f = g) /\
    beal_gauss_arena_generic a p /\
    (!(nu:idx->bool) w L s P D d.
        FINITE nu /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN ring_carrier (poly_ring ka nu)) /\
        FINITE D /\ (!t. t IN D ==> monomial nu t) /\
        (!x t. x IN tr_tensor_layout_fmt L /\ ~(P x t = ring_0 ka)
               ==> t IN D) /\
        (?x. x IN tr_tensor_layout_fmt L /\
             ~(beal_gauss_coeff P d x = ring_0 ka))
        ==> rh_flex_price_real (beal_cone_pm_price p) L
              (\x. beal_gauss_arena_emb a (beal_gauss_coeff P d x)) -
            beal_gauss_wt d w <=
            rh_flex_price_real (beal_cone_pm_price p) L
              (\x. beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w
                     (P x)) +
            tr_tensor_flat_width s * log (&(CARD D)))`;;

let BEAL_GAUSS_GOOD_INJ = prove
 (`!(ka:A ring) a (p:beal_pmb) (nu:idx->bool) w f g.
        beal_gauss_good ka a p /\ FINITE nu /\
        f IN ring_carrier (poly_ring ka nu) /\
        g IN ring_carrier (poly_ring ka nu) /\
        beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w f =
        beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w g
        ==> f = g`,
  ASM_SMT_TAC[beal_gauss_good]);;

let BEAL_GAUSS_GOOD_GENERIC = prove
 (`!(ka:A ring) a (p:beal_pmb).
        beal_gauss_good ka a p ==> beal_gauss_arena_generic a p`,
  SIMP_TAC[beal_gauss_good]);;

let BEAL_GAUSS_GOOD_LOWER = prove
 (`!(ka:A ring) a (p:beal_pmb) (nu:idx->bool) w L s P D d.
        beal_gauss_good ka a p /\ FINITE nu /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN ring_carrier (poly_ring ka nu)) /\
        FINITE D /\ (!t. t IN D ==> monomial nu t) /\
        (!x t. x IN tr_tensor_layout_fmt L /\ ~(P x t = ring_0 ka)
               ==> t IN D) /\
        (?x. x IN tr_tensor_layout_fmt L /\
             ~(beal_gauss_coeff P d x = ring_0 ka))
        ==> rh_flex_price_real (beal_cone_pm_price p) L
              (\x. beal_gauss_arena_emb a (beal_gauss_coeff P d x)) -
            beal_gauss_wt d w <=
            rh_flex_price_real (beal_cone_pm_price p) L
              (\x. beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w
                     (P x)) +
            tr_tensor_flat_width s * log (&(CARD D))`,
  ASM_SMT_TAC[beal_gauss_good]);;

let BEAL_GAUSS_EVAL_NE = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) a w X (P:idx->(V->num)->A).
        beal_gauss_arena ka kb a /\ FINITE nu /\
        (!f g. f IN ring_carrier (poly_ring ka nu) /\
               g IN ring_carrier (poly_ring ka nu) /\
               beal_gauss_arena_eval ka kb nu a w f =
               beal_gauss_arena_eval ka kb nu a w g
               ==> f = g) /\
        (!x. x IN X ==> P x IN ring_carrier (poly_ring ka nu)) /\
        (?x. x IN X /\ ~(P x = poly_0 ka))
        ==> ?x. x IN X /\
                ~(beal_gauss_arena_eval ka kb nu a w (P x) = ring_0 kb)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `x:idx` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~((P:idx->(V->num)->A) x = poly_0 ka)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MESON_TAC[RING_0; POLY_RING]; ALL_TAC] THEN
  REWRITE_TAC[beal_gauss_arena_eval] THEN ASM_SMT_TAC[POLY_EXTEND_0;
    beal_gauss_arena]);;

(* ------------------------------------------------------------------------- *)
(* Extending arenas.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The ability to extend prices while preserving boundedness of sets of      *)
(* absolute values                                                           *)
let beal_gauss_extending = new_definition
 `beal_gauss_extending (ka:A ring) (kb:B ring) (a:beal_arena) <=>
    !f:A->real. ?g:B->real.
      !v P. rh_plane_price ka v P /\
            (!x. x IN ring_carrier ka ==> v x <= f x) /\
            (!y e. &0 < e ==> ?x. ring_unit ka x /\ abs (log (v x) - y) < e)
            ==> ?p:beal_pmb.
                  beal_cone_price_model p /\ beal_cone_pm_ring p = kb /\
                  beal_gauss_good ka a p /\
                  (!y. y IN ring_carrier kb ==> beal_cone_pm_av p y <= g y) /\
                  (!x. x IN ring_carrier ka
                       ==> beal_cone_pm_av p (beal_gauss_arena_emb a x) =
                           v x) /\
                  (!L TT. (!x. x IN tr_tensor_layout_fmt L
                               ==> TT x IN ring_carrier ka)
                          ==> rh_flex_price_real (beal_cone_pm_price p) L
                                (\x. beal_gauss_arena_emb a (TT x)) =
                              rh_flex_price_real P L TT)`;;

type_invention_error := false;;
