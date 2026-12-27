(* ========================================================================= *)
(* Simultaneous vanishing, the auxiliary polynomial: a single nonzero        *)
(* polynomial in two Witt vectors, of weight D, whose pullback by each given *)
(* linear change of coordinates has high order in the first vector (weight   *)
(* abc_count_x_wt) and high divisibility by powers of the base slot after    *)
(* putting X = G^e (weight abc_count_x_base), for each positive e            *)
(* (abc_count_strong). The existence of such a polynomial (the f0 of the     *)
(* proof of the simultaneous vanishing with a target, section 3.4 of the     *)
(* paper) is the theorem ABC_COUNT_AUX_BOUND of ABC/abc_count_main.ml; this  *)
(* file has the notions it is stated with.                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_defs.ml (Witt vectors abc_witt_w p s r,       *)
(*   evaluation abc_witt_waeval, Witt variables abc_witt_wx, weights         *)
(*   abc_witt_wt, the predicates abc_witt_low and abc_witt_homog).           *)
(* - The index of the two Witt vectors is a number i < 2 (as in              *)
(*   ABC/abc_rational_directions.ml). The slots are the set abc_count_slot s *)
(*   of the pairs (i,j) with i < 2 and j < s, and the polynomials in two     *)
(*   Witt vectors are poly_ring r (abc_count_slot s), a subring of           *)
(*   abc_witt_wp r s at the variable type num (ABC_COUNT_SLOT_WP): the first *)
(*   component must be restricted, since abc_witt_wp admits every first      *)
(*   component of the variable type. A statement about such a polynomial f   *)
(*   assumes f IN ring_carrier(poly_ring r (abc_count_slot s)).              *)
(* - The vector with entries x and y is abc_count_vec2 x y, the function of  *)
(*   i equal to x at 0 and to y elsewhere. A 2 x 2 matrix over a ring r is a *)
(*   function c:num->num->A with c i j in the carrier of r for i, j < 2 (the *)
(*   values elsewhere do not matter; c need not be extensional). The matrix  *)
(*   operations are those of Library/rmatrix.ml over the index set of the    *)
(*   i < 2: the image of c under a map g of the entries is rmatrix_map g,    *)
(*   the product is rmatrix_mul, the unit matrix is rmatrix_1 and the        *)
(*   application to a vector is rmatrix_apply (these are RESTRICTIONs to the *)
(*   index set).                                                             *)
(* - The weights abc_count_x_wt p and abc_count_x_base are functions on      *)
(*   num#num (abc_count_x_base does not depend on s). The pullback and the   *)
(*   substitution of a power are abc_count_pull p s r c and                  *)
(*   abc_count_pow_x p s r e (the Witt ring of the substituted vectors is    *)
(*   abc_witt_w p s (poly_ring r (:num#num)); a Witt vector x over r is      *)
(*   taken there as poly_const r o x). The two conditions on f are           *)
(*   abc_count_strong p s r eps D f.                                         *)
(* - No constant names the existence statement: it is stated and proved in   *)
(*   one piece as ABC_COUNT_AUX_BOUND in ABC/abc_count_main.ml (encoding in  *)
(*   the header of that file), and that theorem is cited where it is used.   *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/rmatrix.ml";;
needs "ABC/abc_witt_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Slots of two Witt vectors, vectors and matrices indexed by the i < 2.     *)
(* ------------------------------------------------------------------------- *)

let abc_count_slot = new_definition
 `abc_count_slot (s:num) = {v:num#num | FST v < 2 /\ SND v < s}`;;

let ABC_COUNT_SLOT_WP = prove
 (`!(r:A ring) s.
        ring_carrier(poly_ring r (abc_count_slot s)) SUBSET
        ring_carrier(abc_witt_wp r s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_witt_wp; SUBSET] THEN
  X_GEN_TAC `f:(num#num->num)->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `abc_count_slot s` THEN
  ASM_SIMP_TAC[abc_count_slot; SUBSET; IN_ELIM_THM]);;

let abc_count_vec2 = new_definition
 `abc_count_vec2 (x:B) (y:B) = \i:num. if i = 0 then x else y`;;


(* ------------------------------------------------------------------------- *)
(* Weights counting the first variable, and its base slot.                   *)
(* ------------------------------------------------------------------------- *)

let abc_count_x_wt = new_definition
 `abc_count_x_wt (p:num) (v:num#num) =
        if FST v = 0 then abc_witt_wt p v else &0`;;

let abc_count_x_base = new_definition
 `abc_count_x_base (v:num#num) = if v = (0,0) then &1 else &0`;;

(* ------------------------------------------------------------------------- *)
(* Pullback by a linear change of coordinates; substitution of a power.      *)
(* ------------------------------------------------------------------------- *)

let abc_count_pull = new_definition
 `abc_count_pull p s (r:A ring) (c:num->num->num->A) (f:(num#num->num)->A) =
        abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
          (rmatrix_apply (abc_witt_w p s (poly_ring r (:num#num)))
             {i | i < 2} {i | i < 2}
             (rmatrix_map (\x:num->A. poly_const r o x)
                          {i | i < 2} {i | i < 2} c)
             (abc_witt_wx r s)) f`;;

let abc_count_pow_x = new_definition
 `abc_count_pow_x p s (r:A ring) (e:num) (f:(num#num->num)->A) =
        abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r)
          (abc_count_vec2
             (ring_pow (abc_witt_w p s (poly_ring r (:num#num)))
                       (abc_witt_wx r s 0) e)
             (abc_witt_wx r s 1)) f`;;

(* ------------------------------------------------------------------------- *)
(* The directional conditions (a) and (b) of section 3.1 of the paper.       *)
(* ------------------------------------------------------------------------- *)

let abc_count_strong = new_definition
 `abc_count_strong p s (r:A ring) (eps:real) (D:real) (f:(num#num->num)->A) <=>
        abc_witt_low r (abc_count_x_wt p) ((&1 / &2 - eps / &4) * D) f /\
        !e. 0 < e
            ==> abc_witt_low r abc_count_x_base
                  (((&e - &1) / &2 - eps * &e) * D)
                  (abc_count_pow_x p s r e f)`;;
