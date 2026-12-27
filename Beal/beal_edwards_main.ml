(* ========================================================================= *)
(* Beal's conjecture: signature (3,4,5) is excluded; the interface           *)
(* inequalities of degree six and twelve are the theorems                    *)
(* BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL and BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL  *)
(* of the bridge.                                                            *)
(*                                                                           *)
(* The theorem of this file is proved from the statements of the other       *)
(* files.                                                                    *)
(*                                                                           *)
(* BEAL_EDWARDS_EXCLUDE345:                                                  *)
(*   |- beal_exclude 3 4 5.                                                  *)
(* No hypothesis is left: BEAL_EDWARDS_BOUND cites the two theorems of the   *)
(* bridge. The conclusion is the proposition of Beal/beal_primitive_sum.ml:  *)
(* no primitive sum of a cube, a fourth power and a fifth power, in any      *)
(* order.                                                                    *)
(*                                                                           *)
(* The chain (files Beal/beal_edwards_*.ml):                                 *)
(*   bridge   BEAL_EDWARDS_VIA_BAD: it is enough that no bad pair (z,y)      *)
(*            exists (a primitive solution of z^5 + y^3 + u^4 = 0 of height  *)
(*            at most 2^270; the bound is BEAL_EDWARDS_BOUND, from the       *)
(*            bounds of degree six and twelve);                              *)
(*   descent  BEAL_EDWARDS_DESCENT: a bad pair gives an obstruction (a       *)
(*            reduced integral form of degree twelve with small invariants), *)
(*            through lift (BEAL_EDWARDS_LIFT_REAL), klein (the icosahedral  *)
(*            identities) and bounds;                                        *)
(*   sound    BEAL_EDWARDS_SEARCH_IMPOSSIBLE: there is no obstruction, from  *)
(*            the five statements of the finite computation (the files       *)
(*            Beal/beal_edwards_search_sieve.ml, _search_shear.ml,           *)
(*            _search_last.ml, _search_box.ml; data in                       *)
(*            Beal/beal_edwards_search.ml).                                  *)
(*                                                                           *)
(* Used in Beal/beal_main.ml.                                                *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_bounds.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_spec.ml";;
needs "Beal/beal_edwards_bridge.ml";;
needs "Beal/beal_edwards_descent.ml";;
needs "Beal/beal_edwards_sound.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_EDWARDS_EXCLUDE345 = prove
 (`beal_exclude 3 4 5`,
  MATCH_MP_TAC BEAL_EDWARDS_VIA_BAD THEN
  MESON_TAC[BEAL_EDWARDS_DESCENT; BEAL_EDWARDS_SEARCH_IMPOSSIBLE]);;
