(* ========================================================================= *)
(* Simultaneous vanishing in Witt coordinates, stability and targets         *)
(* (sections 3.2 and 3.4 of the paper). The stability lemma is the loss      *)
(* estimate for divisibility under translation; the target lemma is stated   *)
(* in the form needed in section 4: with the stability lemma it gives        *)
(* simultaneous vanishing on power jets and nonvanishing at almost any       *)
(* target. abc_vanishing_dir_good and abc_vanishing_target_good are the      *)
(* directional and overall properties of the target polynomial;              *)
(* abc_vanishing_z_bad bounds the number of bad ratios of bases.             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_count_statement.ml: the polynomials in two Witt    *)
(*   vectors are poly_ring r (abc_count_slot s), the vector with entries x   *)
(*   and y is abc_count_vec2 x y, 2 x 2 matrices of Witt vectors have their  *)
(*   entries for indices below 2 in the carrier, with product rmatrix_mul    *)
(*   and identity rmatrix_1 over the index set of the j < 2                  *)
(*   (Library/rmatrix.ml). A Witt vector of polynomials is an element of     *)
(*   abc_witt_w p s (poly_ring r (:V)); the base component of G is G 0.      *)
(* - No constant names the stability lemma or the target lemma. They are     *)
(*   stated and proved in one piece, as ABC_VANISHING_STABILITY in           *)
(*   ABC/abc_vanishing_stability.ml and as ABC_VANISHING_TARGET_OF_AUX_BAD   *)
(*   in ABC/abc_vanishing_target.ml (encoding in the headers of those        *)
(*   files), and those theorems are cited where the lemmas are used. This    *)
(*   file has the notions they are stated with.                              *)
(* - As everywhere with the Witt ring (ABC/abc_witt_vec.ml):                 *)
(*   ABC_VANISHING_STABILITY assumes ~(p = 2)                                *)
(*   (ABC_VANISHING_TARGET_OF_AUX_BAD needs no such hypothesis: its          *)
(*   threshold excludes p = 2).                                              *)
(* - The two properties are abc_vanishing_dir_good p s r eps D f and         *)
(*   abc_vanishing_target_good p s r eps D iota c f, with the index set      *)
(*   iota of the family c explicit.                                          *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/fieldtheory.ml";;
needs "Library/rmatrix.ml";;
needs "ABC/abc_count_statement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Directional and overall properties of the target polynomial.              *)
(* ------------------------------------------------------------------------- *)

let abc_vanishing_dir_good = new_definition
 `abc_vanishing_dir_good p s (r:A ring) (eps:real) (D:real)
                         (f:(num#num->num)->A) <=>
        abc_witt_low r (abc_count_x_wt p) ((&1 / &2 - eps) * D) f /\
        !e. 0 < e /\ e < p
            ==> abc_witt_low r abc_count_x_base
                  (((&e - &1) / &2 - &3 / &2 * eps * &e) * D)
                  (abc_count_pow_x p s r e f)`;;

let abc_vanishing_target_good = new_definition
 `abc_vanishing_target_good p s (r:A ring) (eps:real) (D:real)
                            (iota:I->bool) (c:I->num->num->num->A)
                            (f:(num#num->num)->A) <=>
        abc_witt_deg r (abc_witt_wt p) D f /\
        !i. i IN iota
            ==> abc_vanishing_dir_good p s r eps D
                  (abc_count_pull p s r (c i) f)`;;

(* ------------------------------------------------------------------------- *)
(* The bound for the bad ratios.                                             *)
(* ------------------------------------------------------------------------- *)

let abc_vanishing_z_bad = new_definition
 `abc_vanishing_z_bad (s:num) (T0:num) = (8 * T0) EXP (2 EXP s)`;;
