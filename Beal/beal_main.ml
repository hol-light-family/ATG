(* ========================================================================= *)
(* Beal's conjecture: the assembly of the application layer and of the       *)
(* first half of the bridge.                                                 *)
(*                                                                           *)
(*   BEAL_MAIN_OF_SPECTRAL                                                   *)
(*     |- pbeal_conjecture                                                   *)
(*                                                                           *)
(* pbeal_conjecture is Beal's conjecture (Beal/pbeal_defs.ml). The           *)
(* statements of BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL (cited in               *)
(* BEAL_PAIR_BOUND355, BEAL_EDWARDS_BOUND and BEAL_MORDELL_BOUNDS), of       *)
(* BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL (cited in BEAL_PAIR_COMBO and in         *)
(* BEAL_EDWARDS_BOUND), of                                                   *)
(* BEAL_TWOCUBES_BOUND_NORM (cited in BEAL_TWOCUBES_EXCLUDE)                 *)
(* and that of BEAL_CYCLIC_RATIONAL_BOUNDS (cited in BEAL_PAIR_ALL_FOUR,     *)
(* BEAL_PAIR_BOUND357, BEAL_PAIR_BOUND375 and BEAL_MORDELL_BOUNDS)           *)
(* are the seven explicit inequalities on sums of powerful numbers through   *)
(* which the proof uses the spectral inequality; the first half of the       *)
(* bridge derives them from the global cyclic inequality, the theorem        *)
(* BEAL_CYCLIC_BRIDGE.                                                       *)
(*                                                                           *)
(* Pieces:                                                                   *)
(*   BEAL_CONJECTURE_OF_SIGNATURE_FAMILIES  the reduction to four families   *)
(*   BEAL_PAIR_EXCLUDE        all exponents >= 4, or a cube with two         *)
(*                            exponents >= 5, from the bounds, the fifth     *)
(*                            power lemma and the four searches              *)
(*   BEAL_PAIR_SEARCH_FOUR, _SEVEN, _FIVE_SMALL, _FIVE_LARGE  the searches   *)
(*   BEAL_PAIR_FIFTH_LOWER    the descent in Z[zeta_5] for (3,5,5)           *)
(*   BEAL_TWOCUBES_EXCLUDE33K two cubes and a k-th power                     *)
(*   BEAL_EDWARDS_EXCLUDE345  signature (3,4,5)                              *)
(*   BEAL_MORDELL_EXCLUDE34   signature (3,4,k), k >= 7 prime, from the      *)
(*                            finite statement of signature (3,4,7)          *)
(*   BEAL_KLEIN_FINITE347     that statement: no primitive solution of       *)
(*                            u^4 + v^3 = z^7 with all three terms at most   *)
(*                            2^240 in absolute value (cited inside the      *)
(*                            proof of BEAL_MORDELL_EXCLUDE34)               *)
(*   BEAL_CYCLIC_RATIONAL_BOUNDS, BEAL_CYCLIC_DEGREE_SIX_OF_GLOBAL,          *)
(*   BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL, BEAL_TWOCUBES_BOUND_NORM           *)
(*                            the bounds, from the global cyclic inequality  *)
(*                            (cited inside the pieces above)                *)
(*                                                                           *)
(* Loading this file runs all finite computations of these pieces; most of   *)
(* the time goes to the four searches, and most of that to the large         *)
(* rectangle.                                                                *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_signatures.ml";;
needs "Beal/beal_pair.ml";;
needs "Beal/beal_pair_fifth.ml";;
needs "Beal/beal_twocubes_main.ml";;
needs "Beal/beal_edwards_main.ml";;
needs "Beal/beal_mordell_signature34.ml";;
needs "Beal/beal_klein_signature347.ml";;
needs "Beal/beal_pair_search_four.ml";;
needs "Beal/beal_pair_search_seven.ml";;
needs "Beal/beal_pair_search_five_small.ml";;
needs "Beal/beal_pair_search_five_large.ml";;
needs "Beal/beal_cyclic_h1.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_MAIN_OF_SPECTRAL = prove
 (`pbeal_conjecture`,
  MATCH_MP_TAC BEAL_CONJECTURE_OF_SIGNATURE_FAMILIES THEN
  REPEAT CONJ_TAC THENL
   [MATCH_ACCEPT_TAC BEAL_PAIR_EXCLUDE;
    MATCH_ACCEPT_TAC BEAL_TWOCUBES_EXCLUDE33K;
    ACCEPT_TAC BEAL_EDWARDS_EXCLUDE345;
    MATCH_ACCEPT_TAC BEAL_MORDELL_EXCLUDE34]);;
