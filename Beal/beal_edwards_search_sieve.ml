(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): the finite verification, part C1:   *)
(* the sieve. The integer solutions of z^5 + y^3 + x^2 = 0 in the range of   *)
(* the search.                                                               *)
(*                                                                           *)
(* COMPUTATION, proved here by inference.                                    *)
(*                                                                           *)
(* BEAL_EDWARDS_SEARCH_SQUARES: for integers z, y, x with z nonzero,         *)
(* |z| <= 768, |y| <= 90000, x >= 0 and z^5 + y^3 + x^2 = 0, the triple      *)
(* (z,y,x) is in the list beal_edwards_search_squares (152 triples,          *)
(* Beal/beal_edwards_search.ml).                                             *)
(*                                                                           *)
(* The proof is a search by rows (see Beal/pbeal_search_tools.ml): put       *)
(* z0 = |z| (the row, 1 ... 768) and y0 = |y| <= 90000. By the signs of z    *)
(* and y the equation is one of                                              *)
(*   z < 0, y < 0:   z0^5 + y0^3 = x^2    (relation A),                      *)
(*   z < 0, y >= 0:  x^2 + y0^3 = z0^5    (relation B),                      *)
(*   z > 0, y < 0:   x^2 + z0^5 = y0^3    (relation C),                      *)
(* (z > 0, y >= 0 is impossible), three equations between natural numbers.   *)
(* For each relation and each row the candidates y0 < 90001 are a tree of    *)
(* residue classes modulo 16, 48, 240, 1680 and 18480; a class is dead as a  *)
(* whole when the equation is impossible modulo 16, 3, 5, 7 or 11 (the       *)
(* number that would be x^2 is not a square modulo it); the members of the   *)
(* surviving classes modulo 18480 are excluded one by one modulo a prime     *)
(* from 13 on. A member that no modulus excludes has a solution x, which is  *)
(* unique and must be the one of the list (152 such members: 42, 63 and 47   *)
(* for the three relations). The three relations are separate (not both      *)
(* signs of z at once with the condition plus or minus a square, as in the   *)
(* count in the header of Beal/beal_edwards_search.ml), so that every prime  *)
(* serves.                                                                   *)
(* The lemmas are in Beal/beal_edwards_search_sieve_lemmas.ml, the OCaml     *)
(* functions in Beal/beal_edwards_search_sieve_tools.ml.                     *)
(*                                                                           *)
(* Size: 3 * 768 = 2304 rows of 90001 candidates (207,362,304 pairs). Per    *)
(* relation: 127,548 split classes, 557,808 dead classes, 553,320 classes    *)
(* modulo 18480 with 2,694,773 members tested one by one (relation A; B and  *)
(* C differ by less than one in a thousand); about 92,000 facts (kills used  *)
(* in a row). 46 moduli are used (the largest is 199). Time: about 30        *)
(* seconds (the first relation 15 s, with the lemmas of the tree and of the  *)
(* members; the two others 8 s each).                                        *)
(*                                                                           *)
(* Needs: Beal/beal_edwards_search.ml (the list).                            *)
(* Used in Beal/beal_edwards_sound.ml (BEAL_EDWARDS_SEARCH_FORMS).           *)
(* Priority: num (the variables are integers and are annotated).             *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_search.ml";;
needs "Beal/beal_edwards_search_sieve_lemmas.ml";;
needs "Beal/beal_edwards_search_sieve_tools.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The three statements of the search: all rows 0 < z < 769 of the three     *)
(* relations, candidates y < 90001.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SIEVE_ROWS =
  let tr = Beal_edwards_search_sieve.make_tree 90001
             [(16,16); (3,3); (5,5); (7,7); (11,11)] in
  let lv = Beal_edwards_search_sieve.std_leaves tr in
  let run md =
    md.Beal_edwards_search_sieve.mleaf <- lv;
    Beal_edwards_search_sieve.prove_stmt md tr 769 in
  let tha = run Beal_edwards_search_sieve.mode_a in
  let thb = run Beal_edwards_search_sieve.mode_b in
  let thc = run Beal_edwards_search_sieve.mode_c in
  Beal_edwards_search_sieve.reset ();
  CONJ tha (CONJ thb thc);;

(* ------------------------------------------------------------------------- *)
(* The statement C1.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SQUARES = prove
 (`!(z:int) (y:int) (x:int).
        ~(z = &0) /\ abs z <= &768 /\ abs y <= &90000 /\ &0 <= x /\
        z pow 5 + y pow 3 + x pow 2 = &0
        ==> MEM (z,y,x) beal_edwards_search_squares`,
  MATCH_ACCEPT_TAC
   (MP BEAL_EDWARDS_SEARCH_SIEVE_FINAL BEAL_EDWARDS_SEARCH_SIEVE_ROWS));;
