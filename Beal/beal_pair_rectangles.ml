(* ========================================================================= *)
(* Beal's conjecture: the finite searches of the Pair cases as closed        *)
(* propositions, and the rectangles that the case analysis takes from them.  *)
(*                                                                           *)
(* Needs: Beal/beal_primitive_sum.ml (beal_reduced_exponent).                *)
(*                                                                           *)
(* Definitions.                                                              *)
(* - beal_pair_row i j Y W: the row W has no solution. For all y > 0 with    *)
(*   y^j < Y and coprime to W, and all x > 0: neither x^i + y^j = W nor      *)
(*   x^i + W = y^j, and for odd j not y^j + W = x^i either. A row is one     *)
(*   value W = z^k; the candidates are the y; the tested term is the i-th    *)
(*   power.                                                                  *)
(* - beal_pair_rect i j k Y Z: every row W = z^k with z > 0 and z^k < Z has  *)
(*   no solution.                                                            *)
(* - The four searches (no constant names one; each is the statement of the  *)
(*   theorem of its search file):                                            *)
(*   BEAL_PAIR_SEARCH_FOUR        4 <= i <= j <= k <= 73, 5 <= k,            *)
(*                                y^j < 2^74, z^k < 2^74                     *)
(*                                (Beal/beal_pair_search_four.ml);           *)
(*   BEAL_PAIR_SEARCH_SEVEN       i = 3, 7 <= j <= k <= 103,                 *)
(*                                y^j < 2^102, z^k < 2^102                   *)
(*                                (Beal/beal_pair_search_seven.ml);          *)
(*   BEAL_PAIR_SEARCH_FIVE_SMALL  i = 3, j = 5, 7 <= k <= 103,               *)
(*                                y^5 < 2^75, z^k < 2^102                    *)
(*                                (Beal/beal_pair_search_five_small.ml);     *)
(*   BEAL_PAIR_SEARCH_FIVE_LARGE  i = 3, j = 5, 7 <= k <= 103,               *)
(*                                y^5 < 2^129, z^k < 2^99                    *)
(*                                (Beal/beal_pair_search_five_large.ml);     *)
(*   the exponents being reduced (4 or an odd prime) in all four.            *)
(*                                                                           *)
(* COMPUTATION. The four searches are not proved in this file; they are      *)
(* theorems that the cases of BEAL_PAIR_EXCLUDE cite (Beal/beal_pair.ml),    *)
(* proved in the files Beal/beal_pair_search_*.ml. Sizes (a row is a pair    *)
(* k, z; a test is one candidate y with one of the two signs):               *)
(*   search        pairs (i,j)     rows        tests   largest row           *)
(*   _FOUR                 210   101030     1.47e10       370727 (j = 4)     *)
(*   _SEVEN                 24    27673     1.24e9         48692             *)
(*   _FIVE_SMALL             1    25385     1.66e9         65534             *)
(*   _FIVE_LARGE             1    18971     2.22e12    116843318             *)
(* All bases are below 2^15 for z and below 2^26 for y.                      *)
(* A certificate for a row W and a sign: a partition of the candidates y     *)
(* into residue classes modulo a product of small moduli, where each class   *)
(* is killed by a modulus m (for all y of the class the residue of W - y^j,  *)
(* resp. W + y^j, modulo m is not plus or minus an i-th power residue, or    *)
(* a prime divides m, W and all y of the class), or is one candidate y,      *)
(* killed by a modulus or by an integer a with                               *)
(* a^i < abs(W - y^j) < (a+1)^i, resp. the same for W + y^j. Such            *)
(* certificates are found by ordinary computation and checked by inference   *)
(* (as in Beal/pbeal_search_tools.ml).                                       *)
(*                                                                           *)
(* Theorems: BEAL_PAIR_MEM_EXPS (the list of the reduced exponents from 4    *)
(* to 103), BEAL_PAIR_RECT_ALT (the rectangle as one statement on x, y, z).  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - In a row y is a natural number and the sign is the choice of the        *)
(*   equation: a positive signed y gives x^i + y^j = W or x^i + W = y^j; a   *)
(*   negative one, for odd j, gives y^j + W = x^i; for even j the entries    *)
(*   of y and -y are the same. The sum is not tested for j = 4: there i = 4  *)
(*   too, and y^4 + z^k = x^4 is the difference with x and y exchanged,      *)
(*   which needs x^4 below the bound as well (BEAL_PAIR_LIFT_FOUR of         *)
(*   Beal/beal_pair.ml).                                                     *)
(* - The coprimality in a row is coprime(y,W), W = z^k; for k > 0 it is      *)
(*   coprime(y,z). It is needed: 2^90 + 2^90 = 2^91 is                       *)
(*   (2^30)^3 + (2^18)^5 = (2^13)^7, inside the large rectangle.             *)
(* - The exponents of the four searches are the reduced exponents of a       *)
(*   range; BEAL_PAIR_MEM_EXPS gives the list of those from 4 to 103.        *)
(* - The bounds are strict: y^j < Y, z^k < Z. There is no bound on the       *)
(*   tested term x^i in the statements (it is below Y + Z).                  *)
(*                                                                           *)
(* Priority: num (integer quantities are annotated).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 10 theorems of this file are kept.   *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Rows and rectangles.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_pair_row = new_definition
 `beal_pair_row (i:num) (j:num) (Y:num) (W:num) <=>
        !y. 0 < y /\ y EXP j < Y /\ coprime(y,W)
            ==> !x. 0 < x
                    ==> ~(x EXP i + y EXP j = W) /\
                        ~(x EXP i + W = y EXP j) /\
                        (ODD j ==> ~(y EXP j + W = x EXP i))`;;

let beal_pair_rect = new_definition
 `beal_pair_rect (i:num) (j:num) (k:num) (Y:num) (Z:num) <=>
        !z. 0 < z /\ z EXP k < Z ==> beal_pair_row i j Y (z EXP k)`;;

(* ------------------------------------------------------------------------- *)
(* The reduced exponents from 4 to 103.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_MEM_EXPS = prove
 (`!e. beal_reduced_exponent e /\ 4 <= e /\ e <= 103 <=>
       MEM e [4;5;7;11;13;17;19;23;29;31;37;41;43;47;53;59;61;67;71;73;
              79;83;89;97;101;103]`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`;
                ARITH_RULE `e <= 103 <=> e < 104`] THEN
    SPEC_TAC(`e:num`,`e:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    REWRITE_TAC[beal_reduced_exponent; MEM] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[MEM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[beal_reduced_exponent] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* A rectangle as one statement on the three bases.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_RECT_ALT = prove
 (`!i j k Y Z.
        beal_pair_rect i j k Y Z <=>
        !x y z. 0 < x /\ 0 < y /\ 0 < z /\ coprime(y,z EXP k) /\
                y EXP j < Y /\ z EXP k < Z
                ==> ~(x EXP i + y EXP j = z EXP k) /\
                    ~(x EXP i + z EXP k = y EXP j) /\
                    (ODD j ==> ~(y EXP j + z EXP k = x EXP i))`,
  ASM_SMT_TAC[beal_pair_rect; beal_pair_row]);;
