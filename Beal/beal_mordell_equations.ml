(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,k), k >= 11: the problem (a finite      *)
(* exclusion for Mordell's equation) and the intermediate target (no reduced *)
(* binary cubic form represents a power of its discriminant at a small       *)
(* primitive vector).                                                        *)
(*                                                                           *)
(* - beal_mordell_problem: no integers x, y, z and exponent m >= 5 with      *)
(*   |z| >= 2, |z|^(2m+1) <= 2^167, x <= 2^64, x and z coprime and           *)
(*   y^2 = x^3 + z^(2m+1).                                                   *)
(* - beal_mordell_normal f: g >= 0, 3 A^2 <= 4 |disc|, 27 a^4 <= 256 |disc|, *)
(*   and the shear normalization: 0 <= b < a, or a = 0 and 0 <= c < 2 b.     *)
(* - beal_mordell_case f m t: f is valid and normal, |disc| >= 2, m >= 5,    *)
(*   |disc|^(2m+1) <= 2^167, t is primitive, F(t) = |disc|^m, H(t) <= 2^64,  *)
(*   H(t) is coprime to disc.                                                *)
(* - The exclusion (no case at all) has no constant: it is the statement of  *)
(*   BEAL_MORDELL_EXCLUSION (Beal/beal_mordell_certificate.ml).              *)
(*                                                                           *)
(* Coprime integers: coprime on int (a x + b y = 1 has a solution).          *)
(* BEAL_MORDELL_CASE_ALT unfolds beal_mordell_case for a vector t that is    *)
(* not written as a pair.                                                    *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_cubic.ml.                                        *)
(* Priority: num; the exponent m is a natural number, everything else is an  *)
(* integer (annotated).                                                      *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;

prioritize_real();;
prioritize_num();;

let beal_mordell_problem = new_definition
 `beal_mordell_problem <=>
        !(x:int) (y:int) (z:int) (m:num).
            &2 <= abs z /\ 5 <= m /\
            abs z pow (2 * m + 1) <= &2 pow 167 /\
            x <= &2 pow 64 /\
            coprime(x,z) /\
            y pow 2 = x pow 3 + z pow (2 * m + 1)
            ==> F`;;

let beal_mordell_normal = new_definition
 `beal_mordell_normal (a:int,b:int,c:int,d:int,B:int) <=>
        &0 <= beal_mordell_g (a,b,c,d,B) /\
        &3 * beal_mordell_hess_a (a,b,c,d,B) pow 2 <=
        &4 * abs(beal_mordell_disc (a,b,c,d,B)) /\
        &27 * a pow 4 <= &256 * abs(beal_mordell_disc (a,b,c,d,B)) /\
        (&0 <= b /\ b < a \/ a = &0 /\ &0 <= c /\ c < &2 * b)`;;

let beal_mordell_case = new_definition
 `beal_mordell_case (f:int#int#int#int#int) (m:num) (t1:int,t2:int) <=>
        beal_mordell_valid f /\
        beal_mordell_normal f /\
        &2 <= abs(beal_mordell_disc f) /\
        5 <= m /\
        abs(beal_mordell_disc f) pow (2 * m + 1) <= &2 pow 167 /\
        coprime(t1,t2) /\
        beal_mordell_fval f (t1,t2) = abs(beal_mordell_disc f) pow m /\
        beal_mordell_hval f (t1,t2) <= &2 pow 64 /\
        coprime(beal_mordell_hval f (t1,t2),beal_mordell_disc f)`;;

(* The definition of a case for a variable t (the definition is by pattern   *)
(* on the pair t).                                                           *)

let BEAL_MORDELL_CASE_ALT = prove
 (`!f m t.
        beal_mordell_case f m t <=>
        beal_mordell_valid f /\
        beal_mordell_normal f /\
        &2 <= abs(beal_mordell_disc f) /\
        5 <= m /\
        abs(beal_mordell_disc f) pow (2 * m + 1) <= &2 pow 167 /\
        coprime(FST t,SND t) /\
        beal_mordell_fval f t = abs(beal_mordell_disc f) pow m /\
        beal_mordell_hval f t <= &2 pow 64 /\
        coprime(beal_mordell_hval f t,beal_mordell_disc f)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_mordell_case]);;
