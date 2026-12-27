(* ========================================================================= *)
(* Beal's conjecture: the statement of the conjecture and basic definitions  *)
(* (the reduced exponents, the Eisenstein constants zeta and rho) for the    *)
(* files Beal/pbeal_*.ml, which cite the paper "Beal's conjecture and primes *)
(* of order three" (OpenAI Math Release preprint, December 14 2026).         *)
(*                                                                           *)
(* The files Beal/pbeal_*.ml have constants pbeal_ and theorems PBEAL_, so   *)
(* that they cannot clash with the files Beal/beal_*.ml.                     *)
(*                                                                           *)
(* - pbeal_conjecture: the statement of Beal's conjecture.                   *)
(* - pbeal_redexp n: n is 3, 4 or a prime >= 5 (every exponent >= 3 has      *)
(*   such a divisor; the signature split is by these reduced exponents).     *)
(* - pbeal_zeta, pbeal_rho: the cube root of unity zeta = r - 1 and          *)
(*   rho = zeta - zeta^2 = 2 r - 1 = sqrt(-3), for r = quad_omega 3, the     *)
(*   generator of the Eisenstein integers used in Baker/flt3.ml.             *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 12 theorems of this file are kept.   *)

needs "Beal/pbeal_prelude.ml";;

prioritize_real();;
prioritize_num();;

(* The statement of Beal's conjecture. *)

let pbeal_conjecture = new_definition
 `pbeal_conjecture <=>
    !a b c x y z.
        0 < a /\ 0 < b /\ 0 < c /\ 3 <= x /\ 3 <= y /\ 3 <= z /\
        a EXP x + b EXP y = c EXP z
        ==> ?p. prime p /\ p divides a /\ p divides b /\ p divides c`;;

(* ------------------------------------------------------------------------- *)
(* Reduced exponents and the Eisenstein constants.                           *)
(* ------------------------------------------------------------------------- *)

let pbeal_redexp = new_definition
 `pbeal_redexp (n:num) <=> n = 3 \/ n = 4 \/ (prime n /\ 5 <= n)`;;

let pbeal_zeta = new_definition
 `pbeal_zeta = quad_omega 3 - Cx(&1)`;;

let pbeal_rho = new_definition
 `pbeal_rho = Cx(&2) * quad_omega 3 - Cx(&1)`;;
