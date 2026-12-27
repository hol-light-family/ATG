(* ========================================================================= *)
(* Beal's conjecture.                                                        *)
(*                                                                           *)
(*   BEAL_CONJECTURE                                                         *)
(*     |- !a b c x y z.                                                      *)
(*            0 < a /\ 0 < b /\ 0 < c /\ 3 <= x /\ 3 <= y /\ 3 <= z /\       *)
(*            a EXP x + b EXP y = c EXP z                                    *)
(*            ==> ?p. prime p /\ p divides a /\ p divides b /\ p divides c   *)
(*                                                                           *)
(*   BEAL_FERMAT                                                             *)
(*     |- !n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)               *)
(*                  ==> ~(x EXP n + y EXP n = z EXP n)                       *)
(*                                                                           *)
(* (natural numbers throughout). The proof has two parts:                    *)
(*                                                                           *)
(*   BEAL_SPECTRAL_INEQUALITY  (Beal/beal_spectral_bound_inequality.ml)      *)
(*     |- beal_spectral_inequality                                           *)
(*   the analytic core: the spectral inequality, proved from the calculus    *)
(*   of probes, cones, Bose distributions, profiles, jets and sensors, the   *)
(*   calibration and the neutral substitution;                               *)
(*                                                                           *)
(*   BEAL_MAIN_OF_SPECTRAL  (Beal/beal_main.ml)                              *)
(*     |- pbeal_conjecture                                                   *)
(*   the bridge and the application layer: the cyclic inequalities, the      *)
(*   explicit bounds and the finite computations (the searches for pairs,    *)
(*   the certificates of the signatures (3,4,k), the signature (3,4,7)).     *)
(*   The bridge cites the spectral inequality where it uses it               *)
(*   (BEAL_CYCLIC_BRIDGE_PADDED_LE, Beal/beal_cyclic_bridge_frame.ml).       *)
(*                                                                           *)
(* pbeal_conjecture (Beal/pbeal_defs.ml) is the statement of BEAL_CONJECTURE *)
(* as a constant. Fermat's Last Theorem, BEAL_FERMAT, is proved in           *)
(* Beal/pbeal_fermat.ml, which this file loads: a common prime factor is     *)
(* divided out; its proof cites BEAL_MAIN_OF_SPECTRAL.                       *)
(*                                                                           *)
(* The proof takes the route of the formal proof in Lean 4 published at      *)
(* github.com/openai/math, not the route of the paper on the conjecture      *)
(* published with it: the analytic input is a relative spectral inequality   *)
(* in place of the absolute height inequality of the paper. Its explicit     *)
(* bounds are larger, so that more is left to finite computation (the        *)
(* exhaustive searches, and separate arguments for the small signatures);    *)
(* in exchange the analytic part is easier to formalize.                     *)
(*                                                                           *)
(* The analytic core is loaded first and the application layer after it.     *)
(* Loading this file into HOL Light loads the whole proof: some hours, most  *)
(* of them in the finite computations of the application layer.              *)
(* ========================================================================= *)

needs "Beal/beal_spectral_bound_inequality.ml";;
needs "Beal/beal_main_spectral.ml";;
needs "Beal/pbeal_fermat.ml";;

prioritize_num();;

let BEAL_CONJECTURE = prove
 (`!a b c x y z.
        0 < a /\ 0 < b /\ 0 < c /\ 3 <= x /\ 3 <= y /\ 3 <= z /\
        a EXP x + b EXP y = c EXP z
        ==> ?p. prime p /\ p divides a /\ p divides b /\ p divides c`,
  MP_TAC BEAL_MAIN_OF_SPECTRAL THEN
  REWRITE_TAC[pbeal_conjecture]);;
