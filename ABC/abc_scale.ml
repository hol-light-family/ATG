(* ========================================================================= *)
(* The master scale of the finite obstruction: one real S >= 10^10 and a     *)
(* number of channels n >= 1, and the parameters derived from them.          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A scale is a pair s:real#num with the validity predicate abc_scale s    *)
(*   (10^10 <= S and 1 <= n); the accessors are abc_scale_s s (S, FST s)     *)
(*   and abc_scale_n s (n, SND s). A theorem about a scale has the           *)
(*   hypothesis abc_scale s (where it is needed).                            *)
(* - The ceiling of a real x is abc_nat_ceil x of ABC/abc_basic.ml (the      *)
(*   least natural number m with x <= m).                                    *)
(* - n and N: the number of channels n is abc_scale_n; the list length N is  *)
(*   abc_scale_big_n (and N in theorem names is BIG_N, e.g.                  *)
(*   ABC_SCALE_BIG_N_POS), as for erh_low_big_s.                             *)
(* - The other parameters: abc_scale_cstar (S^2), abc_scale_rho (1/S^3),     *)
(*   abc_scale_zeta (1/S), abc_scale_b (S^200), abc_scale_mstar              *)
(*   (ceil exp(100 n B)), abc_scale_separation (1 + 64 mstar / zeta),        *)
(*   abc_scale_big_n (ceil exp(1000 n B)), abc_scale_gamma (1/S^3),          *)
(*   abc_scale_a (1/S^7), abc_scale_beta (1/S^10), abc_scale_lam (1/S^5),    *)
(*   abc_scale_kappa (S^11), abc_scale_cmask (S^20). They are defined for    *)
(*   every pair s, valid or not.                                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Scales: the accessors and the validity predicate.                         *)
(* ------------------------------------------------------------------------- *)

let abc_scale_s = new_definition
 `abc_scale_s (s:real#num) = FST s`;;

let abc_scale_n = new_definition
 `abc_scale_n (s:real#num) = SND s`;;

let abc_scale = new_definition
 `abc_scale (s:real#num) <=> &10 pow 10 <= abc_scale_s s /\ 1 <= abc_scale_n s`;;

let ABC_SCALE_PAIR = prove
 (`!(S:real) (n:num).
        abc_scale_s (S,n) = S /\ abc_scale_n (S,n) = n /\
        (abc_scale (S,n) <=> &10 pow 10 <= S /\ 1 <= n)`,
  REWRITE_TAC[abc_scale; abc_scale_s; abc_scale_n]);;

(* ------------------------------------------------------------------------- *)
(* Derived parameters.                                                       *)
(* ------------------------------------------------------------------------- *)

let abc_scale_cstar = new_definition
 `abc_scale_cstar (s:real#num) = abc_scale_s s pow 2`;;

let abc_scale_rho = new_definition
 `abc_scale_rho (s:real#num) = &1 / abc_scale_s s pow 3`;;

let abc_scale_zeta = new_definition
 `abc_scale_zeta (s:real#num) = &1 / abc_scale_s s`;;

let abc_scale_b = new_definition
 `abc_scale_b (s:real#num) = abc_scale_s s pow 200`;;

let abc_scale_mstar = new_definition
 `abc_scale_mstar (s:real#num) =
    abc_nat_ceil(exp(&100 * &(abc_scale_n s) * abc_scale_b s))`;;

let abc_scale_separation = new_definition
 `abc_scale_separation (s:real#num) =
    &1 + &64 * &(abc_scale_mstar s) / abc_scale_zeta s`;;

let abc_scale_big_n = new_definition
 `abc_scale_big_n (s:real#num) =
    abc_nat_ceil(exp(&1000 * &(abc_scale_n s) * abc_scale_b s))`;;

let abc_scale_gamma = new_definition
 `abc_scale_gamma (s:real#num) = &1 / abc_scale_s s pow 3`;;

let abc_scale_a = new_definition
 `abc_scale_a (s:real#num) = &1 / abc_scale_s s pow 7`;;

let abc_scale_beta = new_definition
 `abc_scale_beta (s:real#num) = &1 / abc_scale_s s pow 10`;;

let abc_scale_lam = new_definition
 `abc_scale_lam (s:real#num) = &1 / abc_scale_s s pow 5`;;

let abc_scale_kappa = new_definition
 `abc_scale_kappa (s:real#num) = abc_scale_s s pow 11`;;

let abc_scale_cmask = new_definition
 `abc_scale_cmask (s:real#num) = abc_scale_s s pow 20`;;

(* ------------------------------------------------------------------------- *)
(* The ceiling abc_scale_big_n, characterized.                               *)
(* ------------------------------------------------------------------------- *)

let ABC_SCALE_BIG_N_LE_IFF = prove
 (`!(s:real#num) m.
        abc_scale_big_n s <= m <=>
        exp(&1000 * &(abc_scale_n s) * abc_scale_b s) <= &m`,
  REWRITE_TAC[abc_scale_big_n; ABC_NAT_CEIL_LE]);;
