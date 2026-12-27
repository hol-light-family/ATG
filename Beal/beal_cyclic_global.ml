(* ========================================================================= *)
(* Definitions only; nothing to prove.                                       *)
(*                                                                           *)
(* Beal's conjecture, the bridge: the notions of the global cyclic height    *)
(* inequality. The inequality itself is the statement of the theorem         *)
(* BEAL_CYCLIC_BRIDGE (Beal/beal_cyclic_bridge.ml); no constant names it.    *)
(* It is the interface between the two halves of the bridge: one half        *)
(* proves it from the spectral inequality (Beal/beal_cyclic_bridge.ml),      *)
(* the other derives from it the seven explicit bounds of the application    *)
(* layer (Beal/beal_cyclic_rational.ml,                                      *)
(* Beal/beal_cyclic_degree_six_bound.ml,                                     *)
(* Beal/beal_cyclic_degree_twelve_estimate.ml,                               *)
(* Beal/beal_cyclic_twocubes_height.ml).                                     *)
(* The local predicate of the statement is beal_cyclic_shape_local           *)
(* (Beal/beal_cyclic_local.ml).                                              *)
(*                                                                           *)
(* The constants (representation: Beal/beal_cyclic_jets.ml).                 *)
(* - The algebraic numbers are those inside the complex numbers              *)
(*   (algebraic_numbers).                                                    *)
(* - beal_cyclic_prime_sum g, for g:num->real: the sum over the set of the   *)
(*   primes of g p * log p. The HOL sum over an infinite set is the sum      *)
(*   over the support when that is finite and 0 otherwise. Only the values   *)
(*   of g at primes matter.                                                  *)
(* - That g has finite support is FINITE {p | prime p /\ ~(g p = &0)}.       *)
(* - beal_cyclic_budget q: the budget (4.83 is &483 / &100).                 *)
(* - beal_cyclic_inverse_stable w r: for t in r and a ring homomorphism g    *)
(*   of algebraic_numbers into itself, g t is in r if g fixes w, and         *)
(*   inv(g t) is in r otherwise.                                             *)
(* - beal_cyclic_pad_val p f x = -log(f x) / log p, for an absolute value f  *)
(*   above p. The definition gives 0 at x = 0 explicitly, since log(&0) is   *)
(*   not specified in HOL Light.                                             *)
(* - beal_cyclic_shape_pad_min s p f a b: 2 / n times the smaller of the     *)
(*   values of a and b (n = beal_cyclic_shape_n s).                          *)
(*                                                                           *)
(* The variables of the statement of BEAL_CYCLIC_BRIDGE:                     *)
(*   s, w                 with beal_cyclic_shape_root s w (so w is           *)
(*                        algebraic)                                         *)
(*   r                    a finite set of algebraic numbers                  *)
(*   k                    a finite nonempty set of natural numbers (the      *)
(*                        index set); CARD k, sum k                          *)
(*   a, b : num->complex  algebraic on k                                     *)
(*   q, h : real                                                             *)
(*   g, cap : num->real   functions on the primes                            *)
(*   em                   with ring_homomorphism                             *)
(*                        (algebraic_numbers,complex_ring) em                *)
(*   p, f                 with beal_pabs p f: an absolute value f above p    *)
(* Powers of nonnegative reals with a real exponent are rpow.                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index set is a finite nonempty set of natural numbers.              *)
(* - The p-adic side is given by the absolute values above p, and the jets   *)
(*   inside the local predicate are jets with algebraic values               *)
(*   (Beal/beal_cyclic_jets.ml). The hypothesis on the local data is what    *)
(*   the proofs of the seven bounds provide, since they only use the         *)
(*   algebra of jets.                                                        *)
(* - Membership in the algebraic numbers is explicit: r SUBSET the           *)
(*   algebraic numbers, a i and b i algebraic for i in k.                    *)
(*                                                                           *)
(* Used in Beal/beal_cyclic_fiber_global.ml (BEAL_CYCLIC_FIBER_BOUND),       *)
(* Beal/beal_cyclic_degree_six_bound.ml and                                  *)
(* Beal/beal_cyclic_degree_twelve_bound.ml, which cite the inequality, and   *)
(* in Beal/beal_cyclic_bridge.ml, which proves it.                           *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_local.ml";;

prioritize_real();;
prioritize_num();;

let beal_cyclic_prime_sum = new_definition
 `beal_cyclic_prime_sum (g:num->real) =
        sum {p | prime p} (\p. g p * log(&p))`;;

(* Budget: the frequency band and the frame size. Uses the numerical upper   *)
(* bound -2 gamma - 2 log(2 pi) < -4.83.                                     *)

let beal_cyclic_budget = new_definition
 `beal_cyclic_budget (q:real) =
        &2 * log q + &2 * (q / (q - &1) * log q - log(q - &1)) -
        &483 / &100`;;

let beal_cyclic_inverse_stable = new_definition
 `beal_cyclic_inverse_stable (w:complex) (r:complex->bool) <=>
        !t g. t IN r /\
              ring_homomorphism(algebraic_numbers,algebraic_numbers) g
              ==> (g w = w ==> g t IN r) /\
                  (~(g w = w) ==> inv(g t) IN r)`;;

let beal_cyclic_pad_val = new_definition
 `beal_cyclic_pad_val (p:num) (f:complex->real) (x:complex) =
        if x = Cx(&0) then &0 else --(log(f x)) / log(&p)`;;

let beal_cyclic_shape_pad_min = new_definition
 `beal_cyclic_shape_pad_min (s:beal_cyclic_shape) (p:num)
                            (f:complex->real) (a:complex) (b:complex) =
        &2 / &(beal_cyclic_shape_n s) *
        min (beal_cyclic_pad_val p f a) (beal_cyclic_pad_val p f b)`;;
