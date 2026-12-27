(* ========================================================================= *)
(* The statement of the pulse construction. For any initial state with the   *)
(* specified access to controller and inputs, the abstract pulse circuit is  *)
(* realized on an extension with bounded birth error, with width bounds on   *)
(* the packets multiplied in the final fork and on the output. Lead and      *)
(* full values run together, in the product ring. No constant names the      *)
(* statement: it is the statement of the theorem RH_RESONANCE_CONSTRUCT of   *)
(* RH/rh_resonance_construct_pulse.ml, written with the constants of this    *)
(* file:                                                                     *)
(*                                                                           *)
(*   rh_resonance_narrow n Es x h            the width bound h for both      *)
(*                                           components of the signal x      *)
(*   rh_resonance_branch_narrow p n Es b h   the same for the signals of     *)
(*                                           the branch b at every bin       *)
(*                                                                           *)
(* Encoding (K = Q, so the ring of integers is Z and the statement has no    *)
(* quantifier over number fields).                                           *)
(* - rh_resonance_narrow is stated for signals of pairs of integers,         *)
(*   int#int, with the width bound rh_width_le of                            *)
(*   RH/rh_primes_digit_defs.ml. rh_resonance_narrow and                     *)
(*   rh_resonance_branch_narrow take the number n of lanes and the label     *)
(*   set Es; the bounds are required on the lanes i < n and labels in Es.    *)
(* - The product ring of the integers with itself is                         *)
(*   prod_ring integer_ring integer_ring (carrier: all pairs).               *)
(* - States, homs and rh_birth_born are those of                             *)
(*   RH/rh_resonance_birth_defs.ml; the phantom arguments (kty:K->bool)      *)
(*   (lty:L->bool) of rh_birth_born (the two coefficient types of the cold   *)
(*   prices) are binders of the statement. Setups, forks and                 *)
(*   rh_resonance_fork_final are those of RH/rh_resonance_circuit.ml; that   *)
(*   the controller and the inputs of the setup s are ctrl and Y composed    *)
(*   with f (rh_resonance_setup_ctrl s e = ctrl (f e),                       *)
(*   rh_resonance_setup_y s a e = Y a (f e)) is stated on the labels of the  *)
(*   new state (and the lanes); that ctrl gives permutations of the lanes on *)
(*   the labels of S is a hypothesis; Y needs no typing (all pairs of        *)
(*   integers).                                                              *)
(* - The width bound of the conclusion is the real                           *)
(*   &(rh_resonance_params_k p) times log(rh_resonance_params_b p) pow 4.    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_digit_defs.ml";;
needs "RH/rh_resonance_birth_defs.ml";;
needs "RH/rh_resonance_circuit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_narrow = new_definition
 `rh_resonance_narrow (n:num) (Es:idx->bool) (x:num->idx->int#int) (h:real) <=>
    !i e. i < n /\ e IN Es
          ==> rh_width_le (FST (x i e)) h /\ rh_width_le (SND (x i e)) h`;;

let rh_resonance_branch_narrow = new_definition
 `rh_resonance_branch_narrow (p:num#real) (n:num) (Es:idx->bool)
                             (b:(int#int)rh_resonance_branch) (h:real) <=>
    (!i. i IN rh_resonance_params_bin p
         ==> rh_resonance_narrow n Es (rh_resonance_branch_x b i) h) /\
    (!j. j IN rh_resonance_params_bin p
         ==> rh_resonance_narrow n Es (rh_resonance_branch_y b j) h)`;;
