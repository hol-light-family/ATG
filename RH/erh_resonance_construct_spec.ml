(* ========================================================================= *)
(* The statement of the pulse construction, for a general number field K.    *)
(* General version of RH/rh_resonance_construct_spec.ml. For any initial     *)
(* state with the specified access to controller and inputs, the abstract    *)
(* pulse circuit is realized on an extension with bounded birth error, with  *)
(* width bounds on the packets multiplied in the final fork and on the       *)
(* output. Lead and full values run together, in the product ring            *)
(* O_K x O_K. No constant names the statement: it is the statement of the    *)
(* theorem ERH_RESONANCE_CONSTRUCT of RH/erh_resonance_construct_pulse.ml,   *)
(* written with the constants of this file:                                  *)
(*                                                                           *)
(*   erh_resonance_narrow r n Es x h          the width bound h for both     *)
(*                                            components of the signal x     *)
(*   erh_resonance_branch_narrow r p n Es b h the same for the signals of    *)
(*                                            the branch b at every bin      *)
(*                                                                           *)
(* Encoding (RH/erh_primes_digit_defs.ml; the circuits of                    *)
(* RH/rh_resonance_circuit.ml, already general in the ring of values).       *)
(* - erh_resonance_narrow and erh_resonance_branch_narrow are stated for a   *)
(*   ring r:A ring, with the ring-generic width bound erh_width_le r (it     *)
(*   includes membership in the carrier of r). They take the number n of     *)
(*   lanes and the label set Es; the bounds are required on the lanes i < n  *)
(*   and labels in Es. For O_K x O_K, r is ring_of_integers kh; then         *)
(*   erh_resonance_narrow includes the typing of the signal (values in       *)
(*   O_K x O_K on the lanes and labels).                                     *)
(* - The statement quantifies over number fields. As ERH_FAN_SPLITTING and   *)
(*   ERH_HAS_DIGIT_PRIMES it has a phantom argument (aty:A->bool), a binder  *)
(*   of the statement that the statement does not name, and quantifies over  *)
(*   all rings kh:A ring with number_field kh (the number fields on the type *)
(*   A); it is proved for all A (RH/erh_resonance_construct_pulse.ml) and    *)
(*   its users take (:A) for their field kh:A ring. The product ring         *)
(*   O_K x O_K is prod_ring (ring_of_integers kh) (ring_of_integers kh).     *)
(* - States, homs and rh_birth_born are those of                             *)
(*   RH/rh_resonance_birth_defs.ml; the phantom arguments (kty:K->bool)      *)
(*   (lty:L->bool) of rh_birth_born (the two coefficient types of the cold   *)
(*   prices) are binders of the statement (its users take (:A) and (:int)).  *)
(*   Setups, forks and rh_resonance_fork_final are those of                  *)
(*   RH/rh_resonance_circuit.ml at the ring O_K x O_K; that the controller   *)
(*   and the inputs of the setup s are ctrl and Y composed with f            *)
(*   (rh_resonance_setup_ctrl s e = ctrl (f e),                              *)
(*   rh_resonance_setup_y s a e = Y a (f e)) is stated on the labels of the  *)
(*   new state (and the lanes); that ctrl gives permutations of the lanes on *)
(*   the labels of S is a hypothesis; that Y has values in O_K x O_K is part *)
(*   of the hypothesis erh_resonance_narrow at Y and log B.                  *)
(* - The width bound of the conclusion is the real                           *)
(*   &(rh_resonance_params_k p) times log(rh_resonance_params_b p) pow 4.    *)
(* - Auxiliary lemmas (O_K closure and the operations of O_K written with    *)
(*   those of kh): ERH_RESONANCE_OK_CARRIER, _OK_0, _OK_OPS, _OK_SUM,        *)
(*   _OK_SUM_EQ, _OK_WIDTH.                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/erh_primes_digit_width.ml";;
needs "RH/rh_resonance_birth_defs.ml";;
needs "RH/rh_resonance_circuit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_resonance_narrow = new_definition
 `erh_resonance_narrow (r:A ring) (n:num) (Es:idx->bool) (x:num->idx->A#A)
                       (h:real) <=>
    !i e. i < n /\ e IN Es
          ==> erh_width_le r (FST (x i e)) h /\ erh_width_le r (SND (x i e)) h`;;

let erh_resonance_branch_narrow = new_definition
 `erh_resonance_branch_narrow (r:A ring) (p:num#real) (n:num) (Es:idx->bool)
                              (b:(A#A)rh_resonance_branch) (h:real) <=>
    (!i. i IN rh_resonance_params_bin p
         ==> erh_resonance_narrow r n Es (rh_resonance_branch_x b i) h) /\
    (!j. j IN rh_resonance_params_bin p
         ==> erh_resonance_narrow r n Es (rh_resonance_branch_y b j) h)`;;

(* ------------------------------------------------------------------------- *)
(* Integers of kh: closure and widths, with the operations of kh.            *)
(* ------------------------------------------------------------------------- *)

let ERH_RESONANCE_OK_CARRIER = prove
 (`!(kh:A ring) x.
        x IN ring_carrier(ring_of_integers kh) ==> x IN ring_carrier kh`,
  MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

let ERH_RESONANCE_OK_0 = prove
 (`!(kh:A ring). ring_0 kh IN ring_carrier(ring_of_integers kh) /\
                 ring_1 kh IN ring_carrier(ring_of_integers kh)`,
  ASM_SMT_TAC[RING_0; RING_1; RING_OF_INTEGERS]);;

let ERH_RESONANCE_OK_OPS = prove
 (`!(kh:A ring) x y n.
        x IN ring_carrier(ring_of_integers kh) /\
        y IN ring_carrier(ring_of_integers kh)
        ==> ring_add kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_mul kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_sub kh x y IN ring_carrier(ring_of_integers kh) /\
            ring_neg kh x IN ring_carrier(ring_of_integers kh) /\
            ring_pow kh x n IN ring_carrier(ring_of_integers kh)`,
  SMT_TAC[RING_ADD; RING_MUL; RING_SUB; RING_NEG; RING_POW; RING_OF_INTEGERS]);;

let ERH_RESONANCE_OK_SUM = prove
 (`!(kh:A ring) s (f:K->A).
        (!x. x IN s ==> f x IN ring_carrier(ring_of_integers kh))
        ==> ring_sum kh s f IN ring_carrier(ring_of_integers kh)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`kh:A ring`;
                 `\x:A. x IN ring_carrier(ring_of_integers (kh:A ring))`;
                 `f:K->A`; `s:K->bool`] RING_SUM_CLOSED) THEN
  ASM_SIMP_TAC[ERH_RESONANCE_OK_0; ERH_RESONANCE_OK_OPS]);;

let ERH_RESONANCE_OK_SUM_EQ = prove
 (`!(kh:A ring) s (f:K->A).
        (!x. x IN s ==> f x IN ring_carrier(ring_of_integers kh))
        ==> ring_sum (ring_of_integers kh) s f = ring_sum kh s f`,
  MATCH_ACCEPT_TAC RING_SUM_RING_OF_INTEGERS);;

let ERH_RESONANCE_OK_WIDTH = prove
 (`!(kh:A ring) x y h h'.
        (erh_width_le (ring_of_integers kh) x h /\
         erh_width_le (ring_of_integers kh) y h
         ==> erh_width_le (ring_of_integers kh) (ring_add kh x y)
               (h + log(&2)) /\
             erh_width_le (ring_of_integers kh) (ring_sub kh x y)
               (h + log(&2))) /\
        (erh_width_le (ring_of_integers kh) x h /\
         erh_width_le (ring_of_integers kh) y h'
         ==> erh_width_le (ring_of_integers kh) (ring_mul kh x y) (h + h')) /\
        (erh_width_le (ring_of_integers kh) x h
         ==> erh_width_le (ring_of_integers kh) (ring_neg kh x) h)`,
  ASM_SMT_TAC[ERH_WIDTH_LE_ADD_SAME; ERH_WIDTH_LE_SUB_SAME; ERH_WIDTH_LE_MUL;
    ERH_WIDTH_LE_NEG; RING_OF_INTEGERS]);;
