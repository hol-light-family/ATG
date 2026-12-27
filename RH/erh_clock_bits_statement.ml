(* ========================================================================= *)
(* The interface for bit and pad preparation, for a general number field K   *)
(* (the general version of RH/rh_clock_bits_statement.ml, which is the case  *)
(* K = Q). Given localized entries x on cells U, decompose them into bits,   *)
(* tensor in a fresh factor of independent labels (pads, raw or enhanced by  *)
(* the low reads) and prepare the low signals beta^r bit + pad, with their   *)
(* budget, cover property and birth pricing.                                 *)
(*                                                                           *)
(*   rh_clock_bits_idx, rh_clock_bits_ix  the index set of the low signals   *)
(*                                         and its codes (those of           *)
(*                                         RH/rh_clock_bits_statement.ml)    *)
(*   (A)erh_clock_bits, erh_clock_bits_mk  the data of a bit preparation     *)
(*   erh_clock_bits kh Q p C u V n Xs x U bs (:H) (:L)                       *)
(*                                         the conditions on the data bs     *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_low_signal.ml, Tensor/rh_price_view_cost.ml,  *)
(* RH/rh_clock_params.ml, RH/erh_primes_digit_defs.ml).                      *)
(*  - The number field K is kh:A ring, O_K is ring_of_integers kh. A digit   *)
(*    prime is Q:(A)erh_digit_prime_data with erh_digit_prime kh Q (which    *)
(*    includes number_field kh); its rational prime, its elements beta and   *)
(*    its cost are erh_digit_prime_q Q, erh_digit_prime_beta Q,              *)
(*    erh_digit_prime_c kh Q. The parameters are p with rh_clock_params p.   *)
(*    The width bound on O_K is erh_width_le (ring_of_integers kh), which    *)
(*    includes the typing (value in O_K).                                    *)
(*  - Label types are sets of idx: the labels of V:(real^2)view are its      *)
(*    carrier; the entries are indexed by a finite set Xs:idx->bool; the     *)
(*    entries and their cells are x:idx->num->idx->A and                     *)
(*    U:idx->real^2->bool, used on Xs, lanes j < n and labels in the         *)
(*    carrier.                                                               *)
(*  - The index set of the low signals (entries, lanes, bits and chunks) is  *)
(*    the set rh_clock_bits_idx Xs n Bs p of idx codes of                    *)
(*    RH/rh_clock_bits_statement.ml; the code of the tuple (a, j, b, i) is   *)
(*    rh_clock_bits_ix a j b i and the entry of a code k is ixfst k.         *)
(*  - The data of a bit preparation form the polymorphic record type         *)
(*    (A)erh_clock_bits (constructor erh_clock_bits_mk; components           *)
(*    erh_clock_bits_fresh, _fresh_plus, _big_bit, _bit, _c, _pad, _low).    *)
(*    The label sets are sets of idx: the fresh labels are the carrier of    *)
(*    the view erh_clock_bits_fresh bs (erh_clock_bits_fresh_plus bs has     *)
(*    the same carrier), the set of the bits is erh_clock_bits_big_bit bs    *)
(*    (a finite set; erh_clock_bits_bit bs is the bit function). The labels  *)
(*    of the product are the pair codes of ixprod (carrier V) (fresh         *)
(*    labels) (Tensor/tr_basic.ml), the product view is rh_view_prod V W,    *)
(*    and the first component of a label e is ixfst e. Signals on bits,      *)
(*    lanes, chunks and labels are HOL functions used there;                 *)
(*    erh_clock_bits_low bs maps the index set to records (A)erh_low.        *)
(*  - The conditions and the typing (a finite nonempty set of fresh labels,  *)
(*    a finite set of bits, valid lows on the product labels) form the       *)
(*    predicate erh_clock_bits kh Q p C u V n Xs x U bs (:H) (:L). Sums      *)
(*    over the bits are ring_sum (ring_of_integers kh), products and sums    *)
(*    of two elements ring_mul kh and ring_add kh, 0 and 1 are ring_0 kh     *)
(*    and ring_1 kh. The values of bit, c, pad are in O_K by the conditions  *)
(*    that a bit is ring_0 kh or ring_1 kh and by the width bounds on c and  *)
(*    pad (no separate typing). The condition on the prices is asked, as in  *)
(*    RH/rh_resonance_birth_defs.ml, for all cold prices over fields on      *)
(*    the two PHANTOM types H and L (the files that use it take H = A and    *)
(*    L = int). The interior is euclideanreal interior_of, the axis is       *)
(*    rh_axis.                                                               *)
(*  - No constant names the statement that bit preparations exist: it is     *)
(*    the theorem ERH_CLOCK_BITS_THM of RH/erh_clock_bits_result.ml, for     *)
(*    all types A of number fields and all phantom types H and L: for every  *)
(*    kh:A ring and digit prime Q, for all parameters p with                 *)
(*    rh_clock_params_big_b p large enough. That the carrier of V is finite  *)
(*    is a hypothesis; the typing of U (cells) and of the sets t of the      *)
(*    overlap condition are explicit.                                        *)
(*                                                                           *)
(* Priority: prioritize_real (widths, prices); ring elements are typed.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/rh_clock_params.ml";;
needs "RH/erh_comparison_low_signal.ml";;
needs "Tensor/rh_price_view_cost.ml";;
needs "RH/rh_clock_bits_statement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The data of a bit preparation.                                            *)
(* ------------------------------------------------------------------------- *)

let erh_clock_bits_INDUCT,erh_clock_bits_RECURSION = define_type
 "erh_clock_bits =
    erh_clock_bits_mk ((real^2)view) ((real^2)view) (idx->bool)
      (idx->num->idx->idx->A) (idx->A) (idx->num->idx->num->idx->A)
      (idx->(A)erh_low)";;

let erh_clock_bits_fresh = new_recursive_definition erh_clock_bits_RECURSION
 `erh_clock_bits_fresh
    (erh_clock_bits_mk fr frp bs (bit:idx->num->idx->idx->A) c pad low) = fr`;;

let erh_clock_bits_fresh_plus = new_recursive_definition
  erh_clock_bits_RECURSION
 `erh_clock_bits_fresh_plus
    (erh_clock_bits_mk fr frp bs (bit:idx->num->idx->idx->A) c pad low) = frp`;;

let erh_clock_bits_big_bit = new_recursive_definition erh_clock_bits_RECURSION
 `erh_clock_bits_big_bit
    (erh_clock_bits_mk fr frp bs (bit:idx->num->idx->idx->A) c pad low) = bs`;;

let erh_clock_bits_bit = new_recursive_definition erh_clock_bits_RECURSION
 `erh_clock_bits_bit
    (erh_clock_bits_mk fr frp bs (bit:idx->num->idx->idx->A) c pad low) =
  bit`;;

let erh_clock_bits_c = new_recursive_definition erh_clock_bits_RECURSION
 `erh_clock_bits_c
    (erh_clock_bits_mk fr frp bs (bit:idx->num->idx->idx->A) c pad low) = c`;;

let erh_clock_bits_pad = new_recursive_definition erh_clock_bits_RECURSION
 `erh_clock_bits_pad
    (erh_clock_bits_mk fr frp bs (bit:idx->num->idx->idx->A) c pad low) =
  pad`;;

let erh_clock_bits_low = new_recursive_definition erh_clock_bits_RECURSION
 `erh_clock_bits_low
    (erh_clock_bits_mk fr frp bs (bit:idx->num->idx->idx->A) c pad low) =
  low`;;

(* ------------------------------------------------------------------------- *)
(* Bit preparations: the typing and the conditions.                          *)
(* ------------------------------------------------------------------------- *)

let erh_clock_bits = new_definition
 `erh_clock_bits (kh:A ring) (Q:(A)erh_digit_prime_data) (p:rh_clock_params)
                 (C:num) (u:num) (V:(real^2)view) (n:num) (Xs:idx->bool)
                 (x:idx->num->idx->A) (U:idx->real^2->bool)
                 (bs:(A)erh_clock_bits) (hty:H->bool) (lty:L->bool) <=>
    let E = rh_view_carrier V
    and Fr = rh_view_carrier (erh_clock_bits_fresh bs)
    and Bs = erh_clock_bits_big_bit bs
    and bit = erh_clock_bits_bit bs
    and c = erh_clock_bits_c bs
    and pad = erh_clock_bits_pad bs
    and low = erh_clock_bits_low bs
    and B = rh_clock_params_big_b p in
    FINITE Fr /\ ~(Fr = {}) /\
    rh_view_carrier (erh_clock_bits_fresh_plus bs) = Fr /\
    FINITE Bs /\
    CARD Bs <= B EXP 3 /\
    (!a j e. a IN Xs /\ j < n /\ e IN ixprod E Fr
             ==> ring_sum (ring_of_integers kh) Bs
                   (\b. ring_mul kh (c b) (bit a j b e)) =
                 x a j (ixfst e)) /\
    (!b. b IN Bs ==> erh_width_le (ring_of_integers kh) (c b) (&B pow 2)) /\
    (!a j b e. a IN Xs /\ j < n /\ b IN Bs /\ e IN ixprod E Fr
               ==> bit a j b e = ring_0 kh \/ bit a j b e = ring_1 kh) /\
    (!a j b. a IN Xs /\ j < n /\ b IN Bs
             ==> rh_view_holds_on
                   (rh_view_center (rh_view_prod V (erh_clock_bits_fresh bs)))
                   (U a) (bit a j b)) /\
    (!a j b i e. a IN Xs /\ j < n /\ b IN Bs /\ i < B /\ e IN ixprod E Fr
                 ==> erh_width_le (ring_of_integers kh) (pad a j b i e)
                       (&B pow 2)) /\
    (!a j b i. a IN Xs /\ j < n /\ b IN Bs /\ i < B
               ==> rh_view_holds_on
                     (rh_view_center (rh_view_prod V (erh_clock_bits_fresh bs)))
                     (U a) (pad a j b i)) /\
    (!a j b i. a IN Xs /\ j < n /\ b IN Bs /\ i < B
               ==> rh_view_has
                     (rh_view_center
                        (rh_view_prod V (erh_clock_bits_fresh_plus bs)))
                     (rh_clock_params_v p % rh_axis) (pad a j b i)) /\
    (!k. k IN rh_clock_bits_idx Xs n Bs p
         ==> erh_low kh Q (ixprod E Fr) (low k)) /\
    erh_low_ok (rh_view_prod V (erh_clock_bits_fresh bs)) n
      (rh_clock_bits_idx Xs n Bs p) low
      (&(rh_clock_params_m p) * &u pow 10)
      (&(rh_clock_params_m p) pow (100 * (C + 1))) /\
    (!a j b i e. a IN Xs /\ j < n /\ b IN Bs /\ i < B /\ e IN ixprod E Fr
                 ==> erh_low_x (low (rh_clock_bits_ix a j b i)) e =
                     ring_add kh
                       (ring_mul kh
                          (erh_digit_prime_beta Q (rh_clock_params_r p))
                          (bit a j b e))
                       (pad a j b i e)) /\
    (!k e. k IN rh_clock_bits_idx Xs n Bs p /\ e IN ixprod E Fr
           ==> erh_width_le (ring_of_integers kh) (erh_low_x (low k) e)
                 (&B pow 2 + &(rh_clock_params_r p) * erh_digit_prime_c kh Q)) /\
    &(rh_clock_params_r p) * erh_digit_prime_c kh Q <= &B pow 402 /\
    (!k. k IN rh_clock_bits_idx Xs n Bs p
         ==> erh_low_cell (low k) = U (ixfst k)) /\
    (!k. k IN rh_clock_bits_idx Xs n Bs p
         ==> erh_low_v (low k) = rh_clock_params_v p) /\
    (!l. &1 / &u <= l /\ l <= &u
         ==> ?i. i < B /\
                 !s. rh_clock_params_a p / &4 <= s /\
                     s <= &8 * rh_clock_params_b p
                     ==> (!a j b. a IN Xs /\ j < n /\ b IN Bs
                                  ==> l * s IN
                                      euclideanreal interior_of
                                      rh_primes_band_carrier
                                        (erh_low_big_s
                                           (low (rh_clock_bits_ix a j b i)))) /\
                         &1 < rh_clock_params_v p * s) /\
    erh_view_with_lows Q (rh_view_prod V (erh_clock_bits_fresh bs))
      (rh_clock_bits_idx Xs n Bs p) low =
    rh_view_prod V (erh_clock_bits_fresh_plus bs) /\
    (!(k:H ring) PH (l:L ring) PJ.
        rh_cold_price k PH /\ rh_cold_price l PJ
        ==> rh_price_center l PJ (erh_clock_bits_fresh_plus bs) =
            rh_price_center k PH (erh_clock_bits_fresh bs) +
            erh_charge Q (rh_clock_bits_idx Xs n Bs p) low)`;;
