(* ========================================================================= *)
(* The interface for bit and pad preparation. Given localized entries x on   *)
(* cells U, decompose them into bits, tensor in a fresh factor of            *)
(* independent labels (pads, raw or enhanced by the low reads) and prepare   *)
(* the low signals beta^r bit + pad, with their budget, cover property and   *)
(* birth pricing.                                                            *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_comparison_low_signal.ml,                          *)
(* Tensor/rh_price_view_cost.ml, RH/rh_clock_params.ml,                      *)
(* RH/rh_primes_digit_defs.ml).                                              *)
(*  - A digit prime is a prime q (its elements beta and its cost are         *)
(*    rh_digit_prime_beta q, rh_digit_prime_c q); the parameters are p with  *)
(*    rh_clock_params p.                                                     *)
(*  - Label types are sets of idx: the labels of V:(real^2)view are its      *)
(*    carrier; the entries are indexed by a finite set Xs:idx->bool; the     *)
(*    entries and their cells are x:idx->num->idx->int and                   *)
(*    U:idx->real^2->bool, used on Xs, lanes j < n and labels in the         *)
(*    carrier.                                                               *)
(*  - The index set of the low signals (entries, lanes, bits and chunks) is  *)
(*    the set rh_clock_bits_idx Xs n Bs p of idx codes (ixprod and ixnums    *)
(*    of Tensor/tr_basic.ml, as the low index sets J:idx->bool of            *)
(*    RH/rh_comparison_digit_circuit.ml); the code of the tuple              *)
(*    (a, j, b, i) is rh_clock_bits_ix a j b i and the entry of a code k is  *)
(*    ixfst k.                                                               *)
(*  - The data of a bit preparation form the record type rh_clock_bits       *)
(*    (constructor rh_clock_bits_mk; components rh_clock_bits_fresh,         *)
(*    _fresh_plus, _big_bit, _bit, _c, _pad, _low). The label sets are sets  *)
(*    of idx: the fresh labels are the carrier of the view                   *)
(*    rh_clock_bits_fresh bs (rh_clock_bits_fresh_plus bs has the same       *)
(*    carrier), the set of the bits is rh_clock_bits_big_bit bs (a finite    *)
(*    set; rh_clock_bits_bit bs is the bit function). The labels of the      *)
(*    product are the pair codes of ixprod (carrier V) (fresh labels)        *)
(*    (Tensor/tr_basic.ml), the product view is rh_view_prod V W, and the    *)
(*    first component of a label e is ixfst e. Signals on bits, lanes,       *)
(*    chunks and labels are HOL functions used there; rh_clock_bits_low bs   *)
(*    maps the index set to records rh_low.                                  *)
(*  - The conditions and the typing (a finite nonempty set of fresh labels,  *)
(*    a finite set of bits, valid lows on the product labels) form the       *)
(*    predicate rh_clock_bits q p C u V n Xs x U bs (:H) (:L). The           *)
(*    condition on the prices is asked, as in                                *)
(*    RH/rh_resonance_birth_defs.ml, for all cold prices over fields on      *)
(*    the two PHANTOM types H and L. Sums over the bits are isum, the        *)
(*    interior is euclideanreal interior_of, the axis is rh_axis.            *)
(*  - No constant names the statement that bit preparations exist: it is     *)
(*    the theorem RH_CLOCK_BITS_THM of RH/rh_clock_bits_result.ml, for all   *)
(*    phantom types H and L: for every digit prime q, for all parameters p   *)
(*    with rh_clock_params_big_b p large enough. That the carrier of V is    *)
(*    finite is a hypothesis; the typing of U (cells) and of the sets t of   *)
(*    the overlap condition are explicit.                                    *)
(*                                                                           *)
(* Priority: prioritize_real (widths, prices); integers are typed.           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_params.ml";;
needs "RH/rh_comparison_low_signal.ml";;
needs "Tensor/rh_price_view_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Indexing of pads: entry, lane, bit and chunk.                             *)
(* ------------------------------------------------------------------------- *)

let rh_clock_bits_ix = new_definition
 `rh_clock_bits_ix (a:idx) (j:num) (b:idx) (i:num) =
    ixpair a (ixpair (Ixn j) (ixpair b (Ixn i)))`;;

let rh_clock_bits_idx = new_definition
 `rh_clock_bits_idx (Xs:idx->bool) (n:num) (Bs:idx->bool)
                    (p:rh_clock_params) =
    ixprod Xs (ixprod (ixnums n)
                      (ixprod Bs (ixnums (rh_clock_params_big_b p))))`;;

(* ------------------------------------------------------------------------- *)
(* The data of a bit preparation.                                            *)
(* ------------------------------------------------------------------------- *)

let rh_clock_bits_INDUCT,rh_clock_bits_RECURSION = define_type
 "rh_clock_bits =
    rh_clock_bits_mk ((real^2)view) ((real^2)view) (idx->bool)
      (idx->num->idx->idx->int) (idx->int) (idx->num->idx->num->idx->int)
      (idx->rh_low)";;

let rh_clock_bits_fresh = define
 `rh_clock_bits_fresh (rh_clock_bits_mk fr frp bs bit c pad low) = fr`;;

let rh_clock_bits_fresh_plus = define
 `rh_clock_bits_fresh_plus (rh_clock_bits_mk fr frp bs bit c pad low) = frp`;;

let rh_clock_bits_big_bit = define
 `rh_clock_bits_big_bit (rh_clock_bits_mk fr frp bs bit c pad low) = bs`;;

let rh_clock_bits_bit = define
 `rh_clock_bits_bit (rh_clock_bits_mk fr frp bs bit c pad low) = bit`;;

let rh_clock_bits_c = define
 `rh_clock_bits_c (rh_clock_bits_mk fr frp bs bit c pad low) = c`;;

let rh_clock_bits_pad = define
 `rh_clock_bits_pad (rh_clock_bits_mk fr frp bs bit c pad low) = pad`;;

let rh_clock_bits_low = define
 `rh_clock_bits_low (rh_clock_bits_mk fr frp bs bit c pad low) = low`;;

(* ------------------------------------------------------------------------- *)
(* Bit preparations: the typing and the conditions.                          *)
(* ------------------------------------------------------------------------- *)

let rh_clock_bits = new_definition
 `rh_clock_bits (q:num) (p:rh_clock_params) (C:num) (u:num)
                (V:(real^2)view) (n:num) (Xs:idx->bool)
                (x:idx->num->idx->int) (U:idx->real^2->bool)
                (bs:rh_clock_bits) (hty:H->bool) (lty:L->bool) <=>
    let E = rh_view_carrier V
    and Fr = rh_view_carrier (rh_clock_bits_fresh bs)
    and Bs = rh_clock_bits_big_bit bs
    and bit = rh_clock_bits_bit bs
    and c = rh_clock_bits_c bs
    and pad = rh_clock_bits_pad bs
    and low = rh_clock_bits_low bs
    and B = rh_clock_params_big_b p in
    FINITE Fr /\ ~(Fr = {}) /\
    rh_view_carrier (rh_clock_bits_fresh_plus bs) = Fr /\
    FINITE Bs /\
    CARD Bs <= B EXP 3 /\
    (!a j e. a IN Xs /\ j < n /\ e IN ixprod E Fr
             ==> isum Bs (\b. c b * bit a j b e) = x a j (ixfst e)) /\
    (!b. b IN Bs ==> rh_width_le (c b) (&B pow 2)) /\
    (!a j b e. a IN Xs /\ j < n /\ b IN Bs /\ e IN ixprod E Fr
               ==> bit a j b e = &0 \/ bit a j b e = &1) /\
    (!a j b. a IN Xs /\ j < n /\ b IN Bs
             ==> rh_view_holds_on
                   (rh_view_center (rh_view_prod V (rh_clock_bits_fresh bs)))
                   (U a) (bit a j b)) /\
    (!a j b i e. a IN Xs /\ j < n /\ b IN Bs /\ i < B /\ e IN ixprod E Fr
                 ==> rh_width_le (pad a j b i e) (&B pow 2)) /\
    (!a j b i. a IN Xs /\ j < n /\ b IN Bs /\ i < B
               ==> rh_view_holds_on
                     (rh_view_center (rh_view_prod V (rh_clock_bits_fresh bs)))
                     (U a) (pad a j b i)) /\
    (!a j b i. a IN Xs /\ j < n /\ b IN Bs /\ i < B
               ==> rh_view_has
                     (rh_view_center
                        (rh_view_prod V (rh_clock_bits_fresh_plus bs)))
                     (rh_clock_params_v p % rh_axis) (pad a j b i)) /\
    (!k. k IN rh_clock_bits_idx Xs n Bs p ==> rh_low q (ixprod E Fr) (low k)) /\
    rh_low_ok (rh_view_prod V (rh_clock_bits_fresh bs)) n
      (rh_clock_bits_idx Xs n Bs p) low
      (&(rh_clock_params_m p) * &u pow 10)
      (&(rh_clock_params_m p) pow (100 * (C + 1))) /\
    (!a j b i e. a IN Xs /\ j < n /\ b IN Bs /\ i < B /\ e IN ixprod E Fr
                 ==> rh_low_x (low (rh_clock_bits_ix a j b i)) e =
                     rh_digit_prime_beta q (rh_clock_params_r p) * bit a j b e +
                     pad a j b i e) /\
    (!k e. k IN rh_clock_bits_idx Xs n Bs p /\ e IN ixprod E Fr
           ==> rh_width_le (rh_low_x (low k) e)
                 (&B pow 2 + &(rh_clock_params_r p) * rh_digit_prime_c q)) /\
    &(rh_clock_params_r p) * rh_digit_prime_c q <= &B pow 402 /\
    (!k. k IN rh_clock_bits_idx Xs n Bs p
         ==> rh_low_cell (low k) = U (ixfst k)) /\
    (!k. k IN rh_clock_bits_idx Xs n Bs p
         ==> rh_low_v (low k) = rh_clock_params_v p) /\
    (!l. &1 / &u <= l /\ l <= &u
         ==> ?i. i < B /\
                 !s. rh_clock_params_a p / &4 <= s /\
                     s <= &8 * rh_clock_params_b p
                     ==> (!a j b. a IN Xs /\ j < n /\ b IN Bs
                                  ==> l * s IN
                                      euclideanreal interior_of
                                      rh_primes_band_carrier
                                        (rh_low_big_s
                                           (low (rh_clock_bits_ix a j b i)))) /\
                         &1 < rh_clock_params_v p * s) /\
    rh_view_with_lows q (rh_view_prod V (rh_clock_bits_fresh bs))
      (rh_clock_bits_idx Xs n Bs p) low =
    rh_view_prod V (rh_clock_bits_fresh_plus bs) /\
    (!(k:H ring) PH (l:L ring) PJ.
        rh_cold_price k PH /\ rh_cold_price l PJ
        ==> rh_price_center l PJ (rh_clock_bits_fresh_plus bs) =
            rh_price_center k PH (rh_clock_bits_fresh bs) +
            rh_charge q (rh_clock_bits_idx Xs n Bs p) low)`;;
