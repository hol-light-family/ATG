(* ========================================================================= *)
(* Inputs for the finite obstruction at a scale: small integer vectors at    *)
(* separated heights (Theorem Finite obstruction (i)), with a Witt length    *)
(* s, an axis of variables, a power of two Q (Q^2 divides the number of      *)
(* channels) and a digit parameter k >= exp(S^225).                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A seed is a record of the new type abc_seed,                            *)
(*     abc_seed_mk s axis Q k z H                                            *)
(*   with accessors abc_seed_s (Witt length), abc_seed_axis, abc_seed_q,     *)
(*   abc_seed_k, abc_seed_z, abc_seed_h, and the validity predicate          *)
(*   abc_seed sc seed for a scale sc:real#num (ABC/abc_scale.ml), the        *)
(*   conjunction of the conditions.                                          *)
(* - The axis is a FINITE nonempty set axis:idx->bool of the universal index *)
(*   type of Tensor/tr_basic.ml. The labels are the numbers                  *)
(*   i < abc_scale_big_n sc; z and H are z:num->idx->int and H:num->real     *)
(*   (values on the labels and the axis matter).                             *)
(* - The logarithm of the cardinal of the axis, in the lower bound           *)
(*   k * log(CARD axis) <= H i, is plain log (the axis is nonempty).         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_basic.ml";;
needs "ABC/abc_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_seed_INDUCT,abc_seed_RECURSION = define_type
 "abc_seed = abc_seed_mk num (idx->bool) num real (num->idx->int) (num->real)";;

let abc_seed_s = define
 `abc_seed_s (abc_seed_mk s axis Q (k:real) z H) = s`;;

let abc_seed_axis = define
 `abc_seed_axis (abc_seed_mk s axis Q (k:real) z H) = axis`;;

let abc_seed_q = define
 `abc_seed_q (abc_seed_mk s axis Q (k:real) z H) = Q`;;

let abc_seed_k = define
 `abc_seed_k (abc_seed_mk s axis Q (k:real) z H) = k`;;

let abc_seed_z = define
 `abc_seed_z (abc_seed_mk s axis Q (k:real) z H) = z`;;

let abc_seed_h = define
 `abc_seed_h (abc_seed_mk s axis Q (k:real) z H) = H`;;

let abc_seed = new_definition
 `abc_seed (sc:real#num) (seed:abc_seed) <=>
    10 EXP 6 <= abc_seed_s seed /\
    &(abc_seed_s seed) <= abc_scale_s sc /\
    FINITE (abc_seed_axis seed) /\ ~(abc_seed_axis seed = {}) /\
    2 <= abc_seed_q seed /\
    (?l. abc_seed_q seed = 2 EXP l) /\
    CARD (abc_seed_axis seed) <= abc_seed_q seed /\
    (abc_seed_q seed EXP 2) divides abc_scale_n sc /\
    exp(abc_scale_s sc pow 225) <= abc_seed_k seed /\
    (!i. i < abc_scale_big_n sc
         ==> abc_seed_k seed pow 2 <= abc_seed_h seed i) /\
    (!i. i < abc_scale_big_n sc
         ==> abc_seed_k seed * log(&(CARD (abc_seed_axis seed))) <=
             abc_seed_h seed i) /\
    (!i j. i < j /\ j < abc_scale_big_n sc
           ==> abc_scale_separation sc * abc_seed_h seed i <=
               abc_seed_h seed j) /\
    (!i x. i < abc_scale_big_n sc /\ x IN abc_seed_axis seed
           ==> abs(real_of_int(abc_seed_z seed i x)) <=
               exp(&2 * abc_seed_h seed i / abc_seed_k seed))`;;
