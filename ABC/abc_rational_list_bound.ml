(* ========================================================================= *)
(* Length and spacing for a list of exceptional triples. With the digit      *)
(* parameter a power of two above exp(s^225) (abc_rational_param_in_scale),  *)
(* the obstruction scale is S = s with k^6 channels; the list length is      *)
(* (k + 1)^(3 E) (N + exclusions), and ABC_RATIONAL_FORBIDDEN of             *)
(* ABC/abc_rational_assembly.ml says that no list of that length of bad      *)
(* triples is spaced by the separation ratio of the scale.                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Parameters and triples as in ABC/abc_rational_base.ml, scales as in     *)
(*   ABC/abc_scale.ml. The scale is the pair                                 *)
(*   abc_rational_param_scale P = (&s, k EXP 6); its validity is             *)
(*   ABC_RATIONAL_PARAM_SCALE. The list length is                            *)
(*   abc_rational_param_length P.                                            *)
(* - A list of triples is t:num->num#num#num with an explicit length n:      *)
(*   that it is spaced is abc_rational_param_spaced P n t (for i < j < n);   *)
(*   in ABC_RATIONAL_FORBIDDEN the typing of t is abc_rational_triple (t i)  *)
(*   for i < abc_rational_param_length P.                                    *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "ABC/abc_rational_base_bounds.ml";;
needs "ABC/abc_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_rational_param_in_scale = new_definition
 `abc_rational_param_in_scale (P:real#num#num) <=>
    exp(&(abc_rational_param_s P) pow 225) <= &(abc_rational_param_k P) /\
    ?l. abc_rational_param_k P = 2 EXP l`;;

let abc_rational_param_scale = new_definition
 `abc_rational_param_scale (P:real#num#num) =
    (&(abc_rational_param_s P),abc_rational_param_k P EXP 6)`;;

let ABC_RATIONAL_PARAM_SCALE = prove
 (`!P. abc_rational_param P ==> abc_scale (abc_rational_param_scale P)`,
  ASM_SMT_TAC[abc_rational_param_scale; ABC_SCALE_PAIR;
    ABC_RATIONAL_PARAM_S_LOWER; EXP_EQ_0; ABC_RATIONAL_PARAM_ONE_LE_K]);;

let abc_rational_param_exclusions = new_definition
 `abc_rational_param_exclusions (P:real#num#num) =
    (8 * abc_rational_param_s P EXP 6) EXP (2 EXP abc_rational_param_s P)`;;

let abc_rational_param_length = new_definition
 `abc_rational_param_length (P:real#num#num) =
    (abc_rational_param_k P + 1) EXP (3 * abc_rational_param_e P) *
    (abc_scale_big_n (abc_rational_param_scale P) +
     abc_rational_param_exclusions P)`;;

let abc_rational_param_spaced = new_definition
 `abc_rational_param_spaced (P:real#num#num) (n:num)
                            (t:num->num#num#num) <=>
    !i j. i < j /\ j < n
          ==> abc_scale_separation (abc_rational_param_scale P) *
              abc_rational_triple_h (t i) <=
              abc_rational_triple_h (t j)`;;
