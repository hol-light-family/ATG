(* ========================================================================= *)
(* The inputs at the rational end of the proof: primitive abc triples        *)
(* a + b = c (a <= b, a and b coprime) with their logarithmic height         *)
(* H = log c and the log radical R = log rad(abc), and the parameters        *)
(* (eps, s, k) of the finite list argument of section 4, with the jet        *)
(* radius rho = 1 / s^3, the grouping cutoff E = ceil(3 / eps) and the       *)
(* predicate abc_rational_param_bad of exceptional triples above the         *)
(* height threshold.                                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A triple is t:num#num#num with the validity predicate                   *)
(*   abc_rational_triple t and the accessors abc_rational_triple_a, _b, _c   *)
(*   (FST t, FST(SND t), SND(SND t)). Its entries as a function of the       *)
(*   index are abc_rational_triple_val t : num->num (a, b, c at 0, 1, 2; c   *)
(*   beyond). H and R are abc_rational_triple_h and abc_rational_triple_r    *)
(*   (plain log: c >= 2 and rad >= 1 for valid triples).                     *)
(* - The parameters are P:real#num#num with the validity predicate           *)
(*   abc_rational_param P and the accessors abc_rational_param_eps, _s, _k.  *)
(*   In the condition 40 <= eps log s the logarithm is lib_rlog (which is 0  *)
(*   at 0), so a pair with s = 0 is not a parameter.                         *)
(* - rho and E are abc_rational_param_rho and abc_rational_param_e           *)
(*   (abc_nat_ceil (3 / eps)); the exceptional triples are                   *)
(*   abc_rational_param_bad P t.                                             *)
(* - ABC_RATIONAL_TRIPLE_CPOS, _ONE_LT_C, _H_POS (0 < c, 1 < c, 0 < H) have  *)
(*   the hypothesis abc_rational_triple t.                                   *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
needs "Tensor/lib_real_log.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Triples.                                                                  *)
(* ------------------------------------------------------------------------- *)

let abc_rational_triple_a = new_definition
 `abc_rational_triple_a (t:num#num#num) = FST t`;;

let abc_rational_triple_b = new_definition
 `abc_rational_triple_b (t:num#num#num) = FST(SND t)`;;

let abc_rational_triple_c = new_definition
 `abc_rational_triple_c (t:num#num#num) = SND(SND t)`;;

let abc_rational_triple = new_definition
 `abc_rational_triple (t:num#num#num) <=>
    0 < abc_rational_triple_a t /\
    abc_rational_triple_a t <= abc_rational_triple_b t /\
    abc_rational_triple_a t + abc_rational_triple_b t =
    abc_rational_triple_c t /\
    coprime(abc_rational_triple_a t,abc_rational_triple_b t)`;;

let ABC_RATIONAL_TRIPLE_ABC = prove
 (`!a b c:num.
        abc_rational_triple_a (a,b,c) = a /\
        abc_rational_triple_b (a,b,c) = b /\
        abc_rational_triple_c (a,b,c) = c`,
  REWRITE_TAC[abc_rational_triple_a; abc_rational_triple_b;
              abc_rational_triple_c]);;

let abc_rational_triple_val = new_definition
 `abc_rational_triple_val (t:num#num#num) (i:num) =
    if i = 0 then abc_rational_triple_a t
    else if i = 1 then abc_rational_triple_b t
    else abc_rational_triple_c t`;;

let abc_rational_triple_h = new_definition
 `abc_rational_triple_h (t:num#num#num) = log(&(abc_rational_triple_c t))`;;

let abc_rational_triple_r = new_definition
 `abc_rational_triple_r (t:num#num#num) =
    log(&(abc_radical(abc_rational_triple_a t * abc_rational_triple_b t *
                      abc_rational_triple_c t)))`;;

let ABC_RATIONAL_TRIPLE_CPOS = prove
 (`!t. abc_rational_triple t ==> 0 < abc_rational_triple_c t`,
  REWRITE_TAC[abc_rational_triple] THEN ARITH_TAC);;

let ABC_RATIONAL_TRIPLE_ONE_LT_C = prove
 (`!t. abc_rational_triple t ==> 1 < abc_rational_triple_c t`,
  REWRITE_TAC[abc_rational_triple] THEN ARITH_TAC);;

let ABC_RATIONAL_TRIPLE_H_POS = prove
 (`!t. abc_rational_triple t ==> &0 < abc_rational_triple_h t`,
  ASM_SMT_TAC[abc_rational_triple_h; LOG_POS_LT;
    ABC_RATIONAL_TRIPLE_ONE_LT_C]);;

(* ------------------------------------------------------------------------- *)
(* Parameters.                                                               *)
(* ------------------------------------------------------------------------- *)

let abc_rational_param_eps = new_definition
 `abc_rational_param_eps (P:real#num#num) = FST P`;;

let abc_rational_param_s = new_definition
 `abc_rational_param_s (P:real#num#num) = FST(SND P)`;;

let abc_rational_param_k = new_definition
 `abc_rational_param_k (P:real#num#num) = SND(SND P)`;;

let abc_rational_param = new_definition
 `abc_rational_param (P:real#num#num) <=>
    &0 < abc_rational_param_eps P /\
    abc_rational_param_eps P <= &1 / &100 /\
    &40 <= abc_rational_param_eps P * lib_rlog(&(abc_rational_param_s P)) /\
    &(abc_rational_param_s P) pow 10 <= &(abc_rational_param_k P)`;;

let ABC_RATIONAL_PARAM_EPS_S_K = prove
 (`!(eps:real) (s:num) (k:num).
        abc_rational_param_eps (eps,s,k) = eps /\
        abc_rational_param_s (eps,s,k) = s /\
        abc_rational_param_k (eps,s,k) = k`,
  REWRITE_TAC[abc_rational_param_eps; abc_rational_param_s;
              abc_rational_param_k]);;

let abc_rational_param_rho = new_definition
 `abc_rational_param_rho (P:real#num#num) =
    &1 / &(abc_rational_param_s P) pow 3`;;

let abc_rational_param_e = new_definition
 `abc_rational_param_e (P:real#num#num) =
    abc_nat_ceil(&3 / abc_rational_param_eps P)`;;

let abc_rational_param_bad = new_definition
 `abc_rational_param_bad (P:real#num#num) (t:num#num#num) <=>
    &(abc_rational_param_k P) pow 3 <= abc_rational_triple_h t /\
    abc_rational_triple_r t <=
    (&1 - &100 * abc_rational_param_eps P) * abc_rational_triple_h t`;;
