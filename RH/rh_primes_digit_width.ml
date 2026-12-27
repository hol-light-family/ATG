(* ========================================================================= *)
(* The width lemmas, for K = Q. The second argument of rh_width_le is a log  *)
(* width; widths may be negative in this predicate (impose nonnegativity     *)
(* separately).                                                              *)
(*                                                                           *)
(* Encoding (K = Q, integers):                                               *)
(*  - All lemmas are about integers (for K = Q the ring of integers is Z).   *)
(*    No lemma transports a width along a ring map: the only ring            *)
(*    endomorphism of Z is the identity.                                     *)
(*  - Finite sums are isum over finite sets.                                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_primes_digit_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_WIDTH_LE_MONO = prove
 (`!(x:int) h k. rh_width_le x h /\ h <= k ==> rh_width_le x k`,
  ASM_SMT_TAC[rh_width_le; REAL_EXP_MONO_LE]);;

let RH_WIDTH_LE_ZERO = prove
 (`!h. rh_width_le (&0) h`,
  REWRITE_TAC[rh_width_le; int_of_num_th; REAL_ABS_NUM; REAL_EXP_POS_LE]);;

let RH_WIDTH_LE_ONE = prove
 (`rh_width_le (&1) (&0)`,
  REWRITE_TAC[rh_width_le; int_of_num_th; REAL_ABS_NUM; REAL_EXP_0; REAL_LE_REFL]);;

let RH_WIDTH_LE_NAT_CAST = prove
 (`!n h. &n <= exp h ==> rh_width_le (&n) h`,
  REWRITE_TAC[rh_width_le; int_of_num_th; REAL_ABS_NUM]);;

let RH_WIDTH_LE_MUL = prove
 (`!(x:int) y h k.
        rh_width_le x h /\ rh_width_le y k ==> rh_width_le (x * y) (h + k)`,
  ASM_SMT_TAC[rh_width_le; int_mul_th; REAL_ABS_MUL; REAL_EXP_ADD; REAL_LE_MUL2]);;

let RH_WIDTH_LE_ADD_OF_LE = prove
 (`!(x:int) y h k u.
        rh_width_le x h /\ rh_width_le y k /\ exp h + exp k <= exp u
        ==> rh_width_le (x + y) u`,
  ASM_SMT_TAC[rh_width_le]);;

let RH_WIDTH_LE_ADD_SAME = prove
 (`!(x:int) y h.
        rh_width_le x h /\ rh_width_le y h
        ==> rh_width_le (x + y) (h + log(&2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_WIDTH_LE_ADD_OF_LE THEN
  ASM_SMT_TAC[REAL_EXP_ADD; EXP_LOG]);;

let RH_WIDTH_LE_ADD = prove
 (`!(x:int) y h k.
        rh_width_le x h /\ rh_width_le y k
        ==> rh_width_le (x + y) (max h k + log(&2))`,
  ASM_SMT_TAC[RH_WIDTH_LE_ADD_SAME; RH_WIDTH_LE_MONO]);;

let RH_WIDTH_LE_SUM_OF_LE = prove
 (`!(f:A->int) (u:A->real) s h.
        FINITE s /\
        (!i. i IN s ==> rh_width_le (f i) (u i)) /\
        sum s (\i. exp(u i)) <= exp h
        ==> rh_width_le (isum s f) h`,
  REWRITE_TAC[rh_width_le] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[int_isum] THEN
  ASM_SMT_TAC[SUM_ABS_LE]);;

let RH_WIDTH_LE_SUM_OF_CARD = prove
 (`!(f:A->int) s h k.
        FINITE s /\
        (!i. i IN s ==> rh_width_le (f i) h) /\
        &(CARD s) <= exp k
        ==> rh_width_le (isum s f) (h + k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_WIDTH_LE_SUM_OF_LE THEN
  EXISTS_TAC `\i:A. h:real` THEN ASM_SMT_TAC[SUM_CONST; REAL_EXP_ADD; REAL_LE_RMUL;
    REAL_EXP_POS_LE]);;

let RH_WIDTH_LE_INT_CAST = prove
 (`!(n:int) h. abs(real_of_int n) <= exp h ==> rh_width_le n h`,
  REWRITE_TAC[rh_width_le]);;

let RH_WIDTH_LE_NEG = prove
 (`!(x:int) h. rh_width_le x h ==> rh_width_le (--x) h`,
  REWRITE_TAC[rh_width_le; int_neg_th; REAL_ABS_NEG]);;

let RH_WIDTH_LE_SUB = prove
 (`!(x:int) y h k.
        rh_width_le x h /\ rh_width_le y k
        ==> rh_width_le (x - y) (max h k + log(&2))`,
  REWRITE_TAC[INT_SUB] THEN MESON_TAC[RH_WIDTH_LE_ADD; RH_WIDTH_LE_NEG]);;

let RH_WIDTH_LE_SUB_SAME = prove
 (`!(x:int) y h.
        rh_width_le x h /\ rh_width_le y h
        ==> rh_width_le (x - y) (h + log(&2))`,
  REWRITE_TAC[INT_SUB] THEN MESON_TAC[RH_WIDTH_LE_ADD_SAME; RH_WIDTH_LE_NEG]);;
