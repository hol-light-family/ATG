(* ========================================================================= *)
(* Signed upper bounds on the ladder of a rate. A bound u is a rung          *)
(* (x <= L s i), zero (x <= 0), a negative rung (x <= -L s i) or nothing;    *)
(* the file gives the rounding functions that compute a bound of a sum, a    *)
(* product, an inverse, a square root, an exponential and a logarithm from   *)
(* bounds of the arguments, each with its soundness theorem. They are the    *)
(* arithmetic of the tactic BEAL_RATES_TAC (Beal/beal_rate_tactic.ml).       *)
(*                                                                           *)
(*   :beal_rate_ladder_u               the type of bounds                    *)
(*   Beal_rate_ladder_u_pos i, Beal_rate_ladder_u_zero,                      *)
(*   Beal_rate_ladder_u_neg i, Beal_rate_ladder_u_any                        *)
(*                                     its constructors (in the comments     *)
(*                                     below: pos i, zero, neg i, any)       *)
(*   beal_rate_ladder_u_b s x u        x is bounded by u                     *)
(*   beal_rate_ladder_u_le u v         u is at least as strong a bound as v  *)
(*   beal_rate_ladder_u_max, _u_min    the weaker and the stronger of two    *)
(*                                     bounds                                *)
(*   beal_rate_ladder_u_add_mixed i j  a bound of L i - L j                  *)
(*   beal_rate_ladder_u_add u v        a bound of a sum                      *)
(*   beal_rate_ladder_u_mul_nn lx ux uy    a bound of a product, the left    *)
(*                                     factor nonnegative                    *)
(*   beal_rate_ladder_u_mul lx ux ly uy    a bound of a product              *)
(*   beal_rate_ladder_u_inv l u        a bound of an inverse                 *)
(*   beal_rate_ladder_u_nonpos u v     the nonpositive difference test, for  *)
(*                                     bounds u of x, v of -y                *)
(*   beal_rate_ladder_u_negative u     u is a negative rung                  *)
(*   beal_rate_ladder_u_sqrt_u, _u_sqrt_l  bounds of a square root           *)
(*   beal_rate_ladder_u_exp_u, _u_exp_l    bounds of an exponential          *)
(*   beal_rate_ladder_u_log_pos i      a bound of log (L i)                  *)
(*   beal_rate_ladder_u_log_u l u, _u_log_l l u  bounds of a logarithm       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_rate_ladder_u is an inductive type (define_type), with the         *)
(*   theorems BEAL_RATE_LADDER_U_INDUCT, _U_RECURSION,                       *)
(*   _U_DISTINCT, _U_INJ. The tests beal_rate_ladder_u_le, _u_nonpos,        *)
(*   _u_negative are predicates.                                             *)
(* - The functions are defined by one clause for every case of the           *)
(*   constructors, so that they can be evaluated by rewriting (the tactic    *)
(*   computes with them). A condition that does not depend on the case (in   *)
(*   beal_rate_ladder_u_mul_nn: zero if ux is at least as strong as zero)    *)
(*   is repeated in every clause. beal_rate_ladder_u_exp_l depends on the    *)
(*   VALUE of beal_rate_ladder_u_exp_u: its four clauses are the             *)
(*   composition written out, and BEAL_RATE_LADDER_U_EXP_L_EXP_U states it   *)
(*   in terms of beal_rate_ladder_u_exp_u.                                   *)
(* - max on integers (in beal_rate_ladder_u_add) is int_max.                 *)
(* - The logarithm of BEAL_RATE_LADDER_U_LOG_U_B and                         *)
(*   BEAL_RATE_LADDER_U_LOG_L_B is lib_rlog (Tensor/lib_real_log.ml: log     *)
(*   |x|, and 0 at 0), so they hold also at x = 0; on rungs log is the HOL   *)
(*   log (BEAL_RATE_LADDER_U_LOG_POS_B).                                     *)
(* - The HOL sqrt is odd. BEAL_RATE_LADDER_U_B_SQRT_L has the hypothesis     *)
(*   &0 <= x (for x < 0 sqrt x < 0, and the bound zero of -(sqrt x) fails).  *)
(*   BEAL_RATE_LADDER_U_B_SQRT_U is stated without it: for x < 0 sqrt x is   *)
(*   negative and every bound that beal_rate_ladder_u_sqrt_u returns holds.  *)
(* Inputs: Beal/beal_rate.ml, Beal/beal_rate_ladder.ml (the ladder, plus,    *)
(* half); Tensor/lib_real_log.ml (lib_rlog) through Beal/beal_prelude.ml.    *)
(* Used in Beal/beal_rate_pair.ml and Beal/beal_rate_tactic.ml.              *)
(* Lemmas: BEAL_RATE_UPPER_LE_TOTAL (the order beal_rate_ladder_u_le is      *)
(* total), BEAL_RATE_UPPER_MUL_NN_ZERO (beal_rate_ladder_u_mul_nn is zero    *)
(* when ux is at least as strong as zero), BEAL_RATE_UPPER_MUL_POS,          *)
(* _MUL_NEG, _MUL_NONPOS (the product estimates of                           *)
(* BEAL_RATE_LADDER_U_MUL_NN_B) and BEAL_RATE_UPPER_INV_NONPOS; and the      *)
(* tactic BEAL_RATE_UPPER_POS_TAC (positivity of the rungs in a goal).       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 48 of the 49 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_rate.ml";;
needs "Beal/beal_rate_ladder.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of bounds: a signed ladder rung, zero or positive infinity.      *)
(* ------------------------------------------------------------------------- *)

let BEAL_RATE_LADDER_U_INDUCT,BEAL_RATE_LADDER_U_RECURSION = define_type
 "beal_rate_ladder_u = Beal_rate_ladder_u_pos int
                     | Beal_rate_ladder_u_zero
                     | Beal_rate_ladder_u_neg int
                     | Beal_rate_ladder_u_any";;

let BEAL_RATE_LADDER_U_DISTINCT = distinctness "beal_rate_ladder_u";;
let BEAL_RATE_LADDER_U_INJ = injectivity "beal_rate_ladder_u";;

(* The upper bound denoted *)
let beal_rate_ladder_u_b = define
 `(!s x i. beal_rate_ladder_u_b s x (Beal_rate_ladder_u_pos i) <=>
     x <= beal_rate_ladder_l s i) /\
  (!s x. beal_rate_ladder_u_b s x Beal_rate_ladder_u_zero <=> x <= &0) /\
  (!s x i. beal_rate_ladder_u_b s x (Beal_rate_ladder_u_neg i) <=>
     x <= --(beal_rate_ladder_l s i)) /\
  (!s x. beal_rate_ladder_u_b s x Beal_rate_ladder_u_any <=> T)`;;

let BEAL_RATE_LADDER_U_B_MONO = prove
 (`!s x y u. beal_rate_ladder_u_b s y u /\ x <= y
             ==> beal_rate_ladder_u_b s x u`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_U_INDUCT; beal_rate_ladder_u_b]);;

(* u is at least as strong a bound as v *)
let beal_rate_ladder_u_le = define
 `(beal_rate_ladder_u_le Beal_rate_ladder_u_any Beal_rate_ladder_u_any <=>
     T) /\
  (!j. beal_rate_ladder_u_le Beal_rate_ladder_u_any (Beal_rate_ladder_u_pos j) <=>
     F) /\
  (beal_rate_ladder_u_le Beal_rate_ladder_u_any Beal_rate_ladder_u_zero <=>
     F) /\
  (!j. beal_rate_ladder_u_le Beal_rate_ladder_u_any (Beal_rate_ladder_u_neg j) <=>
     F) /\
  (!i j. beal_rate_ladder_u_le (Beal_rate_ladder_u_pos i)
                         (Beal_rate_ladder_u_pos j) <=> i <= j) /\
  (!i. beal_rate_ladder_u_le (Beal_rate_ladder_u_pos i) Beal_rate_ladder_u_any <=>
     T) /\
  (!i. beal_rate_ladder_u_le (Beal_rate_ladder_u_pos i) Beal_rate_ladder_u_zero <=>
     F) /\
  (!i j. beal_rate_ladder_u_le (Beal_rate_ladder_u_pos i)
                         (Beal_rate_ladder_u_neg j) <=> F) /\
  (!j. beal_rate_ladder_u_le Beal_rate_ladder_u_zero (Beal_rate_ladder_u_neg j) <=>
     F) /\
  (!j. beal_rate_ladder_u_le Beal_rate_ladder_u_zero (Beal_rate_ladder_u_pos j) <=>
     T) /\
  (beal_rate_ladder_u_le Beal_rate_ladder_u_zero Beal_rate_ladder_u_zero <=>
     T) /\
  (beal_rate_ladder_u_le Beal_rate_ladder_u_zero Beal_rate_ladder_u_any <=>
     T) /\
  (!i j. beal_rate_ladder_u_le (Beal_rate_ladder_u_neg i)
                         (Beal_rate_ladder_u_neg j) <=> j <= i) /\
  (!i j. beal_rate_ladder_u_le (Beal_rate_ladder_u_neg i)
                         (Beal_rate_ladder_u_pos j) <=> T) /\
  (!i. beal_rate_ladder_u_le (Beal_rate_ladder_u_neg i) Beal_rate_ladder_u_zero <=>
     T) /\
  (!i. beal_rate_ladder_u_le (Beal_rate_ladder_u_neg i) Beal_rate_ladder_u_any <=>
     T)`;;

let beal_rate_ladder_u_max = new_definition
 `beal_rate_ladder_u_max u v = if beal_rate_ladder_u_le u v then v else u`;;

let beal_rate_ladder_u_min = new_definition
 `beal_rate_ladder_u_min u v = if beal_rate_ladder_u_le u v then u else v`;;

(* a tactic of the proofs below: assume the positivity of every rung that   *)
(* occurs in the goal or in the assumptions                                  *)
let BEAL_RATE_UPPER_POS_TAC : tactic = fun (asl,w) ->
  let is_l t = match t with
      Comb(Comb(Const("beal_rate_ladder_l",_),_),_) -> true
    | _ -> false in
  let ts = setify(itlist (fun (_,th) acc -> find_terms is_l (concl th) @ acc)
                         asl (find_terms is_l w)) in
  MAP_EVERY (fun t -> ASSUME_TAC(SPECL [lhand t; rand t] BEAL_RATE_LADDER_L_POS))
            ts (asl,w);;

let BEAL_RATE_LADDER_U_B_WEAKEN = prove
 (`!s x u v. beal_rate_ladder_u_b s x u /\ beal_rate_ladder_u_le u v
             ==> beal_rate_ladder_u_b s x v`,
  GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `i:int`) THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `j:int`) THEN
  REWRITE_TAC[beal_rate_ladder_u_b; beal_rate_ladder_u_le] THEN
  REPEAT STRIP_TAC THEN
  TRY(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP
       (SPEC `s:beal_rate` BEAL_RATE_LADDER_L_MONOTONE))) THEN
  BEAL_RATE_UPPER_POS_TAC THEN ASM_REAL_ARITH_TAC);;

let BEAL_RATE_LADDER_U_B_MIN_SAME = prove
 (`!s x u v. beal_rate_ladder_u_b s x u /\ beal_rate_ladder_u_b s x v
             ==> beal_rate_ladder_u_b s x (beal_rate_ladder_u_min u v)`,
  ASM_SMT_TAC[beal_rate_ladder_u_min]);;

let BEAL_RATE_LADDER_U_B_MAX_LEFT = prove
 (`!s x u v. beal_rate_ladder_u_b s x u
             ==> beal_rate_ladder_u_b s x (beal_rate_ladder_u_max u v)`,
  ASM_SMT_TAC[beal_rate_ladder_u_max; BEAL_RATE_LADDER_U_B_WEAKEN]);;

(* the order beal_rate_ladder_u_le is total *)
let BEAL_RATE_UPPER_LE_TOTAL = prove
 (`!u v. beal_rate_ladder_u_le u v \/ beal_rate_ladder_u_le v u`,
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN ASM_SMT_TAC[BEAL_RATE_LADDER_U_INDUCT;
    beal_rate_ladder_u_le]);;

let BEAL_RATE_LADDER_U_B_MAX_RIGHT = prove
 (`!s x u v. beal_rate_ladder_u_b s x v
             ==> beal_rate_ladder_u_b s x (beal_rate_ladder_u_max u v)`,
  ASM_SMT_TAC[beal_rate_ladder_u_max; BEAL_RATE_LADDER_U_B_WEAKEN;
    BEAL_RATE_UPPER_LE_TOTAL]);;

(* ------------------------------------------------------------------------- *)
(* Sums.                                                                     *)
(* ------------------------------------------------------------------------- *)

(* A bound of L i - L j *)
let beal_rate_ladder_u_add_mixed = new_definition
 `beal_rate_ladder_u_add_mixed (i:int) (j:int) =
    if i < j then Beal_rate_ladder_u_neg (j - &1)
    else if j < i then Beal_rate_ladder_u_pos i
    else Beal_rate_ladder_u_zero`;;

let BEAL_RATE_LADDER_U_ADD_MIXED_B = prove
 (`!s i j. beal_rate_ladder_u_b s
             (beal_rate_ladder_l s i + --(beal_rate_ladder_l s j))
             (beal_rate_ladder_u_add_mixed i j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_rate_ladder_u_add_mixed] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[beal_rate_ladder_u_b] THEN
    ASM_SMT_TAC[BEAL_RATE_LADDER_L_GAP];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_rate_ladder_u_b; BEAL_RATE_LADDER_L_POS]);;

let beal_rate_ladder_u_add = define
 `(!v. beal_rate_ladder_u_add Beal_rate_ladder_u_any v = Beal_rate_ladder_u_any) /\
  (!v. beal_rate_ladder_u_add Beal_rate_ladder_u_zero v = v) /\
  (!i. beal_rate_ladder_u_add (Beal_rate_ladder_u_pos i) Beal_rate_ladder_u_any =
     Beal_rate_ladder_u_any) /\
  (!i. beal_rate_ladder_u_add (Beal_rate_ladder_u_pos i) Beal_rate_ladder_u_zero =
     Beal_rate_ladder_u_pos i) /\
  (!i j. beal_rate_ladder_u_add (Beal_rate_ladder_u_pos i)
                          (Beal_rate_ladder_u_pos j) =
     Beal_rate_ladder_u_pos (max i j + &1)) /\
  (!i j. beal_rate_ladder_u_add (Beal_rate_ladder_u_pos i)
                          (Beal_rate_ladder_u_neg j) =
     beal_rate_ladder_u_add_mixed i j) /\
  (!i. beal_rate_ladder_u_add (Beal_rate_ladder_u_neg i) Beal_rate_ladder_u_any =
     Beal_rate_ladder_u_any) /\
  (!i. beal_rate_ladder_u_add (Beal_rate_ladder_u_neg i) Beal_rate_ladder_u_zero =
     Beal_rate_ladder_u_neg i) /\
  (!i j. beal_rate_ladder_u_add (Beal_rate_ladder_u_neg i)
                          (Beal_rate_ladder_u_pos j) =
     beal_rate_ladder_u_add_mixed j i) /\
  (!i j. beal_rate_ladder_u_add (Beal_rate_ladder_u_neg i)
                          (Beal_rate_ladder_u_neg j) =
     Beal_rate_ladder_u_neg (max i j))`;;

let BEAL_RATE_LADDER_U_B_ADD = prove
 (`!s x y u v. beal_rate_ladder_u_b s x u /\ beal_rate_ladder_u_b s y v
               ==> beal_rate_ladder_u_b s (x + y) (beal_rate_ladder_u_add u v)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `i:int`) THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `j:int`) THEN
  REWRITE_TAC[beal_rate_ladder_u_add; beal_rate_ladder_u_b] THEN
  TRY(BEAL_RATE_UPPER_POS_TAC THEN ASM_REAL_ARITH_TAC) THENL
   [(* pos i, pos j *)
    STRIP_TAC THEN
    MP_TAC(SPECL [`s:beal_rate`; `max i j:int`; `max i j + &1:int`]
      BEAL_RATE_LADDER_L_GAP) THEN
    ASM_SMT_TAC[BEAL_RATE_LADDER_L_MONOTONE];
    (* pos i, neg j *)
    ASM_SMT_TAC[BEAL_RATE_LADDER_U_B_MONO; BEAL_RATE_LADDER_U_ADD_MIXED_B];
    (* neg i, pos j *)
    ASM_SMT_TAC[BEAL_RATE_LADDER_U_B_MONO; BEAL_RATE_LADDER_U_ADD_MIXED_B];
    (* neg i, neg j *)
    STRIP_TAC THEN REWRITE_TAC[INT_MAX] THEN COND_CASES_TAC THEN
    BEAL_RATE_UPPER_POS_TAC THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Products and inverses.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The product upper bound, the left factor nonnegative with the bounds lx   *)
(* (of its negative) and ux, the right factor bounded above by uy: zero if   *)
(* ux is at least as strong as zero; otherwise any for uy = any; for         *)
(* uy = pos j, pos (plus i j) if ux = pos i and any if not; zero for         *)
(* uy = zero; for uy = neg j, neg (-plus (-i) (-j)) if lx = neg i and zero   *)
(* if not.                                                                   *)
let beal_rate_ladder_u_mul_nn = define
 `(!lx ux. beal_rate_ladder_u_mul_nn lx ux Beal_rate_ladder_u_any =
     if beal_rate_ladder_u_le ux Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_any) /\
  (!lx i j. beal_rate_ladder_u_mul_nn lx (Beal_rate_ladder_u_pos i)
                                (Beal_rate_ladder_u_pos j) =
     if beal_rate_ladder_u_le (Beal_rate_ladder_u_pos i) Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero
     else Beal_rate_ladder_u_pos (beal_rate_ladder_plus i j)) /\
  (!lx j. beal_rate_ladder_u_mul_nn lx Beal_rate_ladder_u_zero
                                (Beal_rate_ladder_u_pos j) =
     if beal_rate_ladder_u_le Beal_rate_ladder_u_zero Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_any) /\
  (!lx i j. beal_rate_ladder_u_mul_nn lx (Beal_rate_ladder_u_neg i)
                                (Beal_rate_ladder_u_pos j) =
     if beal_rate_ladder_u_le (Beal_rate_ladder_u_neg i) Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_any) /\
  (!lx j. beal_rate_ladder_u_mul_nn lx Beal_rate_ladder_u_any
                                (Beal_rate_ladder_u_pos j) =
     if beal_rate_ladder_u_le Beal_rate_ladder_u_any Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_any) /\
  (!lx ux. beal_rate_ladder_u_mul_nn lx ux Beal_rate_ladder_u_zero =
     if beal_rate_ladder_u_le ux Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_zero) /\
  (!i ux j. beal_rate_ladder_u_mul_nn (Beal_rate_ladder_u_neg i) ux
                             (Beal_rate_ladder_u_neg j) =
     if beal_rate_ladder_u_le ux Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero
     else Beal_rate_ladder_u_neg (--(beal_rate_ladder_plus (--i) (--j)))) /\
  (!i ux j. beal_rate_ladder_u_mul_nn (Beal_rate_ladder_u_pos i) ux
                             (Beal_rate_ladder_u_neg j) =
     if beal_rate_ladder_u_le ux Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_zero) /\
  (!ux j. beal_rate_ladder_u_mul_nn Beal_rate_ladder_u_zero ux
                             (Beal_rate_ladder_u_neg j) =
     if beal_rate_ladder_u_le ux Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_zero) /\
  (!ux j. beal_rate_ladder_u_mul_nn Beal_rate_ladder_u_any ux
                             (Beal_rate_ladder_u_neg j) =
     if beal_rate_ladder_u_le ux Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_zero)`;;

(* lemmas for BEAL_RATE_LADDER_U_MUL_NN_B: the first branch of               *)
(* beal_rate_ladder_u_mul_nn, and the three product estimates of the proof   *)
let BEAL_RATE_UPPER_MUL_NN_ZERO = prove
 (`!lx ux uy. beal_rate_ladder_u_le ux Beal_rate_ladder_u_zero
              ==> beal_rate_ladder_u_mul_nn lx ux uy = Beal_rate_ladder_u_zero`,
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `k:int`) THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `i:int`) THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN
  ASM_SIMP_TAC[beal_rate_ladder_u_mul_nn]);;

let BEAL_RATE_UPPER_MUL_POS = prove
 (`!x y a b c. &0 <= x /\ x <= a /\ y <= b /\ &0 < b /\ a * b <= c
               ==> x * y <= c`,
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_RMUL]);;

let BEAL_RATE_UPPER_MUL_NEG = prove
 (`!x y a b c. a <= x /\ y <= --b /\ &0 < a /\ &0 < b /\ c <= a * b
               ==> x * y <= --c`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `x * --b:real` THEN
  ASM_SMT_TAC[REAL_MUL_RNEG; REAL_LE_NEG2; REAL_LE_TRANS; REAL_LE_RMUL]);;

let BEAL_RATE_UPPER_MUL_NONPOS = prove
 (`!x y. &0 <= x /\ y <= &0 ==> x * y <= &0`,
  ASM_SMT_TAC[REAL_LE_MUL; REAL_MUL_RNEG]);;

let BEAL_RATE_LADDER_U_MUL_NN_B = prove
 (`!s x y lx ux uy.
        &0 <= x /\ beal_rate_ladder_u_b s (--x) lx /\
        beal_rate_ladder_u_b s x ux /\ beal_rate_ladder_u_b s y uy
        ==> beal_rate_ladder_u_b s (x * y)
              (beal_rate_ladder_u_mul_nn lx ux uy)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `beal_rate_ladder_u_le ux Beal_rate_ladder_u_zero` THENL
   [ASM_SMT_TAC[BEAL_RATE_UPPER_MUL_NN_ZERO; BEAL_RATE_LADDER_U_B_WEAKEN;
     beal_rate_ladder_u_b];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`uy:beal_rate_ladder_u`; `ux:beal_rate_ladder_u`;
    `lx:beal_rate_ladder_u`] THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `k:int`) THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `i:int`) THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `j:int`) THEN
  REWRITE_TAC[beal_rate_ladder_u_mul_nn; beal_rate_ladder_u_le;
    beal_rate_ladder_u_b] THEN
  ASM_SMT_TAC[BEAL_RATE_UPPER_MUL_NONPOS; BEAL_RATE_UPPER_MUL_POS;
    BEAL_RATE_LADDER_L_POS; BEAL_RATE_LADDER_L_MUL; BEAL_RATE_UPPER_MUL_NEG;
    BEAL_RATE_LADDER_L_MUL_LOWER]);;

let beal_rate_ladder_u_mul = new_definition
 `beal_rate_ladder_u_mul lx ux ly uy =
    if beal_rate_ladder_u_le lx Beal_rate_ladder_u_zero
    then beal_rate_ladder_u_mul_nn lx ux uy
    else if beal_rate_ladder_u_le ux Beal_rate_ladder_u_zero
    then beal_rate_ladder_u_mul_nn ux lx ly
    else beal_rate_ladder_u_max (beal_rate_ladder_u_mul_nn lx ux uy)
                                (beal_rate_ladder_u_mul_nn ux lx ly)`;;

let BEAL_RATE_LADDER_U_MUL_B = prove
 (`!s x y lx ux ly uy.
        beal_rate_ladder_u_b s (--x) lx /\ beal_rate_ladder_u_b s x ux /\
        beal_rate_ladder_u_b s (--y) ly /\ beal_rate_ladder_u_b s y uy
        ==> beal_rate_ladder_u_b s (x * y)
              (beal_rate_ladder_u_mul lx ux ly uy)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `x <= &0 ==> beal_rate_ladder_u_b s (x * y)
                  (beal_rate_ladder_u_mul_nn ux lx ly)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    ASM_SMT_TAC[BEAL_RATE_LADDER_U_MUL_NN_B];
    ALL_TAC] THEN
  REWRITE_TAC[beal_rate_ladder_u_mul] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC BEAL_RATE_LADDER_U_MUL_NN_B THEN
   ASM_SMT_TAC[BEAL_RATE_LADDER_U_B_WEAKEN; beal_rate_ladder_u_b];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_LADDER_U_B_WEAKEN; beal_rate_ladder_u_b];
    ALL_TAC] THEN
  DISJ_CASES_TAC(SPECL [`&0`; `x:real`] REAL_LE_TOTAL) THENL
   [ASM_SIMP_TAC[BEAL_RATE_LADDER_U_B_MAX_LEFT; BEAL_RATE_LADDER_U_MUL_NN_B];
    ASM_SMT_TAC[BEAL_RATE_LADDER_U_B_MAX_RIGHT]]);;

(* The reciprocal upper bound: pos (-i) for l = neg i; for l = pos i,        *)
(* neg (-i) if u is a neg, zero if u = zero, any if not; for the other l,    *)
(* zero if u is at least as strong as zero and any if not.                   *)
let beal_rate_ladder_u_inv = define
 `(!i u. beal_rate_ladder_u_inv (Beal_rate_ladder_u_neg i) u =
     Beal_rate_ladder_u_pos (--i)) /\
  (!i j. beal_rate_ladder_u_inv (Beal_rate_ladder_u_pos i)
                          (Beal_rate_ladder_u_neg j) =
     Beal_rate_ladder_u_neg (--i)) /\
  (!i. beal_rate_ladder_u_inv (Beal_rate_ladder_u_pos i) Beal_rate_ladder_u_zero =
     Beal_rate_ladder_u_zero) /\
  (!i j. beal_rate_ladder_u_inv (Beal_rate_ladder_u_pos i)
                          (Beal_rate_ladder_u_pos j) =
     Beal_rate_ladder_u_any) /\
  (!i. beal_rate_ladder_u_inv (Beal_rate_ladder_u_pos i) Beal_rate_ladder_u_any =
     Beal_rate_ladder_u_any) /\
  (!u. beal_rate_ladder_u_inv Beal_rate_ladder_u_zero u =
     if beal_rate_ladder_u_le u Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_any) /\
  (!u. beal_rate_ladder_u_inv Beal_rate_ladder_u_any u =
     if beal_rate_ladder_u_le u Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_any)`;;

(* The inverse of a nonpositive number is nonpositive *)
let BEAL_RATE_UPPER_INV_NONPOS = prove
 (`!x. x <= &0 ==> inv x <= &0`,
  ASM_SMT_TAC[REAL_LE_INV_EQ; REAL_INV_NEG]);;

(* The soundness of beal_rate_ladder_u_inv (inv(&0) = &0) *)
let BEAL_RATE_LADDER_U_INV_B = prove
 (`!s x l u. beal_rate_ladder_u_b s (--x) l /\ beal_rate_ladder_u_b s x u
             ==> beal_rate_ladder_u_b s (inv x) (beal_rate_ladder_u_inv l u)`,
  GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `i:int`) THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN REPEAT CONJ_TAC THEN
  TRY(X_GEN_TAC `j:int`) THEN
  REWRITE_TAC[beal_rate_ladder_u_inv; beal_rate_ladder_u_le; beal_rate_ladder_u_b;
    BEAL_RATE_LADDER_L_NEG] THEN
  REPEAT STRIP_TAC THEN
  TRY(MATCH_MP_TAC BEAL_RATE_UPPER_INV_NONPOS THEN
      BEAL_RATE_UPPER_POS_TAC THEN ASM_REAL_ARITH_TAC) THEN
  TRY(MATCH_MP_TAC REAL_LE_INV2 THEN
      BEAL_RATE_UPPER_POS_TAC THEN ASM_REAL_ARITH_TAC) THEN
  (* l = pos i, u = neg j *)
  MP_TAC(SPECL [`--x:real`; `beal_rate_ladder_l s i`] REAL_LE_INV2) THEN
  ANTS_TAC THENL
   [BEAL_RATE_UPPER_POS_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_INV_NEG] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Comparisons.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The nonpositive difference test, for bounds u of x, v of -y *)
let beal_rate_ladder_u_nonpos = new_definition
 `beal_rate_ladder_u_nonpos u v <=>
    beal_rate_ladder_u_le (beal_rate_ladder_u_add u v) Beal_rate_ladder_u_zero`;;

let BEAL_RATE_LADDER_U_B_NONPOS = prove
 (`!s x y u v. beal_rate_ladder_u_b s x u /\ beal_rate_ladder_u_b s (--y) v /\
               beal_rate_ladder_u_nonpos u v
               ==> x <= y`,
  REWRITE_TAC[beal_rate_ladder_u_nonpos] THEN REPEAT STRIP_TAC THEN
   MP_TAC(SPECL [`s:beal_rate`; `x + --y:real`;
                 `beal_rate_ladder_u_add u v`; `Beal_rate_ladder_u_zero`]
     BEAL_RATE_LADDER_U_B_WEAKEN) THEN
   ASM_SIMP_TAC[BEAL_RATE_LADDER_U_B_ADD; beal_rate_ladder_u_b] THEN
   REAL_ARITH_TAC);;

let beal_rate_ladder_u_negative = define
 `(!i. beal_rate_ladder_u_negative (Beal_rate_ladder_u_neg i) <=> T) /\
  (!i. beal_rate_ladder_u_negative (Beal_rate_ladder_u_pos i) <=> F) /\
  (beal_rate_ladder_u_negative Beal_rate_ladder_u_zero <=> F) /\
  (beal_rate_ladder_u_negative Beal_rate_ladder_u_any <=> F)`;;

let BEAL_RATE_LADDER_U_B_NEGATIVE = prove
 (`!s x u. beal_rate_ladder_u_b s x u /\ beal_rate_ladder_u_negative u
           ==> x < &0`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_U_INDUCT; beal_rate_ladder_u_b;
    beal_rate_ladder_u_negative; BEAL_RATE_LADDER_L_POS]);;

(* ------------------------------------------------------------------------- *)
(* Square roots.                                                             *)
(* ------------------------------------------------------------------------- *)

(* An upper bound of sqrt: any for any, pos (half i) for pos i, else zero *)
let beal_rate_ladder_u_sqrt_u = define
 `(beal_rate_ladder_u_sqrt_u Beal_rate_ladder_u_any = Beal_rate_ladder_u_any) /\
  (!i. beal_rate_ladder_u_sqrt_u (Beal_rate_ladder_u_pos i) =
     Beal_rate_ladder_u_pos (beal_rate_ladder_half i)) /\
  (beal_rate_ladder_u_sqrt_u Beal_rate_ladder_u_zero =
     Beal_rate_ladder_u_zero) /\
  (!i. beal_rate_ladder_u_sqrt_u (Beal_rate_ladder_u_neg i) =
     Beal_rate_ladder_u_zero)`;;

(* A bound of -(sqrt x): neg (-half (-i)) for neg i, else zero *)
let beal_rate_ladder_u_sqrt_l = define
 `(!i. beal_rate_ladder_u_sqrt_l (Beal_rate_ladder_u_neg i) =
     Beal_rate_ladder_u_neg (--(beal_rate_ladder_half (--i)))) /\
  (!i. beal_rate_ladder_u_sqrt_l (Beal_rate_ladder_u_pos i) =
     Beal_rate_ladder_u_zero) /\
  (beal_rate_ladder_u_sqrt_l Beal_rate_ladder_u_zero =
     Beal_rate_ladder_u_zero) /\
  (beal_rate_ladder_u_sqrt_l Beal_rate_ladder_u_any =
     Beal_rate_ladder_u_zero)`;;

(* The soundness of beal_rate_ladder_u_sqrt_u. No hypothesis &0 <= x: for    *)
(* x < 0 sqrt x is negative (SQRT_NEG) and every bound returned holds.       *)
let BEAL_RATE_LADDER_U_B_SQRT_U = prove
 (`!s x u. beal_rate_ladder_u_b s x u
           ==> beal_rate_ladder_u_b s (sqrt x) (beal_rate_ladder_u_sqrt_u u)`,
  ASM_SMT_TAC[BEAL_RATE_LADDER_U_INDUCT; beal_rate_ladder_u_b;
    beal_rate_ladder_u_sqrt_u; SQRT_MONO_LE_EQ; BEAL_RATE_LADDER_L_SQRT;
    BEAL_RATE_LADDER_L_POS; SQRT_0]);;

(* The soundness of beal_rate_ladder_u_sqrt_l, with the hypothesis &0 <= x *)
let BEAL_RATE_LADDER_U_B_SQRT_L = prove
 (`!s x u. &0 <= x /\ beal_rate_ladder_u_b s (--x) u
           ==> beal_rate_ladder_u_b s (--(sqrt x))
                 (beal_rate_ladder_u_sqrt_l u)`,
  GEN_TAC THEN GEN_TAC THEN
   ASM_CASES_TAC `&0 <= x` THEN ASM_REWRITE_TAC[] THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQRT_POS_LE) THEN
   ASM_SMT_TAC[BEAL_RATE_LADDER_U_INDUCT; beal_rate_ladder_u_b;
     beal_rate_ladder_u_sqrt_l; REAL_LE_NEG2; SQRT_MONO_LE_EQ;
     BEAL_RATE_LADDER_L_SQRT_LOWER]);;

(* ------------------------------------------------------------------------- *)
(* Exponentials.                                                             *)
(* ------------------------------------------------------------------------- *)

let beal_rate_ladder_u_exp_u = define
 `(beal_rate_ladder_u_exp_u Beal_rate_ladder_u_any = Beal_rate_ladder_u_any) /\
  (!i. beal_rate_ladder_u_exp_u (Beal_rate_ladder_u_pos i) =
     Beal_rate_ladder_u_pos
       (if &0 < i then i + beal_rate_ladder_cap else &1)) /\
  (beal_rate_ladder_u_exp_u Beal_rate_ladder_u_zero =
     Beal_rate_ladder_u_pos (&0)) /\
  (!i. beal_rate_ladder_u_exp_u (Beal_rate_ladder_u_neg i) =
     Beal_rate_ladder_u_pos
       (if &0 < i then --(i + beal_rate_ladder_cap) else &0))`;;

(* neg (-i) where beal_rate_ladder_u_exp_u gives pos i, zero if not; the     *)
(* composition written out (a lower bound of x is given as a bound of -x)    *)
let beal_rate_ladder_u_exp_l = define
 `(beal_rate_ladder_u_exp_l Beal_rate_ladder_u_any = Beal_rate_ladder_u_zero) /\
  (!i. beal_rate_ladder_u_exp_l (Beal_rate_ladder_u_pos i) =
     Beal_rate_ladder_u_neg
       (--(if &0 < i then i + beal_rate_ladder_cap else &1))) /\
  (beal_rate_ladder_u_exp_l Beal_rate_ladder_u_zero =
     Beal_rate_ladder_u_neg (--(&0))) /\
  (!i. beal_rate_ladder_u_exp_l (Beal_rate_ladder_u_neg i) =
     Beal_rate_ladder_u_neg
       (--(if &0 < i then --(i + beal_rate_ladder_cap) else &0)))`;;

(* beal_rate_ladder_u_exp_l in terms of beal_rate_ladder_u_exp_u *)
let BEAL_RATE_LADDER_U_EXP_L_EXP_U = prove
 (`!u. (!i. beal_rate_ladder_u_exp_u u = Beal_rate_ladder_u_pos i
            ==> beal_rate_ladder_u_exp_l u = Beal_rate_ladder_u_neg (--i)) /\
       ((!i. ~(beal_rate_ladder_u_exp_u u = Beal_rate_ladder_u_pos i))
        ==> beal_rate_ladder_u_exp_l u = Beal_rate_ladder_u_zero)`,
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN
   REWRITE_TAC[beal_rate_ladder_u_exp_u; beal_rate_ladder_u_exp_l;
               BEAL_RATE_LADDER_U_INJ; BEAL_RATE_LADDER_U_DISTINCT] THEN
   MESON_TAC[]);;

let BEAL_RATE_LADDER_U_B_EXP_U = prove
 (`!s x u. beal_rate_ladder_u_b s x u
           ==> beal_rate_ladder_u_b s (exp x) (beal_rate_ladder_u_exp_u u)`,
  GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN
  REWRITE_TAC[beal_rate_ladder_u_exp_u; beal_rate_ladder_u_b;
    BEAL_RATE_LADDER_L_ZERO] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[GSYM BEAL_RATE_LADDER_L_EXP; REAL_EXP_MONO_LE];
      ASM_SMT_TAC[BEAL_RATE_LADDER_L_LOG_BIG; BEAL_RATE_LADDER_L_MONOTONE;
        BEAL_RATE_LADDER_L_ZERO; EXP_LOG; BEAL_RATE_LADDER_L_POS; REAL_EXP_MONO_LE]];
    ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[BEAL_RATE_LADDER_L_NEG; GSYM BEAL_RATE_LADDER_L_EXP;
                   GSYM REAL_EXP_NEG; REAL_EXP_MONO_LE];
      REWRITE_TAC[BEAL_RATE_LADDER_L_ZERO] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      BEAL_RATE_UPPER_POS_TAC THEN ASM_REAL_ARITH_TAC]]);;

let BEAL_RATE_LADDER_U_B_EXP_L = prove
 (`!s x u. beal_rate_ladder_u_b s (--x) u
           ==> beal_rate_ladder_u_b s (--(exp x)) (beal_rate_ladder_u_exp_l u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_RATE_LADDER_U_B_EXP_U) THEN
  ASM_SMT_TAC[BEAL_RATE_LADDER_U_EXP_L_EXP_U; beal_rate_ladder_u_b;
    BEAL_RATE_LADDER_L_NEG; REAL_EXP_NEG; REAL_LE_INV2;
    REAL_EXP_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* Logarithms.                                                               *)
(* ------------------------------------------------------------------------- *)

(* An upper bound of log (L i) *)
let beal_rate_ladder_u_log_pos = new_definition
 `beal_rate_ladder_u_log_pos (i:int) =
    if beal_rate_ladder_cap < i
    then Beal_rate_ladder_u_pos (i - beal_rate_ladder_cap)
    else if beal_rate_ladder_cap < --i
    then Beal_rate_ladder_u_neg (--i - beal_rate_ladder_cap)
    else if i < &0 then Beal_rate_ladder_u_neg (&0)
    else if &0 < i then Beal_rate_ladder_u_pos (&1)
    else Beal_rate_ladder_u_zero`;;

(* The soundness of beal_rate_ladder_u_log_pos (a rung is positive: log is   *)
(* the HOL log)                                                              *)
let BEAL_RATE_LADDER_U_LOG_POS_B = prove
 (`!s i. beal_rate_ladder_u_b s (log(beal_rate_ladder_l s i))
           (beal_rate_ladder_u_log_pos i)`,
  ASM_SMT_TAC[beal_rate_ladder_u_log_pos; beal_rate_ladder_u_b;
    BEAL_RATE_LADDER_L_LOG; BEAL_RATE_LADDER_L_LOG_NEG; BEAL_RATE_LADDER_L_ZERO;
      BEAL_RATE_LADDER_L_LOG_BIG; BEAL_RATE_LADDER_L_LOG_CORE]);;

(* An upper bound of a logarithm: any for u = any; for u = pos i,            *)
(* beal_rate_ladder_u_log_pos i if l is negative, its max with zero if       *)
(* not; zero for the other u.                                                *)
let beal_rate_ladder_u_log_u = define
 `(!l. beal_rate_ladder_u_log_u l Beal_rate_ladder_u_any = Beal_rate_ladder_u_any) /\
  (!l i. beal_rate_ladder_u_log_u l (Beal_rate_ladder_u_pos i) =
     if beal_rate_ladder_u_negative l then beal_rate_ladder_u_log_pos i
     else beal_rate_ladder_u_max (beal_rate_ladder_u_log_pos i)
                                 Beal_rate_ladder_u_zero) /\
  (!l. beal_rate_ladder_u_log_u l Beal_rate_ladder_u_zero =
     Beal_rate_ladder_u_zero) /\
  (!l i. beal_rate_ladder_u_log_u l (Beal_rate_ladder_u_neg i) =
     Beal_rate_ladder_u_zero)`;;

(* For the lower side of a logarithm: beal_rate_ladder_u_log_pos (-i) for    *)
(* l = neg i; for the other l, zero if u is at least as strong as zero and   *)
(* any if not.                                                               *)
let beal_rate_ladder_u_log_l = define
 `(!i u. beal_rate_ladder_u_log_l (Beal_rate_ladder_u_neg i) u =
     beal_rate_ladder_u_log_pos (--i)) /\
  (!i u. beal_rate_ladder_u_log_l (Beal_rate_ladder_u_pos i) u =
     if beal_rate_ladder_u_le u Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_any) /\
  (!u. beal_rate_ladder_u_log_l Beal_rate_ladder_u_zero u =
     if beal_rate_ladder_u_le u Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_any) /\
  (!u. beal_rate_ladder_u_log_l Beal_rate_ladder_u_any u =
     if beal_rate_ladder_u_le u Beal_rate_ladder_u_zero
     then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_any)`;;

(* The soundness of beal_rate_ladder_u_log_u (the logarithm is lib_rlog;     *)
(* x = 0 is allowed)                                                         *)
let BEAL_RATE_LADDER_U_LOG_U_B = prove
 (`!s x l u. &0 <= x /\ beal_rate_ladder_u_b s (--x) l /\
             beal_rate_ladder_u_b s x u
             ==> beal_rate_ladder_u_b s (lib_rlog x)
                   (beal_rate_ladder_u_log_u l u)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN
  REWRITE_TAC[beal_rate_ladder_u_log_u] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_rate_ladder_u_b; BEAL_RATE_LADDER_U_B_NEGATIVE;
      BEAL_RATE_LADDER_U_B_MAX_RIGHT; LIB_RLOG_0; BEAL_RATE_LADDER_U_B_MONO;
      BEAL_RATE_LADDER_U_LOG_POS_B; LIB_RLOG_POS; LOG_MONO_LE_IMP;
      BEAL_RATE_LADDER_U_B_MAX_LEFT];
    ASM_SMT_TAC[beal_rate_ladder_u_b; LIB_RLOG_0];
    X_GEN_TAC `i:int` THEN REWRITE_TAC[beal_rate_ladder_u_b] THEN
    BEAL_RATE_UPPER_POS_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[beal_rate_ladder_u_b]]);;

let BEAL_RATE_LADDER_U_LOG_L_B = prove
 (`!s x l u. &0 <= x /\ beal_rate_ladder_u_b s (--x) l /\
             beal_rate_ladder_u_b s x u
             ==> beal_rate_ladder_u_b s (--(lib_rlog x))
                   (beal_rate_ladder_u_log_l l u)`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   `!u. &0 <= x /\ beal_rate_ladder_u_b s x u
        ==> beal_rate_ladder_u_b s (--(lib_rlog x))
             (if beal_rate_ladder_u_le u Beal_rate_ladder_u_zero
              then Beal_rate_ladder_u_zero else Beal_rate_ladder_u_any)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_rate_ladder_u_b; BEAL_RATE_LADDER_U_B_WEAKEN; LIB_RLOG_0];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_RATE_LADDER_U_INDUCT THEN
  ASM_SIMP_TAC[beal_rate_ladder_u_log_l] THEN
  X_GEN_TAC `i:int` THEN GEN_TAC THEN REWRITE_TAC[beal_rate_ladder_u_b] THEN
  ASM_SMT_TAC[BEAL_RATE_LADDER_L_POS; BEAL_RATE_LADDER_U_B_MONO;
    BEAL_RATE_LADDER_U_LOG_POS_B; LIB_RLOG_POS; BEAL_RATE_LADDER_L_LOG_NEG;
    LOG_MONO_LE_IMP]);;

type_invention_error := false;;
