(* ========================================================================= *)
(* Slope fans, the partitions of the momentum plane of the section A         *)
(* partition into angular sectors (ERH paper). A fan cuts on the sign of a   *)
(* first linear form and then on the ratio of a second form to the first,    *)
(* at monotone (not necessarily distinct) cuts; it has n bounded bins, two   *)
(* tails and one back half. The open bins are disjoint; the closed bins      *)
(* (weak inequalities) cover the plane.                                      *)
(*                                                                           *)
(* Encoding. A fan is the bare data x, y, cut with the predicate             *)
(* rh_fan n x y cut: x nonzero, y - r x nonzero for every real r, and cut    *)
(* (a function num->real, used on 0..n) monotone on 0..n. The bins are the   *)
(* type rh_fan_bin with constructors rh_fan_bin_back, rh_fan_bin_low,        *)
(* rh_fan_bin_mid i and rh_fan_bin_high, independent of n; the bins of a     *)
(* fan with n bounded intervals are the set rh_fan_bins n (mid i for i < n), *)
(* finite with n + 3 elements (RH_FAN_BIN_CARD). The rank of a bin is        *)
(* rh_fan_bin_rank n, a bijection of rh_fan_bins n onto the numbers below    *)
(* n + 3 (RH_FAN_BIN_RANK_LT, RH_FAN_BIN_RANK_INJECTIVE,                     *)
(* RH_FAN_BIN_EXISTS_RANK). The open and the closed sector of a bin i are    *)
(* rh_fan_inside n x y cut i and rh_fan_cover n x y cut i (for               *)
(* rh_fan_bin_mid i between the cuts cut i and cut (i + 1), for              *)
(* rh_fan_bin_high above the last cut, cut n; inner products are dot).       *)
(* Arithmetic priority: real (prioritize_real); indices are annotated.       *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/vectors.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Fans.                                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_fan = new_definition
 `rh_fan (n:num) (x:real^2) (y:real^2) (cut:num->real) <=>
    ~(x = vec 0) /\
    (!r. ~(y - r % x = vec 0)) /\
    (!i j. i <= j /\ j <= n ==> cut i <= cut j)`;;

(* ------------------------------------------------------------------------- *)
(* Bins.                                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_fan_bin_INDUCT,rh_fan_bin_RECURSION = define_type
 "rh_fan_bin = rh_fan_bin_back | rh_fan_bin_low | rh_fan_bin_mid num |
               rh_fan_bin_high";;

let rh_fan_bins = new_definition
 `rh_fan_bins (n:num) =
    {rh_fan_bin_back, rh_fan_bin_low, rh_fan_bin_high} UNION
    IMAGE rh_fan_bin_mid {i | i < n}`;;

let rh_fan_bin_rank = define
 `(rh_fan_bin_rank (n:num) rh_fan_bin_back = 0) /\
  (rh_fan_bin_rank n rh_fan_bin_low = 1) /\
  (rh_fan_bin_rank n (rh_fan_bin_mid i) = i + 2) /\
  (rh_fan_bin_rank n rh_fan_bin_high = n + 2)`;;

let RH_FAN_BIN_RANK_LT = prove
 (`!n b. b IN rh_fan_bins n ==> rh_fan_bin_rank n b < n + 3`,
  REWRITE_TAC[rh_fan_bins; IN_UNION; IN_INSERT; NOT_IN_EMPTY; IN_IMAGE;
              IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_fan_bin_rank] THEN ASM_ARITH_TAC);;

let RH_FAN_BIN_RANK_INJECTIVE = prove
 (`!n b b'. b IN rh_fan_bins n /\ b' IN rh_fan_bins n /\
            rh_fan_bin_rank n b = rh_fan_bin_rank n b'
            ==> b = b'`,
  REWRITE_TAC[rh_fan_bins; IN_UNION; IN_INSERT; NOT_IN_EMPTY; IN_IMAGE;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[rh_fan_bin_rank]);;

let RH_FAN_BIN_EXISTS_RANK = prove
 (`!n k. k < n + 3 ==> ?b. b IN rh_fan_bins n /\ rh_fan_bin_rank n b = k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_fan_bins; IN_UNION; IN_INSERT; NOT_IN_EMPTY; IN_IMAGE;
              IN_ELIM_THM] THEN
  ASM_CASES_TAC `k = 0` THENL
   [EXISTS_TAC `rh_fan_bin_back` THEN ASM_REWRITE_TAC[rh_fan_bin_rank];
    ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [EXISTS_TAC `rh_fan_bin_low` THEN ASM_REWRITE_TAC[rh_fan_bin_rank];
    ALL_TAC] THEN
  ASM_CASES_TAC `k = n + 2` THENL
   [EXISTS_TAC `rh_fan_bin_high` THEN ASM_REWRITE_TAC[rh_fan_bin_rank];
    ALL_TAC] THEN
  EXISTS_TAC `rh_fan_bin_mid (k - 2)` THEN
  ASM_SMT_TAC[rh_fan_bin_rank]);;

let RH_FAN_BIN_CARD = prove
 (`!n. FINITE (rh_fan_bins n) /\ CARD (rh_fan_bins n) = n + 3`,
  GEN_TAC THEN
  SUBGOAL_THEN `FINITE (rh_fan_bins n)` ASSUME_TAC THENL
   [SIMP_TAC[rh_fan_bins; FINITE_UNION; FINITE_INSERT; FINITE_EMPTY;
      FINITE_IMAGE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rh_fan_bin_rank n`; `rh_fan_bins n`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[RH_FAN_BIN_RANK_INJECTIVE]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `IMAGE (rh_fan_bin_rank n) (rh_fan_bins n) = {k | k < n + 3}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[RH_FAN_BIN_RANK_LT; RH_FAN_BIN_EXISTS_RANK];
    REWRITE_TAC[CARD_NUMSEG_LT]]);;

(* ------------------------------------------------------------------------- *)
(* Open and closed sectors.                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_fan_inside = define
 `(rh_fan_inside (n:num) (x:real^2) (y:real^2) (cut:num->real)
                 rh_fan_bin_back =
     {P:real^2 | x dot P < &0}) /\
  (rh_fan_inside n x y cut rh_fan_bin_low =
     {P:real^2 | &0 < x dot P /\ y dot P < cut 0 * (x dot P)}) /\
  (rh_fan_inside n x y cut (rh_fan_bin_mid i) =
     {P:real^2 | &0 < x dot P /\ cut i * (x dot P) < y dot P /\
                 y dot P < cut (i + 1) * (x dot P)}) /\
  (rh_fan_inside n x y cut rh_fan_bin_high =
     {P:real^2 | &0 < x dot P /\ cut n * (x dot P) < y dot P})`;;

let rh_fan_cover = define
 `(rh_fan_cover (n:num) (x:real^2) (y:real^2) (cut:num->real)
                rh_fan_bin_back =
     {P:real^2 | x dot P <= &0}) /\
  (rh_fan_cover n x y cut rh_fan_bin_low =
     {P:real^2 | &0 <= x dot P /\ y dot P <= cut 0 * (x dot P)}) /\
  (rh_fan_cover n x y cut (rh_fan_bin_mid i) =
     {P:real^2 | &0 <= x dot P /\ cut i * (x dot P) <= y dot P /\
                 y dot P <= cut (i + 1) * (x dot P)}) /\
  (rh_fan_cover n x y cut rh_fan_bin_high =
     {P:real^2 | &0 <= x dot P /\ cut n * (x dot P) <= y dot P})`;;
