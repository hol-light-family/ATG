(* ========================================================================= *)
(* Rates: a rate is a large natural base b (1 < b, 10^30 <= log b) with its  *)
(* integer powers r k = b^k (real, k an integer) and n k = b^k (natural, k   *)
(* natural); the linear order of rates, and the laws for all sufficiently    *)
(* large rates.                                                              *)
(*                                                                           *)
(*   :beal_rate                        the type of rates                     *)
(*   beal_rate_base s                  the base of s                         *)
(*   beal_rate_mk b                    the rate with base b                  *)
(*   beal_rate_r s k                   the real power b^k (k:int)            *)
(*   beal_rate_n s k                   the natural power b^k (k:num)         *)
(*   beal_rate_le s t, beal_rate_lt s t  the order of rates                  *)
(*   beal_rate_at_top                  the net of the large rates            *)
(*   ?s0. !s. beal_rate_le s0 s ==> P s  P holds for all sufficiently large  *)
(*                                      rates (BEAL_RATE_EVENTUALLY_AT_TOP)  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The powers are determined by the base, so the type beal_rate is the set *)
(*   of the bases: the natural numbers b with 1 < b and &10 pow 30 <=        *)
(*   log(&b). The representation function is beal_rate_base and the          *)
(*   abstraction is beal_rate_mk (meaningful for such b: BEAL_RATE_MK). No   *)
(*   statement needs a validity hypothesis, and rates with the same base are *)
(*   equal (BEAL_RATE_INJECTIVE_BASE).                                       *)
(* - beal_rate_r s k is &(beal_rate_base s) zpow k, with zpow the integer    *)
(*   power of reals of int.ml (real_zpow, lemmas REAL_ZPOW_...);             *)
(*   beal_rate_n s k is beal_rate_base s EXP k.                              *)
(* - The order of rates is the order of the bases: the constants             *)
(*   beal_rate_le, beal_rate_lt, not an overloading of <=.                   *)
(* - The large rates are also given as a net (Tensor/lib_nets.ml):           *)
(*   beal_rate_at_top, with eventually P beal_rate_at_top equivalent to the  *)
(*   explicit form (BEAL_RATE_EVENTUALLY_AT_TOP) and not trivial             *)
(*   (BEAL_RATE_AT_TOP_NONTRIVIAL), so that EVENTUALLY_AND, EVENTUALLY_MONO, *)
(*   REALLIM_... apply.                                                      *)
(* Inputs: int.ml (zpow), Multivariate (log, exp, nets), Tensor/lib_nets.ml, *)
(* all through Beal/beal_prelude.ml.                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 60 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of rates.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_RATE_EXISTS = prove
 (`?b:num. 1 < b /\ &10 pow 30 <= log(&b)`,
  MP_TAC(SPEC `exp(&10 pow 30)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN EXISTS_TAC `b:num` THEN
  ASM_SMT_TAC[REAL_EXP_LE_X; LOG_EXP; LOG_MONO_LE_IMP]);;

let BEAL_RATE_TYBIJ = new_type_definition "beal_rate"
  ("beal_rate_mk","beal_rate_base") BEAL_RATE_EXISTS;;

(* The base of a rate is greater than 1 and its logarithm is large *)
let BEAL_RATE_BASE = prove
 (`!s. 1 < beal_rate_base s /\ &10 pow 30 <= log(&(beal_rate_base s))`,
  ASM_SMT_TAC[BEAL_RATE_TYBIJ]);;

let BEAL_RATE_ONE_LT_BASE = prove
 (`!s. 1 < beal_rate_base s`,
  REWRITE_TAC[BEAL_RATE_BASE]);;

let BEAL_RATE_LOG_BIG = prove
 (`!s. &10 pow 30 <= log(&(beal_rate_base s))`,
  REWRITE_TAC[BEAL_RATE_BASE]);;

(* the constructor: every admissible base is the base of a rate *)
let BEAL_RATE_MK = prove
 (`!b. 1 < b /\ &10 pow 30 <= log(&b)
       ==> beal_rate_base (beal_rate_mk b) = b`,
  REWRITE_TAC[GSYM(CONJUNCT2 BEAL_RATE_TYBIJ)]);;

(* The real powers *)
let beal_rate_r = new_definition
 `beal_rate_r (s:beal_rate) (k:int) = &(beal_rate_base s) zpow k`;;

(* The natural powers *)
let beal_rate_n = new_definition
 `beal_rate_n (s:beal_rate) (k:num) = beal_rate_base s EXP k`;;

(* The order of rates: the order of the bases *)
let beal_rate_le = new_definition
 `beal_rate_le (s:beal_rate) (t:beal_rate) <=>
    beal_rate_base s <= beal_rate_base t`;;

let beal_rate_lt = new_definition
 `beal_rate_lt (s:beal_rate) (t:beal_rate) <=>
    beal_rate_base s < beal_rate_base t`;;

(* The large rates as a net (Tensor/lib_nets.ml) *)
let beal_rate_at_top = new_definition
 `beal_rate_at_top =
    lib_net_of {{s | beal_rate_le s0 s} | s0 IN (:beal_rate)}`;;

(* ------------------------------------------------------------------------- *)
(* The base and the real powers.                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_RATE_BASE_POS = prove
 (`!s. 0 < beal_rate_base s`,
  ASM_SMT_TAC[BEAL_RATE_ONE_LT_BASE]);;

let BEAL_RATE_ONE_LT_CAST_BASE = prove
 (`!s. &1 < &(beal_rate_base s)`,
  REWRITE_TAC[REAL_OF_NUM_LT; BEAL_RATE_ONE_LT_BASE]);;

let BEAL_RATE_CAST_BASE_POS = prove
 (`!s. &0 < &(beal_rate_base s)`,
  REWRITE_TAC[REAL_OF_NUM_LT; BEAL_RATE_BASE_POS]);;

let BEAL_RATE_R_POS = prove
 (`!s k. &0 < beal_rate_r s k`,
  ASM_SIMP_TAC[beal_rate_r; REAL_ZPOW_LT; BEAL_RATE_CAST_BASE_POS]);;

(* the real powers are monotone in the exponent *)
let BEAL_RATE_R_MONOTONE = prove
 (`!s i j. i <= j ==> beal_rate_r s i <= beal_rate_r s j`,
  ASM_SMT_TAC[beal_rate_r; REAL_ZPOW_MONO; BEAL_RATE_ONE_LT_CAST_BASE]);;

let BEAL_RATE_R_ZERO = prove
 (`!s. beal_rate_r s (&0) = &1`,
  REWRITE_TAC[beal_rate_r; REAL_ZPOW_0]);;

let BEAL_RATE_R_ONE = prove
 (`!s. beal_rate_r s (&1) = &(beal_rate_base s)`,
  REWRITE_TAC[beal_rate_r; REAL_ZPOW_1]);;

let BEAL_RATE_R_ADD = prove
 (`!s i j. beal_rate_r s (i + j) = beal_rate_r s i * beal_rate_r s j`,
  ASM_SMT_TAC[beal_rate_r; REAL_ZPOW_ADD; BEAL_RATE_CAST_BASE_POS]);;

let BEAL_RATE_R_NEG = prove
 (`!s i. beal_rate_r s (--i) = inv(beal_rate_r s i)`,
  REWRITE_TAC[beal_rate_r; REAL_ZPOW_NEG]);;

let BEAL_RATE_R_POW = prove
 (`!s i (k:num). beal_rate_r s i pow k = beal_rate_r s (i * &k)`,
  REWRITE_TAC[beal_rate_r; GSYM REAL_ZPOW_ZPOW; REAL_ZPOW_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Logarithms; the base is large.                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_RATE_LOG_R = prove
 (`!s k. log(beal_rate_r s k) = real_of_int k * log(beal_rate_r s (&1))`,
  ASM_SMT_TAC[beal_rate_r; LOG_ZPOW; BEAL_RATE_CAST_BASE_POS]);;

let BEAL_RATE_LOG_BIG_P = prove
 (`!s. &10 pow 30 <= log(beal_rate_r s (&1))`,
  REWRITE_TAC[BEAL_RATE_R_ONE; BEAL_RATE_LOG_BIG]);;

let BEAL_RATE_BIG = prove
 (`!s. &10 pow 30 < beal_rate_r s (&1)`,
  GEN_TAC THEN REWRITE_TAC[BEAL_RATE_R_ONE] THEN
  MP_TAC(SPEC_ALL BEAL_RATE_LOG_BIG) THEN
  MP_TAC(SPEC `&(beal_rate_base s) - &1` LOG_LE) THEN
  ASM_SMT_TAC[BEAL_RATE_ONE_LT_CAST_BASE]);;

(* ------------------------------------------------------------------------- *)
(* The natural powers.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_RATE_N_POS = prove
 (`!s k. 0 < beal_rate_n s k`,
  ASM_SMT_TAC[beal_rate_n; EXP_LT_0; BEAL_RATE_BASE_POS]);;

(* the natural powers are monotone in the exponent *)
let BEAL_RATE_N_MONOTONE = prove
 (`!s i j. i <= j ==> beal_rate_n s i <= beal_rate_n s j`,
  ASM_SMT_TAC[beal_rate_n; LE_EXP; BEAL_RATE_ONE_LT_BASE]);;

let BEAL_RATE_N_ONE = prove
 (`!s. beal_rate_n s 1 = beal_rate_base s`,
  REWRITE_TAC[beal_rate_n; EXP_1]);;

let BEAL_RATE_N_ADD = prove
 (`!s i j. beal_rate_n s (i + j) = beal_rate_n s i * beal_rate_n s j`,
  REWRITE_TAC[beal_rate_n; EXP_ADD]);;

(* The real cast of beal_rate_n s k is beal_rate_r s (&k) *)
let BEAL_RATE_CAST_N = prove
 (`!s (k:num). &(beal_rate_n s k) = beal_rate_r s (&k)`,
  REWRITE_TAC[beal_rate_n; beal_rate_r; REAL_ZPOW_NUM; REAL_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* The order of rates.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_RATE_INJECTIVE_BASE = prove
 (`!s t. beal_rate_base s = beal_rate_base t ==> s = t`,
  ASM_SMT_TAC[BEAL_RATE_TYBIJ]);;

(* The order of rates is reflexive, transitive and total *)
let BEAL_RATE_LE_REFL = prove
 (`!s. beal_rate_le s s`,
  REWRITE_TAC[beal_rate_le; LE_REFL]);;

let BEAL_RATE_LE_TRANS = prove
 (`!s t u. beal_rate_le s t /\ beal_rate_le t u ==> beal_rate_le s u`,
  REWRITE_TAC[beal_rate_le; LE_TRANS]);;

let BEAL_RATE_LE_TOTAL = prove
 (`!s t. beal_rate_le s t \/ beal_rate_le t s`,
  REWRITE_TAC[beal_rate_le; LE_CASES]);;

let BEAL_RATE_LT_LE = prove
 (`!s t. beal_rate_lt s t <=> beal_rate_le s t /\ ~(s = t)`,
  ASM_SMT_TAC[beal_rate_lt; beal_rate_le; BEAL_RATE_INJECTIVE_BASE]);;

let BEAL_RATE_EXISTS_LT_BASE = prove
 (`!k. ?s. k < beal_rate_base s`,
  GEN_TAC THEN MP_TAC(SPEC `exp(&10 pow 30) + &k + &1` REAL_ARCH_SIMPLE) THEN
  ASM_SMT_TAC[REAL_EXP_LE_X; BEAL_RATE_MK; LOG_EXP;
    LOG_MONO_LE_IMP]);;

(* ------------------------------------------------------------------------- *)
(* Properties that hold for all sufficiently large rates.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_RATE_EVENTUALLY_AT_TOP = prove
 (`!P. eventually P beal_rate_at_top <=>
       ?s0. !s. beal_rate_le s0 s ==> P s`,
  GEN_TAC THEN REWRITE_TAC[beal_rate_at_top] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LIB_EVENTUALLY_NET_OF o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    DISJ_CASES_TAC(SPECL [`s0:beal_rate`; `s0':beal_rate`]
      BEAL_RATE_LE_TOTAL) THENL
     [EXISTS_TAC `s0':beal_rate`; EXISTS_TAC `s0:beal_rate`] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_RATE_LE_TRANS];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; IN_UNIV] THEN
  MATCH_MP_TAC(TAUT `~p /\ (q <=> r) ==> (p \/ q <=> r)`) THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_FORALL_THM] THEN
    EXISTS_TAC `{s | beal_rate_le (beal_rate_mk 0) s}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    EQ_TAC THENL
     [MESON_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `s0:beal_rate`) THEN
      EXISTS_TAC `{s | beal_rate_le s0 s}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]]]);;

let BEAL_RATE_AT_TOP_NONTRIVIAL = prove
 (`~trivial_limit beal_rate_at_top`,
  REWRITE_TAC[trivial_limit; BEAL_RATE_EVENTUALLY_AT_TOP] THEN
  MESON_TAC[BEAL_RATE_LE_REFL]);;

let BEAL_RATE_EVENTUALLY_AND = prove
 (`!P Q. (?s0. !s. beal_rate_le s0 s ==> P s) /\
         (?s0. !s. beal_rate_le s0 s ==> Q s)
         ==> ?s0. !s. beal_rate_le s0 s ==> P s /\ Q s`,
  REWRITE_TAC[GSYM BEAL_RATE_EVENTUALLY_AT_TOP; EVENTUALLY_AND]);;

let BEAL_RATE_TENDSTO_ZERO = prove
 (`!k. k < &0 ==> ((\s. beal_rate_r s k) ---> &0) beal_rate_at_top`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tendsto_real; BEAL_RATE_EVENTUALLY_AT_TOP; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  X_CHOOSE_TAC `N:num` (SPEC `inv e:real` REAL_ARCH_SIMPLE) THEN
  MP_TAC(SPEC `N:num` BEAL_RATE_EXISTS_LT_BASE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `s0:beal_rate` THEN DISCH_TAC THEN X_GEN_TAC `s:beal_rate` THEN
  REWRITE_TAC[beal_rate_le] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_RATE_R_POS) THEN
  MP_TAC(SPECL [`s:beal_rate`; `k:int`; `-- &1:int`] BEAL_RATE_R_MONOTONE) THEN
  ASM_SMT_TAC[BEAL_RATE_R_NEG; BEAL_RATE_R_ONE; REAL_LT_LINV]);;

let BEAL_RATE_BIG_R = prove
 (`!x. ?s0. !s. beal_rate_le s0 s ==> x <= beal_rate_r s (&1)`,
  ASM_SMT_TAC[BEAL_RATE_R_ONE; beal_rate_le; REAL_ARCH_SIMPLE;
    BEAL_RATE_EXISTS_LT_BASE]);;

let BEAL_RATE_BIG_N = prove
 (`!x:num. ?s0. !s. beal_rate_le s0 s ==> x <= beal_rate_n s 1`,
  ASM_SMT_TAC[BEAL_RATE_N_ONE; beal_rate_le; BEAL_RATE_EXISTS_LT_BASE]);;

let BEAL_RATE_SMALL = prove
 (`!x. &0 < x ==> ?s0. !s. beal_rate_le s0 s ==> beal_rate_r s (-- &1) <= x`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `inv x:real` BEAL_RATE_BIG_R) THEN
  ASM_SMT_TAC[BEAL_RATE_R_NEG; REAL_INV_INV;
    REAL_LE_INV2; REAL_LT_INV_EQ]);;

let BEAL_RATE_BOTH = prove
 (`!x. &0 < x
       ==> ?s0. !s. beal_rate_le s0 s
                    ==> beal_rate_r s (-- &1) <= x /\ x <= beal_rate_r s (&1)`,
  ASM_SIMP_TAC[BEAL_RATE_EVENTUALLY_AND; BEAL_RATE_SMALL; BEAL_RATE_BIG_R]);;

type_invention_error := false;;
