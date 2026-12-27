(* ========================================================================= *)
(* Library file of the measurement calculus: weak compositions of d into n   *)
(* parts as a finite set, the map beal_wc_more, sums and expectations over   *)
(* all compositions (the Polya urn step), the first and second moment of     *)
(* one part, and the bounds of the expectations of k H_k and k log k by      *)
(* harmonic numbers and the Euler-Mascheroni constant.                       *)
(*                                                                           *)
(*   beal_wc n d                  the weak compositions of d into n parts    *)
(*   beal_wc_val n k              the parts of k, as a function num->num     *)
(*   beal_wc_mk n f               the code of the tuple f                    *)
(*   beal_wc_more n j k           k with the part j raised by 1              *)
(*   beal_wc_expect n d F         the mean of F over beal_wc n d             *)
(*   beal_wc_harmonic m           the harmonic number H_m, as a real number  *)
(*   beal_wc_fee x                (x + 1) H_x - x                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The weak compositions are used as an index set of matrices and as a     *)
(*   factor of the block index sets beal_deg_keys                            *)
(*   (Beal/beal_degree_action.ml), which are index sets of families of       *)
(*   tensors, so they are a finite set of idx: beal_wc n d is the set of the *)
(*   codes beal_wc_mk n f = ixfun {i | i < n} (\i. Ixn (f i)) of the         *)
(*   functions f with nsum {i | i < n} f = d. The value function of a code k *)
(*   is beal_wc_val n k : num->num, zero at the arguments i >= n, so that it *)
(*   is a monomial in the variables {i | i < n} in the sense of              *)
(*   Library/ringtheory.ml (BEAL_WC_MONOMIAL). BEAL_WC_VAL_MK, _MK_VAL and   *)
(*   _VAL_INJ say that beal_wc_mk and beal_wc_val are inverse bijections; a  *)
(*   proof about compositions can therefore be done on functions num->num.   *)
(* - The parts are indexed by {i | i < n} (an index is a hypothesis i < n;   *)
(*   that there is a part is the hypothesis ~(n = 0)).                       *)
(* - The expectation over all compositions is beal_wc_expect n d F =         *)
(*   sum (beal_wc n d) F / &(CARD (beal_wc n d)); it is 0 for the empty set. *)
(* - The harmonic number H_m is the real number beal_wc_harmonic m =         *)
(*   sum (1..m) (\j. inv (&j)); the Euler-Mascheroni constant is             *)
(*   euler_mascheroni (Multivariate/gamma.ml).                               *)
(* - The logarithm of a part that is 0 occurs only multiplied by that part,  *)
(*   so the value of log at 0 does not matter.                               *)
(* Lemmas: the coding (BEAL_WC_VAL_MK, BEAL_WC_VAL_OUTSIDE, BEAL_WC_MK_VAL,  *)
(* BEAL_WC_MK_IN, BEAL_IN_WC, BEAL_WC_SUM, BEAL_WC_VAL_INJ,                  *)
(* BEAL_WC_MONOMIAL); BEAL_WC_MORE and BEAL_WC_VAL_MORE (typing and value of *)
(* beal_wc_more); BEAL_WC_SUM_SINGLE and BEAL_WC_EXPECT_FEE (steps of the    *)
(* proofs); BEAL_WC_CARD_POS, BEAL_WC_EXPECT_EQ, _LE, _ADD, _SUB, _LMUL,     *)
(* _CONST (the expectation is a monotone linear functional; _CONST for       *)
(* ~(n = 0)), BEAL_WC_HARMONIC_0, _SUC, BEAL_WC_HARMONIC_LOG_STEP,           *)
(* BEAL_WC_HARMONIC_LOG_ANTITONE (H_m - log m decreases for m >= 1),         *)
(* BEAL_WC_EULER_LE_HARMONIC_LOG (euler_mascheroni <= H_m - log m, m >= 1).  *)
(* Inputs: Tensor/tr_basic.ml (idx, ixfun, ixapp) through                    *)
(* Beal/beal_prelude.ml. Arithmetic priority: real; natural number variables *)
(* are annotated.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Codes of tuples of natural numbers, weak compositions.                    *)
(* ------------------------------------------------------------------------- *)

(* The code of the tuple f *)
let beal_wc_mk = new_definition
 `beal_wc_mk (n:num) (f:num->num) = ixfun {i | i < n} (\i. Ixn (f i))`;;

(* The parts of the code k, extended by 0 beyond n *)
let beal_wc_val = new_definition
 `beal_wc_val (n:num) (k:idx) =
    \i:num. if i < n then (@a. ixapp {i | i < n} k i = Ixn a) else 0`;;

(* The weak compositions of d into n parts *)
let beal_wc = new_definition
 `beal_wc (n:num) (d:num) =
    {beal_wc_mk n f | f | nsum {i | i < n} f = d}`;;

let beal_wc_more = new_definition
 `beal_wc_more (n:num) (j:num) (k:idx) =
    beal_wc_mk n (\i. if i = j then beal_wc_val n k i + 1
                      else beal_wc_val n k i)`;;

(* The expectation over the weak compositions of d into n parts *)
let beal_wc_expect = new_definition
 `beal_wc_expect (n:num) (d:num) (ff:idx->real) =
    sum (beal_wc n d) ff / &(CARD (beal_wc n d))`;;

(* The harmonic numbers, as real numbers *)
let beal_wc_harmonic = new_definition
 `beal_wc_harmonic (m:num) = sum (1..m) (\j. inv (&j))`;;

let beal_wc_fee = new_definition
 `beal_wc_fee (x:num) = (&x + &1) * beal_wc_harmonic x - &x`;;

(* ------------------------------------------------------------------------- *)
(* The coding.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_WC_VAL_MK = prove
 (`!(n:num) f i. i < n ==> beal_wc_val n (beal_wc_mk n f) i = f i`,
  SIMP_TAC[beal_wc_val; beal_wc_mk; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT;
           IN_ELIM_THM; TR_BASIC_IDX_INJ] THEN
  ASM_SMT_TAC[]);;

let BEAL_WC_VAL_OUTSIDE = prove
 (`!(n:num) k i. ~(i < n) ==> beal_wc_val n k i = 0`,
  SIMP_TAC[beal_wc_val]);;

let BEAL_IN_WC = prove
 (`!(n:num) d k.
        k IN beal_wc n d <=>
        ?f. nsum {i | i < n} f = d /\ k = beal_wc_mk n f`,
  REWRITE_TAC[beal_wc; IN_ELIM_THM]);;

let BEAL_WC_MK_IN = prove
 (`!(n:num) d f.
        nsum {i | i < n} f = d ==> beal_wc_mk n f IN beal_wc n d`,
  REWRITE_TAC[BEAL_IN_WC] THEN MESON_TAC[]);;

let BEAL_WC_MK_VAL = prove
 (`!(n:num) d k. k IN beal_wc n d ==> beal_wc_mk n (beal_wc_val n k) = k`,
  REWRITE_TAC[BEAL_IN_WC] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [beal_wc_mk] THEN
  GEN_REWRITE_TAC RAND_CONV [beal_wc_mk] THEN
  SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM;
           BEAL_WC_VAL_MK]);;

(* The parts of a composition of d add up to d *)
let BEAL_WC_SUM = prove
 (`!(n:num) d k.
        k IN beal_wc n d ==> nsum {i | i < n} (beal_wc_val n k) = d`,
  ASM_SMT_TAC[BEAL_IN_WC; NSUM_EQ; BEAL_WC_VAL_MK]);;

(* A composition is determined by its parts *)
let BEAL_WC_VAL_INJ = prove
 (`!(n:num) d d' k l.
        k IN beal_wc n d /\ l IN beal_wc n d' /\
        (!i. i < n ==> beal_wc_val n k i = beal_wc_val n l i)
        ==> k = l`,
  REWRITE_TAC[BEAL_IN_WC] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `!i. i < n ==> beal_wc_val n k i = beal_wc_val n l i` THEN
  ASM_SIMP_TAC[BEAL_WC_VAL_MK] THEN ASM_SIMP_TAC[beal_wc_mk; TR_BASIC_IXFUN_EQ;
    FINITE_NUMSEG_LT; IN_ELIM_THM]);;

(* The value function is a monomial of degree d in the variables below n *)
let BEAL_WC_MONOMIAL = prove
 (`!(n:num) d k.
        k IN beal_wc n d
        ==> monomial {i | i < n} (beal_wc_val n k) /\
            monomial_deg (beal_wc_val n k) = d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `monomial_vars (beal_wc_val n k) SUBSET {i | i < n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
    MESON_TAC[BEAL_WC_VAL_OUTSIDE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(monomial_vars (beal_wc_val n k))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[monomial; monomial_deg] THEN
  TRANS_TAC EQ_TRANS `nsum {i | i < n} (beal_wc_val n k)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_SUPERSET THEN
    ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM];
    ASM_MESON_TAC[BEAL_WC_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness, beal_wc_more, sums and expectations, moments, the bounds.     *)
(* ------------------------------------------------------------------------- *)

let BEAL_WC_LE = prove
 (`!(n:num) d k i. k IN beal_wc n d ==> beal_wc_val n k i <= d`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(i:num) < n` THENL
   [ALL_TAC; ASM_SIMP_TAC[BEAL_WC_VAL_OUTSIDE; LE_0]] THEN
  MP_TAC(ISPECL [`beal_wc_val n k`; `d:num`; `{i:num | i < n}`]
    NSUM_POS_BOUND) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_WC_SUM; LE_REFL; IN_ELIM_THM]);;

let BEAL_WC_FINITE = prove
 (`!(n:num) d. FINITE (beal_wc n d)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `ixpi {i:num | i < n} (\i. ixnums (d + 1))` THEN
  SIMP_TAC[TR_BASIC_FINITE_IXPI; FINITE_NUMSEG_LT; TR_BASIC_FINITE_IXNUMS;
    SUBSET] THEN X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP BEAL_WC_MK_VAL) THEN
  SIMP_TAC[beal_wc_mk; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
    TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN
  ASM_SMT_TAC[BEAL_WC_LE]);;

let BEAL_WC_SUM_SINGLE = prove
 (`!(n:num) j v.
        j < n ==> nsum {i | i < n} (\i. if i = j then v else 0) = v`,
  SIMP_TAC[NSUM_DELTA; IN_ELIM_THM]
);;

let BEAL_WC_NONEMPTY = prove
 (`!(n:num) d. ~(n = 0) ==> ~(beal_wc n d = {})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `d:num`; `\i:num. if i = 0 then d else 0`]
    BEAL_WC_MK_IN) THEN
  ASM_SMT_TAC[BEAL_WC_SUM_SINGLE]);;

(* beal_wc_more: typing and value *)
let BEAL_WC_MORE = prove
 (`!(n:num) d j k.
        j < n /\ k IN beal_wc n d ==> beal_wc_more n j k IN beal_wc n (d + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wc_more] THEN
  MATCH_MP_TAC BEAL_WC_MK_IN THEN
  SUBGOAL_THEN
   `(\i. if i = j then beal_wc_val n k i + 1 else beal_wc_val n k i) =
    (\i. beal_wc_val n k i + (if i = j then 1 else 0))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD; FINITE_NUMSEG_LT; BEAL_WC_SUM_SINGLE; ETA_AX;
    BEAL_WC_SUM]);;

let BEAL_WC_VAL_MORE = prove
 (`!(n:num) j k i.
        beal_wc_val n (beal_wc_more n j k) i =
        if i = j /\ j < n then beal_wc_val n k i + 1 else beal_wc_val n k i`,
  ASM_SMT_TAC[beal_wc_more; BEAL_WC_VAL_MK; BEAL_WC_VAL_OUTSIDE]);;

let BEAL_WC_MORE_INJECTIVE = prove
 (`!(n:num) d j k l.
        j < n /\ k IN beal_wc n d /\ l IN beal_wc n d /\
        beal_wc_more n j k = beal_wc_more n j l
        ==> k = l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WC_VAL_INJ THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `d:num`; `d:num`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\k. beal_wc_val n k i`) THEN
  ASM_REWRITE_TAC[BEAL_WC_VAL_MORE] THEN ARITH_TAC);;

let BEAL_WC_MORE_RANGE = prove
 (`!(n:num) d j k.
        j < n /\ k IN beal_wc n (d + 1) /\ ~(beal_wc_val n k j = 0)
        ==> ?l. l IN beal_wc n d /\ beal_wc_more n j l = k`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `g = \i:num. if i = j then beal_wc_val n k i - 1 else beal_wc_val n k i` THEN
  SUBGOAL_THEN `beal_wc_mk n g IN beal_wc n d` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WC_MK_IN THEN
    MP_TAC(SPECL [`n:num`; `d + 1`; `k:idx`] BEAL_WC_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `beal_wc_val n k = \i. g i + (if i = j then 1 else 0)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NSUM_ADD; FINITE_NUMSEG_LT; BEAL_WC_SUM_SINGLE] THEN ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `beal_wc_mk n g` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_WC_VAL_INJ THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `d + 1`; `d + 1`] THEN
  ASM_SMT_TAC[BEAL_WC_MORE; BEAL_WC_VAL_MORE; BEAL_WC_VAL_MK]);;

let BEAL_WC_SUM_VAL = prove
 (`!(n:num) d k.
        k IN beal_wc n d
        ==> sum {j | j < n} (\j. &(beal_wc_val n k j)) = &d`,
  ASM_SMT_TAC[REAL_OF_NUM_SUM; FINITE_NUMSEG_LT; BEAL_WC_SUM]);;

let BEAL_WC_SUM_VAL_ADD_ONE = prove
 (`!(n:num) d k.
        k IN beal_wc n d
        ==> sum {j | j < n} (\j. &(beal_wc_val n k j) + &1) = &d + &n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT;
               BEAL_WC_SUM_VAL] THEN
  REAL_ARITH_TAC);;

let BEAL_WC_SUM_MORE = prove
 (`!(n:num) d (ff:idx->real).
        sum (beal_wc n d)
            (\k. sum {j | j < n}
                     (\j. (&(beal_wc_val n k j) + &1) *
                          ff (beal_wc_more n j k))) =
        (&d + &1) * sum (beal_wc n (d + 1)) ff`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> sum (beal_wc n d)
                (\k. (&(beal_wc_val n k j) + &1) * ff (beal_wc_more n j k)) =
            sum (beal_wc n (d + 1)) (\k. &(beal_wc_val n k j) * ff k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `sum (IMAGE (beal_wc_more n j) (beal_wc n d))
          (\k. &(beal_wc_val n k j) * ff k)` THEN
    ASM_SMT_TAC[SUM_IMAGE; BEAL_WC_MORE_INJECTIVE; SUM_EQ; o_THM;
      BEAL_WC_VAL_MORE; SUM_SUPERSET; BEAL_WC_MORE; IN_IMAGE;
      BEAL_WC_MORE_RANGE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[BEAL_WC_FINITE; FINITE_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum {j | j < n}
        (\j. sum (beal_wc n (d + 1)) (\k. &(beal_wc_val n k j) * ff k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[BEAL_WC_FINITE; FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[SUM_LMUL; SUM_EQ; SUM_RMUL; BEAL_WC_SUM_VAL; REAL_OF_NUM_ADD]);;

let BEAL_WC_CARD_POS = prove
 (`!(n:num) d. ~(n = 0) ==> &0 < &(CARD (beal_wc n d))`,
  ASM_SMT_TAC[CARD_EQ_0; BEAL_WC_FINITE; BEAL_WC_NONEMPTY]);;

(* The Polya urn step *)
let BEAL_WC_EXPECT_MORE = prove
 (`!(n:num) d (ff:idx->real).
        ~(n = 0)
        ==> beal_wc_expect n d
              (\k. sum {j | j < n}
                       (\j. (&(beal_wc_val n k j) + &1) *
                            ff (beal_wc_more n j k))) =
            (&d + &n) * beal_wc_expect n (d + 1) ff`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wc_expect; BEAL_WC_SUM_MORE] THEN
  MP_TAC(ISPECL [`n:num`; `d:num`; `\k:idx. &1`] BEAL_WC_SUM_MORE) THEN
  ASM_SIMP_TAC[REAL_MUL_RID; BEAL_WC_SUM_VAL_ADD_ONE; SUM_CONST;
    BEAL_WC_FINITE] THEN
  MP_TAC(SPEC_ALL BEAL_WC_CARD_POS) THEN
  MP_TAC(SPECL [`n:num`; `d + 1`] BEAL_WC_CARD_POS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD);;

let BEAL_WC_EXPECT_EQ = prove
 (`!(n:num) d (ff:idx->real) gg.
        (!k. k IN beal_wc n d ==> ff k = gg k)
        ==> beal_wc_expect n d ff = beal_wc_expect n d gg`,
  ASM_SMT_TAC[beal_wc_expect; SUM_EQ]);;

let BEAL_WC_EXPECT_LE = prove
 (`!(n:num) d (ff:idx->real) gg.
        (!k. k IN beal_wc n d ==> ff k <= gg k)
        ==> beal_wc_expect n d ff <= beal_wc_expect n d gg`,
  ASM_SMT_TAC[beal_wc_expect; real_div; REAL_LE_RMUL; REAL_LE_INV_EQ; SUM_LE;
    BEAL_WC_FINITE]);;

let BEAL_WC_EXPECT_ADD = prove
 (`!(n:num) d (ff:idx->real) gg.
        beal_wc_expect n d (\k. ff k + gg k) =
        beal_wc_expect n d ff + beal_wc_expect n d gg`,
  REPEAT GEN_TAC THEN SIMP_TAC[beal_wc_expect; SUM_ADD; BEAL_WC_FINITE] THEN
  REAL_ARITH_TAC);;

let BEAL_WC_EXPECT_SUB = prove
 (`!(n:num) d (ff:idx->real) gg.
        beal_wc_expect n d (\k. ff k - gg k) =
        beal_wc_expect n d ff - beal_wc_expect n d gg`,
  REPEAT GEN_TAC THEN SIMP_TAC[beal_wc_expect; SUM_SUB; BEAL_WC_FINITE] THEN
  REAL_ARITH_TAC);;

let BEAL_WC_EXPECT_LMUL = prove
 (`!(n:num) d c (ff:idx->real).
        beal_wc_expect n d (\k. c * ff k) = c * beal_wc_expect n d ff`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wc_expect; SUM_LMUL] THEN
  REAL_ARITH_TAC);;

let BEAL_WC_EXPECT_CONST = prove
 (`!(n:num) d c. ~(n = 0) ==> beal_wc_expect n d (\k. c) = c`,
  REPEAT STRIP_TAC THEN SIMP_TAC[beal_wc_expect; SUM_CONST; BEAL_WC_FINITE] THEN
  MP_TAC(SPEC_ALL BEAL_WC_CARD_POS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD);;

let BEAL_WC_EXPECT_STEP = prove
 (`!(n:num) d i (ff:num->real) gg.
        i < n /\ (!m. (&m + &1) * (ff (m + 1) - ff m) = gg m)
        ==> beal_wc_expect n (d + 1) (\k. ff (beal_wc_val n k i)) =
            beal_wc_expect n d (\k. ff (beal_wc_val n k i)) +
            beal_wc_expect n d (\k. gg (beal_wc_val n k i)) / (&d + &n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &d + &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `d:num`; `\k. (ff:num->real) (beal_wc_val n k i)`]
    BEAL_WC_EXPECT_MORE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_wc_expect n d
      (\k. sum {j | j < n}
               (\j. (&(beal_wc_val n k j) + &1) *
                    ff (beal_wc_val n (beal_wc_more n j k) i))) =
    (&d + &n) * beal_wc_expect n d (\k. ff (beal_wc_val n k i)) +
    beal_wc_expect n d (\k. gg (beal_wc_val n k i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM BEAL_WC_EXPECT_LMUL; GSYM BEAL_WC_EXPECT_ADD] THEN
    MATCH_MP_TAC BEAL_WC_EXPECT_EQ THEN X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `sum {j | j < n}
          (\j. (&(beal_wc_val n k j) + &1) * ff (beal_wc_val n k i) +
               (if j = i then gg (beal_wc_val n k i) else &0))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ; BEAL_WC_VAL_MORE];
      ASM_SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_RMUL; SUM_DELTA; IN_ELIM_THM;
        BEAL_WC_SUM_VAL; SUM_CONST; CARD_NUMSEG_LT] THEN
      REAL_ARITH_TAC];
    UNDISCH_TAC `&0 < &d + &n` THEN CONV_TAC REAL_FIELD]);;

let BEAL_WC_EXPECT_ZERO = prove
 (`!(n:num) i (ff:num->real).
        i < n ==> beal_wc_expect n 0 (\k. ff (beal_wc_val n k i)) = ff 0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `beal_wc_expect n 0 (\k. (ff:num->real) 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WC_EXPECT_EQ THEN ASM_SMT_TAC[BEAL_WC_LE];
    MATCH_MP_TAC BEAL_WC_EXPECT_CONST THEN ASM_ARITH_TAC]);;

(* The setting of the inductions on d below, for a goal !n d i. i < n ==> .. *)
(* : i < n, ~(n = 0) and &0 < &n are assumed, then induction on d            *)
let BEAL_WC_INDUCT_TAC =
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `(i:num) < n` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC;;

(* Each part has mean d / n *)
let BEAL_WC_EXPECT_VAL = prove
 (`!(n:num) d i.
        i < n
        ==> beal_wc_expect n d (\k. &(beal_wc_val n k i)) = &d / &n`,
  BEAL_WC_INDUCT_TAC THENL
   [ASM_SIMP_TAC[BEAL_WC_EXPECT_ZERO; real_div; REAL_MUL_LZERO];
    REWRITE_TAC[ADD1] THEN
    MP_TAC(ISPECL [`n:num`; `d:num`; `i:num`; `\m:num. &m`;
                   `\m:num. &m + &1`] BEAL_WC_EXPECT_STEP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[BEAL_WC_EXPECT_ADD; BEAL_WC_EXPECT_CONST;
      GSYM REAL_OF_NUM_ADD] THEN
    SUBGOAL_THEN `&0 < &d + &n` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < &n` THEN CONV_TAC REAL_FIELD]);;

(* The second moment of one part *)
let BEAL_WC_EXPECT_SQ = prove
 (`!(n:num) d i.
        i < n
        ==> beal_wc_expect n d (\k. &(beal_wc_val n k i) pow 2) =
            &d / &n + &2 * &d * (&d - &1) / (&n * (&n + &1))`,
  BEAL_WC_INDUCT_TAC THENL
   [MP_TAC(ISPECL [`n:num`; `i:num`; `\m:num. &m pow 2`]
      BEAL_WC_EXPECT_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[ADD1] THEN
    MP_TAC(ISPECL [`n:num`; `d:num`; `i:num`; `\m:num. &m pow 2`;
                   `\m:num. &2 * &m pow 2 + &3 * &m + &1`]
      BEAL_WC_EXPECT_STEP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[BEAL_WC_EXPECT_ADD; BEAL_WC_EXPECT_CONST; BEAL_WC_EXPECT_LMUL;
      BEAL_WC_EXPECT_VAL; GSYM REAL_OF_NUM_ADD] THEN
    SUBGOAL_THEN `&0 < &d + &n` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < &n` THEN CONV_TAC REAL_FIELD]);;

let BEAL_WC_EXPECT_SQ_LE = prove
 (`!(n:num) d i.
        i < n
        ==> beal_wc_expect n d (\k. &(beal_wc_val n k i) pow 2) <=
            &d / &n + &2 * (&d / &n) pow 2`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WC_EXPECT_SQ] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_LADD] THEN
  SUBGOAL_THEN
   `&2 * (&d / &n) pow 2 - &2 * &d * (&d - &1) / (&n * (&n + &1)) =
    &2 * &d * (&d + &n) / (&n pow 2 * (&n + &1))`
  MP_TAC THENL
   [UNDISCH_TAC `&0 < &n` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_OF_NUM_POW]);;

let BEAL_WC_HARMONIC_0 = prove
 (`beal_wc_harmonic 0 = &0`,
  ASM_SMT_TAC[beal_wc_harmonic; SUM_EQ_0_NUMSEG]);;

let BEAL_WC_HARMONIC_SUC = prove
 (`!m:num. beal_wc_harmonic (m + 1) = beal_wc_harmonic m + inv (&m + &1)`,
  ASM_SMT_TAC[beal_wc_harmonic; SUM_CLAUSES_NUMSEG]);;

let BEAL_WC_HARMONIC_SUB_LE = prove
 (`!(n:num) d i.
        i < n
        ==> beal_wc_harmonic (d + n) - beal_wc_harmonic n <=
            beal_wc_expect n d (\k. beal_wc_harmonic (beal_wc_val n k i))`,
  BEAL_WC_INDUCT_TAC THENL
   [ASM_SMT_TAC[BEAL_WC_EXPECT_ZERO; BEAL_WC_HARMONIC_0];
    REWRITE_TAC[ADD1] THEN
    MP_TAC(ISPECL [`n:num`; `d:num`; `i:num`; `beal_wc_harmonic`;
                   `\m:num. &1`] BEAL_WC_EXPECT_STEP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[BEAL_WC_HARMONIC_SUC] THEN
      MP_TAC(SPEC `m:num` REAL_POS) THEN CONV_TAC REAL_FIELD;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[BEAL_WC_EXPECT_CONST; ARITH_RULE `(d + 1) + n = (d + n) + 1`;
      BEAL_WC_HARMONIC_SUC] THEN
    ASM_SMT_TAC[REAL_LE_INV2]]);;

let BEAL_WC_EXPECT_FEE = prove
 (`!(n:num) d i.
        i < n
        ==> beal_wc_expect n d (\k. beal_wc_fee (beal_wc_val n k i)) =
            (&d / &n + &1) *
            (beal_wc_harmonic (d + n) - beal_wc_harmonic n)`,
  BEAL_WC_INDUCT_TAC THENL
   [ASM_SMT_TAC[BEAL_WC_EXPECT_ZERO; beal_wc_fee;
     BEAL_WC_HARMONIC_0];
    REWRITE_TAC[ADD1] THEN
    MP_TAC(ISPECL [`n:num`; `d:num`; `i:num`; `beal_wc_fee`;
                   `\m:num. beal_wc_fee m + (&m + &1)`]
      BEAL_WC_EXPECT_STEP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN
      REWRITE_TAC[beal_wc_fee; BEAL_WC_HARMONIC_SUC; GSYM REAL_OF_NUM_ADD] THEN
      MP_TAC(SPEC `m:num` REAL_POS) THEN CONV_TAC REAL_FIELD;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[BEAL_WC_EXPECT_ADD; BEAL_WC_EXPECT_CONST; BEAL_WC_EXPECT_VAL;
      ARITH_RULE `(d + 1) + n = (d + n) + 1`; BEAL_WC_HARMONIC_SUC;
      GSYM REAL_OF_NUM_ADD] THEN
    SUBGOAL_THEN `&0 < &d + &n` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < &n` THEN CONV_TAC REAL_FIELD]);;

let BEAL_WC_HARMONIC_LOG_STEP = prove
 (`!m:num. 1 <= m
           ==> beal_wc_harmonic (m + 1) - log (&(m + 1)) <=
               beal_wc_harmonic m - log (&m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_WC_HARMONIC_SUC] THEN
  SUBGOAL_THEN `&0 < &m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `lm - lm1 <= --x ==> (h + x) - lm1 <= h - lm`) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `log (&m) - log (&m + &1) = log (&m / (&m + &1))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LOG_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&m / (&m + &1) = &1 + -- inv (&m + &1)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &m` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_EXP_LE_X; REAL_INV_LT_1;
    LOG_EXP]);;

let BEAL_WC_HARMONIC_LOG_ANTITONE = prove
 (`!(n:num) d.
        1 <= n
        ==> beal_wc_harmonic (d + n) - log (&(d + n)) <=
            beal_wc_harmonic n - log (&n)`,
  GEN_TAC THEN ASM_CASES_TAC `1 <= n` THEN ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THEN ASM_SMT_TAC[BEAL_WC_HARMONIC_LOG_STEP]);;

let BEAL_WC_EXPECT_MUL_HARMONIC_LE = prove
 (`!(n:num) d i.
        i < n
        ==> beal_wc_expect n d
              (\k. &(beal_wc_val n k i) *
                   beal_wc_harmonic (beal_wc_val n k i)) <=
            &d / &n * (log (&d / &n + &1) + &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_wc_expect n d
      (\k. &(beal_wc_val n k i) * beal_wc_harmonic (beal_wc_val n k i)) =
    (&d / &n + &1) * (beal_wc_harmonic (d + n) - beal_wc_harmonic n) -
    beal_wc_expect n d (\k. beal_wc_harmonic (beal_wc_val n k i)) +
    &d / &n`
  SUBST1_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_WC_EXPECT_FEE) THEN
    MP_TAC(SPEC_ALL BEAL_WC_EXPECT_VAL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[GSYM BEAL_WC_EXPECT_SUB; GSYM BEAL_WC_EXPECT_ADD] THEN
    MATCH_MP_TAC BEAL_WC_EXPECT_EQ THEN ASM_SMT_TAC[beal_wc_fee];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WC_HARMONIC_SUB_LE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_wc_harmonic (d + n) - beal_wc_harmonic n <= log (&d / &n + &1)`
  MP_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_WC_HARMONIC_LOG_ANTITONE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `log (&d / &n + &1) = log (&(d + n)) - log (&n)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `&d / &n + &1 = &(d + n) / &n` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN UNDISCH_TAC `&0 < &n` THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      ASM_SMT_TAC[LOG_DIV];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &d / &n` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let BEAL_WC_EULER_LE_HARMONIC_LOG = prove
 (`!m:num. 1 <= m ==> euler_mascheroni <= beal_wc_harmonic m - log (&m)`,
  ASM_SMT_TAC[REALLIM_UBOUND; EULER_MASCHERONI; TRIVIAL_LIMIT_SEQUENTIALLY;
    EVENTUALLY_SEQUENTIALLY; beal_wc_harmonic; LE_EXISTS;
    BEAL_WC_HARMONIC_LOG_ANTITONE]);;

(* The expectation of k log k for one part *)
let BEAL_WC_EXPECT_MUL_LOG_LE = prove
 (`!(n:num) d i.
        i < n
        ==> beal_wc_expect n d
              (\k. &(beal_wc_val n k i) * log (&(beal_wc_val n k i))) <=
            &d / &n * (log (&d / &n + &1) + &1 - euler_mascheroni)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `beal_wc_expect n d
      (\k. &(beal_wc_val n k i) * beal_wc_harmonic (beal_wc_val n k i) -
           euler_mascheroni * &(beal_wc_val n k i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WC_EXPECT_LE THEN X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `beal_wc_val n k i = 0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_REFL;
                      REAL_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(SPEC `beal_wc_val n k i` BEAL_WC_EULER_LE_HARMONIC_LOG) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `x * l <= x * (h - g) ==> x * l <= x * h - g * x`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    REWRITE_TAC[BEAL_WC_EXPECT_SUB; BEAL_WC_EXPECT_LMUL] THEN
    ASM_SMT_TAC[BEAL_WC_EXPECT_VAL; BEAL_WC_EXPECT_MUL_HARMONIC_LE]]);;

type_invention_error := false;;
