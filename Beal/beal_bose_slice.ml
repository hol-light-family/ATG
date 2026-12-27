(* ========================================================================= *)
(* Words of length n over an alphabet of m letters 0 .. m-1, their total     *)
(* degree, the slices of fixed total degree, and the lower bound for a       *)
(* difference of Bose costs from an estimate of the cardinalities of the     *)
(* slices (the n-th power of a geometric sum is the generating function of   *)
(* the slices).                                                              *)
(*                                                                           *)
(*   beal_bose_slice_degree n w     the total degree of the word w           *)
(*   beal_bose_slice_slice m n D    the slice of total degree D              *)
(*   BEAL_BOSE_SLICE_SUM_VAL        the values of a word of a slice sum to D *)
(*   BEAL_BOSE_SLICE_DESCENT        two different words of one slice         *)
(*   BEAL_BOSE_SLICE_SLOW           a <= &1 if a pow n <= &n * &m + &1 for   *)
(*                                  all n                                    *)
(*   BEAL_BOSE_SLICE_EXPANSION      the n-th power of a geometric sum is the *)
(*                                  generating function of the slices        *)
(*   BEAL_BOSE_SLICE_LOWER          the slice estimate implies the sharp     *)
(*                                  lower bound                              *)
(* The coding of words and slices: BEAL_BOSE_SLICE_WORD, _WORD_COORD (the    *)
(* coding of words), _DEGREE_MK (the degree of a coded word), _DEGREE_LT,    *)
(* _MEM_SLICE (the elements of a slice), _SLICE_SUBSET_WC, _SLICE_FINITE,    *)
(* _SLICE_BOUND.                                                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A word is a code w:idx in ixpow (ixnums m) n (Tensor/tr_basic.ml: the   *)
(*   codes ixfun {i | i < n} g with g i IN ixnums m), because the slices are *)
(*   ASSIGNMENT SETS where they are used (BEAL_BOSE_SLICE_RESCUE_SLICE of    *)
(*   Beal/beal_bose_newton.ml: a leg on beal_bose_slice_slice m n k;         *)
(*   BEAL_LM_BOSE_IMPL_TEST_PRICE_LOWER of Beal/beal_bose_conservation.ml:   *)
(*   requests on beal_bose_slice_slice m n D). The letter of w at i is the   *)
(*   code ixapp {i | i < n} w i, and its value is beal_wc_val n w i, in the  *)
(*   vocabulary of the library Beal/beal_lib_wc.ml (codes of tuples of       *)
(*   natural numbers: beal_wc_mk n f = ixfun {i | i < n} (\i. Ixn (f i)),    *)
(*   with BEAL_WC_VAL_MK and the other laws there); BEAL_BOSE_SLICE_WORD and *)
(*   _WORD_COORD connect the two views. So a slice is a subset of the weak   *)
(*   compositions beal_wc n D of that file: those with all parts below m.    *)
(* - The degree is the NUMBER beal_bose_slice_degree n w (below n * m + 1:   *)
(*   BEAL_BOSE_SLICE_DEGREE_LT), and D is D:num. The slice of a D that is    *)
(*   not below n * m + 1 is empty (BEAL_BOSE_SLICE_SLICE_BOUND), so          *)
(*   BEAL_BOSE_SLICE_LOWER quantifies over all D:num with a nonempty slice,  *)
(*   and the sum in BEAL_BOSE_SLICE_EXPANSION is over {D | D < n * m + 1}.   *)
(* - The cardinality of a slice is CARD of the set (finite:                  *)
(*   BEAL_BOSE_SLICE_SLICE_FINITE). Its logarithm occurs only for a nonempty *)
(*   slice, where the argument is positive: log.                             *)
(* - The Bose cost is beal_bose_cost; the sums over the letters are          *)
(*   sum {j | j < m}.                                                        *)
(*                                                                           *)
(* Inputs: Beal/beal_bose_cost.ml (beal_bose_cost, BEAL_BOSE_COST_SUB_NAT);  *)
(* Beal/beal_lib_wc.ml (beal_wc_mk, beal_wc_val, beal_wc; only the coding    *)
(* lemmas BEAL_WC_VAL_MK, BEAL_IN_WC, BEAL_WC_VAL_INJ, BEAL_WC_FINITE are    *)
(* used); Tensor/tr_basic.ml (idx, ixpow, ixnums, ixapp) through the         *)
(* preludes. Proofs: BEAL_BOSE_SLICE_EXPANSION from the product of sums over *)
(* ixpi (RH_PRICE_ARCH_PRODUCT_SUM_IXPI_LEMMA) and SUM_GROUP;                *)
(* BEAL_BOSE_SLICE_SLOW by Bernoulli's inequality at n = 2 k;                *)
(* BEAL_BOSE_SLICE_LOWER from BEAL_BOSE_COST_SUB_NAT, BEAL_BOSE_SLICE_SLOW   *)
(* and BEAL_BOSE_SLICE_EXPANSION.                                            *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_cost.ml";;
needs "Beal/beal_lib_wc.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The total degree of a word (w the code of a word of length n)             *)
let beal_bose_slice_degree = new_definition
 `beal_bose_slice_degree (n:num) (w:idx) =
    nsum {i | i < n} (beal_wc_val n w)`;;

(* The fixed-total-degree slice *)
let beal_bose_slice_slice = new_definition
 `beal_bose_slice_slice (m:num) (n:num) (D:num) =
    {w | w IN ixpow (ixnums m) n /\ beal_bose_slice_degree n w = D}`;;

(* ------------------------------------------------------------------------- *)
(* The coding of words and slices.                                           *)
(* ------------------------------------------------------------------------- *)

(* The words of length n over m letters are the codes of the tuples of       *)
(* natural numbers below m                                                   *)
let BEAL_BOSE_SLICE_WORD = prove
 (`!(m:num) n w.
        w IN ixpow (ixnums m) n <=>
        ?f. (!i. i < n ==> f i < m) /\ w = beal_wc_mk n f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ixpow; TR_BASIC_IN_IXPI; IN_ELIM_THM; TR_BASIC_IN_IXNUMS;
              beal_wc_mk] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `g:num->idx` (CONJUNCTS_THEN2 MP_TAC
      SUBST1_TAC)) THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `f:num->num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:num. Ixn (f i)` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

(* The letter of a word at i is the code of its value *)
let BEAL_BOSE_SLICE_WORD_COORD = prove
 (`!(m:num) n w i.
        w IN ixpow (ixnums m) n /\ i < n
        ==> ixapp {i | i < n} w i = Ixn (beal_wc_val n w i) /\
            beal_wc_val n w i < m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_BOSE_SLICE_WORD] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  ASM_SIMP_TAC[BEAL_WC_VAL_MK] THEN REWRITE_TAC[beal_wc_mk] THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

(* The degree of a coded word *)
let BEAL_BOSE_SLICE_DEGREE_MK = prove
 (`!(n:num) f. beal_bose_slice_degree n (beal_wc_mk n f) =
               nsum {i | i < n} f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_bose_slice_degree] THEN
  MATCH_MP_TAC NSUM_EQ THEN SIMP_TAC[IN_ELIM_THM; BEAL_WC_VAL_MK]);;

(* The degree of a word is below n * m + 1 *)
let BEAL_BOSE_SLICE_DEGREE_LT = prove
 (`!(m:num) n w.
        w IN ixpow (ixnums m) n ==> beal_bose_slice_degree n w < n * m + 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_BOSE_SLICE_WORD] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[BEAL_BOSE_SLICE_DEGREE_MK] THEN
  MATCH_MP_TAC(ARITH_RULE `(a:num) <= b ==> a < b + 1`) THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `nsum {i:num | i < n} (\i. m:num)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; LT_IMP_LE];
    SIMP_TAC[NSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]]);;

(* The elements of a slice *)
let BEAL_BOSE_SLICE_MEM_SLICE = prove
 (`!(m:num) n D w.
        w IN beal_bose_slice_slice m n D <=>
        ?f. (!i. i < n ==> f i < m) /\ nsum {i | i < n} f = D /\
            w = beal_wc_mk n f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_bose_slice_slice; IN_ELIM_THM; BEAL_BOSE_SLICE_WORD] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[BEAL_BOSE_SLICE_DEGREE_MK] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[BEAL_BOSE_SLICE_DEGREE_MK] THEN ASM_MESON_TAC[]]);;

(* A slice consists of weak compositions of D into n parts *)
let BEAL_BOSE_SLICE_SLICE_SUBSET_WC = prove
 (`!(m:num) n D. beal_bose_slice_slice m n D SUBSET beal_wc n D`,
  REWRITE_TAC[SUBSET; BEAL_BOSE_SLICE_MEM_SLICE; BEAL_IN_WC] THEN
  MESON_TAC[]);;

let BEAL_BOSE_SLICE_SLICE_FINITE = prove
 (`!(m:num) n D. FINITE (beal_bose_slice_slice m n D)`,
  MESON_TAC[FINITE_SUBSET; BEAL_WC_FINITE; BEAL_BOSE_SLICE_SLICE_SUBSET_WC]);;

(* The slices of the D that are not below n * m + 1 are empty *)
let BEAL_BOSE_SLICE_SLICE_BOUND = prove
 (`!(m:num) n D. ~(beal_bose_slice_slice m n D = {}) ==> D < n * m + 1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; beal_bose_slice_slice; IN_ELIM_THM] THEN
  MESON_TAC[BEAL_BOSE_SLICE_DEGREE_LT]);;

(* ------------------------------------------------------------------------- *)
(* Words of a slice; the generating function; the lower bound.               *)
(* ------------------------------------------------------------------------- *)

let BEAL_BOSE_SLICE_SUM_VAL = prove
 (`!(m:num) n D w.
        w IN beal_bose_slice_slice m n D
        ==> nsum {i | i < n} (beal_wc_val n w) = D`,
  SIMP_TAC[beal_bose_slice_slice; IN_ELIM_THM; beal_bose_slice_degree]);;

(* Two different words of one slice *)
let BEAL_BOSE_SLICE_DESCENT = prove
 (`!(m:num) n D v w.
        v IN beal_bose_slice_slice m n D /\
        w IN beal_bose_slice_slice m n D /\ ~(v = w)
        ==> ?i. i < n /\ beal_wc_val n v i < beal_wc_val n w i`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ ~c ==> d <=> a /\ b /\ ~d ==> c`] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`; NOT_LT] THEN
  STRIP_TAC THEN MATCH_MP_TAC BEAL_WC_VAL_INJ THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `D:num`; `D:num`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SUBSET; BEAL_BOSE_SLICE_SLICE_SUBSET_WC];
    ASM_MESON_TAC[SUBSET; BEAL_BOSE_SLICE_SLICE_SUBSET_WC];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `b <= a /\ ~(b < a) ==> a:num = b`) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_wc_val n w`; `beal_wc_val n v`; `{i:num | i < n}`]
    NSUM_LT) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; NOT_IMP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_MESON_TAC[];
    MP_TAC(SPECL [`m:num`; `n:num`; `D:num`; `v:idx`]
      BEAL_BOSE_SLICE_SUM_VAL) THEN
    MP_TAC(SPECL [`m:num`; `n:num`; `D:num`; `w:idx`]
      BEAL_BOSE_SLICE_SUM_VAL) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let BEAL_BOSE_SLICE_SLOW = prove
 (`!(m:num) a. (!n. a pow n <= &n * &m + &1) ==> a <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `c = a - &1` THEN
  SUBGOAL_THEN `&0 < c /\ &1 + c = a` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `c pow 2` REAL_ARCH) THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num` o SPEC `&2 * &m`) THEN
  SUBGOAL_THEN `&0 < &k` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < k <=> ~(k = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k * 2` o check (is_forall o concl)) THEN
  REWRITE_TAC[REAL_NOT_LE; GSYM REAL_POW_POW] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(&1 + &k * c) pow 2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN `&k * (&2 * &m) < &k * (&k * c pow 2) /\ &0 < &k * c`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_LMUL; REAL_LT_MUL]; REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPECL [`c:real`; `k:num`] REAL_POW_LBOUND) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_ADD THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_POS]]);;

let BEAL_BOSE_SLICE_EXPANSION = prove
 (`!(m:num) n s d.
        sum {j | j < m} (\j. exp(--(&j * s) / d)) pow n =
        sum {D | D < n * m + 1}
            (\D. &(CARD(beal_bose_slice_slice m n D)) *
                 exp(--(&D * s) / d))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `h = \c:idx. exp(--(&(@a. c = Ixn a) * s) / d)` THEN
  SUBGOAL_THEN `!j. (h:idx->real) (Ixn j) = exp(--(&j * s) / d)`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[TR_BASIC_IDX_INJ] THEN GEN_TAC THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {j | j < m} (\j. exp(--(&j * s) / d)) = sum (ixnums m) h`
  SUBST1_TAC THENL
   [REWRITE_TAC[ixnums] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
    SIMP_TAC[TR_BASIC_IDX_INJ] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (ixnums m) h pow n =
    sum (ixpow (ixnums m) n)
        (\w. product {i | i < n} (\i. h (ixapp {i | i < n} w i)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`{i:num | i < n}`; `\i:num. ixnums m`;
                   `\i:num. (h:idx->real)`]
      RH_PRICE_ARCH_PRODUCT_SUM_IXPI_LEMMA) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; TR_BASIC_FINITE_IXNUMS; GSYM ixpow] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `sum (ixpow (ixnums m) n)
        (\w. exp(--(&(beal_bose_slice_degree n w) * s) / d))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `product {i:num | i < n} (\i. exp((--s / d) * &(beal_wc_val n w i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`m:num`; `n:num`; `w:idx`; `i:num`]
        BEAL_BOSE_SLICE_WORD_COORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
      REAL_ARITH_TAC;
      SIMP_TAC[GSYM REAL_EXP_SUM; FINITE_NUMSEG_LT] THEN AP_TERM_TAC THEN
      REWRITE_TAC[SUM_LMUL; beal_bose_slice_degree] THEN
      SUBGOAL_THEN
       `&(nsum {i | i < n} (beal_wc_val n w)) =
        sum {i:num | i < n} (\i. &(beal_wc_val n w i))`
      SUBST1_TAC THENL
       [SIMP_TAC[REAL_OF_NUM_SUM; FINITE_NUMSEG_LT]; ALL_TAC] THEN
      SPEC_TAC(`sum {i:num | i < n} (\i. &(beal_wc_val n w i))`,`z:real`) THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_bose_slice_degree n`;
    `\w:idx. exp(--(&(beal_bose_slice_degree n w) * s) / d)`;
    `ixpow (ixnums m) n`; `{D:num | D < n * m + 1}`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXNUMS; SUBSET;
             FORALL_IN_IMAGE; IN_ELIM_THM; BEAL_BOSE_SLICE_DEGREE_LT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `D:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM beal_bose_slice_slice] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `sum (beal_bose_slice_slice m n D) (\w:idx. exp(--(&D * s) / d))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[beal_bose_slice_slice; IN_ELIM_THM];
    SIMP_TAC[SUM_CONST; BEAL_BOSE_SLICE_SLICE_FINITE]]);;

(* The slice estimate implies the sharp lower bound *)
let BEAL_BOSE_SLICE_LOWER = prove
 (`!(m:num) d s t.
        &0 < d /\ &0 < s /\ 0 < m /\
        (!n D. ~(beal_bose_slice_slice m n D = {})
               ==> d * log(&(CARD(beal_bose_slice_slice m n D))) <=
                   &n * t + &D * s)
        ==> beal_bose_cost d s - beal_bose_cost d (&m * s) <= t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_BOSE_COST_SUB_NAT; REAL_LT_IMP_LE] THEN
  ABBREV_TAC `S = sum {i | i < m} (\i. exp(--(&i * s) / d))` THEN
  SUBGOAL_THEN `&0 < S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC SUM_POS_LT THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_EXP_POS_LE] THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS] THEN
  SUBGOAL_THEN `S / exp(t / d) <= &1` MP_TAC THENL
   [MATCH_MP_TAC BEAL_BOSE_SLICE_SLOW THEN EXISTS_TAC `m:num` THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[REAL_POW_DIV] THEN
    SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT; REAL_EXP_POS_LT] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[BEAL_BOSE_SLICE_EXPANSION] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum {D:num | D < n * m + 1} (\D. exp(t / d) pow n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `D:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `beal_bose_slice_slice m n D = {}` THENL
       [ASM_REWRITE_TAC[CARD_CLAUSES; REAL_MUL_LZERO] THEN
        SIMP_TAC[REAL_POW_LE; REAL_EXP_POS_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < &(CARD(beal_bose_slice_slice m n D))`
      ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < c <=> ~(c = 0)`] THEN
        ASM_SIMP_TAC[CARD_EQ_0; BEAL_BOSE_SLICE_SLICE_FINITE];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `D:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM REAL_EXP_N] THEN
      SUBGOAL_THEN
       `&(CARD(beal_bose_slice_slice m n D)) =
        exp(log(&(CARD(beal_bose_slice_slice m n D))))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[EXP_LOG]; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC(prove
       (`!d l n t D s. &0 < d /\ d * l <= n * t + D * s
                       ==> l + --(D * s) / d <= n * t / d`,
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         `l + --(D * s) / d = (d * l - D * s) / d /\
          n * t / d = (n * t) / d`
         (CONJUNCTS_THEN SUBST1_TAC)
        THENL [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC)) THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL; REAL_LE_REFL]];
    SIMP_TAC[REAL_LE_LDIV_EQ; REAL_EXP_POS_LT; REAL_MUL_LID] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`S:real`; `exp(t / d)`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[LOG_EXP] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    REAL_ARITH_TAC]);;

type_invention_error := false;;
