(* ========================================================================= *)
(* The cold score extension of a plane price (towards Schanuel).             *)
(* Additive scores (sums of site-local contributions and a constant)         *)
(* with their calculus; the exponential cold price with scores (rate),       *)
(* organized by pure masks with score lower bounds (hits) and their powers   *)
(* (bids), and its natural logarithm (fee); the basic bounds, the power law  *)
(* (TR_PERIOD_RELATIONS_SCORE_RATE_POW), and the coarse sum bounds from      *)
(* word bounds (TR_PERIOD_RELATIONS_SCORE_SUM_WORDS) and from a              *)
(* decomposition (TR_PERIOD_RELATIONS_SCORE_RATE_LE_TICKET).                 *)
(*                                                                           *)
(*   tr_period_relations_score_is_score L s                                  *)
(*       s is an additive score on the layout L                              *)
(*   tr_period_relations_score_total s n                                     *)
(*       the score on the n-th power: the sum of s over the n components     *)
(*   tr_period_relations_score_hit rho L TT s r                              *)
(*       r = rho L (TT M) * exp c for a pure mask M and a c with c <= s x    *)
(*       wherever M x is not zero                                            *)
(*   tr_period_relations_score_bid rho L TT s r                              *)
(*       &0 <= r, and r pow n is a hit of the n-th powers for some n > 0     *)
(*   tr_period_relations_score_rate rho L TT s                               *)
(*       the sup of the bids                                                 *)
(*   tr_period_relations_score_fee rho L TT s                                *)
(*       the logarithm of the rate (0 where the rate is 0)                   *)
(*                                                                           *)
(* Encoding (Tensor/tr_tensor_flat_profile.ml).                              *)
(* - Layouts are (S)layout with formats finite sets of idx; scores are       *)
(*   s:idx->real and tensors are TT:idx->complex, relevant on the format     *)
(*   (that a tensor is zero, or not zero, is said of its values on the       *)
(*   format). A profile is rho with tr_tensor_flat_profile rho; its overhead *)
(*   is tr_tensor_flat_profile_overhead rho, the words are                   *)
(*   tr_tensor_flat_profile_word. A pure mask M (complex coefficients) is    *)
(*   tr_tensor_layout_pure complex_ring L M, and TT times M is the pointwise *)
(*   product. Powers and products of layouts and tensors are                 *)
(*   tr_tensor_layout_pow, tr_tensor_tpow, tr_tensor_layout_pi,              *)
(*   tr_tensor_tpi. A point of the n-th power is a code x, its component i   *)
(*   is ixapp over the set of the i < n; products and sums over an index set *)
(*   are over a finite set J of any type; the words f of                     *)
(*   TR_PERIOD_RELATIONS_SCORE_SUM_WORDS range over                          *)
(*   cartesian_product {j | j < n} (\j. Is). The bits of an index set are    *)
(*   tr_tensor_bits Is; 2 to a real exponent x is &2 rpow x.                 *)
(* - tr_period_relations_score_is_score L s is stated in additive form:      *)
(*   there are a finite site set A, a constant c and site-local functions    *)
(*   g a (a in A) with s x = c + sum over A of g a x on the format.          *)
(* - The rate is the sup of the set of bids. On nonempty formats that set is *)
(*   nonempty (TR_PERIOD_RELATIONS_SCORE_BID_ZERO) and bounded above         *)
(*   (TR_PERIOD_RELATIONS_SCORE_BASIC_BIDS_BOUNDED); the lemmas that need it *)
(*   assume a nonempty format, ~(tr_tensor_layout_fmt L = {}) (the value on  *)
(*   empty formats is unspecified, as the profile on them). The fee is the   *)
(*   natural logarithm of the rate, with the value 0 where the rate is 0     *)
(*   (log 0 is unspecified); the rate is nonnegative on nonempty formats.    *)
(* - An equivalence of formats is a map e with                               *)
(*   BIJ e (tr_tensor_layout_fmt M) (tr_tensor_layout_fmt L) (the inverse of *)
(*   a local e is then local by TR_TENSOR_LAYOUT_LOCAL_SYMM).                *)
(* - The index rearrangement TR_PERIOD_RELATIONS_SCORE_BASIC_HIT_RESHAPE is  *)
(*   an auxiliary lemma.                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 63 of the 90 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_flat_profile.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Additive scores.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_period_relations_score_is_score = new_definition
 `tr_period_relations_score_is_score (L:(S)layout) (s:idx->real) <=>
    ?(A:S->bool) (c:real) (g:S->idx->real).
        FINITE A /\
        (!a. a IN A ==> tr_tensor_layout_at L a (g a)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> s x = c + sum A (\a. g a x))`;;

let tr_period_relations_score_total = new_definition
 `tr_period_relations_score_total (s:idx->real) (n:num) =
    \x:idx. sum {i | i < n} (\i. s (ixapp {i | i < n} x i))`;;

let TR_PERIOD_RELATIONS_SCORE_IS_SCORE_CONST = prove
 (`!(L:(S)layout) c. tr_period_relations_score_is_score L (\x. c)`,
  ASM_SMT_TAC[tr_period_relations_score_is_score; FINITE_EMPTY; SUM_CLAUSES]);;

let TR_PERIOD_RELATIONS_SCORE_IS_SCORE_ZERO = prove
 (`!L:(S)layout. tr_period_relations_score_is_score L (\x. &0)`,
  REWRITE_TAC[TR_PERIOD_RELATIONS_SCORE_IS_SCORE_CONST]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_AT_ADD = prove
 (`!(L:(S)layout) a f g.
        tr_tensor_layout_at L a f /\ tr_tensor_layout_at L a g
        ==> tr_tensor_layout_at L a (\x. f x + g x)`,
  REWRITE_TAC[tr_tensor_layout_at] THEN MESON_TAC[]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_AT_CONST = prove
 (`!(L:(S)layout) a c. tr_tensor_layout_at L a (\x:idx. c:real)`,
  REWRITE_TAC[tr_tensor_layout_at]);;

let TR_PERIOD_RELATIONS_SCORE_IS_SCORE_ADD = prove
 (`!(L:(S)layout) s t.
        tr_period_relations_score_is_score L s /\
        tr_period_relations_score_is_score L t
        ==> tr_period_relations_score_is_score L (\x. s x + t x)`,
  REWRITE_TAC[tr_period_relations_score_is_score] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(A:S->bool) UNION A'`; `c + c':real`;
    `\a:S x:idx. (if a IN A then (g:S->idx->real) a x else &0) +
                 (if a IN A' then (g':S->idx->real) a x else &0)`] THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_BASIC_AT_ADD;
     TR_PERIOD_RELATIONS_SCORE_BASIC_AT_CONST];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SUM_ADD; FINITE_UNION; GSYM SUM_RESTRICT_SET;
      SET_RULE `{a:S | a IN (s:S->bool) UNION t /\ a IN s} = s /\ {a:S | a IN (s:S->bool)
      UNION t /\ a IN t} = t`] THEN
    REAL_ARITH_TAC]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_AT_CMUL = prove
 (`!(L:(S)layout) a f c.
        tr_tensor_layout_at L a f ==> tr_tensor_layout_at L a (\x. c * f x)`,
  REWRITE_TAC[tr_tensor_layout_at] THEN MESON_TAC[]);;

let TR_PERIOD_RELATIONS_SCORE_IS_SCORE_MUL = prove
 (`!(L:(S)layout) s c.
        tr_period_relations_score_is_score L s
        ==> tr_period_relations_score_is_score L (\x. c * s x)`,
  REWRITE_TAC[tr_period_relations_score_is_score] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`A:S->bool`; `c * c':real`; `\a:S x:idx. c * (g:S->idx->real) a x`] THEN
  ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_BASIC_AT_CMUL; SUM_LMUL]);;

let TR_PERIOD_RELATIONS_SCORE_IS_SCORE_FACTOR = prove
 (`!(L:(S)layout) s A.
        tr_period_relations_score_is_score L s /\
        FINITE A /\ tr_tensor_layout_supp L SUBSET A
        ==> ?c (f:S->idx->real).
                (!a. tr_tensor_layout_at L a (f a)) /\
                (!x. x IN tr_tensor_layout_fmt L ==> s x = c + sum A (\a. f a x))`,
  REWRITE_TAC[tr_period_relations_score_is_score] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `tr_tensor_layout_fmt (L:(S)layout) = {}` THENL
   [MAP_EVERY EXISTS_TAC [`&0`; `\a:S y:idx. &0`] THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; TR_PERIOD_RELATIONS_SCORE_BASIC_AT_CONST];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `y0:idx` o GEN_REWRITE_RULE I
    [GSYM MEMBER_NOT_EMPTY]) THEN
  MAP_EVERY EXISTS_TAC
   [`c + sum ((A':S->bool) DIFF A) (\a. (g:S->idx->real) a y0)`;
    `\a:S y:idx. if a IN A' then (g:S->idx->real) a y else &0`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ETA_AX; TR_PERIOD_RELATIONS_SCORE_BASIC_AT_CONST];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `sum (A:S->bool) (\a. if a IN A' then (g:S->idx->real) a y else &0) =
    sum {a | a IN A /\ a IN A'} (\a. g a y)`
  SUBST1_TAC THENL [REWRITE_TAC[SUM_RESTRICT_SET]; ALL_TAC] THEN
  SUBGOAL_THEN `sum (A':S->bool) (\a. (g:S->idx->real) a y) =
                sum {a | a IN A /\ a IN A'} (\a. g a y) +
                sum (A' DIFF A) (\a. g a y)` SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_UNION_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum ((A':S->bool) DIFF A) (\a. (g:S->idx->real) a y) =
                sum (A' DIFF A) (\a. g a y0)` SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; TR_TENSOR_LAYOUT_REL_OF_NOT_MEM; tr_tensor_layout_at];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Rates and fees.                                                           *)
(* ------------------------------------------------------------------------- *)

let tr_period_relations_score_hit = new_definition
 `tr_period_relations_score_hit (rho:(real^2)layout->(idx->complex)->real)
     (L:(real^2)layout) (TT:idx->complex) (s:idx->real) (r:real) <=>
    ?(M:idx->complex) (c:real).
        tr_tensor_layout_pure complex_ring L M /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(M x = Cx(&0)) ==> c <= s x) /\
        r = rho L (\x. TT x * M x) * exp c`;;

let tr_period_relations_score_bid = new_definition
 `tr_period_relations_score_bid (rho:(real^2)layout->(idx->complex)->real)
     (L:(real^2)layout) (TT:idx->complex) (s:idx->real) (r:real) <=>
    &0 <= r /\
    ?n. 0 < n /\
        tr_period_relations_score_hit rho (tr_tensor_layout_pow L n)
          (tr_tensor_tpow complex_ring TT n)
          (tr_period_relations_score_total s n) (r pow n)`;;

let tr_period_relations_score_rate = new_definition
 `tr_period_relations_score_rate (rho:(real^2)layout->(idx->complex)->real)
     (L:(real^2)layout) (TT:idx->complex) (s:idx->real) =
    sup {r | tr_period_relations_score_bid rho L TT s r}`;;

let tr_period_relations_score_fee = new_definition
 `tr_period_relations_score_fee (rho:(real^2)layout->(idx->complex)->real)
     (L:(real^2)layout) (TT:idx->complex) (s:idx->real) =
    if tr_period_relations_score_rate rho L TT s = &0 then &0
    else log(tr_period_relations_score_rate rho L TT s)`;;

(* ------------------------------------------------------------------------- *)
(* Bounds for hits, bids and rates.                                          *)
(* ------------------------------------------------------------------------- *)

let TR_PERIOD_RELATIONS_SCORE_HIT_NONNEG = prove
 (`!rho (L:(real^2)layout) TT s r.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_hit rho L TT s r
        ==> &0 <= r`,
  ASM_SMT_TAC[tr_period_relations_score_hit; REAL_LE_MUL; TR_TENSOR_FLAT_PROFILE_NONNEG;
    REAL_EXP_POS_LE]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_RHO_MUL_LE = prove
 (`!rho (L:(real^2)layout) TT M.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_tensor_layout_pure complex_ring L M
        ==> rho L (\x. TT x * M x) <= rho L TT`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_MONO THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`complex_ring`; `L:(real^2)layout`; `TT:idx->complex`;
                 `M:idx->complex`] TR_TENSOR_LAYOUT_RES_MUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);;

let TR_PERIOD_RELATIONS_SCORE_HIT_BOUND = prove
 (`!rho (L:(real^2)layout) TT s r b.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_hit rho L TT s r /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)) ==> s x <= b)
        ==> r <= rho L TT * exp b`,
  REWRITE_TAC[tr_period_relations_score_hit] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
                     ==> (TT:idx->complex) x * M x = Cx(&0)` THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_CONGR; TR_TENSOR_FLAT_PROFILE_ZERO;
     REAL_LE_MUL; TR_TENSOR_FLAT_PROFILE_NONNEG; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_ENTIRE; DE_MORGAN_THM]) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_NONNEG; REAL_EXP_POS_LE;
    TR_PERIOD_RELATIONS_SCORE_BASIC_RHO_MUL_LE; REAL_EXP_MONO_LE]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_TPOW_NZ = prove
 (`!(L:(real^2)layout) TT n x.
        x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n) /\
        ~(tr_tensor_tpow complex_ring TT n x = Cx(&0))
        ==> !i. i < n
                ==> ixapp {i | i < n} x i IN tr_tensor_layout_fmt L /\
                    ~(TT (ixapp {i | i < n} x i) = Cx(&0))`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_TPOW_APPLY; COMPLEX_RING_PRODUCT;
    FINITE_NUMSEG_LT; CPRODUCT_EQ_0; IN_ELIM_THM; ixpow] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI;
    FINITE_NUMSEG_LT]);;

let TR_PERIOD_RELATIONS_SCORE_BID_BOUND = prove
 (`!rho (L:(real^2)layout) TT s r b.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_bid rho L TT s r /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)) ==> s x <= b)
        ==> r <= rho L TT * exp b`,
  REWRITE_TAC[tr_period_relations_score_bid] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[REAL_LE_MUL; TR_TENSOR_FLAT_PROFILE_NONNEG; REAL_EXP_POS_LE; REAL_POW_MUL;
    ARITH_RULE `0 < n ==> ~(n = 0)`; GSYM TR_TENSOR_FLAT_PROFILE_POW;
    GSYM REAL_EXP_N] THEN
  MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_HIT_BOUND THEN
  EXISTS_TAC `tr_period_relations_score_total s n` THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_POW_FMT_NE] THEN
  X_GEN_TAC `x:idx` THEN STRIP_TAC THEN
  REWRITE_TAC[tr_period_relations_score_total] THEN
  TRANS_TAC REAL_LE_TRANS `sum {i | i < n} (\i:num. b)` THEN ASM_SIMP_TAC[SUM_LE;
    FINITE_NUMSEG_LT; IN_ELIM_THM; SUM_CONST; CARD_NUMSEG_LT; REAL_LE_REFL;
      TR_PERIOD_RELATIONS_SCORE_BASIC_TPOW_NZ]);;

let TR_PERIOD_RELATIONS_SCORE_HIT_PI = prove
 (`!rho (J:I->bool) (D:I->(real^2)layout) U t b.
        tr_tensor_flat_profile rho /\ FINITE J /\
        (!i. i IN J ==> ~(tr_tensor_layout_fmt (D i) = {})) /\
        (!i. i IN J ==> tr_period_relations_score_hit rho (D i) (U i) (t i) (b i))
        ==> tr_period_relations_score_hit rho (tr_tensor_layout_pi J D)
              (tr_tensor_tpi complex_ring J U)
              (\x. sum J (\i. t i (ixapp J x i))) (product J b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_period_relations_score_hit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])))) THEN
  DISCH_THEN(X_CHOOSE_THEN `M:I->idx->complex` (X_CHOOSE_TAC `c:I->real`)) THEN
  EXISTS_TAC `tr_tensor_tpi complex_ring (J:I->bool) M` THEN
  EXISTS_TAC `sum (J:I->bool) c` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_TPI];
    ASM_SMT_TAC[SUM_LE; TR_BASIC_IXAPP_IN_IXPI; TR_TENSOR_LAYOUT_REL_PI;
      TR_TENSOR_TPI_APPLY; COMPLEX_RING_PRODUCT; CPRODUCT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. tr_tensor_tpi complex_ring (J:I->bool) U x *
         tr_tensor_tpi complex_ring J M x) =
    tr_tensor_tpi complex_ring J (\i x. U i x * M i x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; TR_TENSOR_TPI_APPLY; COMPLEX_RING_PRODUCT; CPRODUCT_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_PROD; REAL_EXP_SUM; PRODUCT_MUL; PRODUCT_EQ]);;

let TR_PERIOD_RELATIONS_SCORE_HIT_POW = prove
 (`!rho (L:(real^2)layout) TT s r n.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_hit rho L TT s r
        ==> tr_period_relations_score_hit rho (tr_tensor_layout_pow L n)
              (tr_tensor_tpow complex_ring TT n)
              (tr_period_relations_score_total s n) (r pow n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `{i:num | i < n}`;
                 `\i:num. (L:(real^2)layout)`; `\i:num. (TT:idx->complex)`;
                 `\i:num. (s:idx->real)`; `\i:num. (r:real)`]
    TR_PERIOD_RELATIONS_SCORE_HIT_PI) THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; PRODUCT_CONST; CARD_NUMSEG_LT; tr_tensor_layout_pow;
    tr_tensor_tpow; tr_period_relations_score_total]);;

let TR_PERIOD_RELATIONS_SCORE_HIT_BID = prove
 (`!rho (L:(real^2)layout) TT s r.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_hit rho L TT s r
        ==> tr_period_relations_score_bid rho L TT s r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_period_relations_score_bid] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[TR_PERIOD_RELATIONS_SCORE_HIT_NONNEG]; ALL_TAC] THEN
  EXISTS_TAC `1` THEN ASM_SIMP_TAC[ARITH; TR_PERIOD_RELATIONS_SCORE_HIT_POW]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_BIDS_BOUNDED = prove
 (`!rho (L:(real^2)layout) TT s.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> ?B. !r. tr_period_relations_score_bid rho L TT s r ==> r <= B`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `rho (L:(real^2)layout) (TT:idx->complex) *
              exp(sup (IMAGE (s:idx->real) (tr_tensor_layout_fmt L)))` THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_BID_BOUND THEN
  EXISTS_TAC `s:idx->real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (s:idx->real) (tr_tensor_layout_fmt (L:(real^2)layout))`
    SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; TR_TENSOR_LAYOUT_FINITE; IMAGE_EQ_EMPTY;
               FORALL_IN_IMAGE]);;

let TR_PERIOD_RELATIONS_SCORE_BID_LE = prove
 (`!rho (L:(real^2)layout) TT s r.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_bid rho L TT s r
        ==> r <= tr_period_relations_score_rate rho L TT s`,
  ASM_SMT_TAC[tr_period_relations_score_rate; ELEMENT_LE_SUP;
    TR_PERIOD_RELATIONS_SCORE_BASIC_BIDS_BOUNDED]);;

let TR_PERIOD_RELATIONS_SCORE_HIT_LE = prove
 (`!rho (L:(real^2)layout) TT s r.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_hit rho L TT s r
        ==> r <= tr_period_relations_score_rate rho L TT s`,
  MESON_TAC[TR_PERIOD_RELATIONS_SCORE_HIT_BID; TR_PERIOD_RELATIONS_SCORE_BID_LE]);;

let TR_PERIOD_RELATIONS_SCORE_BID_ZERO = prove
 (`!rho (L:(real^2)layout) TT s.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> tr_period_relations_score_bid rho L TT s (&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_HIT_BID THEN
  ASM_REWRITE_TAC[tr_period_relations_score_hit] THEN
  MAP_EVERY EXISTS_TAC [`\x:idx. Cx(&0)`; `&0`] THEN
  REWRITE_TAC[REAL_EXP_0; REAL_MUL_RID; COMPLEX_MUL_RZERO] THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_ZERO; TR_TENSOR_LAYOUT_PURE_CONST;
    COMPLEX_RING_CLAUSES]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_LE = prove
 (`!rho (L:(real^2)layout) TT s r.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        (!a. tr_period_relations_score_bid rho L TT s a ==> a <= r)
        ==> tr_period_relations_score_rate rho L TT s <= r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_period_relations_score_rate] THEN
  MP_TAC(ISPEC `{r | tr_period_relations_score_bid rho (L:(real^2)layout)
                       (TT:idx->complex) (s:idx->real) r}` SUP) THEN
  ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_BID_ZERO]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_NONNEG = prove
 (`!rho (L:(real^2)layout) TT s.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> &0 <= tr_period_relations_score_rate rho L TT s`,
  MESON_TAC[TR_PERIOD_RELATIONS_SCORE_BID_ZERO; TR_PERIOD_RELATIONS_SCORE_BID_LE]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_LE_OF_BOUND = prove
 (`!rho (L:(real^2)layout) TT s b.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)) ==> s x <= b)
        ==> tr_period_relations_score_rate rho L TT s <= rho L TT * exp b`,
  ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_RATE_LE; TR_PERIOD_RELATIONS_SCORE_BID_BOUND]);;

let TR_PERIOD_RELATIONS_SCORE_MASK_LE_RATE = prove
 (`!rho (L:(real^2)layout) TT s M c.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_tensor_layout_pure complex_ring L M /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(M x = Cx(&0)) ==> c <= s x)
        ==> rho L (\x. TT x * M x) * exp c <=
            tr_period_relations_score_rate rho L TT s`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_HIT_LE;
    tr_period_relations_score_hit]);;

let TR_PERIOD_RELATIONS_SCORE_LE_RATE = prove
 (`!rho (L:(real^2)layout) TT s b.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        (!x. x IN tr_tensor_layout_fmt L ==> b <= s x)
        ==> rho L TT * exp b <= tr_period_relations_score_rate rho L TT s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `L:(real^2)layout`;
                 `TT:idx->complex`; `s:idx->real`; `\x:idx. Cx(&1)`; `b:real`]
    TR_PERIOD_RELATIONS_SCORE_MASK_LE_RATE) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let TR_PERIOD_RELATIONS_SCORE_ENTRY_LE_RATE = prove
 (`!rho (L:(real^2)layout) TT s x.
        tr_tensor_flat_profile rho /\
        x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))
        ==> exp(s x) <= tr_period_relations_score_rate rho L TT s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `L:(real^2)layout`; `L:(real^2)layout`;
                 `\y:idx. y`; `\y:idx. (x:idx)`] TR_TENSOR_LAYOUT_PURE_EQ) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_LOCAL_CONST;
               COMPLEX_RING_CLAUSES] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `L:(real^2)layout`;
                 `TT:idx->complex`; `s:idx->real`;
                 `\y:idx. if y = x then Cx(&1) else Cx(&0)`; `(s:idx->real) x`]
    TR_PERIOD_RELATIONS_SCORE_MASK_LE_RATE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; TR_TENSOR_FLAT_PROFILE_ONE_LE;
    COMPLEX_MUL_RID]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_CONST = prove
 (`!rho (L:(real^2)layout) TT c.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> tr_period_relations_score_rate rho L TT (\x. c) = rho L TT * exp c`,
  ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_RATE_LE_OF_BOUND;
    TR_PERIOD_RELATIONS_SCORE_LE_RATE]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_PLAIN = prove
 (`!rho (L:(real^2)layout) TT.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> tr_period_relations_score_rate rho L TT (\x. &0) = rho L TT`,
  SIMP_TAC[TR_PERIOD_RELATIONS_SCORE_RATE_CONST; REAL_EXP_0; REAL_MUL_RID]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_ZERO = prove
 (`!rho (L:(real^2)layout) s.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> tr_period_relations_score_rate rho L (\x. Cx(&0)) s = &0`,
  ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_RATE_NONNEG;
    TR_PERIOD_RELATIONS_SCORE_RATE_LE_OF_BOUND; TR_TENSOR_FLAT_PROFILE_ZERO]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_POS = prove
 (`!rho (L:(real^2)layout) TT s.
        tr_tensor_flat_profile rho /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> &0 < tr_period_relations_score_rate rho L TT s`,
  ASM_SMT_TAC[REAL_EXP_POS_LT; TR_PERIOD_RELATIONS_SCORE_ENTRY_LE_RATE]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_HIT_CONGR = prove
 (`!rho (L:(real^2)layout) TT TT' s r.
        tr_tensor_flat_profile rho /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x)
        ==> (tr_period_relations_score_hit rho L TT s r <=>
             tr_period_relations_score_hit rho L TT' s r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_period_relations_score_hit] THEN
  SUBGOAL_THEN
   `!M. (rho:(real^2)layout->(idx->complex)->real) L
          (\x. (TT:idx->complex) x * M x) =
        rho L (\x. TT' x * M x)`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_CONGR THEN ASM_SIMP_TAC[]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_RATE_CONGR = prove
 (`!rho (L:(real^2)layout) TT TT' s.
        tr_tensor_flat_profile rho /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x)
        ==> tr_period_relations_score_rate rho L TT s =
            tr_period_relations_score_rate rho L TT' s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_period_relations_score_rate] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; tr_period_relations_score_bid] THEN
  X_GEN_TAC `r:real` THEN
  SUBGOAL_THEN
   `!n. tr_period_relations_score_hit rho
          (tr_tensor_layout_pow (L:(real^2)layout) n)
          (tr_tensor_tpow complex_ring (TT:idx->complex) n)
          (tr_period_relations_score_total s n) (r pow n) <=>
        tr_period_relations_score_hit rho (tr_tensor_layout_pow L n)
          (tr_tensor_tpow complex_ring TT' n)
          (tr_period_relations_score_total s n) (r pow n)`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_BASIC_HIT_CONGR THEN
  ASM_SMT_TAC[TR_TENSOR_TPOW_CONGR_LEMMA]);;

let TR_PERIOD_RELATIONS_SCORE_EXP_FEE = prove
 (`!rho (L:(real^2)layout) TT s.
        tr_tensor_flat_profile rho /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> exp(tr_period_relations_score_fee rho L TT s) =
            tr_period_relations_score_rate rho L TT s`,
  ASM_SMT_TAC[tr_period_relations_score_fee; TR_PERIOD_RELATIONS_SCORE_RATE_POS;
    EXP_LOG]);;

(* ------------------------------------------------------------------------- *)
(* Change of layout along local equivalences; powers.                        *)
(* ------------------------------------------------------------------------- *)

let TR_PERIOD_RELATIONS_SCORE_HIT_EQUIV = prove
 (`!rho (L:(real^2)layout) (M:(real^2)layout) TT U s t r e.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_hit rho L TT s r /\
        BIJ e (tr_tensor_layout_fmt M) (tr_tensor_layout_fmt L) /\
        tr_tensor_layout_local M L e /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y = TT (e y)) /\
        (!y. y IN tr_tensor_layout_fmt M ==> t y = s (e y))
        ==> tr_period_relations_score_hit rho M U t r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_period_relations_score_hit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:idx->complex` (X_CHOOSE_THEN `c:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`\y:idx. (N:idx->complex) ((e:idx->idx) y)`; `c:real`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_PULL];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN];
    ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_EQUIV]]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_BIJ_INVERSES = prove
 (`!(f:A->B) g s t.
        (!x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (!y. y IN t ==> g y IN s /\ f (g y) = y)
        ==> BIJ f s t`,
  REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_EQUIV_INVERSE = prove
 (`!(L:(real^2)layout) (M:(real^2)layout) e.
        BIJ e (tr_tensor_layout_fmt M) (tr_tensor_layout_fmt L) /\
        tr_tensor_layout_local M L e
        ==> ?e'. BIJ e' (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M) /\
                 tr_tensor_layout_local L M e' /\
                 (!y. y IN tr_tensor_layout_fmt L
                      ==> e' y IN tr_tensor_layout_fmt M /\ e (e' y) = y) /\
                 (!x. x IN tr_tensor_layout_fmt M ==> e' (e x) = x)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `BIJ (e:idx->idx) (tr_tensor_layout_fmt (M:(real^2)layout))
                 (tr_tensor_layout_fmt (L:(real^2)layout))` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[BIJ; INJ; SURJ] th)) THEN
  MP_TAC(ISPECL [`e:idx->idx`; `tr_tensor_layout_fmt (M:(real^2)layout)`;
                 `tr_tensor_layout_fmt (L:(real^2)layout)`]
    BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  ANTS_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':idx->idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e':idx->idx` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_BASIC_BIJ_INVERSES THEN
    EXISTS_TAC `e:idx->idx` THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_SYMM]]);;

let TR_PERIOD_RELATIONS_SCORE_HIT_EQUIV_IFF = prove
 (`!rho (L:(real^2)layout) (M:(real^2)layout) TT U s t r e.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        BIJ e (tr_tensor_layout_fmt M) (tr_tensor_layout_fmt L) /\
        tr_tensor_layout_local M L e /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y = TT (e y)) /\
        (!y. y IN tr_tensor_layout_fmt M ==> t y = s (e y))
        ==> (tr_period_relations_score_hit rho M U t r <=>
             tr_period_relations_score_hit rho L TT s r)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_HIT_EQUIV]] THEN
  MP_TAC(SPEC_ALL TR_PERIOD_RELATIONS_SCORE_BASIC_EQUIV_INVERSE) THEN
  ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_HIT_EQUIV]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_NUMSEG_LT_SUC = prove
 (`!n. {j | j < SUC n} = n INSERT {j | j < n}`,
  REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_ITERATE_NUMSEG_ADD = prove
 (`!op. monoidal op
        ==> !(f:num->Z) a b.
              iterate op {k | k < a + b} f =
              op (iterate op {k | k < a} f)
                 (iterate op {i | i < b} (\i. f (a + i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{k | k < a + b} = {k | k < a} UNION IMAGE (\i:num. a + i) {i | i < b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN ASM_CASES_TAC `k:num < a` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_ARITH_TAC;
      EQ_TAC THENL [DISCH_TAC THEN EXISTS_TAC `k - a:num`; STRIP_TAC] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP ITERATE_UNION th) o
      lhand o snd)) THEN
  SIMP_TAC[FINITE_NUMSEG_LT; FINITE_IMAGE] THEN ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[ITERATE_IMAGE; o_DEF]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_ITERATE_BLOCKS = prove
 (`!op. monoidal op
        ==> !(f:num->Z) n m.
              iterate op {k | k < n * m} f =
              iterate op {j | j < m}
                (\j. iterate op {i | i < n} (\i. f (n * j + i)))`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [FIRST_ASSUM(fun th -> SIMP_TAC[MULT_CLAUSES; LT; EMPTY_GSPEC;
                                   MATCH_MP ITERATE_CLAUSES th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `n * SUC m = n * m + n` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
    [MATCH_MP TR_PERIOD_RELATIONS_SCORE_BASIC_ITERATE_NUMSEG_ADD th]) THEN
  REWRITE_TAC[TR_PERIOD_RELATIONS_SCORE_BASIC_NUMSEG_LT_SUC] THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP ITERATE_CLAUSES th;
    FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]) THEN
  ASM_SMT_TAC[monoidal]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_RING_PRODUCT_BLOCKS = prove
 (`!(f:num->complex) n m.
        ring_product complex_ring {k | k < n * m} f =
        ring_product complex_ring {j | j < m}
          (\j. ring_product complex_ring {i | i < n} (\i. f (n * j + i)))`,
  ASM_SIMP_TAC[COMPLEX_RING_PRODUCT; FINITE_NUMSEG_LT; cproduct;
    TR_PERIOD_RELATIONS_SCORE_BASIC_ITERATE_BLOCKS; MONOIDAL_COMPLEX_MUL]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_SUM_BLOCKS = prove
 (`!(f:num->real) n m.
        sum {k | k < n * m} f =
        sum {j | j < m} (\j. sum {i | i < n} (\i. f (n * j + i)))`,
  REWRITE_TAC[sum; MATCH_MP TR_PERIOD_RELATIONS_SCORE_BASIC_ITERATE_BLOCKS
    MONOIDAL_REAL_ADD]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_BLOCK_LT = prove
 (`!n m i j:num. i < n /\ j < m ==> n * j + i < n * m`,
  REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `n * j + n:num` THEN
  ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
  SUBGOAL_THEN `n * j + n = n * (j + 1):num` SUBST1_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_BLOCK_DIVMOD = prove
 (`!n m k:num. k < n * m
           ==> k DIV n < m /\ k MOD n < n /\ n * (k DIV n) + k MOD n = k`,
  ASM_SMT_TAC[RDIV_LT_EQ]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_BLOCK_SPLIT = prove
 (`!n i j:num. i < n ==> (n * j + i) DIV n = j /\ (n * j + i) MOD n = i`,
  ASM_SMT_TAC[DIV_MULT_ADD; DIV_LT]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_RESHAPE_BIJ = prove
 (`!(X:idx->bool) n m.
        BIJ (\x. ixfun {j:num | j < m}
                   (\j. ixfun {i:num | i < n}
                          (\i. ixapp {k:num | k < n * m} x (n * j + i))))
            (ixpow X (n * m)) (ixpow (ixpow X n) m)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_BASIC_BIJ_INVERSES THEN
  EXISTS_TAC
   `\y. ixfun {k:num | k < n * m}
          (\k. ixapp {i:num | i < n} (ixapp {j:num | j < m} y (k DIV n)) (k MOD n))` THEN
  REWRITE_TAC[ixpow] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
        TR_PERIOD_RELATIONS_SCORE_BASIC_BLOCK_LT];
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP TR_BASIC_IXFUN_IXAPP
       (CONJ (SPEC `n * m:num` FINITE_NUMSEG_LT)
             (ASSUME `x IN ixpi {k:num | k < n * m} (\i:num. (X:idx->bool))`)))] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM;
      TR_PERIOD_RELATIONS_SCORE_BASIC_BLOCK_DIVMOD; TR_BASIC_IXAPP_IXFUN];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_BASIC_BLOCK_DIVMOD; TR_BASIC_IXAPP_IN_IXPI;
       FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP TR_BASIC_IXFUN_IXAPP
       (CONJ (SPEC `m:num` FINITE_NUMSEG_LT)
             (ASSUME `y IN ixpi {j:num | j < m}
                        (\i:num. ixpi {i:num | i < n} (\i:num. (X:idx->bool)))`)))] THEN
    SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{j:num | j < m}`;
                   `\j:num. ixpi {i:num | i < n} (\i:num. (X:idx->bool))`;
                   `y:idx`; `j:num`] TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP TR_BASIC_IXFUN_IXAPP
       (CONJ (SPEC `n:num` FINITE_NUMSEG_LT)
             (ASSUME `ixapp {j:num | j < m} y j IN
                      ixpi {i:num | i < n} (\i:num. (X:idx->bool))`)))] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_BASIC_IXAPP_IXFUN;
      TR_PERIOD_RELATIONS_SCORE_BASIC_BLOCK_LT;
      TR_PERIOD_RELATIONS_SCORE_BASIC_BLOCK_SPLIT]]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_RESHAPE_LOCAL = prove
 (`!(L:(S)layout) n m.
        tr_tensor_layout_local (tr_tensor_layout_pow L (n * m))
          (tr_tensor_layout_pow (tr_tensor_layout_pow L n) m)
          (\x. ixfun {j:num | j < m}
                 (\j. ixfun {i:num | i < n}
                        (\i. ixapp {k:num | k < n * m} x (n * j + i))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_local] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[TR_TENSOR_LAYOUT_REL_POW]) THEN
  ASM_SIMP_TAC[tr_tensor_layout_pow; TR_TENSOR_LAYOUT_REL_PI_FUN; FINITE_NUMSEG_LT;
    IN_ELIM_THM; TR_PERIOD_RELATIONS_SCORE_BASIC_BLOCK_LT]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_RESHAPE_TPOW = prove
 (`!(TT:idx->complex) n m y.
        tr_tensor_tpow complex_ring (tr_tensor_tpow complex_ring TT n) m
          (ixfun {j:num | j < m}
             (\j. ixfun {i:num | i < n}
                    (\i. ixapp {k:num | k < n * m} y (n * j + i)))) =
        tr_tensor_tpow complex_ring TT (n * m) y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tpow; tr_tensor_tpi;
              TR_PERIOD_RELATIONS_SCORE_BASIC_RING_PRODUCT_BLOCKS] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; TR_BASIC_IXAPP_IXFUN;
    FINITE_NUMSEG_LT]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_RESHAPE_TOTAL = prove
 (`!(s:idx->real) n m y.
        tr_period_relations_score_total (tr_period_relations_score_total s n) m
          (ixfun {j:num | j < m}
             (\j. ixfun {i:num | i < n}
                    (\i. ixapp {k:num | k < n * m} y (n * j + i)))) =
        tr_period_relations_score_total s (n * m) y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_period_relations_score_total;
              TR_PERIOD_RELATIONS_SCORE_BASIC_SUM_BLOCKS] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; TR_BASIC_IXAPP_IXFUN;
    FINITE_NUMSEG_LT]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_HIT_RESHAPE = prove
 (`!rho (L:(real^2)layout) TT s n m r.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> (tr_period_relations_score_hit rho (tr_tensor_layout_pow L (n * m))
               (tr_tensor_tpow complex_ring TT (n * m))
               (tr_period_relations_score_total s (n * m)) r <=>
             tr_period_relations_score_hit rho
               (tr_tensor_layout_pow (tr_tensor_layout_pow L n) m)
               (tr_tensor_tpow complex_ring (tr_tensor_tpow complex_ring TT n) m)
               (tr_period_relations_score_total
                  (tr_period_relations_score_total s n) m) r)`,
  ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_HIT_EQUIV_IFF; TR_TENSOR_FLAT_PROFILE_POW_FMT_NE;
    TR_PERIOD_RELATIONS_SCORE_BASIC_RESHAPE_LOCAL; TR_TENSOR_LAYOUT_REL_POW;
    TR_PERIOD_RELATIONS_SCORE_BASIC_RESHAPE_BIJ;
    TR_PERIOD_RELATIONS_SCORE_BASIC_RESHAPE_TPOW;
    TR_PERIOD_RELATIONS_SCORE_BASIC_RESHAPE_TOTAL]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_TRANSPOSE_BIJ = prove
 (`!(J:I->bool) (Z:I->idx->bool) N.
        FINITE J
        ==> BIJ (\x. ixfun J (\i. ixfun {k:num | k < N}
                                   (\k. ixapp J (ixapp {k:num | k < N} x k) i)))
                (ixpi {k:num | k < N} (\k. ixpi J Z))
                (ixpi J (\i. ixpi {k:num | k < N} (\k. Z i)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_BASIC_BIJ_INVERSES THEN
  EXISTS_TAC
   `\y. ixfun {k:num | k < N}
          (\k. ixfun (J:I->bool) (\i. ixapp {k:num | k < N} (ixapp J y i) k))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_BASIC_IXAPP_IN_IXPI THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`{k:num | k < N}`; `\k:num. ixpi (J:I->bool) Z`; `x:idx`;
                   `k:num`] TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP TR_BASIC_IXFUN_IXAPP
       (CONJ (SPEC `N:num` FINITE_NUMSEG_LT)
             (ASSUME `x IN ixpi {k:num | k < N} (\k. ixpi (J:I->bool) Z)`)))] THEN
    SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{k:num | k < N}`; `\k:num. ixpi (J:I->bool) Z`; `x:idx`;
                   `k:num`] TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP TR_BASIC_IXFUN_IXAPP
       (CONJ (ASSUME `FINITE (J:I->bool)`)
             (ASSUME `ixapp {k:num | k < N} x k IN ixpi (J:I->bool) Z`)))] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT;
                 IN_ELIM_THM];
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`J:I->bool`; `\i:I. ixpi {k:num | k < N} (\k. (Z:I->idx->bool) i)`;
                   `x:idx`; `i:I`] TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{k:num | k < N}`; `\k:num. (Z:I->idx->bool) i`;
                   `ixapp (J:I->bool) x i`; `k:num`] TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP TR_BASIC_IXFUN_IXAPP
       (CONJ (ASSUME `FINITE (J:I->bool)`)
             (ASSUME `x IN ixpi (J:I->bool)
                        (\i. ixpi {k:num | k < N} (\k. (Z:I->idx->bool) i))`)))] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`J:I->bool`; `\i:I. ixpi {k:num | k < N} (\k. (Z:I->idx->bool) i)`;
                   `x:idx`; `i:I`] TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP TR_BASIC_IXFUN_IXAPP
       (CONJ (SPEC `N:num` FINITE_NUMSEG_LT)
             (ASSUME `ixapp (J:I->bool) x i IN
                      ixpi {k:num | k < N} (\k. (Z:I->idx->bool) i)`)))] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT;
                 IN_ELIM_THM]]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_HIT_RESHAPE_ALT = prove
 (`!rho (L:(real^2)layout) TT s n m r.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> (tr_period_relations_score_hit rho
               (tr_tensor_layout_pow (tr_tensor_layout_pow L n) m)
               (tr_tensor_tpow complex_ring (tr_tensor_tpow complex_ring TT n) m)
               (tr_period_relations_score_total
                  (tr_period_relations_score_total s n) m) r <=>
             tr_period_relations_score_hit rho (tr_tensor_layout_pow L (n * m))
               (tr_tensor_tpow complex_ring TT (n * m))
               (tr_period_relations_score_total s (n * m)) r)`,
  SIMP_TAC[TR_PERIOD_RELATIONS_SCORE_BASIC_HIT_RESHAPE]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_POW = prove
 (`!rho (L:(real^2)layout) TT s n.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> tr_period_relations_score_rate rho (tr_tensor_layout_pow L n)
              (tr_tensor_tpow complex_ring TT n)
              (tr_period_relations_score_total s n) =
            tr_period_relations_score_rate rho L TT s pow n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_SIMP_TAC[real_pow; tr_period_relations_score_total; LT; EMPTY_GSPEC; SUM_CLAUSES;
      TR_PERIOD_RELATIONS_SCORE_RATE_PLAIN; TR_TENSOR_FLAT_PROFILE_POW_FMT_NE;
      TR_TENSOR_FLAT_PROFILE_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(real^2)layout) n) = {})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_POW_FMT_NE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_RATE_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:real` THEN REWRITE_TAC[tr_period_relations_score_bid] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `tr_period_relations_score_bid rho (L:(real^2)layout) TT s (root n b)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_period_relations_score_bid; ROOT_POS_LE; LT_MULT;
        TR_PERIOD_RELATIONS_SCORE_BASIC_HIT_RESHAPE; REAL_POW_POW; REAL_POW_ROOT];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_POW_ROOT; REAL_POW_LE2; ROOT_POS_LE;
      TR_PERIOD_RELATIONS_SCORE_BID_LE];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q = tr_period_relations_score_rate rho
          (tr_tensor_layout_pow (L:(real^2)layout) n)
          (tr_tensor_tpow complex_ring TT n)
          (tr_period_relations_score_total s n)` THEN
  SUBGOAL_THEN
   `tr_period_relations_score_rate rho (L:(real^2)layout) TT s <= root n Q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_RATE_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:real` THEN REWRITE_TAC[tr_period_relations_score_bid] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[REAL_LE_ROOT] THEN EXPAND_TAC "Q" THEN
    MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_BID_LE THEN
    ASM_SMT_TAC[tr_period_relations_score_bid; REAL_POW_LE;
      TR_PERIOD_RELATIONS_SCORE_HIT_POW; TR_TENSOR_FLAT_PROFILE_POW_FMT_NE;
      TR_PERIOD_RELATIONS_SCORE_BASIC_HIT_RESHAPE_ALT; REAL_POW_POW];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_POW_LE2; TR_PERIOD_RELATIONS_SCORE_RATE_NONNEG;
    REAL_POW_ROOT]);;

(* ------------------------------------------------------------------------- *)
(* Coarse sum estimates.                                                     *)
(* ------------------------------------------------------------------------- *)

let TR_PERIOD_RELATIONS_SCORE_BASIC_BITS_CP = prove
 (`!(Is:I->bool) n.
        FINITE Is /\ ~(Is = {})
        ==> FINITE (cartesian_product {j:num | j < n} (\j. Is)) /\
            ~(cartesian_product {j:num | j < n} (\j. Is) = {}) /\
            tr_tensor_bits (cartesian_product {j:num | j < n} (\j. Is)) =
            &n * tr_tensor_bits Is`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < n}`; `\j:num. (Is:I->bool)`]
    TR_BASIC_CARD_CARTESIAN_PRODUCT) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_EMPTY;
    tr_tensor_bits; NPRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; REAL_OF_NUM_POW;
    REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0; LOG_POW; real_div; REAL_MUL_ASSOC]);;

let TR_PERIOD_RELATIONS_SCORE_SUM_WORDS = prove
 (`!rho (L:(real^2)layout) s (Bs:real^2->bool) (Is:I->bool) w r.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        FINITE Bs /\ tr_tensor_layout_supp L SUBSET Bs /\ FINITE Is /\
        &0 <= r /\
        (!n f. f IN cartesian_product {j | j < n} (\j. Is)
               ==> tr_period_relations_score_rate rho (tr_tensor_layout_pow L n)
                     (tr_tensor_flat_profile_word n w f)
                     (tr_period_relations_score_total s n) <= r pow n)
        ==> tr_period_relations_score_rate rho L (\x. vsum Is (\i. w i x)) s <=
            r * &2 rpow (tr_tensor_flat_profile_overhead rho Bs *
                         tr_tensor_bits Is)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "words"))))))) THEN
  ABBREV_TAC
   `K = &2 rpow (tr_tensor_flat_profile_overhead rho Bs *
                 tr_tensor_bits (Is:I->bool))` THEN
  SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC RPOW_POS_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `Is:I->bool = {}` THENL
   [ASM_SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; TR_PERIOD_RELATIONS_SCORE_RATE_ZERO;
      REAL_LE_MUL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_RATE_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:real` THEN REWRITE_TAC[tr_period_relations_score_bid] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[tr_period_relations_score_hit] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:idx->complex` (X_CHOOSE_THEN `c:real`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; GSYM LT_NZ] THEN
  MP_TAC(SPEC_ALL TR_PERIOD_RELATIONS_SCORE_BASIC_BITS_CP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(real^2)layout) n) = {})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_POW_FMT_NE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rho:(real^2)layout->(idx->complex)->real`; `Bs:real^2->bool`;
    `tr_tensor_layout_pow (L:(real^2)layout) n`;
    `cartesian_product {j:num | j < n} (\j. (Is:I->bool))`;
    `\(f:num->I) (x:idx). tr_tensor_flat_profile_word n (w:I->idx->complex) f x *
                          (M:idx->complex) x`] TR_TENSOR_FLAT_PROFILE_SUM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:num->I` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(rho:(real^2)layout->(idx->complex)->real)
        (tr_tensor_layout_pow (L:(real^2)layout) n)
        (\x. tr_tensor_tpow complex_ring
               (\x. vsum (Is:I->bool) (\i. (w:I->idx->complex) i x)) n x *
             (M:idx->complex) x) =
    rho (tr_tensor_layout_pow L n)
        (\x. vsum (cartesian_product {j:num | j < n} (\j. Is))
               (\f. tr_tensor_flat_profile_word n w f x * M x))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_POW_WORDS; VSUM_COMPLEX_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:(real^2)layout->(idx->complex)->real)
        (tr_tensor_layout_pow (L:(real^2)layout) n)
        (\x. tr_tensor_flat_profile_word n (w:I->idx->complex) f0 x *
             (M:idx->complex) x) * exp c <= r pow n`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `tr_period_relations_score_rate rho
        (tr_tensor_layout_pow (L:(real^2)layout) n)
        (tr_tensor_flat_profile_word n (w:I->idx->complex) f0)
        (tr_period_relations_score_total s n)` THEN
    ASM_SIMP_TAC[TR_PERIOD_RELATIONS_SCORE_MASK_LE_RATE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_MUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `((rho:(real^2)layout->(idx->complex)->real)
        (tr_tensor_layout_pow (L:(real^2)layout) n)
        (\x. tr_tensor_flat_profile_word n (w:I->idx->complex) f0 x *
             (M:idx->complex) x) * exp c) * K pow n` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_POW_LE; REAL_LT_IMP_LE]] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(a * e) * k = (a * k) * e`] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; RPOW_POW; RPOW_RPOW]);;

let TR_PERIOD_RELATIONS_SCORE_BASIC_WORD_NZ = prove
 (`!n (w:I->idx->complex) f x j.
        ~(tr_tensor_flat_profile_word n w f x = Cx(&0)) /\ j < n
        ==> ~(w (f j) (ixapp {j:num | j < n} x j) = Cx(&0))`,
  SIMP_TAC[tr_tensor_flat_profile_word; tr_tensor_tpi; COMPLEX_RING_PRODUCT;
    FINITE_NUMSEG_LT; CPRODUCT_EQ_0; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_LE_TICKET = prove
 (`!rho (L:(real^2)layout) TT s (Bs:real^2->bool) (Is:I->bool) w r.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        FINITE Bs /\ tr_tensor_layout_supp L SUBSET Bs /\ FINITE Is /\
        &0 <= r /\
        (!x. x IN tr_tensor_layout_fmt L ==> vsum Is (\i. w i x) = TT x) /\
        (!i. i IN Is
             ==> ?c. (!x. x IN tr_tensor_layout_fmt L /\ ~(w i x = Cx(&0))
                          ==> s x <= c) /\
                     rho L (w i) * exp c <= r)
        ==> tr_period_relations_score_rate rho L TT s <=
            r * &2 rpow (tr_tensor_flat_profile_overhead rho Bs *
                         tr_tensor_bits Is)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:I->real`) THEN
  SUBGOAL_THEN
   `tr_period_relations_score_rate rho (L:(real^2)layout) TT s =
    tr_period_relations_score_rate rho L
      (\x. vsum (Is:I->bool) (\i. (w:I->idx->complex) i x)) s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_BASIC_RATE_CONGR THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_SUM_WORDS THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. j < n ==> (f:num->I) j IN Is` ASSUME_TAC THENL
   [UNDISCH_TAC `f IN cartesian_product {j:num | j < n} (\j. (Is:I->bool))` THEN
    SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(rho:(real^2)layout->(idx->complex)->real)
      (tr_tensor_layout_pow (L:(real^2)layout) n)
      (tr_tensor_flat_profile_word n (w:I->idx->complex) f) *
    exp (sum {j:num | j < n} (\j. (c:I->real) (f j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_RATE_LE_OF_BOUND THEN
    ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_POW_FMT_NE; tr_period_relations_score_total;
      SUM_LE; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_TENSOR_LAYOUT_REL_POW; ixpow;
      TR_BASIC_IXAPP_IN_IXPI; TR_PERIOD_RELATIONS_SCORE_BASIC_WORD_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_flat_profile_word; tr_tensor_layout_pow;
    TR_TENSOR_FLAT_PROFILE_PROD; FINITE_NUMSEG_LT; REAL_EXP_SUM; GSYM PRODUCT_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `product {j:num | j < n} (\j. r)` THEN
  ASM_SIMP_TAC[PRODUCT_LE; FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_LE_MUL; REAL_EXP_POS_LE;
    TR_TENSOR_FLAT_PROFILE_NONNEG; PRODUCT_CONST; CARD_NUMSEG_LT; REAL_LE_REFL]);;
