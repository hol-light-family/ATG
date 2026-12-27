(* ========================================================================= *)
(* The sector formula and price comparison. A word of length n in the        *)
(* format of a layout has at each site of the support the multiset of its    *)
(* local legs (its local type); the marginal types form the sector of the    *)
(* word. Sectors are site-local, give pure masks, and additive scores are    *)
(* constant on sectors; the cold price with scores (rate, fee) is computed   *)
(* exactly by the sector formula; conic convexity of a profile and its       *)
(* consequences: joint convexity of fees in positions and scores, and        *)
(* homogeneity of fees and logarithms.                                       *)
(*                                                                           *)
(*   tr_period_relations_score_keys L          the keys of L                 *)
(*   tr_period_relations_score_sector L n      the sectors of the words of   *)
(*                                             length n                      *)
(*   tr_period_relations_score_sect L n x      the sector of the word x      *)
(*   tr_period_relations_score_mask k L n q    the mask of the sector q      *)
(*   tr_period_relations_score_sample L n q    a word with the sector q      *)
(*   tr_period_relations_score_piece k L n q TT                              *)
(*                                             tr_tensor_tpow k TT n times   *)
(*                                             the mask of q                 *)
(*   tr_period_relations_score_conic rho       conic convexity of rho        *)
(*                                                                           *)
(* Encoding (Tensor/tr_period_relations_score_basic.ml,                      *)
(* Tensor/tr_tensor_flat_profile.ml, Tensor/tr_tensor_price_sums.ml).        *)
(* - The keys (pairs of a support site and a leg at it) are the set of       *)
(*   pairs (a,z) with a IN tr_tensor_layout_supp L and                       *)
(*   z IN tr_tensor_layout_leg L a (legs are sets of representatives,        *)
(*   Tensor/tr_tensor_layout_basic.ml). The sectors are the format           *)
(*   ixpi (tr_period_relations_score_keys L) (\k. ixnums (n + 1)), the       *)
(*   alphabet of the shared layout over the keys (sites FST k), and the      *)
(*   sector of x is the code                                                 *)
(*   ixfun (tr_period_relations_score_keys L) (\k. Ixn c), c the word type   *)
(*   count of the leg SND k at the site FST k. The word type is              *)
(*   tr_tensor_word_type n; words of length n are codes in                   *)
(*   ixpow (tr_tensor_layout_fmt L) n, read by ixapp over the numbers        *)
(*   below n.                                                                *)
(* - Masks and pieces are over a ring k:A ring (coefficients complex_ring    *)
(*   in the sector formula).                                                 *)
(* - tr_period_relations_score_sample L n q is a word in the format whose    *)
(*   sector is q whenever q is attained (for a nonempty format).             *)
(* - Profiles are rho with tr_tensor_flat_profile rho; the logarithm of a    *)
(*   profile is tr_tensor_flat_profile_log. The logarithm of a value of rho  *)
(*   (nonnegative on nonempty formats) is log, with the value 0 at 0         *)
(*   explicit where a zero can occur, as in the fee of                       *)
(*   Tensor/tr_period_relations_score_basic.ml.                              *)
(* - TR_PERIOD_RELATIONS_SCORE_RATE_LE_OF_TICKETS: the tickets are indexed   *)
(*   by a finite set J of idx; the bound for tr_tensor_bits J is the bits    *)
(*   of the set of functions a:B->num with a i <= n on Is and a i = 0 off    *)
(*   Is.                                                                     *)
(* - tr_period_relations_score_conic quantifies over layouts with sites in   *)
(*   real^2 ((real^2)layout, positioned by maps real^2 -> real^2). This is   *)
(*   no restriction: a layout on any type of sites has finite support,       *)
(*   which embeds into real^2, and tr_tensor_layout_map L p depends only on  *)
(*   p on the support. The combination of the positions is                   *)
(*   a % p i + b % q i.                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 42 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_period_relations_score_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Keys, sectors and the sector of a word.                                   *)
(* ------------------------------------------------------------------------- *)

let tr_period_relations_score_keys = new_definition
 `tr_period_relations_score_keys (L:(S)layout) =
    {(a,z) | a,z | a IN tr_tensor_layout_supp L /\ z IN tr_tensor_layout_leg L a}`;;

let TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE = prove
 (`!L:(S)layout. FINITE (tr_period_relations_score_keys L)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `tr_tensor_layout_supp (L:(S)layout) CROSS tr_tensor_layout_fmt L` THEN
  REWRITE_TAC[FINITE_CROSS_EQ; TR_TENSOR_LAYOUT_FINITE_SUPP; TR_TENSOR_LAYOUT_FINITE;
    tr_period_relations_score_keys; SUBSET; IN_ELIM_THM] THEN
  ASM_SMT_TAC[IN_CROSS; TR_TENSOR_LAYOUT_LEG_SUBSET]);;

let tr_period_relations_score_sector = new_definition
 `tr_period_relations_score_sector (L:(S)layout) n =
    ixpi (tr_period_relations_score_keys L) (\k. ixnums (n + 1))`;;

let tr_period_relations_score_sect = new_definition
 `tr_period_relations_score_sect (L:(S)layout) n (x:idx) =
    ixfun (tr_period_relations_score_keys L)
          (\k. Ixn (tr_tensor_word_type n
                      (\i. tr_tensor_layout_coord L (FST k) (ixapp {i | i < n} x i))
                      (SND k)))`;;

let TR_PERIOD_RELATIONS_SCORE_SECT_IN = prove
 (`!(L:(S)layout) n x.
        tr_period_relations_score_sect L n x IN tr_period_relations_score_sector L n`,
  ASM_SMT_TAC[tr_period_relations_score_sect; tr_period_relations_score_sector;
    TR_BASIC_IXFUN_IN_IXPI; TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE; TR_BASIC_IN_IXNUMS;
    TR_TENSOR_WORD_TYPE_LE]);;

let TR_PERIOD_RELATIONS_SCORE_SECT_AT = prove
 (`!(L:(S)layout) n k.
        k IN tr_period_relations_score_keys L
        ==> tr_tensor_layout_at (tr_tensor_layout_pow L n) (FST k)
              (\x. ixapp (tr_period_relations_score_keys L)
                         (tr_period_relations_score_sect L n x) k)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[tr_tensor_layout_at; tr_period_relations_score_sect; TR_BASIC_IXAPP_IXFUN;
    TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE; ASSUME `(k:S#idx) IN tr_period_relations_score_keys L`;
    TR_TENSOR_LAYOUT_REL_POW] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN REWRITE_TAC[tr_tensor_word_type; FUN_EQ_THM] THEN X_GEN_TAC `z:idx` THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_IN;
    TR_TENSOR_LAYOUT_COORD_EQ_IFF]);;

let TR_PERIOD_RELATIONS_SCORE_SECT_LOCAL = prove
 (`!(L:(S)layout) n.
        tr_tensor_layout_local (tr_tensor_layout_pow L n)
          (tr_tensor_layout_shared (tr_period_relations_score_keys L) FST (ixnums (n + 1)))
          (tr_period_relations_score_sect L n)`,
  REPEAT GEN_TAC THEN SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_SHARED;
    TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE; TR_BASIC_FINITE_IXNUMS] THEN
  ASM_SMT_TAC[tr_period_relations_score_sector; TR_PERIOD_RELATIONS_SCORE_SECT_IN;
    TR_PERIOD_RELATIONS_SCORE_SECT_AT; tr_tensor_layout_at]);;

let TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS = prove
 (`!(L:(S)layout) n x.
        x IN ixpow (tr_tensor_layout_fmt L) n
        ==> !d. d < n ==> ixapp {i | i < n} x d IN tr_tensor_layout_fmt L`,
  REWRITE_TAC[ixpow] THEN ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT]);;

let TR_PERIOD_RELATIONS_SCORE_SECTORS_SUM_PERM = prove
 (`!(L:(S)layout) a (g:idx->real) n x y.
        tr_tensor_layout_at L a g /\
        x IN ixpow (tr_tensor_layout_fmt L) n /\ y IN ixpow (tr_tensor_layout_fmt L) n /\
        tr_tensor_word_type n (\i. tr_tensor_layout_coord L a (ixapp {i | i < n} x i)) =
        tr_tensor_word_type n (\i. tr_tensor_layout_coord L a (ixapp {i | i < n} y i))
        ==> sum {i | i < n} (\i. g (ixapp {i | i < n} x i)) =
            sum {i | i < n} (\i. g (ixapp {i | i < n} y i))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_PERM_OF_WORD_TYPE_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS) THEN
  MP_TAC(ISPECL [`L:(S)layout`; `n:num`; `y:idx`] TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `BIJ (e:num->num) {j | (j:num) < n} {j | j < n}` THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `sum {i | (i:num) < n} (\j. (g:idx->real) (ixapp {i | i < n} y (e j)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; TR_TENSOR_LAYOUT_AT_LIFT_COORD];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_BIJECTION; o_DEF]);;

let TR_PERIOD_RELATIONS_SCORE_IS_SCORE_TOTAL_EQ = prove
 (`!(L:(S)layout) s n x y.
        tr_period_relations_score_is_score L s /\
        x IN ixpow (tr_tensor_layout_fmt L) n /\ y IN ixpow (tr_tensor_layout_fmt L) n /\
        tr_period_relations_score_sect L n x = tr_period_relations_score_sect L n y
        ==> tr_period_relations_score_total s n x = tr_period_relations_score_total s n y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:(S)layout`; `s:idx->real`; `tr_tensor_layout_supp (L:(S)layout)`]
    TR_PERIOD_RELATIONS_SCORE_IS_SCORE_FACTOR) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP; SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `f:S->idx->real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!z. z IN ixpow (tr_tensor_layout_fmt (L:(S)layout)) n
        ==> tr_period_relations_score_total s n z =
            &n * c + sum (tr_tensor_layout_supp L)
                       (\a. sum {i | (i:num) < n} (\i. (f:S->idx->real) a (ixapp {i | i < n} z i)))`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[tr_period_relations_score_total] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS) THEN
    TRANS_TAC EQ_TRANS
     `sum {i | (i:num) < n} (\i. c + sum (tr_tensor_layout_supp (L:(S)layout))
                                       (\a. (f:S->idx->real) a (ixapp {i | i < n} z i)))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`\(i:num) (a:S). (f:S->idx->real) a (ixapp {i | (i:num) < n} z i)`;
                   `{i | (i:num) < n}`; `tr_tensor_layout_supp (L:(S)layout)`] SUM_SWAP) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; TR_TENSOR_LAYOUT_FINITE_SUPP];
    ALL_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a:S` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_SECTORS_SUM_PERM THEN
  MAP_EVERY EXISTS_TAC [`L:(S)layout`; `a:S`] THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `z:idx` THEN
  ASM_CASES_TAC `(z:idx) IN tr_tensor_layout_leg (L:(S)layout) a` THENL
   [UNDISCH_TAC `tr_period_relations_score_sect (L:(S)layout) n x =
                 tr_period_relations_score_sect L n y` THEN
    SIMP_TAC[tr_period_relations_score_sect; TR_BASIC_IXFUN_EQ;
      TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE] THEN
    DISCH_THEN(MP_TAC o SPEC `(a:S,z:idx)`) THEN
    REWRITE_TAC[tr_period_relations_score_keys; IN_ELIM_THM; TR_BASIC_IDX_INJ] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS) THEN
  MP_TAC(ISPECL [`L:(S)layout`; `n:num`; `y:idx`] TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_word_type] THEN
  SUBGOAL_THEN `!w. w IN ixpow (tr_tensor_layout_fmt (L:(S)layout)) n
                    ==> {j | j < n /\ tr_tensor_layout_coord L a (ixapp {i | i < n} w j) = z} = {}`
    (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_COORD_IN_LEG;
    TR_PERIOD_RELATIONS_SCORE_SECTORS_COMPONENTS]);;

(* ------------------------------------------------------------------------- *)
(* Masks, samples and pieces.                                                *)
(* ------------------------------------------------------------------------- *)

let tr_period_relations_score_mask = new_definition
 `tr_period_relations_score_mask (k:A ring) (L:(S)layout) n q =
    \x. if tr_period_relations_score_sect L n x = q then ring_1 k else ring_0 k`;;

let TR_PERIOD_RELATIONS_SCORE_MASK_PURE = prove
 (`!(k:A ring) (L:(S)layout) n q.
        q IN tr_period_relations_score_sector L n
        ==> tr_tensor_layout_pure k (tr_tensor_layout_pow L n)
              (tr_period_relations_score_mask k L n q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_period_relations_score_mask] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_pow (L:(S)layout) n`;
                 `tr_tensor_layout_shared (tr_period_relations_score_keys (L:(S)layout)) FST
                    (ixnums (n + 1))`;
                 `tr_period_relations_score_sect (L:(S)layout) n`; `\x:idx. (q:idx)`]
    TR_TENSOR_LAYOUT_PURE_EQ) THEN
  REWRITE_TAC[TR_PERIOD_RELATIONS_SCORE_SECT_LOCAL] THEN ANTS_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_CONST THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_SHARED; TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE;
      TR_BASIC_FINITE_IXNUMS; tr_period_relations_score_sector];
    REWRITE_TAC[]]);;

let tr_period_relations_score_sample = new_definition
 `tr_period_relations_score_sample (L:(S)layout) n q =
    @x. x IN ixpow (tr_tensor_layout_fmt L) n /\
        ((?y. y IN ixpow (tr_tensor_layout_fmt L) n /\
              tr_period_relations_score_sect L n y = q)
         ==> tr_period_relations_score_sect L n x = q)`;;

let TR_PERIOD_RELATIONS_SCORE_TOTAL_MASK = prove
 (`!(k:A ring) (L:(S)layout) s n q x.
        ~(tr_tensor_layout_fmt L = {}) /\ tr_period_relations_score_is_score L s /\
        x IN ixpow (tr_tensor_layout_fmt L) n /\
        ~(tr_period_relations_score_mask k L n q x = ring_0 k)
        ==> tr_period_relations_score_total s n x =
            tr_period_relations_score_total s n (tr_period_relations_score_sample L n q)`,
  ASM_SMT_TAC[tr_period_relations_score_mask; tr_period_relations_score_sample;
    TR_PERIOD_RELATIONS_SCORE_IS_SCORE_TOTAL_EQ]);;

let TR_PERIOD_RELATIONS_SCORE_SUM_MASK = prove
 (`!(k:A ring) (L:(S)layout) n U x.
        x IN ixpow (tr_tensor_layout_fmt L) n /\ U x IN ring_carrier k
        ==> ring_sum k (tr_period_relations_score_sector L n)
              (\q. ring_mul k (U x) (tr_period_relations_score_mask k L n q x)) = U x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_period_relations_score_mask] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (tr_period_relations_score_sector (L:(S)layout) n)
      (\q. if q = tr_period_relations_score_sect L n x then (U:idx->A) x else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO];
    ASM_REWRITE_TAC[RING_SUM_DELTA; TR_PERIOD_RELATIONS_SCORE_SECT_IN]]);;

let tr_period_relations_score_piece = new_definition
 `tr_period_relations_score_piece (k:A ring) (L:(S)layout) n q (TT:idx->A) =
    \x. ring_mul k (tr_tensor_tpow k TT n x) (tr_period_relations_score_mask k L n q x)`;;

let TR_PERIOD_RELATIONS_SCORE_SUM_PIECE = prove
 (`!(k:A ring) (L:(S)layout) TT n x.
        (!y. y IN tr_tensor_layout_fmt L ==> TT y IN ring_carrier k) /\
        x IN ixpow (tr_tensor_layout_fmt L) n
        ==> ring_sum k (tr_period_relations_score_sector L n)
              (\q. tr_period_relations_score_piece k L n q TT x) =
            tr_tensor_tpow k TT n x`,
  ASM_SIMP_TAC[tr_period_relations_score_piece; TR_PERIOD_RELATIONS_SCORE_SUM_MASK;
    TR_TENSOR_TPOW_APPLY; RING_PRODUCT]);;

let TR_PERIOD_RELATIONS_SCORE_TOTAL_PIECE = prove
 (`!(k:A ring) (L:(S)layout) s n q TT x.
        ~(tr_tensor_layout_fmt L = {}) /\ tr_period_relations_score_is_score L s /\
        x IN ixpow (tr_tensor_layout_fmt L) n /\
        ~(tr_period_relations_score_piece k L n q TT x = ring_0 k)
        ==> tr_period_relations_score_total s n x =
            tr_period_relations_score_total s n (tr_period_relations_score_sample L n q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_TOTAL_MASK THEN
  EXISTS_TAC `k:A ring` THEN ASM_SMT_TAC[tr_period_relations_score_piece; RING_MUL_RZERO;
    TR_TENSOR_TPOW_APPLY; RING_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* The sector formula.                                                       *)
(* ------------------------------------------------------------------------- *)

let TR_PERIOD_RELATIONS_SCORE_PIECE_LE_MAP = prove
 (`!rho (L:(S)layout) s (f:S->real^2) n q TT.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_is_score L s /\
        q IN tr_period_relations_score_sector L n
        ==> rho (tr_tensor_layout_pow (tr_tensor_layout_map L f) n)
                (tr_period_relations_score_piece complex_ring L n q TT) *
            exp (tr_period_relations_score_total s n (tr_period_relations_score_sample L n q))
            <= tr_period_relations_score_rate rho (tr_tensor_layout_map L f) TT s pow n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_PERIOD_RELATIONS_SCORE_RATE_POW; TR_TENSOR_LAYOUT_REL_MAP] THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`;
                 `tr_tensor_layout_pow (tr_tensor_layout_map (L:(S)layout) (f:S->real^2)) n`;
                 `tr_tensor_tpow complex_ring (TT:idx->complex) n`;
                 `tr_period_relations_score_total s n`;
                 `tr_period_relations_score_mask complex_ring (L:(S)layout) n q`;
                 `tr_period_relations_score_total s n (tr_period_relations_score_sample (L:(S)layout) n q)`]
    TR_PERIOD_RELATIONS_SCORE_MASK_LE_RATE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_POW_FMT_NE; TR_TENSOR_LAYOUT_REL_MAP;
     TR_TENSOR_LAYOUT_MAP_POW; TR_TENSOR_LAYOUT_PURE_MAP; TR_PERIOD_RELATIONS_SCORE_MASK_PURE;
     TR_TENSOR_LAYOUT_REL_POW; TR_PERIOD_RELATIONS_SCORE_TOTAL_MASK;
     COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_period_relations_score_piece; COMPLEX_RING_CLAUSES]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_LE_OF_TICKETS = prove
 (`!rho (A:(real^2)layout) TT s b (Is:B->bool).
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt A = {}) /\ &0 <= b /\
        FINITE Is /\
        (!n. 0 < n
             ==> ?(J:idx->bool) w.
                    FINITE J /\
                    tr_tensor_bits J <=
                    tr_tensor_bits {a:B->num | !i. if i IN Is then a i <= n else a i = 0} /\
                    (!x. x IN ixpow (tr_tensor_layout_fmt A) n
                         ==> vsum J (\i. w i x) = tr_tensor_tpow complex_ring TT n x) /\
                    !i. i IN J
                        ==> ?c. (!x. x IN ixpow (tr_tensor_layout_fmt A) n /\
                                     ~(w i x = Cx(&0))
                                     ==> tr_period_relations_score_total s n x <= c) /\
                                rho (tr_tensor_layout_pow A n) (w i) * exp c <= b pow n)
        ==> tr_period_relations_score_rate rho A TT s <= b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_LE_OF_SLOW THEN EXISTS_TAC `Is:B->bool` THEN
  EXISTS_TAC `tr_tensor_flat_profile_overhead rho
                (tr_tensor_layout_supp (A:(real^2)layout))` THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_OVERHEAD_NN; TR_TENSOR_LAYOUT_FINITE_SUPP] THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `&1 <= &2 rpow (tr_tensor_flat_profile_overhead rho
                  (tr_tensor_layout_supp (A:(real^2)layout)) *
                  tr_tensor_bits {a:B->num | !i. if i IN Is then a i <= n else a i = 0})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RPOW_MONO_LE; RPOW_0; REAL_LE_MUL; TR_TENSOR_FLAT_PROFILE_OVERHEAD_NN;
     TR_TENSOR_LAYOUT_FINITE_SUPP; TR_TENSOR_BITS_NONNEG];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_SMT_TAC[real_pow];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[LT_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `w:idx->idx->complex` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[GSYM TR_PERIOD_RELATIONS_SCORE_RATE_POW] THEN
  TRANS_TAC REAL_LE_TRANS `b pow n * &2 rpow (tr_tensor_flat_profile_overhead rho
    (tr_tensor_layout_supp (A:(real^2)layout)) * tr_tensor_bits (J:idx->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_RATE_LE_TICKET THEN
    ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_POW_FMT_NE; TR_TENSOR_LAYOUT_FINITE_SUPP;
      TR_TENSOR_LAYOUT_SUPP_POW; REAL_POW_LE; TR_TENSOR_LAYOUT_REL_POW];
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE; RPOW_MONO_LE; TR_TENSOR_FLAT_PROFILE_OVERHEAD_NN;
      TR_TENSOR_LAYOUT_FINITE_SUPP]]);;

let TR_PERIOD_RELATIONS_SCORE_SECTORS_BITS_SECTOR = prove
 (`!(L:(S)layout) n.
        FINITE (tr_period_relations_score_sector L n) /\
        ~(tr_period_relations_score_sector L n = {}) /\
        tr_tensor_bits (tr_period_relations_score_sector L n) <=
        tr_tensor_bits {a:S#idx->num | !i. if i IN tr_period_relations_score_keys L
                                          then a i <= n else a i = 0}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_period_relations_score_sector] THEN
  MP_TAC(ISPECL [`tr_period_relations_score_keys (L:(S)layout)`; `n:num`]
    TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
  REWRITE_TAC[TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE; HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixpi (tr_period_relations_score_keys (L:(S)layout)) (\k. ixnums (n + 1))) /\
                ~(ixpi (tr_period_relations_score_keys L) (\k. ixnums (n + 1)) = {})`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(ixnums (n + 1) = {})` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; TR_BASIC_IN_IXNUMS] THEN
      EXISTS_TAC `Ixn 0` THEN EXISTS_TAC `0` THEN REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE; TR_BASIC_FINITE_IXNUMS;
                 TR_BASIC_IXPI_EQ_EMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_BITS_LE_IFF; TR_TENSOR_RPOW_BITS; REAL_OF_NUM_LE; TR_BASIC_CARD_IXPI;
    TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE; TR_BASIC_FINITE_IXNUMS; NPRODUCT_CONST;
    TR_BASIC_CARD_IXNUMS; LE_REFL]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_LE_OF_SECTOR = prove
 (`!rho (L:(S)layout) (A:(real^2)layout) TT s b.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt A = {}) /\
        tr_tensor_layout_fmt L = tr_tensor_layout_fmt A /\
        tr_period_relations_score_is_score L s /\ &0 <= b /\
        (!n q. 0 < n /\ q IN tr_period_relations_score_sector L n
               ==> rho (tr_tensor_layout_pow A n)
                       (tr_period_relations_score_piece complex_ring L n q TT) *
                   exp (tr_period_relations_score_total s n
                          (tr_period_relations_score_sample L n q)) <= b pow n)
        ==> tr_period_relations_score_rate rho A TT s <= b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:S#idx`,`:B`] TR_PERIOD_RELATIONS_SCORE_RATE_LE_OF_TICKETS) THEN
  EXISTS_TAC `tr_period_relations_score_keys (L:(S)layout)` THEN
  ASM_REWRITE_TAC[TR_PERIOD_RELATIONS_SCORE_KEYS_FINITE] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`tr_period_relations_score_sector (L:(S)layout) n`;
                        `\q. tr_period_relations_score_piece complex_ring (L:(S)layout) n q TT`] THEN
  REWRITE_TAC[TR_PERIOD_RELATIONS_SCORE_SECTORS_BITS_SECTOR] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM COMPLEX_RING_SUM; TR_PERIOD_RELATIONS_SCORE_SECTORS_BITS_SECTOR;
      TR_PERIOD_RELATIONS_SCORE_SUM_PIECE; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_TOTAL_PIECE; COMPLEX_RING_CLAUSES]);;

let TR_PERIOD_RELATIONS_SCORE_RATE_LE_IFF_SECTOR_MAP = prove
 (`!rho (L:(S)layout) s b (f:S->real^2) TT.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_is_score L s /\ &0 <= b
        ==> (tr_period_relations_score_rate rho (tr_tensor_layout_map L f) TT s <= b <=>
             !n q. 0 < n /\ q IN tr_period_relations_score_sector L n
                   ==> rho (tr_tensor_layout_pow (tr_tensor_layout_map L f) n)
                           (tr_period_relations_score_piece complex_ring L n q TT) *
                       exp (tr_period_relations_score_total s n
                              (tr_period_relations_score_sample L n q)) <= b pow n)`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[REAL_LE_TRANS; TR_PERIOD_RELATIONS_SCORE_PIECE_LE_MAP;
    REAL_POW_LE2; TR_PERIOD_RELATIONS_SCORE_RATE_NONNEG; TR_TENSOR_LAYOUT_REL_MAP;
    TR_PERIOD_RELATIONS_SCORE_RATE_LE_OF_SECTOR]);;

let TR_PERIOD_RELATIONS_SCORE_SECTORS_POINTWISE = prove
 (`!rho (M:(real^2)layout) P t b n.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt M = {})
        ==> (rho M P * exp t <= exp b pow n <=>
             (?x. x IN tr_tensor_layout_fmt M /\ ~(P x = Cx(&0)))
             ==> log (rho M P) + t <= &n * b)`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_ONE_LE; REAL_EXP_N; REAL_LT_MUL; REAL_EXP_POS_LT; LOG_MONO_LE;
    LOG_EXP; LOG_MUL; TR_TENSOR_FLAT_PROFILE_CONGR; TR_TENSOR_FLAT_PROFILE_ZERO]);;

let TR_PERIOD_RELATIONS_SCORE_FEE_LE_IFF_SECTOR_MAP = prove
 (`!rho (L:(S)layout) s b (f:S->real^2) TT.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_is_score L s /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> (tr_period_relations_score_fee rho (tr_tensor_layout_map L f) TT s <= b <=>
             !n q. 0 < n /\ q IN tr_period_relations_score_sector L n /\
                   (?x. x IN ixpow (tr_tensor_layout_fmt L) n /\
                        ~(tr_period_relations_score_piece complex_ring L n q TT x = Cx(&0)))
                   ==> log (rho (tr_tensor_layout_pow (tr_tensor_layout_map L f) n)
                                (tr_period_relations_score_piece complex_ring L n q TT)) +
                       tr_period_relations_score_total s n
                         (tr_period_relations_score_sample L n q) <= &n * b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_period_relations_score_fee rho (tr_tensor_layout_map (L:(S)layout) (f:S->real^2)) TT s <= b <=>
    tr_period_relations_score_rate rho (tr_tensor_layout_map L f) TT s <= exp b`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_MONO_LE; TR_PERIOD_RELATIONS_SCORE_EXP_FEE; TR_TENSOR_LAYOUT_REL_MAP];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_RATE_LE_IFF_SECTOR_MAP; REAL_EXP_POS_LE;
    TR_TENSOR_FLAT_PROFILE_POW_FMT_NE; TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_REL_POW;
    TR_PERIOD_RELATIONS_SCORE_SECTORS_POINTWISE]);;

(* ------------------------------------------------------------------------- *)
(* Conic convexity.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_period_relations_score_conic = new_definition
 `tr_period_relations_score_conic (rho:(real^2)layout->(idx->complex)->real) <=>
    !(L:(real^2)layout) TT (p:real^2->real^2) (q:real^2->real^2) a b.
        ~(tr_tensor_layout_fmt L = {}) /\ &0 <= a /\ &0 <= b
        ==> tr_tensor_flat_profile_log rho
              (tr_tensor_layout_map L (\i. a % p i + b % q i)) TT <=
            a * tr_tensor_flat_profile_log rho (tr_tensor_layout_map L p) TT +
            b * tr_tensor_flat_profile_log rho (tr_tensor_layout_map L q) TT`;;

let TR_PERIOD_RELATIONS_SCORE_FEE_PLAIN = prove
 (`!rho (A:(real^2)layout) TT.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt A = {})
        ==> tr_period_relations_score_fee rho A TT (\x. &0) =
            (if rho A TT = &0 then &0 else log (rho A TT))`,
  ASM_SMT_TAC[tr_period_relations_score_fee; TR_PERIOD_RELATIONS_SCORE_RATE_PLAIN]);;

let TR_PERIOD_RELATIONS_SCORE_LOGRHO_EQ = prove
 (`!rho (A:(real^2)layout) TT.
        (if rho A TT = &0 then &0 else log (rho A TT)) =
        tr_tensor_flat_profile_log rho A TT * log(&2)`,
  ASM_SMT_TAC[tr_tensor_flat_profile_log; REAL_DIV_RMUL; LOG_POS_LT]);;

let TR_PERIOD_RELATIONS_SCORE_SECTORS_JOINT_ARITH = prove
 (`!a b lf lp lq ts tt f1 f2 l2 n.
        &0 <= a /\ &0 <= b /\ &0 < l2 /\ lf <= a * lp + b * lq /\
        lp * l2 + ts <= n * f1 /\ lq * l2 + tt <= n * f2
        ==> lf * l2 + (a * ts + b * tt) <= n * (a * f1 + b * f2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lf * l2 <= (a * lp + b * lq) * l2 /\
                a * (lp * l2 + ts) <= a * (n * f1) /\ b * (lq * l2 + tt) <= b * (n * f2)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    REAL_ARITH_TAC]);;

let TR_PERIOD_RELATIONS_SCORE_CONIC_FEE_JOINT = prove
 (`!rho (L:(real^2)layout) s t TT (p:real^2->real^2) (q:real^2->real^2) a b.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_conic rho /\
        tr_period_relations_score_is_score L s /\ tr_period_relations_score_is_score L t /\
        &0 <= a /\ &0 <= b
        ==> tr_period_relations_score_fee rho (tr_tensor_layout_map L (\i. a % p i + b % q i))
              TT (\x. a * s x + b * t x) <=
            a * tr_period_relations_score_fee rho (tr_tensor_layout_map L p) TT s +
            b * tr_period_relations_score_fee rho (tr_tensor_layout_map L q) TT t`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?x. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\ ~((TT:idx->complex) x = Cx(&0))`
  THENL [ALL_TAC;
   ASM_SMT_TAC[tr_period_relations_score_fee; TR_PERIOD_RELATIONS_SCORE_BASIC_RATE_CONGR;
     TR_PERIOD_RELATIONS_SCORE_RATE_ZERO; TR_TENSOR_LAYOUT_REL_MAP]] THEN
  ABBREV_TAC `F1 = tr_period_relations_score_fee rho (tr_tensor_layout_map (L:(real^2)layout) p) TT
    s` THEN
  ABBREV_TAC `F2 = tr_period_relations_score_fee rho (tr_tensor_layout_map (L:(real^2)layout) q) TT t` THEN
  ASM_SIMP_TAC[TR_PERIOD_RELATIONS_SCORE_FEE_LE_IFF_SECTOR_MAP;
    TR_PERIOD_RELATIONS_SCORE_IS_SCORE_ADD; TR_PERIOD_RELATIONS_SCORE_IS_SCORE_MUL] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `w:idx`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `L:(real^2)layout`;
                 `s:idx->real`; `F1:real`; `p:real^2->real^2`; `TT:idx->complex`]
    TR_PERIOD_RELATIONS_SCORE_FEE_LE_IFF_SECTOR_MAP) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `w:idx`]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `L:(real^2)layout`;
                 `t:idx->real`; `F2:real`; `q:real^2->real^2`; `TT:idx->complex`]
    TR_PERIOD_RELATIONS_SCORE_FEE_LE_IFF_SECTOR_MAP) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `w:idx`]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `log:real->real`)) (concl th)
    &&
                                              not (is_forall (concl th))))) THEN
  REPEAT DISCH_TAC THEN
  UNDISCH_TAC `tr_period_relations_score_conic rho` THEN
  REWRITE_TAC[tr_period_relations_score_conic] THEN
  DISCH_THEN(MP_TAC o SPECL [`tr_tensor_layout_pow (L:(real^2)layout) n`;
                             `tr_period_relations_score_piece complex_ring (L:(real^2)layout) n w TT`;
                             `p:real^2->real^2`; `q:real^2->real^2`; `a:real`; `b:real`]) THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_POW_FMT_NE; TR_TENSOR_LAYOUT_MAP_POW] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_period_relations_score_total] THEN
  SIMP_TAC[SUM_ADD; SUM_LMUL; FINITE_NUMSEG_LT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_period_relations_score_total]) THEN
  ASM_SMT_TAC[TR_PERIOD_RELATIONS_SCORE_SECTORS_JOINT_ARITH; LOG_POS_LT;
    TR_PERIOD_RELATIONS_SCORE_LOGRHO_EQ; TR_TENSOR_FLAT_PROFILE_ONE_LE; TR_TENSOR_LAYOUT_REL_POW;
    TR_TENSOR_LAYOUT_REL_MAP]);;

let TR_PERIOD_RELATIONS_SCORE_LOGRHO_CONST = prove
 (`!rho (L:(S)layout) (z:real^2) TT.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> (if rho (tr_tensor_layout_map L (\i. z)) TT = &0 then &0
             else log (rho (tr_tensor_layout_map L (\i. z)) TT)) = &0`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `rho (tr_tensor_layout_map (L:(S)layout) (\i:S. (z:real^2))) (TT:idx->complex) = &1`
    (fun th -> REWRITE_TAC[th; LOG_1]) THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_LE_ONE THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `z:real^2` THEN
    ASM_SMT_TAC[COMPLEX_RING_CLAUSES; tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_MAP;
      TR_TENSOR_LAYOUT_SEPARATE];
    ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_ONE_LE; TR_TENSOR_LAYOUT_REL_MAP;
      TR_TENSOR_FLAT_PROFILE_CONGR; TR_TENSOR_FLAT_PROFILE_ZERO]]);;

let TR_PERIOD_RELATIONS_SCORE_CONIC_FEE_SMUL_LE = prove
 (`!rho (L:(real^2)layout) s TT (p:real^2->real^2) a.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_conic rho /\ tr_period_relations_score_is_score L s /\
        &0 <= a
        ==> tr_period_relations_score_fee rho (tr_tensor_layout_map L (\i. a % p i)) TT
              (\x. a * s x) <=
            a * tr_period_relations_score_fee rho (tr_tensor_layout_map L p) TT s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `L:(real^2)layout`; `s:idx->real`;
                 `s:idx->real`; `TT:idx->complex`; `p:real^2->real^2`; `p:real^2->real^2`;
                 `a:real`; `&0`] TR_PERIOD_RELATIONS_SCORE_CONIC_FEE_JOINT) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; VECTOR_MUL_LZERO; VECTOR_ADD_RID; REAL_MUL_LZERO; REAL_ADD_RID]);;

let TR_PERIOD_RELATIONS_SCORE_SECTORS_FEE_CONST = prove
 (`!rho (L:(real^2)layout) (z:real^2) TT.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> tr_period_relations_score_fee rho (tr_tensor_layout_map L (\i. z)) TT (\x. &0) = &0`,
  ASM_SIMP_TAC[TR_PERIOD_RELATIONS_SCORE_FEE_PLAIN; TR_TENSOR_LAYOUT_REL_MAP;
    TR_PERIOD_RELATIONS_SCORE_LOGRHO_CONST]);;

let TR_PERIOD_RELATIONS_SCORE_CONIC_FEE_SMUL = prove
 (`!rho (L:(real^2)layout) s TT (p:real^2->real^2) a.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_conic rho /\ tr_period_relations_score_is_score L s /\
        &0 <= a
        ==> tr_period_relations_score_fee rho (tr_tensor_layout_map L (\i. a % p i)) TT
              (\x. a * s x) =
            a * tr_period_relations_score_fee rho (tr_tensor_layout_map L p) TT s`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a = &0` THENL
   [ASM_SIMP_TAC[VECTOR_MUL_LZERO; REAL_MUL_LZERO; TR_PERIOD_RELATIONS_SCORE_SECTORS_FEE_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_PERIOD_RELATIONS_SCORE_CONIC_FEE_SMUL_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `L:(real^2)layout`;
                 `\x:idx. a * (s:idx->real) x`; `TT:idx->complex`;
                 `\i:real^2. a % (p:real^2->real^2) i`; `inv a`]
    TR_PERIOD_RELATIONS_SCORE_CONIC_FEE_SMUL_LE) THEN
  ASM_SIMP_TAC[TR_PERIOD_RELATIONS_SCORE_IS_SCORE_MUL; REAL_LE_INV_EQ; VECTOR_MUL_ASSOC;
    REAL_MUL_ASSOC; REAL_MUL_LINV; VECTOR_MUL_LID; REAL_MUL_LID; ETA_AX] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o CONJ (ASSUME `&0 <= a`)) THEN
  ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]);;

let TR_PERIOD_RELATIONS_SCORE_CONIC_LOG_SMUL = prove
 (`!rho (L:(real^2)layout) TT (p:real^2->real^2) a.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_period_relations_score_conic rho /\ &0 <= a
        ==> tr_tensor_flat_profile_log rho (tr_tensor_layout_map L (\i. a % p i)) TT =
            a * tr_tensor_flat_profile_log rho (tr_tensor_layout_map L p) TT`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `L:(real^2)layout`; `\x:idx. &0`;
                 `TT:idx->complex`; `p:real^2->real^2`; `a:real`]
    TR_PERIOD_RELATIONS_SCORE_CONIC_FEE_SMUL) THEN
  ASM_SIMP_TAC[TR_PERIOD_RELATIONS_SCORE_IS_SCORE_ZERO; REAL_MUL_RZERO;
    TR_PERIOD_RELATIONS_SCORE_FEE_PLAIN; TR_TENSOR_LAYOUT_REL_MAP;
    TR_PERIOD_RELATIONS_SCORE_LOGRHO_EQ] THEN
  SUBGOAL_THEN `&0 < log(&2)` MP_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;
