(* ========================================================================= *)
(* Tensor-price profiles (prices in exponential units that need not pay the  *)
(* full price of wires): monotone under restrictions, multiplicative on      *)
(* finite products, with a weak sum law on every finite site set. Scaling    *)
(* of the shared selector (a sharp overhead per bit:                         *)
(* TR_TENSOR_FLAT_PROFILE_SH_EQ), sharp sum bounds by word types             *)
(* (TR_TENSOR_FLAT_PROFILE_SUM, _SUM_LE), the direct sum law at positive     *)
(* overhead (TR_TENSOR_FLAT_PROFILE_DIRECT), dropping labels (pushforwards:  *)
(* TR_TENSOR_FLAT_PUSH_...), and the TP upper bound for profiles paying at   *)
(* most the wire cost (TR_TENSOR_FLAT_PROFILE_GOOD_TP).                      *)
(*                                                                           *)
(*   tr_tensor_flat_sh s Iz               the layout of the shared selector  *)
(*   tr_tensor_flat_profile rho           rho is a profile                   *)
(*   tr_tensor_flat_profile_log rho L TT  the logarithm to the base 2 of     *)
(*                                        rho L TT                           *)
(*   tr_tensor_flat_profile_sh_price rho s Iz                                *)
(*                                        the same for the shared selector   *)
(*   tr_tensor_flat_profile_overhead rho s                                   *)
(*                                        the overhead: that price for the   *)
(*                                        alphabet ixnums 2                  *)
(*   tr_tensor_flat_profile_fiber n Is f  the words with the word type of f  *)
(*   tr_tensor_flat_profile_word n t f    the tensor of the word f           *)
(*   tr_tensor_flat_profile_weight rho s L Is n t f                          *)
(*                                        rho of the word f, with the        *)
(*                                        overhead for the bits of its fiber *)
(*   tr_tensor_flat_profile_group rho L Is n t p a                           *)
(*                                        the sum of the powers p of rho     *)
(*                                        over the words of the type a       *)
(*   tr_tensor_flat_profile_block s L Is t                                   *)
(*                                        at each site of s the supports of  *)
(*                                        different t i are not related      *)
(*   tr_tensor_flat_push k L TT M U       U is a pushforward of TT           *)
(*   tr_tensor_flat_profile_good rho      the overhead of two points is at   *)
(*                                        most their distance                *)
(*   tr_tensor_flat_profile_tight rho     it is equal to their distance      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_price_sums.ml).                 *)
(* - The plane is real^2 with dist, layouts are (real^2)layout, tensors      *)
(*   idx -> complex; whether a tensor is zero is decided on the format.      *)
(*   That a format is not empty is a hypothesis where it is needed.          *)
(* - tr_tensor_flat_sh s Iz is tr_tensor_layout_shared s (\q. q) Iz for a    *)
(*   finite set s of points and an alphabet Iz (a finite set of idx; one     *)
(*   bit is ixnums 2, n letters of Iz are ixpow Iz n); its 0/1 tensor is     *)
(*   tr_tensor_shared complex_ring s.                                        *)
(* - A profile is a function rho:(real^2)layout->(idx->complex)->real with   *)
(*   the predicate tr_tensor_flat_profile. Its first condition says that     *)
(*   rho L t depends only on the values of t on the format of L. The index   *)
(*   sets of its conditions on products and on sums are finite sets of idx   *)
(*   (TR_TENSOR_FLAT_PROFILE_PROD and TR_TENSOR_FLAT_PROFILE_WEAK are        *)
(*   for index sets of any type); the site set s of the weak sum law is a    *)
(*   finite set.                                                             *)
(* - Words follow Tensor/tr_tensor_price_sums.ml: a word is f:num->B, the    *)
(*   letter set is Is:B->bool, the word type is tr_tensor_word_type n f,     *)
(*   the word types are the a:B->num with a i <= n on Is and a i = 0 off     *)
(*   Is, and the words are the g in the cartesian_product of copies of Is    *)
(*   over the numbers below n. Sums over the letters are vsum or sum over    *)
(*   Is; the tensor product of the letters of a word is tr_tensor_tpi over   *)
(*   the numbers below n.                                                    *)
(* - tr_tensor_flat_push is over a ring k:A ring; the test functions g take  *)
(*   values in the carrier on the format of M; the sums are ring sums over   *)
(*   the formats.                                                            *)
(* - The logarithm to the base 2 of x is log x / log(&2);                    *)
(*   tr_tensor_flat_profile_log is 0 where rho L TT = &0 (log 0 is           *)
(*   unspecified in HOL); profiles are nonnegative on nonempty formats, so   *)
(*   the logarithm of a negative number does not occur. The real power of    *)
(*   2 with exponent x is &2 rpow x.                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 77 of the 90 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_flat_defs.ml";;
needs "Tensor/tr_tensor_price_sums.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Shared selectors and profiles.                                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_sh = new_definition
 `tr_tensor_flat_sh (s:real^2->bool) (Iz:idx->bool) =
    tr_tensor_layout_shared s (\q. q) Iz`;;

let tr_tensor_flat_profile = new_definition
 `tr_tensor_flat_profile (rho:(real^2)layout->(idx->complex)->real) <=>
    (!L t u. (!x. x IN tr_tensor_layout_fmt L ==> t x = u x)
             ==> rho L t = rho L u) /\
    (!L t. ~(tr_tensor_layout_fmt L = {}) ==> &0 <= rho L t) /\
    (!L. ~(tr_tensor_layout_fmt L = {}) ==> rho L (\x. Cx(&0)) = &0) /\
    (!L M t u.
        ~(tr_tensor_layout_fmt L = {}) /\ ~(tr_tensor_layout_fmt M = {}) /\
        tr_tensor_layout_res complex_ring L t M u
        ==> rho M u <= rho L t) /\
    (!(J:idx->bool) D ts.
        FINITE J /\ (!i. i IN J ==> ~(tr_tensor_layout_fmt (D i) = {}))
        ==> rho (tr_tensor_layout_pi J D) (tr_tensor_tpi complex_ring J ts) =
            product J (\i. rho (D i) (ts i))) /\
    (!s. FINITE s
         ==> ?c. &0 <= c /\
                 !L. ~(tr_tensor_layout_fmt L = {}) /\
                     tr_tensor_layout_supp L SUBSET s
                     ==> !(Is:idx->bool) ts.
                           FINITE Is /\ ~(Is = {})
                           ==> ?i. i IN Is /\
                                   rho L (\x. vsum Is (\i. ts i x)) <=
                                   rho L (ts i) * &2 rpow (c * tr_tensor_bits Is))`;;

let TR_TENSOR_FLAT_PROFILE_CONGR = prove
 (`!rho L t u.
        tr_tensor_flat_profile rho /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x = u x)
        ==> rho L t = rho L u`,
  ASM_SMT_TAC[tr_tensor_flat_profile]);;

let TR_TENSOR_FLAT_PROFILE_NONNEG = prove
 (`!rho L t.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> &0 <= rho L t`,
  SIMP_TAC[tr_tensor_flat_profile]);;

let TR_TENSOR_FLAT_PROFILE_ZERO = prove
 (`!rho L.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> rho L (\x. Cx(&0)) = &0`,
  SIMP_TAC[tr_tensor_flat_profile]);;

let TR_TENSOR_FLAT_PROFILE_MONO = prove
 (`!rho L M t u.
        tr_tensor_flat_profile rho /\
        ~(tr_tensor_layout_fmt L = {}) /\ ~(tr_tensor_layout_fmt M = {}) /\
        tr_tensor_layout_res complex_ring L t M u
        ==> rho M u <= rho L t`,
  ASM_SMT_TAC[tr_tensor_flat_profile]);;

let TR_TENSOR_FLAT_PROFILE_PULL = prove
 (`!rho (L:(real^2)layout) M TT U f.
        tr_tensor_flat_profile rho /\
        ~(tr_tensor_layout_fmt L = {}) /\ ~(tr_tensor_layout_fmt M = {}) /\
        tr_tensor_layout_local M L f /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y = TT (f y))
        ==> rho M U <= rho L TT`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_MONO; TR_TENSOR_LAYOUT_RES_CONGR; TR_TENSOR_LAYOUT_RES_PULL;
    COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_FLAT_PROFILE_EQUIV = prove
 (`!rho (L:(real^2)layout) M TT U e.
        tr_tensor_flat_profile rho /\
        ~(tr_tensor_layout_fmt L = {}) /\
        BIJ e (tr_tensor_layout_fmt M) (tr_tensor_layout_fmt L) /\
        tr_tensor_layout_local M L e /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y = TT (e y))
        ==> rho M U = rho L TT`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_BIJ_INVERSE; TR_TENSOR_FLAT_PROFILE_PULL;
    TR_TENSOR_LAYOUT_LOCAL_SYMM]);;

let TR_TENSOR_FLAT_PROFILE_PROD = prove
 (`!rho (J:B->bool) D t.
        tr_tensor_flat_profile rho /\
        FINITE J /\ (!i. i IN J ==> ~(tr_tensor_layout_fmt (D i) = {}))
        ==> rho (tr_tensor_layout_pi J D) (tr_tensor_tpi complex_ring J t) =
            product J (\i. rho (D i) (t i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `J:B->bool` TR_TENSOR_SENSOR_TWO_IDX_CODE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->idx` (X_CHOOSE_TAC `gi:idx->B`)) THEN
  SUBGOAL_THEN
   `(!i. i IN J ==> (g:B->idx) i IN IMAGE g J /\ (gi:idx->B) (g i) = i) /\
    (!j. j IN IMAGE g J ==> gi j IN J /\ g (gi j) = j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FORALL_IN_IMAGE; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (IMAGE (g:B->idx) J)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `rho (tr_tensor_layout_pi (IMAGE (g:B->idx) J) (\j. (D:B->(real^2)layout) (gi j)))
        (tr_tensor_tpi complex_ring (IMAGE g J)
           (\j. (t:B->idx->complex) (gi j))):real` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_EQUIV THEN
    EXISTS_TAC `\x. ixfun (IMAGE (g:B->idx) J) (\j. ixapp (J:B->bool) x ((gi:idx->B) j))` THEN
    ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI_FUN] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXPI_EQ_EMPTY] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      TR_IX_BIJ_TAC `\y. ixfun (J:B->bool) (\i. ixapp (IMAGE (g:B->idx) J) y (g i))`;
      ASM_SIMP_TAC[TR_TENSOR_TENSORS_COMPLEX] THEN
      ASM_SMT_TAC[CPRODUCT_IMAGE; CPRODUCT_EQ; o_THM; TR_BASIC_IXAPP_IXFUN]];
    ASM_SMT_TAC[tr_tensor_flat_profile; PRODUCT_IMAGE; PRODUCT_EQ; o_THM]]);;

let TR_TENSOR_FLAT_PROFILE_WEAK = prove
 (`!rho s.
        tr_tensor_flat_profile rho /\ FINITE s
        ==> ?c. &0 <= c /\
                !L (Is:B->bool) ts.
                  ~(tr_tensor_layout_fmt L = {}) /\
                  tr_tensor_layout_supp L SUBSET s /\
                  FINITE Is /\ ~(Is = {})
                  ==> ?i. i IN Is /\
                          rho L (\x. vsum Is (\i. ts i x)) <=
                          rho L (ts i) * &2 rpow (c * tr_tensor_bits Is)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_profile] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real^2->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `Is:B->bool` TR_TENSOR_SENSOR_TWO_IDX_CODE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->idx` (X_CHOOSE_TAC `gi:idx->B`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `L:(real^2)layout`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`IMAGE (g:B->idx) Is`;
                             `\j:idx. (ts:B->idx->complex) (gi j)`]) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; EXISTS_IN_IMAGE] THEN
  SUBGOAL_THEN
   `(\x. vsum (IMAGE (g:B->idx) Is) (\j. (ts:B->idx->complex) (gi j) x)) =
    (\x. vsum Is (\i. ts i x))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[VSUM_IMAGE; VSUM_EQ; o_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_BITS_CARD; FINITE_IMAGE; CARD_IMAGE_INJ]);;

(* ------------------------------------------------------------------------- *)
(* Basic laws.                                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_FLAT_PROFILE_MUL = prove
 (`!rho (L:(real^2)layout) M TT U.
        tr_tensor_flat_profile rho /\
        ~(tr_tensor_layout_fmt L = {}) /\ ~(tr_tensor_layout_fmt M = {})
        ==> rho (tr_tensor_layout_prod L M) (tr_tensor_tmul complex_ring TT U) =
            rho L TT * rho M U`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `D = \i:num. if i = 0 then L else (M:(real^2)layout)` THEN
  ABBREV_TAC `ts = \i:num. if i = 0 then TT else (U:idx->complex)` THEN
  SUBGOAL_THEN
   `(rho:(real^2)layout->(idx->complex)->real) L TT * rho M U =
    rho (tr_tensor_layout_pi {0,1} (D:num->(real^2)layout))
        (tr_tensor_tpi complex_ring {0,1} (ts:num->idx->complex))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `{0,1}:num->bool`;
                   `D:num->(real^2)layout`; `ts:num->idx->complex`]
      TR_TENSOR_FLAT_PROFILE_PROD) THEN
    ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; PRODUCT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {0,1}` ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_EQUIV THEN
  EXISTS_TAC `\p. ixfun {0,1} (\i. if i = 0 then ixfst p else ixsnd p)` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_PROD;
               TR_BASIC_IXPI_EQ_EMPTY] THEN
  MAP_EVERY EXPAND_TAC ["D"; "ts"] THEN
  REWRITE_TAC[EXISTS_IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BIJ; INJ; SURJ; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_IN_IXPI;
      TR_BASIC_IXFUN_EQ; FORALL_IN_INSERT; NOT_IN_EMPTY; TR_BASIC_FORALL_IN_IXPI] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXPAIR;
      TR_BASIC_IXPAIR_IN_IXPROD];
    EXPAND_TAC "D" THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ETA_AX; TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_SND];
    EXPAND_TAC "ts" THEN ASM_SIMP_TAC[TR_TENSOR_TENSORS_COMPLEX] THEN
    ASM_SMT_TAC[CPRODUCT_CLAUSES; FINITE_INSERT; TR_BASIC_IXAPP_IXFUN; COMPLEX_MUL_RID]]);;

let TR_TENSOR_FLAT_PROFILE_POW = prove
 (`!rho (L:(real^2)layout) TT n.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> rho (tr_tensor_layout_pow L n) (tr_tensor_tpow complex_ring TT n) =
            rho L TT pow n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_layout_pow; tr_tensor_tpow;
    TR_TENSOR_FLAT_PROFILE_PROD; FINITE_NUMSEG_LT; PRODUCT_CONST; CARD_NUMSEG_LT]);;

let TR_TENSOR_FLAT_PROFILE_POW_FMT_NE = prove
 (`!(L:(real^2)layout) n.
        ~(tr_tensor_layout_fmt L = {})
        ==> ~(tr_tensor_layout_fmt (tr_tensor_layout_pow L n) = {})`,
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; ixpow; TR_BASIC_IXPI_EQ_EMPTY]);;

let TR_TENSOR_FLAT_PROFILE_PURE_LE = prove
 (`!rho (L:(real^2)layout) M TT U.
        tr_tensor_flat_profile rho /\
        ~(tr_tensor_layout_fmt M = {}) /\
        tr_tensor_layout_pure complex_ring M U /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> rho M U <= rho L TT`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_MONO THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\y:idx. (TT:idx->complex) x * (inv(TT x) * (U:idx->complex) y)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `L:(real^2)layout`; `M:(real^2)layout`;
                   `TT:idx->complex`; `\y:idx. (x:idx)`;
                   `\y:idx. inv((TT:idx->complex) x) * (U:idx->complex) y`]
      TR_TENSOR_LAYOUT_RES_PULL_MUL) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_CONST THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`complex_ring`; `M:(real^2)layout`;
                     `\y:idx. inv((TT:idx->complex) x)`; `U:idx->complex`]
        TR_TENSOR_LAYOUT_PURE_MUL) THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; TR_TENSOR_LAYOUT_PURE_CONST; IN_UNIV]];
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~((TT:idx->complex) x = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

let TR_TENSOR_FLAT_PROFILE_POW0_LEMMA = prove
 (`!(L:(real^2)layout) TT.
        ~(tr_tensor_layout_fmt (tr_tensor_layout_pow L 0) = {}) /\
        (!x. tr_tensor_tpow complex_ring TT 0 x = Cx(&1)) /\
        tr_tensor_layout_pure complex_ring (tr_tensor_layout_pow L 0)
          (tr_tensor_tpow complex_ring TT 0)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{i:num | i < 0} = {}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; ixpow; TR_BASIC_IXPI_EQ_EMPTY;
                  NOT_IN_EMPTY; TR_TENSOR_TENSORS_COMPLEX; CPRODUCT_CLAUSES] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_CONGR; TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_FLAT_PROFILE_ONE_LE = prove
 (`!rho (L:(real^2)layout) TT.
        tr_tensor_flat_profile rho /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> &1 <= rho L TT`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_POW; real_pow; TR_TENSOR_FLAT_PROFILE_PURE_LE;
    TR_TENSOR_FLAT_PROFILE_POW0_LEMMA]);;

let TR_TENSOR_FLAT_PROFILE_LE_ONE = prove
 (`!rho (L:(real^2)layout) TT.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_tensor_layout_pure complex_ring L TT
        ==> rho L TT <= &1`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_POW; real_pow; TR_TENSOR_FLAT_PROFILE_PURE_LE;
    TR_TENSOR_FLAT_PROFILE_POW0_LEMMA; MEMBER_NOT_EMPTY; CX_INJ]);;

let TR_TENSOR_FLAT_PROFILE_SMUL_LE = prove
 (`!rho (L:(real^2)layout) TT c.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> rho L (\x. c * TT x) <= rho L TT`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_MONO THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_CONGR; TR_TENSOR_LAYOUT_RES_MUL; COMPLEX_RING_CLAUSES;
    TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_MUL_SYM]);;

let tr_tensor_flat_profile_log = new_definition
 `tr_tensor_flat_profile_log (rho:(real^2)layout->(idx->complex)->real) L TT =
    if rho L TT = &0 then &0 else log(rho L TT) / log(&2)`;;

let TR_TENSOR_FLAT_PROFILE_LOG_NN = prove
 (`!rho (L:(real^2)layout) TT.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> &0 <= tr_tensor_flat_profile_log rho L TT`,
  ASM_SMT_TAC[tr_tensor_flat_profile_log; REAL_LE_DIV; LOG_POS;
    TR_TENSOR_FLAT_PROFILE_ONE_LE; TR_TENSOR_FLAT_PROFILE_CONGR; TR_TENSOR_FLAT_PROFILE_ZERO]);;

let TR_TENSOR_FLAT_PROFILE_RPOW_LOG = prove
 (`!rho (L:(real^2)layout) TT.
        tr_tensor_flat_profile rho /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> &2 rpow (tr_tensor_flat_profile_log rho L TT) = rho L TT`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_ONE_LE; tr_tensor_flat_profile_log; rpow; LOG_POS_LT;
    REAL_DIV_RMUL; EXP_LOG]);;

(* ------------------------------------------------------------------------- *)
(* Selector scaling.                                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_profile_sh_price = new_definition
 `tr_tensor_flat_profile_sh_price (rho:(real^2)layout->(idx->complex)->real)
                                  s Iz =
    tr_tensor_flat_profile_log rho (tr_tensor_flat_sh s Iz)
      (tr_tensor_shared complex_ring s)`;;

let tr_tensor_flat_profile_overhead = new_definition
 `tr_tensor_flat_profile_overhead (rho:(real^2)layout->(idx->complex)->real)
                                  s =
    tr_tensor_flat_profile_sh_price rho s (ixnums 2)`;;

let TR_TENSOR_FLAT_PROFILE_SHARED_NE = prove
 (`!(s:real^2->bool) Iz.
        FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> ?x. x IN tr_tensor_layout_fmt (tr_tensor_flat_sh s Iz) /\
                ~(tr_tensor_shared complex_ring s x = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `c:idx` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  EXISTS_TAC `ixfun (s:real^2->bool) (\i. c)` THEN
  ASM_SMT_TAC[tr_tensor_flat_sh; TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXFUN_IN_IXPI;
    TR_TENSOR_SHARED_APPLY; COMPLEX_RING_CLAUSES; CX_INJ]);;

let TR_TENSOR_FLAT_PROFILE_SH_FMT_NE = prove
 (`!(s:real^2->bool) Iz.
        FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> ~(tr_tensor_layout_fmt (tr_tensor_flat_sh s Iz) = {})`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_SHARED_NE]);;

let TR_TENSOR_FLAT_PROFILE_IXNUMS_EMPTY = prove
 (`!m. ixnums m = {} <=> m = 0`,
  MATCH_ACCEPT_TAC TR_BASIC_IXNUMS_EQ_EMPTY);;

let TR_TENSOR_FLAT_PROFILE_OVERHEAD_NN = prove
 (`!rho s.
        tr_tensor_flat_profile rho /\ FINITE s
        ==> &0 <= tr_tensor_flat_profile_overhead rho s`,
  ASM_SMT_TAC[tr_tensor_flat_profile_overhead; tr_tensor_flat_profile_sh_price;
    TR_TENSOR_FLAT_PROFILE_LOG_NN; TR_TENSOR_FLAT_PROFILE_SH_FMT_NE; TR_BASIC_FINITE_IXNUMS;
    TR_TENSOR_FLAT_PROFILE_IXNUMS_EMPTY]);;

let TR_TENSOR_FLAT_PROFILE_IXAPP_CONST = prove
 (`!(J:B->bool) X x i.
        FINITE J /\ x IN ixpi J (\i. X) /\ i IN J ==> ixapp J x i IN X`,
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_FLAT_PROFILE_ID_UNWIND = prove
 (`!(s:A->bool) P a. (!i. i IN s /\ i = a ==> P i) <=> (a IN s ==> P a)`,
  MESON_TAC[]);;

let TR_TENSOR_FLAT_PROFILE_IXPOW_NE = prove
 (`!X n. FINITE X /\ ~(X = {}) ==> FINITE (ixpow X n) /\ ~(ixpow X n = {})`,
  SIMP_TAC[TR_BASIC_FINITE_IXPOW; ixpow; TR_BASIC_IXPI_EQ_EMPTY]);;

let TR_TENSOR_FLAT_PROFILE_SH_POW_EQ = prove
 (`!rho (s:real^2->bool) Iz n.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> rho (tr_tensor_flat_sh s (ixpow Iz n))
                (tr_tensor_shared complex_ring s) =
            rho (tr_tensor_flat_sh s Iz) (tr_tensor_shared complex_ring s) pow n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_PROFILE_POW; TR_TENSOR_FLAT_PROFILE_SH_FMT_NE] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_EQUIV THEN
  EXISTS_TAC `\x. ixfun (s:real^2->bool)
                    (\i. ixfun {j:num | j < n}
                           (\j. ixapp s (ixapp {j:num | j < n} x j) i))` THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_SH_FMT_NE; TR_TENSOR_FLAT_PROFILE_IXPOW_NE; tr_tensor_flat_sh;
    TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_LAYOUT_REL_POW; tr_tensor_layout_local;
    TR_TENSOR_FLAT_PROFILE_ID_UNWIND] THEN
  REPEAT CONJ_TAC THENL
   [TR_IX_BIJ_TAC
     `\y. ixfun {j:num | j < n}
            (\j. ixfun (s:real^2->bool) (\i. ixapp {j:num | j < n} (ixapp s y i) j))`;
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW;
      TR_BASIC_IXFUN_EQ; IN_ELIM_THM; FINITE_NUMSEG_LT; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TENSORS_COMPLEX] THEN
    SIMP_TAC[FINITE_NUMSEG_LT; TR_TENSOR_FLAT_PROFILE_CPRODUCT_IND] THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ; IN_ELIM_THM;
                 FINITE_NUMSEG_LT] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN MESON_TAC[]]);;

let TR_TENSOR_FLAT_PROFILE_SH_LOG = prove
 (`!rho (s:real^2->bool) Iz.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> &1 <= rho (tr_tensor_flat_sh s Iz) (tr_tensor_shared complex_ring s) /\
            tr_tensor_flat_profile_sh_price rho s Iz =
            log (rho (tr_tensor_flat_sh s Iz) (tr_tensor_shared complex_ring s)) /
            log (&2)`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_ONE_LE; TR_TENSOR_FLAT_PROFILE_SHARED_NE;
    tr_tensor_flat_profile_sh_price; tr_tensor_flat_profile_log]);;

let TR_TENSOR_FLAT_PROFILE_SH_POW = prove
 (`!rho s Iz n.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> tr_tensor_flat_profile_sh_price rho s (ixpow Iz n) =
            &n * tr_tensor_flat_profile_sh_price rho s Iz`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_SH_LOG; TR_TENSOR_FLAT_PROFILE_IXPOW_NE;
               TR_TENSOR_FLAT_PROFILE_SH_POW_EQ; LOG_POW;
               REAL_ARITH `&1 <= x ==> &0 < x`] THEN
  REAL_ARITH_TAC);;

let TR_TENSOR_FLAT_PROFILE_SH_MONO = prove
 (`!rho s X Y.
        tr_tensor_flat_profile rho /\ FINITE s /\
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\
        tr_tensor_bits X <= tr_tensor_bits Y
        ==> tr_tensor_flat_profile_sh_price rho s X <=
            tr_tensor_flat_profile_sh_price rho s Y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `CARD(X:idx->bool) <= CARD(Y:idx->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_bits (X:idx->bool) <= tr_tensor_bits (Y:idx->bool)` THEN
    ASM_SIMP_TAC[TR_TENSOR_BITS_LE_IFF; TR_TENSOR_RPOW_BITS; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`X:idx->bool`; `Y:idx->bool`] CARD_LE_INJ) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_SH_LOG; REAL_LE_DIV2_EQ; TR_TENSOR_BITS_LEMMA] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_SH_LOG; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_PULL THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_SH_FMT_NE] THEN
  EXISTS_TAC `\a. ixfun (s:real^2->bool) (\i. (e:idx->idx) (ixapp s a i))` THEN
  ASM_SIMP_TAC[tr_tensor_flat_sh; TR_TENSOR_LAYOUT_REL_SHARED;
               tr_tensor_layout_local; TR_TENSOR_FLAT_PROFILE_ID_UNWIND] THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST;
    TR_TENSOR_SHARED_APPLY]);;

let TR_TENSOR_FLAT_PROFILE_SH_EQ_BOUND = prove
 (`!rho s Iz N.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> abs(&N * tr_tensor_flat_profile_sh_price rho s Iz -
                &N * (tr_tensor_flat_profile_overhead rho s * tr_tensor_bits Iz))
            <= tr_tensor_flat_profile_overhead rho s`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ov = tr_tensor_flat_profile_overhead rho s` THEN
  MP_TAC(SPEC `&N * tr_tensor_bits (Iz:idx->bool)` FLOOR_POS) THEN
  SIMP_TAC[REAL_LE_MUL; REAL_POS; TR_TENSOR_BITS_NONNEG] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  STRIP_ASSUME_TAC TR_TENSOR_FLAT_UPG_IXNUMS2 THEN
  SUBGOAL_THEN
   `!k. tr_tensor_flat_profile_sh_price rho s (ixpow (ixnums 2) k) = &k * ov`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_flat_profile_overhead; TR_TENSOR_FLAT_PROFILE_SH_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_PROFILE_SH_POW] THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `s:real^2->bool`;
                 `ixpow (ixnums 2) m`; `ixpow (Iz:idx->bool) N`]
    TR_TENSOR_FLAT_PROFILE_SH_MONO) THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `s:real^2->bool`;
                 `ixpow (Iz:idx->bool) N`; `ixpow (ixnums 2) (m + 1)`]
    TR_TENSOR_FLAT_PROFILE_SH_MONO) THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_IXPOW_NE; CONJUNCT2 TR_TENSOR_BITS_FUN;
    TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2; REAL_MUL_RID; GSYM REAL_OF_NUM_ADD] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`ov:real`; `&m`; `&N * tr_tensor_bits (Iz:idx->bool)`]
    REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`ov:real`; `&N * tr_tensor_bits (Iz:idx->bool)`; `&m + &1`]
    REAL_LE_LMUL) THEN
  ASM_SMT_TAC[FLOOR]);;

let TR_TENSOR_FLAT_PROFILE_SH_EQ = prove
 (`!rho s Iz.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> tr_tensor_flat_profile_sh_price rho s Iz =
            tr_tensor_flat_profile_overhead rho s * tr_tensor_bits Iz`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  ABBREV_TAC `dd = tr_tensor_flat_profile_sh_price rho s Iz -
                   tr_tensor_flat_profile_overhead rho s * tr_tensor_bits Iz` THEN
  MP_TAC(SPEC `abs dd` REAL_ARCH) THEN ASM_REWRITE_TAC[GSYM REAL_ABS_NZ] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num` o SPEC `tr_tensor_flat_profile_overhead rho s`) THEN
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_SH_EQ_BOUND; REAL_ABS_MUL; REAL_ABS_NUM]);;

let TR_TENSOR_FLAT_PROFILE_SH_EQ_EXP = prove
 (`!rho s Iz.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Iz /\ ~(Iz = {})
        ==> rho (tr_tensor_flat_sh s Iz) (tr_tensor_shared complex_ring s) =
            &2 rpow (tr_tensor_flat_profile_overhead rho s * tr_tensor_bits Iz)`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_SH_EQ; tr_tensor_flat_profile_sh_price;
    TR_TENSOR_FLAT_PROFILE_RPOW_LOG; TR_TENSOR_FLAT_PROFILE_SHARED_NE]);;

(* ------------------------------------------------------------------------- *)
(* Sharp sum bounds.                                                         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_FLAT_PROFILE_LE_OF_EPS = prove
 (`!x p. (!e. &0 < e ==> x <= &2 rpow (p + e)) ==> x <= &2 rpow p`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x <= &0` THENL
   [ASM_SMT_TAC[RPOW_POS_LE];
    ALL_TAC] THEN
  ASSUME_TAC(CONJUNCT1 TR_TENSOR_BITS_LEMMA) THEN
  SUBGOAL_THEN `!e. &0 < e ==> log x <= (p + e) * log(&2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_RPOW; LOG_MONO_LE_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `log x <= p * log(&2)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(log x - p * log(&2)) / (&2 * log(&2))`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ADD_RDISTRIB; REAL_FIELD `&0 < l ==> a / (&2 * l) * l = a / &2`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[rpow; EXP_LOG; REAL_EXP_MONO_LE]);;

let TR_TENSOR_FLAT_PROFILE_LE_OF_SLOW = prove
 (`!(Is:B->bool) x y c.
        FINITE Is /\ &0 <= y /\ &0 <= c /\
        (!n. x pow n <=
             y pow n *
             &2 rpow (c * tr_tensor_bits
                            {a:B->num | !i. if i IN Is then a i <= n
                                            else a i = 0}))
        ==> x <= y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!e. &0 < e ==> x <= y * &2 rpow (c * e)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Is:B->bool`; `e:real`] TR_TENSOR_EVENTUALLY_BITS_TYPES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `N + 1` THEN
    ASM_SIMP_TAC[ADD_EQ_0; ARITH_EQ; REAL_LE_MUL; RPOW_POS_LE; REAL_POS] THEN
    TRANS_TAC REAL_LE_TRANS `y pow (N + 1) * &2 rpow (c * tr_tensor_bits {a:B->num | !i. if i IN Is
      then a i <= N + 1 else a i = 0})` THEN
    ASM_SMT_TAC[REAL_POW_MUL; REAL_LE_LMUL; REAL_POW_LE; RPOW_POW; RPOW_RPOW; RPOW_MONO_LE];
    ALL_TAC] THEN
  ASM_CASES_TAC `y = &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_LT_01];
    ALL_TAC] THEN
  ASM_CASES_TAC `c = &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN
    ASM_REWRITE_TAC[RPOW_0; REAL_MUL_RID; REAL_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < y /\ &0 < c` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 rpow (log y / log(&2)) = y` ASSUME_TAC THENL
   [ASM_SMT_TAC[rpow; LOG_POS_LT; REAL_DIV_RMUL; EXP_LOG];
    ALL_TAC] THEN
  SUBST1_TAC(SYM(ASSUME `&2 rpow (log y / log(&2)) = y`)) THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_LE_OF_EPS THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RPOW_ADD; REAL_ARITH `&0 < &2`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / c`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_LMUL]);;

let tr_tensor_flat_profile_fiber = new_definition
 `tr_tensor_flat_profile_fiber n (Is:B->bool) (f:num->B) =
    {g | g IN cartesian_product {j:num | j < n} (\j. Is) /\
         tr_tensor_word_type n g = tr_tensor_word_type n f}`;;

let tr_tensor_flat_profile_word = new_definition
 `tr_tensor_flat_profile_word n (t:B->idx->complex) (f:num->B) =
    tr_tensor_tpi complex_ring {j:num | j < n} (\j. t (f j))`;;

let tr_tensor_flat_profile_weight = new_definition
 `tr_tensor_flat_profile_weight (rho:(real^2)layout->(idx->complex)->real)
     s L (Is:B->bool) n (t:B->idx->complex) (f:num->B) =
    rho (tr_tensor_layout_pow L n) (tr_tensor_flat_profile_word n t f) *
    &2 rpow (tr_tensor_flat_profile_overhead rho s *
             tr_tensor_bits (tr_tensor_flat_profile_fiber n Is f))`;;

let TR_TENSOR_FLAT_PROFILE_WORD_TYPE_IN = prove
 (`!n (Is:B->bool) f.
        f IN cartesian_product {j:num | j < n} (\j. Is)
        ==> tr_tensor_word_type n f IN
            {a:B->num | !i. if i IN Is then a i <= n else a i = 0}`,
  REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THENL [REWRITE_TAC[TR_TENSOR_WORD_TYPE_LE]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_word_type] THEN
  SUBGOAL_THEN `{j:num | j < n /\ (f:num->B) j = i} = {}`
    (fun th -> REWRITE_TAC[th; CARD_CLAUSES]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]);;

let TR_TENSOR_FLAT_PROFILE_POW_WORDS = prove
 (`!(Is:B->bool) (t:B->idx->complex) n x.
        FINITE Is
        ==> tr_tensor_tpow complex_ring (\x. vsum Is (\i. t i x)) n x =
            vsum (cartesian_product {j:num | j < n} (\j. Is))
                 (\f. tr_tensor_flat_profile_word n t f x)`,
  SIMP_TAC[tr_tensor_flat_profile_word; TR_TENSOR_PRICE_POWER_TPOW_VSUM]);;

let TR_TENSOR_FLAT_PROFILE_FIBER_LE = prove
 (`!rho s (L:(real^2)layout) (Is:B->bool) t n f.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Is /\
        ~(tr_tensor_layout_fmt L = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        f IN cartesian_product {j:num | j < n} (\j. Is)
        ==> rho (tr_tensor_layout_pow L n)
                (\x. vsum (tr_tensor_flat_profile_fiber n Is f)
                          (\g. tr_tensor_flat_profile_word n t g x)) <=
            tr_tensor_flat_profile_weight rho s L Is n t f`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Fb = tr_tensor_flat_profile_fiber n (Is:B->bool) f` THEN
  SUBGOAL_THEN `FINITE (Fb:(num->B)->bool) /\ (f:num->B) IN Fb` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fb" THEN REWRITE_TAC[tr_tensor_flat_profile_fiber; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPEC `Fb:(num->B)->bool` TR_TENSOR_ENUM_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:idx->num->B`) THEN
  SUBGOAL_THEN `FINITE (ixnums (CARD (Fb:(num->B)->bool))) /\
                ~(ixnums (CARD Fb) = {}) /\
                tr_tensor_bits (ixnums (CARD Fb)) = tr_tensor_bits Fb`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; CARD_EQ_0;
     TR_TENSOR_FLAT_PROFILE_BITS_CARD; TR_BASIC_CARD_IXNUMS];
    ALL_TAC] THEN
  ABBREV_TAC `Jz = ixnums (CARD (Fb:(num->B)->bool))` THEN
  ASM_REWRITE_TAC[tr_tensor_flat_profile_weight] THEN
  UNDISCH_THEN `tr_tensor_bits (Jz:idx->bool) = tr_tensor_bits (Fb:(num->B)->bool)` (SUBST1_TAC o
    SYM) THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_PROFILE_SH_EQ_EXP] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
    MATCH_MP TR_TENSOR_FLAT_PROFILE_POW_FMT_NE) THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_PROFILE_MUL; TR_TENSOR_FLAT_PROFILE_SH_FMT_NE] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_MONO THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPROD_EQ_EMPTY;
                 TR_TENSOR_FLAT_PROFILE_SH_FMT_NE];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\y. ring_sum complex_ring (Jz:idx->bool)
                    (\j. tr_tensor_flat_profile_word n (t:B->idx->complex)
                           ((e:idx->num->B) j) y)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_flat_sh] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_SUM_SHARED THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SUBGOAL_THEN `tr_tensor_layout_supp (tr_tensor_layout_pow (L:(real^2)layout) n)
                  SUBSET s` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[TR_TENSOR_LAYOUT_SUPP_POW; SUBSET_TRANS]; ALL_TAC] THEN
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[ETA_AX; tr_tensor_flat_profile_word] THEN
    MATCH_MP_TAC TR_TENSOR_RES_OF_WORD_TYPE_EQ THEN
    UNDISCH_TAC `BIJ (e:idx->num->B) Jz Fb` THEN
    REWRITE_TAC[BIJ; INJ] THEN
    DISCH_THEN(MP_TAC o SPEC `j:idx` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Fb" THEN
    REWRITE_TAC[tr_tensor_flat_profile_fiber; IN_ELIM_THM] THEN MESON_TAC[];
    ASM_SMT_TAC[COMPLEX_RING_SUM; TR_TENSOR_VSUM_BIJ_LEMMA]]);;

let TR_TENSOR_FLAT_PROFILE_LE_OF_WEIGHT = prove
 (`!rho s (L:(real^2)layout) (Is:B->bool) t B.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Is /\
        ~(tr_tensor_layout_fmt L = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        &0 <= B /\
        (!n f. f IN cartesian_product {j:num | j < n} (\j. Is)
               ==> tr_tensor_flat_profile_weight rho s L Is n t f <= B pow n)
        ==> rho L (\x. vsum Is (\i. t i x)) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `s:real^2->bool`]
    (INST_TYPE [`:B->num`,`:B`] TR_TENSOR_FLAT_PROFILE_WEAK)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_LE_OF_SLOW THEN
  MAP_EVERY EXISTS_TAC [`Is:B->bool`; `c:real`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN
  ABBREV_TAC `W = cartesian_product {j:num | j < n} (\j. Is:B->bool)` THEN
  ABBREV_TAC `A = {a:B->num | !i. if i IN Is then a i <= n else a i = 0}` THEN
  SUBGOAL_THEN `FINITE (W:(num->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:(real^2)layout->(idx->complex)->real) L (\x. vsum Is (\i. t i x)) pow n =
    rho (tr_tensor_layout_pow L n)
        (\x. vsum (A:(B->num)->bool)
               (\a. vsum {f | f IN W /\ tr_tensor_word_type n f = a}
                         (\f. tr_tensor_flat_profile_word n t f x)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_PROFILE_POW] THEN
    AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:idx` THEN
    ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_POW_WORDS] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_GROUP THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MAP_EVERY EXPAND_TAC ["W"; "A"] THEN
    SIMP_TAC[TR_TENSOR_FLAT_PROFILE_WORD_TYPE_IN];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
    MATCH_MP TR_TENSOR_FLAT_PROFILE_POW_FMT_NE) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`tr_tensor_layout_pow (L:(real^2)layout) n`; `A:(B->num)->bool`;
    `\a:B->num. \x. vsum {f | f IN W /\ tr_tensor_word_type n f = a}
                       (\f. tr_tensor_flat_profile_word n (t:B->idx->complex) f x)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW; TR_TENSOR_PRICE_SUMS_TYPES_LEMMA; HAS_SIZE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->num` STRIP_ASSUME_TAC) THEN
  TRANS_TAC REAL_LE_TRANS `(rho:(real^2)layout->(idx->complex)->real) (tr_tensor_layout_pow L n)
    (\x. vsum {f | f IN W /\ tr_tensor_word_type n f = (a:B->num)} (\f. tr_tensor_flat_profile_word
    n (t:B->idx->complex) f x)) * &2 rpow (c * tr_tensor_bits (A:(B->num)->bool))` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN
  ASM_CASES_TAC `{f | f IN W /\ tr_tensor_word_type n f = (a:B->num)} = {}` THENL
   [ASM_SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; TR_TENSOR_FLAT_PROFILE_ZERO; REAL_POW_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->B` STRIP_ASSUME_TAC) THEN
  TRANS_TAC REAL_LE_TRANS `tr_tensor_flat_profile_weight rho s L (Is:B->bool) n t f` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_FLAT_PROFILE_FIBER_LE) THEN
    ASM_SIMP_TAC[tr_tensor_flat_profile_fiber];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_FLAT_PROFILE_FINITE_ARGMAX = prove
 (`!(f:A->real) s.
        FINITE s /\ ~(s = {}) ==> ?x. x IN s /\ !y. y IN s ==> f y <= f x`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `IMAGE (f:A->real) s` SUP_FINITE) THEN
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let TR_TENSOR_FLAT_PROFILE_BITS_MONO = prove
 (`!(X:A->bool) Y.
        FINITE Y /\ ~(X = {}) /\ X SUBSET Y ==> tr_tensor_bits X <= tr_tensor_bits Y`,
  ASM_SMT_TAC[FINITE_SUBSET; TR_TENSOR_BITS_EQ; LOG_POS_LT; REAL_LE_DIV2_EQ; LOG_MONO_LE_IMP;
    CARD_SUBSET; CARD_EQ_0]);;

let TR_TENSOR_FLAT_PROFILE_BITS_FIBER_LE = prove
 (`!n (Is:B->bool) f.
        FINITE Is /\ f IN cartesian_product {j:num | j < n} (\j. Is)
        ==> tr_tensor_bits (tr_tensor_flat_profile_fiber n Is f) <=
            &n * tr_tensor_bits Is`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `W = cartesian_product {j:num | j < n} (\j. Is:B->bool)` THEN
  SUBGOAL_THEN `FINITE (W:(num->B)->bool) /\ CARD W = CARD (Is:B->bool) EXP n`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT; NPRODUCT_CONST; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(W:(num->B)->bool = {})` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `tr_tensor_bits (W:(num->B)->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_BITS_MONO THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[tr_tensor_flat_profile_fiber; GSYM MEMBER_NOT_EMPTY; SUBSET;
                IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_BITS_EQ] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[EXP; LOG_1; REAL_MUL_LZERO] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Is:B->bool = {})` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:num->B) IN W` THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_BITS_EQ; GSYM REAL_OF_NUM_POW; LOG_POW; REAL_OF_NUM_LT; LT_NZ;
    CARD_EQ_0] THEN REAL_ARITH_TAC);;

let TR_TENSOR_FLAT_PROFILE_SUM = prove
 (`!rho s (L:(real^2)layout) (Is:B->bool) t.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Is /\ ~(Is = {}) /\
        ~(tr_tensor_layout_fmt L = {}) /\ tr_tensor_layout_supp L SUBSET s
        ==> ?i. i IN Is /\
                rho L (\x. vsum Is (\i. t i x)) <=
                rho L (t i) *
                &2 rpow (tr_tensor_flat_profile_overhead rho s *
                         tr_tensor_bits Is)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\i:B. (rho:(real^2)layout->(idx->complex)->real) L
                          ((t:B->idx->complex) i)`; `Is:B->bool`]
    TR_TENSOR_FLAT_PROFILE_FINITE_ARGMAX) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `i:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= tr_tensor_flat_profile_overhead rho s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_OVERHEAD_NN]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_LE_OF_WEIGHT THEN
  EXISTS_TAC `s:real^2->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; TR_TENSOR_FLAT_PROFILE_NONNEG; RPOW_POS_LE; REAL_POS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. j < n ==> (f:num->B) j IN Is` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:num->B) IN cartesian_product {j:num | j < n} (\j. Is)` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_flat_profile_weight; REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_NONNEG; TR_TENSOR_LAYOUT_REL_POW; ixpow;
     TR_BASIC_IXPI_EQ_EMPTY];
    ASM_SIMP_TAC[tr_tensor_flat_profile_word; tr_tensor_layout_pow; TR_TENSOR_FLAT_PROFILE_PROD;
      FINITE_NUMSEG_LT] THEN
    MP_TAC(ISPECL [`(rho:(real^2)layout->(idx->complex)->real) L ((t:B->idx->complex) i)`;
                   `{j:num | j < n}`] PRODUCT_CONST) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[PRODUCT_LE; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_TENSOR_FLAT_PROFILE_NONNEG];
    SIMP_TAC[RPOW_POS_LE; REAL_POS];
    ASM_SMT_TAC[RPOW_POW; RPOW_RPOW; RPOW_MONO_LE; REAL_LE_LMUL;
      TR_TENSOR_FLAT_PROFILE_BITS_FIBER_LE]]);;

let tr_tensor_flat_profile_group = new_definition
 `tr_tensor_flat_profile_group (rho:(real^2)layout->(idx->complex)->real)
     L (Is:B->bool) n (t:B->idx->complex) p (a:B->num) =
    sum {f | f IN cartesian_product {j:num | j < n} (\j. Is) /\
             tr_tensor_word_type n f = a}
        (\f. rho (tr_tensor_layout_pow L n) (tr_tensor_flat_profile_word n t f)
             rpow p)`;;

let TR_TENSOR_FLAT_PROFILE_GROUP_NN = prove
 (`!rho (L:(real^2)layout) (Is:B->bool) n t p a.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {})
        ==> &0 <= tr_tensor_flat_profile_group rho L Is n t p a`,
  ASM_SMT_TAC[tr_tensor_flat_profile_group; SUM_POS_LE; RPOW_POS_LE; TR_TENSOR_FLAT_PROFILE_NONNEG;
    TR_TENSOR_LAYOUT_REL_POW; ixpow; TR_BASIC_IXPI_EQ_EMPTY]);;

let TR_TENSOR_FLAT_PROFILE_WORD_EQ = prove
 (`!rho (L:(real^2)layout) (t:B->idx->complex) n (f:num->B) g.
        tr_tensor_flat_profile rho /\ ~(tr_tensor_layout_fmt L = {}) /\
        tr_tensor_word_type n g = tr_tensor_word_type n f
        ==> rho (tr_tensor_layout_pow L n) (tr_tensor_flat_profile_word n t g) =
            rho (tr_tensor_layout_pow L n) (tr_tensor_flat_profile_word n t f)`,
  ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_MONO; TR_TENSOR_FLAT_PROFILE_POW_FMT_NE;
    tr_tensor_flat_profile_word; TR_TENSOR_RES_OF_WORD_TYPE_EQ]);;

let TR_TENSOR_FLAT_PROFILE_GROUP_EQ = prove
 (`!rho s (L:(real^2)layout) (Is:B->bool) n t f.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Is /\
        ~(tr_tensor_layout_fmt L = {}) /\
        f IN cartesian_product {j:num | j < n} (\j. Is) /\
        &0 < tr_tensor_flat_profile_overhead rho s
        ==> tr_tensor_flat_profile_group rho L Is n t
              (inv(tr_tensor_flat_profile_overhead rho s))
              (tr_tensor_word_type n f) =
            tr_tensor_flat_profile_weight rho s L Is n t f rpow
            inv(tr_tensor_flat_profile_overhead rho s)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ov = tr_tensor_flat_profile_overhead rho s` THEN
  ABBREV_TAC `Fb = tr_tensor_flat_profile_fiber n (Is:B->bool) f` THEN
  SUBGOAL_THEN `FINITE (Fb:(num->B)->bool) /\ (f:num->B) IN Fb` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fb" THEN REWRITE_TAC[tr_tensor_flat_profile_fiber; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tr_tensor_flat_profile_group; tr_tensor_flat_profile_weight;
    GSYM tr_tensor_flat_profile_fiber] THEN
  SUBGOAL_THEN
   `sum Fb (\g. (rho:(real^2)layout->(idx->complex)->real)
                  (tr_tensor_layout_pow L n)
                  (tr_tensor_flat_profile_word n (t:B->idx->complex) g) rpow inv ov) =
    sum Fb (\g. rho (tr_tensor_layout_pow L n)
                  (tr_tensor_flat_profile_word n t f) rpow inv ov)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `g:num->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_WORD_EQ THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:num->B) IN Fb` THEN EXPAND_TAC "Fb" THEN
    REWRITE_TAC[tr_tensor_flat_profile_fiber; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST; RPOW_MUL; RPOW_RPOW; REAL_POS;
    REAL_FIELD `&0 < ov ==> (ov * b) * inv ov = b`] THEN
  ASM_SMT_TAC[TR_TENSOR_RPOW_BITS]);;

let TR_TENSOR_FLAT_PROFILE_POW_SUM = prove
 (`!rho (L:(real^2)layout) (Is:B->bool) t p n.
        tr_tensor_flat_profile rho /\ FINITE Is /\
        ~(tr_tensor_layout_fmt L = {})
        ==> sum Is (\i. rho L (t i) rpow p) pow n =
            sum {a:B->num | !i. if i IN Is then a i <= n else a i = 0}
                (\a. tr_tensor_flat_profile_group rho L Is n t p a)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `W = cartesian_product {j:num | j < n} (\j. Is:B->bool)` THEN
  SUBGOAL_THEN `FINITE (W:(num->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_flat_profile_group; SUM_GROUP; SUBSET; FORALL_IN_IMAGE;
    TR_TENSOR_FLAT_PROFILE_WORD_TYPE_IN] THEN
  MP_TAC(ISPECL [`real_ring`; `{j:num | j < n}`; `\j:num. (Is:B->bool)`;
                 `\(j:num) (i:B). (rho:(real^2)layout->(idx->complex)->real) L
                                    ((t:B->idx->complex) i) rpow p`]
    RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; REAL_RING_CLAUSES; IN_UNIV; REAL_RING_SUM; REAL_RING_PRODUCT;
    PRODUCT_CONST; CARD_NUMSEG_LT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `f:num->B` THEN DISCH_TAC THEN
  SIMP_TAC[GSYM RPOW_PRODUCT; FINITE_NUMSEG_LT] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[tr_tensor_flat_profile_word; tr_tensor_layout_pow; TR_TENSOR_FLAT_PROFILE_PROD;
    FINITE_NUMSEG_LT]);;

let TR_TENSOR_FLAT_PROFILE_POW_RPOW_COMM = prove
 (`!x n p. &0 <= x ==> (x rpow p) pow n = (x pow n) rpow p`,
  ASM_SMT_TAC[RPOW_POW; RPOW_RPOW]);;

let TR_TENSOR_FLAT_PROFILE_SUM_LE = prove
 (`!rho s (L:(real^2)layout) (Is:B->bool) t.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Is /\
        ~(tr_tensor_layout_fmt L = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        &0 < tr_tensor_flat_profile_overhead rho s
        ==> rho L (\x. vsum Is (\i. t i x)) rpow
            inv(tr_tensor_flat_profile_overhead rho s) <=
            sum Is (\i. rho L (t i) rpow
                        inv(tr_tensor_flat_profile_overhead rho s))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ov = tr_tensor_flat_profile_overhead rho s` THEN
  ABBREV_TAC `S = sum Is (\i. (rho:(real^2)layout->(idx->complex)->real) L
                               ((t:B->idx->complex) i) rpow inv ov)` THEN
  SUBGOAL_THEN `&0 <= S` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; RPOW_POS_LE; TR_TENSOR_FLAT_PROFILE_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `S = (S rpow ov) rpow inv ov` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_RPOW; REAL_MUL_RINV; REAL_LT_IMP_NZ; RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  MATCH_MP_TAC RPOW_LE2 THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_NONNEG];
    ALL_TAC;
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_LE_OF_WEIGHT THEN
  EXISTS_TAC `s:real^2->bool` THEN ASM_SIMP_TAC[RPOW_POS_LE] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= tr_tensor_flat_profile_weight rho s L (Is:B->bool) n t f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_flat_profile_weight; REAL_LE_MUL; TR_TENSOR_FLAT_PROFILE_NONNEG;
     TR_TENSOR_FLAT_PROFILE_POW_FMT_NE; RPOW_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_flat_profile_weight rho s L (Is:B->bool) n t f =
    (tr_tensor_flat_profile_weight rho s L Is n t f rpow inv ov) rpow ov`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_RPOW; REAL_MUL_LINV; REAL_LT_IMP_NZ; RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_FLAT_PROFILE_GROUP_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_POW_RPOW_COMM] THEN
  EXPAND_TAC "S" THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_POW_SUM] THEN
  MATCH_MP_TAC RPOW_LE2 THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_GROUP_NN; REAL_LT_IMP_LE] THEN
  MP_TAC(ISPECL [`Is:B->bool`; `n:num`] TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
  ASM_REWRITE_TAC[HAS_SIZE; ETA_AX] THEN
  ASM_MESON_TAC[SUM_POS_BOUND; REAL_LE_REFL; TR_TENSOR_FLAT_PROFILE_GROUP_NN;
                TR_TENSOR_FLAT_PROFILE_WORD_TYPE_IN]);;

(* ------------------------------------------------------------------------- *)
(* Direct sums.                                                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_profile_block = new_definition
 `tr_tensor_flat_profile_block (s:real^2->bool) (L:(real^2)layout)
                               (Is:B->bool) (t:B->idx->complex) <=>
    !a i j x y. a IN s /\ i IN Is /\ j IN Is /\
                tr_tensor_layout_rel L a x y /\
                ~(t i x = Cx(&0)) /\ ~(t j y = Cx(&0))
                ==> i = j`;;

let TR_TENSOR_FLAT_PROFILE_BLOCK_EXTRACT = prove
 (`!(s:real^2->bool) (L:(real^2)layout) (M:(real^2)layout) (Is:B->bool) t U
    (Jz:idx->bool) e.
        FINITE s /\ ~(s = {}) /\ FINITE Is /\ FINITE Jz /\
        tr_tensor_flat_profile_block s L Is t /\
        tr_tensor_layout_supp L SUBSET s /\ tr_tensor_layout_supp M SUBSET s /\
        (!j. j IN Jz ==> e j IN Is) /\
        (!j j'. j IN Jz /\ j' IN Jz /\ e j = e j' ==> j = j') /\
        (!j. j IN Jz ==> tr_tensor_layout_res complex_ring L (t (e j)) M U)
        ==> tr_tensor_layout_res complex_ring L (\x. vsum Is (\i. t i x))
              (tr_tensor_layout_prod M (tr_tensor_flat_sh s Jz))
              (tr_tensor_tmul complex_ring U (tr_tensor_shared complex_ring s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_LAYOUT_RES_COMPLEX] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Fk:idx->idx->complex` (LABEL_TAC "Fk") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `?G:idx->real^2->idx->complex.
         !j. j IN (Jz:idx->bool)
            ==> (!a x. a IN (s:real^2->bool) /\
                       x IN tr_tensor_layout_fmt
                              (tr_tensor_layout_prod (L:(real^2)layout) M)
                       ==> G j a x IN ring_carrier complex_ring) /\
                (!a. a IN s ==> tr_tensor_layout_at (tr_tensor_layout_prod L M) a (G j a)) /\
                (!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
                     ==> (Fk:idx->idx->complex) j x = cproduct s (\a. G j a x))`
  (X_CHOOSE_THEN `G:idx->real^2->idx->complex` (LABEL_TAC "G")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `tr_tensor_layout_prod (L:(real^2)layout) M`;
                   `(Fk:idx->idx->complex) j`; `s:real^2->bool`]
      TR_TENSOR_LAYOUT_PURE_FACTOR_NONEMPTY) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD; COMPLEX_RING_PRODUCT];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = \a:real^2. \p:idx.
         if ?z. tr_tensor_layout_rel L a (ixfst p) z /\
                ~((t:B->idx->complex) ((e:idx->B) (ixapp (s:real^2->bool) (ixsnd (ixsnd p)) a)) z =
                  Cx(&0))
         then (G:idx->real^2->idx->complex) (ixapp s (ixsnd (ixsnd p)) a) a
                (ixpair (ixfst p) (ixfst (ixsnd p)))
         else Cx(&0)` THEN
  EXISTS_TAC `\p. cproduct (s:real^2->bool) (\a. (k:real^2->idx->complex) a p)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
    EXISTS_TAC `\p. ring_product complex_ring (s:real^2->bool)
                      (\a. (k:real^2->idx->complex) a p)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[COMPLEX_RING_PRODUCT]] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `a:real^2` THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; tr_tensor_layout_at] THEN
    MAP_EVERY X_GEN_TAC [`p:idx`; `q:idx`] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; tr_tensor_flat_sh;
                 TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_FLAT_PROFILE_ID_UNWIND] THEN
    STRIP_TAC THEN EXPAND_TAC "k" THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq (concl th) &&
      can (find_term ((=) `ixsnd (ixsnd (q:idx))`)) (concl th))) THEN
    ABBREV_TAC `j = ixapp (s:real^2->bool) (ixsnd (ixsnd p)) a` THEN
    SUBGOAL_THEN `(j:idx) IN Jz` ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(G:idx->real^2->idx->complex) j a (ixpair (ixfst p) (ixfst (ixsnd p))) =
      G j a (ixpair (ixfst q) (ixfst (ixsnd q)))`
    SUBST1_TAC THENL
     [USE_THEN "G" (MP_TAC o C MATCH_MP (ASSUME `(j:idx) IN Jz`)) THEN
      DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `(a:real^2) IN s`) o
                 CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[tr_tensor_layout_at] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
        TR_BASIC_IXPROD_FST_SND];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_TRANS; TR_TENSOR_LAYOUT_SYMM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; tr_tensor_flat_sh; TR_TENSOR_LAYOUT_REL_SHARED] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY X_GEN_TAC [`y:idx`; `w:idx`] THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_TENSORS_COMPLEX; TR_BASIC_IXPAIR] THEN
  X_CHOOSE_TAC `b:real^2`
   (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY] (ASSUME `~(s:real^2->bool = {})`)) THEN
  ABBREV_TAC `jb = ixapp (s:real^2->bool) w b` THEN
  SUBGOAL_THEN `(jb:idx) IN Jz` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x i a. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\ i IN (Is:B->bool) /\ a IN s /\
            ~(i = (e:idx->B) (ixapp (s:real^2->bool) w a))
            ==> (t:B->idx->complex) i x *
                cproduct s (\a. (k:real^2->idx->complex) a (ixpair x (ixpair y w))) =
                Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(t:B->idx->complex) i x = Cx(&0)` THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; CPRODUCT_EQ_0] THEN EXISTS_TAC `a:real^2` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "k" THEN ASM_SMT_TAC[TR_BASIC_IXPAIR;
      tr_tensor_flat_profile_block; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `vsum (tr_tensor_layout_fmt (L:(real^2)layout)) (\x. (t:B->idx->complex)
    ((e:idx->B) jb) x * cproduct (s:real^2->bool) (\a. (k:real^2->idx->complex) a (ixpair x (ixpair
    y w))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
    SUBGOAL_THEN
     `vsum (Is:B->bool) (\i. (t:B->idx->complex) i x *
            cproduct (s:real^2->bool) (\a. (k:real^2->idx->complex) a (ixpair x (ixpair y w)))) =
      vsum Is (\i. if i = (e:idx->B) jb
                   then t (e jb) x * cproduct s (\a. k a (ixpair x (ixpair y w)))
                   else vec 0)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; COMPLEX_VEC_0];
      ASM_SIMP_TAC[VSUM_DELTA]]] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_RID] THEN
      USE_THEN "Fk" (fun th -> ASM_SIMP_TAC[]) THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `(t:B->idx->complex) ((e:idx->B) jb) x = Cx(&0)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN AP_TERM_TAC THEN
      USE_THEN "G" (MP_TAC o C MATCH_MP (ASSUME `(jb:idx) IN Jz`)) THEN
      DISCH_THEN(MP_TAC o SPEC `ixpair x y` o CONJUNCT2 o CONJUNCT2) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `a:real^2` THEN DISCH_TAC THEN
      EXPAND_TAC "k" THEN ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_REFL];
    ASM_SMT_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0; VSUM_EQ_0; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST]]);;

let TR_TENSOR_FLAT_PROFILE_WORD_BLOCK = prove
 (`!s (L:(real^2)layout) (Is:B->bool) t n.
        tr_tensor_flat_profile_block s L Is t
        ==> tr_tensor_flat_profile_block s (tr_tensor_layout_pow L n)
              (cartesian_product {j:num | j < n} (\j. Is))
              (tr_tensor_flat_profile_word n t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_profile_block] THEN
  DISCH_THEN(LABEL_TAC "B") THEN
  MAP_EVERY X_GEN_TAC [`a:real^2`; `g:num->B`; `h:num->B`; `x:idx`; `y:idx`] THEN
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; tr_tensor_flat_profile_word; TR_TENSOR_TENSORS_COMPLEX;
    FINITE_NUMSEG_LT; CPRODUCT_EQ_0; NOT_EXISTS_THM; IN_ELIM_THM] THEN
  ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS; IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_FLAT_PROFILE_WEIGHT_LE = prove
 (`!rho s (L:(real^2)layout) (Is:B->bool) t n f.
        tr_tensor_flat_profile rho /\ FINITE s /\ ~(s = {}) /\ FINITE Is /\
        ~(tr_tensor_layout_fmt L = {}) /\
        tr_tensor_flat_profile_block s L Is t /\
        tr_tensor_layout_supp L SUBSET s /\
        f IN cartesian_product {j:num | j < n} (\j. Is)
        ==> tr_tensor_flat_profile_weight rho s L Is n t f <=
            rho L (\x. vsum Is (\i. t i x)) pow n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Fb = tr_tensor_flat_profile_fiber n (Is:B->bool) f` THEN
  ABBREV_TAC `W = cartesian_product {j:num | j < n} (\j. Is:B->bool)` THEN
  SUBGOAL_THEN `FINITE (W:(num->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Fb:(num->B)->bool) SUBSET W /\ (f:num->B) IN Fb /\
                (!g. g IN Fb ==> tr_tensor_word_type n g = tr_tensor_word_type n f)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fb" THEN
    REWRITE_TAC[tr_tensor_flat_profile_fiber; SUBSET; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Fb:(num->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `Fb:(num->B)->bool` TR_TENSOR_ENUM_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:idx->num->B`) THEN
  SUBGOAL_THEN `FINITE (ixnums (CARD (Fb:(num->B)->bool))) /\
                ~(ixnums (CARD Fb) = {}) /\
                tr_tensor_bits (ixnums (CARD Fb)) = tr_tensor_bits Fb`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; CARD_EQ_0;
     TR_TENSOR_FLAT_PROFILE_BITS_CARD; TR_BASIC_CARD_IXNUMS];
    ALL_TAC] THEN
  ABBREV_TAC `Jz = ixnums (CARD (Fb:(num->B)->bool))` THEN
  ASM_REWRITE_TAC[tr_tensor_flat_profile_weight] THEN
  UNDISCH_THEN `tr_tensor_bits (Jz:idx->bool) = tr_tensor_bits (Fb:(num->B)->bool)` (SUBST1_TAC o
    SYM) THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_PROFILE_SH_EQ_EXP] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
    MATCH_MP TR_TENSOR_FLAT_PROFILE_POW_FMT_NE) THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_PROFILE_MUL; TR_TENSOR_FLAT_PROFILE_SH_FMT_NE] THEN
  TRANS_TAC REAL_LE_TRANS `rho (tr_tensor_layout_pow (L:(real^2)layout) n) (\x. vsum
    (W:(num->B)->bool) (\g. tr_tensor_flat_profile_word n (t:B->idx->complex) g x)):real` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_MONO THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPROD_EQ_EMPTY;
                   TR_TENSOR_FLAT_PROFILE_SH_FMT_NE];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_BLOCK_EXTRACT THEN
    EXISTS_TAC `e:idx->num->B` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN `tr_tensor_layout_supp (tr_tensor_layout_pow (L:(real^2)layout) n)
                  SUBSET s` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[TR_TENSOR_LAYOUT_SUPP_POW; SUBSET_TRANS]; ALL_TAC] THEN
    UNDISCH_TAC `BIJ (e:idx->num->B) Jz Fb` THEN
    REWRITE_TAC[BIJ; INJ] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "W" THEN ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_WORD_BLOCK];
      ASM SET_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[tr_tensor_flat_profile_word; TR_TENSOR_RES_OF_WORD_TYPE_EQ]];
    ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_PROFILE_POW] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_CONGR THEN
    ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_POW_WORDS]]);;

let TR_TENSOR_FLAT_PROFILE_DIRECT = prove
 (`!rho s (L:(real^2)layout) (Is:B->bool) t.
        tr_tensor_flat_profile rho /\ FINITE s /\ ~(s = {}) /\ FINITE Is /\
        ~(tr_tensor_layout_fmt L = {}) /\
        tr_tensor_flat_profile_block s L Is t /\
        tr_tensor_layout_supp L SUBSET s /\
        &0 < tr_tensor_flat_profile_overhead rho s
        ==> rho L (\x. vsum Is (\i. t i x)) rpow
            inv(tr_tensor_flat_profile_overhead rho s) =
            sum Is (\i. rho L (t i) rpow
                        inv(tr_tensor_flat_profile_overhead rho s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_SUM_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_LE_OF_SLOW THEN
  MAP_EVERY EXISTS_TAC [`Is:B->bool`; `&1`] THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS; REAL_MUL_LID; TR_TENSOR_FLAT_PROFILE_NONNEG] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`Is:B->bool`; `n:num`] TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) ASSUME_TAC) THEN
  ASM_SIMP_TAC[TR_TENSOR_RPOW_BITS; TR_TENSOR_FLAT_PROFILE_POW_SUM] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[GSYM SUM_CONST] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:B->num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `?f:num->B. f IN cartesian_product {j:num | j < n} (\j. Is) /\
                            tr_tensor_word_type n f = a`
  THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_GROUP_EQ; TR_TENSOR_FLAT_PROFILE_POW_RPOW_COMM; RPOW_LE2;
     REAL_LE_INV_EQ; tr_tensor_flat_profile_weight; REAL_LE_MUL; RPOW_POS_LE;
     TR_TENSOR_FLAT_PROFILE_NONNEG; TR_TENSOR_LAYOUT_REL_POW; ixpow; TR_BASIC_IXPI_EQ_EMPTY;
     TR_TENSOR_FLAT_PROFILE_WEIGHT_LE];
    REWRITE_TAC[tr_tensor_flat_profile_group] THEN
    SUBGOAL_THEN
     `{f:num->B | f IN cartesian_product {j:num | j < n} (\j. Is) /\
                  tr_tensor_word_type n f = a} = {}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CLAUSES; REAL_POW_LE; RPOW_POS_LE; TR_TENSOR_FLAT_PROFILE_NONNEG]]);;

(* ------------------------------------------------------------------------- *)
(* Dropping labels: pushforward restrictions.                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_flat_push = new_definition
 `tr_tensor_flat_push (k:A ring) (L:(real^2)layout) (TT:idx->A)
                      (M:(real^2)layout) (U:idx->A) <=>
    ?f. tr_tensor_layout_local L M f /\
        !g. (!y. y IN tr_tensor_layout_fmt M ==> g y IN ring_carrier k)
            ==> ring_sum k (tr_tensor_layout_fmt L)
                  (\x. ring_mul k (TT x) (g (f x))) =
                ring_sum k (tr_tensor_layout_fmt M) (\y. ring_mul k (U y) (g y))`;;

let TR_TENSOR_FLAT_PUSH_FORMULA = prove
 (`!(k:A ring) (L:(real^2)layout) TT M U.
        tr_tensor_flat_push k L TT M U /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k)
        ==> ?f. tr_tensor_layout_local L M f /\
                !y. y IN tr_tensor_layout_fmt M
                    ==> U y = ring_sum k (tr_tensor_layout_fmt L)
                                (\x. ring_mul k (TT x)
                                       (if f x = y then ring_1 k
                                        else ring_0 k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_flat_push] THEN STRIP_TAC THEN
  EXISTS_TAC `f:idx->idx` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\z:idx. if z = y then ring_1 k else ring_0 (k:A ring)`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sum k (tr_tensor_layout_fmt (M:(real^2)layout))
      (\z. ring_mul k ((U:idx->A) z) (if z = y then ring_1 k else ring_0 k)) =
    ring_sum k (tr_tensor_layout_fmt M)
      (\z. if z = y then U y else ring_0 k)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let TR_TENSOR_FLAT_PUSH_RES = prove
 (`!(k:A ring) (L:(real^2)layout) TT M U.
        tr_tensor_flat_push k L TT M U /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k)
        ==> tr_tensor_layout_res k L TT M U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_FLAT_PUSH_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:idx->idx` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_layout_res] THEN
  EXISTS_TAC `\p. if (f:idx->idx) (ixfst p) = ixsnd p then ring_1 k
                  else ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_SND; TR_TENSOR_LAYOUT_LOCAL_COMP;
    TR_TENSOR_LAYOUT_LOCAL_FST]);;

let TR_TENSOR_FLAT_PUSH_SH_DROP = prove
 (`!(k:A ring) s t Iz.
        FINITE s /\ t SUBSET s /\ ~(t = {}) /\ FINITE Iz
        ==> tr_tensor_flat_push k (tr_tensor_flat_sh s Iz)
              (tr_tensor_shared k s) (tr_tensor_flat_sh t Iz)
              (tr_tensor_shared k t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (t:real^2->bool) /\ ~(s:real^2->bool = {})`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET; SUBSET_EMPTY]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_flat_push] THEN
  EXISTS_TAC `\x. ixfun (t:real^2->bool) (\i. ixapp (s:real^2->bool) x i)` THEN
  ASM_SIMP_TAC[tr_tensor_flat_sh; TR_TENSOR_LAYOUT_REL_SHARED;
               tr_tensor_layout_local; TR_TENSOR_FLAT_PROFILE_ID_UNWIND] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    ALL_TAC] THEN
  X_GEN_TAC `g:idx->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:real^2->bool`; `Iz:idx->bool`;
                 `\x. (g:idx->A) (ixfun (t:real^2->bool)
                                   (\i. ixapp (s:real^2->bool) x i))`]
    TR_TENSOR_LAYOUT_SUM_SHARED_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:real^2->bool`; `Iz:idx->bool`; `g:idx->A`]
    TR_TENSOR_LAYOUT_SUM_SHARED_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN]);;

let TR_TENSOR_FLAT_PUSH_WIRE_MUL = prove
 (`!(k:A ring) Iz g.
        FINITE Iz /\
        (!x y. x IN Iz /\ y IN Iz ==> g (ixpair x y) IN ring_carrier k)
        ==> ring_sum k (ixprod Iz Iz)
              (\p. ring_mul k (tr_tensor_wire k p) (g p)) =
            ring_sum k Iz (\i. g (ixpair i i))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    lhand o snd) THEN
  ASM_SIMP_TAC[TR_TENSOR_WIRE_APPLY] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_0; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum k Iz (\y. ring_mul k (if x = y then ring_1 k else ring_0 k)
                         ((g:idx->A) (ixpair x y))) =
    ring_sum k Iz (\y. if y = x then g (ixpair x x) else ring_0 k)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let TR_TENSOR_FLAT_PUSH_SH_WIRE = prove
 (`!(k:A ring) s a b Iz.
        FINITE s /\ a IN s /\ b IN s /\ FINITE Iz
        ==> tr_tensor_flat_push k (tr_tensor_flat_sh s Iz)
              (tr_tensor_shared k s) (tr_tensor_layout_wire a b Iz)
              (tr_tensor_wire k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s:real^2->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_flat_push] THEN
  EXISTS_TAC `\x. ixpair (ixapp (s:real^2->bool) x a) (ixapp s x b)` THEN
  ASM_SIMP_TAC[tr_tensor_flat_sh; TR_TENSOR_LAYOUT_REL_SHARED;
               tr_tensor_layout_local; TR_TENSOR_FLAT_PROFILE_ID_UNWIND;
               tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
               TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_IXPAIR;
               TR_BASIC_IXPAIR_IN_IXPROD] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUM_SHARED_MUL; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_TENSOR_FLAT_PROFILE_IXAPP_CONST; TR_BASIC_IXAPP_IXFUN; TR_TENSOR_FLAT_PUSH_WIRE_MUL]);;

let TR_TENSOR_FLAT_PUSH_WIRE_SH = prove
 (`!(k:A ring) a b Iz.
        FINITE Iz
        ==> tr_tensor_flat_push k (tr_tensor_layout_wire a b Iz)
              (tr_tensor_wire k) (tr_tensor_flat_sh {a,b} Iz)
              (tr_tensor_shared k {a,b})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {a:real^2,b} /\ ~({a:real^2,b} = {})` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_flat_push] THEN
  EXISTS_TAC `\p. ixfun {a:real^2,b}
                    (\i. if i = a then ixfst p else ixsnd p)` THEN
  ASM_SIMP_TAC[tr_tensor_flat_sh; TR_TENSOR_LAYOUT_REL_SHARED;
               tr_tensor_layout_local; TR_TENSOR_FLAT_PROFILE_ID_UNWIND;
               tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
               TR_TENSOR_LAYOUT_REL_ATOM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN];
    ALL_TAC] THEN
  X_GEN_TAC `g:idx->A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUM_SHARED_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `Iz:idx->bool`;
                 `\p. (g:idx->A) (ixfun {a:real^2,b}
                                   (\i. if i = a then ixfst p else ixsnd p))`]
    TR_TENSOR_FLAT_PUSH_WIRE_MUL) THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR; COND_ID] THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI]);;

(* ------------------------------------------------------------------------- *)
(* Overheads, wires, the TP upper bound.                                     *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_FLAT_PROFILE_OVERHEAD_SUBSINGLETON = prove
 (`!rho s.
        tr_tensor_flat_profile rho /\ FINITE s /\ CARD s <= 1
        ==> tr_tensor_flat_profile_overhead rho s = &0`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC TR_TENSOR_FLAT_UPG_IXNUMS2 THEN
  SUBGOAL_THEN
   `(rho:(real^2)layout->(idx->complex)->real)
      (tr_tensor_flat_sh s (ixnums 2)) (tr_tensor_shared complex_ring s) = &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_LE_ONE THEN
      ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_SH_FMT_NE] THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
      EXISTS_TAC `\x:idx. Cx(&1)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES; IN_UNIV];
        ALL_TAC] THEN
      ASM_SMT_TAC[TR_TENSOR_SHARED_APPLY; COMPLEX_RING_CLAUSES; CARD_LE_1];
      ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_ONE_LE; TR_TENSOR_FLAT_PROFILE_SHARED_NE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_flat_profile_overhead; tr_tensor_flat_profile_sh_price;
    tr_tensor_flat_profile_log; LOG_1]);;

let TR_TENSOR_FLAT_PROFILE_WIRE_EQ = prove
 (`!rho a b Iz.
        tr_tensor_flat_profile rho /\ FINITE Iz /\ ~(Iz = {})
        ==> rho (tr_tensor_layout_wire a b Iz) (tr_tensor_wire complex_ring) =
            &2 rpow (tr_tensor_flat_profile_overhead rho {a,b} *
                     tr_tensor_bits Iz)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_FLAT_PROFILE_SH_EQ_EXP; FINITE_INSERT; FINITE_EMPTY;
    GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_MONO THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IXPROD_EQ_EMPTY;
    TR_TENSOR_FLAT_PROFILE_SH_FMT_NE; TR_TENSOR_FLAT_PUSH_RES;
    TR_TENSOR_FLAT_PUSH_WIRE_SH; TR_TENSOR_FLAT_PUSH_SH_WIRE; COMPLEX_RING_CLAUSES; FINITE_INSERT;
      FINITE_EMPTY]);;

let tr_tensor_flat_profile_good = new_definition
 `tr_tensor_flat_profile_good (rho:(real^2)layout->(idx->complex)->real) <=>
    !a b. tr_tensor_flat_profile_overhead rho {a,b} <= dist(a,b)`;;

let tr_tensor_flat_profile_tight = new_definition
 `tr_tensor_flat_profile_tight (rho:(real^2)layout->(idx->complex)->real) <=>
    !a b. tr_tensor_flat_profile_overhead rho {a,b} = dist(a,b)`;;

let TR_TENSOR_FLAT_PROFILE_BOUND_SUM = prove
 (`!rho s (L:(real^2)layout) (Is:B->bool) TT p.
        tr_tensor_flat_profile rho /\ FINITE s /\ FINITE Is /\
        ~(tr_tensor_layout_fmt L = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        (!i. i IN Is ==> rho L (TT i) <= &2 rpow p)
        ==> rho L (\x. vsum Is (\i. TT i x)) <=
            &2 rpow (p + tr_tensor_flat_profile_overhead rho s *
                         tr_tensor_bits Is)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `Is:B->bool = {}` THENL
   [ASM_SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; TR_TENSOR_FLAT_PROFILE_ZERO; RPOW_POS_LE; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rho:(real^2)layout->(idx->complex)->real`; `s:real^2->bool`;
                 `L:(real^2)layout`; `Is:B->bool`; `TT:B->idx->complex`]
    TR_TENSOR_FLAT_PROFILE_SUM) THEN
  ASM_SMT_TAC[REAL_LE_TRANS; RPOW_ADD; REAL_LE_RMUL; RPOW_POS_LE]);;

let TR_TENSOR_FLAT_PROFILE_TIGHT_GOOD = prove
 (`!rho. tr_tensor_flat_profile_tight rho ==> tr_tensor_flat_profile_good rho`,
  SIMP_TAC[tr_tensor_flat_profile_tight; tr_tensor_flat_profile_good;
           REAL_LE_REFL]);;

let TR_TENSOR_FLAT_PROFILE_GOOD_SUPPLY = prove
 (`!rho (L:(real^2)layout) TT p.
        tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_good rho /\
        ~(tr_tensor_layout_fmt L = {}) /\ tr_tensor_supply dist L TT p
        ==> rho L TT <= &2 rpow p`,
  REWRITE_TAC[tr_tensor_supply; tr_tensor_flat_profile_good] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `W:(real^2)wires` TR_TENSOR_WIRES_VALID) THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(rho:(real^2)layout->(idx->complex)->real) (tr_tensor_wires_layout
    (W:(real^2)wires)) (tr_tensor_wires_tensor complex_ring W)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_MONO; tr_tensor_wires_layout; TR_TENSOR_LAYOUT_REL_PI;
     TR_BASIC_IXPI_EQ_EMPTY; TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IXPROD_EQ_EMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_wires_layout; tr_tensor_wires_tensor; TR_TENSOR_FLAT_PROFILE_PROD;
    TR_TENSOR_FLAT_PROFILE_WIRE_EQ; TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IXPROD_EQ_EMPTY] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 rpow (tr_tensor_wires_cost (dist:real^2#real^2->real) (W:(real^2)wires))` THEN
  ASM_SMT_TAC[tr_tensor_wires_cost; TR_TENSOR_PRICE_SUMS_RPOW_SUM_LEMMA; PRODUCT_LE; RPOW_POS_LE;
    RPOW_MONO_LE; REAL_LE_RMUL; TR_TENSOR_BITS_NONNEG]);;

let TR_TENSOR_FLAT_PROFILE_GOOD_TP = prove
 (`!rho (L:(real^2)layout) TT p.
        tr_tensor_flat_profile rho /\ tr_tensor_flat_profile_good rho /\
        ~(tr_tensor_layout_fmt L = {}) /\ tr_tensor_tp dist L TT p
        ==> rho L TT <= &2 rpow p`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = tr_tensor_layout_supp (L:(real^2)layout)` THEN
  SUBGOAL_THEN `FINITE (s:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP]; ALL_TAC] THEN
  ABBREV_TAC `ov = tr_tensor_flat_profile_overhead rho s` THEN
  SUBGOAL_THEN `&0 <= ov` ASSUME_TAC THENL
   [EXPAND_TAC "ov" THEN ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_OVERHEAD_NN];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_LE_OF_EPS THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (&1 + ov)` o REWRITE_RULE[tr_tensor_tp]) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`)) THEN
  REWRITE_TAC[ARITH_RULE `N <= N + 1`; tr_tensor_short_supply] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `U:idx->idx->complex`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `n = N + 1` THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `n:num` THEN
  CONJ_TAC THENL [EXPAND_TAC "n" THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS; GSYM TR_TENSOR_FLAT_PROFILE_POW] THEN
  SUBGOAL_THEN
   `(rho:(real^2)layout->(idx->complex)->real)
      (tr_tensor_layout_pow L n) (tr_tensor_tpow complex_ring TT n) =
    rho (tr_tensor_layout_pow L n) (\x. vsum J (\i. (U:idx->idx->complex) i x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_CONGR THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 rpow ((p + e / (&1 + ov)) * &n + ov * tr_tensor_bits (J:idx->bool))` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "ov" THEN MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_BOUND_SUM THEN
    ASM_SMT_TAC[TR_TENSOR_FLAT_PROFILE_POW_FMT_NE; TR_TENSOR_LAYOUT_SUPP_POW;
      TR_TENSOR_FLAT_PROFILE_GOOD_SUPPLY];
    ALL_TAC] THEN
  SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_POS] THEN
  MATCH_MP_TAC RPOW_MONO_LE THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_bits (J:idx->bool) <= e / (&1 + ov) * &n` MP_TAC THENL
   [ASM_SMT_TAC[tr_tensor_bits; REAL_LE_MUL; REAL_LE_DIV; TR_TENSOR_BITS_LE_IFF];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`ov:real`; `tr_tensor_bits (J:idx->bool)`;
                `e / (&1 + ov) * &n`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ov * e / (&1 + ov) * &n + e / (&1 + ov) * &n = e * &n` MP_TAC THENL
   [UNDISCH_TAC `&0 <= ov` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REAL_ARITH_TAC);;
