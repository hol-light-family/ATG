(* ========================================================================= *)
(* The basic tensor price calculus (sizes, wire networks, exact supply,      *)
(* short sums, rules for the price bound tr_tensor_tp, widths, sums of       *)
(* restrictions of a common resource).                                       *)
(*                                                                           *)
(* Conventions as in Tensor/tr_tensor_price.ml: an explicit distance         *)
(* d : S # S -> real (d = dist at the plane real^2), complex coefficients    *)
(* (complex multiplication, vsum, cproduct), formats finite by the layout    *)
(* type, so that no statement has a finiteness hypothesis on a format.       *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - TR_TENSOR_BITS_EQ, TR_TENSOR_BITS_LE_IFF, TR_TENSOR_RPOW_BITS need a    *)
(*   nonempty finite set (log 0 is unspecified); TR_TENSOR_BITS_BOOL is      *)
(*   stated for (:bool) and for any set of size 2; TR_TENSOR_BITS_FUN is     *)
(*   stated for the pi format ixpi J (\i. Y) (and for powers ixpow),         *)
(*   TR_TENSOR_BITS_PROD for ixprod and for CROSS;                           *)
(* - tr_tensor_wires_map, tr_tensor_wires_empty, tr_tensor_wires_single,     *)
(*   tr_tensor_wires_append are built with tr_tensor_wires_mk;               *)
(*   tr_tensor_wires_append tags edges with ixinl, ixinr and eliminates      *)
(*   with ixcase; tr_tensor_wires_join builds the code of the joined index;  *)
(* - TR_TENSOR_SUPPLY_MAP, TR_TENSOR_SHORT_SUPPLY_MAP, TR_TENSOR_TP_MAP take *)
(*   two distances d, d';                                                    *)
(* - tensors are compared on formats (TR_TENSOR_TP_CONGR and so on);         *)
(* - TR_TENSOR_TP_ZERO is for the zero tensor (\x. Cx(&0));                  *)
(*   TR_TENSOR_TP_SMUL for (\x. c * TT x);                                   *)
(* - TR_TENSOR_WIDTH_TP is for index sets of any type (the definition        *)
(*   tr_tensor_width has index sets of idx);                                 *)
(* - TR_TENSOR_TP_SUM_RES is for an index set J of any type.                 *)
(* Arithmetic priority: real (prioritize_real).                              *)
(* ========================================================================= *)
(* Pruned for this repository: 89 of the 95 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
needs "Tensor/tr_tensor_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Size.                                                                     *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_BITS_NONNEG = prove
 (`!X:A->bool. &0 <= tr_tensor_bits X`,
  ASM_SMT_TAC[tr_tensor_bits; REAL_LE_DIV; LOG_POS; CARD_EQ_0]);;

let TR_TENSOR_BITS_LEMMA = prove
 (`&0 < log(&2) /\ &2 rpow (&0) = &1 /\
   !(X:A->bool). FINITE X /\ ~(X = {}) ==> &0 < &(CARD X)`,
  SIMP_TAC[LOG_POS_LT; REAL_ARITH `&1 < &2`; RPOW_0; REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0]);;

let TR_TENSOR_BITS_CONGR = prove
 (`!(f:A->B) X Y. BIJ f X Y ==> tr_tensor_bits X = tr_tensor_bits Y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Y = IMAGE (f:A->B) X` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_bits; IMAGE_EQ_EMPTY; FINITE_IMAGE_INJ_EQ; CARD_IMAGE_INJ]);;

let TR_TENSOR_BITS_EQ = prove
 (`!X:A->bool. FINITE X /\ ~(X = {})
               ==> tr_tensor_bits X = log(&(CARD X)) / log(&2)`,
  SIMP_TAC[tr_tensor_bits]);;

let TR_TENSOR_BITS_LE_IFF = prove
 (`!(X:A->bool) r.
     FINITE X /\ ~(X = {})
     ==> (tr_tensor_bits X <= r <=> &(CARD X) <= &2 rpow r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_BITS_EQ] THEN
  MP_TAC TR_TENSOR_BITS_LEMMA THEN ASM_SMT_TAC[LOG_MONO_LE; REAL_EXP_POS_LT; LOG_EXP;
    rpow; REAL_LE_LDIV_EQ]);;

let TR_TENSOR_RPOW_BITS = prove
 (`!X:A->bool. FINITE X /\ ~(X = {})
               ==> &2 rpow (tr_tensor_bits X) = &(CARD X)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_BITS_EQ] THEN
  MP_TAC TR_TENSOR_BITS_LEMMA THEN ASM_SMT_TAC[rpow; REAL_DIV_RMUL; EXP_LOG]);;

let TR_TENSOR_CARD_LE_RPOW_BITS = prove
 (`!X:A->bool. FINITE X ==> &(CARD X) <= &2 rpow (tr_tensor_bits X)`,
  ASM_SMT_TAC[tr_tensor_bits; CARD_CLAUSES; TR_TENSOR_BITS_LEMMA; TR_TENSOR_RPOW_BITS]);;

let TR_TENSOR_BITS_SUBSINGLETON = prove
 (`!X:A->bool. (!x y. x IN X /\ y IN X ==> x = y) ==> tr_tensor_bits X = &0`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `X:A->bool = {}` THEN
  ASM_REWRITE_TAC[tr_tensor_bits] THEN
  SUBGOAL_THEN `?a:A. X = {a}` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SIMP_TAC[FINITE_SING; CARD_SING; LOG_1; real_div; REAL_MUL_LZERO]);;

let TR_TENSOR_BITS_SIZE2_LEMMA = prove
 (`!X:A->bool. X HAS_SIZE 2 ==> tr_tensor_bits X = &1`,
  ASM_SMT_TAC[HAS_SIZE; CARD_CLAUSES; TR_TENSOR_BITS_EQ; REAL_DIV_REFL;
    TR_TENSOR_BITS_LEMMA]);;

let TR_TENSOR_BITS_BOOL = prove
 (`tr_tensor_bits (:bool) = &1 /\
   !X:A->bool. X HAS_SIZE 2 ==> tr_tensor_bits X = &1`,
  ASM_SMT_TAC[TR_TENSOR_BITS_SIZE2_LEMMA; HAS_SIZE; FINITE_BOOL; CARD_BOOL]);;

let TR_TENSOR_BITS_FUN_LEMMA = prove
 (`!(J:B->bool) Y.
      FINITE J ==> tr_tensor_bits (ixpi J (\i. Y)) = &(CARD J) * tr_tensor_bits Y`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `J:B->bool = {}` THENL
   [ASM_REWRITE_TAC[TR_BASIC_IXPI_EMPTY; CARD_CLAUSES; REAL_MUL_LZERO] THEN
    MATCH_MP_TAC TR_TENSOR_BITS_SUBSINGLETON THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `Y:idx->bool = {}` THENL
   [ASM_SMT_TAC[TR_BASIC_IXPI_EQ_EMPTY; tr_tensor_bits];
    ALL_TAC] THEN
  ASM_CASES_TAC `FINITE (Y:idx->bool)` THENL
   [ASM_SIMP_TAC[TR_TENSOR_BITS_EQ; TR_BASIC_CARD_IXPI; NPRODUCT_CONST;
                 GSYM REAL_OF_NUM_POW; TR_BASIC_FINITE_IXPI; TR_BASIC_IXPI_EQ_EMPTY] THEN
    MP_TAC(ISPEC `Y:idx->bool` (CONJUNCT2(CONJUNCT2 TR_TENSOR_BITS_LEMMA))) THEN
    ASM_SIMP_TAC[LOG_POW] THEN DISCH_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~FINITE (ixpi J (\i:B. Y))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~FINITE (Y:idx->bool)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `j0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\x. ixapp J x (j0:B)) (ixpi J (\i:B. Y))` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
    EXISTS_TAC `ixfun J (\i:B. a:idx)` THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_IN_IXPI];
    ASM_REWRITE_TAC[tr_tensor_bits; REAL_MUL_RZERO]]);;

let TR_TENSOR_BITS_FUN = prove
 (`(!(J:B->bool) Y.
      FINITE J ==> tr_tensor_bits (ixpi J (\i. Y)) = &(CARD J) * tr_tensor_bits Y) /\
   (!Y n. tr_tensor_bits (ixpow Y n) = &n * tr_tensor_bits Y)`,
  ASM_SIMP_TAC[TR_TENSOR_BITS_FUN_LEMMA; ixpow; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let TR_TENSOR_BITS_PROD = prove
 (`(!X Y. FINITE X /\ FINITE Y /\ ~(X = {}) /\ ~(Y = {})
          ==> tr_tensor_bits (ixprod X Y) = tr_tensor_bits X + tr_tensor_bits Y) /\
   (!(X:A->bool) (Y:B->bool).
          FINITE X /\ FINITE Y /\ ~(X = {}) /\ ~(Y = {})
          ==> tr_tensor_bits (X CROSS Y) = tr_tensor_bits X + tr_tensor_bits Y)`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_BITS_EQ; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
    TR_BASIC_CARD_IXPROD; FINITE_CROSS; CROSS_EQ_EMPTY; CARD_CROSS; GSYM REAL_OF_NUM_MUL;
    LOG_MUL; TR_TENSOR_BITS_LEMMA] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Wires.                                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wires_map = new_definition
 `tr_tensor_wires_map (W:(S)wires) (f:S->S') =
    tr_tensor_wires_mk (tr_tensor_wires_e W)
      (\i. f (tr_tensor_wires_src W i)) (\i. f (tr_tensor_wires_dst W i))
      (tr_tensor_wires_alphabet W)`;;

let TR_TENSOR_WIRES_MAP_LEMMA = prove
 (`!(W:(S)wires) (f:S->S').
     tr_tensor_wires_e (tr_tensor_wires_map W f) = tr_tensor_wires_e W /\
     tr_tensor_wires_src (tr_tensor_wires_map W f) =
       (\i. f (tr_tensor_wires_src W i)) /\
     tr_tensor_wires_dst (tr_tensor_wires_map W f) =
       (\i. f (tr_tensor_wires_dst W i)) /\
     tr_tensor_wires_alphabet (tr_tensor_wires_map W f) =
       tr_tensor_wires_alphabet W`,
  ASM_SMT_TAC[tr_tensor_wires_map; TR_TENSOR_WIRES_MK; TR_TENSOR_WIRES_VALID]);;

let TR_TENSOR_WIRES_LAYOUT_MAP = prove
 (`!(W:(S)wires) (f:S->S').
     tr_tensor_wires_layout (tr_tensor_wires_map W f) =
     tr_tensor_layout_map (tr_tensor_wires_layout W) f`,
  ASM_SMT_TAC[tr_tensor_wires_layout; TR_TENSOR_WIRES_MAP_LEMMA; TR_TENSOR_LAYOUT_MAP_PI;
    TR_TENSOR_WIRES_VALID; TR_TENSOR_LAYOUT_PI_EQ; tr_tensor_layout_wire;
    TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_MAP_ATOM]);;

let TR_TENSOR_WIRES_COST_MAP_LE = prove
 (`!(d:S#S->real) (d':S'#S'->real) W f c.
     (!s t. d'(f s,f t) <= c * d(s,t))
     ==> tr_tensor_wires_cost d' (tr_tensor_wires_map W f) <=
         c * tr_tensor_wires_cost d W`,
  ASM_SMT_TAC[tr_tensor_wires_cost; TR_TENSOR_WIRES_MAP_LEMMA; SUM_LMUL;
    TR_TENSOR_WIRES_VALID; SUM_LE; REAL_MUL_ASSOC; REAL_LE_RMUL; TR_TENSOR_BITS_NONNEG]);;

let tr_tensor_wires_empty = new_definition
 `tr_tensor_wires_empty:(S)wires =
    tr_tensor_wires_mk {} (\i. ARB) (\i. ARB) (\i. {ixunit})`;;

let tr_tensor_wires_single = new_definition
 `tr_tensor_wires_single (s:S) (t:S) (X:idx->bool) =
    tr_tensor_wires_mk {ixunit} (\i. s) (\i. t) (\i. X)`;;

let TR_TENSOR_WIRES_SINGLE = prove
 (`!(s:S) t X.
     FINITE X /\ ~(X = {})
     ==> tr_tensor_wires_e (tr_tensor_wires_single s t X) = {ixunit} /\
         tr_tensor_wires_src (tr_tensor_wires_single s t X) = (\i. s) /\
         tr_tensor_wires_dst (tr_tensor_wires_single s t X) = (\i. t) /\
         tr_tensor_wires_alphabet (tr_tensor_wires_single s t X) = (\i. X)`,
  ASM_SMT_TAC[tr_tensor_wires_single; TR_TENSOR_WIRES_MK; FINITE_SING]);;

let tr_tensor_wires_append = new_definition
 `tr_tensor_wires_append (V:(S)wires) (W:(S)wires) =
    tr_tensor_wires_mk (ixsum (tr_tensor_wires_e V) (tr_tensor_wires_e W))
      (ixcase (tr_tensor_wires_src V) (tr_tensor_wires_src W))
      (ixcase (tr_tensor_wires_dst V) (tr_tensor_wires_dst W))
      (ixcase (tr_tensor_wires_alphabet V) (tr_tensor_wires_alphabet W))`;;

let TR_TENSOR_WIRES_APPEND_LEMMA = prove
 (`!V W:(S)wires.
     tr_tensor_wires_e (tr_tensor_wires_append V W) =
       ixsum (tr_tensor_wires_e V) (tr_tensor_wires_e W) /\
     tr_tensor_wires_src (tr_tensor_wires_append V W) =
       ixcase (tr_tensor_wires_src V) (tr_tensor_wires_src W) /\
     tr_tensor_wires_dst (tr_tensor_wires_append V W) =
       ixcase (tr_tensor_wires_dst V) (tr_tensor_wires_dst W) /\
     tr_tensor_wires_alphabet (tr_tensor_wires_append V W) =
       ixcase (tr_tensor_wires_alphabet V) (tr_tensor_wires_alphabet W)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_wires_append] THEN
  ASM_SMT_TAC[TR_TENSOR_WIRES_MK; TR_BASIC_FINITE_IXSUM; TR_TENSOR_WIRES_VALID;
    TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let TR_TENSOR_SUM_IXSUM_LEMMA = prove
 (`(!X Y (f:idx->real).
      FINITE X /\ FINITE Y
      ==> sum (ixsum X Y) f = sum X (\x. f (ixinl x)) + sum Y (\y. f (ixinr y))) /\
   (!k X Y (f:idx->A).
      FINITE X /\ FINITE Y
      ==> ring_product k (ixsum X Y) f =
          ring_mul k (ring_product k X (\x. f (ixinl x)))
                     (ring_product k Y (\y. f (ixinr y))))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ixsum] THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd);
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_UNION o lhand o snd)] THEN
  ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE; TR_BASIC_IXSUM_INJ; SUM_IMAGE;
    RING_PRODUCT_IMAGE; o_DEF]);;

let TR_TENSOR_WIRES_COST_APPEND = prove
 (`!(d:S#S->real) V W.
     tr_tensor_wires_cost d (tr_tensor_wires_append V W) =
     tr_tensor_wires_cost d V + tr_tensor_wires_cost d W`,
  ASM_SIMP_TAC[tr_tensor_wires_cost; TR_TENSOR_WIRES_APPEND_LEMMA;
    TR_TENSOR_SUM_IXSUM_LEMMA; TR_TENSOR_WIRES_VALID; TR_BASIC_IXCASE]);;

let tr_tensor_wires_join = new_definition
 `tr_tensor_wires_join (V:(S)wires) (W:(S)wires) p =
    ixfun (ixsum (tr_tensor_wires_e V) (tr_tensor_wires_e W))
      (ixcase (ixapp (tr_tensor_wires_e V) (ixfst p))
              (ixapp (tr_tensor_wires_e W) (ixsnd p)))`;;

let TR_TENSOR_WIRES_TENSOR_JOIN = prove
 (`!k (V:(S)wires) W p.
     p IN ixprod (tr_tensor_wires_index V) (tr_tensor_wires_index W)
     ==> tr_tensor_wires_tensor k (tr_tensor_wires_append V W)
           (tr_tensor_wires_join V W p) =
         tr_tensor_tmul k (tr_tensor_wires_tensor k V)
           (tr_tensor_wires_tensor (k:A ring) W) p`,
  ASM_SIMP_TAC[tr_tensor_wires_tensor; tr_tensor_wires_join; TR_TENSOR_WIRES_APPEND_LEMMA;
    TR_TENSOR_TMUL_APPLY; TR_TENSOR_TPI_APPLY; TR_BASIC_FINITE_IXSUM;
    TR_TENSOR_WIRES_VALID; TR_TENSOR_SUM_IXSUM_LEMMA; TR_BASIC_IXCASE]);;

let TR_TENSOR_WIRES_LOCAL_JOIN = prove
 (`!V W:(S)wires.
     tr_tensor_layout_local
       (tr_tensor_layout_prod (tr_tensor_wires_layout V) (tr_tensor_wires_layout W))
       (tr_tensor_wires_layout (tr_tensor_wires_append V W))
       (tr_tensor_wires_join V W)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_layout_local; tr_tensor_wires_join; tr_tensor_wires_layout;
    TR_TENSOR_WIRES_APPEND_LEMMA] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PI_FUN; TR_BASIC_FINITE_IXSUM; TR_TENSOR_WIRES_VALID;
    TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IN_IXSUM;
    TR_BASIC_IXCASE]);;

let TR_TENSOR_WIRES_FMT_LAYOUT = prove
 (`!W:(S)wires.
     tr_tensor_layout_fmt (tr_tensor_wires_layout W) = tr_tensor_wires_index W`,
  ASM_SMT_TAC[tr_tensor_wires_layout; tr_tensor_wires_index; TR_TENSOR_LAYOUT_REL_PI;
    TR_TENSOR_WIRES_VALID; TR_BASIC_IXPI_EQ; TR_TENSOR_LAYOUT_REL_WIRE]);;

(* ------------------------------------------------------------------------- *)
(* Exact supply.                                                             *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_SUPPLY_MONO = prove
 (`!(d:S#S->real) L TT p q.
     tr_tensor_supply d L TT p /\ p <= q ==> tr_tensor_supply d L TT q`,
  REWRITE_TAC[tr_tensor_supply] THEN MESON_TAC[REAL_LE_TRANS]);;

let TR_TENSOR_SUPPLY_RES = prove
 (`!(d:S#S->real) L M TT U p.
     tr_tensor_supply d L TT p /\ tr_tensor_layout_res complex_ring L TT M U
     ==> tr_tensor_supply d M U p`,
  ASM_SMT_TAC[tr_tensor_supply; TR_TENSOR_LAYOUT_RES_TRANS; COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_SUPPLY_PULL = prove
 (`!(d:S#S->real) L M TT p f.
     tr_tensor_supply d L TT p /\ tr_tensor_layout_local M L f
     ==> tr_tensor_supply d M (\y. TT (f y)) p`,
  ASM_SMT_TAC[TR_TENSOR_SUPPLY_RES; TR_TENSOR_LAYOUT_RES_PULL; COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_SUPPLY_CONGR = prove
 (`!(d:S#S->real) L TT TT' p.
     tr_tensor_supply d L TT p /\
     (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x)
     ==> tr_tensor_supply d L TT' p`,
  REWRITE_TAC[tr_tensor_supply] THEN
  MESON_TAC[TR_TENSOR_LAYOUT_RES_CONGR]);;

let TR_TENSOR_WIRES_EMPTY_LEMMA = prove
 (`tr_tensor_wires_e (tr_tensor_wires_empty:(S)wires) = {} /\
   tr_tensor_wires_index (tr_tensor_wires_empty:(S)wires) = {ixunit} /\
   tr_tensor_layout_fmt (tr_tensor_wires_layout (tr_tensor_wires_empty:(S)wires)) =
     {ixunit} /\
   (!d. tr_tensor_wires_cost d (tr_tensor_wires_empty:(S)wires) = &0) /\
   (!k x. tr_tensor_wires_tensor k (tr_tensor_wires_empty:(S)wires) x =
          ring_1 (k:A ring))`,
  SUBGOAL_THEN `tr_tensor_wires_e (tr_tensor_wires_empty:(S)wires) = {}`
  ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_wires_empty] THEN
    ASM_SMT_TAC[TR_TENSOR_WIRES_MK; FINITE_EMPTY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tr_tensor_wires_index; TR_TENSOR_WIRES_FMT_LAYOUT;
                  TR_BASIC_IXPI_EMPTY; tr_tensor_wires_cost; SUM_CLAUSES;
                  tr_tensor_wires_tensor; tr_tensor_tpi; RING_PRODUCT_CLAUSES]);;

let TR_TENSOR_SUPPLY_MAP = prove
 (`!(d:S#S->real) (d':S'#S'->real) L TT p f c.
     tr_tensor_supply d L TT p /\ &0 <= c /\
     (!s t. d'(f s,f t) <= c * d(s,t))
     ==> tr_tensor_supply d' (tr_tensor_layout_map L f) TT (c * p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_supply] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `W:(S)wires` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `tr_tensor_wires_map (W:(S)wires) (f:S->S')` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `c * tr_tensor_wires_cost d (W:(S)wires)` THEN
    ASM_SIMP_TAC[TR_TENSOR_WIRES_COST_MAP_LE; REAL_LE_LMUL];
    ASM_SMT_TAC[TR_TENSOR_WIRES_LAYOUT_MAP; tr_tensor_wires_tensor;
      TR_TENSOR_WIRES_MAP_LEMMA; TR_TENSOR_LAYOUT_RES_MAP]]);;

let TR_TENSOR_SUPPLY_TMUL = prove
 (`!(d:S#S->real) L M TT U p q.
     tr_tensor_supply d L TT p /\ tr_tensor_supply d M U q
     ==> tr_tensor_supply d (tr_tensor_layout_prod L M)
           (tr_tensor_tmul complex_ring TT U) (p + q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_supply] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `V:(S)wires` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `W:(S)wires` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `tr_tensor_wires_append (V:(S)wires) W` THEN CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_WIRES_COST_APPEND] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_TRANS THEN
  EXISTS_TAC `tr_tensor_layout_prod (tr_tensor_wires_layout (V:(S)wires))
                (tr_tensor_wires_layout (W:(S)wires))` THEN
  EXISTS_TAC `tr_tensor_tmul complex_ring
                (tr_tensor_wires_tensor complex_ring (V:(S)wires))
                (tr_tensor_wires_tensor complex_ring (W:(S)wires))` THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
    EXISTS_TAC `\p. tr_tensor_wires_tensor complex_ring
                      (tr_tensor_wires_append (V:(S)wires) (W:(S)wires))
                      (tr_tensor_wires_join V W p)` THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_RES_PULL; COMPLEX_RING_CLAUSES; IN_UNIV; ETA_AX;
      TR_TENSOR_WIRES_LOCAL_JOIN; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_WIRES_FMT_LAYOUT;
      TR_TENSOR_WIRES_TENSOR_JOIN];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_RES_TMUL; COMPLEX_RING_CLAUSES; IN_UNIV]]);;

let TR_TENSOR_LAYOUT_PURE_SUPPLY = prove
 (`!(d:S#S->real) L TT.
     tr_tensor_layout_pure complex_ring L TT ==> tr_tensor_supply d L TT (&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_supply] THEN
  EXISTS_TAC `tr_tensor_wires_empty:(S)wires` THEN
  REWRITE_TAC[TR_TENSOR_WIRES_EMPTY_LEMMA; REAL_LE_REFL] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\y. ring_mul complex_ring
                   (tr_tensor_wires_tensor complex_ring
                      (tr_tensor_wires_empty:(S)wires) ((\x:idx. ixunit) y))
                   ((TT:idx->complex) y)` THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_PULL_MUL; COMPLEX_RING_CLAUSES;
    TR_TENSOR_LAYOUT_LOCAL_CONST; TR_TENSOR_WIRES_EMPTY_LEMMA; COMPLEX_MUL_LID]);;

let TR_TENSOR_SUPPLY_WIRE = prove
 (`!(d:S#S->real) s t X.
     FINITE X
     ==> tr_tensor_supply d (tr_tensor_layout_wire s t X)
           (tr_tensor_wire complex_ring) (d(s,t) * tr_tensor_bits X)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `X:idx->bool = {}` THENL
   [ASM_REWRITE_TAC[tr_tensor_bits; REAL_MUL_RZERO] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_SUPPLY THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
    EXISTS_TAC `\x:idx. Cx(&0)` THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST;
      COMPLEX_RING_CLAUSES; IN_UNIV; TR_TENSOR_LAYOUT_REL_WIRE; FINITE_EMPTY;
      TR_BASIC_IN_IXPROD; NOT_IN_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_supply] THEN
  EXISTS_TAC `tr_tensor_wires_single (s:S) t X` THEN
  ASM_SIMP_TAC[tr_tensor_wires_cost; SUM_SING; REAL_LE_REFL; TR_TENSOR_WIRES_SINGLE] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC
   `\p. tr_tensor_wires_tensor complex_ring (tr_tensor_wires_single (s:S) t X)
          ((\q. ixfun {ixunit} (\i:idx. q)) p)` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_RES_PULL; COMPLEX_RING_CLAUSES; IN_UNIV;
    tr_tensor_wires_layout; TR_TENSOR_LAYOUT_LOCAL_PI; FINITE_SING;
    TR_TENSOR_LAYOUT_LOCAL_ID; tr_tensor_wires_tensor; TR_TENSOR_TPI_APPLY;
    RING_PRODUCT_SING; TR_TENSOR_WIRES_SINGLE]);;

let TR_TENSOR_SUPPLY_MUL = prove
 (`!(d:S#S->real) L TT TT' p q.
     tr_tensor_supply d L TT p /\ tr_tensor_supply d L TT' q
     ==> tr_tensor_supply d L (\x. TT x * TT' x) (p + q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_SUPPLY_CONGR THEN
  EXISTS_TAC `\x. tr_tensor_tmul complex_ring TT TT' ((\x. ixpair x x) x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_SUPPLY_PULL THEN
    EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) L` THEN
    ASM_SIMP_TAC[TR_TENSOR_SUPPLY_TMUL] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_PROD; TR_TENSOR_LAYOUT_LOCAL_ID];
    REWRITE_TAC[TR_TENSOR_TMUL_APPLY; COMPLEX_RING_CLAUSES; TR_BASIC_IXPAIR]]);;

let TR_TENSOR_SUPPLY_PROD = prove
 (`!(d:S#S->real) L (s:B->bool) TT p.
     FINITE s /\ (!i. i IN s ==> tr_tensor_supply d L (TT i) (p i))
     ==> tr_tensor_supply d L (\x. cproduct s (\i. TT i x)) (sum s p)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES; SUM_CLAUSES;
    TR_TENSOR_LAYOUT_PURE_SUPPLY; TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES;
    IN_UNIV; FORALL_IN_INSERT; TR_TENSOR_SUPPLY_MUL; ETA_AX]);;

let TR_TENSOR_SUPPLY_TPI = prove
 (`!(d:S#S->real) (J:B->bool) L TT p.
     FINITE J /\ (!i. i IN J ==> tr_tensor_supply d (L i) (TT i) (p i))
     ==> tr_tensor_supply d (tr_tensor_layout_pi J L)
           (tr_tensor_tpi complex_ring J TT) (sum J p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_SUPPLY_CONGR THEN
  EXISTS_TAC `\x. cproduct J (\i. (TT:B->idx->complex) i (ixapp J x i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_SUPPLY_PROD THEN ASM_SMT_TAC[TR_TENSOR_SUPPLY_PULL;
      TR_TENSOR_LAYOUT_LOCAL_EVAL];
    ASM_SIMP_TAC[tr_tensor_tpi; COMPLEX_RING_PRODUCT]]);;

let TR_TENSOR_SUPPLY_TPOW = prove
 (`!(d:S#S->real) L TT p n.
     tr_tensor_supply d L TT p
     ==> tr_tensor_supply d (tr_tensor_layout_pow L n)
           (tr_tensor_tpow complex_ring TT n) (&n * p)`,
  ASM_SMT_TAC[tr_tensor_layout_pow; tr_tensor_tpow; TR_TENSOR_SUPPLY_TPI;
    FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT]);;

let TR_TENSOR_SUPPLY_SHORT = prove
 (`!(d:S#S->real) L TT p.
     tr_tensor_supply d L TT p ==> tr_tensor_short_supply d L TT p (&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_short_supply] THEN
  MAP_EVERY EXISTS_TAC [`{ixunit}`; `\i:idx. (TT:idx->complex)`] THEN
  ASM_SIMP_TAC[FINITE_SING; CARD_SING; VSUM_SING; RPOW_0; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Short sums.                                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_VSUM_IXPROD_LEMMA = prove
 (`!X Y (H:idx->complex).
     FINITE X /\ FINITE Y
     ==> vsum (ixprod X Y) H = vsum X (\x. vsum Y (\y. H (ixpair x y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `X:idx->bool`; `Y:idx->bool`; `H:idx->complex`]
    TR_TENSOR_LAYOUT_RING_SUM_IXPROD) THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; COMPLEX_RING_CLAUSES; IN_UNIV;
               TR_BASIC_FINITE_IXPROD]);;

let TR_TENSOR_SHORT_SUPPLY_CONGR = prove
 (`!(d:S#S->real) L TT TT' p r.
     tr_tensor_short_supply d L TT p r /\
     (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x)
     ==> tr_tensor_short_supply d L TT' p r`,
  ASM_SMT_TAC[tr_tensor_short_supply]);;

let TR_TENSOR_ENUM_LEMMA = prove
 (`!J:B->bool. FINITE J ==> ?e:idx->B. BIJ e (ixnums (CARD J)) J`,
  ASM_SMT_TAC[CARD_EQ_BIJECTION; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS;
    BIJ; INJ; SURJ]);;

let TR_TENSOR_VSUM_BIJ_LEMMA = prove
 (`!(e:idx->B) J' J (F:B->complex).
     BIJ e J' J /\ FINITE J' ==> vsum J F = vsum J' (\i. F (e i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `J = IMAGE (e:idx->B) J'` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let TR_TENSOR_SHORT_SUPPLY_INTRO = prove
 (`!(d:S#S->real) L TT p r (J:B->bool) U.
     FINITE J /\ &(CARD J) <= &2 rpow r /\
     (!i. i IN J ==> tr_tensor_supply d L (U i) p) /\
     (!x. x IN tr_tensor_layout_fmt L ==> TT x = vsum J (\i. U i x))
     ==> tr_tensor_short_supply d L TT p r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_short_supply] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `e:idx->B` o MATCH_MP TR_TENSOR_ENUM_LEMMA) THEN
  MAP_EVERY EXISTS_TAC
   [`ixnums (CARD (J:B->bool))`; `\i:idx. (U:B->idx->complex) ((e:idx->B) i)`] THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; BIJ; INJ;
    TR_TENSOR_VSUM_BIJ_LEMMA]);;

let TR_TENSOR_SHORT_SUPPLY_ZERO = prove
 (`!(d:S#S->real) L p r. tr_tensor_short_supply d L (\x. Cx(&0)) p r`,
  ASM_SMT_TAC[tr_tensor_short_supply; FINITE_EMPTY; CARD_CLAUSES; VSUM_CLAUSES;
    RPOW_POS_LE; COMPLEX_VEC_0]);;

let TR_TENSOR_SHORT_SUPPLY_MONO = prove
 (`!(d:S#S->real) L TT p q r r'.
     tr_tensor_short_supply d L TT p r /\ p <= q /\ r <= r'
     ==> tr_tensor_short_supply d L TT q r'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_short_supply] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `J:idx->bool`
    (X_CHOOSE_THEN `U:idx->idx->complex` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`J:idx->bool`; `U:idx->idx->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&2 rpow r` THEN
    ASM_SMT_TAC[RPOW_MONO_LE];
    ASM_MESON_TAC[TR_TENSOR_SUPPLY_MONO]]);;

let TR_TENSOR_SHORT_SUPPLY_MAP = prove
 (`!(d:S#S->real) (d':S'#S'->real) L TT p r f c.
     tr_tensor_short_supply d L TT p r /\ &0 <= c /\
     (!s t. d'(f s,f t) <= c * d(s,t))
     ==> tr_tensor_short_supply d' (tr_tensor_layout_map L f) TT (c * p) r`,
  ASM_SMT_TAC[tr_tensor_short_supply; TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_SUPPLY_MAP]);;

let TR_TENSOR_SHORT_SUPPLY_RES = prove
 (`!(d:S#S->real) L M TT U p r.
     tr_tensor_short_supply d L TT p r /\
     tr_tensor_layout_res complex_ring L TT M U
     ==> tr_tensor_short_supply d M U p r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_short_supply;
    TR_TENSOR_LAYOUT_RES_COMPLEX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `J:idx->bool`
    (X_CHOOSE_THEN `V:idx->idx->complex` STRIP_ASSUME_TAC))
    (X_CHOOSE_THEN `f:idx->complex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`J:idx->bool`;
    `\i y. vsum (tr_tensor_layout_fmt (L:(S)layout))
             (\x. (V:idx->idx->complex) i x * (f:idx->complex) (ixpair x y))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_SUPPLY_RES; TR_TENSOR_LAYOUT_RES_COMPLEX];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `vsum (tr_tensor_layout_fmt (L:(S)layout))
        (\x. vsum J (\i. (V:idx->idx->complex) i x * (f:idx->complex) (ixpair x y)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; VSUM_COMPLEX_RMUL];
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE]]]);;

let TR_TENSOR_SHORT_SUPPLY_PULL = prove
 (`!(d:S#S->real) L M TT p r f.
     tr_tensor_short_supply d L TT p r /\ tr_tensor_layout_local M L f
     ==> tr_tensor_short_supply d M (\y. TT (f y)) p r`,
  ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_RES; TR_TENSOR_LAYOUT_RES_PULL;
    COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_SHORT_SUPPLY_TMUL = prove
 (`!(d:S#S->real) L M TT U p q r r'.
     tr_tensor_short_supply d L TT p r /\ tr_tensor_short_supply d M U q r'
     ==> tr_tensor_short_supply d (tr_tensor_layout_prod L M)
           (tr_tensor_tmul complex_ring TT U) (p + q) (r + r')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_short_supply] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `I1:idx->bool` (X_CHOOSE_THEN `V:idx->idx->complex`
      STRIP_ASSUME_TAC))
    (X_CHOOSE_THEN `I2:idx->bool` (X_CHOOSE_THEN `W:idx->idx->complex`
      STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`ixprod I1 I2`;
    `\c. tr_tensor_tmul complex_ring ((V:idx->idx->complex) (ixfst c))
           ((W:idx->idx->complex) (ixsnd c))`] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_CARD_IXPROD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_MUL; RPOW_ADD; REAL_LE_MUL2];
    ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_TENSOR_SUPPLY_TMUL];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
      TR_TENSOR_TMUL_APPLY; COMPLEX_RING_CLAUSES; TR_TENSOR_VSUM_IXPROD_LEMMA;
      TR_BASIC_IXPAIR; VSUM_COMPLEX_RMUL; VSUM_COMPLEX_LMUL]]);;

let TR_TENSOR_SHORT_SUPPLY_MUL = prove
 (`!(d:S#S->real) L TT TT' p q r r'.
     tr_tensor_short_supply d L TT p r /\ tr_tensor_short_supply d L TT' q r'
     ==> tr_tensor_short_supply d L (\x. TT x * TT' x) (p + q) (r + r')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_CONGR THEN
  EXISTS_TAC `\x. tr_tensor_tmul complex_ring TT TT' ((\x. ixpair x x) x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_PULL THEN
    EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) L` THEN
    ASM_SIMP_TAC[TR_TENSOR_SHORT_SUPPLY_TMUL] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_PROD; TR_TENSOR_LAYOUT_LOCAL_ID];
    REWRITE_TAC[TR_TENSOR_TMUL_APPLY; COMPLEX_RING_CLAUSES; TR_BASIC_IXPAIR]]);;

(* ------------------------------------------------------------------------- *)
(* Tensor price upper bounds.                                                *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_SUPPLY_TP = prove
 (`!(d:S#S->real) L TT p. tr_tensor_supply d L TT p ==> tr_tensor_tp d L TT p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tp] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `0` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MONO THEN
  MAP_EVERY EXISTS_TAC [`&n * p`; `&0`] THEN
  ASM_SMT_TAC[TR_TENSOR_SUPPLY_SHORT; TR_TENSOR_SUPPLY_TPOW; REAL_LE_MUL]);;

let TR_TENSOR_LAYOUT_PURE_TP = prove
 (`!(d:S#S->real) L TT.
     tr_tensor_layout_pure complex_ring L TT ==> tr_tensor_tp d L TT (&0)`,
  MESON_TAC[TR_TENSOR_SUPPLY_TP; TR_TENSOR_LAYOUT_PURE_SUPPLY]);;

let TR_TENSOR_LAYOUT_PURE_EQ_CX = prove
 (`!(L:(S)layout) M f g.
     tr_tensor_layout_local L M f /\ tr_tensor_layout_local L M g
     ==> tr_tensor_layout_pure complex_ring L
           (\x. if f x = g x then Cx(&1) else Cx(&0))`,
  MP_TAC(ISPEC `complex_ring` TR_TENSOR_LAYOUT_PURE_EQ) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_LAYOUT_AT_TP = prove
 (`!(d:S#S->real) L s TT.
     tr_tensor_layout_at L s TT ==> tr_tensor_tp d L TT (&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_TP THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_AT_PURE; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let TR_TENSOR_TP_WIRE = prove
 (`!(d:S#S->real) s t X.
     FINITE X
     ==> tr_tensor_tp d (tr_tensor_layout_wire s t X)
           (tr_tensor_wire complex_ring) (d(s,t) * tr_tensor_bits X)`,
  SIMP_TAC[TR_TENSOR_SUPPLY_TP; TR_TENSOR_SUPPLY_WIRE]);;

let TR_TENSOR_TP_MONO = prove
 (`!(d:S#S->real) L TT p q.
     tr_tensor_tp d L TT p /\ p <= q ==> tr_tensor_tp d L TT q`,
  REWRITE_TAC[tr_tensor_tp] THEN ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_MONO; REAL_LE_RMUL]);;

let TR_TENSOR_TPOW_CONGR_LEMMA = prove
 (`!(L:(S)layout) TT TT' n x.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x) /\
     x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
     ==> tr_tensor_tpow complex_ring TT n x = tr_tensor_tpow complex_ring TT' n x`,
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_TPOW_APPLY; ixpow] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT]);;

let TR_TENSOR_TP_CONGR = prove
 (`!(d:S#S->real) L TT TT' p.
     tr_tensor_tp d L TT p /\
     (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x)
     ==> tr_tensor_tp d L TT' p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tp] THEN
  ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_CONGR;
    TR_TENSOR_TPOW_CONGR_LEMMA]);;

let TR_TENSOR_TP_OF_FORALL_LT = prove
 (`!(d:S#S->real) L TT p.
     (!q. p < q ==> tr_tensor_tp d L TT q) ==> tr_tensor_tp d L TT p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tp] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p + e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[tr_tensor_tp]] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_MONO;
    REAL_LE_RMUL]);;

let TR_TENSOR_TP_ZERO = prove
 (`!(d:S#S->real) L p. tr_tensor_tp d L (\x. Cx(&0)) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tp] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_CONGR THEN
  EXISTS_TAC `\x:idx. Cx(&0)` THEN
  REWRITE_TAC[TR_TENSOR_SHORT_SUPPLY_ZERO; TR_TENSOR_TPOW_APPLY] THEN
  ASM_SMT_TAC[COMPLEX_RING_CLAUSES; RING_PRODUCT_ZERO; FINITE_NUMSEG_LT]);;

let TR_TENSOR_TP_CONST = prove
 (`!(d:S#S->real) L c. tr_tensor_tp d L (\x. c) (&0)`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_TP; TR_TENSOR_LAYOUT_PURE_CONST;
    COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_TP_RES = prove
 (`!(d:S#S->real) L M TT U p.
     tr_tensor_tp d L TT p /\ tr_tensor_layout_res complex_ring L TT M U
     ==> tr_tensor_tp d M U p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tp] THEN
  ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_RES;
    TR_TENSOR_LAYOUT_RES_TPOW; COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_TP_PULL = prove
 (`!(d:S#S->real) L M TT p f.
     tr_tensor_tp d L TT p /\ tr_tensor_layout_local M L f
     ==> tr_tensor_tp d M (\y. TT (f y)) p`,
  ASM_SMT_TAC[TR_TENSOR_TP_RES; TR_TENSOR_LAYOUT_RES_PULL; COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_TP_PULL_CONGR = prove
 (`!(d:S#S->real) L M TT U p f.
     tr_tensor_tp d L TT p /\ tr_tensor_layout_local M L f /\
     (!y. y IN tr_tensor_layout_fmt M ==> U y = TT (f y))
     ==> tr_tensor_tp d M U p`,
  MESON_TAC[TR_TENSOR_TP_CONGR; TR_TENSOR_TP_PULL]);;

let TR_TENSOR_TP_MAP = prove
 (`!(d:S#S->real) (d':S'#S'->real) L TT p f c.
     tr_tensor_tp d L TT p /\ &0 <= c /\ (!s t. d'(f s,f t) <= c * d(s,t))
     ==> tr_tensor_tp d' (tr_tensor_layout_map L f) TT (c * p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tp] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (c + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= c ==> &0 < c + &1`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM TR_TENSOR_LAYOUT_MAP_POW] THEN
  MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MONO THEN
  MAP_EVERY EXISTS_TAC [`c * (p + e / (c + &1)) * &n`; `e / (c + &1) * &n`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `c * e / (c + &1) <= e /\ e / (c + &1) <= e` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < c + &1 /\ &0 <= e * c` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `c * e / d = (c * e) / d`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RMUL]);;

let TR_TENSOR_TP_MUL = prove
 (`!(d:S#S->real) L TT TT' p q.
     tr_tensor_tp d L TT p /\ tr_tensor_tp d L TT' q
     ==> tr_tensor_tp d L (\x. TT x * TT' x) (p + q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tp] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `MAX N1 N2` THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n`] THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_CONGR THEN
  EXISTS_TAC `\x. tr_tensor_tpow complex_ring TT n x *
                  tr_tensor_tpow complex_ring TT' n x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`(p + e / &2) * &n + (q + e / &2) * &n`; `e / &2 * &n + e / &2 * &n`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_SHORT_SUPPLY_MUL THEN ASM_SIMP_TAC[ETA_AX];
      REAL_ARITH_TAC];
    SIMP_TAC[TR_TENSOR_TPOW_APPLY; COMPLEX_RING_PRODUCT; FINITE_NUMSEG_LT;
      CPRODUCT_MUL]]);;

let TR_TENSOR_TP_TMUL = prove
 (`!(d:S#S->real) L M TT U p q.
     tr_tensor_tp d L TT p /\ tr_tensor_tp d M U q
     ==> tr_tensor_tp d (tr_tensor_layout_prod L M)
           (tr_tensor_tmul complex_ring TT U) (p + q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC `\z. (\z. (TT:idx->complex) (ixfst z)) z *
                  (\z. (U:idx->complex) (ixsnd z)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TP_MUL THEN ASM_SMT_TAC[TR_TENSOR_TP_PULL;
      TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_SND];
    REWRITE_TAC[TR_TENSOR_TMUL_APPLY; COMPLEX_RING_CLAUSES]]);;

let TR_TENSOR_TP_SMUL = prove
 (`!(d:S#S->real) L TT p c.
     tr_tensor_tp d L TT p ==> tr_tensor_tp d L (\x. c * TT x) p`,
  ASM_SMT_TAC[TR_TENSOR_TP_MUL; TR_TENSOR_TP_CONST]);;

let TR_TENSOR_TP_PROD = prove
 (`!(d:S#S->real) L (s:B->bool) TT p.
     FINITE s /\ (!i. i IN s ==> tr_tensor_tp d L (TT i) (p i))
     ==> tr_tensor_tp d L (\x. cproduct s (\i. TT i x)) (sum s p)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES; SUM_CLAUSES;
    TR_TENSOR_TP_CONST; FORALL_IN_INSERT; TR_TENSOR_TP_MUL; ETA_AX]);;

let TR_TENSOR_TP_TPI = prove
 (`!(d:S#S->real) (J:B->bool) L TT p.
     FINITE J /\ (!i. i IN J ==> tr_tensor_tp d (L i) (TT i) (p i))
     ==> tr_tensor_tp d (tr_tensor_layout_pi J L)
           (tr_tensor_tpi complex_ring J TT) (sum J p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC `\x. cproduct J (\i. (TT:B->idx->complex) i (ixapp J x i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TP_PROD THEN ASM_SMT_TAC[TR_TENSOR_TP_PULL;
      TR_TENSOR_LAYOUT_LOCAL_EVAL];
    ASM_SIMP_TAC[tr_tensor_tpi; COMPLEX_RING_PRODUCT]]);;

let TR_TENSOR_TP_TPOW = prove
 (`!(d:S#S->real) L TT p n.
     tr_tensor_tp d L TT p
     ==> tr_tensor_tp d (tr_tensor_layout_pow L n)
           (tr_tensor_tpow complex_ring TT n) (&n * p)`,
  ASM_SMT_TAC[tr_tensor_layout_pow; tr_tensor_tpow; TR_TENSOR_TP_TPI; FINITE_NUMSEG_LT;
    SUM_CONST; CARD_NUMSEG_LT]);;

let TR_TENSOR_TP_CONTRACT = prove
 (`!(d:S#S->real) L M V p.
     tr_tensor_tp d (tr_tensor_layout_prod L M) V p
     ==> tr_tensor_tp d L
           (\x. vsum (tr_tensor_layout_fmt M) (\y. V (ixpair x y))) p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  ASM_SMT_TAC[TR_TENSOR_TP_RES; TR_TENSOR_LAYOUT_RES_CONTRACT; COMPLEX_RING_CLAUSES;
    COMPLEX_RING_SUM; TR_TENSOR_LAYOUT_FINITE]);;

let TR_TENSOR_VSUM_DELTA_LEMMA = prove
 (`!Y (V:idx->complex) a.
     a IN Y /\ FINITE Y
     ==> vsum Y (\y. V y * (if a = y then Cx(&1) else Cx(&0))) = V a`,
  ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0; VSUM_DELTA]);;

(* ------------------------------------------------------------------------- *)
(* Widths.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_WIDTH_NONNEG = prove
 (`!(d:S#S->real) A w. tr_tensor_width d A w ==> &0 <= w`,
  SIMP_TAC[tr_tensor_width]);;

let TR_TENSOR_WIDTH_TP = prove
 (`!(d:S#S->real) A w (J:B->bool) f X.
     tr_tensor_width d A w /\ FINITE J /\ (!i. i IN J ==> f i IN A) /\ FINITE X
     ==> tr_tensor_tp d (tr_tensor_layout_shared J f X)
           (tr_tensor_shared complex_ring J) (w * tr_tensor_bits X)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_ENUM_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:idx->B`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ixnums (CARD (J:B->bool))`; `\i:idx. (f:B->S) ((e:idx->B) i)`; `X:idx->bool`] o
    CONJUNCT2 o REWRITE_RULE[tr_tensor_width]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; BIJ; INJ];
    DISCH_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TP_PULL_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_shared (ixnums (CARD (J:B->bool)))
       (\i:idx. (f:B->S) ((e:idx->B) i)) X`;
    `tr_tensor_shared complex_ring (ixnums (CARD (J:B->bool)))`;
    `\x. ixfun (ixnums (CARD (J:B->bool))) (\i. ixapp J x ((e:idx->B) i))`] THEN
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_SHARED;
               TR_TENSOR_SHARED_APPLY; TR_BASIC_FINITE_IXNUMS;
               TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; BIJ; INJ; SURJ];
    ASM_SMT_TAC[BIJ; SURJ]]);;

let TR_TENSOR_WIDTH_MONO = prove
 (`!(d:S#S->real) A p q.
     tr_tensor_width d A p /\ p <= q ==> tr_tensor_width d A q`,
  ASM_SMT_TAC[tr_tensor_width; TR_TENSOR_TP_MONO; REAL_LE_RMUL; TR_TENSOR_BITS_NONNEG]);;

let TR_TENSOR_WIDTH_SUBSET = prove
 (`!(d:S#S->real) A B p.
     tr_tensor_width d A p /\ B SUBSET A ==> tr_tensor_width d B p`,
  REWRITE_TAC[tr_tensor_width; SUBSET] THEN MESON_TAC[]);;

let TR_TENSOR_TP_SUM_RES = prove
 (`!(d:S#S->real) L M TT p (J:B->bool) U w.
     tr_tensor_tp d L TT p /\ FINITE J /\
     tr_tensor_width d
       (tr_tensor_layout_supp L UNION tr_tensor_layout_supp M) w /\
     (!i. i IN J ==> tr_tensor_layout_res complex_ring L TT M (U i))
     ==> tr_tensor_tp d M (\y. vsum J (\i. U i y)) (p + w * tr_tensor_bits J)`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_ENUM_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:idx->B`) THEN
  MP_TAC(ISPECL
   [`d:S#S->real`;
    `tr_tensor_layout_supp (L:(S)layout) UNION tr_tensor_layout_supp M`;
    `w:real`;
    `tr_tensor_layout_supp (L:(S)layout) UNION tr_tensor_layout_supp M`;
    `\a:S. a`; `ixnums (CARD (J:B->bool))`] TR_TENSOR_WIDTH_TP) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; FINITE_UNION; TR_TENSOR_LAYOUT_FINITE_SUPP] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tr_tensor_bits (ixnums (CARD (J:B->bool))) = tr_tensor_bits J`
  (SUBST_ALL_TAC o SYM) THENL
   [ASM_SIMP_TAC[TR_TENSOR_BITS_CONGR];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC `\y. ring_sum complex_ring (ixnums (CARD (J:B->bool)))
                    (\i. (U:B->idx->complex) ((e:idx->B) i) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TP_RES THEN
    EXISTS_TAC
     `tr_tensor_layout_prod (L:(S)layout)
        (tr_tensor_layout_shared
           (tr_tensor_layout_supp L UNION tr_tensor_layout_supp M) (\a:S. a)
           (ixnums (CARD (J:B->bool))))` THEN
    EXISTS_TAC
     `tr_tensor_tmul complex_ring (TT:idx->complex)
        (tr_tensor_shared complex_ring
           (tr_tensor_layout_supp (L:(S)layout) UNION tr_tensor_layout_supp M))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_TP_TMUL THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_SUM_SHARED THEN
      ASM_SMT_TAC[COMPLEX_RING_CLAUSES; TR_BASIC_FINITE_IXNUMS; FINITE_UNION;
        TR_TENSOR_LAYOUT_FINITE_SUPP; ETA_AX; BIJ; INJ]];
    ASM_SMT_TAC[COMPLEX_RING_SUM; TR_BASIC_FINITE_IXNUMS; TR_TENSOR_VSUM_BIJ_LEMMA]]));;

(* ------------------------------------------------------------------------- *)
(* General lemmas on bijections, index sets, sums and products that the      *)
(* later files of the price, flat, robust and tropical families share.       *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_FLAT_PROFILE_BIJ_INVERSE = prove
 (`!(f:A->B) s t.
        BIJ f s t
        ==> ?g. (!y. y IN t ==> g y IN s /\ f (g y) = y) /\
                (!x. x IN s ==> g (f x) = x)`,
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

let TR_TENSOR_FLAT_PROFILE_CPRODUCT_IND = prove
 (`!(s:B->bool) P.
        FINITE s
        ==> cproduct s (\i. if P i then Cx(&1) else Cx(&0)) =
            if (!i. i IN s ==> P i) then Cx(&1) else Cx(&0)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; CPRODUCT_CLAUSES; COMPLEX_MUL_LID;
    COMPLEX_MUL_LZERO]);;

let TR_TENSOR_FLAT_PROFILE_BITS_CARD = prove
 (`!(X:A->bool) (Y:B->bool).
        FINITE X /\ FINITE Y /\ CARD X = CARD Y
        ==> tr_tensor_bits X = tr_tensor_bits Y`,
  ASM_SMT_TAC[tr_tensor_bits; CARD_EQ_0]);;

let TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2 = prove
 (`tr_tensor_bits (ixnums 2) = &1`,
  ASM_SIMP_TAC[TR_TENSOR_BITS_BOOL; HAS_SIZE; TR_BASIC_FINITE_IXNUMS;
               TR_BASIC_CARD_IXNUMS]);;

let TR_TENSOR_FLAT_UPG_IXNUMS2 = prove
 (`FINITE (ixnums 2) /\ ~(ixnums 2 = {})`,
  SIMP_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_IXNUMS_EQ_EMPTY; ARITH_EQ]);;

let TR_TENSOR_PRICE_SUMS_RPOW_SUM_LEMMA = prove
 (`!(s:A->bool) y. FINITE s ==> &2 rpow (sum s y) = product s (\i. &2 rpow (y i))`,
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; PRODUCT_CLAUSES; RPOW_0; RPOW_ADD;
           REAL_ARITH `&0 < &2`]);;

let TR_TENSOR_ROBUST_FINAL_SUM_CROSS = prove
 (`!(s:A->bool) (t:B->bool) f.
     FINITE s /\ FINITE t
     ==> sum (s CROSS t) (\q. f (FST q) (SND q)) = sum s (\i. sum t (\p. f i p))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_SUM_PRODUCT; GSYM CROSS] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM]);;
