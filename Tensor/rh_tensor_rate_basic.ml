(* ========================================================================= *)
(* Readable decompositions, label stamps, spectral points (monotone          *)
(* multiplicative evaluations additive on readable direct sums), scaled      *)
(* prices and rate systems, wire distance and width of rates, and the soft   *)
(* max law.                                                                  *)
(*                                                                           *)
(*   rh_tensor_rate_reads k J L t s       the decomposition t is readable    *)
(*                                        at the site s                      *)
(*   rh_tensor_rate_stamp k L J t Ib b    the label stamp (a raw tensor)     *)
(*   rh_tensor_rate_objs k s              the objects on the site set s      *)
(*   rh_tensor_rate_is_point k s f        f is a spectral point on the       *)
(*                                        sites s                            *)
(*   rh_tensor_rate_point_topology k s    the topology of the spectral       *)
(*                                        points                             *)
(*   rh_tensor_rate_scaled k s p          p is a scaled price on the sites s *)
(*   rh_tensor_rate_is_rates k u p        p is a rate system on the sites u  *)
(*   rh_tensor_rate_rates_d k p a b, rh_tensor_rate_rates_width k p J g      *)
(*                                        wire distance and width of rates   *)
(*   rh_tensor_rate_soft_eq J w y x       the soft max law                   *)
(*   rh_tensor_rate_logb2 x               the logarithm to base 2, with      *)
(*                                        log 0 = 0                          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_schanuel_tensor_price_tensor.ml and of *)
(* Tensor/tr_schanuel_tensor_price_basic.ml): coefficients form a ring       *)
(* k:A ring (field k is a hypothesis where needed), objects are canonical    *)
(* representatives x IN tr_schanuel_tensor_price_obj k, real functions of    *)
(* objects are functions on (S)layout#(idx->A) whose values off the objects  *)
(* are irrelevant, and prices are the functions p with                       *)
(* tr_schanuel_tensor_price_is_price k p.                                    *)
(* - The site set convention. The site type S is arbitrary, and spectral     *)
(*   points, scaled prices and rate systems take a site set s:S->bool: the   *)
(*   objects on s are the objects of rh_tensor_rate_objs k s (support        *)
(*   contained in s), layouts on s are layouts with support in s,            *)
(*   quantifiers over the sites of s range over s, the label of s is the     *)
(*   label over the index set s with the identity map, and the width of s    *)
(*   is the width over s with the identity map. That s is finite is          *)
(*   FINITE s, that it is not empty is ~(s = {}), that it has two distinct   *)
(*   sites is ?a b. a IN s /\ b IN s /\ ~(a = b). For all sites of the type  *)
(*   S take s = (:S) (for instance rh_tensor_rate_is_rates k (:S) p). A      *)
(*   price on the site set s is the restriction of a price on S (every       *)
(*   price on s extends, by pulling back along a retraction).                *)
(* - The direct sum law (the last conjunct of rh_tensor_rate_is_point)       *)
(*   quantifies over finite index sets J of idx and summands t:idx->idx->A   *)
(*   with values in the carrier on the format; the sum of the t j is         *)
(*   \x. ring_sum k J (\j. t j x).                                           *)
(* - A spectral point is a function f with rh_tensor_rate_is_point k s f;    *)
(*   the topology of the spectral points (the pointwise topology) is the     *)
(*   subspace of the product topology over the objects of s, whose points    *)
(*   are the restrictions (RESTRICTION) of such functions to the objects of  *)
(*   s. Statements about topology use topspace of                            *)
(*   rh_tensor_rate_point_topology k s; the others use the predicate.        *)
(* - The logarithm is the shared lib_rlog x (Tensor/lib_real_log.ml: log |x| *)
(*   for x <> 0 and 0 at 0; HOL log 0 is unspecified) and the logarithm to   *)
(*   base 2 is rh_tensor_rate_logb2 x = lib_rlog x / log 2. Real powers are  *)
(*   x rpow y, used for x >= 0 only (rh_tensor_rate_soft_eq is applied to    *)
(*   nonnegative values).                                                    *)
(* - The alphabet of wires and labels is the format ixnums 2; the label      *)
(*   index set of rh_tensor_rate_rates_width is a set J:B->bool of any       *)
(*   type.                                                                   *)
(* - rh_tensor_rate_stamp: the label alphabet J (a format) is a finite set   *)
(*   of idx, the index set Ib of b is of any type; the constant assignment   *)
(*   of j is ixfun Ib (\i. j).                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 25 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/tr_schanuel_tensor_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The logarithm to base 2, with log 0 = 0.                                  *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_logb2 = new_definition
 `rh_tensor_rate_logb2 (x:real) = lib_rlog x / log(&2)`;;

let RH_TENSOR_RATE_LOGB2_RPOW = prove
 (`!y. rh_tensor_rate_logb2 (&2 rpow y) = y`,
  GEN_TAC THEN SIMP_TAC[rh_tensor_rate_logb2; LIB_RLOG_POS; RPOW_POS_LT;
    REAL_ARITH `&0 < &2`; LOG_RPOW] THEN
  MP_TAC(SPEC `&2` LOG_POS_LT) THEN REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN
  CONV_TAC REAL_FIELD);;

let RH_TENSOR_RATE_RPOW_LOGB2 = prove
 (`!x. &0 < x ==> &2 rpow (rh_tensor_rate_logb2 x) = x`,
  ASM_SMT_TAC[rh_tensor_rate_logb2; LIB_RLOG_POS; rpow; LOG_POS_LT;
              REAL_DIV_RMUL; EXP_LOG]);;

(* ------------------------------------------------------------------------- *)
(* Readable decompositions and label stamps.                                 *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_reads = new_definition
 `rh_tensor_rate_reads (k:A ring) (J:B->bool) (L:(S)layout) (t:B->idx->A) (s:S) <=>
    !i j x y. i IN J /\ j IN J /\
              ~(t i x = ring_0 k) /\ ~(t j y = ring_0 k) /\
              tr_tensor_layout_rel L s x y
              ==> i = j`;;

let rh_tensor_rate_stamp = new_definition
 `rh_tensor_rate_stamp (k:A ring) (L:(S)layout) (J:idx->bool) (t:idx->idx->A)
                       (Ib:B->bool) (b:B->S) =
    (tr_tensor_layout_prod L (tr_tensor_layout_shared Ib b J),
     \p. ring_sum k J
           (\j. tr_tensor_tmul k (t j)
                  (\y. if y = ixfun Ib (\i. j) then ring_1 k else ring_0 k) p))`;;

(* ------------------------------------------------------------------------- *)
(* Objects on a site set.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_objs = new_definition
 `rh_tensor_rate_objs (k:A ring) (s:S->bool) =
    {x | x IN tr_schanuel_tensor_price_obj k /\
         tr_schanuel_tensor_price_obj_supp k x SUBSET s}`;;

let RH_TENSOR_RATE_OBJS_UNIV = prove
 (`!k:A ring. rh_tensor_rate_objs k (:S) = tr_schanuel_tensor_price_obj k`,
  REWRITE_TAC[rh_tensor_rate_objs; SUBSET_UNIV; EXTENSION; IN_ELIM_THM]);;

let RH_TENSOR_RATE_OBJS_RAW = prove
 (`!(k:A ring) (s:S->bool) (L:(S)layout) TT.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_supp L SUBSET s
        ==> tr_schanuel_tensor_price_raw_obj k (L,TT) IN rh_tensor_rate_objs k s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ_LE]);;

let RH_TENSOR_RATE_OBJ_SUPP_MUL_SUBSET = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y.
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_supp k (tr_schanuel_tensor_price_obj_mul k x y)
            SUBSET tr_schanuel_tensor_price_obj_supp k x UNION
                   tr_schanuel_tensor_price_obj_supp k y`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO;
    tr_schanuel_tensor_price_obj_mul;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ_LE;
    tr_schanuel_tensor_price_obj_supp; tr_schanuel_tensor_price_raw_prod;
    TR_TENSOR_LAYOUT_SUPP_PROD]);;

let RH_TENSOR_RATE_OBJS_CLAUSES = prove
 (`!(k:A ring) (s:S->bool).
        tr_schanuel_tensor_price_obj_zero k IN rh_tensor_rate_objs k s /\
        tr_schanuel_tensor_price_obj_one k IN rh_tensor_rate_objs k s /\
        (!x y. x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s
               ==> tr_schanuel_tensor_price_obj_mul k x y IN
                   rh_tensor_rate_objs k s) /\
        (!x n. x IN rh_tensor_rate_objs k s
               ==> tr_schanuel_tensor_price_obj_pow k x n IN
                   rh_tensor_rate_objs k s)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN rh_tensor_rate_objs (k:A ring) (s:S->bool) /\
          y IN rh_tensor_rate_objs k s
          ==> tr_schanuel_tensor_price_obj_mul k x y IN rh_tensor_rate_objs k s`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; RH_TENSOR_RATE_OBJ_SUPP_MUL_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_obj_one k IN
                rh_tensor_rate_objs (k:A ring) (s:S->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM;
                TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
                TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_SUPP_ONE;
                EMPTY_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM;
                TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_ZERO;
                EMPTY_SUBSET];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0];
    SUBGOAL_THEN `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[rh_tensor_rate_objs; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC]]);;

(* ------------------------------------------------------------------------- *)
(* Spectral points.                                                          *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_is_point = new_definition
 `rh_tensor_rate_is_point (k:A ring) (s:S->bool) (f:(S)layout#(idx->A)->real) <=>
    (!x. x IN rh_tensor_rate_objs k s ==> &0 <= f x) /\
    f (tr_schanuel_tensor_price_obj_zero k) = &0 /\
    f (tr_schanuel_tensor_price_obj_one k) = &1 /\
    (!x y. x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
           tr_schanuel_tensor_price_obj_res k x y
           ==> f y <= f x) /\
    (!x y. x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s
           ==> f (tr_schanuel_tensor_price_obj_mul k x y) = f x * f y) /\
    (!J (L:(S)layout) (t:idx->idx->A).
        FINITE J /\ tr_tensor_layout_supp L SUBSET s /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!a. a IN s ==> rh_tensor_rate_reads k J L t a)
        ==> f (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))) =
            sum J (\j. f (tr_schanuel_tensor_price_raw_obj k (L,t j))))`;;

let rh_tensor_rate_point_topology = new_definition
 `rh_tensor_rate_point_topology (k:A ring) (s:S->bool) =
    subtopology (product_topology (rh_tensor_rate_objs k s) (\x. euclideanreal))
                {f | rh_tensor_rate_is_point k s f}`;;

let RH_TENSOR_RATE_POINT_TOPSPACE = prove
 (`!(k:A ring) (s:S->bool) f.
        f IN topspace (rh_tensor_rate_point_topology k s) <=>
        rh_tensor_rate_is_point k s f /\
        RESTRICTION (rh_tensor_rate_objs k s) f = f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_tensor_rate_point_topology; TOPSPACE_SUBTOPOLOGY;
              TOPSPACE_PRODUCT_TOPOLOGY; IN_INTER; IN_ELIM_THM; cartesian_product;
              o_THM; TOPSPACE_EUCLIDEANREAL; IN_UNIV; RESTRICTION_FIXPOINT] THEN
  REWRITE_TAC[IN] THEN CONV_TAC TAUT);;

let RH_TENSOR_RATE_IS_POINT_CONGR = prove
 (`!(k:A ring) (s:S->bool) f g.
        (!x. x IN rh_tensor_rate_objs k s ==> f x = g x)
        ==> (rh_tensor_rate_is_point k s f <=> rh_tensor_rate_is_point k s g)`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[rh_tensor_rate_is_point; RH_TENSOR_RATE_OBJS_CLAUSES; RH_TENSOR_RATE_OBJS_RAW;
    RING_SUM; SUM_EQ]);;

let RH_TENSOR_RATE_IS_POINT_RESTRICTION = prove
 (`!(k:A ring) (s:S->bool) f.
        rh_tensor_rate_is_point k s (RESTRICTION (rh_tensor_rate_objs k s) f) <=>
        rh_tensor_rate_is_point k s f`,
  ASM_SMT_TAC[RH_TENSOR_RATE_IS_POINT_CONGR; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Scaled prices and rate systems.                                           *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_scaled = new_definition
 `rh_tensor_rate_scaled (k:A ring) (s:S->bool) (p:(S)layout#(idx->A)->real) <=>
    (!x. x IN rh_tensor_rate_objs k s ==> p x = &0) \/
    (?ph a. rh_tensor_rate_is_point k s ph /\ &0 < a /\
             !x. x IN rh_tensor_rate_objs k s
                 ==> p x = a * rh_tensor_rate_logb2 (ph x))`;;

let rh_tensor_rate_is_rates = new_definition
 `rh_tensor_rate_is_rates (k:A ring) (u:S->bool) (p:(S)layout#(idx->A)->real) <=>
    !s. FINITE s /\ s SUBSET u ==> rh_tensor_rate_scaled k s p`;;

let rh_tensor_rate_rates_d = new_definition
 `rh_tensor_rate_rates_d (k:A ring) (p:(S)layout#(idx->A)->real) (a:S) (b:S) =
    p (tr_schanuel_tensor_price_raw_obj k
         (tr_schanuel_tensor_price_raw_edge k a b (ixnums 2)))`;;

let rh_tensor_rate_rates_width = new_definition
 `rh_tensor_rate_rates_width (k:A ring) (p:(S)layout#(idx->A)->real)
                             (J:B->bool) (g:B->S) =
    p (tr_schanuel_tensor_price_raw_obj k
         (tr_schanuel_tensor_price_raw_label k J g (ixnums 2)))`;;

(* ------------------------------------------------------------------------- *)
(* The soft max law.                                                         *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_soft_eq = new_definition
 `rh_tensor_rate_soft_eq (J:B->bool) (w:real) (y:real) (x:B->real) <=>
    if &0 < w then y rpow (inv w) = sum J (\j. x j rpow (inv w))
    else !b. y <= b <=> &0 <= b /\ !j. j IN J ==> x j <= b`;;
