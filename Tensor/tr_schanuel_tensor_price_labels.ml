(* ========================================================================= *)
(* Shared labels and the price laws they give. Dropping and shrinking        *)
(* labels, edges as labels, width as price per bit                           *)
(* (TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL, _PRICE_EDGE), shared selection of  *)
(* a sum and the format bound, the coin (the shared bit of all sites, a      *)
(* power order unit) and transactions from price comparisons                 *)
(* (TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_PRICES, the comparison law, *)
(* and TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES, which cites it), relaying a   *)
(* tensor along wires and the motion bounds (pure cost, colocation, width    *)
(* star, move), compactness and ultralimits of prices with bounded           *)
(* distances, sharp shared-label summation                                   *)
(* (TR_SCHANUEL_TENSOR_PRICE_PRICE_SUMMATION), the flat profile of a planar  *)
(* complex price and the log price and wire laws in the complex case.        *)
(*                                                                           *)
(*   tr_schanuel_tensor_price_coin k s   the coin of a site set s            *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml).                      *)
(* - The field is k:A ring with field k; objects are in                      *)
(*   tr_schanuel_tensor_price_obj k; a label is                              *)
(*   tr_schanuel_tensor_price_raw_label k Is g X with a finite index set Is  *)
(*   of any type (the HOL name I is a constant) and an alphabet X, a finite  *)
(*   nonempty set of idx (~(X = EMPTY)); the range of g is IMAGE g Is; the   *)
(*   alphabet of two letters is ixnums 2 and the index set of two elements   *)
(*   is (:bool); an embedding of X in Y is a map injective on X with values  *)
(*   in Y.                                                                   *)
(* - TR_SCHANUEL_TENSOR_PRICE_RAW_SELECT and TR_SCHANUEL_TENSOR_PRICE_TX_SUM *)
(*   use the index set of the summands also as the alphabet of a label: a    *)
(*   finite nonempty set Js of idx, the summands u j : idx->A with values    *)
(*   in the carrier on the format.                                           *)
(* - The coin (the shared bit over all sites) is                             *)
(*   tr_schanuel_tensor_price_coin k s for a finite site set s; its power    *)
(*   unit property holds on the menus supported in s                         *)
(*   (tr_schanuel_tensor_price_menu_ops k s of                               *)
(*   Tensor/tr_schanuel_tensor_price_menu.ml).                               *)
(*   TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_PRICES holds for ANY site  *)
(*   type: the supports of the finite sets U and V lie in a finite site      *)
(*   set.                                                                    *)
(* - A theorem that uses a price law has no hypothesis for it: its proof     *)
(*   cites the theorem that proves it, and therefore it stands in this       *)
(*   file, behind that theorem. TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES       *)
(*   stands behind TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_PRICES (the  *)
(*   comparison law). Encoding of its statement: the header of               *)
(*   Tensor/tr_schanuel_tensor_price_basic.ml.                               *)
(* - TR_SCHANUEL_TENSOR_PRICE_RELAY: the layouts L and M have equal          *)
(*   formats; the index set is a finite set Is of any type, the functions    *)
(*   c i map the format into the finite set Y of idx; separation is on the   *)
(*   format.                                                                 *)
(* - TR_SCHANUEL_TENSOR_PRICE_PRICE_EMPTY_SITES says that the price of an    *)
(*   object with empty support is 0 (HOL types are nonempty, so there is no  *)
(*   empty site type).                                                       *)
(* - TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT, _PRICE_ULTRALIMIT: the          *)
(*   topology is tr_schanuel_tensor_price_price_topology k of                *)
(*   Tensor/tr_schanuel_tensor_price_basic.ml; an ultrafilter is             *)
(*   lib_ultrafilter u and convergence is                                    *)
(*   limit (tr_schanuel_tensor_price_price_topology k) f q u (nets,          *)
(*   Tensor/lib_nets.ml).                                                    *)
(* - TR_SCHANUEL_TENSOR_PRICE_PROFILE: the flat profile is rho with          *)
(*   tr_tensor_flat_profile rho; the identity is stated on nonempty          *)
(*   formats.                                                                *)
(* - TR_SCHANUEL_TENSOR_PRICE_PRICE_LOG_PRICE is the theorem that            *)
(*   val L T = p (L,T), d = tr_schanuel_tensor_price_price_d complex_ring p  *)
(*   and penalty = the width of the identity labelling of the site set form  *)
(*   a log price on a finite site set s (tr_tensor_wire_geometry_log_price   *)
(*   of Tensor/tr_tensor_wire_geometry_log_price.ml).                        *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPLEX_LAWS has no hypothesis for the   *)
(*   wire laws of log prices: its proof cites the theorem                    *)
(*   TR_TENSOR_WIRE_GEOMETRY_PRICE_GEOMETRY_ASSEMBLY_STEP of                 *)
(*   Tensor/tr_tensor_wire_geometry_crossing.ml, which states them.          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 61 of the 66 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_nets.ml";;
needs "Tensor/tr_tensor_price_basic.ml";;
needs "Tensor/tr_tensor_wire_geometry_log_price.ml";;
needs "Tensor/tr_schanuel_tensor_price_menu.ml";;
needs "Tensor/tr_tensor_wire_geometry_crossing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Labels.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_LABELS_SHARED_SUM = prove
 (`!(k:A ring) (J:C->bool) X y.
        FINITE J /\ ~(J = {}) /\ y IN ixpi J (\i. X)
        ==> tr_tensor_shared k J y =
            ring_sum k X (\a. if y = ixfun J (\c. a) then ring_1 k else ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXPI] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_SHARED_APPLY; TR_BASIC_IXFUN_EQ] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `c0:C`) THEN
    TRANS_TAC EQ_TRANS
      `ring_sum k X (\a. if a = (g:C->idx) c0 then ring_1 k else ring_0 (k:A ring))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; RING_1];
      ASM_SMT_TAC[RING_SUM_EQ]];
    ASM_SMT_TAC[RING_SUM_EQ_0]]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_SHARED_RES = prove
 (`!(k:A ring) (J:B->bool) (J':C->bool) (f:B->S) g j X.
        FINITE J /\ FINITE J' /\ ~(J' = {}) /\ FINITE X /\
        (!c. c IN J' ==> j c IN J /\ f (j c) = g c)
        ==> tr_tensor_layout_res k (tr_tensor_layout_shared J f X)
              (tr_tensor_shared k J)
              (tr_tensor_layout_shared J' g X) (tr_tensor_shared k J')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(J:B->bool = {})` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_layout_res] THEN
  EXISTS_TAC `\p. if ixsnd p = ixfun J' (\c. ixapp J (ixfst p) ((j:C->B) c))
                  then ring_1 k else ring_0 (k:A ring)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN
    EXISTS_TAC `tr_tensor_layout_shared (J':C->bool) (g:C->S) X` THEN
    ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN;
      TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUM_SHARED_MUL; TR_TENSOR_LAYOUT_COND_01; TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN `!a. ixfun J' (\c. ixapp J (ixfun J (\i:B. a)) ((j:C->B) c)) =
                    ixfun J' (\c:C. a)` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN]; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_LABELS_SHARED_SUM THEN ASM_REWRITE_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_DROP = prove
 (`!(k:A ring) (Is:B->bool) (f:B->S) (Js:C->bool) (g:C->S) (X:idx->bool).
        field k /\ FINITE Is /\ FINITE Js /\ FINITE X /\ ~(X = {}) /\
        IMAGE g Js SUBSET IMAGE f Is
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is f X))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Js g X))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `Js:C->bool = {}` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_PURE THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
      TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE; tr_schanuel_tensor_price_raw_label] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
    EXISTS_TAC `\x:idx. ring_1 (k:A ring)` THEN
    SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; RING_1; TR_TENSOR_SHARED_APPLY; NOT_IN_EMPTY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `j:C->B`) THEN
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
    tr_schanuel_tensor_price_raw_label] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_LABELS_SHARED_RES THEN
  EXISTS_TAC `j:C->B` THEN ASM_MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_INJ = prove
 (`!(k:A ring) (Is:B->bool) (f:B->S) (X:idx->bool) Y (e:idx->idx).
        field k /\ FINITE Is /\ FINITE X /\ FINITE Y /\
        (!x. x IN X ==> e x IN Y) /\
        (!x y. x IN X /\ y IN X /\ e x = e y ==> x = y)
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is f Y))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is f X))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
    tr_schanuel_tensor_price_raw_label] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\a. tr_tensor_shared (k:A ring) (Is:B->bool)
                    (ixfun Is (\i. (e:idx->idx) (ixapp Is a i)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_RES_PULL; TR_TENSOR_SHARED_APPLY; TR_TENSOR_LAYOUT_COND_01;
      tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXFUN_IN_IXPI;
      TR_BASIC_IXAPP_IXFUN; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_FORALL_IN_IXPI] THEN
  ASM_SMT_TAC[TR_TENSOR_SHARED_APPLY; TR_BASIC_IXAPP_IXFUN]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_LE_BITS = prove
 (`!(k:A ring) (Is:B->bool) (f:B->S) (X:idx->bool) Y.
        field k /\ FINITE Is /\ FINITE X /\ ~(X = {}) /\
        FINITE Y /\ ~(Y = {}) /\ tr_tensor_bits X <= tr_tensor_bits Y
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is f Y))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is f X))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `CARD(X:idx->bool) <= CARD(Y:idx->bool)` MP_TAC THENL
   [UNDISCH_TAC `tr_tensor_bits (X:idx->bool) <= tr_tensor_bits (Y:idx->bool)` THEN
    ASM_SIMP_TAC[TR_TENSOR_BITS_LE_IFF; TR_TENSOR_RPOW_BITS; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`X:idx->bool`; `Y:idx->bool`] CARD_LE_INJ) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_INJ]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_LABEL = prove
 (`!(k:A ring) (a:S) b (X:idx->bool).
        FINITE X
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_edge k a b X) =
            tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_label k (:bool)
                 (\i. if i then b else a) X)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
    tr_schanuel_tensor_price_raw_rel] THEN DISJ1_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC
   [`\p. ixfun (:bool) (\i. if i then ixsnd p else ixfst p)`;
    `\z. ixpair (ixapp (:bool) z F) (ixapp (:bool) z T)`] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_edge; tr_schanuel_tensor_price_raw_label;
    tr_tensor_layout_shared; tr_tensor_layout_wire] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN ASM_SMT_TAC[FINITE_BOOL; TR_TENSOR_LAYOUT_LOCAL_FST;
     TR_TENSOR_LAYOUT_LOCAL_SND; ETA_AX];
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN CONJ_TAC THEN
    MP_TAC(ISPECL [`(:bool)`; `\i. tr_tensor_layout_atom (if i then b else a:S) (X:idx->bool)`]
           TR_TENSOR_LAYOUT_LOCAL_EVAL) THEN
    ASM_SMT_TAC[FINITE_BOOL];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      TR_BASIC_IXAPP_IXFUN;
                 FINITE_BOOL; IN_UNIV];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; FINITE_BOOL; TR_BASIC_FORALL_IN_IXPI; TR_BASIC_IXPAIR;
      TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ; FORALL_BOOL_THM];
    ASM_SMT_TAC[TR_TENSOR_WIRE_APPLY; TR_TENSOR_SHARED_APPLY; FINITE_BOOL]]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_SYMM = prove
 (`!(k:A ring) (a:S) b (X:idx->bool).
        FINITE X
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_edge k a b X) =
            tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_edge k b a X)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
    tr_schanuel_tensor_price_raw_rel] THEN DISJ1_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC [`\p. ixpair (ixsnd p) (ixfst p)`; `\p. ixpair (ixsnd p) (ixfst p)`] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_edge; tr_tensor_layout_wire] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_SND] THEN NO_TAC) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
               TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_TENSOR_WIRE_APPLY] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Width as price per bit.                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2 = prove
 (`FINITE (ixnums 2) /\ ~(ixnums 2 = {})`,
  REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; GSYM MEMBER_NOT_EMPTY; TR_BASIC_IN_IXNUMS] THEN
  MESON_TAC[ARITH_RULE `0 < 2`]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) f (Js:C->bool) g.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\ FINITE Js /\
        IMAGE f Is SUBSET IMAGE g Js
        ==> tr_schanuel_tensor_price_price_width k p Is f <=
            tr_schanuel_tensor_price_price_width k p Js g`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_price_width; TR_SCHANUEL_TENSOR_PRICE_PRICE_RES;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_DROP;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD; TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_D_WIDTH = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) g i j.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\
        i IN Is /\ j IN Is
        ==> tr_schanuel_tensor_price_price_d k p (g i) (g j) <=
            tr_schanuel_tensor_price_price_width k p Is g`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[tr_schanuel_tensor_price_price_d; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_LABEL;
    TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2; GSYM tr_schanuel_tensor_price_price_width] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO THEN
  ASM_REWRITE_TAC[FINITE_BOOL; SUBSET; FORALL_IN_IMAGE; IN_UNIV; FORALL_BOOL_THM] THEN
  ASM SET_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) a b.
        tr_schanuel_tensor_price_is_price k p
        ==> tr_schanuel_tensor_price_price_d k p a b =
            tr_schanuel_tensor_price_price_d k p b a`,
  REPEAT STRIP_TAC THEN SIMP_TAC[tr_schanuel_tensor_price_price_d;
    TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_SYMM; TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_LABEL_POW_PRICE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) g X n.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\ FINITE X
        ==> p (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is g (ixpow X n))) =
            &n * p (tr_schanuel_tensor_price_raw_obj k
                      (tr_schanuel_tensor_price_raw_label k Is g X))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_POW; TR_SCHANUEL_TENSOR_PRICE_PRICE_POW;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_POW_LE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) g X Y m n.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\
        &m * tr_tensor_bits X <= &n * tr_tensor_bits Y
        ==> &m * p (tr_schanuel_tensor_price_raw_obj k
                      (tr_schanuel_tensor_price_raw_label k Is g X)) <=
            &n * p (tr_schanuel_tensor_price_raw_obj k
                      (tr_schanuel_tensor_price_raw_label k Is g Y))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_LABEL_POW_PRICE; TR_SCHANUEL_TENSOR_PRICE_PRICE_RES;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_LE_BITS;
    TR_TENSOR_FLAT_PROFILE_IXPOW_NE; TR_TENSOR_BITS_FUN;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD]);;
let TR_SCHANUEL_TENSOR_PRICE_LABELS_PER_BIT = prove
 (`!P w b.
        &0 <= w /\ &0 <= b /\
        (!n m. &m <= &n * b ==> &m * w <= &n * P) /\
        (!n m. &n * b <= &m ==> &n * P <= &m * w)
        ==> P = w * b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "lo") (LABEL_TAC "hi")))) THEN
  ASM_CASES_TAC `P = w * b` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < abs(P - w * b)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:real` o MATCH_MP REAL_ARCH) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(SPEC `&n * b` FLOOR_POS) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  MP_TAC(SPEC `&n * b` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "lo" (MP_TAC o SPECL [`n:num`; `m:num`]) THEN
  REMOVE_THEN "hi" (MP_TAC o SPECL [`n:num`; `m + 1`]) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&m * w <= (&n * b) * w /\ (&n * b) * w <= (&m + &1) * w`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_ABS_MUL; REAL_ABS_NUM]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) g (X:idx->bool).
        tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\
        FINITE X /\ ~(X = {})
        ==> p (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is g X)) =
            tr_schanuel_tensor_price_price_width k p Is g * tr_tensor_bits X`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_price_width; TR_SCHANUEL_TENSOR_PRICE_LABELS_PER_BIT;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN;
    TR_TENSOR_BITS_NONNEG; TR_SCHANUEL_TENSOR_PRICE_LABELS_POW_LE;
    TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2; TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_EDGE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) a b (X:idx->bool).
        tr_schanuel_tensor_price_is_price k p /\ FINITE X /\ ~(X = {})
        ==> p (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k a b X)) =
            tr_schanuel_tensor_price_price_d k p a b * tr_tensor_bits X`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_schanuel_tensor_price_price_d;
    TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_LABEL; TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL; FINITE_BOOL; TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2;
    REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Shared selection.                                                         *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_RAW_SELECT = prove
 (`!(k:A ring) (Is:B->bool) (g:B->S) r (L:(S)layout) (Js:idx->bool)
    (u:idx->idx->A).
        field k /\ FINITE Is /\ tr_schanuel_tensor_price_raw k r /\
        tr_tensor_layout_supp (FST r) SUBSET IMAGE g Is /\
        tr_tensor_layout_supp L SUBSET IMAGE g Is /\
        FINITE Js /\ ~(Js = {}) /\
        (!j x. j IN Js /\ x IN tr_tensor_layout_fmt L
               ==> u j x IN ring_carrier k) /\
        (!j. j IN Js
             ==> tr_schanuel_tensor_price_obj_res k
                   (tr_schanuel_tensor_price_raw_obj k r)
                   (tr_schanuel_tensor_price_raw_obj k (L,u j)))
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_raw_obj k r)
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_label k Is g Js)))
              (tr_schanuel_tensor_price_raw_obj k
                 (L,(\x. ring_sum k Js (\j. u j x))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = IMAGE (g:B->S) Is` THEN
  SUBGOAL_THEN `FINITE (s:S->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_mul (k:A ring)
                (tr_schanuel_tensor_price_raw_obj k (r:(S)layout#(idx->A)))
                (tr_schanuel_tensor_price_raw_obj k
                   (tr_schanuel_tensor_price_raw_label k s (\a:S. a) Js))` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; tr_schanuel_tensor_price_raw; RING_SUM] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL;
      TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_DROP; IMAGE_ID; SUBSET_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
    tr_schanuel_tensor_price_raw; RING_SUM; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; tr_schanuel_tensor_price_raw_label] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_SUM_SHARED THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_FORMAT = prove
 (`!(k:A ring) (Is:B->bool) (g:B->S) r.
        field k /\ FINITE Is /\ tr_schanuel_tensor_price_raw k r /\
        ~(tr_tensor_layout_fmt (FST r) = {}) /\
        tr_tensor_layout_supp (FST r) SUBSET IMAGE g Is
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is g
                    (tr_tensor_layout_fmt (FST r))))
              (tr_schanuel_tensor_price_raw_obj k r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Is:B->bool`; `g:B->S`;
                 `tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A)`;
                 `FST(r:(S)layout#(idx->A))`; `tr_tensor_layout_fmt(FST(r:(S)layout#(idx->A)))`;
                 `\x y. ring_mul k (if y = x then ring_1 k else ring_0 k)
                                   (SND (r:(S)layout#(idx->A)) x)`]
        TR_SCHANUEL_TENSOR_PRICE_RAW_SELECT) THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW; TR_TENSOR_LAYOUT_FINITE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[tr_schanuel_tensor_price_raw_one] THEN
      MATCH_MP_TAC(SET_RULE `(s:S->bool) = {} ==> s SUBSET t`) THEN
      SIMP_TAC[tr_tensor_layout_supp; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY;
        TR_TENSOR_LAYOUT_REL_SUBSINGLE; FINITE_SING; IN_SING] THEN MESON_TAC[];
      ASM_SMT_TAC[RING_MUL; TR_TENSOR_LAYOUT_COND_01; tr_schanuel_tensor_price_raw];
      X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
      REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_OBJ] THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_PURE THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[tr_schanuel_tensor_price_raw] THEN ASM_SMT_TAC[RING_MUL;
         TR_TENSOR_LAYOUT_COND_01; tr_schanuel_tensor_price_raw];
        ALL_TAC] THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_EQ;
        TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_LOCAL_CONST; TR_TENSOR_LAYOUT_PURE_CONST;
        tr_schanuel_tensor_price_raw]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_OBJ; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj k
      (FST r,
       (\x. ring_sum k (tr_tensor_layout_fmt (FST r))
              (\j. ring_mul k (if x = j then ring_1 k else ring_0 k) (SND r j)))) =
    tr_schanuel_tensor_price_raw_obj (k:A ring) (r:(S)layout#(idx->A))`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (FST r))
      (\j. if j = x then SND (r:(S)layout#(idx->A)) x else ring_0 (k:A ring))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO; tr_schanuel_tensor_price_raw];
    ASM_SIMP_TAC[RING_SUM_DELTA] THEN ASM_SMT_TAC[tr_schanuel_tensor_price_raw]]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_COST = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) r (Is:B->bool) g.
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_raw k r /\ FINITE Is /\
        tr_tensor_layout_supp (FST r) SUBSET IMAGE g Is
        ==> p (tr_schanuel_tensor_price_raw_obj k r) <=
            tr_schanuel_tensor_price_price_width k p Is g *
            tr_tensor_bits (tr_tensor_layout_fmt (FST r))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO; REAL_LE_MUL;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG; TR_TENSOR_BITS_NONNEG;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; TR_SCHANUEL_TENSOR_PRICE_PRICE_RES;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_FORMAT; TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL; TR_TENSOR_LAYOUT_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* The power unit and comparison.                                            *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_coin = new_definition
 `tr_schanuel_tensor_price_coin (k:A ring) (s:S->bool) =
    tr_schanuel_tensor_price_raw_obj k
      (tr_schanuel_tensor_price_raw_label k s (\a. a) (ixnums 2))`;;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_SHARED = prove
 (`!(J:B->bool) (f:B->S) X.
        FINITE J /\ FINITE X
        ==> tr_tensor_layout_supp (tr_tensor_layout_shared J f X) SUBSET IMAGE f J`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_shared] THEN
  TRANS_TAC SUBSET_TRANS `UNIONS {tr_tensor_layout_supp ((\i. tr_tensor_layout_atom ((f:B->S) i) X)
    i) | i IN J}` THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PI; IN_UNIONS; IN_IMAGE;
    TR_TENSOR_LAYOUT_SUPP_ATOM]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_LABEL = prove
 (`!(k:A ring) (J:B->bool) (f:B->S) X.
        FINITE J /\ FINITE X
        ==> tr_schanuel_tensor_price_obj_supp k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k J f X)) SUBSET IMAGE f J`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ_LE;
    tr_schanuel_tensor_price_raw_label; TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_SHARED]);;

let TR_SCHANUEL_TENSOR_PRICE_COIN_NE = prove
 (`!(k:A ring) (s:S->bool).
        field k /\ FINITE s
        ==> tr_schanuel_tensor_price_coin k s IN tr_schanuel_tensor_price_obj k /\
            ~(tr_schanuel_tensor_price_coin k s = tr_schanuel_tensor_price_obj_zero k) /\
            tr_schanuel_tensor_price_obj_supp k (tr_schanuel_tensor_price_coin k s)
            SUBSET s`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_coin; TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE; TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2;
    TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_LABEL; IMAGE_ID]);;

let TR_SCHANUEL_TENSOR_PRICE_COIN_LARGE = prove
 (`!(k:A ring) (s:S->bool) x.
        field k /\ FINITE s /\ x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET s
        ==> ?N. !n. N <= n
                    ==> tr_schanuel_tensor_price_obj_res k
                          (tr_schanuel_tensor_price_obj_pow k
                             (tr_schanuel_tensor_price_coin k s) n) x`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [EXISTS_TAC `0` THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ZERO;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_COIN_NE];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  MP_TAC(SPEC `tr_tensor_bits (tr_tensor_layout_fmt (FST(x:(S)layout#(idx->A))))`
         REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS THEN
  EXISTS_TAC `tr_schanuel_tensor_price_raw_obj (k:A ring)
                (tr_schanuel_tensor_price_raw_label k (s:S->bool) (\a:S. a)
                   (tr_tensor_layout_fmt (FST(x:(S)layout#(idx->A)))))` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_COIN_NE;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_coin; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_POW;
      TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_LE_BITS;
      TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_FLAT_PROFILE_IXPOW_NE; TR_TENSOR_BITS_FUN;
      TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_FORMAT; IMAGE_ID; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_MENU_POW_SING = prove
 (`!(k:A ring) (s:S->bool) x n.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_tensor_tropical_pow (tr_schanuel_tensor_price_menu_ops k s) {x} n =
            {tr_schanuel_tensor_price_obj_pow k x n}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_menu_ops] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SMT_TAC[tr_tensor_tropical_pow; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_SING; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC]);;
let TR_SCHANUEL_TENSOR_PRICE_LABELS_EVENTUALLY_FINITE = prove
 (`!(s:B->bool) (P:B->num->bool).
        FINITE s /\ (!x. x IN s ==> ?N. !n. N <= n ==> P x n)
        ==> ?N. !x n. x IN s /\ N <= n ==> P x n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `Nf:B->num`) THEN
  MP_TAC(ISPEC `IMAGE (Nf:B->num) s` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_COIN_UNIT = prove
 (`!(k:A ring) (s:S->bool).
        field k /\ FINITE s
        ==> tr_tensor_tropical_is_power_unit (tr_schanuel_tensor_price_menu_ops k s)
              (tr_schanuel_tensor_price_menu_r k)
              {tr_schanuel_tensor_price_coin k s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_COIN_NE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_menu_ops; tr_tensor_tropical_is_power_unit;
    REWRITE_RULE[tr_schanuel_tensor_price_menu_ops] TR_SCHANUEL_TENSOR_PRICE_LABELS_MENU_POW_SING]
    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `m:(S)layout#(idx->A)->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[tr_schanuel_tensor_price_menu_on;
                                    tr_schanuel_tensor_price_menu; IN_ELIM_THM]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:(S)layout#(idx->A)->bool`;
                 `\x n. tr_schanuel_tensor_price_obj_res (k:A ring)
                          (tr_schanuel_tensor_price_obj_pow k
                             (tr_schanuel_tensor_price_coin k (s:S->bool)) n) x`]
         TR_SCHANUEL_TENSOR_PRICE_LABELS_EVENTUALLY_FINITE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COIN_LARGE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_menu_r; TR_SCHANUEL_TENSOR_PRICE_DOMINATED_TX;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; tr_schanuel_tensor_price_dominated]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_PRICES = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        FINITE U /\ tr_schanuel_tensor_price_live k U /\
        FINITE V /\ tr_schanuel_tensor_price_live k V /\
        (!p x. tr_schanuel_tensor_price_is_price k p /\ x IN U
               ==> ?y. y IN V /\ p x <= p y)
        ==> tr_schanuel_tensor_price_asymptotic_order k U V`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?t:S->bool. FINITE t /\ ~(t = {}) /\
                (!x. x IN (U:(S)layout#(idx->A)->bool) UNION V
                     ==> tr_schanuel_tensor_price_obj_supp (k:A ring) x SUBSET t)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `(@a:S. T) INSERT
                UNIONS (IMAGE (tr_schanuel_tensor_price_obj_supp (k:A ring))
                              ((U:(S)layout#(idx->A)->bool) UNION V))` THEN
    ASM_SIMP_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; FINITE_UNIONS; FINITE_IMAGE; FINITE_UNION;
      FORALL_IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:S->bool`] TR_SCHANUEL_TENSOR_PRICE_COIN_NE) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:S->bool`] TR_SCHANUEL_TENSOR_PRICE_COIN_UNIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_MENU_COMPARE_OF_UNIT THEN
  MAP_EVERY EXISTS_TAC [`t:S->bool`; `tr_schanuel_tensor_price_coin (k:A ring) (t:S->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(U:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu (k:A ring) /\
                (V:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_schanuel_tensor_price_menu; IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[tr_schanuel_tensor_price_menu_on; IN_ELIM_THM] THEN ASM SET_TAC[];
    ASM_REWRITE_TAC[tr_schanuel_tensor_price_menu_on; IN_ELIM_THM] THEN ASM SET_TAC[];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_LE_PAY]]);;

(* ------------------------------------------------------------------------- *)
(* A consequence of the comparison law: it cites the theorem above.          *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) V.
        field k /\
        x IN tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        FINITE V /\ tr_schanuel_tensor_price_live k V /\
        (!p. tr_schanuel_tensor_price_is_price k p ==> ?y. y IN V /\ p x <= p y)
        ==> tr_schanuel_tensor_price_asymptotic_span k x V`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_BUY THEN
  MAP_EVERY EXISTS_TAC
   [`{x:(S)layout#(idx->A),tr_schanuel_tensor_price_obj_one k}`;
    `tr_schanuel_tensor_price_obj_supp (k:A ring) (x:(S)layout#(idx->A)) UNION
     UNIONS (IMAGE (tr_schanuel_tensor_price_obj_supp k)
                   (V:(S)layout#(idx->A)->bool))`] THEN
  ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; FINITE_UNION;
               FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP] THEN
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_PRICES THEN
  ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; FINITE_INSERT;
               FINITE_SING] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_live; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG]);;

(* ------------------------------------------------------------------------- *)
(* Motion.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_RELAY = prove
 (`!(k:A ring) (t:idx->A) (L:(S)layout) (M:(S)layout) (Is:B->bool)
    (c:B->idx->idx) a b (Y:idx->bool).
        field k /\ tr_tensor_layout_fmt M = tr_tensor_layout_fmt L /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        FINITE Is /\ FINITE Y /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L ==> c i x IN Y) /\
        (!i. i IN Is ==> tr_tensor_layout_at L (b i) (c i)) /\
        (!i. i IN Is ==> tr_tensor_layout_at M (a i) (c i)) /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
               (!i. i IN Is ==> c i x = c i y)
               ==> x = y)
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_raw_obj k (L,t))
                 (tr_schanuel_tensor_price_obj_product k Is
                    (\i. tr_schanuel_tensor_price_raw_obj k
                           (tr_schanuel_tensor_price_raw_edge k (a i) (b i) Y))))
              (tr_schanuel_tensor_price_raw_obj k (M,t))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ; GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW; tr_schanuel_tensor_price_raw;
      TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; tr_schanuel_tensor_price_raw_pi;
              tr_schanuel_tensor_price_raw_edge] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC
   `\y. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
          (\z. ring_mul k
                 (tr_tensor_tmul k (t:idx->A)
                    (tr_tensor_tpi k (Is:B->bool) (\i. tr_tensor_wire k))
                    ((\p. ixpair (ixsnd p)
                            (ixfun Is (\i. ixpair ((c:B->idx->idx) i (ixfst p))
                                                  (c i (ixsnd p))))) (ixpair y z)))
                 ((\p:idx. ring_1 k) (ixpair y z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_PULL_CONTRACT THEN CONJ_TAC THENL
     [REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
                   TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR] THEN
      ASM_SMT_TAC[RING_MUL; RING_PRODUCT; TR_TENSOR_TPI_APPLY];
      ALL_TAC] THEN
    SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; RING_1] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_layout_wire] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
      EXISTS_TAC `M:(S)layout` THEN REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST];
      MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
      EXISTS_TAC `L:(S)layout` THEN REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND]] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_LOCAL_ATOM THEN ASM_SIMP_TAC[];
    ALL_TAC]
 THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN `y IN tr_tensor_layout_fmt (L:(S)layout)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY] THEN
  ASM_SIMP_TAC[TR_TENSOR_TPI_APPLY; TR_TENSOR_WIRE_APPLY;
    TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
      (\z. if z = y then (t:idx->A) y else ring_0 (k:A ring))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO; RING_0];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_RELAY_COST = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (t:idx->A) (L:(S)layout)
    (M:(S)layout) (Is:B->bool) (c:B->idx->idx) a b (Y:idx->bool).
        tr_schanuel_tensor_price_is_price k p /\
        tr_tensor_layout_fmt M = tr_tensor_layout_fmt L /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        FINITE Is /\ FINITE Y /\ ~(Y = {}) /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L ==> c i x IN Y) /\
        (!i. i IN Is ==> tr_tensor_layout_at L (b i) (c i)) /\
        (!i. i IN Is ==> tr_tensor_layout_at M (a i) (c i)) /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
               (!i. i IN Is ==> c i x = c i y)
               ==> x = y)
        ==> p (tr_schanuel_tensor_price_raw_obj k (M,t)) <=
            p (tr_schanuel_tensor_price_raw_obj k (L,t)) +
            sum Is (\i. tr_schanuel_tensor_price_price_d k p (a i) (b i)) *
            tr_tensor_bits Y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
              TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw (k:A ring) ((L:(S)layout),(t:idx->A)) /\
                tr_schanuel_tensor_price_raw k ((M:(S)layout),t)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  ABBREV_TAC `E = tr_schanuel_tensor_price_obj_product (k:A ring) (Is:B->bool)
                   (\i. tr_schanuel_tensor_price_raw_obj k
                          (tr_schanuel_tensor_price_raw_edge k ((a:B->S) i) (b i) Y))` THEN
  SUBGOAL_THEN `(E:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN THEN
    ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(p:(S)layout#(idx->A)->real)
      (tr_schanuel_tensor_price_obj_mul k
         (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(t:idx->A))) E)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_RES THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN
    EXPAND_TAC "E" THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RELAY THEN
    EXISTS_TAC `c:B->idx->idx` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(p:(S)layout#(idx->A)->real)
      (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(t:idx->A))) + p E` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_LADD] THEN EXPAND_TAC "E" THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `Is:B->bool`;
                 `\i. tr_schanuel_tensor_price_raw_obj (k:A ring)
                        (tr_schanuel_tensor_price_raw_edge k ((a:B->S) i) (b i) Y)`]
         TR_SCHANUEL_TENSOR_PRICE_PRICE_PROD_LE) THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN] THEN
  MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN
  ASM_SMT_TAC[SUM_RMUL; SUM_EQ; TR_SCHANUEL_TENSOR_PRICE_PRICE_EDGE]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PURE_COST = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) r.
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_raw k r /\
        tr_tensor_layout_pure k (FST r) (SND r)
        ==> p (tr_schanuel_tensor_price_raw_obj k r) = &0`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD; TR_SCHANUEL_TENSOR_PRICE_PRICE_RES;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_PURE; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (x:(S')layout#(idx->A)) a.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k
        ==> p (tr_schanuel_tensor_price_obj_map k (\s:S'. a) x) = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_PURE_COST THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw_map] THEN CONJ_TAC THENL
   [UNDISCH_TAC `tr_schanuel_tensor_price_raw (k:A ring) (x:(S')layout#(idx->A))` THEN
    REWRITE_TAC[tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_REL_MAP];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `a:S` THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_MAP; tr_tensor_layout_at; TR_TENSOR_LAYOUT_SEPARATE;
    tr_schanuel_tensor_price_raw]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_STAR = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) g a.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Is
        ==> tr_schanuel_tensor_price_price_width k p Is g <=
            sum Is (\i. tr_schanuel_tensor_price_price_d k p a (g i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
              TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:(S)layout#(idx->A)->real`; `tr_tensor_shared (k:A ring) (Is:B->bool)`;
    `tr_tensor_layout_map (tr_tensor_layout_shared (Is:B->bool) (g:B->S) (ixnums 2))
                          (\s:S. (a:S))`;
    `tr_tensor_layout_shared (Is:B->bool) (g:B->S) (ixnums 2)`;
    `Is:B->bool`; `\(i:B) (x:idx). ixapp (Is:B->bool) x i`; `g:B->S`; `\i:B. (a:S)`;
    `ixnums 2`] TR_SCHANUEL_TENSOR_PRICE_PRICE_RELAY_COST) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_REL_SHARED;
               TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[TR_TENSOR_SHARED_APPLY; TR_TENSOR_LAYOUT_COND_01];
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
      ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_SEPARATE];
      ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_SHARED;
        TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2];
      ASM_SMT_TAC[TR_BASIC_IXPI_EXT]];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_label; tr_schanuel_tensor_price_price_width;
    tr_schanuel_tensor_price_raw_map; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE; TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN;
    TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2; SUM_EQ;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_MOVE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (r:(S')layout#(idx->A)) s
    (f:S'->S) g.
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_raw k r /\ FINITE s /\
        tr_tensor_layout_supp (FST r) SUBSET s
        ==> p (tr_schanuel_tensor_price_obj_map k f
                 (tr_schanuel_tensor_price_raw_obj k r)) <=
            p (tr_schanuel_tensor_price_obj_map k g
                 (tr_schanuel_tensor_price_raw_obj k r)) +
            sum s (\i. tr_schanuel_tensor_price_price_d k p (f i) (g i)) *
            tr_tensor_bits (tr_tensor_layout_fmt (FST r))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
              TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ASM_CASES_TAC `tr_schanuel_tensor_price_raw_obj k (r:(S')layout#(idx->A)) =
                 tr_schanuel_tensor_price_obj_zero k` THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ZERO; REAL_LE_MUL; TR_TENSOR_BITS_NONNEG;
     SUM_POS_LE;
     TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(tr_tensor_layout_fmt (FST(r:(S')layout#(idx->A))) = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ; tr_schanuel_tensor_price_raw_map] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_RELAY_COST THEN
  EXISTS_TAC `\(i:S') (x:idx). tr_tensor_layout_coord (FST(r:(S')layout#(idx->A))) i x` THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_FINITE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw];
    SIMP_TAC[TR_TENSOR_LAYOUT_REL_COORD];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_AT_MAP; ETA_AX; TR_TENSOR_LAYOUT_AT_COORD];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_AT_MAP; ETA_AX; TR_TENSOR_LAYOUT_AT_COORD];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_SEPARATE; TR_TENSOR_LAYOUT_COORD_EQ_IFF;
      TR_TENSOR_LAYOUT_REL_OF_NOT_MEM]]);;

(* ------------------------------------------------------------------------- *)
(* Motion, continued.                                                        *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_PRICE_EMPTY_SITES = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k x = {}
        ==> p x = &0`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  SUBGOAL_THEN `tr_tensor_layout_supp (FST(x:(S)layout#(idx->A))) = {}` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; TR_SCHANUEL_TENSOR_PRICE_PRICE_PURE_COST;
    TR_TENSOR_LAYOUT_PURE_CONGR; TR_TENSOR_LAYOUT_PURE_CONST; tr_schanuel_tensor_price_raw;
    TR_TENSOR_LAYOUT_SUBSINGLETON_OF_SUPP]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_BOUND = prove
 (`!(k:A ring) (D:S->S->real) (x:(S)layout#(idx->A)).
        field k /\ x IN tr_schanuel_tensor_price_obj k
        ==> ?M s. FINITE s /\
                  !p. tr_schanuel_tensor_price_is_price k p /\
                      (!a b. a IN s /\ b IN s
                             ==> tr_schanuel_tensor_price_price_d k p a b <= D a b)
                      ==> p x <= M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  MAP_EVERY EXISTS_TAC
   [`sum (tr_tensor_layout_supp (FST(x:(S)layout#(idx->A))))
         (\i. (D:S->S->real) i (@a:S. T)) *
     tr_tensor_bits (tr_tensor_layout_fmt (FST(x:(S)layout#(idx->A))))`;
    `(@a:S. T) INSERT tr_tensor_layout_supp (FST(x:(S)layout#(idx->A)))`] THEN
  REWRITE_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_FINITE_SUPP] THEN
  X_GEN_TAC `p:(S)layout#(idx->A)->real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `x:(S)layout#(idx->A)`;
                 `tr_tensor_layout_supp (FST(x:(S)layout#(idx->A)))`;
                 `\s:S. s`; `\s:S. (@a:S. T)`] TR_SCHANUEL_TENSOR_PRICE_PRICE_MOVE) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP; SUBSET_REFL] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID; TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE;
               REAL_ADD_LID] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SMT_TAC[TR_TENSOR_BITS_NONNEG; SUM_LE;
    TR_TENSOR_LAYOUT_FINITE_SUPP]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE = prove
 (`!k:A ring.
        topspace (tr_schanuel_tensor_price_price_topology k) =
        (tr_schanuel_tensor_price_price k:((S)layout#(idx->A)->real)->bool)`,
  GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_topology; TOPSPACE_SUBTOPOLOGY;
    TOPSPACE_PRODUCT_TOPOLOGY; EXTENSION; IN_INTER; cartesian_product; IN_ELIM_THM; o_THM;
    TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; tr_schanuel_tensor_price_is_price; IN]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT = prove
 (`!(k:A ring) (D:S->S->real).
        field k
        ==> compact_in (tr_schanuel_tensor_price_price_topology k)
              {p:(S)layout#(idx->A)->real |
                 p IN tr_schanuel_tensor_price_price k /\
                 !a b. tr_schanuel_tensor_price_price_d k p a b <= D a b}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT_OF THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{p:(S)layout#(idx->A)->real |
         p IN tr_schanuel_tensor_price_price k /\
         !a b. tr_schanuel_tensor_price_price_d k p a b <= D a b} =
      INTERS {{p | p IN topspace (tr_schanuel_tensor_price_price_topology (k:A ring)) /\
                   tr_schanuel_tensor_price_price_d k p a b IN {x | x <= D a b}} |
              a IN (:S) /\ b IN (:S)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV;
                  TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_INTERS THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MEMBER_NOT_EMPTY];
      ALL_TAC] THEN
    ASM_SMT_TAC[CLOSED_IN_CONTINUOUS_MAP_PREIMAGE; TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_D;
      REAL_CLOSED_IN; REAL_CLOSED_HALFSPACE_LE];
    X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_PRICE_BOUND) THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC]]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_ULTRA_COMPACT = prove
 (`!(top:B topology) K (f:C->B) u.
        compact_in top K /\ lib_ultrafilter u /\ eventually (\i. f i IN K) u
        ==> ?l. l IN K /\ limit top f l u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lib_ultrafilter]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
  SUBGOAL_THEN
   `!l. l IN K ==> ?U. open_in top U /\ l IN U /\
                       eventually (\i. ~((f:C->B) i IN U)) u`
  MP_TAC THENL
   [ASM_SMT_TAC[limit; compact_in];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `G:B->B->bool`) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [compact_in]) THEN
  DISCH_THEN(MP_TAC o SPEC `IMAGE (G:B->B->bool) K` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[] THEN
  REWRITE_TAC[EXISTS_FINITE_SUBSET_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `F0:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `eventually (\i. !l:B. l IN (F0:B->bool) ==> ~((f:C->B) i IN (G:B->B->bool) l)) u`
  MP_TAC THENL
   [ASM_CASES_TAC `F0:B->bool = {}` THENL
     [ASM_REWRITE_TAC[NOT_IN_EMPTY; EVENTUALLY_TRUE]; ALL_TAC] THEN
    ASM_SIMP_TAC[EVENTUALLY_FORALL] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `eventually (\i:C. F) u` MP_TAC THENL
   [MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\i. (f:C->B) i IN K /\
                    (!l:B. l IN (F0:B->bool) ==> ~(f i IN (G:B->B->bool) l))` THEN
    ASM_REWRITE_TAC[EVENTUALLY_AND] THEN
    X_GEN_TAC `i:C` THEN
    UNDISCH_TAC `K SUBSET UNIONS (IMAGE (G:B->B->bool) F0)` THEN
    REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ASM_REWRITE_TAC[EVENTUALLY_FALSE]]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_ULTRALIMIT = prove
 (`!(k:A ring) (D:S->S->real) (f:B->(S)layout#(idx->A)->real) (u:B net).
        field k /\ lib_ultrafilter u /\
        (!i. f i IN tr_schanuel_tensor_price_price k) /\
        (!a b. eventually (\i. tr_schanuel_tensor_price_price_d k (f i) a b <= D a b) u)
        ==> ?q. limit (tr_schanuel_tensor_price_price_topology k) f q u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [lib_ultrafilter]) THEN
  SUBGOAL_THEN
   `!x:(S)layout#(idx->A). x IN tr_schanuel_tensor_price_obj k
        ==> ?l. limit euclideanreal (\i. (f:B->(S)layout#(idx->A)->real) i x) l u`
  MP_TAC THENL
   [X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_PRICE_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:real` (X_CHOOSE_THEN `s:S->bool` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`euclideanreal`; `real_interval[&0,M]`;
                   `\i. (f:B->(S)layout#(idx->A)->real) i x`; `u:B net`]
           TR_SCHANUEL_TENSOR_PRICE_LABELS_ULTRA_COMPACT) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEANREAL_INTERVAL] THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\i. !a b. a IN (s:S->bool) /\ b IN s
                     ==> tr_schanuel_tensor_price_price_d k
                           ((f:B->(S)layout#(idx->A)->real) i) a b <= D a b` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_REAL_INTERVAL; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG;
       TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`u:B net`;
                   `\(ab:S#S) i. tr_schanuel_tensor_price_price_d k
                                   ((f:B->(S)layout#(idx->A)->real) i) (FST ab) (SND ab) <=
                                 D (FST ab) (SND ab)`;
                   `(s:S->bool) CROSS s`] EVENTUALLY_FORALL) THEN
    ASM_SIMP_TAC[FINITE_CROSS; FORALL_IN_CROSS] THEN
    ASM_CASES_TAC `(s:S->bool) = {}` THENL
     [ASM_REWRITE_TAC[NOT_IN_EMPTY; EVENTUALLY_TRUE]; ALL_TAC] THEN
    ASM_SMT_TAC[CROSS_EQ_EMPTY];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `v:(S)layout#(idx->A)->real`) THEN
  EXISTS_TAC `RESTRICTION (tr_schanuel_tensor_price_obj (k:A ring))
                (v:(S)layout#(idx->A)->real)` THEN
  SUBGOAL_THEN
   `limit (product_topology (tr_schanuel_tensor_price_obj (k:A ring)) (\x. euclideanreal))
          (f:B->(S)layout#(idx->A)->real) (RESTRICTION (tr_schanuel_tensor_price_obj k) v) u`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIMIT_COMPONENTWISE; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(GEN_ALL ALWAYS_EVENTUALLY) THEN X_GEN_TAC `i:B` THEN
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM; o_THM;
                  TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; tr_schanuel_tensor_price_is_price; IN];
      ASM_SMT_TAC[RESTRICTION]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; tr_schanuel_tensor_price_price_topology; LIMIT_SUBTOPOLOGY;
    LIMIT_IN_CLOSED_IN; TR_SCHANUEL_TENSOR_PRICE_PRICE_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Sharp shared-label summation.                                             *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_LABELS_RING_SUM_GROUP = prove
 (`!(k:A ring) (W:C->bool) (J:D->bool) (fp:C->D) (h:C->A).
        FINITE W /\ FINITE J /\ (!b. b IN W ==> fp b IN J) /\
        (!b. b IN W ==> h b IN ring_carrier k)
        ==> ring_sum k W h =
            ring_sum k J (\c. ring_sum k {b | b IN W /\ fp b = c} h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM_RESTRICT_SET] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:C` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (J:D->bool)
      (\c. if c = (fp:C->D) b then (h:C->A) b else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[] THEN MESON_TAC[];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_RES_WORD_TYPE = prove
 (`!(k:A ring) n (f:num->B) g (L:(S)layout) (TT:B->idx->A).
        tr_tensor_word_type n f = tr_tensor_word_type n g
        ==> tr_tensor_layout_res k (tr_tensor_layout_pow L n)
              (tr_tensor_tpi k {j | j < n} (\j. TT (f j)))
              (tr_tensor_layout_pow L n)
              (tr_tensor_tpi k {j | j < n} (\j. TT (g j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_PERM_OF_WORD_TYPE_EQ) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC
   `\y. tr_tensor_tpi (k:A ring) {j:num | j < n}
          (\j. (TT:B->idx->A) ((f:num->B) j))
          ((\x. ixfun {i:num | i < n}
                  (\i. ixapp {i:num | i < n} x ((e:num->num) i))) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_PULL THEN
    REWRITE_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT] THEN
    ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_LOCAL_REINDEX; BIJ; INJ];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  SIMP_TAC[TR_TENSOR_TPI_APPLY] THEN
  TRANS_TAC EQ_TRANS `ring_product (k:A ring) {j:num | j < n} (\j. (TT:B->idx->A) ((f:num->B) j)
    (ixapp {j | j < n} y ((e:num->num) j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN
    SIMP_TAC[IN_ELIM_THM; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (e:num->num) {j | j < n} = {j | j < n}` MP_TAC THENL
   [UNDISCH_TAC `BIJ (e:num->num) {j | j < n} {j | j < n}` THEN
    REWRITE_TAC[BIJ; INJ; SURJ] THEN SET_TAC[];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM th])] THEN
  ASM_SMT_TAC[RING_PRODUCT_IMAGE; BIJ; INJ; RING_PRODUCT_EQ; o_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_OBJ_PRODUCT_MUL = prove
 (`!(k:A ring) (J:B->bool) (f:B->(S)layout#(idx->A)) g.
        FINITE J /\
        (!i. i IN J ==> f i IN tr_schanuel_tensor_price_obj k /\
                        g i IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_obj_product k J
              (\i. tr_schanuel_tensor_price_obj_mul k (f i) (g i)) =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_product k J f)
              (tr_schanuel_tensor_price_obj_product k J g)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:B`; `J:B->bool`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT o lhand o snd) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_MUL_SWAP4 THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_TXS_MEM = prove
 (`!(k:A ring) (L:(S)layout) (Js:idx->bool) (t:idx->idx->A) (Is:B->bool) (g:B->S) V n b.
        field k /\ FINITE Is /\ FINITE Js /\ V SUBSET tr_schanuel_tensor_price_obj k /\
        (!j x. j IN Js /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!j. j IN Js
             ==> tr_schanuel_tensor_price_obj_mul k
                   (tr_schanuel_tensor_price_raw_obj k (L,t j))
                   (tr_schanuel_tensor_price_raw_obj k
                      (tr_schanuel_tensor_price_raw_label k Is g Js)) IN V) /\
        b IN ixpow Js n
        ==> tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_pow L n,
                  tr_tensor_tpi k {j | j < n} (\j. t (ixapp {i:num | i < n} b j))))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Is g (ixpow Js n))) IN
            tr_schanuel_tensor_price_set_pow k V n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. j < n ==> ixapp {i:num | i < n} b j IN (Js:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; FINITE_NUMSEG_LT; ixpow];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_POW] THEN
  EXISTS_TAC `\j. tr_schanuel_tensor_price_obj_mul (k:A ring)
                   (tr_schanuel_tensor_price_raw_obj k
                      ((L:(S)layout),(t:idx->idx->A) (ixapp {i:num | i < n} b j)))
                   (tr_schanuel_tensor_price_raw_obj k
                      (tr_schanuel_tensor_price_raw_label k (Is:B->bool) (g:B->S) Js))` THEN
  ASM_SIMP_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SCHANUEL_TENSOR_PRICE_LABELS_OBJ_PRODUCT_MUL o
    rand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN;
               tr_schanuel_tensor_price_raw] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_product (k:A ring) {j | j < n}
      (\j. tr_schanuel_tensor_price_raw_obj k
             (tr_schanuel_tensor_price_raw_label k (Is:B->bool) (g:B->S) Js)) =
    tr_schanuel_tensor_price_raw_obj k
      (tr_schanuel_tensor_price_raw_label k Is g (ixpow Js n))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_POW; tr_schanuel_tensor_price_obj_pow;
     tr_schanuel_tensor_price_obj_product; tr_schanuel_tensor_price_raw_power];
    ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | j < (n:num)}`;
                 `\j. ((L:(S)layout),(t:idx->idx->A) (ixapp {i:num | i < n} b j))`]
         TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; tr_schanuel_tensor_price_raw] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_pi; tr_tensor_layout_pow]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_TXS_CLASS = prove
 (`!(k:A ring) (L:(S)layout) (Js:idx->bool) (t:idx->idx->A) (Is:B->bool) (g:B->S)
    n b0 (cd:idx->idx) c.
        field k /\ FINITE Is /\ FINITE Js /\ ~(Js = {}) /\
        (!j x. j IN Js /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        tr_tensor_layout_supp L SUBSET IMAGE g Is /\
        b0 IN ixpow Js n /\
        (!b. b IN ixpow Js n /\ cd b = c
             ==> tr_tensor_word_type n (ixapp {i:num | i < n} b0) =
                 tr_tensor_word_type n (ixapp {i:num | i < n} b))
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_tensor_layout_pow L n,
                     tr_tensor_tpi k {m | m < n} (\m. t (ixapp {i:num | i < n} b0 m))))
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_label k Is g (ixpow Js n))))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_pow L n,
                  (\z. ring_sum k {b | b IN ixpow Js n /\ cd b = c}
                         (\b. tr_tensor_tpi k {m | m < n}
                                (\m. t (ixapp {i:num | i < n} b m)) z))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_layout_supp (tr_tensor_layout_pow (L:(S)layout) n) SUBSET
                IMAGE (g:B->S) Is` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_LAYOUT_SUPP_POW; SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `!b. b IN ixpow Js n
                    ==> !z. z IN tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(S)layout) n)
                            ==> tr_tensor_tpi (k:A ring) {m | m < n}
                                  (\m. (t:idx->idx->A) (ixapp {i:num | i < n} b m)) z IN
                                ring_carrier k`
  ASSUME_TAC THENL [SIMP_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `Is:B->bool`; `g:B->S`;
    `(tr_tensor_layout_pow (L:(S)layout) n,
      tr_tensor_tpi (k:A ring) {m | m < n} (\m. (t:idx->idx->A) (ixapp {i:num | i < n} b0 m)))`;
    `tr_tensor_layout_pow (L:(S)layout) n`; `ixpow (Js:idx->bool) n`;
    `\b z. if (cd:idx->idx) b = c
           then tr_tensor_tpi (k:A ring) {m | m < n}
                  (\m. (t:idx->idx->A) (ixapp {i:num | i < n} b m)) z
           else ring_0 k`] TR_SCHANUEL_TENSOR_PRICE_RAW_SELECT) THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_IXPOW_NE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[tr_schanuel_tensor_price_raw];
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(cd:idx->idx) b = c` THEN ASM_REWRITE_TAC[] THENL
       [ALL_TAC;
        ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ZERO; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
          tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF]] THEN
      ASM_SIMP_TAC[ETA_AX; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; tr_schanuel_tensor_price_raw;
        TR_SCHANUEL_TENSOR_PRICE_LABELS_RES_WORD_TYPE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_RESTRICT_SET]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_WORD_TYPE_OFF = prove
 (`!(Js:idx->bool) n b a.
        b IN ixpow Js n /\ ~(a IN Js)
        ==> tr_tensor_word_type n (ixapp {i:num | i < n} b) a = 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_word_type] THEN
  SUBGOAL_THEN `{j | j < n /\ ixapp {i:num | i < n} b j = (a:idx)} = {}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP];
    REWRITE_TAC[CARD_CLAUSES]]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_WORD_TYPE_IN = prove
 (`!(Js:idx->bool) n b.
        b IN ixpow Js n
        ==> tr_tensor_word_type n (ixapp {i:num | i < n} b) IN
            {a:idx->num | !i. if i IN Js then a i <= n else a i = 0}`,
  ASM_SMT_TAC[TR_TENSOR_WORD_TYPE_LE; TR_SCHANUEL_TENSOR_PRICE_LABELS_WORD_TYPE_OFF]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_WORD_CODE = prove
 (`!(Js:idx->bool) n.
        FINITE Js
        ==> ?cd:idx->idx.
              (!b b'. b IN ixpow Js n /\ b' IN ixpow Js n /\ cd b = cd b'
                      ==> tr_tensor_word_type n (ixapp {i:num | i < n} b) =
                          tr_tensor_word_type n (ixapp {i:num | i < n} b')) /\
              CARD (IMAGE cd (ixpow Js n)) <=
              CARD {a:idx->num | !i. if i IN Js then a i <= n else a i = 0}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {a:idx->num | !i. if i IN Js then a i <= n else a i = 0}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Js:idx->bool`; `n:num`] TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
    ASM_SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  EXISTS_TAC `\b. ixfun (Js:idx->bool)
                    (\a. Ixn (tr_tensor_word_type n (ixapp {i:num | i < n} b) a))` THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IDX_INJ] THEN
    ASM_SMT_TAC[FUN_EQ_THM; TR_SCHANUEL_TENSOR_PRICE_LABELS_WORD_TYPE_OFF];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD (IMAGE (\a:idx->num. ixfun (Js:idx->bool) (\x. Ixn (a x)))
                {a:idx->num | !i. if i IN Js then a i <= n else a i = 0})` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `tr_tensor_word_type n (ixapp {i:num | i < n} b)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_WORD_TYPE_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_TXS_SUPPLIED = prove
 (`!(k:A ring) (L:(S)layout) (Js:idx->bool) (t:idx->idx->A) (Is:B->bool) (g:B->S) V n p.
        field k /\ FINITE Is /\ FINITE Js /\ ~(Js = {}) /\
        (!j x. j IN Js /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        tr_tensor_layout_supp L SUBSET IMAGE g Is /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        (!j. j IN Js
             ==> tr_schanuel_tensor_price_obj_mul k
                   (tr_schanuel_tensor_price_raw_obj k (L,t j))
                   (tr_schanuel_tensor_price_raw_obj k
                      (tr_schanuel_tensor_price_raw_label k Is g Js)) IN V) /\
        tr_tensor_bits {a:idx->num | !i. if i IN Js then a i <= n else a i = 0} <= p
        ==> tr_schanuel_tensor_price_supplied k
              (tr_schanuel_tensor_price_obj_pow k
                 (tr_schanuel_tensor_price_raw_obj k (L,(\x. ring_sum k Js (\j. t j x)))) n)
              (tr_schanuel_tensor_price_set_pow k V n) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_LABELS_WORD_CODE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cd:idx->idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE {a:idx->num | !i. if i IN Js then a i <= n else a i = 0} /\
                ~({a:idx->num | !i. if i IN Js then a i <= n else a i = 0} = {})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Js:idx->bool`; `n:num`] TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
    ASM_SMT_TAC[HAS_SIZE];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_supplied] THEN
  EXISTS_TAC `tr_schanuel_tensor_price_raw_power (k:A ring)
                ((L:(S)layout),(\x. ring_sum k Js (\j. (t:idx->idx->A) j x))) n` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_price_raw_power] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; tr_schanuel_tensor_price_raw; RING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_power; tr_schanuel_tensor_price_raw_pi;
              GSYM tr_tensor_layout_pow] THEN
  EXISTS_TAC `IMAGE (cd:idx->idx) (ixpow Js n)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; TR_TENSOR_FLAT_PROFILE_IXPOW_NE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_BITS_LE_IFF; FINITE_IMAGE; IMAGE_EQ_EMPTY;
      TR_TENSOR_FLAT_PROFILE_IXPOW_NE];
    ALL_TAC] THEN
  EXISTS_TAC `\c z. ring_sum (k:A ring) {b | b IN ixpow Js n /\ (cd:idx->idx) b = c}
                     (\b. tr_tensor_tpi k {m | m < n}
                            (\m. (t:idx->idx->A) (ixapp {i:num | i < n} b m)) z)` THEN
  REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:idx` THEN REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TPI_APPLY] THEN
    MP_TAC(ISPECL [`k:A ring`; `{i:num | i < n}`; `\i:num. (Js:idx->bool)`;
                   `\(m:num) (j:idx). (t:idx->idx->A) j (ixapp {i:num | i < n} z m)`]
           TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_LABELS_RING_SUM_GROUP THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; RING_PRODUCT; FINITE_IMAGE; TR_TENSOR_FLAT_PROFILE_IXPOW_NE];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `b0:idx` THEN DISCH_TAC THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_mul (k:A ring)
                (tr_schanuel_tensor_price_raw_obj k
                   (tr_tensor_layout_pow (L:(S)layout) n,
                    tr_tensor_tpi k {j | j < n}
                      (\j. (t:idx->idx->A) (ixapp {i:num | i < n} b0 j))))
                (tr_schanuel_tensor_price_raw_obj k
                   (tr_schanuel_tensor_price_raw_label k (Is:B->bool) (g:B->S)
                      (ixpow Js n)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_LABELS_TXS_MEM THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_LABELS_TXS_CLASS THEN ASM_SMT_TAC[]]);;

let TR_SCHANUEL_TENSOR_PRICE_TX_SUM = prove
 (`!(k:A ring) (L:(S)layout) (Js:idx->bool) (t:idx->idx->A) (Is:B->bool) g V.
        field k /\ FINITE Is /\ FINITE Js /\ ~(Js = {}) /\
        (!j x. j IN Js /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        tr_tensor_layout_supp L SUBSET IMAGE g Is /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k V /\
        (!j. j IN Js
             ==> tr_schanuel_tensor_price_obj_mul k
                   (tr_schanuel_tensor_price_raw_obj k (L,t j))
                   (tr_schanuel_tensor_price_raw_obj k
                      (tr_schanuel_tensor_price_raw_label k Is g Js)) IN V)
        ==> tr_schanuel_tensor_price_asymptotic_order k
              {tr_schanuel_tensor_price_raw_obj k (L,(\x. ring_sum k Js (\j. t j x)))}
              V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_TX_OF_EXACT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; RING_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Js:idx->bool`; `e:real`] TR_TENSOR_EVENTUALLY_BITS_TYPES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N + 1` THEN REWRITE_TAC[ARITH_RULE `0 < N + 1`] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_LABELS_TXS_SUPPLIED THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_SUM_HIT = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (Js:idx->bool)
    (t:idx->idx->A) (Is:B->bool) g.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Is /\ FINITE Js /\ ~(Js = {}) /\
        (!j x. j IN Js /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        tr_tensor_layout_supp L SUBSET IMAGE g Is /\
        ~(tr_schanuel_tensor_price_raw_obj k (L,(\x. ring_sum k Js (\j. t j x))) =
          tr_schanuel_tensor_price_obj_zero k)
        ==> ?j. j IN Js /\
                ~(tr_schanuel_tensor_price_raw_obj k (L,t j) =
                  tr_schanuel_tensor_price_obj_zero k) /\
                p (tr_schanuel_tensor_price_raw_obj k
                     (L,(\x. ring_sum k Js (\j. t j x)))) <=
                p (tr_schanuel_tensor_price_raw_obj k (L,t j)) +
                tr_schanuel_tensor_price_price_width k p Is g * tr_tensor_bits Js`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
              TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ABBREV_TAC `lab = tr_schanuel_tensor_price_raw_obj (k:A ring)
                      (tr_schanuel_tensor_price_raw_label k (Is:B->bool) (g:B->S) Js)` THEN
  SUBGOAL_THEN `(lab:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
                ~(lab = tr_schanuel_tensor_price_obj_zero k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN Js ==> tr_schanuel_tensor_price_raw (k:A ring)
                                  ((L:(S)layout),(t:idx->idx->A) j)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw (k:A ring)
                  ((L:(S)layout),(\x. ring_sum k Js (\j. (t:idx->idx->A) j x)))`
  ASSUME_TAC THENL [REWRITE_TAC[tr_schanuel_tensor_price_raw; RING_SUM]; ALL_TAC] THEN
  ABBREV_TAC `V = IMAGE (\j. tr_schanuel_tensor_price_obj_mul (k:A ring)
                         (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(t:idx->idx->A) j))
                         lab) Js` THEN
  SUBGOAL_THEN `(V:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN
    REWRITE_TAC[tr_schanuel_tensor_price_menu; IN_ELIM_THM; tr_schanuel_tensor_price_live] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE; EXISTS_IN_IMAGE;
                 TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; RING_SUM_EQ_0;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
                 `tr_schanuel_tensor_price_raw_obj (k:A ring)
                    ((L:(S)layout),(\x. ring_sum k Js (\j. (t:idx->idx->A) j x)))`;
                 `V:(S)layout#(idx->A)->bool`] TR_SCHANUEL_TENSOR_PRICE_PRICE_TX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_schanuel_tensor_price_menu; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN ANTS_TAC THENL
   [EXPAND_TAC "V" THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_TX_SUM THEN
    MAP_EVERY EXISTS_TAC [`Is:B->bool`; `g:B->S`] THEN
    ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `V:(S)layout#(idx->A)->bool`]
         TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_ACHIEVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(y1:(S)layout#(idx->A)) IN V` THEN EXPAND_TAC "V" THEN
  REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_LE_PAY; TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_SUMMATION = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (Js:idx->bool)
    (t:idx->idx->A) (Is:B->bool) g.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Is /\ FINITE Js /\ ~(Js = {}) /\
        (!j x. j IN Js /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        tr_tensor_layout_supp L SUBSET IMAGE g Is
        ==> ?j. j IN Js /\
                p (tr_schanuel_tensor_price_raw_obj k
                     (L,(\x. ring_sum k Js (\j. t j x)))) <=
                p (tr_schanuel_tensor_price_raw_obj k (L,t j)) +
                tr_schanuel_tensor_price_price_width k p Is g * tr_tensor_bits Js`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `tr_schanuel_tensor_price_raw_obj (k:A ring)
                   ((L:(S)layout),(\x. ring_sum k Js (\j. (t:idx->idx->A) j x))) =
                 tr_schanuel_tensor_price_obj_zero k` THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG;
     TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; REAL_LE_MUL;
     TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG; TR_TENSOR_BITS_NONNEG];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SUM_HIT]]);;

(* ------------------------------------------------------------------------- *)
(* Sharp shared-label summation, continued.                                  *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_SUM = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (Js:idx->bool)
    (t:idx->idx->A) (Is:B->bool) g.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Is /\ FINITE Js /\ ~(Js = {}) /\
        (!j x. j IN Js /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        tr_tensor_layout_supp L SUBSET IMAGE g Is
        ==> ?j. j IN Js /\
                tr_schanuel_tensor_price_price_rho k p
                  (tr_schanuel_tensor_price_raw_obj k
                     (L,(\x. ring_sum k Js (\j. t j x)))) <=
                tr_schanuel_tensor_price_price_rho k p
                  (tr_schanuel_tensor_price_raw_obj k (L,t j)) *
                &2 rpow (tr_schanuel_tensor_price_price_width k p Is g *
                         tr_tensor_bits Js)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `tr_schanuel_tensor_price_raw_obj (k:A ring)
                   ((L:(S)layout),(\x. ring_sum k Js (\j. (t:idx->idx->A) j x))) =
                 tr_schanuel_tensor_price_obj_zero k` THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO; REAL_LE_MUL;
     TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO; RPOW_POS_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_PRICE_SUM_HIT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; RPOW_ADD; RPOW_MONO_LE]);;

(* ------------------------------------------------------------------------- *)
(* Flat profiles and wire laws in the complex case.                          *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_LABELS_RAW_COMPLEX = prove
 (`!r:(S)layout#(idx->complex). tr_schanuel_tensor_price_raw complex_ring r`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2_EQ = prove
 (`ixnums 2 = {Ixn 0, Ixn 1}`,
  REWRITE_TAC[EXTENSION; TR_BASIC_IN_IXNUMS; IN_INSERT; NOT_IN_EMPTY] THEN
  MESON_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_SUM2 = prove
 (`!(f:idx->complex).
        ring_sum complex_ring (ixnums 2) f = f (Ixn 0) + f (Ixn 1)`,
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2_EQ; COMPLEX_RING_SUM; FINITE_INSERT;
    FINITE_EMPTY; VSUM_CLAUSES; IN_INSERT; NOT_IN_EMPTY; TR_BASIC_IDX_INJ; ARITH_EQ;
    VECTOR_ADD_RID]);;

let TR_SCHANUEL_TENSOR_PRICE_PROFILE = prove
 (`!p:(real^2)layout#(idx->complex)->real.
        tr_schanuel_tensor_price_is_price complex_ring p
        ==> ?rho. tr_tensor_flat_profile rho /\
                  !L t. ~(tr_tensor_layout_fmt L = {})
                        ==> rho L t =
                            tr_schanuel_tensor_price_price_rho complex_ring p
                              (tr_schanuel_tensor_price_raw_obj complex_ring (L,t))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\(L:(real^2)layout) t. tr_schanuel_tensor_price_price_rho complex_ring
                 (p:(real^2)layout#(idx->complex)->real)
                 (tr_schanuel_tensor_price_raw_obj complex_ring (L,t))` THEN
  REWRITE_TAC[tr_tensor_flat_profile] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
              TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR];
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; COMPLEX_RING_CLAUSES;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_RES; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      TR_SCHANUEL_TENSOR_PRICE_LABELS_RAW_COMPLEX; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `J:idx->bool`;
                   `\i:idx. ((D:idx->(real^2)layout) i,(ts:idx->idx->complex) i)`]
           TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ) THEN
    ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_RAW_COMPLEX;
                    tr_schanuel_tensor_price_raw_pi; ETA_AX] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_PROD THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_LABELS_RAW_COMPLEX];
    X_GEN_TAC `s:real^2->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `tr_schanuel_tensor_price_price_width complex_ring
                  (p:(real^2)layout#(idx->complex)->real) (s:real^2->bool) (\a. a)` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `p:(real^2)layout#(idx->complex)->real`;
                   `L:(real^2)layout`; `Is:idx->bool`; `ts:idx->idx->complex`;
                   `s:real^2->bool`; `\a:real^2. a`] TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_SUM) THEN
    ASM_SIMP_TAC[IMAGE_ID; COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_SUM]]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_LOG_PRICE = prove
 (`!(p:(S)layout#(idx->complex)->real) s.
        tr_schanuel_tensor_price_is_price complex_ring p /\ FINITE s
        ==> tr_tensor_wire_geometry_log_price s
              (\L TT. p (tr_schanuel_tensor_price_raw_obj complex_ring (L,TT)))
              (tr_schanuel_tensor_price_price_d complex_ring p)
              (tr_schanuel_tensor_price_price_width complex_ring p s (\a. a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_wire_geometry_log_price] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
              TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RES; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      TR_SCHANUEL_TENSOR_PRICE_LABELS_RAW_COMPLEX; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; TR_SCHANUEL_TENSOR_PRICE_LABELS_RAW_COMPLEX;
      tr_schanuel_tensor_price_raw_prod; TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE;
      COMPLEX_RING_CLAUSES];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `(L:(S)layout),(TT:idx->complex)`; `n:num`]
           TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ) THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_RAW_COMPLEX; tr_schanuel_tensor_price_raw_power;
                tr_schanuel_tensor_price_raw_pi; tr_tensor_layout_pow; tr_tensor_tpow] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_POW;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_LABELS_RAW_COMPLEX];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_EDGE; tr_schanuel_tensor_price_raw_edge];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `p:(S)layout#(idx->complex)->real`; `L:(S)layout`;
                   `ixnums 2`;
                   `\j:idx. if j = Ixn 0 then (TT:idx->complex) else U`;
                   `s:S->bool`; `\a:S. a`] TR_SCHANUEL_TENSOR_PRICE_PRICE_SUMMATION) THEN
    ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2; IMAGE_ID;
                    COMPLEX_RING_CLAUSES; IN_UNIV;
                    TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2;
                    REAL_MUL_RID; TR_SCHANUEL_TENSOR_PRICE_LABELS_SUM2] THEN
    ASM_SMT_TAC[]]);;

let TR_SCHANUEL_TENSOR_PRICE_LABELS_WIRE_LAWS_LOCAL = prove
 (`!d:S->S->real.
        (!A. FINITE A /\ ~(A = {}) ==> tr_tensor_wire_geometry_wire_laws A d)
        ==> tr_tensor_wire_geometry_wire_laws (:S) d`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:S` THEN FIRST_X_ASSUM(MP_TAC o SPEC `{x:S}`) THEN
    ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY; tr_tensor_wire_geometry_wire_laws;
      tr_tensor_wire_geometry_is_pseudo];
    REPEAT GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `{x:S,y}`) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
                tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT1) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
    REPEAT GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `{x:S,y,z}`) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
                tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT1) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `{a:S,b,z,a',b',z'}`) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
                tr_tensor_wire_geometry_wire_laws] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `{x:S,y,z,w,p,p',n,n'}`) THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
                tr_tensor_wire_geometry_wire_laws] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPLEX_LAWS = prove
 (`!p:(S)layout#(idx->complex)->real.
        tr_schanuel_tensor_price_is_price complex_ring p
        ==> tr_tensor_wire_geometry_wire_laws (:S)
              (tr_schanuel_tensor_price_price_d complex_ring p)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_WIRE_LAWS_LOCAL;
    TR_TENSOR_WIRE_GEOMETRY_PRICE_GEOMETRY_ASSEMBLY_STEP;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_LOG_PRICE]);;
