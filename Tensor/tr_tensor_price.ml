(* ========================================================================= *)
(* Format size in bits, half perimeters, wire networks, exact supply, short  *)
(* sums of supplies, the synthetic tensor price upper bound TP               *)
(* (tr_tensor_tp), and widths.                                               *)
(*                                                                           *)
(* Representation.                                                           *)
(* - The plane is the HOL type real^2 with its Euclidean dist (no new        *)
(*   constant).                                                              *)
(* - The distance of the sites is an explicit argument d : S # S -> real     *)
(*   (nothing is assumed of it); at the plane, d = dist. It comes first in   *)
(*   every price constant: tr_tensor_tp d L TT p and so on.                  *)
(* - The size in bits tr_tensor_bits X is defined for a set X of any type:   *)
(*   it is log(CARD X) / log 2 for X finite and nonempty, and 0 for X empty  *)
(*   or infinite.                                                            *)
(* - A wire network is an element of the new type (S)wires: a finite edge    *)
(*   set tr_tensor_wires_e W of idx, endpoints tr_tensor_wires_src W,        *)
(*   tr_tensor_wires_dst W : idx -> S and alphabets                          *)
(*   tr_tensor_wires_alphabet W : idx -> idx -> bool, finite and nonempty on *)
(*   the edges (built into the type). Build wires with                       *)
(*   tr_tensor_wires_mk E src dst alpha (TR_TENSOR_WIRES_MK). The index      *)
(*   format of W is tr_tensor_wires_index W.                                 *)
(* - tr_tensor_supply, tr_tensor_short_supply, tr_tensor_tp and              *)
(*   tr_tensor_width have complex coefficients (complex_ring, vsum).         *)
(*   tr_tensor_short_supply quantifies over a finite index set J of idx;     *)
(*   TR_TENSOR_SHORT_SUPPLY_INTRO of Tensor/tr_tensor_price_basic.ml accepts *)
(*   index sets of any type. In tr_tensor_tp, eventually is explicit:        *)
(*   ?N. !n. N <= n ==> ... . tr_tensor_width quantifies over finite index   *)
(*   sets J and label formats X of idx; TR_TENSOR_WIDTH_TP of                *)
(*   Tensor/tr_tensor_price_basic.ml gives its bound for index sets of any   *)
(*   type.                                                                   *)
(* - Tensors are equal on the format only (tr_tensor_short_supply states     *)
(*   that TT is the sum of the U i on the format).                           *)
(* Arithmetic priority: real (prioritize_real).                              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_layout.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Format size in bits; half perimeter.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_bits = new_definition
 `tr_tensor_bits (X:A->bool) =
    if FINITE X /\ ~(X = {}) then log(&(CARD X)) / log(&2) else &0`;;

let tr_tensor_perim3 = new_definition
 `tr_tensor_perim3 (d:S#S->real) a b c = (d(a,b) + d(b,c) + d(c,a)) / &2`;;

(* ------------------------------------------------------------------------- *)
(* Wire networks.                                                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wires_valid = new_definition
 `tr_tensor_wires_valid (E:idx->bool) (src:idx->S) (dst:idx->S)
                        (alpha:idx->idx->bool) <=>
    FINITE E /\ !e. e IN E ==> FINITE (alpha e) /\ ~(alpha e = {})`;;

let TR_TENSOR_WIRES_EXISTS = prove
 (`?w:(idx->bool)#(idx->S)#(idx->S)#(idx->idx->bool).
      tr_tensor_wires_valid (FST w) (FST(SND w)) (FST(SND(SND w)))
                            (SND(SND(SND w)))`,
  EXISTS_TAC `({}:idx->bool),(\e:idx. ARB:S),(\e:idx. ARB:S),
              (\e:idx. {}:idx->bool)` THEN
  REWRITE_TAC[tr_tensor_wires_valid; FINITE_EMPTY; NOT_IN_EMPTY]);;

let TR_TENSOR_WIRES_TYBIJ = new_type_definition "wires"
  ("tr_tensor_wires_abs","tr_tensor_wires_rep") TR_TENSOR_WIRES_EXISTS;;

let tr_tensor_wires_e = new_definition
 `tr_tensor_wires_e (W:(S)wires) = FST(tr_tensor_wires_rep W)`;;

let tr_tensor_wires_src = new_definition
 `tr_tensor_wires_src (W:(S)wires) = FST(SND(tr_tensor_wires_rep W))`;;

let tr_tensor_wires_dst = new_definition
 `tr_tensor_wires_dst (W:(S)wires) = FST(SND(SND(tr_tensor_wires_rep W)))`;;

let tr_tensor_wires_alphabet = new_definition
 `tr_tensor_wires_alphabet (W:(S)wires) = SND(SND(SND(tr_tensor_wires_rep W)))`;;

let tr_tensor_wires_mk = new_definition
 `tr_tensor_wires_mk (E:idx->bool) (src:idx->S) (dst:idx->S)
                     (alpha:idx->idx->bool) =
    tr_tensor_wires_abs (E,src,dst,alpha)`;;

let TR_TENSOR_WIRES_VALID = prove
 (`!W:(S)wires.
     FINITE (tr_tensor_wires_e W) /\
     !e. e IN tr_tensor_wires_e W
         ==> FINITE (tr_tensor_wires_alphabet W e) /\
             ~(tr_tensor_wires_alphabet W e = {})`,
  ASM_SMT_TAC[TR_TENSOR_WIRES_TYBIJ; tr_tensor_wires_valid; tr_tensor_wires_e;
    tr_tensor_wires_alphabet]);;

let TR_TENSOR_WIRES_MK = prove
 (`!E (src:idx->S) dst alpha.
     FINITE E /\ (!e. e IN E ==> FINITE (alpha e) /\ ~(alpha e = {}))
     ==> tr_tensor_wires_e (tr_tensor_wires_mk E src dst alpha) = E /\
         tr_tensor_wires_src (tr_tensor_wires_mk E src dst alpha) = src /\
         tr_tensor_wires_dst (tr_tensor_wires_mk E src dst alpha) = dst /\
         tr_tensor_wires_alphabet (tr_tensor_wires_mk E src dst alpha) = alpha`,
  ASM_SMT_TAC[tr_tensor_wires_e; tr_tensor_wires_src; tr_tensor_wires_dst;
    tr_tensor_wires_alphabet; tr_tensor_wires_mk; TR_TENSOR_WIRES_TYBIJ;
    tr_tensor_wires_valid]);;

let tr_tensor_wires_index = new_definition
 `tr_tensor_wires_index (W:(S)wires) =
    ixpi (tr_tensor_wires_e W)
      (\i. ixprod (tr_tensor_wires_alphabet W i) (tr_tensor_wires_alphabet W i))`;;

let tr_tensor_wires_layout = new_definition
 `tr_tensor_wires_layout (W:(S)wires) =
    tr_tensor_layout_pi (tr_tensor_wires_e W)
      (\i. tr_tensor_layout_wire (tr_tensor_wires_src W i)
             (tr_tensor_wires_dst W i) (tr_tensor_wires_alphabet W i))`;;

let tr_tensor_wires_tensor = new_definition
 `tr_tensor_wires_tensor (k:A ring) (W:(S)wires) =
    tr_tensor_tpi k (tr_tensor_wires_e W) (\i. tr_tensor_wire k)`;;

let tr_tensor_wires_cost = new_definition
 `tr_tensor_wires_cost (d:S#S->real) (W:(S)wires) =
    sum (tr_tensor_wires_e W)
      (\i. d(tr_tensor_wires_src W i,tr_tensor_wires_dst W i) *
           tr_tensor_bits (tr_tensor_wires_alphabet W i))`;;

(* ------------------------------------------------------------------------- *)
(* Exact supply, short sums of supplies, tensor price upper bounds, widths.  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_supply = new_definition
 `tr_tensor_supply (d:S#S->real) (L:(S)layout) (TT:idx->complex) p <=>
    ?W. tr_tensor_wires_cost d W <= p /\
        tr_tensor_layout_res complex_ring (tr_tensor_wires_layout W)
          (tr_tensor_wires_tensor complex_ring W) L TT`;;

let tr_tensor_short_supply = new_definition
 `tr_tensor_short_supply (d:S#S->real) (L:(S)layout) (TT:idx->complex) p r <=>
    ?J (U:idx->idx->complex).
       FINITE J /\ &(CARD J) <= &2 rpow r /\
       (!i. i IN J ==> tr_tensor_supply d L (U i) p) /\
       (!x. x IN tr_tensor_layout_fmt L ==> TT x = vsum J (\i. U i x))`;;

let tr_tensor_tp = new_definition
 `tr_tensor_tp (d:S#S->real) (L:(S)layout) (TT:idx->complex) p <=>
    !e. &0 < e
        ==> ?N. !n. N <= n
                    ==> tr_tensor_short_supply d (tr_tensor_layout_pow L n)
                          (tr_tensor_tpow complex_ring TT n)
                          ((p + e) * &n) (e * &n)`;;

let tr_tensor_width = new_definition
 `tr_tensor_width (d:S#S->real) (A:S->bool) w <=>
    &0 <= w /\
    !J (f:idx->S) X.
       FINITE J /\ (!i. i IN J ==> f i IN A) /\ FINITE X
       ==> tr_tensor_tp d (tr_tensor_layout_shared J f X)
             (tr_tensor_shared complex_ring J) (w * tr_tensor_bits X)`;;

(* ------------------------------------------------------------------------- *)
(* A finite set of any type is coded by indices: an injection into idx with  *)
(* a left inverse.                                                           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_SENSOR_TWO_IDX_CODE_LEMMA = prove
 (`!s:B->bool. FINITE s ==> ?g:B->idx gi. !i. i IN s ==> gi (g i) = i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_COUNTABLE) THEN
  REWRITE_TAC[COUNTABLE; ge_c; le_c; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:B->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i:B. Ixn ((h:B->num) i)` THEN
  MP_TAC(ISPECL [`\i:B. Ixn ((h:B->num) i)`; `s:B->bool`]
    INJECTIVE_ON_LEFT_INVERSE) THEN
  ASM_SMT_TAC[]);;
