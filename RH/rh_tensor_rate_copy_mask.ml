(* ========================================================================= *)
(* Prices of zero-one masks. Price bounds of masks and their calculus;       *)
(* integer functions that are local exponents with a size bound, and the     *)
(* price of the mask of their zero set by a Vandermonde inversion over an    *)
(* infinite field (RH_TENSOR_RATE_COPY_MASK_TALLY_BADGE, _PRICED); the test  *)
(* masks on tables of labels at two families of sites                        *)
(* (RH_TENSOR_RATE_COPY_MASK_CHECK), their price                             *)
(* (RH_TENSOR_RATE_COPY_MASK_ACCOUNT) and the family of masks of price       *)
(* (1+e) bits J + c per unit of width (RH_TENSOR_RATE_COPY_MASK_MASKS).      *)
(*                                                                           *)
(*   rh_tensor_rate_copy_mask_price_bound k p L P c  c bounds the price of   *)
(*                                                   the mask of P on L      *)
(*   rh_tensor_rate_copy_mask_zpow k z i   the integer power of z in a field *)
(*   rh_tensor_rate_copy_mask_tally (:A) L f r       f is a local exponent   *)
(*                                                   on L of size at most r  *)
(*   rh_tensor_rate_copy_mask_sites Ia a Ib b J      the layout of the       *)
(*                                                   tables of labels        *)
(*   rh_tensor_rate_copy_mask_test Ia Ib oa kk v x   the test at the table x *)
(*                                                                           *)
(* Encoding (RH/rh_tensor_rate_copy_packing.ml).                             *)
(* - A property of the points of a format is a predicate P on idx (relevant  *)
(*   on the format); its mask is \x. if P x then ring_1 k else ring_0 k.     *)
(* - rh_tensor_rate_copy_mask_tally quantifies over all fields: the          *)
(*   predicate is polymorphic in the coefficient type A with a phantom       *)
(*   argument (:A) and quantifies over the fields k:A ring (its users apply  *)
(*   it at the field of the price). The function is f:idx->int, with         *)
(*   abs(f x) <= &r for x in the format.                                     *)
(* - The index sets of sizes 2 r + 1 and kk are the sets of numbers below    *)
(*   2 r + 1 and below kk (kk is a number; k is the ring).                   *)
(* - The index sets of the site maps a, b are finite sets Ia, Ib of idx      *)
(*   (the joint site map is ixcase a b on ixsum Ia Ib, as in                 *)
(*   rh_tensor_rate_label_copy_bound of                                      *)
(*   Tensor/rh_tensor_rate_price_laws.ml); the label alphabet J is a finite  *)
(*   set of idx. The tables are the format of                                *)
(*   rh_tensor_rate_copy_mask_sites: codes ixpair r (ixpair g u) with r, u   *)
(*   in ixpi Ia (\i. J) and g in ixpi Ib (\j. J); the entries of a table x   *)
(*   are ixapp Ia (ixfst x) i, ixapp Ib (ixfst (ixsnd x)) j, ixapp Ia (ixsnd *)
(*   (ixsnd x)) i.                                                           *)
(* - The embedding of the labels into integer vectors is v:idx->num->int,    *)
(*   injective on J (values for d < kk). The test refers to a fixed index    *)
(*   oa IN Ia (o is a HOL constant).                                         *)
(* - RH_TENSOR_RATE_COPY_MASK_MASKS: the constant c is the same for all      *)
(*   finite nonempty sets J of idx; P is a predicate on codes; the constant  *)
(*   family with value r is ixfun Ia (\i. r).                                *)
(* - Two facts about index sets that the later files of the family cite too  *)
(*   stand here: RH_TENSOR_RATE_FLAT_LAW_IMAGE_IXCASE (the range of          *)
(*   ixcase a b on ixsum Ia Ib is IMAGE a Ia UNION IMAGE b Ib) and           *)
(*   RH_TENSOR_RATE_ENTROPY_ENUM (a finite set is the injective image of a   *)
(*   finite set of idx).                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_copy_packing.ml";;
needs "Tensor/rh_tensor_rate_basic.ml";;
needs "Library/ring_groups.ml";;
needs "Library/ring_det.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Price bounds of masks.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_copy_mask_price_bound = new_definition
 `rh_tensor_rate_copy_mask_price_bound (k:A ring) (p:(S)layout#(idx->A)->real)
                                       (L:(S)layout) (P:idx->bool) (c:real) <=>
    rh_tensor_rate_copy_fits k p
      (rh_tensor_rate_copy_lot k L (\x. if P x then ring_1 k else ring_0 k)) c`;;

let RH_TENSOR_RATE_COPY_MASK_PURE_FITS = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) t.
        tr_schanuel_tensor_price_is_price k p /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        tr_tensor_layout_pure k L t
        ==> rh_tensor_rate_copy_fits k p (rh_tensor_rate_copy_lot k L t) (&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_copy_fits; rh_tensor_rate_copy_lot] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PURE_COST; tr_schanuel_tensor_price_raw]);;

let RH_TENSOR_RATE_COPY_MASK_PRICE_BOUND_MONO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) P c d.
        rh_tensor_rate_copy_mask_price_bound k p L P c /\ c <= d
        ==> rh_tensor_rate_copy_mask_price_bound k p L P d`,
  ASM_SIMP_TAC[rh_tensor_rate_copy_mask_price_bound; RH_TENSOR_RATE_COPY_FITS_MONO]);;

let RH_TENSOR_RATE_COPY_MASK_PRICE_BOUND_AND = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) P Q c d.
        tr_schanuel_tensor_price_is_price k p /\
        rh_tensor_rate_copy_mask_price_bound k p L P c /\
        rh_tensor_rate_copy_mask_price_bound k p L Q d
        ==> rh_tensor_rate_copy_mask_price_bound k p L (\x. P x /\ Q x) (c + d)`,
  REWRITE_TAC[rh_tensor_rate_copy_mask_price_bound] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_TENSOR_RATE_COPY_FITS_RES THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_mul k
                (rh_tensor_rate_copy_lot k (L:(S)layout)
                   (\x. if (P:idx->bool) x then ring_1 k else ring_0 (k:A ring)))
                (rh_tensor_rate_copy_lot k L
                   (\x. if (Q:idx->bool) x then ring_1 k else ring_0 k))` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
               rh_tensor_rate_copy_lot; tr_schanuel_tensor_price_raw;
               TR_TENSOR_LAYOUT_COND_01] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM rh_tensor_rate_copy_lot] THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_COPY_FITS_MUL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      rh_tensor_rate_copy_lot; tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_COND_01];
    SIMP_TAC[GSYM rh_tensor_rate_copy_lot; GSYM RH_TENSOR_RATE_COPY_LOT_PROD;
      TR_TENSOR_LAYOUT_COND_01] THEN
    MATCH_MP_TAC RH_TENSOR_RATE_COPY_RES_PULL THEN
    EXISTS_TAC `\x:idx. ixpair x x` THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
                TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL; TR_TENSOR_LAYOUT_COND_01];
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_PROD; TR_TENSOR_LAYOUT_LOCAL_ID];
      ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_0; RING_1]]]);;

let RH_TENSOR_RATE_COPY_MASK_PRICE_BOUND_ALL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (Is:B->bool) P c.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Is /\
        (!i. i IN Is ==> rh_tensor_rate_copy_mask_price_bound k p L (P i) c)
        ==> rh_tensor_rate_copy_mask_price_bound k p L (\x. !i. i IN Is ==> P i x)
              (&(CARD Is) * c)`,
  REWRITE_TAC[rh_tensor_rate_copy_mask_price_bound] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_TENSOR_RATE_COPY_FITS_RES THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_product (k:A ring) (Is:B->bool)
                (\i. rh_tensor_rate_copy_lot k (L:(S)layout)
                       (\x. if (P:B->idx->bool) i x then ring_1 k else ring_0 k))` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
               rh_tensor_rate_copy_lot; tr_schanuel_tensor_price_raw;
               TR_TENSOR_LAYOUT_COND_01] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_tensor_rate_copy_lot; SUM_CONST; RH_TENSOR_RATE_COPY_FITS_PROD;
     TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_COND_01];
    ASM_SIMP_TAC[GSYM rh_tensor_rate_copy_lot; GSYM RH_TENSOR_RATE_COPY_LOT_PI;
      TR_TENSOR_LAYOUT_COND_01] THEN
    MATCH_MP_TAC RH_TENSOR_RATE_COPY_RES_PULL THEN
    EXISTS_TAC `\x:idx. ixfun (Is:B->bool) (\i. x)` THEN
    ASM_SIMP_TAC[TR_TENSOR_TPI_APPLY; TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE;
      TR_BASIC_IXAPP_IXFUN; TR_TENSOR_LAYOUT_COND_01; TR_TENSOR_LAYOUT_LOCAL_PI;
      TR_TENSOR_LAYOUT_LOCAL_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Local exponents with a size bound.                                        *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_copy_mask_zpow = new_definition
 `rh_tensor_rate_copy_mask_zpow (k:A ring) (z:A) (i:int) =
    if &0 <= i then ring_pow k z (num_of_int i)
    else ring_inv k (ring_pow k z (num_of_int (--i)))`;;

let rh_tensor_rate_copy_mask_tally = new_definition
 `rh_tensor_rate_copy_mask_tally (aty:A->bool) (L:(S)layout) (f:idx->int) (r:num) <=>
    (!(k:A ring) z.
        field k /\ z IN ring_carrier k /\ ~(z = ring_0 k)
        ==> tr_tensor_layout_pure k L (\x. rh_tensor_rate_copy_mask_zpow k z (f x))) /\
    (!x. x IN tr_tensor_layout_fmt L ==> abs(f x) <= &r)`;;

let RH_TENSOR_RATE_COPY_MASK_ZPOW_GROUP = prove
 (`!(k:A ring) z i.
        rh_tensor_rate_copy_mask_zpow k z i = group_zpow (unit_group k) z i`,
  REWRITE_TAC[rh_tensor_rate_copy_mask_zpow; group_zpow; UNIT_GROUP; UNIT_GROUP_POW]);;

let RH_TENSOR_RATE_COPY_MASK_ZPOW_LAWS = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier k /\ ~(z = ring_0 k)
        ==> (!i. rh_tensor_rate_copy_mask_zpow k z i IN ring_carrier k /\
                 ~(rh_tensor_rate_copy_mask_zpow k z i = ring_0 k)) /\
            (!i j. rh_tensor_rate_copy_mask_zpow k z (i + j) =
                   ring_mul k (rh_tensor_rate_copy_mask_zpow k z i)
                     (rh_tensor_rate_copy_mask_zpow k z j)) /\
            (!i. rh_tensor_rate_copy_mask_zpow k (ring_inv k z) i =
                 rh_tensor_rate_copy_mask_zpow k z (--i)) /\
            (!n. rh_tensor_rate_copy_mask_zpow k z (&n) = ring_pow k z n) /\
            ring_inv k z IN ring_carrier k /\ ~(ring_inv k z = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:A. w IN group_carrier (unit_group k) <=>
                      w IN ring_carrier k /\ ~(w = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_COPY_MASK_ZPOW_GROUP; GROUP_ZPOW; GROUP_ZPOW_ADD; GROUP_NPOW;
    UNIT_GROUP_POW; UNIT_GROUP; GROUP_ZPOW_INV; GROUP_INV]);;

let RH_TENSOR_RATE_COPY_MASK_TALLY_MONO = prove
 (`!(L:(S)layout) f r s.
        rh_tensor_rate_copy_mask_tally (:A) L f r /\ r <= s
        ==> rh_tensor_rate_copy_mask_tally (:A) L f s`,
  ASM_SMT_TAC[rh_tensor_rate_copy_mask_tally]);;

let RH_TENSOR_RATE_COPY_MASK_TALLY_SITE = prove
 (`!(L:(S)layout) a f r.
        tr_tensor_layout_at L a f /\
        (!x. x IN tr_tensor_layout_fmt L ==> abs(f x) <= &r)
        ==> rh_tensor_rate_copy_mask_tally (:A) L f r`,
  REWRITE_TAC[rh_tensor_rate_copy_mask_tally] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN
  EXISTS_TAC `a:S` THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_AT_THEN_APPLY;
    RH_TENSOR_RATE_COPY_MASK_ZPOW_LAWS]);;

let RH_TENSOR_RATE_COPY_MASK_TALLY_ADD = prove
 (`!(L:(S)layout) f g r s.
        rh_tensor_rate_copy_mask_tally (:A) L f r /\
        rh_tensor_rate_copy_mask_tally (:A) L g s
        ==> rh_tensor_rate_copy_mask_tally (:A) L (\x. f x + g x) (r + s)`,
  REWRITE_TAC[rh_tensor_rate_copy_mask_tally] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_MUL;
     RH_TENSOR_RATE_COPY_MASK_ZPOW_LAWS];
    ASM_SMT_TAC[]]);;

let RH_TENSOR_RATE_COPY_MASK_TALLY_SUB = prove
 (`!(L:(S)layout) f g r s.
        rh_tensor_rate_copy_mask_tally (:A) L f r /\
        rh_tensor_rate_copy_mask_tally (:A) L g s
        ==> rh_tensor_rate_copy_mask_tally (:A) L (\x. f x - g x) (r + s)`,
  REWRITE_TAC[rh_tensor_rate_copy_mask_tally] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
    EXISTS_TAC `\x. ring_mul (k:A ring) (rh_tensor_rate_copy_mask_zpow k z ((f:idx->int) x))
                      (rh_tensor_rate_copy_mask_zpow k (ring_inv k z) ((g:idx->int) x))` THEN
    MP_TAC(SPEC_ALL RH_TENSOR_RATE_COPY_MASK_ZPOW_LAWS) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_MUL];
    ASM_SMT_TAC[]]);;

let RH_TENSOR_RATE_COPY_MASK_TALLY_SUM = prove
 (`!(L:(S)layout) (Is:B->bool) f r.
        FINITE Is /\ (!i. i IN Is ==> rh_tensor_rate_copy_mask_tally (:A) L (f i) r)
        ==> rh_tensor_rate_copy_mask_tally (:A) L (\x. isum Is (\i. f i x)) (CARD Is * r)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`Is:B->bool`,`Is:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[rh_tensor_rate_copy_mask_tally; ISUM_CLAUSES; CARD_CLAUSES;
                                MULT_CLAUSES; INT_ABS_NUM; INT_LE_REFL] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_CONST; RH_TENSOR_RATE_COPY_MASK_ZPOW_LAWS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i0:B`; `s:B->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ISUM_CLAUSES; CARD_CLAUSES] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_COPY_MASK_TALLY_ADD]);;

let RH_TENSOR_RATE_COPY_MASK_TALLY_BADGE = prove
 (`!(k:A ring) (L:(S)layout) f r u (p:(S)layout#(idx->A)->real).
        INFINITE (ring_carrier k) /\ tr_schanuel_tensor_price_is_price k p /\
        rh_tensor_rate_copy_mask_tally (:A) L f r /\
        FINITE u /\ tr_tensor_layout_supp L SUBSET u
        ==> rh_tensor_rate_copy_mask_price_bound k p L (\x. f x = &0)
              (rh_tensor_rate_copy_wid k p u * tr_tensor_bits {i:num | i < 2 * r + 1})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ABBREV_TAC `n = 2 * r + 1` THEN
  ABBREV_TAC `sn = {i:num | i < n}` THEN
  SUBGOAL_THEN `FINITE (sn:num->bool) /\ (r:num) IN sn` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["sn"; "n"] THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?z:num->A. (!i. z i IN ring_carrier k /\ ~(z i = ring_0 k)) /\
                           (!i j. z i = z j ==> i = j)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_carrier (k:A ring)`; `{ring_0 (k:A ring)}`] INFINITE_DIFF_FINITE) THEN
    ASM_SIMP_TAC[FINITE_SING; INFINITE_CARD_LE; le_c; IN_UNIV; IN_DIFF; IN_SING];
    ALL_TAC] THEN
  ABBREV_TAC `V = \i j:num. ring_pow (k:A ring) ((z:num->A) i) j` THEN
  ABBREV_TAC `D = ring_det (k:A ring) sn (V:num->num->A)` THEN
  SUBGOAL_THEN `(D:A) IN ring_carrier k /\ ~(D = ring_0 k)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[RING_DET] THEN
    MAP_EVERY EXPAND_TAC ["sn"; "V"] THEN
    ASM_SIMP_TAC[RING_DET_VANDERMONDE; INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
      FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUB_EQ_0] THEN
    ASM_MESON_TAC[LT_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `c = \j:num. ring_mul (k:A ring) (ring_inv k D)
                            (ring_cofactor k sn (V:num->num->A) j r)` THEN
  ABBREV_TAC `tt = \(jj:idx) (x:idx). ring_mul (k:A ring) ((c:num->A) (@j. jj = Ixn j))
                     (rh_tensor_rate_copy_mask_zpow k ((z:num->A) (@j. jj = Ixn j))
                        (&r + (f:idx->int) x))` THEN
  SUBGOAL_THEN `!j x. (tt:idx->idx->A) (Ixn j) x =
                      ring_mul (k:A ring) ((c:num->A) j)
                        (rh_tensor_rate_copy_mask_zpow k ((z:num->A) j) (&r + (f:idx->int) x))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (c:num->A) j IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_MUL; RING_INV; RING_COFACTOR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `L:(S)layout`;
                 `ixnums n`; `tt:idx->idx->A`; `&0`; `u:S->bool`]
    RH_TENSOR_RATE_COPY_FITS_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL; RH_TENSOR_RATE_COPY_MASK_ZPOW_LAWS];
      X_GEN_TAC `jj:idx` THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_PURE_FITS THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RH_TENSOR_RATE_COPY_MASK_ZPOW_LAWS];
        MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
        EXISTS_TAC `\x. ring_mul (k:A ring)
                          (ring_mul k ((c:num->A) j)
                             (rh_tensor_rate_copy_mask_zpow k ((z:num->A) j) (&r)))
                          (rh_tensor_rate_copy_mask_zpow k (z j) ((f:idx->int) x))` THEN
        MP_TAC(ISPECL [`k:A ring`; `(z:num->A) j`] RH_TENSOR_RATE_COPY_MASK_ZPOW_LAWS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THENL
           [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONST THEN ASM_SIMP_TAC[RING_MUL];
            UNDISCH_TAC `rh_tensor_rate_copy_mask_tally (:A) (L:(S)layout) f r` THEN
            ASM_SIMP_TAC[rh_tensor_rate_copy_mask_tally]];
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW]]]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LID; rh_tensor_rate_copy_mask_price_bound] THEN
  SUBGOAL_THEN `tr_tensor_bits (ixnums n) = tr_tensor_bits (sn:num->bool)` SUBST1_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_FLAT_PROFILE_BITS_CARD THEN EXPAND_TAC "sn" THEN
    REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; CARD_NUMSEG_LT; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[rh_tensor_rate_copy_lot] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[ixnums] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  REWRITE_TAC[injectivity "idx"] THEN
  ANTS_TAC THENL [MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN `?b. b IN sn /\ &r + (f:idx->int) x = &b` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `rh_tensor_rate_copy_mask_tally (:A) (L:(S)layout) f r` THEN
    REWRITE_TAC[rh_tensor_rate_copy_mask_tally] THEN
    DISCH_THEN(MP_TAC o SPEC `x:idx` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= &r + (f:idx->int) x /\ &r + f x < &n` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `num_of_int(&r + (f:idx->int) x)` THEN
    EXPAND_TAC "sn" THEN ASM_SIMP_TAC[IN_ELIM_THM; GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) sn
      (\j. ring_mul k (ring_inv k D)
             (ring_mul k (ring_cofactor k sn (V:num->num->A) j r) (V j b)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RH_TENSOR_RATE_COPY_MASK_ZPOW_LAWS; RING_MUL_ASSOC;
     RING_COFACTOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (V:num->num->A) j b IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; RING_INV; RING_MUL; RING_COFACTOR] THEN
  MP_TAC(ISPECL [`k:A ring`; `sn:num->bool`; `V:num->num->A`; `r:num`; `b:num`]
    RING_DET_ADJUGATE_COLUMNS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "V" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_RZERO; RING_INV; RING_MUL_LINV; FIELD_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* The test.                                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_copy_mask_sites = new_definition
 `rh_tensor_rate_copy_mask_sites (Ia:idx->bool) (a:idx->S) (Ib:idx->bool) (b:idx->S)
                                 (J:idx->bool) =
    tr_tensor_layout_prod (tr_tensor_layout_shared Ia a J)
      (tr_tensor_layout_prod (tr_tensor_layout_shared Ib b J)
         (tr_tensor_layout_shared Ia a J))`;;

let RH_TENSOR_RATE_COPY_MASK_ZERO_VARIANCE = prove
 (`!(kk:num) (Is:B->bool) (g:num->B->int) (f:num->int).
        FINITE Is /\
        isum {d | d < kk}
          (\d. isum Is (\i. g d i pow 2 - f d pow 2) -
               &2 * f d * isum Is (\i. g d i - f d)) = &0
        ==> !d i. d < kk /\ i IN Is ==> g d i = f d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `isum {d | d < kk} (\d. isum Is (\i. ((g:num->B->int) d i - f d) pow 2)) = &0`
  MP_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC ISUM_EQ THEN ASM_SMT_TAC[ISUM_LMUL; ISUM_SUB; ISUM_EQ];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\d. isum Is (\i. ((g:num->B->int) d i - f d) pow 2)`; `{d:num | d < kk}`]
    ISUM_POS_EQ_0) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; ISUM_POS_LE; INT_LE_POW_2; IN_ELIM_THM] THEN
  ASM_SMT_TAC[ISUM_POS_EQ_0; INT_LE_POW_2; INT_POW_EQ_0]);;

let rh_tensor_rate_copy_mask_test = new_definition
 `rh_tensor_rate_copy_mask_test (Ia:idx->bool) (Ib:idx->bool) (oa:idx) (kk:num)
                                (v:idx->num->int) (x:idx) <=>
    (!d. d < kk
         ==> isum Ib (\j. v (ixapp Ib (ixfst (ixsnd x)) j) d - v (ixapp Ia (ixfst x) oa) d) -
             isum Ia (\i. v (ixapp Ia (ixsnd (ixsnd x)) i) d -
                          v (ixapp Ia (ixsnd (ixsnd x)) oa) d) = &0) /\
    isum {d | d < kk}
      (\d. isum Ib (\j. v (ixapp Ib (ixfst (ixsnd x)) j) d pow 2 -
                        v (ixapp Ia (ixfst x) oa) d pow 2) -
           isum Ia (\i. &2 * v (ixapp Ia (ixfst x) i) d * v (ixapp Ia (ixsnd (ixsnd x)) i) d -
                        &2 * v (ixapp Ia (ixfst x) oa) d *
                        v (ixapp Ia (ixsnd (ixsnd x)) oa) d)) = &0 /\
    isum {d | d < kk}
      (\d. isum Ia (\i. v (ixapp Ia (ixsnd (ixsnd x)) i) d pow 2 -
                        v (ixapp Ia (ixsnd (ixsnd x)) oa) d pow 2)) = &0`;;

let RH_TENSOR_RATE_COPY_MASK_CHECK = prove
 (`!(Ia:idx->bool) (Ib:idx->bool) oa kk (v:idx->num->int) (J:idx->bool) r g u.
        FINITE Ia /\ FINITE Ib /\ oa IN Ia /\
        (!x y. x IN J /\ y IN J /\ (!d. d < kk ==> v x d = v y d) ==> x = y) /\
        r IN J /\ (!j. j IN Ib ==> g j IN J) /\ (!i. i IN Ia ==> u i IN J)
        ==> (rh_tensor_rate_copy_mask_test Ia Ib oa kk v
               (ixpair (ixfun Ia (\i. r)) (ixpair (ixfun Ib g) (ixfun Ia u))) <=>
             (!j. j IN Ib ==> g j = r) /\
             (!i i'. i IN Ia /\ i' IN Ia ==> u i = u i'))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_copy_mask_test; TR_BASIC_IXPAIR] THEN
  ABBREV_TAC `rh = ixapp (Ia:idx->bool) (ixfun Ia (\i:idx. r:idx))` THEN
  ABBREV_TAC `gm = ixapp (Ib:idx->bool) (ixfun Ib (g:idx->idx))` THEN
  ABBREV_TAC `mu = ixapp (Ia:idx->bool) (ixfun Ia (u:idx->idx))` THEN
  SUBGOAL_THEN `(!i. i IN Ia ==> (rh:idx->idx) i = r) /\
                (!j. j IN Ib ==> (gm:idx->idx) j = g j) /\
                (!i. i IN Ia ==> (mu:idx->idx) i = u i)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["rh"; "gm"; "mu"] THEN ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sq") ASSUME_TAC)) THEN
    SUBGOAL_THEN `!d j. d < kk /\ j IN Ib
                        ==> (v:idx->num->int) ((gm:idx->idx) j) d = v ((rh:idx->idx) oa) d`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_ZERO_VARIANCE THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "sq" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_TAC THEN AP_TERM_TAC THEN
      TRANS_TAC EQ_TRANS
       `isum Ia (\i. &2 * (v:idx->num->int) ((rh:idx->idx) oa) d *
                      (v ((mu:idx->idx) i) d - v (mu oa) d))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ISUM_LMUL] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[ISUM_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!d. d < kk
                      ==> isum Ia (\i. (v:idx->num->int) ((mu:idx->idx) i) d - v (mu oa) d) = &0`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ISUM_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `!d i. d < kk /\ i IN Ia
                        ==> (v:idx->num->int) ((mu:idx->idx) i) d = v (mu oa) d`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_ZERO_VARIANCE THEN ASM_SMT_TAC[ISUM_EQ];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[ISUM_EQ_0]]);;

let RH_TENSOR_RATE_COPY_MASK_PRICED = prove
 (`!(k:A ring) (L:(S)layout) s (p:(S)layout#(idx->A)->real) C h f.
        INFINITE (ring_carrier k) /\ tr_schanuel_tensor_price_is_price k p /\
        FINITE s /\ tr_tensor_layout_supp L SUBSET s /\
        rh_tensor_rate_copy_mask_tally (:A) L f (C * 2 EXP h)
        ==> rh_tensor_rate_copy_mask_price_bound k p L (\x. f x = &0)
              (rh_tensor_rate_copy_wid k p s *
               (rh_tensor_rate_logb2 (&2 * &C + &1) + &h))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_PRICE_BOUND_MONO THEN
  EXISTS_TAC `rh_tensor_rate_copy_wid (k:A ring) (p:(S)layout#(idx->A)->real) s *
              tr_tensor_bits {i:num | i < 2 * (C * 2 EXP h) + 1}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_BADGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RH_TENSOR_RATE_COPY_WID_NONNEG] THEN
  SUBGOAL_THEN `~({i:num | i < 2 * (C * 2 EXP h) + 1} = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[MEMBER_NOT_EMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_bits; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; rh_tensor_rate_logb2; LIB_RLOG_POS;
    REAL_ARITH `&0 < &2 * &C + &1`] THEN
  ASSUME_TAC(CONJUNCT1 TR_TENSOR_BITS_LEMMA) THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `(log(&2 * &C + &1) / log(&2) + &h) * log(&2) =
                log((&2 * &C + &1) * &2 pow h)` SUBST1_TAC THENL
   [SIMP_TAC[LOG_MUL; LOG_POW; REAL_LT_POW2; REAL_ARITH `&0 < &2 * &C + &1`;
             REAL_ARITH `&0 < &2`] THEN
    UNDISCH_TAC `&0 < log(&2)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_OF_NUM_MUL; REAL_OF_NUM_POW; REAL_POW_LE_1]);;

let RH_TENSOR_RATE_COPY_MASK_TALLY_LIN = prove
 (`!(L:(S)layout) site Fc (J:idx->bool) (v:idx->num->int) d h.
        tr_tensor_layout_at L site Fc /\
        (!x. x IN tr_tensor_layout_fmt L ==> Fc x IN J) /\
        (!j. j IN J ==> abs(v j d) <= &2 pow h)
        ==> rh_tensor_rate_copy_mask_tally (:A) L (\x. v (Fc x) d) (2 EXP h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SITE THEN
  EXISTS_TAC `site:S` THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_POW] THEN
  MP_TAC(ISPECL [`L:(S)layout`; `site:S`; `Fc:idx->idx`; `\y:idx. (v:idx->num->int) y d`]
    TR_TENSOR_LAYOUT_AT_THEN_APPLY) THEN
  ASM_REWRITE_TAC[]);;

let RH_TENSOR_RATE_COPY_MASK_TALLY_QUAD = prove
 (`!(L:(S)layout) site Fc (J:idx->bool) (v:idx->num->int) d h.
        tr_tensor_layout_at L site Fc /\
        (!x. x IN tr_tensor_layout_fmt L ==> Fc x IN J) /\
        (!j. j IN J ==> abs(v j d) <= &2 pow h)
        ==> rh_tensor_rate_copy_mask_tally (:A) L (\x. v (Fc x) d pow 2) (2 EXP (h + h))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SITE THEN
  EXISTS_TAC `site:S` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`L:(S)layout`; `site:S`; `Fc:idx->idx`;
                   `\y:idx. (v:idx->num->int) y d pow 2`] TR_TENSOR_LAYOUT_AT_THEN_APPLY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_OF_NUM_POW; INT_POW_ADD; INT_ABS_POW; INT_POW_2; INT_LE_MUL2]);;

let RH_TENSOR_RATE_COPY_MASK_TALLY_CROSS = prove
 (`!(L:(S)layout) site Fc Gc (J:idx->bool) (v:idx->num->int) d h.
        tr_tensor_layout_at L site Fc /\ tr_tensor_layout_at L site Gc /\
        (!x. x IN tr_tensor_layout_fmt L ==> Fc x IN J /\ Gc x IN J) /\
        (!j. j IN J ==> abs(v j d) <= &2 pow h)
        ==> rh_tensor_rate_copy_mask_tally (:A) L (\x. &2 * v (Fc x) d * v (Gc x) d)
              (2 * 2 EXP (h + h))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SITE THEN
  EXISTS_TAC `site:S` THEN ASM_SMT_TAC[tr_tensor_layout_at; INT_OF_NUM_POW; INT_OF_NUM_MUL;
    INT_POW_ADD; INT_ABS_MUL; INT_LE_MUL2]);;

let RH_TENSOR_RATE_COPY_MASK_IXPROD_FST_SND = prove
 (`!X Y x. x IN ixprod X Y ==> ixfst x IN X /\ ixsnd x IN Y`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR]);;

let RH_TENSOR_RATE_FLAT_LAW_IMAGE_IXCASE = prove
 (`!X Y (g:idx->S) h. IMAGE (ixcase g h) (ixsum X Y) = IMAGE g X UNION IMAGE h Y`,
  REWRITE_TAC[ixsum; IMAGE_UNION; GSYM IMAGE_o] THEN
  REPEAT GEN_TAC THEN BINOP_TAC THEN ASM_SMT_TAC[FUN_EQ_THM; o_THM; TR_BASIC_IXCASE]);;

let RH_TENSOR_RATE_ENTROPY_ENUM = prove
 (`!s:E->bool. FINITE s
               ==> ?I (e:idx->E). FINITE I /\ IMAGE e I = s /\
                                  (!x y. x IN I /\ y IN I /\ e x = e y ==> x = y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `e:idx->E` o MATCH_MP TR_TENSOR_ENUM_LEMMA) THEN
  MAP_EVERY EXISTS_TAC [`ixnums (CARD (s:E->bool))`; `e:idx->E`] THEN
  REWRITE_TAC[TR_BASIC_FINITE_IXNUMS] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[BIJ; SURJ; INJ]) THEN SET_TAC[]);;

let RH_TENSOR_RATE_COPY_MASK_SHARED_REL = prove
 (`!(Is:B->bool) (f:B->S) X.
        FINITE Is /\ FINITE X
        ==> tr_tensor_layout_fmt (tr_tensor_layout_shared Is f X) = ixpi Is (\i. X) /\
            !s x y. tr_tensor_layout_rel (tr_tensor_layout_shared Is f X) s x y <=>
                    x IN ixpi Is (\i. X) /\ y IN ixpi Is (\i. X) /\
                    !i. i IN Is ==> (s = f i ==> ixapp Is x i = ixapp Is y i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_layout_shared; TR_TENSOR_LAYOUT_REL_PI;
    TR_TENSOR_LAYOUT_REL_ATOM] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

let RH_TENSOR_RATE_COPY_MASK_SITES_FACTS = prove
 (`!(Ia:idx->bool) (a:idx->S) (Ib:idx->bool) (b:idx->S) (J:idx->bool).
        FINITE Ia /\ FINITE Ib /\ FINITE J
        ==> (!x. x IN tr_tensor_layout_fmt (rh_tensor_rate_copy_mask_sites Ia a Ib b J)
                 ==> (!i. i IN Ia ==> ixapp Ia (ixfst x) i IN J /\
                                      ixapp Ia (ixsnd (ixsnd x)) i IN J) /\
                     (!j. j IN Ib ==> ixapp Ib (ixfst (ixsnd x)) j IN J)) /\
            (!i. i IN Ia
                 ==> tr_tensor_layout_at (rh_tensor_rate_copy_mask_sites Ia a Ib b J) (a i)
                       (\x. ixapp Ia (ixfst x) i) /\
                     tr_tensor_layout_at (rh_tensor_rate_copy_mask_sites Ia a Ib b J) (a i)
                       (\x. ixapp Ia (ixsnd (ixsnd x)) i)) /\
            (!j. j IN Ib
                 ==> tr_tensor_layout_at (rh_tensor_rate_copy_mask_sites Ia a Ib b J) (b j)
                       (\x. ixapp Ib (ixfst (ixsnd x)) j)) /\
            tr_tensor_layout_supp (rh_tensor_rate_copy_mask_sites Ia a Ib b J) SUBSET
            IMAGE a Ia UNION IMAGE b Ib`,
  ASM_SMT_TAC[rh_tensor_rate_copy_mask_sites; tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD;
    RH_TENSOR_RATE_COPY_MASK_SHARED_REL; RH_TENSOR_RATE_COPY_MASK_IXPROD_FST_SND;
    TR_TENSOR_FLAT_PROFILE_IXAPP_CONST; TR_TENSOR_LAYOUT_SUPP_PROD;
    TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_SHARED]);;

let RH_TENSOR_RATE_COPY_MASK_ACCOUNT = prove
 (`!(k:A ring) (Ia:idx->bool) (a:idx->S) (Ib:idx->bool) (b:idx->S) oa kk
    (v:idx->num->int) (J:idx->bool) (p:(S)layout#(idx->A)->real) h.
        INFINITE (ring_carrier k) /\ tr_schanuel_tensor_price_is_price k p /\
        FINITE Ia /\ FINITE Ib /\ oa IN Ia /\ FINITE J /\
        (!j d. j IN J /\ d < kk ==> abs(v j d) <= &2 pow h)
        ==> rh_tensor_rate_copy_mask_price_bound k p
              (rh_tensor_rate_copy_mask_sites Ia a Ib b J)
              (rh_tensor_rate_copy_mask_test Ia Ib oa kk v)
              (tr_schanuel_tensor_price_price_width k p (ixsum Ia Ib) (ixcase a b) *
               ((&kk + &2) *
                rh_tensor_rate_logb2
                  (&2 * &((kk + 1) * (CARD Ia * 4 + CARD Ib * 2)) + &1) +
                (&kk + &4) * &h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_COPY_MASK_SITES_FACTS) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `L = rh_tensor_rate_copy_mask_sites (Ia:idx->bool) (a:idx->S) Ib b J` THEN
  STRIP_TAC THEN
  ABBREV_TAC `s = IMAGE (a:idx->S) Ia UNION IMAGE (b:idx->S) Ib` THEN
  SUBGOAL_THEN `FINITE (s:S->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_price_width (k:A ring) (p:(S)layout#(idx->A)->real)
                  (ixsum Ia Ib) (ixcase (a:idx->S) b) = rh_tensor_rate_copy_wid k p s`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_COPY_WIDTH_VALUE; TR_BASIC_FINITE_IXSUM;
     RH_TENSOR_RATE_FLAT_LAW_IMAGE_IXCASE];
    ALL_TAC] THEN
  ABBREV_TAC `w = rh_tensor_rate_copy_wid (k:A ring) (p:(S)layout#(idx->A)->real) s` THEN
  ABBREV_TAC `C = (kk + 1) * (CARD (Ia:idx->bool) * 4 + CARD (Ib:idx->bool) * 2)` THEN
  ABBREV_TAC `l = rh_tensor_rate_logb2 (&2 * &C + &1)` THEN
  SUBGOAL_THEN `w * ((&kk + &2) * l + (&kk + &4) * &h) =
                &(CARD {d:num | d < kk}) * (w * (l + &h)) +
                (w * (l + &(h + h)) + w * (l + &(h + h)))` SUBST1_TAC THENL
   [REWRITE_TAC[CARD_NUMSEG_LT; GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_tensor_rate_copy_mask_test] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_PRICE_BOUND_AND THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `L:(S)layout`;
                   `{d:num | d < kk}`;
                   `\d x. isum (Ib:idx->bool)
                            (\j. (v:idx->num->int) (ixapp Ib (ixfst (ixsnd x)) j) d -
                                 v (ixapp (Ia:idx->bool) (ixfst x) (oa:idx)) d) -
                          isum Ia (\i. v (ixapp Ia (ixsnd (ixsnd x)) i) d -
                                       v (ixapp Ia (ixsnd (ixsnd x)) oa) d) = &0`;
                   `w * (l + &h)`] RH_TENSOR_RATE_COPY_MASK_PRICE_BOUND_ALL) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["w"; "l"] THEN
    MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_PRICED THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_MONO THEN
    EXISTS_TAC `CARD (Ib:idx->bool) * (2 EXP h + 2 EXP h) +
                CARD (Ia:idx->bool) * (2 EXP h + 2 EXP h)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_LIN THENL
       [EXISTS_TAC `(b:idx->S) z`; EXISTS_TAC `(a:idx->S) oa`;
        EXISTS_TAC `(a:idx->S) z`; EXISTS_TAC `(a:idx->S) oa`] THEN
      EXISTS_TAC `J:idx->bool` THEN ASM_SIMP_TAC[];
      EXPAND_TAC "C" THEN ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_PRICE_BOUND_AND THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXPAND_TAC ["w"; "l"] THEN
  CONJ_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_PRICED THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_MONO THENL
   [EXISTS_TAC `CARD {d:num | d < kk} *
                (CARD (Ib:idx->bool) * (2 EXP (h + h) + 2 EXP (h + h)) +
                 CARD (Ia:idx->bool) * (2 * 2 EXP (h + h) + 2 * 2 EXP (h + h)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SUM THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_QUAD THEN
        MAP_EVERY EXISTS_TAC [`(b:idx->S) z`; `J:idx->bool`] THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_QUAD THEN
        MAP_EVERY EXISTS_TAC [`(a:idx->S) oa`; `J:idx->bool`] THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`L:(S)layout`; `(a:idx->S) z`;
                       `\x:idx. ixapp (Ia:idx->bool) (ixfst x) z`;
                       `\x:idx. ixapp (Ia:idx->bool) (ixsnd (ixsnd x)) z`;
                       `J:idx->bool`; `v:idx->num->int`; `d:num`; `h:num`]
          RH_TENSOR_RATE_COPY_MASK_TALLY_CROSS) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`L:(S)layout`; `(a:idx->S) oa`;
                       `\x:idx. ixapp (Ia:idx->bool) (ixfst x) oa`;
                       `\x:idx. ixapp (Ia:idx->bool) (ixsnd (ixsnd x)) oa`;
                       `J:idx->bool`; `v:idx->num->int`; `d:num`; `h:num`]
          RH_TENSOR_RATE_COPY_MASK_TALLY_CROSS) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      EXPAND_TAC "C" THEN REWRITE_TAC[CARD_NUMSEG_LT; EXP_ADD] THEN ARITH_TAC];
    EXISTS_TAC `CARD {d:num | d < kk} *
                (CARD (Ia:idx->bool) * (2 EXP (h + h) + 2 EXP (h + h)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SUM THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_TALLY_QUAD THENL
       [MAP_EVERY EXISTS_TAC [`(a:idx->S) z`; `J:idx->bool`];
        MAP_EVERY EXISTS_TAC [`(a:idx->S) oa`; `J:idx->bool`]] THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "C" THEN REWRITE_TAC[CARD_NUMSEG_LT; EXP_ADD] THEN ARITH_TAC]]);;

let RH_TENSOR_RATE_COPY_MASK_MASKS = prove
 (`!(k:A ring) (Ia:idx->bool) (a:idx->S) (Ib:idx->bool) (b:idx->S) e.
        field k /\ INFINITE (ring_carrier k) /\
        FINITE Ia /\ ~(Ia = {}) /\ FINITE Ib /\ &0 < e
        ==> ?c. !J. FINITE J /\ ~(J = {})
                    ==> ?P. (!r g u. r IN J /\ (!j. j IN Ib ==> g j IN J) /\
                                     (!i. i IN Ia ==> u i IN J)
                                     ==> (P (ixpair (ixfun Ia (\i. r))
                                                    (ixpair (ixfun Ib g) (ixfun Ia u))) <=>
                                          (!j. j IN Ib ==> g j = r) /\
                                          (!i i'. i IN Ia /\ i' IN Ia ==> u i = u i'))) /\
                            !p:(S)layout#(idx->A)->real.
                               tr_schanuel_tensor_price_is_price k p
                               ==> rh_tensor_rate_copy_mask_price_bound k p
                                     (rh_tensor_rate_copy_mask_sites Ia a Ib b J) P
                                     (tr_schanuel_tensor_price_price_width k p
                                        (ixsum Ia Ib) (ixcase a b) *
                                      ((&1 + e) * tr_tensor_bits J + c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?oa:idx. oa IN Ia` (X_CHOOSE_TAC `oa:idx`) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `&4 / e + &1` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `kk:num`) THEN
  SUBGOAL_THEN `&0 < &kk /\ &4 <= e * &kk` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_LMUL; REAL_LE_LMUL];
    ALL_TAC] THEN
  ABBREV_TAC `C = (kk + 1) * (CARD (Ia:idx->bool) * 4 + CARD (Ib:idx->bool) * 2)` THEN
  ABBREV_TAC `l = rh_tensor_rate_logb2 (&2 * &C + &1)` THEN
  EXISTS_TAC `(&kk + &2) * l + (&kk + &4)` THEN
  X_GEN_TAC `J:idx->bool` THEN STRIP_TAC THEN
  ABBREV_TAC `bJ = tr_tensor_bits (J:idx->bool)` THEN
  SUBGOAL_THEN `&1 <= &(CARD (J:idx->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  ASSUME_TAC(CONJUNCT1 TR_TENSOR_BITS_LEMMA) THEN
  SUBGOAL_THEN `log(&(CARD (J:idx->bool))) = bJ * log(&2) /\ &0 <= bJ` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_bits; REAL_DIV_RMUL; REAL_LE_DIV; LOG_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `bJ / &kk` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  MP_TAC(SPEC `bJ / &kk` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `h = m + 1` THEN
  SUBGOAL_THEN `bJ < &kk * &h /\ &kk * &h <= bJ + &kk` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD (J:idx->bool) <= 2 EXP (h * kk)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC LOG_MONO_LE_REV THEN
    ASM_SMT_TAC[REAL_LT_POW2; LOG_POW; REAL_LE_RMUL_EQ; REAL_OF_NUM_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:idx->bool`;
                 `{f:num->num | (!x. x IN {d:num | d < kk} ==> f x IN {i:num | i < 2 EXP h}) /\
                                (!x. ~(x IN {d:num | d < kk}) ==> f x = 0)}`]
    CARD_LE_INJ) THEN
  ASM_SIMP_TAC[FINITE_FUNSPACE; CARD_FUNSPACE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM EXP_MULT]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ff:idx->num->num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `v = \(j:idx) (d:num). &((ff:idx->num->num) j d):int` THEN
  SUBGOAL_THEN `!x y. x IN J /\ y IN J /\ (!d. d < kk ==> (v:idx->num->int) x d = v y d)
                      ==> x = y` ASSUME_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  EXISTS_TAC `rh_tensor_rate_copy_mask_test Ia Ib oa kk (v:idx->num->int)` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_CHECK THEN
    EXISTS_TAC `J:idx->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:(S)layout#(idx->A)->real` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_PRICE_BOUND_MONO THEN
  EXISTS_TAC `tr_schanuel_tensor_price_price_width (k:A ring) (p:(S)layout#(idx->A)->real)
                (ixsum Ia Ib) (ixcase (a:idx->S) b) *
              ((&kk + &2) * l + (&kk + &4) * &h)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_COPY_MASK_ACCOUNT; INT_OF_NUM_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG] THEN
  MATCH_MP_TAC(REAL_ARITH `!a b d. b <= d + &kk + &4 ==> a + b <= d + a + &kk + &4`) THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `&kk` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&kk + &4) * bJ <= ((&1 + e) * &kk) * bJ` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&kk + &4) * (&kk * &h) <= (&kk + &4) * (bJ + &kk)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;
