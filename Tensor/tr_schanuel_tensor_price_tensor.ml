(* ========================================================================= *)
(* Raw tensors (a layout with values in a field), objects (raw tensors up to *)
(* local isomorphism, all zero tensors identified), their commutative monoid *)
(* with zero (product of layouts, tensor product of values), site maps,      *)
(* restriction of objects, supports, wires and shared labels, base change    *)
(* along field homomorphisms.                                                *)
(*                                                                           *)
(* Representation.                                                           *)
(* - Coefficients: a ring k:A ring (field k is a hypothesis where the proof  *)
(*   uses inverses or no zero divisors).                                     *)
(* - A raw tensor is a pair r = (L,TT):(S)layout#(idx->A): FST r is its      *)
(*   layout and SND r its values. That r has its values in k is              *)
(*   tr_schanuel_tensor_price_raw k r: the values on the format lie in the   *)
(*   carrier. Values off the format are irrelevant everywhere.               *)
(* - Local isomorphism of r and s (a bijection of the formats, local,        *)
(*   matching the values on the format) is                                   *)
(*   tr_schanuel_tensor_price_raw_iso r s; the relation                      *)
(*   tr_schanuel_tensor_price_raw_rel k r s (isomorphic, or both zero on     *)
(*   their formats) is an equivalence on all raw tensors.                    *)
(* - OBJECTS ARE CANONICAL REPRESENTATIVES: the quotient of the raw tensors  *)
(*   by this relation cannot be a HOL type, since it depends on the ring k.  *)
(*   The object of r is tr_schanuel_tensor_price_raw_obj k r =               *)
(*   @s. tr_schanuel_tensor_price_raw_rel k r s, a raw tensor itself, and    *)
(*   the objects are the elements of the set tr_schanuel_tensor_price_obj k: *)
(*   the objects of the raw tensors with values in k. An object x is its own *)
(*   representative (TR_SCHANUEL_TENSOR_PRICE_OBJ_REP), so FST x and SND x   *)
(*   are its layout and values. Two raw tensors have the same object if and  *)
(*   only if they are related (TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ);         *)
(*   _OBJ_EXISTS_REP is the elimination principle.                           *)
(* - The commutative monoid with zero: the constants                         *)
(*   tr_schanuel_tensor_price_obj_one, _obj_mul, _obj_zero, _obj_pow         *)
(*   (powers) and _obj_product (finite products of objects over a finite set *)
(*   of any type), with the monoid laws below for elements of                *)
(*   tr_schanuel_tensor_price_obj k. Divisibility is written out: x divides  *)
(*   y is ?z. z IN tr_schanuel_tensor_price_obj k /\                         *)
(*   y = tr_schanuel_tensor_price_obj_mul k x z.                             *)
(* - The site map and the base change of objects (monoid homomorphisms with  *)
(*   zero) are the functions tr_schanuel_tensor_price_obj_map k f and        *)
(*   tr_schanuel_tensor_price_obj_base l f with the hom lemmas; a ring       *)
(*   homomorphism f from k to l is f:A->B with ring_homomorphism (k,l) f.    *)
(* - tr_schanuel_tensor_price_raw_one and _raw_zero use the subsingleton     *)
(*   layout on the format {ixunit}; tr_schanuel_tensor_price_raw_pi k J R    *)
(*   is the product over a finite set J of any type; _raw_power is _raw_pi   *)
(*   over the numbers below n; tr_schanuel_tensor_price_raw_edge k a b X and *)
(*   _raw_label k J f X take the alphabet X (a finite set of idx) and, for   *)
(*   labels, the finite index set J. In                                      *)
(*   TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_POW and _RAW_LABEL_POW the n-th power *)
(*   has the alphabet ixpow X n.                                             *)
(* - The support tr_schanuel_tensor_price_obj_supp k x is empty if x is the  *)
(*   zero object, else the support of the layout of x.                       *)
(* - The definition of tr_schanuel_tensor_price_obj binds only r (explicit   *)
(*   binder); a plain set comprehension would also bind k, which occurs in   *)
(*   both parts.                                                             *)
(* All names have the prefix tr_schanuel_tensor_price_ (theorems in upper    *)
(* case).                                                                    *)
(* Arithmetic priority: num (no arithmetic).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 154 of 158 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Raw tensors, isomorphism, objects.                                        *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_raw = new_definition
 `tr_schanuel_tensor_price_raw (k:A ring) (r:(S)layout#(idx->A)) <=>
    !x. x IN tr_tensor_layout_fmt (FST r) ==> SND r x IN ring_carrier k`;;

let tr_schanuel_tensor_price_raw_iso = new_definition
 `tr_schanuel_tensor_price_raw_iso (r:(S)layout#(idx->A)) (s:(S)layout#(idx->A)) <=>
    ?e. BIJ e (tr_tensor_layout_fmt (FST r)) (tr_tensor_layout_fmt (FST s)) /\
        tr_tensor_layout_local (FST r) (FST s) e /\
        !x. x IN tr_tensor_layout_fmt (FST r) ==> SND r x = SND s (e x)`;;

let tr_schanuel_tensor_price_raw_rel = new_definition
 `tr_schanuel_tensor_price_raw_rel (k:A ring) (r:(S)layout#(idx->A)) s <=>
    tr_schanuel_tensor_price_raw_iso r s \/
    ((!x. x IN tr_tensor_layout_fmt (FST r) ==> SND r x = ring_0 k) /\
     (!x. x IN tr_tensor_layout_fmt (FST s) ==> SND s x = ring_0 k))`;;

let tr_schanuel_tensor_price_raw_obj = new_definition
 `tr_schanuel_tensor_price_raw_obj (k:A ring) (r:(S)layout#(idx->A)) =
    @s. tr_schanuel_tensor_price_raw_rel k r s`;;

let tr_schanuel_tensor_price_obj = new_definition
 `tr_schanuel_tensor_price_obj (k:A ring) =
    {tr_schanuel_tensor_price_raw_obj k r | r |
     tr_schanuel_tensor_price_raw k (r:(S)layout#(idx->A))}`;;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO = prove
 (`!(r:(S)layout#(idx->A)) s e e'.
        tr_tensor_layout_local (FST r) (FST s) e /\
        tr_tensor_layout_local (FST s) (FST r) e' /\
        (!x. x IN tr_tensor_layout_fmt (FST r) ==> e' (e x) = x) /\
        (!y. y IN tr_tensor_layout_fmt (FST s) ==> e (e' y) = y) /\
        (!x. x IN tr_tensor_layout_fmt (FST r) ==> SND r x = SND s (e x))
        ==> tr_schanuel_tensor_price_raw_iso r s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_raw_iso] THEN
  EXISTS_TAC `e:idx->idx` THEN ASM_SMT_TAC[BIJ; INJ; SURJ; TR_TENSOR_LAYOUT_LOCAL_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM = prove
 (`!(r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw_iso r s
        ==> ?e e'. tr_tensor_layout_local (FST r) (FST s) e /\
                   tr_tensor_layout_local (FST s) (FST r) e' /\
                   (!x. x IN tr_tensor_layout_fmt (FST r)
                        ==> e x IN tr_tensor_layout_fmt (FST s) /\ e' (e x) = x) /\
                   (!y. y IN tr_tensor_layout_fmt (FST s)
                        ==> e' y IN tr_tensor_layout_fmt (FST r) /\ e (e' y) = y) /\
                   (!x. x IN tr_tensor_layout_fmt (FST r) ==> SND r x = SND s (e x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_raw_iso] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  REWRITE_TAC[INJ; SURJ] THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_SYMM]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_REFL = prove
 (`!r:(S)layout#(idx->A). tr_schanuel_tensor_price_raw_iso r r`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO; TR_TENSOR_LAYOUT_LOCAL_ID]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_SYMM = prove
 (`!r s:(S)layout#(idx->A).
        tr_schanuel_tensor_price_raw_iso r s ==> tr_schanuel_tensor_price_raw_iso s r`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_TRANS = prove
 (`!r s t:(S)layout#(idx->A).
        tr_schanuel_tensor_price_raw_iso r s /\ tr_schanuel_tensor_price_raw_iso s t
        ==> tr_schanuel_tensor_price_raw_iso r t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN
   (MP_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:idx->idx`; `f':idx->idx`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC [`\x:idx. (f:idx->idx) (e x)`; `\y:idx. (e':idx->idx) (f' y)`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_COMP]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_REL_REFL = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)). tr_schanuel_tensor_price_raw_rel k r r`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw_rel;
              TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_REFL]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_REL_SYMM = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw_rel k r s
        ==> tr_schanuel_tensor_price_raw_rel k s r`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw_rel] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_SYMM]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ZERO = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw_iso r s
        ==> ((!x. x IN tr_tensor_layout_fmt (FST r) ==> SND r x = ring_0 k) <=>
             (!y. y IN tr_tensor_layout_fmt (FST s) ==> SND s y = ring_0 k))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_REL_TRANS = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s t.
        tr_schanuel_tensor_price_raw_rel k r s /\
        tr_schanuel_tensor_price_raw_rel k s t
        ==> tr_schanuel_tensor_price_raw_rel k r t`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_TRANS]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_raw_rel k r (tr_schanuel_tensor_price_raw_obj k r)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_obj; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_REFL]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw_obj k r = tr_schanuel_tensor_price_raw_obj k s <=>
        tr_schanuel_tensor_price_raw_rel k r s`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_SYMM;
     TR_SCHANUEL_TENSOR_PRICE_RAW_REL_TRANS];
    DISCH_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_raw_obj] THEN
    ASM_SMT_TAC[FUN_EQ_THM; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_SYMM;
      TR_SCHANUEL_TENSOR_PRICE_RAW_REL_TRANS]]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_REL_RAW = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw k r /\ tr_schanuel_tensor_price_raw_rel k r s
        ==> tr_schanuel_tensor_price_raw k s`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw; tr_schanuel_tensor_price_raw_rel;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM; RING_0]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_raw k r
        ==> tr_schanuel_tensor_price_raw_obj k r IN tr_schanuel_tensor_price_obj k`,
  REWRITE_TAC[tr_schanuel_tensor_price_obj; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_REP = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_raw k x /\
            tr_schanuel_tensor_price_raw_obj k x = x`,
  REWRITE_TAC[tr_schanuel_tensor_price_obj; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_REL_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_EXISTS_REP = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> ?r. tr_schanuel_tensor_price_raw k r /\
                tr_schanuel_tensor_price_raw_obj k r = x`,
  REWRITE_TAC[tr_schanuel_tensor_price_obj; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The commutative monoid with zero.                                         *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_raw_one = new_definition
 `tr_schanuel_tensor_price_raw_one (k:A ring) =
    (tr_tensor_layout_subsingle {ixunit}:(S)layout, (\x:idx. ring_1 k))`;;

let tr_schanuel_tensor_price_raw_zero = new_definition
 `tr_schanuel_tensor_price_raw_zero (k:A ring) =
    (tr_tensor_layout_subsingle {ixunit}:(S)layout, (\x:idx. ring_0 k))`;;

let tr_schanuel_tensor_price_raw_prod = new_definition
 `tr_schanuel_tensor_price_raw_prod (k:A ring) (r:(S)layout#(idx->A)) s =
    (tr_tensor_layout_prod (FST r) (FST s), tr_tensor_tmul k (SND r) (SND s))`;;

let tr_schanuel_tensor_price_raw_pi = new_definition
 `tr_schanuel_tensor_price_raw_pi (k:A ring) (J:B->bool)
                                  (R:B->(S)layout#(idx->A)) =
    (tr_tensor_layout_pi J (\i. FST (R i)), tr_tensor_tpi k J (\i. SND (R i)))`;;

let tr_schanuel_tensor_price_raw_power = new_definition
 `tr_schanuel_tensor_price_raw_power (k:A ring) (r:(S)layout#(idx->A)) n =
    tr_schanuel_tensor_price_raw_pi k {i | i < n} (\i:num. r)`;;

let tr_schanuel_tensor_price_obj_one = new_definition
 `tr_schanuel_tensor_price_obj_one (k:A ring) =
    tr_schanuel_tensor_price_raw_obj k
      (tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A))`;;

let tr_schanuel_tensor_price_obj_zero = new_definition
 `tr_schanuel_tensor_price_obj_zero (k:A ring) =
    tr_schanuel_tensor_price_raw_obj k
      (tr_schanuel_tensor_price_raw_zero k:(S)layout#(idx->A))`;;

let tr_schanuel_tensor_price_obj_mul = new_definition
 `tr_schanuel_tensor_price_obj_mul (k:A ring) (x:(S)layout#(idx->A)) y =
    tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_prod k x y)`;;

let tr_schanuel_tensor_price_obj_product = new_definition
 `tr_schanuel_tensor_price_obj_product (k:A ring) (J:B->bool)
                                       (f:B->(S)layout#(idx->A)) =
    tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_pi k J f)`;;

let tr_schanuel_tensor_price_obj_pow = new_definition
 `tr_schanuel_tensor_price_obj_pow (k:A ring) (x:(S)layout#(idx->A)) n =
    tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_power k x n)`;;

let TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_tensor_layout_fmt (FST (tr_schanuel_tensor_price_raw_prod k r s)) =
        ixprod (tr_tensor_layout_fmt (FST r)) (tr_tensor_layout_fmt (FST s)) /\
        !x y. SND (tr_schanuel_tensor_price_raw_prod k r s) (ixpair x y) =
              ring_mul k (SND r x) (SND s y)`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; TR_TENSOR_LAYOUT_REL_PROD;
              TR_TENSOR_TMUL_APPLY]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw k r /\ tr_schanuel_tensor_price_raw k s
        ==> tr_schanuel_tensor_price_raw k (tr_schanuel_tensor_price_raw_prod k r s)`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT;
    TR_BASIC_FORALL_IN_IXPROD; RING_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_LOCAL_PROD_MAP = prove
 (`!(L:(S)layout) L' M M' e f.
        tr_tensor_layout_local L L' e /\ tr_tensor_layout_local M M' f
        ==> tr_tensor_layout_local (tr_tensor_layout_prod L M)
              (tr_tensor_layout_prod L' M')
              (\p. ixpair (e (ixfst p)) (f (ixsnd p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
  CONJ_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THENL
   [EXISTS_TAC `L:(S)layout`; EXISTS_TAC `M:(S)layout`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_SND]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) r' s s'.
        tr_schanuel_tensor_price_raw_iso r r' /\
        tr_schanuel_tensor_price_raw_iso s s'
        ==> tr_schanuel_tensor_price_raw_iso
              (tr_schanuel_tensor_price_raw_prod k r s)
              (tr_schanuel_tensor_price_raw_prod k r' s')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN
   (MP_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:idx->idx`; `f':idx->idx`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC
   [`\p. ixpair ((e:idx->idx) (ixfst p)) ((f:idx->idx) (ixsnd p))`;
    `\p. ixpair ((e':idx->idx) (ixfst p)) ((f':idx->idx) (ixsnd p))`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD;
    TR_BASIC_IXPAIR] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LOCAL_PROD_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PROD = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) r' s s'.
        tr_schanuel_tensor_price_raw k r /\ tr_schanuel_tensor_price_raw k r' /\
        tr_schanuel_tensor_price_raw k s /\ tr_schanuel_tensor_price_raw k s' /\
        tr_schanuel_tensor_price_raw_rel k r r' /\
        tr_schanuel_tensor_price_raw_rel k s s'
        ==> tr_schanuel_tensor_price_raw_rel k
              (tr_schanuel_tensor_price_raw_prod k r s)
              (tr_schanuel_tensor_price_raw_prod k r' s')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_raw_rel] THEN
  STRIP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  DISJ2_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw]) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD; RING_MUL_LZERO;
    RING_MUL_RZERO; RING_0]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT = prove
 (`!k:A ring.
        tr_tensor_layout_fmt (FST (tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A))) =
        {ixunit} /\
        (!s x y. tr_tensor_layout_rel
                   (FST (tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A))) s x y <=>
                 x = ixunit /\ y = ixunit) /\
        SND (tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A)) = (\x. ring_1 k)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_one; TR_TENSOR_LAYOUT_REL_SUBSINGLE; FINITE_SING]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ZERO_FMT = prove
 (`!k:A ring.
        tr_tensor_layout_fmt (FST (tr_schanuel_tensor_price_raw_zero k:(S)layout#(idx->A))) =
        {ixunit} /\
        (!s x y. tr_tensor_layout_rel
                   (FST (tr_schanuel_tensor_price_raw_zero k:(S)layout#(idx->A))) s x y <=>
                 x = ixunit /\ y = ixunit) /\
        SND (tr_schanuel_tensor_price_raw_zero k:(S)layout#(idx->A)) = (\x. ring_0 k)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_zero; TR_TENSOR_LAYOUT_REL_SUBSINGLE; FINITE_SING]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD_SYM = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw k r /\ tr_schanuel_tensor_price_raw k s
        ==> tr_schanuel_tensor_price_raw_iso
              (tr_schanuel_tensor_price_raw_prod k r s)
              (tr_schanuel_tensor_price_raw_prod k s r)`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC [`\p. ixpair (ixsnd p) (ixfst p)`;
                        `\p. ixpair (ixsnd p) (ixfst p)`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
    RING_MUL_SYM] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod] THEN
  CONJ_TAC THEN TR_TENSOR_LAYOUT_LOCAL_TAC);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD_ASSOC = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s t.
        tr_schanuel_tensor_price_raw k r /\ tr_schanuel_tensor_price_raw k s /\
        tr_schanuel_tensor_price_raw k t
        ==> tr_schanuel_tensor_price_raw_iso
              (tr_schanuel_tensor_price_raw_prod k r
                 (tr_schanuel_tensor_price_raw_prod k s t))
              (tr_schanuel_tensor_price_raw_prod k
                 (tr_schanuel_tensor_price_raw_prod k r s) t)`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC
   [`\p. ixpair (ixpair (ixfst p) (ixfst (ixsnd p))) (ixsnd (ixsnd p))`;
    `\p. ixpair (ixfst (ixfst p)) (ixpair (ixsnd (ixfst p)) (ixsnd p))`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
    IMP_CONJ; RIGHT_FORALL_IMP_THM; RING_MUL_ASSOC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod] THEN
  CONJ_TAC THEN TR_TENSOR_LAYOUT_LOCAL_TAC);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD_ONE_LEFT = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_raw k r
        ==> tr_schanuel_tensor_price_raw_iso
              (tr_schanuel_tensor_price_raw_prod k
                 (tr_schanuel_tensor_price_raw_one k) r) r`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC [`ixsnd`; `\x. ixpair ixunit x`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT; TR_BASIC_IXPAIR; IN_SING; RING_MUL_LID] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; TR_TENSOR_LAYOUT_LOCAL_SND] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_LOCAL_CONST;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW = prove
 (`!k:A ring.
        tr_schanuel_tensor_price_raw k
          (tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A))`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT;
              RING_1]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ZERO_RAW = prove
 (`!k:A ring.
        tr_schanuel_tensor_price_raw k
          (tr_schanuel_tensor_price_raw_zero k:(S)layout#(idx->A))`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_ZERO_FMT;
              RING_0]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_RAW = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_raw k r
        ==> tr_schanuel_tensor_price_raw k (tr_schanuel_tensor_price_raw_obj k r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_REL_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_raw_obj k r = tr_schanuel_tensor_price_obj_zero k <=>
        !x. x IN tr_tensor_layout_fmt (FST r) ==> SND r x = ring_0 k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_zero;
              TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
              tr_schanuel_tensor_price_raw_rel] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ZERO; TR_SCHANUEL_TENSOR_PRICE_RAW_ZERO_FMT]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_PI_FMT = prove
 (`!(k:A ring) (J:B->bool) (R:B->(S)layout#(idx->A)).
        FINITE J
        ==> tr_tensor_layout_fmt (FST (tr_schanuel_tensor_price_raw_pi k J R)) =
            ixpi J (\i. tr_tensor_layout_fmt (FST (R i))) /\
            !x. SND (tr_schanuel_tensor_price_raw_pi k J R) x =
                ring_product k J (\i. SND (R i) (ixapp J x i))`,
  SIMP_TAC[tr_schanuel_tensor_price_raw_pi; TR_TENSOR_LAYOUT_REL_PI;
           TR_TENSOR_TPI_APPLY]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW = prove
 (`!(k:A ring) (J:B->bool) (R:B->(S)layout#(idx->A)).
        FINITE J
        ==> tr_schanuel_tensor_price_raw k (tr_schanuel_tensor_price_raw_pi k J R)`,
  SIMP_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_FMT;
           RING_PRODUCT]);;

let TR_SCHANUEL_TENSOR_PRICE_IXFUN_COMP = prove
 (`!(J:B->bool) A (f:B->idx->idx) g x.
        FINITE J /\ x IN ixpi J A /\
        (!i y. i IN J /\ y IN A i ==> f i (g i y) = y)
        ==> ixfun J (\i. f i (ixapp J (ixfun J (\i. g i (ixapp J x i))) i)) = x`,
  ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXAPP_IN_IXPI;
    TR_BASIC_IXFUN_IXAPP]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI = prove
 (`!(k:A ring) (J:B->bool) (R:B->(S)layout#(idx->A)) R'.
        FINITE J /\
        (!i. i IN J ==> tr_schanuel_tensor_price_raw_iso (R i) (R' i))
        ==> tr_schanuel_tensor_price_raw_iso
              (tr_schanuel_tensor_price_raw_pi k J R)
              (tr_schanuel_tensor_price_raw_pi k J R')`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN `i:B` o DISCH `(i:B) IN J` o
    MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM o UNDISCH o SPEC `i:B`) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC
   [`\x. ixfun (J:B->bool) (\i. (e:B->idx->idx) i (ixapp J x i))`;
    `\x. ixfun (J:B->bool) (\i. (e':B->idx->idx) i (ixapp J x i))`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PI_FMT] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_price_raw_pi] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
    EXISTS_TAC `FST((R:B->(S)layout#(idx->A)) i)` THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_EVAL];
    REWRITE_TAC[tr_schanuel_tensor_price_raw_pi] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
    EXISTS_TAC `FST((R':B->(S)layout#(idx->A)) i)` THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_EVAL];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXFUN_COMP];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXFUN_COMP];
    ASM_SMT_TAC[RING_PRODUCT_EQ; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXAPP_IN_IXPI]]);;

let TR_SCHANUEL_TENSOR_PRICE_LOCAL_PI_INSERT = prove
 (`!(D:B->(S)layout) J i.
        FINITE J /\ ~(i IN J)
        ==> tr_tensor_layout_local (tr_tensor_layout_pi (i INSERT J) D)
              (tr_tensor_layout_prod (D i) (tr_tensor_layout_pi J D))
              (\x. ixpair (ixapp (i INSERT J) x i)
                          (ixfun J (\j. ixapp (i INSERT J) x j))) /\
            tr_tensor_layout_local
              (tr_tensor_layout_prod (D i) (tr_tensor_layout_pi J D))
              (tr_tensor_layout_pi (i INSERT J) D)
              (\q. ixfun (i INSERT J)
                     (\j. if j = i then ixfst q else ixapp J (ixsnd q) j))`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_PROD; TR_TENSOR_LAYOUT_LOCAL_EVAL; FINITE_INSERT;
      IN_INSERT; TR_TENSOR_LAYOUT_LOCAL_PI];
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN
    ASM_REWRITE_TAC[FINITE_INSERT] THEN
    X_GEN_TAC `j:B` THEN REWRITE_TAC[IN_INSERT] THEN
    ASM_CASES_TAC `j:B = i` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[ETA_AX; TR_TENSOR_LAYOUT_LOCAL_FST];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`tr_tensor_layout_prod ((D:B->(S)layout) i)
                        (tr_tensor_layout_pi J D)`;
                     `tr_tensor_layout_pi J (D:B->(S)layout)`;
                     `(D:B->(S)layout) j`; `ixsnd`; `\y. ixapp (J:B->bool) y j`]
        TR_TENSOR_LAYOUT_LOCAL_COMP) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_EVAL; TR_TENSOR_LAYOUT_LOCAL_SND]]]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI_INSERT = prove
 (`!(k:A ring) (J:B->bool) (R:B->(S)layout#(idx->A)) i.
        FINITE J /\ ~(i IN J) /\ tr_schanuel_tensor_price_raw k (R i)
        ==> tr_schanuel_tensor_price_raw_iso
              (tr_schanuel_tensor_price_raw_pi k (i INSERT J) R)
              (tr_schanuel_tensor_price_raw_prod k (R i)
                 (tr_schanuel_tensor_price_raw_pi k J R))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC
   [`\x. ixpair (ixapp (i INSERT J) x i) (ixfun (J:B->bool) (\j. ixapp (i INSERT J) x j))`;
    `\q. ixfun (i INSERT J) (\j:B. if j = i then ixfst q else ixapp J (ixsnd q) j)`] THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_raw_pi; tr_schanuel_tensor_price_raw_prod;
    TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_PROD; FINITE_INSERT; TR_TENSOR_TPI_APPLY;
    TR_TENSOR_TMUL_APPLY; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      TR_SCHANUEL_TENSOR_PRICE_LOCAL_PI_INSERT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; FINITE_INSERT; TR_BASIC_IXAPP_IXFUN;
      TR_BASIC_IXFUN_IXAPP];
    ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_INSERT; TR_BASIC_IXFUN_EQ;
      TR_BASIC_IXFUN_IXAPP];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
    ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_BASIC_IXAPP_IN_IXPI; FINITE_INSERT]]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI_EMPTY = prove
 (`!(k:A ring) (R:B->(S)layout#(idx->A)).
        tr_schanuel_tensor_price_raw_iso
          (tr_schanuel_tensor_price_raw_pi k {} R)
          (tr_schanuel_tensor_price_raw_one k)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC [`\x:idx. x`; `\x:idx. x`] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PI_FMT; FINITE_EMPTY;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT; TR_BASIC_IXPI_EMPTY; RING_PRODUCT_CLAUSES;
    tr_tensor_layout_local; tr_schanuel_tensor_price_raw_pi; TR_TENSOR_LAYOUT_REL_PI]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PI = prove
 (`!(k:A ring) (J:B->bool) (R:B->(S)layout#(idx->A)) R'.
        FINITE J /\
        (!i. i IN J ==> tr_schanuel_tensor_price_raw_rel k (R i) (R' i))
        ==> tr_schanuel_tensor_price_raw_rel k
              (tr_schanuel_tensor_price_raw_pi k J R)
              (tr_schanuel_tensor_price_raw_pi k J R')`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `!i:B. i IN J ==> tr_schanuel_tensor_price_raw_iso
                       ((R:B->(S)layout#(idx->A)) i) (R' i)` THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:B`) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw_rel] THEN STRIP_TAC THEN
  DISJ2_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PI_FMT] THEN
  ASM_SMT_TAC[RING_PRODUCT_ZERO; TR_BASIC_IXAPP_IN_IXPI]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_OBJ = prove
 (`!k:A ring.
        tr_schanuel_tensor_price_raw_obj k
          (tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A)) =
        tr_schanuel_tensor_price_obj_one k`,
  REWRITE_TAC[tr_schanuel_tensor_price_obj_one]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ZERO_OBJ = prove
 (`!k:A ring.
        tr_schanuel_tensor_price_raw_obj k
          (tr_schanuel_tensor_price_raw_zero k:(S)layout#(idx->A)) =
        tr_schanuel_tensor_price_obj_zero k`,
  REWRITE_TAC[tr_schanuel_tensor_price_obj_zero]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw k r /\ tr_schanuel_tensor_price_raw k s
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_prod k r s) =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_raw_obj k r)
              (tr_schanuel_tensor_price_raw_obj k s)`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_mul; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PROD; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_ZERO_LEFT = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw k s /\
        (!x. x IN tr_tensor_layout_fmt (FST r) ==> SND r x = ring_0 k)
        ==> !p. p IN tr_tensor_layout_fmt
                       (FST (tr_schanuel_tensor_price_raw_prod k r s))
                ==> SND (tr_schanuel_tensor_price_raw_prod k r s) p = ring_0 k`,
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD;
    tr_schanuel_tensor_price_raw; RING_MUL_LZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_ZERO_RIGHT = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw k r /\
        (!x. x IN tr_tensor_layout_fmt (FST s) ==> SND s x = ring_0 k)
        ==> !p. p IN tr_tensor_layout_fmt
                       (FST (tr_schanuel_tensor_price_raw_prod k r s))
                ==> SND (tr_schanuel_tensor_price_raw_prod k r s) p = ring_0 k`,
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD;
    tr_schanuel_tensor_price_raw; RING_MUL_RZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ = prove
 (`!(k:A ring) (J:B->bool) (R:B->(S)layout#(idx->A)).
        FINITE J /\ (!i. i IN J ==> tr_schanuel_tensor_price_raw k (R i))
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_pi k J R) =
            tr_schanuel_tensor_price_obj_product k J
              (\i. tr_schanuel_tensor_price_raw_obj k (R i))`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_product; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PI; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) n.
        tr_schanuel_tensor_price_raw k r
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_power k r n) =
            tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_raw_obj k r) n`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_pow; tr_schanuel_tensor_price_raw_power;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PI; FINITE_NUMSEG_LT;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN = prove
 (`!k:A ring.
        (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A))
        IN tr_schanuel_tensor_price_obj k`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_one; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN = prove
 (`!k:A ring.
        (tr_schanuel_tensor_price_obj_zero k:(S)layout#(idx->A))
        IN tr_schanuel_tensor_price_obj k`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_zero; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ZERO_RAW]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y.
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_mul k x y IN tr_schanuel_tensor_price_obj k`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_mul; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN = prove
 (`!(k:A ring) (J:B->bool) (f:B->(S)layout#(idx->A)).
        FINITE J /\ (!i. i IN J ==> f i IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_obj_product k J f
            IN tr_schanuel_tensor_price_obj k`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_product; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) n.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k x n IN tr_schanuel_tensor_price_obj k`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_pow; tr_schanuel_tensor_price_raw_power;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW;
      FINITE_NUMSEG_LT]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y.
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_mul k x y =
            tr_schanuel_tensor_price_obj_mul k y x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_mul;
              TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
              tr_schanuel_tensor_price_raw_rel] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD_SYM; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y z.
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        z IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_mul k x
              (tr_schanuel_tensor_price_obj_mul k y z) =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_mul k x y) z`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP)) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_mul;
              TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ] THEN
  TRANS_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_REL_TRANS `tr_schanuel_tensor_price_raw_prod k
    (x:(S)layout#(idx->A)) (tr_schanuel_tensor_price_raw_prod k y z)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PROD; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_RAW;
     TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ;
       TR_SCHANUEL_TENSOR_PRICE_RAW_REL_SYMM];
    ALL_TAC] THEN
  TRANS_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_REL_TRANS `tr_schanuel_tensor_price_raw_prod k
    (tr_schanuel_tensor_price_raw_prod k (x:(S)layout#(idx->A)) y) z` THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD_ASSOC;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PROD; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_MUL_SWAP4 = prove
 (`!(k:A ring) (a:(S)layout#(idx->A)) b c d.
        a IN tr_schanuel_tensor_price_obj k /\ b IN tr_schanuel_tensor_price_obj k /\
        c IN tr_schanuel_tensor_price_obj k /\ d IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_obj_mul k a b)
              (tr_schanuel_tensor_price_obj_mul k c d) =
            tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_obj_mul k a c)
              (tr_schanuel_tensor_price_obj_mul k b d)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_obj_one k) x = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_mul; tr_schanuel_tensor_price_obj_one;
              TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ] THEN
  TRANS_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_REL_TRANS `tr_schanuel_tensor_price_raw_prod k
    (tr_schanuel_tensor_price_raw_one k) (x:(S)layout#(idx->A))` THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PROD; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_REFL;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_SYMM;
    tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD_ONE_LEFT]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RID = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_mul k x (tr_schanuel_tensor_price_obj_one k) = x`,
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
            TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_ZERO = prove
 (`!(k:A ring).
        !x. x IN tr_tensor_layout_fmt
                   (FST(tr_schanuel_tensor_price_obj_zero k:(S)layout#(idx->A)))
            ==> SND(tr_schanuel_tensor_price_obj_zero k:(S)layout#(idx->A)) x =
                ring_0 k`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_obj_zero k) x =
            tr_schanuel_tensor_price_obj_zero k`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_mul;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_ZERO_LEFT;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_mul k x (tr_schanuel_tensor_price_obj_zero k) =
            tr_schanuel_tensor_price_obj_zero k`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_mul;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_ZERO_RIGHT;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y.
        field k /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k
        ==> (tr_schanuel_tensor_price_obj_mul k x y =
             tr_schanuel_tensor_price_obj_zero k <=>
             x = tr_schanuel_tensor_price_obj_zero k \/
             y = tr_schanuel_tensor_price_obj_zero k)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO]] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP)) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV)
    [SYM th]) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV)
    [SYM th]) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_mul; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw; FIELD_IMP_INTEGRAL_DOMAIN;
    INTEGRAL_DOMAIN_MUL_EQ_0]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO = prove
 (`!k:A ring.
        field k
        ==> ~((tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)) =
              tr_schanuel_tensor_price_obj_zero k)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_one; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT; FIELD_NONTRIVIAL]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0 = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_obj_pow k x 0 = tr_schanuel_tensor_price_obj_one k`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_pow; tr_schanuel_tensor_price_obj_one;
    tr_schanuel_tensor_price_raw_power; NUMSEG_CLAUSES_LT; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
    tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI_EMPTY]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) n.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k x (SUC n) =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_pow k x n) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_pow; tr_schanuel_tensor_price_obj_mul;
    tr_schanuel_tensor_price_raw_power; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
    NUMSEG_CLAUSES_LT] THEN
  TRANS_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_REL_TRANS `tr_schanuel_tensor_price_raw_prod k
    (x:(S)layout#(idx->A)) (tr_schanuel_tensor_price_raw_pi k {i | i < n} (\i:num. x))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI_INSERT;
     FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  TRANS_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_REL_TRANS `tr_schanuel_tensor_price_raw_prod k
    (tr_schanuel_tensor_price_raw_pi k {i | i < n} (\i:num. x)) (x:(S)layout#(idx->A))` THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD_SYM;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW; FINITE_NUMSEG_LT; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PROD;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_MUL_POW = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y n.
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_obj_mul k x y) n =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_pow k x n)
              (tr_schanuel_tensor_price_obj_pow k y n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
    TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_MUL_SWAP4;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY = prove
 (`!(k:A ring) (f:B->(S)layout#(idx->A)).
        tr_schanuel_tensor_price_obj_product k {} f =
        tr_schanuel_tensor_price_obj_one k`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_product; tr_schanuel_tensor_price_obj_one;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; tr_schanuel_tensor_price_raw_rel;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI_EMPTY]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT = prove
 (`!(k:A ring) (J:B->bool) (f:B->(S)layout#(idx->A)) i.
        FINITE J /\ ~(i IN J) /\
        f i IN tr_schanuel_tensor_price_obj k /\
        (!j. j IN J ==> f j IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_obj_product k (i INSERT J) f =
            tr_schanuel_tensor_price_obj_mul k (f i)
              (tr_schanuel_tensor_price_obj_product k J f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_product; tr_schanuel_tensor_price_obj_mul;
              TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ] THEN
  TRANS_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_REL_TRANS `tr_schanuel_tensor_price_raw_prod k
    ((f:B->(S)layout#(idx->A)) i) (tr_schanuel_tensor_price_raw_pi k J f)` THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI_INSERT;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PROD; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

(* ------------------------------------------------------------------------- *)
(* Zero objects.                                                             *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)).
        ~(tr_schanuel_tensor_price_raw_obj k r = tr_schanuel_tensor_price_obj_zero k) <=>
        ?x. x IN tr_tensor_layout_fmt (FST r) /\ ~(SND r x = ring_0 k)`,
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF] THEN MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_EXISTS_NE = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)).
        ~(tr_schanuel_tensor_price_raw_obj k r = tr_schanuel_tensor_price_obj_zero k)
        ==> ?i. i IN tr_tensor_layout_fmt (FST r) /\ ~(SND r i = ring_0 k)`,
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_OF = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw_obj k r = tr_schanuel_tensor_price_raw_obj k s /\
        ~(tr_schanuel_tensor_price_raw_obj k r = tr_schanuel_tensor_price_obj_zero k)
        ==> tr_schanuel_tensor_price_raw_iso r s`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF;
    tr_schanuel_tensor_price_raw_rel]);;

(* ------------------------------------------------------------------------- *)
(* Mapping sites.                                                            *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_raw_map = new_definition
 `tr_schanuel_tensor_price_raw_map (f:S->S') (r:(S)layout#(idx->A)) =
    (tr_tensor_layout_map (FST r) f, SND r)`;;

let tr_schanuel_tensor_price_obj_map = new_definition
 `tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->S') (x:(S)layout#(idx->A)) =
    tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_map f x)`;;

let TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_FMT = prove
 (`!(f:S->S') (r:(S)layout#(idx->A)).
        tr_tensor_layout_fmt (FST (tr_schanuel_tensor_price_raw_map f r)) =
        tr_tensor_layout_fmt (FST r) /\
        SND (tr_schanuel_tensor_price_raw_map f r) = SND r`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw_map; TR_TENSOR_LAYOUT_REL_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW = prove
 (`!(k:A ring) (f:S->S') (r:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_raw k (tr_schanuel_tensor_price_raw_map f r) <=>
        tr_schanuel_tensor_price_raw k r`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_FMT]);;

let TR_SCHANUEL_TENSOR_PRICE_LAYOUT_MAP_SUBSINGLE = prove
 (`!(f:S->S').
        tr_tensor_layout_map (tr_tensor_layout_subsingle {ixunit}:(S)layout) f =
        tr_tensor_layout_subsingle {ixunit}`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_SUBSINGLE; FINITE_SING; IN_SING; TR_TENSOR_LAYOUT_EXT;
    TR_TENSOR_LAYOUT_REL_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_ZERO = prove
 (`!(k:A ring) (f:S->S').
        tr_schanuel_tensor_price_raw_map f
          (tr_schanuel_tensor_price_raw_zero k:(S)layout#(idx->A)) =
        tr_schanuel_tensor_price_raw_zero k`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw_map; tr_schanuel_tensor_price_raw_zero;
              TR_SCHANUEL_TENSOR_PRICE_LAYOUT_MAP_SUBSINGLE]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_PROD = prove
 (`!(k:A ring) (f:S->S') (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw_map f (tr_schanuel_tensor_price_raw_prod k r s) =
        tr_schanuel_tensor_price_raw_prod k (tr_schanuel_tensor_price_raw_map f r)
          (tr_schanuel_tensor_price_raw_map f s)`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw_map; tr_schanuel_tensor_price_raw_prod;
              TR_TENSOR_LAYOUT_MAP_PROD]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_ONE = prove
 (`!(k:A ring) (f:S->S').
        tr_schanuel_tensor_price_raw_map f
          (tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A)) =
        tr_schanuel_tensor_price_raw_one k`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw_map; tr_schanuel_tensor_price_raw_one;
              TR_SCHANUEL_TENSOR_PRICE_LAYOUT_MAP_SUBSINGLE]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_MAP = prove
 (`!(f:S->S') (g:S'->S'') (r:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_raw_map g (tr_schanuel_tensor_price_raw_map f r) =
        tr_schanuel_tensor_price_raw_map (\s. g (f s)) r`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw_map; TR_TENSOR_LAYOUT_MAP_COMP]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_ID = prove
 (`!r:(S)layout#(idx->A). tr_schanuel_tensor_price_raw_map (\s. s) r = r`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw_map; TR_TENSOR_LAYOUT_MAP_ID]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_MAP = prove
 (`!(f:S->S') (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw_iso r s
        ==> tr_schanuel_tensor_price_raw_iso (tr_schanuel_tensor_price_raw_map f r)
              (tr_schanuel_tensor_price_raw_map f s)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO;
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_FMT; tr_schanuel_tensor_price_raw_map;
    TR_TENSOR_LAYOUT_LOCAL_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_REL_MAP = prove
 (`!(k:A ring) (f:S->S') (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw_rel k r s
        ==> tr_schanuel_tensor_price_raw_rel k (tr_schanuel_tensor_price_raw_map f r)
              (tr_schanuel_tensor_price_raw_map f s)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_FMT;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ = prove
 (`!(k:A ring) (f:S->S') (r:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_raw_obj k (tr_schanuel_tensor_price_raw_map f r) =
        tr_schanuel_tensor_price_obj_map k f (tr_schanuel_tensor_price_raw_obj k r)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_map; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_MAP; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN = prove
 (`!(k:A ring) (f:S->S') (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_map k f x IN tr_schanuel_tensor_price_obj k`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_map; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP = prove
 (`!(k:A ring) (f:S->S') (g:S'->S'') (x:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_obj_map k g (tr_schanuel_tensor_price_obj_map k f x) =
        tr_schanuel_tensor_price_obj_map k (\s. g (f s)) x`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_map; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_map k (\s. s) x = x`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_map; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_ID;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ONE = prove
 (`!(k:A ring) (f:S->S').
        tr_schanuel_tensor_price_obj_map k f
          (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)) =
        tr_schanuel_tensor_price_obj_one k`,
  REWRITE_TAC[tr_schanuel_tensor_price_obj_one;
              GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
              TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_ONE]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ZERO = prove
 (`!(k:A ring) (f:S->S').
        tr_schanuel_tensor_price_obj_map k f
          (tr_schanuel_tensor_price_obj_zero k:(S)layout#(idx->A)) =
        tr_schanuel_tensor_price_obj_zero k`,
  REWRITE_TAC[tr_schanuel_tensor_price_obj_zero;
              GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
              TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL = prove
 (`!(k:A ring) (f:S->S') (x:(S)layout#(idx->A)) y.
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_map k f
              (tr_schanuel_tensor_price_obj_mul k x y) =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_map k f x)
              (tr_schanuel_tensor_price_obj_map k f y)`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP)) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_mul;
              GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
              TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_PROD] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_map;
              TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_REL_PROD; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO = prove
 (`!(k:A ring) (f:S->S') (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> (tr_schanuel_tensor_price_obj_map k f x =
             tr_schanuel_tensor_price_obj_zero k <=>
             x = tr_schanuel_tensor_price_obj_zero k)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_map;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_FMT]);;

(* ------------------------------------------------------------------------- *)
(* Restriction of objects.                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_obj_res = new_definition
 `tr_schanuel_tensor_price_obj_res (k:A ring) (x:(S)layout#(idx->A)) y <=>
    tr_tensor_layout_res k (FST x) (SND x) (FST y) (SND y)`;;

let TR_SCHANUEL_TENSOR_PRICE_RAW_RES_ZERO = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw k r /\
        (!x. x IN tr_tensor_layout_fmt (FST s) ==> SND s x = ring_0 k)
        ==> tr_tensor_layout_res k (FST r) (SND r) (FST s) (SND s)`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\y. ring_sum k (tr_tensor_layout_fmt (FST(r:(S)layout#(idx->A))))
                    (\x. ring_mul k (SND r x) ((\p:idx. ring_0 k) (ixpair x y)))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_RES_KERNEL; TR_TENSOR_LAYOUT_PURE_CONST; RING_0; RING_SUM_EQ_0;
    RING_MUL_RZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_REL_RES = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw k r /\ tr_schanuel_tensor_price_raw_rel k r s
        ==> tr_tensor_layout_res k (FST r) (SND r) (FST s) (SND s)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_RES_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM; TR_TENSOR_LAYOUT_RES_CONGR; TR_TENSOR_LAYOUT_RES_PULL;
    tr_schanuel_tensor_price_raw]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw k r /\ tr_schanuel_tensor_price_raw k s
        ==> (tr_schanuel_tensor_price_obj_res k
               (tr_schanuel_tensor_price_raw_obj k r)
               (tr_schanuel_tensor_price_raw_obj k s) <=>
             tr_tensor_layout_res k (FST r) (SND r) (FST s) (SND s))`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_res; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ; TR_TENSOR_LAYOUT_RES_TRANS;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_RES; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_SYMM;
    tr_schanuel_tensor_price_raw]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k ==> tr_schanuel_tensor_price_obj_res k x x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_res;
    TR_TENSOR_LAYOUT_RES_REFL; tr_schanuel_tensor_price_raw]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y z.
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        z IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k x y /\
        tr_schanuel_tensor_price_obj_res k y z
        ==> tr_schanuel_tensor_price_obj_res k x z`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_res;
    TR_TENSOR_LAYOUT_RES_TRANS; tr_schanuel_tensor_price_raw]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ZERO = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_res k x (tr_schanuel_tensor_price_obj_zero k)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_res;
    TR_SCHANUEL_TENSOR_PRICE_RAW_RES_ZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y a b.
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        a IN tr_schanuel_tensor_price_obj k /\
        b IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k x y /\
        tr_schanuel_tensor_price_obj_res k a b
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k x a)
              (tr_schanuel_tensor_price_obj_mul k y b)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_mul;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW;
    tr_schanuel_tensor_price_raw;
    tr_schanuel_tensor_price_raw_prod; TR_TENSOR_LAYOUT_RES_TMUL]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y.
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k x y /\
        ~(y = tr_schanuel_tensor_price_obj_zero k)
        ==> ~(x = tr_schanuel_tensor_price_obj_zero k)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF;
    tr_schanuel_tensor_price_obj_res; tr_tensor_layout_res; RING_SUM_EQ_0;
    RING_MUL_LZERO; TR_TENSOR_LAYOUT_PURE_IN_CARRIER;
    TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_PURE = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) r.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_price_raw k r /\
        tr_tensor_layout_pure k (FST r) (SND r)
        ==> tr_schanuel_tensor_price_obj_res k x
              (tr_schanuel_tensor_price_raw_obj k r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:(S)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_EXISTS_NE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [SYM th]) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ] THEN
  SUBGOAL_THEN `SND(x:(S)layout#(idx->A)) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\y. ring_mul k (SND (x:(S)layout#(idx->A)) ((\y:idx. i) y))
                    ((\j. ring_mul k (ring_inv k (SND x i))
                                     (SND (r:(S)layout#(idx->A)) j)) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_PULL_MUL THEN
    ASM_SIMP_TAC[GSYM tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_LOCAL_CONST;
      TR_TENSOR_LAYOUT_PURE_MUL; ETA_AX; TR_TENSOR_LAYOUT_PURE_CONST; RING_INV];
    ASM_SMT_TAC[tr_schanuel_tensor_price_raw; RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
      RING_MUL_LID]]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ONE = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> tr_schanuel_tensor_price_obj_res k x (tr_schanuel_tensor_price_obj_one k)`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_one; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_PURE;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT;
    TR_TENSOR_LAYOUT_PURE_CONST; RING_1]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MAP = prove
 (`!(k:A ring) (f:S->S') (x:(S)layout#(idx->A)) y.
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k x y
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_map k f x)
              (tr_schanuel_tensor_price_obj_map k f y)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_map;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW;
    tr_schanuel_tensor_price_raw_map; TR_TENSOR_LAYOUT_RES_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_POW = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y n.
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k x y
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_pow k x n)
              (tr_schanuel_tensor_price_obj_pow k y n)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_pow; tr_schanuel_tensor_price_raw_power;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW; FINITE_NUMSEG_LT;
    tr_schanuel_tensor_price_raw_pi; TR_TENSOR_LAYOUT_RES_TPI; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP;
    tr_schanuel_tensor_price_raw]);;

(* ------------------------------------------------------------------------- *)
(* Supports.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_obj_supp = new_definition
 `tr_schanuel_tensor_price_obj_supp (k:A ring) (x:(S)layout#(idx->A)) =
    if x = tr_schanuel_tensor_price_obj_zero k then {}
    else tr_tensor_layout_supp (FST x)`;;

let TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_SUPP = prove
 (`!(r:(S)layout#(idx->A)) s.
        tr_schanuel_tensor_price_raw_iso r s
        ==> tr_tensor_layout_supp (FST r) = tr_tensor_layout_supp (FST s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_layout_local] THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; tr_tensor_layout_supp; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_LAYOUT_SUPP_PROD_EQ = prove
 (`!(L:(S)layout) M x0 y0.
        x0 IN tr_tensor_layout_fmt L /\ y0 IN tr_tensor_layout_fmt M
        ==> tr_tensor_layout_supp (tr_tensor_layout_prod L M) =
            tr_tensor_layout_supp L UNION tr_tensor_layout_supp M`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_SUPP_PROD; SUBSET; IN_UNION; tr_tensor_layout_supp; IN_ELIM_THM;
    TR_TENSOR_LAYOUT_REL_PROD] THEN
  X_GEN_TAC `t:S` THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ixpair x y0`; `ixpair y y0`];
    MAP_EVERY EXISTS_TAC [`ixpair x0 x`; `ixpair x0 y`]] THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_ZERO = prove
 (`!k:A ring.
        tr_schanuel_tensor_price_obj_supp k
          (tr_schanuel_tensor_price_obj_zero k:(S)layout#(idx->A)) = {}`,
  REWRITE_TAC[tr_schanuel_tensor_price_obj_supp]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)).
        ~(tr_schanuel_tensor_price_raw_obj k r = tr_schanuel_tensor_price_obj_zero k)
        ==> tr_schanuel_tensor_price_obj_supp k (tr_schanuel_tensor_price_raw_obj k r) =
            tr_tensor_layout_supp (FST r)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_supp; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_SUPP;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_OF; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ_LE = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)).
        tr_schanuel_tensor_price_obj_supp k (tr_schanuel_tensor_price_raw_obj k r)
        SUBSET tr_tensor_layout_supp (FST r)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ; tr_schanuel_tensor_price_obj_supp]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        FINITE (tr_schanuel_tensor_price_obj_supp k x)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_supp; FINITE_EMPTY; TR_TENSOR_LAYOUT_FINITE_SUPP]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MUL = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y.
        field k /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        ~(y = tr_schanuel_tensor_price_obj_zero k)
        ==> tr_schanuel_tensor_price_obj_supp k
              (tr_schanuel_tensor_price_obj_mul k x y) =
            tr_schanuel_tensor_price_obj_supp k x UNION
            tr_schanuel_tensor_price_obj_supp k y`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO; tr_schanuel_tensor_price_obj_mul;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP;
      TR_SCHANUEL_TENSOR_PRICE_RAW_EXISTS_NE;
    tr_schanuel_tensor_price_raw_prod; TR_SCHANUEL_TENSOR_PRICE_LAYOUT_SUPP_PROD_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OF_DVD = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y.
        field k /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        (?z. z IN tr_schanuel_tensor_price_obj k /\
             y = tr_schanuel_tensor_price_obj_mul k x z)
        ==> tr_schanuel_tensor_price_obj_supp k x SUBSET
            tr_schanuel_tensor_price_obj_supp k y`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP = prove
 (`!(k:A ring) (f:S->S') (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_supp k (tr_schanuel_tensor_price_obj_map k f x) =
            IMAGE f (tr_schanuel_tensor_price_obj_supp k x)`,
  ASM_SMT_TAC[IMAGE_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO;
    tr_schanuel_tensor_price_obj_map;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ; tr_schanuel_tensor_price_obj_supp;
    tr_schanuel_tensor_price_raw_map; TR_TENSOR_LAYOUT_SUPP_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR = prove
 (`!(k:A ring) (f:S->S') g (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k /\
        (!s. s IN tr_schanuel_tensor_price_obj_supp k x ==> f s = g s)
        ==> tr_schanuel_tensor_price_obj_map k f x =
            tr_schanuel_tensor_price_obj_map k g x`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x:(S)layout#(idx->A) = tr_schanuel_tensor_price_obj_zero k` THENL
   [ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ZERO]; ALL_TAC] THEN
  UNDISCH_TAC
   `!s. s IN tr_schanuel_tensor_price_obj_supp k (x:(S)layout#(idx->A))
        ==> (f:S->S') s = g s` THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_obj_supp] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_map; tr_schanuel_tensor_price_raw_map;
    TR_TENSOR_LAYOUT_MAP_CONGR]);;

(* ------------------------------------------------------------------------- *)
(* Wires and shared labels.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_raw_edge = new_definition
 `tr_schanuel_tensor_price_raw_edge (k:A ring) (a:S) (b:S) (X:idx->bool) =
    (tr_tensor_layout_wire a b X, tr_tensor_wire k)`;;

let TR_SCHANUEL_TENSOR_PRICE_MASK_EDGE_SUPP = prove
 (`!(k:A ring) (a:S) b X.
        FINITE X
        ==> tr_schanuel_tensor_price_obj_supp k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k a b X)) SUBSET {a,b}`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ_LE;
    tr_schanuel_tensor_price_raw_edge; tr_tensor_layout_wire; TR_TENSOR_LAYOUT_SUPP_PROD;
    TR_TENSOR_LAYOUT_SUPP_ATOM]);;

let TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE = prove
 (`!(k:A ring) (J:B->bool) P.
        FINITE J
        ==> ring_product k J (\i. if P i then ring_1 k else ring_0 k) =
            if (!i. i IN J ==> P i) then ring_1 k else ring_0 k`,
  ASM_SMT_TAC[RING_PRODUCT_EQ_1; RING_PRODUCT_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST = prove
 (`!(J:B->bool) X x i.
        FINITE J /\ x IN ixpi J (\i. X) /\ i IN J ==> ixapp J x i IN X`,
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

let TR_SCHANUEL_TENSOR_PRICE_IXPI_TRANSPOSE = prove
 (`!(J:B->bool) (N:C->bool) X p.
        FINITE J /\ FINITE N /\ p IN ixpi N (\j. ixpi J (\i. X))
        ==> ixfun N (\j. ixfun J (\i. ixapp N (ixapp J
              (ixfun J (\i. ixfun N (\j. ixapp J (ixapp N p j) i))) i) j)) = p`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (INST_TYPE [`:C`,`:B`] TR_BASIC_IXPI_EXT) THEN
  MAP_EVERY EXISTS_TAC [`N:C->bool`; `\j:C. ixpi (J:B->bool) (\i. X)`;
                        `\j:C. ixpi (J:B->bool) (\i. X)`] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN] THEN
  CONJ_TAC THEN X_GEN_TAC `j:C` THEN DISCH_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
    MATCH_MP_TAC TR_BASIC_IXPI_EXT THEN
    MAP_EVERY EXISTS_TAC [`J:B->bool`; `\i:B. (X:idx->bool)`;
                          `\i:B. (X:idx->bool)`] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN;
                 TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST]]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW = prove
 (`!(k:A ring) (a:S) b X.
        tr_schanuel_tensor_price_raw k (tr_schanuel_tensor_price_raw_edge k a b X)`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw; tr_schanuel_tensor_price_raw_edge;
              TR_TENSOR_WIRE_APPLY] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_NE = prove
 (`!(k:A ring) (a:S) b X.
        field k /\ FINITE X /\ ~(X = {})
        ==> ~(tr_schanuel_tensor_price_raw_obj k
                (tr_schanuel_tensor_price_raw_edge k a b X) =
              tr_schanuel_tensor_price_obj_zero k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x0:idx` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE; tr_schanuel_tensor_price_raw_edge;
    TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_WIRE_APPLY;
    FIELD_NONTRIVIAL]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_EDGE = prove
 (`!(k:A ring) (f:S->S') a b X.
        FINITE X
        ==> tr_schanuel_tensor_price_raw_map f
              (tr_schanuel_tensor_price_raw_edge k a b X) =
            tr_schanuel_tensor_price_raw_edge k (f a) (f b) X`,
  SIMP_TAC[tr_schanuel_tensor_price_raw_map; tr_schanuel_tensor_price_raw_edge;
           tr_tensor_layout_wire; TR_TENSOR_LAYOUT_MAP_PROD;
           TR_TENSOR_LAYOUT_MAP_ATOM]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_POW = prove
 (`!(k:A ring) (a:S) b X n.
        FINITE X
        ==> tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k a b X)) n =
            tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_edge k a b (ixpow X n))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; tr_schanuel_tensor_price_raw_rel] THEN
  DISJ1_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_power; tr_schanuel_tensor_price_raw_pi;
              tr_schanuel_tensor_price_raw_edge] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC
   [`\p. ixpair (ixfun {i:num | i < n} (\i. ixfst (ixapp {i:num | i < n} p i)))
                (ixfun {i:num | i < n} (\i. ixsnd (ixapp {i:num | i < n} p i)))`;
    `\q. ixfun {i:num | i < n}
           (\i. ixpair (ixapp {i:num | i < n} (ixfst q) i)
                       (ixapp {i:num | i < n} (ixsnd q) i))`] THEN
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI; FINITE_NUMSEG_LT;
    tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_TENSOR_TPI_APPLY; TR_TENSOR_WIRE_APPLY; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; ixpow;
    TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ; IN_ELIM_THM;
    TR_BASIC_FINITE_IXPI; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC (INST_TYPE [`:num`,`:B`] TR_BASIC_IXPI_EXT) THEN
    MAP_EVERY EXISTS_TAC [`{i:num | i < n}`; `\i:num. ixprod X X`;
                          `\i:num. ixprod X X`] THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN;
                 IN_ELIM_THM; TR_BASIC_IXPAIR_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; TR_BASIC_IXPROD_FST_SND;
      FINITE_NUMSEG_LT];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN CONJ_TAC THEN
    MATCH_MP_TAC (INST_TYPE [`:num`,`:B`] TR_BASIC_IXPI_EXT) THEN
    MAP_EVERY EXISTS_TAC [`{i:num | i < n}`; `\i:num. (X:idx->bool)`;
                          `\i:num. (X:idx->bool)`] THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN;
                 TR_BASIC_IXPAIR;
                 TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE; FINITE_NUMSEG_LT; IN_ELIM_THM]]);;

let tr_schanuel_tensor_price_raw_label = new_definition
 `tr_schanuel_tensor_price_raw_label (k:A ring) (J:B->bool) (f:B->S)
                                     (X:idx->bool) =
    (tr_tensor_layout_shared J f X, tr_tensor_shared k J)`;;

let TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW = prove
 (`!(k:A ring) (J:B->bool) (f:B->S) X.
        tr_schanuel_tensor_price_raw k (tr_schanuel_tensor_price_raw_label k J f X)`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw; tr_schanuel_tensor_price_raw_label;
              TR_TENSOR_SHARED_APPLY] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE = prove
 (`!(k:A ring) (J:B->bool) (f:B->S) X.
        field k /\ FINITE J /\ FINITE X /\ ~(X = {})
        ==> ~(tr_schanuel_tensor_price_raw_obj k
                (tr_schanuel_tensor_price_raw_label k J f X) =
              tr_schanuel_tensor_price_obj_zero k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x0:idx` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE] THEN
  EXISTS_TAC `ixfun (J:B->bool) (\i. x0)` THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_raw_label; TR_TENSOR_LAYOUT_REL_SHARED;
               TR_BASIC_IXFUN_IN_IXPI; TR_TENSOR_SHARED_APPLY; FIELD_NONTRIVIAL]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_LABEL = prove
 (`!(k:A ring) (J:B->bool) (f:B->S) (g:S->S') X.
        FINITE J /\ FINITE X
        ==> tr_schanuel_tensor_price_raw_map g
              (tr_schanuel_tensor_price_raw_label k J f X) =
            tr_schanuel_tensor_price_raw_label k J (\i. g (f i)) X`,
  SIMP_TAC[tr_schanuel_tensor_price_raw_map; tr_schanuel_tensor_price_raw_label;
           tr_tensor_layout_shared; TR_TENSOR_LAYOUT_MAP_PI;
           TR_TENSOR_LAYOUT_MAP_ATOM]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_POW = prove
 (`!(k:A ring) (J:B->bool) (f:B->S) X n.
        FINITE J /\ FINITE X
        ==> tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k J f X)) n =
            tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_label k J f (ixpow X n))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; tr_schanuel_tensor_price_raw_rel] THEN
  DISJ1_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_power; tr_schanuel_tensor_price_raw_pi;
              tr_schanuel_tensor_price_raw_label] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC
   [`\p. ixfun (J:B->bool) (\i. ixfun {j:num | j < n}
           (\j. ixapp J (ixapp {j:num | j < n} p j) i))`;
    `\q. ixfun {j:num | j < n} (\j. ixfun (J:B->bool)
           (\i. ixapp {j:num | j < n} (ixapp J q i) j))`] THEN
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI; FINITE_NUMSEG_LT;
    TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_TPI_APPLY; TR_TENSOR_SHARED_APPLY; ixpow;
    TR_BASIC_FINITE_IXPI; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ;
    IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_IXPI_TRANSPOSE THEN
    EXISTS_TAC `X:idx->bool` THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_IXPI_TRANSPOSE THEN
    EXISTS_TAC `X:idx->bool` THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    REPEAT STRIP_TAC THEN
    SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE; FINITE_NUMSEG_LT;
             IN_ELIM_THM] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Base change along field homomorphisms.                                    *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_raw_base = new_definition
 `tr_schanuel_tensor_price_raw_base (f:A->B) (r:(S)layout#(idx->A)) =
    (FST r, \x. f (SND r x))`;;

let tr_schanuel_tensor_price_obj_base = new_definition
 `tr_schanuel_tensor_price_obj_base (l:B ring) (f:A->B) (x:(S)layout#(idx->A)) =
    tr_schanuel_tensor_price_raw_obj l (tr_schanuel_tensor_price_raw_base f x)`;;

let TR_SCHANUEL_TENSOR_PRICE_FIELD_HOM_MONO = prove
 (`!(k:A ring) (l:B ring) f.
        field k /\ field l /\ ring_homomorphism (k,l) f
        ==> ring_monomorphism (k,l) f`,
  ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1; RING_HOMOMORPHISM_1;
    FIELD_NONTRIVIAL]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_RAW = prove
 (`!(k:A ring) (l:B ring) f (r:(S)layout#(idx->A)).
        ring_homomorphism (k,l) f /\ tr_schanuel_tensor_price_raw k r
        ==> tr_schanuel_tensor_price_raw l (tr_schanuel_tensor_price_raw_base f r)`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw; tr_schanuel_tensor_price_raw_base] THEN
  MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_REL_BASE = prove
 (`!(k:A ring) (l:B ring) f (r:(S)layout#(idx->A)) s.
        ring_homomorphism (k,l) f /\ tr_schanuel_tensor_price_raw_rel k r s
        ==> tr_schanuel_tensor_price_raw_rel l
              (tr_schanuel_tensor_price_raw_base f r)
              (tr_schanuel_tensor_price_raw_base f s)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO;
    tr_schanuel_tensor_price_raw_base; RING_HOMOMORPHISM_0]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ_ZERO = prove
 (`!(k:A ring) (l:B ring) f (r:(S)layout#(idx->A)).
        field k /\ field l /\ ring_homomorphism (k,l) f /\
        tr_schanuel_tensor_price_raw k r
        ==> (tr_schanuel_tensor_price_raw_obj l
               (tr_schanuel_tensor_price_raw_base f r) =
             tr_schanuel_tensor_price_obj_zero l <=>
             tr_schanuel_tensor_price_raw_obj k r =
             tr_schanuel_tensor_price_obj_zero k)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; tr_schanuel_tensor_price_raw_base;
    tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_FIELD_HOM_MONO;
    RING_MONOMORPHISM_EQ_0]);;

let TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ = prove
 (`!(k:A ring) (l:B ring) f (r:(S)layout#(idx->A)).
        ring_homomorphism (k,l) f /\ tr_schanuel_tensor_price_raw k r
        ==> tr_schanuel_tensor_price_raw_obj l
              (tr_schanuel_tensor_price_raw_base f r) =
            tr_schanuel_tensor_price_obj_base l f
              (tr_schanuel_tensor_price_raw_obj k r)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_base; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_BASE; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN = prove
 (`!(k:A ring) (l:B ring) f (x:(S)layout#(idx->A)).
        ring_homomorphism (k,l) f /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_base l f x IN tr_schanuel_tensor_price_obj l`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_base; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_RAW; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_ONE = prove
 (`!(k:A ring) (l:B ring) f.
        ring_homomorphism (k,l) f
        ==> tr_schanuel_tensor_price_obj_base l f
              (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)) =
            tr_schanuel_tensor_price_obj_one l`,
  SIMP_TAC[tr_schanuel_tensor_price_obj_one; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW;
           GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ] THEN
  SIMP_TAC[tr_schanuel_tensor_price_raw_base; tr_schanuel_tensor_price_raw_one;
           RING_HOMOMORPHISM_1]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_ZERO = prove
 (`!(k:A ring) (l:B ring) f.
        ring_homomorphism (k,l) f
        ==> tr_schanuel_tensor_price_obj_base l f
              (tr_schanuel_tensor_price_obj_zero k:(S)layout#(idx->A)) =
            tr_schanuel_tensor_price_obj_zero l`,
  SIMP_TAC[tr_schanuel_tensor_price_obj_zero; TR_SCHANUEL_TENSOR_PRICE_RAW_ZERO_RAW;
           GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ] THEN
  SIMP_TAC[tr_schanuel_tensor_price_raw_base; tr_schanuel_tensor_price_raw_zero;
           RING_HOMOMORPHISM_0]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_MUL = prove
 (`!(k:A ring) (l:B ring) f (x:(S)layout#(idx->A)) y.
        ring_homomorphism (k,l) f /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_base l f
              (tr_schanuel_tensor_price_obj_mul k x y) =
            tr_schanuel_tensor_price_obj_mul l
              (tr_schanuel_tensor_price_obj_base l f x)
              (tr_schanuel_tensor_price_obj_base l f y)`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP)) THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_mul; GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_base; GSYM tr_schanuel_tensor_price_obj_mul] THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_RAW] THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
              tr_schanuel_tensor_price_raw_rel] THEN
  DISJ1_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC [`\p:idx. p`; `\p:idx. p`] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_base; tr_schanuel_tensor_price_raw_prod;
              TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_REL_PROD;
              TR_BASIC_FORALL_IN_IXPROD; TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw; RING_HOMOMORPHISM_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_BASE = prove
 (`!(k:A ring) (l:B ring) f (x:(S)layout#(idx->A)) y.
        ring_homomorphism (k,l) f /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k x y
        ==> tr_schanuel_tensor_price_obj_res l
              (tr_schanuel_tensor_price_obj_base l f x)
              (tr_schanuel_tensor_price_obj_base l f y)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_base;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_RAW;
    tr_schanuel_tensor_price_raw;
    tr_schanuel_tensor_price_raw_base; TR_TENSOR_LAYOUT_RES_HOM]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_EQ_ZERO = prove
 (`!(k:A ring) (l:B ring) f (x:(S)layout#(idx->A)).
        field k /\ field l /\ ring_homomorphism (k,l) f /\
        x IN tr_schanuel_tensor_price_obj k
        ==> (tr_schanuel_tensor_price_obj_base l f x =
             tr_schanuel_tensor_price_obj_zero l <=>
             x = tr_schanuel_tensor_price_obj_zero k)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_base;
    TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_BASE = prove
 (`!(k:A ring) (l:B ring) f (g:S->S') (x:(S)layout#(idx->A)).
        ring_homomorphism (k,l) f /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_map l g
              (tr_schanuel_tensor_price_obj_base l f x) =
            tr_schanuel_tensor_price_obj_base l f
              (tr_schanuel_tensor_price_obj_map k g x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [tr_schanuel_tensor_price_obj_map] THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW;
    tr_schanuel_tensor_price_obj_base; GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
    tr_schanuel_tensor_price_raw_base; tr_schanuel_tensor_price_raw_map]);;
