(* ========================================================================= *)
(* Nonzero complex tensors up to layout isomorphism (objects) and their      *)
(* commutative monoid, site maps, exponential bounds 2 ^ k, bounded objects, *)
(* objects allowed in modular mode (0/1 entries), wires and stars of wires,  *)
(* and realization by one restriction with a bounded pure kernel.            *)
(*                                                                           *)
(* Representation (as for Tensor/tr_schanuel_tensor_price_tensor.ml).        *)
(* - A raw tensor is a pair r = (L,TT):(S)layout#(idx->complex); that it is  *)
(*   nonzero is tr_tensor_tropical_raw r: TT is nonzero at some point of the *)
(*   format.                                                                 *)
(* - Isomorphism of raw tensors is tr_tensor_tropical_raw_iso (an            *)
(*   equivalence on all raws).                                               *)
(* - OBJECTS ARE CANONICAL REPRESENTATIVES: the object of r is               *)
(*   tr_tensor_tropical_raw_obj r = @s. tr_tensor_tropical_raw_iso r s, and  *)
(*   the objects are the set tr_tensor_tropical_obj of the objects of        *)
(*   nonzero raws; an element is its own representative                      *)
(*   (TR_TENSOR_TROPICAL_OBJ_REP). That x is an object is                    *)
(*   x IN tr_tensor_tropical_obj (annotate the site type).                   *)
(* - The commutative monoid is tr_tensor_tropical_obj_one, _obj_mul,         *)
(*   _obj_pow, _obj_product (finite products over sets of any type) with the *)
(*   laws below; x divides y is                                              *)
(*   ?z. z IN tr_tensor_tropical_obj /\ y = tr_tensor_tropical_obj_mul x z.  *)
(*   The site map of objects is tr_tensor_tropical_obj_map.                  *)
(* - The bound 2 ^ k is tr_tensor_tropical_b k (a real).                     *)
(* - Bounded raws and objects (tr_tensor_tropical_raw_bounded,               *)
(*   tr_tensor_tropical_obj_bounded): card of the format at most 2 EXP k,    *)
(*   entries of norm at most tr_tensor_tropical_b k, some entry of norm at   *)
(*   least inv (tr_tensor_tropical_b k).                                     *)
(* - The modes (strict, mod) are the type tr_tensor_tropical_mode; allowed   *)
(*   in mode mod (tr_tensor_tropical_obj_allowed): entries 0 or 1 on the     *)
(*   format.                                                                 *)
(* - tr_tensor_tropical_raw_edge a b X needs X finite nonempty (hypotheses   *)
(*   where used). The star tr_tensor_tropical_raw_star J a X is a product    *)
(*   over a finite site set J; TR_TENSOR_TROPICAL_REALIZES_FROM_STAR assumes *)
(*   a IN J and that J contains the support of the target layout.            *)
(* - tr_tensor_tropical_realizes r L k TT: some pure kernel F on the product *)
(*   of the layout of r and L, with norm F p <= tr_tensor_tropical_b k on    *)
(*   the format, gives TT on the format of L (the sum over the format of r   *)
(*   is a vsum).                                                             *)
(* Proofs: the isomorphism lemmas for raw tensors are those of               *)
(* Tensor/tr_schanuel_tensor_price_tensor.ml (the same isomorphism, product, *)
(* pi, map and edge, with k = complex_ring), transported by the bridges      *)
(* TR_TENSOR_TROPICAL_RAW_ISO_PRICE and TR_TENSOR_TROPICAL_RAW_PRICE.        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 144 of 151 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Multivariate/complexes.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
needs "Tensor/tr_schanuel_tensor_price_tensor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Raw nonzero tensors and objects.                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_raw = new_definition
 `tr_tensor_tropical_raw (r:(S)layout#(idx->complex)) <=>
    ?x. x IN tr_tensor_layout_fmt (FST r) /\ ~(SND r x = Cx(&0))`;;

let tr_tensor_tropical_raw_iso = new_definition
 `tr_tensor_tropical_raw_iso (r:(S)layout#(idx->complex))
                             (s:(S)layout#(idx->complex)) <=>
    ?e. BIJ e (tr_tensor_layout_fmt (FST r)) (tr_tensor_layout_fmt (FST s)) /\
        tr_tensor_layout_local (FST r) (FST s) e /\
        !x. x IN tr_tensor_layout_fmt (FST r) ==> SND r x = SND s (e x)`;;

let tr_tensor_tropical_raw_obj = new_definition
 `tr_tensor_tropical_raw_obj (r:(S)layout#(idx->complex)) =
    @s. tr_tensor_tropical_raw_iso r s`;;

let tr_tensor_tropical_obj = new_definition
 `tr_tensor_tropical_obj =
    {tr_tensor_tropical_raw_obj r |
     tr_tensor_tropical_raw (r:(S)layout#(idx->complex))}`;;

let TR_TENSOR_TROPICAL_RAW_ISO_PRICE = prove
 (`!r s:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_iso r s <=> tr_schanuel_tensor_price_raw_iso r s`,
  REWRITE_TAC[tr_tensor_tropical_raw_iso; tr_schanuel_tensor_price_raw_iso]);;

let TR_TENSOR_TROPICAL_RAW_ISO_REFL = prove
 (`!r:(S)layout#(idx->complex). tr_tensor_tropical_raw_iso r r`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_REFL]);;

let TR_TENSOR_TROPICAL_RAW_ISO_SYMM = prove
 (`!r s:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_iso r s ==> tr_tensor_tropical_raw_iso s r`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_SYMM]);;

let TR_TENSOR_TROPICAL_RAW_ISO_TRANS = prove
 (`!r s t:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_iso r s /\ tr_tensor_tropical_raw_iso s t
        ==> tr_tensor_tropical_raw_iso r t`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_TRANS]);;

let TR_TENSOR_TROPICAL_RAW_ISO_RAW = prove
 (`!r s:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_iso r s
        ==> (tr_tensor_tropical_raw r <=> tr_tensor_tropical_raw s)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM;
    tr_tensor_tropical_raw]);;

let TR_TENSOR_TROPICAL_RAW_ISO_OBJ = prove
 (`!r:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_iso r (tr_tensor_tropical_raw_obj r)`,
  ASM_SMT_TAC[tr_tensor_tropical_raw_obj; TR_TENSOR_TROPICAL_RAW_ISO_REFL]);;

let TR_TENSOR_TROPICAL_RAW_OBJ_EQ = prove
 (`!r s:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_obj r = tr_tensor_tropical_raw_obj s <=>
        tr_tensor_tropical_raw_iso r s`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_ISO_OBJ; TR_TENSOR_TROPICAL_RAW_ISO_SYMM;
                TR_TENSOR_TROPICAL_RAW_ISO_TRANS];
    DISCH_TAC THEN REWRITE_TAC[tr_tensor_tropical_raw_obj] THEN
    ASM_SMT_TAC[FUN_EQ_THM; TR_TENSOR_TROPICAL_RAW_ISO_SYMM; TR_TENSOR_TROPICAL_RAW_ISO_TRANS]]);;

let TR_TENSOR_TROPICAL_RAW_OBJ_IN = prove
 (`!r:(S)layout#(idx->complex).
        tr_tensor_tropical_raw r
        ==> tr_tensor_tropical_raw_obj r IN tr_tensor_tropical_obj`,
  REWRITE_TAC[tr_tensor_tropical_obj; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_TENSOR_TROPICAL_OBJ_REP = prove
 (`!x:(S)layout#(idx->complex).
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_raw x /\ tr_tensor_tropical_raw_obj x = x`,
  REWRITE_TAC[tr_tensor_tropical_obj; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_ISO_RAW; TR_TENSOR_TROPICAL_RAW_ISO_OBJ;
              TR_TENSOR_TROPICAL_RAW_OBJ_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The commutative monoid.                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_raw_one = new_definition
 `tr_tensor_tropical_raw_one =
    (tr_tensor_layout_subsingle {ixunit}:(S)layout, (\x:idx. Cx(&1)))`;;

let tr_tensor_tropical_raw_prod = new_definition
 `tr_tensor_tropical_raw_prod (r:(S)layout#(idx->complex)) s =
    (tr_tensor_layout_prod (FST r) (FST s),
     tr_tensor_tmul complex_ring (SND r) (SND s))`;;

let tr_tensor_tropical_raw_pi = new_definition
 `tr_tensor_tropical_raw_pi (J:B->bool) (R:B->(S)layout#(idx->complex)) =
    (tr_tensor_layout_pi J (\i. FST (R i)),
     tr_tensor_tpi complex_ring J (\i. SND (R i)))`;;

let tr_tensor_tropical_raw_power = new_definition
 `tr_tensor_tropical_raw_power (r:(S)layout#(idx->complex)) n =
    tr_tensor_tropical_raw_pi {i | i < n} (\i:num. r)`;;

let tr_tensor_tropical_obj_one = new_definition
 `tr_tensor_tropical_obj_one =
    tr_tensor_tropical_raw_obj
      (tr_tensor_tropical_raw_one:(S)layout#(idx->complex))`;;

let tr_tensor_tropical_obj_mul = new_definition
 `tr_tensor_tropical_obj_mul (x:(S)layout#(idx->complex)) y =
    tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_prod x y)`;;

let tr_tensor_tropical_obj_product = new_definition
 `tr_tensor_tropical_obj_product (J:B->bool) (f:B->(S)layout#(idx->complex)) =
    tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_pi J f)`;;

let tr_tensor_tropical_obj_pow = new_definition
 `tr_tensor_tropical_obj_pow (x:(S)layout#(idx->complex)) n =
    tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_power x n)`;;

let TR_TENSOR_TROPICAL_RAW_PRICE = prove
 (`(tr_tensor_tropical_raw_one:(S)layout#(idx->complex)) =
   tr_schanuel_tensor_price_raw_one complex_ring /\
   (!r s:(S)layout#(idx->complex).
      tr_tensor_tropical_raw_prod r s =
      tr_schanuel_tensor_price_raw_prod complex_ring r s) /\
   (!(J:B->bool) (R:B->(S)layout#(idx->complex)).
      tr_tensor_tropical_raw_pi J R =
      tr_schanuel_tensor_price_raw_pi complex_ring J R) /\
   (!(r:(S)layout#(idx->complex)) n.
      tr_tensor_tropical_raw_power r n =
      tr_schanuel_tensor_price_raw_power complex_ring r n)`,
  REWRITE_TAC[tr_tensor_tropical_raw_one; tr_schanuel_tensor_price_raw_one;
              tr_tensor_tropical_raw_prod; tr_schanuel_tensor_price_raw_prod;
              tr_tensor_tropical_raw_pi; tr_schanuel_tensor_price_raw_pi;
              tr_tensor_tropical_raw_power; tr_schanuel_tensor_price_raw_power;
              COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_TROPICAL_PRICE_RAW_ALL = prove
 (`!r:(S)layout#(idx->complex). tr_schanuel_tensor_price_raw complex_ring r`,
  REWRITE_TAC[tr_schanuel_tensor_price_raw; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let TR_TENSOR_TROPICAL_RAW_ISO_PROD = prove
 (`!(r:(S)layout#(idx->complex)) r' s s'.
        tr_tensor_tropical_raw_iso r r' /\ tr_tensor_tropical_raw_iso s s'
        ==> tr_tensor_tropical_raw_iso (tr_tensor_tropical_raw_prod r s)
              (tr_tensor_tropical_raw_prod r' s')`,
  SIMP_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; TR_TENSOR_TROPICAL_RAW_PRICE;
           TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD]);;

let TR_TENSOR_TROPICAL_RAW_ISO_PROD_SYM = prove
 (`!(r:(S)layout#(idx->complex)) s.
        tr_tensor_tropical_raw_iso (tr_tensor_tropical_raw_prod r s)
          (tr_tensor_tropical_raw_prod s r)`,
  SIMP_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; TR_TENSOR_TROPICAL_RAW_PRICE;
           TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD_SYM;
           TR_TENSOR_TROPICAL_PRICE_RAW_ALL]);;

let TR_TENSOR_TROPICAL_RAW_ISO_PROD_ASSOC = prove
 (`!(r:(S)layout#(idx->complex)) s t.
        tr_tensor_tropical_raw_iso
          (tr_tensor_tropical_raw_prod r (tr_tensor_tropical_raw_prod s t))
          (tr_tensor_tropical_raw_prod (tr_tensor_tropical_raw_prod r s) t)`,
  SIMP_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; TR_TENSOR_TROPICAL_RAW_PRICE;
           TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD_ASSOC;
           TR_TENSOR_TROPICAL_PRICE_RAW_ALL]);;

let TR_TENSOR_TROPICAL_RAW_ISO_PROD_ONE_LEFT = prove
 (`!r:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_iso
          (tr_tensor_tropical_raw_prod tr_tensor_tropical_raw_one r) r`,
  SIMP_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; TR_TENSOR_TROPICAL_RAW_PRICE;
           TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PROD_ONE_LEFT;
           TR_TENSOR_TROPICAL_PRICE_RAW_ALL]);;

let TR_TENSOR_TROPICAL_RAW_ISO_PI = prove
 (`!(J:B->bool) (R:B->(S)layout#(idx->complex)) R'.
        FINITE J /\ (!i. i IN J ==> tr_tensor_tropical_raw_iso (R i) (R' i))
        ==> tr_tensor_tropical_raw_iso (tr_tensor_tropical_raw_pi J R)
              (tr_tensor_tropical_raw_pi J R')`,
  SIMP_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; TR_TENSOR_TROPICAL_RAW_PRICE;
           TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI]);;

let TR_TENSOR_TROPICAL_RAW_ISO_PI_INSERT = prove
 (`!(J:B->bool) (R:B->(S)layout#(idx->complex)) i.
        FINITE J /\ ~(i IN J)
        ==> tr_tensor_tropical_raw_iso (tr_tensor_tropical_raw_pi (i INSERT J) R)
              (tr_tensor_tropical_raw_prod (R i) (tr_tensor_tropical_raw_pi J R))`,
  SIMP_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; TR_TENSOR_TROPICAL_RAW_PRICE;
           TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI_INSERT;
           TR_TENSOR_TROPICAL_PRICE_RAW_ALL]);;

let TR_TENSOR_TROPICAL_RAW_ISO_PI_EMPTY = prove
 (`!R:B->(S)layout#(idx->complex).
        tr_tensor_tropical_raw_iso (tr_tensor_tropical_raw_pi {} R)
          tr_tensor_tropical_raw_one`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; TR_TENSOR_TROPICAL_RAW_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_PI_EMPTY]);;

let TR_TENSOR_TROPICAL_RAW_ONE_RAW = prove
 (`tr_tensor_tropical_raw (tr_tensor_tropical_raw_one:(S)layout#(idx->complex))`,
  ASM_SMT_TAC[tr_tensor_tropical_raw; TR_TENSOR_TROPICAL_RAW_PRICE;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT; COMPLEX_RING_CLAUSES; CX_INJ]);;

let TR_TENSOR_TROPICAL_RAW_PROD_RAW = prove
 (`!r s:(S)layout#(idx->complex).
        tr_tensor_tropical_raw r /\ tr_tensor_tropical_raw s
        ==> tr_tensor_tropical_raw (tr_tensor_tropical_raw_prod r s)`,
  REWRITE_TAC[tr_tensor_tropical_raw; TR_TENSOR_TROPICAL_RAW_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_EXISTS_IN_IXPROD;
              COMPLEX_RING_CLAUSES; COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
  MESON_TAC[]);;

let TR_TENSOR_TROPICAL_RAW_PI_RAW = prove
 (`!(J:B->bool) (R:B->(S)layout#(idx->complex)).
        FINITE J /\ (!i. i IN J ==> tr_tensor_tropical_raw (R i))
        ==> tr_tensor_tropical_raw (tr_tensor_tropical_raw_pi J R)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_tropical_raw; TR_TENSOR_TROPICAL_RAW_PRICE;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PI_FMT; TR_BASIC_EXISTS_IN_IXPI; COMPLEX_RING_PRODUCT;
    CPRODUCT_EQ_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_tropical_raw; RIGHT_IMP_EXISTS_THM;
                              SKOLEM_THM]) THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN]);;

let TR_TENSOR_TROPICAL_RAW_ONE_OBJ = prove
 (`tr_tensor_tropical_raw_obj
     (tr_tensor_tropical_raw_one:(S)layout#(idx->complex)) =
   tr_tensor_tropical_obj_one`,
  REWRITE_TAC[tr_tensor_tropical_obj_one]);;

let TR_TENSOR_TROPICAL_RAW_PROD_OBJ = prove
 (`!r s:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_prod r s) =
        tr_tensor_tropical_obj_mul (tr_tensor_tropical_raw_obj r)
                                   (tr_tensor_tropical_raw_obj s)`,
  ASM_SIMP_TAC[tr_tensor_tropical_obj_mul; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
    TR_TENSOR_TROPICAL_RAW_ISO_PROD; TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_RAW_PI_OBJ = prove
 (`!(J:B->bool) (R:B->(S)layout#(idx->complex)).
        FINITE J
        ==> tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_pi J R) =
            tr_tensor_tropical_obj_product J
              (\i. tr_tensor_tropical_raw_obj (R i))`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_product; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
    TR_TENSOR_TROPICAL_RAW_ISO_PI; TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_RAW_POWER_OBJ = prove
 (`!(r:(S)layout#(idx->complex)) n.
        tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_power r n) =
        tr_tensor_tropical_obj_pow (tr_tensor_tropical_raw_obj r) n`,
  ASM_SIMP_TAC[tr_tensor_tropical_obj_pow; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
    tr_tensor_tropical_raw_power; TR_TENSOR_TROPICAL_RAW_ISO_PI; FINITE_NUMSEG_LT;
    TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_OBJ_ONE_IN = prove
 (`(tr_tensor_tropical_obj_one:(S)layout#(idx->complex)) IN tr_tensor_tropical_obj`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_one; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
    TR_TENSOR_TROPICAL_RAW_ONE_RAW]);;

let TR_TENSOR_TROPICAL_OBJ_MUL_IN = prove
 (`!x y:(S)layout#(idx->complex).
        x IN tr_tensor_tropical_obj /\ y IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_mul x y IN tr_tensor_tropical_obj`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_mul; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
    TR_TENSOR_TROPICAL_RAW_PROD_RAW; TR_TENSOR_TROPICAL_OBJ_REP]);;

let TR_TENSOR_TROPICAL_OBJ_PRODUCT_IN = prove
 (`!(J:B->bool) (f:B->(S)layout#(idx->complex)).
        FINITE J /\ (!i. i IN J ==> f i IN tr_tensor_tropical_obj)
        ==> tr_tensor_tropical_obj_product J f IN tr_tensor_tropical_obj`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_product; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
    TR_TENSOR_TROPICAL_RAW_PI_RAW; TR_TENSOR_TROPICAL_OBJ_REP]);;

let TR_TENSOR_TROPICAL_OBJ_POW_IN = prove
 (`!(x:(S)layout#(idx->complex)) n.
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_pow x n IN tr_tensor_tropical_obj`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_pow; tr_tensor_tropical_raw_power;
    TR_TENSOR_TROPICAL_RAW_OBJ_IN; TR_TENSOR_TROPICAL_RAW_PI_RAW; TR_TENSOR_TROPICAL_OBJ_REP;
    FINITE_NUMSEG_LT]);;

let TR_TENSOR_TROPICAL_OBJ_MUL_SYM = prove
 (`!x y:(S)layout#(idx->complex).
        tr_tensor_tropical_obj_mul x y = tr_tensor_tropical_obj_mul y x`,
  REWRITE_TAC[tr_tensor_tropical_obj_mul; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
              TR_TENSOR_TROPICAL_RAW_ISO_PROD_SYM]);;

let TR_TENSOR_TROPICAL_OBJ_MUL_ASSOC = prove
 (`!x y z:(S)layout#(idx->complex).
        tr_tensor_tropical_obj_mul x (tr_tensor_tropical_obj_mul y z) =
        tr_tensor_tropical_obj_mul (tr_tensor_tropical_obj_mul x y) z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_obj_mul; TR_TENSOR_TROPICAL_RAW_OBJ_EQ] THEN
  TRANS_TAC TR_TENSOR_TROPICAL_RAW_ISO_TRANS `tr_tensor_tropical_raw_prod
    (x:(S)layout#(idx->complex)) (tr_tensor_tropical_raw_prod y z)` THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PROD; TR_TENSOR_TROPICAL_RAW_ISO_REFL;
              TR_TENSOR_TROPICAL_RAW_ISO_SYMM; TR_TENSOR_TROPICAL_RAW_ISO_OBJ;
              TR_TENSOR_TROPICAL_RAW_ISO_TRANS; TR_TENSOR_TROPICAL_RAW_ISO_PROD_ASSOC]);;

let TR_TENSOR_TROPICAL_OBJ_MUL_LID = prove
 (`!x:(S)layout#(idx->complex).
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_mul tr_tensor_tropical_obj_one x = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(CONJUNCT2(MATCH_MP TR_TENSOR_TROPICAL_OBJ_REP th))]) THEN
  REWRITE_TAC[tr_tensor_tropical_obj_mul; tr_tensor_tropical_obj_one;
              TR_TENSOR_TROPICAL_RAW_OBJ_EQ] THEN
  TRANS_TAC TR_TENSOR_TROPICAL_RAW_ISO_TRANS `tr_tensor_tropical_raw_prod tr_tensor_tropical_raw_one
    (x:(S)layout#(idx->complex))` THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PROD_ONE_LEFT; TR_TENSOR_TROPICAL_RAW_ISO_PROD;
    TR_TENSOR_TROPICAL_RAW_ISO_REFL; TR_TENSOR_TROPICAL_RAW_ISO_SYMM;
    TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_OBJ_MUL_RID = prove
 (`!x:(S)layout#(idx->complex).
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_mul x tr_tensor_tropical_obj_one = x`,
  MESON_TAC[TR_TENSOR_TROPICAL_OBJ_MUL_LID; TR_TENSOR_TROPICAL_OBJ_MUL_SYM]);;

let TR_TENSOR_TROPICAL_OBJ_POW_0 = prove
 (`!x:(S)layout#(idx->complex).
        tr_tensor_tropical_obj_pow x 0 = tr_tensor_tropical_obj_one`,
  REWRITE_TAC[tr_tensor_tropical_obj_pow; tr_tensor_tropical_obj_one;
              tr_tensor_tropical_raw_power; NUMSEG_CLAUSES_LT;
              TR_TENSOR_TROPICAL_RAW_OBJ_EQ; TR_TENSOR_TROPICAL_RAW_ISO_PI_EMPTY]);;

let TR_TENSOR_TROPICAL_OBJ_POW_SUC = prove
 (`!(x:(S)layout#(idx->complex)) n.
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_pow x (SUC n) =
            tr_tensor_tropical_obj_mul (tr_tensor_tropical_obj_pow x n) x`,
  REWRITE_TAC[tr_tensor_tropical_obj_pow; tr_tensor_tropical_obj_mul;
              tr_tensor_tropical_raw_power; NUMSEG_CLAUSES_LT;
              TR_TENSOR_TROPICAL_RAW_OBJ_EQ] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_ISO_TRANS; TR_TENSOR_TROPICAL_RAW_ISO_PI_INSERT;
              FINITE_NUMSEG_LT; TR_TENSOR_TROPICAL_RAW_ISO_PROD_SYM;
              TR_TENSOR_TROPICAL_RAW_ISO_PROD; TR_TENSOR_TROPICAL_RAW_ISO_REFL;
              TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_OBJ_PRODUCT_EMPTY = prove
 (`!f:B->(S)layout#(idx->complex).
        tr_tensor_tropical_obj_product {} f = tr_tensor_tropical_obj_one`,
  REWRITE_TAC[tr_tensor_tropical_obj_product; tr_tensor_tropical_obj_one;
              TR_TENSOR_TROPICAL_RAW_OBJ_EQ; TR_TENSOR_TROPICAL_RAW_ISO_PI_EMPTY]);;

let TR_TENSOR_TROPICAL_OBJ_PRODUCT_INSERT = prove
 (`!(J:B->bool) (f:B->(S)layout#(idx->complex)) i.
        FINITE J /\ ~(i IN J) /\ f i IN tr_tensor_tropical_obj /\
        (!j. j IN J ==> f j IN tr_tensor_tropical_obj)
        ==> tr_tensor_tropical_obj_product (i INSERT J) f =
            tr_tensor_tropical_obj_mul (f i) (tr_tensor_tropical_obj_product J f)`,
  REWRITE_TAC[tr_tensor_tropical_obj_product; tr_tensor_tropical_obj_mul;
              TR_TENSOR_TROPICAL_RAW_OBJ_EQ] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_ISO_TRANS; TR_TENSOR_TROPICAL_RAW_ISO_PI_INSERT;
              TR_TENSOR_TROPICAL_RAW_ISO_PROD; TR_TENSOR_TROPICAL_RAW_ISO_REFL;
              TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

(* ------------------------------------------------------------------------- *)
(* Mapping sites.                                                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_raw_map = new_definition
 `tr_tensor_tropical_raw_map (f:S->S') (r:(S)layout#(idx->complex)) =
    (tr_tensor_layout_map (FST r) f, SND r)`;;

let tr_tensor_tropical_obj_map = new_definition
 `tr_tensor_tropical_obj_map (f:S->S') (x:(S)layout#(idx->complex)) =
    tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_map f x)`;;

let TR_TENSOR_TROPICAL_RAW_MAP_PRICE = prove
 (`!(f:S->S') (r:(S)layout#(idx->complex)).
        tr_tensor_tropical_raw_map f r = tr_schanuel_tensor_price_raw_map f r`,
  REWRITE_TAC[tr_tensor_tropical_raw_map; tr_schanuel_tensor_price_raw_map]);;

let TR_TENSOR_TROPICAL_RAW_MAP_FMT = prove
 (`!(f:S->S') (r:(S)layout#(idx->complex)).
        tr_tensor_layout_fmt (FST (tr_tensor_tropical_raw_map f r)) =
        tr_tensor_layout_fmt (FST r) /\
        SND (tr_tensor_tropical_raw_map f r) = SND r`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_MAP_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_FMT]);;

let TR_TENSOR_TROPICAL_RAW_MAP_PROD = prove
 (`!(f:S->S') (r:(S)layout#(idx->complex)) s.
        tr_tensor_tropical_raw_map f (tr_tensor_tropical_raw_prod r s) =
        tr_tensor_tropical_raw_prod (tr_tensor_tropical_raw_map f r)
          (tr_tensor_tropical_raw_map f s)`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_MAP_PRICE; TR_TENSOR_TROPICAL_RAW_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_PROD]);;

let TR_TENSOR_TROPICAL_RAW_MAP_ONE = prove
 (`!f:S->S'.
        tr_tensor_tropical_raw_map f
          (tr_tensor_tropical_raw_one:(S)layout#(idx->complex)) =
        tr_tensor_tropical_raw_one`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_MAP_PRICE; TR_TENSOR_TROPICAL_RAW_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_ONE]);;

let TR_TENSOR_TROPICAL_RAW_MAP_MAP = prove
 (`!(f:S->S') (g:S'->S'') (r:(S)layout#(idx->complex)).
        tr_tensor_tropical_raw_map g (tr_tensor_tropical_raw_map f r) =
        tr_tensor_tropical_raw_map (\s. g (f s)) r`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_MAP_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_MAP]);;

let TR_TENSOR_TROPICAL_RAW_MAP_ID = prove
 (`!r:(S)layout#(idx->complex). tr_tensor_tropical_raw_map (\s. s) r = r`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_MAP_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_ID]);;

let TR_TENSOR_TROPICAL_RAW_ISO_MAP = prove
 (`!(f:S->S') (r:(S)layout#(idx->complex)) s.
        tr_tensor_tropical_raw_iso r s
        ==> tr_tensor_tropical_raw_iso (tr_tensor_tropical_raw_map f r)
              (tr_tensor_tropical_raw_map f s)`,
  SIMP_TAC[TR_TENSOR_TROPICAL_RAW_MAP_PRICE; TR_TENSOR_TROPICAL_RAW_ISO_PRICE;
           TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_MAP]);;

let TR_TENSOR_TROPICAL_RAW_MAP_OBJ = prove
 (`!(f:S->S') (r:(S)layout#(idx->complex)).
        tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_map f r) =
        tr_tensor_tropical_obj_map f (tr_tensor_tropical_raw_obj r)`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_map; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
    TR_TENSOR_TROPICAL_RAW_ISO_MAP; TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_OBJ_MAP_IN = prove
 (`!(f:S->S') (x:(S)layout#(idx->complex)).
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_map f x IN tr_tensor_tropical_obj`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_map; TR_TENSOR_TROPICAL_RAW_OBJ_IN; TR_TENSOR_TROPICAL_OBJ_REP;
    tr_tensor_tropical_raw; TR_TENSOR_TROPICAL_RAW_MAP_FMT]);;

let TR_TENSOR_TROPICAL_OBJ_MAP_MAP = prove
 (`!(f:S->S') (g:S'->S'') (x:(S)layout#(idx->complex)).
        tr_tensor_tropical_obj_map g (tr_tensor_tropical_obj_map f x) =
        tr_tensor_tropical_obj_map (\s. g (f s)) x`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_map; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
    TR_TENSOR_TROPICAL_RAW_MAP_MAP; TR_TENSOR_TROPICAL_RAW_ISO_MAP;
      TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_OBJ_MAP_ID = prove
 (`!x:(S)layout#(idx->complex).
        x IN tr_tensor_tropical_obj ==> tr_tensor_tropical_obj_map (\s. s) x = x`,
  REWRITE_TAC[tr_tensor_tropical_obj_map; TR_TENSOR_TROPICAL_RAW_MAP_ID] THEN
  ASM_MESON_TAC[TR_TENSOR_TROPICAL_OBJ_REP]);;

let TR_TENSOR_TROPICAL_OBJ_MAP_ONE = prove
 (`!f:S->S'.
        tr_tensor_tropical_obj_map f
          (tr_tensor_tropical_obj_one:(S)layout#(idx->complex)) =
        tr_tensor_tropical_obj_one`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_map; tr_tensor_tropical_obj_one; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
    TR_TENSOR_TROPICAL_RAW_MAP_ONE; TR_TENSOR_TROPICAL_RAW_ISO_MAP;
      TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_OBJ_MAP_MUL = prove
 (`!(f:S->S') (x:(S)layout#(idx->complex)) y.
        tr_tensor_tropical_obj_map f (tr_tensor_tropical_obj_mul x y) =
        tr_tensor_tropical_obj_mul (tr_tensor_tropical_obj_map f x)
                                   (tr_tensor_tropical_obj_map f y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_obj_map; tr_tensor_tropical_obj_mul;
              TR_TENSOR_TROPICAL_RAW_OBJ_EQ] THEN
  TRANS_TAC TR_TENSOR_TROPICAL_RAW_ISO_TRANS `tr_tensor_tropical_raw_map (f:S->S')
    (tr_tensor_tropical_raw_prod x y)` THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_ISO_MAP; TR_TENSOR_TROPICAL_RAW_ISO_SYMM;
              TR_TENSOR_TROPICAL_RAW_ISO_OBJ; TR_TENSOR_TROPICAL_RAW_MAP_PROD;
              TR_TENSOR_TROPICAL_RAW_ISO_PROD]);;

(* ------------------------------------------------------------------------- *)
(* Exponential bounds.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_b = new_definition
 `tr_tensor_tropical_b k = &2 pow k`;;

let TR_TENSOR_TROPICAL_B_ZERO = prove
 (`tr_tensor_tropical_b 0 = &1`,
  REWRITE_TAC[tr_tensor_tropical_b; real_pow]);;

let TR_TENSOR_TROPICAL_B_POS = prove
 (`!k. &0 < tr_tensor_tropical_b k`,
  ASM_SMT_TAC[tr_tensor_tropical_b; REAL_POW_LT]);;

let TR_TENSOR_TROPICAL_B_NN = prove
 (`!k. &0 <= tr_tensor_tropical_b k`,
  SIMP_TAC[TR_TENSOR_TROPICAL_B_POS; REAL_LT_IMP_LE]);;

let TR_TENSOR_TROPICAL_B_MONO = prove
 (`!k l. k <= l ==> tr_tensor_tropical_b k <= tr_tensor_tropical_b l`,
  ASM_SMT_TAC[tr_tensor_tropical_b; REAL_POW_MONO]);;

let TR_TENSOR_TROPICAL_ONE_LE_B = prove
 (`!k. &1 <= tr_tensor_tropical_b k`,
  ASM_SMT_TAC[tr_tensor_tropical_b; REAL_POW_LE_1]);;

let TR_TENSOR_TROPICAL_B_ADD = prove
 (`!k l. tr_tensor_tropical_b (k + l) =
         tr_tensor_tropical_b k * tr_tensor_tropical_b l`,
  REWRITE_TAC[tr_tensor_tropical_b; REAL_POW_ADD]);;

let TR_TENSOR_TROPICAL_B_MUL = prove
 (`!k l. tr_tensor_tropical_b (k * l) = tr_tensor_tropical_b k pow l`,
  REWRITE_TAC[tr_tensor_tropical_b; REAL_POW_POW]);;

let TR_TENSOR_TROPICAL_B_INV_MONO = prove
 (`!k l. k <= l ==> inv(tr_tensor_tropical_b l) <= inv(tr_tensor_tropical_b k)`,
  ASM_SMT_TAC[REAL_LE_INV2; TR_TENSOR_TROPICAL_B_POS; TR_TENSOR_TROPICAL_B_MONO]);;

let TR_TENSOR_TROPICAL_EXISTS_LE_B = prove
 (`!x. ?k. x <= tr_tensor_tropical_b k`,
  ASM_SMT_TAC[tr_tensor_tropical_b; REAL_ARCH_POW; REAL_LT_IMP_LE]);;

let TR_TENSOR_TROPICAL_EXISTS_FORALL_LE_B = prove
 (`!(J:B->bool) f. FINITE J ==> ?k. !j. j IN J ==> f j <= tr_tensor_tropical_b k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `sum (J:B->bool) (\j. abs((f:B->real) j))`
    TR_TENSOR_TROPICAL_EXISTS_LE_B) THEN
  ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING; SING_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Bounded raw tensors and objects.                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_raw_bounded = new_definition
 `tr_tensor_tropical_raw_bounded (r:(S)layout#(idx->complex)) k <=>
    CARD (tr_tensor_layout_fmt (FST r)) <= 2 EXP k /\
    (!x. x IN tr_tensor_layout_fmt (FST r)
         ==> norm(SND r x) <= tr_tensor_tropical_b k) /\
    (?x. x IN tr_tensor_layout_fmt (FST r) /\
         inv(tr_tensor_tropical_b k) <= norm(SND r x))`;;

let tr_tensor_tropical_obj_bounded = new_definition
 `tr_tensor_tropical_obj_bounded (x:(S)layout#(idx->complex)) k <=>
    tr_tensor_tropical_raw_bounded x k`;;

let TR_TENSOR_TROPICAL_RAW_BOUNDED_MONO = prove
 (`!(r:(S)layout#(idx->complex)) k l.
        tr_tensor_tropical_raw_bounded r k /\ k <= l
        ==> tr_tensor_tropical_raw_bounded r l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_raw_bounded] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `2 EXP k` THEN ASM_REWRITE_TAC[LE_EXP; ARITH_EQ];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_B_MONO];
    EXISTS_TAC `x:idx` THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_B_INV_MONO]]);;

let TR_TENSOR_TROPICAL_RAW_BOUNDED_ISO = prove
 (`!(r:(S)layout#(idx->complex)) s k.
        tr_tensor_tropical_raw_bounded r k /\ tr_tensor_tropical_raw_iso r s
        ==> tr_tensor_tropical_raw_bounded s k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (MP_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM)) THEN
  ASM_SMT_TAC[tr_tensor_tropical_raw_bounded; BIJECTIONS_CARD_EQ;
    TR_TENSOR_LAYOUT_FINITE]);;

let TR_TENSOR_TROPICAL_RAW_EXISTS_BOUNDED = prove
 (`!r:(S)layout#(idx->complex).
        tr_tensor_tropical_raw r ==> ?k. tr_tensor_tropical_raw_bounded r k`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC o
    REWRITE_RULE[tr_tensor_tropical_raw]) THEN
  MP_TAC(ISPECL [`tr_tensor_layout_fmt (FST (r:(S)layout#(idx->complex)))`;
                 `\x. norm(SND (r:(S)layout#(idx->complex)) x)`]
    TR_TENSOR_TROPICAL_EXISTS_FORALL_LE_B) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  DISCH_THEN(X_CHOOSE_TAC `k1:num`) THEN
  MP_TAC(SPEC `inv(norm(SND (r:(S)layout#(idx->complex)) x0))`
    TR_TENSOR_TROPICAL_EXISTS_LE_B) THEN
  DISCH_THEN(X_CHOOSE_TAC `k2:num`) THEN
  EXISTS_TAC `CARD(tr_tensor_layout_fmt (FST (r:(S)layout#(idx->complex)))) +
              k1 + k2` THEN
  REWRITE_TAC[tr_tensor_tropical_raw_bounded] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[LT_POW2_REFL];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `tr_tensor_tropical_b k1` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `y:idx`) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC TR_TENSOR_TROPICAL_B_MONO THEN ARITH_TAC];
    EXISTS_TAC `x0:idx` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `inv(tr_tensor_tropical_b k2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_TROPICAL_B_INV_MONO THEN ARITH_TAC;
      ASM_SMT_TAC[REAL_INV_INV; REAL_LE_INV2; COMPLEX_NORM_NZ]]]);;

let TR_TENSOR_TROPICAL_RAW_BOUNDED_ONE = prove
 (`tr_tensor_tropical_raw_bounded
     (tr_tensor_tropical_raw_one:(S)layout#(idx->complex)) 0`,
  REWRITE_TAC[tr_tensor_tropical_raw_bounded; TR_TENSOR_TROPICAL_RAW_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT; IN_SING;
              COMPLEX_RING_CLAUSES; TR_TENSOR_TROPICAL_B_ZERO; CARD_SING;
              EXP; LE_REFL; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_INV_1;
              REAL_LE_REFL] THEN
  MESON_TAC[]);;

let TR_TENSOR_TROPICAL_RAW_BOUNDED_PROD = prove
 (`!(r:(S)layout#(idx->complex)) s k l.
        tr_tensor_tropical_raw_bounded r k /\ tr_tensor_tropical_raw_bounded s l
        ==> tr_tensor_tropical_raw_bounded (tr_tensor_tropical_raw_prod r s) (k + l)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[tr_tensor_tropical_raw_bounded; TR_TENSOR_TROPICAL_RAW_PRICE;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
    COMPLEX_RING_CLAUSES; TR_BASIC_CARD_IXPROD; TR_TENSOR_LAYOUT_FINITE; EXP_ADD; COMPLEX_NORM_MUL;
    TR_TENSOR_TROPICAL_B_ADD] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_TAC `x0:idx`)))
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_TAC `y0:idx`)))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE];
    MAP_EVERY EXISTS_TAC [`x0:idx`; `y0:idx`] THEN
    ASM_SMT_TAC[REAL_INV_MUL; REAL_LE_MUL2; REAL_LE_INV_EQ; TR_TENSOR_TROPICAL_B_NN]]);;

let TR_TENSOR_TROPICAL_RAW_BOUNDED_MAP = prove
 (`!(f:S->S') (r:(S)layout#(idx->complex)) k.
        tr_tensor_tropical_raw_bounded r k
        ==> tr_tensor_tropical_raw_bounded (tr_tensor_tropical_raw_map f r) k`,
  REWRITE_TAC[tr_tensor_tropical_raw_bounded; TR_TENSOR_TROPICAL_RAW_MAP_FMT]);;

let TR_TENSOR_TROPICAL_RAW_LOWER_FACTOR = prove
 (`!(r:(S)layout#(idx->complex)) s k l.
        tr_tensor_tropical_raw_bounded r k /\
        tr_tensor_tropical_raw_bounded (tr_tensor_tropical_raw_prod r s) l
        ==> ?y. y IN tr_tensor_layout_fmt (FST s) /\
                inv(tr_tensor_tropical_b (k + l)) <= norm(SND s y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_raw_bounded; TR_TENSOR_TROPICAL_RAW_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_EXISTS_IN_IXPROD;
              COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rb") ASSUME_TAC))
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `x:idx` (X_CHOOSE_THEN `y:idx` STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `y:idx` THEN ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_B_ADD; REAL_INV_MUL] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `tr_tensor_tropical_b k` THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_B_POS; REAL_MUL_ASSOC] THEN
  ASM_SMT_TAC[REAL_MUL_RINV; REAL_MUL_LID; REAL_LE_TRANS;
    REAL_LE_RMUL; NORM_POS_LE]);;

let TR_TENSOR_TROPICAL_RAW_BOUNDED_PI = prove
 (`!(J:B->bool) (R:B->(S)layout#(idx->complex)) b.
        FINITE J /\ (!i. i IN J ==> tr_tensor_tropical_raw_bounded (R i) (b i))
        ==> tr_tensor_tropical_raw_bounded (tr_tensor_tropical_raw_pi J R)
              (nsum J b)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_CLAUSES; TR_TENSOR_TROPICAL_RAW_BOUNDED_ISO;
     TR_TENSOR_TROPICAL_RAW_BOUNDED_ONE; TR_TENSOR_TROPICAL_RAW_ISO_SYMM;
     TR_TENSOR_TROPICAL_RAW_ISO_PI_EMPTY];
    MAP_EVERY X_GEN_TAC [`i:B`; `J:B->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    ASM_SMT_TAC[NSUM_CLAUSES; TR_TENSOR_TROPICAL_RAW_BOUNDED_ISO;
                TR_TENSOR_TROPICAL_RAW_BOUNDED_PROD; TR_TENSOR_TROPICAL_RAW_ISO_SYMM;
                TR_TENSOR_TROPICAL_RAW_ISO_PI_INSERT]]);;

let TR_TENSOR_TROPICAL_OBJ_BOUNDED_OBJ = prove
 (`!(r:(S)layout#(idx->complex)) k.
        tr_tensor_tropical_obj_bounded (tr_tensor_tropical_raw_obj r) k <=>
        tr_tensor_tropical_raw_bounded r k`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_bounded; TR_TENSOR_TROPICAL_RAW_BOUNDED_ISO;
    TR_TENSOR_TROPICAL_RAW_ISO_SYMM; TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_OBJ_BOUNDED_MONO = prove
 (`!(x:(S)layout#(idx->complex)) k l.
        tr_tensor_tropical_obj_bounded x k /\ k <= l
        ==> tr_tensor_tropical_obj_bounded x l`,
  REWRITE_TAC[tr_tensor_tropical_obj_bounded; TR_TENSOR_TROPICAL_RAW_BOUNDED_MONO]);;

let TR_TENSOR_TROPICAL_OBJ_EXISTS_BOUNDED = prove
 (`!x:(S)layout#(idx->complex).
        x IN tr_tensor_tropical_obj ==> ?k. tr_tensor_tropical_obj_bounded x k`,
  MESON_TAC[tr_tensor_tropical_obj_bounded; TR_TENSOR_TROPICAL_OBJ_REP;
            TR_TENSOR_TROPICAL_RAW_EXISTS_BOUNDED]);;

let TR_TENSOR_TROPICAL_OBJ_BOUNDED_MUL = prove
 (`!(x:(S)layout#(idx->complex)) y k l.
        tr_tensor_tropical_obj_bounded x k /\ tr_tensor_tropical_obj_bounded y l
        ==> tr_tensor_tropical_obj_bounded (tr_tensor_tropical_obj_mul x y) (k + l)`,
  REWRITE_TAC[tr_tensor_tropical_obj_mul; TR_TENSOR_TROPICAL_OBJ_BOUNDED_OBJ] THEN
  REWRITE_TAC[tr_tensor_tropical_obj_bounded; TR_TENSOR_TROPICAL_RAW_BOUNDED_PROD]);;

let TR_TENSOR_TROPICAL_OBJ_BOUNDED_POW = prove
 (`!(x:(S)layout#(idx->complex)) k n.
        tr_tensor_tropical_obj_bounded x k
        ==> tr_tensor_tropical_obj_bounded (tr_tensor_tropical_obj_pow x n) (k * n)`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_pow; TR_TENSOR_TROPICAL_OBJ_BOUNDED_OBJ;
    tr_tensor_tropical_raw_power; tr_tensor_tropical_obj_bounded; TR_TENSOR_TROPICAL_RAW_BOUNDED_PI;
    FINITE_NUMSEG_LT; NSUM_CONST; CARD_NUMSEG_LT; MULT_SYM]);;

let TR_TENSOR_TROPICAL_OBJ_BOUNDED_PROD = prove
 (`!(J:B->bool) (a:B->(S)layout#(idx->complex)) b.
        FINITE J /\ (!i. i IN J ==> tr_tensor_tropical_obj_bounded (a i) (b i))
        ==> tr_tensor_tropical_obj_bounded (tr_tensor_tropical_obj_product J a)
              (nsum J b)`,
  REWRITE_TAC[tr_tensor_tropical_obj_product; TR_TENSOR_TROPICAL_OBJ_BOUNDED_OBJ] THEN
  REWRITE_TAC[tr_tensor_tropical_obj_bounded; TR_TENSOR_TROPICAL_RAW_BOUNDED_PI]);;

let TR_TENSOR_TROPICAL_OBJ_BOUNDED_MAP = prove
 (`!(f:S->S') (x:(S)layout#(idx->complex)) k.
        tr_tensor_tropical_obj_bounded x k
        ==> tr_tensor_tropical_obj_bounded (tr_tensor_tropical_obj_map f x) k`,
  REWRITE_TAC[tr_tensor_tropical_obj_map; TR_TENSOR_TROPICAL_OBJ_BOUNDED_OBJ] THEN
  REWRITE_TAC[tr_tensor_tropical_obj_bounded; TR_TENSOR_TROPICAL_RAW_BOUNDED_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Allowed objects.                                                          *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_MODE_INDUCT,TR_TENSOR_TROPICAL_MODE_RECURSION =
  define_type
   "tr_tensor_tropical_mode = tr_tensor_tropical_mode_strict
                            | tr_tensor_tropical_mode_mod";;

let tr_tensor_tropical_obj_allowed = new_definition
 `tr_tensor_tropical_obj_allowed (x:(S)layout#(idx->complex)) m <=>
    (m = tr_tensor_tropical_mode_mod
     ==> !i. i IN tr_tensor_layout_fmt (FST x)
             ==> SND x i = Cx(&0) \/ SND x i = Cx(&1))`;;

let TR_TENSOR_TROPICAL_RAW_ALLOWED_ISO = prove
 (`!r s:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_iso r s
        ==> ((!i. i IN tr_tensor_layout_fmt (FST r)
                  ==> SND r i = Cx(&0) \/ SND r i = Cx(&1)) <=>
             (!i. i IN tr_tensor_layout_fmt (FST s)
                  ==> SND s i = Cx(&0) \/ SND s i = Cx(&1)))`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM]);;

let TR_TENSOR_TROPICAL_RAW_ALLOWED_PI = prove
 (`!(J:B->bool) (R:B->(S)layout#(idx->complex)).
        FINITE J /\
        (!i. i IN J
             ==> !x. x IN tr_tensor_layout_fmt (FST (R i))
                     ==> SND (R i) x = Cx(&0) \/ SND (R i) x = Cx(&1))
        ==> !x. x IN tr_tensor_layout_fmt (FST (tr_tensor_tropical_raw_pi J R))
                ==> SND (tr_tensor_tropical_raw_pi J R) x = Cx(&0) \/
                    SND (tr_tensor_tropical_raw_pi J R) x = Cx(&1)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_PRICE; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_FMT;
    COMPLEX_RING_PRODUCT; TR_BASIC_IXAPP_IN_IXPI; CPRODUCT_EQ_0; CPRODUCT_EQ_1]);;

let TR_TENSOR_TROPICAL_OBJ_ALLOWED_OBJ = prove
 (`!(r:(S)layout#(idx->complex)) m.
        tr_tensor_tropical_obj_allowed (tr_tensor_tropical_raw_obj r) m <=>
        (m = tr_tensor_tropical_mode_mod
         ==> !i. i IN tr_tensor_layout_fmt (FST r)
                 ==> SND r i = Cx(&0) \/ SND r i = Cx(&1))`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_allowed; TR_TENSOR_TROPICAL_RAW_ALLOWED_ISO;
    TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT = prove
 (`!x:(S)layout#(idx->complex).
        tr_tensor_tropical_obj_allowed x tr_tensor_tropical_mode_strict`,
  REWRITE_TAC[tr_tensor_tropical_obj_allowed;
              distinctness "tr_tensor_tropical_mode"]);;

let TR_TENSOR_TROPICAL_OBJ_ALLOWED_ONE = prove
 (`!m. tr_tensor_tropical_obj_allowed
         (tr_tensor_tropical_obj_one:(S)layout#(idx->complex)) m`,
  REWRITE_TAC[tr_tensor_tropical_obj_one; TR_TENSOR_TROPICAL_OBJ_ALLOWED_OBJ;
              TR_TENSOR_TROPICAL_RAW_PRICE; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT;
              COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_TROPICAL_OBJ_ALLOWED_MUL = prove
 (`!(x:(S)layout#(idx->complex)) y m.
        tr_tensor_tropical_obj_allowed x m /\ tr_tensor_tropical_obj_allowed y m
        ==> tr_tensor_tropical_obj_allowed (tr_tensor_tropical_obj_mul x y) m`,
  REWRITE_TAC[tr_tensor_tropical_obj_mul; TR_TENSOR_TROPICAL_OBJ_ALLOWED_OBJ] THEN
  REWRITE_TAC[tr_tensor_tropical_obj_allowed; TR_TENSOR_TROPICAL_RAW_PRICE;
              TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD;
              COMPLEX_RING_CLAUSES] THEN
  ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_LID]);;

let TR_TENSOR_TROPICAL_OBJ_ALLOWED_POW = prove
 (`!(x:(S)layout#(idx->complex)) m n.
        tr_tensor_tropical_obj_allowed x m
        ==> tr_tensor_tropical_obj_allowed (tr_tensor_tropical_obj_pow x n) m`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_pow; TR_TENSOR_TROPICAL_OBJ_ALLOWED_OBJ;
    tr_tensor_tropical_raw_power; tr_tensor_tropical_obj_allowed; TR_TENSOR_TROPICAL_RAW_ALLOWED_PI;
    FINITE_NUMSEG_LT]);;

let TR_TENSOR_TROPICAL_OBJ_ALLOWED_PROD = prove
 (`!(J:B->bool) (a:B->(S)layout#(idx->complex)) m.
        FINITE J /\ (!i. i IN J ==> tr_tensor_tropical_obj_allowed (a i) m)
        ==> tr_tensor_tropical_obj_allowed (tr_tensor_tropical_obj_product J a) m`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_product; TR_TENSOR_TROPICAL_OBJ_ALLOWED_OBJ;
    tr_tensor_tropical_obj_allowed; TR_TENSOR_TROPICAL_RAW_ALLOWED_PI]);;

let TR_TENSOR_TROPICAL_OBJ_ALLOWED_MAP = prove
 (`!(f:S->S') (x:(S)layout#(idx->complex)) m.
        tr_tensor_tropical_obj_allowed x m
        ==> tr_tensor_tropical_obj_allowed (tr_tensor_tropical_obj_map f x) m`,
  REWRITE_TAC[tr_tensor_tropical_obj_map; TR_TENSOR_TROPICAL_OBJ_ALLOWED_OBJ] THEN
  REWRITE_TAC[tr_tensor_tropical_obj_allowed; TR_TENSOR_TROPICAL_RAW_MAP_FMT]);;

(* ------------------------------------------------------------------------- *)
(* Wires and stars.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_raw_edge = new_definition
 `tr_tensor_tropical_raw_edge (a:S) (b:S) (X:idx->bool) =
    (tr_tensor_layout_wire a b X, tr_tensor_wire complex_ring)`;;

let tr_tensor_tropical_raw_star = new_definition
 `tr_tensor_tropical_raw_star (J:S->bool) (a:S) (X:idx->bool) =
    tr_tensor_tropical_raw_pi J (\b. tr_tensor_tropical_raw_edge a b X)`;;

let TR_TENSOR_TROPICAL_RAW_EDGE_PRICE = prove
 (`!(a:S) b X.
        tr_tensor_tropical_raw_edge a b X =
        tr_schanuel_tensor_price_raw_edge complex_ring a b X`,
  REWRITE_TAC[tr_tensor_tropical_raw_edge; tr_schanuel_tensor_price_raw_edge]);;

let TR_TENSOR_TROPICAL_RAW_EDGE_RAW = prove
 (`!(a:S) b X.
        FINITE X /\ ~(X = {})
        ==> tr_tensor_tropical_raw (tr_tensor_tropical_raw_edge a b X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x0:idx` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[tr_tensor_tropical_raw; tr_tensor_tropical_raw_edge] THEN
  EXISTS_TAC `ixpair x0 x0` THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_WIRE_APPLY;
              COMPLEX_RING_CLAUSES; CX_INJ]);;

let TR_TENSOR_TROPICAL_RAW_EDGE_ALLOWED = prove
 (`!(a:S) b X m.
        tr_tensor_tropical_obj_allowed
          (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b X)) m`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_OBJ_ALLOWED_OBJ; tr_tensor_tropical_raw_edge;
              TR_TENSOR_WIRE_APPLY; COMPLEX_RING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let TR_TENSOR_TROPICAL_RAW_MAP_EDGE = prove
 (`!(f:S->S') a b X.
        FINITE X
        ==> tr_tensor_tropical_raw_map f (tr_tensor_tropical_raw_edge a b X) =
            tr_tensor_tropical_raw_edge (f a) (f b) X`,
  SIMP_TAC[TR_TENSOR_TROPICAL_RAW_MAP_PRICE; TR_TENSOR_TROPICAL_RAW_EDGE_PRICE;
           TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_EDGE]);;

let TR_TENSOR_TROPICAL_RAW_EDGE_EQUIV = prove
 (`!(a:S) b X Y e.
        FINITE X /\ FINITE Y /\ BIJ e X Y
        ==> tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b X) =
            tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b Y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_EQ; TR_TENSOR_TROPICAL_RAW_ISO_PRICE] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  REWRITE_TAC[INJ; SURJ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:idx->idx`; `X:idx->bool`; `Y:idx->bool`]
    BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':idx->idx` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC
   [`\p. ixpair ((e:idx->idx) (ixfst p)) (e (ixsnd p))`;
    `\p. ixpair ((e':idx->idx) (ixfst p)) (e' (ixsnd p))`] THEN
  ASM_SIMP_TAC[tr_tensor_tropical_raw_edge; TR_TENSOR_LAYOUT_REL_WIRE;
               TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_TENSOR_WIRE_APPLY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_local; tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
                TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD];
    ASM_SMT_TAC[tr_tensor_layout_local; tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
                TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_TROPICAL_RAW_ISO_EDGE_POW = prove
 (`!(a:S) b X n.
        FINITE X
        ==> tr_tensor_tropical_raw_iso
              (tr_tensor_tropical_raw_power (tr_tensor_tropical_raw_edge a b X) n)
              (tr_tensor_tropical_raw_edge a b (ixpow X n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; tr_tensor_tropical_raw_power;
    tr_tensor_tropical_raw_pi; tr_tensor_tropical_raw_edge] THEN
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
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; TR_BASIC_IXPROD_FST_SND; FINITE_NUMSEG_LT];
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

let TR_TENSOR_TROPICAL_RAW_EDGE_POW = prove
 (`!(a:S) b X n.
        FINITE X
        ==> tr_tensor_tropical_obj_pow
              (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b X)) n =
            tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b (ixpow X n))`,
  SIMP_TAC[GSYM TR_TENSOR_TROPICAL_RAW_POWER_OBJ; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
           TR_TENSOR_TROPICAL_RAW_ISO_EDGE_POW]);;

let TR_TENSOR_TROPICAL_RAW_STAR_OBJ = prove
 (`!(J:S->bool) a X.
        FINITE J
        ==> tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_star J a X) =
            tr_tensor_tropical_obj_product J
              (\b. tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b X))`,
  SIMP_TAC[tr_tensor_tropical_raw_star; TR_TENSOR_TROPICAL_RAW_PI_OBJ]);;

let TR_TENSOR_TROPICAL_RAW_STAR_ALLOWED = prove
 (`!(J:S->bool) a X m.
        FINITE J /\ FINITE X /\ ~(X = {})
        ==> tr_tensor_tropical_obj_allowed
              (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_star J a X)) m`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_STAR_OBJ; TR_TENSOR_TROPICAL_OBJ_ALLOWED_PROD;
    TR_TENSOR_TROPICAL_RAW_EDGE_ALLOWED]);;

let TR_TENSOR_TROPICAL_IXPI_TRANSPOSE = prove
 (`!(J:B->bool) (N:C->bool) (A:C->B->idx->bool) p.
        FINITE J /\ FINITE N /\ p IN ixpi N (\j. ixpi J (A j))
        ==> ixfun N (\j. ixfun J (\i. ixapp N (ixapp J
              (ixfun J (\i. ixfun N (\j. ixapp J (ixapp N p j) i))) i) j)) = p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j i. j IN N /\ i IN J
                      ==> ixapp J (ixapp N p j) i IN (A:C->B->idx->bool) j i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]; ALL_TAC] THEN
  MATCH_MP_TAC (INST_TYPE [`:C`,`:B`] TR_BASIC_IXPI_EXT) THEN
  MAP_EVERY EXISTS_TAC [`N:C->bool`; `\j:C. ixpi (J:B->bool) ((A:C->B->idx->bool) j)`;
                        `\j:C. ixpi (J:B->bool) ((A:C->B->idx->bool) j)`] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN] THEN
  X_GEN_TAC `j:C` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_BASIC_IXPI_EXT THEN
  MAP_EVERY EXISTS_TAC [`J:B->bool`; `(A:C->B->idx->bool) j`;
                        `(A:C->B->idx->bool) j`] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_TROPICAL_RAW_ISO_POWER_PI = prove
 (`!(J:B->bool) (R:B->(S)layout#(idx->complex)) n.
        FINITE J
        ==> tr_tensor_tropical_raw_iso
              (tr_tensor_tropical_raw_power (tr_tensor_tropical_raw_pi J R) n)
              (tr_tensor_tropical_raw_pi J
                 (\b. tr_tensor_tropical_raw_power (R b) n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_ISO_PRICE; tr_tensor_tropical_raw_power;
    tr_tensor_tropical_raw_pi] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  MAP_EVERY EXISTS_TAC
   [`\p. ixfun (J:B->bool) (\b. ixfun {i:num | i < n}
           (\i. ixapp J (ixapp {i:num | i < n} p i) b))`;
    `\q. ixfun {i:num | i < n} (\i. ixfun (J:B->bool)
           (\b. ixapp {i:num | i < n} (ixapp J q b) i))`] THEN
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI; FINITE_NUMSEG_LT;
    TR_TENSOR_TPI_APPLY; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_IN];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_IN];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_IXPI_TRANSPOSE THEN
    EXISTS_TAC `\i:num b:B. tr_tensor_layout_fmt
                              (FST ((R:B->(S)layout#(idx->complex)) b))` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_IXPI_TRANSPOSE THEN
    EXISTS_TAC `\b:B i:num. tr_tensor_layout_fmt
                              (FST ((R:B->(S)layout#(idx->complex)) b))` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES]]);;

let TR_TENSOR_TROPICAL_RAW_STAR_POW = prove
 (`!(J:S->bool) a X n.
        FINITE J /\ FINITE X
        ==> tr_tensor_tropical_obj_pow
              (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_star J a X)) n =
            tr_tensor_tropical_raw_obj
              (tr_tensor_tropical_raw_star J a (ixpow X n))`,
  REWRITE_TAC[GSYM TR_TENSOR_TROPICAL_RAW_POWER_OBJ; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
              tr_tensor_tropical_raw_star] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_ISO_TRANS; TR_TENSOR_TROPICAL_RAW_ISO_POWER_PI;
              TR_TENSOR_TROPICAL_RAW_ISO_PI; TR_TENSOR_TROPICAL_RAW_ISO_EDGE_POW]);;

(* ------------------------------------------------------------------------- *)
(* One bounded restriction.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_realizes = new_definition
 `tr_tensor_tropical_realizes (r:(S)layout#(idx->complex)) (L:(S)layout) k
                              (TT:idx->complex) <=>
    ?Fk. tr_tensor_layout_pure complex_ring (tr_tensor_layout_prod (FST r) L) Fk /\
        (!p. p IN tr_tensor_layout_fmt (tr_tensor_layout_prod (FST r) L)
             ==> norm(Fk p) <= tr_tensor_tropical_b k) /\
        !x. x IN tr_tensor_layout_fmt L
            ==> TT x = vsum (tr_tensor_layout_fmt (FST r))
                         (\i. SND r i * Fk (ixpair i x))`;;

let TR_TENSOR_TROPICAL_NORM_TOTAL_LE = prove
 (`!(J:B->bool) (f:B->complex) a k.
        FINITE J /\ CARD J <= 2 EXP k /\ &0 <= a /\
        (!j. j IN J ==> norm(f j) <= a)
        ==> norm(vsum J f) <= tr_tensor_tropical_b k * a`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum (J:B->bool) (\j. a)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SUM_CONST; tr_tensor_tropical_b] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_OF_NUM_POW]]);;

let TR_TENSOR_TROPICAL_REALIZES_CONGR = prove
 (`!(r:(S)layout#(idx->complex)) L k TT TT'.
        tr_tensor_tropical_realizes r L k TT /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x)
        ==> tr_tensor_tropical_realizes r L k TT'`,
  ASM_SMT_TAC[tr_tensor_tropical_realizes]);;

let TR_TENSOR_TROPICAL_REALIZES_MONO = prove
 (`!(r:(S)layout#(idx->complex)) L k l TT.
        tr_tensor_tropical_realizes r L k TT /\ k <= l
        ==> tr_tensor_tropical_realizes r L l TT`,
  ASM_SMT_TAC[tr_tensor_tropical_realizes; TR_TENSOR_TROPICAL_B_MONO]);;

let TR_TENSOR_TROPICAL_REALIZES_MAP = prove
 (`!(r:(S)layout#(idx->complex)) L k TT (f:S->S').
        tr_tensor_tropical_realizes r L k TT
        ==> tr_tensor_tropical_realizes (tr_tensor_tropical_raw_map f r)
              (tr_tensor_layout_map L f) k TT`,
  REWRITE_TAC[tr_tensor_tropical_realizes; tr_tensor_tropical_raw_map;
    GSYM TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_REL_MAP] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_MAP]);;

let TR_TENSOR_TROPICAL_REALIZES_PULL = prove
 (`!(r:(S)layout#(idx->complex)) L M k TT f.
        tr_tensor_tropical_realizes r L k TT /\ tr_tensor_layout_local M L f
        ==> tr_tensor_tropical_realizes r M k (\y. TT (f y))`,
  REWRITE_TAC[tr_tensor_tropical_realizes] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Fk:idx->complex` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  SUBGOAL_THEN
   `tr_tensor_layout_local
      (tr_tensor_layout_prod (FST (r:(S)layout#(idx->complex))) M)
      (tr_tensor_layout_prod (FST r) L)
      (\p. ixpair (ixfst p) ((f:idx->idx) (ixsnd p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN EXISTS_TAC `M:(S)layout` THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND];
    ALL_TAC] THEN
  EXISTS_TAC `\p. (Fk:idx->complex) (ixpair (ixfst p) ((f:idx->idx) (ixsnd p)))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_PULL];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN];
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_LOCAL_IN]]);;

let TR_TENSOR_TROPICAL_REALIZES_SOURCE = prove
 (`!(r:(S)layout#(idx->complex)) s L k TT.
        tr_tensor_tropical_realizes r L k TT /\
        tr_tensor_tropical_raw_obj r = tr_tensor_tropical_raw_obj s
        ==> tr_tensor_tropical_realizes s L k TT`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_EQ; TR_TENSOR_TROPICAL_RAW_ISO_PRICE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (MP_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_realizes] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fk:idx->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `tr_tensor_layout_local
      (tr_tensor_layout_prod (FST (s:(S)layout#(idx->complex))) L)
      (tr_tensor_layout_prod (FST (r:(S)layout#(idx->complex))) L)
      (\q. ixpair ((e':idx->idx) (ixfst q)) (ixsnd q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
    EXISTS_TAC `FST (s:(S)layout#(idx->complex))` THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST];
    ALL_TAC] THEN
  EXISTS_TAC `\q. (Fk:idx->complex) (ixpair ((e':idx->idx) (ixfst q)) (ixsnd q))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_PULL];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR] THEN
    MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC [`e:idx->idx`; `e':idx->idx`] THEN ASM_SIMP_TAC[]]);;

let TR_TENSOR_TROPICAL_REALIZES_LOCAL_MUL = prove
 (`!(r:(S)layout#(idx->complex)) L k f g.
        tr_tensor_layout_local L (FST r) f /\
        tr_tensor_layout_pure complex_ring L g /\
        (!x. x IN tr_tensor_layout_fmt L ==> norm(g x) <= tr_tensor_tropical_b k)
        ==> tr_tensor_tropical_realizes r L k (\x. SND r (f x) * g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_realizes] THEN
  EXISTS_TAC
   `\p. ring_mul complex_ring ((g:idx->complex) (ixsnd p))
          (if ixfst p = (f:idx->idx) (ixsnd p) then ring_1 complex_ring
           else ring_0 complex_ring)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_PULL; TR_TENSOR_LAYOUT_LOCAL_SND];
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_COMP;
        TR_TENSOR_LAYOUT_LOCAL_SND]];
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR; COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID; COMPLEX_MUL_RZERO;
                COMPLEX_NORM_CX; TR_TENSOR_TROPICAL_B_NN];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN
    MP_TAC(ISPECL [`complex_ring`;
                   `tr_tensor_layout_fmt (FST (r:(S)layout#(idx->complex)))`;
                   `SND (r:(S)layout#(idx->complex))`; `(g:idx->complex) x`;
                   `(f:idx->idx) x`] TR_TENSOR_LAYOUT_SUM_DELTA_LEMMA) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[COMPLEX_RING_CLAUSES; TR_TENSOR_LAYOUT_LOCAL_IN]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_RING_SUM; TR_TENSOR_LAYOUT_FINITE; COMPLEX_RING_CLAUSES]]);;

let TR_TENSOR_TROPICAL_REALIZES_REFL = prove
 (`!(r:(S)layout#(idx->complex)) k.
        tr_tensor_tropical_realizes r (FST r) k (SND r)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_REALIZES_CONGR; TR_TENSOR_TROPICAL_REALIZES_LOCAL_MUL;
    TR_TENSOR_LAYOUT_LOCAL_ID; COMPLEX_NORM_CX; TR_TENSOR_TROPICAL_ONE_LE_B;
    TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID]);;

let TR_TENSOR_TROPICAL_REALIZES_FACTOR = prove
 (`!(r:(S)layout#(idx->complex)) s k l.
        tr_tensor_tropical_raw_bounded r k /\
        tr_tensor_tropical_raw_bounded (tr_tensor_tropical_raw_prod r s) l
        ==> tr_tensor_tropical_realizes (tr_tensor_tropical_raw_prod r s) (FST r)
              (k + l) (SND r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `y0:idx` STRIP_ASSUME_TAC o
    MATCH_MP TR_TENSOR_TROPICAL_RAW_LOWER_FACTOR) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_REALIZES_CONGR THEN
  EXISTS_TAC `\x. SND (tr_tensor_tropical_raw_prod (r:(S)layout#(idx->complex)) s)
                      (ixpair x y0) * inv(SND s y0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_REALIZES_LOCAL_MUL THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[tr_tensor_tropical_raw_prod; TR_TENSOR_LAYOUT_LOCAL_PROD;
        TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_LOCAL_CONST];
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES];
      ASM_SMT_TAC[COMPLEX_NORM_INV; REAL_INV_INV; REAL_LE_INV2; REAL_LT_INV_EQ;
                  TR_TENSOR_TROPICAL_B_POS]];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_PRICE; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT;
      COMPLEX_RING_CLAUSES; COMPLEX_MUL_ASSOC; COMPLEX_NORM_NZ; COMPLEX_MUL_RINV;
        COMPLEX_MUL_RID; REAL_LT_INV_EQ; TR_TENSOR_TROPICAL_B_POS]]);;

let TR_TENSOR_TROPICAL_REALIZES_OF_DVD = prove
 (`!(r:(S)layout#(idx->complex)) s k l.
        tr_tensor_tropical_raw r /\ tr_tensor_tropical_raw s /\
        tr_tensor_tropical_raw_bounded r k /\ tr_tensor_tropical_raw_bounded s l /\
        (?z. z IN tr_tensor_tropical_obj /\
             tr_tensor_tropical_raw_obj s =
             tr_tensor_tropical_obj_mul (tr_tensor_tropical_raw_obj r) z)
        ==> tr_tensor_tropical_realizes s (FST r) (k + l) (SND r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `z:(S)layout#(idx->complex)` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_raw_iso
      (tr_tensor_tropical_raw_prod (r:(S)layout#(idx->complex)) z) s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_EQ; TR_TENSOR_TROPICAL_RAW_PROD_OBJ;
                TR_TENSOR_TROPICAL_OBJ_REP];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_REALIZES_SOURCE; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
              TR_TENSOR_TROPICAL_REALIZES_FACTOR; TR_TENSOR_TROPICAL_RAW_BOUNDED_ISO]);;

let TR_TENSOR_TROPICAL_RAW_PROD_FST_SND = prove
 (`!r s:(S)layout#(idx->complex).
        FST (tr_tensor_tropical_raw_prod r s) =
        tr_tensor_layout_prod (FST r) (FST s) /\
        SND (tr_tensor_tropical_raw_prod r s) =
        tr_tensor_tmul complex_ring (SND r) (SND s)`,
  REWRITE_TAC[tr_tensor_tropical_raw_prod]);;

let TR_TENSOR_TROPICAL_VSUM_IXPROD = prove
 (`!X Y (H:idx->complex).
        FINITE X /\ FINITE Y
        ==> vsum (ixprod X Y) H = vsum X (\x. vsum Y (\y. H (ixpair x y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `X:idx->bool`; `Y:idx->bool`; `H:idx->complex`]
    TR_TENSOR_LAYOUT_RING_SUM_IXPROD) THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_SUM;
               TR_BASIC_FINITE_IXPROD]);;

let TR_TENSOR_TROPICAL_REALIZES_PROD = prove
 (`!(r:(S)layout#(idx->complex)) s L M k l TT U.
        tr_tensor_tropical_realizes r L k TT /\ tr_tensor_tropical_realizes s M l U
        ==> tr_tensor_tropical_realizes (tr_tensor_tropical_raw_prod r s)
              (tr_tensor_layout_prod L M) (k + l) (tr_tensor_tmul complex_ring TT U)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_realizes] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `F1:idx->complex` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `G1:idx->complex` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_PROD_FST_SND] THEN
  EXISTS_TAC
   `\q. ring_mul complex_ring
          ((F1:idx->complex) (ixpair (ixfst (ixfst q)) (ixfst (ixsnd q))))
          ((G1:idx->complex) (ixpair (ixsnd (ixfst q)) (ixsnd (ixsnd q))))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THENL
   [EXISTS_TAC `tr_tensor_layout_prod (FST (r:(S)layout#(idx->complex))) L`;
    EXISTS_TAC `tr_tensor_layout_prod (FST (s:(S)layout#(idx->complex))) M`] THEN
  ASM_REWRITE_TAC[] THEN TR_TENSOR_LAYOUT_LOCAL_TAC;
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL; TR_TENSOR_TROPICAL_B_ADD; REAL_LE_MUL2; NORM_POS_LE;
      TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPROD_FST_SND];
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; COMPLEX_RING_CLAUSES; TR_TENSOR_TROPICAL_VSUM_IXPROD;
    TR_TENSOR_LAYOUT_FINITE; TR_BASIC_IXPAIR; GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; TR_TENSOR_LAYOUT_FINITE] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  CONV_TAC COMPLEX_RING]);;

let TR_TENSOR_TROPICAL_REALIZES_CHANGE_TARGET = prove
 (`!(r:(S)layout#(idx->complex)) s t k.
        tr_tensor_tropical_realizes r (FST s) k (SND s) /\
        tr_tensor_tropical_raw_obj s = tr_tensor_tropical_raw_obj t
        ==> tr_tensor_tropical_realizes r (FST t) k (SND t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_EQ; TR_TENSOR_TROPICAL_RAW_ISO_PRICE] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM; TR_TENSOR_TROPICAL_REALIZES_CONGR;
    TR_TENSOR_TROPICAL_REALIZES_PULL]);;

let TR_TENSOR_TROPICAL_REALIZES_POWER = prove
 (`!(r:(S)layout#(idx->complex)) s k n.
        tr_tensor_tropical_realizes r (FST s) k (SND s)
        ==> tr_tensor_tropical_realizes (tr_tensor_tropical_raw_power r n)
              (FST (tr_tensor_tropical_raw_power s n)) (k * n)
              (SND (tr_tensor_tropical_raw_power s n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_REALIZES_SOURCE; TR_TENSOR_TROPICAL_REALIZES_REFL;
                TR_TENSOR_TROPICAL_RAW_OBJ_EQ; tr_tensor_tropical_raw_power; NUMSEG_CLAUSES_LT;
                TR_TENSOR_TROPICAL_RAW_ISO_PI_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_SUC] THEN
  SUBGOAL_THEN
   `!t:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_obj
          (tr_tensor_tropical_raw_prod t (tr_tensor_tropical_raw_power t n)) =
        tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_power t (SUC n))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_EQ; tr_tensor_tropical_raw_power; NUMSEG_CLAUSES_LT;
                TR_TENSOR_TROPICAL_RAW_ISO_PI_INSERT; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_REALIZES_SOURCE THEN
  EXISTS_TAC `tr_tensor_tropical_raw_prod (r:(S)layout#(idx->complex))
                (tr_tensor_tropical_raw_power r n)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_REALIZES_CHANGE_TARGET THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_PROD_FST_SND; TR_TENSOR_TROPICAL_REALIZES_PROD]);;

let TR_TENSOR_TROPICAL_REALIZES_EXISTS_OF_RES = prove
 (`!(r:(S)layout#(idx->complex)) L TT.
        tr_tensor_layout_res complex_ring (FST r) (SND r) L TT
        ==> ?k. tr_tensor_tropical_realizes r L k TT`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_LAYOUT_RES_COMPLEX] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fk:idx->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`tr_tensor_layout_fmt
       (tr_tensor_layout_prod (FST (r:(S)layout#(idx->complex))) L)`;
    `\p. norm((Fk:idx->complex) p)`] TR_TENSOR_TROPICAL_EXISTS_FORALL_LE_B) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; tr_tensor_tropical_realizes]);;

let TR_TENSOR_TROPICAL_REALIZES_POST = prove
 (`!(r:(S)layout#(idx->complex)) L M k l d TT G.
        tr_tensor_tropical_realizes r L k TT /\
        tr_tensor_layout_pure complex_ring (tr_tensor_layout_prod L M) G /\
        (!p. p IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
             ==> norm(G p) <= tr_tensor_tropical_b l) /\
        CARD (tr_tensor_layout_fmt L) <= 2 EXP d
        ==> tr_tensor_tropical_realizes r M (d + k + l)
              (\y. vsum (tr_tensor_layout_fmt L) (\x. TT x * G (ixpair x y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_realizes] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Fk:idx->complex` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\q. vsum (tr_tensor_layout_fmt (L:(S)layout))
          (\x. (Fk:idx->complex) (ixpair (ixfst q) x) *
               (G:idx->complex) (ixpair x (ixsnd q)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
  EXISTS_TAC
   `\q. ring_sum complex_ring (tr_tensor_layout_fmt (L:(S)layout))
          (\x. (\w. ring_mul complex_ring
                      ((Fk:idx->complex) (ixpair (ixfst (ixfst w)) (ixsnd w)))
                      ((G:idx->complex) (ixpair (ixsnd w) (ixsnd (ixfst w)))))
               (ixpair q x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONTRACT THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THENL
     [EXISTS_TAC `tr_tensor_layout_prod (FST (r:(S)layout#(idx->complex))) L`;
      EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) M`] THEN
    ASM_REWRITE_TAC[] THEN TR_TENSOR_LAYOUT_LOCAL_TAC;
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; COMPLEX_RING_SUM; TR_TENSOR_LAYOUT_FINITE; COMPLEX_RING_CLAUSES]];
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_TENSOR_TROPICAL_B_ADD; TR_TENSOR_TROPICAL_NORM_TOTAL_LE;
    TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_TROPICAL_B_NN; COMPLEX_NORM_MUL; REAL_LE_MUL2;
    NORM_POS_LE; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  TRANS_TAC EQ_TRANS
   `vsum (tr_tensor_layout_fmt (L:(S)layout))
      (\x. vsum (tr_tensor_layout_fmt (FST (r:(S)layout#(idx->complex))))
             (\i. SND r i * (Fk:idx->complex) (ixpair i x)) *
           (G:idx->complex) (ixpair x y))` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[VSUM_EQ]; ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; TR_TENSOR_LAYOUT_FINITE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; TR_TENSOR_LAYOUT_FINITE] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  CONV_TAC COMPLEX_RING]);;

let TR_TENSOR_TROPICAL_REL_WIRE_ALT = prove
 (`!(s:S) t X u p q.
        FINITE X /\ p IN ixprod X X /\ q IN ixprod X X
        ==> (tr_tensor_layout_rel (tr_tensor_layout_wire s t X) u p q <=>
             (u = s ==> ixfst p = ixfst q) /\ (u = t ==> ixsnd p = ixsnd q))`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IXPAIR]);;

let TR_TENSOR_TROPICAL_RAW_STAR_FMT = prove
 (`!(J:S->bool) a X.
        FINITE J /\ FINITE X
        ==> tr_tensor_layout_fmt (FST (tr_tensor_tropical_raw_star J a X)) =
            ixpi J (\b. ixprod X X) /\
            (!s l l'. tr_tensor_layout_rel (FST (tr_tensor_tropical_raw_star J a X))
                        s l l'
                      ==> !b. b IN J
                              ==> (s = a ==> ixfst (ixapp J l b) =
                                             ixfst (ixapp J l' b)) /\
                                  (s = b ==> ixsnd (ixapp J l b) =
                                             ixsnd (ixapp J l' b))) /\
            (!l. SND (tr_tensor_tropical_raw_star J a X) l =
                 cproduct J (\b. if ixfst (ixapp J l b) = ixsnd (ixapp J l b)
                                 then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_tropical_raw_star; tr_tensor_tropical_raw_pi; tr_tensor_tropical_raw_edge;
    TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_WIRE; TR_TENSOR_TPI_APPLY; COMPLEX_RING_PRODUCT;
    TR_TENSOR_WIRE_APPLY; COMPLEX_RING_CLAUSES] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_REL_WIRE_ALT; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST]);;

let TR_TENSOR_TROPICAL_CPRODUCT_COORD = prove
 (`!(L:(S)layout) J x y.
        FINITE J /\ tr_tensor_layout_supp L SUBSET J /\
        x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
        ==> cproduct J (\b. if tr_tensor_layout_coord L b x =
                               tr_tensor_layout_coord L b y
                            then Cx(&1) else Cx(&0)) =
            (if x = y then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `J:S->bool`;
                 `\b:S. tr_tensor_layout_coord L b (x:idx) =
                        tr_tensor_layout_coord L b y`]
    TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE) THEN
  ASM_SIMP_TAC[COMPLEX_RING_PRODUCT; COMPLEX_RING_CLAUSES] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_COORD_EQ_IFF; TR_TENSOR_LAYOUT_SEPARATE;
              TR_TENSOR_LAYOUT_REL_OF_NOT_MEM]);;

let TR_TENSOR_TROPICAL_STAR_SUM = prove
 (`!(J:S->bool) a X (c:idx->complex) (h:idx->complex).
        FINITE J /\ a IN J /\ FINITE X
        ==> vsum (ixpi J (\b. ixprod X X))
              (\l. cproduct J (\b. if ixfst (ixapp J l b) = ixsnd (ixapp J l b)
                                   then Cx(&1) else Cx(&0)) *
                   ((if !b. b IN J ==> ixfst (ixapp J l b) = ixfst (ixapp J l a)
                     then c (ixfst (ixapp J l a)) else Cx(&0)) * h l)) =
            vsum X (\i. c i * h (ixfun J (\b. ixpair i i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN X
        ==> ixfun (J:S->bool) (\b. ixpair i i) IN ixpi J (\b. ixprod X X) /\
            !b. b IN J ==> ixapp J (ixfun J (\b. ixpair i i)) b = ixpair i i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum (IMAGE (\i. ixfun (J:S->bool) (\b. ixpair i i)) X)
      (\l. cproduct J (\b. if ixfst (ixapp J l b) = ixsnd (ixapp J l b)
                           then Cx(&1) else Cx(&0)) *
           ((if !b. b IN J ==> ixfst (ixapp J l b) = ixfst (ixapp J l a)
             then (c:idx->complex) (ixfst (ixapp J l a)) else Cx(&0)) *
            (h:idx->complex) l))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    X_GEN_TAC `l:idx` THEN STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    ASM_CASES_TAC `!b. b IN J ==> ixfst (ixapp (J:S->bool) l b) = ixsnd (ixapp J l b)` THENL
     [ALL_TAC;
      MATCH_MP_TAC(COMPLEX_RING `a = Cx(&0) ==> a * b = Cx(&0)`) THEN
      ASM_SMT_TAC[CPRODUCT_EQ_0]] THEN
    ASM_CASES_TAC `!b. b IN J ==> ixfst (ixapp (J:S->bool) l b) = ixfst (ixapp J l a)` THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]] THEN
    SUBGOAL_THEN `ixfst (ixapp (J:S->bool) l a) IN X` ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; TR_BASIC_IXPROD_FST_SND]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `ixfst (ixapp (J:S->bool) l a)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (INST_TYPE [`:S`,`:B`] TR_BASIC_IXPI_EXT) THEN
    MAP_EVERY EXISTS_TAC [`J:S->bool`; `\b:S. ixprod X X`; `\b:S. ixprod X X`] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  ASM_SMT_TAC[VSUM_IMAGE; TR_BASIC_IXPAIR; VSUM_EQ; o_THM; CPRODUCT_EQ_1; COMPLEX_MUL_LID]);;

let TR_TENSOR_TROPICAL_GATE_EQ = prove
 (`!(L:(S)layout) R b (f:idx->idx->idx) i u u' x x'.
        tr_tensor_layout_local R L (f i) /\ tr_tensor_layout_rel R b u u' /\
        tr_tensor_layout_rel L b x x'
        ==> (if tr_tensor_layout_coord L b (f i u) = tr_tensor_layout_coord L b x
             then Cx(&1) else Cx(&0)) =
            (if tr_tensor_layout_coord L b (f i u') = tr_tensor_layout_coord L b x'
             then Cx(&1) else Cx(&0))`,
  ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_AT_COORD; tr_tensor_layout_local]);;

let TR_TENSOR_TROPICAL_CPRODUCT_BOOLE = prove
 (`!(J:B->bool) P.
        FINITE J
        ==> cproduct J (\i. if P i then Cx(&1) else Cx(&0)) =
            if (!i. i IN J ==> P i) then Cx(&1) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `J:B->bool`; `P:B->bool`]
    TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE) THEN
  ASM_SIMP_TAC[COMPLEX_RING_PRODUCT; COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_TROPICAL_REALIZES_MUX = prove
 (`!(r:(S)layout#(idx->complex)) L (J:S->bool) a (Iz:idx->bool) f c k.
        FINITE J /\ a IN J /\ tr_tensor_layout_supp L SUBSET J /\
        FINITE Iz /\ ~(Iz = {}) /\
        (!i. i IN Iz ==> tr_tensor_layout_local (FST r) L (f i)) /\
        (!i. i IN Iz ==> norm(c i) <= tr_tensor_tropical_b k)
        ==> tr_tensor_tropical_realizes
              (tr_tensor_tropical_raw_prod r (tr_tensor_tropical_raw_star J a Iz))
              L k
              (\x. vsum Iz (\i. vsum (tr_tensor_layout_fmt (FST r))
                                  (\u. if f i u = x then SND r u * c i
                                       else Cx(&0))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "floc")
    (LABEL_TAC "cb"))))))) THEN
  MP_TAC(ISPECL [`J:S->bool`; `a:S`; `Iz:idx->bool`]
    TR_TENSOR_TROPICAL_RAW_STAR_FMT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`tr_tensor_tropical_raw_star (J:S->bool) a Iz`,
           `t:(S)layout#(idx->complex)`) THEN
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wrel")
    (LABEL_TAC "wval"))) THEN
  REWRITE_TAC[tr_tensor_tropical_realizes; TR_TENSOR_TROPICAL_RAW_PROD_FST_SND] THEN
  ABBREV_TAC
   `w = \l. if !b. b IN J ==> ixfst (ixapp (J:S->bool) l b) = ixfst (ixapp J l a)
            then (c:idx->complex) (ixfst (ixapp J l a)) else Cx(&0)` THEN
  ABBREV_TAC
   `gt = \b:S p. if tr_tensor_layout_coord (L:(S)layout) b
                     ((f:idx->idx->idx) (ixsnd (ixapp (J:S->bool) (ixsnd (ixfst p)) b))
                        (ixfst (ixfst p))) =
                   tr_tensor_layout_coord L b (ixsnd p)
                then Cx(&1) else Cx(&0)` THEN
  EXISTS_TAC `\p. (w:idx->complex) (ixsnd (ixfst p)) *
                  cproduct (J:S->bool) (\b. (gt:S->idx->complex) b p)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
  EXISTS_TAC `\p. ring_mul complex_ring ((w:idx->complex) (ixsnd (ixfst p)))
                    (ring_product complex_ring (J:S->bool)
                       (\b. (gt:S->idx->complex) b p))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[COMPLEX_RING_PRODUCT; COMPLEX_RING_CLAUSES]] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `a:S` THEN
  ASM_SMT_TAC[COMPLEX_RING_CLAUSES; tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD];
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:S` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `b:S` THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD] THEN
  REPEAT STRIP_TAC THEN
  USE_THEN "wrel" (MP_TAC o SPECL [`b:S`; `ixsnd (ixfst (x:idx))`;
                                    `ixsnd (ixfst (y:idx))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `b:S`)] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ixsnd (ixapp (J:S->bool) (ixsnd (ixfst (x:idx))) b) IN Iz`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ixapp (J:S->bool) (ixsnd (ixfst (x:idx))) b IN ixprod Iz Iz`
    MP_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; TR_TENSOR_LAYOUT_REL_IN];
      MESON_TAC[TR_BASIC_IXPROD_FST_SND]];
    ALL_TAC] THEN
  EXPAND_TAC "gt" THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_GATE_EQ]];
    X_GEN_TAC `p:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `ixfst (ixapp (J:S->bool) (ixsnd (ixfst p)) a) IN Iz`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ixapp (J:S->bool) (ixsnd (ixfst p)) a IN ixprod Iz Iz`
    MP_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; TR_TENSOR_LAYOUT_REL_PROD;
        TR_BASIC_IXPROD_FST_SND];
      MESON_TAC[TR_BASIC_IXPROD_FST_SND]];
    ALL_TAC] THEN
  EXPAND_TAC "gt" THEN EXPAND_TAC "w" THEN
  REWRITE_TAC[MATCH_MP TR_TENSOR_TROPICAL_CPRODUCT_BOOLE
    (ASSUME `FINITE (J:S->bool)`)] THEN
  ASM_SMT_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_NORM_CX; TR_TENSOR_TROPICAL_B_NN];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  SIMP_TAC[TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_TROPICAL_VSUM_IXPROD;
    TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_TMUL_APPLY; COMPLEX_RING_CLAUSES] THEN
  TRANS_TAC EQ_TRANS
   `vsum (tr_tensor_layout_fmt (FST (r:(S)layout#(idx->complex))))
      (\u. SND r u * vsum Iz (\i. (c:idx->complex) i *
             (if (f:idx->idx->idx) i u = x then Cx(&1) else Cx(&0))))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:idx` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  SIMP_TAC[GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL; TR_TENSOR_LAYOUT_FINITE] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `tr_tensor_layout_fmt (FST (t:(S)layout#(idx->complex)))`
    then REWRITE_TAC[th] else failwith "no") THEN
  EXPAND_TAC "w" THEN
  MP_TAC(ISPECL [`J:S->bool`; `a:S`; `Iz:idx->bool`; `c:idx->complex`;
                 `\y. cproduct (J:S->bool)
                        (\b. (gt:S->idx->complex) b (ixpair (ixpair u y) x))`]
    TR_TENSOR_TROPICAL_STAR_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  AP_TERM_TAC THEN EXPAND_TAC "gt" THEN
  TRANS_TAC EQ_TRANS
   `cproduct (J:S->bool)
      (\b. if tr_tensor_layout_coord L b ((f:idx->idx->idx) i u) =
              tr_tensor_layout_coord L b x
           then Cx(&1) else Cx(&0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_EQ; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR];
    MATCH_MP_TAC TR_TENSOR_TROPICAL_CPRODUCT_COORD THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN]]]);;

let TR_TENSOR_TROPICAL_REALIZES_FROM_STAR = prove
 (`!(r:(S)layout#(idx->complex)) (J:S->bool) a (Iz:idx->bool) k.
        FINITE J /\ a IN J /\ tr_tensor_layout_supp (FST r) SUBSET J /\
        FINITE Iz /\ ~(Iz = {}) /\
        CARD (tr_tensor_layout_fmt (FST r)) <= CARD Iz /\
        (!x. x IN tr_tensor_layout_fmt (FST r)
             ==> norm(SND r x) <= tr_tensor_tropical_b k)
        ==> tr_tensor_tropical_realizes (tr_tensor_tropical_raw_star J a Iz)
              (FST r) k (SND r)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `tr_tensor_layout_fmt (FST (r:(S)layout#(idx->complex))) = {}` THENL
   [REWRITE_TAC[tr_tensor_tropical_realizes] THEN
    ASM_SMT_TAC[COMPLEX_NORM_CX; TR_TENSOR_TROPICAL_B_NN;
      TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x0:idx` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPECL [`tr_tensor_layout_fmt (FST (r:(S)layout#(idx->complex)))`;
                 `Iz:idx->bool`] CARD_LE_INJ) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `g = \i. if ?x. x IN tr_tensor_layout_fmt (FST (r:(S)layout#(idx->complex))) /\
                   (e:idx->idx) x = i
            then @x. x IN tr_tensor_layout_fmt (FST r) /\ e x = i else x0` THEN
  SUBGOAL_THEN
   `(!i. (g:idx->idx) i IN tr_tensor_layout_fmt (FST (r:(S)layout#(idx->complex)))) /\
    (!x. x IN tr_tensor_layout_fmt (FST r) ==> g ((e:idx->idx) x) = x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = \i. if ?x. x IN tr_tensor_layout_fmt (FST (r:(S)layout#(idx->complex))) /\
                   (e:idx->idx) x = i
            then SND r ((g:idx->idx) i) else Cx(&0)` THEN
  MP_TAC(BETA_RULE(ISPECL
   [`tr_tensor_tropical_raw_one:(S)layout#(idx->complex)`;
    `FST (r:(S)layout#(idx->complex))`; `J:S->bool`; `a:S`; `Iz:idx->bool`;
    `\i:idx u:idx. (g:idx->idx) i`; `c:idx->complex`; `k:num`]
   TR_TENSOR_TROPICAL_REALIZES_MUX)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_CONST];
      ASM_SMT_TAC[COMPLEX_NORM_CX; TR_TENSOR_TROPICAL_B_NN]];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_TROPICAL_REALIZES_CONGR THEN
  EXISTS_TAC
   `\x. vsum Iz (\i. vsum (tr_tensor_layout_fmt
                      (FST (tr_tensor_tropical_raw_one:(S)layout#(idx->complex))))
           (\u. if (g:idx->idx) i = x
                then SND (tr_tensor_tropical_raw_one:(S)layout#(idx->complex)) u *
                     (c:idx->complex) i
                else Cx(&0)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_REALIZES_SOURCE; TR_TENSOR_TROPICAL_RAW_OBJ_EQ;
                TR_TENSOR_TROPICAL_RAW_ISO_PROD_ONE_LEFT];
    ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_PRICE; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT;
              VSUM_SING; COMPLEX_RING_CLAUSES; COMPLEX_MUL_LID] THEN
  TRANS_TAC EQ_TRANS
   `vsum Iz (\i. if i = (e:idx->idx) x
                 then SND (r:(S)layout#(idx->complex)) x else vec 0)` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[VSUM_DELTA]] THEN
  ASM_SMT_TAC[VSUM_EQ; COMPLEX_VEC_0]);;
