(* ========================================================================= *)
(* The central price definitions: the reals with a bottom element (real      *)
(* option) with their helpers (logarithm, exponential, scaling, the soft     *)
(* maximum), disjoint support of summands at the sites of a set, prices      *)
(* without a direct sum law, prices with a width W and the direct sum law,   *)
(* the real value of a price, plane prices (W the flat width), the trivial   *)
(* absolute value and cold prices (plane prices for the trivial absolute     *)
(* value, homogeneous in position).                                          *)
(*                                                                           *)
(*   rh_log_bot x, rh_exp_bot x, rh_scale_bot a x   logarithm, exponential   *)
(*                                     and scaling with the bottom           *)
(*   rh_soft J w c                     the soft maximum of the c i, i IN J   *)
(*                                     (the sup for w = 0)                   *)
(*   rh_is_block k s L J TT            the TT i, i IN J, have disjoint       *)
(*                                     support at the sites of s             *)
(*   rh_flex_price k v P               P is a price without a direct sum law *)
(*   rh_price k W v P                  P is a price with the width W         *)
(*   rh_flex_price_real P L TT         the real value of P L TT (0 at NONE)  *)
(*   rh_plane_price k v P              P is a plane price                    *)
(*   rh_triv_av k                      the trivial absolute value of k       *)
(*   rh_cold_price k P                 P is a cold price                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The reals with a bottom element are real option: NONE is the bottom,    *)
(*   SOME x the real x. The order, addition, binary max, finite sums and     *)
(*   finite sups are the helpers rh_bot_le, rh_bot_lt, rh_bot_add,           *)
(*   rh_bot_max, rh_bot_sum s f and rh_bot_sup s c (over a set s of any      *)
(*   type, FINITE in the lemmas; the sup of the empty set is NONE);          *)
(*   rh_bot_unbot d x is a for x = SOME a and d for x = NONE. The zero is    *)
(*   SOME(&0).                                                               *)
(* - The field is a ring k:A ring (Library/ringtheory.ml) and the absolute   *)
(*   value is a function v:A->real. Cold prices over Z/q are                 *)
(*   rh_cold_price (integer_mod_ring q) P (q:num, the ring of the residues   *)
(*   0..q-1 as integers; a field iff prime q, FIELD_INTEGER_MOD_RING); cold  *)
(*   prices over the complex numbers are rh_cold_price complex_ring P; a     *)
(*   subfield K of C is a subring of complex_ring.                           *)
(* - A price is its value function P:(S)layout->(idx->A)->real option        *)
(*   (formats are finite sets of idx) with a validity predicate whose        *)
(*   conjuncts are the laws; the value of the price at the layout L and the  *)
(*   tensor TT is P L TT. The first conjuncts of rh_flex_price are field k   *)
(*   and nonarchimedean_absolute_value k v. A price with a width is a price  *)
(*   without a direct sum law, and a cold price is a plane price, with the   *)
(*   same value function (RH_PRICE_FLEX_PRICE, RH_COLD_PRICE_PRICE); each    *)
(*   law is a theorem RH_FLEX_PRICE_VAL_EQ_BOT, ..., RH_COLD_PRICE_HOM.      *)
(* - Tensors are TT:idx->A with values in ring_carrier k on the format. The  *)
(*   laws constrain P only on such tensors (with junk values a law such as   *)
(*   RH_FLEX_PRICE_VAL_TMUL could not be met); the value of P at other       *)
(*   tensors is unspecified. P L TT depends only on the values of TT on the  *)
(*   format of L (RH_FLEX_PRICE_CONGR, from RH_FLEX_PRICE_MONO_KERNEL). The  *)
(*   zero tensor is !x. x IN tr_tensor_layout_fmt L ==> TT x = ring_0 k; a   *)
(*   scalar multiple is \x. ring_mul k c (TT x); sums of tensors are         *)
(*   pointwise ring sums.                                                    *)
(* - RH_FLEX_PRICE_MONO_KERNEL: the kernel is f:idx->A on the codes          *)
(*   ixpair x y, pure on the product layout, with v (f (ixpair x y)) <= 1 on *)
(*   the formats; the sum is the ring sum over the format of L, and U is     *)
(*   given on the format of M.                                               *)
(* - The direct sum law: the summands are indexed by a finite set J of idx   *)
(*   in the definition of rh_price; RH_PRICE_DIRECT states the law for a     *)
(*   finite set J of any type. The set of sites is a finite nonempty set     *)
(*   s:S->bool. The width is a function W:(S->bool)->real whose values on    *)
(*   finite sets matter.                                                     *)
(* - rh_plane_price and rh_cold_price: sites real^2, W the flat width        *)
(*   tr_tensor_flat_width of Tensor/tr_tensor_flat_defs.ml; the layout L     *)
(*   scaled by a is tr_tensor_layout_map L (\x. a % x).                      *)
(* - rh_is_block only needs the zero of the coefficients: ring_0 k.          *)
(* - rh_log_bot x is NONE at 0 and SOME(log(abs x)) otherwise (the log of    *)
(*   the absolute value; log alone is unspecified at negative arguments), so *)
(*   that its laws hold for all reals; RH_LOG_BOT_POS gives SOME(log x) for  *)
(*   positive x.                                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 70 of the 72 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Tensor/tr_tensor_price_basic.ml";;
needs "Tensor/tr_tensor_flat_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The reals with a bottom as real option: order, addition, sums, sups.      *)
(* ------------------------------------------------------------------------- *)

let rh_bot_unbot = define
 `(!d. rh_bot_unbot (d:real) (NONE:real option) = d) /\
  (!d a. rh_bot_unbot (d:real) (SOME a) = a)`;;

let rh_bot_le = new_definition
 `rh_bot_le (x:real option) (y:real option) <=>
    !a. x = SOME a ==> ?b. y = SOME b /\ a <= b`;;

let rh_bot_lt = new_definition
 `rh_bot_lt (x:real option) (y:real option) <=>
    ?b. y = SOME b /\ !a. x = SOME a ==> a < b`;;

let rh_bot_add = define
 `(!y. rh_bot_add (NONE:real option) (y:real option) = NONE) /\
  (!a. rh_bot_add (SOME a) (NONE:real option) = NONE) /\
  (!a b. rh_bot_add (SOME a) (SOME b) = SOME(a + b:real))`;;

let rh_bot_max = new_definition
 `rh_bot_max (x:real option) (y:real option) =
    if rh_bot_le x y then y else x`;;

let rh_bot_sum = new_definition
 `rh_bot_sum (s:B->bool) (f:B->real option) =
    if !i. i IN s ==> ~(f i = NONE)
    then SOME(sum s (\i. rh_bot_unbot (&0) (f i)))
    else NONE`;;

let rh_bot_sup = new_definition
 `rh_bot_sup (s:B->bool) (c:B->real option) =
    if !i. i IN s ==> c i = NONE then NONE
    else SOME(sup {a | a | ?i. i IN s /\ c i = SOME a})`;;

let RH_BOT_LE = prove
 (`(!y. rh_bot_le NONE y) /\
   (!a. ~rh_bot_le (SOME a) NONE) /\
   (!a b. rh_bot_le (SOME a) (SOME b) <=> a <= b)`,
  ASM_SMT_TAC[rh_bot_le]);;

let RH_BOT_LT = prove
 (`(!x. ~rh_bot_lt x NONE) /\
   (!b. rh_bot_lt NONE (SOME b)) /\
   (!a b. rh_bot_lt (SOME a) (SOME b) <=> a < b)`,
  ASM_SMT_TAC[rh_bot_lt]);;

let RH_BOT_LE_REFL = prove
 (`!x. rh_bot_le x x`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; REAL_LE_REFL]);;

let RH_BOT_LE_TRANS = prove
 (`!x y z. rh_bot_le x y /\ rh_bot_le y z ==> rh_bot_le x z`,
  REWRITE_TAC[rh_bot_le] THEN MESON_TAC[option_INJ; REAL_LE_TRANS]);;

let RH_BOT_LE_ANTISYM = prove
 (`!x y. rh_bot_le x y /\ rh_bot_le y x <=> x = y`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; option_DISTINCT; option_INJ] THEN
  REAL_ARITH_TAC);;

let RH_BOT_NOT_LE = prove
 (`!x y. ~rh_bot_le x y <=> rh_bot_lt y x`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; RH_BOT_LT] THEN REAL_ARITH_TAC);;

let RH_BOT_LT_IMP_LE = prove
 (`!x y. rh_bot_lt x y ==> rh_bot_le x y`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; RH_BOT_LT] THEN REAL_ARITH_TAC);;

let RH_BOT_ADD = prove
 (`(!y. rh_bot_add NONE y = NONE) /\
   (!x. rh_bot_add x NONE = NONE) /\
   (!a b. rh_bot_add (SOME a) (SOME b) = SOME(a + b))`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_bot_add]);;

let RH_BOT_ADD_EQ_NONE = prove
 (`!x y. rh_bot_add x y = NONE <=> x = NONE \/ y = NONE`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; option_DISTINCT]);;

let RH_BOT_ADD_SYM = prove
 (`!x y. rh_bot_add x y = rh_bot_add y x`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; option_INJ] THEN REAL_ARITH_TAC);;

let RH_BOT_ADD_LID = prove
 (`!x. rh_bot_add (SOME(&0)) x = x /\ rh_bot_add x (SOME(&0)) = x`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; REAL_ADD_LID; REAL_ADD_RID]);;

let RH_BOT_LE_ADD2 = prove
 (`!x y x' y'. rh_bot_le x x' /\ rh_bot_le y y'
               ==> rh_bot_le (rh_bot_add x y) (rh_bot_add x' y')`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; RH_BOT_LE] THEN REAL_ARITH_TAC);;

let RH_BOT_MAX = prove
 (`(!y. rh_bot_max NONE y = y) /\
   (!x. rh_bot_max x NONE = x) /\
   (!a b. rh_bot_max (SOME a) (SOME b) = SOME(max a b))`,
  ASM_SMT_TAC[FORALL_OPTION_THM; rh_bot_max; RH_BOT_LE; real_max]);;

let RH_BOT_LE_MAX = prove
 (`!x y z. rh_bot_le z (rh_bot_max x y) <=> rh_bot_le z x \/ rh_bot_le z y`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_bot_max; RH_BOT_LE] THEN
  ASM_SMT_TAC[RH_BOT_LE]);;

let RH_BOT_MAX_LE = prove
 (`!x y z. rh_bot_le (rh_bot_max x y) z <=> rh_bot_le x z /\ rh_bot_le y z`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_bot_max; RH_BOT_LE] THEN
  ASM_SMT_TAC[RH_BOT_LE]);;

let RH_BOT_SUM_CLAUSES = prove
 (`(!f:B->real option. rh_bot_sum {} f = SOME(&0)) /\
   (!(a:B) s f.
        FINITE s /\ ~(a IN s)
        ==> rh_bot_sum (a INSERT s) f = rh_bot_add (f a) (rh_bot_sum s f))`,
  CONJ_TAC THENL
   [REWRITE_TAC[rh_bot_sum; NOT_IN_EMPTY; SUM_CLAUSES]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_bot_sum; FORALL_IN_INSERT; SUM_CLAUSES] THEN
  SPEC_TAC(`(f:B->real option) a`,`u:real option`) THEN
  ASM_SMT_TAC[FORALL_OPTION_THM; RH_BOT_ADD; rh_bot_unbot]);;

let RH_BOT_SUM_EQ_NONE = prove
 (`!(s:B->bool) f. rh_bot_sum s f = NONE <=> ?i. i IN s /\ f i = NONE`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[rh_bot_sum; option_DISTINCT]);;

let RH_BOT_SUM_SOME = prove
 (`!(s:B->bool) f a.
        (!i. i IN s ==> f i = SOME(a i))
        ==> rh_bot_sum s f = SOME(sum s a)`,
  ASM_SMT_TAC[rh_bot_sum; option_INJ; SUM_EQ; rh_bot_unbot]);;

let RH_BOT_SUP_EMPTY = prove
 (`!c:B->real option. rh_bot_sup {} c = NONE`,
  REWRITE_TAC[rh_bot_sup; NOT_IN_EMPTY]);;

let RH_PRICE_DEFS_LE_NONE = prove
 (`!x. rh_bot_le x NONE <=> x = NONE`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; option_DISTINCT]);;

let RH_PRICE_DEFS_LE_SOME = prove
 (`!x b. rh_bot_le x (SOME b) <=> !a. x = SOME a ==> a <= b`,
  REWRITE_TAC[rh_bot_le; option_INJ; UNWIND_THM1]);;

let RH_PRICE_DEFS_LE_EXT = prove
 (`!x y. (!z. rh_bot_le x z <=> rh_bot_le y z) ==> x = y`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[GSYM RH_BOT_LE_ANTISYM; RH_BOT_LE_REFL]);;

let RH_PRICE_DEFS_SUP_LE_LEMMA = prove
 (`!(s:B->bool) c y.
        FINITE s
        ==> (rh_bot_le (rh_bot_sup s c) y <=> !i. i IN s ==> rh_bot_le (c i) y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bot_sup] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[RH_BOT_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE {a | ?i. i IN s /\ (c:B->real option) i = SOME a} /\
                ~({a | ?i. i IN s /\ (c:B->real option) i = SOME a} = {})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (\i. rh_bot_unbot (&0) ((c:B->real option) i)) s` THEN
      ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE; rh_bot_unbot];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      MP_TAC(ISPEC `(c:B->real option) j` (cases "option")) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SPEC_TAC(`y:real option`,`y:real option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; RH_PRICE_DEFS_LE_NONE] THEN
  ASM_SMT_TAC[REAL_SUP_LE_FINITE; RH_PRICE_DEFS_LE_SOME]);;

let RH_BOT_SUP_INSERT = prove
 (`!(a:B) s c.
        FINITE s
        ==> rh_bot_sup (a INSERT s) c = rh_bot_max (c a) (rh_bot_sup s c)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PRICE_DEFS_LE_EXT THEN
  ASM_SIMP_TAC[RH_PRICE_DEFS_SUP_LE_LEMMA; FINITE_INSERT; RH_BOT_MAX_LE;
               FORALL_IN_INSERT]);;

let RH_BOT_LE_SUP = prove
 (`!(s:B->bool) c i. FINITE s /\ i IN s ==> rh_bot_le (c i) (rh_bot_sup s c)`,
  ASM_SMT_TAC[RH_PRICE_DEFS_SUP_LE_LEMMA; RH_BOT_LE_REFL]);;

let RH_BOT_SUP_EQ_NONE = prove
 (`!(s:B->bool) c. rh_bot_sup s c = NONE <=> !i. i IN s ==> c i = NONE`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[rh_bot_sup; option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* rh_log_bot, rh_exp_bot, rh_scale_bot and the soft maximum.                *)
(* ------------------------------------------------------------------------- *)

let rh_log_bot = new_definition
 `rh_log_bot (x:real) = if x = &0 then NONE else SOME(log(abs x))`;;

let rh_exp_bot = define
 `rh_exp_bot (NONE:real option) = &0 /\
  (!a. rh_exp_bot (SOME a) = exp a)`;;

let rh_scale_bot = define
 `(!a. rh_scale_bot (a:real) (NONE:real option) = NONE) /\
  (!a x. rh_scale_bot (a:real) (SOME x) = SOME(a * x))`;;

let rh_soft = new_definition
 `rh_soft (J:B->bool) (w:real) (c:B->real option) =
    if w = &0 then rh_bot_sup J c
    else rh_scale_bot w
           (rh_log_bot (sum J (\i. rh_exp_bot (rh_scale_bot (inv w) (c i)))))`;;

let RH_LOG_BOT = prove
 (`rh_log_bot (&0) = NONE /\
   (!x. ~(x = &0) ==> rh_log_bot x = SOME(log(abs x)))`,
  SIMP_TAC[rh_log_bot]);;

let RH_LOG_BOT_POS = prove
 (`!x. &0 < x ==> rh_log_bot x = SOME(log x)`,
  SIMP_TAC[rh_log_bot; REAL_LT_IMP_NZ; REAL_ARITH `&0 < x ==> abs x = x`]);;

(* ------------------------------------------------------------------------- *)
(* Block families: disjoint support at each of the sites of s.               *)
(* ------------------------------------------------------------------------- *)

let rh_is_block = new_definition
 `rh_is_block (k:A ring) (s:S->bool) (L:(S)layout) (J:B->bool)
              (TT:B->idx->A) <=>
    !a i j x y. a IN s /\ i IN J /\ j IN J /\
                tr_tensor_layout_rel L a x y /\
                ~(TT i x = ring_0 k) /\ ~(TT j y = ring_0 k)
                ==> i = j`;;

(* ------------------------------------------------------------------------- *)
(* The trivial absolute value.                                               *)
(* ------------------------------------------------------------------------- *)

let rh_triv_av = new_definition
 `rh_triv_av (k:A ring) = \x. if x = ring_0 k then &0 else &1`;;

let RH_TRIV_AV_APPLY = prove
 (`!(k:A ring) x. rh_triv_av k x = if x = ring_0 k then &0 else &1`,
  REWRITE_TAC[rh_triv_av]);;

let RH_TRIV_AV = prove
 (`!k:A ring.
        integral_domain k
        ==> nonarchimedean_absolute_value k (rh_triv_av k)`,
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE; rh_triv_av; INTEGRAL_DOMAIN_MUL_EQ_0;
    RING_ADD_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* rh_flex_price, rh_price, real values, rh_plane_price, rh_cold_price.      *)
(* ------------------------------------------------------------------------- *)

(* The type of a price on the layouts of sites of type S (rh_flex_price).    *)
new_type_abbrev("flex_price",`:S layout->(idx->A)->real option`);;

let rh_flex_price = new_definition
 `rh_flex_price (k:A ring) (v:A->real)
                (P:flex_price) <=>
    field k /\ nonarchimedean_absolute_value k v /\
    (!L TT. (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
            ==> (P L TT = NONE <=>
                 !x. x IN tr_tensor_layout_fmt L ==> TT x = ring_0 k)) /\
    (!L M TT U.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k)
        ==> P (tr_tensor_layout_prod L M) (tr_tensor_tmul k TT U) =
            rh_bot_add (P L TT) (P M U)) /\
    (!L c TT.
        c IN ring_carrier k /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> P L (\x. ring_mul k c (TT x)) =
            rh_bot_add (rh_log_bot (v c)) (P L TT)) /\
    (!L M TT U f.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt M
               ==> v (f (ixpair x y)) <= &1) /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y = ring_sum k (tr_tensor_layout_fmt L)
                         (\x. ring_mul k (TT x) (f (ixpair x y))))
        ==> rh_bot_le (P M U) (P L TT))`;;

let rh_price = new_definition
 `rh_price (k:A ring) (W:(S->bool)->real) (v:A->real)
           (P:flex_price) <=>
    rh_flex_price k v P /\
    (!s. FINITE s /\ ~(s = {}) ==> &0 <= W s) /\
    (!a. W {a} = &0) /\
    (!(J:idx->bool) s L TT.
        FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k) /\
        rh_is_block k s L J TT
        ==> P L (\x. ring_sum k J (\i. TT i x)) =
            rh_soft J (W s) (\i. P L (TT i)))`;;

let rh_flex_price_real = new_definition
 `rh_flex_price_real (P:flex_price) L TT = rh_bot_unbot (&0) (P L TT)`;;

(* The type of a price on the layouts of the plane (rh_plane_price).         *)
new_type_abbrev("plane_price",`:(real^2)layout->(idx->A)->real option`);;

(* The type plane_price over the integers.                                   *)
new_type_abbrev("plane_price_int",`:(real^2)layout->(idx->int)->real option`);;

(* The type plane_price over a field with elements of type B.                *)
new_type_abbrev("plane_price_b",`:(real^2)layout->(idx->B)->real option`);;

let rh_plane_price = new_definition
 `rh_plane_price (k:A ring) (v:A->real)
                 (P:plane_price) <=>
    rh_price k tr_tensor_flat_width v P`;;

let rh_cold_price = new_definition
 `rh_cold_price (k:A ring) (P:plane_price) <=>
    rh_price k tr_tensor_flat_width (rh_triv_av k) P /\
    (!L TT a.
        &0 < a /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> P (tr_tensor_layout_map L (\x. a % x)) TT =
            rh_scale_bot a (P L TT))`;;

(* ------------------------------------------------------------------------- *)
(* The laws of the prices as theorems (the conjuncts of the predicates).     *)
(* ------------------------------------------------------------------------- *)

let RH_FLEX_PRICE_FIELD = prove
 (`!(k:A ring) v (P:flex_price). rh_flex_price k v P ==> field k`,
  SIMP_TAC[rh_flex_price]);;

let RH_FLEX_PRICE_ULTRA = prove
 (`!(k:A ring) v (P:flex_price).
        rh_flex_price k v P ==> nonarchimedean_absolute_value k v`,
  SIMP_TAC[rh_flex_price]);;

let RH_FLEX_PRICE_VAL_EQ_BOT = prove
 (`!(k:A ring) v (P:flex_price) L TT.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> (P L TT = NONE <=>
             !x. x IN tr_tensor_layout_fmt L ==> TT x = ring_0 k)`,
  SIMP_TAC[rh_flex_price]);;

let RH_FLEX_PRICE_VAL_TMUL = prove
 (`!(k:A ring) v (P:flex_price) L M TT U.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k)
        ==> P (tr_tensor_layout_prod L M) (tr_tensor_tmul k TT U) =
            rh_bot_add (P L TT) (P M U)`,
  SIMP_TAC[rh_flex_price]);;

let RH_FLEX_PRICE_VAL_SMUL = prove
 (`!(k:A ring) v (P:flex_price) L c TT.
        rh_flex_price k v P /\ c IN ring_carrier k /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> P L (\x. ring_mul k c (TT x)) =
            rh_bot_add (rh_log_bot (v c)) (P L TT)`,
  SIMP_TAC[rh_flex_price]);;

let RH_FLEX_PRICE_MONO_KERNEL = prove
 (`!(k:A ring) v (P:flex_price) L M TT U f.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt M
               ==> v (f (ixpair x y)) <= &1) /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y = ring_sum k (tr_tensor_layout_fmt L)
                         (\x. ring_mul k (TT x) (f (ixpair x y))))
        ==> rh_bot_le (P M U) (P L TT)`,
  ASM_SMT_TAC[rh_flex_price]);;

(* The values of a pure kernel on a product layout lie in the carrier.        *)

let RH_PRICE_DEFS_KERNEL_CARRIER = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) f x y.
        tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f /\
        x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt M
        ==> f (ixpair x y) IN ring_carrier k`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
    TR_BASIC_IXPAIR_IN_IXPROD]);;

let RH_PRICE_DEFS_DELTA_LEMMA = prove
 (`!(k:A ring) v (L:(S)layout).
        field k /\ absolute_value k v
        ==> tr_tensor_layout_pure k (tr_tensor_layout_prod L L)
              (\p. if ixfst p = ixsnd p then ring_1 k else ring_0 k) /\
            (!x y. v ((\p. if ixfst p = ixsnd p then ring_1 k else ring_0 k)
                        (ixpair x y)) <= &1) /\
            (!TT y. (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
                    y IN tr_tensor_layout_fmt L
                    ==> ring_sum k (tr_tensor_layout_fmt L)
                          (\x. ring_mul k (TT x)
                                 ((\p. if ixfst p = ixsnd p then ring_1 k
                                       else ring_0 k) (ixpair x y))) = TT y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN EXISTS_TAC `L:(S)layout` THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_SND];
    ASM_SMT_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_1];
    REPEAT STRIP_TAC THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
    MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (L:(S)layout)`;
                   `TT:idx->A`; `ring_1 k:A`; `y:idx`]
           TR_TENSOR_LAYOUT_SUM_DELTA_LEMMA) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID; RING_MUL_RID; TR_TENSOR_LAYOUT_COND_01]]);;

let RH_FLEX_PRICE_CONGR = prove
 (`!(k:A ring) v (P:flex_price) L TT U.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
        ==> P L U = P L TT`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ absolute_value k (v:A->real)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_flex_price; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_PRICE_DEFS_DELTA_LEMMA; RH_BOT_LE_ANTISYM;
    RH_FLEX_PRICE_MONO_KERNEL]);;

let RH_PRICE_FLEX_PRICE = prove
 (`!(k:A ring) W v (P:flex_price). rh_price k W v P ==> rh_flex_price k v P`,
  SIMP_TAC[rh_price]);;

let RH_PRICE_WIDTH_NONNEG = prove
 (`!(k:A ring) W v (P:flex_price) s.
        rh_price k W v P /\ FINITE s /\ ~(s = {}) ==> &0 <= W s`,
  SIMP_TAC[rh_price]);;

let RH_PRICE_WIDTH_SINGLETON = prove
 (`!(k:A ring) W v (P:flex_price) a. rh_price k W v P ==> W {a} = &0`,
  SIMP_TAC[rh_price]);;

let RH_PRICE_DEFS_SOFT_IMAGE = prove
 (`!(f:C->B) (s:C->bool) w c.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> rh_soft (IMAGE f s) w c = rh_soft s w (\i. c (f i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_soft] THEN
  SUBGOAL_THEN `rh_bot_sup (IMAGE (f:C->B) s) (c:B->real option) =
                rh_bot_sup s (\i. c (f i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_bot_sup; FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN `{a | ?i. i IN IMAGE (f:C->B) s /\ (c:B->real option) i = SOME a} =
                  {a | ?i. i IN s /\ c (f i) = SOME a}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
      REWRITE_TAC[]];
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP SUM_IMAGE th; o_DEF])]);;

(* A finite set is the injective image of an initial segment of the codes.   *)

let RH_FLEX_PRICE_DIRECT_ENUM = prove
 (`!J:B->bool.
        FINITE J
        ==> ?e:idx->B.
              J = IMAGE e (ixnums (CARD J)) /\
              (!x y. x IN ixnums (CARD J) /\ y IN ixnums (CARD J) /\ e x = e y
                     ==> x = y)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_ENUM_LEMMA) THEN
  MATCH_MP_TAC MONO_EXISTS THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN SET_TAC[]);;

let RH_PRICE_DIRECT = prove
 (`!(k:A ring) W v (P:flex_price) (J:B->bool) s L TT.
        rh_price k W v P /\
        FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k) /\
        rh_is_block k s L J TT
        ==> P L (\x. ring_sum k J (\i. TT i x)) =
            rh_soft J (W s) (\i. P L (TT i))`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `N = CARD(J:B->bool)` THEN
  MP_TAC(SPEC_ALL RH_FLEX_PRICE_DIRECT_ENUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_SUM_IMAGE th;
                                    MATCH_MP RH_PRICE_DEFS_SOFT_IMAGE th; o_DEF]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
              REWRITE_RULE[rh_price]) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ixnums N`; `s:S->bool`; `L:(S)layout`;
    `\m:idx. (TT:B->idx->A) ((e:idx->B) m)`]) THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; IN_IMAGE; rh_is_block]);;

let RH_COLD_PRICE_PRICE = prove
 (`!(k:A ring) (P:plane_price).
        rh_cold_price k P
        ==> rh_price k tr_tensor_flat_width (rh_triv_av k) P /\
            rh_plane_price k (rh_triv_av k) P /\
            rh_flex_price k (rh_triv_av k) P`,
  SIMP_TAC[rh_cold_price; rh_plane_price; rh_price]);;

let RH_COLD_PRICE_HOM = prove
 (`!(k:A ring) (P:plane_price) L TT a.
        rh_cold_price k P /\ &0 < a /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> P (tr_tensor_layout_map L (\x. a % x)) TT =
            rh_scale_bot a (P L TT)`,
  SIMP_TAC[rh_cold_price]);;

(* The operations of a subfield of the complex numbers.                      *)

let RH_PRICE_HEIGHT_PROFILE_SFG_OPS = prove
 (`!Kc. ring_0 (subfield_generated complex_ring Kc) = Cx(&0) /\
        ring_1 (subfield_generated complex_ring Kc) = Cx(&1) /\
        ring_add (subfield_generated complex_ring Kc) = (+) /\
        ring_mul (subfield_generated complex_ring Kc) = ( * )`,
  REWRITE_TAC[SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The setting of a price: everything that a price hypothesis gives about    *)
(* the field and the absolute value, for one MATCH_MP on the assumption;     *)
(* and the tactic that adds these facts for every price assumption.          *)
(* ------------------------------------------------------------------------- *)

let RH_FLEX_PRICE_SETTING = prove
 (`!(k:A ring) v (P:flex_price).
        rh_flex_price k v P
        ==> field k /\ nonarchimedean_absolute_value k v /\
            absolute_value k v`,
  SIMP_TAC[rh_flex_price; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let RH_PRICE_SETTING = prove
 (`!(k:A ring) W v (P:flex_price).
        rh_price k W v P
        ==> rh_flex_price k v P /\ field k /\
            nonarchimedean_absolute_value k v /\ absolute_value k v`,
  ASM_SMT_TAC[RH_PRICE_FLEX_PRICE; RH_FLEX_PRICE_SETTING]);;

let RH_PLANE_PRICE_SETTING = prove
 (`!(k:A ring) v (P:plane_price).
        rh_plane_price k v P
        ==> rh_price k tr_tensor_flat_width v P /\ rh_flex_price k v P /\
            field k /\ nonarchimedean_absolute_value k v /\
            absolute_value k v`,
  ASM_SMT_TAC[rh_plane_price; RH_PRICE_SETTING]);;

let RH_COLD_PRICE_SETTING = prove
 (`!(k:A ring) (P:plane_price).
        rh_cold_price k P
        ==> rh_plane_price k (rh_triv_av k) P /\
            rh_price k tr_tensor_flat_width (rh_triv_av k) P /\
            rh_flex_price k (rh_triv_av k) P /\ field k /\
            nonarchimedean_absolute_value k (rh_triv_av k) /\
            absolute_value k (rh_triv_av k)`,
  ASM_SMT_TAC[RH_COLD_PRICE_PRICE; RH_FLEX_PRICE_SETTING]);;

(* RH_PRICE_SETTING_TAC adds, for every price assumption, the facts that the *)
(* four lemmas above give and that are not assumptions yet.                  *)

let (RH_PRICE_SETTING_TAC:tactic) =
  let ths = [RH_COLD_PRICE_SETTING; RH_PLANE_PRICE_SETTING; RH_PRICE_SETTING;
             RH_FLEX_PRICE_SETTING] in
  fun (asl,w as gl) ->
    let news = itlist (fun (_,th) acc ->
      try CONJUNCTS(tryfind (fun sth -> MATCH_MP sth th) ths) @ acc
      with Failure _ -> acc) asl [] in
    let fresh = filter (fun th ->
      not(exists (fun (_,a) -> aconv (concl a) (concl th)) asl)) news in
    if fresh = [] then failwith "RH_PRICE_SETTING_TAC: no price assumption"
    else MAP_EVERY ASSUME_TAC (setify fresh) gl;;
