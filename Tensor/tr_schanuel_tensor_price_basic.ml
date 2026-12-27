(* ========================================================================= *)
(* Short dual vectors and dual tickets                                       *)
(* (tr_schanuel_tensor_price_short_entry, _tests, _dual_bound), words and    *)
(* packets over an alphabet, asymptotic spans and asymptotic orders          *)
(* (transactions), log prices (tr_schanuel_tensor_price_is_price, _price)    *)
(* with their exponential form, wire distance and width, pullback along      *)
(* site maps, scaling, the zero price and the pointwise topology. The price  *)
(* laws of the Schanuel proof are theorems of the files that load this one   *)
(* (listed below); a first consequence,                                      *)
(* TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES, stands in                         *)
(* Tensor/tr_schanuel_tensor_price_labels.ml.                                *)
(*                                                                           *)
(*   tr_schanuel_tensor_price_short_entry k c x                              *)
(*   tr_schanuel_tensor_price_tests k As c b L t                             *)
(*   tr_schanuel_tensor_price_dual_bound k As c b x                          *)
(*   tr_schanuel_tensor_price_set_mul k U V, _set_pow k U n                  *)
(*                                products and powers of sets of objects     *)
(*   tr_schanuel_tensor_price_words k Al n, _packets k U                     *)
(*   tr_schanuel_tensor_price_asymptotic_span k x U, _asymptotic_order k U V *)
(*   tr_schanuel_tensor_price_live k U                                       *)
(*   tr_schanuel_tensor_price_is_price k p, _price k                         *)
(*   tr_schanuel_tensor_price_price_topology k   the topology of the prices  *)
(*   tr_schanuel_tensor_price_price_d k p a b, _price_width k p J g,         *)
(*   _price_rho k p x, _price_pull k p f, _price_scale k p c, _zero_price k  *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_tensor.ml).                     *)
(* - The field K is a ring k:A ring with field k (the first conjunct of      *)
(*   tr_schanuel_tensor_price_is_price, a hypothesis elsewhere). The         *)
(*   objects are the set tr_schanuel_tensor_price_obj k of canonical         *)
(*   representatives (S)layout#(idx->A); a set of objects is a set U of      *)
(*   such pairs (U SUBSET tr_schanuel_tensor_price_obj k where it matters).  *)
(*   A raw pair is (L,t) with tr_schanuel_tensor_price_raw k (L,t) (values   *)
(*   in K), and its object is tr_schanuel_tensor_price_raw_obj k (L,t).      *)
(* - Pointwise products and powers of sets of objects are                    *)
(*   tr_schanuel_tensor_price_set_mul and tr_schanuel_tensor_price_set_pow   *)
(*   (by recursion: the power 0 is the singleton of the unit object and the  *)
(*   power n + 1 is the power n times U); the image of U under a site map f  *)
(*   is IMAGE (tr_schanuel_tensor_price_obj_map k f) U. An alphabet is a     *)
(*   set Al of pairs num#object (no constant), with objects as entries.      *)
(* - Finite index sets inside definitions (the summands of                   *)
(*   tr_schanuel_tensor_price_words) are finite sets of idx; the tests of    *)
(*   tr_schanuel_tensor_price_tests are a finite set W of functions idx->A   *)
(*   with values in the carrier on the format (only those values matter).    *)
(*   A number field is number_field k (ANT/numfield.ml), integrality over Z  *)
(*   is integral_element (integer_ring,k) (ring_of_int k) x, the ring maps   *)
(*   from K to C are sigma:A->complex with                                   *)
(*   ring_homomorphism (k,complex_ring) sigma, and 2 to the power c is       *)
(*   &2 rpow c.                                                              *)
(* - tr_schanuel_tensor_price_asymptotic_order: the target sites are a       *)
(*   finite nonempty set t of idx (a fixed infinite type); the site map      *)
(*   f:S->idx maps into t, the spectators s and z are objects supported in   *)
(*   t (tr_schanuel_tensor_price_obj_supp SUBSET t); asymptotic spans are    *)
(*   taken on the sites idx. The form at ANY target type T (a finite         *)
(*   nonempty site set t of T, f mapping into t, spectators supported in t)  *)
(*   is the theorem TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_AT; it rests   *)
(*   on TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_MAP.                        *)
(* - tr_schanuel_tensor_price_is_price k p: field k, then                    *)
(*   p IN EXTENSIONAL (tr_schanuel_tensor_price_obj k) (prices are ARB off   *)
(*   the objects, so that they are points of the product topology and        *)
(*   prices that agree on the objects are equal:                             *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_EXT), then the five conditions for       *)
(*   objects (as theorems: TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO,              *)
(*   _PRICE_NONNEG, _PRICE_MUL, _PRICE_RES, _PRICE_TX). The set of the       *)
(*   prices is tr_schanuel_tensor_price_price k                              *)
(*   (TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC); its topology is the subtopology  *)
(*   of product_topology (tr_schanuel_tensor_price_obj k)                    *)
(*   (\x. euclideanreal).                                                    *)
(* - tr_schanuel_tensor_price_price_pull, _price_scale and                   *)
(*   tr_schanuel_tensor_price_zero_price are functions (RESTRICTION to the   *)
(*   objects) with the validity theorems                                     *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL, _PRICE_SCALE (for 0 <= c) and      *)
(*   TR_SCHANUEL_TENSOR_PRICE_ZERO_PRICE.                                    *)
(* - tr_schanuel_tensor_price_price_d uses the edge with alphabet ixnums 2,  *)
(*   tr_schanuel_tensor_price_raw_edge k a b (ixnums 2);                     *)
(*   tr_schanuel_tensor_price_price_width k p J g is defined for a finite    *)
(*   index set J of any type, with tr_schanuel_tensor_price_raw_label over   *)
(*   J and ixnums 2.                                                         *)
(* - The price laws are theorems (no predicate names them). They are         *)
(*   hypotheses of no theorem: each is proved, for all types, in a file      *)
(*   above this one, and a proof that uses a law cites the theorem that      *)
(*   proves it. The theorems are (in                                         *)
(*   Tensor/tr_schanuel_tensor_price_labels.ml where no file is named):      *)
(*     splice       TR_SCHANUEL_TENSOR_PRICE_SPLICE                          *)
(*                  (Tensor/tr_schanuel_tensor_price_composition.ml)         *)
(*     compare      TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_PRICES      *)
(*     wire laws    TR_SCHANUEL_TENSOR_PRICE_WIRELAWS                        *)
(*                  (Tensor/tr_schanuel_tensor_price_mask.ml)                *)
(*     stretch      TR_SCHANUEL_TENSOR_PRICE_STRETCH                         *)
(*                  (Tensor/tr_schanuel_tensor_price_extension.ml)           *)
(*     plane        TR_SCHANUEL_TENSOR_PRICE_PRICE_PLANE                     *)
(*                  (Tensor/rh_price_tensor_height.ml)                       *)
(*     compact      TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT                   *)
(*     lift         TR_SCHANUEL_TENSOR_PRICE_EXTEND_FIELD                    *)
(*                  (Tensor/tr_schanuel_tensor_price_mask.ml)                *)
(*     profile      TR_SCHANUEL_TENSOR_PRICE_PROFILE                         *)
(*     summation    TR_SCHANUEL_TENSOR_PRICE_PRICE_SUMMATION                 *)
(*     wire         TR_SCHANUEL_TENSOR_PRICE_PRICE_EDGE                      *)
(*     label        TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL                     *)
(*     width mono   TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO                *)
(*     d width      TR_SCHANUEL_TENSOR_PRICE_PRICE_D_WIDTH                   *)
(*     width star   TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_STAR                *)
(*     cost         TR_SCHANUEL_TENSOR_PRICE_PRICE_COST                      *)
(*     colocate     TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE                  *)
(*     move         TR_SCHANUEL_TENSOR_PRICE_PRICE_MOVE                      *)
(* - TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES holds for any S; it stands in    *)
(*   Tensor/tr_schanuel_tensor_price_labels.ml behind                        *)
(*   TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_PRICES, which it cites     *)
(*   (that file loads this one).                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 93 of the 115 theorems of this file are kept. *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "Tensor/tr_schanuel_tensor_price_tensor.ml";;
needs "Tensor/tr_tensor_flat_profile.ml";;
needs "Tensor/tr_tensor_price.ml";;
needs "Tensor/tr_tensor_wire_geometry_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Short entries and dual tickets.                                           *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_short_entry = new_definition
 `tr_schanuel_tensor_price_short_entry (k:A ring) (c:real) (x:A) <=>
    number_field k
    ==> integral_element (integer_ring,k) (ring_of_int k) x /\
        !sigma:A->complex.
            ring_homomorphism (k,complex_ring) sigma
            ==> norm(sigma x) <= &2 rpow c`;;

let tr_schanuel_tensor_price_tests = new_definition
 `tr_schanuel_tensor_price_tests (k:A ring) (As:(S)layout#(idx->A)->bool)
                                 (c:real) (b:real) (L:(S)layout) (t:idx->A) <=>
    ?W:(idx->A)->bool.
        FINITE W /\ &(CARD W) <= &2 rpow b /\
        (!w. w IN W
             ==> tr_schanuel_tensor_price_raw k (L,w) /\
                 tr_schanuel_tensor_price_raw_obj k (L,w) IN As) /\
        (!f:idx->A.
            (!x. x IN tr_tensor_layout_fmt L
                 ==> f x IN ring_carrier k /\
                     tr_schanuel_tensor_price_short_entry k c (f x)) /\
            (!w. w IN W
                 ==> ring_sum k (tr_tensor_layout_fmt L)
                       (\x. ring_mul k (f x) (w x)) = ring_0 k)
            ==> ring_sum k (tr_tensor_layout_fmt L)
                  (\x. ring_mul k (f x) (t x)) = ring_0 k)`;;

let tr_schanuel_tensor_price_dual_bound = new_definition
 `tr_schanuel_tensor_price_dual_bound (k:A ring) (As:(S)layout#(idx->A)->bool)
                                      (c:real) (b:real) (x:(S)layout#(idx->A)) <=>
    !L t. tr_schanuel_tensor_price_raw k (L,t) /\
          tr_schanuel_tensor_price_raw_obj k (L,t) = x
          ==> tr_schanuel_tensor_price_tests k As c b L t`;;

(* ------------------------------------------------------------------------- *)
(* Pointwise products and powers of sets of objects.                         *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_set_mul = new_definition
 `tr_schanuel_tensor_price_set_mul (k:A ring) (U:(S)layout#(idx->A)->bool) V =
    {tr_schanuel_tensor_price_obj_mul k x y | x,y | x IN U /\ y IN V}`;;

let tr_schanuel_tensor_price_set_pow = define
 `(tr_schanuel_tensor_price_set_pow (k:A ring) (U:(S)layout#(idx->A)->bool) 0 =
     {tr_schanuel_tensor_price_obj_one k}) /\
  (tr_schanuel_tensor_price_set_pow k U (SUC n) =
     tr_schanuel_tensor_price_set_mul k (tr_schanuel_tensor_price_set_pow k U n) U)`;;

let TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V z.
        z IN tr_schanuel_tensor_price_set_mul k U V <=>
        ?x y. x IN U /\ y IN V /\ z = tr_schanuel_tensor_price_obj_mul k x y`,
  REWRITE_TAC[tr_schanuel_tensor_price_set_mul; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_mul k U V SUBSET
            tr_schanuel_tensor_price_obj k`,
  REWRITE_TAC[SUBSET; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) n.
        U SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_pow k U n SUBSET
            tr_schanuel_tensor_price_obj k`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow; SING_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
               TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_PRODUCT_EQ = prove
 (`!(k:A ring) (J:B->bool) (f:B->(S)layout#(idx->A)) g.
        (!i. i IN J ==> f i = g i)
        ==> tr_schanuel_tensor_price_obj_product k J f =
            tr_schanuel_tensor_price_obj_product k J g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_product;
              tr_schanuel_tensor_price_raw_pi] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_PI_EQ; TR_TENSOR_TPI_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_NUMSEG_LT_SUC = prove
 (`!n. {i | i < SUC n} = n INSERT {i | i < n}`,
  REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC);;

let TR_SCHANUEL_TENSOR_PRICE_IN_SET_POW = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) n x.
        U SUBSET tr_schanuel_tensor_price_obj k
        ==> (x IN tr_schanuel_tensor_price_set_pow k U n <=>
             ?w. (!i. i < n ==> w i IN U) /\
                 x = tr_schanuel_tensor_price_obj_product k {i | i < n} w)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow; IN_SING; LT; EMPTY_GSPEC;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY];
    ALL_TAC] THEN
  X_GEN_TAC `x:(S)layout#(idx->A)` THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_set_pow;
                  TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL;
                  TR_SCHANUEL_TENSOR_PRICE_BASIC_NUMSEG_LT_SUC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN DISCH_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:(S)layout#(idx->A)` (X_CHOOSE_THEN
      `b:(S)layout#(idx->A)` (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `w0:num->(S)layout#(idx->A)` STRIP_ASSUME_TAC)
       STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `\i. if i = n then b else (w0:num->(S)layout#(idx->A)) i` THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_PRODUCT_EQ;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN; FINITE_NUMSEG_LT];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN;
      FINITE_NUMSEG_LT]]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_IMAGE = prove
 (`!(k:A ring) (f:S->S') (U:(S)layout#(idx->A)->bool) V.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k
        ==> IMAGE (tr_schanuel_tensor_price_obj_map k f)
                  (tr_schanuel_tensor_price_set_mul k U V) =
            tr_schanuel_tensor_price_set_mul k
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) U)
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) V)`,
  ASM_SMT_TAC[SUBSET; EXTENSION; IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET = prove
 (`!(k:A ring) (f:S->S') (U:(S)layout#(idx->A)->bool).
        U SUBSET tr_schanuel_tensor_price_obj k
        ==> IMAGE (tr_schanuel_tensor_price_obj_map k f) U SUBSET
            tr_schanuel_tensor_price_obj k`,
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE = prove
 (`!(k:A ring) (f:S->S') (U:(S)layout#(idx->A)->bool) n.
        U SUBSET tr_schanuel_tensor_price_obj k
        ==> IMAGE (tr_schanuel_tensor_price_obj_map k f)
                  (tr_schanuel_tensor_price_set_pow k U n) =
            tr_schanuel_tensor_price_set_pow k
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) U) n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow; IMAGE_CLAUSES;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ONE;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_IMAGE;
               TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Words, packets, asymptotic spans and orders.                              *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_words = new_definition
 `tr_schanuel_tensor_price_words (k:A ring)
     (Al:num#((S)layout#(idx->A))->bool) (n:num) =
    {x | ?(J:idx->bool) (l:idx->num) (w:idx->(S)layout#(idx->A)).
             FINITE J /\
             (!i. i IN J ==> 0 < l i /\ (l i,w i) IN Al) /\
             nsum J l = n /\
             tr_schanuel_tensor_price_obj_product k J w = x}`;;

let tr_schanuel_tensor_price_packets = new_definition
 `tr_schanuel_tensor_price_packets (k:A ring) (U:(S)layout#(idx->A)->bool) =
    {p:num#((S)layout#(idx->A)) |
       SND p IN tr_schanuel_tensor_price_obj k /\
       ?y. y IN tr_schanuel_tensor_price_set_pow k U (FST p) /\
           tr_schanuel_tensor_price_obj_res k y (SND p)}`;;

let tr_schanuel_tensor_price_asymptotic_span = new_definition
 `tr_schanuel_tensor_price_asymptotic_span (k:A ring) (x:(S)layout#(idx->A))
                                           (U:(S)layout#(idx->A)->bool) <=>
    !c e. &0 < e
          ==> ?Al. FINITE Al /\ Al SUBSET tr_schanuel_tensor_price_packets k U /\
                   ?N. !n. N <= n
                           ==> tr_schanuel_tensor_price_dual_bound k
                                 (tr_schanuel_tensor_price_words k Al n)
                                 (c * &n) (e * &n)
                                 (tr_schanuel_tensor_price_obj_pow k x n)`;;

let tr_schanuel_tensor_price_asymptotic_order = new_definition
 `tr_schanuel_tensor_price_asymptotic_order (k:A ring)
     (U:(S)layout#(idx->A)->bool) (V:(S)layout#(idx->A)->bool) <=>
    !(t:idx->bool) (f:S->idx) m x s z.
        FINITE t /\ ~(t = {}) /\ (!a. f a IN t) /\
        x IN tr_schanuel_tensor_price_set_pow k
               (IMAGE (tr_schanuel_tensor_price_obj_map k f) U) m /\
        s IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k s SUBSET t /\
        z IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k z SUBSET t /\
        tr_schanuel_tensor_price_obj_res k
          (tr_schanuel_tensor_price_obj_mul k s x) z
        ==> tr_schanuel_tensor_price_asymptotic_span k z
              (tr_schanuel_tensor_price_set_mul k {s}
                 (tr_schanuel_tensor_price_set_pow k
                    (IMAGE (tr_schanuel_tensor_price_obj_map k f) V) m))`;;

let tr_schanuel_tensor_price_live = new_definition
 `tr_schanuel_tensor_price_live (k:A ring) (U:(S)layout#(idx->A)->bool) <=>
    ?x. x IN U /\ ~(x = tr_schanuel_tensor_price_obj_zero k)`;;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_PRODUCT = prove
 (`!(k:A ring) (f:S->S') (J:B->bool) (w:B->(S)layout#(idx->A)).
        FINITE J /\ (!i. i IN J ==> w i IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_obj_map k f
              (tr_schanuel_tensor_price_obj_product k J w) =
            tr_schanuel_tensor_price_obj_product k J
              (\i. tr_schanuel_tensor_price_obj_map k f (w i))`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_POW = prove
 (`!(k:A ring) (f:S->S') (x:(S)layout#(idx->A)) n.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_map k f
              (tr_schanuel_tensor_price_obj_pow k x n) =
            tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_obj_map k f x) n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ONE;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_RING_SUM_BIJ = prove
 (`!(k:A ring) (e:B->C) e' s t (g:C->A).
        (!x. x IN s ==> e x IN t /\ e' (e x) = x) /\
        (!y. y IN t ==> e' y IN s /\ e (e' y) = y)
        ==> ring_sum k t g = ring_sum k s (\x. g (e x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t = IMAGE (e:B->C) s` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[o_DEF]]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_TESTS_ISO = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) c b (L:(S)layout) t
    (L':(S)layout) t'.
        tr_schanuel_tensor_price_raw_iso (L,t) (L',t') /\
        tr_schanuel_tensor_price_tests k As c b L t
        ==> tr_schanuel_tensor_price_tests k As c b L' t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM) MP_TAC) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(idx->A)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wobj")
     (LABEL_TAC "ann"))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` (X_CHOOSE_THEN `e':idx->idx`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!g:idx->A. ring_sum (k:A ring) (tr_tensor_layout_fmt (L':(S)layout)) g =
               ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
                        (\x. g ((e:idx->idx) x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RING_SUM_BIJ THEN
    EXISTS_TAC `e':idx->idx` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\w:idx->A. \y. w ((e':idx->idx) y)) W` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE];
    TRANS_TAC REAL_LE_TRANS `&(CARD(W:(idx->A)->bool))` THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; CARD_IMAGE_LE];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `w:idx->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `tr_schanuel_tensor_price_raw (k:A ring) ((L:(S)layout),(w:idx->A)) /\
      tr_schanuel_tensor_price_raw_obj k (L,w) IN As`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ;
      tr_schanuel_tensor_price_raw_rel; TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO];
    X_GEN_TAC `f':idx->A` THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fann")) THEN
    REMOVE_THEN "ann" (MP_TAC o SPEC `\x. (f':idx->A) ((e:idx->idx) x)`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `w:idx->A` THEN DISCH_TAC THEN
      REMOVE_THEN "fann" (MP_TAC o SPEC `w:idx->A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]]]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_DUAL_BOUND_TICKET = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) c b (L:(S)layout) t.
        tr_schanuel_tensor_price_tests k As c b L t
        ==> tr_schanuel_tensor_price_dual_bound k As c b
              (tr_schanuel_tensor_price_raw_obj k (L,t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_dual_bound] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ]) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_rel] THEN STRIP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_TESTS_ISO;
      TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_SYMM];
    REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
    EXISTS_TAC `{}:(idx->A)->bool` THEN
    ASM_SIMP_TAC[FINITE_EMPTY; CARD_CLAUSES; NOT_IN_EMPTY; RPOW_POS_LT; REAL_LT_IMP_LE;
      REAL_OF_NUM_LT; ARITH; RING_SUM_EQ_0; RING_MUL_RZERO]]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_DUAL_BOUND_MONO = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) Bs c b x.
        As SUBSET Bs /\ tr_schanuel_tensor_price_dual_bound k As c b x
        ==> tr_schanuel_tensor_price_dual_bound k Bs c b x`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_dual_bound; tr_schanuel_tensor_price_tests]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_DUAL_BOUND_MAP = prove
 (`!(k:A ring) (f:S->S') (As:(S)layout#(idx->A)->bool) c b x.
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_dual_bound k As c b x
        ==> tr_schanuel_tensor_price_dual_bound k
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) As) c b
              (tr_schanuel_tensor_price_obj_map k f x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  GEN_REWRITE_TAC RAND_CONV [tr_schanuel_tensor_price_obj_map] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_map] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_DUAL_BOUND_TICKET THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`FST(x:(S)layout#(idx->A))`; `SND(x:(S)layout#(idx->A))`] o
   REWRITE_RULE[tr_schanuel_tensor_price_dual_bound]) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_tests; TR_TENSOR_LAYOUT_REL_MAP] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_REL_MAP;
    IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ; tr_schanuel_tensor_price_raw_map]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_WORDS_MAP = prove
 (`!(k:A ring) (f:S->S') (Al:num#((S)layout#(idx->A))->bool) n.
        (!p. p IN Al ==> SND p IN tr_schanuel_tensor_price_obj k)
        ==> IMAGE (tr_schanuel_tensor_price_obj_map k f)
                  (tr_schanuel_tensor_price_words k Al n) SUBSET
            tr_schanuel_tensor_price_words k
              (IMAGE (\p. FST p,tr_schanuel_tensor_price_obj_map k f (SND p))
                     Al) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
    tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
  ASM_SMT_TAC[IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_PRODUCT]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_PACKETS_MAP = prove
 (`!(k:A ring) (f:S->S') (U:(S)layout#(idx->A)->bool).
        U SUBSET tr_schanuel_tensor_price_obj k
        ==> IMAGE (\p. FST p,tr_schanuel_tensor_price_obj_map k f (SND p))
                  (tr_schanuel_tensor_price_packets k U) SUBSET
            tr_schanuel_tensor_price_packets k
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) U)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `p:num#((S)layout#(idx->A))` THEN
  REWRITE_TAC[tr_schanuel_tensor_price_packets; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:(S)layout#(idx->A)` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN] THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->S')
                (y:(S)layout#(idx->A))` THEN
  SUBGOAL_THEN `(y:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE] THEN
    ASM SET_TAC[];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MAP]]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_MAP = prove
 (`!(k:A ring) (f:S->S') (x:(S)layout#(idx->A)) U.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        U SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_span k x U
        ==> tr_schanuel_tensor_price_asymptotic_span k
              (tr_schanuel_tensor_price_obj_map k f x)
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) U)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_span] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `e:real`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Al:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `N:num`)))) THEN
  EXISTS_TAC `IMAGE (\p. FST p,tr_schanuel_tensor_price_obj_map (k:A ring)
                       (f:S->S') (SND p))
                    (Al:num#((S)layout#(idx->A))->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IMAGE_SUBSET; TR_SCHANUEL_TENSOR_PRICE_BASIC_PACKETS_MAP];
    ALL_TAC] THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_POW] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_DUAL_BOUND_MONO THEN
  EXISTS_TAC
   `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->S'))
          (tr_schanuel_tensor_price_words k
             (Al:num#((S)layout#(idx->A))->bool) n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_WORDS_MAP THEN
    X_GEN_TAC `p:num#((S)layout#(idx->A))` THEN DISCH_TAC THEN
    SUBGOAL_THEN `p IN tr_schanuel_tensor_price_packets (k:A ring)
                         (U:(S)layout#(idx->A)->bool)`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SIMP_TAC[tr_schanuel_tensor_price_packets; IN_ELIM_THM];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_DUAL_BOUND_MAP THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN]]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_RETRACT = prove
 (`!(k:A ring) (i:S->S') (g:S'->S) t x.
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET t /\
        (!a. a IN t ==> g (i a) = a)
        ==> tr_schanuel_tensor_price_obj_map k g
              (tr_schanuel_tensor_price_obj_map k i x) = x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_AT = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V (t:T->bool) (f:S->T) m x s z.
        field k /\
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_order k U V /\
        FINITE t /\ ~(t = {}) /\ (!a. f a IN t) /\
        x IN tr_schanuel_tensor_price_set_pow k
               (IMAGE (tr_schanuel_tensor_price_obj_map k f) U) m /\
        s IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k s SUBSET t /\
        z IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k z SUBSET t /\
        tr_schanuel_tensor_price_obj_res k
          (tr_schanuel_tensor_price_obj_mul k s x) z
        ==> tr_schanuel_tensor_price_asymptotic_span k z
              (tr_schanuel_tensor_price_set_mul k {s}
                 (tr_schanuel_tensor_price_set_pow k
                    (IMAGE (tr_schanuel_tensor_price_obj_map k f) V) m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_SENSOR_TWO_IDX_CODE_LEMMA) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:T->idx` (X_CHOOSE_TAC `g:idx->T`)) THEN
  ABBREV_TAC `FU = IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->T))
                         (U:(S)layout#(idx->A)->bool)` THEN
  ABBREV_TAC `FV = IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->T))
                         (V:(S)layout#(idx->A)->bool)` THEN
  SUBGOAL_THEN
   `(FU:(T)layout#(idx->A)->bool) SUBSET tr_schanuel_tensor_price_obj k /\
    (FV:(T)layout#(idx->A)->bool) SUBSET tr_schanuel_tensor_price_obj k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["FU"; "FV"] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_asymptotic_span (k:A ring)
      (tr_schanuel_tensor_price_obj_map k (i:T->idx) z)
      (tr_schanuel_tensor_price_set_mul k
         {tr_schanuel_tensor_price_obj_map k i s}
         (tr_schanuel_tensor_price_set_pow k
            (IMAGE (tr_schanuel_tensor_price_obj_map k i)
                   (FV:(T)layout#(idx->A)->bool)) m))`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`IMAGE (i:T->idx) t`; `\a:S. (i:T->idx) ((f:S->T) a)`; `m:num`;
      `tr_schanuel_tensor_price_obj_map (k:A ring) (i:T->idx) x`;
      `tr_schanuel_tensor_price_obj_map (k:A ring) (i:T->idx) s`;
      `tr_schanuel_tensor_price_obj_map (k:A ring) (i:T->idx) z`] o
     REWRITE_RULE[tr_schanuel_tensor_price_asymptotic_order]) THEN
    SUBGOAL_THEN
     `!W:(S)layout#(idx->A)->bool.
        IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring)
                (\a:S. (i:T->idx) ((f:S->T) a))) W =
        IMAGE (tr_schanuel_tensor_price_obj_map k i)
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) W)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP;
                  ETA_AX];
      ALL_TAC] THEN
    ASM_SMT_TAC[FINITE_IMAGE; FUN_IN_IMAGE;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP;
      IMAGE_SUBSET; TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MAP;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN (FV:(T)layout#(idx->A)->bool)
        ==> tr_schanuel_tensor_price_obj_map (k:A ring) (g:idx->T)
              (tr_schanuel_tensor_price_obj_map k (i:T->idx) y) = y`
  ASSUME_TAC THENL
   [EXPAND_TAC "FV" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `v:(S)layout#(idx->A)` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_RETRACT THEN
    EXISTS_TAC `t:T->bool` THEN
    SUBGOAL_THEN `(v:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
                 TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (g:idx->T))
      (IMAGE (tr_schanuel_tensor_price_obj_map k (i:T->idx))
             (FV:(T)layout#(idx->A)->bool)) = FV`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_map (k:A ring) (g:idx->T)
      (tr_schanuel_tensor_price_obj_map k (i:T->idx) s) = s /\
    tr_schanuel_tensor_price_obj_map (k:A ring) (g:idx->T)
      (tr_schanuel_tensor_price_obj_map k (i:T->idx) z) = z`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_RETRACT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o ISPEC `g:idx->T` o MATCH_MP (REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
   TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_MAP)) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_IMAGE;
               TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE;
               SING_SUBSET; IMAGE_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Log prices.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_is_price = new_definition
 `tr_schanuel_tensor_price_is_price (k:A ring) (p:(S)layout#(idx->A)->real) <=>
    field k /\
    p IN EXTENSIONAL (tr_schanuel_tensor_price_obj k) /\
    p (tr_schanuel_tensor_price_obj_zero k) = &0 /\
    (!x. x IN tr_schanuel_tensor_price_obj k ==> &0 <= p x) /\
    (!x y. x IN tr_schanuel_tensor_price_obj k /\
           y IN tr_schanuel_tensor_price_obj k /\
           ~(x = tr_schanuel_tensor_price_obj_zero k) /\
           ~(y = tr_schanuel_tensor_price_obj_zero k)
           ==> p (tr_schanuel_tensor_price_obj_mul k x y) = p x + p y) /\
    (!x y. x IN tr_schanuel_tensor_price_obj k /\
           y IN tr_schanuel_tensor_price_obj k /\
           tr_schanuel_tensor_price_obj_res k x y
           ==> p y <= p x) /\
    (!x V. x IN tr_schanuel_tensor_price_obj k /\
           V SUBSET tr_schanuel_tensor_price_obj k /\
           FINITE V /\ tr_schanuel_tensor_price_live k V /\
           tr_schanuel_tensor_price_asymptotic_order k {x} V
           ==> ?y. y IN V /\ p x <= p y)`;;

let tr_schanuel_tensor_price_price = new_definition
 `tr_schanuel_tensor_price_price (k:A ring) =
    {p:(S)layout#(idx->A)->real | tr_schanuel_tensor_price_is_price k p}`;;

let tr_schanuel_tensor_price_price_topology = new_definition
 `tr_schanuel_tensor_price_price_topology (k:A ring) =
    subtopology
      (product_topology (tr_schanuel_tensor_price_obj k)
                        (\x:(S)layout#(idx->A). euclideanreal))
      (tr_schanuel_tensor_price_price k)`;;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        p IN tr_schanuel_tensor_price_price k <=>
        tr_schanuel_tensor_price_is_price k p`,
  REWRITE_TAC[tr_schanuel_tensor_price_price; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_EXT = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) q.
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_is_price k q /\
        (!x. x IN tr_schanuel_tensor_price_obj k ==> p x = q x)
        ==> p = q`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_is_price; EXTENSIONAL_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p
        ==> p (tr_schanuel_tensor_price_obj_zero k) = &0`,
  SIMP_TAC[tr_schanuel_tensor_price_is_price]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k
        ==> &0 <= p x`,
  SIMP_TAC[tr_schanuel_tensor_price_is_price]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        ~(y = tr_schanuel_tensor_price_obj_zero k)
        ==> p (tr_schanuel_tensor_price_obj_mul k x y) = p x + p y`,
  SIMP_TAC[tr_schanuel_tensor_price_is_price]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_RES = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k x y
        ==> p y <= p x`,
  SIMP_TAC[tr_schanuel_tensor_price_is_price]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_TX = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x V.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        FINITE V /\ tr_schanuel_tensor_price_live k V /\
        tr_schanuel_tensor_price_asymptotic_order k {x} V
        ==> ?y. y IN V /\ p x <= p y`,
  SIMP_TAC[tr_schanuel_tensor_price_is_price]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p
        ==> p (tr_schanuel_tensor_price_obj_one k) = &0`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_is_price; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k
        ==> p (tr_schanuel_tensor_price_obj_mul k x y) <= p x + p y`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) n.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> ~(tr_schanuel_tensor_price_obj_pow k x n =
              tr_schanuel_tensor_price_obj_zero k)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p ==> field k`,
  SIMP_TAC[tr_schanuel_tensor_price_is_price]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_POW = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x n.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k
        ==> p (tr_schanuel_tensor_price_obj_pow k x n) = &n * p x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_PRODUCT_NE_ZERO = prove
 (`!(k:A ring) (J:B->bool) (w:B->(S)layout#(idx->A)).
        field k /\ FINITE J /\
        (!i. i IN J ==> w i IN tr_schanuel_tensor_price_obj k /\
                        ~(w i = tr_schanuel_tensor_price_obj_zero k))
        ==> ~(tr_schanuel_tensor_price_obj_product k J w =
              tr_schanuel_tensor_price_obj_zero k)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PROD = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (s:B->bool) f.
        tr_schanuel_tensor_price_is_price k p /\ FINITE s /\
        (!i. i IN s
             ==> f i IN tr_schanuel_tensor_price_obj k /\
                 ~(f i = tr_schanuel_tensor_price_obj_zero k))
        ==> p (tr_schanuel_tensor_price_obj_product k s f) = sum s (\i. p (f i))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD; FINITE_INDUCT_STRONG;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY; SUM_CLAUSES;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_PRODUCT_NE_ZERO;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PROD_LE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (s:B->bool) f.
        tr_schanuel_tensor_price_is_price k p /\ FINITE s /\
        (!i. i IN s ==> f i IN tr_schanuel_tensor_price_obj k)
        ==> p (tr_schanuel_tensor_price_obj_product k s f) <= sum s (\i. p (f i))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY; SUM_CLAUSES;
               TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE; REAL_LE_REFL] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `J:B->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `f:B->(S)layout#(idx->A)` THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT] THEN
  TRANS_TAC REAL_LE_TRANS
   `(p:(S)layout#(idx->A)->real) (f(a:B)) +
    p (tr_schanuel_tensor_price_obj_product k J f)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN; REAL_LE_LADD]);;

(* ------------------------------------------------------------------------- *)
(* Wire distance, width and exponential units.                               *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_price_d = new_definition
 `tr_schanuel_tensor_price_price_d (k:A ring) (p:(S)layout#(idx->A)->real)
                                   (a:S) (b:S) =
    p (tr_schanuel_tensor_price_raw_obj k
         (tr_schanuel_tensor_price_raw_edge k a b (ixnums 2)))`;;

let tr_schanuel_tensor_price_price_width = new_definition
 `tr_schanuel_tensor_price_price_width (k:A ring) (p:(S)layout#(idx->A)->real)
                                       (J:B->bool) (g:B->S) =
    p (tr_schanuel_tensor_price_raw_obj k
         (tr_schanuel_tensor_price_raw_label k J g (ixnums 2)))`;;

let tr_schanuel_tensor_price_price_rho = new_definition
 `tr_schanuel_tensor_price_price_rho (k:A ring) (p:(S)layout#(idx->A)->real) x =
    if x = tr_schanuel_tensor_price_obj_zero k then &0 else &2 rpow p x`;;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x.
        &0 <= tr_schanuel_tensor_price_price_rho k p x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_rho] THEN
  COND_CASES_TAC THEN
  SIMP_TAC[REAL_LE_REFL; RPOW_POS_LT; REAL_LT_IMP_LE; REAL_OF_NUM_LT; ARITH]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_price_rho k p
          (tr_schanuel_tensor_price_obj_zero k) = &0`,
  REWRITE_TAC[tr_schanuel_tensor_price_price_rho]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x.
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> tr_schanuel_tensor_price_price_rho k p x = &2 rpow p x`,
  SIMP_TAC[tr_schanuel_tensor_price_price_rho]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_MUL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_obj_mul k x y) =
            tr_schanuel_tensor_price_price_rho k p x *
            tr_schanuel_tensor_price_price_rho k p y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_price_rho;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO] THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
  ASM_CASES_TAC `y = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL; RPOW_ADD;
               REAL_OF_NUM_LT; ARITH]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_RES = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k x y
        ==> tr_schanuel_tensor_price_price_rho k p y <=
            tr_schanuel_tensor_price_price_rho k p x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; RPOW_MONO_LE;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_RES]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ONE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p
        ==> tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_obj_one k) = &1`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE; RPOW_0]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_PROD = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (s:B->bool) f.
        tr_schanuel_tensor_price_is_price k p /\ FINITE s /\
        (!i. i IN s ==> f i IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_obj_product k s f) =
            product s (\i. tr_schanuel_tensor_price_price_rho k p (f i))`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY;
    PRODUCT_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ONE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Changing the sites and the scale.                                         *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MAP = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V (f:S->S').
        tr_schanuel_tensor_price_asymptotic_order k U V
        ==> tr_schanuel_tensor_price_asymptotic_order k
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) U)
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) V)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_order] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`t:idx->bool`; `g:S'->idx`; `m:num`; `x:(idx)layout#(idx->A)`;
    `s:(idx)layout#(idx->A)`; `z:(idx)layout#(idx->A)`] THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP;
              ETA_AX] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_LIVE_MAP = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) (f:S->S').
        U SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k U
        ==> tr_schanuel_tensor_price_live k
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) U)`,
  REWRITE_TAC[tr_schanuel_tensor_price_live; SUBSET; EXISTS_IN_IMAGE] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO]);;

let tr_schanuel_tensor_price_price_pull = new_definition
 `tr_schanuel_tensor_price_price_pull (k:A ring)
     (p:(S')layout#(idx->A)->real) (f:S->S') =
    RESTRICTION (tr_schanuel_tensor_price_obj k)
                (\x:(S)layout#(idx->A). p (tr_schanuel_tensor_price_obj_map k f x))`;;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY = prove
 (`!(k:A ring) (p:(S')layout#(idx->A)->real) (f:S->S') x.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_pull k p f x =
            p (tr_schanuel_tensor_price_obj_map k f x)`,
  SIMP_TAC[tr_schanuel_tensor_price_price_pull; RESTRICTION]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL = prove
 (`!(k:A ring) (p:(S')layout#(idx->A)->real) (f:S->S').
        tr_schanuel_tensor_price_is_price k p
        ==> tr_schanuel_tensor_price_is_price k
              (tr_schanuel_tensor_price_price_pull k p f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [tr_schanuel_tensor_price_is_price]) THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_is_price;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; tr_schanuel_tensor_price_price_pull;
    RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MAP];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->S') x`;
      `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->S')) V`]) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; FINITE_IMAGE;
                 TR_SCHANUEL_TENSOR_PRICE_LIVE_MAP;
                 TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MAP; IMAGE_CLAUSES];
      REWRITE_TAC[EXISTS_IN_IMAGE] THEN ASM_SMT_TAC[RESTRICTION]]]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL_COMP = prove
 (`!(k:A ring) (p:(S'')layout#(idx->A)->real) (f:S->S') (g:S'->S'').
        tr_schanuel_tensor_price_price_pull k p (\s. g (f s)) =
        tr_schanuel_tensor_price_price_pull k
          (tr_schanuel_tensor_price_price_pull k p g) f`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_price_pull; RESTRICTION_EXTENSION; RESTRICTION;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN = prove
 (`!(k:A ring) (a:S) b X.
        tr_schanuel_tensor_price_raw_obj k
          (tr_schanuel_tensor_price_raw_edge k a b X) IN
        tr_schanuel_tensor_price_obj k`,
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
           TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (f:S'->S) a b.
        tr_schanuel_tensor_price_price_d k
          (tr_schanuel_tensor_price_price_pull k p f) a b =
        tr_schanuel_tensor_price_price_d k p (f a) (f b)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_price_d; TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_EDGE; TR_BASIC_FINITE_IXNUMS]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN = prove
 (`!(k:A ring) (J:B->bool) (g:B->S) X.
        tr_schanuel_tensor_price_raw_obj k
          (tr_schanuel_tensor_price_raw_label k J g X) IN
        tr_schanuel_tensor_price_obj k`,
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
           TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_PULL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (f:S'->S) (J:B->bool) g.
        FINITE J
        ==> tr_schanuel_tensor_price_price_width k
              (tr_schanuel_tensor_price_price_pull k p f) J g =
            tr_schanuel_tensor_price_price_width k p J (\i. f (g i))`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_price_width;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_LABEL;
    TR_BASIC_FINITE_IXNUMS]);;

let tr_schanuel_tensor_price_price_scale = new_definition
 `tr_schanuel_tensor_price_price_scale (k:A ring)
     (p:(S)layout#(idx->A)->real) (c:real) =
    RESTRICTION (tr_schanuel_tensor_price_obj k) (\x. c * p x)`;;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) c x.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_scale k p c x = c * p x`,
  SIMP_TAC[tr_schanuel_tensor_price_price_scale; RESTRICTION]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_SCALE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) c.
        tr_schanuel_tensor_price_is_price k p /\ &0 <= c
        ==> tr_schanuel_tensor_price_is_price k
              (tr_schanuel_tensor_price_price_scale k p c)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_is_price;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY; TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; REAL_LE_LMUL;
      tr_schanuel_tensor_price_price_scale; RESTRICTION_IN_EXTENSIONAL]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SCALE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) c a b.
        tr_schanuel_tensor_price_price_d k
          (tr_schanuel_tensor_price_price_scale k p c) a b =
        c * tr_schanuel_tensor_price_price_d k p a b`,
  SIMP_TAC[tr_schanuel_tensor_price_price_d;
           TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY;
           TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_SCALE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) c (J:B->bool) g.
        tr_schanuel_tensor_price_price_width k
          (tr_schanuel_tensor_price_price_scale k p c) J g =
        c * tr_schanuel_tensor_price_price_width k p J g`,
  SIMP_TAC[tr_schanuel_tensor_price_price_width;
           TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY;
           TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN]);;

let tr_schanuel_tensor_price_zero_price = new_definition
 `tr_schanuel_tensor_price_zero_price (k:A ring) =
    RESTRICTION (tr_schanuel_tensor_price_obj k)
                (\x:(S)layout#(idx->A). &0)`;;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_ZERO_APPLY = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_zero_price k x = &0`,
  SIMP_TAC[tr_schanuel_tensor_price_zero_price; RESTRICTION]);;

let TR_SCHANUEL_TENSOR_PRICE_ZERO_PRICE = prove
 (`!k:A ring.
        field k
        ==> tr_schanuel_tensor_price_is_price k
              (tr_schanuel_tensor_price_zero_price k:(S)layout#(idx->A)->real)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_is_price; TR_SCHANUEL_TENSOR_PRICE_BASIC_ZERO_APPLY;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
    tr_schanuel_tensor_price_zero_price;
    RESTRICTION_IN_EXTENSIONAL; tr_schanuel_tensor_price_live]);;

(* ------------------------------------------------------------------------- *)
(* Pointwise topology.                                                       *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_BASIC_PROJ = prove
 (`!(s:B->bool) a.
        a IN s
        ==> continuous_map (product_topology s (\x. euclideanreal),
                            euclideanreal) (\p. p a)`,
  ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        continuous_map (tr_schanuel_tensor_price_price_topology k,euclideanreal)
                       (\p:(S)layout#(idx->A)->real. p x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_topology] THEN
  ASM_CASES_TAC `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; TR_SCHANUEL_TENSOR_PRICE_BASIC_PROJ];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\p:(S)layout#(idx->A)->real. (ARB:real)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV;
      TOPSPACE_SUBTOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY; IN_INTER; IN_CARTESIAN_PRODUCT;
      EXTENSIONAL; IN_ELIM_THM]]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_D = prove
 (`!(k:A ring) (a:S) b.
        continuous_map (tr_schanuel_tensor_price_price_topology k,euclideanreal)
                       (\p:(S)layout#(idx->A)->real.
                            tr_schanuel_tensor_price_price_d k p a b)`,
  REWRITE_TAC[tr_schanuel_tensor_price_price_d;
              TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_HAUSDORFF = prove
 (`!k:A ring.
        hausdorff_space
          (tr_schanuel_tensor_price_price_topology k:
             ((S)layout#(idx->A)->real)topology)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_price_topology; HAUSDORFF_SPACE_SUBTOPOLOGY;
    HAUSDORFF_SPACE_PRODUCT_TOPOLOGY; HAUSDORFF_SPACE_EUCLIDEANREAL]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_FORALL = prove
 (`!top (P:B->A->bool).
        (!i. closed_in top {x | x IN topspace top /\ P i x})
        ==> closed_in top {x | x IN topspace top /\ !i. P i x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN topspace top /\ !i. (P:B->A->bool) i x} =
    INTERS {{x | x IN topspace top /\ P i x} | i IN (:B)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[];
    MATCH_MP_TAC CLOSED_IN_INTERS THEN
    ASM_SMT_TAC[]]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_IMP = prove
 (`!top b (Q:A->bool).
        (b ==> closed_in top {x | x IN topspace top /\ Q x})
        ==> closed_in top {x | x IN topspace top /\ (b ==> Q x)}`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SET_RULE `{x:A | x IN s} = s`; CLOSED_IN_TOPSPACE]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_CONJ = prove
 (`!top (P:A->bool) Q.
        closed_in top {x | x IN topspace top /\ P x} /\
        closed_in top {x | x IN topspace top /\ Q x}
        ==> closed_in top {x | x IN topspace top /\ P x /\ Q x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN topspace top /\ (P:A->bool) x /\ Q x} =
    {x | x IN topspace top /\ P x} INTER {x | x IN topspace top /\ Q x}`
  SUBST1_TAC THENL [SET_TAC[]; ASM_SIMP_TAC[CLOSED_IN_INTER]]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_PREIMAGE = prove
 (`!top (g:A->real) c.
        continuous_map (top,euclideanreal) g /\ real_closed c
        ==> closed_in top {x | x IN topspace top /\ g x IN c}`,
  ASM_SIMP_TAC[CLOSED_IN_CONTINUOUS_MAP_PREIMAGE; REAL_CLOSED_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_CLOSED = prove
 (`!k:A ring.
        closed_in (product_topology (tr_schanuel_tensor_price_obj k)
                                    (\x:(S)layout#(idx->A). euclideanreal))
                  (tr_schanuel_tensor_price_price k)`,
  GEN_TAC THEN
  ABBREV_TAC `P = product_topology (tr_schanuel_tensor_price_obj (k:A ring))
                    (\x:(S)layout#(idx->A). euclideanreal)` THEN
  ASM_CASES_TAC `field(k:A ring)` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[CLOSED_IN_EMPTY; tr_schanuel_tensor_price_price;
      tr_schanuel_tensor_price_is_price; EMPTY_GSPEC]] THEN
  SUBGOAL_THEN
   `!a. a IN tr_schanuel_tensor_price_obj k
        ==> continuous_map (P,euclideanreal)
              (\p:(S)layout#(idx->A)->real. p a)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PROJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:(S)layout#(idx->A)->real.
        p IN EXTENSIONAL (tr_schanuel_tensor_price_obj (k:A ring)) <=>
        p IN topspace P`
  (fun th -> ASM_REWRITE_TAC[tr_schanuel_tensor_price_price;
                             tr_schanuel_tensor_price_is_price; th]) THENL
   [ASM_SMT_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEANREAL;
     IN_CARTESIAN_PRODUCT; IN];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_CONJ THEN
         CONJ_TAC) THEN
  REPEAT(MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_FORALL THEN
         GEN_TAC) THEN
  TRY(MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_IMP THEN
      STRIP_TAC) THENL
   [ONCE_REWRITE_TAC[SET_RULE `(a:real) = b <=> a IN {b}`] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_PREIMAGE THEN
    ASM_SIMP_TAC[REAL_CLOSED_SING; TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN];
    ONCE_REWRITE_TAC[prove(`!a:real. &0 <= a <=> a IN {x | x >= &0}`,
      REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC)] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_PREIMAGE THEN
    ASM_SIMP_TAC[REAL_CLOSED_HALFSPACE_GE];
    ONCE_REWRITE_TAC[prove(`!a b c:real. a = b + c <=> a - (b + c) IN {&0}`,
      REWRITE_TAC[IN_SING] THEN REAL_ARITH_TAC)] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_PREIMAGE THEN
    ASM_SIMP_TAC[REAL_CLOSED_SING; CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_REAL_ADD;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN];
    ONCE_REWRITE_TAC[prove(`!a b:real. a <= b <=> b - a IN {x | x >= &0}`,
      REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC)] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_PREIMAGE THEN
    ASM_SIMP_TAC[REAL_CLOSED_HALFSPACE_GE; CONTINUOUS_MAP_REAL_SUB];
    SUBGOAL_THEN
     `{p | p IN topspace P /\ ?y. y IN V /\ p x <= p y} =
      UNIONS {{p:(S)layout#(idx->A)->real |
                 p IN topspace P /\ (p y - p x) IN {r | r >= &0}} |
              y IN V}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM;
        REAL_ARITH `a:real <= b <=> b - a >= &0`] THEN MESON_TAC[];
      MATCH_MP_TAC CLOSED_IN_UNIONS THEN
      ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_PREIMAGE;
        REAL_CLOSED_HALFSPACE_GE; CONTINUOUS_MAP_REAL_SUB]]]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT_OF = prove
 (`!(k:A ring) (E:((S)layout#(idx->A)->real)->bool).
        closed_in (tr_schanuel_tensor_price_price_topology k) E /\
        (!x. x IN tr_schanuel_tensor_price_obj k
             ==> ?M. !p. p IN E ==> p x <= M)
        ==> compact_in (tr_schanuel_tensor_price_price_topology k) E`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `M:(S)layout#(idx->A)->real`)) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_price_topology; COMPACT_IN_SUBTOPOLOGY] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CLOSED_IN_SUBSET) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_price_topology; TOPSPACE_SUBTOPOLOGY;
              SUBSET_INTER] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `cartesian_product (tr_schanuel_tensor_price_obj (k:A ring))
                (\x:(S)layout#(idx->A). real_interval[&0,M x])` THEN
  ASM_SMT_TAC[COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL;
    IN_CARTESIAN_PRODUCT; IN_REAL_INTERVAL; TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC;
    tr_schanuel_tensor_price_is_price; IN; CLOSED_IN_TRANS_FULL;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_CLOSED; tr_schanuel_tensor_price_price_topology]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas. The theorem TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES stands in      *)
(* Tensor/tr_schanuel_tensor_price_labels.ml.                                *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_SUPP_ONE = prove
 (`!k:A ring.
        tr_schanuel_tensor_price_obj_supp k
          (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)) = {}`,
  GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_obj_one] THEN
  ASM_CASES_TAC
   `tr_schanuel_tensor_price_raw_obj (k:A ring)
      (tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A)) =
    tr_schanuel_tensor_price_obj_zero k` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ; tr_schanuel_tensor_price_raw_one;
    tr_tensor_layout_supp] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_SUBSINGLE; FINITE_SING]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_FIX = prove
 (`!(k:A ring) (f:S->S) x.
        x IN tr_schanuel_tensor_price_obj k /\
        (!a. a IN tr_schanuel_tensor_price_obj_supp k x ==> f a = a)
        ==> tr_schanuel_tensor_price_obj_map k f x = x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_ONE = prove
 (`!(k:A ring) (W:(S)layout#(idx->A)->bool).
        W SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_mul k {tr_schanuel_tensor_price_obj_one k} W =
            W`,
  REWRITE_TAC[SUBSET; EXTENSION; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; IN_SING] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) a b.
        tr_schanuel_tensor_price_is_price k p
        ==> &0 <= tr_schanuel_tensor_price_price_d k p a b`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_price_d; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (J:B->bool) g.
        tr_schanuel_tensor_price_is_price k p
        ==> &0 <= tr_schanuel_tensor_price_price_width k p J g`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_price_width; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR = prove
 (`!(k:A ring) (L:(S)layout) (f:idx->A) g.
        (!x. x IN tr_tensor_layout_fmt L ==> f x = g x)
        ==> tr_schanuel_tensor_price_raw_obj k (L,f) =
            tr_schanuel_tensor_price_raw_obj k (L,g)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; tr_schanuel_tensor_price_raw_rel;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO; TR_TENSOR_LAYOUT_LOCAL_ID]);;
