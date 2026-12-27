(* ========================================================================= *)
(* From a cold price with the product formula and an extending arena to a    *)
(* Gauss system with a core (BEAL_GAUSS_CORE_OF_PRICES): compact boxes of    *)
(* good lifts cover the thermal samples above every finite place; the        *)
(* product formula for the samples (BEAL_GAUSS_DESCEND) makes the family of  *)
(* charges of the integral constant tensors weakly feasible, so              *)
(* BEAL_MEAN_SOLVE gives means on the boxes with the product formula in      *)
(* mean; the cold price is lifted exactly by a point of a box (a compactness *)
(* argument).                                                                *)
(*                                                                           *)
(*   :beal_gtest                   a test: the triple r = (L,T,M)            *)
(*   beal_gauss_test_l r, _t r, _m r                                         *)
(*                                 its components                            *)
(*   beal_gauss_test k ka i r      validity (BEAL_GAUSS_TEST_INT)            *)
(*   beal_gauss_unit_test ka i     the tensor 1 on a one-point format, with  *)
(*                                 the bound 0                               *)
(*   beal_gauss_test_prod ka r q   the tensor product of two tests           *)
(*   beal_gauss_box_loss H a b r s                                           *)
(*                                 the loss of a test at a point of a box    *)
(*                                 (BEAL_GAUSS_BOX_NONNEG, _CONTINUOUS_LOSS, *)
(*                                 _LOSS_PROD)                               *)
(*   beal_gauss_box_base k a b i v t                                         *)
(*                                 the points of the box have the absolute   *)
(*                                 value of v at temperature t on the base   *)
(*                                 field (BEAL_GAUSS_BOX_SLICE)              *)
(*   beal_gauss_charge k H a t b r V s                                       *)
(*                                 the product formula defect of a test at   *)
(*                                 a point of the product of the boxes       *)
(*                                 (BEAL_GAUSS_CHARGE_MONO, _PROD, _WITNESS) *)
(*   beal_gauss_pf_mean k ka H a i t b M                                     *)
(*                                 the product formula in mean               *)
(*                                 (BEAL_GAUSS_PF_MEAN, BEAL_GAUSS_THERMAL)  *)
(*   beal_gauss_exact ka H a p     the price p lifts the cold price exactly  *)
(*                                 on integral constant tensors              *)
(*                                 (BEAL_GAUSS_COLD, BEAL_GAUSS_EXACT_AV)    *)
(*                                                                           *)
(* Encoding (fields, arenas, prices, boxes as in Beal/beal_gauss_box.ml).    *)
(* - A cold price is H with rh_cold_price ka H; its product formula is       *)
(*   rh_cold_price_product_formula ka H                                      *)
(*   (Tensor/rh_price_product_formula.ml); the hypotheses on the base field  *)
(*   are those of the box file; an arena is a with beal_gauss_arena ka kb a. *)
(* - A test (a layout, a nonzero integral tensor T on its format, an         *)
(*   archimedean bound M of it) is the triple r = (L,T,M) : beal_gtest; the  *)
(*   format of the layout is finite (TR_TENSOR_LAYOUT_FINITE); the three     *)
(*   conditions are the conjuncts of beal_gauss_test k ka i r. That T is not *)
(*   zero is existential on the format; M is a function on K->complex of     *)
(*   which the values at the elements of complex_embeddings k matter         *)
(*   (beal_gauss_arch).                                                      *)
(* - beal_gauss_unit_test: the one-point format is {ixunit}, with the layout *)
(*   tr_tensor_layout_atom (vec 0) {ixunit}. beal_gauss_test_prod: the       *)
(*   product layout, tr_tensor_tmul ka of the tensors, the sum of the        *)
(*   bounds.                                                                 *)
(* - A family of boxes over the finite places is b:(K->bool)->beal_gbox with *)
(*   beal_gauss_box ka kb H a (b v) at the places v IN                       *)
(*   tr_arith_fin_place k; a point of the product of the boxes is            *)
(*   s:(K->bool)->W with s v IN beal_gauss_box_omega (b v) at the places     *)
(*   (the values elsewhere do not matter: the charge reads s on V only); a   *)
(*   family of means is M:(K->bool)->(W->real)->real with                    *)
(*   beal_mean (beal_gauss_box_omega (b v)) (M v), and regularity is         *)
(*   beal_mean_regular (beal_gauss_box_top (b v)) (M v).                     *)
(* - A finite set V of finite places is a finite subset of                   *)
(*   tr_arith_fin_place k; the weight of the place v is                      *)
(*   tr_arith_place_weight k (INR v); the expectation over the complex       *)
(*   embeddings is the sum over complex_embeddings k divided by its cardinal *)
(*   (as in beal_gauss_core); the absolute value of v at temperature t is    *)
(*   tr_arith_fin_place_abv k v x rpow t.                                    *)
(* - Existence statements name the type of the samples: the boxes of         *)
(*   BEAL_GAUSS_THERMAL are boxes of codes, W = beal_gcode                   *)
(*   (BEAL_GAUSS_EXISTS_BOX; BEAL_GAUSS_BOX_SLICE keeps the type: a          *)
(*   subtopology), and the system of BEAL_GAUSS_CORE_OF_PRICES has the arena *)
(*   field B of the given arena and the samples W = beal_gcode over B.       *)
(* - Typing is explicit: the fields, rh_cold_price ka H, the arena, the      *)
(*   homomorphism i, boxes and points at the finite places, FINITE V and     *)
(*   V SUBSET tr_arith_fin_place k.                                          *)
(* - BEAL_GAUSS_CHARGE_MONO: the two sets of places are V, V' (W is the type *)
(*   variable of the samples in this file).                                  *)
(* - BEAL_GAUSS_CORE_OF_PRICES: characteristic zero of the arena field is    *)
(*   ring_char kb = 0; the conclusion is the typing                          *)
(*   beal_gauss_system k ka i S with the core.                               *)
(* BEAL_GAUSS_UNIT_TEST and BEAL_GAUSS_TEST_PROD: the unit test and the      *)
(* product of two tests are tests; BEAL_GAUSS_TEST_PROD_CLAUSES: the         *)
(* components of a product.                                                  *)
(* Inputs: Beal/beal_gauss_box.ml (boxes, beal_gauss_box_covers,             *)
(* BEAL_GAUSS_EXISTS_BOX, BEAL_GAUSS_DENOMINATOR; through it                 *)
(* Beal/beal_gauss_core.ml, Beal/beal_gauss_lift.ml,                         *)
(* Beal/beal_gauss_system.ml), Beal/beal_gauss_descent.ml                    *)
(* (BEAL_GAUSS_DESCEND, BEAL_GAUSS_EXISTS_ARCH), Beal/beal_mean_solve.ml     *)
(* (BEAL_MEAN_SOLVE; through it Beal/beal_mean_basic.ml);                    *)
(* Beal/beal_mean_regular.ml through Beal/beal_gauss_core.ml                 *)
(* (beal_mean_regular, BEAL_MEAN_EXISTS_REGULAR,                             *)
(* BEAL_MEAN_BDD_OF_CONTINUOUS); Tensor/rh_price_basic.ml,                   *)
(* Tensor/rh_price_soft.ml, Tensor/tr_arith_place_product.ml through the     *)
(* prelude. Lemmas of the proofs: BEAL_GAUSS_MEAN_FORMULA_EMB, _LAB_FLEX,    *)
(* _REAL_CONGR, _REAL_ZERO, _SUBBOX, _WEIGHT_POS, _MEAN_CHARGE, _CHARGE_BDD, *)
(* _FIN_PLACE, _COLD_POINT, _COLD_DIRECTED, _EXACT_ONE, _EXACT_HOM.          *)
(* Proofs: BEAL_GAUSS_PF_MEAN bounds a charge on the product of the boxes    *)
(* box by box (BEAL_MEAN_BDD_OF_CONTINUOUS on each box) and needs no         *)
(* topology on the product; BEAL_GAUSS_COLD takes the limit t -> 0+ by one   *)
(* explicit temperature and gets the common point of the closed sets from    *)
(* the finite intersection property with products of tests                   *)
(* (COMPACT_SPACE_FIP).                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 42 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_box.ml";;
needs "Beal/beal_gauss_descent.ml";;
needs "Beal/beal_mean_solve.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tests: the triples (L,T,M). Type variables: K the number field, A the     *)
(* base field.                                                               *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_gtest",
 `:(real^2)layout#(idx->A)#((K->complex)->real)`);;

let beal_gauss_test_l = new_definition
 `beal_gauss_test_l (r:beal_gtest) = FST r`;;

let beal_gauss_test_t = new_definition
 `beal_gauss_test_t (r:beal_gtest) = FST(SND r)`;;

let beal_gauss_test_m = new_definition
 `beal_gauss_test_m (r:beal_gtest) = SND(SND r)`;;

(* The three conditions of a test *)
let beal_gauss_test = new_definition
 `beal_gauss_test (k:K ring) (ka:A ring) (i:K->A) (r:beal_gtest) <=>
    (?x. x IN tr_tensor_layout_fmt (beal_gauss_test_l r) /\
         ~(beal_gauss_test_t r x = ring_0 ka)) /\
    (!x. x IN tr_tensor_layout_fmt (beal_gauss_test_l r)
         ==> integral_element (integer_ring,ka) (ring_of_int ka)
                              (beal_gauss_test_t r x)) /\
    beal_gauss_arch k ka (tr_tensor_layout_fmt (beal_gauss_test_l r)) i
                    (beal_gauss_test_t r) (beal_gauss_test_m r)`;;

let BEAL_GAUSS_TEST_INT = prove
 (`!(k:K ring) (ka:A ring) i r x.
        beal_gauss_test k ka i r /\
        x IN tr_tensor_layout_fmt (beal_gauss_test_l r)
        ==> integral_element (integer_ring,ka) (ring_of_int ka)
                             (beal_gauss_test_t r x)`,
  SIMP_TAC[beal_gauss_test]);;

(* The unit test: the tensor 1 on a one-point format, with the bound 0 *)
let beal_gauss_unit_test = new_definition
 `beal_gauss_unit_test (ka:A ring) (i:K->A) =
    ((tr_tensor_layout_atom (vec 0) {ixunit}:(real^2)layout),
     (\x:idx. ring_1 ka),
     (\sg:K->complex. &0))`;;

(* The unit test is a test                                                   *)
let BEAL_GAUSS_UNIT_TEST = prove
 (`!(k:K ring) (ka:A ring) i.
        field ka ==> beal_gauss_test k ka i (beal_gauss_unit_test ka i)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[beal_gauss_test; beal_gauss_unit_test; beal_gauss_test_l;
    beal_gauss_test_t; beal_gauss_test_m; TR_TENSOR_LAYOUT_REL_ATOM; FINITE_SING;
    IN_SING; beal_gauss_arch; SUM_SING] THEN
  ASM_SMT_TAC[field; INTEGRAL_ELEMENT_1; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    RING_HOMOMORPHISM_1; COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX; REAL_EXP_0]);;

(* The tensor product of two tests *)
let beal_gauss_test_prod = new_definition
 `beal_gauss_test_prod (ka:A ring) (r:beal_gtest) (q:beal_gtest) =
    (tr_tensor_layout_prod (beal_gauss_test_l r) (beal_gauss_test_l q),
     tr_tensor_tmul ka (beal_gauss_test_t r) (beal_gauss_test_t q),
     (\sg:K->complex. beal_gauss_test_m r sg + beal_gauss_test_m q sg))`;;

(* The components of a product *)
let BEAL_GAUSS_TEST_PROD_CLAUSES = prove
 (`(!(ka:A ring) (r:beal_gtest) q.
        beal_gauss_test_l (beal_gauss_test_prod ka r q) =
        tr_tensor_layout_prod (beal_gauss_test_l r) (beal_gauss_test_l q)) /\
   (!(ka:A ring) (r:beal_gtest) q.
        beal_gauss_test_t (beal_gauss_test_prod ka r q) =
        tr_tensor_tmul ka (beal_gauss_test_t r) (beal_gauss_test_t q)) /\
   (!(ka:A ring) (r:beal_gtest) q sg.
        beal_gauss_test_m (beal_gauss_test_prod ka r q) sg =
        beal_gauss_test_m r sg + beal_gauss_test_m q sg)`,
  REWRITE_TAC[beal_gauss_test_prod; beal_gauss_test_l; beal_gauss_test_t;
              beal_gauss_test_m]);;

(* The product of two tests is a test (RH_TMUL_NE_ZERO, products of integral *)
(* elements, the l1 norm of a tensor product)                                *)
let BEAL_GAUSS_TEST_PROD = prove
 (`!(k:K ring) (ka:A ring) i r q.
        field ka /\ beal_gauss_test k ka i r /\ beal_gauss_test k ka i q
        ==> beal_gauss_test k ka i (beal_gauss_test_prod ka r q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_gauss_test; BEAL_GAUSS_TEST_PROD_CLAUSES;
    CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD)] THEN
  MAP_EVERY ABBREV_TAC
   [`X = tr_tensor_layout_fmt (beal_gauss_test_l (r:beal_gtest))`;
    `Y = tr_tensor_layout_fmt (beal_gauss_test_l (q:beal_gtest))`;
    `TT = beal_gauss_test_t (r:beal_gtest)`;
    `U = beal_gauss_test_t (q:beal_gtest)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (X:idx->bool) /\ FINITE (Y:idx->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_TMUL_NE_ZERO THEN
    ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_ELEMENT_IN_CARRIER];
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_TENSOR_TMUL_APPLY] THEN
    ASM_SMT_TAC[INTEGRAL_ELEMENT_MUL; RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    REWRITE_TAC[beal_gauss_arch] THEN X_GEN_TAC `sg:A->complex` THEN
    DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `sg:A->complex` o
      GEN_REWRITE_RULE I [beal_gauss_arch])) THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RH_PRICE_ARCH_SUM_IXPROD_LEMMA; TR_TENSOR_TMUL_APPLY;
      BEAL_GAUSS_TEST_PROD_CLAUSES; REAL_EXP_ADD] THEN
    TRANS_TAC REAL_LE_TRANS `sum X (\x. norm ((sg:A->complex) ((TT:idx->A) x))) *
      sum Y (\y. norm (sg ((U:idx->A) y)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_RMUL] THEN ASM_SMT_TAC[REAL_EQ_IMP_LE; SUM_EQ;
       SUM_LMUL; RING_HOMOMORPHISM_MUL; COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL;
         INTEGRAL_ELEMENT_IN_CARRIER];
      ASM_SMT_TAC[REAL_LE_MUL2; SUM_POS_LE; NORM_POS_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* The loss of a test at a point of a box.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_box_loss = new_definition
 `beal_gauss_box_loss (H:plane_price)
                      (a:beal_arena) (b:beal_gbox) (r:beal_gtest) (s:W) =
    rh_flex_price_real H (beal_gauss_test_l r) (beal_gauss_test_t r) -
    rh_flex_price_real (beal_cone_pm_price (beal_gauss_box_lab b s))
      (beal_gauss_test_l r)
      (\x. beal_gauss_arena_emb a (beal_gauss_test_t r x))`;;

let BEAL_GAUSS_BOX_NONNEG = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a (b:beal_gbox) i r s.
        beal_gauss_box ka kb H a b /\ beal_gauss_test k ka i r /\
        s IN beal_gauss_box_omega b
        ==> &0 <= beal_gauss_box_loss H a b r s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_box_loss; REAL_SUB_LE] THEN
  ASM_SMT_TAC[BEAL_GAUSS_BOX_UPPER; BEAL_GAUSS_TEST_INT]);;

(* The embedding of an arena: typing, zero, injectivity *)
let BEAL_GAUSS_MEAN_FORMULA_EMB = prove
 (`!(ka:A ring) (kb:B ring) a.
        beal_gauss_arena ka kb a
        ==> (!x. x IN ring_carrier ka
                 ==> beal_gauss_arena_emb a x IN ring_carrier kb) /\
            beal_gauss_arena_emb a (ring_0 ka) = ring_0 kb /\
            (!x. x IN ring_carrier ka
                 ==> (beal_gauss_arena_emb a x = ring_0 kb <=>
                      x = ring_0 ka))`,
  ASM_SMT_TAC[beal_gauss_arena; FIELD_RING_HOMOMORPHISM_MONOMORPHISM; field;
    TRIVIAL_RING_10; RING_MONOMORPHISM_ALT_EQ; RING_HOMOMORPHISM_IN_CARRIER;
    RING_HOMOMORPHISM_0]);;

let BEAL_GAUSS_BOX_CONTINUOUS_LOSS = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a (b:beal_gbox) i r.
        beal_gauss_arena ka kb a /\ beal_gauss_box ka kb H a b /\
        beal_gauss_test k ka i r
        ==> continuous_map (beal_gauss_box_top b,euclideanreal)
                           (beal_gauss_box_loss H a b r)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[beal_gauss_box_loss] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_REAL_CONST;
    BEAL_GAUSS_BOX_CONTINUOUS_PRICE; BEAL_GAUSS_MEAN_FORMULA_EMB;
    BEAL_GAUSS_TEST_INT; INTEGRAL_ELEMENT_IN_CARRIER]);;

(* The price of a point of a box is a flexible price on the arena field *)
let BEAL_GAUSS_MEAN_FORMULA_LAB_FLEX = prove
 (`!(ka:A ring) (kb:B ring) H a (b:beal_gbox) s.
        beal_gauss_box ka kb H a b /\ s IN beal_gauss_box_omega b
        ==> rh_flex_price kb (beal_cone_pm_av (beal_gauss_box_lab b s))
                          (beal_cone_pm_price (beal_gauss_box_lab b s))`,
  ASM_SMT_TAC[BEAL_GAUSS_BOX_LAB; BEAL_CONE_PM_PLANE_PRICE; rh_plane_price;
    RH_PRICE_FLEX_PRICE]);;

(* The real price of a flexible price depends on the values on the format *)
let BEAL_GAUSS_MEAN_FORMULA_REAL_CONGR = prove
 (`!(k:A ring) v (P:flex_price) L TT U.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
        ==> rh_flex_price_real P L U = rh_flex_price_real P L TT`,
  ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_CONGR]);;

let BEAL_GAUSS_BOX_LOSS_PROD = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a (b:beal_gbox) i r q s.
        rh_cold_price ka H /\ beal_gauss_arena ka kb a /\
        beal_gauss_box ka kb H a b /\
        beal_gauss_test k ka i r /\ beal_gauss_test k ka i q /\
        s IN beal_gauss_box_omega b
        ==> beal_gauss_box_loss H a b (beal_gauss_test_prod ka r q) s =
            beal_gauss_box_loss H a b r s + beal_gauss_box_loss H a b q s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_gauss_test; beal_gauss_box_loss;
              BEAL_GAUSS_TEST_PROD_CLAUSES] THEN
  MAP_EVERY ABBREV_TAC
   [`L = beal_gauss_test_l (r:beal_gtest)`;
    `M = beal_gauss_test_l (q:beal_gtest)`;
    `TT = beal_gauss_test_t (r:beal_gtest)`;
    `U = beal_gauss_test_t (q:beal_gtest)`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_MEAN_FORMULA_EMB) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_MEAN_FORMULA_LAB_FLEX) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MP_TAC(ISPECL [`ka:A ring`; `rh_triv_av (ka:A ring)`; `H:plane_price`;
                 `L:(real^2)layout`; `M:(real^2)layout`; `TT:idx->A`;
                 `U:idx->A`] RH_FLEX_PRICE_REAL_TMUL) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`kb:B ring`;
                 `beal_cone_pm_av (beal_gauss_box_lab (b:beal_gbox) s)`;
                 `beal_cone_pm_price (beal_gauss_box_lab (b:beal_gbox) s)`;
                 `L:(real^2)layout`; `M:(real^2)layout`;
                 `\x:idx. beal_gauss_arena_emb (a:beal_arena) ((TT:idx->A) x)`;
                 `\x:idx. beal_gauss_arena_emb (a:beal_arena) ((U:idx->A) x)`]
        RH_FLEX_PRICE_REAL_TMUL) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:B ring`;
                 `beal_cone_pm_av (beal_gauss_box_lab (b:beal_gbox) s)`;
                 `beal_cone_pm_price (beal_gauss_box_lab (b:beal_gbox) s)`;
                 `tr_tensor_layout_prod (L:(real^2)layout) M`;
                 `tr_tensor_tmul kb
                   (\x:idx. beal_gauss_arena_emb (a:beal_arena) ((TT:idx->A) x))
                   (\x:idx. beal_gauss_arena_emb (a:beal_arena) ((U:idx->A) x))`;
                 `\x:idx. beal_gauss_arena_emb (a:beal_arena)
                           (tr_tensor_tmul ka (TT:idx->A) U x)`]
        BEAL_GAUSS_MEAN_FORMULA_REAL_CONGR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD)] THEN
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_TENSOR_TMUL_APPLY] THEN
    ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_MUL; beal_gauss_arena;
      INTEGRAL_ELEMENT_IN_CARRIER];
    ASM_SMT_TAC[]]);;

(* The points of the box have the absolute value of v at temperature t on    *)
(* the base field                                                            *)
let beal_gauss_box_base = new_definition
 `beal_gauss_box_base (k:K ring) (a:beal_arena) (b:beal_gbox) (i:K->A)
                      (v:K->bool) (t:real) <=>
    !s x. s IN beal_gauss_box_omega b /\ x IN ring_carrier k
          ==> beal_cone_pm_av (beal_gauss_box_lab b s)
                (beal_gauss_arena_emb a (i x)) =
              tr_arith_fin_place_abv k v x rpow t`;;

(* A closed slice of a box is a box *)
let BEAL_GAUSS_MEAN_FORMULA_SUBBOX = prove
 (`!(ka:A ring) (kb:B ring) H a (b:beal_gbox) c.
        beal_gauss_box ka kb H a b /\ closed_in (beal_gauss_box_top b) c
        ==> beal_gauss_box ka kb H a
              (subtopology (beal_gauss_box_top b) c,beal_gauss_box_lab b) /\
            beal_gauss_box_omega
              (subtopology (beal_gauss_box_top b) c,beal_gauss_box_lab b) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CLOSED_IN_SUBSET) THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[beal_gauss_box_omega; beal_gauss_box_top; TOPSPACE_SUBTOPOLOGY];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_gauss_box]) THEN
  STRIP_TAC THEN
  ONCE_REWRITE_TAC[beal_gauss_box] THEN ASM_SIMP_TAC[beal_gauss_box_top;
    beal_gauss_box_lab] THEN
  REWRITE_TAC[GSYM beal_gauss_box_top; GSYM beal_gauss_box_lab] THEN
  ASM_SMT_TAC[COMPACT_SPACE_SUBTOPOLOGY; CLOSED_IN_COMPACT_SPACE;
    CONTINUOUS_MAP_FROM_SUBTOPOLOGY; beal_gauss_box_omega]);;

(* The closed slice of a covering box on which the base field has the        *)
(* absolute value of v at temperature t still covers                         *)
let BEAL_GAUSS_BOX_SLICE = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a (b:beal_gbox) i v t.
        beal_gauss_arena ka kb a /\ ring_homomorphism (k,ka) i /\
        beal_gauss_box ka kb H a b /\
        beal_gauss_box_covers k ka H a b i v t
        ==> ?b':beal_gbox.
              beal_gauss_box ka kb H a b' /\
              beal_gauss_box_covers k ka H a b' i v t /\
              beal_gauss_box_base k a b' i v t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_MEAN_FORMULA_EMB) THEN
  ABBREV_TAC
   `c = INTERS
         {{s | s IN topspace (beal_gauss_box_top (b:beal_gbox)) /\
               beal_cone_pm_av (beal_gauss_box_lab b s)
                 (beal_gauss_arena_emb (a:beal_arena) ((i:K->A) x)) IN
               {tr_arith_fin_place_abv k v x rpow t}} |
          x | x IN ring_carrier k}` THEN
  SUBGOAL_THEN `closed_in (beal_gauss_box_top (b:beal_gbox)) c`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC CLOSED_IN_INTERS THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!a:X. a IN s ==> ~(s = {})`) THEN
      ASM_SMT_TAC[RING_0];
      ASM_SMT_TAC[CLOSED_IN_CONTINUOUS_MAP_PREIMAGE; REAL_CLOSED_IN;
        REAL_CLOSED_SING; BEAL_GAUSS_BOX_CONTINUOUS_AV;
        RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN c <=>
        s IN beal_gauss_box_omega (b:beal_gbox) /\
        !x. x IN ring_carrier k
            ==> beal_cone_pm_av (beal_gauss_box_lab b s)
                  (beal_gauss_arena_emb (a:beal_arena) ((i:K->A) x)) =
                tr_arith_fin_place_abv k v x rpow t`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[IN_INTERS; FORALL_IN_GSPEC; IN_ELIM_THM; IN_SING;
                beal_gauss_box_omega] THEN
    SMT_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_MEAN_FORMULA_SUBBOX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `(subtopology (beal_gauss_box_top (b:beal_gbox)) c,
     beal_gauss_box_lab b):beal_gbox` THEN
  ASM_REWRITE_TAC[beal_gauss_box_covers; beal_gauss_box_base;
    beal_gauss_box_lab] THEN
  ASM_SMT_TAC[beal_gauss_box_lab; beal_gauss_box_covers; rh_cold_price_sample;
    RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Charges: the product formula defect of a test at a point of the product   *)
(* of the boxes.                                                             *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_charge = new_definition
 `beal_gauss_charge (k:K ring) (H:plane_price)
                    (a:beal_arena) (t:real) (b:(K->bool)->beal_gbox)
                    (r:beal_gtest) (V:(K->bool)->bool) (s:(K->bool)->W) =
    t * (sum (complex_embeddings k) (beal_gauss_test_m r) /
         &(CARD (complex_embeddings k))) -
    sum V (\v. tr_arith_place_weight k (INR v) *
               beal_gauss_box_loss H a (b v) r (s v))`;;

(* The weight of a finite place is positive *)
let BEAL_GAUSS_MEAN_FORMULA_WEIGHT_POS = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> &0 < tr_arith_place_weight k (INR v)`,
  ASM_SMT_TAC[TR_ARITH_PLACE_WEIGHT_POS; TR_ARITH_FIN_PLACE_PLACE_EQ]);;

let BEAL_GAUSS_CHARGE_MONO = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i t (b:(K->bool)->beal_gbox) r
    V V' s.
        number_field k /\
        (!v. v IN tr_arith_fin_place k ==> beal_gauss_box ka kb H a (b v)) /\
        beal_gauss_test k ka i r /\
        FINITE V' /\ V' SUBSET tr_arith_fin_place k /\ V SUBSET V' /\
        (!v. v IN tr_arith_fin_place k
             ==> s v IN beal_gauss_box_omega (b v))
        ==> beal_gauss_charge k H a t b r V' s <=
            beal_gauss_charge k H a t b r V s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_charge] THEN
  ASM_SMT_TAC[SUM_SUBSET_SIMPLE; REAL_LE_MUL;
    BEAL_GAUSS_MEAN_FORMULA_WEIGHT_POS; BEAL_GAUSS_BOX_NONNEG]);;

let BEAL_GAUSS_CHARGE_PROD = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i t (b:(K->bool)->beal_gbox) r q
    V s.
        number_field k /\ rh_cold_price ka H /\ beal_gauss_arena ka kb a /\
        (!v. v IN tr_arith_fin_place k ==> beal_gauss_box ka kb H a (b v)) /\
        beal_gauss_test k ka i r /\ beal_gauss_test k ka i q /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\
        (!v. v IN tr_arith_fin_place k
             ==> s v IN beal_gauss_box_omega (b v))
        ==> beal_gauss_charge k H a t b (beal_gauss_test_prod ka r q) V s =
            beal_gauss_charge k H a t b r V s +
            beal_gauss_charge k H a t b q V s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_charge] THEN
  SUBGOAL_THEN `FINITE (complex_embeddings (k:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_EMBEDDINGS_HAS_SIZE; HAS_SIZE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_gauss_test_m (beal_gauss_test_prod (ka:A ring) (r:beal_gtest) q) =
    \sg. beal_gauss_test_m r sg + beal_gauss_test_m q sg`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; BEAL_GAUSS_TEST_PROD_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD] THEN
  SUBGOAL_THEN
   `sum V (\v. tr_arith_place_weight (k:K ring) (INR v) *
               beal_gauss_box_loss H (a:beal_arena) ((b:(K->bool)->beal_gbox) v)
                 (beal_gauss_test_prod (ka:A ring) (r:beal_gtest) q) (s v)) =
    sum V (\v. tr_arith_place_weight k (INR v) *
               beal_gauss_box_loss H a (b v) r (s v) +
               tr_arith_place_weight k (INR v) *
               beal_gauss_box_loss H a (b v) q (s v))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; BEAL_GAUSS_BOX_LOSS_PROD];
    ASM_SIMP_TAC[SUM_ADD; real_div; ETA_AX] THEN
    CONV_TAC REAL_RING]);;

(* By the product formula for the samples (BEAL_GAUSS_DESCEND) and the       *)
(* covering, every charge is nonnegative at some point                       *)
let BEAL_GAUSS_CHARGE_WITNESS = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i t (b:(K->bool)->beal_gbox) r V.
        number_field k /\ field ka /\ ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        rh_cold_price ka H /\ rh_cold_price_product_formula ka H /\
        beal_gauss_arena ka kb a /\ ring_homomorphism (k,ka) i /\ &0 < t /\
        (!v. v IN tr_arith_fin_place k
             ==> beal_gauss_box ka kb H a (b v) /\
                 beal_gauss_box_covers k ka H a (b v) i v t) /\
        beal_gauss_test k ka i r /\
        FINITE V /\ V SUBSET tr_arith_fin_place k
        ==> ?s. (!v. v IN tr_arith_fin_place k
                     ==> s v IN beal_gauss_box_omega (b v)) /\
                &0 <= beal_gauss_charge k H a t b r V s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_gauss_test]) THEN
  MP_TAC(ISPECL [`k:K ring`; `ka:A ring`; `H:plane_price`;
    `i:K->A`; `beal_gauss_test_l (r:beal_gtest)`;
    `beal_gauss_test_t (r:beal_gtest)`; `beal_gauss_test_m (r:beal_gtest)`;
    `V:(K->bool)->bool`; `t:real`] BEAL_GAUSS_DESCEND) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `av:(K->bool)->A->real` (X_CHOOSE_THEN
    `price:(K->bool)->plane_price` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!v. ?s:W.
        v IN tr_arith_fin_place (k:K ring)
        ==> s IN beal_gauss_box_omega ((b:(K->bool)->beal_gbox) v) /\
            rh_flex_price_real
              (beal_cone_pm_price (beal_gauss_box_lab (b v) s))
              (beal_gauss_test_l (r:beal_gtest))
              (\x. beal_gauss_arena_emb (a:beal_arena)
                     (beal_gauss_test_t r x)) =
            rh_flex_price_real (price v) (beal_gauss_test_l r)
                               (beal_gauss_test_t r:idx->A)`
  MP_TAC THENL
   [ASM_SMT_TAC[beal_gauss_box_covers; INTEGRAL_ELEMENT_IN_CARRIER];
    REWRITE_TAC[SKOLEM_THM]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:(K->bool)->W` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[beal_gauss_charge; REAL_SUB_LE; beal_gauss_box_loss] THEN
  ASM_SMT_TAC[SUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The product formula in mean.                                              *)
(* ------------------------------------------------------------------------- *)

(* The product formula in mean *)
let beal_gauss_pf_mean = new_definition
 `beal_gauss_pf_mean (k:K ring) (ka:A ring)
                     (H:plane_price) (a:beal_arena)
                     (i:K->A) (t:real) (b:(K->bool)->beal_gbox)
                     (M:(K->bool)->(W->real)->real) <=>
    !r V. beal_gauss_test k ka i r /\
          FINITE V /\ V SUBSET tr_arith_fin_place k
          ==> sum V (\v. tr_arith_place_weight k (INR v) *
                         M v (beal_gauss_box_loss H a (b v) r)) <=
              t * (sum (complex_embeddings k) (beal_gauss_test_m r) /
                   &(CARD (complex_embeddings k)))`;;

(* The mean of a charge (linearity of a mean on the product of the boxes) *)
let BEAL_GAUSS_MEAN_FORMULA_MEAN_CHARGE = prove
 (`!(k:K ring) (H:plane_price) (a:beal_arena) t
    (b:(K->bool)->beal_gbox) r V s0 m.
        beal_mean s0 m /\ FINITE V
        ==> m (beal_gauss_charge k H a t b r V) =
            t * (sum (complex_embeddings k) (beal_gauss_test_m r) /
                 &(CARD (complex_embeddings k))) -
            sum V (\v. tr_arith_place_weight k (INR v) *
                       m (\s. beal_gauss_box_loss H a (b v) r (s v)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_gauss_charge (k:K ring) H (a:beal_arena) t
      (b:(K->bool)->beal_gbox) r V =
    \s. t * (sum (complex_embeddings k) (beal_gauss_test_m r) /
             &(CARD (complex_embeddings k))) -
        sum V (\v. tr_arith_place_weight k (INR v) *
                   beal_gauss_box_loss H a (b v) r (s v))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_gauss_charge]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_MEAN_SUB th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_MEAN_CONST th]) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`s0:((K->bool)->W)->bool`; `m:(((K->bool)->W)->real)->real`;
    `V:(K->bool)->bool`;
    `\v (s:(K->bool)->W).
        tr_arith_place_weight (k:K ring) (INR v) *
        beal_gauss_box_loss (H:plane_price)
          (a:beal_arena) ((b:(K->bool)->beal_gbox) v) (r:beal_gtest) (s v)`]
   BEAL_MEAN_SUM) THEN
  ASM_SMT_TAC[SUM_EQ; BEAL_MEAN_MUL]);;

(* A charge is bounded on the product of the boxes *)
let BEAL_GAUSS_MEAN_FORMULA_CHARGE_BDD = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i t (b:(K->bool)->beal_gbox) r V.
        beal_gauss_arena ka kb a /\
        (!v. v IN tr_arith_fin_place k ==> beal_gauss_box ka kb H a (b v)) /\
        beal_gauss_test k ka i r /\
        FINITE V /\ V SUBSET tr_arith_fin_place k
        ==> beal_mean_bdd
              {s | !v. v IN tr_arith_fin_place k
                       ==> s v IN beal_gauss_box_omega (b v)}
              (beal_gauss_charge k H a t b r V)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_gauss_charge (k:K ring) H (a:beal_arena) t
      (b:(K->bool)->beal_gbox) r V =
    \s. (\s. t * (sum (complex_embeddings k) (beal_gauss_test_m r) /
                  &(CARD (complex_embeddings k)))) s -
        (\s. sum V (\v. (\v s. tr_arith_place_weight k (INR v) *
                               (\s. beal_gauss_box_loss H a (b v) r (s v)) s)
                        v s)) s`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_gauss_charge]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_MEAN_BDD_SUB THEN REWRITE_TAC[BEAL_MEAN_BDD_CONST] THEN
  MATCH_MP_TAC BEAL_MEAN_BDD_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_MEAN_BDD_SMUL THEN
  MATCH_MP_TAC BEAL_MEAN_BDD_COMP THEN ASM_SMT_TAC[beal_gauss_box_omega;
    BEAL_MEAN_BDD_OF_CONTINUOUS; BEAL_GAUSS_BOX_COMPACT;
    BEAL_GAUSS_BOX_CONTINUOUS_LOSS]);;

(* Regular means on covering boxes with the product formula in mean          *)
let BEAL_GAUSS_PF_MEAN = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i t (b:(K->bool)->beal_gbox).
        number_field k /\ field ka /\ ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        rh_cold_price ka H /\ rh_cold_price_product_formula ka H /\
        beal_gauss_arena ka kb a /\ ring_homomorphism (k,ka) i /\ &0 < t /\
        (!v. v IN tr_arith_fin_place k
             ==> beal_gauss_box ka kb H a (b v) /\
                 beal_gauss_box_covers k ka H a (b v) i v t)
        ==> ?M. (!v. v IN tr_arith_fin_place k
                     ==> beal_mean (beal_gauss_box_omega (b v)) (M v) /\
                         beal_mean_regular (beal_gauss_box_top (b v)) (M v)) /\
                beal_gauss_pf_mean k ka H a i t b M`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `s0 = {s:(K->bool)->W | !v. v IN tr_arith_fin_place (k:K ring)
                               ==> s v IN beal_gauss_box_omega
                                     ((b:(K->bool)->beal_gbox) v)}` THEN
  MP_TAC(ISPECL
   [`s0:((K->bool)->W)->bool`;
    `{beal_gauss_charge (k:K ring) (H:plane_price)
        (a:beal_arena) t (b:(K->bool)->beal_gbox) r V | r,V |
      beal_gauss_test k ka (i:K->A) r /\
      FINITE V /\ V SUBSET tr_arith_fin_place k}`] BEAL_MEAN_SOLVE) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  SUBGOAL_THEN
   `!v. v IN tr_arith_fin_place k
        ==> beal_gauss_box (ka:A ring) (kb:B ring) H (a:beal_arena)
              ((b:(K->bool)->beal_gbox) v)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[EXISTS_IN_GSPEC] THEN MAP_EVERY EXISTS_TAC
       [`beal_gauss_unit_test (ka:A ring) (i:K->A)`; `{}:(K->bool)->bool`] THEN
      ASM_SIMP_TAC[BEAL_GAUSS_UNIT_TEST; FINITE_EMPTY; EMPTY_SUBSET;
        beal_gauss_charge; SUM_CLAUSES; beal_gauss_unit_test; beal_gauss_test_m;
        SUM_0; real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_REFL];
      X_GEN_TAC `r:beal_gtest` THEN DISCH_TAC THEN
      X_GEN_TAC `V:(K->bool)->bool` THEN STRIP_TAC THEN
      X_GEN_TAC `q:beal_gtest` THEN DISCH_TAC THEN
      X_GEN_TAC `V':(K->bool)->bool` THEN STRIP_TAC THEN
      REWRITE_TAC[EXISTS_IN_GSPEC] THEN MAP_EVERY EXISTS_TAC
       [`beal_gauss_test_prod (ka:A ring) (r:beal_gtest) q`;
        `V UNION V':(K->bool)->bool`] THEN
      ASM_SIMP_TAC[FINITE_UNION; UNION_SUBSET; BEAL_GAUSS_TEST_PROD] THEN
      X_GEN_TAC `s:(K->bool)->W` THEN EXPAND_TAC "s0" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(INST [`V UNION V':(K->bool)->bool`,`V:(K->bool)->bool`]
       (SPEC_ALL BEAL_GAUSS_CHARGE_PROD)) THEN
      ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
      CONJ_TAC THEN MATCH_MP_TAC BEAL_GAUSS_CHARGE_MONO THEN
      ASM_SMT_TAC[FINITE_UNION];
      X_GEN_TAC `r:beal_gtest` THEN DISCH_TAC THEN
      X_GEN_TAC `V:(K->bool)->bool` THEN STRIP_TAC THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL BEAL_GAUSS_CHARGE_WITNESS) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `s:(K->bool)->W` THEN EXPAND_TAC "s0" THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[BEAL_GAUSS_MEAN_FORMULA_CHARGE_BDD]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:(((K->bool)->W)->real)->real`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!v. ?n. v IN tr_arith_fin_place (k:K ring)
            ==> beal_mean (beal_gauss_box_omega
                             ((b:(K->bool)->beal_gbox) v)) n /\
                beal_mean_regular (beal_gauss_box_top (b v)) n /\
                !f. continuous_map (beal_gauss_box_top (b v),euclideanreal) f
                    ==> n f = m (\s:(K->bool)->W. f (s v))`
  MP_TAC THENL
   [X_GEN_TAC `v:K->bool` THEN
    ASM_CASES_TAC `(v:K->bool) IN tr_arith_fin_place k` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`beal_gauss_box_top ((b:(K->bool)->beal_gbox) v)`;
      `beal_mean_map (m:(((K->bool)->W)->real)->real) (\s. s (v:K->bool))`]
     BEAL_MEAN_EXISTS_REGULAR) THEN
    REWRITE_TAC[GSYM beal_gauss_box_omega; BEAL_MEAN_MAP_APPLY] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_GAUSS_BOX_COMPACT];
      MATCH_MP_TAC BEAL_MEAN_MAP THEN
      EXISTS_TAC `s0:((K->bool)->W)->bool` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "s0" THEN ASM_SIMP_TAC[IN_ELIM_THM]];
    REWRITE_TAC[SKOLEM_THM]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:(K->bool)->(W->real)->real` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[beal_gauss_pf_mean] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:beal_gtest`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `V:(K->bool)->bool`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_MEAN_FORMULA_MEAN_CHARGE) THEN
  ASM_SMT_TAC[SUM_EQ; BEAL_GAUSS_BOX_CONTINUOUS_LOSS]);;

(* At every temperature t boxes of codes over all finite places with regular *)
(* means, and for t > 0 with the absolute values of the places on the base   *)
(* field and the product formula in mean                                     *)
let BEAL_GAUSS_THERMAL = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i t.
        number_field k /\ algebraically_closed_field ka /\
        ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        rh_cold_price ka H /\ rh_cold_price_product_formula ka H /\
        beal_gauss_arena ka kb a /\ beal_gauss_extending ka kb a /\
        ring_homomorphism (k,ka) i
        ==> ?(b:(K->bool)->(beal_gcode)topology#(beal_gcode->beal_pmb)) M.
              (!v. v IN tr_arith_fin_place k
                   ==> beal_gauss_box ka kb H a (b v) /\
                       beal_mean (beal_gauss_box_omega (b v)) (M v) /\
                       beal_mean_regular (beal_gauss_box_top (b v)) (M v)) /\
              (&0 < t
               ==> (!v. v IN tr_arith_fin_place k
                        ==> beal_gauss_box_base k a (b v) i v t) /\
                   beal_gauss_pf_mean k ka H a i t b M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `?u. &0 < u /\ (&0 < t ==> t = u)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. ?b':(beal_gcode)topology#(beal_gcode->beal_pmb).
          v IN tr_arith_fin_place (k:K ring)
          ==> beal_gauss_box (ka:A ring) (kb:B ring) H (a:beal_arena) b' /\
              beal_gauss_box_covers k ka H a b' (i:K->A) v u /\
              beal_gauss_box_base k a b' i v u`
  MP_TAC THENL
   [X_GEN_TAC `v:K->bool` THEN
    ASM_CASES_TAC `(v:K->bool) IN tr_arith_fin_place k` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `ka:A ring`; `kb:B ring`;
      `H:plane_price`; `a:beal_arena`; `i:K->A`;
      `v:K->bool`; `u:real`] BEAL_GAUSS_EXISTS_BOX) THEN
    ASM_SMT_TAC[REAL_LE_REFL; BEAL_GAUSS_BOX_SLICE];
    REWRITE_TAC[SKOLEM_THM]] THEN
  ASM_SMT_TAC[BEAL_GAUSS_PF_MEAN]);;

(* ------------------------------------------------------------------------- *)
(* The cold lift.                                                            *)
(* ------------------------------------------------------------------------- *)

(* The price lifts the cold price exactly on integral constant tensors       *)
let beal_gauss_exact = new_definition
 `beal_gauss_exact (ka:A ring) (H:plane_price)
                   (a:beal_arena) (p:beal_pmb) <=>
    !L TT. (!x. x IN tr_tensor_layout_fmt L
                ==> integral_element (integer_ring,ka) (ring_of_int ka)
                                     (TT x))
           ==> rh_flex_price_real (beal_cone_pm_price p) L
                 (\x. beal_gauss_arena_emb a (TT x)) =
               rh_flex_price_real H L TT`;;

(* A number field has a finite place *)
let BEAL_GAUSS_MEAN_FORMULA_FIN_PLACE = prove
 (`!k:K ring. number_field k ==> ?v. v IN tr_arith_fin_place k`,
  ASM_SMT_TAC[TR_ARITH_P_PLACES_NONEMPTY; PRIME_2; TR_ARITH_MEM_P_PLACES]);;

(* The set of the points of a box where the loss of a test is not positive   *)
(* is nonempty (the minimum of the loss of a test on a box that covers the   *)
(* samples of all temperatures in (0,1] is not positive)                     *)
let BEAL_GAUSS_MEAN_FORMULA_COLD_POINT = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i (b:(K->bool)->beal_gbox) r v0.
        number_field k /\ field ka /\ ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        rh_cold_price ka H /\ rh_cold_price_product_formula ka H /\
        beal_gauss_arena ka kb a /\ ring_homomorphism (k,ka) i /\
        (!v. v IN tr_arith_fin_place k
             ==> beal_gauss_box ka kb H a (b v) /\
                 !t. &0 < t /\ t <= &1
                     ==> beal_gauss_box_covers k ka H a (b v) i v t) /\
        beal_gauss_test k ka i r /\ v0 IN tr_arith_fin_place k
        ==> ?s. s IN beal_gauss_box_omega (b v0) /\
                beal_gauss_box_loss H a (b v0) r s <= &0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `E = sum (complex_embeddings (k:K ring)) (beal_gauss_test_m (r:beal_gtest)) /
        &(CARD (complex_embeddings k))` THEN
  ABBREV_TAC `w0 = tr_arith_place_weight (k:K ring) (INR v0)` THEN
  SUBGOAL_THEN `&0 < w0` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_MEAN_FORMULA_WEIGHT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t /\ t <= &1
        ==> ?s. s IN beal_gauss_box_omega ((b:(K->bool)->beal_gbox) v0) /\
                w0 * beal_gauss_box_loss
                       (H:plane_price)
                       (a:beal_arena) (b v0) (r:beal_gtest) s <= t * E`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `ka:A ring`; `kb:B ring`;
      `H:plane_price`; `a:beal_arena`; `i:K->A`;
      `t:real`; `b:(K->bool)->beal_gbox`; `r:beal_gtest`;
      `{v0:K->bool}`] BEAL_GAUSS_CHARGE_WITNESS) THEN
    ASM_SMT_TAC[FINITE_SING; beal_gauss_charge; SUM_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_gauss_box_top ((b:(K->bool)->beal_gbox) v0)`;
    `beal_gauss_box_loss (H:plane_price)
       (a:beal_arena) ((b:(K->bool)->beal_gbox) v0) (r:beal_gtest)`;
    `beal_gauss_box_omega ((b:(K->bool)->beal_gbox) v0)`]
   CONTINUOUS_MAP_ATTAINS_INF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_gauss_box_omega; SUBTOPOLOGY_TOPSPACE; compact_space;
     BEAL_GAUSS_BOX_COMPACT; BEAL_GAUSS_BOX_CONTINUOUS_LOSS];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:W` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `c = beal_gauss_box_loss (H:plane_price)
          (a:beal_arena) ((b:(K->bool)->beal_gbox) v0) (r:beal_gtest) s` THEN
  SUBGOAL_THEN `!t. &0 < t /\ t <= &1 ==> w0 * c <= t * E` ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s':W` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      REAL_LE_TRANS)) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < w0 * c` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `E <= &0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `min (&1) ((w0 * c) / (&2 * E))`) THEN
  SUBGOAL_THEN `&0 < (w0 * c) / (&2 * E)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NOT_IMP] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_NOT_LE] THEN
  TRANS_TAC REAL_LET_TRANS `(w0 * c) / (&2 * E) * E` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `(w0 * c) / (&2 * E) * E = (w0 * c) / &2` SUBST1_TAC THENL
     [UNDISCH_TAC `~(E <= &0)` THEN CONV_TAC REAL_FIELD;
      ASM_REAL_ARITH_TAC]]);;

(* These sets are directed (through products of tests) *)
let BEAL_GAUSS_MEAN_FORMULA_COLD_DIRECTED = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i (b:beal_gbox).
        field ka /\ rh_cold_price ka H /\ beal_gauss_arena ka kb a /\
        beal_gauss_box ka kb H a b
        ==> !f. FINITE f
                ==> f SUBSET
                    {{s | s IN beal_gauss_box_omega b /\
                          beal_gauss_box_loss H a b r s <= &0} |
                     r | beal_gauss_test k ka i r}
                    ==> ?r. beal_gauss_test k ka i r /\
                            {s | s IN beal_gauss_box_omega b /\
                                 beal_gauss_box_loss H a b r s <= &0}
                            SUBSET INTERS f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[INTERS_0; SUBSET_UNIV; INTERS_INSERT; INSERT_SUBSET;
              EMPTY_SUBSET] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `beal_gauss_unit_test (ka:A ring) (i:K->A)` THEN
    ASM_SIMP_TAC[BEAL_GAUSS_UNIT_TEST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:W->bool`; `f:(W->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `q:beal_gtest`
      STRIP_ASSUME_TAC) ASSUME_TAC) THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:beal_gtest` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beal_gauss_test_prod (ka:A ring) (q:beal_gtest) r` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_GAUSS_TEST_PROD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `!u t s c:W->bool.
        u SUBSET t /\ s SUBSET c INTER u ==> s SUBSET c INTER t`) THEN
  EXISTS_TAC
   `{s | s IN beal_gauss_box_omega (b:beal_gbox) /\
         beal_gauss_box_loss (H:plane_price)
           (a:beal_arena) b (r:beal_gtest) s <= &0}` THEN
  ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_GAUSS_BOX_LOSS_PROD; BEAL_GAUSS_BOX_NONNEG]);;

(* The real price of a tensor that vanishes on the format *)
let BEAL_GAUSS_MEAN_FORMULA_REAL_ZERO = prove
 (`!(k:A ring) v (P:flex_price) L TT.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = ring_0 k)
        ==> rh_flex_price_real P L TT = &0`,
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; RING_0; rh_flex_price_real;
    rh_bot_unbot]);;

(* A good exact lift of the cold price exists *)
let BEAL_GAUSS_COLD = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i.
        number_field k /\ algebraically_closed_field ka /\
        ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        rh_cold_price ka H /\ rh_cold_price_product_formula ka H /\
        beal_gauss_arena ka kb a /\ beal_gauss_extending ka kb a /\
        ring_homomorphism (k,ka) i
        ==> ?p:beal_pmb.
              beal_cone_price_model p /\ beal_cone_pm_ring p = kb /\
              beal_gauss_good ka a p /\ beal_gauss_exact ka H a p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `v0:K->bool` o
    MATCH_MP BEAL_GAUSS_MEAN_FORMULA_FIN_PLACE) THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (GEN `v:K->bool`
   (INST [`&1`,`d:real`] (SPEC_ALL BEAL_GAUSS_EXISTS_BOX)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `b:(K->bool)->(beal_gcode)topology#(beal_gcode->beal_pmb)`) THEN
  ABBREV_TAC
   `b0 = (b:(K->bool)->(beal_gcode)topology#(beal_gcode->beal_pmb)) v0` THEN
  SUBGOAL_THEN
   `beal_gauss_box (ka:A ring) (kb:B ring) H (a:beal_arena)
      (b0:(beal_gcode)topology#(beal_gcode->beal_pmb))`
  ASSUME_TAC THENL [EXPAND_TAC "b0" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ff = {{s | s IN beal_gauss_box_omega
                     (b0:(beal_gcode)topology#(beal_gcode->beal_pmb)) /\
               beal_gauss_box_loss
                 (H:plane_price) (a:beal_arena)
                 b0 r s <= &0} |
          r | beal_gauss_test (k:K ring) (ka:A ring) (i:K->A) r}` THEN
  MP_TAC(ISPEC
   `beal_gauss_box_top (b0:(beal_gcode)topology#(beal_gcode->beal_pmb))`
   COMPACT_SPACE_FIP) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ASM_SMT_TAC[BEAL_GAUSS_BOX_COMPACT]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ff:(beal_gcode->bool)->bool`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "ff" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `r:beal_gtest` THEN DISCH_TAC THEN
      REWRITE_TAC[beal_gauss_box_omega] THEN
      ONCE_REWRITE_TAC[SET_RULE `x <= &0 <=> x IN {y | y <= &0}`] THEN
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      ASM_SMT_TAC[REAL_CLOSED_IN; REAL_CLOSED_HALFSPACE_LE; ETA_AX;
        BEAL_GAUSS_BOX_CONTINUOUS_LOSS];
      X_GEN_TAC `f':(beal_gcode->bool)->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:K ring`; `ka:A ring`; `kb:B ring`;
        `H:plane_price`; `a:beal_arena`; `i:K->A`;
        `b0:(beal_gcode)topology#(beal_gcode->beal_pmb)`]
       BEAL_GAUSS_MEAN_FORMULA_COLD_DIRECTED) THEN
      ASM_SMT_TAC[BEAL_GAUSS_MEAN_FORMULA_COLD_POINT]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:beal_gcode` MP_TAC) THEN
  EXPAND_TAC "ff" THEN REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(s:beal_gcode) IN beal_gauss_box_omega
      (b0:(beal_gcode)topology#(beal_gcode->beal_pmb))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `beal_gauss_unit_test (ka:A ring) (i:K->A)`) THEN
    ASM_SIMP_TAC[BEAL_GAUSS_UNIT_TEST];
    ALL_TAC] THEN
  EXISTS_TAC
   `beal_gauss_box_lab (b0:(beal_gcode)topology#(beal_gcode->beal_pmb)) s` THEN
  ASM_SIMP_TAC[BEAL_GAUSS_BOX_LAB] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[BEAL_GAUSS_BOX_GOOD]; ALL_TAC] THEN
  REWRITE_TAC[beal_gauss_exact] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_MEAN_FORMULA_EMB) THEN
  ASM_CASES_TAC
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (TT:idx->A) x = ring_0 ka`
  THENL
   [ASM_SMT_TAC[BEAL_GAUSS_MEAN_FORMULA_REAL_ZERO;
      BEAL_GAUSS_MEAN_FORMULA_LAB_FLEX; RH_COLD_PRICE_PRICE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `i:K->A`;
    `tr_tensor_layout_fmt (L:(real^2)layout)`; `TT:idx->A`]
   BEAL_GAUSS_EXISTS_ARCH) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:(K->complex)->real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(L:(real^2)layout),(TT:idx->A),(M:(K->complex)->real)`) THEN
  REWRITE_TAC[beal_gauss_test; beal_gauss_box_loss; beal_gauss_test_l;
              beal_gauss_test_t; beal_gauss_test_m] THEN
  ASM_SMT_TAC[BEAL_GAUSS_BOX_UPPER]);;

(* A nonzero integral element has absolute value one at an exact lift        *)
let BEAL_GAUSS_MEAN_FORMULA_EXACT_ONE = prove
 (`!(ka:A ring) H a (p:beal_pmb) y.
        rh_cold_price ka H /\ beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_exact ka H a p /\
        integral_element (integer_ring,ka) (ring_of_int ka) y /\
        ~(y = ring_0 ka)
        ==> beal_cone_pm_av p (beal_gauss_arena_emb a y) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_MEAN_FORMULA_EMB) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PLANE_PRICE_SETTING o
    MATCH_MP BEAL_CONE_PM_PLANE_PRICE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  ABBREV_TAC `L = (tr_tensor_layout_atom (vec 0) {ixunit}):(real^2)layout` THEN
  SUBGOAL_THEN `tr_tensor_layout_fmt (L:(real^2)layout) = {ixunit}`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM; FINITE_SING];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; beal_gauss_exact; rh_flex_price_real;
    RH_FLEX_PRICE_VAL_CONST; RH_TRIV_AV_EQ_ONE; RH_LOG_BOT_POS; rh_bot_unbot;
    LOG_INJ]);;

(* An exact lift has the trivial absolute value on the base field            *)
let BEAL_GAUSS_EXACT_AV = prove
 (`!(ka:A ring) H a (p:beal_pmb) x.
        field ka /\ ring_char ka = 0 /\
        (!y. y IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I y) /\
        rh_cold_price ka H /\ beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_exact ka H a p /\ x IN ring_carrier ka
        ==> beal_cone_pm_av p (beal_gauss_arena_emb a x) = rh_triv_av ka x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_MEAN_FORMULA_EMB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE o
    MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  REWRITE_TAC[RH_TRIV_AV_APPLY] THEN COND_CASES_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_0]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ka:A ring`; `H:plane_price`; `a:beal_arena`;
    `p:beal_pmb`; `ring_mul ka (ring_of_int ka d) (x:A)`]
   BEAL_GAUSS_MEAN_FORMULA_EXACT_ONE) THEN
  MP_TAC(ISPECL [`ka:A ring`; `H:plane_price`; `a:beal_arena`;
    `p:beal_pmb`; `ring_of_int (ka:A ring) d`]
   BEAL_GAUSS_MEAN_FORMULA_EXACT_ONE) THEN
  ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0; INTEGRAL_ELEMENT_IMAGE;
               RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
               IN_UNIV; FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
               RING_OF_INT] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; beal_gauss_arena; RING_OF_INT;
    ABSOLUTE_VALUE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The system with a core.                                                   *)
(* ------------------------------------------------------------------------- *)

(* An exact lift of the cold price is homogeneous on integral constant       *)
(* tensors                                                                   *)
let BEAL_GAUSS_MEAN_FORMULA_EXACT_HOM = prove
 (`!(ka:A ring) H a (p:beal_pmb) L TT g.
        rh_cold_price ka H /\ beal_gauss_exact ka H a p /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> integral_element (integer_ring,ka) (ring_of_int ka) (TT x)) /\
        &0 < g
        ==> rh_flex_price_real
              (beal_cone_pm_price (beal_cone_pm_scale p g)) L
              (\x. beal_gauss_arena_emb a (TT x)) =
            rh_flex_price_real (beal_cone_pm_price p) L
              (\x. beal_gauss_arena_emb a (TT x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_CONE_PM_SCALE_REAL] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`L:(real^2)layout`; `TT:idx->A`]
      (GEN_REWRITE_RULE I [beal_gauss_exact] th)) THEN
    MP_TAC(SPECL [`tr_tensor_layout_map (L:(real^2)layout) (\a:real^2. g % a)`;
                  `TT:idx->A`]
      (GEN_REWRITE_RULE I [beal_gauss_exact] th))) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[rh_flex_price_real] THEN
  MP_TAC(ISPECL [`ka:A ring`; `H:plane_price`;
    `L:(real^2)layout`; `TT:idx->A`; `g:real`] RH_COLD_PRICE_HOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  SPEC_TAC(`(H:plane_price) L TT`, `y:real option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; rh_scale_bot; rh_bot_unbot;
              REAL_MUL_RZERO] THEN
  UNDISCH_TAC `&0 < g` THEN CONV_TAC REAL_FIELD);;

(* The system with a core: its samples are codes of prices on the arena      *)
(* field                                                                     *)
let BEAL_GAUSS_CORE_OF_PRICES = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i.
        number_field k /\ algebraically_closed_field ka /\
        ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        rh_cold_price ka H /\ rh_cold_price_product_formula ka H /\
        ring_char kb = 0 /\
        beal_gauss_arena ka kb a /\ beal_gauss_extending ka kb a /\
        ring_homomorphism (k,ka) i
        ==> ?S:beal_arena#beal_pmb#((K->bool)->real->beal_gcode->bool)#
               ((K->bool)->real->beal_gcode->beal_pmb)#
               ((K->bool)->real->(beal_gcode->real)->real).
              beal_gauss_system k ka i S /\ beal_gauss_core k ka i S`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_COLD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:beal_pmb` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `kb:B ring`;
    `H:plane_price`; `a:beal_arena`; `i:K->A`] BEAL_GAUSS_THERMAL) THEN
  ASM_REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`bb:real->(K->bool)->(beal_gcode)topology#(beal_gcode->beal_pmb)`;
    `MM:real->(K->bool)->(beal_gcode->real)->real`] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [beal_gauss_exact]) THEN
  EXISTS_TAC
   `(a:beal_arena),(p:beal_pmb),
    (\v t. beal_gauss_box_omega
             ((bb:real->(K->bool)->
                  (beal_gcode)topology#(beal_gcode->beal_pmb)) t v)),
    (\v t. beal_gauss_box_lab (bb t v)),
    (\v t. (MM:real->(K->bool)->(beal_gcode->real)->real) t v)` THEN
  ASM_REWRITE_TAC[beal_gauss_system; beal_gauss_core; beal_gauss_system_arena;
    beal_gauss_system_cold; beal_gauss_system_omega; beal_gauss_system_lab;
    beal_gauss_system_mean; beal_gauss_system_ring] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_BOX_LAB];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[BEAL_GAUSS_EXACT_AV];
    ASM_SMT_TAC[beal_gauss_box_base];
    ASM_SMT_TAC[BEAL_GAUSS_GOOD_GENERIC];
    ASM_SMT_TAC[BEAL_GAUSS_GOOD_GENERIC; BEAL_GAUSS_BOX_GOOD];
    ASM_SMT_TAC[BEAL_GAUSS_BOX_GOOD];
    REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_dominates] THEN
    ASM_SMT_TAC[BEAL_GAUSS_BOX_UPPER];
    ASM_SMT_TAC[BEAL_GAUSS_MEAN_FORMULA_EXACT_HOM];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC
     `beal_gauss_box_top
        ((bb:real->(K->bool)->
             (beal_gcode)topology#(beal_gcode->beal_pmb)) t v)` THEN
    ASM_SMT_TAC[beal_gauss_box_omega; BEAL_GAUSS_BOX_COMPACT;
      BEAL_GAUSS_BOX_CONTINUOUS_PRICE];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `beal_gauss_pf_mean (k:K ring) (ka:A ring) H (a:beal_arena) (i:K->A) t
        ((bb:real->(K->bool)->
             (beal_gcode)topology#(beal_gcode->beal_pmb)) t)
        ((MM:real->(K->bool)->(beal_gcode->real)->real) t)`
    MP_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[beal_gauss_pf_mean]] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(L:(real^2)layout),(TT:idx->A),(M:(K->complex)->real)`;
      `V:(K->bool)->bool`]) THEN
    REWRITE_TAC[beal_gauss_test; beal_gauss_test_l; beal_gauss_test_t;
                beal_gauss_test_m] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= c ==> y <= c`) THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; beal_gauss_box_loss; beal_gauss_test_l;
                beal_gauss_test_t]]);;

type_invention_error := false;;
