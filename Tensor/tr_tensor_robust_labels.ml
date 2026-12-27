(* ========================================================================= *)
(* Books of triangle labels, the normal form of targets for building         *)
(* amplifiers. Local embeddings bijective on supports pull amplifiers back   *)
(* (TR_TENSOR_ROBUST_AMPLIFIER_PULL); every target embeds in a book of       *)
(* triangle labels with additive alphabets (wire inputs repeat a leg;        *)
(* TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_OF_TARGET); amplifiers for many       *)
(* labels are packed together on a product grid, which reduces the           *)
(* existence of amplifiers to a single grid routing statement per label      *)
(* (tr_tensor_robust_label_has_grid;                                         *)
(* TR_TENSOR_ROBUST_BOOK_AMPLIFIES_OF_HAS_GRID).                             *)
(*                                                                           *)
(*   tr_tensor_robust_embedding L TT M U f  f is a local embedding of L, TT  *)
(*                                          in M, U, bijective on supports   *)
(*   tr_tensor_robust_label (type), tr_tensor_robust_label_mk G x y z,       *)
(*   tr_tensor_robust_label_group t, _x t, _y t, _z t,                       *)
(*   tr_tensor_robust_label_valid t         triangle labels                  *)
(*   tr_tensor_robust_label_index t, _layout t, _cost t                      *)
(*   tr_tensor_robust_book (type), tr_tensor_robust_book_mk Is lab,          *)
(*   tr_tensor_robust_book_i b, _lab b, _valid b   books of labels           *)
(*   tr_tensor_robust_book_index b, _layout b, _tensor b, _cost b            *)
(*   tr_tensor_robust_book_representable L TT w   L, TT embed in a valid     *)
(*                                          book of cost w                   *)
(*   tr_tensor_robust_book_diag b, _similar b x y  the support subgroup and  *)
(*                                          similarity                       *)
(*   tr_tensor_robust_label_u t, _v t, _offset t R i j, _place t R ofs c z,  *)
(*   _extract t W delta Us f Hs, _has_grid t   the packing grid of a label   *)
(*   tr_tensor_robust_cell R                the cells (i,j) with i, j < R    *)
(*   tr_tensor_robust_book_copies b R, _tiles b R, _place b R u z,           *)
(*   _bundle b W                            the packing grid of a book       *)
(*   tr_tensor_robust_ixprod_group G H, tr_tensor_robust_ixpi_group J G      *)
(*                     (products of groups on idx codes, for the groups of   *)
(*                      the index formats)                                   *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_robust_amplifier_spec.ml and    *)
(* Tensor/tr_tensor_robust_routes.ml): the plane is real^2 with dist;        *)
(* layouts (real^2)layout, tensors idx -> complex, wires (real^2)wires; that *)
(* a tensor is not zero is nonvanishing at a point of the format.            *)
(* - tr_tensor_robust_embedding is a predicate on the map f: f is injective  *)
(*   on the format of L, and its range is the image of the format.           *)
(*   TR_TENSOR_ROBUST_EMBEDDING_TRANS is about the composite map.            *)
(*   TR_TENSOR_ROBUST_AMPLIFIER_PULL is a theorem on the existence predicate *)
(*   tr_tensor_robust_amplifier.                                             *)
(* - A label is a record (define_type) with an abelian group G:idx group on  *)
(*   a finite carrier of idx codes (as in RH/rh_label_shares.ml) and the     *)
(*   points x, y, z, with the validity predicate                             *)
(*   tr_tensor_robust_label_valid (abelian_group, FINITE carrier). Its index *)
(*   format tr_tensor_robust_label_index t is ixprod A (ixprod A A), A the   *)
(*   carrier; its tensor is tr_tensor_triple complex_ring (independent of    *)
(*   t; no constant). The group of the index format is                       *)
(*   tr_tensor_robust_label_index_group t (the product group on the codes);  *)
(*   differences there are its group_div.                                    *)
(* - A book is the record of a set Is of idx and lab : idx -> label, with    *)
(*   tr_tensor_robust_book_valid (Is finite, labels valid on Is). Its index  *)
(*   format tr_tensor_robust_book_index b is ixpi over Is,                   *)
(*   tr_tensor_robust_book_layout b the pi layout,                           *)
(*   tr_tensor_robust_book_tensor b the tpi of triple tensors; its group is  *)
(*   tr_tensor_robust_book_index_group b (pointwise,                         *)
(*   tr_tensor_robust_ixpi_group). tr_tensor_robust_book_diag b is the set   *)
(*   of the points of the index format where the tensor does not vanish, a   *)
(*   subgroup (TR_TENSOR_ROBUST_BOOK_DIAG); tr_tensor_robust_book_similar b  *)
(*   x y is group_div x y in tr_tensor_robust_book_diag b.                   *)
(* - tr_tensor_robust_book_representable is the existence of a valid book    *)
(*   and an embedding map. In TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_PI the     *)
(*   index set K is a finite set of any type.                                *)
(* - Packing: tr_tensor_robust_cell R is the set of (i,j):num#num with i, j  *)
(*   < R; tr_tensor_robust_book_copies b R is                                *)
(*   cartesian_product Is (\i. tr_tensor_robust_cell R) (functions idx ->    *)
(*   num#num), and tr_tensor_robust_book_tiles b R is the CROSS of the       *)
(*   numbers below R with it. tr_tensor_robust_label_extract (a              *)
(*   tr_tensor_robust_can_route with a pi over the tiles Us and the wire     *)
(*   copies Hs) takes sets Us, Hs of any types. For all large R              *)
(*   (tr_tensor_robust_label_has_grid) is ?N. !R. N <= R ==> ... .           *)
(*   tr_tensor_robust_book_bundle b W has the edges                          *)
(*   ixsigma Is (\i. tr_tensor_wires_e (W i)), built with                    *)
(*   tr_tensor_wires_mk; a point of its index format restricts to W i by     *)
(*   ixfun over the edges of W i of the coordinates ixpair i e.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 88 of the 90 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/grouptheory.ml";;
needs "Tensor/tr_tensor_robust_routes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Local embeddings bijective on supports.                                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_embedding = new_definition
 `tr_tensor_robust_embedding (L:(real^2)layout) (TT:idx->complex)
                             (M:(real^2)layout) (U:idx->complex) (f:idx->idx) <=>
    (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
           f x = f y ==> x = y) /\
    tr_tensor_layout_local L M f /\
    (!x. x IN tr_tensor_layout_fmt L
         ==> (~(TT x = Cx(&0)) <=> ~(U (f x) = Cx(&0)))) /\
    (!y. y IN tr_tensor_layout_fmt M /\ ~(U y = Cx(&0))
         ==> ?x. x IN tr_tensor_layout_fmt L /\ f x = y)`;;

let TR_TENSOR_ROBUST_EMBEDDING_TRANS = prove
 (`!(L:(real^2)layout) TT M U N V f g.
        tr_tensor_robust_embedding L TT M U f /\
        tr_tensor_robust_embedding M U N V g
        ==> tr_tensor_robust_embedding L TT N V (\x. g (f x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_embedding] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> EVERY (map2 LABEL_TAC ["fi";"fl";"fg";"fc"] (CONJUNCTS th)))
   (fun th -> EVERY (map2 LABEL_TAC ["gi";"gl";"gg";"gc"] (CONJUNCTS th)))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_COMP];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_ROBUST_LABELS_LOCAL_PI_MAP = prove
 (`!(Us:B->bool) (L:(real^2)layout) M (place:B->real^2->real^2) f.
        FINITE Us /\ tr_tensor_layout_local L M f
        ==> tr_tensor_layout_local
              (tr_tensor_layout_pi Us (\u. tr_tensor_layout_map L (place u)))
              (tr_tensor_layout_pi Us (\u. tr_tensor_layout_map M (place u)))
              (\x. ixfun Us (\u. f (ixapp Us x u)))`,
  SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_MAP;
          TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_IN_IXPI; TR_TENSOR_LAYOUT_LOCAL_IN]);;

let TR_TENSOR_ROBUST_AMPLIFIER_PULL = prove
 (`!(L:(real^2)layout) TT M U r w W e R f.
        tr_tensor_robust_amplifier M U r w W e R /\
        tr_tensor_robust_embedding L TT M U f /\
        (!x y. x IN tr_tensor_layout_fmt M /\ y IN tr_tensor_layout_fmt M /\
               tr_tensor_robust_confusable (\z. ~(U z = Cx(&0))) x y
               ==> r x y)
        ==> tr_tensor_robust_amplifier L TT
              (tr_tensor_robust_confusable (\x. ~(TT x = Cx(&0)))) w W e R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_amplifier] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `Us:idx->bool` (X_CHOOSE_THEN `Hs:idx->bool`
     (X_CHOOSE_THEN `place:idx->real^2->real^2` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "hr"))) THEN
  REWRITE_TAC[tr_tensor_robust_embedding] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC ["fi";"fl";"fg";"fc"] (CONJUNCTS th))) THEN
  MAP_EVERY EXISTS_TAC [`Us:idx->bool`; `Hs:idx->bool`; `place:idx->real^2->real^2`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_CAN_ROUTE_PULL THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_pi Us (\u. tr_tensor_layout_map (M:(real^2)layout)
                                   ((place:idx->real^2->real^2) u))`;
    `\x. !u. u IN (Us:idx->bool) ==> ~((U:idx->complex) (ixapp Us x u) = Cx(&0))`;
    `\x y. !u. u IN (Us:idx->bool) ==> (r:idx->idx->bool) (ixapp Us x u) (ixapp Us y u)`;
    `tr_tensor_layout_pi (Hs:idx->bool) (\h. tr_tensor_wires_layout (W:(real^2)wires))`;
    `\x. !h. h IN (Hs:idx->bool) ==> ~(tr_tensor_wires_tensor complex_ring (W:(real^2)wires)
                              (ixapp Hs x h) = Cx(&0))`;
    `\x. ixfun (Us:idx->bool) (\u. (f:idx->idx) (ixapp Us x u))`;
    `\z:idx. z`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_ID] THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_LABELS_LOCAL_PI_MAP] THEN
  SUBGOAL_THEN
   `!N:(real^2)layout.
      tr_tensor_layout_fmt (tr_tensor_layout_pi Us
         (\u. tr_tensor_layout_map N ((place:idx->real^2->real^2) u))) =
      ixpi Us (\u. tr_tensor_layout_fmt N)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N:(real^2)layout x u. x IN ixpi (Us:idx->bool) (\u. tr_tensor_layout_fmt N) /\ u IN Us
                           ==> ixapp Us x u IN tr_tensor_layout_fmt N`
  ASSUME_TAC THENL [TR_IX_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`Us:idx->bool`;
      `\u:idx. tr_tensor_layout_fmt (L:(real^2)layout)`;
      `\u:idx. tr_tensor_layout_fmt (L:(real^2)layout)`] TR_BASIC_IXPI_EXT) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `x:idx` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!u. ?y. u IN (Us:idx->bool) ==> y IN tr_tensor_layout_fmt (L:(real^2)layout) /\
                                     (f:idx->idx) y = ixapp Us x u`
    MP_TAC THENL
     [ASM_SIMP_TAC[RIGHT_EXISTS_IMP_THM];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `y:idx->idx`)] THEN
    EXISTS_TAC `ixfun (Us:idx->bool) (y:idx->idx)` THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ_IXAPP];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `u:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ixapp (Us:idx->bool) x (u:idx) IN tr_tensor_layout_fmt (L:(real^2)layout) /\
                  ixapp Us y u IN tr_tensor_layout_fmt L`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN; tr_tensor_robust_confusable]]);;

(* ------------------------------------------------------------------------- *)
(* Groups on idx codes: products and pi products.                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_ixprod_group = new_definition
 `tr_tensor_robust_ixprod_group (G:idx group) (H:idx group) =
    group(ixprod (group_carrier G) (group_carrier H),
          ixpair (group_id G) (group_id H),
          (\p. ixpair (group_inv G (ixfst p)) (group_inv H (ixsnd p))),
          (\p q. ixpair (group_mul G (ixfst p) (ixfst q))
                        (group_mul H (ixsnd p) (ixsnd q))))`;;

let TR_TENSOR_ROBUST_IXPROD_GROUP = prove
 (`!G H:idx group.
        group_carrier (tr_tensor_robust_ixprod_group G H) =
        ixprod (group_carrier G) (group_carrier H) /\
        group_id (tr_tensor_robust_ixprod_group G H) =
        ixpair (group_id G) (group_id H) /\
        (!p. group_inv (tr_tensor_robust_ixprod_group G H) p =
             ixpair (group_inv G (ixfst p)) (group_inv H (ixsnd p))) /\
        (!p q. group_mul (tr_tensor_robust_ixprod_group G H) p q =
               ixpair (group_mul G (ixfst p) (ixfst q))
                      (group_mul H (ixsnd p) (ixsnd q)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl tr_tensor_robust_ixprod_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM tr_tensor_robust_ixprod_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
                TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    SIMP_TAC GROUP_PROPERTIES;
    ASM_SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let tr_tensor_robust_ixpi_group = new_definition
 `tr_tensor_robust_ixpi_group (J:B->bool) (G:B->idx group) =
    group(ixpi J (\i. group_carrier (G i)),
          ixfun J (\i. group_id (G i)),
          (\x. ixfun J (\i. group_inv (G i) (ixapp J x i))),
          (\x y. ixfun J (\i. group_mul (G i) (ixapp J x i) (ixapp J y i))))`;;

let TR_TENSOR_ROBUST_IXPI_GROUP = prove
 (`!(J:B->bool) (G:B->idx group).
        FINITE J
        ==> group_carrier (tr_tensor_robust_ixpi_group J G) =
            ixpi J (\i. group_carrier (G i)) /\
            group_id (tr_tensor_robust_ixpi_group J G) =
            ixfun J (\i. group_id (G i)) /\
            (!x. group_inv (tr_tensor_robust_ixpi_group J G) x =
                 ixfun J (\i. group_inv (G i) (ixapp J x i))) /\
            (!x y. group_mul (tr_tensor_robust_ixpi_group J G) x y =
                   ixfun J (\i. group_mul (G i) (ixapp J x i) (ixapp J y i)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl tr_tensor_robust_ixpi_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM tr_tensor_robust_ixpi_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPI] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ;
                 GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_MUL_ASSOC;
                 GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL_LINV; GROUP_MUL_RINV];
    ASM_SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

(* ------------------------------------------------------------------------- *)
(* Triangle labels.                                                          *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_LABEL_INDUCT,TR_TENSOR_ROBUST_LABEL_RECURSION =
  define_type
   "tr_tensor_robust_label =
      tr_tensor_robust_label_mk (idx group) (real^2) (real^2) (real^2)";;

let tr_tensor_robust_label_group = define
 `tr_tensor_robust_label_group
    (tr_tensor_robust_label_mk (G:idx group) (x:real^2) (y:real^2) (z:real^2)) =
  G`;;

let tr_tensor_robust_label_x = define
 `tr_tensor_robust_label_x
    (tr_tensor_robust_label_mk (G:idx group) (x:real^2) (y:real^2) (z:real^2)) =
  x`;;

let tr_tensor_robust_label_y = define
 `tr_tensor_robust_label_y
    (tr_tensor_robust_label_mk (G:idx group) (x:real^2) (y:real^2) (z:real^2)) =
  y`;;

let tr_tensor_robust_label_z = define
 `tr_tensor_robust_label_z
    (tr_tensor_robust_label_mk (G:idx group) (x:real^2) (y:real^2) (z:real^2)) =
  z`;;

let tr_tensor_robust_label_valid = new_definition
 `tr_tensor_robust_label_valid (t:tr_tensor_robust_label) <=>
    abelian_group (tr_tensor_robust_label_group t) /\
    FINITE (group_carrier (tr_tensor_robust_label_group t))`;;

let tr_tensor_robust_label_index = new_definition
 `tr_tensor_robust_label_index (t:tr_tensor_robust_label) =
    ixprod (group_carrier (tr_tensor_robust_label_group t))
           (ixprod (group_carrier (tr_tensor_robust_label_group t))
                   (group_carrier (tr_tensor_robust_label_group t)))`;;

let tr_tensor_robust_label_index_group = new_definition
 `tr_tensor_robust_label_index_group (t:tr_tensor_robust_label) =
    tr_tensor_robust_ixprod_group (tr_tensor_robust_label_group t)
      (tr_tensor_robust_ixprod_group (tr_tensor_robust_label_group t)
                                     (tr_tensor_robust_label_group t))`;;

let tr_tensor_robust_label_layout = new_definition
 `tr_tensor_robust_label_layout (t:tr_tensor_robust_label) =
    tr_tensor_layout_triple (tr_tensor_robust_label_x t)
      (tr_tensor_robust_label_y t) (tr_tensor_robust_label_z t)
      (group_carrier (tr_tensor_robust_label_group t))`;;

let tr_tensor_robust_label_cost = new_definition
 `tr_tensor_robust_label_cost (t:tr_tensor_robust_label) =
    tr_tensor_perim3 dist (tr_tensor_robust_label_x t)
      (tr_tensor_robust_label_y t) (tr_tensor_robust_label_z t) *
    tr_tensor_bits (group_carrier (tr_tensor_robust_label_group t))`;;

let TR_TENSOR_ROBUST_LABELS_FMT_TRIPLE = prove
 (`!(a:real^2) b c X.
        FINITE X
        ==> tr_tensor_layout_fmt (tr_tensor_layout_triple a b c X) =
            ixprod X (ixprod X X)`,
  SIMP_TAC[tr_tensor_layout_triple; TR_TENSOR_LAYOUT_REL_PROD;
           TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_REL_WIRE]);;

let TR_TENSOR_ROBUST_LABEL_LAYOUT_FMT = prove
 (`!t. tr_tensor_robust_label_valid t
       ==> tr_tensor_layout_fmt (tr_tensor_robust_label_layout t) =
           tr_tensor_robust_label_index t`,
  SIMP_TAC[tr_tensor_robust_label_valid; tr_tensor_robust_label_layout;
           tr_tensor_robust_label_index; TR_TENSOR_ROBUST_LABELS_FMT_TRIPLE]);;

(* ------------------------------------------------------------------------- *)
(* Books of labels.                                                          *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_BOOK_INDUCT,TR_TENSOR_ROBUST_BOOK_RECURSION =
  define_type
   "tr_tensor_robust_book =
      tr_tensor_robust_book_mk (idx->bool) (idx->tr_tensor_robust_label)";;

let tr_tensor_robust_book_i = define
 `tr_tensor_robust_book_i
    (tr_tensor_robust_book_mk (Is:idx->bool) (lab:idx->tr_tensor_robust_label)) =
  Is`;;

let tr_tensor_robust_book_lab = define
 `tr_tensor_robust_book_lab
    (tr_tensor_robust_book_mk (Is:idx->bool) (lab:idx->tr_tensor_robust_label)) =
  lab`;;

let tr_tensor_robust_book_valid = new_definition
 `tr_tensor_robust_book_valid (b:tr_tensor_robust_book) <=>
    FINITE (tr_tensor_robust_book_i b) /\
    !i. i IN tr_tensor_robust_book_i b
        ==> tr_tensor_robust_label_valid (tr_tensor_robust_book_lab b i)`;;

let tr_tensor_robust_book_index = new_definition
 `tr_tensor_robust_book_index (b:tr_tensor_robust_book) =
    ixpi (tr_tensor_robust_book_i b)
      (\i. tr_tensor_robust_label_index (tr_tensor_robust_book_lab b i))`;;

let tr_tensor_robust_book_index_group = new_definition
 `tr_tensor_robust_book_index_group (b:tr_tensor_robust_book) =
    tr_tensor_robust_ixpi_group (tr_tensor_robust_book_i b)
      (\i. tr_tensor_robust_label_index_group (tr_tensor_robust_book_lab b i))`;;

let tr_tensor_robust_book_layout = new_definition
 `tr_tensor_robust_book_layout (b:tr_tensor_robust_book) =
    tr_tensor_layout_pi (tr_tensor_robust_book_i b)
      (\i. tr_tensor_robust_label_layout (tr_tensor_robust_book_lab b i))`;;

let tr_tensor_robust_book_tensor = new_definition
 `tr_tensor_robust_book_tensor (b:tr_tensor_robust_book) =
    tr_tensor_tpi complex_ring (tr_tensor_robust_book_i b)
      (\i. tr_tensor_triple complex_ring)`;;

let tr_tensor_robust_book_cost = new_definition
 `tr_tensor_robust_book_cost (b:tr_tensor_robust_book) =
    sum (tr_tensor_robust_book_i b)
      (\i. tr_tensor_robust_label_cost (tr_tensor_robust_book_lab b i))`;;

let TR_TENSOR_ROBUST_BOOK_LAYOUT_FMT = prove
 (`!b. tr_tensor_robust_book_valid b
       ==> tr_tensor_layout_fmt (tr_tensor_robust_book_layout b) =
           tr_tensor_robust_book_index b`,
  ASM_SMT_TAC[tr_tensor_robust_book_valid; tr_tensor_robust_book_layout;
    tr_tensor_robust_book_index; TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXPI_EQ;
    TR_TENSOR_ROBUST_LABEL_LAYOUT_FMT]);;

let TR_TENSOR_ROBUST_BOOK_TENSOR_NE_ZERO = prove
 (`!b x. tr_tensor_robust_book_valid b
         ==> (~(tr_tensor_robust_book_tensor b x = Cx(&0)) <=>
              !i. i IN tr_tensor_robust_book_i b
                  ==> ~(tr_tensor_triple complex_ring
                          (ixapp (tr_tensor_robust_book_i b) x i) = Cx(&0)))`,
  SIMP_TAC[tr_tensor_robust_book_valid; tr_tensor_robust_book_tensor;
           TR_TENSOR_ROBUST_TPI_NE_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Representability by a book.                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_book_representable = new_definition
 `tr_tensor_robust_book_representable (L:(real^2)layout) (TT:idx->complex) w <=>
    ?b f. tr_tensor_robust_book_valid b /\ w = tr_tensor_robust_book_cost b /\
          tr_tensor_robust_embedding L TT (tr_tensor_robust_book_layout b)
            (tr_tensor_robust_book_tensor b) f`;;

let TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_PULL = prove
 (`!(L:(real^2)layout) TT M U w f.
        tr_tensor_robust_book_representable M U w /\
        tr_tensor_robust_embedding L TT M U f
        ==> tr_tensor_robust_book_representable L TT w`,
  ASM_SMT_TAC[tr_tensor_robust_book_representable; TR_TENSOR_ROBUST_EMBEDDING_TRANS]);;

let TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_SINGLE = prove
 (`!t. tr_tensor_robust_label_valid t
       ==> tr_tensor_robust_book_representable (tr_tensor_robust_label_layout t)
             (tr_tensor_triple complex_ring) (tr_tensor_robust_label_cost t)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_robust_book_representable] THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_robust_book_mk {ixunit} (\i. t)`;
    `\x:idx. ixfun {ixunit} (\i:idx. x)`] THEN
  ASM_SIMP_TAC[tr_tensor_robust_book_valid; tr_tensor_robust_book_cost;
    tr_tensor_robust_book_layout; tr_tensor_robust_book_tensor; tr_tensor_robust_book_i;
    tr_tensor_robust_book_lab; FINITE_SING; SUM_SING; tr_tensor_robust_embedding;
    TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXFUN_EQ; IN_SING; FORALL_UNWIND_THM2;
    TR_TENSOR_ROBUST_TPI_NE_ZERO; TR_BASIC_IXAPP_IXFUN] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_PI; FINITE_SING; TR_TENSOR_LAYOUT_LOCAL_ID];
    X_GEN_TAC `y:idx` THEN STRIP_TAC THEN
    EXISTS_TAC `ixapp {ixunit} y ixunit` THEN ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_SING;
      TR_BASIC_IXFUN_EQ_IXAPP]]);;

let TR_TENSOR_ROBUST_LABELS_ABELIAN_GROUP_ON = prove
 (`!X:idx->bool.
        FINITE X /\ ~(X = {})
        ==> ?G:idx group. group_carrier G = X /\ abelian_group G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_group (CARD(X:idx->bool))`; `X:idx->bool`]
    ISOMORPHIC_COPY_OF_GROUP) THEN
  ASM_SMT_TAC[CARD_EQ_0; CARD_EQ_CARD; FINITE_INTEGER_MOD_GROUP; ORDER_INTEGER_MOD_GROUP;
              ISOMORPHIC_GROUP_ABELIANNESS; ABELIAN_INTEGER_MOD_GROUP]);;

let TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_OF_TRIPLE = prove
 (`!a b c:real^2 X.
        FINITE X /\ ~(X = {})
        ==> tr_tensor_robust_book_representable (tr_tensor_layout_triple a b c X)
              (tr_tensor_triple complex_ring)
              (tr_tensor_perim3 dist a b c * tr_tensor_bits X)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_ROBUST_LABELS_ABELIAN_GROUP_ON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:idx group` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `tr_tensor_robust_label_mk G a b c`
    TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_SINGLE) THEN
  ASM_SMT_TAC[tr_tensor_robust_label_valid; tr_tensor_robust_label_layout;
              tr_tensor_robust_label_cost; tr_tensor_robust_label_group;
              tr_tensor_robust_label_x; tr_tensor_robust_label_y; tr_tensor_robust_label_z]);;

let TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_OF_WIRE = prove
 (`!a b:real^2 X.
        FINITE X /\ ~(X = {})
        ==> tr_tensor_robust_book_representable (tr_tensor_layout_wire a b X)
              (tr_tensor_wire complex_ring) (dist(a,b) * tr_tensor_bits X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dist(a:real^2,b) = tr_tensor_perim3 dist a b b` SUBST1_TAC THENL
   [ASM_SMT_TAC[tr_tensor_perim3; DIST_REFL; DIST_SYM]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_PULL THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_triple (a:real^2) b b X`; `tr_tensor_triple complex_ring`;
    `\p:idx. ixpair (ixfst p) (ixpair (ixsnd p) (ixsnd p))`] THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_OF_TRIPLE; tr_tensor_robust_embedding;
    TR_TENSOR_ROBUST_LABELS_FMT_TRIPLE; TR_TENSOR_LAYOUT_REL_WIRE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
              TR_BASIC_IXPAIR; TR_TENSOR_TENSORS_COMPLEX] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_SIMP_TAC[tr_tensor_layout_triple; TR_TENSOR_LAYOUT_LOCAL_PROD; tr_tensor_layout_wire;
                 TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_SND];
    ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR]]);;

let TR_TENSOR_ROBUST_LABELS_FORALL_IN_IXSIGMA = prove
 (`!J B P. (!p. p IN ixsigma J B ==> P p) <=>
           (!a b. a IN J /\ b IN B a ==> P (ixpair a b))`,
  MATCH_ACCEPT_TAC TR_BASIC_FORALL_IN_IXSIGMA);;

let TR_TENSOR_ROBUST_LABELS_SUM_IXSIGMA = prove
 (`!J B (f:idx->real).
        FINITE J /\ (!a. a IN J ==> FINITE (B a))
        ==> sum (ixsigma J B) f = sum J (\a. sum (B a) (\b. f (ixpair a b)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_SUM_PRODUCT] THEN
  MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`\p:idx. ixfst p,ixsnd p`; `\(a:idx,b:idx). ixpair a b`] THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_LABELS_FORALL_IN_IXSIGMA; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
               TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXSIGMA]);;

let TR_TENSOR_ROBUST_LABELS_IXAPP_IN = prove
 (`!J (D:B->(S)layout) x i.
        FINITE J /\ x IN ixpi J (\i. tr_tensor_layout_fmt (D i)) /\ i IN J
        ==> ixapp J x i IN tr_tensor_layout_fmt (D i)`,
  SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_PI = prove
 (`!(K:B->bool) (L:B->(real^2)layout) TT w.
        FINITE K /\
        (!k. k IN K ==> tr_tensor_robust_book_representable (L k) (TT k) (w k))
        ==> tr_tensor_robust_book_representable (tr_tensor_layout_pi K L)
              (tr_tensor_tpi complex_ring K TT) (sum K w)`,
REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_book_representable] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:B->tr_tensor_robust_book`
    (X_CHOOSE_THEN `ff:B->idx->idx` ASSUME_TAC)) THEN
  MP_TAC(ISPEC `K:B->bool` TR_TENSOR_ROBUST_IDX_CODE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->idx` (X_CHOOSE_THEN `gi:idx->B` ASSUME_TAC)) THEN
MAP_EVERY EXISTS_TAC
   [`tr_tensor_robust_book_mk
       (ixsigma (IMAGE (g:B->idx) K)
          (\c. tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) ((gi:idx->B) c))))
       (\p. tr_tensor_robust_book_lab (bb (gi (ixfst p))) (ixsnd p))`;
    `\x. ixfun (ixsigma (IMAGE (g:B->idx) K)
          (\c. tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) ((gi:idx->B) c))))
          (\p. ixapp (tr_tensor_robust_book_i (bb (gi (ixfst p))))
                 ((ff:B->idx->idx) (gi (ixfst p)) (ixapp (K:B->bool) x (gi (ixfst p))))
                 (ixsnd p))`] THEN
  REWRITE_TAC[tr_tensor_robust_book_valid; tr_tensor_robust_book_cost;
              tr_tensor_robust_book_layout; tr_tensor_robust_book_tensor;
              tr_tensor_robust_book_i; tr_tensor_robust_book_lab] THEN
SUBGOAL_THEN `!k. k IN K ==> FINITE (tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) k)) /\
     (!j. j IN tr_tensor_robust_book_i (bb k) ==> tr_tensor_robust_label_valid (tr_tensor_robust_book_lab (bb k) j))` ASSUME_TAC THENL
  [ASM_SMT_TAC[tr_tensor_robust_book_valid]; ALL_TAC] THEN
SUBGOAL_THEN `FINITE (ixsigma (IMAGE (g:B->idx) K) (\c. tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) ((gi:idx->B) c))))` ASSUME_TAC THENL
  [MATCH_MP_TAC TR_BASIC_FINITE_IXSIGMA THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE]; ALL_TAC] THEN
ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_ROBUST_LABELS_FORALL_IN_IXSIGMA; FORALL_IN_IMAGE; TR_BASIC_IXPAIR;
                 IMP_CONJ; RIGHT_FORALL_IMP_THM];
    ALL_TAC] THEN
CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_ROBUST_LABELS_SUM_IXSIGMA; FINITE_IMAGE; FORALL_IN_IMAGE;
                 TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[SUM_IMAGE; SUM_EQ; o_THM; tr_tensor_robust_book_cost];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!k. k IN K ==>
      (!x y. x IN tr_tensor_layout_fmt ((L:B->(real^2)layout) k) /\
             y IN tr_tensor_layout_fmt (L k) /\
             (ff:B->idx->idx) k x = ff k y ==> x = y) /\
      tr_tensor_layout_local (L k)
        (tr_tensor_layout_pi (tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) k))
           (\j. tr_tensor_robust_label_layout (tr_tensor_robust_book_lab (bb k) j)))
        (ff k) /\
      (!x. x IN tr_tensor_layout_fmt (L k)
           ==> (~((TT:B->idx->complex) k x = Cx(&0)) <=>
                !j. j IN tr_tensor_robust_book_i (bb k)
                    ==> ~(tr_tensor_triple complex_ring
                            (ixapp (tr_tensor_robust_book_i (bb k)) (ff k x) j) =
                          Cx(&0)))) /\
      (!y. y IN ixpi (tr_tensor_robust_book_i (bb k))
                  (\j. tr_tensor_layout_fmt (tr_tensor_robust_label_layout
                         (tr_tensor_robust_book_lab (bb k) j))) /\
           (!j. j IN tr_tensor_robust_book_i (bb k)
                ==> ~(tr_tensor_triple complex_ring
                        (ixapp (tr_tensor_robust_book_i (bb k)) y j) = Cx(&0)))
           ==> ?x. x IN tr_tensor_layout_fmt (L k) /\ ff k x = y) /\
      (!x. x IN tr_tensor_layout_fmt (L k)
           ==> ff k x IN ixpi (tr_tensor_robust_book_i (bb k))
                  (\j. tr_tensor_layout_fmt (tr_tensor_robust_label_layout
                         (tr_tensor_robust_book_lab (bb k) j))))`
  MP_TAC THENL
   [ASM_SMT_TAC[tr_tensor_robust_embedding; tr_tensor_robust_book_layout; TR_TENSOR_LAYOUT_REL_PI;
                TR_TENSOR_ROBUST_BOOK_TENSOR_NE_ZERO; TR_TENSOR_LAYOUT_LOCAL_IN];
    ALL_TAC] THEN
DISCH_THEN(fun emb ->
ABBREV_TAC `Is = ixsigma (IMAGE (g:B->idx) K) (\c. tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) ((gi:idx->B) c)))` THEN
SUBGOAL_THEN `!P. (!p. p IN Is ==> P p) <=>
     (!k j. k IN K /\ j IN tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) k)
            ==> P (ixpair ((g:B->idx) k) j))` (LABEL_TAC "fis") THENL
  [EXPAND_TAC "Is" THEN
   ASM_SIMP_TAC[TR_TENSOR_ROBUST_LABELS_FORALL_IN_IXSIGMA; IMP_CONJ; RIGHT_FORALL_IMP_THM;
     FORALL_IN_IMAGE]; ALL_TAC] THEN
SUBGOAL_THEN `!k j. k IN K /\ j IN tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) k)
                      ==> ixpair ((g:B->idx) k) j IN Is` (LABEL_TAC "mis") THENL
  [ASM_SMT_TAC[]; ALL_TAC] THEN
ASM_SIMP_TAC[tr_tensor_robust_embedding; TR_TENSOR_LAYOUT_REL_PI] THEN
REPEAT CONJ_TAC THENL
 [REPEAT GEN_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXPAIR] THEN
  STRIP_TAC THEN
MATCH_MP_TAC(ISPECL [`K:B->bool`; `\k:B. tr_tensor_layout_fmt ((L:B->(real^2)layout) k)`;
                        `\k:B. tr_tensor_layout_fmt ((L:B->(real^2)layout) k)`] TR_BASIC_IXPI_EXT) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:B` THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:B` emb) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let [i1;l1;g1;c1;m1] = CONJUNCTS th in
     MATCH_MP_TAC i1 THEN ASSUME_TAC m1) THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_LABELS_IXAPP_IN; TR_BASIC_IXPI_EXT];
ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXAPP_IXFUN;
  TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXPAIR] THEN
  MP_TAC(GEN `k:B` (DISCH `(k:B) IN K`
    (CONJUNCT1(CONJUNCT2(UNDISCH(SPEC `k:B` emb)))))) THEN
  ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_IN];
X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_TPI_NE_ZERO; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `!k. k IN K
        ==> (~((TT:B->idx->complex) k (ixapp K x k) = Cx(&0)) <=>
             !j. j IN tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) k)
                 ==> ~(tr_tensor_triple complex_ring
                         (ixapp (tr_tensor_robust_book_i (bb k))
                            ((ff:B->idx->idx) k (ixapp K x k)) j) = Cx(&0)))`
  (fun th -> SIMP_TAC[th]) THENL
   [X_GEN_TAC `k:B` THEN DISCH_TAC THEN
    MP_TAC(SPEC `k:B` emb) THEN
    ASM_SMT_TAC[TR_TENSOR_ROBUST_LABELS_IXAPP_IN];
    MESON_TAC[]];
X_GEN_TAC `y:idx` THEN ASM_SIMP_TAC[TR_TENSOR_ROBUST_TPI_NE_ZERO] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!k j. k IN K /\ j IN tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) k)
          ==> ixapp Is y (ixpair ((g:B->idx) k) j) IN
              tr_tensor_layout_fmt (tr_tensor_robust_label_layout
                (tr_tensor_robust_book_lab (bb k) j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Is:idx->bool`;
                   `\i. tr_tensor_robust_label_layout (tr_tensor_robust_book_lab
                     ((bb:B->tr_tensor_robust_book) ((gi:idx->B) (ixfst i))) (ixsnd i))`;
                   `y:idx`; `ixpair ((g:B->idx) k) j`] TR_TENSOR_ROBUST_LABELS_IXAPP_IN) THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ?x. k IN K
            ==> x IN tr_tensor_layout_fmt ((L:B->(real^2)layout) k) /\
                (ff:B->idx->idx) k x =
                ixfun (tr_tensor_robust_book_i ((bb:B->tr_tensor_robust_book) k))
                  (\j. ixapp Is y (ixpair ((g:B->idx) k) j))`
  MP_TAC THENL
   [X_GEN_TAC `k:B` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(SPEC `k:B` emb) THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `xx:B->idx`)] THEN
  EXISTS_TAC `ixfun (K:B->bool) xx` THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_EQ_IXAPP] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN]]));;

let TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_PROD = prove
 (`!(L:(real^2)layout) TT M U p q.
        tr_tensor_robust_book_representable L TT p /\
        tr_tensor_robust_book_representable M U q
        ==> tr_tensor_robust_book_representable (tr_tensor_layout_prod L M)
              (tr_tensor_tmul complex_ring TT U) (p + q)`,
REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:bool)`; `\k. if k then (L:(real^2)layout) else M`;
                 `\k. if k then (TT:idx->complex) else U`;
                 `\k. if k then (p:real) else q`]
    TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_PI) THEN
  ASM_REWRITE_TAC[FINITE_BOOL; FORALL_BOOL_THM] THEN
  SUBGOAL_THEN `sum (:bool) (\k. if k then (p:real) else q) = p + q` SUBST1_TAC THENL
   [SUBGOAL_THEN `(:bool) = {T,F}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY];
    DISCH_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_PULL THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_pi (:bool) (\k. if k then (L:(real^2)layout) else M)`;
    `tr_tensor_tpi complex_ring (:bool) (\k. if k then (TT:idx->complex) else U)`;
    `\p:idx. ixfun (:bool) (\k. if k then ixfst p else ixsnd p)`] THEN
  ASM_SIMP_TAC[tr_tensor_robust_embedding; TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_PROD;
    FINITE_BOOL; TR_BASIC_IXFUN_EQ; IN_UNIV; FORALL_BOOL_THM; TR_TENSOR_ROBUST_TPI_NE_ZERO;
    TR_BASIC_IXAPP_IXFUN] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
              TR_BASIC_IXPAIR; TR_TENSOR_TENSORS_COMPLEX; COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_PI; FINITE_BOOL; FORALL_BOOL_THM; ETA_AX;
                 TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_SND];
    X_GEN_TAC `y:idx` THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `ixpair (ixapp (:bool) y T) (ixapp (:bool) y F)` THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR; TR_TENSOR_ROBUST_LABELS_IXAPP_IN;
      FINITE_BOOL; TR_BASIC_IXFUN_EQ_IXAPP]]);;

let TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_OF_TARGET = prove
 (`!(L:(real^2)layout) TT w.
        tr_tensor_is_target L TT w
        ==> tr_tensor_robust_book_representable L TT w`,
MATCH_MP_TAC TR_TENSOR_IS_TARGET_INDUCT THEN
  REWRITE_TAC[TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_OF_WIRE;
              TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_OF_TRIPLE;
              TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_PROD;
              TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_PI] THEN
REPEAT STRIP_TAC THEN
  TR_ASM_MATCH_MP_TAC TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_PULL THEN
  ASM_REWRITE_TAC[tr_tensor_robust_embedding; tr_tensor_layout_local] THEN
  ASM_SMT_TAC[BIJ; INJ; SURJ; TR_TENSOR_LAYOUT_REL_IN]);;

(* ------------------------------------------------------------------------- *)
(* The support subgroup and similarity.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_book_diag = new_definition
 `tr_tensor_robust_book_diag (b:tr_tensor_robust_book) =
    {x | x IN tr_tensor_robust_book_index b /\
         ~(tr_tensor_robust_book_tensor b x = Cx(&0))}`;;

let TR_TENSOR_ROBUST_LABELS_LABEL_DIAG = prove
 (`!t. {p | p IN tr_tensor_robust_label_index t /\
            ~(tr_tensor_triple complex_ring p = Cx(&0))}
       subgroup_of tr_tensor_robust_label_index_group t`,
  GEN_TAC THEN
  REWRITE_TAC[subgroup_of; tr_tensor_robust_label_index_group; tr_tensor_robust_label_index;
    TR_TENSOR_ROBUST_IXPROD_GROUP; SUBSET; IN_ELIM_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_TENSOR_TENSORS_COMPLEX] THEN
  ASM_SMT_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; CX_INJ]);;

let TR_TENSOR_ROBUST_LABELS_IXPI_SUBGROUP = prove
 (`!(J:B->bool) (G:B->idx group) H.
        FINITE J /\ (!i. i IN J ==> H i subgroup_of G i)
        ==> ixpi J H subgroup_of tr_tensor_robust_ixpi_group J G`,
  ASM_SMT_TAC[subgroup_of; TR_TENSOR_ROBUST_IXPI_GROUP; TR_BASIC_IXPI_MONO; TR_BASIC_IXFUN_IN_IXPI;
    TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_ROBUST_LABELS_DIAG_EQ = prove
 (`!b. tr_tensor_robust_book_valid b
       ==> tr_tensor_robust_book_diag b =
           ixpi (tr_tensor_robust_book_i b)
             (\i. {p | p IN tr_tensor_robust_label_index (tr_tensor_robust_book_lab b i) /\
                       ~(tr_tensor_triple complex_ring p = Cx(&0))})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[tr_tensor_robust_book_valid]) THEN
  ASM_SIMP_TAC[tr_tensor_robust_book_diag; EXTENSION; IN_ELIM_THM;
               TR_TENSOR_ROBUST_BOOK_TENSOR_NE_ZERO] THEN
  ASM_SMT_TAC[tr_tensor_robust_book_index; TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_IN_IXPI]);;

let TR_TENSOR_ROBUST_BOOK_DIAG = prove
 (`!b. tr_tensor_robust_book_valid b
       ==> tr_tensor_robust_book_diag b subgroup_of
           tr_tensor_robust_book_index_group b`,
  ASM_SMT_TAC[TR_TENSOR_ROBUST_LABELS_DIAG_EQ; tr_tensor_robust_book_index_group;
    TR_TENSOR_ROBUST_LABELS_IXPI_SUBGROUP; TR_TENSOR_ROBUST_LABELS_LABEL_DIAG;
    tr_tensor_robust_book_valid]);;

let TR_TENSOR_ROBUST_BOOK_MEM_DIAG = prove
 (`!b x. x IN tr_tensor_robust_book_index b
         ==> (x IN tr_tensor_robust_book_diag b <=>
              ~(tr_tensor_robust_book_tensor b x = Cx(&0)))`,
  SIMP_TAC[tr_tensor_robust_book_diag; IN_ELIM_THM]);;

let tr_tensor_robust_book_similar = new_definition
 `tr_tensor_robust_book_similar (b:tr_tensor_robust_book) x y <=>
    group_div (tr_tensor_robust_book_index_group b) x y IN
    tr_tensor_robust_book_diag b`;;

let TR_TENSOR_ROBUST_LABELS_BOOK_INDEX_GROUP = prove
 (`!b. tr_tensor_robust_book_valid b
       ==> group_carrier (tr_tensor_robust_book_index_group b) =
           tr_tensor_robust_book_index b`,
  ASM_SIMP_TAC[tr_tensor_robust_book_valid; tr_tensor_robust_book_index_group;
               tr_tensor_robust_book_index; TR_TENSOR_ROBUST_IXPI_GROUP;
               tr_tensor_robust_label_index_group; TR_TENSOR_ROBUST_IXPROD_GROUP;
               tr_tensor_robust_label_index]);;

let TR_TENSOR_ROBUST_BOOK_SIMILAR_OF_CONFUSABLE = prove
 (`!b x y.
        tr_tensor_robust_book_valid b /\
        x IN tr_tensor_robust_book_index b /\ y IN tr_tensor_robust_book_index b /\
        tr_tensor_robust_confusable
          (\z. ~(tr_tensor_robust_book_tensor b z = Cx(&0))) x y
        ==> tr_tensor_robust_book_similar b x y`,
  SMT_TAC[tr_tensor_robust_confusable; tr_tensor_robust_book_similar;
          TR_TENSOR_ROBUST_BOOK_DIAG; TR_TENSOR_ROBUST_LABELS_BOOK_INDEX_GROUP;
          GROUP_DIV_REFL; IN_SUBGROUP_ID; IN_SUBGROUP_DIV; TR_TENSOR_ROBUST_BOOK_MEM_DIAG]);;

let TR_TENSOR_ROBUST_BOOK_SUFFICIENT = prove
 (`(!b. tr_tensor_robust_book_valid b
        ==> tr_tensor_robust_amplifies (tr_tensor_robust_book_layout b)
              (tr_tensor_robust_book_tensor b) (tr_tensor_robust_book_similar b)
              (tr_tensor_robust_book_cost b))
   ==> !(L:(real^2)layout) Y w.
         tr_tensor_is_target L Y w
         ==> tr_tensor_robust_amplifies L Y
               (tr_tensor_robust_confusable (\x. ~(Y x = Cx(&0)))) w`,
  DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_ROBUST_BOOK_REPRESENTABLE_OF_TARGET) THEN
  REWRITE_TAC[tr_tensor_robust_book_representable] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:tr_tensor_robust_book`
    (X_CHOOSE_THEN `f:idx->idx` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:tr_tensor_robust_book`) THEN
  ASM_REWRITE_TAC[tr_tensor_robust_amplifies] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `W:(real^2)wires` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `R:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_ROBUST_AMPLIFIER_PULL)) THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_BOOK_LAYOUT_FMT; TR_TENSOR_ROBUST_BOOK_SIMILAR_OF_CONFUSABLE]);;

(* ------------------------------------------------------------------------- *)
(* Packing grids: one label.                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_cell = new_definition
 `tr_tensor_robust_cell (R:num) = {(i,j) | (i:num) < R /\ (j:num) < R}`;;

let tr_tensor_robust_label_u = new_definition
 `tr_tensor_robust_label_u (t:tr_tensor_robust_label) =
    tr_tensor_robust_label_y t - tr_tensor_robust_label_x t`;;

let tr_tensor_robust_label_v = new_definition
 `tr_tensor_robust_label_v (t:tr_tensor_robust_label) =
    tr_tensor_robust_label_z t - tr_tensor_robust_label_y t`;;

let tr_tensor_robust_label_offset = new_definition
 `tr_tensor_robust_label_offset (t:tr_tensor_robust_label) R i j =
    inv(&R) % (&i % tr_tensor_robust_label_u t +
               &j % tr_tensor_robust_label_v t)`;;

let TR_TENSOR_ROBUST_LABEL_NORM_OFFSET_LE = prove
 (`!t R i j.
        0 < R /\ i <= R /\ j <= R
        ==> norm(tr_tensor_robust_label_offset t R i j) <=
            norm(tr_tensor_robust_label_u t) + norm(tr_tensor_robust_label_v t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_robust_label_offset] THEN
  SPEC_TAC(`tr_tensor_robust_label_u t`,`u:real^2`) THEN
  SPEC_TAC(`tr_tensor_robust_label_v t`,`v:real^2`) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_INV; REAL_ABS_NUM] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ;
    REAL_OF_NUM_LT] THEN
  TRANS_TAC REAL_LE_TRANS `norm(&i % (u:real^2)) + norm(&j % (v:real^2))` THEN
  REWRITE_TAC[NORM_TRIANGLE; NORM_MUL; REAL_ABS_NUM] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= r * x /\ b <= r * y ==> a + b <= (x + y) * r`) THEN
  ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE]);;

let tr_tensor_robust_label_place = new_definition
 `tr_tensor_robust_label_place (t:tr_tensor_robust_label) R (ofs:real^2)
                               (c:num#num) (z:real^2) =
    tr_tensor_robust_label_offset t R (FST c) (SND c) + ofs + inv(&R) % z`;;

let tr_tensor_robust_label_extract = new_definition
 `tr_tensor_robust_label_extract (t:tr_tensor_robust_label) (W:(real^2)wires)
     delta (Us:B->bool) (f:B->real^2->real^2) (Hs:C->bool) <=>
    tr_tensor_robust_can_route
      (tr_tensor_layout_pi Us
         (\u. tr_tensor_layout_map (tr_tensor_robust_label_layout t) (f u)))
      (\x. !u. u IN Us
               ==> ~(tr_tensor_triple complex_ring (ixapp Us x u) = Cx(&0)))
      (\x y. !u. u IN Us
                 ==> ~(tr_tensor_triple complex_ring
                         (group_div (tr_tensor_robust_label_index_group t)
                            (ixapp Us x u) (ixapp Us y u)) = Cx(&0)))
      (tr_tensor_layout_pi Hs (\h. tr_tensor_wires_layout W))
      (\z. !h. h IN Hs
               ==> ~(tr_tensor_wires_tensor complex_ring W (ixapp Hs z h) =
                     Cx(&0)))
      ((tr_tensor_wires_cost dist W - tr_tensor_robust_label_cost t + delta) *
       &(CARD Hs))`;;

let TR_TENSOR_ROBUST_LABELS_UNCURRY_BIJ = prove
 (`!(Ss:D->bool) (As:E->bool) (Us:B->bool) e (X:idx->bool).
        FINITE Ss /\ FINITE As /\ BIJ e (Ss CROSS As) Us
        ==> BIJ (\x. ixfun Ss (\s. ixfun As (\a. ixapp Us x (e (s,a)))))
                (ixpi Us (\u. X)) (ixpi Ss (\s. ixpi As (\a. X)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ei:B->D#E` STRIP_ASSUME_TAC o
    MATCH_MP TR_TENSOR_ROBUST_BIJ_INVERSE_LEMMA) THEN
  SUBGOAL_THEN
   `FINITE (Us:B->bool) /\
    (!s a. s IN Ss /\ a IN As
           ==> (e:D#E->B) (s,a) IN Us /\ (ei:B->D#E) (e (s,a)) = s,a) /\
    (!u. u IN Us ==> FST (ei u) IN Ss /\ SND (ei u) IN As /\
                     e (FST (ei u),SND (ei u)) = u)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN CONJ_TAC THENL
     [SUBGOAL_THEN `Us = IMAGE (e:D#E->B) (Ss CROSS As)` SUBST1_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS]];
      ASM_MESON_TAC[IN_CROSS; PAIR]];
    ALL_TAC] THEN
  TR_IX_BIJ_TAC
   `\z. ixfun (Us:B->bool)
          (\u. ixapp (As:E->bool) (ixapp (Ss:D->bool) z (FST ((ei:B->D#E) u)))
                 (SND (ei u)))`);;

let TR_TENSOR_ROBUST_LABELS_UNCURRY_LOCAL = prove
 (`!(Ss:D->bool) (As:E->bool) (Us:B->bool) e (D:B->(S)layout).
        FINITE Ss /\ FINITE As /\ FINITE Us /\
        (!s a. s IN Ss /\ a IN As ==> e (s,a) IN Us)
        ==> tr_tensor_layout_local (tr_tensor_layout_pi Us D)
              (tr_tensor_layout_pi Ss (\s. tr_tensor_layout_pi As (\a. D (e (s,a)))))
              (\x. ixfun Ss (\s. ixfun As (\a. ixapp Us x (e (s,a)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_PI; TR_TENSOR_LAYOUT_LOCAL_EVAL]);;

let TR_TENSOR_ROBUST_LABELS_FORALL_BIJ = prove
 (`!(e:D#E->B) Ss As Us P.
        BIJ e (Ss CROSS As) Us
        ==> ((!u. u IN Us ==> P u) <=>
             (!s. s IN Ss ==> !a. a IN As ==> P (e (s,a))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ; FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS] THEN SMT_TAC[]);;

let TR_TENSOR_ROBUST_LABEL_EXTRACT_SLICES = prove
 (`!t W delta (Ss:D->bool) (As:E->bool) (Us:B->bool) (Bs:F->bool) (Hs:C->bool)
    e d f.
        tr_tensor_robust_label_valid t /\
        FINITE Ss /\ FINITE As /\ FINITE Bs /\
        BIJ e (Ss CROSS As) Us /\ BIJ d (Ss CROSS Bs) Hs /\
        (!s. s IN Ss
             ==> tr_tensor_robust_label_extract t W delta As
                   (\a. f (e (s,a))) Bs)
        ==> tr_tensor_robust_label_extract t W delta Us f Hs`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[tr_tensor_robust_label_extract]) THEN
  DISCH_TAC THEN REWRITE_TAC[tr_tensor_robust_label_extract] THEN
SUBGOAL_THEN `FINITE (Us:B->bool) /\ FINITE (Hs:C->bool) /\
                CARD Hs = CARD (Ss:D->bool) * CARD (Bs:F->bool)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN
    SUBGOAL_THEN `Us = IMAGE (e:D#E->B) (Ss CROSS As) /\
                  Hs = IMAGE (d:D#F->C) (Ss CROSS Bs)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[FINITE_IMAGE; FINITE_CROSS; CARD_IMAGE_INJ; CARD_CROSS];
    ALL_TAC] THEN
ABBREV_TAC `c = tr_tensor_wires_cost dist (W:(real^2)wires) -
                  tr_tensor_robust_label_cost t + delta` THEN
FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] TR_TENSOR_ROBUST_CAN_ROUTE_PI)) THEN
ASM_SIMP_TAC[SUM_CONST] THEN
  SUBGOAL_THEN `&(CARD (Ss:D->bool)) * c * &(CARD (Bs:F->bool)) =
                c * &(CARD Ss * CARD Bs)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP TR_TENSOR_ROBUST_CAN_ROUTE_REINDEX_ALT) THEN
  EXISTS_TAC `\x. ixfun (Ss:D->bool) (\s. ixfun (As:E->bool)
                    (\a. ixapp (Us:B->bool) x ((e:D#E->B) (s,a))))` THEN
  EXISTS_TAC `\z. ixfun (Ss:D->bool) (\s. ixfun (Bs:F->bool)
                    (\b. ixapp (Hs:C->bool) z ((d:D#F->C) (s,b))))` THEN
  SUBGOAL_THEN `!s a. s IN Ss /\ a IN As ==> (e:D#E->B) (s,a) IN Us` ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s b. s IN Ss /\ b IN Bs ==> (d:D#F->C) (s,b) IN Hs` ASSUME_TAC THENL
   [UNDISCH_TAC `BIJ (d:D#F->C) (Ss CROSS Bs) Hs` THEN
    REWRITE_TAC[BIJ; INJ] THEN MESON_TAC[IN_CROSS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
 [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_MAP] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_LABELS_UNCURRY_BIJ THEN ASM_REWRITE_TAC[];
MP_TAC(ISPECL [`Ss:D->bool`; `As:E->bool`; `Us:B->bool`; `e:D#E->B`;
               `\u:B. tr_tensor_layout_map (tr_tensor_robust_label_layout t)
                        ((f:B->real^2->real^2) u)`]
   TR_TENSOR_ROBUST_LABELS_UNCURRY_LOCAL) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[];
ASM_SIMP_TAC[TR_TENSOR_ROBUST_LABELS_UNCURRY_LOCAL];
ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; TR_TENSOR_ROBUST_LABELS_FORALL_BIJ];
ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN];
X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN] THEN
  MP_TAC(ISPECL [`d:D#F->C`; `Ss:D->bool`; `Bs:F->bool`; `Hs:C->bool`;
                 `\h:C. ~(tr_tensor_wires_tensor complex_ring (W:(real^2)wires)
                            (ixapp Hs (z:idx) h) = Cx(&0))`]
    TR_TENSOR_ROBUST_LABELS_FORALL_BIJ) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[]]);;

let tr_tensor_robust_label_has_grid = new_definition
 `tr_tensor_robust_label_has_grid (t:tr_tensor_robust_label) <=>
    !delta. &0 < delta
            ==> !C. &0 <= C
                    ==> ?W N. !R. N <= R
                                  ==> !ofs. norm ofs <= C
                                          ==> tr_tensor_robust_label_extract t W
                                                delta (tr_tensor_robust_cell R)
                                                (tr_tensor_robust_label_place t R ofs)
                                                {i:num | i < R}`;;

(* ------------------------------------------------------------------------- *)
(* Packing grids: books.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_book_copies = new_definition
 `tr_tensor_robust_book_copies (b:tr_tensor_robust_book) R =
    cartesian_product (tr_tensor_robust_book_i b) (\i. tr_tensor_robust_cell R)`;;

let tr_tensor_robust_book_tiles = new_definition
 `tr_tensor_robust_book_tiles (b:tr_tensor_robust_book) R =
    {i:num | i < R} CROSS tr_tensor_robust_book_copies b R`;;

let tr_tensor_robust_book_place = new_definition
 `tr_tensor_robust_book_place (b:tr_tensor_robust_book) R
                              (u:num#(idx->num#num)) (z:real^2) =
    vsum (tr_tensor_robust_book_i b)
      (\i. tr_tensor_robust_label_offset (tr_tensor_robust_book_lab b i) R
             (FST (SND u i)) (SND (SND u i))) +
    inv(&R) % z`;;

let TR_TENSOR_ROBUST_BOOK_SCALE = prove
 (`!b R u x y.
        dist(tr_tensor_robust_book_place b R u x,
             tr_tensor_robust_book_place b R u y) =
        inv(&R) * dist(x,y)`,
  REWRITE_TAC[tr_tensor_robust_book_place; dist; VECTOR_ARITH `(a + c % x) - (a + c % y):real^N = c
    % (x - y)`; NORM_MUL; REAL_ABS_INV; REAL_ABS_NUM]);;

let TR_TENSOR_ROBUST_LABELS_CELL = prove
 (`!R. tr_tensor_robust_cell R = {i:num | i < R} CROSS {j:num | j < R}`,
  REWRITE_TAC[tr_tensor_robust_cell; EXTENSION; FORALL_PAIR_THM; IN_CROSS;
              IN_ELIM_PAIR_THM; IN_ELIM_THM]);;

let TR_TENSOR_ROBUST_LABELS_FINITE_CELL = prove
 (`!R. FINITE (tr_tensor_robust_cell R) /\
       CARD (tr_tensor_robust_cell R) = R * R`,
  SIMP_TAC[TR_TENSOR_ROBUST_LABELS_CELL; FINITE_CROSS; CARD_CROSS;
           FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let TR_TENSOR_ROBUST_LABELS_BIJ_INV = prove
 (`!(f:A->B) g s t.
        (!x. x IN s ==> f x IN t /\ g (f x) = x) /\
        (!y. y IN t ==> g y IN s /\ f (g y) = y)
        ==> BIJ f s t`,
  MATCH_ACCEPT_TAC TR_BASIC_BIJ_INVERSES);;

let TR_TENSOR_ROBUST_LABELS_PLACE_SPLIT = prove
 (`!b R i k (c:num#num) (v:idx->num#num).
        tr_tensor_robust_book_valid b /\ i IN tr_tensor_robust_book_i b
        ==> tr_tensor_robust_book_place b R (k,(\j. if j = i then c else v j)) =
            tr_tensor_robust_label_place (tr_tensor_robust_book_lab b i) R
              (vsum (tr_tensor_robust_book_i b DELETE i)
                 (\j. tr_tensor_robust_label_offset (tr_tensor_robust_book_lab b j) R
                        (FST (v j)) (SND (v j)))) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[tr_tensor_robust_book_valid]) THEN
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_robust_book_place; tr_tensor_robust_label_place] THEN
  X_GEN_TAC `z:real^2` THEN
  SUBGOAL_THEN
   `!g:idx->real^2. vsum (tr_tensor_robust_book_i b) g =
                    g i + vsum (tr_tensor_robust_book_i b DELETE i) g`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_DELETE o rand o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(VECTOR_ARITH `b:real^2 = b' ==> (a + b) + z = a + b' + z`) THEN
  MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_DELETE]);;

let TR_TENSOR_ROBUST_LABELS_IN_CELL = prove
 (`!R (p:num#num). p IN tr_tensor_robust_cell R <=> FST p < R /\ SND p < R`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_cell; IN_ELIM_PAIR_THM]);;

let TR_TENSOR_ROBUST_LABELS_EXTENSIONAL = prove
 (`!s (f:A->B). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
  REWRITE_TAC[GSYM IN_EXTENSIONAL] THEN REWRITE_TAC[IN]);;

let TR_TENSOR_ROBUST_BOOK_PACKED_LABEL = prove
 (`!b i delta.
        tr_tensor_robust_book_valid b /\ i IN tr_tensor_robust_book_i b /\
        tr_tensor_robust_label_has_grid (tr_tensor_robust_book_lab b i) /\
        &0 < delta
        ==> ?W N. !R. N <= R
                      ==> tr_tensor_robust_label_extract
                            (tr_tensor_robust_book_lab b i) W delta
                            (tr_tensor_robust_book_tiles b R)
                            (tr_tensor_robust_book_place b R)
                            (tr_tensor_robust_book_copies b R)`,
REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[tr_tensor_robust_book_valid]) THEN
  SUBGOAL_THEN `tr_tensor_robust_label_valid (tr_tensor_robust_book_lab b i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[tr_tensor_robust_book_valid]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `delta:real` o
    GEN_REWRITE_RULE I [tr_tensor_robust_label_has_grid]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `sum (tr_tensor_robust_book_i b DELETE i)
      (\j. norm (tr_tensor_robust_label_u (tr_tensor_robust_book_lab b j)) +
           norm (tr_tensor_robust_label_v (tr_tensor_robust_book_lab b j)))`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN SIMP_TAC[NORM_POS_LE; REAL_LE_ADD]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(real^2)wires` (X_CHOOSE_TAC `N:num`)) THEN
  MAP_EVERY EXISTS_TAC [`W:(real^2)wires`; `N + 1`] THEN
  X_GEN_TAC `R:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R:num`) THEN ANTS_TAC THENL
   [ASM_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:(idx->num#num)#num`,`:D`; `:num#num`,`:E`; `:num`,`:F`]
    TR_TENSOR_ROBUST_LABEL_EXTRACT_SLICES) THEN
  MAP_EVERY EXISTS_TAC
   [`cartesian_product (tr_tensor_robust_book_i b DELETE i)
       (\j. tr_tensor_robust_cell R) CROSS {k:num | k < R}`;
    `tr_tensor_robust_cell R`; `{k:num | k < R}`;
    `\p:((idx->num#num)#num)#(num#num).
        (SND (FST p), (\j. if j = i then SND p else FST (FST p) j))`;
    `\p:((idx->num#num)#num)#num.
        (\j. if j = i then (SND (FST p),SND p) else FST (FST p) j)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
 [ASM_SIMP_TAC[FINITE_CROSS; FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_DELETE;
               TR_TENSOR_ROBUST_LABELS_FINITE_CELL; FINITE_NUMSEG_LT];
REWRITE_TAC[TR_TENSOR_ROBUST_LABELS_FINITE_CELL];
REWRITE_TAC[FINITE_NUMSEG_LT];
MATCH_MP_TAC TR_TENSOR_ROBUST_LABELS_BIJ_INV THEN
  EXISTS_TAC `\q:num#(idx->num#num).
                (((\j. if j = i then ARB else SND q j), FST q), SND q i)` THEN
  REWRITE_TAC[tr_tensor_robust_book_tiles; tr_tensor_robust_book_copies; FORALL_PAIR_THM; IN_CROSS;
    IN_CARTESIAN_PRODUCT; TR_TENSOR_ROBUST_LABELS_EXTENSIONAL; IN_ELIM_THM; IN_DELETE; PAIR_EQ;
    FUN_EQ_THM] THEN
  ASM_SMT_TAC[];
MATCH_MP_TAC TR_TENSOR_ROBUST_LABELS_BIJ_INV THEN
  EXISTS_TAC `\w:idx->num#num.
                (((\j. if j = i then ARB else w j), FST (w i)), SND (w i))` THEN
  REWRITE_TAC[tr_tensor_robust_book_copies; FORALL_PAIR_THM; IN_CROSS; IN_CARTESIAN_PRODUCT;
    TR_TENSOR_ROBUST_LABELS_EXTENSIONAL; IN_ELIM_THM; IN_DELETE; PAIR_EQ; FUN_EQ_THM;
    TR_TENSOR_ROBUST_LABELS_IN_CELL] THEN
  ASM_SMT_TAC[];
REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:idx->num#num`; `k:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_LABELS_PLACE_SPLIT; ETA_AX] THEN
  ASM_SMT_TAC[VSUM_NORM_LE; FINITE_DELETE; TR_TENSOR_ROBUST_LABEL_NORM_OFFSET_LE;
    IN_CARTESIAN_PRODUCT; TR_TENSOR_ROBUST_LABELS_IN_CELL]]);;

let tr_tensor_robust_book_bundle = new_definition
 `tr_tensor_robust_book_bundle (b:tr_tensor_robust_book)
                               (W:idx->(real^2)wires) =
    tr_tensor_wires_mk
      (ixsigma (tr_tensor_robust_book_i b) (\i. tr_tensor_wires_e (W i)))
      (\p. tr_tensor_wires_src (W (ixfst p)) (ixsnd p))
      (\p. tr_tensor_wires_dst (W (ixfst p)) (ixsnd p))
      (\p. tr_tensor_wires_alphabet (W (ixfst p)) (ixsnd p))`;;

let TR_TENSOR_ROBUST_LABELS_BUNDLE = prove
 (`!b W.
        tr_tensor_robust_book_valid b
        ==> tr_tensor_wires_e (tr_tensor_robust_book_bundle b W) =
            ixsigma (tr_tensor_robust_book_i b) (\i. tr_tensor_wires_e (W i)) /\
            tr_tensor_wires_src (tr_tensor_robust_book_bundle b W) =
            (\p. tr_tensor_wires_src (W (ixfst p)) (ixsnd p)) /\
            tr_tensor_wires_dst (tr_tensor_robust_book_bundle b W) =
            (\p. tr_tensor_wires_dst (W (ixfst p)) (ixsnd p)) /\
            tr_tensor_wires_alphabet (tr_tensor_robust_book_bundle b W) =
            (\p. tr_tensor_wires_alphabet (W (ixfst p)) (ixsnd p))`,
  ASM_SIMP_TAC[tr_tensor_robust_book_valid; tr_tensor_robust_book_bundle; TR_TENSOR_WIRES_MK;
               TR_BASIC_FINITE_IXSIGMA; TR_TENSOR_WIRES_VALID;
               TR_TENSOR_ROBUST_LABELS_FORALL_IN_IXSIGMA; TR_BASIC_IXPAIR]);;

let TR_TENSOR_ROBUST_BOOK_BUNDLE_COST = prove
 (`!b W.
        tr_tensor_robust_book_valid b
        ==> tr_tensor_wires_cost dist (tr_tensor_robust_book_bundle b W) =
            sum (tr_tensor_robust_book_i b)
              (\i. tr_tensor_wires_cost dist (W i))`,
  ASM_SIMP_TAC[tr_tensor_wires_cost; TR_TENSOR_ROBUST_LABELS_BUNDLE;
               tr_tensor_robust_book_valid; TR_TENSOR_ROBUST_LABELS_SUM_IXSIGMA;
               TR_TENSOR_WIRES_VALID; TR_BASIC_IXPAIR]);;

let TR_TENSOR_ROBUST_BOOK_BUNDLE_GOOD = prove
 (`!b W z.
        tr_tensor_robust_book_valid b /\
        z IN tr_tensor_wires_index (tr_tensor_robust_book_bundle b W)
        ==> (~(tr_tensor_wires_tensor complex_ring
                 (tr_tensor_robust_book_bundle b W) z = Cx(&0)) <=>
             !i. i IN tr_tensor_robust_book_i b
                 ==> ~(tr_tensor_wires_tensor complex_ring (W i)
                         (ixfun (tr_tensor_wires_e (W i))
                            (\e. ixapp (ixsigma (tr_tensor_robust_book_i b)
                                          (\i. tr_tensor_wires_e (W i)))
                                   z (ixpair i e))) = Cx(&0)))`,
  ASM_SIMP_TAC[tr_tensor_robust_book_valid; tr_tensor_wires_tensor;
               TR_TENSOR_ROBUST_LABELS_BUNDLE; TR_BASIC_FINITE_IXSIGMA; TR_TENSOR_WIRES_VALID;
               TR_TENSOR_ROBUST_TPI_NE_ZERO; TR_BASIC_IXAPP_IXFUN;
               TR_TENSOR_ROBUST_LABELS_FORALL_IN_IXSIGMA; IMP_CONJ; RIGHT_FORALL_IMP_THM]);;

let TR_TENSOR_ROBUST_LABELS_TRANSPOSE_LOCAL = prove
 (`!(J:B->bool) (K:C->bool) (D:B->C->(S)layout).
        FINITE J /\ FINITE K
        ==> tr_tensor_layout_local
              (tr_tensor_layout_pi J (\j. tr_tensor_layout_pi K (\k. D j k)))
              (tr_tensor_layout_pi K (\k. tr_tensor_layout_pi J (\j. D j k)))
              (\x. ixfun K (\k. ixfun J (\j. ixapp K (ixapp J x j) k)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_local] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_IN_IXPI;
    TR_TENSOR_LAYOUT_REL_IN]);;

let TR_TENSOR_ROBUST_LABELS_BUNDLE_LOCAL = prove
 (`!b (W:idx->(real^2)wires) i.
        tr_tensor_robust_book_valid b /\ i IN tr_tensor_robust_book_i b
        ==> tr_tensor_layout_local
              (tr_tensor_wires_layout (tr_tensor_robust_book_bundle b W))
              (tr_tensor_wires_layout (W i))
              (\y. ixfun (tr_tensor_wires_e (W i))
                     (\e. ixapp (ixsigma (tr_tensor_robust_book_i b)
                                   (\i. tr_tensor_wires_e (W i)))
                            y (ixpair i e)))`,
  SMT_TAC[tr_tensor_wires_layout;
          TR_TENSOR_ROBUST_LABELS_BUNDLE; tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI;
          TR_TENSOR_WIRES_VALID; TR_BASIC_IXAPP_IXFUN;
          TR_BASIC_IXFUN_IN_IXPI; TR_TENSOR_LAYOUT_REL_IN; TR_BASIC_IXPAIR;
          TR_BASIC_IXPAIR_IN_IXSIGMA]);;

let TR_TENSOR_ROBUST_LABELS_IXAPP_DIV = prove
 (`!(J:B->bool) (G:B->idx group) x y i.
        FINITE J /\ i IN J
        ==> ixapp J (group_div (tr_tensor_robust_ixpi_group J G) x y) i =
            group_div (G i) (ixapp J x i) (ixapp J y i)`,
  SIMP_TAC[group_div; TR_TENSOR_ROBUST_IXPI_GROUP; TR_BASIC_IXAPP_IXFUN]);;

let TR_TENSOR_ROBUST_BOOK_COMBINE = prove
 (`!b W R e delta.
        tr_tensor_robust_book_valid b /\ 0 < R /\
        &(CARD (tr_tensor_robust_book_i b)) * delta <= e /\
        (!i. i IN tr_tensor_robust_book_i b
             ==> tr_tensor_robust_label_extract (tr_tensor_robust_book_lab b i)
                   (W i) delta (tr_tensor_robust_book_tiles b R)
                   (tr_tensor_robust_book_place b R)
                   (tr_tensor_robust_book_copies b R))
        ==> tr_tensor_robust_amplifier (tr_tensor_robust_book_layout b)
              (tr_tensor_robust_book_tensor b) (tr_tensor_robust_book_similar b)
              (tr_tensor_robust_book_cost b) (tr_tensor_robust_book_bundle b W)
              e R`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[tr_tensor_robust_book_valid]) THEN
  ABBREV_TAC `Is = tr_tensor_robust_book_i b` THEN
  ABBREV_TAC `Hc = tr_tensor_robust_book_copies b R` THEN
  ABBREV_TAC `Ut = tr_tensor_robust_book_tiles b R` THEN
  SUBGOAL_THEN `FINITE (Hc:(idx->num#num)->bool) /\ ~(Hc = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Hc" THEN REWRITE_TAC[tr_tensor_robust_book_copies] THEN
    SUBGOAL_THEN `~(tr_tensor_robust_cell R = {})` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `(0,0)` THEN ASM_SIMP_TAC[tr_tensor_robust_cell; IN_ELIM_PAIR_THM];
      ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; TR_TENSOR_ROBUST_LABELS_FINITE_CELL;
                   CARTESIAN_PRODUCT_EQ_EMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Ut:num#(idx->num#num)->bool) /\ CARD Ut = R * CARD (Hc:(idx->num#num)->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Ut" THEN REWRITE_TAC[tr_tensor_robust_book_tiles] THEN
    ASM_SIMP_TAC[FINITE_CROSS; CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:num#(idx->num#num)`,`:B`; `:idx->num#num`,`:C`]
    TR_TENSOR_ROBUST_AMPLIFIER_INTRO) THEN
  MAP_EVERY EXISTS_TAC [`Ut:num#(idx->num#num)->bool`; `Hc:(idx->num#num)->bool`;
                        `tr_tensor_robust_book_place b R`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_ROBUST_BOOK_SCALE] THEN
FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[tr_tensor_robust_label_extract] o check
    (fun th -> is_forall (concl th))) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ_ALT] TR_TENSOR_ROBUST_CAN_ROUTE_PI)) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_TENSOR_ROBUST_CAN_ROUTE_MONO)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `(tr_tensor_wires_cost dist (tr_tensor_robust_book_bundle b (W:idx->(real^2)wires)) -
     tr_tensor_robust_book_cost b + e) * &(CARD (Hc:(idx->num#num)->bool))`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_ROBUST_BOOK_BUNDLE_COST; tr_tensor_robust_book_cost;
                 SUM_RMUL; SUM_ADD; SUM_SUB; SUM_CONST] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP TR_TENSOR_ROBUST_CAN_ROUTE_REINDEX_ALT) THEN
  EXISTS_TAC `\x. ixfun (Is:idx->bool) (\i. ixfun (Ut:num#(idx->num#num)->bool)
                     (\u. ixapp Is (ixapp Ut x u) i))` THEN
  EXISTS_TAC `\z. ixfun (Is:idx->bool) (\i. ixfun (Hc:(idx->num#num)->bool)
                     (\h. ixfun (tr_tensor_wires_e ((W:idx->(real^2)wires) i))
                        (\e. ixapp (ixsigma Is (\i. tr_tensor_wires_e (W i)))
                               (ixapp Hc z h) (ixpair i e))))` THEN
  REPEAT CONJ_TAC THENL
 [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_MAP; tr_tensor_robust_book_layout;
               TR_TENSOR_ROBUST_TRANSPOSE_LEMMA];
ASM_SIMP_TAC[tr_tensor_robust_book_layout; TR_TENSOR_LAYOUT_MAP_PI;
  TR_TENSOR_ROBUST_LABELS_TRANSPOSE_LOCAL];
MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PI THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:idx->num#num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`tr_tensor_layout_pi (Hc:(idx->num#num)->bool)
       (\h. tr_tensor_wires_layout (tr_tensor_robust_book_bundle b (W:idx->(real^2)wires)))`;
    `tr_tensor_wires_layout (tr_tensor_robust_book_bundle b (W:idx->(real^2)wires))`;
    `tr_tensor_wires_layout ((W:idx->(real^2)wires) i)`;
    `\z:idx. ixapp (Hc:(idx->num#num)->bool) z h`;
    `\y:idx. ixfun (tr_tensor_wires_e ((W:idx->(real^2)wires) i))
               (\e. ixapp (ixsigma Is (\i. tr_tensor_wires_e (W i))) y (ixpair i e))`]
    TR_TENSOR_LAYOUT_LOCAL_COMP) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_ROBUST_LABELS_BUNDLE_LOCAL) THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_EVAL]];
ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; TR_TENSOR_ROBUST_BOOK_TENSOR_NE_ZERO];
ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; tr_tensor_robust_book_similar; tr_tensor_robust_book_diag;
             IN_ELIM_THM; TR_TENSOR_ROBUST_BOOK_TENSOR_NE_ZERO;
             tr_tensor_robust_book_index_group; TR_TENSOR_ROBUST_LABELS_IXAPP_DIV];
X_GEN_TAC `z:idx` THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN] THEN
  SUBGOAL_THEN
   `!h. h IN (Hc:(idx->num#num)->bool) ==> ixapp Hc z h IN
          tr_tensor_wires_index (tr_tensor_robust_book_bundle b (W:idx->(real^2)wires))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM TR_TENSOR_WIRES_FMT_LAYOUT;
      TR_TENSOR_ROBUST_LABELS_IXAPP_IN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_BOOK_BUNDLE_GOOD] THEN SMT_TAC[]]);;

let TR_TENSOR_ROBUST_LABELS_DELTA = prove
 (`!n e. &0 < e ==> &0 < e / (&n + &1) /\ &n * e / (&n + &1) <= e`,
  ASM_SMT_TAC[REAL_LT_DIV; real_div; REAL_MUL_ASSOC; REAL_LE_LDIV_EQ]);;

let TR_TENSOR_ROBUST_BOOK_AMPLIFIES_OF_HAS_GRID = prove
 (`!b. tr_tensor_robust_book_valid b /\
       (!t. tr_tensor_robust_label_valid t ==> tr_tensor_robust_label_has_grid t)
       ==> tr_tensor_robust_amplifies (tr_tensor_robust_book_layout b)
             (tr_tensor_robust_book_tensor b) (tr_tensor_robust_book_similar b)
             (tr_tensor_robust_book_cost b)`,
REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_robust_amplifies] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[tr_tensor_robust_book_valid]) THEN
  MP_TAC(SPECL [`CARD (tr_tensor_robust_book_i b)`; `e:real`]
    TR_TENSOR_ROBUST_LABELS_DELTA) THEN
  SPEC_TAC(`e / (&(CARD (tr_tensor_robust_book_i b)) + &1)`,`delta:real`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ?W N. i IN tr_tensor_robust_book_i b
              ==> !R. N <= R
                      ==> tr_tensor_robust_label_extract
                            (tr_tensor_robust_book_lab b i) W delta
                            (tr_tensor_robust_book_tiles b R)
                            (tr_tensor_robust_book_place b R)
                            (tr_tensor_robust_book_copies b R)`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_ROBUST_BOOK_PACKED_LABEL; tr_tensor_robust_book_valid];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `WW:idx->(real^2)wires`
      (X_CHOOSE_THEN `NN:idx->num` ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`NN:idx->num`; `tr_tensor_robust_book_i b`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_robust_book_bundle b WW`; `N + 1`] THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_BOOK_COMBINE]);;
