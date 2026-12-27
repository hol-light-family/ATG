(* ========================================================================= *)
(* The scaffold of the cube device (one shared label per slot: the pins of   *)
(* a cell together with the hidden sites of the cell, repeated), its         *)
(* sparsity (TR_SCHANUEL_CUBE_SPARSE), the device of a batch pair            *)
(* (TR_SCHANUEL_CUBE_DEVICE), the baseline expense of the pin labels, the    *)
(* exact expense of the scaffold (TR_SCHANUEL_CUBE_EXPENSE) and its lower    *)
(* and upper comparison with the baseline (_EXPENSE_GE, _EXPENSE_LE), the    *)
(* rough extension (TR_SCHANUEL_CUBE_ROUGH), the neighbourhood of the        *)
(* reference boundary price (tr_schanuel_cube_challenge_near) with its       *)
(* consequences (pin widths, closeness of hidden sites to their marks,       *)
(* nets), the allowance, stencils and fills of meshes, and the price         *)
(* control of smoothed meshes.                                               *)
(*                                                                           *)
(*   tr_schanuel_cube_j iota r b          N EXP (CARD iota - 1) for          *)
(*                                        N = tr_schanuel_cube_n r b         *)
(*   tr_schanuel_cube_budget iota r       the number of cells times the side *)
(*   tr_schanuel_cube_tile iota r b       the tiles: the grid of side N      *)
(*   tr_schanuel_cube_sites iota r b      the boundary and the hidden sites  *)
(*   tr_schanuel_cube_far i               the site INR (SOME i)              *)
(*   tr_schanuel_cube_place x i           the point x + step i 1             *)
(*   tr_schanuel_cube_posts iota r b c    the corners and the hidden sites   *)
(*                                        of the cell c, as a set of the sum *)
(*                                        type (I->num)+(I->num)             *)
(*   tr_schanuel_cube_span iota r c       the map of the posts to the sites: *)
(*                                        tr_schanuel_cube_sum_map of the    *)
(*                                        pins of c and (\x. x)              *)
(*   tr_schanuel_cube_slots iota r b      the slots (c,l): c in the cell     *)
(*                                        box, l < side * J                  *)
(*   tr_schanuel_cube_scaffold k iota r b the scaffold (a raw tensor)        *)
(*   tr_schanuel_cube_baseline k iota r p the baseline expense of the pin    *)
(*                                        labels                             *)
(*   tr_schanuel_cube_challenge_price k H v,                                 *)
(*   tr_schanuel_cube_challenge_ref k iota r H v                             *)
(*                                        the challenge price and the        *)
(*                                        reference boundary price           *)
(*   tr_schanuel_cube_challenge_near k iota H v Ls eta_r r p                 *)
(*                                        p is near the reference boundary   *)
(*                                        price                              *)
(*   tr_schanuel_cube_challenge_allowance k iota H v TT   the allowance      *)
(*   tr_schanuel_cube_stencil g x, tr_schanuel_cube_sum_elim f g,            *)
(*   tr_schanuel_cube_fill A g            stencils, the map of a sum type by *)
(*                                        cases, fills                       *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_cube_grid.ml,                                *)
(* Tensor/tr_schanuel_cube_displacement.ml,                                  *)
(* Tensor/tr_schanuel_cube_plane.ml, Tensor/tr_schanuel_cube_geodesic.ml).   *)
(* - The index set is a set iota:I->bool, FINITE (and nonempty for the       *)
(*   device) where needed; grid and box points are functions I->num          *)
(*   vanishing off iota. Batches r, b are numbers with                       *)
(*   tr_schanuel_cube_batch. The cells are the box of side                   *)
(*   tr_schanuel_cube_batch_side r, the corners (tr_schanuel_cube_corner)    *)
(*   the box of side 1, the boundary and the hidden sites the sets           *)
(*   tr_schanuel_cube_boundary and tr_schanuel_cube_hidden of                *)
(*   Tensor/tr_schanuel_cube_grid.ml; the sites (boundary and hidden) are    *)
(*   the sum type ((I->num)+(I option))+(I->num) with the set                *)
(*   tr_schanuel_cube_sites.                                                 *)
(* - The scaffold is tr_schanuel_tensor_price_raw_pi over the set of slots   *)
(*   of the labels tr_schanuel_tensor_price_raw_label over the set of posts  *)
(*   with the alphabet ixnums 2.                                             *)
(* - The widths of the pins and of the span are                              *)
(*   tr_schanuel_tensor_price_price_width over the index sets                *)
(*   tr_schanuel_cube_corner iota and tr_schanuel_cube_posts iota r b c;     *)
(*   sums over cells are sums over the cell box. No statement has a law of   *)
(*   prices as a hypothesis: the proofs cite the theorems                    *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO, _PRICE_D_WIDTH,              *)
(*   _PRICE_WIDTH_STAR and _PRICE_COLOCATE of                                *)
(*   Tensor/tr_schanuel_tensor_price_labels.ml. The geometry hypothesis is   *)
(*   tr_schanuel_cube_geodesic_geometry k at the types used (joint           *)
(*   convexity: the plane and the plane plus the plane; chords in a metric   *)
(*   space X with maps from the sites S: X and X + S).                       *)
(* - Challenges are the data of tr_schanuel_cube_challenge                   *)
(*   (Tensor/tr_schanuel_cube_plane.ml); tr_schanuel_cube_challenge_near is  *)
(*   a predicate on boundary prices with the challenge data H, v, Ls, eta_r; *)
(*   its sites i, j range over the boundary set.                             *)
(* - TR_SCHANUEL_CUBE_CHALLENGE_NHDS: that the prices in a neighbourhood of  *)
(*   the reference boundary price satisfy tr_schanuel_cube_challenge_near    *)
(*   is stated in the basic-neighbourhood form of                            *)
(*   Tensor/tr_schanuel_cube_basic.ml (a finite set Fs of objects supported  *)
(*   in the boundary and e > 0).                                             *)
(*   TR_SCHANUEL_CUBE_CHALLENGE_OUTLINE says that the boundary, the          *)
(*   reference positions, the set of the near prices and the baseline of     *)
(*   the reference price satisfy tr_schanuel_cube_outline (the size budget   *)
(*   is tr_schanuel_cube_budget iota r).                                     *)
(* - TR_SCHANUEL_CUBE_DEVICE says that the tiles, the hidden set             *)
(*   tr_schanuel_cube_hidden iota r b, the tile map tr_schanuel_cube_place   *)
(*   and the scaffold satisfy tr_schanuel_cube_device;                       *)
(*   TR_SCHANUEL_CUBE_ROUGH is stated for any site type B', with f on the    *)
(*   boundary.                                                               *)
(* - The metric spaces are metrics mm:X metric with                          *)
(*   tr_schanuel_cat_space mm; that the distance of p is the metric is       *)
(*   tr_schanuel_tensor_price_price_d k p x y = mdist mm (x,y) on            *)
(*   mspace mm; meshes are functions (I->num)->X with values in mspace mm;   *)
(*   tr_schanuel_cube_smooth is that of                                      *)
(*   Tensor/tr_schanuel_cube_displacement.ml; the mesh of the marks is       *)
(*   (\x. A (tr_schanuel_cube_mark iota r b x)).                             *)
(* - TR_SCHANUEL_CUBE_TILE_FILL holds for all x; the sums of                 *)
(*   TR_SCHANUEL_CUBE_SMOOTH_SUM are over the grids                          *)
(*   tr_schanuel_cube_grid iota m and tr_schanuel_cube_grid iota n.          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 48 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_cube_displacement.ml";;
needs "Tensor/tr_schanuel_cube_plane.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Scales, tiles, sites, posts and spans.                                    *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_j = new_definition
 `tr_schanuel_cube_j (iota:I->bool) (r:num) (b:num) =
    tr_schanuel_cube_n r b EXP (CARD iota - 1)`;;

let tr_schanuel_cube_budget = new_definition
 `tr_schanuel_cube_budget (iota:I->bool) (r:num) =
    CARD (tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r)) *
    tr_schanuel_cube_batch_side r`;;

let tr_schanuel_cube_tile = new_definition
 `tr_schanuel_cube_tile (iota:I->bool) (r:num) (b:num) =
    tr_schanuel_cube_grid iota (tr_schanuel_cube_n r b)`;;

let tr_schanuel_cube_sites = new_definition
 `tr_schanuel_cube_sites (iota:I->bool) (r:num) (b:num) =
    (IMAGE INL (tr_schanuel_cube_boundary iota r) UNION
     IMAGE INR (tr_schanuel_cube_hidden iota r b))
    :((I->num)+(I option))+(I->num)->bool`;;

let tr_schanuel_cube_far = new_definition
 `tr_schanuel_cube_far (i:I) = (INR (SOME i)):(I->num)+(I option)`;;

let tr_schanuel_cube_place = new_definition
 `tr_schanuel_cube_place (x:I->num) (i:I) =
    \j. x j + tr_schanuel_cube_step i 1 j`;;

let tr_schanuel_cube_posts = new_definition
 `tr_schanuel_cube_posts (iota:I->bool) (r:num) (b:num) (c:I->num) =
    (IMAGE INL (tr_schanuel_cube_corner iota) UNION
     IMAGE INR {x | x IN tr_schanuel_cube_hidden iota r b /\
                    tr_schanuel_cube_cell b x = c})
    :(I->num)+(I->num)->bool`;;

let tr_schanuel_cube_span = new_definition
 `tr_schanuel_cube_span (iota:I->bool) (r:num) (c:I->num) =
    tr_schanuel_cube_sum_map (tr_schanuel_cube_pins iota r c) (\x:I->num. x)`;;

let tr_schanuel_cube_slots = new_definition
 `tr_schanuel_cube_slots (iota:I->bool) (r:num) (b:num) =
    {(c,l) | c IN tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r) /\
             l < tr_schanuel_cube_batch_side r * tr_schanuel_cube_j iota r b}`;;

let TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX = prove
 (`!(iota:I->bool) n. FINITE iota ==> FINITE (tr_schanuel_cube_box iota n)`,
  SIMP_TAC[tr_schanuel_cube_box; TR_SCHANUEL_CUBE_CARD_GRID]);;

let TR_SCHANUEL_CUBE_SCAFFOLD_PULL_NONNEG = prove
 (`!(k:A ring) (p:(T)layout#(idx->A)->real) (f:S->T) x.
        tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k
        ==> &0 <= tr_schanuel_tensor_price_price_pull k p f x`,
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN]);;

let TR_SCHANUEL_CUBE_SCAFFOLD_SLOTS_SUM = prove
 (`!(iota:I->bool) r b (f:(I->num)->real).
        FINITE iota
        ==> FINITE (tr_schanuel_cube_slots iota r b) /\
            sum (tr_schanuel_cube_slots iota r b) (\s. f (FST s)) =
            &(tr_schanuel_cube_batch_side r * tr_schanuel_cube_j iota r b) *
            sum (tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r)) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `n = tr_schanuel_cube_batch_side r * tr_schanuel_cube_j (iota:I->bool) r b` THEN
  SUBGOAL_THEN `tr_schanuel_cube_slots (iota:I->bool) r b =
                {i,j | i IN tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r) /\
                       j IN {m | m < n}}` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[tr_schanuel_cube_slots; IN_ELIM_THM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s:(I->num)#num. (f:(I->num)->real) (FST s)) = (\(i,j). f i)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_schanuel_cube_box (iota:I->bool) (tr_schanuel_cube_batch_side r)`;
                 `\i:I->num. {m:num | m < n}`; `\(i:I->num) (j:num). (f:(I->num)->real) i`]
    SUM_SUM_PRODUCT) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX; FINITE_NUMSEG_LT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; SUM_LMUL]);;

let TR_SCHANUEL_CUBE_SCAFFOLD_POSTS_FINITE = prove
 (`!(iota:I->bool) r b c.
        FINITE iota ==> FINITE (tr_schanuel_cube_posts iota r b c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_cube_posts] THEN
  ASM_SMT_TAC[FINITE_UNION_IMP; FINITE_IMAGE; tr_schanuel_cube_corner;
    TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX; FINITE_SUBSET; tr_schanuel_cube_hidden]);;

let TR_SCHANUEL_CUBE_SCAFFOLD_EDGE_SUPP = prove
 (`!(k:A ring) (i:T) j.
        tr_schanuel_tensor_price_obj_supp k
          (tr_schanuel_tensor_price_raw_obj k
             (tr_schanuel_tensor_price_raw_edge k i j (ixnums 2))) SUBSET {i,j}`,
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MASK_EDGE_SUPP; TR_BASIC_FINITE_IXNUMS]);;

let TR_SCHANUEL_CUBE_SCAFFOLD_LABEL_SUPP = prove
 (`!(k:A ring) (J:S->bool) (g:S->T).
        FINITE J
        ==> tr_schanuel_tensor_price_obj_supp k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k J g (ixnums 2))) SUBSET IMAGE g J`,
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_LABEL; TR_BASIC_FINITE_IXNUMS]);;

let TR_SCHANUEL_CUBE_SCAFFOLD_BOUNDARY_FINITE = prove
 (`!(iota:I->bool) r.
        FINITE iota
        ==> FINITE (tr_schanuel_cube_boundary iota r) /\
            ~(tr_schanuel_cube_boundary iota r = {})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_cube_boundary; FINITE_UNION; FINITE_IMAGE; FINITE_INSERT;
     TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `(INR NONE):(I->num)+(I option)` THEN
    REWRITE_TAC[tr_schanuel_cube_boundary; IN_UNION; IN_IMAGE; IN_INSERT] THEN
    MESON_TAC[]]);;

let TR_SCHANUEL_CUBE_J_POS = prove
 (`!(iota:I->bool) r b.
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
        ==> 0 < tr_schanuel_cube_j iota r b`,
  ASM_SMT_TAC[tr_schanuel_cube_j; EXP_EQ_0; TR_SCHANUEL_CUBE_DISP_N_POS]);;

let TR_SCHANUEL_CUBE_TILES = prove
 (`!(iota:I->bool) r b.
        FINITE iota /\ ~(iota = {}) /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
        ==> FINITE (tr_schanuel_cube_tile iota r b) /\
            CARD (tr_schanuel_cube_tile iota r b) =
            tr_schanuel_cube_n r b * tr_schanuel_cube_j iota r b`,
  ASM_SMT_TAC[tr_schanuel_cube_tile; TR_SCHANUEL_CUBE_CARD_GRID; tr_schanuel_cube_j; CARD_EQ_0;
    EXP]);;

(* ------------------------------------------------------------------------- *)
(* The scaffold and the device.                                              *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_scaffold = new_definition
 `tr_schanuel_cube_scaffold (k:A ring) (iota:I->bool) (r:num) (b:num) =
    tr_schanuel_tensor_price_raw_pi k (tr_schanuel_cube_slots iota r b)
      (\s. tr_schanuel_tensor_price_raw_label k
             (tr_schanuel_cube_posts iota r b (FST s))
             (tr_schanuel_cube_span iota r (FST s)) (ixnums 2))`;;

let TR_SCHANUEL_CUBE_SPARSE = prove
 (`!(k:A ring) (iota:I->bool) r b.
        FINITE iota /\ tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
        ==> CARD {x | x IN tr_tensor_layout_fmt
                             (FST (tr_schanuel_cube_scaffold k iota r b)) /\
                      ~(SND (tr_schanuel_cube_scaffold k iota r b) x = ring_0 k)}
            <= 2 EXP (tr_schanuel_cube_budget iota r * tr_schanuel_cube_j iota r b)`,
  (REPEAT STRIP_TAC THEN
   MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `b:num`; `\c:I->num. &0`]
     TR_SCHANUEL_CUBE_SCAFFOLD_SLOTS_SUM) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
   ABBREV_TAC `S = tr_schanuel_cube_slots (iota:I->bool) r b` THEN
   SUBGOAL_THEN `!s:(I->num)#num. FINITE (tr_schanuel_cube_posts (iota:I->bool) r b (FST s)) /\
                   (INL tr_schanuel_cube_box_zero) IN tr_schanuel_cube_posts iota r b (FST s)`
   ASSUME_TAC THENL
    [ASM_SMT_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_POSTS_FINITE; tr_schanuel_cube_posts; IN_IMAGE;
      tr_schanuel_cube_corner; TR_SCHANUEL_CUBE_BOX_ZERO];
     ALL_TAC] THEN
   ASM_SIMP_TAC[tr_schanuel_cube_scaffold; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_FMT;
     tr_schanuel_tensor_price_raw_label; tr_tensor_layout_shared; TR_TENSOR_LAYOUT_REL_PI;
     TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXNUMS; TR_TENSOR_SHARED_APPLY]) THEN
  (ABBREV_TAC `P = \s:(I->num)#num. tr_schanuel_cube_posts (iota:I->bool) r b (FST s)` THEN
   SUBGOAL_THEN `!s:(I->num)#num. tr_schanuel_cube_posts (iota:I->bool) r b (FST s) = P s`
   (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
    [EXPAND_TAC "P" THEN REWRITE_TAC[]; ALL_TAC] THEN
   ABBREV_TAC `Z = {x | x IN ixpi S (\i:(I->num)#num. ixpi ((P:(I->num)#num->(I->num)+(I->num)->bool) i)
                                         (\i. ixnums 2)) /\
                    ~(ring_product (k:A ring) S
                       (\a. if !i j. i IN P a /\ j IN P a
                                     ==> ixapp (P a) (ixapp S x a) i = ixapp (P a) (ixapp S x a) j
                            then ring_1 k else ring_0 k) = ring_0 k)}` THEN
   SUBGOAL_THEN
    `!x. x IN Z ==> x IN ixpi S (\i:(I->num)#num. ixpi ((P:(I->num)#num->(I->num)+(I->num)->bool) i)
                                         (\i. ixnums 2)) /\
                    !s. s IN S ==> !i j. i IN P s /\ j IN P s
                                    ==> ixapp (P s) (ixapp S x s) i = ixapp (P s) (ixapp S x s) j`
   ASSUME_TAC THENL
    [EXPAND_TAC "Z" THEN ASM_SMT_TAC[RING_PRODUCT_ZERO];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `FINITE (Z:idx->bool)` ASSUME_TAC THENL
    [ASM_SMT_TAC[FINITE_SUBSET; TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXNUMS];
     ALL_TAC] THEN
   ABBREV_TAC `enc = \(x:idx) (s:(I->num)#num).
                   if s IN S then ixapp ((P:(I->num)#num->(I->num)+(I->num)->bool) s) (ixapp S x s)
                                    (INL tr_schanuel_cube_box_zero)
                   else Ixn 0` THEN
   TRANS_TAC LE_TRANS `CARD {f:(I->num)#num->idx | (!s. s IN S ==> f s IN ixnums 2) /\ (!s. ~(s IN
     S) ==> f s = Ixn 0)}` THEN
   CONJ_TAC) THENL
  [(SUBGOAL_THEN `CARD (Z:idx->bool) = CARD (IMAGE (enc:idx->(I->num)#num->idx) Z)` SUBST1_TAC THENL
    [(CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:idx) IN Z`)) THEN
                         MP_TAC(MATCH_MP th (ASSUME `(y:idx) IN Z`))) THEN
   REPEAT STRIP_TAC) THEN
     (MATCH_MP_TAC(ISPEC `S:(I->num)#num->bool` TR_BASIC_IXPI_EXT) THEN
   MAP_EVERY EXISTS_TAC [`\i:(I->num)#num. ixpi ((P:(I->num)#num->(I->num)+(I->num)->bool) i)
                                         (\i. ixnums 2)`;
                         `\i:(I->num)#num. ixpi ((P:(I->num)#num->(I->num)+(I->num)->bool) i)
                                         (\i. ixnums 2)`] THEN
   ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:(I->num)#num` THEN DISCH_TAC THEN
   MATCH_MP_TAC(ISPEC `(P:(I->num)#num->(I->num)+(I->num)->bool) s` TR_BASIC_IXPI_EXT) THEN
   MAP_EVERY EXISTS_TAC [`\i:(I->num)+(I->num). ixnums 2`; `\i:(I->num)+(I->num). ixnums 2`] THEN
   MP_TAC(ISPECL [`S:(I->num)#num->bool`;
                  `\i:(I->num)#num. ixpi ((P:(I->num)#num->(I->num)+(I->num)->bool) i)
                                   (\i. ixnums 2)`; `x:idx`; `s:(I->num)#num`]
     TR_BASIC_IXAPP_IN_IXPI) THEN
   MP_TAC(ISPECL [`S:(I->num)#num->bool`;
                  `\i:(I->num)#num. ixpi ((P:(I->num)#num->(I->num)+(I->num)->bool) i)
                                   (\i. ixnums 2)`; `y:idx`; `s:(I->num)#num`]
     TR_BASIC_IXAPP_IN_IXPI) THEN
   ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `i:(I->num)+(I->num)` THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o C AP_THM `s:(I->num)#num` o
     check (fun th -> is_eq(concl th) && lhand(concl th) = `(enc:idx->(I->num)#num->idx) x`)) THEN
   EXPAND_TAC "enc" THEN ASM_REWRITE_TAC[] THEN
   ASM_MESON_TAC[]);
     ALL_TAC]) THEN
    (MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
    [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:idx` THEN
    ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
     MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS]]);
   ASM_SIMP_TAC[CARD_FUNSPACE; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN
   MATCH_MP_TAC EQ_IMP_LE THEN AP_TERM_TAC THEN
   EXPAND_TAC "S" THEN REWRITE_TAC[tr_schanuel_cube_slots; tr_schanuel_cube_budget] THEN
   SUBGOAL_THEN `!n. {(c:I->num),(l:num) | c IN tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r) /\
                                l < n} =
                     {c,l | c IN tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r) /\
                            l IN {m | m < n}}` (fun th -> REWRITE_TAC[th]) THENL
    [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
   ASM_SIMP_TAC[CARD_PRODUCT; TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX; FINITE_NUMSEG_LT;
                CARD_NUMSEG_LT; MULT_ASSOC]]);;

let TR_SCHANUEL_CUBE_DEVICE = prove
 (`!(k:A ring) (iota:I->bool) r b.
        field k /\ FINITE iota /\ ~(iota = {}) /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
        ==> tr_schanuel_cube_device k iota (tr_schanuel_cube_boundary iota r)
              (tr_schanuel_cube_n r b) (tr_schanuel_cube_j iota r b)
              (tr_schanuel_cube_tile iota r b) (tr_schanuel_cube_hidden iota r b)
              tr_schanuel_cube_place (tr_schanuel_cube_scaffold k iota r b)`,
  (REPEAT STRIP_TAC THEN
   MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `b:num`; `\c:I->num. &0`]
     TR_SCHANUEL_CUBE_SCAFFOLD_SLOTS_SUM) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
   ASM_SIMP_TAC[tr_schanuel_cube_device; TR_SCHANUEL_CUBE_DISP_N_POS; TR_SCHANUEL_CUBE_J_POS;
     TR_SCHANUEL_CUBE_TILES; tr_schanuel_cube_hidden; TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX] THEN
   REPEAT CONJ_TAC) THENL
  [MAP_EVERY X_GEN_TAC [`x:I->num`; `i:I`] THEN
   REWRITE_TAC[tr_schanuel_cube_tile; TR_SCHANUEL_CUBE_MEM_GRID; TR_SCHANUEL_CUBE_MEM_BOX;
               tr_schanuel_cube_place; tr_schanuel_cube_step] THEN
   ASM_SMT_TAC[];
   ASM_SIMP_TAC[tr_schanuel_cube_scaffold; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW];
   (REWRITE_TAC[tr_schanuel_cube_scaffold; tr_schanuel_tensor_price_raw_pi;
     tr_schanuel_tensor_price_raw_label] THEN
   TRANS_TAC SUBSET_TRANS `UNIONS {tr_tensor_layout_supp (tr_tensor_layout_shared
     (tr_schanuel_cube_posts (iota:I->bool) r b (FST s)) (tr_schanuel_cube_span iota r (FST s))
     (ixnums 2)) | s | s IN tr_schanuel_cube_slots iota r b}` THEN
   CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PI];
    ALL_TAC]) THEN
    (REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
   X_GEN_TAC `s:(I->num)#num` THEN DISCH_TAC THEN
   TRANS_TAC SUBSET_TRANS `IMAGE (tr_schanuel_cube_span (iota:I->bool) r (FST (s:(I->num)#num)))
     (tr_schanuel_cube_posts iota r b (FST s))` THEN
   CONJ_TAC THENL
    [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_SHARED THEN
     ASM_SIMP_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_POSTS_FINITE; TR_BASIC_FINITE_IXNUMS];
     ALL_TAC]) THEN
    (REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; tr_schanuel_cube_posts; FORALL_IN_UNION] THEN
   REWRITE_TAC[tr_schanuel_cube_span; tr_schanuel_cube_sum_map; IN_UNION; IN_IMAGE; IN_ELIM_THM;
               sum_DISTINCT; sum_INJECTIVE; UNWIND_THM1] THEN
   CONJ_TAC THENL
    [ASM_SMT_TAC[tr_schanuel_cube_pins; TR_SCHANUEL_CUBE_ANCHOR];
     X_GEN_TAC `y:I->num` THEN REWRITE_TAC[tr_schanuel_cube_hidden] THEN MESON_TAC[]]);
   ASM_SMT_TAC[tr_schanuel_cube_scaffold; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ;
     TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW; TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_PRODUCT_NE_ZERO;
     TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE;
     TR_SCHANUEL_CUBE_SCAFFOLD_POSTS_FINITE; TR_BASIC_FINITE_IXNUMS;
     TR_TENSOR_FLAT_PROFILE_IXNUMS_EMPTY];
   ASM_SIMP_TAC[tr_schanuel_cube_scaffold; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_FMT;
     tr_schanuel_tensor_price_raw_label; TR_TENSOR_SHARED_APPLY] THEN
   X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
   ASM_CASES_TAC
    `!s:(I->num)#num. s IN tr_schanuel_cube_slots (iota:I->bool) r b
        ==> !i j. i IN tr_schanuel_cube_posts iota r b (FST s) /\
                  j IN tr_schanuel_cube_posts iota r b (FST s)
                  ==> ixapp (tr_schanuel_cube_posts iota r b (FST s))
                        (ixapp (tr_schanuel_cube_slots iota r b) x s) i =
                      ixapp (tr_schanuel_cube_posts iota r b (FST s))
                        (ixapp (tr_schanuel_cube_slots iota r b) x s) j` THENL
    [ASM_SMT_TAC[RING_PRODUCT_EQ_1];
     ASM_SMT_TAC[RING_PRODUCT_ZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* Baseline and expense.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_baseline = new_definition
 `tr_schanuel_cube_baseline (k:A ring) (iota:I->bool) (r:num)
     (p:((I->num)+(I option))layout#(idx->A)->real) =
    &(tr_schanuel_cube_batch_side r) *
    sum (tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r))
        (\c. tr_schanuel_tensor_price_price_width k p
               (tr_schanuel_cube_corner iota) (tr_schanuel_cube_pins iota r c))`;;

let TR_SCHANUEL_CUBE_BASELINE_NONNEG = prove
 (`!(k:A ring) (iota:I->bool) r (p:((I->num)+(I option))layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p
        ==> &0 <= tr_schanuel_cube_baseline k iota r p`,
  ASM_SMT_TAC[tr_schanuel_cube_baseline; REAL_LE_MUL; SUM_POS_LE;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG]);;

let TR_SCHANUEL_CUBE_EXPENSE = prove
 (`!(k:A ring) (iota:I->bool) r b
    (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real).
        field k /\ FINITE iota /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_tensor_price_is_price k q
        ==> q (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_cube_scaffold k iota r b)) =
            &(tr_schanuel_cube_j iota r b) *
            (&(tr_schanuel_cube_batch_side r) *
             sum (tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r))
                 (\c. tr_schanuel_tensor_price_price_width k q
                        (tr_schanuel_cube_posts iota r b c)
                        (tr_schanuel_cube_span iota r c)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `b:num`;
                 `\c. tr_schanuel_tensor_price_price_width (k:A ring)
                        (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real)
                        (tr_schanuel_cube_posts (iota:I->bool) r b c)
                        (tr_schanuel_cube_span iota r c)`]
    TR_SCHANUEL_CUBE_SCAFFOLD_SLOTS_SUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_cube_scaffold; TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real`;
                 `tr_schanuel_cube_slots (iota:I->bool) r b`;
                 `\i:(I->num)#num. tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (tr_schanuel_tensor_price_raw_label k
                      (tr_schanuel_cube_posts (iota:I->bool) r b (FST i))
                      (tr_schanuel_cube_span iota r (FST i)) (ixnums 2))`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PROD) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
               TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE; TR_SCHANUEL_CUBE_SCAFFOLD_POSTS_FINITE;
               TR_BASIC_FINITE_IXNUMS; TR_TENSOR_FLAT_PROFILE_IXNUMS_EMPTY; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[GSYM tr_schanuel_tensor_price_price_width; GSYM REAL_OF_NUM_MUL] THEN
  REAL_ARITH_TAC);;

let TR_SCHANUEL_CUBE_EXPENSE_LE = prove
 (`!(k:A ring) (iota:I->bool) r b
    (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real).
        field k /\ FINITE iota /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_tensor_price_is_price k q /\
        (!c. c IN tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r)
             ==> tr_schanuel_tensor_price_price_width k q
                   (tr_schanuel_cube_posts iota r b c)
                   (tr_schanuel_cube_span iota r c) <=
                 tr_schanuel_tensor_price_price_width k
                   (tr_schanuel_tensor_price_price_pull k q INL)
                   (tr_schanuel_cube_corner iota) (tr_schanuel_cube_pins iota r c))
        ==> q (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_cube_scaffold k iota r b)) <=
            &(tr_schanuel_cube_j iota r b) *
            tr_schanuel_cube_baseline k iota r
              (tr_schanuel_tensor_price_price_pull k q INL)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_CUBE_EXPENSE] THEN
  ASM_SMT_TAC[tr_schanuel_cube_baseline; REAL_LE_LMUL; SUM_LE;
    TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX]);;

let TR_SCHANUEL_CUBE_PINS_LE = prove
 (`!(k:A ring) (iota:I->bool) r b
    (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real) c.
        FINITE iota /\ tr_schanuel_tensor_price_is_price k q
        ==> tr_schanuel_tensor_price_price_width k
              (tr_schanuel_tensor_price_price_pull k q INL)
              (tr_schanuel_cube_corner iota) (tr_schanuel_cube_pins iota r c) <=
            tr_schanuel_tensor_price_price_width k q
              (tr_schanuel_cube_posts iota r b c) (tr_schanuel_cube_span iota r c)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_PULL; tr_schanuel_cube_corner;
               TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_schanuel_cube_posts] THEN
    ASM_SMT_TAC[FINITE_UNION_IMP; FINITE_IMAGE; tr_schanuel_cube_corner;
      TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX; FINITE_SUBSET; tr_schanuel_cube_hidden];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; tr_schanuel_cube_posts; tr_schanuel_cube_span] THEN
    X_GEN_TAC `z:I->num` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(INL z):(I->num)+(I->num)` THEN
    ASM_SMT_TAC[tr_schanuel_cube_sum_map; IN_IMAGE; tr_schanuel_cube_corner]]);;

let TR_SCHANUEL_CUBE_EXPENSE_GE = prove
 (`!(k:A ring) (iota:I->bool) r b
    (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real).
        field k /\ FINITE iota /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_tensor_price_is_price k q
        ==> &(tr_schanuel_cube_j iota r b) *
            tr_schanuel_cube_baseline k iota r
              (tr_schanuel_tensor_price_price_pull k q INL) <=
            q (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_cube_scaffold k iota r b))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_CUBE_EXPENSE] THEN
  ASM_SMT_TAC[tr_schanuel_cube_baseline; REAL_LE_LMUL; SUM_LE;
    TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX; TR_SCHANUEL_CUBE_PINS_LE]);;

let TR_SCHANUEL_CUBE_WIDTH_GAP = prove
 (`!(k:A ring) (iota:I->bool) r b
    (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real) g c.
        field k /\ FINITE iota /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_tensor_price_is_price k q /\
        q (tr_schanuel_tensor_price_raw_obj k
             (tr_schanuel_cube_scaffold k iota r b)) <=
        &(tr_schanuel_cube_j iota r b) *
        (tr_schanuel_cube_baseline k iota r
           (tr_schanuel_tensor_price_price_pull k q INL) + g) /\
        c IN tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r)
        ==> tr_schanuel_tensor_price_price_width k q
              (tr_schanuel_cube_posts iota r b c) (tr_schanuel_cube_span iota r c) -
            tr_schanuel_tensor_price_price_width k
              (tr_schanuel_tensor_price_price_pull k q INL)
              (tr_schanuel_cube_corner iota) (tr_schanuel_cube_pins iota r c) <=
            tr_schanuel_cube_batch_h r pow 2 * g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real)
                 (tr_schanuel_tensor_price_raw_obj k
                   (tr_schanuel_cube_scaffold k iota r b)) <=
               &(tr_schanuel_cube_j iota r b) *
               (tr_schanuel_cube_baseline k iota r
                  (tr_schanuel_tensor_price_price_pull k q INL) + g)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_EXPENSE; tr_schanuel_cube_baseline] THEN
  ABBREV_TAC `B = tr_schanuel_cube_box (iota:I->bool) (tr_schanuel_cube_batch_side r)` THEN
  ABBREV_TAC `w1 = \c. tr_schanuel_tensor_price_price_width (k:A ring)
                  (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real)
                  (tr_schanuel_cube_posts (iota:I->bool) r b c) (tr_schanuel_cube_span iota r c)` THEN
  ABBREV_TAC `w2 = \c. tr_schanuel_tensor_price_price_width (k:A ring)
                  (tr_schanuel_tensor_price_price_pull k
                    (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real) INL)
                  (tr_schanuel_cube_corner (iota:I->bool)) (tr_schanuel_cube_pins iota r c)` THEN
  SUBGOAL_THEN `FINITE (B:(I->num)->bool) /\ (!c. c IN B ==> (w2:(I->num)->real) c <= w1 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX; TR_SCHANUEL_CUBE_PINS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w1:(I->num)->real) c - w2 c <= sum B (\c. w1 c - w2 c)` MP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_DISP_TERM_LE_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_SUB] THEN
  MP_TAC(ISPEC `r:num` TR_SCHANUEL_CUBE_BATCH_INV_SIDE) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_J_POS) THEN
  MP_TAC(ISPEC `r:num` TR_SCHANUEL_CUBE_BATCH_SIDE_POS) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
  ABBREV_TAC `J = &(tr_schanuel_cube_j (iota:I->bool) r b)` THEN
  ABBREV_TAC `sd = &(tr_schanuel_cube_batch_side r)` THEN
  ABBREV_TAC `S1 = sum B (w1:(I->num)->real)` THEN
  ABBREV_TAC `S2 = sum B (w2:(I->num)->real)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `S1 - S2 <= inv sd * g` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `inv sd * (sd * (S1 - S2))` THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; REAL_LE_LMUL; REAL_LE_INV_EQ;
      REAL_LE_LMUL_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_CUBE_ROUGH = prove
 (`!(k:A ring) (iota:I->bool) r b (f:(I->num)+(I option)->B')
    (p:(B')layout#(idx->A)->real).
        field k /\ FINITE iota /\ ~(iota = {}) /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_tensor_price_is_price k p
        ==> ?q':(B'+(I->num))layout#(idx->A)->real.
              tr_schanuel_tensor_price_is_price k q' /\
              tr_schanuel_tensor_price_price_pull k q' INL = p /\
              tr_schanuel_tensor_price_price_pull k q'
                (tr_schanuel_cube_sum_map f (\x:I->num. x))
                (tr_schanuel_tensor_price_raw_obj k
                   (tr_schanuel_cube_scaffold k iota r b)) <=
              &(tr_schanuel_cube_budget iota r) * &(tr_schanuel_cube_j iota r b) *
              tr_schanuel_tensor_price_price_width k p
                (tr_schanuel_cube_boundary iota r) f /\
              (!i W. i IN tr_schanuel_cube_tile iota r b /\
                     W IN tr_schanuel_tensor_price_obj k
                     ==> tr_schanuel_tensor_price_price_pull k q'
                           (tr_schanuel_cube_sum_map f (\x:I->num. x))
                           (tr_schanuel_cube_device_place
                              (:(I->num)+(I option)) k tr_schanuel_cube_place i W) =
                         &0)`,
  (REPEAT STRIP_TAC THEN
   ABBREV_TAC `a0 = tr_schanuel_cube_anchor (iota:I->bool) r tr_schanuel_cube_box_zero` THEN
   ABBREV_TAC `km = \s:B'+(I->num). if (?a. s = INL a) then OUTL s
                                     else (f:(I->num)+(I option)->B') a0` THEN
   EXISTS_TAC `tr_schanuel_tensor_price_price_pull (k:A ring) (p:(B')layout#(idx->A)->real)
                 (km:B'+(I->num)->B')` THEN
   ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
     GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL_COMP] THEN
   SUBGOAL_THEN `(\s:B'. (km:B'+(I->num)->B') (INL s)) = (\s. s)` SUBST1_TAC THENL
    [EXPAND_TAC "km" THEN REWRITE_TAC[FUN_EQ_THM; sum_INJECTIVE; OUTL] THEN MESON_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[TR_SCHANUEL_CUBE_GEODESIC_PULL_ID] THEN
   ABBREV_TAC `g = \s. (km:B'+(I->num)->B')
                    (tr_schanuel_cube_sum_map (f:(I->num)+(I option)->B') (\x:I->num. x) s)` THEN
   SUBGOAL_THEN `(!z. (g:((I->num)+(I option))+(I->num)->B') (INL z) = f z) /\
                 (!x. g (INR x) = (f:(I->num)+(I option)->B') a0)` STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[tr_schanuel_cube_sum_map; OUTL];
     ALL_TAC]) THEN
  (CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `iota:I->bool`; `r:num`; `b:num`;
                   `tr_schanuel_tensor_price_price_pull (k:A ring) (p:(B')layout#(idx->A)->real)
                      (g:((I->num)+(I option))+(I->num)->B')`] TR_SCHANUEL_CUBE_EXPENSE) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_PULL; TR_SCHANUEL_CUBE_SCAFFOLD_POSTS_FINITE] THEN
    TRANS_TAC REAL_LE_TRANS `&(tr_schanuel_cube_j (iota:I->bool) r b) *
      (&(tr_schanuel_cube_batch_side r) * sum (tr_schanuel_cube_box iota
      (tr_schanuel_cube_batch_side r)) (\c:I->num. tr_schanuel_tensor_price_price_width (k:A ring)
      (p:(B')layout#(idx->A)->real) (tr_schanuel_cube_boundary iota r) (f:(I->num)+(I
      option)->B')))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX] THEN
      X_GEN_TAC `c:I->num` THEN DISCH_TAC THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO THEN
      ASM_SIMP_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_POSTS_FINITE;
        TR_SCHANUEL_CUBE_SCAFFOLD_BOUNDARY_FINITE; SUBSET; FORALL_IN_IMAGE; tr_schanuel_cube_posts;
        FORALL_IN_UNION; tr_schanuel_cube_span; tr_schanuel_cube_sum_map; IN_ELIM_THM] THEN
      ASM_SMT_TAC[IN_IMAGE; tr_schanuel_cube_pins; TR_SCHANUEL_CUBE_ANCHOR];
      ASM_SIMP_TAC[SUM_CONST; TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX; tr_schanuel_cube_budget;
        GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[tr_schanuel_cube_device_place; TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE]]));;

(* ------------------------------------------------------------------------- *)
(* Challenge prices, the reference boundary price and its neighbourhood.     *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_challenge_price = new_definition
 `tr_schanuel_cube_challenge_price (k:A ring) (H:(real^2)layout#(idx->A)->real)
     (v:I->real^2) =
    tr_schanuel_tensor_price_price_pull k H v`;;

let tr_schanuel_cube_challenge_ref = new_definition
 `tr_schanuel_cube_challenge_ref (k:A ring) (iota:I->bool) (r:num)
     (H:(real^2)layout#(idx->A)->real) (v:I->real^2) =
    tr_schanuel_tensor_price_price_pull k H (tr_schanuel_cube_ref_pos iota r v)`;;

let tr_schanuel_cube_challenge_near = new_definition
 `tr_schanuel_cube_challenge_near (k:A ring) (iota:I->bool)
     (H:(real^2)layout#(idx->A)->real) (v:I->real^2)
     (Ls:(I)layout#(idx->A)->bool) (eta_r:real) (r:num)
     (p:((I->num)+(I option))layout#(idx->A)->real) <=>
    (!i j. i IN tr_schanuel_cube_boundary iota r /\
           j IN tr_schanuel_cube_boundary iota r
           ==> abs(tr_schanuel_tensor_price_price_d k p i j -
                   dist(tr_schanuel_cube_ref_pos iota r v i,
                        tr_schanuel_cube_ref_pos iota r v j)) <=
               tr_schanuel_cube_batch_h r pow 3) /\
    abs(tr_schanuel_cube_baseline k iota r p -
        tr_schanuel_cube_baseline k iota r
          (tr_schanuel_cube_challenge_ref k iota r H v)) <= &1 / &8 /\
    (!W. W IN Ls
         ==> tr_schanuel_cube_batch_h r *
             tr_schanuel_tensor_price_price_pull k p tr_schanuel_cube_far W <=
             tr_schanuel_cube_challenge_price k H v W + eta_r)`;;

let TR_SCHANUEL_CUBE_CHALLENGE_REF_REMOTE = prove
 (`!(k:A ring) (iota:I->bool) (H:(real^2)layout#(idx->A)->real) v r W.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2+real^2) /\
        tr_schanuel_cube_base k H /\ tr_schanuel_cube_batch r /\
        W IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_cube_batch_h r *
            tr_schanuel_tensor_price_price_pull k
              (tr_schanuel_cube_challenge_ref k iota r H v)
              tr_schanuel_cube_far W =
            tr_schanuel_cube_challenge_price k H v W`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_cube_challenge_ref; tr_schanuel_cube_challenge_price;
    GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL_COMP; tr_schanuel_cube_far;
    tr_schanuel_cube_ref_pos] THEN
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_HOMOG_PLACE; TR_SCHANUEL_CUBE_BASE_HOMOG;
    TR_SCHANUEL_CUBE_BATCH_N_MUL_H]);;

let TR_SCHANUEL_CUBE_CHALLENGE_NHDS = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r r.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2+real^2) /\
        tr_schanuel_cube_challenge k iota H v TT Ls eta_r /\
        tr_schanuel_cube_batch r
        ==> ?(Fs:((I->num)+(I option))layout#(idx->A)->bool) e.
              FINITE Fs /\ &0 < e /\
              (!x. x IN Fs
                   ==> x IN tr_schanuel_tensor_price_obj k /\
                       tr_schanuel_tensor_price_obj_supp k x SUBSET
                       tr_schanuel_cube_boundary iota r) /\
              (!q. tr_schanuel_tensor_price_is_price k q /\
                   (!x. x IN Fs
                        ==> abs(q x - tr_schanuel_cube_challenge_ref k iota r H v x)
                            < e)
                   ==> tr_schanuel_cube_challenge_near k iota H v Ls eta_r r q)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_challenge]) THEN
   FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1) o
     GEN_REWRITE_RULE I [tr_schanuel_cube_base]) THEN
   MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_SCAFFOLD_BOUNDARY_FINITE) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   ABBREV_TAC `Bd = tr_schanuel_cube_boundary (iota:I->bool) r` THEN
   ABBREV_TAC `Bx = tr_schanuel_cube_box (iota:I->bool) (tr_schanuel_cube_batch_side r)` THEN
   SUBGOAL_THEN `FINITE (Bx:(I->num)->bool)` ASSUME_TAC THENL
    [EXPAND_TAC "Bx" THEN ASM_SIMP_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX]; ALL_TAC] THEN
   EXISTS_TAC `{tr_schanuel_tensor_price_raw_obj (k:A ring)
                  (tr_schanuel_tensor_price_raw_edge k i j (ixnums 2)) |
                i IN Bd /\ j IN Bd} UNION
               IMAGE (\c. tr_schanuel_tensor_price_raw_obj (k:A ring)
                  (tr_schanuel_tensor_price_raw_label k (tr_schanuel_cube_corner (iota:I->bool))
                     (tr_schanuel_cube_pins iota r c) (ixnums 2))) Bx UNION
               IMAGE (tr_schanuel_tensor_price_obj_map k
                        (tr_schanuel_cube_far:I->(I->num)+(I option))) Ls` THEN
   ABBREV_TAC `sd = &(tr_schanuel_cube_batch_side r)` THEN
   EXISTS_TAC `min (tr_schanuel_cube_batch_h r pow 3)
                   (min eta_r (inv (&8 * (sd * &(CARD (Bx:(I->num)->bool)) + &1))))` THEN
   MP_TAC(ISPEC `r:num` TR_SCHANUEL_CUBE_DISP_H) THEN ASM_REWRITE_TAC[] THEN
   STRIP_TAC THEN
   SUBGOAL_THEN `&0 <= sd` ASSUME_TAC THENL [EXPAND_TAC "sd" THEN REWRITE_TAC[REAL_POS]; ALL_TAC]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_PRODUCT_DEPENDENT; FINITE_IMAGE];
    ASM_SMT_TAC[REAL_POW_LT; REAL_LT_INV; REAL_LE_MUL];
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW;
        TR_SCHANUEL_CUBE_SCAFFOLD_EDGE_SUPP];
      X_GEN_TAC `c:I->num` THEN DISCH_TAC THEN
      SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `IMAGE (tr_schanuel_cube_pins (iota:I->bool) r c) (tr_schanuel_cube_corner iota)` THEN
      ASM_SIMP_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_LABEL_SUPP; tr_schanuel_cube_corner;
                   TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX] THEN
      EXPAND_TAC "Bd" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; tr_schanuel_cube_pins; TR_SCHANUEL_CUBE_ANCHOR];
      X_GEN_TAC `W:(I)layout#(idx->A)` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN
      TRANS_TAC SUBSET_TRANS `IMAGE (tr_schanuel_cube_far:I->(I->num)+(I option)) iota` THEN
      ASM_SIMP_TAC[IMAGE_SUBSET] THEN EXPAND_TAC "Bd" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; tr_schanuel_cube_far; TR_SCHANUEL_CUBE_DISP_FAR_IN]];
    (X_GEN_TAC `q:((I->num)+(I option))layout#(idx->A)->real` THEN
   REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
   ABBREV_TAC `e = min (tr_schanuel_cube_batch_h r pow 3)
                       (min eta_r (inv (&8 * (sd * &(CARD (Bx:(I->num)->bool)) + &1))))` THEN
   SUBGOAL_THEN `e <= tr_schanuel_cube_batch_h r pow 3 /\ e <= eta_r /\
                 e <= inv (&8 * (sd * &(CARD (Bx:(I->num)->bool)) + &1))` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "e" THEN REAL_ARITH_TAC; ALL_TAC] THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[tr_schanuel_cube_challenge_near] THEN
   REPEAT CONJ_TAC) THENL
    [ASM_SMT_TAC[tr_schanuel_tensor_price_price_d; tr_schanuel_cube_challenge_ref;
       TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL];
     (ASM_SIMP_TAC[tr_schanuel_cube_baseline; tr_schanuel_tensor_price_price_width;
        GSYM REAL_SUB_LDISTRIB; GSYM SUM_SUB; REAL_ABS_MUL;
        REAL_ARITH `&0 <= sd ==> abs sd = sd`]) THEN
     (ABBREV_TAC `dd = \x. (q:((I->num)+(I option))layout#(idx->A)->real)
      (tr_schanuel_tensor_price_raw_obj (k:A ring)
        (tr_schanuel_tensor_price_raw_label k (tr_schanuel_cube_corner (iota:I->bool))
           (tr_schanuel_cube_pins iota r x) (ixnums 2))) -
      tr_schanuel_cube_challenge_ref k iota r (H:(real^2)layout#(idx->A)->real) v
      (tr_schanuel_tensor_price_raw_obj k
        (tr_schanuel_tensor_price_raw_label k (tr_schanuel_cube_corner iota)
           (tr_schanuel_cube_pins iota r x) (ixnums 2)))` THEN
   MP_TAC(ISPECL [`dd:(I->num)->real`; `Bx:(I->num)->bool`] SUM_ABS) THEN
   MP_TAC(ISPECL [`Bx:(I->num)->bool`; `\x. abs((dd:(I->num)->real) x)`; `e:real`] SUM_BOUND) THEN
   ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
   TRANS_TAC REAL_LE_TRANS `sd * (&(CARD (Bx:(I->num)->bool)) * e)` THEN CONJ_TAC THENL
    [ASM_SMT_TAC[REAL_LE_LMUL];
     ALL_TAC] THEN
   ABBREV_TAC `M = sd * &(CARD (Bx:(I->num)->bool))` THEN
   SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
    [EXPAND_TAC "M" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
   ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN
   TRANS_TAC REAL_LE_TRANS `M * inv (&8 * (M + &1))` THEN CONJ_TAC THENL
    [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
     ASM_SMT_TAC[real_div; REAL_LE_LDIV_EQ]]);
     X_GEN_TAC `W:(I)layout#(idx->A)` THEN DISCH_TAC THEN
   SUBGOAL_THEN `(W:(I)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
   MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_CHALLENGE_REF_REMOTE) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `W:(I)layout#(idx->A)`) THEN
   ASM_REWRITE_TAC[] THEN
   ABBREV_TAC `a = (q:((I->num)+(I option))layout#(idx->A)->real)
                     (tr_schanuel_tensor_price_obj_map k tr_schanuel_cube_far W)` THEN
   ABBREV_TAC `a0 = tr_schanuel_cube_challenge_ref (k:A ring) (iota:I->bool) r
                      (H:(real^2)layout#(idx->A)->real) v
                      (tr_schanuel_tensor_price_obj_map k tr_schanuel_cube_far W)` THEN
   DISCH_TAC THEN
   SUBGOAL_THEN `tr_schanuel_cube_batch_h r * a <= tr_schanuel_cube_batch_h r * (a0 + e)`
   MP_TAC THENL
    [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
     ALL_TAC] THEN
   SUBGOAL_THEN `tr_schanuel_cube_batch_h r * e <= eta_r` MP_TAC THENL
    [TRANS_TAC REAL_LE_TRANS `&1 * e` THEN ASM_SMT_TAC[REAL_LE_RMUL];
     ALL_TAC] THEN
   REAL_ARITH_TAC]]);;

let TR_SCHANUEL_CUBE_CHALLENGE_OUTLINE = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r r.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2+real^2) /\
        tr_schanuel_cube_challenge k iota H v TT Ls eta_r /\
        tr_schanuel_cube_batch r
        ==> tr_schanuel_cube_outline k H (tr_schanuel_cube_boundary iota r)
              (tr_schanuel_cube_ref_pos iota r v)
              {p | tr_schanuel_cube_challenge_near k iota H v Ls eta_r r p}
              (tr_schanuel_cube_baseline k iota r
                 (tr_schanuel_cube_challenge_ref k iota r H v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_challenge]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [tr_schanuel_cube_base]) THEN
  ASM_SIMP_TAC[tr_schanuel_cube_outline; IN_ELIM_THM;
    TR_SCHANUEL_CUBE_SCAFFOLD_BOUNDARY_FINITE] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`tr_schanuel_cube_anchor (iota:I->bool) r tr_schanuel_cube_box_zero`;
                          `(INR NONE):(I->num)+(I option)`] THEN
    REWRITE_TAC[TR_SCHANUEL_CUBE_ANCHOR; TR_SCHANUEL_CUBE_REF_UNIT; tr_schanuel_cube_boundary;
      IN_UNION; IN_IMAGE; IN_INSERT] THEN MESON_TAC[];
    ASM_SIMP_TAC[GSYM tr_schanuel_cube_challenge_ref; TR_SCHANUEL_CUBE_CHALLENGE_NHDS];
    ASM_SMT_TAC[TR_SCHANUEL_CUBE_BASELINE_NONNEG; tr_schanuel_cube_challenge_ref;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL]]);;

(* ------------------------------------------------------------------------- *)
(* The allowance and the consequences of tr_schanuel_cube_challenge_near.    *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_challenge_allowance = new_definition
 `tr_schanuel_cube_challenge_allowance (k:A ring) (iota:I->bool)
     (H:(real^2)layout#(idx->A)->real) (v:I->real^2) (TT:(I)layout#(idx->A)) =
    &(CARD (tr_schanuel_cube_corner iota)) *
    (tr_schanuel_cube_extent iota v + &1) +
    tr_schanuel_cube_challenge_price k H v TT`;;

let TR_SCHANUEL_CUBE_CHALLENGE_ALLOWANCE_NONNEG = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r.
        tr_schanuel_cube_challenge k iota H v TT Ls eta_r
        ==> &0 <= tr_schanuel_cube_challenge_allowance k iota H v TT`,
  ASM_SMT_TAC[tr_schanuel_cube_challenge; tr_schanuel_cube_challenge_allowance;
    tr_schanuel_cube_challenge_price; REAL_LE_MUL; TR_SCHANUEL_CUBE_EXTENT_NONNEG;
      TR_SCHANUEL_CUBE_SCAFFOLD_PULL_NONNEG; tr_schanuel_cube_base]);;

let TR_SCHANUEL_CUBE_CHALLENGE_NEAR_PINS_BOUND = prove
 (`!(k:A ring) (iota:I->bool) H v Ls eta_r r p c.
        FINITE iota /\ tr_schanuel_cube_batch r /\
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_cube_challenge_near k iota H v Ls eta_r r p /\
        c IN tr_schanuel_cube_box iota (tr_schanuel_cube_batch_side r)
        ==> tr_schanuel_tensor_price_price_width k p
              (tr_schanuel_cube_corner iota) (tr_schanuel_cube_pins iota r c) <=
            tr_schanuel_cube_batch_h r pow 2 *
            (&(CARD (tr_schanuel_cube_corner iota)) *
             (tr_schanuel_cube_extent iota v + &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [tr_schanuel_cube_challenge_near]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (tr_schanuel_cube_corner (iota:I->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_cube_corner; TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (tr_schanuel_cube_corner (iota:I->bool)) (\z.
    tr_schanuel_tensor_price_price_d (k:A ring) (p:((I->num)+(I option))layout#(idx->A)->real)
    (tr_schanuel_cube_anchor iota r c) (tr_schanuel_cube_pins iota r c z))` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_STAR] THEN
  TRANS_TAC REAL_LE_TRANS `sum (tr_schanuel_cube_corner (iota:I->bool)) (\z.
    tr_schanuel_cube_batch_h r pow 2 * tr_schanuel_cube_extent iota v + tr_schanuel_cube_batch_h r
    pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:I->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`tr_schanuel_cube_anchor (iota:I->bool) r c`;
                                  `tr_schanuel_cube_pins (iota:I->bool) r c z`]) THEN
    REWRITE_TAC[TR_SCHANUEL_CUBE_ANCHOR; tr_schanuel_cube_pins] THEN
    REWRITE_TAC[GSYM tr_schanuel_cube_pins] THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_REF_PINS) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`3`; `2`; `tr_schanuel_cube_batch_h r`] REAL_POW_MONO_INV) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH; TR_SCHANUEL_CUBE_DISP_H] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[SUM_CONST] THEN REAL_ARITH_TAC]);;

let TR_SCHANUEL_CUBE_CHALLENGE_NEAR_CLOSE = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r r b
    (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real) x.
        field k /\ FINITE iota /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_tensor_price_is_price k q /\
        tr_schanuel_cube_challenge_near k iota H v Ls eta_r r
          (tr_schanuel_tensor_price_price_pull k q INL) /\
        q (tr_schanuel_tensor_price_raw_obj k
             (tr_schanuel_cube_scaffold k iota r b)) <=
        &(tr_schanuel_cube_j iota r b) *
        (tr_schanuel_cube_baseline k iota r
           (tr_schanuel_tensor_price_price_pull k q INL) +
         tr_schanuel_cube_challenge_price k H v TT) /\
        x IN tr_schanuel_cube_hidden iota r b
        ==> tr_schanuel_tensor_price_price_d k q (INR x)
              (INL (tr_schanuel_cube_mark iota r b x)) <=
            tr_schanuel_cube_batch_h r pow 2 *
            tr_schanuel_cube_challenge_allowance k iota H v TT`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = tr_schanuel_cube_cell b (x:I->num)` THEN
  TRANS_TAC REAL_LE_TRANS `tr_schanuel_tensor_price_price_width (k:A ring) (q:(((I->num)+(I
    option))+(I->num))layout#(idx->A)->real) (tr_schanuel_cube_posts (iota:I->bool) r b c)
    (tr_schanuel_cube_span iota r c)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real`;
                   `tr_schanuel_cube_posts (iota:I->bool) r b c`; `tr_schanuel_cube_span (iota:I->bool) r c`;
                   `(INR x):(I->num)+(I->num)`;
                   `(INL tr_schanuel_cube_box_zero):(I->num)+(I->num)`]
      TR_SCHANUEL_TENSOR_PRICE_PRICE_D_WIDTH) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_POSTS_FINITE; tr_schanuel_cube_span;
      tr_schanuel_cube_sum_map; TR_SCHANUEL_CUBE_PINS_ZERO] THEN
    ASM_SMT_TAC[tr_schanuel_cube_mark; tr_schanuel_cube_posts; IN_IMAGE; tr_schanuel_cube_corner;
      TR_SCHANUEL_CUBE_BOX_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `iota:I->bool`; `r:num`; `b:num`;
                 `q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real`;
                 `tr_schanuel_cube_challenge_price (k:A ring) (H:(real^2)layout#(idx->A)->real)
                    (v:I->real^2) (TT:(I)layout#(idx->A))`; `c:I->num`]
    TR_SCHANUEL_CUBE_WIDTH_GAP) THEN
  ASM_SMT_TAC[TR_SCHANUEL_CUBE_CHALLENGE_NEAR_PINS_BOUND; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
    tr_schanuel_cube_challenge_allowance; TR_SCHANUEL_CUBE_CELL_BOX; tr_schanuel_cube_hidden;
      tr_schanuel_cube_n; TR_SCHANUEL_CUBE_BATCH_TWO_LE]);;

let TR_SCHANUEL_CUBE_CHALLENGE_NEAR_NET = prove
 (`!(k:A ring) (iota:I->bool) H v Ls eta_r r (mm:X metric)
    (p:(X)layout#(idx->A)->real) A.
        (!x y. x IN mspace mm /\ y IN mspace mm
               ==> tr_schanuel_tensor_price_price_d k p x y = mdist mm (x,y)) /\
        (!a. a IN tr_schanuel_cube_boundary iota r ==> A a IN mspace mm) /\
        tr_schanuel_cube_challenge_near k iota H v Ls eta_r r
          (tr_schanuel_tensor_price_price_pull k p A)
        ==> tr_schanuel_cube_net iota r v mm A`,
  ASM_SMT_TAC[tr_schanuel_cube_challenge_near; tr_schanuel_cube_net;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL]);;

(* ------------------------------------------------------------------------- *)
(* Stencils, fills and smoothed meshes.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_cube_stencil = new_definition
 `tr_schanuel_cube_stencil (g:(I->num)->X) (x:I->num) =
    \i. g (\j. x j + tr_schanuel_cube_step i 1 j)`;;

let tr_schanuel_cube_sum_elim = new_recursive_definition sum_RECURSION
 `(!a. tr_schanuel_cube_sum_elim (f:B->X) (g:C->X) (INL a) = f a) /\
  (!c. tr_schanuel_cube_sum_elim (f:B->X) (g:C->X) (INR c) = g c)`;;

let tr_schanuel_cube_fill = new_definition
 `tr_schanuel_cube_fill (A:(I->num)+(I option)->X) (g:(I->num)->X) =
    tr_schanuel_cube_sum_elim A g`;;

let TR_SCHANUEL_CUBE_TILE_FILL = prove
 (`!(k:A ring) (p:(X)layout#(idx->A)->real) (A:(I->num)+(I option)->X) g x TT.
        TT IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_pull k p (tr_schanuel_cube_fill A g)
              (tr_schanuel_cube_device_place (:(I->num)+(I option)) k
                 tr_schanuel_cube_place x TT) =
            tr_schanuel_tensor_price_price_pull k p
              (tr_schanuel_cube_stencil g x) TT`,
  ASM_SIMP_TAC[tr_schanuel_cube_device_place; TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP;
    tr_schanuel_cube_fill; tr_schanuel_cube_sum_elim; tr_schanuel_cube_stencil;
    tr_schanuel_cube_place]);;

let TR_SCHANUEL_CUBE_BOUNDARY_FILL = prove
 (`!(k:A ring) (p:(X)layout#(idx->A)->real) (A:(I->num)+(I option)->X) g.
        tr_schanuel_tensor_price_price_pull k
          (tr_schanuel_tensor_price_price_pull k p (tr_schanuel_cube_fill A g))
          INL =
        tr_schanuel_tensor_price_price_pull k p A`,
  REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL_COMP; tr_schanuel_cube_fill;
    tr_schanuel_cube_sum_elim; ETA_AX]);;

let TR_SCHANUEL_CUBE_SMOOTH_SUM = prove
 (`!(k:A ring) (iota:I->bool) (mm:X metric) (p:(X)layout#(idx->A)->real)
    l m n f g TT.
        tr_schanuel_cube_geodesic_geometry k (:X) (:X+I) /\
        tr_schanuel_cat_space mm /\ tr_schanuel_tensor_price_is_price k p /\
        (!x y. x IN mspace mm /\ y IN mspace mm
               ==> tr_schanuel_tensor_price_price_d k p x y = mdist mm (x,y)) /\
        (!x. f x IN mspace mm) /\ FINITE iota /\
        tr_schanuel_cube_smooth iota mm l f g /\ m + l <= n /\
        TT IN tr_schanuel_tensor_price_obj k
        ==> sum (tr_schanuel_cube_grid iota m)
                (\x. tr_schanuel_tensor_price_price_pull k p
                       (tr_schanuel_cube_stencil g x) TT) <=
            sum (tr_schanuel_cube_grid iota n)
                (\x. tr_schanuel_tensor_price_price_pull k p
                       (tr_schanuel_cube_stencil f x) TT)`,
  (REPEAT STRIP_TAC THEN
   ABBREV_TAC `Sf = sum (tr_schanuel_cube_grid (iota:I->bool) n)
                      (\x. tr_schanuel_tensor_price_price_pull (k:A ring) (p:(X)layout#(idx->A)->real)
                             (tr_schanuel_cube_stencil (f:(I->num)->X) x) TT)` THEN
   FIRST_X_ASSUM(MP_TAC o SPEC
     `\g':(I->num)->X. (!x. g' x IN mspace (mm:X metric)) /\
        sum (tr_schanuel_cube_grid (iota:I->bool) m)
          (\x. tr_schanuel_tensor_price_price_pull (k:A ring) (p:(X)layout#(idx->A)->real)
                 (tr_schanuel_cube_stencil g' x) TT) <= Sf` o
     GEN_REWRITE_RULE I [tr_schanuel_cube_smooth]) THEN
   REWRITE_TAC[] THEN
   MATCH_MP_TAC(TAUT `p /\ q ==> (p /\ q ==> r /\ s) ==> s`) THEN CONJ_TAC) THENL
  [X_GEN_TAC `y:I->num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Sf" THEN
   SUBGOAL_THEN `!x. tr_schanuel_cube_stencil (\x. (f:(I->num)->X) (\j. x j + (y:I->num) j)) x =
                     tr_schanuel_cube_stencil f (\j. x j + y j)` (fun th -> REWRITE_TAC[th]) THENL
    [REWRITE_TAC[tr_schanuel_cube_stencil; FUN_EQ_THM] THEN ASM_SMT_TAC[FUN_EQ_THM];
     ALL_TAC] THEN
   MP_TAC(ISPECL [`\x:I->num. \j. x j + (y:I->num) j`;
                  `\z. tr_schanuel_tensor_price_price_pull (k:A ring) (p:(X)layout#(idx->A)->real)
                         (tr_schanuel_cube_stencil (f:(I->num)->X) z) TT`;
                  `tr_schanuel_cube_grid (iota:I->bool) m`] SUM_IMAGE) THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[FUN_EQ_THM];
     ALL_TAC] THEN
   REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
   ASM_SIMP_TAC[TR_SCHANUEL_CUBE_CARD_GRID] THEN CONJ_TAC THENL
    [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TR_SCHANUEL_CUBE_MEM_GRID] THEN
     ASM_SMT_TAC[TR_SCHANUEL_CUBE_MEM_BOX];
     ASM_SMT_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_PULL_NONNEG]];
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   REWRITE_TAC[tr_schanuel_cube_mid] THEN CONJ_TAC THENL
    [ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE];
     ALL_TAC] THEN
   TRANS_TAC REAL_LE_TRANS `sum (tr_schanuel_cube_grid (iota:I->bool) m) (\x. (&1 - &1 / &2) *
     tr_schanuel_tensor_price_price_pull (k:A ring) (p:(X)layout#(idx->A)->real)
     (tr_schanuel_cube_stencil (u:(I->num)->X) x) TT + &1 / &2 * tr_schanuel_tensor_price_price_pull
     k p (tr_schanuel_cube_stencil (v:(I->num)->X) x) TT)` THEN
   CONJ_TAC THENL
    [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[TR_SCHANUEL_CUBE_CARD_GRID] THEN
     X_GEN_TAC `x:I->num` THEN DISCH_TAC THEN
     ASM_SIMP_TAC[tr_schanuel_cube_stencil] THEN
     MATCH_MP_TAC TR_SCHANUEL_CUBE_GEODESIC_CHORD THEN
     ASM_REWRITE_TAC[] THEN
     CONV_TAC REAL_RAT_REDUCE_CONV;
     ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; TR_SCHANUEL_CUBE_CARD_GRID] THEN ASM_REAL_ARITH_TAC]]);;

let TR_SCHANUEL_CUBE_SMOOTH_EXPENSE = prove
 (`!(k:A ring) (iota:I->bool) r b (mm:X metric) (p:(X)layout#(idx->A)->real)
    (A:(I->num)+(I option)->X) g.
        tr_schanuel_cube_geodesic_geometry k (:X)
          (:X+(((I->num)+(I option))+(I->num))) /\
        tr_schanuel_cat_space mm /\ tr_schanuel_tensor_price_is_price k p /\
        (!x y. x IN mspace mm /\ y IN mspace mm
               ==> tr_schanuel_tensor_price_price_d k p x y = mdist mm (x,y)) /\
        (!a. A a IN mspace mm) /\
        field k /\ FINITE iota /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_cube_smooth iota mm b
          (\x. A (tr_schanuel_cube_mark iota r b x)) g
        ==> tr_schanuel_tensor_price_price_pull k p (tr_schanuel_cube_fill A g)
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_cube_scaffold k iota r b)) <=
            &(tr_schanuel_cube_j iota r b) *
            tr_schanuel_cube_baseline k iota r
              (tr_schanuel_tensor_price_price_pull k p A)`,
  (REPEAT STRIP_TAC THEN
   ABBREV_TAC `Bt = &(tr_schanuel_cube_j (iota:I->bool) r b) *
                    tr_schanuel_cube_baseline (k:A ring) iota r
                      (tr_schanuel_tensor_price_price_pull k (p:(X)layout#(idx->A)->real)
                         (A:(I->num)+(I option)->X))` THEN
   FIRST_X_ASSUM(MP_TAC o SPEC
     `\g':(I->num)->X. (!x. g' x IN mspace (mm:X metric)) /\
        tr_schanuel_tensor_price_price_pull (k:A ring) (p:(X)layout#(idx->A)->real)
          (tr_schanuel_cube_fill (A:(I->num)+(I option)->X) g')
          (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_cube_scaffold k (iota:I->bool) r b)) <= Bt` o
     GEN_REWRITE_RULE I [tr_schanuel_cube_smooth]) THEN
   REWRITE_TAC[] THEN
   MATCH_MP_TAC(TAUT `p /\ q ==> (p /\ q ==> r /\ s) ==> s`) THEN CONJ_TAC) THENL
  [X_GEN_TAC `y:I->num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
   ABBREV_TAC `g' = \x. (A:(I->num)+(I option)->X) (tr_schanuel_cube_mark (iota:I->bool) r b (\j. x j + (y:I->num) j))` THEN
   EXPAND_TAC "Bt" THEN
   MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`; `A:(I->num)+(I option)->X`;
                  `g':(I->num)->X`] TR_SCHANUEL_CUBE_BOUNDARY_FILL) THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN
   MATCH_MP_TAC TR_SCHANUEL_CUBE_EXPENSE_LE THEN
   ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL] THEN
   X_GEN_TAC `c:I->num` THEN DISCH_TAC THEN
   REWRITE_TAC[TR_SCHANUEL_CUBE_BOUNDARY_FILL] THEN
   ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_PULL; TR_SCHANUEL_CUBE_SCAFFOLD_POSTS_FINITE;
                tr_schanuel_cube_corner; TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX] THEN
   MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO THEN
   ASM_SIMP_TAC[TR_SCHANUEL_CUBE_SCAFFOLD_POSTS_FINITE; TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX;
     SUBSET; FORALL_IN_IMAGE; tr_schanuel_cube_posts; FORALL_IN_UNION; tr_schanuel_cube_span;
     tr_schanuel_cube_sum_map; tr_schanuel_cube_fill; tr_schanuel_cube_sum_elim; IN_ELIM_THM] THEN
   CONJ_TAC THENL
    [ASM_SMT_TAC[IN_IMAGE; tr_schanuel_cube_corner];
     X_GEN_TAC `x:I->num` THEN STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
     EXPAND_TAC "g'" THEN REWRITE_TAC[tr_schanuel_cube_mark] THEN
     MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_CELL_ADD) THEN
     ASM_SMT_TAC[TR_SCHANUEL_CUBE_BATCH_TWO_LE; tr_schanuel_cube_pins]];
   (REPEAT GEN_TAC THEN STRIP_TAC THEN
   CONJ_TAC THENL
    [GEN_TAC THEN REWRITE_TAC[tr_schanuel_cube_mid] THEN
     ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE];
     ALL_TAC]) THEN
   (SUBGOAL_THEN `tr_schanuel_cube_fill (A:(I->num)+(I option)->X) (tr_schanuel_cube_mid (mm:X metric) u v) =
                 (\i. tr_schanuel_cat_chord mm (tr_schanuel_cube_fill A u i)
                        (tr_schanuel_cube_fill A v i) (&1 / &2))` SUBST1_TAC THENL
    [(REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; tr_schanuel_cube_fill; tr_schanuel_cube_sum_elim;
                 tr_schanuel_cube_mid]) THEN (ASM_SIMP_TAC[TR_SCHANUEL_CAT_CHORD_SAME; REAL_ARITH `&0 <= &1 / &2`; REAL_ARITH `&1 / &2 <= &1`]); ALL_TAC]) THEN
   (SUBGOAL_THEN `!w:(I->num)->X. (!x. w x IN mspace (mm:X metric))
                    ==> !i. tr_schanuel_cube_fill (A:(I->num)+(I option)->X) w i IN mspace mm`
   ASSUME_TAC THENL
    [ASM_SIMP_TAC[FORALL_SUM_THM; tr_schanuel_cube_fill; tr_schanuel_cube_sum_elim];
     ALL_TAC]) THEN
   (TRANS_TAC REAL_LE_TRANS `(&1 - &1 / &2) * tr_schanuel_tensor_price_price_pull (k:A ring)
      (p:(X)layout#(idx->A)->real) (tr_schanuel_cube_fill (A:(I->num)+(I option)->X) u)
      (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_cube_scaffold k (iota:I->bool) r b)) + &1 /
      &2 * tr_schanuel_tensor_price_price_pull k p (tr_schanuel_cube_fill A v)
      (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_cube_scaffold k iota r b))` THEN
   CONJ_TAC) THENL
   [(MATCH_MP_TAC TR_SCHANUEL_CUBE_GEODESIC_CHORD) THEN
   ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_cube_scaffold;
     TR_SCHANUEL_TENSOR_PRICE_RAW_PI_RAW; TR_SCHANUEL_CUBE_SCAFFOLD_SLOTS_SUM];
    ASM_REAL_ARITH_TAC]]);;
