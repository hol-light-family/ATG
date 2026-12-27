(* ========================================================================= *)
(* Robust label pricing. The triangular grid protocol of                     *)
(* Tensor/tr_tensor_robust_grid.ml is laid out in the plane: R by R scaled   *)
(* copies of a triangle label (the input), R copies of a network of four     *)
(* long wires (the output, one wire per path family) and auxiliary down      *)
(* triangles and path signals; pricing its constraints (local matching,      *)
(* down triangles, connectors to the far wire endpoints) gives a route       *)
(* (TR_TENSOR_ROBUST_LABEL_EXTRACT); with the endpoints far out              *)
(* (TR_TENSOR_ROBUST_LABEL_EXTEND_FAR) the connectors save twice the         *)
(* triangle cost and the auxiliaries cost it once, so every label has a      *)
(* grid (TR_TENSOR_ROBUST_LABEL_HAS_GRID), hence amplifiers                  *)
(* (TR_TENSOR_HAS_AMPLIFIERS), and the robust label price follows from the   *)
(* block obstruction (the theorem RH_PRICE_HEIGHT_TENSOR_ROBUST of           *)
(* Tensor/rh_price_tensor_height.ml, proved there behind the theorem that    *)
(* states the block obstruction; this file ends with                         *)
(* TR_TENSOR_HAS_AMPLIFIERS).                                                *)
(*                                                                           *)
(*   tr_tensor_robust_label_dir t s, _corner t l, _site t R ofs p,           *)
(*   _down_site t R ofs d l, _track t R ofs p i, _bound t C                  *)
(*                   the lattice geometry: directions of the sides,          *)
(*                   corners, sites of the grid points, of the down          *)
(*                   triangles and of the path points, a bound               *)
(*   tr_tensor_robust_label_wires t f                                        *)
(*                     the network of the four long wires                    *)
(*   tr_tensor_robust_label_in_layout t R ofs, _out_layout t R f,            *)
(*   _down_layout t R ofs d, _aux_layout t R ofs, _protocol t R ofs f        *)
(*                     the layouts of the input, the output, a down          *)
(*                     triangle and the auxiliaries; the protocol layout     *)
(*   tr_tensor_robust_label_connector t R ofs f p, _aux_cost t R,            *)
(*   _total_cost t R ofs f, _run t R p, _length f g                          *)
(*                   the length of the connectors of a path, the cost of     *)
(*                   the auxiliaries, the total cost; the run of a path,     *)
(*                   the length of a wire                                    *)
(*   tr_tensor_robust_final_tag_code, _tags, _tag_of, _tri, _input,          *)
(*   _output, _aux     codes of the tags, decoding of the points of the      *)
(*                     protocol format                                       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_robust_labels.ml,               *)
(* Tensor/tr_tensor_robust_grid.ml and Tensor/tr_tensor_robust_routes.ml).   *)
(* - A label t:tr_tensor_robust_label (Tensor/tr_tensor_robust_labels.ml)    *)
(*   has the abelian group tr_tensor_robust_label_group t on a finite        *)
(*   carrier of idx codes and the points tr_tensor_robust_label_x t, _y t,   *)
(*   _z t; its validity is the hypothesis tr_tensor_robust_label_valid t     *)
(*   where the layouts need it. The grid of Tensor/tr_tensor_robust_grid.ml  *)
(*   is used at this group (its type A is idx). The offset variable is ofs   *)
(*   (o is a HOL constant).                                                  *)
(* - The edges of the wires tr_tensor_robust_label_wires t f are the codes   *)
(*   Ixn 0 to Ixn 3 of the four tags (tr_tensor_robust_final_tag_code, the   *)
(*   set tr_tensor_robust_final_tags), decoded by                            *)
(*   tr_tensor_robust_final_tag_of.                                          *)
(* - The points q of the format of the protocol layout are codes             *)
(*   ixpair (ixpair xin zout) aux. Their input, output and auxiliary parts   *)
(*   are tr_tensor_robust_final_input R (ixfst (ixfst q)) (a function on     *)
(*   cells with values A#A#A), tr_tensor_robust_final_output R               *)
(*   (ixsnd (ixfst q)) (a function num -> tr_tensor_robust_grid_tag -> A#A)  *)
(*   and tr_tensor_robust_final_aux R (ixsnd q) (the pair of the down        *)
(*   triangles and the path signals), in the forms of                        *)
(*   Tensor/tr_tensor_robust_grid.ml. Triples are the codes of the label     *)
(*   index, decoded by tr_tensor_robust_final_tri. The signals of a path p   *)
(*   are indexed by the numbers i <= tr_tensor_robust_grid_line_len R p.     *)
(* - The down triangles, the paths and the cells are the sets                *)
(*   tr_tensor_robust_grid_down_set R, tr_tensor_robust_grid_line R,         *)
(*   tr_tensor_robust_cell R; the side, the length and the points of a       *)
(*   path p are tr_tensor_robust_grid_line_side p, _line_len R p,            *)
(*   _line_coord R p. Membership in these sets is a hypothesis.              *)
(* - Paying and extraction are tr_tensor_robust_pays (on the format of the   *)
(*   protocol) and tr_tensor_robust_label_extract; that R is not zero is     *)
(*   0 < R; for all large R is ?N. !R. N <= R ==> ... .                      *)
(* - TR_TENSOR_ROBUST_BOOK_AMPLIFIES and TR_TENSOR_HAS_AMPLIFIERS are        *)
(*   stated with tr_tensor_robust_amplifies of                               *)
(*   Tensor/tr_tensor_robust_amplifier_spec.ml. No proposition names the     *)
(*   existence of amplifiers: it is the statement of                         *)
(*   TR_TENSOR_HAS_AMPLIFIERS, which is used in                              *)
(*   Tensor/rh_price_tensor_height.ml (by TR_TENSOR_ROBUST_ROBUST_PRICE,     *)
(*   from which RH_PRICE_HEIGHT_TENSOR_ROBUST is proved there).              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 79 of the 80 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_price_width.ml";;
needs "Tensor/tr_tensor_robust_target_price.ml";;
needs "Tensor/tr_tensor_robust_grid.ml";;
needs "Tensor/tr_tensor_robust_amplify_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lattice geometry.                                                         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_LABEL_PERIM = prove
 (`!t:tr_tensor_robust_label.
        tr_tensor_perim3 dist (tr_tensor_robust_label_x t)
          (tr_tensor_robust_label_y t) (tr_tensor_robust_label_z t) =
        (norm(tr_tensor_robust_label_u t) + norm(tr_tensor_robust_label_v t) +
         norm(tr_tensor_robust_label_u t + tr_tensor_robust_label_v t)) / &2`,
  GEN_TAC THEN
  REWRITE_TAC[tr_tensor_perim3; tr_tensor_robust_label_u; tr_tensor_robust_label_v; dist;
              VECTOR_ARITH `(y - x) + (z - y):real^N = z - x`] THEN
  ASM_SMT_TAC[NORM_SUB]);;

let TR_TENSOR_ROBUST_LABEL_COST_NN = prove
 (`!t:tr_tensor_robust_label. &0 <= tr_tensor_robust_label_cost t`,
  SMT_TAC[tr_tensor_robust_label_cost; TR_TENSOR_ROBUST_LABEL_PERIM; REAL_LE_MUL;
          TR_TENSOR_BITS_NONNEG; NORM_POS_LE]);;

let tr_tensor_robust_label_dir = define
 `(!t. tr_tensor_robust_label_dir t tr_tensor_robust_grid_side_h =
       tr_tensor_robust_label_u t) /\
  (!t. tr_tensor_robust_label_dir t tr_tensor_robust_grid_side_v =
       tr_tensor_robust_label_v t) /\
  (!t. tr_tensor_robust_label_dir t tr_tensor_robust_grid_side_d =
       tr_tensor_robust_label_u t + tr_tensor_robust_label_v t)`;;

let tr_tensor_robust_label_corner = define
 `(!t. tr_tensor_robust_label_corner t tr_tensor_robust_grid_leg_a =
       tr_tensor_robust_label_x t) /\
  (!t. tr_tensor_robust_label_corner t tr_tensor_robust_grid_leg_b =
       tr_tensor_robust_label_y t) /\
  (!t. tr_tensor_robust_label_corner t tr_tensor_robust_grid_leg_c =
       tr_tensor_robust_label_z t)`;;

let tr_tensor_robust_label_site = new_definition
 `tr_tensor_robust_label_site (t:tr_tensor_robust_label) R (ofs:real^2)
                              (p:num#num) =
    tr_tensor_robust_label_offset t R (FST p) (SND p) + ofs +
    inv(&R) % (tr_tensor_robust_label_x t - tr_tensor_robust_label_v t)`;;

let TR_TENSOR_ROBUST_LABEL_SITE_UP = prove
 (`!(t:tr_tensor_robust_label) R ofs c l.
        tr_tensor_robust_label_site t R ofs (tr_tensor_robust_grid_up c l) =
        tr_tensor_robust_label_place t R ofs c (tr_tensor_robust_label_corner t l)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`l:tr_tensor_robust_grid_leg`,`l:tr_tensor_robust_grid_leg`) THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_LEG_INDUCT THEN
  REWRITE_TAC[tr_tensor_robust_label_site; tr_tensor_robust_grid_up; tr_tensor_robust_label_place;
    tr_tensor_robust_label_offset; tr_tensor_robust_label_corner; GSYM REAL_OF_NUM_ADD;
    tr_tensor_robust_label_u; tr_tensor_robust_label_v] THEN
  REPEAT CONJ_TAC THEN VECTOR_ARITH_TAC);;

let tr_tensor_robust_label_down_site = new_definition
 `tr_tensor_robust_label_down_site (t:tr_tensor_robust_label) R (ofs:real^2)
                                   (d:num#num) l =
    tr_tensor_robust_label_site t R ofs (tr_tensor_robust_grid_down d l)`;;

let TR_TENSOR_ROBUST_FINAL_DOWN_DIFFS = prove
 (`!(t:tr_tensor_robust_label) R ofs d.
     tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_a -
     tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_b =
     --(inv(&R) % tr_tensor_robust_label_v t) /\
     tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_b -
     tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_c =
     --(inv(&R) % tr_tensor_robust_label_u t) /\
     tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_c -
     tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_a =
     inv(&R) % (tr_tensor_robust_label_u t + tr_tensor_robust_label_v t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_robust_label_down_site; tr_tensor_robust_label_site;
    tr_tensor_robust_grid_down; tr_tensor_robust_label_offset; GSYM REAL_OF_NUM_ADD] THEN
  REPEAT CONJ_TAC THEN VECTOR_ARITH_TAC);;

let TR_TENSOR_ROBUST_LABEL_PERIM_DOWN = prove
 (`!(t:tr_tensor_robust_label) R ofs d.
        tr_tensor_perim3 dist
          (tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_a)
          (tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_b)
          (tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_c) =
        inv(&R) *
        tr_tensor_perim3 dist (tr_tensor_robust_label_x t)
          (tr_tensor_robust_label_y t) (tr_tensor_robust_label_z t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_ROBUST_LABEL_PERIM; tr_tensor_perim3; dist;
    TR_TENSOR_ROBUST_FINAL_DOWN_DIFFS; NORM_NEG; NORM_MUL; REAL_ABS_INV; REAL_ABS_NUM] THEN
  REAL_ARITH_TAC);;

let tr_tensor_robust_label_track = new_definition
 `tr_tensor_robust_label_track (t:tr_tensor_robust_label) R (ofs:real^2)
                               (p:num#tr_tensor_robust_grid_tag) i =
    tr_tensor_robust_label_site t R ofs
      (tr_tensor_robust_grid_shift (tr_tensor_robust_grid_line_coord R p i))`;;

let TR_TENSOR_ROBUST_LABEL_SITE_SHIFT = prove
 (`!(t:tr_tensor_robust_label) R ofs p.
        tr_tensor_robust_label_site t R ofs (tr_tensor_robust_grid_shift p) =
        tr_tensor_robust_label_offset t R (FST p) (SND p) + ofs +
        inv(&R) % tr_tensor_robust_label_x t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_robust_label_site; tr_tensor_robust_grid_shift;
    tr_tensor_robust_label_offset; GSYM REAL_OF_NUM_ADD] THEN VECTOR_ARITH_TAC);;

let TR_TENSOR_ROBUST_LABEL_DISPLACEMENT = prove
 (`!(t:tr_tensor_robust_label) R ofs p i.
        tr_tensor_robust_label_track t R ofs p i -
        tr_tensor_robust_label_track t R ofs p 0 =
        (inv(&R) * &i) %
        tr_tensor_robust_label_dir t (tr_tensor_robust_grid_line_side p)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  X_GEN_TAC `k:num` THEN MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_TAG_INDUCT THEN
  REWRITE_TAC[tr_tensor_robust_label_track; TR_TENSOR_ROBUST_LABEL_SITE_SHIFT;
    tr_tensor_robust_grid_line_coord; tr_tensor_robust_grid_line_side;
    tr_tensor_robust_grid_tag_side; tr_tensor_robust_label_dir; tr_tensor_robust_label_offset;
    GSYM REAL_OF_NUM_ADD] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN VECTOR_ARITH_TAC);;

let tr_tensor_robust_label_bound = new_definition
 `tr_tensor_robust_label_bound (t:tr_tensor_robust_label) (C:real) =
    norm(tr_tensor_robust_label_u t) + norm(tr_tensor_robust_label_v t) + C +
    norm(tr_tensor_robust_label_x t)`;;

let TR_TENSOR_ROBUST_LABEL_TRACK_LE = prove
 (`!(t:tr_tensor_robust_label) R ofs C p i.
        norm ofs <= C /\ 0 < R /\ p IN tr_tensor_robust_grid_line R /\
        i <= tr_tensor_robust_grid_line_len R p
        ==> norm(tr_tensor_robust_label_track t R ofs p i) <=
            tr_tensor_robust_label_bound t C`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_robust_label_track; TR_TENSOR_ROBUST_LABEL_SITE_SHIFT;
              tr_tensor_robust_label_bound] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_ROBUST_LABEL_NORM_OFFSET_LE)) THEN
  SUBGOAL_THEN `norm(inv(&R) % tr_tensor_robust_label_x t) <= norm(tr_tensor_robust_label_x t)`
    MP_TAC THENL
   [ASM_SMT_TAC[NORM_MUL; REAL_ABS_INV; REAL_MUL_LID; REAL_LE_RMUL; NORM_POS_LE;
     REAL_INV_LE_1];
    ALL_TAC] THEN
  ASM_SMT_TAC[NORM_TRIANGLE; TR_TENSOR_ROBUST_GRID_LINE_BOUNDS]);;

(* ------------------------------------------------------------------------- *)
(* The protocol layout.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_final_tag_code = define
 `tr_tensor_robust_final_tag_code tr_tensor_robust_grid_tag_h = Ixn 0 /\
  tr_tensor_robust_final_tag_code tr_tensor_robust_grid_tag_v = Ixn 1 /\
  tr_tensor_robust_final_tag_code tr_tensor_robust_grid_tag_upper = Ixn 2 /\
  tr_tensor_robust_final_tag_code tr_tensor_robust_grid_tag_lower = Ixn 3`;;

let tr_tensor_robust_final_tags = new_definition
 `tr_tensor_robust_final_tags =
    IMAGE tr_tensor_robust_final_tag_code (:tr_tensor_robust_grid_tag)`;;

let tr_tensor_robust_final_tag_of = new_definition
 `tr_tensor_robust_final_tag_of (e:idx) =
    @g. tr_tensor_robust_final_tag_code g = e`;;

let tr_tensor_robust_label_wires = new_definition
 `tr_tensor_robust_label_wires (t:tr_tensor_robust_label)
                               (f:tr_tensor_robust_grid_side->real^2) =
    tr_tensor_wires_mk tr_tensor_robust_final_tags
      (\e. --(f (tr_tensor_robust_grid_tag_side (tr_tensor_robust_final_tag_of e))))
      (\e. f (tr_tensor_robust_grid_tag_side (tr_tensor_robust_final_tag_of e)))
      (\e. group_carrier (tr_tensor_robust_label_group t))`;;

let tr_tensor_robust_label_in_layout = new_definition
 `tr_tensor_robust_label_in_layout (t:tr_tensor_robust_label) R (ofs:real^2) =
    tr_tensor_layout_pi (tr_tensor_robust_cell R)
      (\c. tr_tensor_layout_map (tr_tensor_robust_label_layout t)
             (tr_tensor_robust_label_place t R ofs c))`;;

let tr_tensor_robust_label_out_layout = new_definition
 `tr_tensor_robust_label_out_layout (t:tr_tensor_robust_label) R
                                    (f:tr_tensor_robust_grid_side->real^2) =
    tr_tensor_layout_pi {k:num | k < R}
      (\k. tr_tensor_wires_layout (tr_tensor_robust_label_wires t f))`;;

let tr_tensor_robust_label_down_layout = new_definition
 `tr_tensor_robust_label_down_layout (t:tr_tensor_robust_label) R (ofs:real^2)
                                     (d:num#num) =
    tr_tensor_layout_triple
      (tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_a)
      (tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_b)
      (tr_tensor_robust_label_down_site t R ofs d tr_tensor_robust_grid_leg_c)
      (group_carrier (tr_tensor_robust_label_group t))`;;

let tr_tensor_robust_label_aux_layout = new_definition
 `tr_tensor_robust_label_aux_layout (t:tr_tensor_robust_label) R (ofs:real^2) =
    tr_tensor_layout_prod
      (tr_tensor_layout_pi (tr_tensor_robust_grid_down_set R)
         (\d. tr_tensor_robust_label_down_layout t R ofs d))
      (tr_tensor_layout_pi (tr_tensor_robust_grid_line R)
         (\p. tr_tensor_layout_pi {i:num | i <= tr_tensor_robust_grid_line_len R p}
                (\i. tr_tensor_layout_atom (tr_tensor_robust_label_track t R ofs p i)
                       (group_carrier (tr_tensor_robust_label_group t)))))`;;

let tr_tensor_robust_label_protocol = new_definition
 `tr_tensor_robust_label_protocol (t:tr_tensor_robust_label) R (ofs:real^2)
                                  (f:tr_tensor_robust_grid_side->real^2) =
    tr_tensor_layout_prod
      (tr_tensor_layout_prod (tr_tensor_robust_label_in_layout t R ofs)
                             (tr_tensor_robust_label_out_layout t R f))
      (tr_tensor_robust_label_aux_layout t R ofs)`;;

(* Decoding the points of the formats into the grid data.                    *)

let tr_tensor_robust_final_tri = new_definition
 `tr_tensor_robust_final_tri (q:idx) = (ixfst q,ixfst (ixsnd q),ixsnd (ixsnd q))`;;

let tr_tensor_robust_final_input = new_definition
 `tr_tensor_robust_final_input R (q:idx) =
    \c:num#num. tr_tensor_robust_final_tri (ixapp (tr_tensor_robust_cell R) q c)`;;

let tr_tensor_robust_final_output = new_definition
 `tr_tensor_robust_final_output R (q:idx) =
    \k (g:tr_tensor_robust_grid_tag).
      (ixfst (ixapp tr_tensor_robust_final_tags (ixapp {i:num | i < R} q k)
                (tr_tensor_robust_final_tag_code g)),
       ixsnd (ixapp tr_tensor_robust_final_tags (ixapp {i:num | i < R} q k)
                (tr_tensor_robust_final_tag_code g)))`;;

let tr_tensor_robust_final_aux = new_definition
 `tr_tensor_robust_final_aux R (q:idx) =
    ((\d:num#num. tr_tensor_robust_final_tri
                    (ixapp (tr_tensor_robust_grid_down_set R) (ixfst q) d)),
     (\(p:num#tr_tensor_robust_grid_tag) j.
         ixapp {i:num | i <= tr_tensor_robust_grid_line_len R p}
           (ixapp (tr_tensor_robust_grid_line R) (ixsnd q) p) j))`;;

let TR_TENSOR_ROBUST_LABEL_DIAG_SUPPORT = prove
 (`!(t:tr_tensor_robust_label) q.
        q IN tr_tensor_robust_label_index t
        ==> (~(tr_tensor_triple complex_ring q = Cx(&0)) <=>
             tr_tensor_robust_grid_diagonal (tr_tensor_robust_final_tri q))`,
  ASM_SMT_TAC[tr_tensor_robust_label_index; TR_BASIC_IN_IXPROD; TR_TENSOR_TRIPLE_APPLY;
    COMPLEX_RING_CLAUSES; tr_tensor_robust_final_tri; TR_BASIC_IXPAIR;
    tr_tensor_robust_grid_diagonal; CX_INJ]);;

let TR_TENSOR_ROBUST_LABEL_IN_GOOD = prove
 (`!(t:tr_tensor_robust_label) R x.
        x IN ixpi (tr_tensor_robust_cell R) (\c. tr_tensor_robust_label_index t)
        ==> ((!c. c IN tr_tensor_robust_cell R
                  ==> ~(tr_tensor_triple complex_ring
                          (ixapp (tr_tensor_robust_cell R) x c) = Cx(&0))) <=>
             tr_tensor_robust_grid_ideal R (tr_tensor_robust_final_input R x))`,
  SMT_TAC[tr_tensor_robust_grid_ideal; tr_tensor_robust_final_input;
          TR_TENSOR_ROBUST_LABEL_DIAG_SUPPORT; TR_BASIC_IXAPP_IN_IXPI;
          TR_TENSOR_ROBUST_LABELS_FINITE_CELL]);;

let TR_TENSOR_ROBUST_FINAL_TAGS = prove
 (`FINITE tr_tensor_robust_final_tags /\
   (!g. tr_tensor_robust_final_tag_code g IN tr_tensor_robust_final_tags) /\
   (!e. e IN tr_tensor_robust_final_tags
        <=> ?g. e = tr_tensor_robust_final_tag_code g) /\
   (!g. tr_tensor_robust_final_tag_of (tr_tensor_robust_final_tag_code g) = g)`,
  SUBGOAL_THEN `!g g'. tr_tensor_robust_final_tag_code g = tr_tensor_robust_final_tag_code g'
                       <=> g = g'` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_TAG_INDUCT THEN
    ASM_SMT_TAC[TR_TENSOR_ROBUST_GRID_TAG_INDUCT; tr_tensor_robust_final_tag_code];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_robust_final_tags; IN_IMAGE; FINITE_IMAGE;
              TR_TENSOR_ROBUST_GRID_TAG_FINITE; tr_tensor_robust_final_tag_of]);;

let TR_TENSOR_ROBUST_FINAL_WIRES = prove
 (`!(t:tr_tensor_robust_label) f.
     tr_tensor_robust_label_valid t
     ==> tr_tensor_wires_e (tr_tensor_robust_label_wires t f) = tr_tensor_robust_final_tags /\
         (!e. tr_tensor_wires_src (tr_tensor_robust_label_wires t f) e =
              --(f (tr_tensor_robust_grid_tag_side (tr_tensor_robust_final_tag_of e)))) /\
         (!e. tr_tensor_wires_dst (tr_tensor_robust_label_wires t f) e =
              f (tr_tensor_robust_grid_tag_side (tr_tensor_robust_final_tag_of e))) /\
         (!e. tr_tensor_wires_alphabet (tr_tensor_robust_label_wires t f) e =
              group_carrier (tr_tensor_robust_label_group t))`,
  SMT_TAC[tr_tensor_robust_label_valid; tr_tensor_robust_label_wires; TR_TENSOR_WIRES_MK;
          TR_TENSOR_ROBUST_FINAL_TAGS; GROUP_ID]);;

let TR_TENSOR_ROBUST_LABEL_OUT_GOOD = prove
 (`!(t:tr_tensor_robust_label) R f z.
        tr_tensor_robust_label_valid t /\
        z IN tr_tensor_layout_fmt (tr_tensor_robust_label_out_layout t R f)
        ==> ((!k. k IN {i:num | i < R}
                  ==> ~(tr_tensor_wires_tensor complex_ring
                          (tr_tensor_robust_label_wires t f)
                          (ixapp {i:num | i < R} z k) = Cx(&0))) <=>
             tr_tensor_robust_grid_paired R (tr_tensor_robust_final_output R z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_wires_tensor; TR_TENSOR_ROBUST_TPI_NE_ZERO;
               TR_TENSOR_ROBUST_FINAL_TAGS; TR_TENSOR_ROBUST_FINAL_WIRES] THEN
  ASM_SMT_TAC[TR_TENSOR_WIRE_APPLY; COMPLEX_RING_CLAUSES; tr_tensor_robust_grid_paired;
    tr_tensor_robust_final_output; CX_INJ]);;

let TR_TENSOR_ROBUST_FINAL_LINE_FINITE = prove
 (`!R. FINITE (tr_tensor_robust_grid_line R)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{i:num | i < R} CROSS (:tr_tensor_robust_grid_tag)` THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; TR_TENSOR_ROBUST_GRID_TAG_FINITE; SUBSET;
    tr_tensor_robust_grid_line; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; IN_UNIV]);;

let TR_TENSOR_ROBUST_FINAL_DOWN_SUBSET = prove
 (`!R. tr_tensor_robust_grid_down_set R SUBSET tr_tensor_robust_cell (R + 1)`,
  GEN_TAC THEN REWRITE_TAC[SUBSET; tr_tensor_robust_grid_down_set; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num#num` THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num#num` (X_CHOOSE_THEN `s:tr_tensor_robust_grid_side`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `c IN tr_tensor_robust_cell R` THEN
  SPEC_TAC(`s:tr_tensor_robust_grid_side`,`s:tr_tensor_robust_grid_side`) THEN
  SPEC_TAC(`c:num#num`,`c:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_cell; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_SIDE_INDUCT THEN
  REWRITE_TAC[tr_tensor_robust_grid_neighbor; IN_ELIM_PAIR_THM] THEN ARITH_TAC);;

let TR_TENSOR_ROBUST_FINAL_DOWN_FINITE = prove
 (`!R. FINITE (tr_tensor_robust_grid_down_set R)`,
  ASM_SMT_TAC[FINITE_SUBSET; TR_TENSOR_ROBUST_FINAL_DOWN_SUBSET;
    TR_TENSOR_ROBUST_LABELS_FINITE_CELL]);;

let TR_TENSOR_ROBUST_FINAL_PROTOCOL_REL = prove
 (`!(t:tr_tensor_robust_label) R ofs f s x y.
     tr_tensor_layout_rel (tr_tensor_robust_label_protocol t R ofs f) s x y
     ==> (!c. c IN tr_tensor_robust_cell R
              ==> tr_tensor_layout_rel
                    (tr_tensor_layout_map (tr_tensor_robust_label_layout t)
                       (tr_tensor_robust_label_place t R ofs c)) s
                    (ixapp (tr_tensor_robust_cell R) (ixfst (ixfst x)) c)
                    (ixapp (tr_tensor_robust_cell R) (ixfst (ixfst y)) c)) /\
         (!k. k < R
              ==> tr_tensor_layout_rel
                    (tr_tensor_wires_layout (tr_tensor_robust_label_wires t f)) s
                    (ixapp {i:num | i < R} (ixsnd (ixfst x)) k)
                    (ixapp {i:num | i < R} (ixsnd (ixfst y)) k)) /\
         (!d. d IN tr_tensor_robust_grid_down_set R
              ==> tr_tensor_layout_rel (tr_tensor_robust_label_down_layout t R ofs d) s
                    (ixapp (tr_tensor_robust_grid_down_set R) (ixfst (ixsnd x)) d)
                    (ixapp (tr_tensor_robust_grid_down_set R) (ixfst (ixsnd y)) d)) /\
         (!p j. p IN tr_tensor_robust_grid_line R /\ j <= tr_tensor_robust_grid_line_len R p
              ==> tr_tensor_layout_rel
                    (tr_tensor_layout_atom (tr_tensor_robust_label_track t R ofs p j)
                       (group_carrier (tr_tensor_robust_label_group t))) s
                    (ixapp {i:num | i <= tr_tensor_robust_grid_line_len R p}
                       (ixapp (tr_tensor_robust_grid_line R) (ixsnd (ixsnd x)) p) j)
                    (ixapp {i:num | i <= tr_tensor_robust_grid_line_len R p}
                       (ixapp (tr_tensor_robust_grid_line R) (ixsnd (ixsnd y)) p) j))`,
  ASM_SIMP_TAC[tr_tensor_robust_label_protocol; tr_tensor_robust_label_in_layout;
               tr_tensor_robust_label_out_layout; tr_tensor_robust_label_aux_layout;
               TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI;
               TR_TENSOR_ROBUST_LABELS_FINITE_CELL; TR_TENSOR_ROBUST_FINAL_LINE_FINITE;
               TR_TENSOR_ROBUST_FINAL_DOWN_FINITE; FINITE_NUMSEG_LT; FINITE_NUMSEG_LE;
               IN_ELIM_THM]);;

let TR_TENSOR_ROBUST_LABEL_AT_SIGNAL = prove
 (`!(t:tr_tensor_robust_label) R ofs f p j.
        tr_tensor_robust_label_valid t /\ p IN tr_tensor_robust_grid_line R /\
        j <= tr_tensor_robust_grid_line_len R p
        ==> tr_tensor_layout_at (tr_tensor_robust_label_protocol t R ofs f)
              (tr_tensor_robust_label_track t R ofs p j)
              (\q. SND (tr_tensor_robust_final_aux R (ixsnd q)) p j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_label_valid] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_layout_at] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_ROBUST_FINAL_PROTOCOL_REL) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM; tr_tensor_robust_final_aux]);;

let TR_TENSOR_ROBUST_FINAL_TRIPLE_REL = prove
 (`!(a:real^2) b c X s x y.
     FINITE X /\ tr_tensor_layout_rel (tr_tensor_layout_triple a b c X) s x y
     ==> (s = a ==> ixfst x = ixfst y) /\
         (s = b ==> ixfst (ixsnd x) = ixfst (ixsnd y)) /\
         (s = c ==> ixsnd (ixsnd x) = ixsnd (ixsnd y))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_layout_triple; tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM] THEN CONV_TAC TAUT);;

let TR_TENSOR_ROBUST_LABEL_AT_UP = prove
 (`!(t:tr_tensor_robust_label) R ofs f c l.
        tr_tensor_robust_label_valid t /\ c IN tr_tensor_robust_cell R
        ==> tr_tensor_layout_at (tr_tensor_robust_label_protocol t R ofs f)
              (tr_tensor_robust_label_site t R ofs (tr_tensor_robust_grid_up c l))
              (\q. tr_tensor_robust_grid_leg_read l
                     (tr_tensor_robust_final_input R (ixfst (ixfst q)) c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_label_valid] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_layout_at; TR_TENSOR_ROBUST_LABEL_SITE_UP] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `c:num#num` o CONJUNCT1 o
             MATCH_MP TR_TENSOR_ROBUST_FINAL_PROTOCOL_REL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN
  DISCH_THEN(MP_TAC o SPEC `tr_tensor_robust_label_corner t l` o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[tr_tensor_robust_label_layout] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_ROBUST_FINAL_TRIPLE_REL o
    CONJ (ASSUME `FINITE (group_carrier (tr_tensor_robust_label_group t))`)) THEN
  REWRITE_TAC[tr_tensor_robust_final_input; tr_tensor_robust_final_tri] THEN
  SPEC_TAC(`l:tr_tensor_robust_grid_leg`,`l:tr_tensor_robust_grid_leg`) THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_GRID_LEG_INDUCT; tr_tensor_robust_grid_leg_read;
    tr_tensor_robust_label_corner]);;

let TR_TENSOR_ROBUST_LABEL_AT_DOWN = prove
 (`!(t:tr_tensor_robust_label) R ofs f d l.
        tr_tensor_robust_label_valid t /\ d IN tr_tensor_robust_grid_down_set R
        ==> tr_tensor_layout_at (tr_tensor_robust_label_protocol t R ofs f)
              (tr_tensor_robust_label_site t R ofs (tr_tensor_robust_grid_down d l))
              (\q. tr_tensor_robust_grid_leg_read l
                     (FST (tr_tensor_robust_final_aux R (ixsnd q)) d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_label_valid] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_layout_at] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `d:num#num` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
             MATCH_MP TR_TENSOR_ROBUST_FINAL_PROTOCOL_REL) THEN
  ASM_REWRITE_TAC[tr_tensor_robust_label_down_layout] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_ROBUST_FINAL_TRIPLE_REL o
    CONJ (ASSUME `FINITE (group_carrier (tr_tensor_robust_label_group t))`)) THEN
  REWRITE_TAC[tr_tensor_robust_final_aux; tr_tensor_robust_final_tri] THEN
  SPEC_TAC(`l:tr_tensor_robust_grid_leg`,`l:tr_tensor_robust_grid_leg`) THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_GRID_LEG_INDUCT; tr_tensor_robust_grid_leg_read;
    tr_tensor_robust_label_down_site]);;

(* ------------------------------------------------------------------------- *)
(* Pricing the protocol.                                                     *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_FINAL_ENDPOINT_LE = prove
 (`!i b n. i < n ==> tr_tensor_robust_grid_line_endpoint i b <= n`,
  SMT_TAC[tr_tensor_robust_grid_line_endpoint]);;

let TR_TENSOR_ROBUST_LABEL_PAYS_MATCH = prove
 (`!(t:tr_tensor_robust_label) R ofs f p i b.
        tr_tensor_robust_label_valid t /\ p IN tr_tensor_robust_grid_line R /\
        i < tr_tensor_robust_grid_line_len R p
        ==> tr_tensor_robust_pays (tr_tensor_robust_label_protocol t R ofs f)
              (\q. tr_tensor_robust_grid_match (tr_tensor_robust_label_group t) R
                     (tr_tensor_robust_final_input R (ixfst (ixfst q)))
                     (tr_tensor_robust_final_aux R (ixsnd q)) p i b)
              (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_PAYS_SITE THEN
  EXISTS_TAC `tr_tensor_robust_label_track t R ofs p
                (tr_tensor_robust_grid_line_endpoint i b)` THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_LABEL_AT_SIGNAL; TR_TENSOR_ROBUST_FINAL_ENDPOINT_LE;
              tr_tensor_layout_at; tr_tensor_robust_label_track; TR_TENSOR_ROBUST_GRID_LINE_STEP;
              TR_TENSOR_ROBUST_LABEL_AT_UP; TR_TENSOR_ROBUST_GRID_LINE_CELL_IN;
              TR_TENSOR_ROBUST_LABEL_AT_DOWN; TR_TENSOR_ROBUST_GRID_NEIGHBOR_IN;
              TR_TENSOR_ROBUST_GRID_EDGE; tr_tensor_robust_grid_match]);;

let TR_TENSOR_ROBUST_LABEL_PAYS_DOWN = prove
 (`!(t:tr_tensor_robust_label) R ofs f d.
        tr_tensor_robust_label_valid t /\ d IN tr_tensor_robust_grid_down_set R
        ==> tr_tensor_robust_pays (tr_tensor_robust_label_protocol t R ofs f)
              (\q. tr_tensor_robust_grid_diagonal
                     (FST (tr_tensor_robust_final_aux R (ixsnd q)) d))
              (inv(&R) * tr_tensor_robust_label_cost t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `tr_tensor_robust_label_valid t`) THEN
  REWRITE_TAC[tr_tensor_robust_label_valid] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_robust_pays (tr_tensor_robust_label_down_layout t R ofs d)
      (\q. tr_tensor_robust_grid_diagonal (tr_tensor_robust_final_tri q))
      (inv(&R) * tr_tensor_robust_label_cost t)`
  MP_TAC THENL
   [REWRITE_TAC[tr_tensor_robust_pays; tr_tensor_robust_label_cost; REAL_MUL_ASSOC;
                GSYM TR_TENSOR_ROBUST_LABEL_PERIM_DOWN] THEN
    ASM_SMT_TAC[TR_TENSOR_TP_CONGR; tr_tensor_robust_label_down_layout; TR_TENSOR_TP_TRIPLE;
      TR_TENSOR_PSEUDOMETRIC_DIST; TR_TENSOR_ROBUST_LABELS_FMT_TRIPLE;
      TR_TENSOR_ROBUST_LABEL_DIAG_SUPPORT; tr_tensor_robust_label_index; TR_BASIC_IN_IXPROD;
      TR_TENSOR_TRIPLE_APPLY; COMPLEX_RING_CLAUSES; tr_tensor_robust_ind];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_TENSOR_ROBUST_PAYS_PULL)) THEN
  ASM_SIMP_TAC[tr_tensor_robust_final_aux; tr_tensor_layout_local;
               TR_TENSOR_ROBUST_FINAL_PROTOCOL_REL]);;

let tr_tensor_robust_label_connector = new_definition
 `tr_tensor_robust_label_connector (t:tr_tensor_robust_label) R (ofs:real^2)
     (f:tr_tensor_robust_grid_side->real^2) (p:num#tr_tensor_robust_grid_tag) =
    dist(--(f (tr_tensor_robust_grid_line_side p)),
         tr_tensor_robust_label_track t R ofs p 0) +
    dist(f (tr_tensor_robust_grid_line_side p),
         tr_tensor_robust_label_track t R ofs p
           (tr_tensor_robust_grid_line_len R p))`;;

let TR_TENSOR_ROBUST_FINAL_PROTOCOL_FMT = prove
 (`!(t:tr_tensor_robust_label) R ofs f.
     tr_tensor_robust_label_valid t
     ==> tr_tensor_layout_fmt (tr_tensor_robust_label_protocol t R ofs f) =
         ixprod
           (ixprod (ixpi (tr_tensor_robust_cell R) (\c. tr_tensor_robust_label_index t))
                   (ixpi {i:num | i < R}
                      (\k. ixpi tr_tensor_robust_final_tags
                             (\e. ixprod (group_carrier (tr_tensor_robust_label_group t))
                                         (group_carrier (tr_tensor_robust_label_group t))))))
           (ixprod (ixpi (tr_tensor_robust_grid_down_set R)
                         (\d. tr_tensor_robust_label_index t))
                   (ixpi (tr_tensor_robust_grid_line R)
                      (\p. ixpi {i:num | i <= tr_tensor_robust_grid_line_len R p}
                             (\i. group_carrier (tr_tensor_robust_label_group t)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_robust_label_valid]) THEN
  ASM_SIMP_TAC[tr_tensor_robust_label_protocol; tr_tensor_robust_label_in_layout;
    tr_tensor_robust_label_out_layout; tr_tensor_robust_label_aux_layout;
    tr_tensor_robust_label_down_layout; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI;
    TR_TENSOR_ROBUST_LABELS_FINITE_CELL; TR_TENSOR_ROBUST_FINAL_LINE_FINITE;
    TR_TENSOR_ROBUST_FINAL_DOWN_FINITE; FINITE_NUMSEG_LT; FINITE_NUMSEG_LE;
    TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_ROBUST_LABEL_LAYOUT_FMT; TR_TENSOR_WIRES_FMT_LAYOUT;
    TR_TENSOR_ROBUST_LABELS_FMT_TRIPLE; TR_TENSOR_LAYOUT_REL_ATOM; tr_tensor_wires_index;
    TR_TENSOR_ROBUST_FINAL_WIRES; tr_tensor_robust_label_index]);;

let TR_TENSOR_ROBUST_FINAL_WIRE_REL = prove
 (`!(a:real^2) b X s x y.
     FINITE X /\ tr_tensor_layout_rel (tr_tensor_layout_wire a b X) s x y
     ==> (s = a ==> ixfst x = ixfst y) /\ (s = b ==> ixsnd x = ixsnd y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_ATOM]);;

let TR_TENSOR_ROBUST_FINAL_AT_OUT = prove
 (`!(t:tr_tensor_robust_label) R ofs f p.
     tr_tensor_robust_label_valid t /\ p IN tr_tensor_robust_grid_line R
     ==> tr_tensor_layout_at (tr_tensor_robust_label_protocol t R ofs f)
           (--(f (tr_tensor_robust_grid_line_side p)))
           (\q. FST (tr_tensor_robust_final_output R (ixsnd (ixfst q)) (FST p) (SND p))) /\
         tr_tensor_layout_at (tr_tensor_robust_label_protocol t R ofs f)
           (f (tr_tensor_robust_grid_line_side p))
           (\q. SND (tr_tensor_robust_final_output R (ixsnd (ixfst q)) (FST p) (SND p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `tr_tensor_robust_label_valid t`) THEN
  REWRITE_TAC[tr_tensor_robust_label_valid] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST (p:num#tr_tensor_robust_grid_tag) < R` ASSUME_TAC THENL
   [UNDISCH_TAC `p IN tr_tensor_robust_grid_line R` THEN
    REWRITE_TAC[tr_tensor_robust_grid_line; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_layout_at; tr_tensor_robust_final_output] THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_FINAL_PROTOCOL_REL; tr_tensor_wires_layout;
              TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_ROBUST_FINAL_WIRES; TR_TENSOR_ROBUST_FINAL_TAGS;
              TR_TENSOR_ROBUST_FINAL_WIRE_REL; tr_tensor_robust_grid_line_side]);;

let TR_TENSOR_ROBUST_FINAL_IXPROD_MEM = prove
 (`!X Y a. a IN ixprod X Y ==> ixfst a IN X /\ ixsnd a IN Y`,
  SIMP_TAC[TR_BASIC_IXFST_IN; TR_BASIC_IXSND_IN]);;

let TR_TENSOR_ROBUST_FINAL_PROTOCOL_MEMS = prove
 (`!(t:tr_tensor_robust_label) R ofs f x.
     tr_tensor_robust_label_valid t /\
     x IN tr_tensor_layout_fmt (tr_tensor_robust_label_protocol t R ofs f)
     ==> ixfst (ixfst x) IN ixpi (tr_tensor_robust_cell R) (\c. tr_tensor_robust_label_index t) /\
         ixsnd (ixfst x) IN
           ixpi {i:num | i < R}
             (\k. ixpi tr_tensor_robust_final_tags
                    (\e. ixprod (group_carrier (tr_tensor_robust_label_group t))
                                (group_carrier (tr_tensor_robust_label_group t)))) /\
         ixfst (ixsnd x) IN ixpi (tr_tensor_robust_grid_down_set R)
                              (\d. tr_tensor_robust_label_index t) /\
         ixsnd (ixsnd x) IN
           ixpi (tr_tensor_robust_grid_line R)
             (\p. ixpi {i:num | i <= tr_tensor_robust_grid_line_len R p}
                    (\i. group_carrier (tr_tensor_robust_label_group t))) /\
         (!k g. k < R
                ==> FST (tr_tensor_robust_final_output R (ixsnd (ixfst x)) k g) IN
                    group_carrier (tr_tensor_robust_label_group t) /\
                    SND (tr_tensor_robust_final_output R (ixsnd (ixfst x)) k g) IN
                    group_carrier (tr_tensor_robust_label_group t)) /\
         (!p j. p IN tr_tensor_robust_grid_line R /\ j <= tr_tensor_robust_grid_line_len R p
                ==> SND (tr_tensor_robust_final_aux R (ixsnd x)) p j IN
                    group_carrier (tr_tensor_robust_label_group t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `x IN tr_tensor_layout_fmt (tr_tensor_robust_label_protocol t R ofs f)` THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_FINAL_PROTOCOL_FMT] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_robust_final_output; tr_tensor_robust_final_aux] THEN
  GEN_TR_IX_TAC[CONJUNCT1 TR_TENSOR_ROBUST_FINAL_TAGS;
                CONJUNCT1(CONJUNCT2 TR_TENSOR_ROBUST_FINAL_TAGS);
                TR_TENSOR_ROBUST_FINAL_LINE_FINITE; FINITE_NUMSEG_LE]);;

let TR_TENSOR_ROBUST_LABEL_PAYS_CONNECT = prove
 (`!(t:tr_tensor_robust_label) R ofs f p.
        tr_tensor_robust_label_valid t /\ p IN tr_tensor_robust_grid_line R
        ==> tr_tensor_robust_pays (tr_tensor_robust_label_protocol t R ofs f)
              (\q. FST (tr_tensor_robust_final_output R (ixsnd (ixfst q))
                          (FST p) (SND p)) =
                   SND (tr_tensor_robust_final_aux R (ixsnd q)) p 0 /\
                   SND (tr_tensor_robust_final_output R (ixsnd (ixfst q))
                          (FST p) (SND p)) =
                   SND (tr_tensor_robust_final_aux R (ixsnd q)) p
                     (tr_tensor_robust_grid_line_len R p))
              (tr_tensor_robust_label_connector t R ofs f p *
               tr_tensor_bits (group_carrier (tr_tensor_robust_label_group t)))`,
  ASM_SIMP_TAC[tr_tensor_robust_label_valid; tr_tensor_robust_grid_line; IN_ELIM_THM;
               TR_TENSOR_ROBUST_FINAL_AT_OUT; tr_tensor_robust_label_connector;
               REAL_ADD_RDISTRIB; TR_TENSOR_ROBUST_PAYS_BOTH; TR_TENSOR_ROBUST_PAYS_EQ;
               TR_TENSOR_ROBUST_LABEL_AT_SIGNAL; LE_0; LE_REFL;
               TR_TENSOR_ROBUST_FINAL_PROTOCOL_MEMS]);;

let tr_tensor_robust_label_aux_cost = new_definition
 `tr_tensor_robust_label_aux_cost (t:tr_tensor_robust_label) R =
    (&R + &1) pow 2 * (inv(&R) * tr_tensor_robust_label_cost t)`;;

let TR_TENSOR_ROBUST_LABEL_PAYS_ALL_DOWN = prove
 (`!(t:tr_tensor_robust_label) R ofs f.
        tr_tensor_robust_label_valid t
        ==> tr_tensor_robust_pays (tr_tensor_robust_label_protocol t R ofs f)
              (\q. !d. d IN tr_tensor_robust_grid_down_set R
                       ==> tr_tensor_robust_grid_diagonal
                             (FST (tr_tensor_robust_final_aux R (ixsnd q)) d))
              (tr_tensor_robust_label_aux_cost t R)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_PAYS_MONO THEN
  EXISTS_TAC `sum (tr_tensor_robust_grid_down_set R)
                (\d. inv(&R) * tr_tensor_robust_label_cost t)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_ROBUST_PAYS_ALL; TR_TENSOR_ROBUST_FINAL_DOWN_FINITE;
                 TR_TENSOR_ROBUST_LABEL_PAYS_DOWN];
    ALL_TAC] THEN
  SIMP_TAC[SUM_CONST; TR_TENSOR_ROBUST_FINAL_DOWN_FINITE; tr_tensor_robust_label_aux_cost] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_2; REAL_OF_NUM_MUL; REAL_OF_NUM_LE; CARD_SUBSET;
              TR_TENSOR_ROBUST_FINAL_DOWN_SUBSET; TR_TENSOR_ROBUST_LABELS_FINITE_CELL;
              REAL_LE_MUL; REAL_LE_INV_EQ; TR_TENSOR_ROBUST_LABEL_COST_NN]);;

let tr_tensor_robust_label_total_cost = new_definition
 `tr_tensor_robust_label_total_cost (t:tr_tensor_robust_label) R (ofs:real^2)
                                    (f:tr_tensor_robust_grid_side->real^2) =
    tr_tensor_robust_label_aux_cost t R +
    sum (tr_tensor_robust_grid_line R)
      (\p. tr_tensor_robust_label_connector t R ofs f p *
           tr_tensor_bits (group_carrier (tr_tensor_robust_label_group t)))`;;

let TR_TENSOR_ROBUST_LABEL_PAYS_PROTOCOL = prove
 (`!(t:tr_tensor_robust_label) R ofs f.
        tr_tensor_robust_label_valid t /\ 0 < R
        ==> tr_tensor_robust_pays (tr_tensor_robust_label_protocol t R ofs f)
              (\q. tr_tensor_robust_grid_valid (tr_tensor_robust_label_group t) R
                     (tr_tensor_robust_final_input R (ixfst (ixfst q)))
                     (tr_tensor_robust_final_output R (ixsnd (ixfst q)))
                     (tr_tensor_robust_final_aux R (ixsnd q)))
              (tr_tensor_robust_label_total_cost t R ofs f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_robust_label_total_cost] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_ADD_LID] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_PAYS_CONGR THEN
  EXISTS_TAC
   `\q. (FST (tr_tensor_robust_final_input R (ixfst (ixfst q)) tr_tensor_robust_grid_origin) =
         group_id (tr_tensor_robust_label_group t) /\
         (!p. p IN tr_tensor_robust_grid_line R
              ==> !i. i IN {i:num | i < tr_tensor_robust_grid_line_len R p}
                      ==> !b. b IN (:bool)
                              ==> tr_tensor_robust_grid_match (tr_tensor_robust_label_group t) R
                                    (tr_tensor_robust_final_input R (ixfst (ixfst q)))
                                    (tr_tensor_robust_final_aux R (ixsnd q)) p i b)) /\
        ((!d. d IN tr_tensor_robust_grid_down_set R
              ==> tr_tensor_robust_grid_diagonal
                    (FST (tr_tensor_robust_final_aux R (ixsnd q)) d)) /\
         (!p. p IN tr_tensor_robust_grid_line R
              ==> FST (tr_tensor_robust_final_output R (ixsnd (ixfst q)) (FST p) (SND p)) =
                  SND (tr_tensor_robust_final_aux R (ixsnd q)) p 0 /\
                  SND (tr_tensor_robust_final_output R (ixsnd (ixfst q)) (FST p) (SND p)) =
                  SND (tr_tensor_robust_final_aux R (ixsnd q)) p
                    (tr_tensor_robust_grid_line_len R p)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_ROBUST_PAYS_BOTH THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_ROBUST_PAYS_BOTH_ZERO THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_ROBUST_PAYS_SITE THEN
      EXISTS_TAC `tr_tensor_robust_label_site t R ofs
                    (tr_tensor_robust_grid_up tr_tensor_robust_grid_origin
                       tr_tensor_robust_grid_leg_a)` THEN
      ASM_SMT_TAC[TR_TENSOR_ROBUST_LABEL_AT_UP; TR_TENSOR_ROBUST_GRID_ORIGIN_IN;
                  tr_tensor_layout_at; tr_tensor_robust_grid_leg_read];
        MATCH_MP_TAC TR_TENSOR_ROBUST_PAYS_ALL_ZERO THEN
        REWRITE_TAC[TR_TENSOR_ROBUST_FINAL_LINE_FINITE] THEN
        ASM_SIMP_TAC[TR_TENSOR_ROBUST_PAYS_ALL_ZERO; FINITE_NUMSEG_LT; IN_ELIM_THM;
          FINITE_BOOL; TR_TENSOR_ROBUST_LABEL_PAYS_MATCH]];
      ASM_SIMP_TAC[TR_TENSOR_ROBUST_PAYS_BOTH; TR_TENSOR_ROBUST_LABEL_PAYS_ALL_DOWN;
        TR_TENSOR_ROBUST_PAYS_ALL; TR_TENSOR_ROBUST_FINAL_LINE_FINITE;
        TR_TENSOR_ROBUST_LABEL_PAYS_CONNECT]];
    X_GEN_TAC `q:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_robust_grid_valid; IN_ELIM_THM; IN_UNIV] THEN SMT_TAC[]]);;

let TR_TENSOR_ROBUST_FINAL_IXPROD_DIV = prove
 (`!(G:idx group) H p q.
     group_div (tr_tensor_robust_ixprod_group G H) p q =
     ixpair (group_div G (ixfst p) (ixfst q)) (group_div H (ixsnd p) (ixsnd q))`,
  REWRITE_TAC[group_div; TR_TENSOR_ROBUST_IXPROD_GROUP; TR_BASIC_IXPAIR]);;

let TR_TENSOR_ROBUST_FINAL_PROD_DIV = prove
 (`!(G:A group) (H:B group) x y x' y'.
     group_div (prod_group G H) (x,y) (x',y') = (group_div G x x',group_div H y y')`,
  REWRITE_TAC[group_div; PROD_GROUP]);;

let TR_TENSOR_ROBUST_FINAL_TRI_DIV = prove
 (`!(G:idx group) q q'.
     tr_tensor_robust_final_tri
       (group_div (tr_tensor_robust_ixprod_group G (tr_tensor_robust_ixprod_group G G)) q q') =
     group_div (tr_tensor_robust_grid_tri_group G)
       (tr_tensor_robust_final_tri q) (tr_tensor_robust_final_tri q')`,
  REWRITE_TAC[tr_tensor_robust_final_tri; TR_TENSOR_ROBUST_FINAL_IXPROD_DIV; TR_BASIC_IXPAIR;
              tr_tensor_robust_grid_tri_group; TR_TENSOR_ROBUST_FINAL_PROD_DIV]);;

let TR_TENSOR_ROBUST_FINAL_VALID_CONGR = prove
 (`!(G:A group) R x z a x' z' a'.
     0 < R /\
     (!c. c IN tr_tensor_robust_cell R ==> x c = x' c) /\
     (!k g. k < R ==> z k g = z' k g) /\
     (!d. d IN tr_tensor_robust_grid_down_set R ==> FST a d = FST a' d) /\
     (!p j. p IN tr_tensor_robust_grid_line R /\ j <= tr_tensor_robust_grid_line_len R p
            ==> SND a p j = SND a' p j)
     ==> (tr_tensor_robust_grid_valid G R x z a <=> tr_tensor_robust_grid_valid G R x' z' a')`,
  ASM_SIMP_TAC[tr_tensor_robust_grid_line; IN_ELIM_THM; tr_tensor_robust_grid_valid;
               tr_tensor_robust_grid_match; TR_TENSOR_ROBUST_GRID_ORIGIN_IN;
               TR_TENSOR_ROBUST_GRID_LINE_CELL_IN; TR_TENSOR_ROBUST_GRID_NEIGHBOR_IN;
               TR_TENSOR_ROBUST_FINAL_ENDPOINT_LE; LE_0; LE_REFL]);;

let TR_TENSOR_ROBUST_FINAL_LAYOUT_FMTS = prove
 (`!(t:tr_tensor_robust_label) R ofs f.
     tr_tensor_robust_label_valid t
     ==> tr_tensor_layout_fmt (tr_tensor_robust_label_in_layout t R ofs) =
         ixpi (tr_tensor_robust_cell R) (\c. tr_tensor_robust_label_index t) /\
         tr_tensor_layout_fmt (tr_tensor_robust_label_out_layout t R f) =
         ixpi {i:num | i < R}
           (\k. ixpi tr_tensor_robust_final_tags
                  (\e. ixprod (group_carrier (tr_tensor_robust_label_group t))
                              (group_carrier (tr_tensor_robust_label_group t)))) /\
         tr_tensor_layout_fmt (tr_tensor_robust_label_aux_layout t R ofs) =
         ixprod (ixpi (tr_tensor_robust_grid_down_set R) (\d. tr_tensor_robust_label_index t))
                (ixpi (tr_tensor_robust_grid_line R)
                   (\p. ixpi {i:num | i <= tr_tensor_robust_grid_line_len R p}
                          (\i. group_carrier (tr_tensor_robust_label_group t))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_robust_label_valid]) THEN
  ASM_SIMP_TAC[tr_tensor_robust_label_in_layout; tr_tensor_robust_label_out_layout;
    tr_tensor_robust_label_aux_layout; tr_tensor_robust_label_down_layout;
    TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_ROBUST_LABELS_FINITE_CELL;
    TR_TENSOR_ROBUST_FINAL_LINE_FINITE; TR_TENSOR_ROBUST_FINAL_DOWN_FINITE; FINITE_NUMSEG_LT;
    FINITE_NUMSEG_LE; TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_ROBUST_LABEL_LAYOUT_FMT;
    TR_TENSOR_WIRES_FMT_LAYOUT; TR_TENSOR_ROBUST_LABELS_FMT_TRIPLE; TR_TENSOR_LAYOUT_REL_ATOM;
    tr_tensor_wires_index; TR_TENSOR_ROBUST_FINAL_WIRES; tr_tensor_robust_label_index]);;

let TR_TENSOR_ROBUST_FINAL_GROUP_CARRIERS = prove
 (`!(t:tr_tensor_robust_label) R.
     group_carrier (tr_tensor_robust_ixpi_group (tr_tensor_robust_cell R)
                     (\c. tr_tensor_robust_label_index_group t)) =
     ixpi (tr_tensor_robust_cell R) (\c. tr_tensor_robust_label_index t) /\
     group_carrier (tr_tensor_robust_ixpi_group {i:num | i < R}
                     (\k. tr_tensor_robust_ixpi_group tr_tensor_robust_final_tags
                            (\e. tr_tensor_robust_ixprod_group (tr_tensor_robust_label_group t)
                                                               (tr_tensor_robust_label_group t)))) =
     ixpi {i:num | i < R}
       (\k. ixpi tr_tensor_robust_final_tags
              (\e. ixprod (group_carrier (tr_tensor_robust_label_group t))
                          (group_carrier (tr_tensor_robust_label_group t)))) /\
     group_carrier (tr_tensor_robust_ixprod_group
                     (tr_tensor_robust_ixpi_group (tr_tensor_robust_grid_down_set R)
                        (\d. tr_tensor_robust_label_index_group t))
                     (tr_tensor_robust_ixpi_group (tr_tensor_robust_grid_line R)
                        (\p. tr_tensor_robust_ixpi_group
                               {i:num | i <= tr_tensor_robust_grid_line_len R p}
                               (\i. tr_tensor_robust_label_group t)))) =
     ixprod (ixpi (tr_tensor_robust_grid_down_set R) (\d. tr_tensor_robust_label_index t))
            (ixpi (tr_tensor_robust_grid_line R)
               (\p. ixpi {i:num | i <= tr_tensor_robust_grid_line_len R p}
                      (\i. group_carrier (tr_tensor_robust_label_group t))))`,
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_IXPI_GROUP; TR_TENSOR_ROBUST_IXPROD_GROUP;
               TR_TENSOR_ROBUST_LABELS_FINITE_CELL; TR_TENSOR_ROBUST_FINAL_LINE_FINITE;
               TR_TENSOR_ROBUST_FINAL_DOWN_FINITE; FINITE_NUMSEG_LT; FINITE_NUMSEG_LE;
               TR_TENSOR_ROBUST_FINAL_TAGS; tr_tensor_robust_label_index_group;
               tr_tensor_robust_label_index]);;

let TR_TENSOR_ROBUST_FINAL_INPUT_DIV = prove
 (`!(t:tr_tensor_robust_label) R x y c.
     c IN tr_tensor_robust_cell R
     ==> tr_tensor_robust_final_input R
           (group_div (tr_tensor_robust_ixpi_group (tr_tensor_robust_cell R)
                         (\c. tr_tensor_robust_label_index_group t)) x y) c =
         group_div (tr_tensor_robust_grid_tri_group (tr_tensor_robust_label_group t))
           (tr_tensor_robust_final_input R x c) (tr_tensor_robust_final_input R y c)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_robust_final_input;
    TR_TENSOR_ROBUST_LABELS_IXAPP_DIV; TR_TENSOR_ROBUST_LABELS_FINITE_CELL;
    tr_tensor_robust_label_index_group; TR_TENSOR_ROBUST_FINAL_TRI_DIV]);;

let TR_TENSOR_ROBUST_FINAL_OUTPUT_DIV = prove
 (`!(t:tr_tensor_robust_label) R z w k g.
     k < R
     ==> tr_tensor_robust_final_output R
           (group_div (tr_tensor_robust_ixpi_group {i:num | i < R}
                         (\k. tr_tensor_robust_ixpi_group tr_tensor_robust_final_tags
                                (\e. tr_tensor_robust_ixprod_group (tr_tensor_robust_label_group t)
                                       (tr_tensor_robust_label_group t)))) z w) k g =
         group_div (prod_group (tr_tensor_robust_label_group t) (tr_tensor_robust_label_group t))
           (tr_tensor_robust_final_output R z k g) (tr_tensor_robust_final_output R w k g)`,
  ASM_SIMP_TAC[tr_tensor_robust_final_output; TR_TENSOR_ROBUST_LABELS_IXAPP_DIV; FINITE_NUMSEG_LT;
    IN_ELIM_THM; TR_TENSOR_ROBUST_FINAL_TAGS; TR_TENSOR_ROBUST_FINAL_IXPROD_DIV; TR_BASIC_IXPAIR;
    TR_TENSOR_ROBUST_FINAL_PROD_DIV]);;

let TR_TENSOR_ROBUST_FINAL_AUX_DIV = prove
 (`!(t:tr_tensor_robust_label) R a b.
     (!d. d IN tr_tensor_robust_grid_down_set R
          ==> FST (tr_tensor_robust_final_aux R
                    (group_div (tr_tensor_robust_ixprod_group
                       (tr_tensor_robust_ixpi_group (tr_tensor_robust_grid_down_set R)
                          (\d. tr_tensor_robust_label_index_group t))
                       (tr_tensor_robust_ixpi_group (tr_tensor_robust_grid_line R)
                          (\p. tr_tensor_robust_ixpi_group
                                 {i:num | i <= tr_tensor_robust_grid_line_len R p}
                                 (\i. tr_tensor_robust_label_group t)))) a b)) d =
              group_div (tr_tensor_robust_grid_tri_group (tr_tensor_robust_label_group t))
                (FST (tr_tensor_robust_final_aux R a) d) (FST (tr_tensor_robust_final_aux R b) d)) /\
     (!p j. p IN tr_tensor_robust_grid_line R /\ j <= tr_tensor_robust_grid_line_len R p
          ==> SND (tr_tensor_robust_final_aux R
                    (group_div (tr_tensor_robust_ixprod_group
                       (tr_tensor_robust_ixpi_group (tr_tensor_robust_grid_down_set R)
                          (\d. tr_tensor_robust_label_index_group t))
                       (tr_tensor_robust_ixpi_group (tr_tensor_robust_grid_line R)
                          (\p. tr_tensor_robust_ixpi_group
                                 {i:num | i <= tr_tensor_robust_grid_line_len R p}
                                 (\i. tr_tensor_robust_label_group t)))) a b)) p j =
              group_div (tr_tensor_robust_label_group t)
                (SND (tr_tensor_robust_final_aux R a) p j) (SND (tr_tensor_robust_final_aux R b) p j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_final_aux; TR_TENSOR_ROBUST_FINAL_IXPROD_DIV;
                                  TR_BASIC_IXPAIR] THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_LABELS_IXAPP_DIV; TR_TENSOR_ROBUST_FINAL_DOWN_FINITE;
               TR_TENSOR_ROBUST_FINAL_LINE_FINITE; FINITE_NUMSEG_LE; IN_ELIM_THM;
               tr_tensor_robust_label_index_group; TR_TENSOR_ROBUST_FINAL_TRI_DIV]);;

let TR_TENSOR_ROBUST_FINAL_TRI_IN = prove
 (`!(G:idx group) q.
     q IN ixprod (group_carrier G) (ixprod (group_carrier G) (group_carrier G))
     ==> tr_tensor_robust_final_tri q IN group_carrier (tr_tensor_robust_grid_tri_group G)`,
  SMT_TAC[TR_BASIC_IN_IXPROD; tr_tensor_robust_final_tri; TR_BASIC_IXPAIR;
          tr_tensor_robust_grid_tri_group; PROD_GROUP; IN_CROSS]);;

let TR_TENSOR_ROBUST_FINAL_TRI_ENC = prove
 (`!v:idx#idx#idx.
     tr_tensor_robust_final_tri (ixpair (FST v) (ixpair (FST (SND v)) (SND (SND v)))) = v`,
  REWRITE_TAC[tr_tensor_robust_final_tri; TR_BASIC_IXPAIR]);;

let TR_TENSOR_ROBUST_FINAL_ENC_IN = prove
 (`!(G:idx group) v.
     v IN group_carrier (tr_tensor_robust_grid_tri_group G)
     ==> ixpair (FST v) (ixpair (FST (SND v)) (SND (SND v))) IN
         ixprod (group_carrier G) (ixprod (group_carrier G) (group_carrier G))`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_grid_tri_group; PROD_GROUP; IN_CROSS;
              TR_BASIC_IXPAIR_IN_IXPROD]);;

let TR_TENSOR_ROBUST_LABEL_EXTRACT = prove
 (`!(t:tr_tensor_robust_label) R ofs f delta.
        tr_tensor_robust_label_valid t /\ 0 < R /\
        tr_tensor_robust_label_total_cost t R ofs f <=
        (tr_tensor_wires_cost dist (tr_tensor_robust_label_wires t f) -
         tr_tensor_robust_label_cost t + delta) * &R
        ==> tr_tensor_robust_label_extract t (tr_tensor_robust_label_wires t f)
              delta (tr_tensor_robust_cell R) (tr_tensor_robust_label_place t R ofs)
              {i:num | i < R}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `tr_tensor_robust_label_valid t`) THEN
  REWRITE_TAC[tr_tensor_robust_label_valid] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_robust_label_extract; CARD_NUMSEG_LT] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_CAN_ROUTE_MONO THEN
  EXISTS_TAC `tr_tensor_robust_label_total_cost t R ofs f` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM tr_tensor_robust_label_in_layout; GSYM tr_tensor_robust_label_out_layout] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_CAN_ROUTE_ADDITIVE THEN
  EXISTS_TAC `tr_tensor_robust_label_aux_layout t R ofs` THEN
  EXISTS_TAC `\q. tr_tensor_robust_grid_valid (tr_tensor_robust_label_group t) R (tr_tensor_robust_final_input R (ixfst (ixfst q))) (tr_tensor_robust_final_output R (ixsnd (ixfst q))) (tr_tensor_robust_final_aux R (ixsnd q))` THEN
  EXISTS_TAC `(tr_tensor_robust_ixpi_group (tr_tensor_robust_cell R) (\c. tr_tensor_robust_label_index_group t))` THEN EXISTS_TAC `(tr_tensor_robust_ixpi_group {i:num | i < R} (\k. tr_tensor_robust_ixpi_group tr_tensor_robust_final_tags (\e. tr_tensor_robust_ixprod_group (tr_tensor_robust_label_group t) (tr_tensor_robust_label_group t))))` THEN EXISTS_TAC `(tr_tensor_robust_ixprod_group (tr_tensor_robust_ixpi_group (tr_tensor_robust_grid_down_set R) (\d. tr_tensor_robust_label_index_group t)) (tr_tensor_robust_ixpi_group (tr_tensor_robust_grid_line R) (\p. tr_tensor_robust_ixpi_group {i:num | i <= tr_tensor_robust_grid_line_len R p} (\i. tr_tensor_robust_label_group t))))` THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_FINAL_GROUP_CARRIERS; TR_TENSOR_ROBUST_FINAL_LAYOUT_FMTS;
    GSYM tr_tensor_robust_label_protocol; TR_BASIC_IXPAIR;
    TR_TENSOR_ROBUST_LABEL_PAYS_PROTOCOL] THEN
  SUBGOAL_THEN
   `!x. x IN ixpi (tr_tensor_robust_cell R) (\c. tr_tensor_robust_label_index t) ==> !c. c IN tr_tensor_robust_cell R
        ==> tr_tensor_robust_final_input R x c IN
            group_carrier (tr_tensor_robust_grid_tri_group (tr_tensor_robust_label_group t))` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_robust_final_input; TR_TENSOR_ROBUST_FINAL_TRI_IN;
                TR_BASIC_IXAPP_IN_IXPI; TR_TENSOR_ROBUST_LABELS_FINITE_CELL;
                tr_tensor_robust_label_index];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ixprod (ixpi (tr_tensor_robust_grid_down_set R) (\d. tr_tensor_robust_label_index t)) (ixpi (tr_tensor_robust_grid_line R) (\p. ixpi {i:num | i <= tr_tensor_robust_grid_line_len R p} (\i. (group_carrier (tr_tensor_robust_label_group t))))) ==> !d. d IN tr_tensor_robust_grid_down_set R
        ==> FST (tr_tensor_robust_final_aux R a) d IN
            group_carrier (tr_tensor_robust_grid_tri_group (tr_tensor_robust_label_group t))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_robust_final_aux; TR_TENSOR_ROBUST_FINAL_TRI_IN;
                 TR_TENSOR_ROBUST_FINAL_IXPROD_MEM; TR_BASIC_IXAPP_IN_IXPI;
                 TR_TENSOR_ROBUST_FINAL_DOWN_FINITE; tr_tensor_robust_label_index];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* closure under division *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`tr_tensor_robust_label_group t`; `R:num`; `tr_tensor_robust_final_input R x`;
      `tr_tensor_robust_final_output R z`; `tr_tensor_robust_final_aux R a`;
      `tr_tensor_robust_final_input R y`; `tr_tensor_robust_final_output R w`;
      `tr_tensor_robust_final_aux R b`] TR_TENSOR_ROBUST_GRID_VALID_SUB) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC TR_TENSOR_ROBUST_FINAL_VALID_CONGR THEN
    ASM_SIMP_TAC[TR_TENSOR_ROBUST_FINAL_INPUT_DIV; TR_TENSOR_ROBUST_FINAL_OUTPUT_DIV;
                 TR_TENSOR_ROBUST_FINAL_AUX_DIV];
    (* soundness *)
    ASM_SMT_TAC[TR_TENSOR_ROBUST_LABEL_OUT_GOOD; TR_TENSOR_ROBUST_FINAL_LAYOUT_FMTS;
      TR_TENSOR_ROBUST_GRID_VALID_SOUND; TR_TENSOR_ROBUST_LABEL_IN_GOOD];
    (* completeness *)
    X_GEN_TAC `z:idx` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_ROBUST_LABEL_OUT_GOOD) THEN
    ASM_SIMP_TAC[TR_TENSOR_ROBUST_FINAL_LAYOUT_FMTS] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(tr_tensor_robust_label_group t)`; `R:num`; `tr_tensor_robust_final_output R z`]
      TR_TENSOR_ROBUST_GRID_VALID_COMPLETE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PROD_GROUP] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[tr_tensor_robust_final_output; IN_CROSS] THEN
      GEN_TR_IX_TAC[TR_TENSOR_ROBUST_FINAL_IXPROD_MEM; TR_TENSOR_ROBUST_FINAL_TAGS];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x':num#num->idx#idx#idx`
      (X_CHOOSE_THEN `a':(num#num->idx#idx#idx)#(num#tr_tensor_robust_grid_tag->num->idx)`
        STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC
     `xw = ixfun (tr_tensor_robust_cell R)
             (\c. ixpair (FST ((x':num#num->idx#idx#idx) c))
                         (ixpair (FST (SND (x' c))) (SND (SND (x' c)))))` THEN
    ABBREV_TAC
     `aw = ixpair
            (ixfun (tr_tensor_robust_grid_down_set R)
               (\d. ixpair
                     (FST (FST (a':(num#num->idx#idx#idx)#
                                   (num#tr_tensor_robust_grid_tag->num->idx)) d))
                     (ixpair (FST (SND (FST a' d))) (SND (SND (FST a' d))))))
            (ixfun (tr_tensor_robust_grid_line R)
               (\p. ixfun {i:num | i <= tr_tensor_robust_grid_line_len R p}
                      (\j. SND a' p j)))` THEN
    MAP_EVERY EXISTS_TAC [`xw:idx`; `aw:idx`] THEN
    SUBGOAL_THEN
     `xw IN ixpi (tr_tensor_robust_cell R) (\c. tr_tensor_robust_label_index t) /\
      (!c. c IN tr_tensor_robust_cell R
           ==> tr_tensor_robust_final_input R xw c = (x':num#num->idx#idx#idx) c) /\
      (!d. d IN tr_tensor_robust_grid_down_set R
           ==> FST (tr_tensor_robust_final_aux R aw) d =
               FST (a':(num#num->idx#idx#idx)#
                       (num#tr_tensor_robust_grid_tag->num->idx)) d) /\
      (!p j. p IN tr_tensor_robust_grid_line R /\ j <= tr_tensor_robust_grid_line_len R p
             ==> SND (tr_tensor_robust_final_aux R aw) p j = SND a' p j)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["xw"; "aw"] THEN
      SIMP_TAC[tr_tensor_robust_final_input; tr_tensor_robust_final_aux; TR_BASIC_IXPAIR;
        TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_IN_IXPI; TR_TENSOR_ROBUST_LABELS_FINITE_CELL;
        TR_TENSOR_ROBUST_FINAL_DOWN_FINITE; TR_TENSOR_ROBUST_FINAL_LINE_FINITE; FINITE_NUMSEG_LE;
        IN_ELIM_THM; TR_TENSOR_ROBUST_FINAL_TRI_ENC] THEN
      ASM_SMT_TAC[tr_tensor_robust_label_index; TR_TENSOR_ROBUST_FINAL_ENC_IN];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "aw" THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
        TR_TENSOR_ROBUST_FINAL_DOWN_FINITE; TR_TENSOR_ROBUST_FINAL_LINE_FINITE; FINITE_NUMSEG_LE;
        tr_tensor_robust_label_index; TR_TENSOR_ROBUST_FINAL_ENC_IN];
      ASM_SMT_TAC[TR_TENSOR_ROBUST_LABEL_IN_GOOD; tr_tensor_robust_grid_ideal];
      ASM_SMT_TAC[TR_TENSOR_ROBUST_FINAL_VALID_CONGR]];
    (* kernel *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `tr_tensor_robust_grid_valid (tr_tensor_robust_label_group t) R (tr_tensor_robust_final_input R x)
        (\k g. group_id (prod_group (tr_tensor_robust_label_group t) (tr_tensor_robust_label_group t))) (tr_tensor_robust_final_aux R a)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `tr_tensor_robust_grid_valid (tr_tensor_robust_label_group t) R (tr_tensor_robust_final_input R x)
          (tr_tensor_robust_final_output R (group_id (tr_tensor_robust_ixpi_group {i:num | i < R} (\k. tr_tensor_robust_ixpi_group tr_tensor_robust_final_tags (\e. tr_tensor_robust_ixprod_group (tr_tensor_robust_label_group t) (tr_tensor_robust_label_group t)))))) (tr_tensor_robust_final_aux R a)` THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
      MATCH_MP_TAC TR_TENSOR_ROBUST_FINAL_VALID_CONGR THEN
      ASM_SIMP_TAC[tr_tensor_robust_final_output; TR_TENSOR_ROBUST_IXPI_GROUP; FINITE_NUMSEG_LT;
        CONJUNCT1 TR_TENSOR_ROBUST_FINAL_TAGS] THEN
      GEN_TR_IX_EXT_TAC[TR_TENSOR_ROBUST_FINAL_TAGS; TR_TENSOR_ROBUST_IXPROD_GROUP; PROD_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(tr_tensor_robust_label_group t)`; `R:num`; `tr_tensor_robust_final_input R x`;
                   `tr_tensor_robust_final_aux R a`] TR_TENSOR_ROBUST_GRID_VALID_KER) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[TR_TENSOR_ROBUST_LABEL_IN_GOOD]; ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_robust_grid_tri_group; PROD_GROUP] THEN STRIP_TAC THEN
    SIMP_TAC[TR_TENSOR_ROBUST_IXPI_GROUP; TR_TENSOR_ROBUST_IXPROD_GROUP;
      TR_TENSOR_ROBUST_LABELS_FINITE_CELL; TR_TENSOR_ROBUST_FINAL_DOWN_FINITE;
      TR_TENSOR_ROBUST_FINAL_LINE_FINITE; FINITE_NUMSEG_LE; tr_tensor_robust_label_index_group] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_robust_final_input; tr_tensor_robust_final_aux;
                                tr_tensor_robust_final_tri; PAIR_EQ]) THEN
    CONJ_TAC THEN
    GEN_TR_IX_EXT_TAC[tr_tensor_robust_label_index; TR_TENSOR_ROBUST_LABELS_FINITE_CELL;
                      TR_TENSOR_ROBUST_FINAL_DOWN_FINITE; TR_TENSOR_ROBUST_FINAL_LINE_FINITE;
                      FINITE_NUMSEG_LE; SET_RULE `!n j:num. j IN {i | i <= n} ==> j <= n`];
    (* P at the identity *)
    ASM_SMT_TAC[TR_TENSOR_ROBUST_IXPI_GROUP; TR_TENSOR_ROBUST_LABELS_FINITE_CELL;
                TR_BASIC_IXAPP_IXFUN; tr_tensor_robust_label_index_group;
                TR_TENSOR_ROBUST_IXPROD_GROUP; TR_TENSOR_TRIPLE_APPLY; COMPLEX_RING_CLAUSES;
                CX_INJ];
    (* relation *)
    ASM_SMT_TAC[TR_TENSOR_ROBUST_LABELS_IXAPP_DIV; TR_TENSOR_ROBUST_LABELS_FINITE_CELL]]);;

(* ------------------------------------------------------------------------- *)
(* The wire length estimate.                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_LABEL_EXTEND_FAR = prove
 (`!(d:real^2) B e.
        &0 < e
        ==> ?p:real^2.
              !x y s. norm x <= B /\ norm y <= B /\ y - x = s % d
                      ==> dist(--p,x) + dist(p,y) <= dist(--p,p) - s * norm d + e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = B pow 2 / e + &1` THEN
  SUBGOAL_THEN `&0 < M /\ B pow 2 <= M * e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_POW_2; REAL_DIV_RMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `?p:real^2. norm p = M /\ p dot d = M * norm d` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `d:real^2 = vec 0` THENL
     [EXISTS_TAC `M % basis 1:real^2` THEN
      ASM_SMT_TAC[DOT_RZERO; NORM_0; NORM_MUL; NORM_BASIS; DIMINDEX_2];
      EXISTS_TAC `(M / norm d) % d:real^2` THEN
      SUBGOAL_THEN `&0 < norm(d:real^2)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[NORM_POS_LT]; ALL_TAC] THEN
      ASM_SIMP_TAC[NORM_MUL; DOT_LMUL; DOT_SQUARE_NORM; REAL_ABS_DIV; REAL_ABS_NORM] THEN
      SUBGOAL_THEN `abs M = M` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&0 < norm(d:real^2)` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  EXISTS_TAC `p:real^2` THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[dist; VECTOR_ARITH `--p - x:real^N = --(p + x)`;
              VECTOR_ARITH `--p - p:real^N = --(&2 % p)`; NORM_NEG; NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `M:real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `norm(p + x:real^2) pow 2 = M pow 2 + &2 * (p dot x) + norm x pow 2 /\
                norm(p - y:real^2) pow 2 = M pow 2 - &2 * (p dot y) + norm y pow 2 /\
                p dot y - p dot x = s * (M * norm(d:real^2))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_POW_2; DOT_RADD; DOT_RSUB; DOT_RMUL; DOT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(x:real^2) pow 2 <= B pow 2 /\ norm(y:real^2) pow 2 <= B pow 2`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  MP_TAC(SPEC `M - norm(p + x:real^2)` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `M - norm(p - y:real^2)` REAL_LE_POW_2) THEN
  ASM_REAL_ARITH_TAC);;

let TR_TENSOR_ROBUST_LABEL_SUM_TAG = prove
 (`!g:tr_tensor_robust_grid_tag->real.
        sum (:tr_tensor_robust_grid_tag) g =
        g tr_tensor_robust_grid_tag_h + g tr_tensor_robust_grid_tag_v +
        g tr_tensor_robust_grid_tag_upper + g tr_tensor_robust_grid_tag_lower`,
  GEN_TAC THEN SIMP_TAC[TR_TENSOR_ROBUST_GRID_TAG_UNIV; SUM_CLAUSES; FINITE_INSERT;
    FINITE_EMPTY] THEN
  ASM_SMT_TAC[]);;

let tr_tensor_robust_label_run = new_definition
 `tr_tensor_robust_label_run (t:tr_tensor_robust_label) R
                             (p:num#tr_tensor_robust_grid_tag) =
    (inv(&R) * &(tr_tensor_robust_grid_line_len R p)) *
    norm(tr_tensor_robust_label_dir t (tr_tensor_robust_grid_line_side p))`;;

let TR_TENSOR_ROBUST_LABEL_SUM_RUN = prove
 (`!(t:tr_tensor_robust_label) R k.
        k < R
        ==> sum (:tr_tensor_robust_grid_tag)
              (\g. tr_tensor_robust_label_run t R (k,g)) =
            &2 * tr_tensor_perim3 dist (tr_tensor_robust_label_x t)
                   (tr_tensor_robust_label_y t) (tr_tensor_robust_label_z t)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_LABEL_SUM_TAG; tr_tensor_robust_label_run;
    tr_tensor_robust_grid_line_len; tr_tensor_robust_grid_line_side; tr_tensor_robust_grid_tag_side;
    tr_tensor_robust_label_dir; TR_TENSOR_ROBUST_LABEL_PERIM; GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
  SUBGOAL_THEN `~(&R = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let tr_tensor_robust_label_length = new_definition
 `tr_tensor_robust_label_length (f:tr_tensor_robust_grid_side->real^2)
                                (g:tr_tensor_robust_grid_tag) =
    dist(--(f (tr_tensor_robust_grid_tag_side g)),
         f (tr_tensor_robust_grid_tag_side g))`;;

let TR_TENSOR_ROBUST_FINAL_LINE_EQ = prove
 (`!R. tr_tensor_robust_grid_line R =
       {k:num | k < R} CROSS (:tr_tensor_robust_grid_tag)`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; tr_tensor_robust_grid_line; IN_CROSS;
              IN_ELIM_THM; IN_UNIV]);;

let TR_TENSOR_ROBUST_FINAL_WIRES_COST = prove
 (`!(t:tr_tensor_robust_label) f.
     tr_tensor_robust_label_valid t
     ==> tr_tensor_wires_cost dist (tr_tensor_robust_label_wires t f) =
         sum (:tr_tensor_robust_grid_tag)
           (\g. tr_tensor_robust_label_length f g *
                tr_tensor_bits (group_carrier (tr_tensor_robust_label_group t)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_wires_cost; TR_TENSOR_ROBUST_FINAL_WIRES; tr_tensor_robust_final_tags] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) SUM_IMAGE o lhs o snd) THEN
  ANTS_TAC THENL
   [MP_TAC TR_TENSOR_ROBUST_FINAL_TAGS THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; CONJUNCT2(CONJUNCT2(CONJUNCT2 TR_TENSOR_ROBUST_FINAL_TAGS));
              tr_tensor_robust_label_length]);;

let TR_TENSOR_ROBUST_LABEL_CONNECTOR_BUDGET = prove
 (`!(t:tr_tensor_robust_label) R ofs f e.
        tr_tensor_robust_label_valid t /\
        (!p. p IN tr_tensor_robust_grid_line R
             ==> tr_tensor_robust_label_connector t R ofs f p <=
                 tr_tensor_robust_label_length f (SND p) -
                 tr_tensor_robust_label_run t R p + e)
        ==> sum (tr_tensor_robust_grid_line R)
              (\p. tr_tensor_robust_label_connector t R ofs f p *
                   tr_tensor_bits (group_carrier (tr_tensor_robust_label_group t)))
            <= (tr_tensor_wires_cost dist (tr_tensor_robust_label_wires t f) -
                &2 * tr_tensor_robust_label_cost t +
                &4 * e * tr_tensor_bits
                           (group_carrier (tr_tensor_robust_label_group t))) * &R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `bA = tr_tensor_bits (group_carrier (tr_tensor_robust_label_group t))` THEN
  REWRITE_TAC[TR_TENSOR_ROBUST_FINAL_LINE_EQ] THEN
  MP_TAC(ISPECL [`{k:num | k < R}`; `(:tr_tensor_robust_grid_tag)`;
    `\k g. tr_tensor_robust_label_connector t R ofs f (k,g) * bA`]
    TR_TENSOR_ROBUST_FINAL_SUM_CROSS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; TR_TENSOR_ROBUST_GRID_TAG_FINITE] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum {k:num | k < R} (\k. tr_tensor_wires_cost dist
    (tr_tensor_robust_label_wires t f) - &2 * tr_tensor_robust_label_cost t + &4 * e * bA)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_ROBUST_FINAL_WIRES_COST; tr_tensor_robust_label_cost] THEN
    TRANS_TAC REAL_LE_TRANS `sum (:tr_tensor_robust_grid_tag) (\g. (tr_tensor_robust_label_length f
      g - tr_tensor_robust_label_run t R (k,g) + e) * bA)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_LE; TR_TENSOR_ROBUST_GRID_TAG_FINITE; REAL_LE_RMUL;
                  TR_TENSOR_ROBUST_FINAL_LINE_EQ; IN_CROSS; TR_TENSOR_BITS_NONNEG];
      MP_TAC(SPEC_ALL TR_TENSOR_ROBUST_LABEL_SUM_RUN) THEN
      ASM_SIMP_TAC[TR_TENSOR_ROBUST_LABEL_SUM_TAG] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\z. z * bA`) THEN BETA_TAC THEN REAL_ARITH_TAC];
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Finishing.                                                                *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_LABEL_AUX_BUDGET = prove
 (`!(t:tr_tensor_robust_label) d.
        &0 < d
        ==> ?N. !R. N <= R
                    ==> tr_tensor_robust_label_aux_cost t R <=
                        (tr_tensor_robust_label_cost t + d) * &R`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `(&3 * tr_tensor_robust_label_cost t) / d` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  EXISTS_TAC `n + 1` THEN X_GEN_TAC `R:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_ROBUST_LABEL_COST_NN) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &R /\ &3 * tr_tensor_robust_label_cost t <= d * &R`
    STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_robust_label_aux_cost] THEN
  SUBGOAL_THEN `(&R + &1) pow 2 * (inv(&R) * tr_tensor_robust_label_cost t) =
                &R * tr_tensor_robust_label_cost t + &2 * tr_tensor_robust_label_cost t +
                inv(&R) * tr_tensor_robust_label_cost t` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(&R = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(&R) * tr_tensor_robust_label_cost t <= tr_tensor_robust_label_cost t`
    MP_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_INV_LE_1];
    ASM_REAL_ARITH_TAC]);;

let TR_TENSOR_ROBUST_LABEL_HAS_GRID = prove
 (`!t:tr_tensor_robust_label.
        tr_tensor_robust_label_valid t ==> tr_tensor_robust_label_has_grid t`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_robust_label_has_grid] THEN
  X_GEN_TAC `delta:real` THEN DISCH_TAC THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  ABBREV_TAC `bA = tr_tensor_bits (group_carrier (tr_tensor_robust_label_group t))` THEN
  ABBREV_TAC `ee = (delta / &2) / (&4 * bA + &1)` THEN
  SUBGOAL_THEN `&0 < ee /\ &4 * ee * bA <= delta / &2` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_DIV_RMUL; REAL_LT_DIV; TR_TENSOR_BITS_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?f:tr_tensor_robust_grid_side->real^2.
      !s x y s'. norm x <= tr_tensor_robust_label_bound t C /\
                 norm y <= tr_tensor_robust_label_bound t C /\
                 y - x = s' % tr_tensor_robust_label_dir t s
                 ==> dist(--(f s),x) + dist(f s,y) <=
                     dist(--(f s),f s) - s' * norm(tr_tensor_robust_label_dir t s) + ee`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[TR_TENSOR_ROBUST_LABEL_EXTEND_FAR];
    ALL_TAC] THEN
  EXISTS_TAC `tr_tensor_robust_label_wires t f` THEN
  MP_TAC(SPECL [`t:tr_tensor_robust_label`; `delta / &2`] TR_TENSOR_ROBUST_LABEL_AUX_BUDGET) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `N0:num`)] THEN
  EXISTS_TAC `N0 + 1` THEN X_GEN_TAC `R:num` THEN DISCH_TAC THEN
  X_GEN_TAC `ofs:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `0 < R` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_LABEL_EXTRACT THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tr_tensor_robust_label_total_cost] THEN
  MP_TAC(SPECL [`t:tr_tensor_robust_label`; `R:num`; `ofs:real^2`;
                `f:tr_tensor_robust_grid_side->real^2`; `ee:real`]
    TR_TENSOR_ROBUST_LABEL_CONNECTOR_BUDGET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_robust_label_connector; tr_tensor_robust_label_length;
                 tr_tensor_robust_label_run; tr_tensor_robust_grid_line_side;
                 TR_TENSOR_ROBUST_LABEL_TRACK_LE; LE_0; LE_REFL;
                 TR_TENSOR_ROBUST_LABEL_DISPLACEMENT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&R * (&4 * ee * bA) <= &R * (delta / &2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let TR_TENSOR_ROBUST_BOOK_AMPLIFIES = prove
 (`!b. tr_tensor_robust_book_valid b
       ==> tr_tensor_robust_amplifies (tr_tensor_robust_book_layout b)
             (tr_tensor_robust_book_tensor b) (tr_tensor_robust_book_similar b)
             (tr_tensor_robust_book_cost b)`,
  SMT_TAC[TR_TENSOR_ROBUST_BOOK_AMPLIFIES_OF_HAS_GRID; TR_TENSOR_ROBUST_LABEL_HAS_GRID]);;

let TR_TENSOR_HAS_AMPLIFIERS = prove
 (`!(L:(real^2)layout) Y w.
     tr_tensor_is_target L Y w
     ==> tr_tensor_robust_amplifies L Y
           (tr_tensor_robust_confusable (\x. ~(Y x = Cx(&0)))) w`,
  SMT_TAC[TR_TENSOR_ROBUST_BOOK_SUFFICIENT; TR_TENSOR_ROBUST_BOOK_AMPLIFIES]);;
