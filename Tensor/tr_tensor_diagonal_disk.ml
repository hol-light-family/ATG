(* ------------------------------------------------------------------------- *)
(* Disk identity and genus control in port maps: flows assign plane vectors  *)
(* to darts, summing to zero at each vertex and cancelling across internal   *)
(* edges; a map is a disk (for a boundary list of stubs) when the total      *)
(* signed area of the vertex polygons equals the area of the boundary        *)
(* polygon. Open lifts, limited genus, panels (connected disks with numbered *)
(* terminals) and their roots.                                               *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - The plane is real^2: flows are real valued, and the disk and lift       *)
(*   conditions quantify over real flows. All uses are algebraic (any field  *)
(*   works).                                                                 *)
(* - Lists of plane vectors are HOL lists; the vector sum of a list is       *)
(*   tr_tensor_diagonal_map_list_sum, and the list of the first n values of  *)
(*   f is list_of_seq f n.                                                   *)
(* - The total area takes the vertex set:                                    *)
(*   tr_tensor_diagonal_map_total_area V u is the sum over V.                *)
(* - Flows are defined with values in real^N (tr_tensor_diagonal_map_flow,   *)
(*   which covers the plane) and with real values                            *)
(*   (tr_tensor_diagonal_map_scalar_flow).                                   *)
(* - tr_tensor_diagonal_map_limited V G k: the linear map to k coordinates   *)
(*   is given by k real coefficient functions on the darts.                  *)
(* - A panel is tr_tensor_diagonal_map_panel b V G terminal; it includes the *)
(*   validity tr_tensor_diagonal_map V G and the typing of terminal values   *)
(*   (below b). The root tr_tensor_diagonal_map_panel_root V terminal i is   *)
(*   given by Hilbert choice.                                                *)
(* Arithmetic priority: prioritize_real.                                     *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_map.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_tensor_diagonal_map_wedge = new_definition
 `tr_tensor_diagonal_map_wedge (x:real^2) (y:real^2) = x$1 * y$2 - x$2 * y$1`;;

let tr_tensor_diagonal_map_list_sum = new_definition
 `tr_tensor_diagonal_map_list_sum (l:(real^N)list) = ITLIST (\x y. x + y) l (vec 0)`;;

let tr_tensor_diagonal_map_area = new_recursive_definition list_RECURSION
 `tr_tensor_diagonal_map_area [] = &0 /\
  (!(p:real^2) l. tr_tensor_diagonal_map_area (CONS p l) =
                  tr_tensor_diagonal_map_area l + tr_tensor_diagonal_map_wedge p (tr_tensor_diagonal_map_list_sum l))`;;

let tr_tensor_diagonal_map_vertex_area = new_definition
 `tr_tensor_diagonal_map_vertex_area (u:A#num->real^2) v =
    tr_tensor_diagonal_map_area [u (v,0); u (v,1); u (v,2); u (v,3)]`;;

let tr_tensor_diagonal_map_total_area = new_definition
 `tr_tensor_diagonal_map_total_area (V:A->bool) (u:A#num->real^2) =
    sum V (\v. tr_tensor_diagonal_map_vertex_area u v)`;;

let tr_tensor_diagonal_map_flow = new_definition
 `tr_tensor_diagonal_map_flow (V:A->bool) (G:A#num->A#num) (b:(A#num)list) (u:A#num->real^N) <=>
    (!v. v IN V ==> vsum tr_tensor_diagonal_port (\p. u (v,p)) = vec 0) /\
    (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d b ==> u (G d) = --(u d))`;;

let tr_tensor_diagonal_map_scalar_flow = new_definition
 `tr_tensor_diagonal_map_scalar_flow (V:A->bool) (G:A#num->A#num) (b:(A#num)list)
                     (u:A#num->real) <=>
    (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. u (v,p)) = &0) /\
    (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d b ==> u (G d) = --(u d))`;;

let TR_TENSOR_DIAGONAL_MAP_FLOW_COMPONENTS = prove
 (`!(V:A->bool) G b (u:A#num->real^N).
     tr_tensor_diagonal_map_flow V G b u <=>
     !i. 1 <= i /\ i <= dimindex(:N) ==> tr_tensor_diagonal_map_scalar_flow V G b (\d. u d$i)`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_flow; tr_tensor_diagonal_map_scalar_flow; CART_EQ;
    VEC_COMPONENT; VECTOR_NEG_COMPONENT; VSUM_COMPONENT]);;

let tr_tensor_diagonal_map_disk = new_definition
 `tr_tensor_diagonal_map_disk (V:A->bool) (G:A#num->A#num) (b:(A#num)list) <=>
    !u:A#num->real^2.
      tr_tensor_diagonal_map_flow V G b u ==> tr_tensor_diagonal_map_total_area V u = tr_tensor_diagonal_map_area (MAP u b)`;;

let tr_tensor_diagonal_map_open_lift = new_definition
 `tr_tensor_diagonal_map_open_lift (V:A->bool) (G:A#num->A#num) (b:(A#num)list) <=>
    !l:(real^2)list.
      LENGTH l = LENGTH b /\ tr_tensor_diagonal_map_list_sum l = vec 0
      ==> ?u. tr_tensor_diagonal_map_flow V G b u /\ MAP u b = l /\
              tr_tensor_diagonal_map_total_area V u = tr_tensor_diagonal_map_area l`;;

let tr_tensor_diagonal_map_limited = new_definition
 `tr_tensor_diagonal_map_limited (V:A->bool) (G:A#num->A#num) k <=>
    ?c:num->A#num->real.
      !u:A#num->real^2.
        tr_tensor_diagonal_map_flow V G [] u /\
        (!i. i < k ==> sum (tr_tensor_diagonal_dart V) (\d. c i d * (u d)$1) = &0)
        ==> tr_tensor_diagonal_map_total_area V u = &0`;;

let tr_tensor_diagonal_map_panel = new_definition
 `tr_tensor_diagonal_map_panel b (V:A->bool) (G:A#num->A#num) (terminal:A->num option) <=>
    tr_tensor_diagonal_map V G /\
    tr_tensor_diagonal_map_preconn V G /\
    (!v i. v IN V /\ terminal v = SOME i ==> i < b) /\
    (!i. i < b ==> ?!v. v IN V /\ terminal v = SOME i) /\
    (!v. v IN V /\ ~(terminal v = NONE) ==> G (v,0) = (v,0)) /\
    (!r. (!i. i < b ==> r i IN V /\ terminal (r i) = SOME i)
         ==> tr_tensor_diagonal_map_disk V G (list_of_seq (\i. (r i,0)) b))`;;

let tr_tensor_diagonal_map_panel_root = new_definition
 `tr_tensor_diagonal_map_panel_root (V:A->bool) (terminal:A->num option) i =
    @v. v IN V /\ terminal v = SOME i`;;

let TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT = prove
 (`!b (V:A->bool) G terminal i.
     tr_tensor_diagonal_map_panel b V G terminal /\ i < b
     ==> tr_tensor_diagonal_map_panel_root V terminal i IN V /\
         terminal (tr_tensor_diagonal_map_panel_root V terminal i) = SOME i`,
  SMT_TAC[tr_tensor_diagonal_map_panel; tr_tensor_diagonal_map_panel_root]);;

let TR_TENSOR_DIAGONAL_MAP_PANEL_EQ_ROOT = prove
 (`!b (V:A->bool) G terminal v i.
     tr_tensor_diagonal_map_panel b V G terminal /\ v IN V /\ terminal v = SOME i
     ==> v = tr_tensor_diagonal_map_panel_root V terminal i`,
  SMT_TAC[TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT; tr_tensor_diagonal_map_panel]);;

let TR_TENSOR_DIAGONAL_MAP_PANEL_ROOT_INJECTIVE = prove
 (`!b (V:A->bool) G terminal i j.
     tr_tensor_diagonal_map_panel b V G terminal /\ i < b /\ j < b /\
     tr_tensor_diagonal_map_panel_root V terminal i = tr_tensor_diagonal_map_panel_root V terminal j
     ==> i = j`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT]);;

let TR_TENSOR_DIAGONAL_MAP_PANEL_FLIP_ROOT = prove
 (`!b (V:A->bool) G terminal i.
     tr_tensor_diagonal_map_panel b V G terminal /\ i < b
     ==> G (tr_tensor_diagonal_map_panel_root V terminal i,0) = (tr_tensor_diagonal_map_panel_root V terminal i,0)`,
  SMT_TAC[TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT; tr_tensor_diagonal_map_panel]);;

let TR_TENSOR_DIAGONAL_MAP_PANEL_DISK = prove
 (`!b (V:A->bool) G terminal.
     tr_tensor_diagonal_map_panel b V G terminal
     ==> tr_tensor_diagonal_map_disk V G (list_of_seq (\i. (tr_tensor_diagonal_map_panel_root V terminal i,0)) b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[tr_tensor_diagonal_map_panel]) THEN
  ASM_MESON_TAC[TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT]);;
