(* ========================================================================= *)
(* Probe matrices for the finite obstruction, over a number field K: for     *)
(* each label i and alternative l a matrix over the integers of K, bounded   *)
(* at the archimedean places by exp(3 h i), with the rows of the first       *)
(* alternative disjoint from the others, and the aspect bound                *)
(* log card Row <= n + log card Col (abc_loose_probe_data). A label i        *)
(* saves (abc_loose_probe_data_saves) if a light function on the places of   *)
(* mean <= -zeta h i bounds, at each place, the matrices of some             *)
(* alternative. It wins (abc_loose_probe_data_wins) if it is separated       *)
(* from the earlier labels and saves. Probe data (abc_probe_data):           *)
(* separated heights and saving at every label.                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Number fields k:A ring (number_field k, as a hypothesis where needed),  *)
(*   the integers ring_of_integers k, places, absolute values and the gauge  *)
(*   (tr_arith_gauge_arch, tr_arith_gauge_light, tr_arith_gauge_mean) as in  *)
(*   Tensor/tr_arith_place_defs.ml and Tensor/tr_arith_gauge_defs.ml. Scales *)
(*   sc:real#num as in ABC/abc_scale.ml.                                     *)
(* - Loose probe data are the records of the new type                        *)
(*   (A,L)abc_loose_probe_data,                                              *)
(*     abc_loose_probe_data_mk rowset colset altset first h probe            *)
(*   with accessors abc_loose_probe_data_row, _col, _alt (finite sets of     *)
(*   the universal index type idx of Tensor/tr_basic.ml; that they are       *)
(*   finite and not empty are conjuncts of the validity predicate), _first   *)
(*   (an element of alt), _h (h:L->real) and _probe                          *)
(*   (probe:L->idx->idx->idx->A: label, alternative, row, column). The       *)
(*   label type is a type variable L with a label set lab:L->bool; in        *)
(*   abc_probe_data it is L = num with lab = the numbers                     *)
(*   i < abc_scale_big_n sc. The validity predicate is                       *)
(*     abc_loose_probe_data k sc lab d                                       *)
(*   (the conditions as conjuncts; the entries of the probes on the labels,  *)
(*   alternatives, rows and columns lie in the integers of k).               *)
(* - abc_loose_probe_data_saves k sc d i: the function f on places is        *)
(*   f:(A->real)+(A->bool)->real; the quantifiers over places,               *)
(*   alternatives, rows and columns range over the carriers.                 *)
(* - abc_loose_probe_data_wins k sc d i and abc_probe_data k sc d are for    *)
(*   d:(A,num)abc_loose_probe_data, with the labels i < abc_scale_big_n sc   *)
(*   (abc_probe_data is a stronger predicate on the same records).           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_basic.ml";;
needs "ABC/abc_scale.ml";;
needs "Tensor/tr_arith_gauge_defs.ml";;
needs "Tensor/tr_arith_place_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Loose probe data.                                                         *)
(* ------------------------------------------------------------------------- *)

let abc_loose_probe_data_INDUCT,abc_loose_probe_data_RECURSION = define_type
 "abc_loose_probe_data =
    abc_loose_probe_data_mk (idx->bool) (idx->bool) (idx->bool) idx
                            (L->real) (L->idx->idx->idx->A)";;

let abc_loose_probe_data_row = define
 `abc_loose_probe_data_row
    (abc_loose_probe_data_mk rowset colset altset first (h:L->real)
                             (probe:L->idx->idx->idx->A)) = rowset`;;

let abc_loose_probe_data_col = define
 `abc_loose_probe_data_col
    (abc_loose_probe_data_mk rowset colset altset first (h:L->real)
                             (probe:L->idx->idx->idx->A)) = colset`;;

let abc_loose_probe_data_alt = define
 `abc_loose_probe_data_alt
    (abc_loose_probe_data_mk rowset colset altset first (h:L->real)
                             (probe:L->idx->idx->idx->A)) = altset`;;

let abc_loose_probe_data_first = define
 `abc_loose_probe_data_first
    (abc_loose_probe_data_mk rowset colset altset first (h:L->real)
                             (probe:L->idx->idx->idx->A)) = first`;;

let abc_loose_probe_data_h = define
 `abc_loose_probe_data_h
    (abc_loose_probe_data_mk rowset colset altset first (h:L->real)
                             (probe:L->idx->idx->idx->A)) = h`;;

let abc_loose_probe_data_probe = define
 `abc_loose_probe_data_probe
    (abc_loose_probe_data_mk rowset colset altset first (h:L->real)
                             (probe:L->idx->idx->idx->A)) = probe`;;

let abc_loose_probe_data = new_definition
 `abc_loose_probe_data (k:A ring) (sc:real#num) (lab:L->bool)
                       (d:(A,L)abc_loose_probe_data) <=>
    FINITE (abc_loose_probe_data_row d) /\
    ~(abc_loose_probe_data_row d = {}) /\
    FINITE (abc_loose_probe_data_col d) /\
    ~(abc_loose_probe_data_col d = {}) /\
    FINITE (abc_loose_probe_data_alt d) /\
    abc_loose_probe_data_first d IN abc_loose_probe_data_alt d /\
    (?l. l IN abc_loose_probe_data_alt d /\
         ~(l = abc_loose_probe_data_first d)) /\
    &(CARD (abc_loose_probe_data_alt d)) <= abc_scale_s sc /\
    (!i. i IN lab ==> &0 < abc_loose_probe_data_h d i) /\
    (!i l r c. i IN lab /\ l IN abc_loose_probe_data_alt d /\
               r IN abc_loose_probe_data_row d /\
               c IN abc_loose_probe_data_col d
               ==> abc_loose_probe_data_probe d i l r c IN
                   ring_carrier(ring_of_integers k)) /\
    (!i l v r c. i IN lab /\ l IN abc_loose_probe_data_alt d /\
                 v IN tr_arith_place k /\
                 r IN abc_loose_probe_data_row d /\
                 c IN abc_loose_probe_data_col d
                 ==> tr_arith_place_abv k v
                       (abc_loose_probe_data_probe d i l r c) <=
                     exp(tr_arith_gauge_arch v
                           (&3 * abc_loose_probe_data_h d i))) /\
    (!i l r c c'. i IN lab /\ l IN abc_loose_probe_data_alt d /\
                  ~(l = abc_loose_probe_data_first d) /\
                  r IN abc_loose_probe_data_row d /\
                  c IN abc_loose_probe_data_col d /\
                  c' IN abc_loose_probe_data_col d /\
                  ~(abc_loose_probe_data_probe d i
                      (abc_loose_probe_data_first d) r c = ring_0 k)
                  ==> abc_loose_probe_data_probe d i l r c' = ring_0 k) /\
    log(&(CARD (abc_loose_probe_data_row d))) <=
    &(abc_scale_n sc) + log(&(CARD (abc_loose_probe_data_col d)))`;;

let abc_loose_probe_data_saves = new_definition
 `abc_loose_probe_data_saves (k:A ring) (sc:real#num)
                             (d:(A,L)abc_loose_probe_data) (i:L) <=>
    ?f:(A->real)+(A->bool)->real.
       tr_arith_gauge_light k f /\
       tr_arith_gauge_mean k f <=
       --(abc_scale_zeta sc) * abc_loose_probe_data_h d i /\
       !v. v IN tr_arith_place k
           ==> ?l. l IN abc_loose_probe_data_alt d /\
                   !r c. r IN abc_loose_probe_data_row d /\
                         c IN abc_loose_probe_data_col d
                         ==> tr_arith_place_abv k v
                               (abc_loose_probe_data_probe d i l r c) <=
                             exp(f v)`;;

(* ------------------------------------------------------------------------- *)
(* Winning labels and probe data (labels i < abc_scale_big_n sc).            *)
(* ------------------------------------------------------------------------- *)

let abc_loose_probe_data_wins = new_definition
 `abc_loose_probe_data_wins (k:A ring) (sc:real#num)
                            (d:(A,num)abc_loose_probe_data) (i:num) <=>
    (!j. j < i
         ==> abc_scale_separation sc * abc_loose_probe_data_h d j <=
             abc_loose_probe_data_h d i) /\
    abc_loose_probe_data_saves k sc d i`;;

let abc_probe_data = new_definition
 `abc_probe_data (k:A ring) (sc:real#num) (d:(A,num)abc_loose_probe_data) <=>
    abc_loose_probe_data k sc {i | i < abc_scale_big_n sc} d /\
    (!i j. i < j /\ j < abc_scale_big_n sc
           ==> abc_scale_separation sc * abc_loose_probe_data_h d i <=
               abc_loose_probe_data_h d j) /\
    (!i. i < abc_scale_big_n sc ==> abc_loose_probe_data_saves k sc d i)`;;

let ABC_PROBE_DATA_WINS = prove
 (`!(k:A ring) sc d i.
        abc_probe_data k sc d /\ i < abc_scale_big_n sc
        ==> abc_loose_probe_data_wins k sc d i`,
  ASM_SMT_TAC[abc_probe_data; abc_loose_probe_data_wins]);;
