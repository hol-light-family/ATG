(* ========================================================================= *)
(* The endpoint of transport, the starting point of the price argument (the  *)
(* data of the assembly in the paper, specialized to the master scale).      *)
(* Data: loose probe data with transport coordinates D, input and output     *)
(* masks with equal fibers and bounded sizes, and integral transport         *)
(* matrices with nonzero determinants and small archimedean entries.         *)
(* Residue evidence at one prime: reduction, packet sections, the            *)
(* common-kernel splitting and the robust decoder. Decodable: residue        *)
(* evidence at arbitrarily large primes with polynomial growth. Tall:        *)
(* heights large relative to the dimensions. The incompatibility of          *)
(* transport and saving is the theorem ABC_COST_NO_TRANSPORT of              *)
(* ABC/abc_cost_main.ml.                                                     *)
(*                                                                           *)
(*   type (A,L)abc_cost_data, abc_cost_data_mk pd D Minus Plus minus plus R  *)
(*   abc_cost_data_to_loose_probe_data d, abc_cost_data_d d,                 *)
(*   abc_cost_data_minus_set d, abc_cost_data_plus_set d,                    *)
(*   abc_cost_data_minus d, abc_cost_data_plus d, abc_cost_data_r d          *)
(*                       (the components pd, D, Minus, Plus, minus, plus, R) *)
(*   abc_cost_data k sc lab d             (the data d are valid)             *)
(*   type (A)abc_cost_data_residue, abc_cost_data_residue_mk red V B pi      *)
(*     Fminus Fplus, accessors abc_cost_data_residue_red, _v, _b, _pi,       *)
(*     _fminus, _fplus                                                       *)
(*   abc_cost_data_residue k sc d p res   (residue evidence res for d at p)  *)
(*   abc_cost_data_decodable k sc d       (d is decodable)                   *)
(*   abc_cost_data_tall lab d h0          (d is tall, with the constant h0)  *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_probes.ml, ABC/abc_scale.ml,             *)
(* ABC/abc_transport_core.ml, ABC/abc_decoder_decode.ml,                     *)
(* ABC/abc_cost_tail_split.ml).                                              *)
(* - As the loose probe data of ABC/abc_probes.ml, the data are a record of  *)
(*   a new type (define_type), with the loose probe data as first component, *)
(*   and the validity predicate abc_cost_data k sc lab d: the validity       *)
(*   abc_loose_probe_data k sc lab (abc_cost_data_to_loose_probe_data d) of  *)
(*   the loose probe data and, as conjuncts, the conditions on the fibers,   *)
(*   the sizes, the determinants and the entries. The components of the      *)
(*   loose probe data (abc_loose_probe_data_row, _col, _alt, _first, _h,     *)
(*   _probe) are read through abc_cost_data_to_loose_probe_data. The number  *)
(*   field is k:A ring (field k and number_field k are hypotheses where the  *)
(*   data are used); the scale is sc:real#num; the label type is L with the  *)
(*   label set lab (L = num and lab = {i | i < abc_scale_big_n sc} for the   *)
(*   residue evidence and in ABC_COST_NO_TRANSPORT).                         *)
(* - The mask sets Minus, Plus are abc_cost_data_minus_set and               *)
(*   abc_cost_data_plus_set, the maps minus, plus are abc_cost_data_minus    *)
(*   and abc_cost_data_plus.                                                 *)
(* - D, Minus, Plus are formats (finite nonempty sets of idx); minus is      *)
(*   minus:idx->idx with values in Minus on D (abc_transport_even_fibers of  *)
(*   ABC/abc_transport_core.ml includes this), likewise plus; R is           *)
(*   R:L->num->idx->idx->int, an integer matrix on D for each label and      *)
(*   each channel j < abc_scale_n sc; its determinant is                     *)
(*   ring_det integer_ring D (R i j); the bound of its entries is            *)
(*   exp((zeta * h i) / (&4 * &n)). The quantifiers over labels, channels    *)
(*   and coordinates range over lab, j < n and D.                            *)
(* - Residue evidence (L = num, labels i < abc_scale_big_n sc): a record of  *)
(*   a new type (define_type) with the data red (the reduction, red:A->int), *)
(*   V, B (finite nonempty formats), pi (a matrix with rows B and columns V, *)
(*   idx->idx->int), Fminus (for each element of Minus a matrix with rows V  *)
(*   and columns B), Fplus (the same for each label, channel and element of  *)
(*   Plus, num->num->idx->idx->idx->int), and the validity predicate         *)
(*   abc_cost_data_residue k sc d p res: prime p, the typing                 *)
(*   (ring_homomorphism (ring_of_integers k,integer_mod_ring p) red,         *)
(*   matrices in rmatrix (integer_mod_ring p)) and the conditions: the       *)
(*   aspect bound log(&(CARD V)) <= abc_scale_s sc pow 5 + log(&(CARD B)),   *)
(*   pi times each matrix of Fminus and of Fplus is the identity on B, the   *)
(*   splitting (abc_cost_has_split) and the decoder                          *)
(*   (abc_decoder_has_decode). In the splitting the discrepancy              *)
(*   (abc_transport_discrepancy) has rows D CROSS V and columns D CROSS B,   *)
(*   and is formed with \x. Fminus (minus x) and                             *)
(*   abc_transport_red p (R i j). In the decoder the probes reduced by red   *)
(*   are \i a rr c. red (probe i a rr c), with the index sets of             *)
(*   abc_decoder_has_decode (rows, columns, B, V, labels, alternatives,      *)
(*   Plus).                                                                  *)
(* - Decodable: that there are arbitrarily large p is written out:           *)
(*   ?e. !N. ?p. N <= p /\ ?res. abc_cost_data_residue k sc d p res /\       *)
(*   CARD (abc_cost_data_residue_v res) <= p EXP e.                          *)
(* - abc_cost_data_tall takes the label set lab as an argument.              *)
(* - The incompatibility of transport and saving quantifies over all number  *)
(*   fields. No proposition names it: what it states is the theorem          *)
(*   ABC_COST_NO_TRANSPORT of ABC/abc_cost_main.ml, polymorphic in the type  *)
(*   A of the fields k:A ring; h0 is chosen before the fields on A. The      *)
(*   scale is valid (abc_scale sc); that the data win at the label i is      *)
(*   abc_loose_probe_data_wins of the loose probe data (ABC/abc_probes.ml),  *)
(*   for i < abc_scale_big_n sc.                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_probes.ml";;
needs "ABC/abc_decoder_decode.ml";;
needs "ABC/abc_transport_core.ml";;
needs "ABC/abc_cost_tail_split.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Data.                                                                     *)
(* ------------------------------------------------------------------------- *)

let abc_cost_data_INDUCT,abc_cost_data_RECURSION = define_type
 "abc_cost_data =
    abc_cost_data_mk ((A,L)abc_loose_probe_data) (idx->bool) (idx->bool)
                     (idx->bool) (idx->idx) (idx->idx)
                     (L->num->idx->idx->int)";;

let abc_cost_data_to_loose_probe_data = define
 `abc_cost_data_to_loose_probe_data
    (abc_cost_data_mk (pd:(A,L)abc_loose_probe_data) dset mset pset
                      (mi:idx->idx) (pl:idx->idx)
                      (rr:L->num->idx->idx->int)) = pd`;;

let abc_cost_data_d = define
 `abc_cost_data_d
    (abc_cost_data_mk (pd:(A,L)abc_loose_probe_data) dset mset pset
                      (mi:idx->idx) (pl:idx->idx)
                      (rr:L->num->idx->idx->int)) = dset`;;

let abc_cost_data_minus_set = define
 `abc_cost_data_minus_set
    (abc_cost_data_mk (pd:(A,L)abc_loose_probe_data) dset mset pset
                      (mi:idx->idx) (pl:idx->idx)
                      (rr:L->num->idx->idx->int)) = mset`;;

let abc_cost_data_plus_set = define
 `abc_cost_data_plus_set
    (abc_cost_data_mk (pd:(A,L)abc_loose_probe_data) dset mset pset
                      (mi:idx->idx) (pl:idx->idx)
                      (rr:L->num->idx->idx->int)) = pset`;;

let abc_cost_data_minus = define
 `abc_cost_data_minus
    (abc_cost_data_mk (pd:(A,L)abc_loose_probe_data) dset mset pset
                      (mi:idx->idx) (pl:idx->idx)
                      (rr:L->num->idx->idx->int)) = mi`;;

let abc_cost_data_plus = define
 `abc_cost_data_plus
    (abc_cost_data_mk (pd:(A,L)abc_loose_probe_data) dset mset pset
                      (mi:idx->idx) (pl:idx->idx)
                      (rr:L->num->idx->idx->int)) = pl`;;

let abc_cost_data_r = define
 `abc_cost_data_r
    (abc_cost_data_mk (pd:(A,L)abc_loose_probe_data) dset mset pset
                      (mi:idx->idx) (pl:idx->idx)
                      (rr:L->num->idx->idx->int)) = rr`;;

let abc_cost_data = new_definition
 `abc_cost_data (k:A ring) (sc:real#num) (lab:L->bool)
                (d:(A,L)abc_cost_data) <=>
    abc_loose_probe_data k sc lab (abc_cost_data_to_loose_probe_data d) /\
    FINITE (abc_cost_data_d d) /\ ~(abc_cost_data_d d = {}) /\
    FINITE (abc_cost_data_minus_set d) /\
    ~(abc_cost_data_minus_set d = {}) /\
    FINITE (abc_cost_data_plus_set d) /\
    ~(abc_cost_data_plus_set d = {}) /\
    abc_transport_even_fibers (abc_cost_data_d d) (abc_cost_data_minus_set d)
      (abc_cost_data_minus d) /\
    abc_transport_even_fibers (abc_cost_data_d d) (abc_cost_data_plus_set d)
      (abc_cost_data_plus d) /\
    log(&(CARD (abc_cost_data_minus_set d))) <= abc_scale_b sc /\
    log(&(CARD (abc_cost_data_plus_set d))) <=
    abc_scale_cmask sc * abc_scale_b sc /\
    (!i j. i IN lab /\ j < abc_scale_n sc
           ==> ~(ring_det integer_ring (abc_cost_data_d d)
                   (abc_cost_data_r d i j) = &0)) /\
    (!i j y x. i IN lab /\ j < abc_scale_n sc /\
               y IN abc_cost_data_d d /\ x IN abc_cost_data_d d
               ==> abs(real_of_int(abc_cost_data_r d i j y x)) <=
                   exp((abc_scale_zeta sc *
                        abc_loose_probe_data_h
                          (abc_cost_data_to_loose_probe_data d) i) /
                       (&4 * &(abc_scale_n sc))))`;;

(* ------------------------------------------------------------------------- *)
(* Residue evidence at one prime.                                            *)
(* ------------------------------------------------------------------------- *)

let abc_cost_data_residue_INDUCT,abc_cost_data_residue_RECURSION = define_type
 "abc_cost_data_residue =
    abc_cost_data_residue_mk (A->int) (idx->bool) (idx->bool)
                             (idx->idx->int) (idx->idx->idx->int)
                             (num->num->idx->idx->idx->int)";;

let abc_cost_data_residue_red = define
 `abc_cost_data_residue_red
    (abc_cost_data_residue_mk (red:A->int) vset bset (pm:idx->idx->int)
                              (fm:idx->idx->idx->int)
                              (fp:num->num->idx->idx->idx->int)) = red`;;

let abc_cost_data_residue_v = define
 `abc_cost_data_residue_v
    (abc_cost_data_residue_mk (red:A->int) vset bset (pm:idx->idx->int)
                              (fm:idx->idx->idx->int)
                              (fp:num->num->idx->idx->idx->int)) = vset`;;

let abc_cost_data_residue_b = define
 `abc_cost_data_residue_b
    (abc_cost_data_residue_mk (red:A->int) vset bset (pm:idx->idx->int)
                              (fm:idx->idx->idx->int)
                              (fp:num->num->idx->idx->idx->int)) = bset`;;

let abc_cost_data_residue_pi = define
 `abc_cost_data_residue_pi
    (abc_cost_data_residue_mk (red:A->int) vset bset (pm:idx->idx->int)
                              (fm:idx->idx->idx->int)
                              (fp:num->num->idx->idx->idx->int)) = pm`;;

let abc_cost_data_residue_fminus = define
 `abc_cost_data_residue_fminus
    (abc_cost_data_residue_mk (red:A->int) vset bset (pm:idx->idx->int)
                              (fm:idx->idx->idx->int)
                              (fp:num->num->idx->idx->idx->int)) = fm`;;

let abc_cost_data_residue_fplus = define
 `abc_cost_data_residue_fplus
    (abc_cost_data_residue_mk (red:A->int) vset bset (pm:idx->idx->int)
                              (fm:idx->idx->idx->int)
                              (fp:num->num->idx->idx->idx->int)) = fp`;;

let abc_cost_data_residue = new_definition
 `abc_cost_data_residue (k:A ring) (sc:real#num) (d:(A,num)abc_cost_data)
                        (p:num) (res:(A)abc_cost_data_residue) <=>
    prime p /\
    ring_homomorphism (ring_of_integers k,integer_mod_ring p)
      (abc_cost_data_residue_red res) /\
    FINITE (abc_cost_data_residue_v res) /\
    ~(abc_cost_data_residue_v res = {}) /\
    FINITE (abc_cost_data_residue_b res) /\
    ~(abc_cost_data_residue_b res = {}) /\
    log(&(CARD (abc_cost_data_residue_v res))) <=
    abc_scale_s sc pow 5 + log(&(CARD (abc_cost_data_residue_b res))) /\
    abc_cost_data_residue_pi res IN
      rmatrix (integer_mod_ring p) (abc_cost_data_residue_b res)
              (abc_cost_data_residue_v res) /\
    (!a. a IN abc_cost_data_minus_set d
         ==> abc_cost_data_residue_fminus res a IN
               rmatrix (integer_mod_ring p) (abc_cost_data_residue_v res)
                       (abc_cost_data_residue_b res)) /\
    (!i j b. i < abc_scale_big_n sc /\ j < abc_scale_n sc /\
             b IN abc_cost_data_plus_set d
             ==> abc_cost_data_residue_fplus res i j b IN
                   rmatrix (integer_mod_ring p) (abc_cost_data_residue_v res)
                           (abc_cost_data_residue_b res)) /\
    (!a. a IN abc_cost_data_minus_set d
         ==> rmatrix_mul (integer_mod_ring p) (abc_cost_data_residue_b res)
               (abc_cost_data_residue_v res) (abc_cost_data_residue_b res)
               (abc_cost_data_residue_pi res)
               (abc_cost_data_residue_fminus res a) =
             rmatrix_1 (integer_mod_ring p) (abc_cost_data_residue_b res)) /\
    (!i j b. i < abc_scale_big_n sc /\ j < abc_scale_n sc /\
             b IN abc_cost_data_plus_set d
             ==> rmatrix_mul (integer_mod_ring p) (abc_cost_data_residue_b res)
                   (abc_cost_data_residue_v res) (abc_cost_data_residue_b res)
                   (abc_cost_data_residue_pi res)
                   (abc_cost_data_residue_fplus res i j b) =
                 rmatrix_1 (integer_mod_ring p)
                   (abc_cost_data_residue_b res)) /\
    abc_cost_has_split (integer_mod_ring p) {i | i < abc_scale_big_n sc}
      (abc_cost_data_d d CROSS abc_cost_data_residue_v res)
      (abc_cost_data_d d CROSS abc_cost_data_residue_b res)
      (abc_scale_n sc) (abc_scale_lam sc) (abc_scale_kappa sc)
      (abc_scale_b sc)
      (\i j. abc_transport_discrepancy (integer_mod_ring p)
               (\x. abc_cost_data_residue_fminus res (abc_cost_data_minus d x))
               (\y. abc_cost_data_residue_fplus res i j
                      (abc_cost_data_plus d y))
               (abc_transport_red p (abc_cost_data_r d i j))) /\
    abc_decoder_has_decode (integer_mod_ring p) (abc_scale_n sc)
      (abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d))
      (abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d))
      (abc_cost_data_residue_b res) (abc_cost_data_residue_v res)
      {i | i < abc_scale_big_n sc}
      (abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d))
      (abc_cost_data_plus_set d) (abc_scale_beta sc)
      (\i a rr c. abc_cost_data_residue_red res
                    (abc_loose_probe_data_probe
                       (abc_cost_data_to_loose_probe_data d) i a rr c))
      (abc_loose_probe_data_first (abc_cost_data_to_loose_probe_data d))
      (abc_cost_data_residue_pi res) (abc_cost_data_residue_fplus res)`;;

(* ------------------------------------------------------------------------- *)
(* Decodable and tall data (abc_cost_data_decodable, abc_cost_data_tall).    *)
(* ------------------------------------------------------------------------- *)

let abc_cost_data_decodable = new_definition
 `abc_cost_data_decodable (k:A ring) (sc:real#num) (d:(A,num)abc_cost_data) <=>
    ?e. !N. ?p. N <= p /\
                ?res. abc_cost_data_residue k sc d p res /\
                      CARD (abc_cost_data_residue_v res) <= p EXP e`;;

let abc_cost_data_tall = new_definition
 `abc_cost_data_tall (lab:L->bool) (d:(A,L)abc_cost_data) (h0:real) <=>
    !i. i IN lab
        ==> h0 * (&1 +
                  log(&(CARD (abc_loose_probe_data_row
                                (abc_cost_data_to_loose_probe_data d)))) +
                  log(&(CARD (abc_loose_probe_data_col
                                (abc_cost_data_to_loose_probe_data d)))) +
                  log(&(CARD (abc_cost_data_d d)))) <=
            abc_loose_probe_data_h (abc_cost_data_to_loose_probe_data d) i`;;
