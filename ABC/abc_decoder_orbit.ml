(* ========================================================================= *)
(* Normal-form space interface for packets (paper, section 6: central        *)
(* translations and elementary moves, decoding with unrestricted factors,    *)
(* lowering the degree on an elementary line). For each element g of the     *)
(* integral unitriangular group an orbit gives a translated generic point,   *)
(* a family of polynomials point g v in the slot variables, with Carnot      *)
(* degree bounds, unitriangularity of the translation for the Carnot weight, *)
(* access to the central coordinates after undoing a mask (center), and      *)
(* paths for elementary moves anchored at an integer t whose change of       *)
(* increment at any integer x preserves small-weight lower bounds (line).    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Slots, weights and exponent vectors as in                               *)
(*   ABC/abc_decoder_slot_defs.ml; the slot type is (num#num)#num. The       *)
(*   coefficients are in integer_mod_ring p. Following ABC/abc_witt_defs.ml, *)
(*   the polynomials in the slot variables are computed in poly_ring         *)
(*   (integer_mod_ring p) over the whole slot type, and the Witt vectors of  *)
(*   such polynomials in abc_witt_w p s of that ring; the typing of the      *)
(*   polynomials is the membership in poly_ring over the set of slots        *)
(*   (variables in abc_decoder_slot s), required for point g v and stated    *)
(*   for the witnesses theta, path v and change v. The variables of path v   *)
(*   and change v are of the option type over the slots, with variable set   *)
(*   NONE INSERT IMAGE SOME (abc_decoder_slot s).                            *)
(* - The substitution of the polynomials y for the variables of f is         *)
(*   poly_extend (r,poly_ring r (:W)) (poly_const r) y f (target: all        *)
(*   polynomials in the variables of W), the monomial with exponent vector n *)
(*   is tr_mv_polynomial_monomial r n (ring_1 r), the case distinction on    *)
(*   the option type is abc_decoder_option_elim                              *)
(*   (ABC/abc_decoder_packet_option.ml), a map applied to a Witt vector is   *)
(*   composition with the map (convention of ABC/abc_witt_vec.ml); the       *)
(*   degree bounds are abc_witt_deg and, for Witt vectors, abc_witt_w_deg,   *)
(*   the lower bounds abc_witt_low, the weight of an exponent vector         *)
(*   abc_witt_weight; the casts of integers into integer_mod_ring p and into *)
(*   the Witt ring are ring_of_int.                                          *)
(* - The integral unitriangular group is abc_decoder_g s integer_ring; the   *)
(*   products of g with an elementary move and with a central translation    *)
(*   are group_mul with abc_decoder_simple integer_ring s i t and            *)
(*   abc_decoder_central integer_ring s y.                                   *)
(* - The central vector of the generic point is abc_decoder_center_var p s.  *)
(* - An orbit is a function point : (num->num->int) -> slot -> polynomial    *)
(*   with the predicate abc_decoder_orbit p s point. Its conjuncts are       *)
(*   prime p and ~(s = 0), the typing of point g v (g in the group, v a      *)
(*   slot), then the degree bounds, the unitriangularity, center and line,   *)
(*   each for g in the group, v a slot, exponent vectors n, m supported in   *)
(*   the slots and i < s.                                                    *)
(* - That orbits exist is the theorem ABC_DECODER_ORBIT_STATEMENT of         *)
(*   ABC/abc_decoder_orbit_proof.ml, which gives an orbit at every prime p   *)
(*   other than 2 (and s nonzero). The Witt vectors of ABC/abc_witt_vec.ml   *)
(*   form a ring only for odd primes (slotwise negation), and the center     *)
(*   condition uses the integer casts into the Witt ring; the users need     *)
(*   large primes only.                                                      *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_slot_defs.ml";;
needs "ABC/abc_witt_defs.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
needs "ABC/abc_decoder_packet_option.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The central vector of the generic point.                                  *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_center_var = new_definition
 `abc_decoder_center_var (p:num) (s:num) =
        abc_witt_w_mk (poly_ring (integer_mod_ring p) (:(num#num)#num)) s
          (\j. poly_var (integer_mod_ring p) (abc_decoder_slot_central s j))`;;

(* ------------------------------------------------------------------------- *)
(* Orbits.                                                                   *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_orbit = new_definition
 `abc_decoder_orbit (p:num) (s:num)
    (point:(num->num->int)->(num#num)#num->((num#num)#num->num)->int) <=>
   prime p /\ ~(s = 0) /\
   (!g v. g IN group_carrier(abc_decoder_g s integer_ring) /\
          v IN abc_decoder_slot s
          ==> point g v IN ring_carrier(poly_ring (integer_mod_ring p)
                                                  (abc_decoder_slot s))) /\
   (!g v. g IN group_carrier(abc_decoder_g s integer_ring) /\
          v IN abc_decoder_slot s
          ==> abc_witt_deg (integer_mod_ring p) (abc_decoder_carnot p)
                (abc_decoder_carnot p v) (point g v)) /\
   (!g n m. g IN group_carrier(abc_decoder_g s integer_ring) /\
            monomial_vars n SUBSET abc_decoder_slot s /\
            monomial_vars m SUBSET abc_decoder_slot s /\
            abc_witt_weight (abc_decoder_carnot p) n <=
            abc_witt_weight (abc_decoder_carnot p) m
            ==> poly_extend (integer_mod_ring p,
                             poly_ring (integer_mod_ring p) (:(num#num)#num))
                  (poly_const (integer_mod_ring p)) (point g)
                  (tr_mv_polynomial_monomial (integer_mod_ring p) n
                     (ring_1 (integer_mod_ring p))) m =
                if n = m then ring_1 (integer_mod_ring p)
                else ring_0 (integer_mod_ring p)) /\
   (!g. g IN group_carrier(abc_decoder_g s integer_ring)
        ==> ?theta:num->((num#num)#num->num)->int.
              theta IN
                ring_carrier(abc_witt_w p s
                  (poly_ring (integer_mod_ring p) (abc_decoder_slot s))) /\
              abc_witt_w_deg p s (integer_mod_ring p) (abc_decoder_carnot p)
                (&s) theta /\
              !y. poly_extend (integer_mod_ring p,
                               poly_ring (integer_mod_ring p) (:(num#num)#num))
                    (poly_const (integer_mod_ring p))
                    (point (group_mul(abc_decoder_g s integer_ring) g
                              (abc_decoder_central integer_ring s y))) o
                  theta =
                  ring_add (abc_witt_w p s (poly_ring (integer_mod_ring p)
                                              (:(num#num)#num)))
                    (ring_of_int (abc_witt_w p s
                       (poly_ring (integer_mod_ring p) (:(num#num)#num))) y)
                    (abc_decoder_center_var p s)) /\
   (!g i t.
      g IN group_carrier(abc_decoder_g s integer_ring) /\ i < s
      ==> ?path:(num#num)#num->(((num#num)#num)option->num)->int.
            (!v. v IN abc_decoder_slot s
                 ==> path v IN
                     ring_carrier(poly_ring (integer_mod_ring p)
                       (NONE INSERT IMAGE SOME (abc_decoder_slot s)))) /\
            (!v. v IN abc_decoder_slot s
                 ==> abc_witt_deg (integer_mod_ring p)
                       (abc_decoder_option_elim (&1) (abc_decoder_carnot p))
                       (abc_decoder_carnot p v) (path v)) /\
            (!v. v IN abc_decoder_slot s
                 ==> poly_extend (integer_mod_ring p,
                         poly_ring (integer_mod_ring p) (:(num#num)#num))
                       (poly_const (integer_mod_ring p))
                       (abc_decoder_option_elim
                          (poly_const (integer_mod_ring p)
                             (ring_of_int (integer_mod_ring p) t))
                          (poly_var (integer_mod_ring p)))
                       (path v) =
                     point (group_mul(abc_decoder_g s integer_ring) g
                              (abc_decoder_simple integer_ring s i t)) v) /\
            (!x. ?change:(num#num)#num->(((num#num)#num)option->num)->int.
                   (!v. v IN abc_decoder_slot s
                        ==> change v IN ring_carrier(poly_ring
                              (integer_mod_ring p)
                              (NONE INSERT IMAGE SOME (abc_decoder_slot s)))) /\
                   (!v. v IN abc_decoder_slot s
                        ==> abc_witt_low (integer_mod_ring p)
                              (abc_decoder_option_elim (&1)
                                 (abc_decoder_small_wt p))
                              (abc_decoder_small_wt p v) (change v)) /\
                   (!v. v IN abc_decoder_slot s
                        ==> poly_extend (integer_mod_ring p,
                              poly_ring (integer_mod_ring p)
                                        (:((num#num)#num)option))
                              (poly_const (integer_mod_ring p))
                              (abc_decoder_option_elim
                                 (poly_add (integer_mod_ring p)
                                    (poly_const (integer_mod_ring p)
                                       (ring_of_int (integer_mod_ring p) x))
                                    (poly_var (integer_mod_ring p) NONE))
                                 (\u. poly_var (integer_mod_ring p) (SOME u)))
                              (path v) =
                            poly_extend (integer_mod_ring p,
                              poly_ring (integer_mod_ring p)
                                        (:((num#num)#num)option))
                              (poly_const (integer_mod_ring p)) change
                              (point (group_mul(abc_decoder_g s integer_ring) g
                                        (abc_decoder_simple integer_ring s i x))
                                     v))))`;;

(* ------------------------------------------------------------------------- *)
(* Projections of the predicate abc_decoder_orbit.                           *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_IMP = prove
 (`!p s point. abc_decoder_orbit p s point ==> prime p /\ ~(s = 0)`,
  REWRITE_TAC[abc_decoder_orbit] THEN SMT_TAC[]);;

let ABC_DECODER_ORBIT_POINT_IN = prove
 (`!p s point g v.
        abc_decoder_orbit p s point /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        v IN abc_decoder_slot s
        ==> point g v IN ring_carrier(poly_ring (integer_mod_ring p)
                                                (abc_decoder_slot s))`,
  ASM_SMT_TAC[abc_decoder_orbit]);;

(* ------------------------------------------------------------------------- *)
(* A map applied to an integer cast in the Witt ring.                        *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_TRANSFER_W_MAP_INT = prove
 (`!p s (r1:A ring) (r2:B ring) g k.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r1,r2) g
        ==> g o ring_of_int (abc_witt_w p s r1) k =
            ring_of_int (abc_witt_w p s r2) k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r1:A ring`; `r2:B ring`; `g:A->B`]
    ABC_WITT_W_MAP) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT]);;
