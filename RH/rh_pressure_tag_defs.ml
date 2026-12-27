(* ========================================================================= *)
(* Tag certificates. rh_bose_tag r TT p n x f records that the signal x can  *)
(* be lowered by n units at profile f in local pressure comparisons: reads,  *)
(* multiples of p, the Frobenius congruence, sums, maxima, lowering, scalars *)
(* and the one-sided and two-sided product rules for constant profiles.      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_defs.ml).                                   *)
(*  - rh_bose_tag r TT p n x f is an inductive predicate, with the ring      *)
(*    operations of rh_bose_signals r TT (Sig below). p as a signal is       *)
(*    ring_of_num Sig p, divisibility is ring_divides Sig, the power x^p is  *)
(*    ring_pow Sig x p, the multiple of x by a scalar c is ring_mul Sig      *)
(*    (rh_signal_c r (rh_bose_l TT) (\l. c)) x, the constant profile is      *)
(*    rh_pl_const c, the multiple of a pair P by p is &p % P, the zero pair  *)
(*    is vec 0, and the constant coefficient of x at a label l is            *)
(*    x l monomial_1.                                                        *)
(*  - The rule for n = 0 and the rule of the Frobenius congruence have the   *)
(*    hypothesis that x is in the carrier of Sig (the other rules produce    *)
(*    carrier elements, ring_divides includes the typing). Without it the    *)
(*    predicate would hold of functions that are no signals.                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_TAG_RULES,RH_BOSE_TAG_INDUCT,RH_BOSE_TAG_CASES =
 new_inductive_definition
 `(!x f. x IN ring_carrier (rh_bose_signals r TT)
         ==> rh_bose_tag (r:A ring) (TT:(A)rh_bose) (p:num) 0 x f) /\
  (!n x f. rh_bose_read r TT x f ==> rh_bose_tag r TT p n x f) /\
  (!n x f. ring_divides (rh_bose_signals r TT)
             (ring_of_num (rh_bose_signals r TT) p) x
           ==> rh_bose_tag r TT p n x f) /\
  (!x z f g.
       rh_bose_read r TT z g /\ x IN ring_carrier (rh_bose_signals r TT) /\
       ring_divides (rh_bose_signals r TT)
         (ring_of_num (rh_bose_signals r TT) p)
         (ring_sub (rh_bose_signals r TT)
            (ring_pow (rh_bose_signals r TT) x p) z) /\
       (!P. &p * rh_pl_fun f P <= rh_pl_fun g (&p % P))
       ==> rh_bose_tag r TT p 1 x f) /\
  (!n x y f g. rh_bose_tag r TT p n x f /\ rh_bose_tag r TT p n y g
               ==> rh_bose_tag r TT p n (ring_add (rh_bose_signals r TT) x y)
                               (rh_pl_inf f g)) /\
  (!n x f g. rh_bose_tag r TT p n x f /\ rh_bose_tag r TT p n x g
             ==> rh_bose_tag r TT p n x (rh_pl_sup f g)) /\
  (!n x f g. rh_bose_tag r TT p n x f /\ rh_pl_le g f
             ==> rh_bose_tag r TT p n x g) /\
  (!n x f c. rh_bose_tag r TT p n x f /\ c IN ring_carrier r
             ==> rh_bose_tag r TT p n
                   (ring_mul (rh_bose_signals r TT)
                             (rh_signal_c r (rh_bose_l TT) (\l. c)) x) f) /\
  (!n x y c. rh_bose_tag r TT p n x (rh_pl_const c) /\
             rh_bose_taps r TT y (vec 0)
             ==> rh_bose_tag r TT p n (ring_mul (rh_bose_signals r TT) x y)
                             (rh_pl_const c)) /\
  (!a b x y c u.
       rh_bose_tag r TT p a x (rh_pl_const c) /\
       rh_bose_tag r TT p b y (rh_pl_const c) /\
       rh_bose_taps r TT x (vec 0) /\ rh_bose_taps r TT y (vec 0) /\
       &0 < c /\
       (!l. l IN rh_bose_l TT ==> x l monomial_1 = ring_0 r) /\
       rh_bose_taps r TT x u /\ c <= rh_pair_b u
       ==> rh_bose_tag r TT p (a + b) (ring_mul (rh_bose_signals r TT) x y)
                       (rh_pl_const c))`;;
