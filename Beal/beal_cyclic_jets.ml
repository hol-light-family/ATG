(* ========================================================================= *)
(* Beal's conjecture, the bridge: the local vocabulary. Absolute values      *)
(* above p on the algebraic numbers, approximate derivations (jets), and     *)
(* bounds for the valuation of a number and of its jets. Definitions, and    *)
(* three theorems (BEAL_PABS, BEAL_QBAR_HOM_CLAUSES, BEAL_QBAR_ENDO_HOM).    *)
(*                                                                           *)
(*   beal_pabs p f                 f is an absolute value above the prime p  *)
(*   beal_jet f dd                 dd is a jet for f                         *)
(*   beal_vbound p f x c           f x <= p^-c                               *)
(*   beal_vexact p f x c           f x = p^-c                                *)
(*   beal_jbound p f x c d         the bound c for x and the bound d for     *)
(*                                 its jets                                  *)
(*   beal_jexact p f x c d         the same with the exact value c for x     *)
(*   beal_jet_proxy p f dd x dx a  value and linear proxy for the jet dd at  *)
(*                                 the precision a                           *)
(*                                                                           *)
(* THE REPRESENTATION (it is used by every file Beal/beal_cyclic_*.ml).      *)
(* - The algebraic numbers are algebraic_numbers, the field of the complex   *)
(*   numbers algebraic over Q (ANT/algebraic_numbers.ml): an algebraic       *)
(*   number is a complex number x with x IN ring_carrier algebraic_numbers,  *)
(*   and its operations are those of the type complex.                       *)
(* - A ring homomorphism of the algebraic numbers into the complex numbers   *)
(*   is a map g with ring_homomorphism(algebraic_numbers,complex_ring) g;    *)
(*   one into the algebraic numbers is                                       *)
(*   ring_homomorphism(algebraic_numbers,algebraic_numbers) g.               *)
(* - In place of an embedding of the algebraic numbers into an algebraic     *)
(*   closure of the p-adic numbers (p a prime) stands the absolute value it  *)
(*   induces: a function f with beal_pabs p f, that is, p is prime and f is  *)
(*   a nonarchimedean absolute value on the algebraic numbers with f(p) =    *)
(*   1/p. The norm of the image of x is f x; every such f comes from an      *)
(*   embedding.                                                              *)
(* - A jet is a map dd on the algebraic numbers WITH ALGEBRAIC VALUES such   *)
(*   that f(dd(x + y) - dd x - dd y) <= max (f x) (f y) and                  *)
(*   f(dd(x * y) - x * dd y - y * dd x) <= f x * f y: beal_jet f dd. No      *)
(*   completion is needed: a jet D with values in the completion C_p         *)
(*   differs from one with algebraic values by an error E with norm(E x) <=  *)
(*   norm x, which the two inequalities absorb (the algebraic numbers are    *)
(*   dense in C_p), and for one given x the error can be taken smaller than  *)
(*   norm(D x). So the bounds beal_jbound, beal_jexact below mean the same   *)
(*   as for jets with values in the completion of (algebraic_numbers,f).     *)
(* - beal_vbound p f x c and beal_vexact p f x c INCLUDE that x is an        *)
(*   algebraic number, so that this travels with the hypotheses.             *)
(*                                                                           *)
(* BEAL_PABS links beal_pabs to pbeal_pabs of Beal/pbeal_local_defs.ml, so   *)
(* that the calculus of Beal/pbeal_m3_coeff_a.ml (PBEAL_M3_PABS_CLAUSES,     *)
(* _ULTRA, _STRICT, _NUM, PBEAL_M3_ALG_TAC, ...) applies.                    *)
(*                                                                           *)
(* Used in every file Beal/beal_cyclic_*.ml and in Beal/beal_spectral.ml     *)
(* (beal_spectral_flag_fits, beal_spectral_flag_fits_local use               *)
(* beal_jbound).                                                             *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

needs "Beal/pbeal_local_defs.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An absolute value above the prime p on the algebraic numbers.             *)
(* ------------------------------------------------------------------------- *)

let beal_pabs = new_definition
 `beal_pabs (p:num) (f:complex->real) <=>
        prime p /\
        nonarchimedean_absolute_value algebraic_numbers f /\
        f(Cx(&p)) = inv(&p)`;;

let BEAL_PABS = prove
 (`!p f. beal_pabs p f <=> prime p /\ pbeal_pabs p f`,
  REWRITE_TAC[beal_pabs; pbeal_pabs]);;

(* ------------------------------------------------------------------------- *)
(* Jets.                                                                     *)
(* ------------------------------------------------------------------------- *)

let beal_jet = new_definition
 `beal_jet (f:complex->real) (dd:complex->complex) <=>
        (!x. x IN ring_carrier algebraic_numbers
             ==> dd x IN ring_carrier algebraic_numbers) /\
        (!x y. x IN ring_carrier algebraic_numbers /\
               y IN ring_carrier algebraic_numbers
               ==> f(dd(x + y) - dd x - dd y) <= max (f x) (f y)) /\
        (!x y. x IN ring_carrier algebraic_numbers /\
               y IN ring_carrier algebraic_numbers
               ==> f(dd(x * y) - x * dd y - y * dd x) <= f x * f y)`;;

(* ------------------------------------------------------------------------- *)
(* Valuation bounds in units of the prime.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_vbound = new_definition
 `beal_vbound (p:num) (f:complex->real) (x:complex) (c:real) <=>
        x IN ring_carrier algebraic_numbers /\ f x <= &p rpow (--c)`;;

let beal_vexact = new_definition
 `beal_vexact (p:num) (f:complex->real) (x:complex) (c:real) <=>
        x IN ring_carrier algebraic_numbers /\ f x = &p rpow (--c)`;;

(* ------------------------------------------------------------------------- *)
(* Jet estimates.                                                            *)
(* ------------------------------------------------------------------------- *)

let beal_jbound = new_definition
 `beal_jbound (p:num) (f:complex->real) (x:complex) (c:real) (d:real) <=>
        beal_vbound p f x c /\
        (!dd. beal_jet f dd ==> beal_vbound p f (dd x) d)`;;

let beal_jexact = new_definition
 `beal_jexact (p:num) (f:complex->real) (x:complex) (c:real) (d:real) <=>
        beal_vexact p f x c /\
        (!dd. beal_jet f dd ==> beal_vbound p f (dd x) d)`;;

(* ------------------------------------------------------------------------- *)
(* Value and linear proxy for the jet at a given precision.                  *)
(* ------------------------------------------------------------------------- *)

let beal_jet_proxy = new_definition
 `beal_jet_proxy (p:num) (f:complex->real) (dd:complex->complex)
                 (x:complex) (dx:complex) (a:real) <=>
        beal_vbound p f x a /\ beal_vbound p f (dd x - dx) a`;;

(* ------------------------------------------------------------------------- *)
(* Ring homomorphisms from the algebraic numbers (into the complex numbers   *)
(* and into the algebraic numbers) in the notation of the complex numbers.   *)
(* That the image of an algebraic number is algebraic is                     *)
(* BEAL_QBAR_HOM_ALGEBRAIC in Beal/beal_cyclic_shape.ml.                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_QBAR_HOM_CLAUSES = prove
 (`!g. ring_homomorphism(algebraic_numbers,complex_ring) g
       ==> g(Cx(&0)) = Cx(&0) /\ g(Cx(&1)) = Cx(&1) /\
           (!n. g(Cx(&n)) = Cx(&n)) /\
           (!n. g(Cx(real_of_int n)) = Cx(real_of_int n)) /\
           (!x. x IN ring_carrier algebraic_numbers ==> g(--x) = --(g x)) /\
           (!x y. x IN ring_carrier algebraic_numbers /\
                  y IN ring_carrier algebraic_numbers
                  ==> g(x + y) = g x + g y) /\
           (!x y. x IN ring_carrier algebraic_numbers /\
                  y IN ring_carrier algebraic_numbers
                  ==> g(x - y) = g x - g y) /\
           (!x y. x IN ring_carrier algebraic_numbers /\
                  y IN ring_carrier algebraic_numbers
                  ==> g(x * y) = g x * g y) /\
           (!x n. x IN ring_carrier algebraic_numbers
                  ==> g(x pow n) = g x pow n) /\
           (!x. x IN ring_carrier algebraic_numbers ==> g(inv x) = inv(g x)) /\
           (!x y. x IN ring_carrier algebraic_numbers /\
                  y IN ring_carrier algebraic_numbers
                  ==> g(x / y) = g x / g y)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`algebraic_numbers`; `complex_ring`; `g:complex->complex`]
    FIELD_HOMOMORPHISM_INV) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_REWRITE_TAC[FIELD_ALGEBRAIC_NUMBERS; ALGEBRAIC_NUMBERS_ARITH;
    COMPLEX_RING_OF_INT; COMPLEX_RING_OF_NUM; COMPLEX_RING_POW;
    COMPLEX_RING_INV; COMPLEX_RING_CLAUSES; CONJUNCT2 ALGEBRAIC_NUMBERS] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[complex_sub; complex_div] THEN
  ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED; GSYM ALGEBRAIC_NUMBERS_INV]);;

let BEAL_QBAR_ENDO_HOM = prove
 (`!g. ring_homomorphism(algebraic_numbers,algebraic_numbers) g
       ==> ring_homomorphism(algebraic_numbers,complex_ring) g`,
  ASM_SMT_TAC[ring_homomorphism; ALGEBRAIC_NUMBERS; COMPLEX_RING_CLAUSES]);;
