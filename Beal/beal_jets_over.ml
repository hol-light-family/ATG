(* ========================================================================= *)
(* The extension of coefficients A tensor O_K of a commutative ring A by the *)
(* ring of integers of a number field K, its two structure maps, its         *)
(* coordinates in the chosen integral basis, the lift of a pair of ring      *)
(* homomorphisms, and the literal map from O_K / n when n = 0 in A.          *)
(*                                                                           *)
(*   beal_jets_over k a               the ring A tensor O_K                  *)
(*   beal_jets_over_l k a, beal_jets_over_r k a                              *)
(*                                    its two structure maps                 *)
(*   beal_jets_over_ix k              the number d of indices (an index is   *)
(*                                    i:num with i < d)                      *)
(*   beal_jets_over_basis k           the chosen basis of O_K over Z         *)
(*                                    (num->K)                               *)
(*   beal_jets_over_equiv k a         the coordinates in the base change of  *)
(*                                    the basis                              *)
(*   beal_jets_over_proj k a i        the coordinate number i                *)
(*   BEAL_JETS_OVER_FINITE            the ring is finite if a is             *)
(*   BEAL_JETS_OVER_PROJ_R, _PROJ_L_MUL, _SUM, _PROJ_MUL_LEFT                *)
(*                                    the coordinates of r z, of l c * x and *)
(*                                    of a product; the expansion of x       *)
(*   beal_jets_over_lift k a b f g    the lift of f and g                    *)
(*   BEAL_JETS_OVER_LIFT_L, _LIFT_R   the lift on l x, on r z                *)
(*   beal_jets_over_literal k a n     the literal map                        *)
(*   BEAL_JETS_OVER_LITERAL_MOD_O, _LITERAL_PROJ                             *)
(*                                    the literal map on the class of x; its *)
(*                                    coordinates                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - K is k:K ring with number_field k (NUMBER_FIELD_IMP_FIELD gives         *)
(*   field k), O_K is ring_of_integers k, A is a:A ring of any type (as in   *)
(*   Beal/beal_residue.ml).                                                  *)
(* - A tensor_Z O_K is the tensor product of rings of Algebra/algebras.ml:   *)
(*     tensor_ring (integer_ring,a,ring_of_integers k)                       *)
(*                 (ring_of_int a,ring_of_int k)   : ((A#K->int)->bool)ring  *)
(*   (both structure maps are ring homomorphisms for EVERY a and k, so the   *)
(*   ring, l, r and lift need no hypothesis on k); l is tensor_ring_inl      *)
(*   (x |-> x (x) 1), r is tensor_ring_inr (z |-> 1 (x) z), the lift of f    *)
(*   and g is tensor_ring_lift. A pure tensor x (x) z is written l x * r z   *)
(*   (TENSOR_RING_MUL_INL_INR).                                              *)
(* - Bases as in Beal/beal_residue.ml: the number of indices is              *)
(*   d = beal_jets_over_ix k = extension_degree                              *)
(*   (subfield_generated k {},k) I, an index is i:num with i < d; the basis  *)
(*   of O_K over Z is w = beal_jets_over_basis k : num->K, chosen by @ with  *)
(*     free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w      *)
(*   (BEAL_JETS_OVER_BASIS, from RING_OF_INTEGERS_FREE), and the coordinate  *)
(*   i of z in it is basis_coordinates (..) (ring_of_int k) d w z i          *)
(*   (an integer; its cast to A is ring_of_int a).                           *)
(* - The coordinates in the base change 1 (x) w i of the basis:              *)
(*   beal_jets_over_equiv k a x is the family c:num->A, ARB outside          *)
(*   {i | i < d} (an element of product_group {i | i < d}                    *)
(*   (\i. ring_additive_group a), as the families of coordinates of          *)
(*   Beal/beal_residue.ml), with x the sum over i < d of                     *)
(*   l (c i) * r (w i); it is chosen by @. beal_jets_over_proj k a i x is    *)
(*   beal_jets_over_equiv k a x i.                                           *)
(* - beal_jets_over_lift takes the target ring as the argument b:B ring      *)
(*   (tensor_ring_lift needs it).                                            *)
(* - beal_jets_over_literal k a n is beal_residue_mod_o_lift k n of          *)
(*   beal_jets_over_r k a; that n = 0 in A is the hypothesis                 *)
(*   ring_of_num a n = ring_0 a of the statements. The integers modulo n     *)
(*   are integer_mod_ring n, a ring homomorphism from them to A is f:int->A  *)
(*   with ring_homomorphism (integer_mod_ring n,a) f, and the coordinates    *)
(*   of a residue class in the basis are beal_residue_mod_o_equiv k d w n.   *)
(* - Statements with an index i have the hypothesis i < d; nothing is said   *)
(*   about the coordinates at i >= d (they are ARB).                         *)
(* - beal_jets_over_lift and its laws (BEAL_JETS_OVER_LIFT, _LIFT_L,         *)
(*   _LIFT_R) have no hypothesis on k. BEAL_JETS_OVER_LITERAL and            *)
(*   BEAL_JETS_OVER_LITERAL_MOD_O have field k, which the lifts of           *)
(*   Beal/beal_residue.ml ask for.                                           *)
(* Typing and existence: BEAL_JETS_OVER_L, _R (the structure maps are ring   *)
(* homomorphisms), _L_IN_CARRIER, _R_IN_CARRIER (their values), _BASIS (the  *)
(* chosen basis is a basis), _EQUIV (an additive isomorphism onto the        *)
(* product), _PROJ (an additive homomorphism), _LIFT, _LITERAL (ring         *)
(* homomorphisms), _CAST_ZERO (n = 0 in A gives n = 0 in A tensor O_K),      *)
(* _PROJ_IN, _BASIS_IN (the coordinates lie in A, the basis in O_K).         *)
(* Lemmas:                                                                   *)
(*   BEAL_JETS_OVER_STRUCTURE     the two structure maps from the integers   *)
(*   BEAL_JETS_OVER_ADDITIVE_SUM  an additive map commutes with ring_sum     *)
(*   BEAL_JETS_OVER_LINEAR_EQ     additive maps on A tensor O_K that agree   *)
(*                                on the pure tensors l x * r z are equal    *)
(*   BEAL_TENSOR_NORM_OVER_FUNCTIONAL, _OVER_COORD   the coordinate          *)
(*                                functionals for a GIVEN free basis of O_K, *)
(*                                with no hypothesis on k (tensor_lift of    *)
(*                                (a,z) |-> a * coordinate i of z); used in  *)
(*                                Beal/beal_lib_tensor_norm.ml               *)
(*   BEAL_JETS_OVER_COORD, _COORD_UNIQUE   the coordinate functionals for    *)
(*                                the chosen basis                           *)
(*   BEAL_JETS_OVER_PROJ_LEMMA    the calculus of the coordinates in one     *)
(*                                statement (typing of the coordinate        *)
(*                                family, additivity, values on pure         *)
(*                                tensors, expansion, uniqueness)            *)
(*   BEAL_JETS_OVER_LIFT_LEMMA    the four lift statements in one            *)
(* The statement BEAL_JETS_OVER_EQUIV stands below the definition of         *)
(* beal_jets_over_proj (its proof uses the calculus of the coordinates).     *)
(* Inputs: Beal/beal_residue.ml (beal_residue_mod_o and its lift);           *)
(* Algebra/algebras.ml (tensor_ring and its universal property),             *)
(* Algebra/tensor.ml (tensor_lift), Library/ring_det.ml (free_basis,         *)
(* basis_coordinates), ANT/numfield.ml.                                      *)
(* The three statements on literals are proved from                          *)
(* BEAL_RESIDUE_MOD_O_LIFT, _LIFT_MOD_O and _EQUIV_MOD_O of                  *)
(* Beal/beal_residue.ml.                                                     *)
(* A trap for proofs: the type variable K of the field is also the name of   *)
(* the index type variable of some library theorems                          *)
(* (RING_HOMOMORPHISM_SUM): instantiate that type first.                     *)
(* Arithmetic priority: num (the file has no real number; every natural      *)
(* number binder is annotated all the same).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 43 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_residue.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring and its two structure maps.                                      *)
(* ------------------------------------------------------------------------- *)

(* The extension of coefficients by the ring of integers of K *)
let beal_jets_over = new_definition
 `beal_jets_over (k:K ring) (a:A ring) =
    tensor_ring (integer_ring,a,ring_of_integers k)
                (ring_of_int a,ring_of_int k)`;;

let beal_jets_over_l = new_definition
 `beal_jets_over_l (k:K ring) (a:A ring) =
    tensor_ring_inl (integer_ring,a,ring_of_integers k)
                    (ring_of_int a,ring_of_int k)`;;

let beal_jets_over_r = new_definition
 `beal_jets_over_r (k:K ring) (a:A ring) =
    tensor_ring_inr (integer_ring,a,ring_of_integers k)
                    (ring_of_int a,ring_of_int k)`;;

(* The two structure maps of the tensor product are ring homomorphisms from  *)
(* the integers.                                                             *)
let BEAL_JETS_OVER_STRUCTURE = prove
 (`!(k:K ring) (a:A ring).
        ring_homomorphism (integer_ring,a) (ring_of_int a) /\
        ring_homomorphism (integer_ring,ring_of_integers k) (ring_of_int k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  MP_TAC(ISPEC `ring_of_integers (k:K ring)`
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  REWRITE_TAC[RING_OF_INTEGERS]);;

(* beal_jets_over_l k a is a ring homomorphism *)
let BEAL_JETS_OVER_L = prove
 (`!(k:K ring) (a:A ring).
        ring_homomorphism (a,beal_jets_over k a) (beal_jets_over_l k a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_over; beal_jets_over_l] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_TENSOR_RING_INL THEN
  REWRITE_TAC[BEAL_JETS_OVER_STRUCTURE]);;

(* beal_jets_over_r k a is a ring homomorphism *)
let BEAL_JETS_OVER_R = prove
 (`!(k:K ring) (a:A ring).
        ring_homomorphism (ring_of_integers k,beal_jets_over k a)
                          (beal_jets_over_r k a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_over; beal_jets_over_r] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_TENSOR_RING_INR THEN
  REWRITE_TAC[BEAL_JETS_OVER_STRUCTURE]);;

(* The values of the structure maps: typing *)
let BEAL_JETS_OVER_L_IN_CARRIER = prove
 (`!(k:K ring) (a:A ring) x.
        x IN ring_carrier a
        ==> beal_jets_over_l k a x IN ring_carrier (beal_jets_over k a)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `a:A ring`] BEAL_JETS_OVER_L) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

let BEAL_JETS_OVER_R_IN_CARRIER = prove
 (`!(k:K ring) (a:A ring) z.
        z IN ring_carrier (ring_of_integers k)
        ==> beal_jets_over_r k a z IN ring_carrier (beal_jets_over k a)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `a:A ring`] BEAL_JETS_OVER_R) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral basis and the coordinates.                                   *)
(* ------------------------------------------------------------------------- *)

(* The number of indices *)
let beal_jets_over_ix = new_definition
 `beal_jets_over_ix (k:K ring) =
    extension_degree (subfield_generated k {},k) I`;;

(* A basis of the ring of integers over Z *)
let beal_jets_over_basis = new_definition
 `beal_jets_over_basis (k:K ring) =
    @w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (beal_jets_over_ix k) w`;;

(* The existence theorem of the choice in beal_jets_over_basis *)
let BEAL_JETS_OVER_BASIS = prove
 (`!k:K ring.
        number_field k
        ==> free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                       (beal_jets_over_ix k) (beal_jets_over_basis k)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  REWRITE_TAC[beal_jets_over_basis; beal_jets_over_ix] THEN
  DISCH_THEN(ACCEPT_TAC o SELECT_RULE));;

(* ------------------------------------------------------------------------- *)
(* Lemmas: additive maps and finite sums, additive maps on the tensor        *)
(* product are determined by the pure tensors                                *)
(* (MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_RING), and                           *)
(* the coordinate functionals of the base change of a free basis (from       *)
(* tensor_lift), in particular of the chosen basis.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_OVER_ADDITIVE_SUM = prove
 (`!(r:A ring) (s:B ring) f (t:C->bool) h.
        group_homomorphism (ring_additive_group r,ring_additive_group s) f /\
        FINITE t /\ (!i. i IN t ==> h i IN ring_carrier r)
        ==> f (ring_sum r t h) = ring_sum s t (\i. f (h i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_additive_group (r:A ring)`; `ring_additive_group (s:B ring)`;
    `f:A->B`; `t:C->bool`; `h:C->A`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
               GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `t:C->bool` THEN ASM_REWRITE_TAC[SUBSET_RESTRICT]);;

let BEAL_JETS_OVER_LINEAR_EQ = prove
 (`!(k:K ring) (a:A ring) (s:B ring) f g.
        group_homomorphism
          (ring_additive_group (beal_jets_over k a),ring_additive_group s) f /\
        group_homomorphism
          (ring_additive_group (beal_jets_over k a),ring_additive_group s) g /\
        (!x z. x IN ring_carrier a /\ z IN ring_carrier (ring_of_integers k)
               ==> f (ring_mul (beal_jets_over k a)
                        (beal_jets_over_l k a x) (beal_jets_over_r k a z)) =
                   g (ring_mul (beal_jets_over k a)
                        (beal_jets_over_l k a x) (beal_jets_over_r k a z)))
        ==> !y. y IN ring_carrier (beal_jets_over k a) ==> f y = g y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(ISPECL [`k:K ring`; `a:A ring`]
    BEAL_JETS_OVER_STRUCTURE) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `a:A ring`; `ring_of_integers (k:K ring)`;
    `ring_of_int (a:A ring)`; `ring_of_int (k:K ring)`;
    `algebra_module (integer_ring,s) (ring_of_int (s:B ring))`;
    `f:((A#K->int)->bool)->B`; `g:((A#K->int)->bool)->B`]
   MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
  ASM_REWRITE_TAC[GSYM beal_jets_over] THEN DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[MODULE_ALGEBRA_MODULE; RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING;
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING;
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`integer_ring`; `a:A ring`; `ring_of_integers (k:K ring)`;
      `ring_of_int (a:A ring)`; `ring_of_int (k:K ring)`; `x:A`; `y:K`]
     TENSOR_RING_MUL_INL_INR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM beal_jets_over; GSYM beal_jets_over_l;
                GSYM beal_jets_over_r] THEN
    ASM_SIMP_TAC[]] THEN
  SIMP_TAC[MODULE_ALGEBRA_MODULE; RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  (CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[algebra_module]]) THEN
  MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
  REWRITE_TAC[beal_jets_over] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE THEN
  ASM_REWRITE_TAC[]);;

(* The coordinate functionals of the base change of a GIVEN free basis w of  *)
(* length d of the ring of integers, with no hypothesis on k: the functional *)
(* number i is additive and takes a (x) z to a * coordinate i of z (it is    *)
(* the tensor_lift of that bilinear map); together the functionals expand    *)
(* every element in the family 1 (x) w i and recover the coefficients of an  *)
(* expansion. BEAL_JETS_OVER_COORD below is the case of the chosen basis.    *)
(* The general forms carry the prefix of Beal/beal_lib_tensor_norm.ml, which *)
(* uses them (BEAL_TENSOR_NORM_OVER_FREE).                                   *)
let BEAL_TENSOR_NORM_OVER_FUNCTIONAL = prove
 (`!(k:K ring) (a:A ring) (d:num) (w:num->K) (i:num).
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w
        ==> ?P. group_homomorphism
                  (ring_additive_group (beal_jets_over k a),
                   ring_additive_group a) P /\
                !x z. x IN ring_carrier a /\
                      z IN ring_carrier (ring_of_integers k)
                      ==> P (ring_mul (beal_jets_over k a)
                               (beal_jets_over_l k a x)
                               (beal_jets_over_r k a z)) =
                          ring_mul a x
                            (ring_of_int a
                               (basis_coordinates
                                  (integer_ring,ring_of_integers k)
                                  (ring_of_int k) d w z i))`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(SPEC_ALL BEAL_JETS_OVER_STRUCTURE) THEN
  ABBREV_TAC `ok = ring_of_integers (k:K ring)` THEN
  ABBREV_TAC
   `b = \(y:A) (z:K). ring_mul a y
          (ring_of_int a (basis_coordinates (integer_ring,ok)
                            (ring_of_int k) d w z i))` THEN
  MP_TAC(ISPECL
   [`integer_ring`; `ring_additive_group (a:A ring)`;
    `\(n:int) (x:A). ring_mul a (ring_of_int a n) x`;
    `ring_additive_group (ok:K ring)`;
    `\(n:int) (z:K). ring_mul ok (ring_of_int k n) z`;
    `ring_additive_group (a:A ring)`;
    `\(n:int) (x:A). ring_mul a (ring_of_int a n) x`;
    `b:A->K->A`] TENSOR_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[module_bilinear; module_homomorphism; GROUP_HOMOMORPHISM;
      RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; INTEGER_RING; IN_UNIV;
      GSYM(ISPECL [`integer_ring`; `ok:K ring`; `ring_of_int (k:K ring)`]
        algebra_module);
      MODULE_ALGEBRA_MODULE] THEN EXPAND_TAC "b" THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL; RING_OF_INT; RING_ADD_RDISTRIB; RING_MUL_ASSOC];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_INT] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[BASIS_COORDINATES_ADD; INTEGER_RING; RING_OF_INT_ADD;
         RING_ADD_LDISTRIB; RING_OF_INT];
        MAP_EVERY X_GEN_TAC [`n:int`; `z:K`] THEN DISCH_TAC THEN
        ASM_SIMP_TAC[BASIS_COORDINATES_LMUL; INTEGER_RING; IN_UNIV;
          RING_OF_INT_MUL] THEN
        RING_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(ISPECL [`integer_ring`; `ok:K ring`;
    `ring_of_int (k:K ring)`] algebra_module); RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
   ASSUME_TAC) THEN
  ASM_SIMP_TAC[GSYM RING_ADDITIVE_GROUP_TENSOR_RING] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o ONCE_DEPTH_CONV)
   [algebra_module] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC
   `tensor_lift integer_ring
      (algebra_module (integer_ring,a) (ring_of_int (a:A ring)),
       algebra_module (integer_ring,ok) (ring_of_int (k:K ring)))
      (algebra_module (integer_ring,a) (ring_of_int a)) (b:A->K->A)` THEN
  ASM_REWRITE_TAC[beal_jets_over; beal_jets_over_l; beal_jets_over_r] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `a:A ring`; `ok:K ring`;
    `ring_of_int (a:A ring)`; `ring_of_int (k:K ring)`; `x:A`; `z:K`]
   TENSOR_RING_MUL_INL_INR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[] THEN EXPAND_TAC "b" THEN REWRITE_TAC[]);;

let BEAL_TENSOR_NORM_OVER_COORD = prove
 (`!(k:K ring) (a:A ring) (d:num) (w:num->K).
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w
        ==> ?P. (!i. group_homomorphism
                       (ring_additive_group (beal_jets_over k a),
                        ring_additive_group a) (P i)) /\
                (!i x z. x IN ring_carrier a /\
                         z IN ring_carrier (ring_of_integers k)
                         ==> P i (ring_mul (beal_jets_over k a)
                                    (beal_jets_over_l k a x)
                                    (beal_jets_over_r k a z)) =
                             ring_mul a x
                               (ring_of_int a
                                  (basis_coordinates
                                     (integer_ring,ring_of_integers k)
                                     (ring_of_int k) d w z i))) /\
                (!y. y IN ring_carrier (beal_jets_over k a)
                     ==> ring_sum (beal_jets_over k a)
                           {i | i < d}
                           (\i. ring_mul (beal_jets_over k a)
                                  (beal_jets_over_l k a (P i y))
                                  (beal_jets_over_r k a
                                     (w i))) = y) /\
                (!c j. (!i. i < d
                            ==> c i IN ring_carrier a) /\
                       j < d
                       ==> P j (ring_sum (beal_jets_over k a)
                                  {i | i < d}
                                  (\i. ring_mul (beal_jets_over k a)
                                         (beal_jets_over_l k a (c i))
                                         (beal_jets_over_r k a
                                            (w i)))) =
                           c j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `i:num` (SPEC_ALL BEAL_TENSOR_NORM_OVER_FUNCTIONAL)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `P:num->((A#K->int)->bool)->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_ASSUME_TAC(SPEC_ALL BEAL_JETS_OVER_STRUCTURE) THEN
  ASSUME_TAC(SPEC_ALL BEAL_JETS_OVER_L) THEN
  ASSUME_TAC(SPEC_ALL BEAL_JETS_OVER_R) THEN
  ABBREV_TAC `ok = ring_of_integers (k:K ring)` THEN
  ABBREV_TAC `O = beal_jets_over (k:K ring) (a:A ring)` THEN
  ABBREV_TAC `Lm = beal_jets_over_l (k:K ring) (a:A ring)` THEN
  ABBREV_TAC `Rm = beal_jets_over_r (k:K ring) (a:A ring)` THEN
  SUBGOAL_THEN
   `(!x:A. x IN ring_carrier a
           ==> (Lm x:(A#K->int)->bool) IN ring_carrier O) /\
    (!z:K. z IN ring_carrier ok
           ==> (Rm z:(A#K->int)->bool) IN ring_carrier O) /\
    (!i. i < d ==> (w:num->K) i IN ring_carrier ok) /\
    (!i y. y IN ring_carrier O
           ==> (P:num->((A#K->int)->bool)->A) i y IN ring_carrier a)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[FREE_BASIS_IN_CARRIER];
      RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
                                  SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`O:((A#K->int)->bool)ring`; `a:A ring`;
      `(P:num->((A#K->int)->bool)->A) j`; `{i:num | i < d}`;
      `\i:num. ring_mul O ((Lm:A->(A#K->int)->bool) (c i))
                          ((Rm:K->(A#K->int)->bool) (w i))`]
     BEAL_JETS_OVER_ADDITIVE_SUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
    DISCH_THEN(K ALL_TAC) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum a {i:num | i < d}
        (\i. if i = j then (c:num->A) j else ring_0 a)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; BASIS_COORDINATES_BASIS; INTEGER_RING;
       RING_OF_INT_1; RING_OF_INT_0; RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM]]] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `a:A ring`; `O:((A#K->int)->bool)ring`;
    `\y:(A#K->int)->bool. y`;
    `\y. ring_sum O {i:num | i < d}
           (\i. ring_mul O ((Lm:A->(A#K->int)->bool)
                              ((P:num->((A#K->int)->bool)->A) i y))
                           ((Rm:K->(A#K->int)->bool) (w i)))`]
   BEAL_JETS_OVER_LINEAR_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE; RING_SUM] THEN
    MAP_EVERY X_GEN_TAC [`y:(A#K->int)->bool`; `y':(A#K->int)->bool`] THEN
    STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum O {i:num | i < d}
        (\i. ring_add O
               (ring_mul O ((Lm:A->(A#K->int)->bool)
                              ((P:num->((A#K->int)->bool)->A) i y))
                           ((Rm:K->(A#K->int)->bool) (w i)))
               (ring_mul O (Lm (P i y')) (Rm (w i))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(P:num->((A#K->int)->bool)->A) i (ring_add O y y') =
        ring_add a (P i y) (P i y')`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `!i. group_homomorphism
                (ring_additive_group (O:((A#K->int)->bool)ring),
                 ring_additive_group (a:A ring))
                ((P:num->((A#K->int)->bool)->A) i)` THEN
        ASM_SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP];
        ALL_TAC] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_ADD_RDISTRIB];
      MATCH_MP_TAC RING_SUM_ADD THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `cz = basis_coordinates (integer_ring,ok) (ring_of_int (k:K ring)) d w
                           (z:K)` THEN
  SUBGOAL_THEN
   `(!n. (Lm:A->(A#K->int)->bool) (ring_of_int a n) = ring_of_int O n) /\
    (!n. (Rm:K->(A#K->int)->bool) (ring_of_int k n) = ring_of_int O n) /\
    (!n. ring_of_int (k:K ring) n IN ring_carrier ok)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_OF_INT; RING_OF_INTEGERS];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum O {i:num | i < d}
      (\i. ring_mul O ((Lm:A->(A#K->int)->bool) x)
             ((Rm:K->(A#K->int)->bool)
                (ring_mul ok (ring_of_int k (cz i)) (w i))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`O:((A#K->int)->bool)ring`;
      `\i:num. (Rm:K->(A#K->int)->bool)
                 (ring_mul ok (ring_of_int k (cz i)) (w i))`;
      `(Lm:A->(A#K->int)->bool) x`; `{i:num | i < d}`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`ok:K ring`; `O:((A#K->int)->bool)ring`; `Rm:K->(A#K->int)->bool`]
     (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\i:num. ring_mul ok (ring_of_int (k:K ring) (cz i)) (w i)`;
      `{i:num | i < d}`]) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; o_DEF] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    EXPAND_TAC "cz" THEN ASM_SMT_TAC[BASIS_COORDINATES_EXPAND];
    ASM_SMT_TAC[RING_SUM_EQ; RING_HOMOMORPHISM_MUL; RING_OF_INT;
      RING_MUL_ASSOC]]);;

(* The coordinate functionals of the chosen basis together: they expand      *)
(* every element in the family 1 (x) w i, and they recover the coefficients  *)
(* of an expansion.                                                          *)
let BEAL_JETS_OVER_COORD = prove
 (`!(k:K ring) (a:A ring).
        number_field k
        ==> ?P. (!i. group_homomorphism
                       (ring_additive_group (beal_jets_over k a),
                        ring_additive_group a) (P i)) /\
                (!i x z. x IN ring_carrier a /\
                         z IN ring_carrier (ring_of_integers k)
                         ==> P i (ring_mul (beal_jets_over k a)
                                    (beal_jets_over_l k a x)
                                    (beal_jets_over_r k a z)) =
                             ring_mul a x
                               (ring_of_int a
                                  (basis_coordinates
                                     (integer_ring,ring_of_integers k)
                                     (ring_of_int k) (beal_jets_over_ix k)
                                     (beal_jets_over_basis k) z i))) /\
                (!y. y IN ring_carrier (beal_jets_over k a)
                     ==> ring_sum (beal_jets_over k a)
                           {i | i < beal_jets_over_ix k}
                           (\i. ring_mul (beal_jets_over k a)
                                  (beal_jets_over_l k a (P i y))
                                  (beal_jets_over_r k a
                                     (beal_jets_over_basis k i))) = y) /\
                (!c j. (!i. i < beal_jets_over_ix k
                            ==> c i IN ring_carrier a) /\
                       j < beal_jets_over_ix k
                       ==> P j (ring_sum (beal_jets_over k a)
                                  {i | i < beal_jets_over_ix k}
                                  (\i. ring_mul (beal_jets_over k a)
                                         (beal_jets_over_l k a (c i))
                                         (beal_jets_over_r k a
                                            (beal_jets_over_basis k i)))) =
                           c j)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_TENSOR_NORM_OVER_COORD THEN
  ASM_SIMP_TAC[BEAL_JETS_OVER_BASIS]);;

(* The coordinates of an element are unique, and they are the values of      *)
(* the coordinate functionals.                                               *)
let BEAL_JETS_OVER_COORD_UNIQUE = prove
 (`!(k:K ring) (a:A ring).
        number_field k
        ==> ?P. (!i. group_homomorphism
                       (ring_additive_group (beal_jets_over k a),
                        ring_additive_group a) (P i)) /\
                (!i x z. x IN ring_carrier a /\
                         z IN ring_carrier (ring_of_integers k)
                         ==> P i (ring_mul (beal_jets_over k a)
                                    (beal_jets_over_l k a x)
                                    (beal_jets_over_r k a z)) =
                             ring_mul a x
                               (ring_of_int a
                                  (basis_coordinates
                                     (integer_ring,ring_of_integers k)
                                     (ring_of_int k) (beal_jets_over_ix k)
                                     (beal_jets_over_basis k) z i))) /\
                (!x c. x IN ring_carrier (beal_jets_over k a)
                       ==> (c IN EXTENSIONAL {i | i < beal_jets_over_ix k} /\
                            (!i. i < beal_jets_over_ix k
                                 ==> c i IN ring_carrier a) /\
                            ring_sum (beal_jets_over k a)
                              {i | i < beal_jets_over_ix k}
                              (\i. ring_mul (beal_jets_over k a)
                                     (beal_jets_over_l k a (c i))
                                     (beal_jets_over_r k a
                                        (beal_jets_over_basis k i))) = x <=>
                            c = RESTRICTION {i | i < beal_jets_over_ix k}
                                            (\i. P i x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A ring` o MATCH_MP BEAL_JETS_OVER_COORD) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `P:num->((A#K->int)->bool)->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:(A#K->int)->bool`; `c:num->A`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. (P:num->((A#K->int)->bool)->A) i x IN ring_carrier a`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_EXTENSIONAL_UNDEFINED THEN
      EXISTS_TAC `{i:num | i < beal_jets_over_ix (k:K ring)}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (beal_jets_over (k:K ring) (a:A ring))
        {i | i < beal_jets_over_ix k}
        (\i. ring_mul (beal_jets_over k a)
               (beal_jets_over_l k a
                  ((P:num->((A#K->int)->bool)->A) i x))
               (beal_jets_over_r k a (beal_jets_over_basis k i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* The coordinates in the base change of the basis *)
let beal_jets_over_equiv = new_definition
 `beal_jets_over_equiv (k:K ring) (a:A ring) =
    \x. @c. c IN EXTENSIONAL {i | i < beal_jets_over_ix k} /\
            (!i. i < beal_jets_over_ix k ==> c i IN ring_carrier a) /\
            ring_sum (beal_jets_over k a) {i | i < beal_jets_over_ix k}
              (\i. ring_mul (beal_jets_over k a)
                     (beal_jets_over_l k a (c i))
                     (beal_jets_over_r k a (beal_jets_over_basis k i))) = x`;;

(* The coordinate number i *)
let beal_jets_over_proj = new_definition
 `beal_jets_over_proj (k:K ring) (a:A ring) (i:num) =
    \x. beal_jets_over_equiv k a x i`;;

(* The calculus of the coordinates (the statements below are its             *)
(* consequences): the coordinate vector is in the product, the coordinates   *)
(* are additive, their values on pure tensors, the expansion, and the        *)
(* coefficients of an expansion are the coordinates.                         *)
let BEAL_JETS_OVER_PROJ_LEMMA = prove
 (`!(k:K ring) (a:A ring).
        number_field k
        ==> (!x. x IN ring_carrier (beal_jets_over k a)
                 ==> beal_jets_over_equiv k a x IN
                     cartesian_product {i | i < beal_jets_over_ix k}
                                       (\i. ring_carrier a)) /\
            (!i. i < beal_jets_over_ix k
                 ==> group_homomorphism
                       (ring_additive_group (beal_jets_over k a),
                        ring_additive_group a)
                       (beal_jets_over_proj k a i)) /\
            (!i x z. i < beal_jets_over_ix k /\ x IN ring_carrier a /\
                     z IN ring_carrier (ring_of_integers k)
                     ==> beal_jets_over_proj k a i
                           (ring_mul (beal_jets_over k a)
                              (beal_jets_over_l k a x)
                              (beal_jets_over_r k a z)) =
                         ring_mul a x
                           (ring_of_int a
                              (basis_coordinates
                                 (integer_ring,ring_of_integers k)
                                 (ring_of_int k) (beal_jets_over_ix k)
                                 (beal_jets_over_basis k) z i))) /\
            (!y. y IN ring_carrier (beal_jets_over k a)
                 ==> ring_sum (beal_jets_over k a)
                       {i | i < beal_jets_over_ix k}
                       (\i. ring_mul (beal_jets_over k a)
                              (beal_jets_over_l k a
                                 (beal_jets_over_proj k a i y))
                              (beal_jets_over_r k a
                                 (beal_jets_over_basis k i))) = y) /\
            (!c j. (!i. i < beal_jets_over_ix k ==> c i IN ring_carrier a) /\
                   j < beal_jets_over_ix k
                   ==> beal_jets_over_proj k a j
                         (ring_sum (beal_jets_over k a)
                            {i | i < beal_jets_over_ix k}
                            (\i. ring_mul (beal_jets_over k a)
                                   (beal_jets_over_l k a (c i))
                                   (beal_jets_over_r k a
                                      (beal_jets_over_basis k i)))) =
                       c j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A ring` o
    MATCH_MP BEAL_JETS_OVER_COORD_UNIQUE) THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->((A#K->int)->bool)->A`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (beal_jets_over (k:K ring) (a:A ring))
        ==> beal_jets_over_equiv k a x =
            RESTRICTION {i | i < beal_jets_over_ix k}
                        (\i. (P:num->((A#K->int)->bool)->A) i x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_over_equiv] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[SELECT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i < beal_jets_over_ix (k:K ring) /\
          x IN ring_carrier (beal_jets_over k (a:A ring))
          ==> beal_jets_over_proj k a i x =
              (P:num->((A#K->int)->bool)->A) i x`
  ASSUME_TAC THENL
   [SIMP_TAC[beal_jets_over_proj] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN ring_carrier (beal_jets_over (k:K ring) (a:A ring))
          ==> (P:num->((A#K->int)->bool)->A) i x IN ring_carrier a`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `!i. group_homomorphism
            (ring_additive_group (beal_jets_over (k:K ring) (a:A ring)),
             ring_additive_group a)
            ((P:num->((A#K->int)->bool)->A) i)` THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(P:num->((A#K->int)->bool)->A) i` THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; BEAL_JETS_OVER_L_IN_CARRIER;
                 BEAL_JETS_OVER_R_IN_CARRIER];
    X_GEN_TAC `y:(A#K->int)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`y:(A#K->int)->bool`;
      `RESTRICTION {i | i < beal_jets_over_ix (k:K ring)}
                   (\i. (P:num->((A#K->int)->bool)->A) i y)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION];
    MAP_EVERY X_GEN_TAC [`c:num->A`; `j:num`] THEN STRIP_TAC THEN
    ABBREV_TAC
     `x = ring_sum (beal_jets_over (k:K ring) (a:A ring))
            {i | i < beal_jets_over_ix k}
            (\i. ring_mul (beal_jets_over k a)
                   (beal_jets_over_l k a (c i))
                   (beal_jets_over_r k a (beal_jets_over_basis k i)))` THEN
    SUBGOAL_THEN
     `(x:(A#K->int)->bool) IN
      ring_carrier (beal_jets_over (k:K ring) (a:A ring))`
    ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`x:(A#K->int)->bool`;
      `RESTRICTION {i | i < beal_jets_over_ix (k:K ring)} (c:num->A)`]) THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_EXTENSION;
                    IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
        EXPAND_TAC "x" THEN MATCH_MP_TAC RING_SUM_EQ THEN
        SIMP_TAC[RESTRICTION; IN_ELIM_THM]];
      DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[]]]);;

(* beal_jets_over_equiv k a is an additive isomorphism onto the product *)
let BEAL_JETS_OVER_EQUIV = prove
 (`!(k:K ring) (a:A ring).
        number_field k
        ==> group_isomorphism
              (ring_additive_group (beal_jets_over k a),
               product_group {i | i < beal_jets_over_ix k}
                             (\i. ring_additive_group a))
              (beal_jets_over_equiv k a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A ring` o
    MATCH_MP BEAL_JETS_OVER_PROJ_LEMMA) THEN
  ABBREV_TAC `d = beal_jets_over_ix (k:K ring)` THEN
  ABBREV_TAC `O = beal_jets_over (k:K ring) (a:A ring)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2
   (LABEL_TAC "A") (CONJUNCTS_THEN2 (LABEL_TAC "B") (CONJUNCTS_THEN2
   (LABEL_TAC "C") (LABEL_TAC "D"))))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier O
        ==> beal_jets_over_equiv (k:K ring) (a:A ring) x =
            RESTRICTION {i | i < d} (\i. beal_jets_over_proj k a i x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:(A#K->int)->bool` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[beal_jets_over_proj; ETA_AX] THEN
    REWRITE_TAC[RESTRICTION_FIXPOINT] THEN
    USE_THEN "E" (MP_TAC o SPEC `x:(A#K->int)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[IN];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; PRODUCT_GROUP;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "E" MATCH_ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:(A#K->int)->bool`; `y:(A#K->int)->bool`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RESTRICTION_EXTENSION; IN_ELIM_THM;
                 RESTRICTION] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "A" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "E" MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `c:num->A` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_sum O {i | i < d}
        (\i. ring_mul O (beal_jets_over_l (k:K ring) (a:A ring) (c i))
                        (beal_jets_over_r k a (beal_jets_over_basis k i)))` THEN
    REWRITE_TAC[RING_SUM] THEN ASM_SIMP_TAC[RING_SUM] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `RESTRICTION {i | i < d} (c:num->A)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "D" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RESTRICTION_FIXPOINT] THEN ASM_REWRITE_TAC[IN]];
    MAP_EVERY X_GEN_TAC [`x:(A#K->int)->bool`; `y:(A#K->int)->bool`] THEN
    ASM_SIMP_TAC[IMP_CONJ; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `x = ring_sum O {i | i < d}
           (\i. ring_mul O
                  (beal_jets_over_l (k:K ring) (a:A ring)
                     (beal_jets_over_proj k a i x))
                  (beal_jets_over_r k a (beal_jets_over_basis k i))) /\
      y = ring_sum O {i | i < d}
           (\i. ring_mul O
                  (beal_jets_over_l k a (beal_jets_over_proj k a i y))
                  (beal_jets_over_r k a (beal_jets_over_basis k i)))`
     (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "C" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]]]);;

(* beal_jets_over_proj k a i is an additive homomorphism *)
let BEAL_JETS_OVER_PROJ = prove
 (`!(k:K ring) (a:A ring) (i:num).
        number_field k /\ i < beal_jets_over_ix k
        ==> group_homomorphism
              (ring_additive_group (beal_jets_over k a),
               ring_additive_group a)
              (beal_jets_over_proj k a i)`,
  SMT_TAC[BEAL_JETS_OVER_PROJ_LEMMA]);;

let BEAL_JETS_OVER_FINITE = prove
 (`!(k:K ring) (a:A ring).
        number_field k /\ FINITE (ring_carrier a)
        ==> FINITE (ring_carrier (beal_jets_over k a))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A ring` o MATCH_MP BEAL_JETS_OVER_EQUIV) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; PRODUCT_GROUP; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`beal_jets_over_equiv (k:K ring) (a:A ring)`;
    `ring_carrier (beal_jets_over (k:K ring) (a:A ring))`]
   FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT]);;

let BEAL_JETS_OVER_PROJ_R = prove
 (`!(k:K ring) (a:A ring) (i:num) z.
        number_field k /\ i < beal_jets_over_ix k /\
        z IN ring_carrier (ring_of_integers k)
        ==> beal_jets_over_proj k a i (beal_jets_over_r k a z) =
            ring_of_int a
              (basis_coordinates (integer_ring,ring_of_integers k)
                 (ring_of_int k) (beal_jets_over_ix k)
                 (beal_jets_over_basis k) z i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A ring` o
    MATCH_MP BEAL_JETS_OVER_PROJ_LEMMA) THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `ring_1 (a:A ring)`; `z:K`] o
    el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  MP_TAC(ISPECL [`k:K ring`; `a:A ring`] BEAL_JETS_OVER_L) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_OF_INT; BEAL_JETS_OVER_R_IN_CARRIER]);;

(* The coordinates of an element lie in A, the basis in the integers of K *)
let BEAL_JETS_OVER_PROJ_IN = prove
 (`!(k:K ring) (a:A ring) (i:num) x.
        number_field k /\ i < beal_jets_over_ix k /\
        x IN ring_carrier (beal_jets_over k a)
        ==> beal_jets_over_proj k a i x IN ring_carrier a`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC_ALL BEAL_JETS_OVER_PROJ) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let BEAL_JETS_OVER_BASIS_IN = prove
 (`!(k:K ring) (i:num).
        number_field k /\ i < beal_jets_over_ix k
        ==> beal_jets_over_basis k i IN ring_carrier (ring_of_integers k)`,
  MESON_TAC[BEAL_JETS_OVER_BASIS; FREE_BASIS_IN_CARRIER]);;

let BEAL_JETS_OVER_PROJ_L_MUL = prove
 (`!(k:K ring) (a:A ring) (i:num) c x.
        number_field k /\ i < beal_jets_over_ix k /\
        c IN ring_carrier a /\ x IN ring_carrier (beal_jets_over k a)
        ==> beal_jets_over_proj k a i
              (ring_mul (beal_jets_over k a) (beal_jets_over_l k a c) x) =
            ring_mul a c (beal_jets_over_proj k a i x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A ring` o
    MATCH_MP BEAL_JETS_OVER_PROJ_LEMMA) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_OVER_BASIS) THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `a:A ring`] BEAL_JETS_OVER_L) THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `a:A ring`] BEAL_JETS_OVER_R) THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `a:A ring`] BEAL_JETS_OVER_L_IN_CARRIER) THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `a:A ring`] BEAL_JETS_OVER_R_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(!j. j < beal_jets_over_ix (k:K ring)
         ==> beal_jets_over_proj k (a:A ring) j x IN ring_carrier a) /\
    (!j. j < beal_jets_over_ix (k:K ring)
         ==> beal_jets_over_basis k j IN ring_carrier (ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_OVER_PROJ_IN; BEAL_JETS_OVER_BASIS_IN];
    ALL_TAC] THEN
  ABBREV_TAC `d = beal_jets_over_ix (k:K ring)` THEN
  ABBREV_TAC `w = beal_jets_over_basis (k:K ring)` THEN
  ABBREV_TAC `O = beal_jets_over (k:K ring) (a:A ring)` THEN
  ABBREV_TAC `Lm = beal_jets_over_l (k:K ring) (a:A ring)` THEN
  ABBREV_TAC `Rm = beal_jets_over_r (k:K ring) (a:A ring)` THEN
  ABBREV_TAC `pr = beal_jets_over_proj (k:K ring) (a:A ring)` THEN
  SUBGOAL_THEN
   `ring_mul O ((Lm:A->(A#K->int)->bool) c) x =
    ring_sum O {j:num | j < d}
      (\j. ring_mul O (Lm (ring_mul a c
                             ((pr:num->((A#K->int)->bool)->A) j x)))
                      ((Rm:K->(A#K->int)->bool) (w j)))`
  SUBST1_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\j:num. ring_mul a c ((pr:num->((A#K->int)->bool)->A) j x)`;
      `i:num`]) THEN
    ASM_SIMP_TAC[RING_MUL]] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul O ((Lm:A->(A#K->int)->bool) c)
      (ring_sum O {j:num | j < d}
         (\j. ring_mul O (Lm ((pr:num->((A#K->int)->bool)->A) j x))
                         ((Rm:K->(A#K->int)->bool) (w j))))` THEN
  CONJ_TAC THENL [AP_TERM_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:((A#K->int)->bool)ring`;
    `\j:num. ring_mul O ((Lm:A->(A#K->int)->bool)
                           ((pr:num->((A#K->int)->bool)->A) j x))
                        ((Rm:K->(A#K->int)->bool) (w j))`;
    `(Lm:A->(A#K->int)->bool) c`; `{j:num | j < d}`] RING_SUM_LMUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL] THEN
  MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]);;

let BEAL_JETS_OVER_SUM = prove
 (`!(k:K ring) (a:A ring) x.
        number_field k /\ x IN ring_carrier (beal_jets_over k a)
        ==> ring_sum (beal_jets_over k a) {i | i < beal_jets_over_ix k}
              (\i. ring_mul (beal_jets_over k a)
                     (beal_jets_over_l k a (beal_jets_over_proj k a i x))
                     (beal_jets_over_r k a (beal_jets_over_basis k i))) =
            x`,
  SMT_TAC[BEAL_JETS_OVER_PROJ_LEMMA]);;

let BEAL_JETS_OVER_PROJ_MUL_LEFT = prove
 (`!(k:K ring) (a:A ring) (i:num) x y.
        number_field k /\ i < beal_jets_over_ix k /\
        x IN ring_carrier (beal_jets_over k a) /\
        y IN ring_carrier (beal_jets_over k a)
        ==> beal_jets_over_proj k a i (ring_mul (beal_jets_over k a) x y) =
            ring_sum a {j | j < beal_jets_over_ix k}
              (\j. ring_mul a (beal_jets_over_proj k a j y)
                     (beal_jets_over_proj k a i
                        (ring_mul (beal_jets_over k a) x
                           (beal_jets_over_r k a
                              (beal_jets_over_basis k j)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A ring` o
    MATCH_MP BEAL_JETS_OVER_PROJ_LEMMA) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_OVER_BASIS) THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `a:A ring`] BEAL_JETS_OVER_L_IN_CARRIER) THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `a:A ring`] BEAL_JETS_OVER_R_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:K ring`; `a:A ring`; `i:num`]
    BEAL_JETS_OVER_PROJ_L_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!j. j < beal_jets_over_ix (k:K ring)
         ==> beal_jets_over_proj k (a:A ring) j y IN ring_carrier a) /\
    (!j. j < beal_jets_over_ix (k:K ring)
         ==> beal_jets_over_basis k j IN ring_carrier (ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_OVER_PROJ_IN; BEAL_JETS_OVER_BASIS_IN];
    ALL_TAC] THEN
  ABBREV_TAC `d = beal_jets_over_ix (k:K ring)` THEN
  ABBREV_TAC `w = beal_jets_over_basis (k:K ring)` THEN
  ABBREV_TAC `O = beal_jets_over (k:K ring) (a:A ring)` THEN
  ABBREV_TAC `Lm = beal_jets_over_l (k:K ring) (a:A ring)` THEN
  ABBREV_TAC `Rm = beal_jets_over_r (k:K ring) (a:A ring)` THEN
  ABBREV_TAC `pr = beal_jets_over_proj (k:K ring) (a:A ring)` THEN
  SUBGOAL_THEN
   `ring_mul O x y =
    ring_sum O {j:num | j < d}
      (\j. ring_mul O ((Lm:A->(A#K->int)->bool)
                         ((pr:num->((A#K->int)->bool)->A) j y))
                      (ring_mul O x ((Rm:K->(A#K->int)->bool) (w j))))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_mul O x
        (ring_sum O {j:num | j < d}
           (\j. ring_mul O ((Lm:A->(A#K->int)->bool)
                              ((pr:num->((A#K->int)->bool)->A) j y))
                           ((Rm:K->(A#K->int)->bool) (w j))))` THEN
    CONJ_TAC THENL [AP_TERM_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`O:((A#K->int)->bool)ring`;
      `\j:num. ring_mul O ((Lm:A->(A#K->int)->bool)
                             ((pr:num->((A#K->int)->bool)->A) j y))
                          ((Rm:K->(A#K->int)->bool) (w j))`;
      `x:(A#K->int)->bool`; `{j:num | j < d}`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!x u v. x IN ring_carrier (r:B ring) /\ u IN ring_carrier r /\
              v IN ring_carrier r
              ==> ring_mul r x (ring_mul r u v) =
                  ring_mul r u (ring_mul r x v)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:((A#K->int)->bool)ring`; `a:A ring`;
    `(pr:num->((A#K->int)->bool)->A) i`; `{j:num | j < d}`;
    `\j:num. ring_mul O ((Lm:A->(A#K->int)->bool)
                           ((pr:num->((A#K->int)->bool)->A) j y))
                        (ring_mul O x ((Rm:K->(A#K->int)->bool) (w j)))`]
   BEAL_JETS_OVER_ADDITIVE_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th])] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The lift of a pair of ring homomorphisms.                                 *)
(* ------------------------------------------------------------------------- *)

let beal_jets_over_lift = new_definition
 `beal_jets_over_lift (k:K ring) (a:A ring) (b:B ring) (f:A->B) (g:K->B) =
    tensor_ring_lift (integer_ring,a,ring_of_integers k,b)
                     (ring_of_int a,ring_of_int k) (f,g)`;;

(* The universal property of the tensor product at beal_jets_over (the four  *)
(* statements below are its conjuncts).                                      *)
let BEAL_JETS_OVER_LIFT_LEMMA = prove
 (`!(k:K ring) (a:A ring) (b:B ring) f g.
        ring_homomorphism (a,b) f /\
        ring_homomorphism (ring_of_integers k,b) g
        ==> ring_homomorphism (beal_jets_over k a,b)
                              (beal_jets_over_lift k a b f g) /\
            (!x z. x IN ring_carrier a /\
                   z IN ring_carrier (ring_of_integers k)
                   ==> beal_jets_over_lift k a b f g
                         (ring_mul (beal_jets_over k a)
                            (beal_jets_over_l k a x)
                            (beal_jets_over_r k a z)) =
                       ring_mul b (f x) (g z)) /\
            (!x. x IN ring_carrier a
                 ==> beal_jets_over_lift k a b f g (beal_jets_over_l k a x) =
                     f x) /\
            (!z. z IN ring_carrier (ring_of_integers k)
                 ==> beal_jets_over_lift k a b f g (beal_jets_over_r k a z) =
                     g z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `a:A ring`; `ring_of_integers (k:K ring)`; `b:B ring`;
    `ring_of_int (a:A ring)`; `ring_of_int (k:K ring)`;
    `ring_of_int (b:B ring)`; `f:A->B`; `g:K->B`] TENSOR_RING_LIFT) THEN
  REWRITE_TAC[BEAL_JETS_OVER_STRUCTURE; algebra_homomorphism] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `n:int` THEN DISCH_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT];
      MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `b:B ring`; `g:K->B`]
        RING_HOMOMORPHISM_RING_OF_INT) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM beal_jets_over; GSYM beal_jets_over_l;
              GSYM beal_jets_over_r; GSYM beal_jets_over_lift] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `a:A ring`; `ring_of_integers (k:K ring)`;
    `ring_of_int (a:A ring)`; `ring_of_int (k:K ring)`; `x:A`; `z:K`]
   TENSOR_RING_MUL_INL_INR) THEN
  ASM_REWRITE_TAC[BEAL_JETS_OVER_STRUCTURE] THEN
  REWRITE_TAC[GSYM beal_jets_over; GSYM beal_jets_over_l;
              GSYM beal_jets_over_r] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

(* beal_jets_over_lift k a b f g is a ring homomorphism *)
let BEAL_JETS_OVER_LIFT = prove
 (`!(k:K ring) (a:A ring) (b:B ring) f g.
        ring_homomorphism (a,b) f /\
        ring_homomorphism (ring_of_integers k,b) g
        ==> ring_homomorphism (beal_jets_over k a,b)
                              (beal_jets_over_lift k a b f g)`,
  SIMP_TAC[BEAL_JETS_OVER_LIFT_LEMMA]);;

let BEAL_JETS_OVER_LIFT_L = prove
 (`!(k:K ring) (a:A ring) (b:B ring) f g x.
        ring_homomorphism (a,b) f /\
        ring_homomorphism (ring_of_integers k,b) g /\
        x IN ring_carrier a
        ==> beal_jets_over_lift k a b f g (beal_jets_over_l k a x) = f x`,
  SIMP_TAC[BEAL_JETS_OVER_LIFT_LEMMA]);;

let BEAL_JETS_OVER_LIFT_R = prove
 (`!(k:K ring) (a:A ring) (b:B ring) f g z.
        ring_homomorphism (a,b) f /\
        ring_homomorphism (ring_of_integers k,b) g /\
        z IN ring_carrier (ring_of_integers k)
        ==> beal_jets_over_lift k a b f g (beal_jets_over_r k a z) = g z`,
  SIMP_TAC[BEAL_JETS_OVER_LIFT_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Literals: the map from O_K / n when n = 0 in A.                           *)
(* ------------------------------------------------------------------------- *)

let beal_jets_over_literal = new_definition
 `beal_jets_over_literal (k:K ring) (a:A ring) (n:num) =
    beal_residue_mod_o_lift k n (beal_jets_over_r k a)`;;

(* If n = 0 in A then n = 0 in A tensor O_K *)
let BEAL_JETS_OVER_CAST_ZERO = prove
 (`!(k:K ring) (a:A ring) (n:num).
        ring_of_num a n = ring_0 a
        ==> ring_of_num (beal_jets_over k a) n = ring_0 (beal_jets_over k a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `a:A ring`] BEAL_JETS_OVER_L) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
    MP_TAC(SPEC `n:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th))) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* beal_jets_over_literal k a n is a ring homomorphism *)
let BEAL_JETS_OVER_LITERAL = prove
 (`!(k:K ring) (a:A ring) (n:num).
        field k /\ ring_of_num a n = ring_0 a
        ==> ring_homomorphism (beal_residue_mod_o k n,beal_jets_over k a)
                              (beal_jets_over_literal k a n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_over_literal] THEN
  MATCH_MP_TAC BEAL_RESIDUE_MOD_O_LIFT THEN
  ASM_SIMP_TAC[BEAL_JETS_OVER_R; BEAL_JETS_OVER_CAST_ZERO]);;

let BEAL_JETS_OVER_LITERAL_MOD_O = prove
 (`!(k:K ring) (a:A ring) (n:num) x.
        field k /\ ring_of_num a n = ring_0 a /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_over_literal k a n (beal_residue_mod_o_map k n x) =
            beal_jets_over_r k a x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_over_literal] THEN
  MATCH_MP_TAC BEAL_RESIDUE_MOD_O_LIFT_MOD_O THEN
  EXISTS_TAC `beal_jets_over (k:K ring) (a:A ring)` THEN
  ASM_SIMP_TAC[BEAL_JETS_OVER_R; BEAL_JETS_OVER_CAST_ZERO]);;

let BEAL_JETS_OVER_LITERAL_PROJ = prove
 (`!(k:K ring) (a:A ring) (n:num) f X (i:num).
        number_field k /\ ring_of_num a n = ring_0 a /\
        ring_homomorphism (integer_mod_ring n,a) f /\
        X IN ring_carrier (beal_residue_mod_o k n) /\
        i < beal_jets_over_ix k
        ==> beal_jets_over_proj k a i (beal_jets_over_literal k a n X) =
            f (beal_residue_mod_o_equiv k (beal_jets_over_ix k)
                 (beal_jets_over_basis k) n X i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `X:K->bool`]
    BEAL_RESIDUE_MOD_O_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:K`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  ASM_SIMP_TAC[BEAL_JETS_OVER_LITERAL_MOD_O; BEAL_JETS_OVER_PROJ_R] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `beal_jets_over_ix (k:K ring)`;
    `beal_jets_over_basis (k:K ring)`; `n:num`; `x:K`; `i:num`]
   BEAL_RESIDUE_MOD_O_EQUIV_MOD_O) THEN
  ASM_SIMP_TAC[BEAL_JETS_OVER_BASIS] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INTEGER_MOD_RING_OF_INT] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]));;

type_invention_error := false;;
