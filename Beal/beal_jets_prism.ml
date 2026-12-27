(* ========================================================================= *)
(* Prisms: the arithmetic data A_inf tensor O_E for local jets (a ring with  *)
(* constants from O_E, evaluations at every Frobenius shift and branch,      *)
(* Teichmuller elements, the kernel generators xi s and their factors eta, a *)
(* first-order error D with its comparison BEAL_JETS_PRISM_CLEAR, and three  *)
(* contact estimates), the normalized valuation w, the products coeta, and   *)
(* the lemmas BEAL_JETS_PRISM_COMMON_TEICH and BEAL_JETS_PRISM_BEZOUT.       *)
(*                                                                           *)
(*   beal_jets_slot k           the SET of the slots: the pairs              *)
(*                              (s,g):num#(K->complex) with g IN             *)
(*                              complex_embeddings k (the shift is FST i,    *)
(*                              the branch SND i)                            *)
(*   P:beal_prism               a prism: a tuple (type abbreviation over the *)
(*                              type variables K and R) with                 *)
(*                              beal_jets_prism k p f P                      *)
(*   beal_jets_prism_ring P : R ring        its ring                         *)
(*   beal_jets_prism_of P : K->R            the constants                    *)
(*   beal_jets_prism_ev P : slot->R->cp     the evaluations                  *)
(*   beal_jets_prism_is_teich P : R->bool   the Teichmuller elements         *)
(*   beal_jets_prism_teich P : num->cp->R   the Teichmuller lifts            *)
(*   beal_jets_prism_xi P : num->R          the kernel generators xi         *)
(*   beal_jets_prism_eta P : slot->R        their factors eta                *)
(*   beal_jets_prism_d P : complex->cp      the first-order error D          *)
(*   the conditions of beal_jets_prism, as theorems:                         *)
(*                              BEAL_JETS_PRISM_EV_OF, _NORM_EV_LE_ONE,      *)
(*                              _TEICH_ONE, _TEICH_MUL,                      *)
(*                              _TEICH_NE, _TEICH_CONSISTENT,                *)
(*                              _IS_TEICH_TEICH, _EV_TEICH, _XI_DEF,         *)
(*                              _XI_EQ_PROD, _XI_REGULAR, _KER, _EV_ETA_NE,  *)
(*                              _D_ADD, _D_MUL, _CLEAR,                      *)
(*                              _CONTACT_DISCR, _CONTACT_UNRAM,              *)
(*                              _CONTACT_FROB                                *)
(*   beal_jets_prism_w p f P i x  the normalized valuation w of x at the     *)
(*                              slot i; BEAL_JETS_PRISM_W_NONNEG, _W_ONE,    *)
(*                              _W_MUL, _W_POW, _TEICH_W                     *)
(*   BEAL_JETS_PRISM_ETA_DVD_XI, _EV_ETA_SELF                                *)
(*                              the branch parameters                        *)
(*   BEAL_JETS_PRISM_TEICH_POW, _TEICH_PROD, _W_PROD, _COMMON_TEICH          *)
(*                              Teichmuller elements: powers, products, the  *)
(*                              common clearing                              *)
(*   beal_jets_prism_coeta k P i  the product coeta of the branch parameters *)
(*                              at the shift of i except the one of i        *)
(*   BEAL_JETS_PRISM_COETA_MUL, _EV_COETA_SELF, _EV_COETA_OTHER, _BEZOUT     *)
(*                              the complementary products and the Bezout    *)
(*                              certificate                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The field E is k:K ring with number_field k; O_E is ring_of_integers k. *)
(*   The prime p comes with an absolute value f on the algebraic numbers,    *)
(*   beal_pabs p f (Beal/beal_cyclic_jets.ml; prime p is part of it); C_p is *)
(*   pbeal_cp f (type cp) with the norm pbeal_cnorm f and the embedding      *)
(*   pbeal_cemb f of the algebraic numbers (Beal/pbeal_m4_defs.ml,           *)
(*   Beal/pbeal_m4_cp.ml). The element p of C_p is                           *)
(*   ring_of_num (pbeal_cp f) p.                                             *)
(* - A BRANCH, a homomorphism from E to C_p, is a complex embedding g of k   *)
(*   (g IN complex_embeddings k: its values are algebraic numbers) and       *)
(*   stands for pbeal_cemb f o g. So the value of a branch at x in E is      *)
(*   pbeal_cemb f (g x) where an element of C_p is meant, and the norm of an *)
(*   expression in such values is f of the complex expression: the           *)
(*   hypothesis of BEAL_JETS_PRISM_CONTACT_FROB is                           *)
(*   f (h x - g x pow p) < &1, and the norm of the discriminant of E is      *)
(*   f (Cx (real_of_int (number_field_discriminant k))). The sums and        *)
(*   products over all branches run over complex_embeddings k (finite, of    *)
(*   cardinality [k:Q]: COMPLEX_EMBEDDINGS_HAS_SIZE).                        *)
(* - A prism is a tuple P of the eight components of the table, over the     *)
(*   type variable R of the elements of the ring, with the validity          *)
(*   predicate beal_jets_prism k p f P whose conjuncts are number_field k,   *)
(*   beal_pabs p f, the typing of the components and the conditions. Each    *)
(*   conjunct is a theorem (proved by projection).                           *)
(* - D: the component beal_jets_prism_d P is a map on the ALGEBRAIC NUMBERS  *)
(*   with values in C_p (see the note on its domain below).                  *)
(*   BEAL_JETS_PRISM_D_ADD and BEAL_JETS_PRISM_D_MUL have exactly the form   *)
(*   of the hypotheses of BEAL_JBOUND_CP (Beal/beal_cyclic_jets_cp.ml) and   *)
(*   of BEAL_FONT_D_ADD, _D_MUL.                                             *)
(* - The logarithm is lib_rlog (0 at 0), in beal_jets_prism_w (so that w is  *)
(*   0 at the kernel) and in BEAL_JETS_PRISM_CONTACT_DISCR.                  *)
(* - BEAL_JETS_PRISM_CONTACT_DISCR is for every linear order of the          *)
(*   branches: a relation lt with                                            *)
(*   beal_jets_linear_order (complex_embeddings k) lt (a strict linear order *)
(*   on the set), universally quantified in the condition. The branches      *)
(*   below g are {h | h IN complex_embeddings k /\ lt h g}.                  *)
(* - Units, divisibility, prime elements and non-zero-divisors are           *)
(*   ring_unit, ring_divides, ring_prime, ring_regular of                    *)
(*   Library/ringtheory.ml; finite products and sums in the ring are         *)
(*   ring_product, ring_sum, real sums are sum. A finite index set is a set  *)
(*   s:J->bool with FINITE s.                                                *)
(* - In BEAL_JETS_PRISM_COMMON_TEICH the slot function is sl (f is the       *)
(*   absolute value).                                                        *)
(* - THE DOMAIN OF D is the algebraic numbers, not C_p, and in               *)
(*   BEAL_JETS_PRISM_CLEAR x is an algebraic number with f x <= &1 (the      *)
(*   element of C_p is pbeal_cemb f x). The hypothesis                       *)
(*   SND i b = SND i a * x makes x a quotient of two values of the branch,   *)
(*   so algebraic, unless a = 0, where the conclusion is trivial (the        *)
(*   element is 0); z stays an arbitrary element of the unit ball of C_p. D  *)
(*   and BEAL_JETS_PRISM_CLEAR are used in Beal/beal_jet_bounds_clear.ml.    *)
(*   Reason: the D of the constructed prism is the first-order coefficient   *)
(*   beal_font_d of Beal/beal_lib_fontaine_clear.ml, which is defined on the *)
(*   algebraic numbers.                                                      *)
(* - Typing is explicit: beal_jets_prism_is_teich P holds only for elements  *)
(*   of the ring; beal_jets_prism_teich P s x is constrained for x in the    *)
(*   carrier of C_p only; beal_jets_prism_eta P i lies in the ring;          *)
(*   statements about an element x:R have x IN ring_carrier. A slot is       *)
(*   quantified as i with i IN beal_jets_slot k, or as (s,g) with            *)
(*   g IN complex_embeddings k.                                              *)
(* - The existentials of BEAL_JETS_PRISM_COMMON_TEICH and                    *)
(*   BEAL_JETS_PRISM_BEZOUT say that b is in the ring.                       *)
(* Typing: BEAL_JETS_SLOT (membership of a pair); the typing conjuncts       *)
(* BEAL_JETS_PRISM_NUMBER_FIELD, _PABS, _OF, _EV, _IS_TEICH, _ETA, _D;       *)
(* BEAL_JETS_PRISM_TEICH, _XI, _COETA (typing of the operations).            *)
(* Lemmas of the proofs: BEAL_JETS_PRISM_BASICS (what a prism gives at once: *)
(* number_field k, prime p, pbeal_pabs p f, the finite nonempty set of       *)
(* branches, the field C_p), _SLOT_SND, _EV_IN, _ETA_PAIR, _AT (what a prism *)
(* gives at a slot: the clauses of the evaluation), _RLOG_NONPOS,            *)
(* _TEICH_W_ZERO, _EV_PROD_NE, _RING_SUB_SUB, _DIVIDES_PRODUCT_SUB (the      *)
(* congruence of BEAL_JETS_PRISM_COMMON_TEICH without the quotient ring),    *)
(* and the tactic beal_jets_prism_slot_tac.                                  *)
(* Inputs: Beal/pbeal_m4_prelude.ml, Beal/pbeal_m4_cp.ml (C_p),              *)
(* Beal/beal_cyclic_jets.ml (beal_pabs); ANT/complex_embeddings.ml,          *)
(* ANT/discriminant.ml, Tensor/lib_real_log.ml.                              *)
(* Beal/beal_jets_prism_construction.ml proves the predicate for the         *)
(* constant beal_jets_fontaine_prism k p f (BEAL_JETS_FONTAINE_PRISM).       *)
(* Arithmetic priority: real. Every natural-number binder (p, s, n, m) is    *)
(* annotated; slots are typed by beal_jets_slot or by the pair.              *)
(* ========================================================================= *)
(* Pruned for this repository: 68 of the 72 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_m4_cp.ml";;
needs "Beal/beal_cyclic_jets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Slots, linear orders, the type of a prism and its components.             *)
(* ------------------------------------------------------------------------- *)

(* The slots: shift and branch labels *)
let beal_jets_slot = new_definition
 `beal_jets_slot (k:K ring) =
    {i:num#(K->complex) | SND i IN complex_embeddings k}`;;

(* A linear order, as a strict order lt on the set s *)
let beal_jets_linear_order = new_definition
 `beal_jets_linear_order (s:X->bool) (lt:X->X->bool) <=>
    (!x. x IN s ==> ~lt x x) /\
    (!x y z. x IN s /\ y IN s /\ z IN s /\ lt x y /\ lt y z ==> lt x z) /\
    (!x y. x IN s /\ y IN s ==> lt x y \/ x = y \/ lt y x)`;;

(* The type of a prism: over the type variables K (the field) and R (the     *)
(* elements of the coefficient ring).                                        *)
new_type_abbrev("beal_prism",
 `:(R)ring#(K->R)#(num#(K->complex)->R->cp)#(R->bool)#(num->cp->R)#
   (num->R)#(num#(K->complex)->R)#(complex->cp)`);;

(* The components of a prism *)
let beal_jets_prism_ring = new_definition
 `beal_jets_prism_ring (P:beal_prism) = FST P`;;

let beal_jets_prism_of = new_definition
 `beal_jets_prism_of (P:beal_prism) = FST(SND P)`;;

let beal_jets_prism_ev = new_definition
 `beal_jets_prism_ev (P:beal_prism) = FST(SND(SND P))`;;

let beal_jets_prism_is_teich = new_definition
 `beal_jets_prism_is_teich (P:beal_prism) = FST(SND(SND(SND P)))`;;

let beal_jets_prism_teich = new_definition
 `beal_jets_prism_teich (P:beal_prism) = FST(SND(SND(SND(SND P))))`;;

let beal_jets_prism_xi = new_definition
 `beal_jets_prism_xi (P:beal_prism) = FST(SND(SND(SND(SND(SND P)))))`;;

let beal_jets_prism_eta = new_definition
 `beal_jets_prism_eta (P:beal_prism) =
    FST(SND(SND(SND(SND(SND(SND P))))))`;;

(* The component D is a map on the algebraic numbers (see the head) *)
let beal_jets_prism_d = new_definition
 `beal_jets_prism_d (P:beal_prism) =
    SND(SND(SND(SND(SND(SND(SND P))))))`;;

(* ------------------------------------------------------------------------- *)
(* The validity predicate of a prism. Its conjuncts, in this order (the      *)
(* projections below take them by their number and have these names; the     *)
(* conjuncts 7, that 0 is Teichmuller, and 21, that D is 0 at 0, have no     *)
(* projection):                                                              *)
(* 0 BEAL_JETS_PRISM_NUMBER_FIELD, 1 _PABS, 2 _OF, 3 _EV, 4 _EV_OF,          *)
(* 5 _NORM_EV_LE_ONE, 6 _IS_TEICH, 8 _TEICH_ONE,                             *)
(* 9 _TEICH_MUL, 10 _TEICH_NE, 11 _TEICH_CONSISTENT, 12 _IS_TEICH_TEICH,     *)
(* 13 _EV_TEICH, 14 _XI_DEF, 15 _ETA, 16 _XI_EQ_PROD, 17 _XI_REGULAR,        *)
(* 18 _KER, 19 _EV_ETA_NE, 20 _D, 22 _D_ADD, 23 _D_MUL,                      *)
(* 24 _CLEAR, 25 _CONTACT_DISCR, 26 _CONTACT_UNRAM, 27 _CONTACT_FROB.        *)
(* ------------------------------------------------------------------------- *)

let beal_jets_prism = new_definition
 `beal_jets_prism (k:K ring) (p:num) (f:complex->real) (P:beal_prism) <=>
    number_field k /\
    beal_pabs p f /\
    ring_homomorphism (ring_of_integers k,beal_jets_prism_ring P)
                      (beal_jets_prism_of P) /\
    (!i. i IN beal_jets_slot k
         ==> ring_homomorphism (beal_jets_prism_ring P,pbeal_cp f)
                               (beal_jets_prism_ev P i)) /\
    (!i x. i IN beal_jets_slot k /\ x IN ring_carrier (ring_of_integers k)
           ==> beal_jets_prism_ev P i (beal_jets_prism_of P x) =
               pbeal_cemb f (SND i x)) /\
    (!i x. i IN beal_jets_slot k /\
           x IN ring_carrier (beal_jets_prism_ring P)
           ==> pbeal_cnorm f (beal_jets_prism_ev P i x) <= &1) /\
    (!x. beal_jets_prism_is_teich P x
         ==> x IN ring_carrier (beal_jets_prism_ring P)) /\
    beal_jets_prism_is_teich P (ring_0 (beal_jets_prism_ring P)) /\
    beal_jets_prism_is_teich P (ring_1 (beal_jets_prism_ring P)) /\
    (!x y. beal_jets_prism_is_teich P x /\ beal_jets_prism_is_teich P y
           ==> beal_jets_prism_is_teich P
                 (ring_mul (beal_jets_prism_ring P) x y)) /\
    (!x i. beal_jets_prism_is_teich P x /\
           ~(x = ring_0 (beal_jets_prism_ring P)) /\
           i IN beal_jets_slot k
           ==> ~(beal_jets_prism_ev P i x = ring_0 (pbeal_cp f))) /\
    (!x (s:num) (n:num) g h.
           beal_jets_prism_is_teich P x /\
           g IN complex_embeddings k /\ h IN complex_embeddings k
           ==> beal_jets_prism_ev P (s + n,h) x =
               ring_pow (pbeal_cp f) (beal_jets_prism_ev P (s,g) x)
                        (p EXP n)) /\
    (!(s:num) x.
           x IN ring_carrier (pbeal_cp f)
           ==> beal_jets_prism_is_teich P (beal_jets_prism_teich P s x)) /\
    (!(s:num) g x.
           g IN complex_embeddings k /\
           x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x <= &1
           ==> beal_jets_prism_ev P (s,g) (beal_jets_prism_teich P s x) =
               x) /\
    (!s:num. beal_jets_prism_xi P s =
             ring_sub (beal_jets_prism_ring P)
               (ring_of_num (beal_jets_prism_ring P) p)
               (beal_jets_prism_teich P s (ring_of_num (pbeal_cp f) p))) /\
    (!i. i IN beal_jets_slot k
         ==> beal_jets_prism_eta P i IN
             ring_carrier (beal_jets_prism_ring P)) /\
    (!s:num. beal_jets_prism_xi P s =
             ring_product (beal_jets_prism_ring P) (complex_embeddings k)
                          (\g. beal_jets_prism_eta P (s,g))) /\
    (!s:num. ring_regular (beal_jets_prism_ring P) (beal_jets_prism_xi P s)) /\
    (!i x. i IN beal_jets_slot k /\
           x IN ring_carrier (beal_jets_prism_ring P)
           ==> (beal_jets_prism_ev P i x = ring_0 (pbeal_cp f) <=>
                ring_divides (beal_jets_prism_ring P)
                             (beal_jets_prism_eta P i) x)) /\
    (!i j. i IN beal_jets_slot k /\ j IN beal_jets_slot k /\ ~(i = j)
           ==> ~(beal_jets_prism_ev P i (beal_jets_prism_eta P j) =
                 ring_0 (pbeal_cp f))) /\
    (!t. t IN ring_carrier algebraic_numbers
         ==> beal_jets_prism_d P t IN ring_carrier (pbeal_cp f)) /\
    beal_jets_prism_d P (Cx(&0)) = ring_0 (pbeal_cp f) /\
    (!t u. t IN ring_carrier algebraic_numbers /\
           u IN ring_carrier algebraic_numbers
           ==> pbeal_cnorm f
                 (ring_sub (pbeal_cp f)
                    (ring_sub (pbeal_cp f) (beal_jets_prism_d P (t + u))
                                           (beal_jets_prism_d P t))
                    (beal_jets_prism_d P u))
               <= max (f t) (f u)) /\
    (!t u. t IN ring_carrier algebraic_numbers /\
           u IN ring_carrier algebraic_numbers
           ==> pbeal_cnorm f
                 (ring_sub (pbeal_cp f)
                    (ring_sub (pbeal_cp f) (beal_jets_prism_d P (t * u))
                       (ring_mul (pbeal_cp f) (pbeal_cemb f t)
                                              (beal_jets_prism_d P u)))
                    (ring_mul (pbeal_cp f) (pbeal_cemb f u)
                                           (beal_jets_prism_d P t)))
               <= f t * f u) /\
    (!i a b x z.
           i IN beal_jets_slot k /\
           a IN ring_carrier (ring_of_integers k) /\
           b IN ring_carrier (ring_of_integers k) /\
           x IN ring_carrier algebraic_numbers /\ f x <= &1 /\
           z IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f z <= &1 /\
           pbeal_cnorm f (ring_mul (pbeal_cp f) z (beal_jets_prism_d P x))
           <= &1 /\
           SND i b = SND i a * x
           ==> ring_divides (beal_jets_prism_ring P)
                 (ring_pow (beal_jets_prism_ring P)
                           (beal_jets_prism_eta P i) 2)
                 (ring_sub (beal_jets_prism_ring P)
                    (ring_mul (beal_jets_prism_ring P)
                       (beal_jets_prism_teich P (FST i) z)
                       (beal_jets_prism_of P b))
                    (ring_mul (beal_jets_prism_ring P)
                       (beal_jets_prism_of P a)
                       (ring_add (beal_jets_prism_ring P)
                          (ring_mul (beal_jets_prism_ring P)
                             (beal_jets_prism_teich P (FST i) z)
                             (beal_jets_prism_teich P (FST i)
                                                    (pbeal_cemb f x)))
                          (ring_mul (beal_jets_prism_ring P)
                             (beal_jets_prism_xi P (FST i))
                             (beal_jets_prism_teich P (FST i)
                                (ring_mul (pbeal_cp f) z
                                          (beal_jets_prism_d P x)))))))) /\
    (!lt (s:num).
           beal_jets_linear_order (complex_embeddings k) lt
           ==> &2 * sum (complex_embeddings k)
                      (\g. sum {h | h IN complex_embeddings k /\ lt h g}
                               (\h. lib_rlog
                                      (pbeal_cnorm f
                                         (beal_jets_prism_ev P (s,g)
                                            (beal_jets_prism_eta P (s,h))))))
               <= lib_rlog
                    (f (Cx (real_of_int (number_field_discriminant k))))) /\
    (!(s:num) g h.
           f (Cx (real_of_int (number_field_discriminant k))) = &1 /\
           g IN complex_embeddings k /\ h IN complex_embeddings k /\
           ~(g = h)
           ==> pbeal_cnorm f
                 (beal_jets_prism_ev P (s,g) (beal_jets_prism_eta P (s,h))) =
               &1) /\
    (!(s:num) g h.
           f (Cx (real_of_int (number_field_discriminant k))) = &1 /\
           g IN complex_embeddings k /\ h IN complex_embeddings k /\
           (!x. x IN ring_carrier (ring_of_integers k)
                ==> f (h x - g x pow p) < &1)
           ==> pbeal_cnorm f
                 (beal_jets_prism_ev P (s + 1,h)
                                     (beal_jets_prism_eta P (s,g))) =
               pbeal_cnorm f (ring_of_num (pbeal_cp f) p))`;;

(* The normalized valuation at a slot (0 at the kernel) *)
let beal_jets_prism_w = new_definition
 `beal_jets_prism_w (p:num) (f:complex->real) (P:beal_prism)
                    (i:num#(K->complex)) (x:R) =
    --(lib_rlog (pbeal_cnorm f (beal_jets_prism_ev P i x))) / &p pow (FST i)`;;

(* The product of the branch parameters at the shift of i except the one of  *)
(* i                                                                         *)
let beal_jets_prism_coeta = new_definition
 `beal_jets_prism_coeta (k:K ring) (P:beal_prism) (i:num#(K->complex)) =
    ring_product (beal_jets_prism_ring P)
                 (complex_embeddings k DELETE (SND i))
                 (\h. beal_jets_prism_eta P (FST i,h))`;;

(* ------------------------------------------------------------------------- *)
(* Slots.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* A pair is a slot iff its branch is an embedding *)
let BEAL_JETS_SLOT = prove
 (`!(k:K ring) (s:num) (g:K->complex).
        (s,g) IN beal_jets_slot k <=> g IN complex_embeddings k`,
  REWRITE_TAC[beal_jets_slot; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The conjuncts of beal_jets_prism, as theorems (projections of the         *)
(* definition). The tactic takes the conjunct with the given number.         *)
(* ------------------------------------------------------------------------- *)

let beal_jets_prism_field_tac (n:int) : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MP_TAC(el n (CONJUNCTS(GEN_REWRITE_RULE I [beal_jets_prism] (hd ths)))) THEN
    MAP_EVERY MP_TAC (tl ths)) THEN
  MESON_TAC[];;

(* k is a number field *)
let BEAL_JETS_PRISM_NUMBER_FIELD = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism).
        beal_jets_prism k p f P ==> number_field k`,
  beal_jets_prism_field_tac 0);;

(* p is a prime, with the absolute value f above it *)
let BEAL_JETS_PRISM_PABS = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism).
        beal_jets_prism k p f P ==> beal_pabs p f`,
  beal_jets_prism_field_tac 1);;

(* beal_jets_prism_of P is a ring homomorphism *)
let BEAL_JETS_PRISM_OF = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism).
        beal_jets_prism k p f P
        ==> ring_homomorphism (ring_of_integers k,beal_jets_prism_ring P)
                              (beal_jets_prism_of P)`,
  beal_jets_prism_field_tac 2);;

(* beal_jets_prism_ev P i is a ring homomorphism *)
let BEAL_JETS_PRISM_EV = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k
        ==> ring_homomorphism (beal_jets_prism_ring P,pbeal_cp f)
                              (beal_jets_prism_ev P i)`,
  beal_jets_prism_field_tac 3);;

let BEAL_JETS_PRISM_EV_OF = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i x.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_prism_ev P i (beal_jets_prism_of P x) =
            pbeal_cemb f (SND i x)`,
  beal_jets_prism_field_tac 4);;

let BEAL_JETS_PRISM_NORM_EV_LE_ONE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i x.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k /\
        x IN ring_carrier (beal_jets_prism_ring P)
        ==> pbeal_cnorm f (beal_jets_prism_ev P i x) <= &1`,
  beal_jets_prism_field_tac 5);;

(* A Teichmuller element is an element of the ring *)
let BEAL_JETS_PRISM_IS_TEICH = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) x.
        beal_jets_prism k p f P /\ beal_jets_prism_is_teich P x
        ==> x IN ring_carrier (beal_jets_prism_ring P)`,
  beal_jets_prism_field_tac 6);;

let BEAL_JETS_PRISM_TEICH_ONE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism).
        beal_jets_prism k p f P
        ==> beal_jets_prism_is_teich P (ring_1 (beal_jets_prism_ring P))`,
  beal_jets_prism_field_tac 8);;

let BEAL_JETS_PRISM_TEICH_MUL = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) x y.
        beal_jets_prism k p f P /\
        beal_jets_prism_is_teich P x /\ beal_jets_prism_is_teich P y
        ==> beal_jets_prism_is_teich P
              (ring_mul (beal_jets_prism_ring P) x y)`,
  beal_jets_prism_field_tac 9);;

let BEAL_JETS_PRISM_TEICH_NE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) x i.
        beal_jets_prism k p f P /\
        beal_jets_prism_is_teich P x /\
        ~(x = ring_0 (beal_jets_prism_ring P)) /\
        i IN beal_jets_slot k
        ==> ~(beal_jets_prism_ev P i x = ring_0 (pbeal_cp f))`,
  beal_jets_prism_field_tac 10);;

let BEAL_JETS_PRISM_TEICH_CONSISTENT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) x (s:num) (n:num)
    g h.
        beal_jets_prism k p f P /\
        beal_jets_prism_is_teich P x /\
        g IN complex_embeddings k /\ h IN complex_embeddings k
        ==> beal_jets_prism_ev P (s + n,h) x =
            ring_pow (pbeal_cp f) (beal_jets_prism_ev P (s,g) x) (p EXP n)`,
  beal_jets_prism_field_tac 11);;

let BEAL_JETS_PRISM_IS_TEICH_TEICH = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num) x.
        beal_jets_prism k p f P /\ x IN ring_carrier (pbeal_cp f)
        ==> beal_jets_prism_is_teich P (beal_jets_prism_teich P s x)`,
  beal_jets_prism_field_tac 12);;

let BEAL_JETS_PRISM_EV_TEICH = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num) g x.
        beal_jets_prism k p f P /\
        g IN complex_embeddings k /\
        x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x <= &1
        ==> beal_jets_prism_ev P (s,g) (beal_jets_prism_teich P s x) = x`,
  beal_jets_prism_field_tac 13);;

let BEAL_JETS_PRISM_XI_DEF = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num).
        beal_jets_prism k p f P
        ==> beal_jets_prism_xi P s =
            ring_sub (beal_jets_prism_ring P)
              (ring_of_num (beal_jets_prism_ring P) p)
              (beal_jets_prism_teich P s (ring_of_num (pbeal_cp f) p))`,
  beal_jets_prism_field_tac 14);;

(* eta i is an element of the ring *)
let BEAL_JETS_PRISM_ETA = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k
        ==> beal_jets_prism_eta P i IN ring_carrier (beal_jets_prism_ring P)`,
  beal_jets_prism_field_tac 15);;

let BEAL_JETS_PRISM_XI_EQ_PROD = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num).
        beal_jets_prism k p f P
        ==> beal_jets_prism_xi P s =
            ring_product (beal_jets_prism_ring P) (complex_embeddings k)
                         (\g. beal_jets_prism_eta P (s,g))`,
  beal_jets_prism_field_tac 16);;

let BEAL_JETS_PRISM_XI_REGULAR = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num).
        beal_jets_prism k p f P
        ==> ring_regular (beal_jets_prism_ring P) (beal_jets_prism_xi P s)`,
  beal_jets_prism_field_tac 17);;

let BEAL_JETS_PRISM_KER = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i x.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k /\
        x IN ring_carrier (beal_jets_prism_ring P)
        ==> (beal_jets_prism_ev P i x = ring_0 (pbeal_cp f) <=>
             ring_divides (beal_jets_prism_ring P)
                          (beal_jets_prism_eta P i) x)`,
  beal_jets_prism_field_tac 18);;

let BEAL_JETS_PRISM_EV_ETA_NE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i j.
        beal_jets_prism k p f P /\
        i IN beal_jets_slot k /\ j IN beal_jets_slot k /\ ~(i = j)
        ==> ~(beal_jets_prism_ev P i (beal_jets_prism_eta P j) =
              ring_0 (pbeal_cp f))`,
  beal_jets_prism_field_tac 19);;

(* D maps the algebraic numbers into C_p *)
let BEAL_JETS_PRISM_D = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) t.
        beal_jets_prism k p f P /\ t IN ring_carrier algebraic_numbers
        ==> beal_jets_prism_d P t IN ring_carrier (pbeal_cp f)`,
  beal_jets_prism_field_tac 20);;

(* For algebraic arguments (see the head) *)
let BEAL_JETS_PRISM_D_ADD = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) t u.
        beal_jets_prism k p f P /\
        t IN ring_carrier algebraic_numbers /\
        u IN ring_carrier algebraic_numbers
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f)
                 (ring_sub (pbeal_cp f) (beal_jets_prism_d P (t + u))
                                        (beal_jets_prism_d P t))
                 (beal_jets_prism_d P u))
            <= max (f t) (f u)`,
  beal_jets_prism_field_tac 22);;

(* For algebraic arguments (see the head) *)
let BEAL_JETS_PRISM_D_MUL = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) t u.
        beal_jets_prism k p f P /\
        t IN ring_carrier algebraic_numbers /\
        u IN ring_carrier algebraic_numbers
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f)
                 (ring_sub (pbeal_cp f) (beal_jets_prism_d P (t * u))
                    (ring_mul (pbeal_cp f) (pbeal_cemb f t)
                                           (beal_jets_prism_d P u)))
                 (ring_mul (pbeal_cp f) (pbeal_cemb f u)
                                        (beal_jets_prism_d P t)))
            <= f t * f u`,
  beal_jets_prism_field_tac 23);;

(* x is an algebraic number (see the head) *)
let BEAL_JETS_PRISM_CLEAR = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i a b x z.
        beal_jets_prism k p f P /\
        i IN beal_jets_slot k /\
        a IN ring_carrier (ring_of_integers k) /\
        b IN ring_carrier (ring_of_integers k) /\
        x IN ring_carrier algebraic_numbers /\ f x <= &1 /\
        z IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f z <= &1 /\
        pbeal_cnorm f (ring_mul (pbeal_cp f) z (beal_jets_prism_d P x))
        <= &1 /\
        SND i b = SND i a * x
        ==> ring_divides (beal_jets_prism_ring P)
              (ring_pow (beal_jets_prism_ring P)
                        (beal_jets_prism_eta P i) 2)
              (ring_sub (beal_jets_prism_ring P)
                 (ring_mul (beal_jets_prism_ring P)
                    (beal_jets_prism_teich P (FST i) z)
                    (beal_jets_prism_of P b))
                 (ring_mul (beal_jets_prism_ring P)
                    (beal_jets_prism_of P a)
                    (ring_add (beal_jets_prism_ring P)
                       (ring_mul (beal_jets_prism_ring P)
                          (beal_jets_prism_teich P (FST i) z)
                          (beal_jets_prism_teich P (FST i)
                                                 (pbeal_cemb f x)))
                       (ring_mul (beal_jets_prism_ring P)
                          (beal_jets_prism_xi P (FST i))
                          (beal_jets_prism_teich P (FST i)
                             (ring_mul (pbeal_cp f) z
                                       (beal_jets_prism_d P x)))))))`,
  beal_jets_prism_field_tac 24);;

let BEAL_JETS_PRISM_CONTACT_DISCR = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) lt (s:num).
        beal_jets_prism k p f P /\
        beal_jets_linear_order (complex_embeddings k) lt
        ==> &2 * sum (complex_embeddings k)
                   (\g. sum {h | h IN complex_embeddings k /\ lt h g}
                            (\h. lib_rlog
                                   (pbeal_cnorm f
                                      (beal_jets_prism_ev P (s,g)
                                         (beal_jets_prism_eta P (s,h))))))
            <= lib_rlog (f (Cx (real_of_int (number_field_discriminant k))))`,
  beal_jets_prism_field_tac 25);;

let BEAL_JETS_PRISM_CONTACT_UNRAM = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num) g h.
        beal_jets_prism k p f P /\
        f (Cx (real_of_int (number_field_discriminant k))) = &1 /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\ ~(g = h)
        ==> pbeal_cnorm f
              (beal_jets_prism_ev P (s,g) (beal_jets_prism_eta P (s,h))) =
            &1`,
  beal_jets_prism_field_tac 26);;

let BEAL_JETS_PRISM_CONTACT_FROB = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num) g h.
        beal_jets_prism k p f P /\
        f (Cx (real_of_int (number_field_discriminant k))) = &1 /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        (!x. x IN ring_carrier (ring_of_integers k)
             ==> f (h x - g x pow p) < &1)
        ==> pbeal_cnorm f
              (beal_jets_prism_ev P (s + 1,h) (beal_jets_prism_eta P (s,g))) =
            pbeal_cnorm f (ring_of_num (pbeal_cp f) p)`,
  beal_jets_prism_field_tac 27);;

(* ------------------------------------------------------------------------- *)
(* Typing of the operations.                                                 *)
(* ------------------------------------------------------------------------- *)

(* teich s x is an element of the ring *)
let BEAL_JETS_PRISM_TEICH = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num) x.
        beal_jets_prism k p f P /\ x IN ring_carrier (pbeal_cp f)
        ==> beal_jets_prism_teich P s x IN
            ring_carrier (beal_jets_prism_ring P)`,
  MESON_TAC[BEAL_JETS_PRISM_IS_TEICH_TEICH; BEAL_JETS_PRISM_IS_TEICH]);;

(* xi s is an element of the ring *)
let BEAL_JETS_PRISM_XI = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num).
        beal_jets_prism k p f P
        ==> beal_jets_prism_xi P s IN ring_carrier (beal_jets_prism_ring P)`,
  MESON_TAC[BEAL_JETS_PRISM_XI_REGULAR; ring_regular]);;

(* coeta i is an element of the ring *)
let BEAL_JETS_PRISM_COETA = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k
        ==> beal_jets_prism_coeta k P i IN
            ring_carrier (beal_jets_prism_ring P)`,
  REWRITE_TAC[beal_jets_prism_coeta; RING_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* The normalized valuation.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The facts that every proof below takes from a prism *)
let BEAL_JETS_PRISM_BASICS = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism).
        beal_jets_prism k p f P
        ==> number_field k /\ prime p /\ pbeal_pabs p f /\
            FINITE (complex_embeddings k) /\ ~(complex_embeddings k = {}) /\
            field (pbeal_cp f) /\ integral_domain (pbeal_cp f) /\
            &0 < &p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_NUMBER_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_PRISM_PABS) THEN
  REWRITE_TAC[BEAL_PABS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; COMPLEX_EMBEDDINGS_NONEMPTY] THEN
  ASM_MESON_TAC[PBEAL_M4_CP_FIELD; PBEAL_M4_CP_DOMAIN; PBEAL_M4_CP_PRIME_REAL]);;

(* A slot is a pair whose second component is an embedding *)
let BEAL_JETS_PRISM_SLOT_SND = prove
 (`!(k:K ring) (i:num#(K->complex)).
        i IN beal_jets_slot k <=> SND i IN complex_embeddings k`,
  REWRITE_TAC[beal_jets_slot; IN_ELIM_THM]);;

(* A slot variable at the head of the goal is replaced by a pair *)
let beal_jets_prism_slot_tac (s:term) (g:term) : tactic =
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [s; g];;

(* The values of an evaluation are elements of C_p *)
let BEAL_JETS_PRISM_EV_IN = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i x.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k /\
        x IN ring_carrier (beal_jets_prism_ring P)
        ==> beal_jets_prism_ev P i x IN ring_carrier (pbeal_cp f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`beal_jets_prism_ring (P:beal_prism)`; `pbeal_cp f`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_MESON_TAC[BEAL_JETS_PRISM_EV]);;

(* eta at a pair is an element of the ring *)
let BEAL_JETS_PRISM_ETA_PAIR = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num) g.
        beal_jets_prism k p f P /\ g IN complex_embeddings k
        ==> beal_jets_prism_eta P (s,g) IN
            ring_carrier (beal_jets_prism_ring P)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_PRISM_ETA THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`; `f:complex->real`] THEN
  ASM_REWRITE_TAC[BEAL_JETS_SLOT]);;

(* What a prism gives at a slot: the evaluation is a ring homomorphism into  *)
(* the unit ball of C_p (with its clauses), and eta lies in the ring         *)
let BEAL_JETS_PRISM_AT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism).
        beal_jets_prism k p f P
        ==> !i. i IN beal_jets_slot k
                ==> ring_homomorphism (beal_jets_prism_ring P,pbeal_cp f)
                                      (beal_jets_prism_ev P i) /\
                    beal_jets_prism_eta P i IN
                    ring_carrier (beal_jets_prism_ring P) /\
                    beal_jets_prism_ev P i (ring_0 (beal_jets_prism_ring P)) =
                    ring_0 (pbeal_cp f) /\
                    beal_jets_prism_ev P i (ring_1 (beal_jets_prism_ring P)) =
                    ring_1 (pbeal_cp f) /\
                    (!x. x IN ring_carrier (beal_jets_prism_ring P)
                         ==> beal_jets_prism_ev P i x IN
                             ring_carrier (pbeal_cp f) /\
                             pbeal_cnorm f (beal_jets_prism_ev P i x) <= &1) /\
                    (!x y. x IN ring_carrier (beal_jets_prism_ring P) /\
                           y IN ring_carrier (beal_jets_prism_ring P)
                           ==> beal_jets_prism_ev P i
                                 (ring_mul (beal_jets_prism_ring P) x y) =
                               ring_mul (pbeal_cp f)
                                 (beal_jets_prism_ev P i x)
                                 (beal_jets_prism_ev P i y) /\
                               beal_jets_prism_ev P i
                                 (ring_sub (beal_jets_prism_ring P) x y) =
                               ring_sub (pbeal_cp f)
                                 (beal_jets_prism_ev P i x)
                                 (beal_jets_prism_ev P i y)) /\
                    (!x (n:num). x IN ring_carrier (beal_jets_prism_ring P)
                           ==> beal_jets_prism_ev P i
                                 (ring_pow (beal_jets_prism_ring P) x n) =
                               ring_pow (pbeal_cp f)
                                 (beal_jets_prism_ev P i x) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PRISM_EV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
               RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB;
               RING_HOMOMORPHISM_POW; BEAL_JETS_PRISM_ETA;
               BEAL_JETS_PRISM_EV_IN; BEAL_JETS_PRISM_NORM_EV_LE_ONE]);;

(* lib_rlog is not positive on [0,1] *)
let BEAL_JETS_PRISM_RLOG_NONPOS = prove
 (`!x. &0 <= x /\ x <= &1 ==> lib_rlog x <= &0`,
  GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `x = &0` THEN
  ASM_REWRITE_TAC[LIB_RLOG_0; REAL_LE_REFL] THEN
  MP_TAC(SPECL [`x:real`; `&1`] LIB_RLOG_MONO_LE) THEN
  REWRITE_TAC[LIB_RLOG_1] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_JETS_PRISM_W_NONNEG = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i x.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k /\
        x IN ring_carrier (beal_jets_prism_ring P)
        ==> &0 <= beal_jets_prism_w p f P i x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  REWRITE_TAC[beal_jets_prism_w] THEN MATCH_MP_TAC REAL_LE_DIV THEN
  SIMP_TAC[REAL_POW_LE; REAL_POS; REAL_NEG_GE0] THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_RLOG_NONPOS THEN CONJ_TAC THENL
   [MATCH_MP_TAC PBEAL_M4_CP_NORM_POS THEN EXISTS_TAC `p:num` THEN
    ASM_SMT_TAC[BEAL_JETS_PRISM_EV_IN];
    ASM_SMT_TAC[BEAL_JETS_PRISM_NORM_EV_LE_ONE]]);;

let BEAL_JETS_PRISM_W_ONE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k
        ==> beal_jets_prism_w p f P i (ring_1 (beal_jets_prism_ring P)) = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_AT) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_NORM_1) THEN
  ASM_SIMP_TAC[beal_jets_prism_w; LIB_RLOG_1; REAL_NEG_0; real_div;
               REAL_MUL_LZERO]);;

let BEAL_JETS_PRISM_W_MUL = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i x y.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k /\
        x IN ring_carrier (beal_jets_prism_ring P) /\
        y IN ring_carrier (beal_jets_prism_ring P) /\
        ~(beal_jets_prism_ev P i x = ring_0 (pbeal_cp f)) /\
        ~(beal_jets_prism_ev P i y = ring_0 (pbeal_cp f))
        ==> beal_jets_prism_w p f P i
              (ring_mul (beal_jets_prism_ring P) x y) =
            beal_jets_prism_w p f P i x + beal_jets_prism_w p f P i y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_AT) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_NORM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_jets_prism_w; LIB_RLOG_MUL] THEN REAL_ARITH_TAC);;

let BEAL_JETS_PRISM_W_POW = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i x (n:num).
        beal_jets_prism k p f P /\ i IN beal_jets_slot k /\
        x IN ring_carrier (beal_jets_prism_ring P)
        ==> beal_jets_prism_w p f P i
              (ring_pow (beal_jets_prism_ring P) x n) =
            &n * beal_jets_prism_w p f P i x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_AT) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`;
                `beal_jets_prism_ev (P:beal_prism) i x`; `n:num`]
    PBEAL_M4_CP_NORM_POW) THEN
  ASM_SIMP_TAC[beal_jets_prism_w; LIB_RLOG_POW] THEN REAL_ARITH_TAC);;

(* The valuation of a Teichmuller element at any slot is its valuation at    *)
(* the shift 0 (the computation inside BEAL_JETS_PRISM_TEICH_W)              *)
let BEAL_JETS_PRISM_TEICH_W_ZERO = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) x (s:num) g h.
        beal_jets_prism k p f P /\ beal_jets_prism_is_teich P x /\
        g IN complex_embeddings k /\ h IN complex_embeddings k
        ==> beal_jets_prism_w p f P (s,h) x =
            --(lib_rlog (pbeal_cnorm f (beal_jets_prism_ev P (0,g) x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FORALL_PAIR_THM; BEAL_JETS_SLOT] o
    MATCH_MP BEAL_JETS_PRISM_AT) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PRISM_IS_TEICH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
                 `x:R`; `0`; `s:num`; `g:K->complex`; `h:K->complex`]
    BEAL_JETS_PRISM_TEICH_CONSISTENT) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`;
                `beal_jets_prism_ev (P:beal_prism) (0,g) x`; `p EXP s`]
    PBEAL_M4_CP_NORM_POW) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; beal_jets_prism_w; LIB_RLOG_POW;
               GSYM REAL_OF_NUM_POW] THEN
  REPEAT(DISCH_THEN(K ALL_TAC)) THEN
  SUBGOAL_THEN `~(&p pow s = &0)` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let BEAL_JETS_PRISM_TEICH_W = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) x i j.
        beal_jets_prism k p f P /\ beal_jets_prism_is_teich P x /\
        i IN beal_jets_slot k /\ j IN beal_jets_slot k
        ==> beal_jets_prism_w p f P i x = beal_jets_prism_w p f P j x`,
  MAP_EVERY X_GEN_TAC
   [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`; `x:R`] THEN
  beal_jets_prism_slot_tac `s:num` `g:K->complex` THEN
  beal_jets_prism_slot_tac `n:num` `h:K->complex` THEN
  REWRITE_TAC[BEAL_JETS_SLOT] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[] `!c:real. a = c /\ b = c ==> a = b`) THEN
  EXISTS_TAC
   `--(lib_rlog (pbeal_cnorm f (beal_jets_prism_ev (P:beal_prism)
          (0,(g:K->complex)) x)))` THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_JETS_PRISM_TEICH_W_ZERO THEN
  EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The branch parameters.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_PRISM_ETA_DVD_XI = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k
        ==> ring_divides (beal_jets_prism_ring P)
              (beal_jets_prism_eta P i) (beal_jets_prism_xi P (FST i))`,
  MAP_EVERY X_GEN_TAC
   [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`] THEN
  beal_jets_prism_slot_tac `s:num` `g:K->complex` THEN
  REWRITE_TAC[BEAL_JETS_SLOT; FST] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_JETS_PRISM_XI_EQ_PROD th]) THEN
  MP_TAC(ISPECL
   [`beal_jets_prism_ring (P:beal_prism)`;
    `\g:K->complex. beal_jets_prism_eta (P:beal_prism) ((s:num),g)`;
    `complex_embeddings (k:K ring)`; `g:K->complex`]
   RING_PRODUCT_DELETE) THEN
  ASM_SIMP_TAC[BEAL_JETS_PRISM_ETA_PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ring_divides] THEN
  ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; BEAL_JETS_PRISM_ETA_PAIR] THEN
  MESON_TAC[RING_PRODUCT]);;

let BEAL_JETS_PRISM_EV_ETA_SELF = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k
        ==> beal_jets_prism_ev P i (beal_jets_prism_eta P i) =
            ring_0 (pbeal_cp f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
                 `i:num#(K->complex)`; `beal_jets_prism_eta (P:beal_prism) i`]
    BEAL_JETS_PRISM_KER) THEN
  ASM_SIMP_TAC[RING_DIVIDES_REFL; BEAL_JETS_PRISM_ETA]);;

(* ------------------------------------------------------------------------- *)
(* Teichmuller elements: powers, products, the common clearing.              *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_PRISM_TEICH_POW = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) x (n:num).
        beal_jets_prism k p f P /\ beal_jets_prism_is_teich P x
        ==> beal_jets_prism_is_teich P
              (ring_pow (beal_jets_prism_ring P) x n)`,
  REPLICATE_TAC 5 GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [ASM_MESON_TAC[BEAL_JETS_PRISM_TEICH_ONE];
    ASM_MESON_TAC[BEAL_JETS_PRISM_TEICH_MUL]]);;

let BEAL_JETS_PRISM_TEICH_PROD = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:J->bool)
    (x:J->R).
        beal_jets_prism k p f P /\ FINITE s /\
        (!i. i IN s ==> beal_jets_prism_is_teich P (x i))
        ==> beal_jets_prism_is_teich P
              (ring_product (beal_jets_prism_ring P) s x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_jets_prism_ring (P:beal_prism)`;
    `beal_jets_prism_is_teich (P:beal_prism)`; `x:J->R`; `s:J->bool`]
   RING_PRODUCT_CLOSED) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[BEAL_JETS_PRISM_TEICH_ONE; BEAL_JETS_PRISM_TEICH_MUL]);;

(* An evaluation does not vanish at a product of elements at which it does   *)
(* not vanish                                                                *)
let BEAL_JETS_PRISM_EV_PROD_NE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:J->bool)
    (x:J->R) i.
        beal_jets_prism k p f P /\ FINITE s /\ i IN beal_jets_slot k /\
        (!j. j IN s ==> x j IN ring_carrier (beal_jets_prism_ring P)) /\
        (!j. j IN s
             ==> ~(beal_jets_prism_ev P i (x j) = ring_0 (pbeal_cp f)))
        ==> ~(beal_jets_prism_ev P i
                (ring_product (beal_jets_prism_ring P) s x) =
              ring_0 (pbeal_cp f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  MP_TAC(ISPECL [`beal_jets_prism_ring (P:beal_prism)`; `pbeal_cp f`;
                 `beal_jets_prism_ev (P:beal_prism) i`]
    (INST_TYPE [`:J`,`:K`] RING_HOMOMORPHISM_PRODUCT)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[BEAL_JETS_PRISM_EV]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:J->R`; `s:J->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; o_THM] THEN
  ASM_MESON_TAC[]);;

let BEAL_JETS_PRISM_W_PROD = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:J->bool)
    (x:J->R) i.
        beal_jets_prism k p f P /\ FINITE s /\ i IN beal_jets_slot k /\
        (!j. j IN s ==> x j IN ring_carrier (beal_jets_prism_ring P)) /\
        (!j. j IN s
             ==> ~(beal_jets_prism_ev P i (x j) = ring_0 (pbeal_cp f)))
        ==> beal_jets_prism_w p f P i
              (ring_product (beal_jets_prism_ring P) s x) =
            sum s (\j. beal_jets_prism_w p f P i (x j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a ==> b ==> c <=> b ==> a ==> c`] THEN
  DISCH_TAC THEN
  SPEC_TAC(`s:J->bool`,`s:J->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; SUM_CLAUSES; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_PRISM_W_ONE]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:J`; `s:J->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; SUM_CLAUSES] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_W_MUL THEN EXISTS_TAC `k:K ring` THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_EV_PROD_NE THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`] THEN ASM_REWRITE_TAC[]);;

(* A ring identity (for a ring variable) *)
let BEAL_JETS_PRISM_RING_SUB_SUB = prove
 (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r x (ring_sub r x y) = y`,
  RING_TAC);;

(* c divides the difference of the n-th powers of two products whose         *)
(* factors differ by c (for BEAL_JETS_PRISM_COMMON_TEICH: the computation    *)
(* modulo the ideal of c)                                                    *)
let BEAL_JETS_PRISM_DIVIDES_PRODUCT_SUB = prove
 (`!(r:A ring) (s:J->bool) (t:J->A) c (n:num).
        FINITE s /\ c IN ring_carrier r /\
        (!i. i IN s ==> t i IN ring_carrier r)
        ==> ring_divides r c
              (ring_sub r (ring_pow r (ring_product r s t) n)
                 (ring_pow r (ring_product r s (\i. ring_sub r (t i) c)) n))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; RING_1; RING_DIVIDES_0];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_DIVIDES_TRANS THEN
  EXISTS_TAC
   `ring_sub r (ring_product r s (t:J->A))
               (ring_product r s (\i. ring_sub r (t i) c))` THEN
  ASM_SIMP_TAC[RING_DIVIDES_SUB_POW; RING_PRODUCT] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ideal_generated r {c:A}`; `s:J->bool`; `t:J->A`;
    `\i:J. ring_sub r (t i) (c:A)`] RING_PRODUCT_SUB_IN_IDEAL) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_IDEAL_IDEAL_GENERATED;
               IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_SUB; BEAL_JETS_PRISM_RING_SUB_SUB; RING_DIVIDES_REFL]);;

let BEAL_JETS_PRISM_COMMON_TEICH = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:J->bool)
    (sl:J->num#(K->complex)) (n:num) c.
        beal_jets_prism k p f P /\ FINITE s /\
        (!i. i IN s ==> sl i IN beal_jets_slot k) /\
        c IN ring_carrier (beal_jets_prism_ring P) /\
        (!i. i IN s
             ==> ~(beal_jets_prism_ev P (sl i) c = ring_0 (pbeal_cp f)))
        ==> ?z b. beal_jets_prism_is_teich P z /\
                  b IN ring_carrier (beal_jets_prism_ring P) /\
                  ~(z = ring_0 (beal_jets_prism_ring P)) /\
                  (!j. j IN beal_jets_slot k
                       ==> beal_jets_prism_w p f P j z =
                           &n * sum s (\i. beal_jets_prism_w p f P (sl i) c)) /\
                  ring_divides (beal_jets_prism_ring P)
                    (ring_pow (beal_jets_prism_ring P)
                       (ring_product (beal_jets_prism_ring P) s
                                     (\i. beal_jets_prism_eta P (sl i)))
                       n)
                    (ring_sub (beal_jets_prism_ring P) z
                              (ring_mul (beal_jets_prism_ring P) c b))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_AT) THEN
  (* the Teichmuller lifts t i of the values of c *)
  SUBGOAL_THEN
   `?t:J->R.
      (!i. i IN s ==> beal_jets_prism_is_teich (P:beal_prism) (t i)) /\
      (!i. i IN s
           ==> beal_jets_prism_ev P (sl i) (t i) =
               beal_jets_prism_ev P (sl i) c)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\i:J. beal_jets_prism_teich (P:beal_prism) (FST(sl i:num#(K->complex)))
              (beal_jets_prism_ev P (sl i) c)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `i:J` THEN DISCH_TAC THENL
     [ASM_MESON_TAC[BEAL_JETS_PRISM_IS_TEICH_TEICH];
      MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
                     `FST((sl:J->num#(K->complex)) i)`;
                     `SND((sl:J->num#(K->complex)) i)`;
                     `beal_jets_prism_ev (P:beal_prism)
                        ((sl:J->num#(K->complex)) i) c`]
        BEAL_JETS_PRISM_EV_TEICH) THEN
      ASM_SIMP_TAC[GSYM BEAL_JETS_PRISM_SLOT_SND]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:J. i IN s
          ==> t i IN ring_carrier (beal_jets_prism_ring (P:beal_prism))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_PRISM_IS_TEICH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:J. i IN s
          ==> ~(t i = ring_0 (beal_jets_prism_ring (P:beal_prism)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:J j. i IN s /\ j IN beal_jets_slot (k:K ring)
            ==> ~(beal_jets_prism_ev (P:beal_prism) j (t i) =
                  ring_0 (pbeal_cp f))`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_JETS_PRISM_TEICH_NE]; ALL_TAC] THEN
  (* the cofactor b *)
  MP_TAC(ISPECL
   [`beal_jets_prism_ring (P:beal_prism)`; `s:J->bool`; `t:J->R`; `c:R`;
    `n:num`] BEAL_JETS_PRISM_DIVIDES_PRODUCT_SUB) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:R`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) o CONJUNCT2 o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow (beal_jets_prism_ring (P:beal_prism))
       (ring_product (beal_jets_prism_ring P) s (t:J->R)) n`; `b:R`] THEN
  ASM_SIMP_TAC[BEAL_JETS_PRISM_TEICH_POW; BEAL_JETS_PRISM_TEICH_PROD] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `~(complex_embeddings (k:K ring) = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `g0:K->complex`) THEN
    SUBGOAL_THEN `(0,(g0:K->complex)) IN beal_jets_slot (k:K ring)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[BEAL_JETS_SLOT]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `beal_jets_prism_ev (P:beal_prism) (0,(g0:K->complex))`) THEN
    ASM_SIMP_TAC[RING_PRODUCT; INTEGRAL_DOMAIN_POW_EQ_0;
                 BEAL_JETS_PRISM_EV_PROD_NE];
    X_GEN_TAC `j:num#(K->complex)` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_JETS_PRISM_W_POW; BEAL_JETS_PRISM_W_PROD;
                 RING_PRODUCT] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:J` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `beal_jets_prism_w p f (P:beal_prism) ((sl:J->num#(K->complex)) i)
                        ((t:J->R) i)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_PRISM_TEICH_W THEN EXISTS_TAC `k:K ring` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[beal_jets_prism_w] THEN ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[BEAL_JETS_PRISM_RING_SUB_SUB; RING_POW; RING_PRODUCT] THEN
    MATCH_MP_TAC RING_DIVIDES_POW_POW THEN
    MATCH_MP_TAC RING_DIVIDES_PRODUCTS THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
                   `(sl:J->num#(K->complex)) i`;
                   `ring_sub (beal_jets_prism_ring (P:beal_prism))
                             ((t:J->R) i) c`]
      BEAL_JETS_PRISM_KER) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The complementary products and the Bezout certificate.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_PRISM_COETA_MUL = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k
        ==> ring_mul (beal_jets_prism_ring P)
              (beal_jets_prism_coeta k P i) (beal_jets_prism_eta P i) =
            beal_jets_prism_xi P (FST i)`,
  MAP_EVERY X_GEN_TAC
   [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`] THEN
  beal_jets_prism_slot_tac `s:num` `g:K->complex` THEN
  REWRITE_TAC[BEAL_JETS_SLOT; FST; SND; beal_jets_prism_coeta] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_JETS_PRISM_XI_EQ_PROD th]) THEN
  MP_TAC(ISPECL
   [`beal_jets_prism_ring (P:beal_prism)`;
    `\g:K->complex. beal_jets_prism_eta (P:beal_prism) ((s:num),g)`;
    `complex_embeddings (k:K ring)`; `g:K->complex`]
   RING_PRODUCT_DELETE) THEN
  ASM_SIMP_TAC[BEAL_JETS_PRISM_ETA_PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SIMP_TAC[RING_PRODUCT; BEAL_JETS_PRISM_ETA_PAIR]);;

let BEAL_JETS_PRISM_EV_COETA_SELF = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) i.
        beal_jets_prism k p f P /\ i IN beal_jets_slot k
        ==> ~(beal_jets_prism_ev P i (beal_jets_prism_coeta k P i) =
              ring_0 (pbeal_cp f))`,
  MAP_EVERY X_GEN_TAC
   [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`] THEN
  beal_jets_prism_slot_tac `s:num` `g:K->complex` THEN
  REWRITE_TAC[BEAL_JETS_SLOT; FST; SND; beal_jets_prism_coeta] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_EV_PROD_NE THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`] THEN
  ASM_REWRITE_TAC[FINITE_DELETE; BEAL_JETS_SLOT; IN_DELETE] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[BEAL_JETS_PRISM_ETA_PAIR]; ALL_TAC] THEN
  X_GEN_TAC `h:K->complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_EV_ETA_NE THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`] THEN
  ASM_REWRITE_TAC[BEAL_JETS_SLOT; PAIR_EQ]);;

let BEAL_JETS_PRISM_EV_COETA_OTHER = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) g h (s:num).
        beal_jets_prism k p f P /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\ ~(g = h)
        ==> beal_jets_prism_ev P (s,g) (beal_jets_prism_coeta k P (s,h)) =
            ring_0 (pbeal_cp f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
                 `(s:num),(g:K->complex)`;
                 `beal_jets_prism_coeta (k:K ring) (P:beal_prism) (s,h)`]
    BEAL_JETS_PRISM_KER) THEN
  ASM_SIMP_TAC[BEAL_JETS_SLOT; BEAL_JETS_PRISM_COETA] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_jets_prism_coeta; FST; SND] THEN
  MP_TAC(ISPECL
   [`beal_jets_prism_ring (P:beal_prism)`;
    `\g:K->complex. beal_jets_prism_eta (P:beal_prism) ((s:num),g)`;
    `complex_embeddings (k:K ring) DELETE (h:K->complex)`; `g:K->complex`]
   RING_PRODUCT_DELETE) THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; BEAL_JETS_PRISM_ETA_PAIR] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ring_divides] THEN
  ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; BEAL_JETS_PRISM_ETA_PAIR] THEN
  MESON_TAC[RING_PRODUCT]);;

(* A Bezout certificate up to Teichmuller loss *)
let BEAL_JETS_PRISM_BEZOUT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (s:num) c (n:num).
        beal_jets_prism k p f P /\
        c IN ring_carrier (beal_jets_prism_ring P) /\
        (!g. g IN complex_embeddings k
             ==> ~(beal_jets_prism_ev P (s,g) c = ring_0 (pbeal_cp f))) /\
        ~(n = 0)
        ==> ?z b. beal_jets_prism_is_teich P z /\
                  b IN ring_carrier (beal_jets_prism_ring P) /\
                  ~(z = ring_0 (beal_jets_prism_ring P)) /\
                  ring_divides (beal_jets_prism_ring P)
                    (ring_pow (beal_jets_prism_ring P)
                              (beal_jets_prism_xi P s) n)
                    (ring_sub (beal_jets_prism_ring P) z
                       (ring_sum (beal_jets_prism_ring P)
                          (complex_embeddings k)
                          (\g. ring_mul (beal_jets_prism_ring P)
                                 (ring_mul (beal_jets_prism_ring P)
                                    (ring_pow (beal_jets_prism_ring P)
                                       (beal_jets_prism_coeta k P (s,g)) n)
                                    c)
                                 b)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FORALL_PAIR_THM; BEAL_JETS_SLOT] o
    MATCH_MP BEAL_JETS_PRISM_AT) THEN
  SUBGOAL_THEN
   `!i. beal_jets_prism_coeta (k:K ring) (P:beal_prism) i IN
        ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_jets_prism_coeta; RING_PRODUCT]; ALL_TAC] THEN
  ABBREV_TAC
   `x = ring_sum (beal_jets_prism_ring (P:beal_prism)) (complex_embeddings k)
          (\g. ring_mul (beal_jets_prism_ring P)
                 (ring_pow (beal_jets_prism_ring P)
                    (beal_jets_prism_coeta (k:K ring) P ((s:num),g)) n) c)` THEN
  SUBGOAL_THEN `(x:R) IN ring_carrier (beal_jets_prism_ring (P:beal_prism))`
  ASSUME_TAC THENL [EXPAND_TAC "x" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings (k:K ring)
        ==> ~(beal_jets_prism_ev (P:beal_prism) ((s:num),g) x =
              ring_0 (pbeal_cp f))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K->complex` THEN DISCH_TAC THEN EXPAND_TAC "x" THEN
    MP_TAC(ISPECL [`beal_jets_prism_ring (P:beal_prism)`; `pbeal_cp f`;
                   `beal_jets_prism_ev (P:beal_prism)
                      ((s:num),(g:K->complex))`]
      (INST_TYPE [`:K->complex`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\h. ring_mul (beal_jets_prism_ring (P:beal_prism))
             (ring_pow (beal_jets_prism_ring P)
                (beal_jets_prism_coeta (k:K ring) P ((s:num),h)) n) c`;
      `complex_embeddings (k:K ring)`]) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF] THEN
    SUBGOAL_THEN
     `ring_sum (pbeal_cp f) (complex_embeddings (k:K ring))
        (\h. beal_jets_prism_ev (P:beal_prism) ((s:num),(g:K->complex))
               (ring_mul (beal_jets_prism_ring P)
                  (ring_pow (beal_jets_prism_ring P)
                     (beal_jets_prism_coeta k P (s,h)) n) c)) =
      ring_sum (pbeal_cp f) (complex_embeddings k)
        (\h. if h = g
             then ring_mul (pbeal_cp f)
                    (ring_pow (pbeal_cp f)
                       (beal_jets_prism_ev P (s,g)
                          (beal_jets_prism_coeta k P (s,g))) n)
                    (beal_jets_prism_ev P (s,g) c)
             else ring_0 (pbeal_cp f))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `h:K->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_POW; BEAL_JETS_PRISM_EV_COETA_OTHER; RING_POW_ZERO;
                   RING_MUL_LZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL; RING_POW;
                 INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
                   `(s:num),(g:K->complex)`] BEAL_JETS_PRISM_EV_COETA_SELF) THEN
    ASM_REWRITE_TAC[BEAL_JETS_SLOT] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
                 `complex_embeddings (k:K ring)`;
                 `\g:K->complex. (s:num),g`; `n:num`; `x:R`]
    BEAL_JETS_PRISM_COMMON_TEICH) THEN
  ASM_REWRITE_TAC[BEAL_JETS_SLOT] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:R` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:R` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_JETS_PRISM_XI_EQ_PROD th]) THEN
  MP_TAC(ISPECL
   [`beal_jets_prism_ring (P:beal_prism)`;
    `\g. ring_mul (beal_jets_prism_ring (P:beal_prism))
           (ring_pow (beal_jets_prism_ring P)
              (beal_jets_prism_coeta (k:K ring) P ((s:num),g)) n) c`;
    `b:R`; `complex_embeddings (k:K ring)`] RING_SUM_RMUL) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW]);;

type_invention_error := false;;
