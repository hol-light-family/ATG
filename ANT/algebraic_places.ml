(* ========================================================================= *)
(* Algebraic integers among the complex numbers, and the places of the field *)
(* of algebraic numbers.                                                     *)
(*                                                                           *)
(* Algebraic integers. The algebraic integers of Baker/algint.ml             *)
(* (algebraic_integer z: z is a root of a monic polynomial with integer      *)
(* coefficients) are algebraic numbers                                       *)
(* (ALGEBRAIC_INTEGER_IN_ALGEBRAIC_NUMBERS), and they are the integers of    *)
(* the field algebraic_numbers of ANT/algebraic_numbers.ml:                  *)
(*                                                                           *)
(*   ring_carrier(ring_of_integers algebraic_numbers) =                      *)
(*   {x | algebraic_integer x}          (RING_OF_INTEGERS_ALGEBRAIC_NUMBERS) *)
(*                                                                           *)
(* So the integers of a subfield of the algebraic numbers are the algebraic  *)
(* integers that lie in it (ALGEBRAIC_INTEGER_SUBFIELD). The algebraic       *)
(* integers are integrally closed in the complex numbers: a root of a monic  *)
(* polynomial whose coefficients are algebraic integers is an algebraic      *)
(* integer (ALGEBRAIC_INTEGER_MONIC_ROOT). A monic polynomial of degree n is *)
(* given by its coefficients c 0, ..., c n with c n = Cx(&1), and x is a     *)
(* root of it if vsum (0..n) (\i. c i * x pow i) = Cx(&0).                   *)
(*                                                                           *)
(* Places. A place of the algebraic numbers is a valuation subring v of the  *)
(* field algebraic_numbers (ANT/valuation_ring.ml) with the maximal ideal m  *)
(* of the ring that v carries:                                               *)
(*                                                                           *)
(*   valuation_subring algebraic_numbers v /\                                *)
(*   maximal_ideal (subring_generated algebraic_numbers v) m                 *)
(*                                                                           *)
(* No constant is defined for this. The theorems turn the two conditions     *)
(* into statements about v and m as sets of complex numbers:                 *)
(*                                                                           *)
(*   ALGEBRAIC_PLACE_ABOVE       above every prime ideal Q of the integers   *)
(*                               of a subfield of the algebraic numbers      *)
(*                               there is a place: m meets these integers    *)
(*                               in Q (the extension theorem of Chevalley)   *)
(*   ALGEBRAIC_PLACE             v consists of algebraic numbers, contains   *)
(*                               the algebraic integers and is closed under  *)
(*                               + - * pow; m is a prime ideal of v, and     *)
(*                               the elements of v outside m are units of v  *)
(*   ALGEBRAIC_PLACE_VSUM        finite sums and products                    *)
(*   ALGEBRAIC_PLACE_MONIC_ROOT  v is integrally closed in the complex       *)
(*                               numbers                                     *)
(*   ALGEBRAIC_PLACE_PRIME       if the prime number p lies in m, then the   *)
(*                               natural numbers in m are the multiples of   *)
(*                               p, and the other ones are units of v        *)
(*   ALGEBRAIC_PLACE_RING        for such a place: v is closed under + and   *)
(*                               *, contains the integers and the            *)
(*                               reciprocals of 1, ..., p - 1, and is        *)
(*                               integrally closed in the complex numbers    *)
(*                                                                           *)
(* A place above Q is a ring in which the numbers that are integral at Q     *)
(* can be added and multiplied without a number field that contains them,    *)
(* and a congruence modulo m between integers of the subfield is a           *)
(* congruence modulo Q.                                                      *)
(*                                                                           *)
(* Proofs. An element of the complex numbers is integral over the integers   *)
(* exactly if it is an algebraic integer (INTEGRAL_ELEMENT_COMPLEX_RING),    *)
(* and the integers of a subfield are the trace of those of the field        *)
(* (RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE_EQ,                                *)
(* RING_OF_INTEGERS_SUBFIELD_GENERATED). A monic relation with coefficients  *)
(* in a subring s of the complex numbers makes x integral over s             *)
(* (ALGPLACE_MONIC_ROOT_INTEGRAL, from INTEGRAL_ELEMENT_FROM_RELATION). Then *)
(* x is an algebraic integer if s is the ring of algebraic integers, since   *)
(* integral closures are integrally closed (INTEGRAL_CLOSURE_IDEMPOT); x is  *)
(* an algebraic number if s is the field of algebraic numbers, since         *)
(* algebraic dependence is transitive (ALGEBRAIC_OVER_TRANS;                 *)
(* ALGPLACE_ALGEBRAIC_MONIC_ROOT); and x lies in s if s is a valuation       *)
(* subring of the algebraic numbers, since valuation subrings are integrally *)
(* closed in their field (VALUATION_SUBRING_INTEGRAL_ELEMENT). The place     *)
(* above Q is VALUATION_SUBRING_DOMINATES for the subring of the integers of *)
(* the subfield. If the prime number p lies in m and does not divide k, then *)
(* a p + b k = 1 with integers a and b, so k in m would give 1 in m.         *)
(*                                                                           *)
(* Sources: Atiyah and Macdonald, Introduction to Commutative Algebra,       *)
(* chapter 5 (integral dependence and valuations: 5.4, 5.18, 5.21);          *)
(* Matsumura, Commutative Ring Theory, section 10 (Theorem 10.2: a           *)
(* valuation ring that dominates a prime ideal of a subring; Theorem 10.3);  *)
(* Lang, Algebra, chapter VII (integral ring extensions; extension of        *)
(* homomorphisms).                                                           *)
(*                                                                           *)
(* Uses: ANT/algebraic_numbers.ml (algebraic_numbers, ALGEBRAIC_NUMBERS,     *)
(* ALGEBRAIC_NUMBERS_ARITH, ALGEBRAIC_NUMBERS_INV, FIELD_ALGEBRAIC_NUMBERS,  *)
(* ALGEBRAIC_NUMBERS_CLOSURE), ANT/valuation_ring.ml (valuation_subring,     *)
(* VALUATION_SUBRING_DOMINATES, VALUATION_SUBRING_MAXIMAL_IDEAL,             *)
(* VALUATION_SUBRING_INTEGRAL_ELEMENT), ANT/valuation_residue.ml             *)
(* (VALUATION_SUBRING_RING_OF_INTEGERS), ANT/relative_split.ml               *)
(* (RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE_EQ,                                *)
(* RING_OF_INTEGERS_SUBFIELD_GENERATED), Baker/algint.ml (algebraic_integer, *)
(* INTEGRAL_ELEMENT_COMPLEX_RING, ALGEBRAIC_INTEGER_SUBRING), and through    *)
(* them ANT/integral.ml, ANT/numfield.ml, Library/ringtheory.ml,             *)
(* Library/fieldtheory.ml and Multivariate/complex_ring.ml.                  *)
(* ========================================================================= *)

needs "ANT/algebraic_numbers.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/relative_split.ml";;
needs "Baker/algint.ml";;

let algebraic_places_saved_tie = !type_invention_error;;
let algebraic_places_saved_interface = !the_interface;;
prioritize_int();; prioritize_complex();; prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The algebraic integers are algebraic numbers, and they are the integers   *)
(* of the field of algebraic numbers and of its subfields.                   *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_INTEGER_IN_ALGEBRAIC_NUMBERS = prove
 (`!x. algebraic_integer x ==> x IN ring_carrier algebraic_numbers`,
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_COMPLEX_RING; IN_ALGEBRAIC_NUMBERS;
    RING_OF_INTEGERS_ALGEBRAIC; FIELD_COMPLEX_RING; RING_OF_INTEGERS_CARRIER;
    IN_ELIM_THM]);;

let RING_OF_INTEGERS_ALGEBRAIC_NUMBERS = prove
 (`ring_carrier(ring_of_integers algebraic_numbers) =
   {x | algebraic_integer x}`,
  MP_TAC(ISPECL [`algebraic_numbers`; `complex_ring`; `\x:complex. x`]
    RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[algebraic_numbers; RING_MONOMORPHISM_INCLUSION];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM; EXTENSION;
              INTEGRAL_ELEMENT_COMPLEX_RING] THEN
  MESON_TAC[ALGEBRAIC_INTEGER_IN_ALGEBRAIC_NUMBERS]);;

let ALGEBRAIC_INTEGER_SUBFIELD = prove
 (`!l x. x IN ring_carrier
               (ring_of_integers(subfield_generated algebraic_numbers l)) <=>
         x IN ring_carrier(subfield_generated algebraic_numbers l) /\
         algebraic_integer x`,
  REWRITE_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED; IN_INTER;
    RING_OF_INTEGERS_ALGEBRAIC_NUMBERS; IN_ELIM_THM; CONJ_ACI]);;

(* ------------------------------------------------------------------------- *)
(* Roots of monic polynomials. A complex number x with                       *)
(* x^n + c(n-1) x^(n-1) + ... + c(0) = 0 is integral over every subring of   *)
(* the complex numbers that contains the coefficients. Hence the algebraic   *)
(* integers are integrally closed in the complex numbers (Atiyah and         *)
(* Macdonald 5.4, 5.5), and so is the field of algebraic numbers.            *)
(* ------------------------------------------------------------------------- *)

let ALGPLACE_MONIC_ROOT_INTEGRAL = prove
 (`!s n c x.
        s subring_of complex_ring /\
        c n = Cx(&1) /\ (!i. i < n ==> c i IN s) /\
        vsum (0..n) (\i. c i * x pow i) = Cx(&0)
        ==> integral_element (subring_generated complex_ring s,complex_ring)
                             I x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `c:num->complex`] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; COMPLEX_RING_CLAUSES;
    IN_UNIV; COMPLEX_RING_POW; COMPLEX_RING_SUM; FINITE_NUMSEG_LT; I_DEF;
      RING_HOMOMORPHISM_INCLUSION] THEN
  UNDISCH_TAC `vsum (0..n) (\i. c i * x pow i) = Cx(&0)` THEN
  UNDISCH_TAC `(c:num->complex) n = Cx(&1)` THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES)
  THENL
   [SIMP_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_LID; CX_INJ;
      REAL_OF_NUM_EQ; ARITH_EQ];
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
    SUBGOAL_THEN `{i:num | i < SUC k} = 0..k` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG; LE_0; LT_SUC_LE];
      ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_ADD_SYM]]]);;

let ALGEBRAIC_INTEGER_MONIC_ROOT = prove
 (`!n c x. c n = Cx(&1) /\ (!i. i < n ==> algebraic_integer(c i)) /\
           vsum (0..n) (\i. c i * x pow i) = Cx(&0)
           ==> algebraic_integer x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM INTEGRAL_ELEMENT_COMPLEX_RING] THEN
  MATCH_MP_TAC INTEGRAL_CLOSURE_IDEMPOT THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
              INTEGRAL_ELEMENT_COMPLEX_RING] THEN
  ASM_SMT_TAC[ALGPLACE_MONIC_ROOT_INTEGRAL; ALGEBRAIC_INTEGER_SUBRING]);;

let ALGPLACE_FIELD_EXTENSION_COMPLEX = prove
 (`field_extension (algebraic_numbers,complex_ring) I`,
  ASM_SMT_TAC[field_extension; FIELD_ALGEBRAIC_NUMBERS; FIELD_COMPLEX_RING;
    algebraic_numbers; I_DEF; RING_MONOMORPHISM_INCLUSION]);;

let ALGPLACE_ALGEBRAIC_MONIC_ROOT = prove
 (`!n c x. c n = Cx(&1) /\
           (!i. i < n ==> c i IN ring_carrier algebraic_numbers) /\
           vsum (0..n) (\i. c i * x pow i) = Cx(&0)
           ==> x IN ring_carrier algebraic_numbers`,
  ASM_SMT_TAC[IN_ALGEBRAIC_NUMBERS; ALGEBRAIC_OVER_TRANS; I_O_ID;
    ALGEBRAIC_NUMBERS_CLOSURE; ALGPLACE_FIELD_EXTENSION_COMPLEX;
    INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC; ALGPLACE_MONIC_ROOT_INTEGRAL;
    algebraic_numbers; SUBRING_SUBRING_GENERATED;
    SUBRING_GENERATED_BY_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Places above a prime of a subfield. The integers of a subfield of a field *)
(* k form a subring of k, which carries the ring of integers of the          *)
(* subfield; so the extension theorem of Chevalley (Matsumura 10.2, Atiyah   *)
(* and Macdonald 5.21) gives a valuation subring of the algebraic numbers    *)
(* whose maximal ideal meets these integers in a given prime ideal.          *)
(* ------------------------------------------------------------------------- *)

let ALGPLACE_RING_OF_INTEGERS_SUBFIELD = prove
 (`!(k:A ring) s.
        ring_carrier(ring_of_integers(subfield_generated k s)) subring_of k /\
        subring_generated k
         (ring_carrier(ring_of_integers(subfield_generated k s))) =
        ring_of_integers(subfield_generated k s)`,
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBRING; SUBRING_OF_SUBFIELD_GENERATED_EQ;
    SUBRING_GENERATED_IDEMPOT; SUBRING_GENERATED_BY_SUBFIELD_GENERATED]);;

let ALGEBRAIC_PLACE_ABOVE = prove
 (`!l Q. prime_ideal (ring_of_integers(subfield_generated algebraic_numbers l))
                     Q
         ==> ?v m. valuation_subring algebraic_numbers v /\
                   maximal_ideal (subring_generated algebraic_numbers v) m /\
                   m INTER
                   ring_carrier
                   (ring_of_integers(subfield_generated algebraic_numbers l)) =
                   Q`,
  ASM_SMT_TAC[VALUATION_SUBRING_DOMINATES; FIELD_ALGEBRAIC_NUMBERS;
    ALGPLACE_RING_OF_INTEGERS_SUBFIELD]);;

(* ------------------------------------------------------------------------- *)
(* The valuation ring and the maximal ideal of a place, as sets of complex   *)
(* numbers: v is a ring of algebraic numbers that contains the algebraic     *)
(* integers, m is a prime ideal of it, and the elements of v outside m are   *)
(* units (Atiyah and Macdonald 5.18). Finite sums and products.              *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_PLACE = prove
 (`!v m. valuation_subring algebraic_numbers v /\
         maximal_ideal (subring_generated algebraic_numbers v) m
         ==> v SUBSET ring_carrier algebraic_numbers /\ m SUBSET v /\
             (!x. algebraic_integer x ==> x IN v) /\
             (!x y. x IN v /\ y IN v
                    ==> x + y IN v /\ x - y IN v /\ x * y IN v) /\
             (!x n. x IN v ==> x pow n IN v) /\
             ~(Cx(&1) IN m) /\
             (!x y. x IN m /\ y IN m ==> x + y IN m /\ x - y IN m) /\
             (!x y. x IN v /\ y IN m ==> x * y IN m) /\
             (!x y. x IN v /\ y IN v /\ x * y IN m ==> x IN m \/ y IN m) /\
             (!x. x IN v /\ ~(x IN m) ==> inv x IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[prime_ideal; PROPER_IDEAL; ring_ideal;
    CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
    CONJUNCT2 ALGEBRAIC_NUMBERS] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  REWRITE_TAC[CONJUNCT2 ALGEBRAIC_NUMBERS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[complex_sub] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`algebraic_numbers`; `v:complex->bool`]
      VALUATION_SUBRING_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_ALGEBRAIC_NUMBERS; SUBSET;
                    IN_ELIM_THM];
    ASM_SMT_TAC[IN_SUBRING_POW; ALGEBRAIC_NUMBERS_ARITH];
    MP_TAC(ISPECL [`algebraic_numbers`; `v:complex->bool`; `m:complex->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[ALGEBRAIC_NUMBERS_INV]]);;

let ALGPLACE_ZERO = prove
 (`!v m. valuation_subring algebraic_numbers v /\
         maximal_ideal (subring_generated algebraic_numbers v) m
         ==> Cx(&0) IN m`,
  ASM_SMT_TAC[MAXIMAL_IMP_PRIME_IDEAL; prime_ideal; PROPER_IDEAL; ring_ideal;
    SUBRING_GENERATED; ALGEBRAIC_NUMBERS]);;

let ALGEBRAIC_PLACE_VSUM = prove
 (`!v m (f:A->complex) s.
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\ FINITE s
        ==> ((!i. i IN s ==> f i IN v)
             ==> vsum s f IN v /\ cproduct s f IN v) /\
            ((!i. i IN s ==> f i IN m) ==> vsum s f IN m)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> p /\ q ==> r ==> s`;
    RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALGEBRAIC_PLACE) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; CPRODUCT_CLAUSES; FORALL_IN_INSERT;
               COMPLEX_VEC_0; ALGEBRAIC_INTEGER_NUM; ALGPLACE_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* A valuation subring of the algebraic numbers is integrally closed in the  *)
(* complex numbers: a root of a monic polynomial with coefficients in v is   *)
(* an algebraic number, and v is integrally closed in the field of algebraic *)
(* numbers (Atiyah and Macdonald 5.18, Matsumura 10.3). The subrings of the  *)
(* algebraic numbers are subrings of the complex numbers, with the same ring *)
(* on them.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ALGPLACE_SUBRINGS = prove
 (`ring_carrier algebraic_numbers subring_of complex_ring /\
   subring_generated complex_ring (ring_carrier algebraic_numbers) =
   algebraic_numbers /\
   (!s. s subring_of algebraic_numbers ==> s subring_of complex_ring) /\
   (!s. s SUBSET ring_carrier algebraic_numbers
        ==> subring_generated algebraic_numbers s =
            subring_generated complex_ring s)`,
  ASM_SMT_TAC[algebraic_numbers; SUBRING_SUBRING_GENERATED;
    SUBRING_GENERATED_BY_SUBRING_GENERATED; SUBRING_GENERATED_IDEMPOT_GEN;
    SUBRING_OF_SUBRING_GENERATED_REV]);;

let ALGEBRAIC_PLACE_MONIC_ROOT = prove
 (`!v n c x.
        valuation_subring algebraic_numbers v /\
        c n = Cx(&1) /\ (!i. i < n ==> c i IN v) /\
        vsum (0..n) (\i. c i * x pow i) = Cx(&0)
        ==> x IN v`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
  EXISTS_TAC `algebraic_numbers` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (el 2 (CONJUNCTS ALGPLACE_SUBRINGS))) THEN
  SUBGOAL_THEN `v SUBSET ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [ASM_MESON_TAC[subring_of]; ALL_TAC] THEN
  ASM_SIMP_TAC[ALGPLACE_SUBRINGS] THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring (v:complex->bool)`; `complex_ring`;
    `I:complex->complex`; `ring_carrier algebraic_numbers`; `x:complex`]
   INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
  ASM_SMT_TAC[ALGPLACE_SUBRINGS; CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_I;
    I_DEF; RING_HOMOMORPHISM_INCLUSION; ALGPLACE_MONIC_ROOT_INTEGRAL;
    ALGPLACE_ALGEBRAIC_MONIC_ROOT]);;

(* ------------------------------------------------------------------------- *)
(* Places above a prime number p (p lies in m). The natural numbers in m are *)
(* the multiples of p, and a natural number that p does not divide is a unit *)
(* of v. So v contains the integers and the reciprocals of 1, ..., p - 1.    *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_PLACE_PRIME = prove
 (`!v m p k.
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        prime p /\ Cx(&p) IN m
        ==> (Cx(&k) IN m <=> p divides k) /\
            (~(p divides k) ==> inv(Cx(&k)) IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT
   `(q ==> p) /\ (~q ==> ~p) /\ (~p ==> r)
    ==> (p <=> q) /\ (~q ==> r)`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[divides; REAL_OF_NUM_MUL; CX_MUL; ALGEBRAIC_INTEGER_NUM;
      ALGEBRAIC_PLACE];
    ASM_SIMP_TAC[GSYM PRIME_COPRIME_EQ; num_coprime;
      int_coprime; LEFT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[int_add_th; int_mul_th; CX_ADD; CX_MUL;
      ALGEBRAIC_INTEGER_INTEGER; INTEGER_REAL_OF_INT; ALGEBRAIC_PLACE];
    ASM_SIMP_TAC[ALGEBRAIC_INTEGER_NUM; ALGEBRAIC_PLACE]]);;

let ALGEBRAIC_PLACE_RING = prove
 (`!v m p.
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        prime p /\ Cx(&p) IN m
        ==> (!x y. x IN v /\ y IN v ==> x + y IN v /\ x * y IN v) /\
            (!n. integer n ==> Cx n IN v) /\
            (!k. 0 < k /\ k < p ==> inv(Cx(&k)) IN v) /\
            (!n c x. c n = Cx(&1) /\ (!i. i < n ==> c i IN v) /\
                     vsum (0..n) (\i. c i * x pow i) = Cx(&0)
                     ==> x IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ALGEBRAIC_INTEGER_INTEGER; ALGEBRAIC_PLACE] THEN
  ASM_SMT_TAC[ALGEBRAIC_PLACE_PRIME; DIVIDES_LE; ALGEBRAIC_PLACE_MONIC_ROOT]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag found at the start.                    *)
(* ------------------------------------------------------------------------- *)

the_interface := algebraic_places_saved_interface;;
type_invention_error := algebraic_places_saved_tie;;
