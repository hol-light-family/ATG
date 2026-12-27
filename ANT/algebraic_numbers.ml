(* ========================================================================= *)
(* The field of algebraic numbers inside the complex numbers.                *)
(*                                                                           *)
(*   algebraic_numbers = the subfield of complex_ring of the numbers that    *)
(*                       are algebraic over the prime subfield               *)
(*                                                                           *)
(* of the type :complex ring. Its carrier is the set of the x with           *)
(* algebraic_over (subfield_generated complex_ring {},complex_ring) I x, and *)
(* its operations are those of the complex numbers (ALGEBRAIC_NUMBERS,       *)
(* IN_ALGEBRAIC_NUMBERS, ALGEBRAIC_NUMBERS_ARITH, ALGEBRAIC_NUMBERS_INV,     *)
(* ALGEBRAIC_NUMBERS_DIV); ALGEBRAIC_NUMBERS_CLOSED lists the closure of the *)
(* carrier under them.                                                       *)
(*                                                                           *)
(* It is an algebraic closure of the rational numbers: a field               *)
(* (FIELD_ALGEBRAIC_NUMBERS), algebraically closed                           *)
(* (ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS), of characteristic 0       *)
(* (RING_CHAR_ALGEBRAIC_NUMBERS), with the prime subfield of the complex     *)
(* numbers as its prime subfield (ALGEBRAIC_NUMBERS_PRIME_SUBFIELD), over    *)
(* which it is algebraic and Galois (ALGEBRAIC_EXTENSION_ALGEBRAIC_NUMBERS,  *)
(* GALOIS_EXTENSION_ALGEBRAIC_NUMBERS). So it satisfies qbar_setting of      *)
(* FLT/qbarclosure.ml (QBAR_SETTING_ALGEBRAIC_NUMBERS).                      *)
(*                                                                           *)
(* Number fields inside the complex numbers. If subfield_generated           *)
(* complex_ring s is a number field, its carrier lies in the algebraic       *)
(* numbers, is a subfield of them and generates there the same field         *)
(* (NUMBER_FIELD_SUBSET_ALGEBRAIC_NUMBERS, NUMBER_FIELD_SUBFIELD_OF_         *)
(* ALGEBRAIC_NUMBERS), and the algebraic numbers are algebraic and Galois    *)
(* over it (NUMBER_FIELD_GALOIS_EXTENSION_ALGEBRAIC_NUMBERS). So the         *)
(* Galois group of the algebraic numbers over such a field is                *)
(* galois_group (subfield_generated complex_ring s,algebraic_numbers) I.     *)
(*                                                                           *)
(* For n nonzero, the number exp(2 pi i / n), written as in                  *)
(* RING_ORDER_COMPLEX_ROOT_OF_UNITY of Multivariate/complex_field.ml, is an  *)
(* algebraic number of order n (ALGEBRAIC_NUMBERS_ROOT_OF_UNITY), so the     *)
(* algebraic numbers have an element of every order, as the theorems on      *)
(* cyclotomic_character of ANT/cyclotomic_character.ml ask.                  *)
(*                                                                           *)
(* The field is the algebraic closure of Q inside the complex numbers, not   *)
(* an abstract algebraic closure in which number fields are embedded: so     *)
(* the number fields of the proofs, which are subfields of complex_ring, are *)
(* subfields of it by inclusion, and complex conjugation is cnj.             *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 26 theorems of this file are kept.  *)

needs "Library/galois.ml";;
needs "ANT/numfield.ml";;
needs "FLT/qbarclosure.ml";;
needs "Multivariate/complex_field.ml";;

let algebraic_numbers_saved_tie = !type_invention_error;;
let algebraic_numbers_saved_interface = !the_interface;;
prioritize_int();; prioritize_complex();; prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definition, and the carrier and operations.                           *)
(* ------------------------------------------------------------------------- *)

let algebraic_numbers = new_definition
 `algebraic_numbers =
        subring_generated complex_ring
         {x | algebraic_over
               (subfield_generated complex_ring {},complex_ring) I x}`;;

let ALGEBRAIC_NUMBERS_SUBFIELD_OF = prove
 (`{x | algebraic_over (subfield_generated complex_ring {},complex_ring) I x}
   subfield_of complex_ring`,
  MATCH_MP_TAC SUBFIELD_OF_ALGEBRAIC_OVER THEN
  REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING]);;

let ALGEBRAIC_NUMBERS = prove
 (`ring_carrier algebraic_numbers =
        {x | algebraic_over
              (subfield_generated complex_ring {},complex_ring) I x} /\
   ring_0 algebraic_numbers = Cx(&0) /\
   ring_1 algebraic_numbers = Cx(&1) /\
   ring_neg algebraic_numbers = (--) /\
   ring_add algebraic_numbers = (+) /\
   ring_mul algebraic_numbers = ( * )`,
  ASM_SMT_TAC[algebraic_numbers; SUBRING_GENERATED; COMPLEX_RING_CLAUSES;
    CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
    ALGEBRAIC_NUMBERS_SUBFIELD_OF]);;

let IN_ALGEBRAIC_NUMBERS = prove
 (`!x. x IN ring_carrier algebraic_numbers <=>
       algebraic_over (subfield_generated complex_ring {},complex_ring) I x`,
  REWRITE_TAC[ALGEBRAIC_NUMBERS; IN_ELIM_THM]);;

let ALGEBRAIC_NUMBERS_ARITH = prove
 (`ring_sub algebraic_numbers = (-) /\
   ring_pow algebraic_numbers = (pow) /\
   ring_of_num algebraic_numbers = (\n. Cx(&n)) /\
   ring_of_int algebraic_numbers = (\n. Cx(real_of_int n))`,
  ASM_SMT_TAC[algebraic_numbers; RING_POW_SUBRING_GENERATED;
    RING_OF_NUM_SUBRING_GENERATED; RING_OF_INT_SUBRING_GENERATED;
    COMPLEX_RING_POW; COMPLEX_RING_OF_NUM; COMPLEX_RING_OF_INT; FUN_EQ_THM;
    ring_sub; SUBRING_GENERATED; COMPLEX_RING_CLAUSES; complex_sub]);;

let ALGEBRAIC_NUMBERS_INV = prove
 (`!x. x IN ring_carrier algebraic_numbers
       ==> ring_inv algebraic_numbers x = inv x`,
  ASM_SMT_TAC[RING_INV_0; ALGEBRAIC_NUMBERS; algebraic_numbers;
    RING_INV_SUBRING_GENERATED; ALGEBRAIC_NUMBERS_SUBFIELD_OF;
    COMPLEX_RING_CLAUSES; COMPLEX_RING_INV]);;

let ALGEBRAIC_NUMBERS_DIV = prove
 (`!x y. y IN ring_carrier algebraic_numbers
         ==> ring_div algebraic_numbers x y = x / y`,
  SIMP_TAC[ring_div; ALGEBRAIC_NUMBERS_INV; CONJUNCT2 ALGEBRAIC_NUMBERS;
    complex_div]);;

let ALGEBRAIC_NUMBERS_CLOSED = prove
 (`Cx(&0) IN ring_carrier algebraic_numbers /\
   Cx(&1) IN ring_carrier algebraic_numbers /\
   (!n. Cx(&n) IN ring_carrier algebraic_numbers) /\
   (!x. x IN ring_carrier algebraic_numbers
        ==> --x IN ring_carrier algebraic_numbers) /\
   (!x n. x IN ring_carrier algebraic_numbers
          ==> x pow n IN ring_carrier algebraic_numbers) /\
   (!x y. x IN ring_carrier algebraic_numbers /\
          y IN ring_carrier algebraic_numbers
          ==> x + y IN ring_carrier algebraic_numbers) /\
   (!x y. x IN ring_carrier algebraic_numbers /\
          y IN ring_carrier algebraic_numbers
          ==> x - y IN ring_carrier algebraic_numbers) /\
   (!x y. x IN ring_carrier algebraic_numbers /\
          y IN ring_carrier algebraic_numbers
          ==> x * y IN ring_carrier algebraic_numbers) /\
   (!x. x IN ring_carrier algebraic_numbers
        ==> inv x IN ring_carrier algebraic_numbers) /\
   (!x y. x IN ring_carrier algebraic_numbers /\
          y IN ring_carrier algebraic_numbers
          ==> x / y IN ring_carrier algebraic_numbers)`,
  let inst th =
    REWRITE_RULE[CONJUNCT2 ALGEBRAIC_NUMBERS; ALGEBRAIC_NUMBERS_ARITH]
                (ISPEC `algebraic_numbers` th) in
  SIMP_TAC[inst RING_OF_NUM; inst RING_NEG; inst RING_POW; inst RING_ADD;
    inst RING_SUB; inst RING_MUL] THEN
  ASM_SMT_TAC[RING_INV; ALGEBRAIC_NUMBERS_INV; RING_DIV;
              ALGEBRAIC_NUMBERS_DIV]);;

(* ------------------------------------------------------------------------- *)
(* An algebraic closure of the rational numbers.                             *)
(* ------------------------------------------------------------------------- *)

let FIELD_ALGEBRAIC_NUMBERS = prove
 (`field algebraic_numbers`,
  REWRITE_TAC[algebraic_numbers] THEN MATCH_MP_TAC FIELD_ALGEBRAIC_OVER THEN
  REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING]);;

let ALGEBRAIC_NUMBERS_PRIME_SUBFIELD = prove
 (`subfield_generated algebraic_numbers {} =
   subfield_generated complex_ring {}`,
  REWRITE_TAC[algebraic_numbers] THEN MATCH_MP_TAC PRIME_SUBFIELD_SUBFIELD THEN
  REWRITE_TAC[ALGEBRAIC_NUMBERS_SUBFIELD_OF]);;

let ALGEBRAIC_NUMBERS_CLOSURE = prove
 (`algebraic_extension
    (subfield_generated complex_ring {},algebraic_numbers) I /\
   algebraically_closed_field algebraic_numbers`,
  ASM_SMT_TAC[algebraic_numbers; ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_OVER;
    FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING;
    ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING]);;

let ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS = prove
 (`algebraically_closed_field algebraic_numbers`,
  REWRITE_TAC[ALGEBRAIC_NUMBERS_CLOSURE]);;

let RING_CHAR_ALGEBRAIC_NUMBERS = prove
 (`ring_char algebraic_numbers = 0`,
  REWRITE_TAC[algebraic_numbers; RING_CHAR_SUBRING_GENERATED;
              RING_CHAR_COMPLEX_RING]);;

let ALGEBRAIC_EXTENSION_ALGEBRAIC_NUMBERS = prove
 (`algebraic_extension
    (subfield_generated algebraic_numbers {},algebraic_numbers) I`,
  REWRITE_TAC[ALGEBRAIC_NUMBERS_PRIME_SUBFIELD; ALGEBRAIC_NUMBERS_CLOSURE]);;

let QBAR_SETTING_ALGEBRAIC_NUMBERS = prove
 (`qbar_setting algebraic_numbers`,
  REWRITE_TAC[QBAR_SETTING_ALGEBRAIC; ALGEBRAIC_EXTENSION_ALGEBRAIC_NUMBERS;
              ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS;
              RING_CHAR_ALGEBRAIC_NUMBERS]);;

let GALOIS_EXTENSION_ALGEBRAIC_NUMBERS = prove
 (`galois_extension
    (subfield_generated algebraic_numbers {},algebraic_numbers) I`,
  MP_TAC QBAR_SETTING_ALGEBRAIC_NUMBERS THEN SIMP_TAC[qbar_setting]);;

(* ------------------------------------------------------------------------- *)
(* Number fields inside the complex numbers.                                 *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_SUBSET_ALGEBRAIC_NUMBERS = prove
 (`!s. number_field(subfield_generated complex_ring s)
       ==> ring_carrier(subfield_generated complex_ring s) SUBSET
           ring_carrier algebraic_numbers`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; IN_ALGEBRAIC_NUMBERS] THEN
  ASM_SMT_TAC[NUMBER_FIELD_ALGEBRAIC; ALGEBRAIC_OVER_MONOMORPHIC_IMAGE; I_O_ID;
    I_THM; PRIME_SUBFIELD_SUBFIELD_GENERATED; field_extension;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; FIELD_EXTENSION_SUBFIELD_GENERATED;
    FIELD_COMPLEX_RING]);;

let NUMBER_FIELD_SUBFIELD_OF_ALGEBRAIC_NUMBERS = prove
 (`!s. number_field(subfield_generated complex_ring s)
       ==> ring_carrier(subfield_generated complex_ring s) subfield_of
           algebraic_numbers /\
           subfield_generated algebraic_numbers
            (ring_carrier(subfield_generated complex_ring s)) =
           subfield_generated complex_ring s`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_SUBSET_ALGEBRAIC_NUMBERS) THEN
  SUBGOAL_THEN
   `algebraic_numbers =
    subfield_generated complex_ring (ring_carrier algebraic_numbers)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ALGEBRAIC_NUMBERS; algebraic_numbers] THEN
    MATCH_MP_TAC SUBRING_SUBFIELD_ALGEBRAIC_OVER THEN
    REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier algebraic_numbers subfield_of complex_ring /\
    ring_carrier(subfield_generated complex_ring s) subfield_of complex_ring`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_SUBFIELD_GENERATED; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) /\ q ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o
    RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
    SET_RULE `(t:complex->bool) SUBSET s ==> s INTER t = t`;
    SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]);;

let NUMBER_FIELD_GALOIS_EXTENSION_ALGEBRAIC_NUMBERS = prove
 (`!s. number_field(subfield_generated complex_ring s)
       ==> galois_extension
            (subfield_generated complex_ring s,algebraic_numbers) I /\
           algebraic_extension
            (subfield_generated complex_ring s,algebraic_numbers) I`,
  ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
    NUMBER_FIELD_SUBFIELD_OF_ALGEBRAIC_NUMBERS;
    GALOIS_EXTENSION_SUBFIELD_GENERATED; GALOIS_EXTENSION_ALGEBRAIC_NUMBERS;
    IMAGE_I; PRIME_SUBFIELD_MINIMAL]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity of every order.                                            *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_NUMBERS_ROOT_OF_UNITY = prove
 (`!n. ~(n = 0)
       ==> cexp(Cx(&2 * pi) * ii / Cx(&n)) IN ring_carrier algebraic_numbers /\
           ring_order algebraic_numbers (cexp(Cx(&2 * pi) * ii / Cx(&n))) = n`,
  ASM_SMT_TAC[IN_ALGEBRAIC_NUMBERS; ALGEBRAIC_OVER_POW_EQ;
    FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING;
    COMPLEX_RING_CLAUSES; RING_POW_RING_ORDER;
    RING_ORDER_COMPLEX_ROOT_OF_UNITY; ALGEBRAIC_OVER_1; algebraic_numbers;
    RING_ORDER_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag found at the start.                    *)
(* ------------------------------------------------------------------------- *)

the_interface := algebraic_numbers_saved_interface;;
type_invention_error := algebraic_numbers_saved_tie;;
