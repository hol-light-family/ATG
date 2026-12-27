(* ========================================================================= *)
(* Diophantine sets over the ring of integers O_k of a number field k.       *)
(*                                                                           *)
(* Divisibility in O_k: x <> 0 iff x y = (2 z - 1)(3 z - 1) for some y, z in *)
(* O_k (NF_NONZERO_EQ); den(t) divides den(u) (nf_dendiv k t u) iff          *)
(* t = c1 u + c2 with c1, c2 in O_k (NF_DENDIV_ALT); valuations of integers  *)
(* and divisibility by valuations (NF_DIVIDES_VALUATION); the elementary     *)
(* PRODUCT_SHIFT_SQUARE_BAD_PART. Valuations of sums and products in the     *)
(* form "x = 0 or c <= v_P(x)" (NF_VALUATION_ADD_LB, _MUL_LB,                *)
(* _ADD_DOMINANT, _ADD_STRICT_LB). The norm of a divisor in O_k of an        *)
(* integer M <> 0 is an integer of absolute value at most |M|^n, n = [k:Q]   *)
(* (NF_NORM_DIVIDES_INT).                                                    *)
(*                                                                           *)
(* Formulas over k (types ptm and pfm: polynomial terms with integer         *)
(* constants, equations, integrality, nonzeroness, den-divisibility,         *)
(* conjunction and disjunction): terms are quotients of polynomial           *)
(* functions of numerator/denominator pairs (PFORM_TERM_FRACTION), and each  *)
(* formula agrees with a diophantine set over O_k of such pairs              *)
(* (PFORM_FORMULA).                                                          *)
(*                                                                           *)
(* Uses the ANT library (number fields, rings of integers, valuations,       *)
(* norms).                                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 52 of the 69 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/algebra.ml";;
needs "Elliptic/diophantine.ml";;
needs "ANT/sunits.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfdioph_iface = !the_interface;;
let ellport_nfdioph_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Den-divisibility of elements of a number field.                           *)
(* ------------------------------------------------------------------------- *)

(* den(t) | den(u) for t, u in a number field k, in terms of valuations:   *)
(* for every nonzero prime P of O_k, min(0,v_P(u)) <= min(0,v_P(t)).        *)

let nf_dendiv = new_definition
 `nf_dendiv (k:A ring) t u <=>
        !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            ==> min (&0) (dedekind_valuation (ring_of_integers k,k) I P u) <=
                min (&0) (dedekind_valuation (ring_of_integers k,k) I P t)`;;

(* ------------------------------------------------------------------------- *)
(* Divisibility, nonzero elements and valuations in O_k (see the file        *)
(* header).                                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Generic lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Write |m| = 2^a u with u odd; with Bezout coefficients s t, b c, x y for  *)
(* (u,2^a), (2,u) and (3,2^a), z = x u s + b 2^a t has 2 z = 1 mod u and     *)
(* 3 z = 1 mod 2^a.                                                          *)

let INT_EXISTS_DIVIDES_LINEAR_PRODUCT = prove
 (`!m:int. ~(m = &0) ==> ?z. m divides ((&2 * z - &1) * (&3 * z - &1))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(num_of_int(abs m) = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT; INT_ABS_POS;
      INT_ABS_ZERO];
    REWRITE_TAC[GSYM EVEN_ODD_DECOMPOSITION]] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `u:num`
    STRIP_ASSUME_TAC)) THEN
  ONCE_REWRITE_TAC[GSYM INT_DIVIDES_LABS] THEN
  SUBGOAL_THEN `abs(m:int) = &u * &2 pow a` SUBST1_TAC THENL
   [ASM_SMT_TAC[INT_OF_NUM_MUL; INT_OF_NUM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coprime(&u:int,&2 pow a) /\ coprime(&2:int,&u) /\
    coprime(&3:int,&2 pow a)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_POW; GSYM num_coprime; COPRIME_REXP; COPRIME_2;
      ARITH];
    ALL_TAC] THEN
  SPEC_TAC(`(&2 pow a):int`,`q:int`) THEN SPEC_TAC(`&u:int`,`w:int`) THEN
  REWRITE_TAC[int_coprime] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:int` (X_CHOOSE_TAC `t:int`))
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:int` (X_CHOOSE_TAC `c:int`))
                     (X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)))) THEN
  EXISTS_TAC `x * w * s + b * q * t:int` THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!u q a b:int. u divides a /\ q divides b ==> (u * q) divides (a * b)`) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `&2 * b + w * c = &1:int` THEN
    UNDISCH_TAC `w * s + q * t = &1:int`;
    UNDISCH_TAC `&3 * x + q * y = &1:int` THEN
    UNDISCH_TAC `w * s + q * t = &1:int`] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Integers in O and their valuations.                                       *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INTEGERS_ELEMENT = prove
 (`!k x:A. x IN ring_carrier(ring_of_integers k) ==> x IN ring_carrier k`,
  MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

let NF_RING_OF_INT_EQ_0 = prove
 (`!k:A ring n. number_field k ==> (ring_of_int k n = ring_0 k <=> n = &0)`,
  SIMP_TAC[number_field; RING_OF_INT_EQ_0_CHAR_0]);;

let NF_VALUATION_INTEGRAL_POS = prove
 (`!k:A ring P x.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier(ring_of_integers k) /\ ~(x = ring_0 k)
        ==> &0 <= dedekind_valuation (ring_of_integers k,k) I P x`,
  SIMP_TAC[NUMBER_FIELD_VALUATION_RING_OF_INTEGERS; INT_POS]);;

let NF_INTEGRAL_RATIONAL = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier(ring_of_integers k) /\
        x IN ring_carrier(subfield_generated k {})
        ==> ?m. x = ring_of_int k m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_UNIV] THEN
  ASM_SMT_TAC[]);;

(* If n z = 1 with z in O then z = 1 / n is an integer, so n divides 1.      *)

let NF_INTEGRAL_INT_INVERSE = prove
 (`!k:A ring n z.
        number_field k /\ z IN ring_carrier(ring_of_integers k) /\
        ring_mul k (ring_of_int k n) z = ring_1 k
        ==> n divides &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_ELEMENT) THEN
  SUBGOAL_THEN `~(n:int = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INT_0; RING_MUL_LZERO; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] NF_INTEGRAL_RATIONAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `z = ring_div k (ring_of_int k (&1)) (ring_of_int k n):A`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[ring_div; RING_OF_INT_1; RING_MUL_LID; RING_OF_INT;
       RING_RINV_UNIQUE];
      ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`&1:int`; `n:int`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST_ALL_TAC)] THEN
  UNDISCH_TAC
   `ring_mul k (ring_of_int k n) (ring_of_int k j) = ring_1 k:A` THEN
  ASM_SIMP_TAC[RING_OF_INT_CLAUSES; RING_OF_INT_EQ_CHAR_0] THEN
  CONV_TAC INTEGER_RULE);;

let NF_VALUATION_INT_COPRIME = prove
 (`!k:A ring P m n.
        number_field k /\ coprime(m,n) /\ ~(m = &0) /\ ~(n = &0) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_int k m) = &0 \/
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_int k n) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_int k m IN P /\ ring_of_int k n IN (P:A->bool))`
  MP_TAC THENL
   [ASM_SMT_TAC[int_coprime; RING_1_NOT_IN_PRIME_IDEAL; RING_OF_INTEGERS;
     RING_OF_INT_1; RING_OF_INT_ADD; RING_OF_INT_MUL; PRIME_IMP_RING_IDEAL;
     IN_RING_IDEAL_ADD; IN_RING_IDEAL_RMUL; RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SMT_TAC[NUMBER_FIELD_VALUATION_PRIME_IDEAL; NF_VALUATION_INTEGRAL_POS;
    RING_OF_INT_IN_RING_OF_INTEGERS; NF_RING_OF_INT_EQ_0]);;

(* (=>): b / a has nonnegative valuations, so it is in O, and it is in the   *)
(* prime subfield, so it is an integer c with b = a c.                       *)

let NF_VALUATION_INT_DIVIDES = prove
 (`!k:A ring a b.
        number_field k /\ ~(a = &0) /\ ~(b = &0)
        ==> ((!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                  ==> dedekind_valuation (ring_of_integers k,k) I P
                        (ring_of_int k a) <=
                      dedekind_valuation (ring_of_integers k,k) I P
                        (ring_of_int k b)) <=>
             a divides b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `ring_div k (ring_of_int k b) (ring_of_int k a):A`]
      NF_INTEGRAL_RATIONAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[NUMBER_FIELD_VALUATION_INTEGRAL; RING_DIV; RING_OF_INT;
         FIELD_DIV_EQ_0; NF_RING_OF_INT_EQ_0; NUMBER_FIELD_VALUATION_DIV];
        ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0; IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`b:int`; `a:int`] THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_TAC `c:int`)] THEN
    ASM_SMT_TAC[int_divides; RING_OF_INT_MUL; FIELD_DIV_LMUL; RING_OF_INT;
      NF_RING_OF_INT_EQ_0; RING_OF_INT_EQ_CHAR_0];
    ASM_SMT_TAC[int_divides; RING_OF_INT_MUL;
      NUMBER_FIELD_VALUATION_MUL; RING_OF_INT; NF_RING_OF_INT_EQ_0;
      NF_VALUATION_INTEGRAL_POS; RING_OF_INT_IN_RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* Valuations of products and sums with the convention "x = 0 or a bound     *)
(* on v_P(x)" (v_P(0) is unspecified): the forms of                          *)
(* NUMBER_FIELD_VALUATION_MUL, _ADD and _ADD_STRICT used by the number-field *)
(* files.                                                                    *)
(* ------------------------------------------------------------------------- *)

let NF_VALUATION_MUL_LB = prove
 (`!k:A ring P x y m n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        (x = ring_0 k \/ m <=
         dedekind_valuation (ring_of_integers k,k) I P x) /\
        (y = ring_0 k \/ n <= dedekind_valuation (ring_of_integers k,k) I P y)
        ==> ring_mul k x y = ring_0 k \/
            m + n <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_mul k x y)`,
  ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO; NUMBER_FIELD_VALUATION_MUL]);;

let NF_VALUATION_ADD_LB = prove
 (`!k:A ring P x y m n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        (x = ring_0 k \/ m <=
         dedekind_valuation (ring_of_integers k,k) I P x) /\
        (y = ring_0 k \/ n <= dedekind_valuation (ring_of_integers k,k) I P y)
        ==> ring_add k x y = ring_0 k \/
            min m n <= dedekind_valuation (ring_of_integers k,k) I P
              (ring_add k x y)`,
  ASM_SMT_TAC[RING_ADD_LZERO; RING_ADD_RZERO; NUMBER_FIELD_VALUATION_ADD]);;

let NF_VALUATION_ADD_DOMINANT = prove
 (`!k:A ring P x y.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = ring_0 k) /\
        (y = ring_0 k \/
         dedekind_valuation (ring_of_integers k,k) I P x <
         dedekind_valuation (ring_of_integers k,k) I P y)
        ==> ~(ring_add k x y = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_add k x y) =
            dedekind_valuation (ring_of_integers k,k) I P x`,
  ASM_SMT_TAC[RING_ADD_RZERO; NUMBER_FIELD_VALUATION_ADD_STRICT; RING_ADD_EQ_0;
    NUMBER_FIELD_VALUATION_NEG]);;

let NF_VALUATION_ADD_STRICT_LB = prove
 (`!k:A ring P x y n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN ring_carrier k /\
        (y = ring_0 k \/ n <=
         dedekind_valuation (ring_of_integers k,k) I P y) /\
        dedekind_valuation (ring_of_integers k,k) I P x < n
        ==> ~(ring_add k x y = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_add k x y) =
            dedekind_valuation (ring_of_integers k,k) I P x`,
  ASM_SMT_TAC[NF_VALUATION_ADD_DOMINANT]);;

(* ------------------------------------------------------------------------- *)
(* Nonzero elements of O by a polynomial condition.                          *)
(* ------------------------------------------------------------------------- *)

let NF_NONZERO_EQ = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier(ring_of_integers k)
        ==> (~(x = ring_0 k) <=>
             ?y z. y IN ring_carrier(ring_of_integers k) /\
                   z IN ring_carrier(ring_of_integers k) /\
                   ring_mul k x y =
                   ring_mul k
                    (ring_sub k (ring_mul k (ring_of_int k (&2)) z) (ring_1 k))
                    (ring_sub k (ring_mul k (ring_of_int k (&3)) z)
                                (ring_1 k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_ELEMENT) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ideal_generated (ring_of_integers k) {x:A}`]
      RING_OF_INTEGERS_IDEAL_INTEGER) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[IDEAL_GENERATED_EQ_0; RING_OF_INTEGERS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
    REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2))) THEN
    MP_TAC(SPEC `m:int` INT_EXISTS_DIVIDES_LINEAR_PRODUCT) THEN
    ASM_REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:int` (X_CHOOSE_TAC `c:int`)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul k w (ring_of_int k c):A`; `ring_of_int k z0:A`] THEN
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_ELEMENT) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `w:A`;
                     `ring_of_int k c:A`] RING_MUL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_IN_RING_OF_INTEGERS];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_mul k (ring_of_int k m) (ring_of_int k c):A` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_INT];
      ASM_REWRITE_TAC[RING_OF_INT_CLAUSES]];
    ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT; FIELD_MUL_EQ_0;
      RING_SUB; RING_MUL; RING_OF_INT; RING_1; RING_SUB_EQ_0;
      NF_INTEGRAL_INT_INVERSE; INT_DIVIDES_ONE]]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility of denominators.                                             *)
(* ------------------------------------------------------------------------- *)

let NF_COMMON_DENOMINATOR = prove
 (`!k:A ring x y.
        number_field k /\ x IN ring_carrier k /\ y IN ring_carrier k
        ==> ?d. d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
                ring_mul k d x IN ring_carrier(ring_of_integers k) /\
                ring_mul k d y IN ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{x:A,y}`; `\z:A. z`]
    RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY]);;

let NF_PRINCIPAL_IDEAL_NONZERO = prove
 (`!k x:A.
        x IN ring_carrier(ring_of_integers k) /\ ~(x = ring_0 k)
        ==> ring_ideal (ring_of_integers k)
                       (ideal_generated (ring_of_integers k) {x}) /\
            ~(ideal_generated (ring_of_integers k) {x} = {ring_0 k})`,
  ASM_SMT_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
    RING_OF_INTEGERS]);;

(* (=>): with d, d u, d t in O, v_P(d t) >= min(v_P(d u),v_P(d)), which is   *)
(* v_P of J = d u O + d O, so d t = d u c1 + d c2 is in J; cancel d.         *)
(* (<=): v_P(c1 u + c2) >= min(v_P(c1) + v_P(u),v_P(c2)) >= min(0,v_P(u)).   *)

let NF_DENDIV_ALT = prove
 (`!k:A ring t u.
        number_field k /\ t IN ring_carrier k /\ u IN ring_carrier k /\
        ~(t = ring_0 k) /\ ~(u = ring_0 k)
        ==> (nf_dendiv k t u <=>
             ?c1 c2. c1 IN ring_carrier(ring_of_integers k) /\
                     c2 IN ring_carrier(ring_of_integers k) /\
                     t = ring_add k (ring_mul k c1 u) c2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  REWRITE_TAC[nf_dendiv] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `t:A`] NF_COMMON_DENOMINATOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k d t IN
      ring_setadd (ring_of_integers k)
        (ideal_generated (ring_of_integers k) {ring_mul k d u})
        (ideal_generated (ring_of_integers k) {d:A})`
    MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_mul k d u:A`]
        NF_PRINCIPAL_IDEAL_NONZERO) THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_mul k d t:A`]
        NF_PRINCIPAL_IDEAL_NONZERO) THEN
      MP_TAC(ISPECL [`k:A ring`; `d:A`] NF_PRINCIPAL_IDEAL_NONZERO) THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `!x s t:A->bool. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `ideal_generated (ring_of_integers k) {ring_mul k d t:A}` THEN
      ASM_SIMP_TAC[IN_IDEAL_GENERATED_SELF] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
          `ideal_generated (ring_of_integers k) {ring_mul k d t:A}`;
          `ring_setadd (ring_of_integers k)
             (ideal_generated (ring_of_integers k) {ring_mul k d u})
             (ideal_generated (ring_of_integers k) {d:A})`]
        DEDEKIND_IDEAL_SUBSET_VALUATION) THEN
      ASM_SMT_TAC[RING_OF_INTEGERS; IDEAL_VALUATION_SETADD;
        NUMBER_FIELD_VALUATION_RING_OF_INTEGERS; NUMBER_FIELD_VALUATION_MUL;
          RING_IDEAL_SETADD; RING_SETADD_SUPERSET_RIGHT; IN_RING_IDEAL_0;
          IDEAL_GENERATED_SUBSET; FIELD_MUL_EQ_0];
      ALL_TAC] THEN
    REWRITE_TAC[ring_setadd; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_mul k d u:A`; `p:A`]
      IN_IDEAL_GENERATED_SING_EQ) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `d:A`; `q:A`]
      IN_IDEAL_GENERATED_SING_EQ) THEN
    ASM_SIMP_TAC[ring_divides; RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`c1:A`; `c2:A`] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(c1:A) IN ring_carrier k /\ (c2:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `d:A`] INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD; RING_MUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check
     ((=) `ring_mul k d t:A` o lhs o concl)) THEN
    REPEAT(FIRST_X_ASSUM SUBST1_TAC) THEN
    RING_TAC;
    ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT; RING_MUL_LZERO; RING_ADD_LZERO;
      NF_VALUATION_INTEGRAL_POS; RING_ADD_RZERO; RING_MUL;
      NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* An elementary fact: if D n! divides m then each j in 1..n divides m, so   *)
(* m^2 + j = j (m (m / j) + 1) and the second factors are 1 mod D.           *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_SHIFT_SQUARE_BAD_PART = prove
 (`!D n m. ~(D = 0) /\ (D * FACT n) divides m
          ==> ?U. coprime(U,D) /\
                  nproduct(1..n) (\j. m EXP 2 + j) divides U * FACT n`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `nproduct(1..n) (\j. m * (m DIV j) + 1)` THEN CONJ_TAC THENL
   [SIMP_TAC[COPRIME_NPRODUCT_EQ; FINITE_NUMSEG] THEN
    UNDISCH_TAC `(D * FACT n) divides m` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
     `!D f m. D * f divides m ==> !q. coprime(m * q + 1,D)`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nproduct(1..n) (\j. m EXP 2 + j) =
    nproduct(1..n) (\j. j * (m * (m DIV j) + 1))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NPRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(j:num) divides m` MP_TAC THENL
     [TRANS_TAC DIVIDES_TRANS `FACT n` THEN
      ASM_SIMP_TAC[DIVIDES_FACT] THEN
      UNDISCH_TAC `(D * FACT n) divides m` THEN
      CONV_TAC NUMBER_RULE;
      REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
      ASM_SIMP_TAC[DIV_MULT; ARITH_RULE `1 <= j ==> ~(j = 0)`] THEN
      ARITH_TAC];
    SIMP_TAC[NPRODUCT_MUL; FINITE_NUMSEG; NPRODUCT_FACT; MULT_SYM;
      DIVIDES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility in O_k by valuations, products and integers.                 *)
(* ------------------------------------------------------------------------- *)

let NF_DIVIDES_VALUATION = prove
 (`!k:A ring u w.
        number_field k /\
        u IN ring_carrier(ring_of_integers k) /\ ~(u = ring_0 k) /\
        w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k)
        ==> (ring_divides (ring_of_integers k) u w <=>
             !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> dedekind_valuation (ring_of_integers k,k) I P u <=
                     dedekind_valuation (ring_of_integers k,k) I P w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[ring_divides] THEN
  MP_TAC(ISPEC `k:A ring` (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
    RING_OF_INTEGERS)))))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN EQ_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT; RING_MUL_RZERO;
     NUMBER_FIELD_VALUATION_MUL; NF_VALUATION_INTEGRAL_POS];
    DISCH_TAC THEN EXISTS_TAC `ring_div k (w:A) u` THEN
    ASM_SMT_TAC[NUMBER_FIELD_VALUATION_INTEGRAL; RING_DIV; FIELD_DIV_EQ_0;
      NUMBER_FIELD_VALUATION_DIV; FIELD_DIV_LMUL; RING_OF_INTEGERS_ELEMENT]]);;

let NF_PRODUCT_FACTOR_DIVIDES = prove
 (`!k:A ring s (f:num->A) j.
        FINITE s /\ (!i. i IN s ==> f i IN ring_carrier(ring_of_integers k)) /\
        j IN s
        ==> ring_divides (ring_of_integers k) (f j) (ring_product k s f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t. (!i. i IN t ==> (f:num->A) i IN
                        ring_carrier(ring_of_integers k))
                    ==> ring_product k t f IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_PRODUCT; RING_OF_INTEGERS_SUBRING];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_product k (s DELETE j) (f:num->A)` THEN
    ASM_SMT_TAC[RING_OF_INTEGERS; RING_PRODUCT_DELETE;
      RING_OF_INTEGERS_ELEMENT]]);;

let NF_RING_DIVIDES_NUM = prove
 (`!k:A ring a b.
        number_field k /\ ~(a = 0) /\ ~(b = 0)
        ==> (ring_divides (ring_of_integers k) (ring_of_num k a)
                          (ring_of_num k b) <=>
             a divides b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k a:A`; `ring_of_num k b:A`]
    NF_DIVIDES_VALUATION) THEN
  ASM_SMT_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_IN_RING_OF_INTEGERS;
    NF_RING_OF_INT_EQ_0; NF_VALUATION_INT_DIVIDES; num_divides]);;

(* ------------------------------------------------------------------------- *)
(* Norms of divisors of integers in O_k.                                     *)
(* ------------------------------------------------------------------------- *)

let NF_NORM_DIVIDES_INT = prove
 (`!k:A ring x M.
        number_field k /\ ~(M = &0) /\
        ring_divides (ring_of_integers k) x (ring_of_int k M)
        ==> ?a. algebra_norm (subfield_generated k {},k) I x =
                ring_of_int k a /\
                abs a <=
                abs M pow
                extension_degree (subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_NORM_INTEGRAL_Q) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] NUMBER_FIELD_NORM_INTEGRAL_Q) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:int` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(M:int) pow n = a * d` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_NORM_MUL; NUMBER_FIELD_NORM_RATIONAL;
     RING_OF_INT_IN_SUBFIELD_GENERATED; RING_OF_INT_MUL; RING_OF_INT_POW;
     number_field; RING_OF_INT_EQ; INT_CONG_MOD_0; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_DIVIDES_LE; INT_ABS_POW; INT_POW_EQ_0; int_divides]);;

(* ------------------------------------------------------------------------- *)
(* Formulas with polynomial terms over a number field.                       *)
(* ------------------------------------------------------------------------- *)

let ptm_INDUCT,ptm_RECURSION = define_type
 "ptm = Pvar num | Pconst int | Padd ptm ptm | Psub ptm ptm | Pmul ptm ptm";;

let pfm_INDUCT,pfm_RECURSION = define_type
 "pfm = Peq ptm ptm | Pint ptm | Pnz ptm | Pdd ptm ptm
      | Pand pfm pfm | Por pfm pfm";;

let pev = define
 `(pev (k:A ring) (Pvar i) z = z i) /\
  (pev k (Pconst n) z = ring_of_int k n) /\
  (pev k (Padd s t) z = ring_add k (pev k s z) (pev k t z)) /\
  (pev k (Psub s t) z = ring_sub k (pev k s z) (pev k t z)) /\
  (pev k (Pmul s t) z = ring_mul k (pev k s z) (pev k t z))`;;

let psem = define
 `(psem (k:A ring) (Peq s t) z <=> pev k s z = pev k t z) /\
  (psem k (Pint t) z <=> pev k t z IN ring_carrier(ring_of_integers k)) /\
  (psem k (Pnz t) z <=> ~(pev k t z = ring_0 k)) /\
  (psem k (Pdd s t) z <=>
        ~(pev k s z = ring_0 k) /\ ~(pev k t z = ring_0 k) /\
        nf_dendiv k (pev k s z) (pev k t z)) /\
  (psem k (Pand p q) z <=> psem k p z /\ psem k q z) /\
  (psem k (Por p q) z <=> psem k p z \/ psem k q z)`;;

let ptvars = define
 `(ptvars (Pvar i) = {i}) /\
  (ptvars (Pconst n) = {}) /\
  (ptvars (Padd s t) = ptvars s UNION ptvars t) /\
  (ptvars (Psub s t) = ptvars s UNION ptvars t) /\
  (ptvars (Pmul s t) = ptvars s UNION ptvars t)`;;

let pvars = define
 `(pvars (Peq s t) = ptvars s UNION ptvars t) /\
  (pvars (Pint t) = ptvars t) /\
  (pvars (Pnz t) = ptvars t) /\
  (pvars (Pdd s t) = ptvars s UNION ptvars t) /\
  (pvars (Pand p q) = pvars p UNION pvars q) /\
  (pvars (Por p q) = pvars p UNION pvars q)`;;

(* ------------------------------------------------------------------------- *)
(* Field identities for clearing denominators.                               *)
(* ------------------------------------------------------------------------- *)

let PFORM_FIELD_DENDIV = prove
 (`!f a1 b1 a2 b2 c1 c2:A.
        field f /\
        a1 IN ring_carrier f /\ b1 IN ring_carrier f /\
        a2 IN ring_carrier f /\ b2 IN ring_carrier f /\
        c1 IN ring_carrier f /\ c2 IN ring_carrier f /\
        ~(b1 = ring_0 f) /\ ~(b2 = ring_0 f)
        ==> (ring_div f a1 b1 =
             ring_add f (ring_mul f c1 (ring_div f a2 b2)) c2 <=>
             ring_mul f a1 b2 =
             ring_add f (ring_mul f c1 (ring_mul f a2 b1))
                        (ring_mul f c2 (ring_mul f b1 b2)))`,
  FIELD_TAC);;

let PFORM_FIELD_MUL_DIV = prove
 (`!f b u:A.
        field f /\ b IN ring_carrier f /\ u IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_div f (ring_mul f b u) b = u`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Polynomial equations and projections.                                     *)
(* ------------------------------------------------------------------------- *)

let PFORM_POLYFUN_TAC =
  REPEAT(CONJ_TAC ORELSE
         MATCH_MP_TAC RING_POLYFUN_ADD ORELSE
         MATCH_MP_TAC RING_POLYFUN_SUB ORELSE
         MATCH_MP_TAC RING_POLYFUN_MUL) THEN
  REWRITE_TAC[RING_POLYFUN_VAR; RING_POLYFUN_OF_INT] THEN
  TRY(MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[RING_1]);;

let PFORM_DIOPHANTINE_EQ = prove
 (`!(r:A ring) (f:(V->A)->A) g.
        ring_polyfun r f /\ ring_polyfun r g
        ==> diophantine r {a | (!v. a v IN ring_carrier r) /\ f a = g a}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\x:V->A. ring_sub r ((f:(V->A)->A) x) ((g:(V->A)->A) x)`]
   DIOPHANTINE_POLYFUN) THEN
  ASM_SIMP_TAC[RING_POLYFUN_SUB] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RING_SUB_EQ_0; RING_POLYFUN_IN_CARRIER]);;

let PFORM_EQ_TAC = MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN PFORM_POLYFUN_TAC;;

let PFORM_JOIN_IN = prove
 (`!r (a:V->A) (b:W->A) P.
        (!w. b w IN ring_carrier r) /\
        dio_join a b IN {e | (!x. e x IN ring_carrier r) /\ P e} <=>
        (!v. a v IN ring_carrier r) /\ (!w. b w IN ring_carrier r) /\
        P (dio_join a b)`,
  REWRITE_TAC[IN_ELIM_THM; FORALL_SUM_THM; dio_join] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Nonzero elements and nonzero denominators.                                *)
(* ------------------------------------------------------------------------- *)

let PFORM_DIO_NONZERO = prove
 (`!k:A ring (f:((num+num)->A)->A).
        number_field k /\ ring_polyfun (ring_of_integers k) f
        ==> diophantine (ring_of_integers k)
             {ab | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                   ~(f ab = ring_0 k)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `\(ab:(num+num)->A) y z.
        ring_mul (ring_of_integers (k:A ring)) (f ab) y =
        ring_mul (ring_of_integers k)
         (ring_sub (ring_of_integers k)
           (ring_mul (ring_of_integers k)
             (ring_of_int (ring_of_integers k) (&2)) z)
           (ring_1(ring_of_integers k)))
         (ring_sub (ring_of_integers k)
           (ring_mul (ring_of_integers k)
             (ring_of_int (ring_of_integers k) (&3)) z)
           (ring_1(ring_of_integers k)))`]
   DIOPHANTINE_EXISTS_2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [PFORM_EQ_TAC THEN ASM_SIMP_TAC[RING_POLYFUN_COMPOSE; RING_POLYFUN_VAR];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[NF_NONZERO_EQ; RING_POLYFUN_IN_CARRIER]);;

let PFORM_NONZERO = prove
 (`!k:A ring v:num+num.
        number_field k
        ==> diophantine (ring_of_integers k)
             {ab | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                   ~(ab v = ring_0 k)}`,
  ASM_SMT_TAC[PFORM_DIO_NONZERO; RING_POLYFUN_VAR]);;

let PFORM_DENOMS = prove
 (`!k:A ring N.
        number_field k
        ==> diophantine (ring_of_integers k)
             {ab:(num+num)->A |
                (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                (!i. i <= N ==> ~(ab(INR i) = ring_0 k))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `\i (ab:(num+num)->A). ~(ab(INR i) = ring_0 k)`;
                 `{i:num | i <= N}`] DIOPHANTINE_FORALL_IN) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM; PFORM_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* Formulas define diophantine sets over O_k.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Field identities for fractions.                                           *)
(* ------------------------------------------------------------------------- *)

let PFORM_FIELD_ADD = prove
 (`!f a1 b1 a2 b2:A.
        field f /\
        a1 IN ring_carrier f /\ b1 IN ring_carrier f /\
        a2 IN ring_carrier f /\ b2 IN ring_carrier f /\
        ~(b1 = ring_0 f) /\ ~(b2 = ring_0 f)
        ==> ring_add f (ring_div f a1 b1) (ring_div f a2 b2) =
            ring_div f (ring_add f (ring_mul f a1 b2) (ring_mul f a2 b1))
                       (ring_mul f b1 b2)`,
  FIELD_TAC);;

let PFORM_FIELD_SUB = prove
 (`!f a1 b1 a2 b2:A.
        field f /\
        a1 IN ring_carrier f /\ b1 IN ring_carrier f /\
        a2 IN ring_carrier f /\ b2 IN ring_carrier f /\
        ~(b1 = ring_0 f) /\ ~(b2 = ring_0 f)
        ==> ring_sub f (ring_div f a1 b1) (ring_div f a2 b2) =
            ring_div f (ring_sub f (ring_mul f a1 b2) (ring_mul f a2 b1))
                       (ring_mul f b1 b2)`,
  FIELD_TAC);;

let PFORM_FIELD_MUL = prove
 (`!f a1 b1 a2 b2:A.
        field f /\
        a1 IN ring_carrier f /\ b1 IN ring_carrier f /\
        a2 IN ring_carrier f /\ b2 IN ring_carrier f /\
        ~(b1 = ring_0 f) /\ ~(b2 = ring_0 f)
        ==> ring_mul f (ring_div f a1 b1) (ring_div f a2 b2) =
            ring_div f (ring_mul f a1 a2) (ring_mul f b1 b2)`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Terms as fractions of polynomial functions over O_k.                      *)
(* ------------------------------------------------------------------------- *)

let PFORM_POLYFUN_IN_K = prove
 (`!k (f:(V->A)->A) x.
        ring_polyfun (ring_of_integers k) f /\
        (!v. x v IN ring_carrier(ring_of_integers k))
        ==> f x IN ring_carrier k`,
  MESON_TAC[RING_POLYFUN_IN_CARRIER; RING_OF_INTEGERS_ELEMENT]);;

let PFORM_TERM_FRACTION = prove
 (`!k:A ring t.
        number_field k
        ==> ?N D. ring_polyfun (ring_of_integers k)
                   (N:((num+num)->A)->A) /\
                  ring_polyfun (ring_of_integers k) D /\
                  !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                       (!i. i IN ptvars t ==> ~(ab(INR i) = ring_0 k))
                       ==> ~(D ab = ring_0 k) /\
                           pev k t (\i. ring_div k (ab(INL i)) (ab(INR i))) =
                           ring_div k (N ab) (D ab)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC ptm_INDUCT THEN
  REWRITE_TAC[ptvars; pev; FORALL_IN_UNION; IN_SING; NOT_IN_EMPTY;
              FORALL_UNWIND_THM2] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_POLYFUN_VAR];
    ASM_SMT_TAC[RING_POLYFUN_CONST; RING_1; RING_OF_INTEGERS; RING_DIV_1;
      RING_OF_INT; FIELD_NONTRIVIAL];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:ptm`; `t:ptm`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `N1:((num+num)->A)->A` (X_CHOOSE_THEN
     `D1:((num+num)->A)->A` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s")))))
   (X_CHOOSE_THEN `N2:((num+num)->A)->A` (X_CHOOSE_THEN
     `D2:((num+num)->A)->A` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t")))))) THENL
   [EXISTS_TAC
     `\ab:(num+num)->A. ring_add (ring_of_integers (k:A ring))
        (ring_mul (ring_of_integers k) (N1 ab) (D2 ab))
        (ring_mul (ring_of_integers k) (N2 ab) (D1 ab))`;
    EXISTS_TAC
     `\ab:(num+num)->A. ring_sub (ring_of_integers (k:A ring))
        (ring_mul (ring_of_integers k) (N1 ab) (D2 ab))
        (ring_mul (ring_of_integers k) (N2 ab) (D1 ab))`;
    EXISTS_TAC
     `\ab:(num+num)->A.
        ring_mul (ring_of_integers (k:A ring)) (N1 ab) (N2 ab)`] THEN
  EXISTS_TAC
   `\ab:(num+num)->A.
      ring_mul (ring_of_integers (k:A ring)) (D1 ab) (D2 ab)` THEN
  ASM_SIMP_TAC[RING_POLYFUN_ADD; RING_POLYFUN_SUB; RING_POLYFUN_MUL] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; FIELD_MUL_EQ_0; PFORM_FIELD_ADD;
    PFORM_FIELD_SUB; PFORM_FIELD_MUL; PFORM_POLYFUN_IN_K]);;

(* ------------------------------------------------------------------------- *)
(* Diophantine sets from polynomial functions.                               *)
(* ------------------------------------------------------------------------- *)

let PFORM_POLYFUN_INL = prove
 (`!(r:A ring) (f:(V->A)->A).
        ring_polyfun r f ==> ring_polyfun r (\e:(V+W)->A. f (\w. e(INL w)))`,
  ASM_SIMP_TAC[RING_POLYFUN_COMPOSE; RING_POLYFUN_VAR]);;

let PFORM_DIO_MULTIPLE = prove
 (`!k:A ring (f:((num+num)->A)->A) g.
        ring_polyfun (ring_of_integers k) f /\
        ring_polyfun (ring_of_integers k) g
        ==> diophantine (ring_of_integers k)
             {ab | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                   ?c. c IN ring_carrier(ring_of_integers k) /\
                       f ab = ring_mul (ring_of_integers k) c (g ab)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIOPHANTINE_EXISTS_1 THEN
  MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN
  ASM_SIMP_TAC[RING_POLYFUN_MUL; RING_POLYFUN_VAR; PFORM_POLYFUN_INL]);;

let PFORM_DIO_DENDIV = prove
 (`!k:A ring (f:((num+num)->A)->A) g h.
        ring_polyfun (ring_of_integers k) f /\
        ring_polyfun (ring_of_integers k) g /\
        ring_polyfun (ring_of_integers k) h
        ==> diophantine (ring_of_integers k)
             {ab | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                   ?c1 c2. c1 IN ring_carrier(ring_of_integers k) /\
                           c2 IN ring_carrier(ring_of_integers k) /\
                           f ab =
                           ring_add (ring_of_integers k)
                            (ring_mul (ring_of_integers k) c1 (g ab))
                            (ring_mul (ring_of_integers k) c2 (h ab))}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIOPHANTINE_EXISTS_2 THEN
  MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN
  ASM_SIMP_TAC[RING_POLYFUN_ADD; RING_POLYFUN_MUL; RING_POLYFUN_VAR;
    PFORM_POLYFUN_INL]);;

(* ------------------------------------------------------------------------- *)
(* The atomic formulas.                                                      *)
(* ------------------------------------------------------------------------- *)

let PFORM_PEQ = prove
 (`!k:A ring s t.
        number_field k
        ==> ?S. diophantine (ring_of_integers k) S /\
                !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                     (!i. i IN pvars(Peq s t) ==> ~(ab(INR i) = ring_0 k))
                     ==> (ab IN S <=>
                          psem k (Peq s t)
                           (\i. ring_div k (ab(INL i)) (ab(INR i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:ptm`] PFORM_TERM_FRACTION) THEN
  MP_TAC(SPEC_ALL PFORM_TERM_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N2:((num+num)->A)->A`; `D2:((num+num)->A)->A`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`N1:((num+num)->A)->A`; `D1:((num+num)->A)->A`] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `{ab:(num+num)->A |
       (!v. ab v IN ring_carrier(ring_of_integers k)) /\
       ring_mul (ring_of_integers k) (N1 ab) (D2 ab) =
       ring_mul (ring_of_integers k) (N2 ab) (D1 ab)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN ASM_SMT_TAC[RING_POLYFUN_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN
  REWRITE_TAC[pvars; FORALL_IN_UNION] THEN ASM_SMT_TAC[psem; RING_OF_INTEGERS;
    FIELD_DIV_EQ_DIV; PFORM_POLYFUN_IN_K]);;

let PFORM_PNZ = prove
 (`!k:A ring t.
        number_field k
        ==> ?S. diophantine (ring_of_integers k) S /\
                !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                     (!i. i IN pvars(Pnz t) ==> ~(ab(INR i) = ring_0 k))
                     ==> (ab IN S <=>
                          psem k (Pnz t)
                           (\i. ring_div k (ab(INL i)) (ab(INR i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL PFORM_TERM_FRACTION) THEN
  ASM_SMT_TAC[PFORM_DIO_NONZERO; pvars; psem;
    FIELD_DIV_EQ_0; PFORM_POLYFUN_IN_K]);;

let PFORM_PINT = prove
 (`!k:A ring t.
        number_field k
        ==> ?S. diophantine (ring_of_integers k) S /\
                !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                     (!i. i IN pvars(Pint t) ==> ~(ab(INR i) = ring_0 k))
                     ==> (ab IN S <=>
                          psem k (Pint t)
                           (\i. ring_div k (ab(INL i)) (ab(INR i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL PFORM_TERM_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N1:((num+num)->A)->A`; `D1:((num+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t"))) THEN
  EXISTS_TAC
   `{ab:(num+num)->A |
       (!x. ab x IN ring_carrier(ring_of_integers k)) /\
       ?c. c IN ring_carrier(ring_of_integers k) /\
           N1 ab = ring_mul (ring_of_integers k) c (D1 ab)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PFORM_DIO_MULTIPLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN REWRITE_TAC[pvars] THEN ASM_SMT_TAC[psem;
    RING_OF_INTEGERS; PFORM_POLYFUN_IN_K; FIELD_DIV_EQ_RMUL;
    RING_OF_INTEGERS_ELEMENT]);;

let PFORM_PDD = prove
 (`!k:A ring s t.
        number_field k
        ==> ?S. diophantine (ring_of_integers k) S /\
                !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                     (!i. i IN pvars(Pdd s t) ==> ~(ab(INR i) = ring_0 k))
                     ==> (ab IN S <=>
                          psem k (Pdd s t)
                           (\i. ring_div k (ab(INL i)) (ab(INR i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:ptm`] PFORM_TERM_FRACTION) THEN
  MP_TAC(SPEC_ALL PFORM_TERM_FRACTION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N2:((num+num)->A)->A`; `D2:((num+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t"))) THEN
  MAP_EVERY X_GEN_TAC [`N1:((num+num)->A)->A`; `D1:((num+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s"))) THEN
  EXISTS_TAC
   `{ab:(num+num)->A | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                       ~(N1 ab = ring_0 k)} INTER
    {ab:(num+num)->A | (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                       ~(N2 ab = ring_0 k)} INTER
    {ab:(num+num)->A |
       (!x. ab x IN ring_carrier(ring_of_integers k)) /\
       ?c1 c2. c1 IN ring_carrier(ring_of_integers k) /\
               c2 IN ring_carrier(ring_of_integers k) /\
               ring_mul (ring_of_integers k) (N1 ab) (D2 ab) =
               ring_add (ring_of_integers k)
                (ring_mul (ring_of_integers k) c1
                  (ring_mul (ring_of_integers k) (N2 ab) (D1 ab)))
                (ring_mul (ring_of_integers k) c2
                  (ring_mul (ring_of_integers k) (D1 ab) (D2 ab)))}` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC DIOPHANTINE_INTER THEN CONJ_TAC) THENL
     [MATCH_MP_TAC PFORM_DIO_NONZERO THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PFORM_DIO_NONZERO THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PFORM_DIO_DENDIV THEN ASM_SMT_TAC[RING_POLYFUN_MUL]];
    ALL_TAC] THEN
  X_GEN_TAC `ab:(num+num)->A` THEN
  REWRITE_TAC[pvars; FORALL_IN_UNION] THEN STRIP_TAC THEN
  REMOVE_THEN "s" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
  REMOVE_THEN "t" (MP_TAC o SPEC `ab:(num+num)->A`) THEN
  ASM_REWRITE_TAC[psem; IN_ELIM_THM; IN_INTER; RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[PFORM_POLYFUN_IN_K; FIELD_DIV_EQ_0; NF_DENDIV_ALT; RING_DIV;
    PFORM_FIELD_DENDIV; RING_OF_INTEGERS_ELEMENT]);;

(* ------------------------------------------------------------------------- *)
(* All formulas, and finiteness of the variable sets.                        *)
(* ------------------------------------------------------------------------- *)

let PFORM_FORMULA = prove
 (`!k:A ring p.
        number_field k
        ==> ?S. diophantine (ring_of_integers k) S /\
                !ab. (!x. ab x IN ring_carrier(ring_of_integers k)) /\
                     (!i. i IN pvars p ==> ~(ab(INR i) = ring_0 k))
                     ==> (ab IN S <=>
                          psem k p (\i. ring_div k (ab(INL i)) (ab(INR i))))`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC pfm_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC PFORM_PEQ THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN MATCH_MP_TAC PFORM_PINT THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN MATCH_MP_TAC PFORM_PNZ THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN MATCH_MP_TAC PFORM_PDD THEN ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:pfm`; `q:pfm`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `S1:((num+num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p")))
   (X_CHOOSE_THEN `S2:((num+num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q")))) THENL
   [EXISTS_TAC `S1 INTER S2:((num+num)->A)->bool` THEN
    ASM_SIMP_TAC[DIOPHANTINE_INTER];
    EXISTS_TAC `S1 UNION S2:((num+num)->A)->bool` THEN
    ASM_SIMP_TAC[DIOPHANTINE_UNION; INTEGRAL_DOMAIN_RING_OF_INTEGERS;
                 NUMBER_FIELD_IMP_FIELD]] THEN
  ASM_SMT_TAC[pvars; psem]);;

let PFORM_FINITE_PTVARS = prove
 (`!t. FINITE(ptvars t)`,
  MATCH_MP_TAC ptm_INDUCT THEN
  SIMP_TAC[ptvars; FINITE_UNION; FINITE_SING; FINITE_EMPTY]);;

let PFORM_FINITE_PVARS = prove
 (`!p. FINITE(pvars p)`,
  MATCH_MP_TAC pfm_INDUCT THEN
  SIMP_TAC[pvars; FINITE_UNION; PFORM_FINITE_PTVARS]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfdioph_iface;;
type_invention_error := ellport_nfdioph_tie;;
