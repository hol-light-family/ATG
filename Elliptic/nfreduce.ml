(* ========================================================================= *)
(* Reduction of E(k) modulo a nonzero prime P of the ring of integers O of   *)
(* a number field k.                                                         *)
(*                                                                           *)
(* nf_pint k P x: x is P-integral (v_P(x) >= 0); nf_pmult k P n x:           *)
(* v_P(x) >= n; nf_residue k P x: the residue of a P-integral x in the       *)
(* finite field O/P (nf_residue_field k P), computed from any                *)
(* representation x = a / b with a, b in O and b not in P                    *)
(* (NF_PINT_REPRESENTATION). The residue map is a ring homomorphism on the   *)
(* P-integral elements with kernel the elements of positive valuation, and   *)
(* v_P(p) is the ramification index for p the characteristic of O/P          *)
(* (NF_RESIDUE_CHAR). NF_PMULT_RULE decides P-adic levels of polynomials.    *)
(*                                                                           *)
(* For y^2 = x^3 + a x^2 + b x + c with P-integral a, b, c: the filtration   *)
(* E_nu (nf_ec_filt) of the points with t = x / y in P^nu and 1 / y in       *)
(* P^(3 nu) is closed under addition, with t(Q1 + Q2) = t(Q1) + t(Q2) mod    *)
(* P^(3 nu); E_1 is the set of points with non-P-integral x. With good       *)
(* reduction, the reduction nf_ec_reduce is a homomorphism                   *)
(* E(k) -> E~(O/P) with kernel E_1 (NF_EC_REDUCE_GROUP_HOMOMORPHISM,         *)
(* NF_EC_REDUCE_KERNEL). This is the number-field version of nagell.ml and   *)
(* ecreduce.ml.                                                              *)
(*                                                                           *)
(* For k = Q (NUMBER_FIELD_RATIONAL_FIELD, with O = Z) and P = pZ            *)
(* (rat_prime p; RAT_PRIME_FACTS) P-integrality is the p-integrality over Q  *)
(* of nagell.ml (RAT_PINT_NF).                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 134 of 148 theorems of this file are kept.    *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/kodaira.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfreduce_iface = !the_interface;;
let ellport_nfreduce_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* P-integral elements of k (the valuation ring at P), and the elements of   *)
(* P^n times it (valuation at least n).                                      *)

let nf_pint = new_definition
 `nf_pint (k:A ring) P x <=>
        x IN ring_carrier k /\
        (x = ring_0 k \/ &0 <=
         dedekind_valuation (ring_of_integers k,k) I P x)`;;

let nf_pmult = new_definition
 `nf_pmult (k:A ring) P n x <=>
        x IN ring_carrier k /\
        (x = ring_0 k \/ &n <=
         dedekind_valuation (ring_of_integers k,k) I P x)`;;

(* The residue field O/P, and the reduction of P-integral elements into it: *)
(* for any representation x = a / b with a, b in O and b not in P, the       *)
(* residue is a / b computed in O/P.                                         *)

let nf_residue_field = new_definition
 `nf_residue_field (k:A ring) P = quotient_ring (ring_of_integers k) P`;;

let nf_residue = new_definition
 `nf_residue (k:A ring) P x =
        @z. z IN ring_carrier(nf_residue_field k P) /\
            !a b. a IN ring_carrier(ring_of_integers k) /\
                  b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
                  ring_mul k b x = a
                  ==> ring_mul (nf_residue_field k P)
                        (ring_coset (ring_of_integers k) P b) z =
                      ring_coset (ring_of_integers k) P a`;;

(* The coordinate t = x / y, and the filtration E_nu: the points with        *)
(* t in P^nu and s = 1 / y in P^(3 nu) (with O in every E_nu).              *)

let nf_ec_tcoord = define
 `(nf_ec_tcoord (k:A ring) NONE = ring_0 k) /\
  (nf_ec_tcoord k (SOME(x:A,y:A)) = ring_div k x y)`;;

let nf_ec_filt = define
 `(nf_ec_filt (k:A ring) P nu NONE <=> T) /\
  (nf_ec_filt k P nu (SOME(x:A,y:A)) <=>
        ~(y = ring_0 k) /\ nf_pmult k P nu (ring_div k x y) /\
        nf_pmult k P (3 * nu) (ring_inv k y))`;;

(* Reduction of points: O and the points with non-P-integral coordinates go  *)
(* to O.                                                                     *)

let nf_ec_reduce = define
 `(nf_ec_reduce (k:A ring) P NONE = NONE) /\
  (nf_ec_reduce k P (SOME(x:A,y:A)) =
        if nf_pint k P x /\ nf_pint k P y
        then SOME(nf_residue k P x,nf_residue k P y) else NONE)`;;

(* The prime ideal pZ of the ring of integers of Q.                         *)

let rat_prime = new_definition
 `rat_prime p = ideal_generated (ring_of_integers rational_field) {&p}`;;

(* ------------------------------------------------------------------------- *)
(* P-integrality, P-adic levels and the residue map into O/P (from the       *)
(* valuations of ANT/nf_valuation.ml; the representation lemma via           *)
(* (d) = P^m J with J not inside P).                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The level algebra.                                                        *)
(* ------------------------------------------------------------------------- *)

let NF_PINT_INTEGER = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier(ring_of_integers k)
        ==> nf_pint k P x`,
  ASM_SMT_TAC[nf_pint; RING_OF_INTEGERS_SUBSET;
    NUMBER_FIELD_VALUATION_RING_OF_INTEGERS]);;

let NF_PMULT_0 = prove
 (`!k:A ring P x. nf_pmult k P 0 x <=> nf_pint k P x`,
  REWRITE_TAC[nf_pmult; nf_pint]);;

let NF_PMULT_ZERO = prove
 (`!k:A ring P n. nf_pmult k P n (ring_0 k)`,
  REWRITE_TAC[nf_pmult; RING_0]);;

let NF_PMULT_MONO = prove
 (`!k:A ring P m n x.
        m <= n /\ nf_pmult k P n x ==> nf_pmult k P m x`,
  ASM_SMT_TAC[nf_pmult]);;

let NF_PMULT_NEG = prove
 (`!k:A ring P n x.
        nf_pmult k P n x ==> nf_pmult k P n (ring_neg k x)`,
  ASM_SMT_TAC[nf_pmult; RING_NEG; RING_NEG_0; NUMBER_FIELD_VALUATION_NEG]);;

let NF_PMULT_ADD = prove
 (`!k:A ring P n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P n x /\ nf_pmult k P n y
        ==> nf_pmult k P n (ring_add k x y)`,
  ASM_SMT_TAC[nf_pmult; RING_ADD; RING_ADD_LZERO; RING_ADD_RZERO;
    NUMBER_FIELD_VALUATION_ADD]);;

let NF_PMULT_SUB = prove
 (`!k:A ring P n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P n x /\ nf_pmult k P n y
        ==> nf_pmult k P n (ring_sub k x y)`,
  ASM_SMT_TAC[ring_sub; NF_PMULT_ADD; NF_PMULT_NEG]);;

let NF_PMULT_MUL = prove
 (`!k:A ring P m n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P m x /\ nf_pmult k P n y
        ==> nf_pmult k P (m + n) (ring_mul k x y)`,
  ASM_SMT_TAC[nf_pmult; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL;
    NUMBER_FIELD_VALUATION_MUL]);;

let NF_PMULT_POW = prove
 (`!k:A ring P n x m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P n x
        ==> nf_pmult k P (m * n) (ring_pow k x m)`,
  REPEAT STRIP_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[ring_pow; nf_pmult; RING_1;
     NUMBER_FIELD_VALUATION_1; NUMBER_FIELD_IMP_FIELD];
    ASM_SMT_TAC[ring_pow; MULT_CLAUSES; NF_PMULT_MUL]]);;

let NF_PMULT_NUM = prove
 (`!k:A ring P m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_pmult k P 0 (ring_of_num k m)`,
  ASM_SMT_TAC[NF_PMULT_0; NF_PINT_INTEGER; RING_OF_NUM; RING_OF_INTEGERS]);;

(* Congruence to 1 modulo P^n is multiplicative.                             *)

let NF_PMULT_MUL_ONE = prove
 (`!(k:A ring) P n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        nf_pmult k P n (ring_sub k x (ring_1 k)) /\
        nf_pmult k P n (ring_sub k y (ring_1 k))
        ==> nf_pmult k P n (ring_sub k (ring_mul k x y) (ring_1 k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `nf_pmult (k:A ring) P 0 y` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `y:A = ring_add k (ring_sub k y (ring_1 k)) (ring_1 k)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE
       `!r y:A. y IN ring_carrier r
                ==> ring_add r (ring_sub r y (ring_1 r)) (ring_1 r) = y`];
      ASM_SMT_TAC[NF_PMULT_ADD; NF_PMULT_MONO; LE_0; NF_PMULT_NUM;
        RING_OF_NUM_1]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_RULE
   `ring_sub k (ring_mul k x y) (ring_1 k):A =
    ring_add k (ring_mul k (ring_sub k x (ring_1 k)) y)
               (ring_sub k y (ring_1 k))`] THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `n:num`; `0`;
                 `ring_sub k x (ring_1 k):A`; `y:A`] NF_PMULT_MUL) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES]);;

let NF_PMULT_VALUATION = prove
 (`!k:A ring P n x.
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> (nf_pmult k P n x <=> &n <=
             dedekind_valuation (ring_of_integers k,k) I P x)`,
  SIMP_TAC[nf_pmult]);;

let NF_PINT_UNIT = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ ~nf_pmult k P 1 x
        ==> ~(x = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P x = &0 /\
            nf_pint k P (ring_inv k x) /\ ~nf_pmult k P 1 (ring_inv k x)`,
  ASM_SMT_TAC[nf_pint; nf_pmult; NUMBER_FIELD_IMP_FIELD; RING_INV;
    FIELD_INV_EQ_0; NUMBER_FIELD_VALUATION_INV]);;

let NF_PMULT_UNIT_MUL = prove
 (`!k:A ring P n u x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\ x IN ring_carrier k
        ==> (nf_pmult k P n (ring_mul k u x) <=> nf_pmult k P n x)`,
  ASM_SMT_TAC[nf_pint; NUMBER_FIELD_IMP_FIELD; nf_pmult; RING_MUL;
    INTEGRAL_DOMAIN_MUL_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; NUMBER_FIELD_VALUATION_MUL]);;

let NF_PMULT_ONE_ADD = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P 1 x
        ==> nf_pint k P (ring_add k (ring_1 k) x) /\
            ~nf_pmult k P 1 (ring_add k (ring_1 k) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_SMT_TAC[nf_pint; nf_pmult; RING_ADD_RZERO; RING_1; FIELD_NONTRIVIAL;
     NUMBER_FIELD_VALUATION_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_add k (ring_1 k) x = ring_0 k:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `x:A = ring_neg k (ring_1 k)` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ring_add k (ring_1 k) x = ring_0 k:A` THEN
      UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
      REPEAT DISCH_TAC THEN RING_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[NUMBER_FIELD_VALUATION_NEG; RING_1; NUMBER_FIELD_VALUATION_1;
      nf_pmult];
    ALL_TAC] THEN
  ASM_SMT_TAC[NUMBER_FIELD_VALUATION_ADD_STRICT; RING_1; FIELD_NONTRIVIAL;
    NUMBER_FIELD_VALUATION_1; nf_pint; nf_pmult; RING_ADD]);;

(* ------------------------------------------------------------------------- *)
(* A uniformizer, and representations x = a / b with b outside P.            *)
(* ------------------------------------------------------------------------- *)

let NF_PINT_REPRESENTATION = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x
        ==> ?a b. a IN ring_carrier(ring_of_integers k) /\
                  b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
                  ring_mul k b x = a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_SMT_TAC[RING_0; RING_1; RING_OF_INTEGERS; RING_MUL_LID;
      PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul k d x = ring_0 k:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC `m = ideal_valuation (ring_of_integers k) P
                    (ideal_generated (ring_of_integers k) {d:A})` THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `ideal_generated (ring_of_integers k) {d:A}`]
    DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                  RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `SUC m` th) THEN
                       MP_TAC(SPEC `m:num` th)) THEN
  REWRITE_TAC[LE_REFL; ARITH_RULE `~(SUC m <= m)`] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k) {d:A}`;
                 `ideal_pow (ring_of_integers k) P m:A->bool`]
    DEDEKIND_IDEAL_SUBSET_IFF_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jd"))) THEN
  SUBGOAL_THEN `~((j:A->bool) SUBSET P)` MP_TAC THENL
   [ASM_SMT_TAC[IDEAL_POW_SUC; IDEAL_PROD_COMM; RING_IDEAL_IMP_SUBSET;
     RING_IDEAL_IDEAL_POW; IDEAL_PROD_MONO];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k d x IN ideal_pow (ring_of_integers k) P m:A->bool`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                   `ideal_generated (ring_of_integers k) {ring_mul k d x:A}`;
                   `m:num`]
      DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
      RING_OF_INTEGERS; IDEAL_GENERATED_MINIMAL_EQ; RING_IDEAL_IDEAL_POW;
      SET_RULE `(x:A) IN s ==> (s INTER {x} SUBSET t <=> x IN t)`] THEN
    ASM_SMT_TAC[NUMBER_FIELD_VALUATION; nf_pint];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k c (ring_mul k d x) IN
                ideal_generated (ring_of_integers k) {d:A}` MP_TAC THENL
   [ASM_SMT_TAC[IDEAL_PROD_COMM; RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW;
     RING_MUL_IN_IDEAL_PROD; RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`y:A`; `c:A`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `d:A`] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The residue field O/P and the cosets of elements of O.                    *)
(* ------------------------------------------------------------------------- *)

let NFV_INTEGERS = prove
 (`!k:A ring.
        ring_0 k IN ring_carrier(ring_of_integers k) /\
        ring_1 k IN ring_carrier(ring_of_integers k) /\
        (!n. ring_of_num k n IN ring_carrier(ring_of_integers k)) /\
        (!a. a IN ring_carrier(ring_of_integers k)
             ==> ring_neg k a IN ring_carrier(ring_of_integers k)) /\
        (!a b. a IN ring_carrier(ring_of_integers k) /\
               b IN ring_carrier(ring_of_integers k)
               ==> ring_add k a b IN ring_carrier(ring_of_integers k)) /\
        (!a b. a IN ring_carrier(ring_of_integers k) /\
               b IN ring_carrier(ring_of_integers k)
               ==> ring_sub k a b IN ring_carrier(ring_of_integers k)) /\
        (!a b. a IN ring_carrier(ring_of_integers k) /\
               b IN ring_carrier(ring_of_integers k)
               ==> ring_mul k a b IN ring_carrier(ring_of_integers k)) /\
        (!a. a IN ring_carrier(ring_of_integers k) ==> a IN ring_carrier k)`,
  ASM_SMT_TAC[RING_0; RING_1; RING_OF_NUM; RING_NEG; RING_ADD; RING_SUB;
    RING_MUL; RING_OF_INTEGERS; RING_OF_INTEGERS_SUBSET]);;

let NFV_PRIME = prove
 (`!k:A ring P.
        prime_ideal (ring_of_integers k) P
        ==> ring_0 k IN P /\ ~(ring_1 k IN P) /\
            (!a. a IN P ==> a IN ring_carrier(ring_of_integers k)) /\
            (!a b. a IN ring_carrier(ring_of_integers k) /\
                   b IN ring_carrier(ring_of_integers k)
                   ==> (ring_mul k a b IN P <=> a IN P \/ b IN P))`,
  ASM_SMT_TAC[PROPER_IDEAL;
    RING_OF_INTEGERS; IN_RING_IDEAL_0; RING_IDEAL_IMP_SUBSET; prime_ideal;
      IN_RING_IDEAL_RMUL; IN_RING_IDEAL_LMUL]);;

let NFV_PMULT_ONE_INTEGER = prove
 (`!k:A ring P a.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ a IN ring_carrier(ring_of_integers k)
        ==> (nf_pmult k P 1 a <=> a IN P)`,
  ASM_SMT_TAC[NFV_PRIME; NF_PMULT_ZERO; NF_PMULT_VALUATION; NFV_INTEGERS;
    NUMBER_FIELD_VALUATION_PRIME_IDEAL]);;

let NFV_COSET = prove
 (`!k:A ring P.
        prime_ideal (ring_of_integers k) P
        ==> (!a. a IN ring_carrier(ring_of_integers k)
                 ==> ring_coset (ring_of_integers k) P a IN
                     ring_carrier(nf_residue_field k P)) /\
            (!a. a IN ring_carrier(ring_of_integers k)
                 ==> (ring_coset (ring_of_integers k) P a =
                      ring_0(nf_residue_field k P) <=> a IN P)) /\
            ring_coset (ring_of_integers k) P (ring_0 k) =
            ring_0(nf_residue_field k P) /\
            ring_coset (ring_of_integers k) P (ring_1 k) =
            ring_1(nf_residue_field k P) /\
            (!n. ring_coset (ring_of_integers k) P (ring_of_num k n) =
                 ring_of_num (nf_residue_field k P) n) /\
            (!a. a IN ring_carrier(ring_of_integers k)
                 ==> ring_coset (ring_of_integers k) P (ring_neg k a) =
                     ring_neg (nf_residue_field k P)
                       (ring_coset (ring_of_integers k) P a)) /\
            (!a b. a IN ring_carrier(ring_of_integers k) /\
                   b IN ring_carrier(ring_of_integers k)
                   ==> ring_coset (ring_of_integers k) P (ring_add k a b) =
                       ring_add (nf_residue_field k P)
                         (ring_coset (ring_of_integers k) P a)
                         (ring_coset (ring_of_integers k) P b)) /\
            (!a b. a IN ring_carrier(ring_of_integers k) /\
                   b IN ring_carrier(ring_of_integers k)
                   ==> ring_coset (ring_of_integers k) P (ring_mul k a b) =
                       ring_mul (nf_residue_field k P)
                         (ring_coset (ring_of_integers k) P a)
                         (ring_coset (ring_of_integers k) P b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_SIMP_TAC[nf_residue_field; RING_OF_INTEGERS; SUBSET; FORALL_IN_IMAGE;
    QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

let NF_RESIDUE_FIELD = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> field(nf_residue_field k P) /\
            FINITE(ring_carrier(nf_residue_field k P))`,
  REWRITE_TAC[nf_residue_field; RING_OF_INTEGERS_RESIDUE_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The residue of a P-integral element.                                      *)
(* ------------------------------------------------------------------------- *)

let NFV_FIELD_DIV = prove
 (`!f:A ring a b a0 b0.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        a0 IN ring_carrier f /\ b0 IN ring_carrier f /\ ~(b0 = ring_0 f) /\
        ring_mul f b a0 = ring_mul f b0 a
        ==> ring_mul f b (ring_div f a0 b0) = a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`f:A ring`; `b0:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`f:A ring`; `b0:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f b0:A`,`v:A`) THEN REPEAT STRIP_TAC THEN
  RING_TAC);;

let NFV_REP_CROSS = prove
 (`!r:A ring b b0 x a a0.
        b IN ring_carrier r /\ b0 IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r b x = a /\ ring_mul r b0 x = a0
        ==> ring_mul r b a0 = ring_mul r b0 a`,
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  RING_TAC);;

let NFV_REP_ADD = prove
 (`!r:A ring b1 b2 x y a1 a2.
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r b1 x = a1 /\ ring_mul r b2 y = a2
        ==> ring_mul r (ring_mul r b1 b2) (ring_add r x y) =
            ring_add r (ring_mul r b2 a1) (ring_mul r b1 a2)`,
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  RING_TAC);;

let NFV_REP_NEG = prove
 (`!r:A ring b x a.
        b IN ring_carrier r /\ x IN ring_carrier r /\ ring_mul r b x = a
        ==> ring_mul r b (ring_neg r x) = ring_neg r a`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC);;

let NF_RESIDUE = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x
        ==> nf_residue k P x IN
            ring_carrier(nf_residue_field k P) /\
            !a b. a IN ring_carrier(ring_of_integers k) /\
                  b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
                  ring_mul k b x = a
                  ==> ring_mul (nf_residue_field k P)
                        (ring_coset (ring_of_integers k) P b)
                        (nf_residue k P x) =
                      ring_coset (ring_of_integers k) P a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_residue] THEN
  CONV_TAC SELECT_CONV THEN
  MP_TAC(SPEC_ALL NF_PINT_REPRESENTATION) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  EXISTS_TAC `ring_div (nf_residue_field k P)
               (ring_coset (ring_of_integers k) P a0)
               (ring_coset (ring_of_integers k) P b0):A->bool` THEN
  ASM_SIMP_TAC[RING_DIV] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NFV_FIELD_DIV THEN ASM_SMT_TAC[NFV_REP_CROSS; NFV_INTEGERS;
    nf_pint; NF_RESIDUE_FIELD]);;

let NFV_RESIDUE_UNIQUE = prove
 (`!k:A ring P x a b z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P x /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
        ring_mul k b x = a /\
        z IN ring_carrier(nf_residue_field k P) /\
        ring_mul (nf_residue_field k P)
          (ring_coset (ring_of_integers k) P b) z =
        ring_coset (ring_of_integers k) P a
        ==> nf_residue k P x = z`,
  ASM_SMT_TAC[NF_RESIDUE; INTEGRAL_DOMAIN_MUL_LCANCEL; NFV_COSET;
    NF_RESIDUE_FIELD; FIELD_IMP_INTEGRAL_DOMAIN]);;

let NFV_RESIDUE_REP = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P x
        ==> ?a b. a IN ring_carrier(ring_of_integers k) /\
                  b IN ring_carrier(ring_of_integers k) /\ ~(b IN P) /\
                  ring_mul k b x = a /\
                  ring_mul (nf_residue_field k P)
                    (ring_coset (ring_of_integers k) P b)
                    (nf_residue k P x) =
                  ring_coset (ring_of_integers k) P a`,
  ASM_SMT_TAC[NF_PINT_REPRESENTATION; NF_RESIDUE]);;

let NFV_PINT_CLOSED = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_pint k P (ring_0 k) /\ nf_pint k P (ring_1 k) /\
            (!n. nf_pint k P (ring_of_num k n)) /\
            (!x. nf_pint k P x ==> nf_pint k P (ring_neg k x)) /\
            (!x y. nf_pint k P x /\ nf_pint k P y
                   ==> nf_pint k P (ring_add k x y)) /\
            (!x y. nf_pint k P x /\ nf_pint k P y
                   ==> nf_pint k P (ring_sub k x y)) /\
            (!x y. nf_pint k P x /\ nf_pint k P y
                   ==> nf_pint k P (ring_mul k x y)) /\
            (!x n. nf_pint k P x ==> nf_pint k P (ring_pow k x n)) /\
            (!x. x IN ring_carrier(ring_of_integers k) ==> nf_pint k P x) /\
            (!x. nf_pint k P x ==> x IN ring_carrier k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GSYM NF_PMULT_0;
    NF_PMULT_ZERO; NF_PMULT_NUM; NF_PMULT_NEG; NF_PMULT_ADD; NF_PMULT_SUB] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`] NF_PMULT_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_1];
    ASM_SMT_TAC[NF_PMULT_MUL];
    ASM_SMT_TAC[NF_PMULT_POW];
    ASM_SIMP_TAC[NF_PMULT_0; NF_PINT_INTEGER];
    SIMP_TAC[nf_pmult]]);;

let NF_RESIDUE_INTEGER = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier(ring_of_integers k)
        ==> nf_residue k P x = ring_coset (ring_of_integers k) P x`,
  ASM_SMT_TAC[NFV_RESIDUE_UNIQUE; NFV_COSET; NFV_PRIME; NF_PINT_INTEGER;
    NFV_INTEGERS; RING_MUL_LID]);;

let NF_RESIDUE_SURJECTIVE = prove
 (`!k:A ring P z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        z IN ring_carrier(nf_residue_field k P)
        ==> ?x. x IN ring_carrier(ring_of_integers k) /\
                nf_residue k P x = z`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `z IN ring_carrier(nf_residue_field k (P:A->bool))` THEN
  ASM_SIMP_TAC[nf_residue_field; QUOTIENT_RING_CARRIER; PRIME_IMP_RING_IDEAL;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[NF_RESIDUE_INTEGER]);;

let NF_RESIDUE_0 = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_residue k P (ring_0 k) =
            ring_0(nf_residue_field k P)`,
  ASM_SMT_TAC[NFV_COSET; NF_RESIDUE_INTEGER; NFV_INTEGERS]);;

let NF_RESIDUE_1 = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_residue k P (ring_1 k) = ring_1(nf_residue_field k P)`,
  ASM_SMT_TAC[NFV_COSET; NF_RESIDUE_INTEGER; NFV_INTEGERS]);;

let NF_RESIDUE_NUM = prove
 (`!k:A ring P n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_residue k P (ring_of_num k n) =
            ring_of_num (nf_residue_field k P) n`,
  ASM_SMT_TAC[NFV_COSET; NF_RESIDUE_INTEGER; NFV_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The residue map is a ring homomorphism on the P-integral elements.        *)
(* ------------------------------------------------------------------------- *)

let NF_RESIDUE_NEG = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x
        ==> nf_residue k P (ring_neg k x) =
            ring_neg (nf_residue_field k P) (nf_residue k P x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFV_RESIDUE_REP) THEN
  ASM_SMT_TAC[NFV_RESIDUE_UNIQUE; NF_RESIDUE; NFV_PINT_CLOSED; NFV_COSET;
    NFV_INTEGERS; RING_NEG; NFV_REP_NEG]);;

let NF_RESIDUE_ADD = prove
 (`!k:A ring P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ nf_pint k P y
        ==> nf_residue k P (ring_add k x y) =
            ring_add (nf_residue_field k P)
              (nf_residue k P x) (nf_residue k P y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`] NFV_RESIDUE_REP) THEN
  MP_TAC(SPEC_ALL NFV_RESIDUE_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:A` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC NFV_RESIDUE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add k (ring_mul k b2 a1) (ring_mul k b1 a2):A`;
    `ring_mul k b1 b2:A`] THEN
  ASM_SMT_TAC[NF_RESIDUE; NFV_PINT_CLOSED; NFV_COSET; NFV_PRIME;
    NFV_INTEGERS; RING_ADD; NFV_REP_ADD]);;

let NF_RESIDUE_SUB = prove
 (`!k:A ring P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ nf_pint k P y
        ==> nf_residue k P (ring_sub k x y) =
            ring_sub (nf_residue_field k P)
              (nf_residue k P x) (nf_residue k P y)`,
  ASM_SMT_TAC[ring_sub; NFV_PINT_CLOSED; NF_RESIDUE_ADD; NF_RESIDUE_NEG]);;

let NF_RESIDUE_MUL = prove
 (`!k:A ring P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ nf_pint k P y
        ==> nf_residue k P (ring_mul k x y) =
            ring_mul (nf_residue_field k P)
              (nf_residue k P x) (nf_residue k P y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`] NFV_RESIDUE_REP) THEN
  MP_TAC(SPEC_ALL NFV_RESIDUE_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:A` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC NFV_RESIDUE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`ring_mul k a1 a2:A`; `ring_mul k b1 b2:A`] THEN
  ASM_SMT_TAC[NF_RESIDUE; NFV_PINT_CLOSED; NFV_COSET; NFV_PRIME;
    NFV_INTEGERS; RING_MUL; EC_FORD_MUL_LEMMA]);;

let NF_RESIDUE_POW = prove
 (`!k:A ring P x n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x
        ==> nf_residue k P (ring_pow k x n) =
            ring_pow (nf_residue_field k P) (nf_residue k P x) n`,
  REPEAT STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SMT_TAC[ring_pow; NF_RESIDUE_1; NFV_PINT_CLOSED;
    NF_RESIDUE_MUL]);;

let NF_RESIDUE_INV = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ ~nf_pmult k P 1 x
        ==> nf_residue k P (ring_inv k x) =
            ring_inv (nf_residue_field k P) (nf_residue k P x)`,
  ASM_SMT_TAC[NF_PINT_UNIT; RING_RINV_UNIQUE; NF_RESIDUE; NF_RESIDUE_MUL;
    nf_pint; FIELD_MUL_RINV; NUMBER_FIELD_IMP_FIELD; NF_RESIDUE_1]);;

let NF_RESIDUE_EQ_0 = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x
        ==> (nf_residue k P x = ring_0(nf_residue_field k P) <=>
             nf_pmult k P 1 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFV_RESIDUE_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL NF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_COSET) THEN
  TRANS_TAC EQ_TRANS
   `ring_coset (ring_of_integers k) P (a:A) =
    ring_0 (nf_residue_field k P)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
      NF_RESIDUE_FIELD];
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC_ALL NFV_PMULT_ONE_INTEGER) THEN
    ASM_SMT_TAC[NF_PMULT_UNIT_MUL; NF_PINT_INTEGER; NFV_PMULT_ONE_INTEGER;
      nf_pint]]);;

let NF_RESIDUE_EQ = prove
 (`!k:A ring P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ nf_pint k P y
        ==> (nf_residue k P x = nf_residue k P y <=>
             nf_pmult k P 1 (ring_sub k x y))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM NF_RESIDUE_EQ_0; NF_RESIDUE_SUB; NFV_PINT_CLOSED;
    RING_SUB_EQ_0; NF_RESIDUE]);;

let NF_RESIDUE_CHAR = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> prime(ring_char(nf_residue_field k P)) /\
            (!m. nf_pmult k P 1 (ring_of_num k m) <=>
                 ring_char(nf_residue_field k P) divides m) /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_num k (ring_char(nf_residue_field k P))) =
            &(ramification_index (integer_ring,ring_of_integers k)
                (ring_of_int k) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN;
    NF_RESIDUE_FIELD] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NFV_PINT_CLOSED; NF_RESIDUE_EQ_0; NF_RESIDUE_NUM;
     RING_OF_NUM_EQ_0];
    ASM_SMT_TAC[RING_OF_INTEGERS; RAMIFICATION_INDEX_INTEGER_RING;
      PRIME_IMP_RING_IDEAL; nf_residue_field;
      NUMBER_FIELD_VALUATION_RING_OF_INTEGERS; NFV_INTEGERS; RING_OF_NUM_EQ_0;
      number_field; DIVIDES_ZERO; PRIME_IMP_NZ; FINITE_INTEGRAL_DOMAIN_CHAR;
        FIELD_IMP_INTEGRAL_DOMAIN; NF_RESIDUE_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* NF_PMULT_RULE and NF_PMULT_TAC: P-adic levels of ring polynomials.        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* NF_PMULT_RULE nu hth ths tm proves |- nf_pmult k P (c * nu) tm for a ring *)
(* polynomial tm over k (ring_add, ring_sub, ring_neg, ring_mul, ring_pow    *)
(* with a numeral exponent, ring_of_num with a numeral, ring_0, ring_1; a    *)
(* summand ring_0 takes the level of the other summand),                     *)
(* given hth = |- number_field k /\ prime_ideal (ring_of_integers k) P /\    *)
(* ~(P = {ring_0 k}) and facts ths of the form |- nf_pmult k P n v (with     *)
(* n = nu, c * nu or 0, or any numeral when nu is a numeral) or              *)
(* |- nf_pint k P v for the atoms; the coefficient c is the best the facts   *)
(* give. NF_PMULT_TAC proves a goal nf_pmult k P n tm by lowering the level. *)
(* The analogue of RAT_PMULT_RULE of nagell.ml.                              *)
(* ------------------------------------------------------------------------- *)

let NF_PMULT_RULE =
  let lev th = rand(rator(concl th)) in
  let mul_tm = `( * ):num->num->num` and le_tm = `(<=):num->num->bool`
  and zero_tm = `0` and one_tm = `1` and pint_tm = `nf_pint k P (x:A)` in
  fun nu hth ths ->
    let hyps = CONJUNCTS hth in
    let k = rand(concl(el 0 hyps)) in
    let pp = lhand(rand(concl(el 2 hyps))) in
    let symb = is_var nu in
    let coeff t = dest_small_numeral(if symb then lhand t else t) in
    let mk_lvl c = if symb then mk_binop mul_tm (mk_small_numeral c) nu
                   else mk_small_numeral c in
    let canon th =
      if not symb then CONV_RULE(RATOR_CONV(RAND_CONV NUM_REDUCE_CONV)) th
      else
      let n = lev th in
      let c = if n = nu then 1
              else if is_numeral n && dest_small_numeral n = 0 then 0
              else if is_binop mul_tm n && rand n = nu
              then dest_small_numeral(lhand n)
              else failwith "NF_PMULT_RULE: bad level" in
      let n' = mk_lvl c in
      let eq = ARITH_RULE(mk_eq(n,n')) in
      CONV_RULE(RATOR_CONV(RAND_CONV(K eq))) th in
    let to_pmult th =
      if can (term_match [] pint_tm) (concl th)
      then EQ_MP (SYM(PART_MATCH rand NF_PMULT_0 (concl th))) th
      else th in
    let ths' = map (canon o to_pmult) ths in
    let reduce = CONV_RULE(RATOR_CONV(RAND_CONV
      (REWRITE_CONV[GSYM RIGHT_ADD_DISTRIB; MULT_ASSOC] THENC
       NUM_REDUCE_CONV))) in
    let mp th ants = MP th (end_itlist CONJ (hyps @ ants)) in
    let lower th c =
      let c0 = coeff(lev th) in
      if c0 = c then th else
      let n = mk_lvl c in
      let le = EQT_ELIM((REWRITE_CONV[LE_MULT_RCANCEL] THENC
                         NUM_REDUCE_CONV)
                        (mk_binop le_tm n (lev th))) in
      MP (ISPECL [k; pp; n; lev th; rand(concl th)] NF_PMULT_MONO)
         (CONJ le th) in
    let num_fact n = canon(MP (ISPECL [k; pp; n] NF_PMULT_NUM) hth) in
    let rec rule tm =
      try find (fun th -> rand(concl th) = tm) ths' with Failure _ ->
      match tm with
        Comb(Comb(Const("ring_of_num",_),_),n) when is_numeral n ->
          num_fact n
      | Comb(Const("ring_0",_),_) ->
          canon(ISPECL [k; pp; zero_tm] NF_PMULT_ZERO)
      | Comb(Const("ring_1",_),_) ->
          canon(CONV_RULE(RAND_CONV(REWRITE_CONV[RING_OF_NUM_1]))
                         (num_fact one_tm))
      | Comb(Comb(Comb(Const("ring_add",_),_),x),y) -> binop NF_PMULT_ADD x y
      | Comb(Comb(Comb(Const("ring_sub",_),_),x),y) -> binop NF_PMULT_SUB x y
      | Comb(Comb(Const("ring_neg",_),_),x) ->
          MATCH_MP NF_PMULT_NEG (rule x)
      | Comb(Comb(Comb(Const("ring_mul",_),_),x),y) ->
          let thx = rule x and thy = rule y in
          reduce(mp (ISPECL [k; pp; lev thx; lev thy; x; y] NF_PMULT_MUL)
                    [thx; thy])
      | Comb(Comb(Comb(Const("ring_pow",_),_),x),n) when is_numeral n ->
          let thx = rule x in
          reduce(mp (ISPECL [k; pp; lev thx; x; n] NF_PMULT_POW) [thx])
      | _ -> failwith ("NF_PMULT_RULE: no fact for "^string_of_term tm)
    and binop pth2 x y =
      let is0 t =
        match t with Comb(Const("ring_0",_),_) -> true | _ -> false in
      if is0 x && not(is0 y) then
        let thy = rule y in
        let thx = ISPECL [k; pp; lev thy] NF_PMULT_ZERO in
        mp (ISPECL [k; pp; lev thy; x; y] pth2) [thx; thy]
      else if is0 y && not(is0 x) then
        let thx = rule x in
        let thy = ISPECL [k; pp; lev thx] NF_PMULT_ZERO in
        mp (ISPECL [k; pp; lev thx; x; y] pth2) [thx; thy]
      else
      let thx = rule x and thy = rule y in
      let c = min (coeff(lev thx)) (coeff(lev thy)) in
      let thx' = lower thx c and thy' = lower thy c in
      mp (ISPECL [k; pp; lev thx'; x; y] pth2) [thx'; thy'] in
    fun tm -> rule tm;;

let NF_PMULT_TAC nu hth ths : tactic =
  fun (asl,w as gl) ->
    let tm = rand w in
    let th = NF_PMULT_RULE nu hth ths tm in
    let n0 = rand(rator(concl th)) in
    (MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC n0 THEN
     REWRITE_TAC[th] THEN
     REWRITE_TAC[LE_MULT_RCANCEL] THEN ARITH_TAC) gl;;

(* ------------------------------------------------------------------------- *)
(* The filtration E_nu at P: the (t,s) algebra of the chord and tangent      *)
(* constructions as ring identities, and the valuation steps of nagell.ml    *)
(* (the theorems EC_PFILT_..) with abstract ring arithmetic in k.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Tactics: NF_PMULT_RULE with the facts taken from the assumptions.         *)
(* ------------------------------------------------------------------------- *)

(* NFF_PMULT_ASM_TAC nu proves a goal nf_pmult k P n tm like NF_PMULT_TAC,   *)
(* with the setting (number_field k, prime_ideal ... P and ~(P = {ring_0     *)
(* k})) and the facts nf_pmult k P m v and nf_pint k P v about the atoms     *)
(* taken from the assumptions. Facts whose level is not 0, nu or c * nu      *)
(* (any closed numeral when nu is a numeral) are ignored, and stronger       *)
(* facts are tried first. The final comparison of levels may use             *)
(* assumptions m <= nu with m a numeral.                                     *)

let NFF_PMULT_ASM_TAC =
  let mul_tm = `( * ):num->num->num` and le_tm = `(<=):num->num->bool`
  and ne_tm = `~(P:A->bool = {ring_0 r})` in
  fun nu ((asl,w as gl):goal) ->
    let ths = map snd asl in
    let headc th = try fst(dest_const(fst(strip_comb(concl th))))
                   with Failure _ -> "" in
    let k = lhand(rator(rator w)) in
    let f1 = find (fun th -> headc th = "number_field" &&
                             rand(concl th) = k) ths
    and f2 = find (fun th -> headc th = "prime_ideal" &&
                             rand(lhand(concl th)) = k) ths
    and f3 = find (fun th -> can (term_match [] ne_tm) (concl th) &&
                             rand(lhand(rand(rand(concl th)))) = k) ths in
    let hth = end_itlist CONJ [f1;f2;f3] in
    let symb = is_var nu in
    let strength th =
      if headc th = "nf_pint" then Some 0 else
      if headc th <> "nf_pmult" then None else
      let n = rand(rator(concl th)) in
      if symb then
        if n = nu then Some 1
        else if is_numeral n && dest_small_numeral n = 0 then Some 0
        else if is_binop mul_tm n && rand n = nu && is_numeral(lhand n)
        then Some(dest_small_numeral(lhand n)) else None
      else if frees n = [] then
        (try Some(dest_small_numeral(rand(concl(NUM_REDUCE_CONV n))))
         with Failure _ ->
           try Some(dest_small_numeral n) with Failure _ -> None)
      else None in
    let facts = mapfilter (fun th ->
      match strength th with Some c -> (c,th) | None -> failwith "") ths in
    let facts = map snd (sort (fun (c1,_) (c2,_) -> c1 > c2) facts) in
    let th = NF_PMULT_RULE nu hth facts (rand w) in
    let n0 = rand(rator(concl th)) in
    let numle th =
      try let l,r = dest_binop le_tm (concl th) in is_numeral l && is_var r
      with Failure _ -> false in
    let arith_tac =
      (REWRITE_TAC[LE_MULT_RCANCEL] THEN ARITH_TAC) ORELSE
      (MAP_EVERY MP_TAC (filter numle ths) THEN ARITH_TAC) in
    (MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC n0 THEN
     REWRITE_TAC[th] THEN arith_tac) gl;;

let NFF_ACC_TAC = REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* Basic facts.                                                              *)
(* ------------------------------------------------------------------------- *)

let NFF_CURVE = prove
 (`!k a b c x y:A.
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) <=>
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_pow k y 2 =
        ring_add k (ring_pow k x 3)
         (ring_add k (ring_mul k a (ring_pow k x 2))
                     (ring_add k (ring_mul k b x) c))`,
  ASM_SMT_TAC[ec_curve; RING_MUL_LZERO; RING_MUL; RING_ADD_RZERO;
    RING_0; RING_POW]);;

let NFF_PINT_CARRIER = prove
 (`!k:A ring P x. nf_pint k P x ==> x IN ring_carrier k`,
  SIMP_TAC[nf_pint]);;

let NFF_PMULT_CARRIER = prove
 (`!k:A ring P n x. nf_pmult k P n x ==> x IN ring_carrier k`,
  SIMP_TAC[nf_pmult]);;

let NFF_ID_CANCEL = prove
 (`!f u x y:A.
        integral_domain f /\ u IN ring_carrier f /\ x IN ring_carrier f /\
        y IN ring_carrier f /\ ~(u = ring_0 f) /\
        ring_mul f u (ring_sub f x y) = ring_0 f
        ==> x = y`,
  ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0]);;

let NFF_FIELD_SOLVE = prove
 (`!f d x r:A.
        field f /\ d IN ring_carrier f /\ x IN ring_carrier f /\
        ~(d = ring_0 f) /\ ring_mul f d x = r
        ==> x = ring_mul f (ring_inv f d) r`,
  ASM_SMT_TAC[RING_MUL_ASSOC; FIELD_MUL_LINV; RING_INV; RING_MUL_LID]);;

let NFF_FIELD_SOLVE_R = prove
 (`!f d x r:A.
        field f /\ d IN ring_carrier f /\ x IN ring_carrier f /\
        ~(d = ring_0 f) /\ ring_mul f x d = r
        ==> x = ring_mul f (ring_inv f d) r`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_inv f d:A`,`e:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let NFF_UNIT = prove
 (`!k:A ring P e.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pmult k P 1 e
        ==> ~(ring_add k (ring_1 k) e = ring_0 k) /\
            nf_pint k P (ring_inv k (ring_add k (ring_1 k) e))`,
  ASM_SMT_TAC[NF_PMULT_ONE_ADD; NF_PINT_UNIT]);;

let NFF_PMULT_NOT_ONE = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ~nf_pmult k P 1 (ring_1 k)`,
  ASM_SMT_TAC[NF_PMULT_ONE_ADD; NF_PMULT_ZERO; RING_ADD_RZERO; RING_1]);;

(* NFF_UNIT_TAC: from the last assumption nf_pmult k P 1 e, the facts        *)
(* ~(1 + e = 0) and nf_pint k P (inv(1 + e)) (NFF_UNIT).                     *)

let NFF_UNIT_TAC : tactic =
  POP_ASSUM(fun th ->
    let c = concl th in
    let k = rand(rator(rator(rator c))) and p = rand(rator(rator c)) in
    ASSUME_TAC th THEN
    MP_TAC(ISPECL [k; p; rand c] NFF_UNIT) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC]);;

(* NFF_SOLVE_TAC v: with an assumption v * d = r or d * v = r (d nonzero,    *)
(* v in the carrier), replace v in the goal by inv(d) * r.                   *)

let NFF_SOLVE_TAC v : tactic =
  fun (asl,w as gl) ->
    let ok th =
      let c = concl th in
      is_eq c &&
      (match strip_comb(lhs c) with
         Const("ring_mul",_),[_;x;y] -> x = v || y = v
       | _ -> false) in
    let th = snd(find (fun (_,th) -> ok th) asl) in
    let k,x,y = match strip_comb(lhs(concl th)) with
                  _,[k;x;y] -> k,x,y | _ -> failwith "NFF_SOLVE_TAC" in
    let lemma,d = if x = v then NFF_FIELD_SOLVE_R,y else NFF_FIELD_SOLVE,x in
    (MP_TAC(ISPECL [k; d; v; rhs(concl th)] lemma) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC;
       DISCH_THEN SUBST1_TAC]) gl;;

(* For a goal with assumptions number_field k, nf_pint k P a (b, c) and      *)
(* points on the curve: field k, the carrier facts and the curve equations.  *)

let NFF_POINT_SETUP_TAC =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE]));;

(* ------------------------------------------------------------------------- *)
(* The algebra in (t,s) = (x / y,1 / y) coordinates, in any ring, with       *)
(* inverses as variables (y s = 1, x s = t, n be = 1).                       *)
(* ------------------------------------------------------------------------- *)

let NFF_TS_CURVE = prove
 (`!f a b c x y s t:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ring_pow f y 2 =
        ring_add f (ring_pow f x 3)
         (ring_add f (ring_mul f a (ring_pow f x 2))
                     (ring_add f (ring_mul f b x) c)) /\
        ring_mul f y s = ring_1 f /\ ring_mul f x s = t
        ==> s = ring_add f (ring_pow f t 3)
                 (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s))
                   (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s 2)))
                     (ring_mul f c (ring_pow f s 3))))`,
  RING_TAC);;

let NFF_TS_SAME = prove
 (`!f a b c t s1 s2:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        t IN ring_carrier f /\ s1 IN ring_carrier f /\ s2 IN ring_carrier f /\
        s1 = ring_add f (ring_pow f t 3)
              (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s1))
                (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s1 2)))
                  (ring_mul f c (ring_pow f s1 3)))) /\
        s2 = ring_add f (ring_pow f t 3)
              (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s2))
                (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s2 2)))
                  (ring_mul f c (ring_pow f s2 3))))
        ==> ring_mul f (ring_sub f s1 s2)
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t 2))
                   (ring_add f (ring_mul f b (ring_mul f t (ring_add f s1 s2)))
                     (ring_mul f c
                       (ring_add f (ring_pow f s1 2)
                         (ring_add f (ring_mul f s1 s2)
                                     (ring_pow f s2 2)))))))) =
            ring_0 f`,
  RING_TAC);;

let NFF_TS_CHORD_ALPHA = prove
 (`!f a b c al be t1 t2 s1 s2:A.
        integral_domain f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        t1 IN ring_carrier f /\ t2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\
        s1 = ring_add f (ring_pow f t1 3)
              (ring_add f (ring_mul f a (ring_mul f (ring_pow f t1 2) s1))
                (ring_add f (ring_mul f b (ring_mul f t1 (ring_pow f s1 2)))
                  (ring_mul f c (ring_pow f s1 3)))) /\
        s2 = ring_add f (ring_pow f t2 3)
              (ring_add f (ring_mul f a (ring_mul f (ring_pow f t2 2) s2))
                (ring_add f (ring_mul f b (ring_mul f t2 (ring_pow f s2 2)))
                  (ring_mul f c (ring_pow f s2 3)))) /\
        s1 = ring_add f (ring_mul f al t1) be /\
        s2 = ring_add f (ring_mul f al t2) be /\ ~(t1 = t2)
        ==> ring_mul f al
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t1 2))
                   (ring_add f
                     (ring_mul f b (ring_mul f t1 (ring_add f s1 s2)))
                     (ring_mul f c
                       (ring_add f (ring_pow f s1 2)
                         (ring_add f (ring_mul f s1 s2)
                                     (ring_pow f s2 2)))))))) =
            ring_add f (ring_pow f t1 2)
             (ring_add f (ring_mul f t1 t2)
               (ring_add f (ring_pow f t2 2)
                 (ring_add f (ring_mul f a (ring_mul f (ring_add f t1 t2) s2))
                             (ring_mul f b (ring_pow f s2 2)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NFF_ID_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_sub f t1 t2:A`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    UNDISCH_TAC `~(t1:A = t2)` THEN DISCH_THEN(K ALL_TAC) THEN
    RING_TAC]);;

let NFF_TS_LINE = prove
 (`!f l n x y s t be al:A.
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ be IN ring_carrier f /\
        y = ring_add f (ring_mul f l x) n /\
        ring_mul f y s = ring_1 f /\ ring_mul f x s = t /\
        ring_mul f n be = ring_1 f /\ ring_neg f (ring_mul f l be) = al
        ==> s = ring_add f (ring_mul f al t) be`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let NFF_TS_LINE0 = prove
 (`!f l n x1 y1 x2 y2 s1 t1 s2 t2:A.
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
        s2 IN ring_carrier f /\ t2 IN ring_carrier f /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\ n = ring_0 f /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f y2 s2 = ring_1 f /\ ring_mul f x2 s2 = t2
        ==> t1 = t2`,
  RING_TAC);;

let NFF_TS_T_EQ_LEMMA = prove
 (`!f l n x1 y1 x2 y2 s1 t1 s2 t2:A.
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
        s2 IN ring_carrier f /\ t2 IN ring_carrier f /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f y2 s2 = ring_1 f /\ ring_mul f x2 s2 = t2 /\ t1 = t2
        ==> ring_mul f n (ring_sub f x1 x2) = ring_0 f`,
  RING_TAC);;

let NFF_TS_T_NE = prove
 (`!f l n x1 y1 x2 y2 s1 t1 s2 t2:A.
        integral_domain f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
        s2 IN ring_carrier f /\ t2 IN ring_carrier f /\
        ~(n = ring_0 f) /\ ~(x1 = x2) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f y2 s2 = ring_1 f /\ ring_mul f x2 s2 = t2
        ==> ~(t1 = t2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL NFF_TS_T_EQ_LEMMA) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `n:A`; `ring_sub f x1 x2:A`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; RING_CARRIER_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_SUB_EQ_0]);;

let NFF_TS_TANGENT_ALPHA = prove
 (`!f a b c l n x1 y1 s1 t1 be al:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\ be IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2))
                     (ring_add f (ring_mul f b x1) c)) /\
        ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y1)
                     (ring_add f (ring_mul f (ring_0 f) x1) (ring_0 f))) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1)) b))
         (ring_mul f (ring_0 f) y1) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f n be = ring_1 f /\ ring_neg f (ring_mul f l be) = al
        ==> ring_mul f al
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t1 2))
                   (ring_add f
                     (ring_mul f (ring_of_num f 2)
                                 (ring_mul f b (ring_mul f t1 s1)))
                     (ring_mul f (ring_of_num f 3)
                                 (ring_mul f c (ring_pow f s1 2))))))) =
            ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f t1 2))
             (ring_add f
               (ring_mul f (ring_of_num f 2) (ring_mul f a (ring_mul f t1 s1)))
               (ring_mul f b (ring_pow f s1 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(rand(concl th))))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let NFF_TS_TANGENT_ZERO = prove
 (`!f a b c l n x1 y1 s1 t1:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2))
                     (ring_add f (ring_mul f b x1) c)) /\
        ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y1)
                     (ring_add f (ring_mul f (ring_0 f) x1) (ring_0 f))) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1)) b))
         (ring_mul f (ring_0 f) y1) /\
        y1 = ring_add f (ring_mul f l x1) n /\ n = ring_0 f /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1
        ==> ring_add f (ring_1 f)
             (ring_neg f
               (ring_add f (ring_mul f a (ring_pow f t1 2))
                 (ring_add f
                   (ring_mul f (ring_of_num f 2)
                               (ring_mul f b (ring_mul f t1 s1)))
                   (ring_mul f (ring_of_num f 3)
                               (ring_mul f c (ring_pow f s1 2)))))) =
            ring_0 f`,
  RING_TAC);;

let NFF_TS_S_IDENTITY = prove
 (`!f a b c t s:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        t IN ring_carrier f /\ s IN ring_carrier f /\
        s = ring_add f (ring_pow f t 3)
             (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s))
               (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s 2)))
                 (ring_mul f c (ring_pow f s 3))))
        ==> ring_mul f
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t 2))
                   (ring_add f (ring_mul f b (ring_mul f t s))
                               (ring_mul f c (ring_pow f s 2))))))
             s =
            ring_pow f t 3`,
  RING_TAC);;

let NFF_POINT_IDENTITY = prove
 (`!f a b c x y u:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\ u IN ring_carrier f /\
        ring_pow f y 2 =
        ring_add f (ring_pow f x 3)
         (ring_add f (ring_mul f a (ring_pow f x 2))
                     (ring_add f (ring_mul f b x) c)) /\
        ring_mul f x u = ring_1 f
        ==> ring_mul f (ring_pow f y 2) (ring_pow f u 3) =
            ring_add f (ring_1 f)
             (ring_add f (ring_mul f a u)
               (ring_add f (ring_mul f b (ring_pow f u 2))
                           (ring_mul f c (ring_pow f u 3))))`,
  RING_TAC);;

let NFF_TS_CHORD_SOLVED_LEMMA = prove
 (`!f a b c l n x1 y1 x2 y2 x3:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2))
                     (ring_add f (ring_mul f b x1) c)) /\
        ring_pow f y2 2 =
        ring_add f (ring_pow f x2 3)
         (ring_add f (ring_mul f a (ring_pow f x2 2))
                     (ring_add f (ring_mul f b x2) c)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                        (ring_add f a (ring_add f x1 x2))
        ==> ring_mul f (ring_sub f x1 x2)
             (ring_sub f b
               (ring_add f
                 (ring_add f (ring_mul f x1 x2)
                   (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f l n)))) =
            ring_0 f`,
  RING_TAC);;

let NFF_TS_CHORD_SOLVED_B = prove
 (`!f a b c l n x1 y1 x2 y2 x3:A.
        integral_domain f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2))
                     (ring_add f (ring_mul f b x1) c)) /\
        ring_pow f y2 2 =
        ring_add f (ring_pow f x2 3)
         (ring_add f (ring_mul f a (ring_pow f x2 2))
                     (ring_add f (ring_mul f b x2) c)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\ ~(x1 = x2) /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                        (ring_add f a (ring_add f x1 x2))
        ==> b = ring_add f
                 (ring_add f (ring_mul f x1 x2)
                   (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f l n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NFF_ID_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_sub f x1 x2:A`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    ASM_SMT_TAC[NFF_TS_CHORD_SOLVED_LEMMA]]);;

let NFF_TS_SOLVED_A = prove
 (`!f a l x1 x2 x3:A.
        a IN ring_carrier f /\ l IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                        (ring_add f a (ring_add f x1 x2))
        ==> a = ring_sub f (ring_pow f l 2)
                           (ring_add f x1 (ring_add f x2 x3))`,
  RING_TAC);;

let NFF_TS_SOLVED_C = prove
 (`!f a b c l n x1 y1 x2 x3:A.
        c IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_pow f y1 2 =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a (ring_pow f x1 2))
                     (ring_add f (ring_mul f b x1) c)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        a = ring_sub f (ring_pow f l 2) (ring_add f x1 (ring_add f x2 x3)) /\
        b = ring_add f
             (ring_add f (ring_mul f x1 x2)
               (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
             (ring_mul f (ring_of_num f 2) (ring_mul f l n))
        ==> c = ring_sub f (ring_pow f n 2)
                           (ring_mul f x1 (ring_mul f x2 x3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let NFF_TS_SOLVED_B_TANGENT = prove
 (`!f a b l n x1 y1 x3:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y1)
                     (ring_add f (ring_mul f (ring_0 f) x1) (ring_0 f))) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1)) b))
         (ring_mul f (ring_0 f) y1) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                        (ring_add f a (ring_add f x1 x1))
        ==> b = ring_add f
                 (ring_add f (ring_mul f x1 x1)
                   (ring_add f (ring_mul f x1 x3) (ring_mul f x1 x3)))
                 (ring_mul f (ring_of_num f 2) (ring_mul f l n))`,
  RING_TAC);;

let NFF_TS_THIRD = prove
 (`!f a b c l n x1 y1 x2 y2 x3 y3 s1 t1 s2 t2 al be:A.
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\ be IN ring_carrier f /\
        a = ring_sub f (ring_pow f l 2) (ring_add f x1 (ring_add f x2 x3)) /\
        b = ring_add f
             (ring_add f (ring_mul f x1 x2)
               (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
             (ring_mul f (ring_of_num f 2) (ring_mul f l n)) /\
        c = ring_sub f (ring_pow f n 2) (ring_mul f x1 (ring_mul f x2 x3)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        y3 = ring_neg f (ring_add f (ring_mul f l x3) n) /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f y2 s2 = ring_1 f /\ ring_mul f x2 s2 = t2 /\
        ring_mul f n be = ring_1 f /\ ring_neg f (ring_mul f l be) = al
        ==> ring_add f (ring_1 f)
             (ring_add f (ring_mul f a al)
               (ring_add f (ring_mul f b (ring_pow f al 2))
                           (ring_mul f c (ring_pow f al 3)))) =
            ring_neg f (ring_mul f (ring_pow f be 3)
                                   (ring_mul f y1 (ring_mul f y2 y3))) /\
            !s3 t3. s3 IN ring_carrier f /\
                    ring_mul f y3 s3 = ring_1 f /\ ring_mul f x3 s3 = t3
                    ==> ring_mul f
                         (ring_add f (ring_1 f)
                           (ring_add f (ring_mul f a al)
                             (ring_add f (ring_mul f b (ring_pow f al 2))
                                         (ring_mul f c (ring_pow f al 3)))))
                         (ring_sub f (ring_sub f t3 t1) t2) =
                        ring_mul f be
                         (ring_add f a
                           (ring_add f
                             (ring_mul f (ring_of_num f 2) (ring_mul f b al))
                             (ring_mul f (ring_of_num f 3)
                                         (ring_mul f c (ring_pow f al 2))))) /\
                        s3 = ring_sub f (ring_mul f al t3) be`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rhs o concl))) THEN
  CONJ_TAC THENL [RING_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
  CONJ_TAC THEN RING_TAC);;

let NFF_LINE_EQ = prove
 (`!f l n x y:A.
        l IN ring_carrier f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_sub f y (ring_mul f l x) = n
        ==> y = ring_add f (ring_mul f l x) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  RING_TAC);;

let NFF_LINE_EQ2 = prove
 (`!f l n x1 y1 x2 y2:A.
        l IN ring_carrier f /\ x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1 /\
        ring_sub f y1 (ring_mul f l x1) = n
        ==> y2 = ring_add f (ring_mul f l x2) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let NFF_BE_EQ = prove
 (`!f s al t be:A.
        al IN ring_carrier f /\ t IN ring_carrier f /\ be IN ring_carrier f /\
        s = ring_add f (ring_mul f al t) be
        ==> be = ring_sub f s (ring_mul f al t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  RING_TAC);;

let NFF_Y3_EQ = prove
 (`!f l x3 n y3:A.
        l IN ring_carrier f /\ x3 IN ring_carrier f /\ n IN ring_carrier f /\
        y3 = ring_sub f
              (ring_neg f (ring_add f (ring_mul f (ring_add f l (ring_0 f)) x3)
                                      n))
              (ring_0 f)
        ==> y3 = ring_neg f (ring_add f (ring_mul f l x3) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  RING_TAC);;

let NFF_D_ZERO = prove
 (`!f d be y1 y2 y3:A.
        be IN ring_carrier f /\ y1 IN ring_carrier f /\ y2 IN ring_carrier f /\
        d = ring_neg f (ring_mul f (ring_pow f be 3)
                                   (ring_mul f y1 (ring_mul f y2 y3)))
        ==> y3 = ring_0 f ==> d = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN RING_TAC);;

let NFF_TCOORD_NEG_SUM = prove
 (`!f x1 y1 x2 y2:A.
        field f /\ x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ x1 = x2 /\
        ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f (ring_0 f) x2)
                                                (ring_0 f))) = ring_0 f
        ==> ring_sub f (ring_sub f (ring_0 f) (ring_div f x1 y1))
                       (ring_div f x2 y2) = ring_0 f`,
  FIELD_TAC);;

let NFF_NEG_LEMMA = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> ring_neg f (ring_add f y (ring_add f (ring_mul f (ring_0 f) x)
                                                (ring_0 f))) =
            ring_neg f y /\
            ring_div f x (ring_neg f y) = ring_neg f (ring_div f x y) /\
            ring_inv f (ring_neg f y) = ring_neg f (ring_inv f y)`,
  FIELD_TAC);;

let NFF_UNIQUE_LEMMA = prove
 (`!f x1 y1 x2 y2 s1 s2 t:A.
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\ t IN ring_carrier f /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f y2 s2 = ring_1 f /\
        ring_mul f x1 s1 = t /\ ring_mul f x2 s2 = t /\ s1 = s2
        ==> x1 = x2 /\ y1 = y2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let NFF_MUL_LEMMA = prove
 (`!r t3 t tr:A n.
        t3 IN ring_carrier r /\ t IN ring_carrier r /\ tr IN ring_carrier r
        ==> ring_sub r t3 (ring_mul r (ring_of_num r (SUC n)) t) =
            ring_add r (ring_sub r (ring_sub r t3 t) tr)
                       (ring_sub r tr (ring_mul r (ring_of_num r n) t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_of_num] THEN
  MP_TAC(SPEC_ALL RING_OF_NUM) THEN
  SPEC_TAC(`ring_of_num r n:A`,`m:A`) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let NFF_TCOORD_CARRIER = prove
 (`!k a b c Q:(A#A)option.
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q
        ==> nf_ec_tcoord k Q IN ring_carrier k`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; nf_ec_tcoord; RING_0;
    NFF_CURVE; RING_DIV]);;

(* A point of the filtration level mu has its coordinate t = x / y in P^mu.  *)

let SVA_FILT_TCOORD = prove
 (`!k:A ring P mu Q.
        nf_ec_filt k P mu Q ==> nf_pmult k P mu (nf_ec_tcoord k Q)`,
  SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; nf_ec_filt; nf_ec_tcoord;
    NF_PMULT_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Points with non-P-integral coordinates, and negation.                     *)
(* ------------------------------------------------------------------------- *)

let NFF_PINT_SQUARE = prove
 (`!k:A ring P y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        y IN ring_carrier k /\ nf_pint k P (ring_pow k y 2)
        ==> nf_pint k P y`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; nf_pint; INTEGRAL_DOMAIN_POW_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; NUMBER_FIELD_VALUATION_POW]);;

let NFF_POINT_INT = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\ nf_pint k P x
        ==> nf_pint k P y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFF_POINT_SETUP_TAC THEN
  MATCH_MP_TAC NFF_PINT_SQUARE THEN ASM_REWRITE_TAC[GSYM NF_PMULT_0] THEN
  NFF_PMULT_ASM_TAC `0`);;

let NFF_FILT_NONINT = prove
 (`!k:A ring P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_ec_filt k P 1 (SOME(x,y))
        ==> ~nf_pint k P y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_ec_filt] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER) THEN
  SUBGOAL_THEN `nf_pmult k P 3 (ring_mul k y (ring_inv k (y:A)))` MP_TAC THENL
   [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_RINV] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL NFF_PMULT_NOT_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `3` THEN
  ASM_REWRITE_TAC[ARITH]);;

let NFF_POINT_UNIT = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\ ~nf_pint k P x
        ==> ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P x < &0 /\
            &2 * dedekind_valuation (ring_of_integers k,k) I P y =
            &3 * dedekind_valuation (ring_of_integers k,k) I P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFF_POINT_SETUP_TAC THEN
  SUBGOAL_THEN `~(x:A = ring_0 k) /\
                dedekind_valuation (ring_of_integers k,k) I P x < &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[nf_pint];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (ring_inv k (x:A))` ASSUME_TAC THENL
   [ASM_SMT_TAC[nf_pmult; RING_INV; NUMBER_FIELD_VALUATION_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
   `ring_add k (ring_mul k a (ring_inv k x))
     (ring_add k (ring_mul k b (ring_pow k (ring_inv k x) 2))
                 (ring_mul k c (ring_pow k (ring_inv k (x:A)) 3)))`]
   NF_PMULT_ONE_ADD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    NFF_PMULT_ASM_TAC `1`;
    STRIP_TAC] THEN
  ASM_SMT_TAC[NF_PINT_UNIT; NFF_POINT_IDENTITY; RING_MUL_LZERO; RING_POW;
    NUMBER_FIELD_VALUATION_MUL;
    NUMBER_FIELD_VALUATION_POW; INTEGRAL_DOMAIN_POW_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV;
      NUMBER_FIELD_VALUATION_INV]);;

let NFF_POINT_NONINT = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\ ~nf_pint k P x
        ==> ~nf_pint k P y /\ nf_ec_filt k P 1 (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFF_POINT_UNIT) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  NFF_POINT_SETUP_TAC THEN
  SUBGOAL_THEN
   `ring_div k x y IN ring_carrier k /\ ~(ring_div k x y = ring_0 k) /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_div k x y) =
    dedekind_valuation (ring_of_integers k,k) I P x -
    dedekind_valuation (ring_of_integers k,k) I P y /\
    ring_inv k y IN ring_carrier k /\ ~(ring_inv k y = ring_0 k) /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_inv k y) =
    --(dedekind_valuation (ring_of_integers k,k) I P (y:A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_INV; FIELD_DIV_EQ_0; FIELD_INV_EQ_0;
                 NUMBER_FIELD_VALUATION_DIV; NUMBER_FIELD_VALUATION_INV];
    ALL_TAC] THEN
  ASM_SMT_TAC[nf_pint; nf_ec_filt; nf_pmult]);;

let NF_EC_FILT_POINT = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y))
        ==> (nf_pint k P x <=> nf_pint k P y) /\
            (nf_ec_filt k P 1 (SOME(x,y)) <=> ~nf_pint k P x)`,
  ASM_SMT_TAC[NFF_POINT_INT; NFF_POINT_NONINT; NFF_FILT_NONINT]);;

let NF_EC_FILT_NEG = prove
 (`!k:A ring P nu a b c Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P nu Q
        ==> nf_ec_filt k P nu (ec_neg(k,ring_0 k,a,ring_0 k,b,c) Q) /\
            nf_ec_tcoord k (ec_neg(k,ring_0 k,a,ring_0 k,b,c) Q) =
            ring_neg k (nf_ec_tcoord k Q)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; nf_ec_tcoord;
              nf_ec_filt; RING_NEG_0] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  NFF_POINT_SETUP_TAC THEN
  ASM_SMT_TAC[NFF_NEG_LEMMA; RING_NEG_EQ_0; NF_PMULT_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The level of a point: s = t^3 / (1 - a t^2 - b t s - c s^2).              *)
(* ------------------------------------------------------------------------- *)

let NFF_S_UNIT = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P 1 (SOME(x,y))
        ==> ?d. d IN ring_carrier k /\ ~(d = ring_0 k) /\
                nf_pint k P (ring_inv k d) /\
                ring_mul k d (ring_inv k y) = ring_pow k (ring_div k x y) 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFF_POINT_SETUP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt]) THEN
  SUBGOAL_THEN
   `ring_inv k y IN ring_carrier k /\ ring_div k x y IN ring_carrier k /\
    ring_mul k y (ring_inv k y) = ring_1 k /\
    ring_mul k x (ring_inv k y) = ring_div k x (y:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_DIV; FIELD_MUL_RINV; ring_div];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`;
    `ring_inv k y:A`; `ring_div k x y:A`] NFF_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `ring_div k x y:A`;
    `ring_inv k y:A`] NFF_TS_S_IDENTITY) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_neg k
       (ring_add k (ring_mul k a (ring_pow k (ring_div k x y) 2))
         (ring_add k (ring_mul k b (ring_mul k (ring_div k x y)
                                               (ring_inv k y)))
                     (ring_mul k c (ring_pow k (ring_inv k (y:A)) 2)))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
               rhs(concl th) = `ring_pow k (ring_div k x y) 3:A`) asl) in
    EXISTS_TAC (lhand(lhs(concl th)))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC);;

let NFF_S_FROM_T = prove
 (`!k:A ring P m a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P 1 (SOME(x,y)) /\ nf_pmult k P m (ring_div k x y)
        ==> nf_pmult k P (3 * m) (ring_inv k y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFF_S_UNIT) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  NFF_POINT_SETUP_TAC THEN
  NFF_SOLVE_TAC `ring_inv k y:A` THEN NFF_PMULT_ASM_TAC `m:num`);;

let NF_EC_FILT_LEVEL = prove
 (`!k:A ring P nu a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P 1 (SOME(x,y)) /\ nf_pmult k P nu (ring_div k x y)
        ==> nf_ec_filt k P nu (SOME(x,y))`,
  ASM_SMT_TAC[NFF_S_FROM_T; nf_ec_filt]);;

let NF_EC_FILT_MAXLEVEL = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P 1 (SOME(x,y))
        ==> ~(ring_div k x y = ring_0 k) /\
            ?nu. 1 <= nu /\ nf_ec_filt k P nu (SOME(x,y)) /\
                 ~nf_pmult k P (nu + 1) (ring_div k x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt])
    THEN
  SUBGOAL_THEN `~(ring_div k x y = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_ZERO; INTEGRAL_DOMAIN_MUL_EQ_0;
     FIELD_IMP_INTEGRAL_DOMAIN; RING_INV; FIELD_INV_EQ_0; NFF_S_UNIT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `nf_pmult k P 1 (ring_div k x (y:A))` THEN
  ASM_SIMP_TAC[nf_pmult; RING_DIV] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?n. dedekind_valuation (ring_of_integers k,k) I P
                (ring_div k x (y:A)) = &n`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_OF_NUM_EXISTS];
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN
  ASM_SMT_TAC[NF_EC_FILT_LEVEL; nf_pmult; RING_DIV]);;

(* ------------------------------------------------------------------------- *)
(* Addition: the third intersection of the line s = al t + be.               *)
(* ------------------------------------------------------------------------- *)

let NFF_CORE = prove
 (`!k:A ring P nu a b c t1 t2 al be x3 y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pmult k P nu t1 /\ nf_pmult k P nu t2 /\
        nf_pmult k P (3 * nu) be /\ nf_pmult k P (2 * nu) al /\
        x3 IN ring_carrier k /\ y3 IN ring_carrier k /\
        (y3 = ring_0 k
         ==> ring_add k (ring_1 k)
              (ring_add k (ring_mul k a al)
                (ring_add k (ring_mul k b (ring_pow k al 2))
                            (ring_mul k c (ring_pow k al 3)))) = ring_0 k) /\
        (~(y3 = ring_0 k)
         ==> ring_mul k
              (ring_add k (ring_1 k)
                (ring_add k (ring_mul k a al)
                  (ring_add k (ring_mul k b (ring_pow k al 2))
                              (ring_mul k c (ring_pow k al 3)))))
              (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2) =
             ring_mul k be
              (ring_add k a
                (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k b al))
                  (ring_mul k (ring_of_num k 3)
                              (ring_mul k c (ring_pow k al 2))))) /\
             ring_inv k y3 = ring_sub k (ring_mul k al (ring_div k x3 y3)) be)
        ==> nf_ec_filt k P nu (SOME(x3,y3)) /\
            nf_pmult k P (3 * nu)
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`t1:A`; `t2:A`; `al:A`; `be:A`] THEN
  SUBGOAL_THEN
   `nf_pmult k P (2 * nu)
     (ring_add k (ring_mul k a al)
       (ring_add k (ring_mul k b (ring_pow k al 2))
                   (ring_mul k c (ring_pow k (al:A) 3))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
    `ring_add k (ring_mul k a al)
       (ring_add k (ring_mul k b (ring_pow k al 2))
                   (ring_mul k c (ring_pow k (al:A) 3)))`] NFF_UNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN ASM_SMT_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(y3:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P (3 * nu)
     (ring_sub k (ring_sub k (ring_div k x3 y3) t1) (t2:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
      `ring_add k (ring_1 k)
        (ring_add k (ring_mul k a al)
          (ring_add k (ring_mul k b (ring_pow k al 2))
                      (ring_mul k c (ring_pow k (al:A) 3))))`;
      `ring_sub k (ring_sub k (ring_div k x3 y3) t1) (t2:A)`;
      `ring_mul k be
        (ring_add k a
          (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k b al))
            (ring_mul k (ring_of_num k 3)
                        (ring_mul k c (ring_pow k (al:A) 2)))))`]
      NFF_FIELD_SOLVE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC THEN NFF_PMULT_ASM_TAC `nu:num`];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P nu (ring_div k x3 (y3:A))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k x3 y3 =
      ring_add k (ring_add k
        (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2) t1) (t2:A)`
    SUBST1_TAC THENL
     [W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_SIMP_TAC[RING_DIV];
      NFF_PMULT_ASM_TAC `nu:num`];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (3 * nu) (ring_inv k (y3:A))` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_inv k (y3:A)`)) THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  REWRITE_TAC[nf_ec_filt] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let NFF_ADD_TANGENT = prove
 (`!k:A ring P nu a b c x1 y1 t1 s1 l n be al x3 y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) /\
        ~(y1 = ring_0 k) /\ ring_div k x1 y1 = t1 /\ ring_inv k y1 = s1 /\
        nf_pmult k P nu t1 /\ nf_pmult k P (3 * nu) s1 /\
        l IN ring_carrier k /\
        ring_mul k l
         (ring_add k (ring_mul k (ring_of_num k 2) y1)
                     (ring_add k (ring_mul k (ring_0 k) x1) (ring_0 k))) =
        ring_sub k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
           (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a x1)) b))
         (ring_mul k (ring_0 k) y1) /\
        ring_sub k y1 (ring_mul k l x1) = n /\ ring_inv k n = be /\
        ring_neg k (ring_mul k l be) = al /\
        x3 = ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k (ring_0 k) l))
                        (ring_add k a (ring_add k x1 x1)) /\
        y3 = ring_sub k
              (ring_neg k (ring_add k (ring_mul k (ring_add k l (ring_0 k)) x3)
                                      n))
              (ring_0 k)
        ==> nf_ec_filt k P nu (SOME(x3,y3)) /\
            nf_pmult k P (3 * nu)
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t1)`,
  let tacA = MATCH_MP_TAC NFF_TS_SOLVED_A THEN NFF_ACC_TAC
  and tacB = MATCH_MP_TAC NFF_TS_SOLVED_B_TANGENT THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `y1:A`] THEN NFF_ACC_TAC in
  let tacC = MATCH_MP_TAC NFF_TS_SOLVED_C THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `l:A`; `y1:A`] THEN
             REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB]
  and tacY = MATCH_MP_TAC NFF_Y3_EQ THEN NFF_ACC_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`t1:A`; `s1:A`] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE]) THEN
  SUBGOAL_THEN
   `(n:A) IN ring_carrier k /\ be IN ring_carrier k /\ al IN ring_carrier k /\
    x3 IN ring_carrier k /\ y3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ADD; RING_SUB; RING_MUL; RING_NEG; RING_INV; RING_POW;
                RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k y1 s1 = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "s1" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k x1 s1 = (t1:A)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "s1"] THEN REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (t1:A) /\ nf_pmult k P 3 (s1:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THENL
     [EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_neg k
       (ring_add k (ring_mul k a (ring_pow k t1 2))
         (ring_add k
           (ring_mul k (ring_of_num k 2) (ring_mul k b (ring_mul k t1 s1)))
           (ring_mul k (ring_of_num k 3)
                       (ring_mul k c (ring_pow k (s1:A) 2))))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  SUBGOAL_THEN `y1 = ring_add k (ring_mul k l x1) (n:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC NFF_LINE_EQ THEN NFF_ACC_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n:A = ring_0 k` THENL
   [ASM_SMT_TAC[NFF_TS_TANGENT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k n be = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `s1:A`; `t1:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` NFF_TS_TANGENT_ALPHA)) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (2 * nu) (al:A)` ASSUME_TAC THENL
   [NFF_SOLVE_TAC `al:A` THEN NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (3 * nu) (be:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s1:A`; `al:A`; `t1:A`; `be:A`] NFF_BE_EQ) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN SUBST1_TAC] THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `l:A`; `n:A`; `x1:A`;
                 `y1:A`; `x1:A`; `y1:A`; `x3:A`; `y3:A`; `s1:A`; `t1:A`;
                 `s1:A`; `t1:A`; `al:A`; `be:A`] NFF_TS_THIRD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB; tacC; tacY];
    STRIP_TAC] THEN
  MATCH_MP_TAC NFF_CORE THEN
  ASM_SMT_TAC[NFF_D_ZERO; RING_INV; FIELD_MUL_RINV; ring_div]);;

let NFF_UNIQUE = prove
 (`!k:A ring P a b c x1 y1 x2 y2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x2,y2)) /\
        nf_ec_filt k P 1 (SOME(x1,y1)) /\ nf_ec_filt k P 1 (SOME(x2,y2)) /\
        ring_div k x1 y1 = ring_div k x2 y2
        ==> x1 = x2 /\ y1 = y2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE])) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt])) THEN
  SUBGOAL_THEN
   `ring_inv k y1 IN ring_carrier k /\ ring_inv k y2 IN ring_carrier k /\
    ring_div k x1 y1 IN ring_carrier k /\
    ring_mul k y1 (ring_inv k y1) = ring_1 k /\
    ring_mul k y2 (ring_inv k y2) = ring_1 k /\
    ring_mul k x1 (ring_inv k y1) = ring_div k x1 y1 /\
    ring_mul k x2 (ring_inv k y2) = ring_div k x1 (y1:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_DIV; FIELD_MUL_RINV] THEN
    ASM_REWRITE_TAC[GSYM ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k y1 = ring_inv k (y2:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`;
      `ring_inv k y1:A`; `ring_div k x1 y1:A`] NFF_TS_CURVE) THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x2:A`; `y2:A`;
      `ring_inv k y2:A`; `ring_div k x1 y1:A`] NFF_TS_CURVE) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `ring_div k x1 y1:A`;
      `ring_inv k y1:A`; `ring_inv k y2:A`] NFF_TS_SAME) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `nf_pmult k P 1
       (ring_neg k
         (ring_add k (ring_mul k a (ring_pow k (ring_div k x1 y1) 2))
           (ring_add k
             (ring_mul k b (ring_mul k (ring_div k x1 y1)
                                       (ring_add k (ring_inv k y1)
                                                   (ring_inv k y2))))
             (ring_mul k c
               (ring_add k (ring_pow k (ring_inv k y1) 2)
                 (ring_add k (ring_mul k (ring_inv k y1) (ring_inv k y2))
                             (ring_pow k (ring_inv k (y2:A)) 2)))))))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `ring_div k x1 (y1:A)` &&
        rhs(concl th) = `ring_div k x2 (y2:A)`)) THEN
      NFF_PMULT_ASM_TAC `1`;
      ALL_TAC] THEN
    NFF_UNIT_TAC THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`k:A ring`; lhand(lhs(lhand w));
                                  rand(lhs(lhand w))]
                     INTEGRAL_DOMAIN_MUL_EQ_0)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    ALL_TAC] THEN
  MATCH_MP_TAC NFF_UNIQUE_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `ring_inv k y1:A`; `ring_inv k y2:A`;
    `ring_div k x1 y1:A`] THEN
  NFF_ACC_TAC);;

let NFF_ADD_CHORD = prove
 (`!k:A ring P nu a b c x1 y1 t1 s1 x2 y2 t2 s2 l n be al x3 y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x2,y2)) /\
        ~(y1 = ring_0 k) /\ ring_div k x1 y1 = t1 /\ ring_inv k y1 = s1 /\
        nf_pmult k P nu t1 /\ nf_pmult k P (3 * nu) s1 /\
        ~(y2 = ring_0 k) /\ ring_div k x2 y2 = t2 /\ ring_inv k y2 = s2 /\
        nf_pmult k P nu t2 /\ nf_pmult k P (3 * nu) s2 /\
        ~(x1 = x2) /\ l IN ring_carrier k /\
        ring_mul k l (ring_sub k x2 x1) = ring_sub k y2 y1 /\
        ring_sub k y1 (ring_mul k l x1) = n /\ ring_inv k n = be /\
        ring_neg k (ring_mul k l be) = al /\
        x3 = ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k (ring_0 k) l))
                        (ring_add k a (ring_add k x1 x2)) /\
        y3 = ring_sub k
              (ring_neg k (ring_add k (ring_mul k (ring_add k l (ring_0 k)) x3)
                                      n))
              (ring_0 k)
        ==> nf_ec_filt k P nu (SOME(x3,y3)) /\
            nf_pmult k P (3 * nu)
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2)`,
  let tacL1 = MATCH_MP_TAC NFF_LINE_EQ THEN NFF_ACC_TAC
  and tacL2 = MATCH_MP_TAC NFF_LINE_EQ2 THEN
              MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN NFF_ACC_TAC in
  let tacA = MATCH_MP_TAC NFF_TS_SOLVED_A THEN NFF_ACC_TAC
  and tacB = MATCH_MP_TAC NFF_TS_CHORD_SOLVED_B THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `c:A`; `y1:A`; `y2:A`] THEN
             REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacL1; tacL2] in
  let tacC = MATCH_MP_TAC NFF_TS_SOLVED_C THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `l:A`; `y1:A`] THEN
             REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB; tacL1]
  and tacY = MATCH_MP_TAC NFF_Y3_EQ THEN NFF_ACC_TAC in
  let tacS = REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacL1; tacL2] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`t1:A`; `s1:A`; `t2:A`; `s2:A`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE])) THEN
  SUBGOAL_THEN
   `(n:A) IN ring_carrier k /\ be IN ring_carrier k /\ al IN ring_carrier k /\
    x3 IN ring_carrier k /\ y3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ADD; RING_SUB; RING_MUL; RING_NEG; RING_INV; RING_POW;
                RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k y1 s1 = ring_1 (k:A ring) /\
                ring_mul k y2 s2 = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k x1 s1 = (t1:A) /\ ring_mul k x2 s2 = (t2:A)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "s1"; "t2"; "s2"] THEN REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (t1:A) /\ nf_pmult k P 3 (s1:A) /\
                nf_pmult k P 1 (t2:A) /\ nf_pmult k P 3 (s2:A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THENL
     [EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`;
      EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= nu ==> 3 <= 3 * nu`];
    ALL_TAC] THEN
  ASM_CASES_TAC `n:A = ring_0 k` THENL
   [MP_TAC(SPEC_ALL(ISPEC `k:A ring` NFF_TS_LINE0)) THEN
    ANTS_TAC THENL [tacS; DISCH_TAC] THEN
    MP_TAC(SPEC_ALL NFF_UNIQUE) THEN
    ASM_SMT_TAC[NFF_CURVE; nf_ec_filt];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k n be = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `s1:A`; `t1:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x2:A`; `y2:A`; `s2:A`; `t2:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` NFF_TS_T_NE)) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`;
                 `s1:A`; `t1:A`] NFF_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x2:A`; `y2:A`;
                 `s2:A`; `t2:A`] NFF_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` NFF_TS_CHORD_ALPHA)) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_neg k
       (ring_add k (ring_mul k a (ring_pow k t1 2))
         (ring_add k
           (ring_mul k b (ring_mul k t1 (ring_add k s1 s2)))
           (ring_mul k c
             (ring_add k (ring_pow k s1 2)
               (ring_add k (ring_mul k s1 s2) (ring_pow k (s2:A) 2)))))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  SUBGOAL_THEN `nf_pmult k P (2 * nu) (al:A)` ASSUME_TAC THENL
   [NFF_SOLVE_TAC `al:A` THEN NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (3 * nu) (be:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s1:A`; `al:A`; `t1:A`; `be:A`] NFF_BE_EQ) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN SUBST1_TAC] THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` NFF_TS_THIRD)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB; tacC; tacY; tacL1; tacL2];
    STRIP_TAC] THEN
  MATCH_MP_TAC NFF_CORE THEN
  ASM_SMT_TAC[NFF_D_ZERO; RING_INV; FIELD_MUL_RINV; ring_div]);;

let NF_EC_FILT_ADD = prove
 (`!k:A ring P nu a b c Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2 /\
        nf_ec_filt k P nu Q1 /\ nf_ec_filt k P nu Q2
        ==> nf_ec_filt k P nu (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2) /\
            nf_pmult k P (3 * nu)
             (ring_sub k
               (ring_sub k
                 (nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2))
                 (nf_ec_tcoord k Q1))
               (nf_ec_tcoord k Q2))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> SPEC_TAC(v,v)) [`Q2:(A#A)option`; `Q1:(A#A)option`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM;
    CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add); nf_ec_tcoord;
    CONJUNCT1 nf_ec_filt] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RING_SUB_RZERO; RING_0; NF_PMULT_ZERO];
    ASM_SMT_TAC[NFF_CURVE; RING_SUB_RZERO; RING_SUB_REFL; RING_DIV;
      NF_PMULT_ZERO];
    ASM_SMT_TAC[NFF_CURVE; RING_SUB_REFL; RING_DIV; RING_0;
      NF_PMULT_ZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; NFF_PINT_CARRIER; EC_ADD_EQ_NONE;
    nf_ec_filt; nf_ec_tcoord; NFF_TCOORD_NEG_SUM; NF_PMULT_ZERO; NFF_CURVE;
    EC_ADD_EXPLICIT; RING_0; NFF_ADD_TANGENT; NFF_ADD_CHORD]);;

(* ------------------------------------------------------------------------- *)
(* Multiples.                                                                *)
(* ------------------------------------------------------------------------- *)

let NFF_MUL = prove
 (`!k:A ring P nu a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P nu Q
        ==> ec_curve(k,ring_0 k,a,ring_0 k,b,c)
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_ec_filt k P nu
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_pmult k P (3 * nu)
             (ring_sub k
               (nf_ec_tcoord k
                 (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
               (ring_mul k (ring_of_num k n) (nf_ec_tcoord k Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_TCOORD_CARRIER) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[group_pow; EC_GROUP; RING_0] THENL
   [ASM_SMT_TAC[ec_curve; nf_ec_filt; nf_ec_tcoord; RING_OF_NUM_0;
     RING_MUL_LZERO; RING_SUB_REFL; RING_0; NF_PMULT_ZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ABBREV_TAC
   `R = group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) n` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
     `Q:(A#A)option`; `R:(A#A)option`] NF_EC_FILT_ADD) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_0 k,a,ring_0 k,b,c)
     (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q (R:(A#A)option))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q (R:(A#A)option))`;
    `nf_ec_tcoord k (Q:(A#A)option)`; `nf_ec_tcoord k (R:(A#A)option)`;
    `n:num`] NFF_MUL_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NFF_TCOORD_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  NFF_PMULT_ASM_TAC `nu:num`);;

let NF_EC_FILT_MUL = prove
 (`!k:A ring P nu a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P nu Q
        ==> nf_ec_filt k P nu
              (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_pmult k P (3 * nu)
             (ring_sub k
               (nf_ec_tcoord k
                 (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
               (ring_mul k (ring_of_num k n) (nf_ec_tcoord k Q)))`,
  ASM_SMT_TAC[NFF_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Reduction of points (ecreduce.ml): the curve, negation, addition (both    *)
(* points outside E_1, one inside, both inside), the homomorphism and its    *)
(* kernel; NFR_RESIDUE_RULE computes residues of ring polynomials.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Closure of P-integrality and the residue map under ring operations.       *)
(* ------------------------------------------------------------------------- *)

let NFR_RESIDUE_CLAUSES = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (nf_pint k P (ring_0 k) /\
             nf_residue k P (ring_0 k) = ring_0(nf_residue_field k P)) /\
            (nf_pint k P (ring_1 k) /\
             nf_residue k P (ring_1 k) = ring_1(nf_residue_field k P)) /\
            (!n. nf_pint k P (ring_of_num k n) /\
                 nf_residue k P (ring_of_num k n) =
                 ring_of_num (nf_residue_field k P) n) /\
            (!x x'. nf_pint k P x /\ nf_residue k P x = x'
                    ==> nf_pint k P (ring_neg k x) /\
                        nf_residue k P (ring_neg k x) =
                        ring_neg (nf_residue_field k P) x') /\
            (!n x x'. nf_pint k P x /\ nf_residue k P x = x'
                      ==> nf_pint k P (ring_pow k x n) /\
                          nf_residue k P (ring_pow k x n) =
                          ring_pow (nf_residue_field k P) x' n) /\
            (!x x' y y'. (nf_pint k P x /\ nf_residue k P x = x') /\
                         (nf_pint k P y /\ nf_residue k P y = y')
                         ==> nf_pint k P (ring_add k x y) /\
                             nf_residue k P (ring_add k x y) =
                             ring_add (nf_residue_field k P) x' y') /\
            (!x x' y y'. (nf_pint k P x /\ nf_residue k P x = x') /\
                         (nf_pint k P y /\ nf_residue k P y = y')
                         ==> nf_pint k P (ring_sub k x y) /\
                             nf_residue k P (ring_sub k x y) =
                             ring_sub (nf_residue_field k P) x' y') /\
            (!x x' y y'. (nf_pint k P x /\ nf_residue k P x = x') /\
                         (nf_pint k P y /\ nf_residue k P y = y')
                         ==> nf_pint k P (ring_mul k x y) /\
                             nf_residue k P (ring_mul k x y) =
                             ring_mul (nf_residue_field k P) x' y')`,
  ASM_SMT_TAC[NFV_PINT_CLOSED; NF_RESIDUE_0; NF_RESIDUE_1; NF_RESIDUE_NUM;
    NF_RESIDUE_NEG; NF_RESIDUE_POW; NF_RESIDUE_ADD; NF_RESIDUE_SUB;
    NF_RESIDUE_MUL]);;

(* NFR_RESIDUE_RULE hth ths tm, for hth = |- number_field k /\              *)
(* prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}), facts ths of the *)
(* form |- nf_pint k P v and a ring polynomial tm over k in the atoms v,     *)
(* returns |- nf_pint k P tm /\ nf_residue k P tm = tm' with tm' the         *)
(* corresponding expression over nf_residue_field k P. Facts are only used   *)
(* for subterms that cannot be decomposed further.                           *)

let NFR_RESIDUE_RULE =
  fun hth ths ->
    let cth = MATCH_MP NFR_RESIDUE_CLAUSES hth in
    let c_0,cth = CONJ_PAIR cth in
    let c_1,cth = CONJ_PAIR cth in
    let c_num,cth = CONJ_PAIR cth in
    let c_neg,cth = CONJ_PAIR cth in
    let c_pow,cth = CONJ_PAIR cth in
    let c_add,cth = CONJ_PAIR cth in
    let c_sub,c_mul = CONJ_PAIR cth in
    let k = rand(concl(CONJUNCT1 hth)) in
    let res = rator(lhs(concl(CONJUNCT2 c_0))) in
    let rec mterm tm =
      try match tm with
            Comb(Const("ring_0",_),r) when r = k -> c_0
          | Comb(Const("ring_1",_),r) when r = k -> c_1
          | Comb(Comb(Const("ring_of_num",_),r),n) when r = k -> SPEC n c_num
          | Comb(Comb(Const("ring_neg",_),r),s) when r = k ->
              MATCH_MP c_neg (mterm s)
          | Comb(Comb(Comb(Const("ring_pow",_),r),s),n) when r = k ->
              MATCH_MP (SPEC n c_pow) (mterm s)
          | Comb(Comb(Comb(Const("ring_add",_),r),s),t) when r = k ->
              MATCH_MP c_add (CONJ (mterm s) (mterm t))
          | Comb(Comb(Comb(Const("ring_sub",_),r),s),t) when r = k ->
              MATCH_MP c_sub (CONJ (mterm s) (mterm t))
          | Comb(Comb(Comb(Const("ring_mul",_),r),s),t) when r = k ->
              MATCH_MP c_mul (CONJ (mterm s) (mterm t))
          | _ -> fail()
      with Failure _ ->
        try CONJ (find (fun th -> rand(concl th) = tm) ths)
                 (REFL(mk_comb(res,tm)))
        with Failure _ ->
          failwith ("NFR_RESIDUE_RULE: no fact for "^string_of_term tm) in
    mterm;;

(* Curried forms of NF_RESIDUE_EQ_0 and NF_RESIDUE_EQ for the tactics.       *)

let NFR_RESIDUE_EQ_0 = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> !x. nf_pint k P x
                ==> (nf_residue k P x = ring_0(nf_residue_field k P) <=>
                     nf_pmult k P 1 x)`,
  MESON_TAC[NF_RESIDUE_EQ_0]);;

let NFR_RESIDUE_EQ = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> !x y. nf_pint k P x /\ nf_pint k P y
                  ==> (nf_residue k P x = nf_residue k P y <=>
                       nf_pmult k P 1 (ring_sub k x y))`,
  MESON_TAC[NF_RESIDUE_EQ]);;

(* The standing hypotheses on k and P, found among the assumptions.          *)

let NFR_HYPS =
  let nf_tm = `number_field (k:A ring)`
  and pi_tm = `prime_ideal (r:A ring) P`
  and ne_tm = `~((P:A->bool) = {x})`
  and oi_tm = `ring_of_integers:A ring->A ring` in
  fun (asl:(string*thm)list) ->
    let ths = map snd asl in
    let th1 = find (fun th -> can (term_match [] nf_tm) (concl th)) ths in
    let oi = mk_icomb(oi_tm,rand(concl th1)) in
    let th2 = find (fun th -> can (term_match [] pi_tm) (concl th) &&
                              rand(rator(concl th)) = oi) ths in
    let pp = rand(concl th2) in
    let th3 = find (fun th -> can (term_match [] ne_tm) (concl th) &&
                              lhs(rand(concl th)) = pp) ths in
    CONJ th1 (CONJ th2 th3);;

let NFR_PINT_FACTS =
  let pint_tm = `nf_pint (k:A ring) P x` in
  fun (asl:(string*thm)list) ->
    filter (fun th -> can (term_match [] pint_tm) (concl th)) (map snd asl);;

(* NFR_CARRIER_TAC adds x IN ring_carrier k for the nf_pint assumptions.     *)

let NFR_CARRIER_TAC : tactic =
  fun (asl,w as gl) ->
    let ths = mapfilter (MATCH_MP NFF_PINT_CARRIER) (NFR_PINT_FACTS asl) in
    let new_ths = filter (fun th -> not(exists (fun (_,th') ->
                            concl th' = concl th) asl)) ths in
    MAP_EVERY ASSUME_TAC new_ths gl;;

(* NFR_PINT_TAC proves nf_pint k P tm from the nf_pint assumptions;          *)
(* NFR_RESIDUE_TAC ths rewrites the residues nf_residue k P tm in the goal;  *)
(* NFR_RESIDUE_FOLD_TAC tms folds the expansions of the terms tms over the   *)
(* residue field back into nf_residue k P tm; NFR_RESIDUE_EQ_TAC turns       *)
(* equations nf_residue k P s = nf_residue k P t and                         *)
(* nf_residue k P s = ring_0(nf_residue_field k P) into nf_pmult k P 1       *)
(* statements.                                                               *)

let NFR_PINT_TAC : tactic =
  fun (asl,w as gl) ->
    ACCEPT_TAC(CONJUNCT1(NFR_RESIDUE_RULE (NFR_HYPS asl) (NFR_PINT_FACTS asl)
                          (rand w))) gl;;

let NFR_RESIDUE_TAC ths : tactic =
  fun (asl,w as gl) ->
    let hth = NFR_HYPS asl in
    let facts = NFR_PINT_FACTS asl @ ths in
    let tms = find_terms (fun t -> is_comb t && is_comb(rator t) &&
                                   is_comb(rator(rator t)) &&
                                   is_const(rator(rator(rator t))) &&
                                   fst(dest_const(rator(rator(rator t)))) =
                                   "nf_residue" &&
                                   not(is_var(rand t))) w in
    let rths = mapfilter (NFR_RESIDUE_RULE hth facts o rand) tms in
    (MP_TAC(end_itlist CONJ rths) THEN
     REWRITE_TAC[IMP_CONJ] THEN REPEAT(DISCH_THEN(fun th ->
       if is_eq(concl th) then SUBST1_TAC th else ASSUME_TAC th))) gl;;

let NFR_RESIDUE_FOLD_TAC tms : tactic =
  fun (asl,w as gl) ->
    let hth = NFR_HYPS asl in
    let facts = NFR_PINT_FACTS asl in
    let ths = map (fun t -> GSYM(CONJUNCT2(NFR_RESIDUE_RULE hth facts t)))
                  tms in
    EVERY (map (fun th -> GEN_REWRITE_TAC DEPTH_CONV [th]) ths) gl;;

let NFR_RESIDUE_EQ_TAC : tactic =
  let is_res t = is_comb t && is_comb(rator t) && is_comb(rator(rator t)) &&
                 is_const(rator(rator(rator t))) &&
                 fst(dest_const(rator(rator(rator t)))) = "nf_residue" in
  let is_res0 t = is_comb t && is_const(rator t) &&
                  fst(dest_const(rator t)) = "ring_0" &&
                  is_comb(rand t) && is_comb(rator(rand t)) &&
                  is_const(rator(rator(rand t))) &&
                  fst(dest_const(rator(rator(rand t)))) = "nf_residue_field" in
  fun (asl,w as gl) ->
    let hth = NFR_HYPS asl in
    let facts = NFR_PINT_FACTS asl in
    let pint t = CONJUNCT1(NFR_RESIDUE_RULE hth facts t) in
    let eqs = find_terms (fun t -> is_eq t && is_res(lhs t) &&
                                   (is_res0(rhs t) || is_res(rhs t))) w in
    let mk t =
      if is_res0(rhs t) then
        MP (ISPEC (rand(lhand t)) (MATCH_MP NFR_RESIDUE_EQ_0 hth))
           (pint(rand(lhand t)))
      else
        MP (ISPECL [rand(lhand t); rand(rhs t)]
                   (MATCH_MP NFR_RESIDUE_EQ hth))
           (CONJ (pint(rand(lhand t))) (pint(rand(rhs t)))) in
    REWRITE_TAC (mapfilter mk eqs) gl;;

(* NFR_PMULT_TAC nu proves nf_pmult k P n tm with NF_PMULT_TAC, taking the  *)
(* standing hypotheses and the nf_pmult and nf_pint facts from the           *)
(* assumptions (nf_pmult facts first, as whole subterms are looked up        *)
(* before decomposing).                                                      *)

let NFR_PMULT_TAC =
  let pmult_tm = `nf_pmult (k:A ring) P n x` in
  fun nu ((asl,w as gl):goal) ->
    let pm = filter (fun th -> can (term_match [] pmult_tm) (concl th))
                    (map snd asl) in
    NF_PMULT_TAC nu (NFR_HYPS asl) (pm @ NFR_PINT_FACTS asl) gl;;

(* ------------------------------------------------------------------------- *)
(* Reduction of the discriminant, of points, of the curve equation and of    *)
(* negation (any Weierstrass model with P-integral coefficients).            *)
(* ------------------------------------------------------------------------- *)

let NF_EC_REDUCE_DISC = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6
        ==> nf_pint k P (ec_disc(k,a1,a2,a3,a4,a6)) /\
            ec_disc(nf_residue_field k P,
                    nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                    nf_residue k P a4,nf_residue k P a6) =
            nf_residue k P (ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  W(fun (asl,w) ->
    MP_TAC(NFR_RESIDUE_RULE (NFR_HYPS asl) (NFR_PINT_FACTS asl)
            (rand(lhand w)))) THEN
  SIMP_TAC[]);;

let NFR_EC_REDUCE_SOME = prove
 (`!k:A ring P x y.
        nf_pint k P x /\ nf_pint k P y
        ==> nf_ec_reduce k P (SOME(x,y)) =
            SOME(nf_residue k P x,nf_residue k P y)`,
  SIMP_TAC[nf_ec_reduce]);;

let NFR_EC_REDUCE_CURVE_POINT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\ nf_pint k P x /\ nf_pint k P y /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ec_curve(nf_residue_field k P,
                     nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                     nf_residue k P a4,nf_residue k P a6)
                    (SOME(nf_residue k P x,nf_residue k P y))`,
  REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NF_RESIDUE] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `nf_residue (k:A ring) P`) THEN
  NFR_RESIDUE_TAC[] THEN REWRITE_TAC[]);;

let NF_EC_REDUCE_CURVE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve(k,a1,a2,a3,a4,a6) Q
        ==> ec_curve(nf_residue_field k P,
                     nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                     nf_residue k P a4,nf_residue k P a6)
                    (nf_ec_reduce k P Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `Q:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  ASM_SMT_TAC[nf_ec_reduce; ec_curve; NFR_EC_REDUCE_CURVE_POINT]);;

let NF_EC_REDUCE_NEG = prove
 (`!k:A ring P a1 a2 a3 a4 a6 Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve(k,a1,a2,a3,a4,a6) Q
        ==> nf_ec_reduce k P (ec_neg(k,a1,a2,a3,a4,a6) Q) =
            ec_neg(nf_residue_field k P,
                   nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                   nf_residue k P a4,nf_residue k P a6)
                  (nf_ec_reduce k P Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `Q:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[nf_ec_reduce; ec_neg] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
  NFR_CARRIER_TAC THEN
  ASM_CASES_TAC `nf_pint k P (x:A)` THEN ASM_REWRITE_TAC[ec_neg] THEN
  ASM_CASES_TAC `nf_pint k P (y:A)` THEN ASM_REWRITE_TAC[ec_neg] THENL
   [SUBGOAL_THEN
     `nf_pint k P (ring_neg k (ring_add k y (ring_add k (ring_mul k a1 x)
                                                        (a3:A))))`
    ASSUME_TAC THENL [NFR_PINT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN NFR_RESIDUE_TAC[] THEN
    REWRITE_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
    UNDISCH_TAC `~nf_pint k P (y:A)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(y:A) = ring_sub k
               (ring_sub k (ring_neg k (ring_neg k (ring_add k y
                  (ring_add k (ring_mul k a1 x) a3)))) (ring_mul k a1 x)) a3`
    SUBST1_TAC THENL [RING_TAC; NFR_PINT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts for the reduction of sums.                                *)
(* ------------------------------------------------------------------------- *)

let NFR_PMULT_SUB_SYM = prove
 (`!k:A ring P n x y.
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> (nf_pmult k P n (ring_sub k x y) <=>
             nf_pmult k P n (ring_sub k y x))`,
  ASM_SMT_TAC[NF_PMULT_NEG; RING_NEG_SUB]);;

let NFR_PINT_NONINT = prove
 (`!k:A ring P l.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        l IN ring_carrier k /\ ~nf_pint k P l
        ==> ~(l = ring_0 k) /\ nf_pmult k P 1 (ring_inv k l)`,
  ASM_SMT_TAC[nf_pint; nf_pmult; RING_INV;
    NUMBER_FIELD_VALUATION_INV]);;

let NFR_QUADRATIC_IDENTITY = prove
 (`!r l u a m:A.
        l IN ring_carrier r /\ u IN ring_carrier r /\
        a IN ring_carrier r /\ m IN ring_carrier r /\
        ring_mul r l u = ring_1 r
        ==> ring_1 r =
            ring_add r
             (ring_sub r
               (ring_mul r
                 (ring_sub r (ring_add r (ring_pow r l 2) (ring_mul r a l)) m)
                 (ring_pow r u 2))
               (ring_mul r a u))
             (ring_mul r m (ring_pow r u 2))`,
  RING_TAC);;

let NFR_PINT_QUADRATIC_NONINT = prove
 (`!k:A ring P l a m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        l IN ring_carrier k /\ ~nf_pint k P l /\ nf_pint k P a /\
        nf_pint k P m
        ==> ~nf_pint k P
              (ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k a l)) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFR_PINT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFF_PMULT_NOT_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `ring_inv k l:A`; `a:A`; `m:A`]
    NFR_QUADRATIC_IDENTITY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN
  DISCH_THEN SUBST1_TAC THEN NFR_PMULT_TAC `1`);;

let NFR_RESIDUE_SLOPE = prove
 (`!k:A ring P l d n l'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        l IN ring_carrier k /\ nf_pint k P d /\ ~nf_pmult k P 1 d /\
        nf_pint k P n /\ ring_mul k l d = n /\
        l' IN ring_carrier(nf_residue_field k P) /\
        ring_mul (nf_residue_field k P) l' (nf_residue k P d) =
        nf_residue k P n
        ==> nf_pint k P l /\ nf_residue k P l = l'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  ASM_SMT_TAC[NF_PMULT_UNIT_MUL; NF_PMULT_0; RING_MUL_SYM; NF_RESIDUE_FIELD;
    INTEGRAL_DOMAIN_MUL_RCANCEL; FIELD_IMP_INTEGRAL_DOMAIN; NF_RESIDUE;
    NF_RESIDUE_EQ_0; NF_RESIDUE_MUL]);;

(* The slope l of the line through two points with sum not O: y2 - y1 =      *)
(* l (x2 - x1) and l (y1 + y2 + a1 x2 + a3) = x1^2 + x1 x2 + x2^2 +          *)
(* a2 (x1 + x2) + a4 - a1 y1, in both the chord and the tangent case.        *)

let NFR_EC_SLOPE_FACTS = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2 l:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        l IN ring_carrier f /\
        (if x1 = x2
         then y2 = y1 /\
              ring_mul f l (ring_add f (ring_mul f (ring_of_num f 2) y1)
                                       (ring_add f (ring_mul f a1 x1) a3)) =
              ring_sub f
               (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1))
                             a4))
               (ring_mul f a1 y1)
         else ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1)
        ==> ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1 /\
            ring_mul f l
             (ring_add f y1
               (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3))) =
            ring_sub f
             (ring_add f (ring_pow f x1 2)
               (ring_add f (ring_mul f x1 x2)
                 (ring_add f (ring_pow f x2 2)
                   (ring_add f (ring_mul f a2 (ring_add f x1 x2)) a4))))
             (ring_mul f a1 y1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_SLOPE_PARAMETRIZE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
    (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_cond o concl))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  CONJ_TAC THEN RING_TAC);;

(* A reduced point on the reduced curve is nonsingular when the             *)
(* discriminant is prime to P.                                               *)

let NFR_EC_REDUCE_NONSINGULAR = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        nf_pint k P x /\ nf_pint k P y /\
        nf_pmult k P 1 (ring_add k (ring_mul k (ring_of_num k 2) y)
                                   (ring_add k (ring_mul k a1 x) a3))
        ==> ~nf_pmult k P 1
              (ring_sub k (ring_mul k a1 y)
                (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                  (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x))
                              a4)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFR_EC_REDUCE_CURVE_POINT) THEN
  MP_TAC(SPEC_ALL NF_EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a1:A)`;
    `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
    `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`;
    `SOME(nf_residue k P (x:A),nf_residue k P (y:A))`]
   EC_POINTS_NONSINGULAR) THEN
  ASM_SIMP_TAC[NF_RESIDUE; ec_nonsingular; NF_RESIDUE_EQ_0; ec_points] THEN
  NFR_RESIDUE_FOLD_TAC
   [`ring_add k (ring_mul k (ring_of_num k 2) y)
                (ring_add k (ring_mul k a1 x) (a3:A))`;
    `ring_mul k a1 (y:A)`;
    `ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x))
                            (a4:A))`] THEN
  NFR_RESIDUE_EQ_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reduction commutes with addition of points with P-integral coordinates    *)
(* on any Weierstrass model with discriminant prime to P.                    *)
(* ------------------------------------------------------------------------- *)

let NFR_EC_REDUCE_ADD_INTEGRAL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x1 y1 x2 y2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        nf_pint k P x1 /\ nf_pint k P y1 /\ nf_pint k P x2 /\ nf_pint k P y2
        ==> nf_ec_reduce k P
              (ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2))) =
            ec_add(nf_residue_field k P,
                   nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                   nf_residue k P a4,nf_residue k P a6)
                  (SOME(nf_residue k P x1,nf_residue k P y1))
                  (SOME(nf_residue k P x2,nf_residue k P y2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(nf_residue_field k (P:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; NF_RESIDUE_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x1:A`; `y1:A`] NFR_EC_REDUCE_CURVE_POINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x2:A`; `y2:A`] NFR_EC_REDUCE_CURVE_POINT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `nf_residue k P (a1:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a2:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a3:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a4:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a6:A) IN ring_carrier(nf_residue_field k P)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NF_RESIDUE]; ALL_TAC] THEN
  ASM_CASES_TAC
   `nf_pmult k P 1 (ring_sub k x1 (x2:A)) /\
    nf_pmult k P 1 (ring_add k y1 (ring_add k y2
                      (ring_add k (ring_mul k a1 x2) (a3:A))))`
  THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ec_add(nf_residue_field k P,
             nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
             nf_residue k P a4,nf_residue k P a6)
            (SOME(nf_residue k P x1,nf_residue k P y1))
            (SOME(nf_residue k P x2,nf_residue k P (y2:A))) = NONE`
    SUBST1_TAC THENL
     [REWRITE_TAC[EC_ADD_EQ_NONE] THEN
      NFR_RESIDUE_FOLD_TAC
       [`ring_add k y1 (ring_add k y2
           (ring_add k (ring_mul k a1 x2) (a3:A)))`] THEN
      NFR_RESIDUE_EQ_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `x1:A = x2 /\
      ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) =
      ring_0 k`
    THENL
     [ASM_SMT_TAC[EC_ADD_EQ_NONE; nf_ec_reduce];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL(ISPEC `k:A ring` EC_ADD_EXPLICIT)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    MP_TAC(SPEC_ALL(ISPEC `k:A ring` NFR_EC_SLOPE_FACTS)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~nf_pint k P (l:A)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                     `a4:A`; `a6:A`; `x1:A`; `y1:A`]
        NFR_EC_REDUCE_NONSINGULAR) THEN
      ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `ring_add k (ring_mul k (ring_of_num k 2) y1)
                     (ring_add k (ring_mul k a1 x1) a3) =
          ring_add k
           (ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)))
           (ring_add k (ring_mul k l (ring_sub k x1 x2))
                       (ring_mul k a1 (ring_sub k x1 (x2:A))))`
        SUBST1_TAC THENL [RING_TAC; NFR_PMULT_TAC `1`];
        SUBGOAL_THEN
         `ring_sub k (ring_mul k a1 y1)
           (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
             (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x1))
                         a4)) =
          ring_neg k
           (ring_add k
             (ring_mul k l
               (ring_add k y1
                 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3))))
             (ring_mul k (ring_sub k x1 x2)
               (ring_add k x2
                 (ring_add k (ring_mul k (ring_of_num k 2) x1) (a2:A)))))`
        SUBST1_TAC THENL [RING_TAC; NFR_PMULT_TAC `1`]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `l:A`; `a1:A`;
                   `ring_add k a2 (ring_add k x1 (x2:A))`]
      NFR_PINT_QUADRATIC_NONINT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NFR_PINT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[nf_ec_reduce];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(x1:A = x2 /\
      ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) =
      ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB_REFL; NF_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` EC_ADD_EXPLICIT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a1:A)`;
                 `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
                 `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`;
                 `nf_residue k P (x1:A)`; `nf_residue k P (y1:A)`;
                 `nf_residue k P (x2:A)`; `nf_residue k P (y2:A)`]
    EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [NFR_RESIDUE_FOLD_TAC
     [`ring_add k y1 (ring_add k y2
         (ring_add k (ring_mul k a1 x2) (a3:A)))`] THEN
    NFR_RESIDUE_EQ_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a1:A)`;
                 `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
                 `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`;
                 `nf_residue k P (x1:A)`; `nf_residue k P (y1:A)`;
                 `nf_residue k P (x2:A)`; `nf_residue k P (y2:A)`;
                 `l':A->bool`]
    NFR_EC_SLOPE_FACTS) THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` NFR_EC_SLOPE_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pint k P (l:A) /\ nf_residue k P l = l'`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `nf_pmult k P 1 (ring_sub k x1 (x2:A))` THENL
     [SUBGOAL_THEN
       `~nf_pmult k P 1 (ring_add k y1 (ring_add k y2
                          (ring_add k (ring_mul k a1 x2) (a3:A))))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC NFR_RESIDUE_SLOPE THEN
      MAP_EVERY EXISTS_TAC
       [`ring_add k y1 (ring_add k y2
           (ring_add k (ring_mul k a1 x2) (a3:A)))`;
        `ring_sub k
          (ring_add k (ring_pow k x1 2)
            (ring_add k (ring_mul k x1 x2)
              (ring_add k (ring_pow k x2 2)
                (ring_add k (ring_mul k a2 (ring_add k x1 x2)) a4))))
          (ring_mul k a1 (y1:A))`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NFR_PINT_TAC THEN
      NFR_RESIDUE_TAC[] THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~nf_pmult k P 1 (ring_sub k x2 (x1:A))` ASSUME_TAC THENL
       [ASM_SMT_TAC[NFR_PMULT_SUB_SYM];
        ALL_TAC] THEN
      MATCH_MP_TAC NFR_RESIDUE_SLOPE THEN
      MAP_EVERY EXISTS_TAC
       [`ring_sub k x2 (x1:A)`; `ring_sub k y2 (y1:A)`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NFR_PINT_TAC THEN
      NFR_RESIDUE_TAC[] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `l':A->bool`)) THEN
  W(fun (asl,w) ->
    let xy = rand(lhand w) in
    let x3 = lhand(rand xy) and y3 = rand(rand xy) in
    SUBGOAL_THEN (mk_conj(mk_comb(`nf_pint (k:A ring) P`,x3),
                          mk_comb(`nf_pint (k:A ring) P`,y3)))
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NFR_PINT_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[NFR_EC_REDUCE_SOME; option_INJ; PAIR_EQ] THEN
  NFR_RESIDUE_TAC[] THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The homomorphism E(k) -> E~(O/P) for y^2 = x^3 + a x^2 + b x + c, with    *)
(* kernel the filtration E_1 at P.                                           *)
(* ------------------------------------------------------------------------- *)

let NF_EC_REDUCE_EQ_NONE = prove
 (`!k:A ring P a b c Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q
        ==> (nf_ec_reduce k P Q = NONE <=> nf_ec_filt k P 1 Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `Q:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  ASM_SMT_TAC[nf_ec_reduce; nf_ec_filt; NF_EC_FILT_POINT]);;

let NFR_EC_REDUCE_GROUPS = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c))
        ==> field k /\ ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
            abelian_group(ec_group(k,ring_0 k,a,ring_0 k,b,c)) /\
            group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c)) =
            ec_curve(k,ring_0 k,a,ring_0 k,b,c) /\
            group_id(ec_group(k,ring_0 k,a,ring_0 k,b,c)) = NONE /\
            group_inv(ec_group(k,ring_0 k,a,ring_0 k,b,c)) =
            ec_neg(k,ring_0 k,a,ring_0 k,b,c) /\
            group_mul(ec_group(k,ring_0 k,a,ring_0 k,b,c)) =
            ec_add(k,ring_0 k,a,ring_0 k,b,c) /\
            field(nf_residue_field k P) /\
            ~(ec_disc(nf_residue_field k P,
                      ring_0(nf_residue_field k P),nf_residue k P a,
                      ring_0(nf_residue_field k P),nf_residue k P b,
                      nf_residue k P c) = ring_0(nf_residue_field k P)) /\
            abelian_group(ec_group(nf_residue_field k P,
                                   ring_0(nf_residue_field k P),
                                   nf_residue k P a,
                                   ring_0(nf_residue_field k P),
                                   nf_residue k P b,nf_residue k P c)) /\
            group_carrier(ec_group(nf_residue_field k P,
                                   ring_0(nf_residue_field k P),
                                   nf_residue k P a,
                                   ring_0(nf_residue_field k P),
                                   nf_residue k P b,nf_residue k P c)) =
            ec_curve(nf_residue_field k P,
                     ring_0(nf_residue_field k P),nf_residue k P a,
                     ring_0(nf_residue_field k P),nf_residue k P b,
                     nf_residue k P c) /\
            group_id(ec_group(nf_residue_field k P,
                              ring_0(nf_residue_field k P),nf_residue k P a,
                              ring_0(nf_residue_field k P),nf_residue k P b,
                              nf_residue k P c)) = NONE /\
            group_inv(ec_group(nf_residue_field k P,
                               ring_0(nf_residue_field k P),nf_residue k P a,
                               ring_0(nf_residue_field k P),nf_residue k P b,
                               nf_residue k P c)) =
            ec_neg(nf_residue_field k P,
                   ring_0(nf_residue_field k P),nf_residue k P a,
                   ring_0(nf_residue_field k P),nf_residue k P b,
                   nf_residue k P c) /\
            group_mul(ec_group(nf_residue_field k P,
                               ring_0(nf_residue_field k P),nf_residue k P a,
                               ring_0(nf_residue_field k P),nf_residue k P b,
                               nf_residue k P c)) =
            ec_add(nf_residue_field k P,
                   ring_0(nf_residue_field k P),nf_residue k P a,
                   ring_0(nf_residue_field k P),nf_residue k P b,
                   nf_residue k P c)`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; NF_RESIDUE_FIELD; NF_EC_REDUCE_DISC;
    NFV_PINT_CLOSED; NF_RESIDUE_0; EC_GROUP_CURVE;
    ABELIAN_EC_GROUP; NF_RESIDUE; NF_RESIDUE_EQ_0]);;

let NFR_EC_REDUCE_ADD_NONFILT = prove
 (`!k:A ring P a b c Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2 /\
        ~nf_ec_filt k P 1 Q1 /\ ~nf_ec_filt k P 1 Q2
        ==> nf_ec_reduce k P (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2) =
            ec_add(nf_residue_field k P,
                   ring_0(nf_residue_field k P),nf_residue k P a,
                   ring_0(nf_residue_field k P),nf_residue k P b,
                   nf_residue k P c)
                  (nf_ec_reduce k P Q1) (nf_ec_reduce k P Q2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?x1 y1 x2 y2. Q1 = SOME(x1:A,y1:A) /\ Q2 = SOME(x2:A,y2:A)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `Q1:(A#A)option` (cases "option")) THEN
    MP_TAC(ISPEC `Q2:(A#A)option` (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN ASM_MESON_TAC[nf_ec_filt];
    ALL_TAC] THEN
  ASM_SMT_TAC[NF_EC_FILT_POINT; NFR_EC_REDUCE_SOME; NFR_EC_REDUCE_ADD_INTEGRAL;
    NFV_PINT_CLOSED; NF_RESIDUE_0]);;

let NFR_GROUP_MUL_SUB = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_mul G x y) (group_inv G y) = x /\
            group_mul G (group_mul G x y) (group_inv G x) = y`,
  ASM_SMT_TAC[abelian_group; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
    GROUP_MUL_RID]);;

let NFR_EC_ADD_SUB = prove
 (`!f a1 a2 a3 a4 a6 p q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)
             (ec_neg(f,a1,a2,a3,a4,a6) q) = p /\
            ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)
             (ec_neg(f,a1,a2,a3,a4,a6) p) = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                 `q:(A#A)option`] NFR_GROUP_MUL_SUB) THEN
  ASM_SMT_TAC[ABELIAN_EC_GROUP; IN; EC_GROUP_CURVE]);;

let NFR_EC_REDUCE_ADD_FILT = prove
 (`!k:A ring P a b c Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2 /\
        nf_ec_filt k P 1 Q1 /\ ~nf_ec_filt k P 1 Q2
        ==> nf_ec_reduce k P (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2) =
            nf_ec_reduce k P Q2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NFR_EC_REDUCE_GROUPS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`; `Q1:(A#A)option`; `Q2:(A#A)option`]
    NFR_EC_ADD_SUB) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  ABBREV_TAC `R = ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 (Q2:(A#A)option)` THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_0 k,a,ring_0 k,b,c) R /\
    ec_curve(k,ring_0 k,a,ring_0 k,b,c)
     (ec_neg(k,ring_0 k,a,ring_0 k,b,c) Q1) /\
    ec_curve(k,ring_0 k,a,ring_0 k,b,c)
     (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (Q2:(A#A)option))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~nf_ec_filt k P 1 (R:(A#A)option)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NF_EC_FILT_ADD; NF_EC_FILT_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~nf_ec_filt k P 1
     (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (Q2:(A#A)option))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NF_EC_FILT_NEG; EC_NEG_NEG; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`;
                 `ec_neg(k:A ring,ring_0 k,a,ring_0 k,b,c) Q2`]
    NFR_EC_REDUCE_ADD_NONFILT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q1:(A#A)option`] NF_EC_REDUCE_EQ_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NF_EC_REDUCE_NEG; NFV_PINT_CLOSED; NF_RESIDUE_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`; `ring_0 k:A`;
                 `b:A`; `c:A`; `R:(A#A)option`] NF_EC_REDUCE_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`; `ring_0 k:A`;
                 `b:A`; `c:A`; `Q2:(A#A)option`] NF_EC_REDUCE_CURVE) THEN
  ASM_SIMP_TAC[NFV_PINT_CLOSED; NF_RESIDUE_0] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL NFR_EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `H = ec_group(nf_residue_field k P,
                           ring_0(nf_residue_field k P),nf_residue k P a,
                           ring_0(nf_residue_field k P),nf_residue k P b,
                           nf_residue k P (c:A))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`H:(((A->bool)#(A->bool))option)group`;
                 `nf_ec_reduce k P (R:(A#A)option)`;
                 `nf_ec_reduce k P (Q2:(A#A)option)`] GROUP_DIV_EQ_ID) THEN
  ASM_SIMP_TAC[group_div; IN]);;

let NF_EC_REDUCE_ADD = prove
 (`!k:A ring P a b c Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2
        ==> nf_ec_reduce k P (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2) =
            ec_add(nf_residue_field k P,
                   ring_0(nf_residue_field k P),nf_residue k P a,
                   ring_0(nf_residue_field k P),nf_residue k P b,
                   nf_residue k P c)
                  (nf_ec_reduce k P Q1) (nf_ec_reduce k P Q2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 (Q2:(A#A)option)`]
    NF_EC_REDUCE_EQ_NONE) THEN
  ASM_SMT_TAC[NF_EC_REDUCE_EQ_NONE; NF_EC_FILT_ADD; ec_add;
    NFR_EC_REDUCE_ADD_FILT; EC_ADD_SYM; RING_0; NFR_EC_REDUCE_ADD_NONFILT;
      EC_CURVE_ADD; NUMBER_FIELD_IMP_FIELD]);;

let NF_EC_REDUCE_GROUP_HOMOMORPHISM = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c))
        ==> group_homomorphism
             (ec_group(k,ring_0 k,a,ring_0 k,b,c),
              ec_group(nf_residue_field k P,
                       ring_0(nf_residue_field k P),nf_residue k P a,
                       ring_0(nf_residue_field k P),nf_residue k P b,
                       nf_residue k P c))
             (nf_ec_reduce k P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFR_EC_REDUCE_GROUPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; IN;
    nf_ec_reduce] THEN ASM_SMT_TAC[NF_EC_REDUCE_CURVE;
    NFV_PINT_CLOSED; NF_RESIDUE_0; NF_EC_REDUCE_NEG; NF_EC_REDUCE_ADD]);;

let NF_EC_REDUCE_KERNEL = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c))
        ==> group_kernel
             (ec_group(k,ring_0 k,a,ring_0 k,b,c),
              ec_group(nf_residue_field k P,
                       ring_0(nf_residue_field k P),nf_residue k P a,
                       ring_0(nf_residue_field k P),nf_residue k P b,
                       nf_residue k P c))
             (nf_ec_reduce k P) =
            {Q | ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFR_EC_REDUCE_GROUPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[IN; NF_EC_REDUCE_EQ_NONE]);;

(* ------------------------------------------------------------------------- *)
(* The case k = Q and P = pZ: the p-integrality over Q of nagell.ml is the   *)
(* number-field notion above.                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The nonzero prime ideals pZ of O_Q = Z.                                   *)
(* ------------------------------------------------------------------------- *)

let SEX_RAT_IDEAL_NUM = prove
 (`!p n. &n IN ideal_generated (ring_of_integers rational_field) {&p} <=>
         p divides n`,
  ASM_SMT_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED;
    num_divides]);;

let SEX_RAT_PRIME_IDEAL = prove
 (`!p. prime p
       ==> prime_ideal (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p}) /\
           ~(ideal_generated (ring_of_integers rational_field) {&p} =
             {ring_0 rational_field})`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[prime_ideal; proper_ideal; RING_IDEAL_IDEAL_GENERATED; PSUBSET;
      IDEAL_GENERATED_SUBSET] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED;
       RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT; num_divides;
       DIVIDES_ONE; PRIME_1];
      REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD; RING_OF_INTEGERS;
                  RATIONAL_FIELD_CLAUSES] THEN
      ASM_SMT_TAC[REAL_OF_INT_OF_REAL; int_mul_th;
        RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED;
        PRIME_INT_DIVPROD_EQ]];
    ASM_SMT_TAC[IDEAL_GENERATED_EQ_0; RING_OF_INTEGERS;
      RING_OF_INTEGERS_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; INTEGER_CLOSED;
      PRIME_0]]);;

let RAT_PRIME_FACTS = prove
 (`!p. prime p
      ==> prime_ideal (ring_of_integers rational_field) (rat_prime p) /\
          ~(rat_prime p = {ring_0 rational_field}) /\
          ring_char(nf_residue_field rational_field (rat_prime p)) = p /\
          ramification_index (integer_ring,ring_of_integers rational_field)
            (ring_of_int rational_field) (rat_prime p) = 1 /\
          (!a. real_of_int a IN rat_prime p <=> &p divides a)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SEX_RAT_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[rat_prime;
    RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED] THEN
  SUBGOAL_THEN `ring_of_num (ring_of_integers rational_field) p IN
                ideal_generated (ring_of_integers rational_field) {&p}`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_OPS; SEX_RAT_IDEAL_NUM;
                DIVIDES_REFL];
    ALL_TAC] THEN
  ASM_SMT_TAC[nf_residue_field; RING_OF_NUM_IN_PRIME_IDEAL;
    RAMIFICATION_INDEX_PRIME; RING_OF_INTEGERS; RATIONAL_FIELD_OPS;
    IDEAL_VALUATION_PRIME; DEDEKIND_RING_OF_INTEGERS;
    NUMBER_FIELD_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The bridge for p-integrality.                                             *)
(* ------------------------------------------------------------------------- *)

let RAT_PINT_NF = prove
 (`!p x. prime p
         ==> (rat_pint p x <=> nf_pint rational_field (rat_prime p) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RAT_PRIME_FACTS) THEN
  EQ_TAC THENL
   [REWRITE_TAC[rat_pint; LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `real_of_int n`]
      NF_PINT_UNIT) THEN
    MP_TAC(ISPECL [`rational_field`; `rat_prime p`] NFV_PINT_CLOSED) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD; NFV_PMULT_ONE_INTEGER;
      RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT;
      RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; real_div];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `x:real`]
      NF_PINT_REPRESENTATION) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD;
                    RING_OF_INTEGERS_RATIONAL_FIELD;
                      RATIONAL_FIELD_CLAUSES;
                    INTEGER_AS_REAL_OF_INT] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real`
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:int`)
        (CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:int`) STRIP_ASSUME_TAC)))) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    REWRITE_TAC[rat_pint] THEN MAP_EVERY EXISTS_TAC [`m:int`; `n:int`] THEN
    SUBGOAL_THEN `~((&p:int) divides n)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `~(real_of_int n = &0)` MP_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
      ASM_MESON_TAC[INT_DIVIDES_0];
      UNDISCH_TAC `real_of_int n * x = real_of_int m` THEN
      CONV_TAC REAL_FIELD]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfreduce_iface;;
type_invention_error := ellport_nfreduce_tie;;
