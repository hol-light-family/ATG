(* ========================================================================= *)
(* P-adic levels of products over lists, and the valuation of r / (r + x^2). *)
(*                                                                           *)
(* k is a number field and P a nonzero prime ideal of its ring of integers;  *)
(* nf_pint k P is the set of P-integral elements and nf_pmult k P n the set  *)
(* of elements that are zero or of valuation at least n at P                 *)
(* (Elliptic/nfreduce.ml).                                                   *)
(*                                                                           *)
(* - A product f(x1) ... f(xn) over a list, written                          *)
(*   ITLIST (\x a. ring_mul k (f x) a) l (ring_1 k), is P-integral when all  *)
(*   its factors are (NF_PINT_ITLIST_MUL); it lies in P^n when moreover one  *)
(*   factor does (NF_PMULT_ITLIST_MUL); and it is congruent to 1 modulo P^n  *)
(*   when every factor is (NF_PMULT_ITLIST_MUL_ONE).                         *)
(*                                                                           *)
(* - Let r be an element whose valuation v(r) at P is odd. Then r + x^2 is   *)
(*   not zero for any x, since v(r) and v(x^2) = 2 v(x) differ, and for x    *)
(*   other than 0 the quotient r / (r + x^2) has the valuation               *)
(*   max(0, v(r) - 2 v(x)) (NF_VALUATION_DIV_ADD_SQUARE). Hence the quotient *)
(*   is P-integral for every x, and it lies in P^w when v(r) >= w and x is   *)
(*   not in P (NF_PMULT_DIV_ADD_SQUARE).                                     *)
(*                                                                           *)
(* - For r of valuation w, of any parity, and x in P^m with 2 m > w, the     *)
(*   quotient r / (r + x^2) is congruent to 1 modulo P^(2 m - w)             *)
(*   (NF_PMULT_DIV_ADD_SQUARE_ONE).                                          *)
(*                                                                           *)
(* These are the valuations of the function H_R(X) = R / (R + X^2) of        *)
(* M. Bhargava and A. Burungale, "A Diophantine definition of Z in Q"        *)
(* (arXiv 2611.16130), section 5.2, formula (5.7): for R of odd valuation w  *)
(* a product of values of H_R is P-integral, it is divisible by P^w when one *)
(* of the arguments is not in P, and for w = 1 it is congruent to 1 modulo P *)
(* when all the arguments are in P.                                          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfreduce.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfpmult_iface = !the_interface;;
let ellport_nfpmult_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Congruence to 1 modulo P^n is multiplicative.                             *)
(* ------------------------------------------------------------------------- *)

let NPM_MUL_ONE = prove
 (`!(k:A ring) P n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        nf_pmult k P n (ring_sub k x (ring_1 k)) /\
        nf_pmult k P n (ring_sub k y (ring_1 k))
        ==> nf_pmult k P n (ring_sub k (ring_mul k x y) (ring_1 k))`,
  MATCH_ACCEPT_TAC NF_PMULT_MUL_ONE);;

(* ------------------------------------------------------------------------- *)
(* Products over lists: P-integral factors; one factor in P^n; all factors   *)
(* congruent to 1 modulo P^n.                                                *)
(* ------------------------------------------------------------------------- *)

let NF_PINT_ITLIST_MUL = prove
 (`!(k:A ring) P (f:B->A) l.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!x. MEM x l ==> nf_pint k P (f x))
        ==> nf_pint k P (ITLIST (\x a. ring_mul k (f x) a) l (ring_1 k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  MP_TAC(SPEC_ALL NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 6 (CONJUNCTS th))) THEN
  SPEC_TAC(`l:B list`,`l:B list`) THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; MEM] THEN ASM_MESON_TAC[]);;

let NF_PMULT_ITLIST_MUL = prove
 (`!(k:A ring) P n (f:B->A) l.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!x. MEM x l ==> nf_pint k P (f x)) /\
        (?x. MEM x l /\ nf_pmult k P n (f x))
        ==> nf_pmult k P n (ITLIST (\x a. ring_mul k (f x) a) l (ring_1 k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  SPEC_TAC(`l:B list`,`l:B list`) THEN LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[ITLIST; MEM; NF_PMULT_0; NF_PINT_ITLIST_MUL; NF_PMULT_MUL]);;

let NF_PMULT_ITLIST_MUL_ONE = prove
 (`!(k:A ring) P n (f:B->A) l.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!x. MEM x l
             ==> f x IN ring_carrier k /\
                 nf_pmult k P n (ring_sub k (f x) (ring_1 k)))
        ==> ITLIST (\x a. ring_mul k (f x) a) l (ring_1 k) IN
            ring_carrier k /\
            nf_pmult k P n
              (ring_sub k (ITLIST (\x a. ring_mul k (f x) a) l (ring_1 k))
                          (ring_1 k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  SPEC_TAC(`l:B list`,`l:B list`) THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[ITLIST; MEM; RING_1; RING_SUB_REFL; NF_PMULT_ZERO; RING_MUL;
    NPM_MUL_ONE]);;

(* ------------------------------------------------------------------------- *)
(* A sum of two elements of different valuations is not zero and has the     *)
(* smaller valuation.                                                        *)
(* ------------------------------------------------------------------------- *)

let NPM_VALUATION_ADD_STRICT = prove
 (`!(k:A ring) P x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN ring_carrier k /\
        dedekind_valuation (ring_of_integers k,k) I P x <
        dedekind_valuation (ring_of_integers k,k) I P y
        ==> ~(ring_add k x y = ring_0 k) /\
            ~(ring_add k y x = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_add k x y) =
            dedekind_valuation (ring_of_integers k,k) I P x /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_add k y x) =
            dedekind_valuation (ring_of_integers k,k) I P x`,
  ASM_SMT_TAC[RING_ADD_SYM; RING_ADD_EQ_0; NUMBER_FIELD_VALUATION_NEG;
    NUMBER_FIELD_VALUATION_ADD_STRICT]);;

(* ------------------------------------------------------------------------- *)
(* The quotient r / (r + x^2) for r of odd valuation.                        *)
(* ------------------------------------------------------------------------- *)

let NF_VALUATION_DIV_ADD_SQUARE = prove
 (`!(k:A ring) P r x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        r IN ring_carrier k /\ ~(r = ring_0 k) /\
        ~((&2:int) divides
          dedekind_valuation (ring_of_integers k,k) I P r) /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ~(ring_add k r (ring_pow k x 2) = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_div k r (ring_add k r (ring_pow k x 2))) =
            max (&0)
                (dedekind_valuation (ring_of_integers k,k) I P r -
                 &2 * dedekind_valuation (ring_of_integers k,k) I P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_pow k (x:A) 2 IN ring_carrier k /\
    ~(ring_pow k x 2 = ring_0 k) /\
    dedekind_valuation (ring_of_integers k,k) I P (ring_pow k x 2) =
    &2 * dedekind_valuation (ring_of_integers k,k) I P x`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; NUMBER_FIELD_VALUATION_POW];
    ALL_TAC] THEN
  SPEC_TAC(`ring_pow k (x:A) 2`,`s:A`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers k,k) I P (r:A) <
    dedekind_valuation (ring_of_integers k,k) I P (s:A) \/
    dedekind_valuation (ring_of_integers k,k) I P (s:A) <
    dedekind_valuation (ring_of_integers k,k) I P (r:A)`
  MP_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `~(a:int = b) ==> a < b \/ b < a`) THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~((&2:int) divides
        dedekind_valuation (ring_of_integers k,k) I P (r:A))` THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`dedekind_valuation (ring_of_integers k,k) I P (x:A)`,
             `a:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[NPM_VALUATION_ADD_STRICT; NUMBER_FIELD_VALUATION_DIV;
    RING_ADD]);;

let NF_PMULT_DIV_ADD_SQUARE = prove
 (`!(k:A ring) P r x w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        r IN ring_carrier k /\ ~(r = ring_0 k) /\
        ~((&2:int) divides
          dedekind_valuation (ring_of_integers k,k) I P r) /\
        x IN ring_carrier k
        ==> ~(ring_add k r (ring_pow k x 2) = ring_0 k) /\
            nf_pint k P (ring_div k r (ring_add k r (ring_pow k x 2))) /\
            (&w <= dedekind_valuation (ring_of_integers k,k) I P r /\
             ~nf_pmult k P 1 x
             ==> nf_pmult k P w
                   (ring_div k r (ring_add k r (ring_pow k x 2))))`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; RING_POW_ZERO; RING_ADD_RZERO; ring_div;
    FIELD_MUL_RINV; NFV_PINT_CLOSED; NF_VALUATION_DIV_ADD_SQUARE; nf_pint;
    nf_pmult; RING_DIV; RING_ADD; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The quotient is congruent to 1 when x^2 has larger valuation than r.      *)
(* ------------------------------------------------------------------------- *)

let NPM_FIELD_RATIO = prove
 (`!(f:A ring) r s.
        field f /\ r IN ring_carrier f /\ s IN ring_carrier f /\
        ~(ring_add f r s = ring_0 f)
        ==> ring_sub f (ring_div f r (ring_add f r s)) (ring_1 f) =
            ring_neg f (ring_div f s (ring_add f r s))`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let NF_PMULT_DIV_ADD_SQUARE_ONE = prove
 (`!(k:A ring) P r x w m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        r IN ring_carrier k /\ ~(r = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P r = &w /\
        w < 2 * m /\ nf_pmult k P m x
        ==> ~(ring_add k r (ring_pow k x 2) = ring_0 k) /\
            nf_pmult k P (2 * m - w)
              (ring_sub k (ring_div k r (ring_add k r (ring_pow k x 2)))
                          (ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_SMT_TAC[RING_POW_ZERO; RING_ADD_RZERO; ring_div;
     FIELD_MUL_RINV; RING_SUB_REFL; RING_1; NF_PMULT_ZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[nf_pmult; RING_POW; FIELD_POW_EQ_0; NUMBER_FIELD_VALUATION_POW;
    NPM_VALUATION_ADD_STRICT; NPM_FIELD_RATIO; NF_PMULT_NEG; RING_DIV;
    RING_ADD; NUMBER_FIELD_VALUATION_DIV]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfpmult_iface;;
type_invention_error := ellport_nfpmult_tie;;
