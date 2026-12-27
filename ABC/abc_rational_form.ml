(* ========================================================================= *)
(* Factorized expressions for the three entries of a triple: integer         *)
(* polynomial factors g l x (entry l < 3, exponent index x < E, exponent     *)
(* abc_rational_pow_idx x = x + 1) with degree budgets n l x and a global    *)
(* budget K; the entry polynomials (abc_rational_form_a), the degree         *)
(* budgets of the entries (abc_rational_form_k), the multiplicity budgets    *)
(* (abc_rational_quota, abc_rational_quota_prime), the substitution budget   *)
(* (abc_rational_form_mu), the products h (abc_rational_form_h) with their   *)
(* degree budget (abc_rational_form_deg_h), the complementary degree budget  *)
(* (abc_rational_form_l), the probe rows (abc_rational_form_row: a block of  *)
(* monomials for each entry) and the integral probes (abc_rational_form_s:   *)
(* Taylor coefficients at a label point of h times a row monomial).          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials as in Tensor/tr_shared_mv_polynomial_coefficient.ml over    *)
(*   integer_ring in variables of a type V: the polynomials of               *)
(*   poly_ring integer_ring vs for a variable set vs:V->bool (the ring       *)
(*   operations do not depend on vs, so the definitions use                  *)
(*   poly_ring integer_ring (:V)). The total degree is poly_deg.             *)
(* - The exponent indices and the entries are numbers x < E, l < 3.          *)
(*   abc_rational_pow_idx x = x + 1 has no argument E.                       *)
(* - A form is a record of the new type (V)abc_rational_form,                *)
(*     abc_rational_form_mk g n K,                                           *)
(*   with accessors abc_rational_form_g (g:num->num->(V->num)->int),         *)
(*   abc_rational_form_n and abc_rational_form_big_k (the global budget K;   *)
(*   abc_rational_form_k is the degree budget k of an entry), and the        *)
(*   validity predicate abc_rational_form vs E Fm (the factors lie in        *)
(*   poly_ring integer_ring vs, their degrees are within the budgets n, and  *)
(*   the weighted sums of the budgets are within K). E is an explicit        *)
(*   argument of the functions that need it.                                 *)
(* - The variables for a form and for the parameter T are Fm and Td (F and T *)
(*   are HOL constants).                                                     *)
(* - The floor and the ceiling to natural numbers are abc_nat_floor and      *)
(*   abc_nat_ceil of ABC/abc_basic.ml (the floor of a negative real is 0).   *)
(* - The monomials of degree at most d are tr_poly_action_mon vs d of        *)
(*   Tensor/tr_shared_poly_action_defs.ml, the set of monomials m:V->num     *)
(*   with support in vs and degree at most d. The probe rows are the set     *)
(*   abc_rational_form_row vs E Fm eps Td J of pairs (l,m) of type           *)
(*   num#(V->num). The integral probe abc_rational_form_s E Fm eps Td J z l  *)
(*   is a function of r:num#(V->num) and j:V->num, a matrix with rows in the *)
(*   probe rows and columns in tr_poly_action_mon vs J (the values there     *)
(*   matter); the translation by z is                                        *)
(*   tr_mv_polynomial_translate integer_ring z                               *)
(*   (Tensor/tr_shared_mv_polynomial_hasse.ml), the row monomial is          *)
(*   tr_mv_polynomial_monomial integer_ring m (&1), and the coefficient at j *)
(*   is the application to j.                                                *)
(* Priority: num (degrees and budgets; mu is real).                          *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
needs "Tensor/tr_shared_mv_polynomial_hasse.ml";;
needs "Tensor/tr_poly_action_defs.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Exponent indices.                                                         *)
(* ------------------------------------------------------------------------- *)

let abc_rational_pow_idx = new_definition
 `abc_rational_pow_idx (x:num) = x + 1`;;

let ABC_RATIONAL_POW_IDX_POS = prove
 (`!x. 0 < abc_rational_pow_idx x`,
  REWRITE_TAC[abc_rational_pow_idx] THEN ARITH_TAC);;

let ABC_RATIONAL_POW_IDX_LE = prove
 (`!E x. x < E ==> abc_rational_pow_idx x <= E`,
  REWRITE_TAC[abc_rational_pow_idx] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Forms.                                                                    *)
(* ------------------------------------------------------------------------- *)

let abc_rational_form_INDUCT,abc_rational_form_RECURSION = define_type
 "abc_rational_form =
    abc_rational_form_mk (num->num->(V->num)->int) (num->num->num) num";;

let abc_rational_form_g = define
 `abc_rational_form_g (abc_rational_form_mk (g:num->num->(V->num)->int) n K) =
  g`;;

let abc_rational_form_n = define
 `abc_rational_form_n (abc_rational_form_mk (g:num->num->(V->num)->int) n K) =
  n`;;

let abc_rational_form_big_k = define
 `abc_rational_form_big_k
    (abc_rational_form_mk (g:num->num->(V->num)->int) n K) = K`;;

let abc_rational_form = new_definition
 `abc_rational_form (vs:V->bool) (E:num) (Fm:(V)abc_rational_form) <=>
    (!l x. l < 3 /\ x < E
           ==> abc_rational_form_g Fm l x IN
               ring_carrier(poly_ring integer_ring vs)) /\
    (!l x. l < 3 /\ x < E
           ==> poly_deg integer_ring (abc_rational_form_g Fm l x) <=
               abc_rational_form_n Fm l x) /\
    (!l. l < 3
         ==> nsum {x | x < E}
               (\x. abc_rational_pow_idx x * abc_rational_form_n Fm l x) <=
             abc_rational_form_big_k Fm)`;;

(* ------------------------------------------------------------------------- *)
(* Multiplicity budgets.                                                     *)
(* ------------------------------------------------------------------------- *)

let abc_rational_quota = new_definition
 `abc_rational_quota (eps:real) (Td:num) (x:num) =
    abc_nat_floor(&Td * ((&(abc_rational_pow_idx x) - &1) / &2 -
                        &2 * eps * &(abc_rational_pow_idx x)))`;;

let abc_rational_quota_prime = new_definition
 `abc_rational_quota_prime (eps:real) (Td:num) (J:num) (x:num) =
    abc_rational_quota eps Td x - 2 * J`;;

(* ------------------------------------------------------------------------- *)
(* The functions of a form.                                                  *)
(* ------------------------------------------------------------------------- *)

let abc_rational_form_a = new_definition
 `abc_rational_form_a (E:num) (Fm:(V)abc_rational_form) (l:num) =
    ring_product (poly_ring integer_ring (:V)) {x | x < E}
      (\x. ring_pow (poly_ring integer_ring (:V)) (abc_rational_form_g Fm l x)
                    (abc_rational_pow_idx x))`;;

let abc_rational_form_k = new_definition
 `abc_rational_form_k (E:num) (Fm:(V)abc_rational_form) (l:num) =
    nsum {x | x < E} (\x. abc_rational_pow_idx x * abc_rational_form_n Fm l x)`;;

let ABC_RATIONAL_FORM_K_LE = prove
 (`!(vs:V->bool) E Fm l.
        abc_rational_form vs E Fm /\ l < 3
        ==> abc_rational_form_k E Fm l <= abc_rational_form_big_k Fm`,
  SIMP_TAC[abc_rational_form; abc_rational_form_k]);;

let abc_rational_form_mu = new_definition
 `abc_rational_form_mu (E:num) (Fm:(V)abc_rational_form) (eps:real) (l:num) =
    if l = 0
    then &(abc_rational_form_big_k Fm) -
         (&(abc_rational_form_big_k Fm) - &(abc_rational_form_k E Fm 0)) *
         (&1 / &2 - eps)
    else &(abc_rational_form_big_k Fm)`;;

let abc_rational_form_h = new_definition
 `abc_rational_form_h (E:num) (Fm:(V)abc_rational_form) (eps:real)
                      (Td:num) (J:num) (l:num) =
    ring_product (poly_ring integer_ring (:V)) {x | x < E}
      (\x. ring_pow (poly_ring integer_ring (:V)) (abc_rational_form_g Fm l x)
                    (abc_rational_quota_prime eps Td J x))`;;

let abc_rational_form_deg_h = new_definition
 `abc_rational_form_deg_h (E:num) (Fm:(V)abc_rational_form) (eps:real)
                          (Td:num) (J:num) (l:num) =
    nsum {x | x < E}
      (\x. abc_rational_quota_prime eps Td J x * abc_rational_form_n Fm l x)`;;

let abc_rational_form_l = new_definition
 `abc_rational_form_l (E:num) (Fm:(V)abc_rational_form) (eps:real)
                      (Td:num) (J:num) (l:num) =
    abc_nat_ceil(abc_rational_form_mu E Fm eps l * &Td -
                 &(abc_rational_form_deg_h E Fm eps Td J l)) + Td`;;

let ABC_RATIONAL_PROBES_H_IN = prove
 (`!(vs:V->bool) E Fm (eps:real) Td J l.
        abc_rational_form vs E Fm /\ l < 3
        ==> abc_rational_form_h E Fm eps Td J l IN
            ring_carrier(poly_ring integer_ring vs)`,
  REWRITE_TAC[abc_rational_form; abc_rational_form_h] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`poly_ring integer_ring (:V)`;
    `\p:(V->num)->int. p IN ring_carrier(poly_ring integer_ring vs)`]
   RING_PRODUCT_CLOSED)) THEN
  ASM_SMT_TAC[RING_1; POLY_RING_CLAUSES; RING_MUL; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Probe rows and integral probes.                                           *)
(* ------------------------------------------------------------------------- *)

let abc_rational_form_row = new_definition
 `abc_rational_form_row (vs:V->bool) (E:num) (Fm:(V)abc_rational_form)
                        (eps:real) (Td:num) (J:num) =
    {(l,m) | l < 3 /\
             m IN tr_poly_action_mon vs (abc_rational_form_l E Fm eps Td J l)}`;;

let abc_rational_form_s = new_definition
 `abc_rational_form_s (E:num) (Fm:(V)abc_rational_form) (eps:real) (Td:num)
                      (J:num) (z:V->int) (l:num) (r:num#(V->num)) (j:V->num) =
    if FST r = l
    then tr_mv_polynomial_translate integer_ring z
           (poly_mul integer_ring (abc_rational_form_h E Fm eps Td J l)
              (tr_mv_polynomial_monomial integer_ring (SND r) (&1))) j
    else &0`;;

(* ------------------------------------------------------------------------- *)
(* The degree of a product of powers over any ring.                          *)
(* ------------------------------------------------------------------------- *)

let ABC_RATIONAL_FORM_DEG_PRODUCT_POW = prove
 (`!(r:A ring) (f:K->(V->num)->A) (q:K->num) (c:K->num) s.
        FINITE s
        ==> (!i. i IN s
                 ==> f i IN ring_carrier(poly_ring r (:V)) /\
                     poly_deg r (f i) <= c i)
            ==> poly_deg r
                  (ring_product (poly_ring r (:V)) s
                     (\i. ring_pow (poly_ring r (:V)) (f i) (q i)))
                <= nsum s (\i. q i * c i)`,
  REPLICATE_TAC 4 GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; poly_1; POLY_DEG_CONST; LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `t:K->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow (poly_ring r (:V)) ((f:K->(V->num)->A) x) (q x) IN
    ring_carrier(poly_ring r (:V))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`; `t:K->bool`;
    `\i. ring_pow (poly_ring r (:V)) ((f:K->(V->num)->A) i) (q i)`]
    RING_PRODUCT) THEN DISCH_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_MUL_LE o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE `(a:num) <= c /\ b <= d ==> x <= a + b ==> x <= c + d`)
    THEN
  ASM_SMT_TAC[LE_TRANS; POLY_DEG_POW_LE; LE_MULT_LCANCEL]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial rings over a subset of the variables: the carrier grows with   *)
(* the set, powers and finite products do not depend on it.                  *)
(* ------------------------------------------------------------------------- *)

let ABC_RATIONAL_PROBES_POLY_UNIV = prove
 (`!(vs:V->bool) p.
        p IN ring_carrier(poly_ring integer_ring vs)
        ==> p IN ring_carrier(poly_ring integer_ring (:V))`,
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN MESON_TAC[]);;

let ABC_RATIONAL_PROBES_CODES_POLY_POW = prove
 (`!(s:V->bool) t (p:(V->num)->int) n.
        ring_pow (poly_ring integer_ring s) p n =
        ring_pow (poly_ring integer_ring t) p n`,
  ASM_SMT_TAC[POLY_RING_CLAUSES]);;

let ABC_RATIONAL_SPLIT_PRODUCT_I = prove
 (`!(r1:A ring) r2 (t:num->bool) G.
        ring_homomorphism(r1,r2) I /\ FINITE t /\
        (!i. i IN t ==> G i IN ring_carrier r1)
        ==> ring_product r2 t G = ring_product r1 t G`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_PRODUCT; I_THM; I_O_ID]);;
