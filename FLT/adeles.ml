(* ========================================================================= *)
(* The finite adeles and ideles of a Dedekind domain. For a Dedekind domain  *)
(* r with nonzero primes P, the completions O_P = adic_completion_ring r P   *)
(* and K_P = fraction_ring O_P (FLT/localfield.ml) give finite_adele_ring    *)
(* r, the restricted product of the K_P with respect to the O_P              *)
(* (Library/ringtheory.ml), and its subring integral_finite_adeles r,        *)
(* the product of the O_P (Neukirch, Algebraic Number Theory, ch. VI,        *)
(* section 1). The ring depends only on r. A field of fractions k of r along *)
(* h enters only through the diagonal map finite_adele_map (r,k) h, a ring   *)
(* homomorphism into the finite adeles (RING_HOMOMORPHISM_FINITE_ADELE_MAP), *)
(* under which k meets the integral adeles in r (FINITE_ADELE_MAP_INTEGRAL). *)
(* Every finite adele becomes integral after                                 *)
(* multiplication by some nonzero d IN r (FINITE_ADELE_DENOMINATOR), and     *)
(* differs from the image of some x IN k by an integral adele                *)
(* (FINITE_ADELE_APPROXIMATION), by the approximation theorem for Dedekind   *)
(* domains (DEDEKIND_VALUATION_STRONG_APPROXIMATION). In the algebraic sense *)
(* k is dense in the finite adeles (FINITE_ADELE_MAP_DENSE) and r in the     *)
(* integral adeles (INTEGRAL_FINITE_ADELES_APPROXIMATION).                   *)
(*                                                                           *)
(* The finite ideles are the units of the finite adeles, the restricted      *)
(* product of the K_P^* with respect to the O_P^*                            *)
(* (UNIT_GROUP_FINITE_ADELE_RING). The valuations finite_adele_valuation r P *)
(* a of an idele form its content, a divisor whose kernel is the unit group  *)
(* of the integral adeles (FINITE_ADELE_VALUATION_EQ_0), and the class of    *)
(* the content is a homomorphism finite_idele_class onto the class group     *)
(* (GROUP_EPIMORPHISM_FINITE_IDELE_CLASS) with kernel the products of        *)
(* principal ideles and integral units (FINITE_IDELE_CLASS_EQ_ID; Neukirch,  *)
(* ch. VI, (1.3)).                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 48 of the 54 theorems of this file are kept.  *)

needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "FLT/localfield.ml";;

(* ------------------------------------------------------------------------- *)
(* The finite adeles of a Dedekind domain. The finite places of a Dedekind   *)
(* domain r are its nonzero primes P. At each of them the completion O_P =   *)
(* adic_completion_ring r P (FLT/localfield.ml) is a complete DVR with       *)
(* fraction field K_P = fraction_ring O_P, and O_P sits in K_P as the image  *)
(* of ring_fractionate, a subring (SUBRING_ADIC_COMPLETION_INTEGERS).        *)
(* finite_adele_ring r is the restricted product of the K_P with respect to  *)
(* the O_P (FINITE_ADELE_RING), and integral_finite_adeles r, the product of *)
(* the O_P, is a subring of it (INTEGRAL_FINITE_ADELES_SUBRING); neither     *)
(* depends on a field of fractions.                                          *)
(*                                                                           *)
(* For a field of fractions k of r along h, finite_adele_map (r,k) h sends x *)
(* to the family of its images theta_P x in the K_P, theta_P being the       *)
(* embedding fraction_field_map of DEDEKIND_ADIC_COMPLETION_FIELD. theta_P x *)
(* lies in O_P iff x = 0 or v_P(x) >= 0                                      *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL), and v_P(x) = 0 for almost all  *)
(* P (DEDEKIND_VALUATION_FINITE), so the map is a ring homomorphism into the *)
(* finite adeles (RING_HOMOMORPHISM_FINITE_ADELE_MAP). By                    *)
(* DEDEKIND_VALUATION_INTEGRAL, x is integral at every P iff it comes from r *)
(* (FINITE_ADELE_MAP_INTEGRAL): k meets the integral adeles in r.            *)
(* ------------------------------------------------------------------------- *)

let finite_adele_ring = new_definition
 `finite_adele_ring (r:A ring) =
        restricted_product_ring {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. fraction_ring(adic_completion_ring r P))
         (\P. IMAGE (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a})
                    (ring_carrier(adic_completion_ring r P)))`;;

let integral_finite_adeles = new_definition
 `integral_finite_adeles (r:A ring) =
        cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. IMAGE (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a})
                    (ring_carrier(adic_completion_ring r P)))`;;

let finite_adele_map = new_definition
 `finite_adele_map (r:A ring,k:B ring) (h:A->B) x =
        RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. fraction_field_map (r,k) h
               (fraction_ring(adic_completion_ring r P))
               (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a} o
                adic_completion_ring_map r P) x)`;;

(* The type of a finite adele (an element of finite_adele_ring r).           *)
new_type_abbrev("finite_adele",`:(A->bool)->adic_number`);;

let SUBRING_ADIC_COMPLETION_INTEGERS = prove
 (`!r P:A->bool.
        IMAGE (ring_fractionate (adic_completion_ring r P)
                {a | ring_regular (adic_completion_ring r P) a})
              (ring_carrier(adic_completion_ring r P)) subring_of
        fraction_ring(adic_completion_ring r P)`,
  ASM_SMT_TAC[SUBRING_OF_HOMOMORPHIC_IMAGE; CARRIER_SUBRING_OF;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE]);;

let FINITE_ADELE_RING = prove
 (`(!r:A ring.
        ring_carrier(finite_adele_ring r) =
        {x | x IN cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
                  (\P. ring_carrier(fraction_ring(adic_completion_ring r P))) /\
             FINITE
              {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                   ~(x P IN
                     IMAGE (ring_fractionate (adic_completion_ring r P)
                             {a | ring_regular (adic_completion_ring r P) a})
                           (ring_carrier(adic_completion_ring r P)))}}) /\
   (!r:A ring.
        ring_0(finite_adele_ring r) =
        RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. ring_0(fraction_ring(adic_completion_ring r P)))) /\
   (!r:A ring.
        ring_1(finite_adele_ring r) =
        RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. ring_1(fraction_ring(adic_completion_ring r P)))) /\
   (!r:A ring.
        ring_neg(finite_adele_ring r) =
        \x. RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
             (\P. ring_neg(fraction_ring(adic_completion_ring r P)) (x P))) /\
   (!r:A ring.
        ring_add(finite_adele_ring r) =
        \x y. RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
               (\P. ring_add(fraction_ring(adic_completion_ring r P))
                     (x P) (y P))) /\
   (!r:A ring.
        ring_mul(finite_adele_ring r) =
        \x y. RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
               (\P. ring_mul(fraction_ring(adic_completion_ring r P))
                     (x P) (y P)))`,
  SIMP_TAC[finite_adele_ring; RESTRICTED_PRODUCT_RING;
    SUBRING_ADIC_COMPLETION_INTEGERS; IN_ELIM_THM; CONJ_ASSOC]);;

let INTEGRAL_FINITE_ADELES_SUBRING = prove
 (`!r:A ring. integral_finite_adeles r subring_of finite_adele_ring r`,
  ASM_SIMP_TAC[finite_adele_ring; integral_finite_adeles;
    CARTESIAN_PRODUCT_SUBRING_OF_RESTRICTED_PRODUCT_RING;
    SUBRING_ADIC_COMPLETION_INTEGERS; SUBSET_REFL; EMPTY_GSPEC; FINITE_EMPTY]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL = prove
 (`!r k (h:A->B) P x.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        field_of_fractions (r,k) h /\ x IN ring_carrier k
        ==> (fraction_field_map (r,k) h
              (fraction_ring(adic_completion_ring r P))
              (ring_fractionate (adic_completion_ring r P)
                {a | ring_regular (adic_completion_ring r P) a} o
               adic_completion_ring_map r P) x IN
             IMAGE (ring_fractionate (adic_completion_ring r P)
                     {a | ring_regular (adic_completion_ring r P) a})
                   (ring_carrier(adic_completion_ring r P)) <=>
             x = ring_0 k \/ &0 <= dedekind_valuation (r,k) h P x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
      {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
      (IMAGE (adic_completion_ring_map r P) (P:A->bool))`]
   DVR_DEDEKIND_VALUATION) THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
               DEDEKIND_IMP_INTEGRAL_DOMAIN; DEDEKIND_ADIC_COMPLETION] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD_VALUATION) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0]);;

let RING_HOMOMORPHISM_FINITE_ADELE_MAP = prove
 (`!r k (h:A->B).
        dedekind_domain r /\ field_of_fractions (r,k) h
        ==> ring_homomorphism(k,finite_adele_ring r)
                             (finite_adele_map (r,k) h)`,
  REPEAT STRIP_TAC THEN SIMP_TAC[finite_adele_ring;
    RING_HOMOMORPHISM_RESTRICTED_PRODUCT_COMPONENTWISE;
    SUBRING_ADIC_COMPLETION_INTEGERS; finite_adele_map; SUBSET; FORALL_IN_IMAGE;
    RESTRICTION_IN_EXTENSIONAL; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; ETA_AX;
      DEDEKIND_ADIC_COMPLETION_FIELD; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_CASES_TAC `x = ring_0 k:B` THENL
     [EXISTS_TAC `{}:(A->bool)->bool`;
      EXISTS_TAC
       `{P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
             ~(dedekind_valuation (r,k) (h:A->B) P x = &0)}`] THEN
    ASM_SIMP_TAC[FINITE_EMPTY; DEDEKIND_VALUATION_FINITE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_0;
                 DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL] THEN
    INT_ARITH_TAC]);;

let FINITE_ADELE_MAP_INTEGRAL = prove
 (`!r k (h:A->B) x.
        dedekind_domain r /\ field_of_fractions (r,k) h /\ x IN ring_carrier k
        ==> (finite_adele_map (r,k) h x IN integral_finite_adeles r <=>
             x IN IMAGE h (ring_carrier r))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[integral_finite_adeles; finite_adele_map;
    RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM;
    DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL] THEN
  ASM_CASES_TAC `x = ring_0 k:B` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SMT_TAC[IN_IMAGE; RING_0; field_of_fractions;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_0];
    ASM_SIMP_TAC[DEDEKIND_VALUATION_INTEGRAL]]);;

(* ------------------------------------------------------------------------- *)
(* Local approximation. Every element of K_P differs from some theta_P y, y  *)
(* IN k, by an element of O_P (DEDEKIND_ADIC_COMPLETION_FIELD_APPROX, the    *)
(* case n = 0 of the density theorem DEDEKIND_ADIC_COMPLETION_FIELD_DENSE),  *)
(* and subtraction in the finite adeles is componentwise                     *)
(* (FINITE_ADELE_RING_SUB); so are 0, 1, sums and products, read at a        *)
(* nonzero prime (FINITE_ADELE_RING_EVAL, FINITE_ADELE_RING_COMPONENTS).     *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_RING_SUB = prove
 (`!r:A ring.
        ring_sub(finite_adele_ring r) =
        \x y. RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
               (\P. ring_sub(fraction_ring(adic_completion_ring r P))
                     (x P) (y P))`,
  ASM_SIMP_TAC[FUN_EQ_THM; ring_sub; FINITE_ADELE_RING; RESTRICTION]);;

let FINITE_ADELE_RING_EVAL = prove
 (`!(r:A ring) P x y.
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> ring_0 (finite_adele_ring r) P =
            ring_0 (fraction_ring(adic_completion_ring r P)) /\
            ring_1 (finite_adele_ring r) P =
            ring_1 (fraction_ring(adic_completion_ring r P)) /\
            ring_add (finite_adele_ring r) x y P =
            ring_add (fraction_ring(adic_completion_ring r P)) (x P) (y P) /\
            ring_mul (finite_adele_ring r) x y P =
            ring_mul (fraction_ring(adic_completion_ring r P)) (x P) (y P)`,
  ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM]);;

let FINITE_ADELE_RING_COMPONENTS = prove
 (`!(r:A ring) P (a:finite_adele) b.
     prime_ideal r P /\ ~(P = {ring_0 r})
     ==> ring_mul (finite_adele_ring r) a b P =
         ring_mul (fraction_ring(adic_completion_ring r P)) (a P) (b P) /\
         ring_sub (finite_adele_ring r) a b P =
         ring_sub (fraction_ring(adic_completion_ring r P)) (a P) (b P) /\
         ring_1 (finite_adele_ring r) P =
         ring_1 (fraction_ring(adic_completion_ring r P)) /\
         ring_0 (finite_adele_ring r) P =
         ring_0 (fraction_ring(adic_completion_ring r P))`,
  ASM_SIMP_TAC[FINITE_ADELE_RING; FINITE_ADELE_RING_SUB; RESTRICTION;
    IN_ELIM_THM]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_APPROX = prove
 (`!r k (h:A->B) P z.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        field_of_fractions (r,k) h /\
        z IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> ?y. y IN ring_carrier k /\
                ring_sub (fraction_ring(adic_completion_ring r P)) z
                 (fraction_field_map (r,k) h
                   (fraction_ring(adic_completion_ring r P))
                   (ring_fractionate (adic_completion_ring r P)
                     {a | ring_regular (adic_completion_ring r P) a} o
                    adic_completion_ring_map r P) y) IN
                IMAGE (ring_fractionate (adic_completion_ring r P)
                        {a | ring_regular (adic_completion_ring r P) a})
                      (ring_carrier(adic_completion_ring r P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`;
                 `z:adic_number`; `0`]
    DEDEKIND_ADIC_COMPLETION_FIELD_DENSE) THEN
  ASM_SIMP_TAC[IDEAL_POW_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `t:num->A->bool`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
    RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_RULE `ring_sub r (ring_add r y z) y = z:A`; IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Approximation. Distinct nonzero primes of a Dedekind domain are maximal   *)
(* and comaximal, so their powers are comaximal and the Chinese remainder    *)
(* theorem solves congruences modulo powers of finitely many of them         *)
(* (DEDEKIND_CHINESE_REMAINDER): r maps onto the product of the r/P^n over   *)
(* finitely many P. With a common denominator this gives the approximation   *)
(* theorem for Dedekind domains (DEDEKIND_VALUATION_STRONG_APPROXIMATION):   *)
(* given y_P IN k and exponents e_P at finitely many primes P, some x IN k   *)
(* has v_P(x - y_P) >= e_P (or x = y_P) at those P and is integral at every  *)
(* other prime. If c is a common denominator, c y_P = b_P with b_P IN r, the *)
(* Chinese remainder theorem gives z IN r with z == b_P modulo P^(v_P(c) +   *)
(* e_P) at the given P and z == 0 modulo P^(v_P(c)) at the finitely many     *)
(* other primes containing c, and x = z / c works.                           *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_CHINESE_REMAINDER = prove
 (`!r s (n:(A->bool)->num) (a:(A->bool)->A).
        dedekind_domain r /\ FINITE s /\
        (!P. P IN s ==> prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        a P IN ring_carrier r)
        ==> ?x. x IN ring_carrier r /\
                !P. P IN s ==> ring_sub r x (a P) IN ideal_pow r P (n P)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CHINESE_REMAINDER_IDEALS THEN
  ASM_SMT_TAC[RING_IDEAL_IDEAL_POW; pairwise; COMAXIMAL_IDEAL_POW;
    PRIME_IMP_RING_IDEAL; DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL;
    MAXIMAL_IDEAL_COMAXIMAL; DEDEKIND_KRULL_DIMENSION_ONE]);;

let DEDEKIND_VALUATION_STRONG_APPROXIMATION = prove
 (`!r k (h:A->B) s (y:(A->bool)->B) (e:(A->bool)->num).
        dedekind_domain r /\ field_of_fractions (r,k) h /\ FINITE s /\
        (!P. P IN s ==> prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        y P IN ring_carrier k)
        ==> ?x. x IN ring_carrier k /\
                (!P. P IN s
                     ==> ring_sub k x (y P) = ring_0 k \/
                         &(e P) <= dedekind_valuation (r,k) h P
                                    (ring_sub k x (y P))) /\
                (!P. prime_ideal r P /\ ~(P = {ring_0 r}) /\ ~(P IN s)
                     ==> x = ring_0 k \/
                         &0 <= dedekind_valuation (r,k) h P x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `y:(A->bool)->B`;
                 `s:(A->bool)->bool`] FRACTION_FIELD_COMMON_DENOMINATOR) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `b:(A->bool)->A` THEN DISCH_THEN(LABEL_TAC "b") THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier k /\ ~(h c = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
             ~(dedekind_valuation (r,k) (h:A->B) P (h c) = &0)}` THEN
  SUBGOAL_THEN `FINITE(t:(A->bool)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_VALUATION_FINITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(s:(A->bool)->bool) UNION t`;
    `\P. ideal_valuation r P (ideal_generated r {c:A}) +
         (e:(A->bool)->num) P`;
    `\P. if P IN s then (b:(A->bool)->A) P else ring_0 r`]
   DEDEKIND_CHINESE_REMAINDER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; IN_UNION] THEN
    X_GEN_TAC `P:A->bool` THEN EXPAND_TAC "t" THEN
    ASM_SMT_TAC[RING_0];
    REWRITE_TAC[IN_UNION] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "z")))] THEN
  EXISTS_TAC `ring_mul k (ring_inv k ((h:A->B) c)) (h z)` THEN
  SUBGOAL_THEN
   `ring_inv k ((h:A->B) c) IN ring_carrier k /\
    ring_mul k (ring_inv k (h c)) (h c) = ring_1 k /\
    (h:A->B) z IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; FIELD_MUL_LINV; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `ring_mul k ((h:A->B) c) (ring_mul k (ring_inv k (h c)) (h z)) = h z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC `x = ring_mul k (ring_inv k ((h:A->B) c)) (h z)` THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THENL
   [USE_THEN "s" (STRIP_ASSUME_TAC o C MP (ASSUME `(P:A->bool) IN s`) o
                  SPEC `P:A->bool`) THEN
    USE_THEN "b" (STRIP_ASSUME_TAC o C MP (ASSUME `(P:A->bool) IN s`) o
                  SPEC `P:A->bool`) THEN
    USE_THEN "z" (ASSUME_TAC o REWRITE_RULE[ASSUME `(P:A->bool) IN s`] o
                  C MP (DISJ1 (ASSUME `(P:A->bool) IN s`) `(P:A->bool) IN t`) o
                  SPEC `P:A->bool`) THEN
    ASM_CASES_TAC `ring_sub r z ((b:(A->bool)->A) P) = ring_0 r` THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; FIELD_MUL_EQ_0; RING_SUB;
        RING_SUB_LDISTRIB; RING_HOMOMORPHISM_SUB];
      DISJ2_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`;
                     `ring_sub k x ((y:(A->bool)->B) P)`;
                     `ring_sub r z ((b:(A->bool)->A) P)`; `c:A`]
        DEDEKIND_VALUATION) THEN
      ASM_SMT_TAC[DEDEKIND_IN_IDEAL_POW_VALUATION; RING_SUB; RING_SUB_LDISTRIB;
        RING_HOMOMORPHISM_SUB]];
    ASM_CASES_TAC `z = ring_0 r:A` THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; FIELD_MUL_EQ_0];
      DISJ2_TAC] THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION] THEN
    ASM_CASES_TAC `(P:A->bool) IN t` THENL
     [ASM_SMT_TAC[RING_SUB_RZERO; DEDEKIND_IN_IDEAL_POW_VALUATION];
      UNDISCH_TAC `~((P:A->bool) IN t)` THEN EXPAND_TAC "t" THEN
      ASM_SIMP_TAC[IN_ELIM_THM; DEDEKIND_VALUATION_IMAGE] THEN
      INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Density. In a DVR R with maximal ideal m and fraction field K, the image  *)
(* of m^n in K consists of the y with y = 0 or v_m(y) >= n                   *)
(* (DVR_DEDEKIND_VALUATION_IDEAL_POW, extending DVR_DEDEKIND_VALUATION, its  *)
(* case n = 0). So theta_P x lies in the image of m_P^n iff x = 0 or v_P(x)  *)
(* >= n (DEDEKIND_ADIC_COMPLETION_FIELD_IDEAL_POW). With the density theorem *)
(* at precision n and the approximation theorem with exponents n, k is dense *)
(* in the finite adeles in an algebraic form: for a finite adele a, a finite *)
(* set S of primes and n, some x IN k makes a - x integral everywhere and in *)
(* the image of m_P^n at each P IN S (FINITE_ADELE_MAP_DENSE). With S empty, *)
(* every finite adele a is the image of some x IN k plus an integral adele   *)
(* (FINITE_ADELE_APPROXIMATION): the finite adeles are the sum of k and the  *)
(* integral adeles. If d IN r is a nonzero denominator of x, then d a = d (a *)
(* - x) + d x is integral (FINITE_ADELE_DENOMINATOR). For an integral adele  *)
(* a the element x is integral everywhere and so comes from r                *)
(* (FINITE_ADELE_MAP_INTEGRAL, in the field of fractions fraction_ring r): r *)
(* is dense in the integral adeles (INTEGRAL_FINITE_ADELES_APPROXIMATION).   *)
(* Once the topology is in place these give the density of k in A_f and the  *)
(* statement that the integral adeles lie in the closure of r.               *)
(* ------------------------------------------------------------------------- *)

let DVR_DEDEKIND_VALUATION_IDEAL_POW = prove
 (`!R K (g:C->D) m n.
        DVR R /\ maximal_ideal R m /\ field_of_fractions (R,K) g
        ==> IMAGE g (ideal_pow R m n) =
            {y | y IN ring_carrier K /\
                 (y = ring_0 K \/ &n <= dedekind_valuation (R,K) g m y)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `dedekind_domain(R:C ring) /\ prime_ideal R m /\ ~(m = {ring_0 R})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL] THEN
    ASM_MESON_TAC[MAXIMAL_IDEAL_0; DVR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:C ring`; `K:D ring`; `g:C->D`; `m:C->bool`]
    DVR_DEDEKIND_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ideal_pow R m n SUBSET ring_carrier(R:C ring)` ASSUME_TAC
  THENL [MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 (R:C ring) IN ideal_pow R m n /\ (g:C->D)(ring_0 R) = ring_0 K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:D` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; DEDEKIND_VALUATION_IMAGE;
     DEDEKIND_IN_IDEAL_POW_VALUATION];
    STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `y = ring_0 K:D` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:D) IN IMAGE g (ring_carrier(R:C ring))` MP_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && can (find_term ((=) `IMAGE (g:C->D)`))
                                  (lhs(concl th))
        then SUBST1_TAC th else failwith "") THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_INT_ARITH_TAC;
      REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS] THEN
    ASM_SMT_TAC[DEDEKIND_VALUATION_IMAGE; DEDEKIND_IN_IDEAL_POW_VALUATION]]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_IDEAL_POW = prove
 (`!r k (h:A->B) P x n.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        field_of_fractions (r,k) h /\ x IN ring_carrier k
        ==> (fraction_field_map (r,k) h
              (fraction_ring(adic_completion_ring r P))
              (ring_fractionate (adic_completion_ring r P)
                {a | ring_regular (adic_completion_ring r P) a} o
               adic_completion_ring_map r P) x IN
             IMAGE (ring_fractionate (adic_completion_ring r P)
                     {a | ring_regular (adic_completion_ring r P) a})
                   (ideal_pow (adic_completion_ring r P)
                     (ideal_generated (adic_completion_ring r P)
                       (IMAGE (adic_completion_ring_map r P) P)) n) <=>
             x = ring_0 k \/ &n <= dedekind_valuation (r,k) h P x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
      {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
      (IMAGE (adic_completion_ring_map r P) (P:A->bool))`; `n:num`]
   DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
               DEDEKIND_IMP_INTEGRAL_DOMAIN; DEDEKIND_ADIC_COMPLETION] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD_VALUATION) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0]);;

let FINITE_ADELE_MAP_DENSE_LEMMA_1 = prove
 (`!R K (f:C->D) j a u v.
      ring_homomorphism(R,K) f /\ ring_ideal R j /\
      a IN ring_carrier K /\ u IN ring_carrier K /\ v IN ring_carrier K /\
      ring_sub K a v IN IMAGE f j /\ ring_sub K u v IN IMAGE f j
      ==> ring_sub K a u IN IMAGE f j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p:C` (CONJUNCTS_THEN2 (LABEL_TAC "p") ASSUME_TAC))
     (X_CHOOSE_THEN `q:C` (CONJUNCTS_THEN2 (LABEL_TAC "q")
       ASSUME_TAC)))))))) THEN
  EXISTS_TAC `ring_sub R p (q:C)` THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_SUB] THEN
  SUBGOAL_THEN `(p:C) IN ring_carrier R /\ (q:C) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
   (ASSUME `ring_homomorphism(R:C ring,K:D ring) f`)] THEN
  REMOVE_THEN "p" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "q" (SUBST1_TAC o SYM) THEN
  RING_TAC);;

let FINITE_ADELE_MAP_DENSE = prove
 (`!r k (h:A->B) a s n.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        a IN ring_carrier(finite_adele_ring r) /\ FINITE s /\
        (!P. P IN s ==> prime_ideal r P /\ ~(P = {ring_0 r}))
        ==> ?x. x IN ring_carrier k /\
                ring_sub (finite_adele_ring r) a (finite_adele_map (r,k) h x)
                IN integral_finite_adeles r /\
                !P. P IN s
                    ==> ring_sub (fraction_ring(adic_completion_ring r P))
                         (a P)
                         (fraction_field_map (r,k) h
                           (fraction_ring(adic_completion_ring r P))
                           (ring_fractionate (adic_completion_ring r P)
                             {a | ring_regular (adic_completion_ring r P) a} o
                            adic_completion_ring_map r P) x) IN
                        IMAGE (ring_fractionate (adic_completion_ring r P)
                                {a | ring_regular (adic_completion_ring r P) a})
                              (ideal_pow (adic_completion_ring r P)
                                (ideal_generated (adic_completion_ring r P)
                                  (IMAGE (adic_completion_ring_map r P) P))
                                n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
    IN_CARTESIAN_PRODUCT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "s"))))) THEN
  SUBGOAL_THEN
   `?y:(A->bool)->B.
      !P. prime_ideal r P /\ ~(P = {ring_0 r})
          ==> y P IN ring_carrier k /\
              ring_sub (fraction_ring(adic_completion_ring r P)) (a P)
               (fraction_field_map (r,k) h
                 (fraction_ring(adic_completion_ring r P))
                 (ring_fractionate (adic_completion_ring r P)
                   {a | ring_regular (adic_completion_ring r P) a} o
                  adic_completion_ring_map r P) (y P)) IN
              IMAGE (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a})
                    (ideal_pow (adic_completion_ring r P)
                      (ideal_generated (adic_completion_ring r P)
                        (IMAGE (adic_completion_ring_map r P) P)) n)`
  (X_CHOOSE_THEN `y:(A->bool)->B` (LABEL_TAC "y")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`;
                   `(a:finite_adele) P`;
                   `n:num`] DEDEKIND_ADIC_COMPLETION_FIELD_DENSE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `t:num->A->bool`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o
      REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
      RING_MONOMORPHISM_FRACTIONATE) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o
      REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(t:num->A->bool) IN ring_carrier(adic_completion_ring r P)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_RULE `ring_sub r (ring_add r y z) y = z:A`] THEN
    ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `E = {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
             ~((a:finite_adele) P IN
               IMAGE (ring_fractionate (adic_completion_ring r P)
                       {a | ring_regular (adic_completion_ring r P) a})
                     (ring_carrier (adic_completion_ring r P)))}` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`; `(s:(A->bool)->bool) UNION E`;
    `y:(A->bool)->B`; `\P:A->bool. (n:num)`]
   DEDEKIND_VALUATION_STRONG_APPROXIMATION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "in") (LABEL_TAC "out")))) THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!P. P IN s \/ P IN E
        ==> ring_sub (fraction_ring(adic_completion_ring r P))
             ((a:finite_adele) P)
             (fraction_field_map (r,k) (h:A->B)
               (fraction_ring(adic_completion_ring r P))
               (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a} o
                adic_completion_ring_map r P) x) IN
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ideal_pow (adic_completion_ring r P)
                    (ideal_generated (adic_completion_ring r P)
                      (IMAGE (adic_completion_ring_map r P) P)) n)`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime_ideal r (P:A->bool) /\ ~(P = {ring_0 r})`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(P:A->bool) IN s \/ P IN E` THEN EXPAND_TAC "E" THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "y" (STRIP_ASSUME_TAC o C MP
     (CONJ (ASSUME `prime_ideal r (P:A->bool)`)
           (ASSUME `~(P = {ring_0 r:A})`)) o SPEC `P:A->bool`) THEN
    USE_THEN "in" (MP_TAC o BETA_RULE o C MP
     (ASSUME `(P:A->bool) IN s \/ P IN E`) o SPEC `P:A->bool`) THEN
    DISCH_TAC THEN
    MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      RING_MONOMORPHISM_FRACTIONATE; FINITE_ADELE_MAP_DENSE_LEMMA_1;
      RING_IDEAL_IDEAL_POW; RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_SUB;
      DEDEKIND_ADIC_COMPLETION_FIELD_IDEAL_POW; RING_SUB];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  REWRITE_TAC[FINITE_ADELE_RING_SUB; integral_finite_adeles;
    RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM; finite_adele_map] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(P:A->bool) IN s \/ P IN E` THENL
   [USE_THEN "key" (MP_TAC o C MP (ASSUME `(P:A->bool) IN s \/ P IN E`) o
                    SPEC `P:A->bool`) THEN
    MATCH_MP_TAC(SET_RULE `!s t x:Z. s SUBSET t ==> x IN s ==> x IN t`) THEN
    ASM_SIMP_TAC[IMAGE_SUBSET; RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  USE_THEN "out" (MP_TAC o SPEC `P:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(a:finite_adele) P IN
    IMAGE (ring_fractionate (adic_completion_ring r P)
            {a | ring_regular (adic_completion_ring r P) a})
          (ring_carrier (adic_completion_ring r P))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~((P:A->bool) IN s \/ P IN E)` THEN EXPAND_TAC "E" THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[IN_SUBRING_SUB; SUBRING_ADIC_COMPLETION_INTEGERS;
    DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL]);;

let FINITE_ADELE_APPROXIMATION = prove
 (`!r k (h:A->B) a.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        a IN ring_carrier(finite_adele_ring r)
        ==> ?x. x IN ring_carrier k /\
                ring_sub (finite_adele_ring r) a (finite_adele_map (r,k) h x)
                IN integral_finite_adeles r`,
  ASM_SMT_TAC[FINITE_ADELE_MAP_DENSE; FINITE_EMPTY; NOT_IN_EMPTY]);;

let FINITE_ADELE_DENOMINATOR = prove
 (`!r k (h:A->B) a.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        a IN ring_carrier(finite_adele_ring r)
        ==> ?d. d IN ring_carrier r /\ ~(d = ring_0 r) /\
                ring_mul (finite_adele_ring r)
                         (finite_adele_map (r,k) h (h d)) a
                IN integral_finite_adeles r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_APPROXIMATION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) d IN ring_carrier k /\ h y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (r,k) (h:A->B) (h d) IN integral_finite_adeles r /\
    finite_adele_map (r,k) h (h y) IN integral_finite_adeles r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring r) (finite_adele_map (r,k) (h:A->B) (h d)) a =
    ring_add (finite_adele_ring r)
     (ring_mul (finite_adele_ring r) (finite_adele_map (r,k) h (h d))
       (ring_sub (finite_adele_ring r) a (finite_adele_map (r,k) h x)))
     (finite_adele_map (r,k) h (h y))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul R c a =
      ring_add R (ring_mul R c (ring_sub R a b)) (ring_mul R c (b:C))`) THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_MESON_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL;
                  INTEGRAL_FINITE_ADELES_SUBRING]]);;

let INTEGRAL_FINITE_ADELES_APPROXIMATION = prove
 (`!r s n (a:finite_adele).
        dedekind_domain r /\ FINITE s /\
        (!P. P IN s ==> prime_ideal r P /\ ~(P = {ring_0 r})) /\
        a IN integral_finite_adeles r
        ==> ?x. x IN ring_carrier r /\
                !P. P IN s
                    ==> ring_sub (fraction_ring(adic_completion_ring r P))
                         (a P)
                         (ring_fractionate (adic_completion_ring r P)
                           {a | ring_regular (adic_completion_ring r P) a}
                           (adic_completion_ring_map r P x)) IN
                        IMAGE (ring_fractionate (adic_completion_ring r P)
                                {a | ring_regular (adic_completion_ring r P) a})
                              (ideal_pow (adic_completion_ring r P)
                                (ideal_generated (adic_completion_ring r P)
                                  (IMAGE (adic_completion_ring_map r P) P))
                                n)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `h = ring_fractionate (r:A ring) {a | ring_regular r a}` THEN
  SUBGOAL_THEN `field_of_fractions (r:A ring,fraction_ring r) h` ASSUME_TAC
  THENL
   [ASM_SMT_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `fraction_ring (r:A ring)`; `h:A->A#A->bool`; `a:finite_adele`;
    `s:(A->bool)->bool`; `n:num`] FINITE_ADELE_MAP_DENSE) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_FINITE_ADELES_SUBRING; SUBRING_OF_IMP_SUBSET;
                  SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `y:A#A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loc"))))] THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring (r:A ring)`; `h:A->A#A->bool`;
                 `y:A#A->bool`] FINITE_ADELE_MAP_INTEGRAL) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring (r:A ring)`; `integral_finite_adeles (r:A ring)`;
    `a:finite_adele`;
    `ring_sub (finite_adele_ring r) a
      (finite_adele_map (r:A ring,fraction_ring r) h y)`] IN_SUBRING_SUB) THEN
  ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING] THEN
  SUBGOAL_THEN
   `ring_sub (finite_adele_ring r) a
     (ring_sub (finite_adele_ring r) a
       (finite_adele_map (r:A ring,fraction_ring r) h y)) =
    finite_adele_map (r,fraction_ring r) h y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `a IN ring_carrier (R:C ring) /\ b IN ring_carrier R
      ==> ring_sub R a (ring_sub R a b) = b`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      RING_HOMOMORPHISM_FINITE_ADELE_MAP; INTEGRAL_FINITE_ADELES_SUBRING;
      SUBRING_OF_IMP_SUBSET];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD; IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The finite ideles. They are the units of the finite adeles, with no       *)
(* constant of their own: by UNIT_GROUP_RESTRICTED_PRODUCT_RING of           *)
(* Library/ring_groups.ml, the unit group of finite_adele_ring r is, by      *)
(* the identity map, the restricted product of the unit groups of the K_P    *)
(* with respect to the units of the subrings O_P                             *)
(* (UNIT_GROUP_FINITE_ADELE_RING, RING_UNIT_FINITE_ADELE_RING). The units of *)
(* the integral adeles are the families of units of the O_P                  *)
(* (RING_UNIT_INTEGRAL_FINITE_ADELES). The diagonal map is a homomorphism of *)
(* unit groups (GROUP_HOMOMORPHISM_FINITE_ADELE_MAP).                        *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_FINITE_ADELE_RING = prove
 (`!r:A ring x.
        ring_unit (finite_adele_ring r) x <=>
        x IN cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
              (\P. {y | ring_unit (fraction_ring(adic_completion_ring r P))
                             y}) /\
        FINITE
         {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
              ~ring_unit
                (subring_generated (fraction_ring(adic_completion_ring r P))
                  (IMAGE (ring_fractionate (adic_completion_ring r P)
                           {a | ring_regular (adic_completion_ring r P) a})
                         (ring_carrier(adic_completion_ring r P))))
                (x P)}`,
  SIMP_TAC[finite_adele_ring; RING_UNIT_RESTRICTED_PRODUCT_RING;
    SUBRING_ADIC_COMPLETION_INTEGERS; IN_ELIM_THM; CONJ_ASSOC]);;

let UNIT_GROUP_FINITE_ADELE_RING = prove
 (`!r:A ring.
        group_isomorphism
         (unit_group(finite_adele_ring r),
          restricted_product_group {P | prime_ideal r P /\ ~(P = {ring_0 r})}
           (\P. unit_group(fraction_ring(adic_completion_ring r P)))
           (\P. {y | ring_unit
                      (subring_generated
                        (fraction_ring(adic_completion_ring r P))
                        (IMAGE (ring_fractionate (adic_completion_ring r P)
                                 {a | ring_regular
                                       (adic_completion_ring r P) a})
                               (ring_carrier(adic_completion_ring r P))))
                      y})) I`,
  ASM_SMT_TAC[finite_adele_ring; UNIT_GROUP_RESTRICTED_PRODUCT_RING;
    SUBRING_ADIC_COMPLETION_INTEGERS]);;

let RING_UNIT_INTEGRAL_FINITE_ADELES = prove
 (`!r:A ring x.
        ring_unit (subring_generated (finite_adele_ring r)
                                     (integral_finite_adeles r)) x <=>
        x IN cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
              (\P. {y | ring_unit
                         (subring_generated
                           (fraction_ring(adic_completion_ring r P))
                           (IMAGE (ring_fractionate (adic_completion_ring r P)
                                    {a | ring_regular
                                          (adic_completion_ring r P) a})
                                  (ring_carrier(adic_completion_ring r P))))
                         y})`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[RING_UNIT_SUBRING_GENERATED; INTEGRAL_FINITE_ADELES_SUBRING] THEN
  ASM_CASES_TAC `ring_unit (finite_adele_ring r) (x:finite_adele)` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SMT_TAC[finite_adele_ring; RING_INV_RESTRICTED_PRODUCT_RING;
     integral_finite_adeles; RESTRICTION_IN_CARTESIAN_PRODUCT;
     RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
       RING_UNIT_SUBRING_GENERATED; SUBRING_ADIC_COMPLETION_INTEGERS];
    POP_ASSUM MP_TAC THEN SIMP_TAC[CONTRAPOS_THM; RING_UNIT_FINITE_ADELE_RING;
      IN_CARTESIAN_PRODUCT; IN_ELIM_THM; RING_UNIT_SUBRING_GENERATED;
      SUBRING_ADIC_COMPLETION_INTEGERS] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(MESON[FINITE_EMPTY]
     `s = {} ==> FINITE(s:(A->bool)->bool)`) THEN
    ASM SET_TAC[]]);;

let GROUP_HOMOMORPHISM_FINITE_ADELE_MAP = prove
 (`!r k (h:A->B).
        dedekind_domain r /\ field_of_fractions (r,k) h
        ==> group_homomorphism(unit_group k,unit_group(finite_adele_ring r))
                              (finite_adele_map (r,k) h)`,
  SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; RING_HOMOMORPHISM_FINITE_ADELE_MAP]);;

(* ------------------------------------------------------------------------- *)
(* The valuations of an idele and the content. finite_adele_valuation r P a  *)
(* is the valuation of the component a_P at the maximal ideal of O_P, in the *)
(* sense of dedekind_valuation for the DVR O_P and its fraction field K_P    *)
(* (DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD collects the facts about this    *)
(* local setting). On the image of k it is v_P (FINITE_ADELE_VALUATION_MAP); *)
(* a_P lies in O_P iff a_P = 0 or the valuation is >= 0                      *)
(* (FINITE_ADELE_VALUATION_INTEGRAL), and is a unit of O_P iff a_P is        *)
(* nonzero of valuation 0 (FINITE_ADELE_VALUATION_UNIT); the valuation is    *)
(* additive (FINITE_ADELE_VALUATION_MUL). For an idele the valuations vanish *)
(* at almost all P (FINITE_ADELE_VALUATION_FINITE), so P |->                 *)
(* finite_adele_valuation r P a is a divisor, the content of a, and its      *)
(* kernel is the unit group of the integral adeles                           *)
(* (FINITE_ADELE_VALUATION_EQ_0).                                            *)
(* ------------------------------------------------------------------------- *)

let finite_adele_valuation = new_definition
 `finite_adele_valuation (r:A ring) (P:A->bool) a =
        dedekind_valuation
         (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
         (ring_fractionate (adic_completion_ring r P)
           {a | ring_regular (adic_completion_ring r P) a})
         (ideal_generated (adic_completion_ring r P)
           (IMAGE (adic_completion_ring_map r P) P))
         (a P)`;;

let FINITE_ADELE_VALUATION_MAP = prove
 (`!r k (h:A->B) P x.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> finite_adele_valuation r P (finite_adele_map (r,k) h x) =
            dedekind_valuation (r,k) h P x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_adele_valuation; finite_adele_map] THEN
  ASM_SMT_TAC[RESTRICTION; DEDEKIND_ADIC_COMPLETION_FIELD_VALUATION]);;

let DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD = prove
 (`!r P:A->bool.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> DVR(adic_completion_ring r P) /\
            dedekind_domain(adic_completion_ring r P) /\
            maximal_ideal (adic_completion_ring r P)
             (ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P)) /\
            prime_ideal (adic_completion_ring r P)
             (ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P)) /\
            ~(ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P) =
              {ring_0(adic_completion_ring r P)}) /\
            field_of_fractions
             (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a})`,
  ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION;
    DEDEKIND_ADIC_COMPLETION_MAXIMAL_NONZERO; DVR_IMP_DEDEKIND;
    FIELD_OF_FRACTIONS_FRACTION_RING; DEDEKIND_IMP_INTEGRAL_DOMAIN]);;


let FINITE_ADELE_VALUATION_INTEGRAL = prove
 (`!r P (a:finite_adele).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        a IN ring_carrier(finite_adele_ring r)
        ==> (a P IN IMAGE (ring_fractionate (adic_completion_ring r P)
                            {a | ring_regular (adic_completion_ring r P) a})
                          (ring_carrier(adic_completion_ring r P)) <=>
             a P = ring_0(fraction_ring(adic_completion_ring r P)) \/
             &0 <= finite_adele_valuation r P a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
      {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
      (IMAGE (adic_completion_ring_map r P) (P:A->bool))`]
   DVR_DEDEKIND_VALUATION) THEN
  ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; finite_adele_valuation] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    can (find_term ((=) `finite_adele_ring (r:A ring)`)) (concl th))) THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT]);;

let FINITE_ADELE_VALUATION_UNIT = prove
 (`!r P (a:finite_adele).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        a IN ring_carrier(finite_adele_ring r)
        ==> (ring_unit
              (subring_generated (fraction_ring(adic_completion_ring r P))
                (IMAGE (ring_fractionate (adic_completion_ring r P)
                         {a | ring_regular (adic_completion_ring r P) a})
                       (ring_carrier(adic_completion_ring r P))))
              (a P) <=>
             ~(a P = ring_0(fraction_ring(adic_completion_ring r P))) /\
             finite_adele_valuation r P a = &0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; SUBRING_ADIC_COMPLETION_INTEGERS;
    FINITE_ADELE_VALUATION_INTEGRAL] THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:finite_adele) P IN
    ring_carrier(fraction_ring(adic_completion_ring r P))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(a:finite_adele) IN ring_carrier(finite_adele_ring r)` THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(a:finite_adele) P = ring_0(fraction_ring(adic_completion_ring r P))` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
      {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
      (IMAGE (adic_completion_ring_map r P) (P:A->bool))`]
   DVR_DEDEKIND_VALUATION) THEN
  ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[DEDEKIND_VALUATION_INV; RING_UNIT_INV; FIELD_UNIT;
    finite_adele_valuation; field_of_fractions]);;

let FINITE_ADELE_VALUATION_MUL = prove
 (`!r P (a:finite_adele) b.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        a IN ring_carrier(finite_adele_ring r) /\
        b IN ring_carrier(finite_adele_ring r) /\
        ~(a P = ring_0(fraction_ring(adic_completion_ring r P))) /\
        ~(b P = ring_0(fraction_ring(adic_completion_ring r P)))
        ==> finite_adele_valuation r P (ring_mul (finite_adele_ring r) a b) =
            finite_adele_valuation r P a + finite_adele_valuation r P b`,
  ASM_SIMP_TAC[finite_adele_valuation; FINITE_ADELE_RING; RESTRICTION;
    IN_ELIM_THM; DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
    DEDEKIND_VALUATION_MUL; IN_CARTESIAN_PRODUCT]);;

let FINITE_ADELE_VALUATION_FINITE = prove
 (`!r:A ring a.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a
        ==> FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        ~(finite_adele_valuation r P a = &0)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_UNIT_FINITE_ADELE_RING]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  ASM_SMT_TAC[FINITE_ADELE_VALUATION_UNIT]);;

let FINITE_ADELE_VALUATION_EQ_0 = prove
 (`!r:A ring a.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a
        ==> ((!P. prime_ideal r P /\ ~(P = {ring_0 r})
                  ==> finite_adele_valuation r P a = &0) <=>
             ring_unit (subring_generated (finite_adele_ring r)
                                          (integral_finite_adeles r)) a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_UNIT_FINITE_ADELE_RING]) THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_ADELE_VALUATION_UNIT;
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; field_of_fractions; RING_UNIT_0;
    TRIVIAL_RING_10; FIELD_NONTRIVIAL]);;

let FINITE_ADELE_VALUATION_1 = prove
 (`!r P:A->bool.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> finite_adele_valuation r P (ring_1(finite_adele_ring r)) = &0`,
  ASM_SMT_TAC[FINITE_ADELE_VALUATION_EQ_0; RING_UNIT_1; SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The class of an idele. No group of fractional ideals is used here, so     *)
(* the class of the content is formed in the class group of                  *)
(* ANT/classgroup_group.ml. ideal_of_valuations r e is the nonzero ideal     *)
(* with valuations e P at the nonzero primes, for finitely supported e       *)
(* (IDEAL_OF_VALUATIONS, by DEDEKIND_IDEAL_PRESCRIBED_VALUATIONS;            *)
(* IDEAL_OF_VALUATIONS_UNIQUE); it turns sums into products                  *)
(* (IDEAL_OF_VALUATIONS_ADD) and the zero function into the unit ideal       *)
(* (IDEAL_OF_VALUATIONS_0); these are in ANT/dedekind_valuation.ml.          *)
(* finite_idele_class r a is the class of the ideal                          *)
(* with the positive parts of the valuations of a divided by the class of    *)
(* the ideal with their negative parts, both finitely supported for an idele *)
(* (FINITE_IDELE_CLASS_PARTS). It is a homomorphism from the finite ideles   *)
(* to the class group (GROUP_HOMOMORPHISM_FINITE_IDELE_CLASS): the           *)
(* valuations of ab are the sums, and max(u + v,0) + max(-u,0) + max(-v,0) = *)
(* max(u,0) + max(v,0) + max(-u - v,0) makes the two ways of forming the     *)
(* class of ab agree.                                                        *)
(* ------------------------------------------------------------------------- *)

let finite_idele_class = new_definition
 `finite_idele_class (r:A ring) a =
        group_div (class_group r)
         (ideal_class r
           (ideal_of_valuations r
             (\P. num_of_int(max (finite_adele_valuation r P a) (&0)))))
         (ideal_class r
           (ideal_of_valuations r
             (\P. num_of_int(max (--(finite_adele_valuation r P a)) (&0)))))`;;

let FINITE_IDELE_CLASS_PARTS = prove
 (`!r:A ring a.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a
        ==> FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        ~(num_of_int(max (finite_adele_valuation r P a) (&0)) =
                          0)} /\
            FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        ~(num_of_int(max (--(finite_adele_valuation r P a))
                                         (&0)) = 0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_VALUATION_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> CONJ_TAC THEN MP_TAC th) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  ASM_SMT_TAC[]);;

let GROUP_HOMOMORPHISM_FINITE_IDELE_CLASS_LEMMA_NUM = prove
 (`!u v:int.
     num_of_int(max (u + v) (&0)) + num_of_int(max (--u) (&0)) +
     num_of_int(max (--v) (&0)) =
     num_of_int(max u (&0)) + num_of_int(max v (&0)) +
     num_of_int(max (--(u + v)) (&0))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD; INT_OF_NUM_OF_INT;
    INT_ARITH `&0:int <= max x (&0)`] THEN
  INT_ARITH_TAC);;

let GROUP_HOMOMORPHISM_FINITE_IDELE_CLASS = prove
 (`!r:A ring.
        dedekind_domain r
        ==> group_homomorphism (unit_group(finite_adele_ring r),class_group r)
                               (finite_idele_class r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET;
    FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!a. ring_unit (finite_adele_ring (r:A ring)) a
        ==> ring_ideal r (ideal_of_valuations r
              (\P. num_of_int(max (finite_adele_valuation r P a) (&0)))) /\
            ~(ideal_of_valuations r
               (\P. num_of_int(max (finite_adele_valuation r P a) (&0))) =
              {ring_0 r}) /\
            (!P. prime_ideal r P /\ ~(P = {ring_0 r})
                 ==> ideal_valuation r P (ideal_of_valuations r
                       (\P. num_of_int(max (finite_adele_valuation r P a)
                                           (&0)))) =
                     num_of_int(max (finite_adele_valuation r P a) (&0))) /\
            ring_ideal r (ideal_of_valuations r
              (\P. num_of_int(max (--(finite_adele_valuation r P a)) (&0)))) /\
            ~(ideal_of_valuations r
               (\P. num_of_int(max (--(finite_adele_valuation r P a)) (&0))) =
              {ring_0 r}) /\
            (!P. prime_ideal r P /\ ~(P = {ring_0 r})
                 ==> ideal_valuation r P (ideal_of_valuations r
                       (\P. num_of_int(max (--(finite_adele_valuation r P a))
                                           (&0)))) =
                     num_of_int(max (--(finite_adele_valuation r P a)) (&0)))`
  (LABEL_TAC "iov") THENL
   [ASM_SMT_TAC[FINITE_IDELE_CLASS_PARTS; IDEAL_OF_VALUATIONS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[finite_idele_class; GROUP_DIV; IDEAL_CLASS_IN_CLASS_GROUP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (r:A ring))
              (ring_mul (finite_adele_ring r) x y)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})
        ==> finite_adele_valuation r P (ring_mul (finite_adele_ring r) x y) =
            finite_adele_valuation r P x + finite_adele_valuation r P y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ADELE_VALUATION_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
      [RING_UNIT_FINITE_ADELE_RING] o check (fun th ->
        is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_unit" &&
        not(can (find_term ((=) `ring_mul (finite_adele_ring (r:A ring))`))
                (concl th))))) THEN
    ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; RING_UNIT_0; TRIVIAL_RING_10;
      FIELD_NONTRIVIAL; DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
        field_of_fractions];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> USE_THEN "iov" (STRIP_ASSUME_TAC o C MP
      (ASSUME (mk_comb(`ring_unit (finite_adele_ring (r:A ring))`, t))) o
      SPEC t)) [`x:finite_adele`; `y:finite_adele`;
    `ring_mul (finite_adele_ring (r:A ring)) (x:finite_adele) y`] THEN
  REWRITE_TAC[finite_idele_class] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABELIAN_CLASS_GROUP) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_DIV_DIV; IDEAL_CLASS_IN_CLASS_GROUP;
    CLASS_GROUP_MUL; ABELIAN_GROUP_DIV_EQ_DIV; RING_IDEAL_IDEAL_PROD;
    IDEAL_PROD_EQ_ZERO; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) DEDEKIND_IDEAL_EQ_VALUATION o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IDEAL_PROD; IDEAL_PROD_EQ_ZERO;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IDEAL_VALUATION_IDEAL_PROD; RING_IDEAL_IDEAL_PROD;
               IDEAL_PROD_EQ_ZERO; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPECL [`finite_adele_valuation r P (x:finite_adele)`;
                 `finite_adele_valuation r P (y:finite_adele)`]
    GROUP_HOMOMORPHISM_FINITE_IDELE_CLASS_LEMMA_NUM) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The class group as a quotient of the finite ideles (Cl(r) = A_f^* / k^*   *)
(* O-hat^*, as an epimorphism with its kernel). For finitely supported e     *)
(* there is an idele with valuations e (FINITE_IDELE_PRESCRIBED_VALUATIONS): *)
(* at each P take the image of an element of r with valuation e P at P       *)
(* (DEDEKIND_WEAK_APPROXIMATION,                                             *)
(* DEDEKIND_ADIC_COMPLETION_VALUATION_FRACTIONATE). So every class [J] is    *)
(* the class of the idele with the valuations of J, and finite_idele_class   *)
(* is onto (GROUP_EPIMORPHISM_FINITE_IDELE_CLASS). Units of the integral     *)
(* adeles have class 1 (FINITE_IDELE_CLASS_INTEGRAL_UNIT), and so do         *)
(* principal ideles (FINITE_IDELE_CLASS_PRINCIPAL): if h(b) y = h(a), then   *)
(* (b) I_+ = (a) I_- for the ideals I_+, I_- of the positive and negative    *)
(* parts of the valuations of y. Conversely an idele a of class 1 has (c)    *)
(* I_+ = (d) I_- for some nonzero c, d, so its valuations are those of y =   *)
(* h(d)/h(c), and a/y is an integral unit (FINITE_IDELE_CLASS_EQ_ID).        *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADIC_COMPLETION_VALUATION_FRACTIONATE = prove
 (`!r P (x:A).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN ring_carrier r /\ ~(x = ring_0 r)
        ==> dedekind_valuation
             (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a})
             (ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P))
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a}
               (adic_completion_ring_map r P x)) =
            &(ideal_valuation r P (ideal_generated r {x}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r P (x:A) IN
    ring_carrier(adic_completion_ring r P) /\
    ~(adic_completion_ring_map r P x = ring_0(adic_completion_ring r P))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[DEDEKIND_VALUATION_IMAGE; RING_MONOMORPHISM_FRACTIONATE;
    DEDEKIND_ADIC_COMPLETION_VALUATION]);;

let FINITE_IDELE_PRESCRIBED_VALUATIONS = prove
 (`!r (e:(A->bool)->num).
        dedekind_domain r /\
        FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\ ~(e P = 0)}
        ==> ?a. ring_unit (finite_adele_ring r) a /\
                !P. prime_ideal r P /\ ~(P = {ring_0 r})
                    ==> finite_adele_valuation r P a = &(e P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?x:(A->bool)->A.
      !P. prime_ideal r P /\ ~(P = {ring_0 r})
          ==> x P IN ring_carrier r /\ ~(x P = ring_0 r) /\
              ideal_valuation r P (ideal_generated r {x P}) = e P`
  (X_CHOOSE_THEN `x:(A->bool)->A` (LABEL_TAC "x")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `{P:A->bool}`; `e:(A->bool)->num`]
      DEDEKIND_WEAK_APPROXIMATION) THEN
    ASM_SIMP_TAC[FINITE_SING; IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
     (\P. ring_fractionate (adic_completion_ring r P)
           {a | ring_regular (adic_completion_ring r P) a}
           (adic_completion_ring_map r P ((x:(A->bool)->A) P)))` THEN
  ABBREV_TAC
   `a = RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
     (\P. ring_fractionate (adic_completion_ring r P)
           {a | ring_regular (adic_completion_ring r P) a}
           (adic_completion_ring_map r P ((x:(A->bool)->A) P)))` THEN
  SUBGOAL_THEN
   `!P. prime_ideal r P /\ ~(P = {ring_0 r})
        ==> (a:finite_adele) P IN
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier(adic_completion_ring r P)) /\
            ~(a P = ring_0(fraction_ring(adic_completion_ring r P))) /\
            finite_adele_valuation r P a = &(e P)`
  (LABEL_TAC "a") THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    USE_THEN "x" (STRIP_ASSUME_TAC o C MP
     (CONJ (ASSUME `prime_ideal r (P:A->bool)`)
           (ASSUME `~(P = {ring_0 r:A})`)) o SPEC `P:A->bool`) THEN
    EXPAND_TAC "a" THEN ASM_SIMP_TAC[finite_adele_valuation; RESTRICTION;
      IN_ELIM_THM; DEDEKIND_ADIC_COMPLETION_VALUATION_FRACTIONATE] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[IN_IMAGE; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      RING_HOMOMORPHISM_IN_CARRIER; DEDEKIND_ADIC_COMPLETION]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_MONOMORPHISM_FRACTIONATE;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER;
        DEDEKIND_ADIC_COMPLETION];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "a" THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; field_of_fractions;
      FIELD_UNIT; SUBRING_ADIC_COMPLETION_INTEGERS; subring_of];
    MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_ADELE_VALUATION_UNIT; INTEGRAL_FINITE_ADELES_SUBRING;
      subring_of; integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN;
      RESTRICTION_IN_EXTENSIONAL]]);;

let GROUP_EPIMORPHISM_FINITE_IDELE_CLASS = prove
 (`!r:A ring.
        dedekind_domain r
        ==> group_epimorphism (unit_group(finite_adele_ring r),class_group r)
                              (finite_idele_class r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_epimorphism] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_FINITE_IDELE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
  ASM_SIMP_TAC[CLASS_GROUP; UNIT_GROUP; ideal_classes; SUBSET;
    FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `\P. ideal_valuation r P (j:A->bool)`]
    FINITE_IDELE_PRESCRIBED_VALUATIONS) THEN
  ASM_SIMP_TAC[IDEAL_VALUATION_FINITE_SUPPORT] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `a:finite_adele` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[finite_idele_class] THEN
  SUBGOAL_THEN
   `ideal_of_valuations r
     (\P. num_of_int(max (finite_adele_valuation r P
            (a:finite_adele)) (&0))) =
    j /\
    ideal_of_valuations r
     (\P. num_of_int(max (--(finite_adele_valuation r P a)) (&0))) =
    ring_carrier r`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[IDEAL_OF_VALUATIONS_UNIQUE; IDEAL_OF_VALUATIONS_0;
     IDEAL_OF_VALUATIONS_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[CLASS_GROUP; group_div; GROUP_INV_ID; GROUP_MUL_RID;
    IDEAL_CLASS_IN_CLASS_GROUP]);;

let FINITE_IDELE_CLASS_INTEGRAL_UNIT = prove
 (`!r:A ring u.
        dedekind_domain r /\
        ring_unit (subring_generated (finite_adele_ring r)
                                     (integral_finite_adeles r)) u
        ==> finite_idele_class r u = group_id(class_group r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_idele_class] THEN
  SUBGOAL_THEN
   `!e. (!P. prime_ideal r P /\ ~(P = {ring_0 r}) ==> e P = 0)
        ==> ideal_of_valuations (r:A ring) e = ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_OF_VALUATIONS_0; IDEAL_OF_VALUATIONS_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[CLASS_GROUP; GROUP_DIV_REFL; GROUP_ID;
    RING_UNIT_SUBRING_GENERATED; INTEGRAL_FINITE_ADELES_SUBRING;
      FINITE_ADELE_VALUATION_EQ_0]);;

let FINITE_IDELE_CLASS_PRINCIPAL = prove
 (`!r k (h:A->B) y.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        y IN ring_carrier k /\ ~(y = ring_0 k)
        ==> finite_idele_class r (finite_adele_map (r,k) h y) =
            group_id(class_group r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `y:B`]
    FIELD_FRACTION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `z = finite_adele_map (r,k) (h:A->B) y` THEN
  SUBGOAL_THEN `ring_unit (finite_adele_ring r) (z:finite_adele)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; RING_HOMOMORPHISM_FINITE_ADELE_MAP;
      FIELD_UNIT; field_of_fractions];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal r P /\ ~(P = {ring_0 r})
        ==> finite_adele_valuation r P
             (z:finite_adele) =
            &(ideal_valuation r P (ideal_generated r {a:A})) -
            &(ideal_valuation r P (ideal_generated r {b:A}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_ADELE_VALUATION_MAP; DEDEKIND_VALUATION;
     field_of_fractions];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
      `\P. num_of_int(max (finite_adele_valuation r P (z:finite_adele)) (&0))`]
    IDEAL_OF_VALUATIONS) THEN
  MP_TAC(ISPECL [`r:A ring`;
      `\P. num_of_int(max (--(finite_adele_valuation r P
            (z:finite_adele))) (&0))`] IDEAL_OF_VALUATIONS) THEN
  ASM_SIMP_TAC[FINITE_IDELE_CLASS_PARTS] THEN
  ABBREV_TAC
   `I1 = ideal_of_valuations r
     (\P. num_of_int(max (finite_adele_valuation r P
            (z:finite_adele)) (&0)))` THEN
  ABBREV_TAC
   `I2 = ideal_of_valuations r
     (\P. num_of_int(max (--(finite_adele_valuation r P
            (z:finite_adele))) (&0)))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[finite_idele_class] THEN
  SUBGOAL_THEN `ideal_class r (I1:A->bool) = ideal_class r I2`
  SUBST1_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[GROUP_DIV_REFL; IDEAL_CLASS_IN_CLASS_GROUP]] THEN
  ASM_SIMP_TAC[IDEAL_CLASS_EQ; DEDEKIND_IMP_INTEGRAL_DOMAIN;
               IN_IDEAL_CLASS] THEN
  MAP_EVERY EXISTS_TAC [`b:A`; `a:A`] THEN ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) DEDEKIND_IDEAL_EQ_VALUATION o snd) THEN
  ASM_SMT_TAC[RING_IDEAL_IDEAL_PROD; IDEAL_PROD_EQ_ZERO;
    DEDEKIND_IMP_INTEGRAL_DOMAIN; RING_IDEAL_IDEAL_GENERATED;
    IDEAL_GENERATED_EQ_0; IDEAL_VALUATION_IDEAL_PROD]);;

let FINITE_IDELE_COMPONENT_NONZERO = prove
 (`!r:A ring a P.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> ~(a P = ring_0(fraction_ring(adic_completion_ring r P)))`,
  ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; field_of_fractions;
    RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT; RING_UNIT_0;
    TRIVIAL_RING_10; FIELD_NONTRIVIAL]);;

let FINITE_ADELE_VALUATION_INV = prove
 (`!r P (a:finite_adele).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_unit (finite_adele_ring r) a
        ==> finite_adele_valuation r P (ring_inv (finite_adele_ring r) a) =
            --(finite_adele_valuation r P a)`,
  ASM_SMT_TAC[RING_UNIT_INV; FINITE_ADELE_VALUATION_MUL; RING_MUL_RINV;
    RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO;
    FINITE_ADELE_VALUATION_1]);;

(* ------------------------------------------------------------------------- *)
(* The valuation of a product of two finite ideles.                          *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_VALUATION_MUL = prove
 (`!(r:A ring) P (a:finite_adele) b.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     ring_unit (finite_adele_ring r) a /\ ring_unit (finite_adele_ring r) b
     ==> finite_adele_valuation r P (ring_mul (finite_adele_ring r) a b) =
         finite_adele_valuation r P a + finite_adele_valuation r P b`,
  ASM_MESON_TAC[FINITE_ADELE_VALUATION_MUL; RING_UNIT_IN_CARRIER;
    FINITE_IDELE_COMPONENT_NONZERO]);;

let FINITE_IDELE_CLASS_EQ_ID = prove
 (`!r k (h:A->B) a.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        ring_unit (finite_adele_ring r) a
        ==> (finite_idele_class r a = group_id(class_group r) <=>
             ?y u. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                   ring_unit (subring_generated (finite_adele_ring r)
                                                (integral_finite_adeles r)) u /\
                   a = ring_mul (finite_adele_ring r)
                         (finite_adele_map (r,k) h y) u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_FINITE_IDELE_CLASS) THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,finite_adele_ring r) (finite_adele_map (r,k) (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier k /\ ~(y = ring_0 k)
        ==> ring_unit (finite_adele_ring (r:A ring))
                      (finite_adele_map (r,k) (h:A->B) y)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; FIELD_UNIT];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN
     `u:finite_adele` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      REWRITE_RULE[GROUP_HOMOMORPHISM; UNIT_GROUP; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[FINITE_IDELE_CLASS_PRINCIPAL; FINITE_IDELE_CLASS_INTEGRAL_UNIT;
      GROUP_MUL_LID; GROUP_ID; RING_UNIT_SUBRING_GENERATED;
        INTEGRAL_FINITE_ADELES_SUBRING]] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
      `\P. num_of_int(max (finite_adele_valuation r P (a:finite_adele)) (&0))`]
    IDEAL_OF_VALUATIONS) THEN
  MP_TAC(ISPECL [`r:A ring`;
      `\P. num_of_int(max (--(finite_adele_valuation r P
            (a:finite_adele))) (&0))`] IDEAL_OF_VALUATIONS) THEN
  ASM_SIMP_TAC[FINITE_IDELE_CLASS_PARTS] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `finite_idele_class r
                (a:finite_adele) =
               group_id (class_group r)` THEN
  ASM_SIMP_TAC[finite_idele_class; GROUP_DIV_EQ_ID; IDEAL_CLASS_IN_CLASS_GROUP;
    IDEAL_CLASS_EQ; DEDEKIND_IMP_INTEGRAL_DOMAIN; IN_IDEAL_CLASS] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!P. prime_ideal r P /\ ~(P = {ring_0 r})
        ==> finite_adele_valuation r P
              (a:finite_adele) =
            &(ideal_valuation r P (ideal_generated r {d:A})) -
            &(ideal_valuation r P (ideal_generated r {c:A}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o AP_TERM `ideal_valuation r (P:A->bool)`) THEN
    ASM_SMT_TAC[IDEAL_VALUATION_IDEAL_PROD; RING_IDEAL_IDEAL_GENERATED;
      IDEAL_GENERATED_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(r,k) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~((h:A->B) c = ring_0 k) /\ ~(h d = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y:B. y IN ring_carrier k /\ ~(y = ring_0 k) /\
          ring_mul k ((h:A->B) c) y = h d`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_mul k (ring_inv k ((h:A->B) c)) (h d)` THEN
    ASM_SMT_TAC[RING_MUL; RING_MUL_ASSOC; RING_MUL_LID; RING_MUL_RZERO;
      RING_INV; FIELD_MUL_RINV; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (y:B) IN ring_carrier k /\ ~(ring_inv k y = ring_0 k) /\
    ring_mul k y (ring_inv k y) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; FIELD_MUL_RINV; RING_MUL_RZERO; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal r P /\ ~(P = {ring_0 r})
        ==> dedekind_valuation (r,k) (h:A->B) P y =
            &(ideal_valuation r P (ideal_generated r {d:A})) -
            &(ideal_valuation r P (ideal_generated r {c:A}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_VALUATION];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`y:B`;
    `ring_mul (finite_adele_ring r)
      (finite_adele_map (r,k) (h:A->B) (ring_inv k y))
      (a:finite_adele)`] THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM FINITE_ADELE_VALUATION_EQ_0; RING_UNIT_MUL] THEN
    ASM_SMT_TAC[FINITE_IDELE_COMPONENT_NONZERO; FINITE_ADELE_VALUATION_MUL;
      RING_UNIT_IN_CARRIER; FINITE_ADELE_VALUATION_MAP; DEDEKIND_VALUATION_INV];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1; RING_MUL_ASSOC;
    RING_UNIT_IN_CARRIER; RING_MUL_LID]);;
