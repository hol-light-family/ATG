(* ========================================================================= *)
(* Tate's global zeta integral for the standard function of a Hecke          *)
(* character of finite order: lemmas for the Euler product.                  *)
(*                                                                           *)
(* k is a number field, om a Hecke character (a continuous character of the  *)
(* ideles that is 1 on the principal ideles), O^ the integral finite adeles, *)
(* d a finite idele whose valuation at every prime P is the conductor        *)
(* exponent of om at P, and                                                  *)
(*                                                                           *)
(*   f0 x = exp(-pi sum_e |x_e|^2) * [x_fin IN 1 + d O^]                     *)
(*                                                                           *)
(* the standard function (the sum over the complex embeddings e of k).       *)
(*                                                                           *)
(* PART 1: an unordered product is not changed by more factors equal to 1    *)
(* (FAMILY_PRODUCTS_SUPERSET).                                               *)
(*                                                                           *)
(* PART 2: the integral over C of exp(-2 pi |z|^2) * |z|^(2 s - 2) is        *)
(* pi (2 pi)^-s Gamma(s) for Re s > 0, a Gamma integral in polar coordinates *)
(* (COMPLEX_GAUSSIAN_NORM_POWER_INTEGRAL), and the function                  *)
(* exp(-pi sum_e |z_e|^2) * |z|^s is continuous on the infinite ideles       *)
(* (INFINITE_IDELE_GAUSSIAN_NORM_CPOW_CONTINUOUS).                           *)
(*                                                                           *)
(* PART 3: a Hecke character is 1 on the unit ideles with infinite part 1    *)
(* that are congruent to 1 modulo its conductor                              *)
(* (HECKE_CHARACTER_CONDUCTOR_TRIVIAL).                                      *)
(*                                                                           *)
(* PART 4: d is integral, the primes of d are finitely many, and they are    *)
(* the primes where om is ramified (HECKE_CONDUCTOR_IDELE_PRIMES).           *)
(*                                                                           *)
(* PART 5: a Hecke character of finite order that is not 1 is not 1 at some  *)
(* idele of norm 1, for every number field                                   *)
(* (FINITE_ORDER_HECKE_CHARACTER_NONTRIVIAL_NORM_ONE): the norm has a        *)
(* section that is a homomorphism of the positive reals, a divisible group.  *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is           *)
(* restored at the end; type_invention_error is on for the text.             *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 25 theorems of this file are kept.  *)

let tateglobal_euler_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_rs_torusintegrals.ml";;
type_invention_error := false;;
needs "FLT/thetaweyl.ml";;
type_invention_error := false;;
needs "FLT/thetalevel.ml";;
type_invention_error := true;;

let tateglobal_euler_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* An unordered product over a set s is also the product over every larger   *)
(* set on which the new factors are 1.                                       *)
(* ------------------------------------------------------------------------- *)

let FAMILY_PRODUCTS_SUPERSET = prove
 (`!s t (f:A->complex) z.
        (f family_products z) s /\ s SUBSET t /\
        (!x. x IN t /\ ~(x IN s) ==> f x = Cx(&1))
        ==> (f family_products z) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_products] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t0:A->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `cproduct u (f:A->complex) = cproduct (u INTER s) f`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_SUPERSET THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_INTER]);;

(* ------------------------------------------------------------------------- *)
(* Complex powers of a finite product of nonnegative reals.                  *)
(* ------------------------------------------------------------------------- *)

let CPOW_PRODUCT_NONNEG = prove
 (`!(s:K->bool) (f:K->real) z.
        FINITE s /\ (!i. i IN s ==> &0 <= f i)
        ==> Cx(product s f) cpow z = cproduct s (\i. Cx(f i) cpow z)`,
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[PRODUCT_CLAUSES; CPRODUCT_CLAUSES; CPOW_1; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[CX_MUL; CPOW_MUL_REAL; REAL_CX; RE_CX; PRODUCT_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The integral over C of exp(-2 pi |z|^2) |z|^(2 s - 2), in polar           *)
(* coordinates a Gamma integral.                                             *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_GAUSSIAN_NORM_POWER_INTEGRAL = prove
 (`!s. &0 < Re s
       ==> (\z:complex. cexp(--Cx(&2 * pi * norm z pow 2)) *
                        Cx(norm z) cpow (Cx(&2) * s - Cx(&2)))
           absolutely_integrable_on (:complex) /\
           integral (:complex)
            (\z. cexp(--Cx(&2 * pi * norm z pow 2)) *
                 Cx(norm z) cpow (Cx(&2) * s - Cx(&2))) =
           Cx pi * Cx(&2 * pi) cpow (--s) * cgamma s`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&2 * pi`; `s:complex`] COMPLEX_GAUSS_MELLIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[GSYM REAL_MUL_ASSOC]) THEN
  SUBGOAL_THEN
   `!t:real^1. t IN {t:real^1 | &0 < drop t}
      ==> drop t % (cexp(--Cx(&2 * pi * drop t pow 2)) *
                    Cx(drop t) cpow (Cx(&2) * s - Cx(&2))) =
          Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
          cexp(--Cx(&2 * pi * drop t pow 2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[COMPLEX_TEST_RADIAL_POINT; complex_pow; COMPLEX_MUL_LID;
      COMPLEX_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\t:real^1. cexp(--Cx(&2 * pi * drop t pow 2)) *
               Cx(drop t) cpow (Cx(&2) * s - Cx(&2))` COMPLEX_RADIAL_INTEGRAL)
  THEN REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
      EXISTS_TAC `\t:real^1. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
                             cexp(--Cx(&2 * pi * drop t pow 2))` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_ON_CX_DROP_CPOW] THEN
      ONCE_REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_ON_CEXP; o_DEF; CX_MUL; CX_POW]
      THEN MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
             REWRITE_TAC[CONTINUOUS_ON_CONST]) THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
      ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_EQ]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `integral {t:real^1 | &0 < drop t}
     (\t. drop t % (cexp(--Cx(&2 * pi * drop t pow 2)) *
                    Cx(drop t) cpow (Cx(&2) * s - Cx(&2)))) =
    integral {t:real^1 | &0 < drop t}
     (\t. Cx(drop t) cpow (Cx(&2) * s - Cx(&1)) *
          cexp(--Cx(&2 * pi * drop t pow 2)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL; CPOW_NEG; CX_MUL] THEN
  SUBGOAL_THEN `~((Cx(&2) * Cx pi) cpow s = Cx(&0))` MP_TAC THENL
   [ASM_SMT_TAC[CPOW_EQ_0; CX_MUL; CX_INJ; PI_POS];
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The function exp(-pi sum_e |z_e|^2) * |z|^s is continuous on the infinite *)
(* ideles.                                                                   *)
(* ------------------------------------------------------------------------- *)

let INFINITE_IDELE_GAUSSIAN_NORM_CPOW_CONTINUOUS = prove
 (`!(k:A ring) s.
        number_field k
        ==> continuous_map (infinite_idele_topology k,euclidean)
             (\z. Cx(exp(--pi * sum (complex_embeddings k)
                                   (\e. norm(z e) pow 2))) *
                  Cx(infinite_idele_norm k z) cpow s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\z:(A->complex)->complex.
        cexp(Cx(--pi * sum (complex_embeddings (k:A ring))
                           (\e. norm(z e) pow 2))) *
        cexp(s * Cx(log(infinite_idele_norm k z)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    ASM_SMT_TAC[INFINITE_IDELE_NORM_POS; cpow; CX_INJ; CX_LOG;
      CX_EXP];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_CEXP THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN
    ASM_SMT_TAC[FINITE_COMPLEX_EMBEDDINGS; CONTINUOUS_MAP_REAL_POW;
      CONTINUOUS_MAP_NORM; infinite_idele_topology;
      CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_INFINITE_ADELE_EVAL];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CX; CONTINUOUS_MAP_REAL_LOG;
      CONTINUOUS_MAP_INFINITE_IDELE_NORM; ETA_AX;
      TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM;
      INFINITE_IDELE_NORM_POS]]);;

(* ========================================================================= *)
(* PART 3. Hecke characters on the congruence units of the conductor.        *)
(* ========================================================================= *)

let TGE_RING_1 = prove
 (`!r (y:A). y IN ring_carrier r
             ==> ring_sub r (ring_add r (ring_1 r) y) (ring_1 r) = y`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A unit finite adele 1 + d z with z integral and valuation 0 at P has its  *)
(* component at P in U_P^(n) for every n up to the valuation of d at P.      *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_CONGRUENCE_HIGHER_UNITS = prove
 (`!(r:A ring) P n (d:finite_adele) z.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_unit (finite_adele_ring r) d /\
        z IN integral_finite_adeles r /\
        ring_unit (finite_adele_ring r)
          (ring_add (finite_adele_ring r) (ring_1(finite_adele_ring r))
                    (ring_mul (finite_adele_ring r) d z)) /\
        finite_adele_valuation r P
          (ring_add (finite_adele_ring r) (ring_1(finite_adele_ring r))
                    (ring_mul (finite_adele_ring r) d z)) = &0 /\
        &n <= finite_adele_valuation r P d
        ==> ring_add (finite_adele_ring r) (ring_1(finite_adele_ring r))
                     (ring_mul (finite_adele_ring r) d z) P IN
            higher_units_at r P n`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[TGE_RING_1; RING_MUL; HIGHER_UNITS_AT_FINITE_ADELE_VALUATION;
    FINITE_ADELE_RING_EVAL; RING_MUL_RZERO;
    RING_ADD_RZERO; RING_1; FINITE_ADELE_VALUATION_MUL;
    FINITE_IDELE_COMPONENT_NONZERO; FINITE_ADELE_VALUATION_INTEGRAL_NONNEG;
      RING_UNIT_IN_CARRIER; INTEGRAL_FINITE_ADELES_SUBRING; subring_of]);;

(* ------------------------------------------------------------------------- *)
(* A character of the ideles is 1 at an idele with infinite part 1 whose     *)
(* components outside a finite set of primes are 1 and whose components at   *)
(* these primes are killed by the local characters.                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_TRIVIAL_LOCAL_FINITE_SUPPORT = prove
 (`!(k:A ring) (chi:adele->complex) fs w.
        number_field k /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        FINITE fs /\
        (!P. P IN fs
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 hecke_local_character k chi P (SND w P) = Cx(&1)) /\
        ring_unit (adele_ring k) w /\
        FST w = ring_1(infinite_adele_ring k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN fs)
             ==> SND w P =
                 ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)))
        ==> chi w = Cx(&1)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `chi:adele->complex`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] o
    REWRITE_RULE[group_homomorphism; UNIT_GROUP_COMPLEX_RING]) THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`a:(A->complex)->complex`; `b:finite_adele`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; adele_ring;
                    RING_UNIT_PROD_RING; RING_UNIT_FINITE_ADELE_RING;
                    IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:(A->complex)->complex,b:finite_adele) = ring_1(adele_ring k)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING; PAIR_EQ] THEN
      ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Q:A->bool`; `s:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`a:(A->complex)->complex`; `b:finite_adele`] THEN
  REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "bs")) THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  DISCH_THEN(LABEL_TAC "out") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(ring_1(infinite_adele_ring(k:A ring)),b:finite_adele)`;
    `{Q:A->bool}`] UNIT_IDELE_SPLIT_AT_PLACES) THEN
  ASM_SIMP_TAC[IN_SING] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM hecke_local_character] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
  USE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A Hecke character is 1 on the unit ideles with infinite part 1 that are   *)
(* congruent to 1 modulo a finite idele d whose valuations are the conductor *)
(* exponents of the character.                                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_CONDUCTOR_TRIVIAL = prove
 (`!(k:A ring) (om:adele->complex) (d:finite_adele) w.
        number_field k /\ hecke_character k om /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> finite_adele_valuation (ring_of_integers k) P d =
                 &(local_character_conductor (ring_of_integers k) P
                     (hecke_local_character k om P))) /\
        w IN {u | u IN unit_ideles_outside k {} /\
                  ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      SND u =
                      ring_add (finite_adele_ring(ring_of_integers k))
                       (ring_1(finite_adele_ring(ring_of_integers k)))
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                          d z)} /\
        FST w = ring_1(infinite_adele_ring k)
        ==> om w = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:adele`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:adele`] ADELE_RING_UNIT_SND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `ring_add (finite_adele_ring(ring_of_integers (k:A ring)))
      (ring_1(finite_adele_ring(ring_of_integers k)))
      (ring_mul (finite_adele_ring(ring_of_integers k)) (d:finite_adele) z)`]
    FINITE_ADELE_VALUATION_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `om:adele->complex`]
    HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `om:adele->complex`]
    HECKE_CHARACTER_FINITELY_RAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:adele`;
    `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
          ~(P = {ring_0 k}) /\ ~hecke_unramified_at k om P}`]
   UNIT_IDELES_OUTSIDE_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `w1:adele =
    (FST(w:adele),
     RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
      (\P. if P IN {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\ ~hecke_unramified_at k om P}
           then ring_1(fraction_ring(adic_completion_ring
                                      (ring_of_integers k) P))
           else SND (w:adele) P))` THEN
  ABBREV_TAC
   `w2:adele =
    (ring_1(infinite_adele_ring (k:A ring)),
     RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
      (\P. if P IN {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\ ~hecke_unramified_at k om P}
           then SND (w:adele) P
           else ring_1(fraction_ring(adic_completion_ring
                                      (ring_of_integers k) P))))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (w1:adele) /\
    ring_unit (adele_ring k) (w2:adele)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `(om:adele->complex) w = om(w1:adele) * om(w2:adele)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RSZT_HECKE_FACTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(om:adele->complex) (w1:adele) = Cx(&1) /\ om(w2:adele) = Cx(&1)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_CHARACTER_UNRAMIFIED_OUTSIDE_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
            ~(P = {ring_0 k}) /\ ~hecke_unramified_at k om P}`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MESON_TAC[];
      EXPAND_TAC "w1" THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN EXPAND_TAC "w1" THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]];
    MATCH_MP_TAC HECKE_CHARACTER_TRIVIAL_LOCAL_FINITE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
            ~(P = {ring_0 k}) /\ ~hecke_unramified_at k om P}`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "w2" THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM;
        HECKE_ADMITS_MODULUS_CONDUCTOR; FINITE_ADELE_CONGRUENCE_HIGHER_UNITS;
        INT_LE_REFL];
      EXPAND_TAC "w2" THEN REWRITE_TAC[];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN EXPAND_TAC "w2" THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]]]);;

(* ========================================================================= *)
(* PART 4. The conductor idele of a Hecke character.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A finite idele d whose valuations are the conductor exponents of a Hecke  *)
(* character: d is integral, the primes of d are finitely many, and they are *)
(* the primes where the character is ramified.                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_CONDUCTOR_IDELE_PRIMES = prove
 (`!(k:A ring) (om:adele->complex) (d:finite_adele).
        number_field k /\ hecke_character k om /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> finite_adele_valuation (ring_of_integers k) P d =
                 &(local_character_conductor (ring_of_integers k) P
                     (hecke_local_character k om P)))
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        &0 < finite_adele_valuation (ring_of_integers k)
                               P d} /\
            d IN integral_finite_adeles(ring_of_integers k) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> (&0 < finite_adele_valuation (ring_of_integers k) P d <=>
                      ~hecke_unramified_at k om P)) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(&0 < finite_adele_valuation (ring_of_integers k) P d)
                 ==> finite_adele_valuation (ring_of_integers k) P d = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `{}:(A->bool)->bool`;
      `(ring_1(infinite_adele_ring (k:A ring)),(d:finite_adele))`]
     RSZT_OUTP_FINITE) THEN
    ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1; FINITE_SUBSET;
      SUBSET];
    MATCH_MP_TAC INTEGRAL_FINITE_ADELES_NONNEG_VALUATION THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; INT_POS; DEDEKIND_RING_OF_INTEGERS];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INT_OF_NUM_LT] THEN EQ_TAC THENL
     [ASM_SMT_TAC[LOCAL_CHARACTER_CONDUCTOR_EQ_ZERO_OF_HECKE_UNRAMIFIED];
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(0 < n) <=> n = 0`;
        HECKE_CHARACTER_EXISTS_ADMITS_MODULUS; HECKE_ADMITS_MODULUS_CONDUCTOR;
        hecke_unramified_at]];
    ASM_SMT_TAC[]]);;

(* ========================================================================= *)
(* PART 5. A nontrivial Hecke character of finite order is nontrivial on the *)
(* ideles of norm 1.                                                         *)
(* ========================================================================= *)

let FINITE_ORDER_HECKE_CHARACTER_NONTRIVIAL_NORM_ONE = prove
 (`!(k:A ring) (om:adele->complex).
        number_field k /\ finite_order_hecke_character k om /\
        ~(!x. ring_unit (adele_ring k) x ==> om x = Cx(&1))
        ==> ?u. ring_unit (adele_ring k) u /\ idele_norm k u = &1 /\
                ~(om u = Cx(&1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_order_hecke_character; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `x:adele` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL IDELE_NORM_CONTINUOUS_SECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sec:real->adele` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group real_ring) {x | &0 < x}) =
    {x | &0 < x}`
  ASSUME_TAC THENL
   [SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_POSITIVE_REALS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t ==> ring_unit (adele_ring (k:A ring)) ((sec:real->adele) t)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated (unit_group real_ring) {x | &0 < x},
        unit_group (adele_ring (k:A ring))) (sec:real->adele)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
      IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t ==> (om:adele->complex)((sec:real->adele) t) = Cx(&1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < root n t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ROOT_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(sec:real->adele) t =
      group_pow (unit_group(adele_ring (k:A ring))) (sec(root n t)) n`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated (unit_group real_ring) {x | &0 < x}`;
        `unit_group(adele_ring (k:A ring))`; `sec:real->adele`]
       GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`root n t`; `n:num`]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED] THEN
      SUBGOAL_THEN
       `!m y. group_pow (unit_group real_ring) y m = y pow m`
       (fun th -> REWRITE_TAC[th]) THENL
       [INDUCT_TAC THEN
        ASM_REWRITE_TAC[group_pow; UNIT_GROUP; REAL_RING_CLAUSES; real_pow];
        ASM_SIMP_TAC[REAL_POW_ROOT; REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
                   `unit_group complex_ring`; `om:adele->complex`]
      GROUP_HOMOMORPHISM_POW) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[hecke_character]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_UNIT_GROUP_COMPLEX_RING; UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `r = idele_norm (k:A ring) (x:adele)` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_UNIT_MUL; IDELE_NORM_MUL; REAL_MUL_RINV; RSZT_HECKE_FACTS;
    COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the type         *)
(* invention flag.                                                           *)
(* ------------------------------------------------------------------------- *)

the_interface := tateglobal_euler_saved_interface;;
type_invention_error := tateglobal_euler_saved_tie;;
