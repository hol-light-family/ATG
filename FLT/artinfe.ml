(* ========================================================================= *)
(* The standard pair of functions for Tate's global zeta integral of a       *)
(* number field k.                                                           *)
(*                                                                           *)
(* For a finite idele d, the standard function f0 is the Gaussian            *)
(* exp(-pi sum |x_e|^2) times the indicator of 1 + d O^, and its dual g0 the *)
(* same Gaussian times y |-> psi_fin(-y) on the y with psi_fin trivial on    *)
(* (d y) O^, for an additive character psi with standard infinite part. The  *)
(* Fourier transform of f0 is c1 g0 and that of g0 is c2 f0(-.), c1, c2 > 0  *)
(* (TATE_STANDARD_PAIR_FOURIER, from FINITE_ADELE_COSET_INDICATOR_FOURIER of *)
(* FLT/tateglobal_standard.ml); both are Schwartz-Bruhat                     *)
(* (TATE_STANDARD_PAIR_SCHWARTZ_BRUHAT) with one Gaussian majorant           *)
(* (TATE_STANDARD_PAIR_MAJORANT), and the sum of f0 over k is not 0          *)
(* (TATE_STANDARD_SUM_NONZERO, from                                          *)
(* ADELIC_SCHWARTZ_BRUHAT_PRINCIPAL_SUM_NONZERO).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 15 theorems of this file are kept.   *)

let artinfe_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/artinidele.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_zeta.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_standard.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_euler.ml";;
type_invention_error := false;;
needs "FLT/thetabounds.ml";;
type_invention_error := false;;
needs "FLT/artinlmul.ml";;
type_invention_error := true;;

let artinfe_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* The standard pair: the Gaussian tensor f0 of the indicator of             *)
(* 1 + d O^ and its dual g0, for an additive character psi with standard     *)
(* infinite part.                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two ring identities.                                                      *)
(* ------------------------------------------------------------------------- *)

let AFE_RING_1 = prove
 (`!r (y:A) a d z.
        y IN ring_carrier r /\ a IN ring_carrier r /\
        d IN ring_carrier r /\ z IN ring_carrier r
        ==> (ring_neg r y = ring_add r a (ring_mul r d z)
             ==> y = ring_add r (ring_neg r a)
                              (ring_mul r d (ring_neg r z))) /\
            (y = ring_add r (ring_neg r a) (ring_mul r d z)
             ==> ring_neg r y =
                 ring_add r a (ring_mul r d (ring_neg r z)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let AFE_RING_2 = prove
 (`!r (e:A) d y u.
        e IN ring_carrier r /\ d IN ring_carrier r /\
        y IN ring_carrier r /\ u IN ring_carrier r /\
        ring_mul r u (ring_mul r e d) = ring_1 r
        ==> y = ring_add r (ring_0 r)
                  (ring_mul r u (ring_mul r e (ring_mul r d y)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of f0 is c1 g0 and that of g0 is c2 f0(-.), with    *)
(* positive constants.                                                       *)
(* ------------------------------------------------------------------------- *)

let TATE_STANDARD_PAIR_FOURIER = prove
 (`!(k:A ring) m (psi:adele->complex) (d:finite_adele).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d
     ==> ?c1 c2.
          &0 < c1 /\ &0 < c2 /\
          !w. w IN ring_carrier(adele_ring k)
              ==> measure_integral m
                   (\v. psi(ring_neg (adele_ring k)
                              (ring_mul (adele_ring k) v w)) *
                        Cx(exp(--pi * sum (complex_embeddings k)
                                          (\e. norm(FST v e) pow 2))) *
                        (if ?z. z IN integral_finite_adeles
                                      (ring_of_integers k) /\
                                SND v =
                                ring_add
                                 (finite_adele_ring(ring_of_integers k))
                                 (ring_1
                                   (finite_adele_ring(ring_of_integers k)))
                                 (ring_mul
                                   (finite_adele_ring(ring_of_integers k))
                                   d z)
                         then Cx(&1) else Cx(&0))) =
                  Cx c1 *
                  Cx(exp(--pi * sum (complex_embeddings k)
                                    (\e. norm(FST w e) pow 2))) *
                  (if !z. z IN integral_finite_adeles(ring_of_integers k)
                          ==> psi(ring_0(infinite_adele_ring k),
                                  ring_mul
                                   (finite_adele_ring(ring_of_integers k))
                                   (ring_mul
                                     (finite_adele_ring(ring_of_integers k))
                                     d (SND w)) z) = Cx(&1)
                   then psi(ring_0(infinite_adele_ring k),
                            ring_neg (finite_adele_ring(ring_of_integers k))
                             (SND w))
                   else Cx(&0)) /\
                  measure_integral m
                   (\v. psi(ring_neg (adele_ring k)
                              (ring_mul (adele_ring k) v w)) *
                        Cx(exp(--pi * sum (complex_embeddings k)
                                          (\e. norm(FST v e) pow 2))) *
                        (if !z. z IN integral_finite_adeles
                                      (ring_of_integers k)
                                ==> psi(ring_0(infinite_adele_ring k),
                                        ring_mul
                                         (finite_adele_ring
                                           (ring_of_integers k))
                                         (ring_mul
                                           (finite_adele_ring
                                             (ring_of_integers k))
                                           d (SND v)) z) = Cx(&1)
                         then psi(ring_0(infinite_adele_ring k),
                                  ring_neg
                                   (finite_adele_ring(ring_of_integers k))
                                   (SND v))
                         else Cx(&0))) =
                  Cx c2 *
                  Cx(exp(--pi * sum (complex_embeddings k)
                        (\e. norm(FST(ring_neg (adele_ring k) w) e)
                             pow 2))) *
                  (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                          SND(ring_neg (adele_ring k) w) =
                          ring_add (finite_adele_ring(ring_of_integers k))
                           (ring_1 (finite_adele_ring(ring_of_integers k)))
                           (ring_mul
                             (finite_adele_ring(ring_of_integers k)) d z)
                   then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `R = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:adele measure_space`; `psi:adele->complex`;
    `d:finite_adele`; `ring_1 R:finite_adele`]
   FINITE_ADELE_COSET_INDICATOR_FOURIER) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c1:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c2:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A") (LABEL_TAC "B")) THEN
  X_GEN_TAC `w:adele` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL_LID; ADELE_RING_CARRIER_SND];
    ALL_TAC] THEN
  REMOVE_THEN "B" (MP_TAC o SPEC `w:adele`) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `x' = x /\ y = y' ==> x = y ==> x' = (y':complex)`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_INTEGRAL_EQ_ON; CBDRST_HAAR_MEASURE_CARRIER;
     RING_MUL_LID; ADELE_RING_CARRIER_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg (adele_ring k) (w:adele) =
    (ring_neg (infinite_adele_ring (k:A ring)) (FST w),ring_neg R (SND w))`
  SUBST1_TAC THENL
   [SPEC_TAC(`w:adele`,`w:adele`) THEN
    ASM_SIMP_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION_DEFINED; NORM_NEG] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `z:finite_adele` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_neg R (z:finite_adele)` THEN
  ASM_SMT_TAC[IN_SUBRING_NEG; AFE_RING_1; RING_1; SUBRING_OF_IMP_SUBSET;
    INTEGRAL_FINITE_ADELES_SUBRING; ADELE_RING_CARRIER_SND]);;

(* ------------------------------------------------------------------------- *)
(* Both functions are Schwartz-Bruhat: f0 is a Gaussian tensor, and g0 is a  *)
(* multiple of the Fourier transform of f0.                                  *)
(* ------------------------------------------------------------------------- *)

let TATE_STANDARD_PAIR_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) (psi:adele->complex) (d:finite_adele).
     number_field k /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d
     ==> (\x. Cx(exp(--pi * sum (complex_embeddings k)
                                (\e. norm(FST x e) pow 2))) *
              (if ?z. z IN integral_finite_adeles (ring_of_integers k) /\
                      SND x =
                      ring_add (finite_adele_ring(ring_of_integers k))
                       (ring_1 (finite_adele_ring(ring_of_integers k)))
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                          d z)
               then Cx(&1) else Cx(&0))) IN adelic_schwartz_bruhat k /\
         (\x. Cx(exp(--pi * sum (complex_embeddings k)
                                (\e. norm(FST x e) pow 2))) *
              (if !z. z IN integral_finite_adeles (ring_of_integers k)
                      ==> psi(ring_0(infinite_adele_ring k),
                              ring_mul
                               (finite_adele_ring(ring_of_integers k))
                               (ring_mul
                                 (finite_adele_ring(ring_of_integers k))
                                 d (SND x)) z) = Cx(&1)
               then psi(ring_0(infinite_adele_ring k),
                        ring_neg (finite_adele_ring(ring_of_integers k))
                         (SND x))
               else Cx(&0))) IN adelic_schwartz_bruhat k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT; PI_POS; RING_1];
    DISCH_TAC] THEN
  MP_TAC(SPEC_ALL ADELE_RING_HAAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:adele measure_space`) THEN
  MP_TAC(SPEC_ALL TATE_STANDARD_PAIR_FOURIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `c2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "F"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:adele measure_space`; `psi:adele->complex`]
   ADELIC_FOURIER_SCHWARTZ_BRUHAT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ISPEC `inv(Cx c1)`
   (el 3 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))))) THEN
  ASM_SMT_TAC[ADELIC_SCHWARTZ_BRUHAT_EQ_ON; COMPLEX_MUL_ASSOC;
    COMPLEX_MUL_LINV; CX_INJ; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* One Gaussian majorant for both: exp(-pi sum |x_e|^2) times the sum of the *)
(* indicators of 1 + d O^ and of (e d)^-1 O^, e a finite idele with the      *)
(* valuations of the different (the support of the finite part of g0).       *)
(* ------------------------------------------------------------------------- *)

let TATE_STANDARD_PAIR_MAJORANT = prove
 (`!(k:A ring) (psi:adele->complex) (d:finite_adele).
     number_field k /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d
     ==> ?hh. (!y. &0 <= hh y) /\
              schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                              (\y. Cx(hh y)) /\
              !x. x IN ring_carrier(adele_ring k)
                  ==> norm(Cx(exp(--pi * sum (complex_embeddings k)
                                             (\e. norm(FST x e) pow 2))) *
                           (if ?z. z IN integral_finite_adeles
                                         (ring_of_integers k) /\
                                   SND x =
                                   ring_add
                                    (finite_adele_ring(ring_of_integers k))
                                    (ring_1
                                      (finite_adele_ring(ring_of_integers k)))
                                    (ring_mul
                                      (finite_adele_ring(ring_of_integers k))
                                      d z)
                            then Cx(&1) else Cx(&0))) <=
                      exp(--pi * sum (complex_embeddings k)
                                     (\e. norm(FST x e) pow 2)) *
                      hh(SND x) /\
                      norm(Cx(exp(--pi * sum (complex_embeddings k)
                                             (\e. norm(FST x e) pow 2))) *
                           (if !z. z IN integral_finite_adeles
                                         (ring_of_integers k)
                                   ==> psi(ring_0(infinite_adele_ring k),
                                           ring_mul
                                            (finite_adele_ring
                                              (ring_of_integers k))
                                            (ring_mul
                                              (finite_adele_ring
                                                (ring_of_integers k))
                                              d (SND x)) z) = Cx(&1)
                            then psi(ring_0(infinite_adele_ring k),
                                     ring_neg
                                      (finite_adele_ring(ring_of_integers k))
                                      (SND x))
                            else Cx(&0))) <=
                      exp(--pi * sum (complex_embeddings k)
                                     (\e. norm(FST x e) pow 2)) *
                      hh(SND x)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `R = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_IDELE_DIFFERENT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:finite_adele` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w:finite_adele.
       w IN ring_carrier R
       ==> ((!z. z IN integral_finite_adeles(ring_of_integers (k:A ring))
                 ==> (psi:adele->complex)
                     (ring_0(infinite_adele_ring k),ring_mul R w z) =
                     Cx(&1)) <=>
            ring_mul R e w IN integral_finite_adeles(ring_of_integers k))`
  (LABEL_TAC "dual") THENL
   [X_GEN_TAC `w:finite_adele` THEN DISCH_TAC THEN EXPAND_TAC "R" THEN
    MATCH_MP_TAC FINITE_ADELE_CHARACTER_DUAL_DIFFERENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `u:finite_adele = ring_inv R (ring_mul R e d)` THEN
  SUBGOAL_THEN
   `(e:finite_adele) IN ring_carrier R /\ (d:finite_adele) IN ring_carrier R /\
    ring_unit R (u:finite_adele) /\ u IN ring_carrier R /\
    ring_mul R u (ring_mul R e d) = ring_1 R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_INV; RING_UNIT_MUL;
     RING_MUL_LINV];
    ALL_TAC] THEN
  EXISTS_TAC
   `\y:finite_adele.
      (if ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
              y = ring_add R (ring_1 R) (ring_mul R d z)
       then &1 else &0) +
      (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
              y = ring_add R (ring_0 R) (ring_mul R u z)
       then &1 else &0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `!p. Cx(if p then &1 else &0) = if p then Cx(&1) else Cx(&0)`
     (fun th -> REWRITE_TAC[CX_ADD; th])
    THENL [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC TBND_SCHWARTZ_BRUHAT_ADD THEN CONJ_TAC THEN
    EXPAND_TAC "R" THEN
    ASM_SIMP_TAC[SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR; RING_1; RING_0];
    ALL_TAC] THEN
  X_GEN_TAC `x:adele` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THENL
   [ASM_SMT_TAC[COMPLEX_NORM_CX];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ n <= b ==> n <= a + b`) THEN
  CONJ_TAC THENL [COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[COMPLEX_NORM_CX]] THEN
  SUBGOAL_THEN
   `ring_mul R e (ring_mul R d (SND(x:adele))) IN
    integral_finite_adeles(ring_of_integers (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; ADELE_RING_CARRIER_SND];
    ALL_TAC] THEN
  ASM_SMT_TAC[AFE_RING_2; ADELIC_ADDITIVE_CHARACTER_NORM;
    adele_ring; PROD_RING; IN_CROSS; RING_0; RING_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The sum over k of a Schwartz-Bruhat function with values >= 0 that is not *)
(* 0 at some element of k is not 0; so for f0 (its value at 1 is not 0).     *)
(* ------------------------------------------------------------------------- *)

let ADELIC_SCHWARTZ_BRUHAT_PRINCIPAL_SUM_NONZERO = prove
 (`!(k:A ring) (f:adele->complex) a.
     number_field k /\ f IN adelic_schwartz_bruhat k /\
     (!x. Cx(norm(f x)) = f x) /\
     a IN ring_carrier k /\ ~(f(adele_map k a) = Cx(&0))
     ==> ~(family_sum (ring_carrier k) (\b. f(adele_map k b)) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`;
    `\b:A. (f:adele->complex)(adele_map k b)`] THSM_USUM_NORM_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CBDRST_PRINCIPAL_SUMMABLE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `{a:A}` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; SUM_SING; COMPLEX_NORM_0;
    NORM_LE_0; COMPLEX_VEC_0]);;

let TATE_STANDARD_SUM_NONZERO = prove
 (`!(k:A ring) (d:finite_adele).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d
     ==> ~(family_sum (ring_carrier k)
            (\a. Cx(exp(--pi * sum (complex_embeddings k)
                              (\e. norm(FST(adele_map k a) e) pow 2))) *
                 (if ?z. z IN integral_finite_adeles (ring_of_integers k) /\
                         SND(adele_map k a) =
                         ring_add (finite_adele_ring(ring_of_integers k))
                          (ring_1 (finite_adele_ring(ring_of_integers k)))
                          (ring_mul (finite_adele_ring(ring_of_integers k))
                             d z)
                  then Cx(&1) else Cx(&0))) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `R = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\x:adele.
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST x e) pow 2))) *
        (if ?z. z IN integral_finite_adeles (ring_of_integers k) /\
                SND x = ring_add R (ring_1 R) (ring_mul R (d:finite_adele) z)
         then Cx(&1) else Cx(&0))`;
    `ring_1 (k:A ring)`]
   ADELIC_SCHWARTZ_BRUHAT_PRINCIPAL_SUM_NONZERO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_1] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "R" THEN
    ASM_SIMP_TAC[ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT; PI_POS; RING_1];
    ASM_SMT_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_NORM_CX;
      REAL_ABS_EXP];
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
       (MATCH_MP RING_MONOMORPHISM_ADELE_MAP th))]) THEN
    ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of; adele_ring;
      PROD_RING; RING_MUL_RZERO; RING_ADD_RZERO; RING_UNIT_IN_CARRIER;
      COMPLEX_MUL_RID; CX_INJ; REAL_EXP_NZ]]);;

the_interface := artinfe_saved_interface;;
type_invention_error := artinfe_saved_tie;;
