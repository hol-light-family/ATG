(* ========================================================================= *)
(* The Euler product of Tate's zeta integral for every number field (real    *)
(* places allowed) and the entire continuation of the Hecke L-function of a  *)
(* nontrivial finite-order Hecke character, through the Tate theory of the   *)
(* library: FLT/tateglobal_euler.ml, FLT/tateglobal_zeta.ml                  *)
(* (TATE_ZETA_UPPER_INTEGRABLE and TATE_ZETA_LOWER) and                      *)
(* FLT/tateglobal_standard.ml.                                               *)
(*                                                                           *)
(* Encodings: those of RH/erh_hecke_defs.ml and RH/erh_hecke_l.ml (k:A       *)
(* ring with number_field k, ideles of the type adele, a Hecke character om  *)
(* with finite_order_hecke_character k om).                                  *)
(*                                                                           *)
(* Contents.                                                                 *)
(*  - erh_tate_euler_ind k d y: the indicator of the coset 1 + d O^ of the   *)
(*    integral finite adeles O^ (d a finite idele), the finite part of the   *)
(*    standard test function.                                                *)
(*  - ERH_TATE_EULER_CONDUCTOR_IDELE: a finite idele d whose valuations are  *)
(*    the conductor exponents of a Hecke character exists.                   *)
(*  - ERH_TATE_EULER_PRODUCT_ARCH: for every number field and every          *)
(*    finite-order om, d as above and ANY archimedean component ph (a        *)
(*    function of the infinite adele part), if the integral over the         *)
(*    ideles with unit finite part (s_part_measure for the empty set) of     *)
(*    ph(z) om(z,1) |z|^s exists, then the zeta integral of ph(x_inf)        *)
(*    times the indicator of 1 + d O^ at x_fin against om |.|^s exists and   *)
(*    is c times that archimedean integral times the Euler product of om,    *)
(*    Re s > 1, with c > 0 independent of ph and s. With real embeddings om  *)
(*    need not be trivial on the infinite ideles; om(z,1) stays in the       *)
(*    archimedean integral.                                                  *)
(*    The Euler product is in the form of erh_hecke_is_l (all finite         *)
(*    places, erh_hecke_euler_den).                                          *)
(*  - ERH_TATE_EULER_STANDARD_PRODUCT: the same for the standard test        *)
(*    function of om, the archimedean component being                        *)
(*    erh_tate_arch_gauss k (erh_tate_arch_odd k om) (x exp(-pi x^2) at the  *)
(*    odd real places, the Gaussian elsewhere): the zeta integral is c times *)
(*    erh_tate_arch_gamma k (erh_tate_arch_odd k om) s times the Euler       *)
(*    product, Re s > 1, c > 0 (RH/erh_tate_arch.ml,                         *)
(*    ERH_TATE_ARCH_ZETA_CHARACTER).                                         *)
(*  - ERH_TATE_EULER_ZETA_ENTIRE: the zeta integral of a Schwartz-Bruhat     *)
(*    function f whose transform is cf times g (one direction of the Fourier *)
(*    pair only, no condition on the theta sum at 1), with one Gaussian      *)
(*    majorant for f and g, has an entire continuation from Re s > 1, for a  *)
(*    unitary om that is not 1 at some idele of norm 1.                      *)
(*  - ERH_TATE_EULER_L_NONTRIVIAL: for every number field k and every        *)
(*    nontrivial finite-order Hecke character om there is an entire f with   *)
(*    erh_hecke_is_l k om (the empty set) f, the nontrivial case of          *)
(*    ERH_HECKE_L_EXISTS. Proof: the standard test function f of om, its     *)
(*    transform (ERH_TATE_ARCH_FOURIER) is cf times g, the archimedean part  *)
(*    times the finite Fourier transform of the indicator (Schwartz-Bruhat   *)
(*    by FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT); one majorant                 *)
(*    exp(-pi/2 sum |x_e|^2) times the sum of the norms of the two finite    *)
(*    parts; so the zeta integral Z of f is entire, and for Re s > 1 it is   *)
(*    c times erh_tate_arch_gamma times the Euler product. The function      *)
(*    s |-> Z(s) / (c erh_tate_arch_gamma(s)) is entire (the inverse Gamma   *)
(*    factor is entire, ERH_TATE_ARCH_GAMMA_INV_HOLOMORPHIC) and equals the  *)
(*    Euler product for Re s > 1.                                            *)
(*                                                                           *)
(* Internal lemmas: ERH_TATE_EULER_IND_SCHWARTZ_BRUHAT (the indicator of     *)
(* 1 + d O^ is Schwartz-Bruhat for a finite idele d);                        *)
(* ERH_TATE_EULER_HOLOMORPHIC_REFLECT (h entire implies h(1 - s) entire) and *)
(* ERH_TATE_EULER_INTEGRAL_SPLIT (an integral as the sum of its parts over a *)
(* set and its complement), two general facts.                               *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "FLT/tateglobal_zeta.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_standard.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_euler.ml";;
needs "RH/erh_hecke_l.ml";;
needs "RH/erh_tate_arch.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The finite part of the standard test function: the indicator of 1 + d O^. *)
(* ------------------------------------------------------------------------- *)

let erh_tate_euler_ind = new_definition
 `erh_tate_euler_ind (k:A ring) (d:finite_adele) (y:finite_adele) =
        if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
               y = ring_add (finite_adele_ring(ring_of_integers k))
                     (ring_1(finite_adele_ring(ring_of_integers k)))
                     (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
        then Cx(&1) else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* A finite idele with the conductor exponents as valuations.                *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_EULER_CONDUCTOR_IDELE = prove
 (`!(k:A ring) (om:adele->complex).
        number_field k /\ hecke_character k om
        ==> ?d:finite_adele.
              ring_unit (finite_adele_ring(ring_of_integers k)) d /\
              !P. P IN tr_arith_fin_place k
                  ==> finite_adele_valuation (ring_of_integers k) P d =
                      &(local_character_conductor (ring_of_integers k) P
                          (hecke_local_character k om P))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `\P. local_character_conductor (ring_of_integers (k:A ring)) P
           (hecke_local_character k (om:adele->complex) P)`]
    FINITE_IDELE_PRESCRIBED_VALUATIONS) THEN
  ASM_REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `om:adele->complex`]
    HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `hecke_character (k:A ring) (om:adele->complex)` THEN
    ASM_SIMP_TAC[hecke_character];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `m:A->bool`]
    IDEAL_VALUATION_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  ASM_SMT_TAC[HECKE_ADMITS_MODULUS_CONDUCTOR]);;

(* ------------------------------------------------------------------------- *)
(* The indicator of 1 + d O^ is Schwartz-Bruhat.                             *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_EULER_IND_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) (d:finite_adele).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
        ==> schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                            (erh_tate_euler_ind k d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:finite_adele`;
                 `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`]
    SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR) THEN
  ASM_SMT_TAC[RING_1; FUN_EQ_THM; erh_tate_euler_ind]);;

(* ------------------------------------------------------------------------- *)
(* The Euler product of the zeta integral with any archimedean component.    *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_EULER_PRODUCT_ARCH = prove
 (`!(k:A ring) (mi:adele measure_space) (om:adele->complex)
    (d:finite_adele).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        finite_order_hecke_character k om /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        (!P. P IN tr_arith_fin_place k
             ==> finite_adele_valuation (ring_of_integers k) P d =
                 &(local_character_conductor (ring_of_integers k) P
                     (hecke_local_character k om P)))
        ==> ?c. &0 < c /\
                !(ph:((A->complex)->complex)->complex) s.
                    &1 < Re s /\
                    measure_integrable (s_part_measure k {} mi)
                     (\a. ph(FST a) *
                          om(FST a,
                             ring_1(finite_adele_ring(ring_of_integers k))) *
                          Cx(infinite_idele_norm k (FST a)) cpow s)
                    ==> measure_integrable mi
                         (\x. (ph(FST x) * erh_tate_euler_ind k d (SND x)) *
                              om x * Cx(idele_norm k x) cpow s) /\
                        ?z. ((\P. inv(erh_hecke_euler_den k om P s))
                             family_products z) (tr_arith_fin_place k) /\
                            measure_integral mi
                             (\x. (ph(FST x) *
                                   erh_tate_euler_ind k d (SND x)) *
                                  om x * Cx(idele_norm k x) cpow s) =
                            Cx c *
                            measure_integral (s_part_measure k {} mi)
                             (\a. ph(FST a) *
                                  om(FST a,
                                     ring_1(finite_adele_ring
                                              (ring_of_integers k))) *
                                  Cx(infinite_idele_norm k (FST a)) cpow s) *
                            z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM; erh_tate_euler_ind] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_ORDER_HECKE_CHARACTER_UNITARY) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [unitary_hecke_character]) THEN
  MP_TAC(SPEC_ALL HECKE_CONDUCTOR_IDELE_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `sb = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 k}) /\
              &0 < finite_adele_valuation (ring_of_integers k) P
                     (d:finite_adele)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!P. P IN sb ==> prime_ideal (ring_of_integers (k:A ring)) P /\
                     ~(P = {ring_0 k})) /\
    (!P. P IN sb
         ==> &0 < finite_adele_valuation (ring_of_integers k) P
                    (d:finite_adele)) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(P IN sb)
         ==> finite_adele_valuation (ring_of_integers k) P d = &0) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
         ==> (P IN sb <=>
              ~hecke_unramified_at k (om:adele->complex) P))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sb" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RSZT_SPART_CONG) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `cd = {u:adele |
          u IN unit_ideles_outside k {} /\
          ?z. z IN integral_finite_adeles(ring_of_integers k) /\
              SND u =
              ring_add (finite_adele_ring(ring_of_integers k))
               (ring_1(finite_adele_ring(ring_of_integers k)))
               (ring_mul (finite_adele_ring(ring_of_integers k)) d z)}` THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cong"))) THEN
  EXISTS_TAC `inv(&n):real` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `h = \a:adele.
          (ph:((A->complex)->complex)->complex)(FST a) *
          (om:adele->complex)
            (FST a,ring_1(finite_adele_ring(ring_of_integers (k:A ring)))) *
          Cx(infinite_idele_norm k (FST a)) cpow s` THEN
  STRIP_TAC THEN
  REMOVE_THEN "cong" (MP_TAC o SPEC `h:adele->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = \a:adele.
          if a IN cd then (h:adele->complex)(idele_part_at k {} a)
          else Cx(&0)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nint"))) THEN
  ABBREV_TAC
   `chi = \x:adele. (om:adele->complex) x *
                         Cx(idele_norm (k:A ring) x) cpow s` THEN
  SUBGOAL_THEN
   `(!x y. ring_unit (adele_ring (k:A ring)) x /\ ring_unit (adele_ring k) y
           ==> (chi:adele->complex)(ring_mul (adele_ring k) x y) =
               chi x * chi y) /\
    (!w. w IN cd /\ FST w = ring_1(infinite_adele_ring k)
         ==> chi w = Cx(&1)) /\
    (!x. ring_unit (adele_ring k) x
         ==> chi(idele_part_at k {} x) =
             (om:adele->complex)
               (FST x,ring_1(finite_adele_ring(ring_of_integers k))) *
             Cx(infinite_idele_norm k (FST x)) cpow s)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "chi" THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `om:adele->complex`] RSZT_HECKE_FACTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[IDELE_NORM_MUL; CX_MUL; CPOW_MUL_REAL; REAL_CX; RE_CX;
        IDELE_NORM_POS; REAL_LT_IMP_LE] THEN CONV_TAC COMPLEX_RING;
      X_GEN_TAC `w:adele` THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL HECKE_CHARACTER_CONDUCTOR_TRIVIAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `d:finite_adele`; `w:adele`]
        RSZT_CD_NORM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CPOW_1; COMPLEX_MUL_LID];
      ASM_SMT_TAC[IDELE_PART_AT_EMPTY; idele_norm;
        FINITE_IDELE_NORM_INTEGRAL_UNITS; DEDEKIND_RING_OF_INTEGERS;
        RING_UNIT_1; SUBRING_GENERATED]];
    ALL_TAC] THEN
  ABBREV_TAC
   `wq = \q:A->bool. (chi:adele->complex)(uniformizer_idele k q)` THEN
  ABBREV_TAC
   `phv = \(q:A->bool) (j:int).
            if &0 <= j then (wq q:complex) pow (num_of_int j)
            else Cx(&0)` THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
        ~(q IN sb)
        ==> (wq:(A->bool)->complex) q =
            om(uniformizer_idele k q) *
            inv(Cx(&(ideal_norm (ring_of_integers k) q)) cpow s) /\
            norm(wq q) =
            inv(&(ideal_norm (ring_of_integers k) q) rpow Re s) /\
            inv(&(ideal_norm (ring_of_integers k) q) rpow Re s) < &1`
  (LABEL_TAC "wq") THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["wq"; "chi"] THEN
    ASM_SIMP_TAC[IDELE_NORM_UNIFORMIZER_IDELE] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `Re s`]
      NUMBER_FIELD_PRIME_NORM_RPOW_NEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &(ideal_norm (ring_of_integers (k:A ring)) q)`
    ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[CPOW_CX_INV; REAL_POS; COMPLEX_NORM_MUL; COMPLEX_NORM_INV;
      UNIT_GROUP; IN_ELIM_THM; UNIFORMIZER_IDELE_UNIT; NORM_CPOW; REAL_CX;
      RE_CX; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_LID] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
        ~(q IN sb)
        ==> (phv:(A->bool)->int->complex) q (&0) = Cx(&1) /\
            real_summable (from 0) (\n. norm(phv q (&n))) /\
            real_summable (from 1) (\n. norm(phv q (--(&n)))) /\
            &0 <= (real_infsum (from 0) (\n. norm(phv q (&n))) +
                   real_infsum (from 1) (\n. norm(phv q (--(&n))))) /\
            (real_infsum (from 0) (\n. norm(phv q (&n))) +
             real_infsum (from 1) (\n. norm(phv q (--(&n))))) <=
            inv(&1 - inv(&(ideal_norm (ring_of_integers k) q) rpow Re s))
            pow 1 /\
            (infsum (from 0) (\n. phv q (&n)) +
             infsum (from 1) (\n. phv q (--(&n)))) =
            inv(Cx(&1) - wq q)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    USE_THEN "wq" (MP_TAC o SPEC `q:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`(wq:(A->bool)->complex) q`;
                   `(phv:(A->bool)->int->complex) q`]
      RSZT_GEOMETRIC_SIDED) THEN
    ASM_SMT_TAC[REAL_LE_INV_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `Re s`; `1`;
                 `phv:(A->bool)->int->complex`] RSZT_FAMILY_HYPS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fh1") (LABEL_TAC "fh2"))] THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`;
                 `sb:(A->bool)->bool`; `f:adele->complex`;
                 `phv:(A->bool)->int->complex`]
    S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `F1 = \a:adele.
           (f:adele->complex)(idele_part_at k sb a) *
           cproduct
            {q | prime_ideal (ring_of_integers (k:A ring)) q /\
                 ~(q = {ring_0 k}) /\ ~(q IN sb) /\
                 ~(finite_adele_valuation (ring_of_integers k) q
                     (SND a) = &0)}
            (\q. (phv:(A->bool)->int->complex) q
                   (finite_adele_valuation (ring_of_integers k) q
                      (SND a)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:complex` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  ABBREV_TAC
   `F2 = \x:adele.
           ((ph:((A->complex)->complex)->complex)(FST x) *
            (if ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
                    SND x =
                    ring_add (finite_adele_ring(ring_of_integers k))
                     (ring_1(finite_adele_ring(ring_of_integers k)))
                     (ring_mul (finite_adele_ring(ring_of_integers k))
                        (d:finite_adele) z)
             then Cx(&1) else Cx(&0))) *
           (om:adele->complex) x * Cx(idele_norm k x) cpow s` THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier (mi:adele measure_space)
        ==> (F1:adele->complex) x = F2 x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TWYL_HAAR_MEASURE_CARRIER; UNIT_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `x:adele` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN
    ASM_CASES_TAC
     `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
          ~(P IN sb)
          ==> &0 <= finite_adele_valuation (ring_of_integers k) P
                      (SND(x:adele))`
    THENL
     [MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `d:finite_adele`;
                     `x:adele`] RSZT_INDICATOR_CD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "f" THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_MUL_RID] THEN
      SUBGOAL_THEN
       `(om:adele->complex) x * Cx(idele_norm (k:A ring) x) cpow s =
        (chi:adele->complex) x`
      SUBST1_TAC THENL [EXPAND_TAC "chi" THEN REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `d:finite_adele`;
                     `chi:adele->complex`; `x:adele`] RSZT_MULT_FACTOR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RSZT_PART_AT_FACTS] THEN
      EXPAND_TAC "h" THEN REWRITE_TAC[IDELE_PART_AT_EMPTY;
        GSYM COMPLEX_MUL_ASSOC] THEN REPLICATE_TAC 3 AP_TERM_TAC THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SMT_TAC[];
      EXPAND_TAC "phv" THEN
      ASM_SIMP_TAC[RSZT_PRODUCT_ZERO] THEN
      ASM_SMT_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
        RSZT_INDICATOR_NONNEG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mi:adele measure_space`; `F1:adele->complex`;
                 `F2:adele->complex`] MEASURE_INTEGRAL_EQ_ON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:complex` THEN CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_PRODUCTS_SUPERSET THEN
    EXISTS_TAC
     `{q | prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
           ~(q IN sb)}` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FAMILY_PRODUCTS_EQ; erh_hecke_euler_den; erh_hecke_euler];
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      ASM_SMT_TAC[erh_hecke_euler_den; erh_hecke_euler; COMPLEX_MUL_LZERO;
        COMPLEX_SUB_RZERO; COMPLEX_INV_1]];
    REMOVE_THEN "nint" MP_TAC THEN
    SUBGOAL_THEN `~(Cx(&n) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CX_INV] THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Euler product for the standard test function of om.                   *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_EULER_STANDARD_PRODUCT = prove
 (`!(k:A ring) (mi:adele measure_space) (om:adele->complex)
    (d:finite_adele).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        finite_order_hecke_character k om /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        (!P. P IN tr_arith_fin_place k
             ==> finite_adele_valuation (ring_of_integers k) P d =
                 &(local_character_conductor (ring_of_integers k) P
                     (hecke_local_character k om P)))
        ==> ?c. &0 < c /\
                !s. &1 < Re s
                    ==> measure_integrable mi
                         (\x. (erh_tate_arch_gauss k (erh_tate_arch_odd k om)
                                 (FST x) *
                               erh_tate_euler_ind k d (SND x)) *
                              om x * Cx(idele_norm k x) cpow s) /\
                        ?z. ((\P. inv(erh_hecke_euler_den k om P s))
                             family_products z) (tr_arith_fin_place k) /\
                            measure_integral mi
                             (\x. (erh_tate_arch_gauss k
                                     (erh_tate_arch_odd k om) (FST x) *
                                   erh_tate_euler_ind k d (SND x)) *
                                  om x * Cx(idele_norm k x) cpow s) =
                            Cx c * erh_tate_arch_gamma k
                                     (erh_tate_arch_odd k om) s * z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_TATE_EULER_PRODUCT_ARCH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e"))) THEN
  MP_TAC(SPEC_ALL ERH_TATE_ARCH_ZETA_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a"))) THEN
  EXISTS_TAC `c0 * c1:real` THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  USE_THEN "a" (MP_TAC o SPECL [`om:adele->complex`; `s:complex`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  USE_THEN "e" (MP_TAC o SPECL
   [`erh_tate_arch_gauss (k:A ring) (erh_tate_arch_odd k om)`;
    `s:complex`]) THEN
  ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:complex` THEN
  ASM_REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Two general facts: the reflection s -> 1 - s of an entire function is     *)
(* entire, and an integral is the sum of its parts over a set and over the   *)
(* complement (both parts integrable).                                       *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_EULER_HOLOMORPHIC_REFLECT = prove
 (`!h. h holomorphic_on (:complex)
       ==> (\s. h(Cx(&1) - s)) holomorphic_on (:complex)`,
  MATCH_ACCEPT_TAC HOLOMORPHIC_ON_REFLECT_ONE);;

let ERH_TATE_EULER_INTEGRAL_SPLIT = prove
 (`!(m:(X)measure_space) p q (f:X->complex).
        measure_integrable m (\x. if p x then f x else Cx(&0)) /\
        measure_integrable m (\x. if q x then f x else Cx(&0))
        ==> (!x. q x <=> ~p x)
            ==> measure_integrable m f /\
                measure_integral m f =
                measure_integral m (\x. if p x then f x else Cx(&0)) +
                measure_integral m (\x. if q x then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MEASURE_INTEGRAL_ADD) THEN
  ASM_SMT_TAC[FUN_EQ_THM; COMPLEX_ADD_LID; COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* The entire continuation of a zeta integral (one Fourier direction).       *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_EULER_ZETA_ENTIRE = prove
 (`!(k:A ring) m mi (psi:adele->complex) (om:adele->complex)
    (f:adele->complex) (g:adele->complex) (cf:complex) (c:real)
    (hh:finite_adele->real).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     unitary_hecke_character k om /\
     (?u. ring_unit (adele_ring k) u /\ idele_norm k u = &1 /\
          ~(om u = Cx(&1))) /\
     f IN adelic_schwartz_bruhat k /\ g IN adelic_schwartz_bruhat k /\
     &0 < c /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y)) /\
     (!x. x IN ring_carrier(adele_ring k)
          ==> norm(f x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x) /\
              norm(g x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x)) /\
     (!w. w IN ring_carrier(adele_ring k)
          ==> measure_integral m
                (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v w)) * f v) =
              cf * g w)
     ==> ?Z. Z holomorphic_on (:complex) /\
             !s. &1 < Re s
                 ==> measure_integrable mi
                       (\x. f x * om x * Cx(idele_norm k x) cpow s) /\
                     Z s = measure_integral mi
                             (\x. f x * om x * Cx(idele_norm k x) cpow s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `wb:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  MP_TAC(SPEC_ALL IDELE_NORM_CUT_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL UNITARY_HECKE_CHARACTER_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 (adele_ring (k:A ring)):adele`]
    ADELE_MAP_UNITS_MUL) THEN
  ASM_SIMP_TAC[RING_0] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`; `om:adele->complex`;
    `f:adele->complex`; `c:real`; `hh:finite_adele->real`;
    `{r:real | &1 <= r}`]
   TATE_ZETA_UPPER_HOLOMORPHIC) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "hf") THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`;
    `\x:adele. inv((om:adele->complex) x)`;
    `g:adele->complex`; `c:real`; `hh:finite_adele->real`;
    `{r:real | inv r < &1}`]
   TATE_ZETA_UPPER_HOLOMORPHIC) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_INV_CUT_1];
    DISCH_THEN(LABEL_TAC "hg")] THEN
  EXISTS_TAC
   `\s. measure_integral mi
          (\x:adele. if &1 <= idele_norm (k:A ring) x
                          then (f:adele->complex) x * om x *
                               Cx(idele_norm k x) cpow s
                          else Cx(&0)) +
        cf * inv(Cx(measure_value m (adelic_box k wb))) *
        measure_integral mi
          (\x:adele. if inv(idele_norm k x) < &1
                          then (g:adele->complex) x * inv(om x) *
                               Cx(idele_norm k x) cpow (Cx(&1) - s)
                          else Cx(&0))` THEN
  CONJ_TAC THENL
   [USE_THEN "hg" (ASSUME_TAC o REWRITE_RULE[] o
      MATCH_MP ERH_TATE_EULER_HOLOMORPHIC_REFLECT) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST];
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`; `om:adele->complex`;
    `f:adele->complex`; `c:real`; `hh:finite_adele->real`;
    `{r:real | &1 <= r}`; `s:complex`] TATE_ZETA_UPPER_INTEGRABLE) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "i1") THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`; `m:adele measure_space`;
    `mi:adele measure_space`; `psi:adele->complex`;
    `om:adele->complex`; `f:adele->complex`;
    `g:adele->complex`; `cf:complex`; `ring_1 (k:A ring)`; `c:real`;
    `hh:finite_adele->real`; `{r:real | r < &1}`; `s:complex`]
   TATE_ZETA_LOWER) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ADELE_MAP_UNITS_MUL; REAL_LT_IMP_LE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i3") (LABEL_TAC "e3"))] THEN
  USE_THEN "i1" (fun th1 -> USE_THEN "i3" (fun th3 ->
    MP_TAC(MATCH_MP ERH_TATE_EULER_INTEGRAL_SPLIT (CONJ th1 th3)))) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke L-function of a nontrivial finite-order character is entire.    *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_EULER_L_NONTRIVIAL = prove
 (`!(k:A ring) (om:adele->complex).
        number_field k /\ finite_order_hecke_character k om /\
        ~erh_hecke_trivial k om
        ==> ?f. f holomorphic_on (:complex) /\ erh_hecke_is_l k om {} f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_ORDER_HECKE_CHARACTER_UNITARY) THEN
  SUBGOAL_THEN `hecke_character (k:A ring) (om:adele->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_order_hecke_character]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL FINITE_ORDER_HECKE_CHARACTER_NONTRIVIAL_NORM_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[erh_hecke_trivial]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL ERH_TATE_EULER_CONDUCTOR_IDELE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:finite_adele` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mi:adele measure_space`) THEN
  MP_TAC(SPEC_ALL ADELE_RING_HAAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:adele measure_space`) THEN
  MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o REWRITE_RULE[GSYM NOT_IMP; GSYM NOT_FORALL_THM])) THEN
  MP_TAC(ISPEC `k:A ring` STANDARD_ADELIC_CHARACTER_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `psi = standard_adelic_character (k:A ring)` THEN
  ABBREV_TAC `S = erh_tate_arch_odd (k:A ring) om` THEN
  SUBGOAL_THEN `S SUBSET real_embeddings (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[ERH_TATE_ARCH_ODD_SUBSET]; ALL_TAC] THEN
  (* The Fourier transform of the test function. *)
  MP_TAC(SPEC_ALL ERH_TATE_ARCH_FOURIER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:real` (X_CHOOSE_THEN
   `nu:finite_adele measure_space` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "four"))))) THEN
  ABBREV_TAC
   `hd = \y:finite_adele.
           measure_integral (nu:finite_adele measure_space)
            (\v. (psi:adele->complex)
                 (ring_0(infinite_adele_ring (k:A ring)),
                  ring_neg (finite_adele_ring(ring_of_integers k))
                   (ring_mul (finite_adele_ring(ring_of_integers k)) v y)) *
                 erh_tate_euler_ind k d v)` THEN
  SUBGOAL_THEN
   `schwartz_bruhat (finite_adele_topology (ring_of_integers (k:A ring)))
                    (erh_tate_euler_ind k (d:finite_adele)) /\
    schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                    (hd:finite_adele->complex)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_TATE_EULER_IND_SCHWARTZ_BRUHAT;
     FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = \x:adele. erh_tate_arch_gauss k S (FST x) *
                       erh_tate_euler_ind k (d:finite_adele) (SND x)` THEN
  ABBREV_TAC
   `g = \x:adele. erh_tate_arch_gauss k S (FST x) *
                       (hd:finite_adele->complex) (SND x)` THEN
  ABBREV_TAC
   `hh = \y:finite_adele. norm(erh_tate_euler_ind k (d:finite_adele) y) +
                        norm((hd:finite_adele->complex) y)` THEN
  (* The entire continuation of the zeta integral of f. *)
  MP_TAC(ISPECL [`k:A ring`; `m:adele measure_space`;
    `mi:adele measure_space`; `psi:adele->complex`;
    `om:adele->complex`; `f:adele->complex`;
    `g:adele->complex`; `Cx cm * (--ii) pow CARD(S:(A->complex)->bool)`;
    `pi / &2`; `hh:finite_adele->real`] ERH_TATE_EULER_ZETA_ENTIRE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ERH_TATE_ARCH_SCHWARTZ_BRUHAT];
      ASM_SMT_TAC[ERH_TATE_ARCH_SCHWARTZ_BRUHAT];
      MP_TAC PI_POS THEN REAL_ARITH_TAC;
      ASM_SMT_TAC[NORM_POS_LE];
      EXPAND_TAC "hh" THEN ASM_SIMP_TAC[CX_ADD; TBND_SCHWARTZ_BRUHAT_ADD;
        SCHWARTZ_BRUHAT_NORM; ETA_AX];
      ASM_SMT_TAC[COMPLEX_NORM_MUL; REAL_LE_MUL2; NORM_POS_LE;
        ERH_TATE_ARCH_GAUSS_MAJORANT; ERH_TATE_ARCH_ADELE_FST];
      X_GEN_TAC `w:adele` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["f"; "g"; "hd"] THEN
      ASM_SMT_TAC[COMPLEX_MUL_AC]];
    DISCH_THEN(X_CHOOSE_THEN `Z:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeta")))] THEN
  (* The Euler product with its Gamma factor. *)
  MP_TAC(SPEC_ALL ERH_TATE_EULER_STANDARD_PRODUCT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "euler"))) THEN
  EXISTS_TAC
   `\s. inv(Cx c0) * inv(erh_tate_arch_gamma (k:A ring) S s) *
        (Z:complex->complex) s` THEN
  ASM_SIMP_TAC[erh_hecke_is_l; NOT_IN_EMPTY; HOLOMORPHIC_ON_MUL;
    HOLOMORPHIC_ON_CONST; ERH_TATE_ARCH_GAMMA_INV_HOLOMORPHIC] THEN
  SUBGOAL_THEN
   `!z. (\s. inv(Cx c0) * inv(erh_tate_arch_gamma (k:A ring) S s) *
             (Z:complex->complex) s) analytic_on {z}`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
    EXISTS_TAC `(:complex)` THEN ASM_SIMP_TAC[SUBSET_UNIV; ANALYTIC_ON_OPEN;
      OPEN_UNIV; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
      ERH_TATE_ARCH_GAMMA_INV_HOLOMORPHIC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_HECKE_MERO_NF_ANALYTIC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  EXPAND_TAC "f" THEN
  USE_THEN "euler" (MP_TAC o C MP (ASSUME `&1 < Re s`) o SPEC `s:complex`) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex`
   (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPEC_ALL ERH_TATE_ARCH_GAMMA_NONZERO) THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 < x ==> &0 < x`] THEN
  SUBGOAL_THEN `~(Cx c0 = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ];
      CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations.                                            *)
(* ------------------------------------------------------------------------- *)

