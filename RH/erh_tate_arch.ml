(* ========================================================================= *)
(* The archimedean local theory of Tate's thesis at the real and complex     *)
(* places, for every number field.                                           *)
(*                                                                           *)
(* Encodings (the conventions of the library adeles, FLT/adele_ring.ml)      *)
(*  - k:A ring with number_field k. An infinite adele is a family z of       *)
(*    complex numbers on the complex embeddings with z(cnj o e) = cnj(z e);  *)
(*    at a real embedding e the value z e is real, its coordinate is         *)
(*    Re(z e). The real places are indexed by the real embeddings            *)
(*    e IN real_embeddings k (one embedding per real place).                 *)
(*  - The parity of a finite-order Hecke character om at a real embedding e  *)
(*    is the library value hecke_arch_character k om e (--Cx(&1)), which is  *)
(*    1 or -1 (ERH_TATE_ARCH_SIGN); erh_tate_arch_odd k om is the set of the *)
(*    real embeddings where it is -1.                                        *)
(*  - The archimedean test function with odd set S (S a set of real          *)
(*    embeddings) is erh_tate_arch_gauss k S z, the product of the Re(z e)   *)
(*    over e in S times exp(-pi sum norm(z e)^2), the sum over all the       *)
(*    complex embeddings e: x exp(-pi x^2) at a real place of S,             *)
(*    exp(-pi x^2) at the other real places and exp(-2 pi |z|^2) at a        *)
(*    complex place. For S empty it is the Gaussian of the library standard  *)
(*    function.                                                              *)
(*  - The local factors: erh_tate_arch_gamma_r a s =                         *)
(*    pi^(-(s + a)/2) Gamma((s + a)/2) and erh_tate_arch_gamma k S s, the    *)
(*    product of erh_tate_arch_gamma_r (a = 1 on S, a = 0 off S) over the    *)
(*    real embeddings times ((2 pi)^-s Gamma(s))^r2, r2 the number of        *)
(*    complex places.                                                        *)
(*  - Measures: the real line carries pushforward_measure drop (:real)       *)
(*    lebesgue_measure (HAAR_MEASURE_REAL_LEBESGUE), C carries               *)
(*    measure_scale (&2) lebesgue_measure (TWYL_COMPLEX_HAAR), as the        *)
(*    library. Global statements hold for every Haar measure with a          *)
(*    positive constant c (as the library statements).                       *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*   ERH_TATE_ARCH_SIGN, ERH_TATE_ARCH_ODD_SUBSET,                           *)
(*   ERH_TATE_ARCH_CHARACTER, ERH_TATE_ARCH_GAUSS_CHARACTER                  *)
(*       om on the infinite ideles is the product of the signs at the odd    *)
(*       real places;                                                        *)
(*   ERH_TATE_ARCH_ZETA, ERH_TATE_ARCH_ZETA_CHARACTER                        *)
(*       the factorization of the integral over the infinite ideles;         *)
(*   ERH_TATE_ARCH_GAMMA_NONZERO, ERH_TATE_ARCH_GAMMA_INV_HOLOMORPHIC        *)
(*       the Gamma factor is nonzero on Re s > 0, its inverse is entire;     *)
(*   ERH_TATE_ARCH_FOURIER   the transform of the tensor of the test         *)
(*       function and a Schwartz-Bruhat function of the finite adeles: the   *)
(*       odd Gaussian goes to -i y exp(-pi y^2) (generalizes                 *)
(*       GAUSSIAN_TENSOR_FOURIER_FINITE, with one constant for all S);       *)
(*   ERH_TATE_ARCH_SCHWARTZ_BRUHAT, ERH_TATE_ARCH_GAUSS_MAJORANT             *)
(*       the test function is Schwartz-Bruhat and has a Gaussian majorant.   *)
(*                                                                           *)
(* Internal lemmas of general use: ERH_TATE_ARCH_POSITIVE_TRIVIAL (a         *)
(* finite-order character is 1 on the infinite ideles with positive real     *)
(* components), ERH_TATE_ARCH_OM_SGNID (its value on a sign idele),          *)
(* ERH_TATE_ARCH_REAL_GAMMA_INTEGRAL (the Gamma integral over R),            *)
(* ERH_TATE_ARCH_MIXED_PRODUCT_HAAR (a product Haar measure of the mixed     *)
(* space), ERH_TATE_ARCH_INFINITE_ADELE_INTEGRAL (the integral over the      *)
(* infinite adeles), ERH_TATE_ARCH_MIXED_ODD_SCHWARTZ and                    *)
(* ERH_TATE_ARCH_MIXED_ODD_FOURIER (the odd Gaussians of the mixed space:    *)
(* Schwartz, and their transforms for every Haar measure).                   *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 52 of the 56 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
type_invention_error := false;;
needs "FLT/artinidele.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_zeta.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_standard.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_euler.ml";;
type_invention_error := false;;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Multivariate/complex_ring.ml";;
needs "FLT/tatelocal_fourier.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/haarconstruct.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let erh_tate_arch_gauss = new_definition
 `erh_tate_arch_gauss (k:A ring) (S:(A->complex)->bool)
                      (z:(A->complex)->complex) =
        Cx(product S (\e. Re(z e))) *
        Cx(exp(--pi * sum (complex_embeddings k) (\e. norm(z e) pow 2)))`;;

let erh_tate_arch_odd = new_definition
 `erh_tate_arch_odd (k:A ring)
    (om:adele->complex) =
        {e | e IN real_embeddings k /\
             hecke_arch_character k om e (--Cx(&1)) = --Cx(&1)}`;;

let erh_tate_arch_gamma_r = new_definition
 `erh_tate_arch_gamma_r (a:num) (s:complex) =
        Cx pi cpow (--((s + Cx(&a)) / Cx(&2))) *
        cgamma((s + Cx(&a)) / Cx(&2))`;;

let erh_tate_arch_gamma = new_definition
 `erh_tate_arch_gamma (k:A ring) (S:(A->complex)->bool) (s:complex) =
        cproduct (real_embeddings k)
          (\e. erh_tate_arch_gamma_r (if e IN S then 1 else 0) s) *
        (Cx(&2 * pi) cpow (--s) * cgamma s) pow
        CARD(complex_infinite_places k)`;;

(* ------------------------------------------------------------------------- *)
(* The local zeta integrals at R and C. The integral over R of               *)
(* |x|^a exp(-pi x^2) |x|^(s-1) is twice a Gauss-Mellin integral over        *)
(* x > 0 (COMPLEX_GAUSS_MELLIN); the complex one is the library              *)
(* COMPLEX_GAUSSIAN_NORM_POWER_INTEGRAL.                                     *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_ARCH_REAL_GAMMA_INTEGRAL = prove
 (`!a s. &0 < Re s
         ==> (\t:real^1. Cx(abs(drop t) pow a * exp(--pi * drop t pow 2)) *
                         Cx(abs(drop t)) cpow (s - Cx(&1)))
             absolutely_integrable_on (:real^1) /\
             integral (:real^1)
               (\t. Cx(abs(drop t) pow a * exp(--pi * drop t pow 2)) *
                    Cx(abs(drop t)) cpow (s - Cx(&1))) =
             erh_tate_arch_gamma_r a s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `FF = \t:real^1. Cx(abs(drop t) pow a * exp(--pi * drop t pow 2)) *
                            Cx(abs(drop t)) cpow (s - Cx(&1))` THEN
  ABBREV_TAC `u = (s + Cx(&a)) / Cx(&2)` THEN
  SUBGOAL_THEN `&0 < Re u` ASSUME_TAC THENL
   [ASM_SMT_TAC[RE_DIV_CX; RE_ADD; RE_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`pi`; `u:complex`] COMPLEX_GAUSS_MELLIN) THEN
  ASM_REWRITE_TAC[PI_POS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:real^1. t IN {t | &0 < drop t}
       ==> Cx(drop t) cpow (Cx(&2) * u - Cx(&1)) *
           cexp(--Cx(pi * drop t pow 2)) = (FF:real^1->complex) t`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    EXPAND_TAC "FF" THEN EXPAND_TAC "u" THEN
    SIMP_TAC[ASSUME `&0 < drop(t:real^1)`;
             REAL_ARITH `&0 < x ==> abs x = x`] THEN
    SUBGOAL_THEN `Cx(&2) * (s + Cx(&a)) / Cx(&2) - Cx(&1) =
                  (s - Cx(&1)) + Cx(&a)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    SIMP_TAC[CPOW_ADD; CPOW_N; CX_INJ; REAL_LT_IMP_NZ; ASSUME `&0 < drop(t:real^1)`;
      CX_MUL; CX_POW; CX_EXP; CX_NEG; COMPLEX_MUL_LNEG] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ABBREV_TAC `P = {t:real^1 | &0 < drop t}` THEN
  SUBGOAL_THEN
   `(FF:real^1->complex) absolutely_integrable_on P /\
    (FF has_integral (cgamma u / (Cx(&2) * Cx pi cpow u))) P`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[ABSOLUTELY_INTEGRABLE_EQ];
      MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
      ASM_SMT_TAC[HAS_INTEGRAL_INTEGRAL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:real^1. (FF:real^1->complex)(--t) = FF t` ASSUME_TAC THENL
   [ASM_SMT_TAC[DROP_NEG; REAL_POW_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(FF:real^1->complex) absolutely_integrable_on (IMAGE (--) P) /\
    (FF has_integral (cgamma u / (Cx(&2) * Cx pi cpow u))) (IMAGE (--) P)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_REFLECT_GEN; GSYM HAS_INTEGRAL_REFLECT_GEN;
      ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `P INTER IMAGE (--) P = {}:real^1->bool` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[DROP_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `negligible((P UNION IMAGE (--) P) DIFF (:real^1) UNION
               (:real^1) DIFF (P UNION IMAGE (--) P))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 0:real^1}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING] THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_DIFF; IN_UNIV; IN_IMAGE; IN_ELIM_THM;
                IN_SING; DE_MORGAN_THM; NOT_EXISTS_THM] THEN
    ASM_SMT_TAC[VECTOR_NEG_NEG; DROP_NEG; DROP_EQ; DROP_VEC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((FF:real^1->complex) has_integral
     (cgamma u / (Cx(&2) * Cx pi cpow u) +
      cgamma u / (Cx(&2) * Cx pi cpow u))) (:real^1) /\
    FF absolutely_integrable_on (:real^1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_INTEGRAL_SPIKE_SET; HAS_INTEGRAL_UNION; NEGLIGIBLE_EMPTY;
      ABSOLUTELY_INTEGRABLE_SPIKE_SET; ABSOLUTELY_INTEGRABLE_UNION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  EXPAND_TAC "u" THEN
  REWRITE_TAC[erh_tate_arch_gamma_r; CPOW_NEG] THEN
  SUBGOAL_THEN `~(Cx pi cpow ((s + Cx(&a)) / Cx(&2)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CPOW_EQ_0; CX_INJ; PI_NZ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* A finite-order Hecke character on the infinite ideles. The sign idele of  *)
(* a set W of real embeddings (-1 on W, 1 elsewhere) is a unit; om on it is  *)
(* the product of the signs; om is 1 on the units with positive real         *)
(* components (n-th powers, n the order of om); every unit is a sign idele   *)
(* times such a unit.                                                        *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_ARCH_REAL_EMBEDDINGS = prove
 (`!k:A ring.
        number_field k
        ==> FINITE(real_embeddings k) /\
            real_embeddings k SUBSET complex_embeddings k`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `real_embeddings (k:A ring) SUBSET complex_embeddings k`
  ASSUME_TAC THENL
   [SIMP_TAC[real_embeddings; SUBSET; IN_ELIM_THM];
    ASM_SMT_TAC[FINITE_SUBSET; FINITE_COMPLEX_EMBEDDINGS]]);;

let ERH_TATE_ARCH_ODD_SUBSET = prove
 (`!(k:A ring) om.
        number_field k
        ==> erh_tate_arch_odd k om SUBSET real_embeddings k /\
            FINITE(erh_tate_arch_odd k om)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [SIMP_TAC[erh_tate_arch_odd; SUBSET; IN_ELIM_THM];
    ASM_SMT_TAC[FINITE_SUBSET; ERH_TATE_ARCH_REAL_EMBEDDINGS]]);;

let ERH_TATE_ARCH_CNJ_IN = prove
 (`!(k:A ring) T g.
        T SUBSET real_embeddings k /\ g IN complex_embeddings k
        ==> (RESTRICTION (ring_carrier k) (cnj o g) IN T <=> g IN T)`,
  ASM_SMT_TAC[REAL_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ]);;

let ERH_TATE_ARCH_SGNID_UNIT = prove
 (`!(k:A ring) T.
        T SUBSET real_embeddings k
        ==> ring_unit (infinite_adele_ring k)
              (RESTRICTION (complex_embeddings k)
                 (\g. if g IN T then --Cx(&1) else Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
              IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  CONJ_TAC THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; ERH_TATE_ARCH_CNJ_IN] THEN
    COND_CASES_TAC THEN REWRITE_TAC[CNJ_NEG; CNJ_CX];
    ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_NEG_EQ_0; CX_INJ; REAL_OF_NUM_EQ; ARITH]]);;

let ERH_TATE_ARCH_IDELE_UNIT = prove
 (`!(k:A ring) z.
        ring_unit (infinite_adele_ring k) z
        ==> (z,ring_1(finite_adele_ring(ring_of_integers k))) IN
            group_carrier(unit_group(adele_ring k))`,
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1]);;

let ERH_TATE_ARCH_OM_MUL = prove
 (`!(k:A ring) om z w.
        hecke_character k om /\
        ring_unit (infinite_adele_ring k) z /\
        ring_unit (infinite_adele_ring k) w
        ==> om(ring_mul (infinite_adele_ring k) z w,
               ring_1(finite_adele_ring(ring_of_integers k))) =
            om(z,ring_1(finite_adele_ring(ring_of_integers k))) *
            om(w,ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hecke_character]) THEN
  REWRITE_TAC[group_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(z:(A->complex)->complex),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`;
    `(w:(A->complex)->complex),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`] o
    last o CONJUNCTS) THEN
  ASM_SIMP_TAC[ERH_TATE_ARCH_IDELE_UNIT; UNIT_GROUP; COMPLEX_RING_CLAUSES; adele_ring;
    PROD_RING; RING_MUL_LID; RING_1]);;

let ERH_TATE_ARCH_OM_ONE = prove
 (`!(k:A ring) om.
        hecke_character k om
        ==> om(ring_1(infinite_adele_ring k),
               ring_1(finite_adele_ring(ring_of_integers k))) = Cx(&1)`,
  ASM_SMT_TAC[hecke_character; group_homomorphism; UNIT_GROUP; COMPLEX_RING_CLAUSES;
    adele_ring; PROD_RING]);;

let ERH_TATE_ARCH_HCA_SGNID = prove
 (`!(k:A ring) om e.
        e IN real_embeddings k
        ==> hecke_arch_character k om e (--Cx(&1)) =
            om(RESTRICTION (complex_embeddings k)
                 (\g. if g IN {e} then --Cx(&1) else Cx(&1)),
               ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_arch_character] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[PAIR_EQ; RESTRICTION_EXTENSION; REAL_EMBEDDINGS_CNJ]);;

let ERH_TATE_ARCH_SGNID_SQUARE = prove
 (`!(k:A ring) W.
        ring_mul (infinite_adele_ring k)
          (RESTRICTION (complex_embeddings k)
             (\g. if g IN W then --Cx(&1) else Cx(&1)))
          (RESTRICTION (complex_embeddings k)
             (\g. if g IN W then --Cx(&1) else Cx(&1))) =
        ring_1(infinite_adele_ring k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN CONV_TAC COMPLEX_RING);;

let ERH_TATE_ARCH_SIGN = prove
 (`!(k:A ring) om e.
        number_field k /\ finite_order_hecke_character k om /\
        e IN real_embeddings k
        ==> hecke_arch_character k om e (--Cx(&1)) =
            (if e IN erh_tate_arch_odd k om then --Cx(&1) else Cx(&1))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[erh_tate_arch_odd; IN_ELIM_THM] THEN
  MATCH_MP_TAC(MESON[COMPLEX_FIELD
    `x pow 2 = Cx(&1) /\ ~(x = --Cx(&1)) ==> x = Cx(&1)`]
   `x pow 2 = Cx(&1) ==> x = (if x = --Cx(&1) then --Cx(&1) else Cx(&1))`) THEN
  ASM_SIMP_TAC[ERH_TATE_ARCH_HCA_SGNID; COMPLEX_POW_2] THEN
  ASM_SMT_TAC[ERH_TATE_ARCH_OM_MUL; ERH_TATE_ARCH_SGNID_UNIT; ERH_TATE_ARCH_SGNID_SQUARE;
    ERH_TATE_ARCH_OM_ONE; finite_order_hecke_character]);;

let ERH_TATE_ARCH_OM_SGNID = prove
 (`!(k:A ring) om W.
        hecke_character k om /\ FINITE W /\ W SUBSET real_embeddings k
        ==> om(RESTRICTION (complex_embeddings k)
                 (\g. if g IN W then --Cx(&1) else Cx(&1)),
               ring_1(finite_adele_ring(ring_of_integers k))) =
            cproduct W (\e. hecke_arch_character k om e (--Cx(&1)))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES] THEN ASM_SMT_TAC[INFINITE_ADELE_RING;
     ERH_TATE_ARCH_OM_ONE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e:A->complex`; `W:(A->complex)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  SUBGOAL_THEN
   `RESTRICTION (complex_embeddings k)
      (\g. if g IN e INSERT W then --Cx(&1) else Cx(&1)) =
    ring_mul (infinite_adele_ring (k:A ring))
      (RESTRICTION (complex_embeddings k)
         (\g. if g IN {e} then --Cx(&1) else Cx(&1)))
      (RESTRICTION (complex_embeddings k)
         (\g. if g IN W then --Cx(&1) else Cx(&1)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_CASES_TAC `g:A->complex = e` THEN ASM_REWRITE_TAC[] THEN
    REPEAT(COND_CASES_TAC) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[ERH_TATE_ARCH_OM_MUL; ERH_TATE_ARCH_SGNID_UNIT; ERH_TATE_ARCH_HCA_SGNID]);;

let ERH_TATE_ARCH_POSITIVE_ROOT = prove
 (`!(k:A ring) n z.
        ~(n = 0) /\ ring_unit (infinite_adele_ring k) z /\
        (!e. e IN real_embeddings k ==> &0 < Re(z e))
        ==> ?w. ring_unit (infinite_adele_ring k) w /\
                !g. g IN complex_embeddings k ==> w g pow n = z g`,
  (REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ABBREV_TAC `c = \g:A->complex. RESTRICTION (ring_carrier k) (cnj o g)`) THEN
  (SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> (c:(A->complex)->(A->complex)) g IN complex_embeddings k /\
            c(c g) = g /\ (c g = g <=> g IN real_embeddings k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ; REAL_EMBEDDINGS_CNJ];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`c:(A->complex)->(A->complex)`;
                 `complex_embeddings (k:A ring) DIFF real_embeddings k`]
    TLVL_INVOLUTION_SECTION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `t:(A->complex)->bool`)]) THEN
  (MP_TAC(GEN `a:complex`
   (SPEC_ALL EXISTS_COMPLEX_ROOT)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `rt:complex->complex`)) THEN
  (SUBGOAL_THEN
   `!g:A->complex. g IN real_embeddings k ==> real(z g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_CNJ; REAL_EMBEDDINGS_CNJ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!g:A->complex. RESTRICTION (ring_carrier k) (cnj o g) =
                   (c:(A->complex)->(A->complex)) g`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC]) THEN
  (ABBREV_TAC
   `w = RESTRICTION (complex_embeddings (k:A ring))
      (\g. if g IN real_embeddings k
           then Cx(root n (Re((z:(A->complex)->complex) g)))
           else if g IN t then (rt:complex->complex)(z g)
           else cnj(rt(z((c:(A->complex)->(A->complex)) g))))`) THEN
  (SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> (w:(A->complex)->complex) g =
            if g IN real_embeddings k
            then Cx(root n (Re((z:(A->complex)->complex) g)))
            else if g IN t then (rt:complex->complex)(z g)
            else cnj(rt(z((c:(A->complex)->(A->complex)) g)))`
  ASSUME_TAC THENL [EXPAND_TAC "w" THEN SIMP_TAC[RESTRICTION]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> (w:(A->complex)->complex) g pow n = z g`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_POW; REAL_POW_ROOT; REAL; CNJ_POW];
    ALL_TAC]) THEN
  (EXISTS_TAC `w:(A->complex)->complex` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
    ASM_SMT_TAC[CNJ_CX; CNJ_CNJ];
    ASM_SMT_TAC[COMPLEX_POW_ZERO]]));;

let ERH_TATE_ARCH_POSITIVE_TRIVIAL = prove
 (`!(k:A ring) om z.
        finite_order_hecke_character k om /\
        ring_unit (infinite_adele_ring k) z /\
        (!e. e IN real_embeddings k ==> &0 < Re(z e))
        ==> om(z,ring_1(finite_adele_ring(ring_of_integers k))) = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_order_hecke_character] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ERH_TATE_ARCH_POSITIVE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `fa1:finite_adele =
    ring_1(finite_adele_ring(ring_of_integers (k:A ring)))` THEN
  SUBGOAL_THEN
   `!m. group_pow (unit_group(adele_ring (k:A ring))) (w,fa1) m =
        (RESTRICTION (complex_embeddings k) (\g. w g pow m),fa1)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; UNIT_GROUP] THEN
    EXPAND_TAC "fa1" THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING; complex_pow] THEN
    ASM_SMT_TAC[PAIR_EQ; RING_MUL_LID; RING_1; RESTRICTION_EXTENSION;
      RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (complex_embeddings (k:A ring))
      (\g. (w:(A->complex)->complex) g pow n) = z`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `g:A->complex` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC_ALL INFINITE_ADELE_EXTENSIONAL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[ERH_TATE_ARCH_IDELE_UNIT; GROUP_HOMOMORPHISM_POW; hecke_character;
    GROUP_POW_UNIT_GROUP_COMPLEX_RING]);;

let ERH_TATE_ARCH_SIGN_PRODUCT = prove
 (`!N O:B->bool.
        FINITE N /\ FINITE O
        ==> cproduct N (\e. if e IN O then --Cx(&1) else Cx(&1)) =
            Cx(product O (\e. if e IN N then --(&1) else &1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\e:B. if e IN O then --Cx(&1) else Cx(&1)) =
    (\e. Cx(if e IN O then --(&1) else &1))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CX_NEG];
    ASM_SIMP_TAC[GSYM CX_PRODUCT]] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM PRODUCT_RESTRICT_SET] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]);;

let ERH_TATE_ARCH_CHARACTER = prove
 (`!(k:A ring) om z.
        number_field k /\ finite_order_hecke_character k om /\
        ring_unit (infinite_adele_ring k) z
        ==> om(z,ring_1(finite_adele_ring(ring_of_integers k))) =
            Cx(product (erh_tate_arch_odd k om) (\e. real_sgn(Re(z e))))`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_order_hecke_character]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_TATE_ARCH_REAL_EMBEDDINGS) THEN
  MP_TAC(SPEC_ALL ERH_TATE_ARCH_ODD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `N = {e | e IN real_embeddings k /\
                       Re((z:(A->complex)->complex) e) < &0}` THEN
  SUBGOAL_THEN `N SUBSET real_embeddings (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN SIMP_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(N:(A->complex)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!e:A->complex. e IN real_embeddings k ==> real(z e) /\ ~(Re(z e) = &0)`
  (LABEL_TAC "zr") THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_unit (infinite_adele_ring k) (z:(A->complex)->complex)` THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM] THEN ASM_SMT_TAC[REAL_EMBEDDINGS_CNJ; REAL_CNJ; real;
                  COMPLEX_EQ; RE_CX; IM_CX];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `sg = RESTRICTION (complex_embeddings (k:A ring))
           (\g. if g IN N then --Cx(&1) else Cx(&1))` THEN
  SUBGOAL_THEN `ring_unit (infinite_adele_ring (k:A ring)) sg` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_TATE_ARCH_SGNID_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `zp = ring_mul (infinite_adele_ring (k:A ring)) sg z` THEN
  SUBGOAL_THEN `ring_unit (infinite_adele_ring (k:A ring)) zp` ASSUME_TAC THENL
   [EXPAND_TAC "zp" THEN ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(om(z,ring_1(finite_adele_ring(ring_of_integers k))):complex) =
    om(ring_mul (infinite_adele_ring (k:A ring)) sg zp,
       ring_1(finite_adele_ring(ring_of_integers k)))`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN EXPAND_TAC "zp" THEN
    SUBGOAL_THEN `(sg:(A->complex)->complex) IN
                  ring_carrier(infinite_adele_ring k) /\
                  (z:(A->complex)->complex) IN
                  ring_carrier(infinite_adele_ring k)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_MUL_ASSOC; ERH_TATE_ARCH_SGNID_SQUARE; RING_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_TATE_ARCH_OM_MUL] THEN
  SUBGOAL_THEN
   `om(zp:(A->complex)->complex,
       ring_1(finite_adele_ring(ring_of_integers (k:A ring)))) = Cx(&1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_TATE_ARCH_POSITIVE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "zr" (MP_TAC o SPEC `e:A->complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["zp"; "sg"] THEN
    SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION;
      ASSUME `(e:A->complex) IN complex_embeddings k`] THEN
    EXPAND_TAC "N" THEN
    ASM_SMT_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID; RE_NEG];
    ALL_TAC] THEN
  EXPAND_TAC "sg" THEN ASM_SIMP_TAC[ERH_TATE_ARCH_OM_SGNID; COMPLEX_MUL_RID] THEN
  TRANS_TAC EQ_TRANS
   `cproduct N (\e:A->complex.
       if e IN erh_tate_arch_odd k om then --Cx(&1) else Cx(&1))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_EQ; ERH_TATE_ARCH_SIGN];
    ASM_SIMP_TAC[ERH_TATE_ARCH_SIGN_PRODUCT] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "zr" (MP_TAC o SPEC `e:A->complex`) THEN
    STRIP_TAC THEN
    EXPAND_TAC "N" THEN
    ASM_SMT_TAC[real_sgn]]));;

let ERH_TATE_ARCH_GAUSS_CHARACTER = prove
 (`!(k:A ring) om z.
        number_field k /\ finite_order_hecke_character k om /\
        ring_unit (infinite_adele_ring k) z
        ==> erh_tate_arch_gauss k (erh_tate_arch_odd k om) z *
            om(z,ring_1(finite_adele_ring(ring_of_integers k))) =
            Cx(product (erh_tate_arch_odd k om) (\e. abs(Re(z e)))) *
            Cx(exp(--pi * sum (complex_embeddings k) (\e. norm(z e) pow 2)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ERH_TATE_ARCH_CHARACTER; erh_tate_arch_gauss;
    GSYM CX_MUL] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(REAL_RING `a * c = d ==> (a * b) * c = d * b:real`) THEN
  ASM_SMT_TAC[PRODUCT_MUL; PRODUCT_EQ; real_sgn; ERH_TATE_ARCH_ODD_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The Gamma factor.                                                         *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_ARCH_GAMMA_R_NONZERO = prove
 (`!a s. &0 < Re s ==> ~(erh_tate_arch_gamma_r a s = Cx(&0))`,
  ASM_SMT_TAC[erh_tate_arch_gamma_r; COMPLEX_ENTIRE; CPOW_EQ_0; PI_NZ;
    CGAMMA_NONZERO_RE_POS; RE_DIV_CX; RE_ADD; RE_CX]);;

let ERH_TATE_ARCH_GAMMA_NONZERO = prove
 (`!(k:A ring) S s.
        number_field k /\ &0 < Re s
        ==> ~(erh_tate_arch_gamma k S s = Cx(&0))`,
  ASM_SMT_TAC[erh_tate_arch_gamma; COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; CPOW_EQ_0; CX_INJ;
    CPRODUCT_EQ_0; ERH_TATE_ARCH_REAL_EMBEDDINGS;
    ERH_TATE_ARCH_GAMMA_R_NONZERO; CGAMMA_NONZERO_RE_POS; PI_POS]);;

let ERH_TATE_ARCH_RECIP_CGAMMA_AFFINE = prove
 (`!c. (\s. inv(cgamma((s + c) / Cx(&2)))) holomorphic_on (:complex)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\s. inv(cgamma((s + c) / Cx(&2)))) =
    (inv o cgamma) o (\s. (s + c) / Cx(&2))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_COMPOSE; HOLOMORPHIC_ON_RECIP_CGAMMA; complex_div;
    HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID]);;

let ERH_TATE_ARCH_GAMMA_INV_HOLOMORPHIC = prove
 (`!(k:A ring) S.
        number_field k
        ==> (\s. inv(erh_tate_arch_gamma k S s)) holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_TATE_ARCH_REAL_EMBEDDINGS) THEN
  ASM_SIMP_TAC[erh_tate_arch_gamma; COMPLEX_INV_MUL; GSYM COMPLEX_POW_INV;
    GSYM CPRODUCT_INV] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[erh_tate_arch_gamma_r; COMPLEX_INV_MUL; CPOW_NEG;
                COMPLEX_INV_INV] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    ASM_SIMP_TAC[ERH_TATE_ARCH_RECIP_CGAMMA_AFFINE; HOLOMORPHIC_ON_CPOW_RIGHT; complex_div;
      HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID];
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    REWRITE_TAC[CPOW_NEG; COMPLEX_INV_INV] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_SMT_TAC[HOLOMORPHIC_ON_CPOW_RIGHT;
      HOLOMORPHIC_ON_ID; o_DEF; HOLOMORPHIC_ON_RECIP_CGAMMA]]);;

(* ------------------------------------------------------------------------- *)
(* The zeta integral over the infinite ideles. The mixed space (R at the     *)
(* real places, C at the complex places) carries a product Haar measure for  *)
(* which the integral of a product function is the product of the            *)
(* integrals (TWYL_HAAR_PRODUCT_INTEGRAL, TWYL_PROD_INTEGRAL_TENSOR); every  *)
(* Haar measure of the infinite adeles pushes forward to a multiple of it;   *)
(* the integrand                                                             *)
(* is a product function in mixed coordinates; the density of the s-part     *)
(* measure (S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY) gives the        *)
(* integral over the ideles with unit finite part.                           *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_ARCH_MIXED_PRODUCT_HAAR = prove
 (`!k:A ring.
        number_field k
        ==> ?mp. haar_measure (ring_additive_group(mixed_space_ring k))
                              (mixed_space_topology k) mp /\
                 !fr fc.
                   (!v. v IN real_infinite_places k
                        ==> measure_integrable
                              (pushforward_measure (drop:real^1->real) (:real)
                                 (lebesgue_measure:(real^1)measure_space))
                              (fr v)) /\
                   (!w. w IN complex_infinite_places k
                        ==> measure_integrable
                              (measure_scale (&2)
                                 (lebesgue_measure:complex measure_space))
                              (fc w))
                   ==> measure_integrable mp
                        (\x. cproduct (real_infinite_places k)
                               (\v. fr v (FST x v)) *
                             cproduct (complex_infinite_places k)
                               (\w. fc w (SND x w))) /\
                       measure_integral mp
                        (\x. cproduct (real_infinite_places k)
                               (\v. fr v (FST x v)) *
                             cproduct (complex_infinite_places k)
                               (\w. fc w (SND x w))) =
                       cproduct (real_infinite_places k)
                         (\v. measure_integral
                               (pushforward_measure (drop:real^1->real) (:real)
                                  (lebesgue_measure:(real^1)measure_space))
                               (fr v)) *
                       cproduct (complex_infinite_places k)
                         (\w. measure_integral
                               (measure_scale (&2)
                                  (lebesgue_measure:complex measure_space))
                               (fc w))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FINITE_INFINITE_PLACES_REAL_COMPLEX) THEN
  MP_TAC(ISPECL
   [`real_infinite_places (k:A ring)`;
    `\v:A->real. ring_additive_group real_ring`;
    `\v:A->real. euclideanreal`;
    `\v:A->real. pushforward_measure (drop:real^1->real) (:real)
                   (lebesgue_measure:(real^1)measure_space)`]
   TWYL_HAAR_PRODUCT_INTEGRAL) THEN
  ASM_REWRITE_TAC[HAAR_MEASURE_REAL_LEBESGUE; SECOND_COUNTABLE_EUCLIDEANREAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `mr:((A->real)->real)measure_space`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "R"))) THEN
  MP_TAC(ISPECL
   [`complex_infinite_places (k:A ring)`;
    `\v:A->real. ring_additive_group complex_ring`;
    `\v:A->real. (euclidean:complex topology)`;
    `\v:A->real. measure_scale (&2) (lebesgue_measure:complex measure_space)`]
   TWYL_HAAR_PRODUCT_INTEGRAL) THEN
  ASM_REWRITE_TAC[TWYL_COMPLEX_HAAR; SECOND_COUNTABLE_EUCLIDEAN] THEN
  DISCH_THEN(X_CHOOSE_THEN `mc:((A->real)->complex)measure_space`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "C"))) THEN
  EXISTS_TAC
   `prod_measure (mr:((A->real)->real)measure_space)
                 (mc:((A->real)->complex)measure_space)` THEN
  ASM_SMT_TAC[mixed_space_ring; mixed_space_topology; RING_ADDITIVE_GROUP_PROD_RING;
    RING_ADDITIVE_GROUP_PRODUCT_RING; HAAR_MEASURE_PROD_GROUP; TWYL_PROD_INTEGRAL_TENSOR;
    HAAR_MEASURE_SIGMA_FINITE; SECOND_COUNTABLE_PRODUCT_TOPOLOGY; FINITE_IMP_COUNTABLE;
      SECOND_COUNTABLE_EUCLIDEANREAL; SECOND_COUNTABLE_EUCLIDEAN]);;

let ERH_TATE_ARCH_REAL_PLACES_BIJ = prove
 (`!k:A ring.
        (!v. v IN real_infinite_places k
             ==> infinite_place_embedding k v IN real_embeddings k /\
                 (\x. norm(infinite_place_embedding k v x)) = v) /\
        (!e. e IN real_embeddings k
             ==> (\x. norm(e x)) IN real_infinite_places k /\
                 infinite_place_embedding k (\x. norm(e x)) = e)`,
  ASM_SMT_TAC[INFINITE_PLACE_EMBEDDING;
    REAL_COMPLEX_INFINITE_PLACES_SUBSET; REAL_EMBEDDINGS_CNJ; IN_REAL_INFINITE_PLACES_NORM;
    INFINITE_PLACE_EMBEDDING_CASES]);;

let ERH_TATE_ARCH_REAL_PLACES_IMAGE = prove
 (`!k:A ring.
        real_embeddings k =
        IMAGE (infinite_place_embedding k) (real_infinite_places k) /\
        (!v w. v IN real_infinite_places k /\ w IN real_infinite_places k /\
               infinite_place_embedding k v = infinite_place_embedding k w
               ==> v = w)`,
  GEN_TAC THEN MP_TAC(SPEC `k:A ring` ERH_TATE_ARCH_REAL_PLACES_BIJ) THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. norm(infinite_place_embedding (k:A ring) v x)) =
    (\x. norm(infinite_place_embedding k w x))`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]);;

let ERH_TATE_ARCH_PRODUCT_PLACES = prove
 (`!(k:A ring) S (f:(A->complex)->real).
        S SUBSET real_embeddings k
        ==> product (real_infinite_places k)
              (\v. if infinite_place_embedding k v IN S
                   then f(infinite_place_embedding k v) else &1) =
            product S f`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `product (real_embeddings (k:A ring))
      (\e. if e IN S then (f:(A->complex)->real) e else &1)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ERH_TATE_ARCH_REAL_PLACES_IMAGE] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PRODUCT_IMAGE o rand o snd) THEN
    REWRITE_TAC[ERH_TATE_ARCH_REAL_PLACES_IMAGE; o_DEF] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    REWRITE_TAC[GSYM PRODUCT_RESTRICT_SET] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN ASM SET_TAC[]]);;

let ERH_TATE_ARCH_MIXED_REAL_COORD = prove
 (`!(k:A ring) z v.
        z IN ring_carrier(infinite_adele_ring k) /\
        v IN real_infinite_places k
        ==> FST(mixed_space_map k z) v = Re(z(infinite_place_embedding k v)) /\
            real(z(infinite_place_embedding k v)) /\
            norm(z(infinite_place_embedding k v)) =
            abs(FST(mixed_space_map k z) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[mixed_space_map; RESTRICTION] THEN
  MP_TAC(SPEC `k:A ring` ERH_TATE_ARCH_REAL_PLACES_BIJ) THEN
  DISCH_THEN(MP_TAC o SPEC `v:A->real` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = infinite_place_embedding (k:A ring) v` THEN STRIP_TAC THEN
  SUBGOAL_THEN `real((z:(A->complex)->complex) e)` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:(A->complex)->complex) IN
                 ring_carrier(infinite_adele_ring k)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_CNJ; REAL_EMBEDDINGS_CNJ];
    ASM_SIMP_TAC[REAL_NORM]]);;

let ERH_TATE_ARCH_MIXED_IDELE_NORM = prove
 (`!(k:A ring) z.
        number_field k /\ z IN ring_carrier(infinite_adele_ring k)
        ==> infinite_idele_norm k z =
            product (real_infinite_places k)
              (\v. abs(FST(mixed_space_map k z) v)) *
            product (complex_infinite_places k)
              (\v. norm(SND(mixed_space_map k z) v) pow 2)`,
  MATCH_ACCEPT_TAC HAAR_MODULUS_INFINITE_ADELE_MUL_ADH_IDELE_NORM_MIXED);;

let ERH_TATE_ARCH_MIXED_INTEGRAND = prove
 (`!(k:A ring) S s z.
        number_field k /\ S SUBSET real_embeddings k /\
        z IN ring_carrier(infinite_adele_ring k)
        ==> Cx(product S (\e. abs(Re(z e)))) *
            Cx(exp(--pi * sum (complex_embeddings k) (\e. norm(z e) pow 2))) *
            Cx(infinite_idele_norm k z) cpow (s - Cx(&1)) =
            cproduct (real_infinite_places k)
              (\v. Cx(abs(FST(mixed_space_map k z) v) pow
                      (if infinite_place_embedding k v IN S then 1 else 0) *
                      exp(--pi * FST(mixed_space_map k z) v pow 2)) *
                   Cx(abs(FST(mixed_space_map k z) v)) cpow (s - Cx(&1))) *
            cproduct (complex_infinite_places k)
              (\w. cexp(--Cx(&2 * pi * norm(SND(mixed_space_map k z) w) pow 2)) *
                   Cx(norm(SND(mixed_space_map k z) w)) cpow
                     (Cx(&2) * s - Cx(&2)))`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FINITE_INFINITE_PLACES_REAL_COMPLEX) THEN
  ABBREV_TAC `mx = mixed_space_map (k:A ring) z` THEN
  ASM_SIMP_TAC[ERH_TATE_ARCH_MIXED_IDELE_NORM; INFINITE_ADELE_NORM_SUM_MIXED; CPRODUCT_MUL;
    CX_MUL] THEN
  SUBGOAL_THEN
   `product S (\e. abs(Re((z:(A->complex)->complex) e))) =
    product (real_infinite_places k)
     (\v. abs(FST(mx:mixed_space_point) v) pow
          (if infinite_place_embedding k v IN S then 1 else 0))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ERH_TATE_ARCH_PRODUCT_PLACES; PRODUCT_EQ; real_pow; REAL_POW_1;
     ERH_TATE_ARCH_MIXED_REAL_COORD];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `Cx(exp(--pi *
       (sum (real_infinite_places k)
          (\v. FST(mx:mixed_space_point) v pow 2) +
        sum (complex_infinite_places (k:A ring))
          (\v. &2 * norm(SND mx v) pow 2)))) =
    cproduct (real_infinite_places k) (\v. Cx(exp(--pi * FST mx v pow 2))) *
    cproduct (complex_infinite_places k)
     (\w. cexp(--(Cx(&2) * Cx pi * Cx(norm(SND mx w) pow 2))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_ADD_LDISTRIB; REAL_EXP_ADD; CX_MUL; GSYM SUM_LMUL; REAL_EXP_SUM;
      CX_PRODUCT] THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[CPRODUCT_EQ; CX_EXP; CX_MUL; CX_NEG];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(Cx(product (real_infinite_places k)
          (\v. abs(FST(mx:mixed_space_point) v))) *
     Cx(product (complex_infinite_places (k:A ring))
          (\v. norm(SND mx v) pow 2))) cpow (s - Cx(&1)) =
    cproduct (real_infinite_places k)
      (\v. Cx(abs(FST mx v)) cpow (s - Cx(&1))) *
    cproduct (complex_infinite_places k)
      (\w. Cx(norm(SND mx w)) cpow (Cx(&2) * s - Cx(&2)))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) CPOW_MUL_REAL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[REAL_CX; RE_CX; PRODUCT_POS_LE; REAL_POW_LE; NORM_POS_LE];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CPOW_PRODUCT_NONNEG; REAL_ABS_POS; REAL_POW_LE;
                 NORM_POS_LE] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN SIMP_TAC[CX_POW; COMPLEX_POW_2;
      CPOW_MUL_REAL; REAL_CX; RE_CX; NORM_POS_LE; GSYM CPOW_ADD] THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC]) THEN
  (ASM_SIMP_TAC[CX_PRODUCT] THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING
   `!a b c d e:complex. a * (b * d) * c * e = ((a * b) * c) * d * e`)));;

let ERH_TATE_ARCH_CPRODUCT_PLACES = prove
 (`!(k:A ring) (g:(A->complex)->complex).
        cproduct (real_infinite_places k)
          (\v. g(infinite_place_embedding k v)) =
        cproduct (real_embeddings k) g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ERH_TATE_ARCH_REAL_PLACES_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_IMAGE o rand o snd) THEN
  REWRITE_TAC[ERH_TATE_ARCH_REAL_PLACES_IMAGE; o_DEF] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let ERH_TATE_ARCH_REAL_GAMMA_MEASURE = prove
 (`!a s. &0 < Re s
         ==> measure_integrable
               (pushforward_measure (drop:real^1->real) (:real)
                  (lebesgue_measure:(real^1)measure_space))
               (\t. Cx(abs t pow a * exp(--pi * t pow 2)) *
                    Cx(abs t) cpow (s - Cx(&1))) /\
             measure_integral
               (pushforward_measure (drop:real^1->real) (:real)
                  (lebesgue_measure:(real^1)measure_space))
               (\t. Cx(abs t pow a * exp(--pi * t pow 2)) *
                    Cx(abs t) cpow (s - Cx(&1))) =
             erh_tate_arch_gamma_r a s`,
  ASM_SMT_TAC[MEASURE_INTEGRAL_PUSHFORWARD; o_DEF; MEASURE_INTEGRABLE_LEBESGUE;
    ERH_TATE_ARCH_REAL_GAMMA_INTEGRAL; MEASURE_INTEGRAL_LEBESGUE]);;

let ERH_TATE_ARCH_COMPLEX_GAMMA_MEASURE = prove
 (`!s. &0 < Re s
       ==> measure_integrable
             (measure_scale (&2) (lebesgue_measure:complex measure_space))
             (\u. cexp(--Cx(&2 * pi * norm u pow 2)) *
                  Cx(norm u) cpow (Cx(&2) * s - Cx(&2))) /\
           measure_integral
             (measure_scale (&2) (lebesgue_measure:complex measure_space))
             (\u. cexp(--Cx(&2 * pi * norm u pow 2)) *
                  Cx(norm u) cpow (Cx(&2) * s - Cx(&2))) =
           Cx(&2 * pi) * Cx(&2 * pi) cpow (--s) * cgamma s`,
  ASM_SMT_TAC[COMPLEX_GAUSSIAN_NORM_POWER_INTEGRAL; MEASURE_INTEGRAL_MEASURE_SCALE;
    MEASURE_INTEGRABLE_LEBESGUE; MEASURE_INTEGRAL_LEBESGUE; COMPLEX_CMUL; CX_MUL;
    COMPLEX_MUL_ASSOC]);;

let ERH_TATE_ARCH_INFINITE_ADELE_INTEGRAL = prove
 (`!(k:A ring) ma.
        number_field k /\
        haar_measure (ring_additive_group(infinite_adele_ring k))
                     (infinite_adele_topology k) ma
        ==> ?a. &0 < a /\
                !S s. S SUBSET real_embeddings k /\ &0 < Re s
                      ==> measure_integrable ma
                           (\z. Cx(product S (\e. abs(Re(z e)))) *
                                Cx(exp(--pi * sum (complex_embeddings k)
                                                 (\e. norm(z e) pow 2))) *
                                Cx(infinite_idele_norm k z) cpow
                                (s - Cx(&1))) /\
                          measure_integral ma
                           (\z. Cx(product S (\e. abs(Re(z e)))) *
                                Cx(exp(--pi * sum (complex_embeddings k)
                                                 (\e. norm(z e) pow 2))) *
                                Cx(infinite_idele_norm k z) cpow
                                (s - Cx(&1))) =
                          Cx a * erh_tate_arch_gamma k S s`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FINITE_INFINITE_PLACES_REAL_COMPLEX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP APSB_MSI_MU_HAAR) THEN
  ABBREV_TAC
   `mq = pushforward_measure (mixed_space_map (k:A ring))
           (ring_carrier(mixed_space_ring k))
           (ma:((A->complex)->complex)measure_space)` THEN
  FIRST_ASSUM(X_CHOOSE_THEN `mp:mixed_space_point measure_space`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P")) o
    MATCH_MP ERH_TATE_ARCH_MIXED_PRODUCT_HAAR) THEN
  SUBGOAL_THEN `second_countable(mixed_space_topology (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[mixed_space_topology; SECOND_COUNTABLE_PROD_TOPOLOGY;
     SECOND_COUNTABLE_PRODUCT_TOPOLOGY; FINITE_IMP_COUNTABLE;
     SECOND_COUNTABLE_EUCLIDEANREAL; SECOND_COUNTABLE_EUCLIDEAN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group(mixed_space_ring (k:A ring))`;
    `mixed_space_topology (k:A ring)`; `mp:mixed_space_point measure_space`;
    `mq:mixed_space_point measure_space`]
   (INST_TYPE [`:2`,`:N`] TWYL_HAAR_INTEGRAL_MULTIPLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A")))) THEN
  (EXISTS_TAC `a0 * (&2 * pi) pow CARD(complex_infinite_places (k:A ring))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_POW_LT; PI_POS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `fr = \v:A->real. \t:real.
          Cx(abs t pow (if infinite_place_embedding (k:A ring) v IN S
                        then 1 else 0) * exp(--pi * t pow 2)) *
          Cx(abs t) cpow (s - Cx(&1))` THEN
  ABBREV_TAC
   `fc = \w:A->real. \u:complex.
          cexp(--Cx(&2 * pi * norm u pow 2)) *
          Cx(norm u) cpow (Cx(&2) * s - Cx(&2))` THEN
  REMOVE_THEN "P" (MP_TAC o SPECL [`fr:(A->real)->real->complex`;
                                   `fc:(A->real)->complex->complex`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ERH_TATE_ARCH_REAL_GAMMA_MEASURE; ERH_TATE_ARCH_COMPLEX_GAMMA_MEASURE];
    ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["fr"; "fc"] THEN
  ASM_SIMP_TAC[ERH_TATE_ARCH_REAL_GAMMA_MEASURE;
               ERH_TATE_ARCH_COMPLEX_GAMMA_MEASURE] THEN
  ABBREV_TAC
   `FF = \x:mixed_space_point.
           cproduct (real_infinite_places k)
             (\v. Cx(abs(FST x v) pow
                     (if infinite_place_embedding (k:A ring) v IN S
                      then 1 else 0) *
                     exp(--pi * FST x v pow 2)) *
                  Cx(abs(FST x v)) cpow (s - Cx(&1))) *
           cproduct (complex_infinite_places k)
             (\w. cexp(--Cx(&2 * pi * norm(SND x w) pow 2)) *
                  Cx(norm(SND x w)) cpow (Cx(&2) * s - Cx(&2)))` THEN
  STRIP_TAC) THEN
  (MP_TAC(ISPECL
   [`ma:((A->complex)->complex)measure_space`;
    `\z. Cx(product S (\e. abs(Re(z e)))) *
         Cx(exp(--pi * sum (complex_embeddings k) (\e. norm(z e) pow 2))) *
         Cx(infinite_idele_norm (k:A ring) z) cpow (s - Cx(&1))`;
    `(FF:mixed_space_point->complex) o mixed_space_map (k:A ring)`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TWYL_HAAR_MEASURE_CARRIER; RING_ADDITIVE_GROUP; o_THM] THEN
    X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    EXPAND_TAC "FF" THEN ASM_SIMP_TAC[ERH_TATE_ARCH_MIXED_INTEGRAND];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  MP_TAC(ISPECL
   [`mixed_space_map (k:A ring)`; `ring_carrier(mixed_space_ring (k:A ring))`;
    `ma:((A->complex)->complex)measure_space`; `FF:mixed_space_point->complex`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TWYL_HAAR_MEASURE_CARRIER; RING_ADDITIVE_GROUP] THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL]) THEN
  (ASM_SIMP_TAC[erh_tate_arch_gamma; CPRODUCT_CONST]) THEN
  (REWRITE_TAC[ISPECL [`k:A ring`;
     `\e:A->complex. erh_tate_arch_gamma_r (if e IN S then 1 else 0) s`]
     (GSYM ERH_TATE_ARCH_CPRODUCT_PLACES)]) THEN
  (MATCH_ACCEPT_TAC(prove
   (`!a0 c (P:complex) X n.
       Cx a0 * P * (Cx c * X) pow n = Cx(a0 * c pow n) * P * X pow n`,
    REWRITE_TAC[CX_MUL; CX_POW; COMPLEX_POW_MUL] THEN
    CONV_TAC COMPLEX_RING))));;

let ERH_TATE_ARCH_ABS_GAUSS_CONTINUOUS = prove
 (`!(k:A ring) S s.
        number_field k /\ S SUBSET real_embeddings k
        ==> continuous_map (infinite_idele_topology k,euclidean)
             (\z. Cx(product S (\e. abs(Re(z e)))) *
                  Cx(exp(--pi * sum (complex_embeddings k)
                                    (\e. norm(z e) pow 2))) *
                  Cx(infinite_idele_norm k z) cpow s)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  ASM_SIMP_TAC[INFINITE_IDELE_GAUSSIAN_NORM_CPOW_CONTINUOUS] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN ASM_SMT_TAC[CONTINUOUS_MAP_REAL_ABS;
    CONTINUOUS_MAP_RE; infinite_idele_topology; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
    CONTINUOUS_MAP_INFINITE_ADELE_EVAL; ERH_TATE_ARCH_REAL_EMBEDDINGS; FINITE_SUBSET]);;

let ERH_TATE_ARCH_ZETA = prove
 (`!(k:A ring) mi.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
        ==> ?c. &0 < c /\
                !S s. S SUBSET real_embeddings k /\ &0 < Re s
                      ==> measure_integrable (s_part_measure k {} mi)
                           (\a. Cx(product S (\e. abs(Re(FST a e)))) *
                                Cx(exp(--pi * sum (complex_embeddings k)
                                                 (\e. norm(FST a e) pow 2))) *
                                Cx(infinite_idele_norm k (FST a)) cpow s) /\
                          measure_integral (s_part_measure k {} mi)
                           (\a. Cx(product S (\e. abs(Re(FST a e)))) *
                                Cx(exp(--pi * sum (complex_embeddings k)
                                                 (\e. norm(FST a e) pow 2))) *
                                Cx(infinite_idele_norm k (FST a)) cpow s) =
                          Cx c * erh_tate_arch_gamma k S s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` INFINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `ma:((A->complex)->complex)measure_space`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:adele measure_space`;
    `ma:((A->complex)->complex)measure_space`]
    S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D"))) THEN
  MP_TAC(SPEC_ALL ERH_TATE_ARCH_INFINITE_ADELE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "I"))) THEN
  EXISTS_TAC `C * a:real` THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REMOVE_THEN "I" (MP_TAC o SPECL [`S:(A->complex)->bool`; `s:complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `G = \z:(A->complex)->complex.
          Cx(product S (\e. abs(Re(z e)))) *
          Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                            (\e. norm(z e) pow 2))) *
          Cx(infinite_idele_norm k z) cpow s` THEN
  ABBREV_TAC
   `H = \z:(A->complex)->complex.
          Cx(product S (\e. abs(Re(z e)))) *
          Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                            (\e. norm(z e) pow 2))) *
          Cx(infinite_idele_norm k z) cpow (s - Cx(&1))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\a:adele.
        Cx(product S (\e. abs(Re(FST a e)))) *
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST a e) pow 2))) *
        Cx(infinite_idele_norm k (FST a)) cpow s) =
    (\a. (G:((A->complex)->complex)->complex) (FST a))`
  SUBST1_TAC THENL [EXPAND_TAC "G" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. (H:((A->complex)->complex)->complex) z =
        Cx(inv(infinite_idele_norm (k:A ring) z)) * G z`
  (LABEL_TAC "hg") THENL
   [X_GEN_TAC `z:(A->complex)->complex` THEN
    MAP_EVERY EXPAND_TAC ["G"; "H"] THEN REWRITE_TAC[cpow; CX_INJ] THEN
    ASM_CASES_TAC `infinite_idele_norm (k:A ring) z = &0` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RDISTRIB; CEXP_SUB; COMPLEX_MUL_LID;
      CX_INV; CEXP_CLOG; CX_INJ] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_measurable_map (infinite_idele_topology (k:A ring),euclidean)
      (lift o (\z. Re((G:((A->complex)->complex)->complex) z))) /\
    borel_measurable_map (infinite_idele_topology k,euclidean)
      (lift o (\z. Im(G z)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RE_DEF; IM_DEF] THEN ASM_SMT_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP;
      CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_LIFT; CONTINUOUS_MAP_EUCLIDEAN_COMPONENT;
      ERH_TATE_ARCH_ABS_GAUSS_CONTINUOUS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. Re((G:((A->complex)->complex)->complex) z) *
         inv(infinite_idele_norm (k:A ring) z)) =
    (\z. Re((H:((A->complex)->complex)->complex) z)) /\
    (\z. Im(G z) * inv(infinite_idele_norm k z)) = (\z. Im(H z))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RE_MUL_CX; IM_MUL_CX];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_INTEGRAL_RE_IM; MEASURE_INTEGRABLE_COMPLEX; COMPLEX_EQ; RE_MUL_CX;
    IM_MUL_CX]);;

let ERH_TATE_ARCH_SPART_CARRIER = prove
 (`!(k:A ring) s mi.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
        ==> measure_carrier (s_part_measure k s mi) =
            {x | ring_unit (adele_ring k) x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s_part_measure] THEN
  ASM_SIMP_TAC[PUSHFORWARD_MEASURE; UNIT_IDELES_OUTSIDE_IN_MEASURE_SETS; RESTRICT_MEASURE;
    IN_ELIM_THM; unit_ideles_outside; IDELE_PART_AT_UNIT]);;

let ERH_TATE_ARCH_ZETA_CHARACTER = prove
 (`!(k:A ring) mi.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
        ==> ?c. &0 < c /\
                !om s. finite_order_hecke_character k om /\ &0 < Re s
                       ==> measure_integrable (s_part_measure k {} mi)
                            (\a. erh_tate_arch_gauss k (erh_tate_arch_odd k om)
                                   (FST a) *
                                 om(FST a,
                                    ring_1(finite_adele_ring
                                            (ring_of_integers k))) *
                                 Cx(infinite_idele_norm k (FST a)) cpow s) /\
                           measure_integral (s_part_measure k {} mi)
                            (\a. erh_tate_arch_gauss k (erh_tate_arch_odd k om)
                                   (FST a) *
                                 om(FST a,
                                    ring_1(finite_adele_ring
                                            (ring_of_integers k))) *
                                 Cx(infinite_idele_norm k (FST a)) cpow s) =
                           Cx c * erh_tate_arch_gamma k (erh_tate_arch_odd k om)
                                    s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_TATE_ARCH_ZETA) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Z")) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "Z" (MP_TAC o SPECL
   [`erh_tate_arch_odd (k:A ring) om`; `s:complex`]) THEN
  ASM_SIMP_TAC[ERH_TATE_ARCH_ODD_SUBSET] THEN
  MATCH_MP_TAC(TAUT `(p <=> p') /\ (q <=> q') ==> p /\ q ==> p' /\ q'`) THEN
  MATCH_MP_TAC(MESON[]
   `(a <=> b) /\ (x:complex) = y ==> (a <=> b) /\ (x = z <=> y = z)`) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN
  ASM_SIMP_TAC[ERH_TATE_ARCH_SPART_CARRIER; IN_ELIM_THM; FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING; COMPLEX_MUL_ASSOC;
    ERH_TATE_ARCH_GAUSS_CHARACTER]);;

(* ------------------------------------------------------------------------- *)
(* The global test function: Schwartz-Bruhat, a Gaussian majorant and the    *)
(* Fourier transform. In mixed coordinates the test function is the          *)
(* Gaussian times the coordinates at the places of S, a mixed Schwartz       *)
(* function (CBDRST_MIXED_SCHWARTZ_LINEAR_MUL); its transform follows by     *)
(* induction on S from the transform of the Gaussian (CBDRST_MSI_FT_GAU_C):  *)
(* the derivative of the transform along the unit vector of a real place v   *)
(* is the transform of -2 pi i x_v times the function                        *)
(* (CBDRST_MIXED_FOURIER_HAS_VECTOR_DERIVATIVE), and the derivative of the   *)
(* right side is computed with CBDRST_MSI_GAU_PATH. APSB_MSI_PT_INNER lifts  *)
(* the transform to the adeles, as in GAUSSIAN_TENSOR_FOURIER_FINITE.        *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_ARCH_UNIT_VECTOR = prove
 (`!(rpl:I->bool) (cpl:I->bool) v.
        FINITE rpl /\ v IN rpl
        ==> (RESTRICTION rpl (\u. if u = v then &1 else &0),
             RESTRICTION cpl (\u. Cx(&0))) IN
            ring_carrier(mixed_shape_ring rpl cpl) /\
            (!x:mixed_point.
                sum rpl (\u. FST x u *
                             FST (RESTRICTION rpl
                                    (\u. if u = v then &1 else &0),
                                  RESTRICTION cpl (\u. Cx(&0))) u) +
                sum cpl (\u. &2 * Re(SND x u *
                             SND (RESTRICTION rpl
                                    (\u. if u = v then &1 else &0),
                                  RESTRICTION cpl (\u. Cx(&0))) u)) =
                FST x v) /\
            (!x:mixed_point.
                sum rpl (\u. FST x u *
                             FST (RESTRICTION rpl
                                    (\u. if u = v then &1 else &0),
                                  RESTRICTION cpl (\u. Cx(&0))) u) +
                sum cpl (\u. &2 * Re(SND x u *
                             cnj(SND (RESTRICTION rpl
                                    (\u. if u = v then &1 else &0),
                                  RESTRICTION cpl (\u. Cx(&0))) u))) =
                FST x v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
    GEN_TAC THEN ASM_SIMP_TAC[RESTRICTION; COMPLEX_MUL_RZERO; RE_CX; REAL_MUL_RZERO; SUM_0;
      REAL_ADD_RID; COND_RAND; REAL_MUL_RID; SUM_DELTA];
    GEN_TAC THEN ASM_SIMP_TAC[RESTRICTION; CNJ_CX; COMPLEX_MUL_RZERO; RE_CX;
      REAL_MUL_RZERO; SUM_0; REAL_ADD_RID; COND_RAND; REAL_MUL_RID; SUM_DELTA]]);;

let ERH_TATE_ARCH_MIXED_ODD_SCHWARTZ = prove
 (`!(rpl:I->bool) (cpl:I->bool) W.
        mixed_shape_admissible rpl cpl /\ W SUBSET rpl
        ==> mixed_shape_schwartz rpl cpl
             (\x. Cx(product W (\v. FST x v)) *
                  Cx(exp(--(pi * (sum rpl (\v. FST x v pow 2) +
                                  sum cpl (\v. &2 * norm(SND x v) pow 2))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(rpl:I->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[mixed_shape_admissible]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(W:I->bool)` MP_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `(W:I->bool) SUBSET rpl` THEN
  SPEC_TAC(`W:I->bool`,`W:I->bool`) THEN
  ONCE_REWRITE_TAC[TAUT `p ==> q ==> r <=> q ==> p ==> r`] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_CLAUSES; COMPLEX_MUL_LID; CBDRST_MSI_GAU_SCHWARTZ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:I`; `W:I->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ERH_TATE_ARCH_UNIT_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ev = (RESTRICTION rpl (\u:I. if u = v then &1 else &0),
          RESTRICTION (cpl:I->bool) (\u. Cx(&0)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rpl:I->bool`; `cpl:I->bool`;
    `\x:mixed_point.
        Cx(product W (\v. FST x v)) *
        Cx(exp(--(pi * (sum rpl (\v. FST x v pow 2) +
                        sum cpl (\v. &2 * norm(SND x v) pow 2)))))`;
    `ev:mixed_point`] CBDRST_MIXED_SCHWARTZ_LINEAR_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:mixed_point` THEN
  EXPAND_TAC "ev" THEN ASM_SIMP_TAC[PRODUCT_CLAUSES; CX_MUL; COMPLEX_MUL_ASSOC]);;

let ERH_TATE_ARCH_GAUSS_MIXED = prove
 (`!(k:A ring) S z.
        number_field k /\ S SUBSET real_embeddings k /\
        z IN ring_carrier(infinite_adele_ring k)
        ==> erh_tate_arch_gauss k S z =
            Cx(product {v | v IN real_infinite_places k /\
                            infinite_place_embedding k v IN S}
                       (\v. FST(mixed_space_map k z) v)) *
            Cx(exp(--(pi *
               (sum (real_infinite_places k)
                    (\v. FST(mixed_space_map k z) v pow 2) +
                sum (complex_infinite_places k)
                    (\v. &2 * norm(SND(mixed_space_map k z) v) pow 2)))))`,
  ASM_SIMP_TAC[erh_tate_arch_gauss; PRODUCT_RESTRICT_SET; ERH_TATE_ARCH_PRODUCT_PLACES;
    ERH_TATE_ARCH_MIXED_REAL_COORD; INFINITE_ADELE_NORM_SUM_MIXED;
    REAL_MUL_LNEG]);;

let ERH_TATE_ARCH_PLACES_CARD = prove
 (`!(k:A ring) S.
        number_field k /\ S SUBSET real_embeddings k
        ==> CARD {v | v IN real_infinite_places k /\
                      infinite_place_embedding k v IN S} = CARD S /\
            {v | v IN real_infinite_places k /\
                 infinite_place_embedding k v IN S}
            SUBSET real_infinite_places k`,
  REPEAT STRIP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  MP_TAC(SPEC `k:A ring` ERH_TATE_ARCH_REAL_PLACES_IMAGE) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `S = IMAGE (infinite_place_embedding (k:A ring))
              {v | v IN real_infinite_places k /\
                   infinite_place_embedding k v IN S}`
  (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
  THENL
   [ASM SET_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SIMP_TAC[IN_ELIM_THM; FINITE_RESTRICT;
      FINITE_INFINITE_PLACES_REAL_COMPLEX] THEN
    ASM_MESON_TAC[]]);;

let ERH_TATE_ARCH_ADELE_FST = prove
 (`!(k:A ring) x.
        x IN ring_carrier(adele_ring k)
        ==> FST x IN ring_carrier(infinite_adele_ring k)`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS]);;

let ERH_TATE_ARCH_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) S h.
        number_field k /\ S SUBSET real_embeddings k /\
        schwartz_bruhat (finite_adele_topology (ring_of_integers k)) h
        ==> (\x. erh_tate_arch_gauss k S (FST x) * h(SND x)) IN
            adelic_schwartz_bruhat k`,
  ASM_SMT_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES; adelic_pure_tensor; MIXED_SCHWARTZ_SHAPE;
    ERH_TATE_ARCH_MIXED_ODD_SCHWARTZ; NUMBER_FIELD_MIXED_SHAPE; ERH_TATE_ARCH_PLACES_CARD;
    ERH_TATE_ARCH_GAUSS_MIXED; ERH_TATE_ARCH_ADELE_FST]);;

let ERH_TATE_ARCH_ABS_LE_EXP = prove
 (`!x. abs x <= exp(pi / &2 * x pow 2)`,
  GEN_TAC THEN TRANS_TAC REAL_LE_TRANS `&1 + pi / &2 * x pow 2` THEN
  REWRITE_TAC[REAL_EXP_LE_X] THEN
  SUBGOAL_THEN `&0 <= (pi / &2 - &1 / &4) * x pow 2` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2; PI_APPROX_32];
    ALL_TAC] THEN
  MP_TAC(SPEC `abs x / &2 - &1` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `x:real` REAL_POW2_ABS) THEN
  REAL_ARITH_TAC);;

let ERH_TATE_ARCH_GAUSS_MAJORANT = prove
 (`!(k:A ring) S z.
        number_field k /\ S SUBSET real_embeddings k /\
        z IN ring_carrier(infinite_adele_ring k)
        ==> norm(erh_tate_arch_gauss k S z) <=
            exp(--(pi / &2) * sum (complex_embeddings k)
                                  (\e. norm(z e) pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(S:(A->complex)->bool) /\ S SUBSET complex_embeddings k /\
    FINITE(complex_embeddings k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_TATE_ARCH_REAL_EMBEDDINGS; FINITE_SUBSET; SUBSET_TRANS;
                  FINITE_COMPLEX_EMBEDDINGS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[erh_tate_arch_gauss; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP;
    GSYM PRODUCT_ABS] THEN
  ABBREV_TAC
   `Q = sum (complex_embeddings k)
            (\e. norm((z:(A->complex)->complex) e) pow 2)` THEN
  SUBGOAL_THEN
   `product S (\e. abs(Re((z:(A->complex)->complex) e))) <= exp(pi / &2 * Q)`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `product S (\e. exp(pi / &2 *
                         norm((z:(A->complex)->complex) e) pow 2))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[PRODUCT_LE; COMPLEX_NORM_GE_RE_IM;
       ERH_TATE_ARCH_ABS_LE_EXP];
      ASM_SIMP_TAC[GSYM REAL_EXP_SUM; REAL_EXP_MONO_LE] THEN
      EXPAND_TAC "Q" THEN REWRITE_TAC[SUM_LMUL] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; PI_POS; SUM_SUBSET_SIMPLE; REAL_POW_LE; NORM_POS_LE]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `exp(pi / &2 * Q) * exp(--pi * Q)` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_EXP_ADD]);;

let ERH_TATE_ARCH_LINE_CARRIER = prove
 (`!(rpl:I->bool) (cpl:I->bool) y e t.
        (RESTRICTION rpl (\v. FST y v + drop t * FST e v),
         RESTRICTION cpl (\v. SND y v + Cx(drop t) * SND e v)) IN
        ring_carrier(mixed_shape_ring rpl cpl)`,
  REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
              REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV]);;

let ERH_TATE_ARCH_FT_STEP = prove
 (`!(rpl:I->bool) (cpl:I->bool) mhaar (f:mixed_point->complex)
    a y e d.
     mixed_shape_admissible rpl cpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                  (mixed_shape_topology rpl cpl) mhaar /\
     mixed_shape_schwartz rpl cpl f /\
     y IN ring_carrier(mixed_shape_ring rpl cpl) /\
     e IN ring_carrier(mixed_shape_ring rpl cpl) /\
     (!z. z IN ring_carrier(mixed_shape_ring rpl cpl)
          ==> measure_integral mhaar
                (\x. cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * FST z v) +
                          sum cpl (\v. &2 * Re(SND x v * SND z v))))) *
                     f x) = a * f z) /\
     ((\t. f (RESTRICTION rpl (\v. FST y v + drop t * FST e v),
              RESTRICTION cpl (\v. SND y v + Cx(drop t) * SND e v)))
      has_vector_derivative d) (at (vec 0))
     ==> measure_integral mhaar
          (\x. cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. FST x v * FST y v) +
                    sum cpl (\v. &2 * Re(SND x v * SND y v))))) *
               (--(Cx(&2 * pi) * ii *
                   Cx(sum rpl (\v. FST x v * FST e v) +
                      sum cpl (\v. &2 * Re(SND x v * SND e v)))) * f x)) =
         a * d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `mhaar:mixed_point measure_space`;
                 `f:mixed_point->complex`; `y:mixed_point`; `e:mixed_point`]
    CBDRST_MIXED_FOURIER_HAS_VECTOR_DERIVATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_TATE_ARCH_LINE_CARRIER] THEN ASM_SMT_TAC[VECTOR_DERIVATIVE_UNIQUE_AT;
    CBDRST_COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT]);;

let ERH_TATE_ARCH_MIXED_ODD_FOURIER = prove
 (`!(rpl:I->bool) (cpl:I->bool) mhaar.
   mixed_shape_admissible rpl cpl /\
   haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                (mixed_shape_topology rpl cpl) mhaar
   ==> ?c. &0 < c /\
           !W y. W SUBSET rpl /\ y IN ring_carrier(mixed_shape_ring rpl cpl)
                 ==> measure_integral mhaar
                      (\x. cexp(--(Cx(&2 * pi) * ii *
                             Cx(sum rpl (\v. FST x v * FST y v) +
                                sum cpl (\v. &2 * Re(SND x v * SND y v))))) *
                           (Cx(product W (\v. FST x v)) *
                            Cx(exp(--(pi * (sum rpl (\v. FST x v pow 2) +
                                   sum cpl (\v. &2 * norm(SND x v) pow 2))))))) =
                     Cx c * (--ii) pow CARD W *
                     (Cx(product W (\v. FST y v)) *
                      Cx(exp(--(pi * (sum rpl (\v. FST y v pow 2) +
                             sum cpl (\v. &2 * norm(SND y v) pow 2))))))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDRST_MSI_FT_GAU_C) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE(rpl:I->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[mixed_shape_admissible]; ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (MESON[FINITE_SUBSET]
   `FINITE (s:I->bool)
    ==> (!W. FINITE W ==> W SUBSET s ==> Q W) ==> !W. W SUBSET s ==> Q W`)) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_CLAUSES; CARD_CLAUSES; complex_pow; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:I`; `W:I->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `y:mixed_point` THEN DISCH_TAC) THEN
  (MP_TAC(SPEC_ALL ERH_TATE_ARCH_UNIT_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ev = (RESTRICTION rpl (\u:I. if u = v then &1 else &0),
          RESTRICTION (cpl:I->bool) (\u. Cx(&0)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `mhaar:mixed_point measure_space`;
                 `\x:mixed_point.
                    Cx(product W (\v. FST x v)) *
                    Cx(exp(--(pi * (sum rpl (\v. FST x v pow 2) +
                                    sum cpl (\v. &2 * norm(SND x v) pow 2)))))`;
                 `Cx c * (--ii) pow CARD(W:I->bool)`;
                 `y:mixed_point`; `ev:mixed_point`;
                 `Cx(product W (\v. FST (y:mixed_point) v)) *
                  (Cx(--(&2 * pi) * FST y v) *
                   Cx(exp(--(pi * (sum rpl (\v. FST y v pow 2) +
                                   sum cpl (\v. &2 * norm(SND y v) pow 2))))))`]
    ERH_TATE_ARCH_FT_STEP) THEN
  ANTS_TAC THENL
   [(ASM_SIMP_TAC[ERH_TATE_ARCH_MIXED_ODD_SCHWARTZ] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC]) THEN
    (MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:mixed_point`;
                 `ev:mixed_point`] CBDRST_MSI_GAU_PATH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(product W (\v. FST (y:mixed_point) v))` o
    MATCH_MP CBDRST_COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT) THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]) THEN
    (MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `u:I` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:I) IN rpl /\ ~(u = v)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "ev" THEN ASM_REWRITE_TAC[RESTRICTION] THEN REAL_ARITH_TAC;
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN EXPAND_TAC "ev" THEN ASM_REWRITE_TAC[]]);
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x:mixed_point.
       sum rpl (\v. FST x v * FST ev v) +
       sum cpl (\v. &2 * Re(SND x v * SND ev v)) = FST x v`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "ev" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!E:mixed_point->complex.
       measure_integral mhaar
        (\x. E x * --(Cx(&2 * pi) * ii * Cx(FST x v)) *
             Cx(product W (\v. FST x v)) *
             Cx(exp(--(pi * (sum rpl (\v. FST x v pow 2) +
                             sum cpl (\v. &2 * norm(SND x v) pow 2)))))) =
       --(Cx(&2 * pi) * ii) *
       measure_integral mhaar
        (\x. E x * Cx(product (v INSERT W) (\v. FST x v)) *
             Cx(exp(--(pi * (sum rpl (\v. FST x v pow 2) +
                             sum cpl (\v. &2 * norm(SND x v) pow 2))))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_ALL] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES; CX_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; complex_pow; PRODUCT_CLAUSES] THEN
  ABBREV_TAC `X = measure_integral (mhaar:mixed_point measure_space)
        (\x:mixed_point. cexp(--(Cx(&2 * pi) * ii *
                     Cx(sum rpl (\v. FST x v * FST y v) +
                        sum cpl (\v. &2 * Re(SND x v * SND y v))))) *
             Cx(FST x v * product W (\v. FST x v)) *
             Cx(exp(--(pi * (sum rpl (\v. FST x v pow 2) +
                             sum cpl (\v. &2 * norm(SND x v) pow 2))))))` THEN
  REWRITE_TAC[CX_MUL; CX_NEG] THEN
  MP_TAC CX_PI_NZ THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD));;

let ERH_TATE_ARCH_FOURIER = prove
 (`!(k:A ring) m (psi:adele
                      ->complex).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e)))))
     ==> ?cm nu.
           &0 < cm /\
           haar_measure
            (ring_additive_group(finite_adele_ring(ring_of_integers k)))
            (finite_adele_topology(ring_of_integers k)) nu /\
           !S h w. S SUBSET real_embeddings k /\
                   schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                                   h /\
                   w IN ring_carrier(adele_ring k)
                   ==> measure_integral m
                        (\v. psi(ring_neg (adele_ring k)
                                   (ring_mul (adele_ring k) v w)) *
                             erh_tate_arch_gauss k S (FST v) * h(SND v)) =
                       Cx cm * (--ii) pow CARD S *
                       erh_tate_arch_gauss k S (FST w) *
                       measure_integral nu
                        (\v. psi(ring_0 (infinite_adele_ring k),
                                 ring_neg (finite_adele_ring(ring_of_integers k))
                                  (ring_mul
                                    (finite_adele_ring(ring_of_integers k))
                                    v (SND w))) *
                             h v)`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `mi:((A->complex)->complex)measure_space` o
    MATCH_MP INFINITE_ADELE_RING_HAAR) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `nu:finite_adele measure_space`
    (ASSUME_TAC o CONJUNCT1) o MATCH_MP FINITE_ADELE_RING_HAAR) THEN
  MP_TAC(SPEC_ALL APSB_MSI_PT_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pt"))) THEN
  MP_TAC(SPEC_ALL APSB_MSI_MU_HAAR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `mq = pushforward_measure (mixed_space_map (k:A ring))
           (ring_carrier(mixed_space_ring k))
           (mi:((A->complex)->complex)measure_space)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`real_infinite_places (k:A ring)`; `complex_infinite_places (k:A ring)`;
    `mq:mixed_space_point measure_space`] ERH_TATE_ARCH_MIXED_ODD_FOURIER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_MIXED_SHAPE; GSYM MIXED_SPACE_RING_SHAPE;
                 GSYM MIXED_SPACE_TOPOLOGY_SHAPE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MIXED_SPACE_RING_SHAPE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ga"))) THEN
  MAP_EVERY EXISTS_TAC
   [`c0 * c1:real`; `nu:finite_adele measure_space`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC) THEN
  (ABBREV_TAC
   `gs = \x:mixed_space_point.
      Cx(product {v | v IN real_infinite_places k /\
                      infinite_place_embedding (k:A ring) v IN S}
                 (\v. FST x v)) *
      Cx(exp(--(pi * (sum (real_infinite_places k) (\v. FST x v pow 2) +
                      sum (complex_infinite_places k)
                          (\v. &2 * norm(SND x v) pow 2)))))` THEN
  MP_TAC(SPEC_ALL ERH_TATE_ARCH_PLACES_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `S' = {v | v IN real_infinite_places k /\
                        infinite_place_embedding (k:A ring) v IN S}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring (k:A ring))
        ==> erh_tate_arch_gauss k S z =
            (gs:mixed_space_point->complex)
              (mixed_space_map k z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_TATE_ARCH_GAUSS_MIXED];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral m
     (\v. psi(ring_neg (adele_ring (k:A ring)) (ring_mul (adele_ring k) v w)) *
          (gs:mixed_space_point->complex)
            (mixed_space_map k (FST v)) *
          h(SND v))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[APSB_INTEQ; CBDRST_HAAR_MEASURE_CARRIER; ERH_TATE_ARCH_ADELE_FST];
    ALL_TAC]) THEN
  (USE_THEN "pt" (MP_TAC o SPECL [`gs:mixed_space_point->complex`;
    `h:finite_adele->complex`; `w:adele`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "gs" THEN
    REWRITE_TAC[MIXED_SCHWARTZ_SHAPE] THEN
    ASM_SIMP_TAC[ERH_TATE_ARCH_MIXED_ODD_SCHWARTZ; NUMBER_FIELD_MIXED_SHAPE];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ga" (MP_TAC o SPECL
   [`S':(A->real)->bool`; `mixed_space_map (k:A ring) (FST(w:adele))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; ERH_TATE_ARCH_ADELE_FST];
    ALL_TAC]) THEN
  (EXPAND_TAC "gs" THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ERH_TATE_ARCH_ADELE_FST] THEN
  EXPAND_TAC "gs" THEN REWRITE_TAC[CX_MUL] THEN
  CONV_TAC COMPLEX_RING));;

