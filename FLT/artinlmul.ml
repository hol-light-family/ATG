(* ========================================================================= *)
(* The Euler product of an abelian Artin L-series: for a character psi of    *)
(* the Galois group of an extension l/k of number fields, the absolute       *)
(* convergence, the nonvanishing and the Euler product of L(psi,s) for       *)
(* Re s > 1, over the primes of k.                                           *)
(*                                                                           *)
(* No new definitions; no overloads, no infix or priority changes.           *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/integrality.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integral_primes.ml";;
needs "FLT/adele_basechange.ml";;
needs "FLT/localfield_units.ml";;
needs "FLT/artinabelian.ml";;
type_invention_error := true;;

let NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY = prove
 (`!(h:A->B) k l p Q.
        number_field l /\ galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> frobenius_element (k,l) h (ring_of_integers l) Q
              IN group_carrier(galois_group(k,l) h) /\
            IMAGE (frobenius_element (k,l) h (ring_of_integers l) Q) Q = Q /\
            !x. x IN ring_carrier(ring_of_integers l)
                ==> ring_sub l
                      (frobenius_element (k,l) h (ring_of_integers l) Q x)
                      (ring_pow l x (ideal_norm (ring_of_integers k) p))
                    IN Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field k /\ ring_homomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS) THEN
  ASM_SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM; GSYM IDEAL_NORM_RESIDUE_IMAGE] THEN
  ASM_SMT_TAC[frobenius_element]);;

let COMPLEX_CHARACTER_HOM_CLAUSES = prove
 (`!(G:A group) (chi:A->complex).
     group_homomorphism(G,unit_group complex_ring) chi
     ==> (!x y. x IN group_carrier G /\ y IN group_carrier G
                ==> chi(group_mul G x y) = chi x * chi y) /\
         (!x. x IN group_carrier G
              ==> chi(group_inv G x) * chi x = Cx(&1)) /\
         (!x n. x IN group_carrier G
                ==> chi(group_pow G x n) = chi x pow n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> (chi:A->complex)(group_mul G x y) = chi x * chi y) /\
    chi(group_id G) = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; UNIT_GROUP; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; GROUP_MUL_LINV];
    GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[group_pow; complex_pow; GROUP_POW]]);;

let ARTIN_LOCAL_VALUE_NORM_LE_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> norm(artin_local_value (k,l) h psi P) <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artin_local_value] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_NORM_0; REAL_POS] THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q = @Q. prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) P SUBSET Q`
     THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) P SUBSET Q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_PROPERTY) THEN
  ASM_SMT_TAC[FINITE_GALOIS_GROUP; NUMBER_FIELD_TOWER_LAW; COMPLEX_CHARACTER_HOM_CLAUSES;
    GROUP_POW_EQ_ID; GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER; group_homomorphism; UNIT_GROUP;
    COMPLEX_RING_CLAUSES; CARD_EQ_0; COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_POW_EQ_1]);;

let ARTIN_IDEAL_VALUE_NORM_LE_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) J.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        ring_ideal (ring_of_integers k) J /\ ~(J = {ring_0 k})
        ==> norm(artin_ideal_value (k,l) h psi J) <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artin_ideal_value] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`]
    DEDEKIND_IDEAL_FACTORIZATION) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[NORM_CPRODUCT; PRODUCT_LE_1; NORM_POS_LE; COMPLEX_NORM_POW; REAL_POW_1_LE;
    ARTIN_LOCAL_VALUE_NORM_LE_1]);;

let REAL_INFSUM_TAIL_TENDSTO_0 = prove
 (`!g:num->real.
        real_summable (from 1) g
        ==> ((\n. real_infsum (from (n + 1)) g) ---> &0) sequentially`,
  MATCH_ACCEPT_TAC NUMBER_FIELD_IDEAL_WEIGHT_EULER_PRODUCT_TAIL);;

let ARTIN_ABELIAN_EULER_PRODUCT_BOUND_B2A_TWISTED_EULER_PRODUCT_BOUND = prove
 (`!k:A ring (w:(A->bool)->complex) s n t.
        number_field k /\ &1 < Re s /\
        (!j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})
             ==> norm(w j) <= &1) /\
        (!e. w(ideal_product (ring_of_integers k) t
                 (\P. ideal_pow (ring_of_integers k) P (e P))) =
             cproduct t (\P. w P pow e P)) /\
        FINITE t /\
        (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) P <= n ==> P IN t)
        ==> norm(cproduct t
                   (\P. inv(Cx(&1) -
                            w P * inv(Cx(&(ideal_norm (ring_of_integers k) P))
                                      cpow s))) -
                 infsum (from 1)
                   (\m. vsum {j | ring_ideal (ring_of_integers k) j /\
                                  ~(j = {ring_0 k}) /\
                                  ideal_norm (ring_of_integers k) j = m} w /
                        Cx(&m) cpow s))
            <= real_infsum (from (n + 1))
                 (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                                  ~(j = {ring_0 k}) /\
                                  ideal_norm (ring_of_integers k) j = m}) /
                      &m rpow Re s)`,
  MATCH_ACCEPT_TAC NUMBER_FIELD_IDEAL_WEIGHT_EULER_PRODUCT_BOUND);;

let ARTIN_ABELIAN_EULER_PRODUCT_BOUND_B2A_ARTIN_IDEAL_VALUE_PRIME_POWERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) t
    (e:(A->bool)->num).
        number_field k /\ FINITE t /\
        (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}))
        ==> artin_ideal_value (k,l) h psi
              (ideal_product (ring_of_integers k) t
                 (\P. ideal_pow (ring_of_integers k) P (e P))) =
            cproduct t (\P. artin_local_value (k,l) h psi P pow e P)`,
  MATCH_ACCEPT_TAC ARTIN_IDEAL_VALUE_PRIME_POWERS);;

let ARTIN_ABELIAN_EULER_PRODUCT_BOUND_B2A_ARTIN_IDEAL_VALUE_PRIME = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> artin_ideal_value (k,l) h psi P =
            artin_local_value (k,l) h psi P`,
  MATCH_ACCEPT_TAC ARTIN_IDEAL_VALUE_PRIME);;

let ARTIN_ABELIAN_EULER_PRODUCT_BOUND =
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) s n t.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          galois_extension(k,l) h /\
          group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
          &1 < Re s /\ FINITE t /\
          (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})) /\
          (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ideal_norm (ring_of_integers k) P <= n ==> P IN t)
          ==> norm(cproduct t
                     (\P. inv(Cx(&1) -
                              artin_local_value (k,l) h psi P *
                              inv(Cx(&(ideal_norm (ring_of_integers k) P))
                                  cpow s))) -
                   artin_abelian_lseries (k,l) h psi s)
              <= real_infsum (from (n + 1))
                   (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                                    ~(j = {ring_0 k}) /\
                                    ideal_norm (ring_of_integers k) j = m}) /
                        &m rpow Re s)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `artin_ideal_value (k,l) (h:A->B) psi`;
                   `s:complex`; `n:num`; `t:(A->bool)->bool`]
      ARTIN_ABELIAN_EULER_PRODUCT_BOUND_B2A_TWISTED_EULER_PRODUCT_BOUND) THEN
    ASM_SIMP_TAC[ARTIN_IDEAL_VALUE_NORM_LE_1;
                 ARTIN_ABELIAN_EULER_PRODUCT_BOUND_B2A_ARTIN_IDEAL_VALUE_PRIME_POWERS] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[CPRODUCT_EQ; ARTIN_ABELIAN_EULER_PRODUCT_BOUND_B2A_ARTIN_IDEAL_VALUE_PRIME];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `(x:real) = y ==> x <= b ==> y <= b`) THEN
    AP_TERM_TAC THEN BINOP_TAC THENL
     [ASM_SIMP_TAC[ARTIN_ABELIAN_EULER_PRODUCT_BOUND_B2A_ARTIN_IDEAL_VALUE_PRIME];
      REWRITE_TAC[artin_abelian_lseries; artin_abelian_coeff] THEN
      AP_TERM_TAC THEN ASM_SMT_TAC[CPOW_0; complex_div; COMPLEX_INV_0; COMPLEX_MUL_RZERO]]);;

let ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT_B2A_ARTIN_PARTIAL_PRODUCT_NORM_GE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        &1 < Re s
        ==> ?c. &0 < c /\
                !t. FINITE t /\
                    (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                                    ~(P = {ring_0 k}))
                    ==> c <= norm(cproduct t
                           (\P. inv(Cx(&1) -
                                    artin_local_value (k,l) h psi P *
                                    inv(Cx(&(ideal_norm (ring_of_integers k) P))
                                        cpow s))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `t:(A->bool)->bool` (ISPECL [`k:A ring`; `Re s`; `t:(A->bool)->bool`]
    ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT_B2A_ZETA_PARTIAL_PRODUCT_LE)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `b = Re(dedekind_zeta (k:A ring) (Cx(Re s)))` THEN
  DISCH_THEN(LABEL_TAC "b") THEN
  SUBGOAL_THEN `&1 <= b` ASSUME_TAC THENL
   [USE_THEN "b" (MP_TAC o SPEC `{}:(A->bool)->bool`) THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; PRODUCT_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `inv b:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:(A->bool)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a y. &0 <= y /\ y < &1 /\ &1 - y <= a /\ a <= &1 + y
          ==> &1 - y <= inv a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (a:real)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `(&1 - (y:real)) * (&1 + y)`
      THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `y:real` REAL_LE_SQUARE) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN t
        ==> &0 <= inv(&(ideal_norm (ring_of_integers k) P) rpow Re s) /\
            inv(&(ideal_norm (ring_of_integers k) P) rpow Re s) < &1 /\
            &1 - inv(&(ideal_norm (ring_of_integers k) P) rpow Re s) <=
            norm(inv(Cx(&1) -
                     artin_local_value (k,l) (h:A->B) psi P *
                     inv(Cx(&(ideal_norm (ring_of_integers k) P)) cpow s)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MP_TAC(SPEC_ALL ARTIN_LOCAL_VALUE_NORM_LE_1) THEN
    ASM_SIMP_TAC[] THEN
    SPEC_TAC(`artin_local_value (k,l) (h:A->B) psi P`,`c:complex`) THEN
    SPEC_TAC(`ideal_norm (ring_of_integers (k:A ring)) P`,`m:num`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `norm(inv(Cx(&m) cpow s)) = inv(&m rpow Re s)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPLEX_NORM_INV; NORM_CPOW; REAL_CX; RE_CX; COMPLEX_NORM_CX];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv(&m rpow Re s) /\ inv(&m rpow Re s) < &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LT_INV; REAL_INV_LT_1; RPOW_LT_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ABBREV_TAC `y = inv(&m rpow Re s)` THEN
    ABBREV_TAC `z = c * inv(Cx(&m) cpow s)` THEN
    SUBGOAL_THEN `norm(z:complex) <= y` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[COMPLEX_NORM_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_INV] THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(NORM_ARITH
     `norm(Cx(&1) - z) <= norm(Cx(&1)) + norm(z:complex) /\
      norm(Cx(&1)) - norm z <= norm(Cx(&1) - z)`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NORM_CPRODUCT] THEN
  TRANS_TAC REAL_LE_TRANS `product t (\P. &1 - inv(&(ideal_norm (ring_of_integers (k:A ring)) P)
    rpow Re s))` THEN
  ASM_SMT_TAC[PRODUCT_LE; PRODUCT_INV; REAL_INV_INV; REAL_LE_INV2;
    PRODUCT_POS_LT; REAL_LT_INV]);;

let ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT_B2A_ARTIN_ABELIAN_COEFF_NORM_SUMMABLE =
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        &1 < Re s
        ==> real_summable (from 1)
              (\n. norm(artin_abelian_coeff (k,l) h psi n / Cx(&n) cpow s))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC
   `\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                    ideal_norm (ring_of_integers k) (j:A->bool) = m}) /
        &m rpow Re s` THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_DIRICHLET_SUMMABLE] THEN
  EXISTS_TAC `1:num` THEN
  REWRITE_TAC[IN_FROM; GE] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ABS_NORM; artin_abelian_coeff; LE_1; COMPLEX_NORM_DIV; NORM_CPOW; REAL_CX;
    RE_CX; REAL_OF_NUM_LT; COMPLEX_NORM_CX; REAL_ABS_NUM; real_div] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y * &1 ==> x <= y:real`) THEN
  MATCH_MP_TAC VSUM_NORM_BOUND THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM];
    ASM_SMT_TAC[ARTIN_IDEAL_VALUE_NORM_LE_1]]);;

(* ------------------------------------------------------------------------- *)
(* For Re s > 1 the L-series of a character psi of Gal(l/k) converges        *)
(* absolutely, it is nonzero, and it is the product of the Euler factors     *)
(* over the nonzero primes of k. Summability is stated as real_summable of   *)
(* the norms (unconditional summability is absolute summability in a         *)
(* finite-dimensional space); the product is stated as the net of finite     *)
(* partial products.                                                         *)
(* ------------------------------------------------------------------------- *)

let ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT =
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) (s:complex).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\
      group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
      &1 < Re s
      ==> real_summable (from 1)
            (\n. norm(artin_abelian_coeff (k,l) h psi n / Cx(&n) cpow s)) /\
          ~(artin_abelian_lseries (k,l) h psi s = Cx(&0)) /\
          !e. &0 < e
              ==> ?t0. FINITE t0 /\
                       t0 SUBSET {v | prime_ideal (ring_of_integers k) v /\
                                      ~(v = {ring_0 k})} /\
                       !t. FINITE t /\ t0 SUBSET t /\
                           t SUBSET {v | prime_ideal (ring_of_integers k) v /\
                                         ~(v = {ring_0 k})}
                           ==> norm(cproduct t
                                     (\v. inv(Cx(&1) -
                                              artin_local_value (k,l) h psi v *
                                              inv(Cx(&(ideal_norm
                                                        (ring_of_integers k) v))
                                                  cpow s))) -
                                    artin_abelian_lseries (k,l) h psi s) < e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?B:num->real.
        (B ---> &0) sequentially /\
        !n t. FINITE t /\
              (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k})) /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ideal_norm (ring_of_integers k) P <= n ==> P IN t)
              ==> norm(cproduct t
                     (\v. inv(Cx(&1) -
                              artin_local_value (k,l) (h:A->B) psi v *
                              inv(Cx(&(ideal_norm (ring_of_integers k) v))
                                  cpow s))) -
                       artin_abelian_lseries (k,l) h psi s) <= B n`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `\n. real_infsum (from (n + 1))
             (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                              ~(j = {ring_0 k}) /\
                              ideal_norm (ring_of_integers k) (j:A->bool) =
                                m}) /
                  &m rpow Re s)` THEN
      ASM_SIMP_TAC[REAL_INFSUM_TAIL_TENDSTO_0; NUMBER_FIELD_IDEAL_DIRICHLET_SUMMABLE;
        ARTIN_ABELIAN_EULER_PRODUCT_BOUND];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL
      ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT_B2A_ARTIN_PARTIAL_PRODUCT_NORM_GE)
    THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!N. FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (P:A->bool) <= N}`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
       `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) (j:A->bool) <= N}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    UNDISCH_TAC `((B:num->real) ---> &0) sequentially` THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT_B2A_ARTIN_ABELIAN_COEFF_NORM_SUMMABLE];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:real`) THEN ASM_SMT_TAC[COMPLEX_SUB_RZERO];
      ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    EXISTS_TAC `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (P:A->bool) <= N}` THEN
    ASM_SMT_TAC[]);;
