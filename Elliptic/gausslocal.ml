(* ========================================================================= *)
(* The formal group to first order with multiplication by the Gaussian       *)
(* integers, and a local test for squares of indices.                        *)
(*                                                                           *)
(* k is a number field containing i with i^2 = -1, P a nonzero prime of its  *)
(* ring of integers, and E the curve y^2 = x^3 + a x with a P-integral. The  *)
(* automorphism iota(x,y) = (-x,i y) keeps every E_nu of the filtration at P *)
(* and multiplies the parameter t = x / y by i (NF_EC_FILT_SQRT_MINUS1).     *)
(* Hence, for a Gaussian integer c = m + n i and Q in E_nu, the point        *)
(* [c]Q = [m]Q + [n]iota(Q) (ec_aut_comb) is in E_nu and                     *)
(* t([c]Q) = c t(Q) mod P^(3 nu) (NF_EC_FILT_GAUSS_MUL). For Q other than O  *)
(* in E_nu, t([c]Q) / t(Q) = c mod P^(2 nu) (NF_EC_TCOORD_GAUSS_MUL_RATIO).  *)
(*                                                                           *)
(* For integer multiples on y^2 = x^3 + a x^2 + b x + c, where no i is       *)
(* needed: the ratio form of SVI_FILT_ZPOW (NF_EC_TCOORD_ZPOW_RATIO). An     *)
(* affine point with x nonzero lies in E_1 exactly when 1 / x has positive   *)
(* valuation (NF_EC_FILT_POINT_INV).                                         *)
(*                                                                           *)
(* The local test, after Bhargava and Burungale, "A Diophantine definition   *)
(* of Z in Q" (Lemma 5.2) and "Hilbert's tenth problem over number fields"   *)
(* (Lemma 3.6), at precision one. Let Q and Q' be points of y^2 = x^3 + a x  *)
(* and y^2 = x^3 + a' x, and U_j = [c_j]Q, V_j = [d_j]Q' for j = 0, 1, 2     *)
(* with c_0 + d_0 = 1, c_1 + d_1 = N1, c_2 + d_2 = N2. If the six points are *)
(* in E_1, U_0 and V_0 are not O, and with B_j = t(U_j) / t(U_0) and         *)
(* C_j = t(V_j) / t(V_0) the differences B_1 - C_1, B_2 - C_2, B_1^2 - B_2   *)
(* lie in P, then p divides N1^2 - N2 (NF_EC_GAUSS_LOCAL_TEST). The proof    *)
(* gives B_j = N_j mod P for each j (NF_EC_GAUSS_LOCAL_RATIO) and needs of   *)
(* the points only [c_0]U_j = [c_j]U_0 and [d_0]V_j = [d_j]V_0               *)
(* (NF_EC_GAUSS_LOCAL_TEST_GEN). Neither good reduction nor an odd residue   *)
(* characteristic is needed.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 30 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/formalgroup.ml";;
needs "Elliptic/gauss.ml";;
needs "Elliptic/autcomb.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_gausslocal_iface = !the_interface;;
let ellport_gausslocal_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Identities in fields and rings.                                           *)
(* ------------------------------------------------------------------------- *)

let GAC_FIELD_IOTA = prove
 (`!f i x y:A.
        field f /\ i IN ring_carrier f /\ x IN ring_carrier f /\
        y IN ring_carrier f /\
        ring_pow f i 2 = ring_neg f (ring_1 f) /\ ~(y = ring_0 f)
        ==> ring_div f (ring_neg f x) (ring_mul f i y) =
            ring_mul f i (ring_div f x y) /\
            ring_inv f (ring_mul f i y) =
            ring_mul f (ring_neg f i) (ring_inv f y)`,
  FIELD_TAC);;

let GAC_RING_SPLIT = prove
 (`!r tab ta tb tq zm zn i:A.
        tab IN ring_carrier r /\ ta IN ring_carrier r /\
        tb IN ring_carrier r /\ tq IN ring_carrier r /\
        zm IN ring_carrier r /\ zn IN ring_carrier r /\ i IN ring_carrier r
        ==> ring_sub r tab
             (ring_mul r (ring_add r zm (ring_mul r zn i)) tq) =
            ring_add r (ring_sub r (ring_sub r tab ta) tb)
             (ring_add r (ring_sub r ta (ring_mul r zm tq))
                         (ring_sub r tb (ring_mul r zn (ring_mul r i tq))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A square root of -1 and the Gaussian integers are P-integral.             *)
(* ------------------------------------------------------------------------- *)

let GAC_PINT_SQRT_MINUS1 = prove
 (`!k:A ring P i.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k)
        ==> nf_pint k P i`,
  ASM_SMT_TAC[NFF_PINT_SQUARE; NF_PMULT_0; NF_PMULT_NEG; NF_PMULT_NUM;
    RING_OF_NUM_1]);;

let GAC_PINT_GAUSS = prove
 (`!k:A ring P i (m:int) (n:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k)
        ==> nf_pint k P
             (ring_add k (ring_of_int k m) (ring_mul k (ring_of_int k n) i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_pint k P (i:A) /\ nf_pint k P (ring_of_int k m:A) /\
    nf_pint k P (ring_of_int k n:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GAC_PINT_SQRT_MINUS1; NF_PINT_INTEGER;
     RING_OF_INT_IN_RING_OF_INTEGERS];
    REWRITE_TAC[GSYM NF_PMULT_0] THEN NFF_PMULT_ASM_TAC `0`]);;

(* ------------------------------------------------------------------------- *)
(* The automorphism iota(x,y) = (-x,i y) of y^2 = x^3 + a x keeps every      *)
(* E_nu and multiplies the parameter t = x / y by i.                         *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FILT_SQRT_MINUS1 = prove
 (`!k:A ring P a i nu Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a IN ring_carrier k /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q /\
        nf_ec_filt k P nu Q
        ==> ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
             (ec_cov_point k (i,ring_0 k,ring_0 k,ring_0 k) Q) /\
            nf_ec_filt k P nu
             (ec_cov_point k (i,ring_0 k,ring_0 k,ring_0 k) Q) /\
            nf_ec_tcoord k
             (ec_cov_point k (i,ring_0 k,ring_0 k,ring_0 k) Q) =
            ring_mul k i (nf_ec_tcoord k Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `i:A`] SAU_SQRT_MINUS1_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
                   `a:A`; `ring_0 k:A`; `i:A`; `ring_0 k:A`; `ring_0 k:A`;
                   `ring_0 k:A`; `Q:(A#A)option`] EC_COV_CURVE) THEN
    ASM_SMT_TAC[RING_0; EC_AUT_SQRT_MINUS1; IN_EC_AUT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GAC_PINT_SQRT_MINUS1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ring_neg k i:A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NF_PMULT_0; NF_PMULT_NEG];
    ALL_TAC] THEN
  UNDISCH_TAC `nf_ec_filt k P nu (Q:(A#A)option)` THEN
  UNDISCH_TAC
   `ec_curve(k:A ring,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q` THEN
  SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; CONJUNCT1 ec_cov_point;
    nf_ec_filt; nf_ec_tcoord] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[ec_curve] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SAU_COV_POINT_I; nf_ec_filt; nf_ec_tcoord] THEN
  MP_TAC(ISPECL [`k:A ring`; `i:A`; `x:A`; `y:A`] GAC_FIELD_IOTA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `nu:num`; `i:A`;
                   `ring_div k x y:A`] NF_PMULT_MUL) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; NF_PMULT_0];
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `3 * nu`; `ring_neg k i:A`;
                   `ring_inv k y:A`] NF_PMULT_MUL) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; NF_PMULT_0]]);;

(* ------------------------------------------------------------------------- *)
(* The first-order law with multiplication by Z[i]: on E_nu the parameter of *)
(* [m + n i]Q is (m + n i) t(Q) up to P^(3 nu).                              *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FILT_GAUSS_MUL = prove
 (`!k:A ring P a i nu Q (m:int) (n:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q /\
        nf_ec_filt k P nu Q
        ==> ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
             (ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                          (i,ring_0 k,ring_0 k,ring_0 k) (m,n) Q) /\
            nf_ec_filt k P nu
             (ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                          (i,ring_0 k,ring_0 k,ring_0 k) (m,n) Q) /\
            nf_pmult k P (3 * nu)
             (ring_sub k
               (nf_ec_tcoord k
                 (ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                              (i,ring_0 k,ring_0 k,ring_0 k) (m,n) Q))
               (ring_mul k
                 (ring_add k (ring_of_int k m)
                             (ring_mul k (ring_of_int k n) i))
                 (nf_ec_tcoord k Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_aut_comb] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER) THEN
  ABBREV_TAC
   `A1 = group_zpow (ec_group(k:A ring,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k))
                    Q m` THEN
  ABBREV_TAC
   `B1 = group_zpow (ec_group(k:A ring,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k))
                    (ec_cov_point k (i,ring_0 k,ring_0 k,ring_0 k) Q) n` THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `nf_ec_tcoord k
      (ec_add(k:A ring,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) A1 B1)`;
    `nf_ec_tcoord k (A1:(A#A)option)`; `nf_ec_tcoord k (B1:(A#A)option)`;
    `nf_ec_tcoord k (Q:(A#A)option)`; `ring_of_int k m:A`;
    `ring_of_int k n:A`; `i:A`] GAC_RING_SPLIT) THEN
  ASM_SMT_TAC[RING_OF_INT; NF_PMULT_ADD; NFF_TCOORD_CARRIER; SVI_FILT_ZPOW;
    EC_CURVE_ADD; RING_0; NF_EC_FILT_ADD; nf_pint; NF_EC_FILT_SQRT_MINUS1]);;

(* ------------------------------------------------------------------------- *)
(* The ratio t([m + n i]Q) / t(Q) is m + n i up to P^(2 nu).                 *)
(* ------------------------------------------------------------------------- *)

let GAC_FIELD_RATIO = prove
 (`!f tw tq c:A.
        field f /\ tw IN ring_carrier f /\ tq IN ring_carrier f /\
        c IN ring_carrier f /\ ~(tq = ring_0 f)
        ==> ring_div f (ring_sub f tw (ring_mul f c tq)) tq =
            ring_sub f (ring_div f tw tq) c`,
  FIELD_TAC);;

let NF_EC_TCOORD_GAUSS_MUL_RATIO = prove
 (`!k:A ring P a i nu Q (m:int) (n:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q /\
        nf_ec_filt k P nu Q /\ ~(Q = NONE)
        ==> nf_pmult k P (2 * nu)
             (ring_sub k
               (ring_div k
                 (nf_ec_tcoord k
                   (ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                                (i,ring_0 k,ring_0 k,ring_0 k) (m,n) Q))
                 (nf_ec_tcoord k Q))
               (ring_add k (ring_of_int k m)
                           (ring_mul k (ring_of_int k n) i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`; `ring_0 k:A`;
                 `Q:(A#A)option`] SVI_EXACT_LEVEL) THEN
  ASM_SIMP_TAC[SVB_CH_FILT_1; nf_pint; RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(nu:num) <= mu` ASSUME_TAC THENL
   [ASM_SMT_TAC[SVA_FILT_TCOORD; nf_pmult];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `i:A`; `mu:num`;
                 `Q:(A#A)option`; `m:int`; `n:int`] NF_EC_FILT_GAUSS_MUL) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `W = ec_aut_comb (k:A ring,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m,n) Q` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL GAC_PINT_GAUSS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER) THEN
  ASM_SIMP_TAC[GSYM GAC_FIELD_RATIO; NFF_TCOORD_CARRIER] THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2 * mu` THEN
  ASM_SMT_TAC[NFF_TCOORD_CARRIER; SVI_PMULT_DIV]);;

(* ------------------------------------------------------------------------- *)
(* Integer multiples on y^2 = x^3 + a x^2 + b x + c: the ratio form of       *)
(* SVI_FILT_ZPOW.                                                            *)
(* ------------------------------------------------------------------------- *)

let NF_EC_TCOORD_ZPOW_RATIO = prove
 (`!k:A ring P a b c nu Q (n:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
        nf_ec_filt k P nu Q /\ ~(Q = NONE)
        ==> nf_pmult k P (2 * nu)
             (ring_sub k
               (ring_div k
                 (nf_ec_tcoord k
                   (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
                 (nf_ec_tcoord k Q))
               (ring_of_int k n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL SVI_EXACT_LEVEL) THEN
  ASM_SIMP_TAC[SVB_CH_FILT_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(nu:num) <= mu` ASSUME_TAC THENL
   [ASM_SMT_TAC[SVA_FILT_TCOORD; nf_pmult];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `n:int`] SVI_FILT_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Z = group_zpow (ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)) Q n` THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM GAC_FIELD_RATIO; RING_OF_INT; NFF_TCOORD_CARRIER] THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2 * mu` THEN
  ASM_SMT_TAC[NFF_TCOORD_CARRIER; SVI_PMULT_DIV]);;

(* ------------------------------------------------------------------------- *)
(* An affine point with x nonzero is in E_1 exactly when 1 / x has positive  *)
(* valuation.                                                                *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FILT_POINT_INV = prove
 (`!k:A ring P a b c x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        ~(x = ring_0 k)
        ==> (nf_pmult k P 1 (ring_inv k x) <=>
             nf_ec_filt k P 1 (SOME(x,y)))`,
  ASM_SMT_TAC[NF_EC_FILT_POINT; NUMBER_FIELD_IMP_FIELD; ec_curve; nf_pmult;
    nf_pint; RING_INV; FIELD_INV_EQ_0; NUMBER_FIELD_VALUATION_INV]);;

(* ------------------------------------------------------------------------- *)
(* The local test: identities.                                               *)
(* ------------------------------------------------------------------------- *)

let GAC_FIELD_UNIT = prove
 (`!f x w e h:A.
        field f /\ x IN ring_carrier f /\ w IN ring_carrier f /\
        e IN ring_carrier f /\ h IN ring_carrier f /\
        ~(ring_add f (ring_1 f) e = ring_0 f) /\
        ring_mul f x (ring_add f (ring_1 f) e) = ring_add f w h
        ==> ring_sub f x w =
            ring_mul f (ring_inv f (ring_add f (ring_1 f) e))
                       (ring_sub f h (ring_mul f w e))`,
  FIELD_TAC);;

let GAC_FIELD_REL = prove
 (`!f tw tq c:A.
        field f /\ tw IN ring_carrier f /\ tq IN ring_carrier f /\
        c IN ring_carrier f /\ ~(tq = ring_0 f)
        ==> tw = ring_mul f tq
                  (ring_add f c (ring_sub f (ring_div f tw tq) c))`,
  FIELD_TAC);;

let GAC_FIELD_SIDE = prove
 (`!f tw tu tu0 c0 c e e':A.
        field f /\ tw IN ring_carrier f /\ tu IN ring_carrier f /\
        tu0 IN ring_carrier f /\ c0 IN ring_carrier f /\
        c IN ring_carrier f /\ e IN ring_carrier f /\
        e' IN ring_carrier f /\ ~(tu0 = ring_0 f) /\
        tw = ring_mul f tu (ring_add f c0 e) /\
        tw = ring_mul f tu0 (ring_add f c e')
        ==> ring_mul f (ring_div f tu tu0) (ring_add f c0 e) =
            ring_add f c e'`,
  FIELD_TAC);;

let GAC_RING_GAUSS_SUM = prove
 (`!r i zm zn zm' zn':A.
        i IN ring_carrier r /\ zm IN ring_carrier r /\
        zn IN ring_carrier r /\ zm' IN ring_carrier r /\
        zn' IN ring_carrier r /\ ring_add r zn zn' = ring_0 r
        ==> ring_add r (ring_add r zm (ring_mul r zn i))
                       (ring_add r zm' (ring_mul r zn' i)) =
            ring_add r zm zm'`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let GAC_RING_LOCAL = prove
 (`!r B C c0 d0 c d e e' h h' N:A.
        B IN ring_carrier r /\ C IN ring_carrier r /\
        c0 IN ring_carrier r /\ d0 IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        e IN ring_carrier r /\ e' IN ring_carrier r /\
        h IN ring_carrier r /\ h' IN ring_carrier r /\
        N IN ring_carrier r /\
        ring_mul r B (ring_add r c0 e) = ring_add r c e' /\
        ring_mul r C (ring_add r d0 h) = ring_add r d h' /\
        ring_add r c0 d0 = ring_1 r /\ ring_add r c d = N
        ==> ring_mul r B (ring_add r (ring_1 r) (ring_add r e h)) =
            ring_add r N
             (ring_add r (ring_add r e' h')
                         (ring_mul r (ring_sub r B C) (ring_add r d0 h)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let GAC_RING_SQUARE = prove
 (`!r B1 B2 n1 n2:A.
        B1 IN ring_carrier r /\ B2 IN ring_carrier r /\
        n1 IN ring_carrier r /\ n2 IN ring_carrier r
        ==> ring_sub r (ring_pow r n1 2) n2 =
            ring_sub r
             (ring_add r (ring_sub r (ring_pow r B1 2) B2) (ring_sub r B2 n2))
             (ring_mul r (ring_sub r B1 n1)
               (ring_add r (ring_sub r B1 n1) (ring_add r n1 n1)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let GAC_GAUSS_SUM = prove
 (`!k:A ring i (m:int) (n:int) (m':int) (n':int) (N:int).
        i IN ring_carrier k /\ m + m' = N /\ n + n' = &0
        ==> ring_add k
             (ring_add k (ring_of_int k m) (ring_mul k (ring_of_int k n) i))
             (ring_add k (ring_of_int k m')
                         (ring_mul k (ring_of_int k n') i)) =
            ring_of_int k N`,
  ASM_SMT_TAC[RING_OF_INT_ADD; GAC_RING_GAUSS_SUM; RING_OF_INT;
    RING_OF_INT_0]);;

(* ------------------------------------------------------------------------- *)
(* x (1 + e) = w + h with w integral and e, h in P gives x = w mod P.        *)
(* ------------------------------------------------------------------------- *)

let GAC_UNIT_CONG = prove
 (`!k:A ring P x w e h.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ nf_pint k P w /\
        nf_pmult k P 1 e /\ nf_pmult k P 1 h /\
        ring_mul k x (ring_add k (ring_1 k) e) = ring_add k w h
        ==> nf_pmult k P 1 (ring_sub k x w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL NFF_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `w:A`; `e:A`; `h:A`] GAC_FIELD_UNIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NFF_PINT_CARRIER; NFF_PMULT_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  NFF_PMULT_ASM_TAC `1`);;

(* ------------------------------------------------------------------------- *)
(* The relative form of the first-order law: t([m + n i]Q) =                 *)
(* t(Q) (m + n i + e) with e in P, for every point of E_1 (O included).      *)
(* ------------------------------------------------------------------------- *)

let GAC_GAUSS_REL = prove
 (`!k:A ring P a i Q (m:int) (n:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q /\
        nf_ec_filt k P 1 Q
        ==> ?e. nf_pmult k P 1 e /\
                nf_ec_tcoord k
                 (ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                              (i,ring_0 k,ring_0 k,ring_0 k) (m,n) Q) =
                ring_mul k (nf_ec_tcoord k Q)
                 (ring_add k
                   (ring_add k (ring_of_int k m)
                               (ring_mul k (ring_of_int k n) i)) e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER) THEN
  SUBGOAL_THEN `nf_pint k P (ring_0 k:A)` ASSUME_TAC THENL
   [REWRITE_TAC[nf_pint; RING_0]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL GAC_PINT_GAUSS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER) THEN
  ABBREV_TAC
   `c:A = ring_add k (ring_of_int k m) (ring_mul k (ring_of_int k n) i)` THEN
  ASM_CASES_TAC `Q:(A#A)option = NONE` THENL
   [EXISTS_TAC `ring_0 k:A` THEN
    ASM_SIMP_TAC[NF_PMULT_ZERO; EC_AUT_COMB_NONE; RING_0; nf_ec_tcoord;
                 RING_MUL_LZERO; RING_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `i:A`; `1`;
                 `Q:(A#A)option`; `m:int`; `n:int`] NF_EC_FILT_GAUSS_MUL) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `i:A`; `1`;
                 `Q:(A#A)option`; `m:int`; `n:int`]
    NF_EC_TCOORD_GAUSS_MUL_RATIO) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  ABBREV_TAC
   `W = ec_aut_comb (k:A ring,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m,n) Q` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `ring_sub k (ring_div k (nf_ec_tcoord k (W:(A#A)option))
                           (nf_ec_tcoord k (Q:(A#A)option))) c:A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NF_PMULT_MONO THEN ASM_SMT_TAC[];
    MATCH_MP_TAC GAC_FIELD_REL THEN ASM_SIMP_TAC[NFF_TCOORD_CARRIER;
      SVT_TCOORD_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* One curve, one index: if [m0 + n0 i]U = [m + n i]U0 with U0 not O, then   *)
(* (t(U) / t(U0)) (m0 + n0 i + e) = m + n i + e' with e, e' in P.            *)
(* ------------------------------------------------------------------------- *)

let GAC_SIDE = prove
 (`!k:A ring P a i U0 U (m0:int) (n0:int) (m:int) (n:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) U0 /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) U /\
        nf_ec_filt k P 1 U0 /\ nf_ec_filt k P 1 U /\ ~(U0 = NONE) /\
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m0,n0) U =
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m,n) U0
        ==> ?e e'. nf_pmult k P 1 e /\ nf_pmult k P 1 e' /\
                   ring_mul k
                    (ring_div k (nf_ec_tcoord k U) (nf_ec_tcoord k U0))
                    (ring_add k
                      (ring_add k (ring_of_int k m0)
                                  (ring_mul k (ring_of_int k n0) i)) e) =
                   ring_add k
                    (ring_add k (ring_of_int k m)
                                (ring_mul k (ring_of_int k n) i)) e'`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; GAC_GAUSS_REL; SVT_TCOORD_NZ;
    NFF_TCOORD_CARRIER; NFF_PMULT_CARRIER; GAC_FIELD_SIDE; RING_ADD; RING_MUL;
    RING_OF_INT; nf_pint]);;

(* ------------------------------------------------------------------------- *)
(* One index of the local test: B = C mod P implies B = N mod P.             *)
(* ------------------------------------------------------------------------- *)

let NF_EC_GAUSS_LOCAL_RATIO = prove
 (`!k:A ring P a a' i U0 U V0 V
    (m0:int) (n0:int) (m:int) (n:int)
    (m0':int) (n0':int) (m':int) (n':int) (N:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        nf_pint k P a /\ nf_pint k P a' /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) U0 /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) U /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k) V0 /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k) V /\
        nf_ec_filt k P 1 U0 /\ nf_ec_filt k P 1 U /\
        nf_ec_filt k P 1 V0 /\ nf_ec_filt k P 1 V /\
        ~(U0 = NONE) /\ ~(V0 = NONE) /\
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m0,n0) U =
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m,n) U0 /\
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m0',n0') V =
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m',n') V0 /\
        m0 + m0' = &1 /\ n0 + n0' = &0 /\
        m + m' = N /\ n + n' = &0 /\
        nf_pmult k P 1
         (ring_sub k
           (ring_div k (nf_ec_tcoord k U) (nf_ec_tcoord k U0))
           (ring_div k (nf_ec_tcoord k V) (nf_ec_tcoord k V0)))
        ==> nf_pmult k P 1
             (ring_sub k
               (ring_div k (nf_ec_tcoord k U) (nf_ec_tcoord k U0))
               (ring_of_int k N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL GAC_SIDE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` (X_CHOOSE_THEN `e':A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a':A`; `i:A`; `V0:(A#A)option`;
                 `V:(A#A)option`; `m0':int`; `n0':int`; `m':int`; `n':int`]
    GAC_SIDE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A` (X_CHOOSE_THEN `h':A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `nf_pint k P
     (ring_add k (ring_of_int k m0) (ring_mul k (ring_of_int k n0) i):A) /\
    nf_pint k P
     (ring_add k (ring_of_int k m) (ring_mul k (ring_of_int k n) i):A) /\
    nf_pint k P
     (ring_add k (ring_of_int k m0') (ring_mul k (ring_of_int k n0') i):A) /\
    nf_pint k P
     (ring_add k (ring_of_int k m') (ring_mul k (ring_of_int k n') i):A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC GAC_PINT_GAUSS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `i:A`; `m0:int`; `n0:int`; `m0':int`;
                 `n0':int`; `&1:int`] GAC_GAUSS_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[RING_OF_INT_1] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (nf_ec_tcoord k (U:(A#A)option)) (nf_ec_tcoord k U0) IN
    ring_carrier k /\
    ring_div k (nf_ec_tcoord k (V:(A#A)option)) (nf_ec_tcoord k V0) IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_DIV; NFF_TCOORD_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pint k P (ring_of_int k N:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_PINT_INTEGER; RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ABBREV_TAC
   `B:A = ring_div k (nf_ec_tcoord k (U:(A#A)option)) (nf_ec_tcoord k U0)` THEN
  ABBREV_TAC
   `C:A = ring_div k (nf_ec_tcoord k (V:(A#A)option)) (nf_ec_tcoord k V0)` THEN
  ABBREV_TAC
   `c0:A =
    ring_add k (ring_of_int k m0) (ring_mul k (ring_of_int k n0) i)` THEN
  ABBREV_TAC
   `c:A = ring_add k (ring_of_int k m) (ring_mul k (ring_of_int k n) i)` THEN
  ABBREV_TAC
   `d0:A =
    ring_add k (ring_of_int k m0') (ring_mul k (ring_of_int k n0') i)` THEN
  ABBREV_TAC
   `d:A = ring_add k (ring_of_int k m') (ring_mul k (ring_of_int k n') i)` THEN
  MP_TAC(ISPECL [`k:A ring`; `B:A`; `C:A`; `c0:A`; `d0:A`; `c:A`; `d:A`;
                 `e:A`; `e':A`; `h:A`; `h':A`; `ring_of_int k N:A`]
    GAC_RING_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[NFF_PINT_CARRIER; NFF_PMULT_CARRIER; GAC_GAUSS_SUM];
    DISCH_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (ring_add k e h:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC NF_PMULT_ADD THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_add k (ring_add k e' h')
                 (ring_mul k (ring_sub k B C) (ring_add k d0 h)):A)`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  ASM_SIMP_TAC[GAC_UNIT_CONG]);;

(* ------------------------------------------------------------------------- *)
(* Soundness of the local test at precision one.                             *)
(* ------------------------------------------------------------------------- *)

let NF_EC_GAUSS_LOCAL_TEST_GEN = prove
 (`!k:A ring P a a' i U0 U1 U2 V0 V1 V2
    (m0:int) (n0:int) (m1:int) (n1:int) (m2:int) (n2:int)
    (m0':int) (n0':int) (m1':int) (n1':int) (m2':int) (n2':int)
    (N1:int) (N2:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        nf_pint k P a /\ nf_pint k P a' /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) U0 /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) U1 /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) U2 /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k) V0 /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k) V1 /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k) V2 /\
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m0,n0) U1 =
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m1,n1) U0 /\
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m0,n0) U2 =
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m2,n2) U0 /\
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m0',n0') V1 =
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m1',n1') V0 /\
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m0',n0') V2 =
        ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k)
                    (i,ring_0 k,ring_0 k,ring_0 k) (m2',n2') V0 /\
        m0 + m0' = &1 /\ n0 + n0' = &0 /\
        m1 + m1' = N1 /\ n1 + n1' = &0 /\
        m2 + m2' = N2 /\ n2 + n2' = &0 /\
        nf_ec_filt k P 1 U0 /\ nf_ec_filt k P 1 U1 /\
        nf_ec_filt k P 1 U2 /\ nf_ec_filt k P 1 V0 /\
        nf_ec_filt k P 1 V1 /\ nf_ec_filt k P 1 V2 /\
        ~(U0 = NONE) /\ ~(V0 = NONE) /\
        nf_pmult k P 1
         (ring_sub k
           (ring_div k (nf_ec_tcoord k U1) (nf_ec_tcoord k U0))
           (ring_div k (nf_ec_tcoord k V1) (nf_ec_tcoord k V0))) /\
        nf_pmult k P 1
         (ring_sub k
           (ring_div k (nf_ec_tcoord k U2) (nf_ec_tcoord k U0))
           (ring_div k (nf_ec_tcoord k V2) (nf_ec_tcoord k V0))) /\
        nf_pmult k P 1
         (ring_sub k
           (ring_pow k (ring_div k (nf_ec_tcoord k U1) (nf_ec_tcoord k U0)) 2)
           (ring_div k (nf_ec_tcoord k U2) (nf_ec_tcoord k U0)))
        ==> (&(ring_char(nf_residue_field k P)):int) divides
            (N1 pow 2 - N2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `a:A`; `a':A`; `i:A`; `U0:(A#A)option`;
    `U1:(A#A)option`; `V0:(A#A)option`; `V1:(A#A)option`; `m0:int`;
    `n0:int`; `m1:int`; `n1:int`; `m0':int`; `n0':int`; `m1':int`;
    `n1':int`; `N1:int`] NF_EC_GAUSS_LOCAL_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `a:A`; `a':A`; `i:A`; `U0:(A#A)option`;
    `U2:(A#A)option`; `V0:(A#A)option`; `V2:(A#A)option`; `m0:int`;
    `n0:int`; `m2:int`; `n2:int`; `m0':int`; `n0':int`; `m2':int`;
    `n2':int`; `N2:int`] NF_EC_GAUSS_LOCAL_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (nf_ec_tcoord k (U1:(A#A)option)) (nf_ec_tcoord k U0) IN
    ring_carrier k /\
    ring_div k (nf_ec_tcoord k (U2:(A#A)option)) (nf_ec_tcoord k U0) IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_DIV; NFF_TCOORD_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pint k P (ring_of_int k N1:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_PINT_INTEGER; RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ABBREV_TAC
   `B1:A =
    ring_div k (nf_ec_tcoord k (U1:(A#A)option)) (nf_ec_tcoord k U0)` THEN
  ABBREV_TAC
   `B2:A =
    ring_div k (nf_ec_tcoord k (U2:(A#A)option)) (nf_ec_tcoord k U0)` THEN
  SUBGOAL_THEN `nf_pmult k P 1 (ring_of_int k (N1 pow 2 - N2):A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `B1:A`; `B2:A`; `ring_of_int k N1:A`;
                   `ring_of_int k N2:A`] GAC_RING_SQUARE) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    NFF_PMULT_ASM_TAC `1`;
    ALL_TAC] THEN
  ASM_SMT_TAC[SVI_RING_OF_INT_UNIT]);;

let NF_EC_GAUSS_LOCAL_TEST = prove
 (`!k:A ring P a a' i Q Q' U0 U1 U2 V0 V1 V2
    (m0:int) (n0:int) (m1:int) (n1:int) (m2:int) (n2:int)
    (m0':int) (n0':int) (m1':int) (n1':int) (m2':int) (n2':int)
    (N1:int) (N2:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        nf_pint k P a /\ ~(a = ring_0 k) /\
        nf_pint k P a' /\ ~(a' = ring_0 k) /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k) Q' /\
        U0 = ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                         (i,ring_0 k,ring_0 k,ring_0 k) (m0,n0) Q /\
        U1 = ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                         (i,ring_0 k,ring_0 k,ring_0 k) (m1,n1) Q /\
        U2 = ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                         (i,ring_0 k,ring_0 k,ring_0 k) (m2,n2) Q /\
        V0 = ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k)
                         (i,ring_0 k,ring_0 k,ring_0 k) (m0',n0') Q' /\
        V1 = ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k)
                         (i,ring_0 k,ring_0 k,ring_0 k) (m1',n1') Q' /\
        V2 = ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k)
                         (i,ring_0 k,ring_0 k,ring_0 k) (m2',n2') Q' /\
        m0 + m0' = &1 /\ n0 + n0' = &0 /\
        m1 + m1' = N1 /\ n1 + n1' = &0 /\
        m2 + m2' = N2 /\ n2 + n2' = &0 /\
        nf_ec_filt k P 1 U0 /\ nf_ec_filt k P 1 U1 /\
        nf_ec_filt k P 1 U2 /\ nf_ec_filt k P 1 V0 /\
        nf_ec_filt k P 1 V1 /\ nf_ec_filt k P 1 V2 /\
        ~(U0 = NONE) /\ ~(V0 = NONE) /\
        nf_pmult k P 1
         (ring_sub k
           (ring_div k (nf_ec_tcoord k U1) (nf_ec_tcoord k U0))
           (ring_div k (nf_ec_tcoord k V1) (nf_ec_tcoord k V0))) /\
        nf_pmult k P 1
         (ring_sub k
           (ring_div k (nf_ec_tcoord k U2) (nf_ec_tcoord k U0))
           (ring_div k (nf_ec_tcoord k V2) (nf_ec_tcoord k V0))) /\
        nf_pmult k P 1
         (ring_sub k
           (ring_pow k (ring_div k (nf_ec_tcoord k U1) (nf_ec_tcoord k U0)) 2)
           (ring_div k (nf_ec_tcoord k U2) (nf_ec_tcoord k U0)))
        ==> (&(ring_char(nf_residue_field k P)):int) divides
            (N1 pow 2 - N2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `a':A`] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> !R:(A#A)option.
              ec_curve(k,ring_0 k,ring_0 k,ring_0 k,b,ring_0 k) R
              ==> (!(m:int) (n:int).
                     ec_curve(k,ring_0 k,ring_0 k,ring_0 k,b,ring_0 k)
                      (ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,b,ring_0 k)
                                   (i,ring_0 k,ring_0 k,ring_0 k) (m,n) R)) /\
                  (!(m:int) (n:int) (m':int) (n':int).
                     ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,b,ring_0 k)
                                 (i,ring_0 k,ring_0 k,ring_0 k) (m,n)
                      (ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,b,ring_0 k)
                                   (i,ring_0 k,ring_0 k,ring_0 k) (m',n') R) =
                     ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,b,ring_0 k)
                                 (i,ring_0 k,ring_0 k,ring_0 k) (m',n')
                      (ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,b,ring_0 k)
                                   (i,ring_0 k,ring_0 k,ring_0 k) (m,n) R))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_GROUP_NONSINGULAR; RING_0; ec_nonsingular; SAU_DISC_A;
     EC_AUT_SQRT_MINUS1; EC_AUT_COMB_IN_CARRIER; IN; EC_AUT_COMB_COMMUTE;
       number_field];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a':A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q':(A#A)option`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `Q:(A#A)option`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(SPEC_ALL NF_EC_GAUSS_LOCAL_TEST_GEN) THEN ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_gausslocal_iface;;
type_invention_error := ellport_gausslocal_tie;;
