(* ========================================================================= *)
(* Reduction modulo a prime and multiplication by the Gaussian integers on   *)
(* the curves y^2 = x^3 + a x over a number field containing i.              *)
(*                                                                           *)
(* k is a number field with an element i, i^2 = -1, and P a nonzero prime of *)
(* its ring of integers, with residue field k_P. On E: y^2 = x^3 + a x the   *)
(* pair (m,n) acts as [m] + [n] iota, iota(x,y) = (-x,i y) (ec_aut_comb).    *)
(*                                                                           *)
(* Reduction modulo P commutes with iota (NF_EC_REDUCE_SQRT_MINUS1) and,     *)
(* when E has good reduction at P, with the action: the reduction of         *)
(* [m + n i]Q is [m + n i'] of the reduction of Q, where i' is the residue   *)
(* of i (NF_EC_REDUCE_GAUSS_MUL).                                            *)
(*                                                                           *)
(* If a is a unit at P and the residue characteristic is not 2, the          *)
(* Frobenius endomorphism of the reduced curve is u + v i' for integers u,   *)
(* v with u^2 + v^2 = #k_P (EC_GAUSSIAN_FROBENIUS). So [1 - (u + v i)] maps  *)
(* E(k) into the kernel of reduction, and [1 + (u + v i)] does the same on   *)
(* every curve y^2 = x^3 + a' x whose reduction is the quadratic twist of    *)
(* that of E by a non-square of k_P; u is odd and v is even when the residue *)
(* of a is minus a square (NF_EC_GAUSSIAN_FROBENIUS).                        *)
(*                                                                           *)
(* A converse of the local test NF_EC_GAUSS_LOCAL_TEST. For two curves       *)
(* y^2 = x^3 + a x^2 + b x + c with P-integral coefficients, points U and V  *)
(* of them in the kernels of reduction, neither of them O, and integers N1,  *)
(* N2 such that the residue characteristic divides N1^2 - N2: the ratios     *)
(* B_j = t([N_j]U) / t(U) and C_j = t([N_j]V) / t(V) of the parameters       *)
(* t = x / y have B_1 - C_1, B_2 - C_2 and B_1^2 - B_2 in P                  *)
(* (NF_EC_LOCAL_TEST_MULTIPLES). An integer divisible by the residue         *)
(* characteristic lies in P (NF_PMULT_RING_OF_INT).                          *)
(*                                                                           *)
(* After M. Bhargava and A. Burungale, "A Diophantine definition of Z in Q"  *)
(* (Lemma 5.2, the converse) and "Hilbert's tenth problem over number        *)
(* fields" (Lemma 3.6).                                                      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/formalgroup.ml";;
needs "Elliptic/gauss.ml";;
needs "Elliptic/autcomb.ml";;
needs "Elliptic/gausslocal.ml";;
needs "Elliptic/gaussfrob.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_gaussreduce_iface = !the_interface;;
let ellport_gaussreduce_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The residue of a square root of -1 is a square root of -1, and            *)
(* reduction commutes with iota.                                             *)
(* ------------------------------------------------------------------------- *)

let GRD_SQRT_MINUS1_RESIDUE = prove
 (`!k:A ring P i.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k)
        ==> nf_pint k P i /\
            nf_residue k P i IN ring_carrier(nf_residue_field k P) /\
            ring_pow (nf_residue_field k P) (nf_residue k P i) 2 =
            ring_neg (nf_residue_field k P) (ring_1(nf_residue_field k P))`,
  ASM_SMT_TAC[NFF_PINT_SQUARE; NFV_PINT_CLOSED; NF_RESIDUE; NF_RESIDUE_POW;
    NF_RESIDUE_NEG;
    NF_RESIDUE_1]);;

let GRD_SQRT_MINUS1_SQUARE = prove
 (`!r i y:A.
        i IN ring_carrier r /\ y IN ring_carrier r /\
        ring_pow r i 2 = ring_neg r (ring_1 r)
        ==> ring_neg r (ring_mul r i (ring_mul r i y)) = y`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  RING_TAC);;

let NF_EC_REDUCE_SQRT_MINUS1 = prove
 (`!(k:A ring) P i x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> nf_ec_reduce k P
              (ec_cov_point k (i,ring_0 k,ring_0 k,ring_0 k)
                            (SOME(x,y))) =
            ec_cov_point (nf_residue_field k P)
              (nf_residue k P i,ring_0(nf_residue_field k P),
               ring_0(nf_residue_field k P),ring_0(nf_residue_field k P))
              (nf_ec_reduce k P (SOME(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[SAU_COV_POINT_I] THEN
  ASM_SMT_TAC[nf_ec_reduce; RING_NEG_NEG;
    GRD_SQRT_MINUS1_SQUARE; ec_cov_point; SAU_COV_POINT_I; NF_RESIDUE;
    NF_RESIDUE_NEG; NF_RESIDUE_MUL; GRD_SQRT_MINUS1_RESIDUE;
      NF_RESIDUE_FIELD; NFV_PINT_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Reduction commutes with the action of the Gaussian integers. A unit a     *)
(* at a prime of odd residue characteristic gives good reduction.            *)
(* ------------------------------------------------------------------------- *)

let GRD_UNIT_DISC = prove
 (`!k:A ring P a.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a
        ==> ~(nf_residue k P a = ring_0(nf_residue_field k P)) /\
            ~nf_pmult k P 1
               (ec_disc(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k))`,
  ASM_SMT_TAC[NFV_PINT_CLOSED; NF_RESIDUE_FIELD; NF_RESIDUE_EQ_0;
    NF_EC_REDUCE_DISC; NF_RESIDUE_0; SAU_DISC_A; NF_RESIDUE]);;

let NF_EC_REDUCE_GAUSS_MUL = prove
 (`!(k:A ring) P a i (m:int) (n:int) Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\
        ~nf_pmult k P 1
           (ec_disc(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)) /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q
        ==> nf_ec_reduce k P
              (ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                           (i,ring_0 k,ring_0 k,ring_0 k) (m,n) Q) =
            ec_aut_comb
              (nf_residue_field k P,ring_0(nf_residue_field k P),
               ring_0(nf_residue_field k P),ring_0(nf_residue_field k P),
               nf_residue k P a,ring_0(nf_residue_field k P))
              (nf_residue k P i,ring_0(nf_residue_field k P),
               ring_0(nf_residue_field k P),ring_0(nf_residue_field k P))
              (m,n) (nf_ec_reduce k P Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL GRD_SQRT_MINUS1_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc(k:A ring,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NF_PMULT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Q:(A#A)option) IN
    group_carrier(ec_group(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP_CURVE; IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_0 k:A`; `a:A`;
                 `ring_0 k:A`] NF_EC_REDUCE_GROUP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[NF_RESIDUE_0] THEN DISCH_THEN(LABEL_TAC "hom") THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `a:A`; `ring_0 k:A`;
                 `(i:A,ring_0 k:A,ring_0 k:A,ring_0 k:A)`] GAC_EC_SETUP) THEN
  ASM_SIMP_TAC[EC_AUT_SQRT_MINUS1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`nf_residue_field k (P:A->bool)`;
    `ring_0(nf_residue_field k (P:A->bool))`;
    `ring_0(nf_residue_field k (P:A->bool))`;
    `ring_0(nf_residue_field k (P:A->bool))`;
    `nf_residue k P (a:A)`;
    `ring_0(nf_residue_field k (P:A->bool))`;
    `(nf_residue k P (i:A),ring_0(nf_residue_field k (P:A->bool)),
      ring_0(nf_residue_field k (P:A->bool)),
      ring_0(nf_residue_field k (P:A->bool)))`] GAC_EC_SETUP) THEN
  ASM_SIMP_TAC[RING_0; EC_AUT_SQRT_MINUS1; NF_RESIDUE] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_ZPOW th; GROUP_ZPOW]) THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC
   `ec_curve(k:A ring,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q` THEN
  SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point; nf_ec_reduce;
    ec_curve; NF_EC_REDUCE_SQRT_MINUS1]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius endomorphism of the reduced curve as a Gaussian integer:    *)
(* 1 - (u + v i) maps the points into the kernel of reduction, and           *)
(* 1 + (u + v i) does so on the curves that reduce to a twist.               *)
(* ------------------------------------------------------------------------- *)

let GRD_COMB_KILL = prove
 (`!(f:A ring) a i (u:int) (v:int) W.
        field f /\ a IN ring_carrier f /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f) /\
        W IN group_carrier
              (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)) /\
        ec_aut_comb (f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                    (i,ring_0 f,ring_0 f,ring_0 f) (u,v) W = W
        ==> ec_aut_comb (f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                        (i,ring_0 f,ring_0 f,ring_0 f) (&1 - u,--v) W =
            NONE`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&1 - u:int,--v:int) = (&1 + --u,&0 + --v)` SUBST1_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[EC_AUT_COMB_ADD; EC_AUT_COMB_NEG; EC_AUT_COMB_ONE; RING_0;
    EC_GROUP; GROUP_MUL_RINV; EC_AUT_SQRT_MINUS1]);;

let GRD_COMB_KILL_NEG = prove
 (`!(f:A ring) a i (u:int) (v:int) W.
        field f /\ a IN ring_carrier f /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f) /\
        W IN group_carrier
              (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)) /\
        ec_aut_comb (f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                    (i,ring_0 f,ring_0 f,ring_0 f) (--u,--v) W = W
        ==> ec_aut_comb (f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                        (i,ring_0 f,ring_0 f,ring_0 f) (&1 + u,v) W =
            NONE`,
  ASM_SMT_TAC[GRD_COMB_KILL]);;

let GRD_REDUCED_POINT = prove
 (`!(k:A ring) P a Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q
        ==> ec_curve(nf_residue_field k P,ring_0(nf_residue_field k P),
                     ring_0(nf_residue_field k P),
                     ring_0(nf_residue_field k P),
                     nf_residue k P a,ring_0(nf_residue_field k P))
                    (nf_ec_reduce k P Q) /\
            nf_ec_reduce k P Q IN
            group_carrier
             (ec_group(nf_residue_field k P,ring_0(nf_residue_field k P),
                       ring_0(nf_residue_field k P),
                       ring_0(nf_residue_field k P),
                       nf_residue k P a,ring_0(nf_residue_field k P)))`,
  ASM_SMT_TAC[NFV_PINT_CLOSED; NF_RESIDUE_FIELD; GRD_UNIT_DISC;
    NF_EC_REDUCE_CURVE; NF_RESIDUE_0; EC_GROUP_CURVE; NF_RESIDUE;
    SAU_DISC_A; IN]);;

let GRD_FILT_REDUCED_NONE = prove
 (`!(k:A ring) P a i (m:int) (n:int) Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k) /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q /\
        ec_aut_comb
          (nf_residue_field k P,ring_0(nf_residue_field k P),
           ring_0(nf_residue_field k P),ring_0(nf_residue_field k P),
           nf_residue k P a,ring_0(nf_residue_field k P))
          (nf_residue k P i,ring_0(nf_residue_field k P),
           ring_0(nf_residue_field k P),ring_0(nf_residue_field k P))
          (m,n) (nf_ec_reduce k P Q) = NONE
        ==> nf_ec_filt k P 1
             (ec_aut_comb (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                          (i,ring_0 k,ring_0 k,ring_0 k) (m,n) Q)`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; NFV_PINT_CLOSED; GRD_UNIT_DISC;
    NFF_PINT_CARRIER; NF_PMULT_ZERO; EC_GROUP_CURVE; RING_0;
    EC_AUT_COMB_IN_CARRIER; EC_AUT_SQRT_MINUS1; IN; NF_EC_REDUCE_EQ_NONE;
    NF_EC_REDUCE_GAUSS_MUL]);;

let NF_EC_GAUSSIAN_FROBENIUS = prove
 (`!(k:A ring) P a i.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k)
        ==> ?u v:int.
              &(CARD(ring_carrier(nf_residue_field k P))) =
              u pow 2 + v pow 2 /\
              (!Q. ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k) Q
                   ==> nf_ec_filt k P 1
                        (ec_aut_comb
                          (k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)
                          (i,ring_0 k,ring_0 k,ring_0 k)
                          (&1 - u,--v) Q)) /\
              (!a' l Q.
                   nf_pint k P a' /\
                   l IN ring_carrier(nf_residue_field k P) /\
                   (!y. y IN ring_carrier(nf_residue_field k P)
                        ==> ~(ring_pow (nf_residue_field k P) y 2 = l)) /\
                   nf_residue k P a' =
                   ring_mul (nf_residue_field k P)
                     (ring_pow (nf_residue_field k P) l 2)
                     (nf_residue k P a) /\
                   ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k) Q
                   ==> nf_ec_filt k P 1
                        (ec_aut_comb
                          (k,ring_0 k,ring_0 k,ring_0 k,a',ring_0 k)
                          (i,ring_0 k,ring_0 k,ring_0 k)
                          (&1 + u,v) Q)) /\
              (!e. e IN ring_carrier(nf_residue_field k P) /\
                   nf_residue k P a =
                   ring_neg (nf_residue_field k P)
                     (ring_pow (nf_residue_field k P) e 2)
                   ==> ~(&2 divides u) /\ &2 divides v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NF_RESIDUE_FIELD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a:A)`;
                 `nf_residue k P (i:A)`] EC_GAUSSIAN_FROBENIUS) THEN
  ASM_SIMP_TAC[NF_RESIDUE; GRD_UNIT_DISC; GRD_SQRT_MINUS1_RESIDUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "F1")
     (CONJUNCTS_THEN2 (LABEL_TAC "F2")
       (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC [`u:int`; `v:int`] THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GRD_FILT_REDUCED_NONE; GRD_REDUCED_POINT; GRD_COMB_KILL;
     EC_AUT_COMB_GROUP; RING_0; NF_RESIDUE; GRD_SQRT_MINUS1_RESIDUE];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MATCH_MP_TAC GRD_FILT_REDUCED_NONE THEN ASM_SMT_TAC[GRD_REDUCED_POINT;
      GRD_COMB_KILL_NEG; RING_POW; EC_AUT_COMB_GROUP; RING_0; NF_RESIDUE;
      NF_RESIDUE_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
      FIELD_IMP_INTEGRAL_DOMAIN; GRD_SQRT_MINUS1_RESIDUE]]);;

(* ------------------------------------------------------------------------- *)
(* The local test for the integer multiples of two points of the kernels     *)
(* of reduction.                                                             *)
(* ------------------------------------------------------------------------- *)

let NF_PMULT_RING_OF_INT = prove
 (`!k:A ring P s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (&(ring_char(nf_residue_field k P)):int) divides s
        ==> nf_pmult k P 1 (ring_of_int k s)`,
  ASM_SIMP_TAC[NF_RESIDUE_CHAR; FORALL_INT_CASES; RING_OF_INT_CASES;
    INT_DIVIDES_RNEG; num_divides; NF_PMULT_NEG]);;

let GRD_TEST_CONG = prove
 (`!k:A ring P b1 b2 c1 c2 n1 n2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
        c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
        nf_pint k P n1 /\ nf_pint k P n2 /\
        nf_pmult k P 1 (ring_sub k b1 n1) /\
        nf_pmult k P 1 (ring_sub k b2 n2) /\
        nf_pmult k P 1 (ring_sub k c1 n1) /\
        nf_pmult k P 1 (ring_sub k c2 n2) /\
        nf_pmult k P 1 (ring_sub k (ring_pow k n1 2) n2)
        ==> nf_pmult k P 1 (ring_sub k b1 c1) /\
            nf_pmult k P 1 (ring_sub k b2 c2) /\
            nf_pmult k P 1 (ring_sub k (ring_pow k b1 2) b2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(n1:A) IN ring_carrier k /\ (n2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k b1 c1:A =
      ring_sub k (ring_sub k b1 n1) (ring_sub k c1 n1)`
    SUBST1_TAC THENL [RING_TAC; NFF_PMULT_ASM_TAC `1`];
    SUBGOAL_THEN
     `ring_sub k b2 c2:A =
      ring_sub k (ring_sub k b2 n2) (ring_sub k c2 n2)`
    SUBST1_TAC THENL [RING_TAC; NFF_PMULT_ASM_TAC `1`];
    SUBGOAL_THEN
     `ring_sub k (ring_pow k b1 2) b2:A =
      ring_sub k
       (ring_add k
         (ring_mul k (ring_sub k b1 n1)
            (ring_add k (ring_sub k b1 n1)
                        (ring_mul k (ring_of_num k 2) n1)))
         (ring_sub k (ring_pow k n1 2) n2))
       (ring_sub k b2 n2)`
    SUBST1_TAC THENL [RING_TAC; NFF_PMULT_ASM_TAC `1`]]);;

let GRD_ZPOW_RATIO = prove
 (`!k:A ring P a b c U (N:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) U /\
        nf_ec_filt k P 1 U /\ ~(U = NONE)
        ==> ring_div k
              (nf_ec_tcoord k
                (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) U N))
              (nf_ec_tcoord k U) IN ring_carrier k /\
            nf_pmult k P 1
             (ring_sub k
               (ring_div k
                 (nf_ec_tcoord k
                   (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) U N))
                 (nf_ec_tcoord k U))
               (ring_of_int k N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                 `U:(A#A)option`; `N:int`] SVI_FILT_ZPOW) THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_DIV; NFF_TCOORD_CARRIER];
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2 * 1` THEN
    ASM_SIMP_TAC[NF_EC_TCOORD_ZPOW_RATIO; LE_REFL] THEN ARITH_TAC]);;

let NF_EC_LOCAL_TEST_MULTIPLES = prove
 (`!k:A ring P a b c a' b' c' U0 V0 (N1:int) (N2:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pint k P a' /\ nf_pint k P b' /\ nf_pint k P c' /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) U0 /\
        ec_curve(k,ring_0 k,a',ring_0 k,b',c') V0 /\
        nf_ec_filt k P 1 U0 /\ nf_ec_filt k P 1 V0 /\
        ~(U0 = NONE) /\ ~(V0 = NONE) /\
        (&(ring_char(nf_residue_field k P)):int) divides (N1 pow 2 - N2)
        ==> nf_pmult k P 1
             (ring_sub k
               (ring_div k
                 (nf_ec_tcoord k
                   (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) U0 N1))
                 (nf_ec_tcoord k U0))
               (ring_div k
                 (nf_ec_tcoord k
                   (group_zpow (ec_group(k,ring_0 k,a',ring_0 k,b',c'))
                               V0 N1))
                 (nf_ec_tcoord k V0))) /\
            nf_pmult k P 1
             (ring_sub k
               (ring_div k
                 (nf_ec_tcoord k
                   (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) U0 N2))
                 (nf_ec_tcoord k U0))
               (ring_div k
                 (nf_ec_tcoord k
                   (group_zpow (ec_group(k,ring_0 k,a',ring_0 k,b',c'))
                               V0 N2))
                 (nf_ec_tcoord k V0))) /\
            nf_pmult k P 1
             (ring_sub k
               (ring_pow k
                 (ring_div k
                   (nf_ec_tcoord k
                     (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                                 U0 N1))
                   (nf_ec_tcoord k U0)) 2)
               (ring_div k
                 (nf_ec_tcoord k
                   (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) U0 N2))
                 (nf_ec_tcoord k U0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GRD_TEST_CONG THEN
  ASM_SMT_TAC[GRD_ZPOW_RATIO; NF_PINT_INTEGER; RING_OF_INT_IN_RING_OF_INTEGERS;
    RING_OF_INT_POW; RING_OF_INT_SUB; NF_PMULT_RING_OF_INT]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_gaussreduce_iface;;
type_invention_error := ellport_gaussreduce_tie;;
