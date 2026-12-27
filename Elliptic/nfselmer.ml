(* ========================================================================= *)
(* The local conditions of the 2-descent on                                  *)
(* E: y^2 = (x - e1)(x - e2)(x - e3) over a number field k, in finite        *)
(* precision: no completion is constructed, and solvability at a prime P     *)
(* means primitive P-integral solutions modulo every power of P              *)
(* (nf_psquare, nf_conic_locsolv, nf_full2_locsolv; by Hensel's lemma and    *)
(* compactness this is solvability over the completion, which is not needed  *)
(* here).                                                                    *)
(*                                                                           *)
(* Solvability of the 2-covering attached to (d1,d2) depends only on the     *)
(* square classes (NF_FULL2_LOCSOLV_SQUARES), and every point of E(k) gives  *)
(* solutions at every prime (NF_EC_FULL2_DESCENT_LOCSOLV). The local tools   *)
(* at odd primes: Hensel's lemma for squares (NF_PSQUARE_ODD,                *)
(* NF_PSQUARE_RESIDUE), and for v(c) = 1 the conic is solvable iff -b/a is   *)
(* a square (NF_CONIC_LOCSOLV_ONE); the 2-coverings project to conics        *)
(* (NF_FULL2_LOCSOLV_CONIC).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 73 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfdescent.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfselmer_iface = !the_interface;;
let ellport_nfselmer_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* u is a square at P: a square to arbitrary P-adic precision.               *)

let nf_psquare = new_definition
 `nf_psquare (k:A ring) P u <=>
        !N. ?z. z IN ring_carrier k /\
                nf_pmult k P N (ring_sub k u (ring_pow k z 2))`;;

(* The conic a X^2 + b Y^2 = c Z^2 is solvable at P.                         *)

let nf_conic_locsolv = new_definition
 `nf_conic_locsolv (k:A ring) P (a,b,c) <=>
        !N. ?x y z.
            nf_pint k P x /\ nf_pint k P y /\ nf_pint k P z /\
            ~(nf_pmult k P 1 x /\ nf_pmult k P 1 y /\ nf_pmult k P 1 z) /\
            nf_pmult k P N
              (ring_sub k
                (ring_add k (ring_mul k a (ring_pow k x 2))
                            (ring_mul k b (ring_pow k y 2)))
                (ring_mul k c (ring_pow k z 2)))`;;

(* The 2-covering of E attached to (d1,d2), the intersection of quadrics     *)
(* d1 z1^2 - d2 z2^2 = (e2 - e1) w^2, d1 z1^2 - d1 d2 z3^2 = (e3 - e1) w^2   *)
(* (x - e1 = d1 z1^2, x - e2 = d2 z2^2, x - e3 = d1 d2 z3^2), is solvable    *)
(* at P.                                                                     *)

let nf_full2_locsolv = new_definition
 `nf_full2_locsolv (k:A ring) P (e1,e2,e3) (d1,d2) <=>
        !N. ?z1 z2 z3 w.
            nf_pint k P z1 /\ nf_pint k P z2 /\ nf_pint k P z3 /\
            nf_pint k P w /\
            ~(nf_pmult k P 1 z1 /\ nf_pmult k P 1 z2 /\ nf_pmult k P 1 z3 /\
              nf_pmult k P 1 w) /\
            nf_pmult k P N
              (ring_sub k
                (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                            (ring_mul k d2 (ring_pow k z2 2)))
                (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2))) /\
            nf_pmult k P N
              (ring_sub k
                (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                            (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
                (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)))`;;

(* ------------------------------------------------------------------------- *)
(* Squares at a prime, and Hensel's lemma for squares at odd primes.         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Ring identities.                                                          *)
(* ------------------------------------------------------------------------- *)

let SHS_SQ_SCALE_ID = prove
 (`!r:A ring u a z.
        u IN ring_carrier r /\ a IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_sub r (ring_mul r u (ring_pow r a 2))
                       (ring_pow r (ring_mul r z a) 2) =
            ring_mul r (ring_pow r a 2) (ring_sub r u (ring_pow r z 2))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_SQ_INV_ID = prove
 (`!r:A ring u a b.
        u IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_mul r a b = ring_1 r
        ==> ring_mul r (ring_mul r u (ring_pow r a 2)) (ring_pow r b 2) = u`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_MUL_ID = prove
 (`!r:A ring u v z w.
        u IN ring_carrier r /\ v IN ring_carrier r /\
        z IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_sub r (ring_mul r u v) (ring_pow r (ring_mul r z w) 2) =
            ring_add r (ring_mul r u (ring_sub r v (ring_pow r w 2)))
                       (ring_mul r (ring_pow r w 2)
                                   (ring_sub r u (ring_pow r z 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_BASE_ID = prove
 (`!r:A ring w.
        w IN ring_carrier r
        ==> ring_sub r (ring_pow r (ring_1 r) 2) w =
            ring_neg r (ring_sub r w (ring_1 r))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_ONE_ADD_ID = prove
 (`!r:A ring s.
        s IN ring_carrier r
        ==> ring_add r (ring_1 r) (ring_sub r s (ring_1 r)) = s`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_NEWTON_SUB_ID = prove
 (`!r:A ring s e.
        s IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_sub r (ring_sub r s e) (ring_1 r) =
            ring_sub r (ring_sub r s (ring_1 r)) e`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_NEWTON_ID = prove
 (`!r:A ring s w h.
        s IN ring_carrier r /\ w IN ring_carrier r /\ h IN ring_carrier r /\
        ring_mul r (ring_mul r (ring_of_num r 2) s) h = ring_1 r
        ==> ring_sub r
              (ring_pow r
                (ring_sub r s (ring_mul r h (ring_sub r (ring_pow r s 2) w)))
                2)
              w =
            ring_pow r (ring_mul r h (ring_sub r (ring_pow r s 2) w)) 2`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_INV_SQ_ID = prove
 (`!r:A ring u z t.
        u IN ring_carrier r /\ z IN ring_carrier r /\ t IN ring_carrier r /\
        ring_mul r z t = ring_1 r
        ==> ring_sub r (ring_mul r u (ring_pow r t 2)) (ring_1 r) =
            ring_mul r (ring_sub r u (ring_pow r z 2)) (ring_pow r t 2)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHS_LIFT_ID = prove
 (`!r:A ring u s t v.
        u IN ring_carrier r /\ s IN ring_carrier r /\
        t IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r t v = ring_1 r
        ==> ring_sub r u (ring_pow r (ring_mul r s v) 2) =
            ring_mul r (ring_neg r (ring_pow r v 2))
              (ring_sub r (ring_pow r s 2) (ring_mul r u (ring_pow r t 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Levels: multiplication by a fixed element shifts levels boundedly.        *)
(* ------------------------------------------------------------------------- *)

let SHS_PMULT_SCALE = prove
 (`!k:A ring P c N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ c IN ring_carrier k
        ==> ?M. !x. nf_pmult k P M x ==> nf_pmult k P N (ring_mul k c x)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `N + num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P
                                 (c:A)))` THEN
  ASM_SMT_TAC[nf_pmult; RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL;
    NUMBER_FIELD_VALUATION_MUL]);;

let SHS_PMULT_DIV_SQ = prove
 (`!k:A ring P e z N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e IN ring_carrier k /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\
        nf_pmult k P N e /\
        &1 + dedekind_valuation (ring_of_integers k,k) I P
          (ring_pow k z 2) <= &N
        ==> nf_pmult k P 1 (ring_mul k e (ring_pow k (ring_inv k z) 2))`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; nf_pmult; RING_INV; RING_MUL; RING_POW;
    INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; NUMBER_FIELD_VALUATION_MUL;
    NUMBER_FIELD_VALUATION_POW; NUMBER_FIELD_VALUATION_INV]);;

(* ------------------------------------------------------------------------- *)
(* Square classes, products and valuations.                                  *)
(* ------------------------------------------------------------------------- *)

let SHS_PSQUARE_SCALE = prove
 (`!k:A ring P u a.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ a IN ring_carrier k /\ nf_psquare k P u
        ==> nf_psquare k P (ring_mul k u (ring_pow k a 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_psquare] THEN STRIP_TAC THEN
  X_GEN_TAC `N:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_pow k a 2:A`; `N:num`]
    SHS_PMULT_SCALE) THEN
  ASM_SMT_TAC[RING_POW; RING_MUL; SHS_SQ_SCALE_ID]);;

let NF_PSQUARE_SQUARES = prove
 (`!k:A ring P u a.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> (nf_psquare k P (ring_mul k u (ring_pow k a 2)) <=>
             nf_psquare k P u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ring_mul k u (ring_pow k a 2):A`; `ring_inv k a:A`]
      SHS_PSQUARE_SCALE) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; SHS_SQ_INV_ID;
                 FIELD_MUL_RINV];
    MATCH_MP_TAC SHS_PSQUARE_SCALE THEN ASM_REWRITE_TAC[]]);;

let NF_PSQUARE_MUL = prove
 (`!k:A ring P u v.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ v IN ring_carrier k /\
        nf_psquare k P u /\ nf_psquare k P v
        ==> nf_psquare k P (ring_mul k u v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_psquare] THEN
  X_GEN_TAC `N:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `N:num`]
    SHS_PMULT_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M1:num`) THEN
  UNDISCH_TAC `nf_psquare k P (v:A)` THEN REWRITE_TAC[nf_psquare] THEN
  DISCH_THEN(MP_TAC o SPEC `M1:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_pow k w 2:A`; `N:num`]
    SHS_PMULT_SCALE) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(X_CHOOSE_TAC `M2:num`) THEN
  UNDISCH_TAC `nf_psquare k P (u:A)` THEN REWRITE_TAC[nf_psquare] THEN
  DISCH_THEN(MP_TAC o SPEC `M2:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul k z w:A` THEN
  ASM_SMT_TAC[RING_MUL; SHS_MUL_ID; NF_PMULT_ADD]);;

let SHS_APPROX_VAL = prove
 (`!k:A ring P u z N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\ z IN ring_carrier k /\
        dedekind_valuation (ring_of_integers k,k) I P u < &N /\
        nf_pmult k P N (ring_sub k u (ring_pow k z 2))
        ==> ~(z = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_pow k z 2) =
            dedekind_valuation (ring_of_integers k,k) I P u`,
  ASM_SMT_TAC[RING_POW_2; RING_MUL_LZERO;
    RING_SUB_RZERO; nf_pmult; RING_POW;
    NUMBER_FIELD_VALUATION_ADD_STRICT; RING_NEG; NUMBER_FIELD_VALUATION_NEG;
    FND_RING_SUB_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Hensel's lemma for squares at odd P: Newton's iteration.                  *)
(* ------------------------------------------------------------------------- *)

let SHS_TWO_UNIT = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2)
        ==> nf_pint k P (ring_of_num k 2) /\
            ~nf_pmult k P 1 (ring_of_num k 2)`,
  ASM_SMT_TAC[NFV_PINT_CLOSED; NF_RESIDUE_CHAR; DIVIDES_LE; PRIME_GE_2]);;

let SHS_HENSEL_STEP = prove
 (`!k:A ring P w s h n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier k /\ s IN ring_carrier k /\ h IN ring_carrier k /\
        nf_pint k P h /\ ~nf_pmult k P 1 h /\
        ring_mul k (ring_mul k (ring_of_num k 2) s) h = ring_1 k /\
        nf_pmult k P 1 (ring_sub k s (ring_1 k)) /\
        nf_pmult k P (n + 1) (ring_sub k (ring_pow k s 2) w)
        ==> ?s'. s' IN ring_carrier k /\
                 nf_pmult k P 1 (ring_sub k s' (ring_1 k)) /\
                 nf_pmult k P (SUC n + 1) (ring_sub k (ring_pow k s' 2) w)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `ring_sub k s (ring_mul k h (ring_sub k (ring_pow k s 2) w)):A` THEN
  SUBGOAL_THEN `(ring_sub k (ring_pow k s 2) w:A) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; SHS_NEWTON_ID; SHS_NEWTON_SUB_ID] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NF_PMULT_SUB THEN ASM_SIMP_TAC[NF_PMULT_UNIT_MUL] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN ASM_SMT_TAC[];
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2 * (n + 1)` THEN
    ASM_SIMP_TAC[NF_PMULT_POW; NF_PMULT_UNIT_MUL] THEN ARITH_TAC]);;

let SHS_HENSEL = prove
 (`!k:A ring P w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        w IN ring_carrier k /\ nf_pmult k P 1 (ring_sub k w (ring_1 k))
        ==> !n. ?s. s IN ring_carrier k /\
                    nf_pmult k P 1 (ring_sub k s (ring_1 k)) /\
                    nf_pmult k P (n + 1) (ring_sub k (ring_pow k s 2) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[RING_1; RING_SUB_REFL; NF_PMULT_ZERO; SHS_BASE_ID;
      NF_PMULT_NEG];
    FIRST_X_ASSUM(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `nf_pint k P (ring_mul k (ring_of_num k 2) s:A) /\
                ~nf_pmult k P 1 (ring_mul k (ring_of_num k 2) s:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NF_PMULT_UNIT_MUL; NFV_PINT_CLOSED; NF_PMULT_ONE_ADD;
      SHS_ONE_ADD_ID; SHS_TWO_UNIT];
    ALL_TAC] THEN
  ASM_SMT_TAC[NF_PINT_UNIT; SHS_HENSEL_STEP; RING_INV; FIELD_MUL_RINV;
    RING_MUL; RING_OF_NUM]);;

let NF_PSQUARE_ODD = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        u IN ring_carrier k /\ ~(u = ring_0 k)
        ==> (nf_psquare k P u <=>
             ?t. t IN ring_carrier k /\ ~(t = ring_0 k) /\
                 nf_pmult k P 1
                   (ring_sub k (ring_mul k u (ring_pow k t 2)) (ring_1 k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  EQ_TAC THENL
   [REWRITE_TAC[nf_psquare] THEN
    DISCH_THEN(MP_TAC o SPEC
     `num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (u:A)))
      + 1`) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `z:A`;
       `num_of_int(abs(dedekind_valuation (ring_of_integers k,k) I P (u:A))) +
        1`]
      SHS_APPROX_VAL) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_ADD; INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; STRIP_TAC] THEN
    EXISTS_TAC `ring_inv k z:A` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `z:A`; `ring_inv k z:A`]
      SHS_INV_SQ_ID) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SHS_PMULT_DIV_SQ THEN
    ASM_SMT_TAC[RING_SUB; RING_POW];
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ring_mul k u (ring_pow k t 2):A`] SHS_HENSEL) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN DISCH_THEN(LABEL_TAC "h") THEN
    REWRITE_TAC[nf_psquare] THEN X_GEN_TAC `N:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ring_neg k (ring_pow k (ring_inv k t) 2):A`; `N:num`]
      SHS_PMULT_SCALE) THEN
    ASM_SIMP_TAC[RING_NEG; RING_POW; RING_INV] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` (LABEL_TAC "m")) THEN
    REMOVE_THEN "h" (X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC o SPEC `M:num`) THEN
    EXISTS_TAC `ring_mul k s (ring_inv k t):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `s:A`; `t:A`; `ring_inv k t:A`]
      SHS_LIFT_ID) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "m" MATCH_MP_TAC THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Squares of P-units via the residue field O/P.                             *)
(* ------------------------------------------------------------------------- *)

let SHS_FIELD_SQ_NZ = prove
 (`!f:A ring s a.
        field f /\ s IN ring_carrier f /\ ring_pow f s 2 = a /\
        ~(a = ring_0 f)
        ==> ~(s = ring_0 f)`,
  ASM_SMT_TAC[RING_POW_2; RING_MUL_LZERO]);;

let NF_PSQUARE_RESIDUE = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u
        ==> (nf_psquare k P u <=>
             ?s. s IN ring_carrier(nf_residue_field k P) /\
                 ring_pow (nf_residue_field k P) s 2 = nf_residue k P u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EQ_TAC THENL
   [REWRITE_TAC[nf_psquare] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nf_pint k P (ring_sub k u (ring_pow k z 2):A)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM NF_PMULT_0; NF_PMULT_MONO; LE_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `nf_pint k P (z:A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[NFF_PINT_SQUARE; NTA_RING_SUB_SUB; RING_POW];
      ALL_TAC] THEN
    EXISTS_TAC `nf_residue k P (z:A)` THEN
    ASM_SMT_TAC[NF_RESIDUE; NF_RESIDUE_POW; NF_RESIDUE_EQ];
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(s = ring_0(nf_residue_field k (P:A->bool)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SHS_FIELD_SQ_NZ; NF_RESIDUE_EQ_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NF_PSQUARE_ODD] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `s:A->bool`]
      NF_RESIDUE_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nf_pint k P (x:A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~nf_pmult k P 1 (x:A)` ASSUME_TAC THENL
     [MP_TAC(SPEC_ALL NF_RESIDUE_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `nf_pmult k P 1 (ring_sub k u (ring_pow k x 2):A)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[NF_RESIDUE_EQ; NF_RESIDUE_POW];
      ALL_TAC] THEN
    EXISTS_TAC `ring_inv k x:A` THEN
    ASM_SIMP_TAC[FIELD_INV_EQ_0; NF_PINT_UNIT] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `x:A`; `ring_inv k x:A`]
      SHS_INV_SQ_ID) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; NF_PINT_UNIT]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `0`;
                   `ring_sub k u (ring_pow k x 2):A`;
                   `ring_pow k (ring_inv k x) 2:A`] NF_PMULT_MUL) THEN
    ASM_SIMP_TAC[ADD_CLAUSES; NF_PMULT_0; NF_PINT_UNIT]]);;

(* ------------------------------------------------------------------------- *)
(* Solvability of the 2-coverings.                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Rescaling to primitive P-integral solutions.                              *)
(* ------------------------------------------------------------------------- *)

let SLS_FINITE_MIN = prove
 (`!(v:A->int) s.
        FINITE s /\ ~(s = {}) ==> ?m. m IN s /\ !x. x IN s ==> v m <= v x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (\x:A. real_of_int(v x)) s` INF_FINITE_LEMMA) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE;
               EXISTS_IN_IMAGE; int_le]);;

let SLS_PMULT_SCALE = prove
 (`!k:A ring P N C u x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P u <= &C /\
        nf_pmult k P (N + 2 * C) x
        ==> nf_pmult k P N (ring_mul k (ring_pow k (ring_inv k u) 2) x)`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; nf_pmult; RING_POW; RING_INV;
    FIELD_POW_EQ_0; FIELD_MUL_EQ_0; RING_MUL; NUMBER_FIELD_VALUATION_MUL;
      NUMBER_FIELD_VALUATION_POW;
    NUMBER_FIELD_VALUATION_INV]);;

let SLS_PINT_DIV = prove
 (`!k:A ring P m z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        m IN ring_carrier k /\ ~(m = ring_0 k) /\ z IN ring_carrier k /\
        (~(z = ring_0 k)
         ==> dedekind_valuation (ring_of_integers k,k) I P m <=
             dedekind_valuation (ring_of_integers k,k) I P z)
        ==> nf_pint k P (ring_mul k (ring_inv k m) z)`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; RING_INV; nf_pint;
    RING_MUL; FIELD_MUL_EQ_0;
    NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_INV]);;

let SLS_FORMS_SCALE = prove
 (`!k:A ring c d1 d2 e1 e2 e3 z1 z2 z3 w.
        c IN ring_carrier k /\ d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        z1 IN ring_carrier k /\ z2 IN ring_carrier k /\
        z3 IN ring_carrier k /\ w IN ring_carrier k
        ==> ring_sub k
              (ring_sub k (ring_mul k d1 (ring_pow k (ring_mul k c z1) 2))
                          (ring_mul k d2 (ring_pow k (ring_mul k c z2) 2)))
              (ring_mul k (ring_sub k e2 e1)
                          (ring_pow k (ring_mul k c w) 2)) =
            ring_mul k (ring_pow k c 2)
             (ring_sub k
               (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                           (ring_mul k d2 (ring_pow k z2 2)))
               (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2))) /\
            ring_sub k
              (ring_sub k (ring_mul k d1 (ring_pow k (ring_mul k c z1) 2))
                          (ring_mul k (ring_mul k d1 d2)
                                      (ring_pow k (ring_mul k c z3) 2)))
              (ring_mul k (ring_sub k e3 e1)
                          (ring_pow k (ring_mul k c w) 2)) =
            ring_mul k (ring_pow k c 2)
             (ring_sub k
               (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                           (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
               (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* Solutions modulo every power of P with a bounded minimal valuation of    *)
(* the coordinates, after dividing by a coordinate of least valuation.      *)

let SLS_LOCSOLV_WEAK = prove
 (`!k:A ring P e1 e2 e3 d1 d2 C.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        (!N. ?z1 z2 z3 w u.
               z1 IN ring_carrier k /\ z2 IN ring_carrier k /\
               z3 IN ring_carrier k /\ w IN ring_carrier k /\
               (u = z1 \/ u = z2 \/ u = z3 \/ u = w) /\ ~(u = ring_0 k) /\
               dedekind_valuation (ring_of_integers k,k) I P u <= &C /\
               nf_pmult k P (N + 2 * C)
                 (ring_sub k
                   (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                               (ring_mul k d2 (ring_pow k z2 2)))
                   (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2))) /\
               nf_pmult k P (N + 2 * C)
                 (ring_sub k
                   (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                               (ring_mul k (ring_mul k d1 d2)
                                           (ring_pow k z3 2)))
                   (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2))))
        ==> nf_full2_locsolv k P (e1,e2,e3) (d1,d2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[nf_full2_locsolv] THEN X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`dedekind_valuation (ring_of_integers k,k) I P:A->int`;
                 `{z | z IN {z1,z2,z3,w} /\ ~(z = ring_0 (k:A ring))}`]
    SLS_FINITE_MIN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_INSERT; FINITE_EMPTY];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IN_INSERT;
                  NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY; IMP_CONJ] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:A` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k (ring_inv k m) z1:A`; `ring_mul k (ring_inv k m) z2:A`;
    `ring_mul k (ring_inv k m) z3:A`; `ring_mul k (ring_inv k m) w:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_inv k m:A`; `d1:A`; `d2:A`; `e1:A`;
                 `e2:A`; `e3:A`; `z1:A`; `z2:A`; `z3:A`; `w:A`]
    SLS_FORMS_SCALE) THEN
  ASM_SMT_TAC[RING_INV; SLS_PINT_DIV; FIELD_MUL_LINV; nf_pmult; RING_1;
    FIELD_NONTRIVIAL; NUMBER_FIELD_VALUATION_1; SLS_PMULT_SCALE]);;

(* ------------------------------------------------------------------------- *)
(* Changing (d1,d2) by squares.                                              *)
(* ------------------------------------------------------------------------- *)

let SLS_FORMS_SQUARES = prove
 (`!k:A ring a b ia ib d1 d2 e1 e2 e3 z1 z2 z3 w.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ia IN ring_carrier k /\ ib IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        z1 IN ring_carrier k /\ z2 IN ring_carrier k /\
        z3 IN ring_carrier k /\ w IN ring_carrier k /\
        ring_mul k a ia = ring_1 k /\ ring_mul k b ib = ring_1 k
        ==> ring_sub k
              (ring_sub k (ring_mul k (ring_mul k d1 (ring_pow k a 2))
                                      (ring_pow k (ring_mul k ia z1) 2))
                          (ring_mul k (ring_mul k d2 (ring_pow k b 2))
                                      (ring_pow k (ring_mul k ib z2) 2)))
              (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2)) =
            ring_sub k
              (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                          (ring_mul k d2 (ring_pow k z2 2)))
              (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2)) /\
            ring_sub k
              (ring_sub k (ring_mul k (ring_mul k d1 (ring_pow k a 2))
                                      (ring_pow k (ring_mul k ia z1) 2))
                          (ring_mul k (ring_mul k (ring_mul k d1
                                                    (ring_pow k a 2))
                                                   (ring_mul k d2
                                                    (ring_pow k b 2)))
                             (ring_pow k (ring_mul k (ring_mul k ia ib) z3)
                                         2)))
              (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)) =
            ring_sub k
              (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                          (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
              (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SLS_UNIT_SCALE = prove
 (`!k:A ring P c z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        nf_pint k P z /\ ~nf_pmult k P 1 z
        ==> ~(ring_mul k c z = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_mul k c z) =
            dedekind_valuation (ring_of_integers k,k) I P c`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; NF_PINT_UNIT; nf_pint; FIELD_MUL_EQ_0;
    NUMBER_FIELD_VALUATION_MUL]);;

let SLS_LOCSOLV_SQUARES_IMP = prove
 (`!k:A ring P e1 e2 e3 d1 d2 a b.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
        nf_full2_locsolv k P (e1,e2,e3) (d1,d2)
        ==> nf_full2_locsolv k P (e1,e2,e3)
              (ring_mul k d1 (ring_pow k a 2),
               ring_mul k d2 (ring_pow k b 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `?C. abs(dedekind_valuation (ring_of_integers k,k) I P (a:A)) +
        abs(dedekind_valuation (ring_of_integers k,k) I P (b:A)) = &C`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SLS_LOCSOLV_WEAK THEN EXISTS_TAC `C:num` THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + 2 * C` o
    REWRITE_RULE[nf_full2_locsolv]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(z1:A) IN ring_carrier k /\ (z2:A) IN ring_carrier k /\
    (z3:A) IN ring_carrier k /\ (w:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k (ring_inv k a) z1:A`; `ring_mul k (ring_inv k b) z2:A`;
    `ring_mul k (ring_mul k (ring_inv k a) (ring_inv k b)) z3:A`;
    `w:A`] THEN
  ASM_SIMP_TAC[SLS_FORMS_SQUARES; FIELD_MUL_RINV; RING_INV; RING_MUL] THEN
  UNDISCH_TAC
   `abs(dedekind_valuation (ring_of_integers k,k) I P (a:A)) +
    abs(dedekind_valuation (ring_of_integers k,k) I P (b:A)) = &C` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC
   `~(nf_pmult k P 1 z1 /\ nf_pmult k P 1 z2 /\ nf_pmult k P 1 z3 /\
      nf_pmult k P 1 (w:A))` THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THENL
   [EXISTS_TAC `ring_mul k (ring_inv k a) z1:A` THEN
    ASM_SMT_TAC[SLS_UNIT_SCALE; NUMBER_FIELD_VALUATION_INV; RING_INV;
      FIELD_INV_EQ_0];
    EXISTS_TAC `ring_mul k (ring_inv k b) z2:A` THEN
    ASM_SMT_TAC[SLS_UNIT_SCALE; NUMBER_FIELD_VALUATION_INV; RING_INV;
      FIELD_INV_EQ_0];
    EXISTS_TAC
     `ring_mul k (ring_mul k (ring_inv k a) (ring_inv k b)) z3:A` THEN
    ASM_SMT_TAC[SLS_UNIT_SCALE; RING_MUL; FIELD_MUL_EQ_0;
      NUMBER_FIELD_VALUATION_INV; NUMBER_FIELD_VALUATION_MUL; RING_INV;
        FIELD_INV_EQ_0];
    EXISTS_TAC `w:A` THEN
    ASM_SMT_TAC[NF_PINT_UNIT]]);;

let SLS_SQUARE_CANCEL = prove
 (`!k:A ring a ia d.
        a IN ring_carrier k /\ ia IN ring_carrier k /\ d IN ring_carrier k /\
        ring_mul k a ia = ring_1 k
        ==> ring_mul k (ring_mul k d (ring_pow k a 2)) (ring_pow k ia 2) = d`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NF_FULL2_LOCSOLV_SQUARES = prove
 (`!k:A ring P e1 e2 e3 d1 d2 a b.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k)
        ==> (nf_full2_locsolv k P (e1,e2,e3)
               (ring_mul k d1 (ring_pow k a 2),
                ring_mul k d2 (ring_pow k b 2)) <=>
             nf_full2_locsolv k P (e1,e2,e3) (d1,d2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `e1:A`; `e2:A`; `e3:A`;
                   `ring_mul k d1 (ring_pow k a 2):A`;
                   `ring_mul k d2 (ring_pow k b 2):A`;
                   `ring_inv k a:A`; `ring_inv k b:A`]
      SLS_LOCSOLV_SQUARES_IMP) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; FIELD_INV_EQ_0;
                 SLS_SQUARE_CANCEL; FIELD_MUL_RINV];
    MATCH_MP_TAC SLS_LOCSOLV_SQUARES_IMP THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The image of E(k) is locally solvable everywhere.                         *)
(* ------------------------------------------------------------------------- *)

let SLS_LOCSOLV_EXACT = prove
 (`!k:A ring P e1 e2 e3 d1 d2 z1 z2 z3 w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        z1 IN ring_carrier k /\ z2 IN ring_carrier k /\
        z3 IN ring_carrier k /\ w IN ring_carrier k /\
        (ring_1 k = z1 \/ ring_1 k = z2 \/ ring_1 k = z3 \/ ring_1 k = w) /\
        ring_sub k
          (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                      (ring_mul k d2 (ring_pow k z2 2)))
          (ring_mul k (ring_sub k e2 e1) (ring_pow k w 2)) = ring_0 k /\
        ring_sub k
          (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                      (ring_mul k (ring_mul k d1 d2) (ring_pow k z3 2)))
          (ring_mul k (ring_sub k e3 e1) (ring_pow k w 2)) = ring_0 k
        ==> nf_full2_locsolv k P (e1,e2,e3) (d1,d2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC SLS_LOCSOLV_WEAK THEN ASM_SMT_TAC[FIELD_NONTRIVIAL;
    NUMBER_FIELD_VALUATION_1; NF_PMULT_ZERO]);;

let NF_EC_FULL2_DESCENT_LOCSOLV = prove
 (`!k:A ring P e1 e2 e3 p.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ec_curve(ec_full2 k (e1,e2,e3)) p
        ==> nf_full2_locsolv k P (e1,e2,e3)
              (ec_full2_descent k (e1,e2,e3) p)`,
  let inv_tac d =
    SUBGOAL_THEN (mk_neg(mk_eq(d,`ring_0 (k:A ring)`))) ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; d] FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`k:A ring`; d] RING_INV) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_0; RING_1] THEN
    SPEC_TAC(mk_comb(`ring_inv (k:A ring)`,d),`i:A`) THEN
    REPEAT STRIP_TAC THEN RING_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  UNDISCH_TAC `ec_curve(ec_full2 k (e1,e2,e3)) (p:(A#A)option)` THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_full2_descent] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC SLS_LOCSOLV_EXACT THEN
    MAP_EVERY EXISTS_TAC
     [`ring_1 k:A`; `ring_1 k:A`; `ring_1 k:A`; `ring_0 k:A`] THEN
    ASM_SIMP_TAC[RING_1; RING_0] THEN CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_SIMP_TAC[EC_FULL2_CURVE] THEN STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN MATCH_MP_TAC SLS_LOCSOLV_EXACT THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_0 k:A`; `ring_1 k:A`; `ring_inv k (ring_sub k e1 e2):A`;
      `ring_1 k:A`] THEN
    inv_tac `ring_sub k e1 e2:A`;
    MAP_EVERY EXISTS_TAC
     [`ring_1 k:A`; `ring_0 k:A`; `ring_inv k (ring_sub k e2 e1):A`;
      `ring_1 k:A`] THEN
    inv_tac `ring_sub k e2 e1:A`;
    MAP_EVERY EXISTS_TAC
     [`ring_1 k:A`; `ring_1 k:A`;
      `ring_mul k y (ring_inv k (ring_mul k (ring_sub k x e1)
                                            (ring_sub k x e2))):A`;
      `ring_1 k:A`] THEN
    inv_tac `ring_mul k (ring_sub k x e1) (ring_sub k x e2):A`]);;

(* ------------------------------------------------------------------------- *)
(* Local solutions of conics from squares at P.                              *)
(* ------------------------------------------------------------------------- *)

let SCO_PSQUARE_APPROX = prove
 (`!k:A ring P u N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P u /\ nf_psquare k P u
        ==> ?z. nf_pint k P z /\
                nf_pmult k P N (ring_sub k (ring_pow k z 2) u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_psquare] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
  EXISTS_TAC `z:A` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[NFF_PINT_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P N (ring_sub k (ring_pow k z 2) u:A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NFR_PMULT_SUB_SYM; RING_POW];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC NFF_PINT_SQUARE THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow k z 2 = ring_sub k u (ring_sub k u (ring_pow k z 2)):A`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(u:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(z:A) IN ring_carrier k` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[NFV_PINT_CLOSED; NF_PMULT_0; NF_PMULT_MONO; LE_0]);;

(* Solutions (w,y,z) from w^2 close to a square u at P.                      *)
let SCO_LOCSOLV_FROM_SQUARE = prove
 (`!k:A ring P a b c u y z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        nf_pint k P u /\ nf_psquare k P u /\
        nf_pint k P y /\ nf_pint k P z /\
        ~(nf_pmult k P 1 y /\ nf_pmult k P 1 z) /\
        ring_mul k a u =
        ring_sub k (ring_mul k c (ring_pow k z 2))
                   (ring_mul k b (ring_pow k y 2))
        ==> nf_conic_locsolv k P (a,b,c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_conic_locsolv] THEN
  X_GEN_TAC `N:num` THEN
  MP_TAC(SPEC_ALL SCO_PSQUARE_APPROX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`w:A`; `y:A`; `z:A`] THEN ASM_REWRITE_TAC[] THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_mul k a (ring_pow k w 2))
                           (ring_mul k b (ring_pow k y 2)))
               (ring_mul k c (ring_pow k z 2)) =
    ring_mul k a (ring_sub k (ring_pow k w 2) u):A`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_mul k a u =
      ring_sub k (ring_mul k c (ring_pow k z 2))
                 (ring_mul k b (ring_pow k y 2)):A` THEN
    DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `N:num`; `a:A`;
                 `ring_sub k (ring_pow k w 2) u:A`] NF_PMULT_MUL) THEN
  ASM_SIMP_TAC[NF_PMULT_0; ADD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* A coefficient of valuation 1: NF_CONIC_LOCSOLV_ONE.                       *)
(* ------------------------------------------------------------------------- *)

let SCO_RATIO_ID = prove
 (`!r:A ring a b x y i j.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        i IN ring_carrier r /\ j IN ring_carrier r /\
        ring_mul r a i = ring_1 r /\ ring_mul r y j = ring_1 r /\
        ring_add r (ring_mul r a (ring_pow r x 2))
                   (ring_mul r b (ring_pow r y 2)) = ring_0 r
        ==> ring_pow r (ring_mul r x j) 2 = ring_neg r (ring_mul r b i)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SCO_FIELD_RATIO = prove
 (`!f:A ring a b x y.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(x = ring_0 f /\ y = ring_0 f) /\
        ring_add f (ring_mul f a (ring_pow f x 2))
                   (ring_mul f b (ring_pow f y 2)) = ring_0 f
        ==> ?s. s IN ring_carrier f /\
                ring_pow f s 2 = ring_neg f (ring_mul f b (ring_inv f a))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_mul f x (ring_inv f y):A` THEN
  ASM_SMT_TAC[RING_MUL; RING_INV; SCO_RATIO_ID; FIELD_MUL_RINV;
    FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD_RZERO; RING_POW;
    INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0]);;

let SCO_UNIT_MUL = prove
 (`!k:A ring P u v.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\
        nf_pint k P v /\ ~nf_pmult k P 1 v
        ==> nf_pint k P (ring_mul k u v) /\ ~nf_pmult k P 1 (ring_mul k u v)`,
  ASM_SMT_TAC[NFV_PINT_CLOSED; NF_PMULT_UNIT_MUL]);;

let SCO_UNIT_NEG = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u
        ==> nf_pint k P (ring_neg k u) /\ ~nf_pmult k P 1 (ring_neg k u)`,
  ASM_SMT_TAC[NFV_PINT_CLOSED; NF_PMULT_NEG; RING_NEG_NEG]);;

let NF_CONIC_LOCSOLV_ONE = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\
        nf_pint k P b /\ ~nf_pmult k P 1 b /\
        nf_pmult k P 1 c /\ ~nf_pmult k P 2 c
        ==> (nf_conic_locsolv k P (a,b,c) <=>
             nf_psquare k P (ring_neg k (ring_div k b a)))`,
  REPEAT STRIP_TAC THEN NFR_CARRIER_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `nf_pint k P (c:A)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b:A`; `ring_inv k a:A`]
    SCO_UNIT_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_mul k b (ring_inv k a):A`]
    SCO_UNIT_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_div] THEN EQ_TAC THENL
   [REWRITE_TAC[nf_conic_locsolv] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
      (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)) o SPEC `2`) THEN
    NFR_CARRIER_TAC THEN
    SUBGOAL_THEN `~(nf_pmult k P 1 (x:A) /\ nf_pmult k P 1 (y:A))`
    ASSUME_TAC THENL
     [STRIP_TAC THEN
      UNDISCH_TAC `~(nf_pmult k P 1 (x:A) /\ nf_pmult k P 1 (y:A) /\
                     nf_pmult k P 1 (z:A))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NTA_PMULT_POW_REV THEN MAP_EVERY EXISTS_TAC [`2`; `1`] THEN
      ASM_REWRITE_TAC[ARITH] THEN
      MATCH_MP_TAC NTC_PMULT_UNIT_CANCEL THEN EXISTS_TAC `c:A` THEN
      ASM_SIMP_TAC[RING_POW; ARITH] THEN
      SUBGOAL_THEN
       `ring_mul k c (ring_pow k z 2) =
        ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                               (ring_mul k b (ring_pow k y 2)))
          (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                  (ring_mul k b (ring_pow k y 2)))
                      (ring_mul k c (ring_pow k z 2))):A`
      SUBST1_TAC THENL
       [W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_SIMP_TAC[];
        NFR_PMULT_TAC `1`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NF_PSQUARE_RESIDUE] THEN
    MP_TAC(SPEC_ALL NF_RESIDUE_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NF_RESIDUE_NEG; NF_RESIDUE_MUL; NF_RESIDUE_INV] THEN
    MATCH_MP_TAC SCO_FIELD_RATIO THEN
    MAP_EVERY EXISTS_TAC [`nf_residue k P x:A->bool`;
                          `nf_residue k P y:A->bool`] THEN
    ASM_SIMP_TAC[NF_RESIDUE; NF_RESIDUE_EQ_0] THEN
    SUBGOAL_THEN
     `nf_residue k P
        (ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                (ring_mul k b (ring_pow k y 2)))
                    (ring_mul k c (ring_pow k z 2)):A) =
      ring_0(nf_residue_field k P)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
        `ring_sub k (ring_add k (ring_mul k a (ring_pow k x 2))
                                (ring_mul k b (ring_pow k y 2)))
                    (ring_mul k c (ring_pow k z 2)):A`] NF_RESIDUE_EQ_0) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN NFR_PINT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN NFR_RESIDUE_TAC[] THEN
    ASM_SMT_TAC[NF_RESIDUE_EQ_0; RING_MUL_LZERO; RING_POW; NF_RESIDUE;
      RING_SUB_RZERO; RING_ADD; RING_MUL];
    DISCH_TAC THEN MATCH_MP_TAC SCO_LOCSOLV_FROM_SQUARE THEN
    MAP_EVERY EXISTS_TAC [`ring_neg k (ring_mul k b (ring_inv k a)):A`;
                          `ring_1 k:A`; `ring_0 k:A`] THEN
    ASM_SIMP_TAC[NFF_PMULT_NOT_ONE; NFV_PINT_CLOSED] THEN
    SUBGOAL_THEN `(ring_inv k a:A) IN ring_carrier k /\
                  ring_mul k a (ring_inv k a) = ring_1 k`
    MP_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV; NFV_PINT_CLOSED]; ALL_TAC] THEN
    W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* From the 2-coverings to the conics: NF_FULL2_LOCSOLV_CONIC.               *)
(* ------------------------------------------------------------------------- *)

let SCO_UNIT_SQUARE_LEVEL = prove
 (`!k:A ring P u z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\ z IN ring_carrier k /\
        nf_pmult k P 1 (ring_mul k u (ring_pow k z 2))
        ==> nf_pmult k P 1 z`,
  ASM_SMT_TAC[NTA_PMULT_POW_REV; NF_PMULT_UNIT_MUL; RING_POW]);;

(* One conic from the pair of quadrics: if d1 z1^2 - d z^2 - e w^2 vanishes  *)
(* to order N and a second quadric with a unit coefficient d' to order 1 at  *)
(* a primitive point (z1,z,z',w), then (z1,z,w) is primitive and solves the  *)
(* conic d1 x^2 + (-d) y^2 = e z^2 to order N.                               *)

let SCO_FULL2_CONIC_STEP = prove
 (`!k:A ring P N d1 d d' e e' z1 z z' w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P d1 /\ nf_pint k P d /\ nf_pint k P e /\ nf_pint k P e' /\
        nf_pint k P d' /\ ~nf_pmult k P 1 d' /\
        nf_pint k P z1 /\ nf_pint k P z /\ nf_pint k P z' /\ nf_pint k P w /\
        ~(nf_pmult k P 1 z1 /\ nf_pmult k P 1 z /\ nf_pmult k P 1 z' /\
          nf_pmult k P 1 w) /\
        nf_pmult k P N
         (ring_sub k
           (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                       (ring_mul k d (ring_pow k z 2)))
           (ring_mul k e (ring_pow k w 2))) /\
        nf_pmult k P 1
         (ring_sub k
           (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                       (ring_mul k d' (ring_pow k z' 2)))
           (ring_mul k e' (ring_pow k w 2)))
        ==> ~(nf_pmult k P 1 z1 /\ nf_pmult k P 1 z /\ nf_pmult k P 1 w) /\
            nf_pmult k P N
             (ring_sub k
               (ring_add k (ring_mul k d1 (ring_pow k z1 2))
                           (ring_mul k (ring_neg k d) (ring_pow k z 2)))
               (ring_mul k e (ring_pow k w 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_RULE
   `ring_add k x (ring_mul k (ring_neg k d) y) =
    ring_sub k x (ring_mul k d y:A)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `nf_pmult k P 1 (z':A)` (fun th -> ASM_SMT_TAC[th]) THEN
  MATCH_MP_TAC SCO_UNIT_SQUARE_LEVEL THEN
  EXISTS_TAC `d':A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul k d' (ring_pow k z' 2) =
    ring_sub k (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                           (ring_mul k e' (ring_pow k w 2)))
      (ring_sub k
        (ring_sub k (ring_mul k d1 (ring_pow k z1 2))
                    (ring_mul k d' (ring_pow k z' 2)))
        (ring_mul k e' (ring_pow k w 2))):A`
  SUBST1_TAC THENL
   [W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_SIMP_TAC[];
    NFF_PMULT_ASM_TAC `1`]);;

let NF_FULL2_LOCSOLV_CONIC = prove
 (`!k:A ring P e1 e2 e3 d1 d2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        nf_pint k P (ring_sub k e2 e1) /\ nf_pint k P (ring_sub k e3 e1) /\
        nf_pint k P d1 /\ ~nf_pmult k P 1 d1 /\
        nf_pint k P d2 /\ ~nf_pmult k P 1 d2 /\
        nf_full2_locsolv k P (e1,e2,e3) (d1,d2)
        ==> nf_conic_locsolv k P (d1,ring_neg k d2,ring_sub k e2 e1) /\
            nf_conic_locsolv k P
              (d1,ring_neg k (ring_mul k d1 d2),ring_sub k e3 e1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_full2_locsolv; nf_conic_locsolv] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d1:A`; `d2:A`] SCO_UNIT_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(N:num) + 1`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`z1:A`; `z2:A`; `w:A`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SCO_FULL2_CONIC_STEP THEN MAP_EVERY EXISTS_TAC
     [`ring_mul k d1 d2:A`; `ring_sub k e3 e1:A`; `z3:A`];
    MAP_EVERY EXISTS_TAC [`z1:A`; `z3:A`; `w:A`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SCO_FULL2_CONIC_STEP THEN MAP_EVERY EXISTS_TAC
     [`d2:A`; `ring_sub k e2 e1:A`; `z2:A`]] THEN
  ASM_SIMP_TAC[NF_PMULT_MONO; ARITH_RULE `1 <= N + 1 /\ N <= N + 1`] THEN
  ASM_MESON_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfselmer_iface;;
type_invention_error := ellport_nfselmer_tie;;
