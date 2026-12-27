(* ========================================================================= *)
(* The canonical height on E(k) for every Weierstrass curve with Delta <> 0  *)
(* over a number field k.                                                    *)
(*                                                                           *)
(* The naive height h(P) = h(x(P)) of nfmw.ml satisfies the doubling and     *)
(* parallelogram bounds on every model, not only on integral ones: every     *)
(* model is isomorphic to one with coefficients in O_k                       *)
(* (NF_EC_INTEGRAL_MODEL), and a change of variables moves h by a bounded    *)
(* amount (NF_ECHEIGHT_COV, from the heights of linear changes of the        *)
(* projective line). The Tate normalization of canheight.ml then gives the   *)
(* canonical height nf_eccanheight: it is quadratic (NF_ECCANHEIGHT_GROUP,   *)
(* NF_ECCANHEIGHT_POW), differs from h by a bounded amount                   *)
(* (NF_ECCANHEIGHT_NAIVE) and vanishes exactly at the torsion points         *)
(* (NF_ECCANHEIGHT_EQ_0).                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 37 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfmw.ml";;
needs "Elliptic/posdef.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfcanheight_iface = !the_interface;;
let ellport_nfcanheight_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The canonical height: the Tate normalization of the naive height          *)
(* h(P) = h(x(P)) of nfmw.ml.                                                *)

let nf_eccanheight = define
 `nf_eccanheight (k:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) P =
        tate_height (ec_group(k,a1,a2,a3,a4,a6)) (nf_echeight k) P`;;

(* ------------------------------------------------------------------------- *)
(* The naive height on an arbitrary model: common denominators, linear       *)
(* changes of the projective line, and the doubling and parallelogram        *)
(* bounds for every model with Delta <> 0 (NF_ECHEIGHT_BOUNDS).              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Binary forms of degree 0 and 1; linear changes of the projective line.    *)
(* ------------------------------------------------------------------------- *)

let NFNT_BINFORM_CONST = prove
 (`!r a x z:A.
        a IN ring_carrier r ==> ring_binform r 0 (\i. a) (x,z) = a`,
  SIMP_TAC[ring_binform; NUMSEG_SING; RING_SUM_SING; ring_pow; SUB_REFL;
           RING_MUL_RID; RING_1]);;

let NFNT_BINFORM_LINEAR = prove
 (`!r a b x z:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_binform r 1 (\i. if i = 0 then b else a) (x,z) =
            ring_add r (ring_mul r a x) (ring_mul r b z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_binform; ONE;
    RING_SUM_CLAUSES_NUMSEG] THEN
  REWRITE_TAC[GSYM ONE; LE_0; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN
   `ring_mul r b (ring_mul r (ring_pow r x 0) (ring_pow r z 1)) IN
    ring_carrier r /\
    ring_mul r a (ring_mul r (ring_pow r x 1) (ring_pow r z 0)) IN
    ring_carrier (r:A ring)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN RING_CARRIER_TAC; RING_TAC]);;

let NFNT_LINEAR_NOT_BOTH_ZERO = prove
 (`!k a b c d x z:A.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 k) /\
        ~(x = ring_0 k /\ z = ring_0 k)
        ==> ~(ring_add k (ring_mul k a x) (ring_mul k b z) = ring_0 k /\
              ring_add k (ring_mul k c x) (ring_mul k d z) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k (ring_mul k a d) (ring_mul k b c)) x =
    ring_0 k /\
    ring_mul k (ring_sub k (ring_mul k a d) (ring_mul k b c)) z =
    ring_0 (k:A ring)`
  MP_TAC THENL
   [CONJ_TAC THEN RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_MUL]]);;

let NFNT_PHEIGHT_LINEAR_INTEGRAL = prove
 (`!k a b c d:A.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        d IN ring_carrier(ring_of_integers k) /\
        ~(ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 k)
        ==> ?C. !x z. x IN ring_carrier k /\ z IN ring_carrier k /\
                      ~(x = ring_0 k /\ z = ring_0 k)
                      ==> abs(nf_pheight k
                               (ring_add k (ring_mul k a x) (ring_mul k b z),
                                ring_add k (ring_mul k c x) (ring_mul k d z)) -
                              nf_pheight k (x,z)) <= C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASSUME_TAC(ISPEC `k:A ring` (CONJUNCT1 RING_OF_INTEGERS_SUBRING)) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `1`; `\i. if i = 0 then b else a:A`;
                 `\i. if i = 0 then d else c:A`] NF_BINFORM_UPPER) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `C1:real`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `1`; `0`; `\i. if i = 0 then b else a:A`;
                 `\i. if i = 0 then d else c:A`;
                 `\i:num. ring_neg k c:A`; `\i:num. a:A`;
                 `\i:num. d:A`; `\i:num. ring_neg k b:A`;
                 `ring_sub k (ring_mul k a d) (ring_mul k b c):A`]
    NF_BINFORM_LOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[IN_SUBRING_NEG];
      ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NFNT_BINFORM_CONST; NFNT_BINFORM_LINEAR; RING_NEG] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THEN RING_TAC];
    DISCH_THEN(X_CHOOSE_TAC `C2:real`)] THEN
  EXISTS_TAC `abs(C1:real) + abs(C2:real)` THEN
  ASM_SMT_TAC[NFNT_BINFORM_LINEAR; NFNT_LINEAR_NOT_BOTH_ZERO]);;

let NFNT_PHEIGHT_LINEAR = prove
 (`!k a b c d:A.
        number_field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        ~(ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_0 k)
        ==> ?C. !x z. x IN ring_carrier k /\ z IN ring_carrier k /\
                      ~(x = ring_0 k /\ z = ring_0 k)
                      ==> abs(nf_pheight k
                               (ring_add k (ring_mul k a x) (ring_mul k b z),
                                ring_add k (ring_mul k c x) (ring_mul k d z)) -
                              nf_pheight k (x,z)) <= C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `{a:A,b,c,d}`; `\z:A. z`]
    RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k e a:A`; `ring_mul k e b:A`;
                 `ring_mul k e c:A`; `ring_mul k e d:A`]
    NFNT_PHEIGHT_LINEAR_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k (ring_mul k e a) (ring_mul k e d))
                 (ring_mul k (ring_mul k e b) (ring_mul k e c)) =
      ring_mul k (ring_pow k e 2)
                 (ring_sub k (ring_mul k a d) (ring_mul k b (c:A)))`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `z:A`]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!h h' h0 C:real. h = h' ==> abs(h - h0) <= C ==> abs(h' - h0) <= C`) THEN
  TRANS_TAC EQ_TRANS
   `nf_pheight k
     (ring_mul k e (ring_add k (ring_mul k a x) (ring_mul k b z)),
      ring_mul k e (ring_add k (ring_mul k c x) (ring_mul k d (z:A))))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN RING_TAC;
    MATCH_MP_TAC NF_PHEIGHT_SCALE THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; NFNT_LINEAR_NOT_BOTH_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The four results.                                                         *)
(* ------------------------------------------------------------------------- *)

let NF_EC_INTEGRAL_MODEL = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ?u b1 b2 b3 b4 b6.
                u IN ring_carrier k /\ ~(u = ring_0 k) /\
                b1 IN ring_carrier(ring_of_integers k) /\
                b2 IN ring_carrier(ring_of_integers k) /\
                b3 IN ring_carrier(ring_of_integers k) /\
                b4 IN ring_carrier(ring_of_integers k) /\
                b6 IN ring_carrier(ring_of_integers k) /\
                ec_cov(k,a1,a2,a3,a4,a6) (u,ring_0 k,ring_0 k,ring_0 k) =
                (k,b1,b2,b3,b4,b6)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `{a1:A,a2,a3,a4,a6}`; `\z:A. z`]
    RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv k d:A` THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k d a1:A`;
    `ring_mul (ring_of_integers k) (ring_mul k d a2) d:A`;
    `ring_mul (ring_of_integers k) (ring_mul k d a3)
       (ring_pow (ring_of_integers k) d 2):A`;
    `ring_mul (ring_of_integers k) (ring_mul k d a4)
       (ring_pow (ring_of_integers k) d 3):A`;
    `ring_mul (ring_of_integers k) (ring_mul k d a6)
       (ring_pow (ring_of_integers k) d 5):A`] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  REPEAT(CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[EC_COV_SCALE; RING_INV; FIELD_INV_EQ_0; ring_div;
    RING_OF_INTEGERS; RING_INV_POW; RING_INV_INV; FIELD_UNIT; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let NF_HEIGHT_AFFINE = prove
 (`!k:A ring w r.
        number_field k /\ w IN ring_carrier k /\ ~(w = ring_0 k) /\
        r IN ring_carrier k
        ==> ?c. !x. x IN ring_carrier k
                    ==> abs(nf_height k (ring_div k (ring_sub k x r) w) -
                            nf_height k x) <= c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 k:A`; `ring_neg k r:A`; `ring_0 k:A`;
                 `w:A`] NFNT_PHEIGHT_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_NEG; RING_0; RING_MUL_LID; RING_MUL_RZERO;
                 RING_SUB_RZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_1; RING_MUL_LID;
    RING_MUL_RID; RING_MUL_LZERO; RING_ADD_LZERO; RING_NEG; ring_sub;
    NF_PHEIGHT_DIV; RING_SUB; nf_height]);;

let NF_ECHEIGHT_COV = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k)
        ==> ?c. !P. ec_curve(k,a1,a2,a3,a4,a6) P
                    ==> abs(nf_echeight k (ec_cov_point k (u,r,s,t) P) -
                            nf_echeight k P) <= c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_pow k u 2:A`; `r:A`] NF_HEIGHT_AFFINE) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN EXISTS_TAC `abs(c:real)` THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
              nf_echeight; ec_curve] THEN
  ASM_SMT_TAC[]);;

let NF_ECHEIGHT_BOUNDS = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?c d. (!P. ec_curve(k,a1,a2,a3,a4,a6) P
                       ==> abs(nf_echeight k (ec_add(k,a1,a2,a3,a4,a6) P P) -
                               &4 * nf_echeight k P) <= c) /\
                  (!P Q. ec_curve(k,a1,a2,a3,a4,a6) P /\
                         ec_curve(k,a1,a2,a3,a4,a6) Q
                         ==> nf_echeight k (ec_add(k,a1,a2,a3,a4,a6) P Q) +
                             nf_echeight k (ec_add(k,a1,a2,a3,a4,a6) P
                                             (ec_neg(k,a1,a2,a3,a4,a6) Q)) <=
                             &2 * nf_echeight k P + &2 * nf_echeight k Q + d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL NF_EC_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_COV_FINITELY_GENERATED; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_ECHEIGHT_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (LABEL_TAC "dbl")) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_ECHEIGHT_PARALLELOGRAM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (LABEL_TAC "par")) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
    NF_ECHEIGHT_COV) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` (LABEL_TAC "cov")) THEN
  ABBREV_TAC
   `g = ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k):
        (A#A)option->(A#A)option` THEN
  SUBGOAL_THEN
   `(!P. ec_curve(k,a1,a2,a3,a4,a6) P
         ==> ec_curve(k,b1,b2,b3,b4,b6) ((g:(A#A)option->(A#A)option) P)) /\
    (!P Q. ec_curve(k,a1,a2,a3,a4,a6) P /\ ec_curve(k,a1,a2,a3,a4,a6) Q
           ==> g(ec_add(k,a1,a2,a3,a4,a6) P Q) =
               ec_add(k,b1,b2,b3,b4,b6) (g P) (g Q)) /\
    (!P. ec_curve(k,a1,a2,a3,a4,a6) P
         ==> g(ec_neg(k,a1,a2,a3,a4,a6) P) = ec_neg(k,b1,b2,b3,b4,b6) (g P))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_COV_CURVE; EC_COV_ADD; EC_COV_NEG; RING_0];
    ALL_TAC] THEN
  EXISTS_TAC `c1 + &5 * abs(c0:real)` THEN
  EXISTS_TAC `d1 + &6 * abs(c0:real)` THEN ASM_SMT_TAC[EC_CURVE_ADD;
    EC_CURVE_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The naive height on E(k) has the properties needed for the Tate           *)
(* normalization, on every model with Delta <> 0.                            *)
(* ------------------------------------------------------------------------- *)

let NF_ECHEIGHT_TATE = prove
 (`!k:A ring a1 a2 a3 a4 a6 G.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        G = ec_group(k,a1,a2,a3,a4,a6)
        ==> ?c d. abelian_group G /\
                  (!x. x IN group_carrier G
                       ==> abs(nf_echeight k (group_mul G x x) -
                               &4 * nf_echeight k x) <= c) /\
                  (!x y. x IN group_carrier G /\ y IN group_carrier G
                         ==> nf_echeight k (group_mul G x y) +
                             nf_echeight k (group_mul G x (group_inv G y)) <=
                             &2 * nf_echeight k x + &2 * nf_echeight k y +
                             d) /\
                  (!B. FINITE {x | x IN group_carrier G /\
                                   nf_echeight k x <= B}) /\
                  (!x. x IN group_carrier G ==> &0 <= nf_echeight k x)`,
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; NF_ECHEIGHT_BOUNDS; EC_GROUP;
    EC_POINTS_NONSINGULAR; ABELIAN_EC_GROUP; ec_nonsingular; IN;
    NF_ECHEIGHT_FINITE; NF_ECHEIGHT_POS]);;

(* ------------------------------------------------------------------------- *)
(* The canonical height on E(k): the group-level facts.                      *)
(* ------------------------------------------------------------------------- *)

let NF_ECCANHEIGHT_GROUP = prove
 (`!k:A ring a1 a2 a3 a4 a6 G.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        G = ec_group(k,a1,a2,a3,a4,a6)
        ==> ?c. (!x. x IN group_carrier G
                     ==> abs(tate_height G (nf_echeight k) x -
                             nf_echeight k x) <= c) /\
                (!x. x IN group_carrier G
                     ==> tate_height G (nf_echeight k) (group_mul G x x) =
                         &4 * tate_height G (nf_echeight k) x) /\
                (!x y. x IN group_carrier G /\ y IN group_carrier G
                       ==> tate_height G (nf_echeight k) (group_mul G x y) +
                           tate_height G (nf_echeight k)
                             (group_mul G x (group_inv G y)) =
                           &2 * tate_height G (nf_echeight k) x +
                           &2 * tate_height G (nf_echeight k) y) /\
                tate_height G (nf_echeight k) (group_id G) = &0 /\
                (!x. x IN group_carrier G
                     ==> tate_height G (nf_echeight k) (group_inv G x) =
                         tate_height G (nf_echeight k) x) /\
                (!x n. x IN group_carrier G
                       ==> tate_height G (nf_echeight k) (group_pow G x n) =
                           &n pow 2 * tate_height G (nf_echeight k) x) /\
                (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                         z IN group_carrier G
                         ==> tate_height G (nf_echeight k)
                               (group_mul G (group_mul G x y) z) -
                             tate_height G (nf_echeight k) (group_mul G x y) -
                             tate_height G (nf_echeight k) z =
                             (tate_height G (nf_echeight k) (group_mul G x z) -
                              tate_height G (nf_echeight k) x -
                              tate_height G (nf_echeight k) z) +
                             (tate_height G (nf_echeight k) (group_mul G y z) -
                              tate_height G (nf_echeight k) y -
                              tate_height G (nf_echeight k) z)) /\
                (!x. x IN group_carrier G
                     ==> &0 <= tate_height G (nf_echeight k) x) /\
                (!B. FINITE {x | x IN group_carrier G /\
                                 tate_height G (nf_echeight k) x <= B}) /\
                (!x. x IN group_carrier G
                     ==> (tate_height G (nf_echeight k) x = &0 <=>
                          ?n. ~(n = 0) /\ group_pow G x n = group_id G))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NF_ECHEIGHT_TATE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `c / &3` THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
    [`G:((A#A)option)group`; `nf_echeight (k:A ring)`; `c:real`] th))
   [TATE_HEIGHT_CONVERGES; TATE_HEIGHT_DOUBLE; TATE_HEIGHT_POS;
    TATE_HEIGHT_FINITE] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
    [`G:((A#A)option)group`; `nf_echeight (k:A ring)`; `c:real`; `d:real`]
    th))
   [TATE_HEIGHT_PARALLELOGRAM; TATE_HEIGHT_QUADRATIC; TATE_HEIGHT_EQ_0] THEN
  ASM_SIMP_TAC[]);;

(* Sets up the group-level facts above for (k,a1,...,a6).                    *)

let NF_ECCANHEIGHT_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_group(k:A ring,a1,a2,a3,a4,a6)`]
    NF_ECCANHEIGHT_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_POINTS_NONSINGULAR) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[IN; GSYM nf_eccanheight] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC);;

let NF_ECCANHEIGHT_NAIVE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?c. !P. ec_curve(k,a1,a2,a3,a4,a6) P
                    ==> abs(nf_eccanheight(k,a1,a2,a3,a4,a6) P -
                            nf_echeight k P) <= c`,
  NF_ECCANHEIGHT_TAC THEN EXISTS_TAC `c:real` THEN FIRST_ASSUM ACCEPT_TAC);;

let NF_EC_GROUP = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> abelian_group(ec_group(k,a1,a2,a3,a4,a6)) /\
            group_carrier(ec_group(k,a1,a2,a3,a4,a6)) =
            ec_curve(k,a1,a2,a3,a4,a6) /\
            group_id(ec_group(k,a1,a2,a3,a4,a6)) = NONE /\
            group_inv(ec_group(k,a1,a2,a3,a4,a6)) = ec_neg(k,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(k,a1,a2,a3,a4,a6)) = ec_add(k,a1,a2,a3,a4,a6)`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; ABELIAN_EC_GROUP; EC_GROUP_NONSINGULAR;
    ec_nonsingular; EC_GROUP]);;

let NF_ECCANHEIGHT_NEG = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P. ec_curve(k,a1,a2,a3,a4,a6) P
                ==> nf_eccanheight(k,a1,a2,a3,a4,a6)
                     (ec_neg(k,a1,a2,a3,a4,a6) P) =
                    nf_eccanheight(k,a1,a2,a3,a4,a6) P`,
  NF_ECCANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let NF_ECCANHEIGHT_POW = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P n. ec_curve(k,a1,a2,a3,a4,a6) P
                  ==> nf_eccanheight(k,a1,a2,a3,a4,a6)
                       (group_pow (ec_group(k,a1,a2,a3,a4,a6))
                                  P n) =
                      &n pow 2 *
                      nf_eccanheight(k,a1,a2,a3,a4,a6) P`,
  NF_ECCANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let NF_ECCANHEIGHT_POS = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P. ec_curve(k,a1,a2,a3,a4,a6) P
                ==> &0 <= nf_eccanheight(k,a1,a2,a3,a4,a6) P`,
  NF_ECCANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let NF_ECCANHEIGHT_EQ_0 = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> !P. ec_curve(k,a1,a2,a3,a4,a6) P
                ==> (nf_eccanheight(k,a1,a2,a3,a4,a6) P = &0 <=>
                     ?n. ~(n = 0) /\
                         group_pow (ec_group(k,a1,a2,a3,a4,a6))
                                   P n = NONE)`,
  NF_ECCANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfcanheight_iface;;
type_invention_error := ellport_nfcanheight_tie;;
