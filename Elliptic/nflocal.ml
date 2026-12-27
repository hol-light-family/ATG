(* ========================================================================= *)
(* Local conditions in finite precision at every prime of a number field,    *)
(* including those over 2.                                                   *)
(*                                                                           *)
(* Hensel's lemma at every nonzero prime P (NF_HENSEL): a root of a          *)
(* P-integral polynomial f modulo P^(2m+1) with v(f') <= m lifts to roots    *)
(* modulo every power of P. Hence the elements that are 1 modulo             *)
(* P^(2 v_P(2) + 1) are squares at P (NF_PSQUARE_ONE).                       *)
(*                                                                           *)
(* Over Q: the valuations at the primes pZ (SEX_RAT_VAL_NUM,                 *)
(* SEX_RAT_VAL_RAT) and the levels at them, that is divisibility by powers   *)
(* of p (SEX_PMULT_NUM, SEX_PMULT_INT).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 85 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfselmer.ml";;
needs "Elliptic/shlapentokh.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nflocal_iface = !the_interface;;
let ellport_nflocal_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A polynomial with coefficients c 0, ..., c n, and its formal derivative, *)
(* evaluated at x.                                                           *)

let nf_polyval = new_definition
 `nf_polyval (k:A ring) n (c:num->A) x =
        ring_sum k (0..n) (\i. ring_mul k (c i) (ring_pow k x i))`;;

let nf_polyder = new_definition
 `nf_polyder (k:A ring) n (c:num->A) x =
        ring_sum k (1..n)
          (\i. ring_mul k (ring_of_num k i)
                 (ring_mul k (c i) (ring_pow k x (i - 1))))`;;

(* ------------------------------------------------------------------------- *)
(* Hensel's lemma at every prime.                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Polynomials given by coefficients: recursion on the degree.               *)
(* ------------------------------------------------------------------------- *)

let SHN_POLYVAL_0 = prove
 (`!k:A ring c x. c 0 IN ring_carrier k ==> nf_polyval k 0 c x = c 0`,
  SIMP_TAC[nf_polyval; RING_SUM_CLAUSES_NUMSEG; ring_pow; RING_MUL_RID]);;

let SHN_POLYVAL_SUC = prove
 (`!k:A ring n c x.
        c (SUC n) IN ring_carrier k /\ x IN ring_carrier k
        ==> nf_polyval k (SUC n) c x =
            ring_add k (nf_polyval k n c x)
                       (ring_mul k (c (SUC n)) (ring_pow k x (SUC n)))`,
  SIMP_TAC[nf_polyval; RING_SUM_CLAUSES_NUMSEG; LE_0; RING_MUL; RING_POW]);;

let SHN_POLYDER_0 = prove
 (`!k:A ring c x. nf_polyder k 0 c x = ring_0 k`,
  REWRITE_TAC[nf_polyder; RING_SUM_CLAUSES_NUMSEG; ARITH_EQ]);;

let SHN_POLYDER_SUC = prove
 (`!k:A ring n c x.
        c (SUC n) IN ring_carrier k /\ x IN ring_carrier k
        ==> nf_polyder k (SUC n) c x =
            ring_add k (nf_polyder k n c x)
              (ring_mul k (ring_of_num k (SUC n))
                 (ring_mul k (c (SUC n)) (ring_pow k x n)))`,
  SIMP_TAC[nf_polyder; RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_POW;
           RING_OF_NUM; SUC_SUB1; ARITH_RULE `1 <= SUC n`]);;

let SHN_POLY_CARRIER = prove
 (`!k:A ring n c x.
        nf_polyval k n c x IN ring_carrier k /\
        nf_polyder k n c x IN ring_carrier k`,
  REWRITE_TAC[nf_polyval; nf_polyder; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities.                                                          *)
(* ------------------------------------------------------------------------- *)

let SHN_POW_SUB_ID = prove
 (`!r:A ring x y a b.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r (ring_mul r x a) (ring_mul r y b) =
            ring_add r (ring_mul r x (ring_sub r a b))
                       (ring_mul r b (ring_sub r x y))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_TAYLOR_ONE_ID = prove
 (`!r:A ring x h.
        x IN ring_carrier r /\ h IN ring_carrier r
        ==> ring_sub r
              (ring_sub r (ring_pow r (ring_add r x h) (SUC 0))
                          (ring_pow r x (SUC 0)))
              (ring_mul r (ring_mul r (ring_of_num r (SUC 0))
                                      (ring_pow r x 0)) h) =
            ring_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_pow; ring_of_num] THEN RING_TAC);;

let SHN_TAYLOR_SUC_ID = prove
 (`!r:A ring x h i.
        x IN ring_carrier r /\ h IN ring_carrier r
        ==> ring_sub r
              (ring_sub r (ring_pow r (ring_add r x h) (SUC(SUC i)))
                          (ring_pow r x (SUC(SUC i))))
              (ring_mul r (ring_mul r (ring_of_num r (SUC(SUC i)))
                                      (ring_pow r x (SUC i))) h) =
            ring_add r
              (ring_mul r (ring_add r x h)
                (ring_sub r
                  (ring_sub r (ring_pow r (ring_add r x h) (SUC i))
                              (ring_pow r x (SUC i)))
                  (ring_mul r (ring_mul r (ring_of_num r (SUC i))
                                          (ring_pow r x i)) h)))
              (ring_mul r (ring_mul r (ring_of_num r (SUC i))
                                      (ring_pow r x i))
                          (ring_pow r h 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_pow; ring_of_num] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_add r x h:A`; `i:num`] RING_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `i:num`] RING_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`] RING_OF_NUM) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  SPEC_TAC(`ring_pow r (ring_add r x h) i:A`,`y:A`) THEN
  SPEC_TAC(`ring_pow r x i:A`,`w:A`) THEN
  SPEC_TAC(`ring_of_num r i:A`,`c:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC);;

let SHN_POLY_STEP_ID = prove
 (`!r:A ring a1 a0 b a y1 y0 i z h.
        a1 IN ring_carrier r /\ a0 IN ring_carrier r /\
        b IN ring_carrier r /\ a IN ring_carrier r /\
        y1 IN ring_carrier r /\ y0 IN ring_carrier r /\
        i IN ring_carrier r /\ z IN ring_carrier r /\ h IN ring_carrier r
        ==> ring_sub r
              (ring_sub r (ring_add r a1 (ring_mul r a y1))
                          (ring_add r a0 (ring_mul r a y0)))
              (ring_mul r (ring_add r b (ring_mul r i (ring_mul r a z))) h) =
            ring_add r (ring_sub r (ring_sub r a1 a0) (ring_mul r b h))
              (ring_mul r a
                (ring_sub r (ring_sub r y1 y0)
                            (ring_mul r (ring_mul r i z) h)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_DER_STEP_ID = prove
 (`!r:A ring b1 b0 i a z1 z0.
        b1 IN ring_carrier r /\ b0 IN ring_carrier r /\
        i IN ring_carrier r /\ a IN ring_carrier r /\
        z1 IN ring_carrier r /\ z0 IN ring_carrier r
        ==> ring_sub r (ring_add r b1 (ring_mul r i (ring_mul r a z1)))
                       (ring_add r b0 (ring_mul r i (ring_mul r a z0))) =
            ring_add r (ring_sub r b1 b0)
                       (ring_mul r (ring_mul r i a) (ring_sub r z1 z0))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_NEWTON_ID = prove
 (`!r:A ring f1 f0 d e.
        f1 IN ring_carrier r /\ f0 IN ring_carrier r /\
        d IN ring_carrier r /\ e IN ring_carrier r /\
        ring_mul r d e = ring_1 r
        ==> ring_sub r (ring_sub r f1 f0)
                       (ring_mul r d (ring_mul r (ring_neg r f0) e)) = f1`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_SHIFT_ID = prove
 (`!r:A ring x h x0.
        x IN ring_carrier r /\ h IN ring_carrier r /\ x0 IN ring_carrier r
        ==> ring_sub r (ring_add r x h) x0 =
            ring_add r (ring_sub r x x0) h`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_BACK_ID = prove
 (`!r:A ring d e.
        d IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_sub r d (ring_sub r d e) = e`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SHN_ZERO_ID = prove
 (`!r:A ring a h.
        a IN ring_carrier r /\ h IN ring_carrier r
        ==> ring_sub r (ring_sub r a a) (ring_mul r (ring_0 r) h) =
            ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Levels of differences of powers and of Taylor remainders.                 *)
(* ------------------------------------------------------------------------- *)

let SHN_PMULT_LMUL = prove
 (`!k:A ring P j a y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P a /\ nf_pmult k P j y
        ==> nf_pmult k P j (ring_mul k a y)`,
  ASM_SMT_TAC[NF_PMULT_MUL; NF_PMULT_0]);;

let SHN_PMULT_PINT = prove
 (`!k:A ring P j x. nf_pmult k P j x ==> nf_pint k P x`,
  ASM_SMT_TAC[NF_PMULT_0; NF_PMULT_MONO]);;

let SHN_POW_SUB = prove
 (`!k:A ring P j x y i.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P x /\ nf_pint k P y /\
        nf_pmult k P j (ring_sub k x y)
        ==> nf_pmult k P j (ring_sub k (ring_pow k x i) (ring_pow k y i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; NF_PMULT_ZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_pow; SHN_POW_SUB_ID; NF_PMULT_ADD; SHN_PMULT_LMUL]);;

let SHN_POW_TAYLOR = prove
 (`!k:A ring P j x h i.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P x /\ nf_pmult k P j h
        ==> nf_pmult k P (2 * j)
              (ring_sub k
                (ring_sub k (ring_pow k (ring_add k x h) (SUC i))
                            (ring_pow k x (SUC i)))
                (ring_mul k (ring_mul k (ring_of_num k (SUC i))
                                        (ring_pow k x i)) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SHN_PMULT_PINT) THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[SHN_TAYLOR_ONE_ID; NF_PMULT_ZERO]; ALL_TAC] THEN
  ASM_SIMP_TAC[SHN_TAYLOR_SUC_ID] THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_SMT_TAC[SHN_PMULT_LMUL; NF_PMULT_POW]);;

let SHN_POLY_TAYLOR = prove
 (`!k:A ring P n c x h j.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!i. i <= n ==> nf_pint k P (c i)) /\
        nf_pint k P x /\ nf_pmult k P j h
        ==> nf_pmult k P (2 * j)
              (ring_sub k
                (ring_sub k (nf_polyval k n c (ring_add k x h))
                            (nf_polyval k n c x))
                (ring_mul k (nf_polyder k n c x) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SHN_PMULT_PINT) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (h:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `!i. i <= (n:num) ==> nf_pint k P ((c:num->A) i)` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[LE_REFL; SHN_POLYVAL_0; SHN_POLYDER_0; SHN_ZERO_ID;
      NF_PMULT_ZERO];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "c") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "c" MATCH_MP_TAC THEN
    UNDISCH_TAC `(i:num) <= n` THEN ARITH_TAC;
    DISCH_TAC] THEN
  ASM_SIMP_TAC[LE_REFL; SHN_POLYVAL_SUC; SHN_POLYDER_SUC; SHN_POLY_STEP_ID;
    SHN_POLY_CARRIER; RING_ADD; RING_POW; NF_PMULT_ADD; SHN_PMULT_LMUL;
    SHN_POW_TAYLOR]);;

let SHN_POLYDER_SUB = prove
 (`!k:A ring P n c x y j.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!i. i <= n ==> nf_pint k P (c i)) /\
        nf_pint k P x /\ nf_pint k P y /\ nf_pmult k P j (ring_sub k x y)
        ==> nf_pmult k P j
              (ring_sub k (nf_polyder k n c x) (nf_polyder k n c y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `!i. i <= (n:num) ==> nf_pint k P ((c:num->A) i)` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[SHN_POLYDER_0; RING_SUB_REFL; NF_PMULT_ZERO];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "c") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "c" MATCH_MP_TAC THEN
    UNDISCH_TAC `(i:num) <= n` THEN ARITH_TAC;
    DISCH_TAC] THEN
  ASM_SMT_TAC[SHN_POLYDER_SUC; LE_REFL; SHN_DER_STEP_ID; SHN_POLY_CARRIER;
    NF_PMULT_ADD; SHN_PMULT_LMUL; SHN_POW_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Newton's iteration and Hensel's lemma.                                    *)
(* ------------------------------------------------------------------------- *)

let SHN_PMULT_DIV = prove
 (`!k:A ring P a b y d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        d IN ring_carrier k /\ ~nf_pmult k P (b + 1) d /\
        nf_pmult k P (a + b) y
        ==> nf_pmult k P a (ring_mul k y (ring_inv k d))`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; nf_pmult; RING_INV; RING_MUL;
    INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
    NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_INV]);;

let SHN_NEWTON_STEP = prove
 (`!k:A ring P n c x0 m x j.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!i. i <= n ==> nf_pint k P (c i)) /\ nf_pint k P x0 /\
        ~nf_pmult k P (m + 1) (nf_polyder k n c x0) /\
        nf_pint k P x /\ nf_pmult k P (m + 1) (ring_sub k x x0) /\
        nf_pmult k P (j + 2 * m + 1) (nf_polyval k n c x)
        ==> ?x'. nf_pint k P x' /\
                 nf_pmult k P (m + 1) (ring_sub k x' x0) /\
                 nf_pmult k P (SUC j + 2 * m + 1) (nf_polyval k n c x')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~nf_pmult k P (m + 1) (nf_polyder k n c (x:A))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~nf_pmult k P (m + 1) (nf_polyder k n c (x0:A))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `nf_polyder k n c (x:A)`;
                   `nf_polyder k n c (x0:A)`] SHN_BACK_ID) THEN
    ASM_SMT_TAC[SHN_POLY_CARRIER; NF_PMULT_SUB; SHN_POLYDER_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nf_polyder k n c (x:A) = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NF_PMULT_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P (m + 1 + j)
      (ring_mul k (ring_neg k (nf_polyval k n c (x:A)))
                  (ring_inv k (nf_polyder k n c x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SHN_PMULT_DIV THEN ASM_SMT_TAC[SHN_POLY_CARRIER;
      NF_PMULT_NEG];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SHN_PMULT_PINT) THEN
  EXISTS_TAC
   `ring_add k x (ring_mul k (ring_neg k (nf_polyval k n c (x:A)))
                             (ring_inv k (nf_polyder k n c x)))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[NFV_PINT_CLOSED];
    ASM_SIMP_TAC[SHN_SHIFT_ID; NFV_PINT_CLOSED] THEN
    MATCH_MP_TAC NF_PMULT_ADD THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN ASM_SMT_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`;
      `nf_polyval k n c
         (ring_add k x (ring_mul k (ring_neg k (nf_polyval k n c (x:A)))
                                   (ring_inv k (nf_polyder k n c x))))`;
      `nf_polyval k n c (x:A)`; `nf_polyder k n c (x:A)`;
      `ring_inv k (nf_polyder k n c (x:A))`] SHN_NEWTON_ID) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SHN_POLY_CARRIER; RING_INV; FIELD_MUL_RINV];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2 * (m + 1 + j)` THEN
    ASM_SMT_TAC[SHN_POLY_TAYLOR]]);;

let NF_HENSEL = prove
 (`!k:A ring P n c x0 m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!i. i <= n ==> nf_pint k P (c i)) /\ nf_pint k P x0 /\
        ~nf_pmult k P (m + 1) (nf_polyder k n c x0) /\
        nf_pmult k P (2 * m + 1) (nf_polyval k n c x0)
        ==> !N. ?x. nf_pint k P x /\ nf_pmult k P (m + 1) (ring_sub k x x0) /\
                    nf_pmult k P N (nf_polyval k n c x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. ?x:A. nf_pint k P x /\ nf_pmult k P (m + 1) (ring_sub k x x0) /\
              nf_pmult k P (j + 2 * m + 1) (nf_polyval k n c x)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `x0:A` THEN ASM_SMT_TAC[nf_pint; RING_SUB_REFL;
       NF_PMULT_ZERO];
      ASM_SIMP_TAC[SHN_NEWTON_STEP]];
    X_GEN_TAC `N:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Squares at every prime.                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The valuation of 2, and the polynomial X^2 - u.                          *)
(* ------------------------------------------------------------------------- *)

let SSQ_TWO_VAL = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ~(ring_of_num k 2 = ring_0 k) /\
            &(num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                         (ring_of_num k 2))) =
            dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k 2)`,
  ASM_SMT_TAC[NUMBER_FIELD_TWO_NONZERO; NFV_PINT_CLOSED;
    nf_pint]);;

let SSQ_POLYVAL = prove
 (`!k:A ring u x.
        u IN ring_carrier k /\ x IN ring_carrier k
        ==> nf_polyval k 2
              (\i. if i = 0 then ring_neg k u
                   else if i = 2 then ring_1 k else ring_0 k) x =
            ring_sub k (ring_pow k x 2) u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_polyval] THEN
  CONV_TAC(ONCE_DEPTH_CONV NFEH_NUMSEG_SUC_CONV) THEN
  REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_NEG; RING_0; RING_1] THEN
  RING_TAC);;

let SSQ_POLYDER = prove
 (`!k:A ring u x.
        u IN ring_carrier k /\ x IN ring_carrier k
        ==> nf_polyder k 2
              (\i. if i = 0 then ring_neg k u
                   else if i = 2 then ring_1 k else ring_0 k) x =
            ring_mul k (ring_of_num k 2) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_polyder] THEN
  CONV_TAC(ONCE_DEPTH_CONV NFEH_NUMSEG_SUC_CONV) THEN
  REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_0; RING_1;
               RING_OF_NUM] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Elements = 1 mod P^(2 v_P(2) + 1) are squares at P.                       *)
(* ------------------------------------------------------------------------- *)

let NF_PSQUARE_ONE = prove
 (`!k:A ring P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ u IN ring_carrier k /\
        nf_pmult k P
          (2 * num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                          (ring_of_num k 2)) + 1)
          (ring_sub k u (ring_1 k))
        ==> nf_psquare k P u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SSQ_TWO_VAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `e = num_of_int(dedekind_valuation (ring_of_integers k,k) I P
                   (ring_of_num k 2:A))` THEN
  MP_TAC(SPEC_ALL NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pint k P (u:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_sub k u (ring_1 k):A`]
      NF_PMULT_ONE_ADD) THEN
    ASM_SIMP_TAC[SHS_ONE_ADD_ID] THEN ANTS_TAC THENL
     [MATCH_MP_TAC NF_PMULT_MONO THEN
      EXISTS_TAC `2 * e + 1` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~nf_pmult k P (e + 1) (ring_of_num k 2:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[nf_pmult; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= 2
        ==> nf_pint k P (if i = 0 then ring_neg k u
                         else if i = 2 then ring_1 k else ring_0 k:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `2`;
    `\i. if i = 0 then ring_neg k u
         else if i = 2 then ring_1 k else ring_0 k:A`;
    `ring_1 k:A`; `e:num`] NF_HENSEL) THEN
  ASM_SIMP_TAC[SSQ_POLYVAL; SSQ_POLYDER; SHS_BASE_ID;
               NF_PMULT_NEG; RING_MUL_RID] THEN
  DISCH_TAC THEN REWRITE_TAC[nf_psquare] THEN X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) o
    SPEC `N:num`) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SSQ_POLYVAL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  ASM_SIMP_TAC[RING_NEG_SUB] THEN
  DISCH_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The primes pZ of Q: valuations and levels.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The prime ideals pZ of O_Q = Z and the valuations v_pZ.                   *)
(* ------------------------------------------------------------------------- *)

let SEX_RAT_VAL_NUM = prove
 (`!p n. prime p /\ ~(n = 0)
         ==> dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (ideal_generated (ring_of_integers rational_field) {&p}) (&n) =
             &(index p n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SEX_RAT_PRIME_IDEAL) THEN
  MP_TAC(SPEC_ALL INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p}` THEN
  SUBGOAL_THEN `dedekind_valuation
                (ring_of_integers rational_field,rational_field) I P (&p) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `P:real->bool`; `&p:real`]
      NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
    ASM_SMT_TAC[NUMBER_FIELD_RATIONAL_FIELD; RING_OF_INTEGERS_RATIONAL_FIELD;
      INTEGER_CLOSED; RATIONAL_FIELD_CLAUSES; PRIME_0;
      IDEAL_VALUATION_PRIME; DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_valuation
                (ring_of_integers rational_field,rational_field) I P (&m) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `P:real->bool`; `&m:real`]
      NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    MP_TAC(ISPECL [`rational_field`; `&m:real`]
      NUMBER_FIELD_VALUATION_INTEGRAL) THEN
    ASM_SMT_TAC[NUMBER_FIELD_RATIONAL_FIELD; RING_OF_INTEGERS_RATIONAL_FIELD;
      INTEGER_CLOSED; IN_RATIONAL_FIELD; RATIONAL_NUM; RATIONAL_FIELD_CLAUSES;
        PRIME_COPRIME_EQ; SEX_RAT_IDEAL_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n = ring_mul rational_field
                       (ring_pow rational_field (&p) (index p n)) (&m)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; REAL_OF_NUM_POW;
      REAL_OF_NUM_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[RATIONAL_FIELD_CLAUSES; PRIME_0; FIELD_POW_EQ_0;
    FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM;
    NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_RATIONAL_FIELD; RING_POW;
    NUMBER_FIELD_VALUATION_POW]);;

let SEX_RAT_VAL_RAT = prove
 (`!p x m q. prime p /\ ~(m = 0) /\ ~(q = 0) /\ abs x = &m / &q
             ==> dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (ideal_generated (ring_of_integers rational_field) {&p}) x =
                 &(index p m) - &(index p q)`,
  ASM_SMT_TAC[RATIONAL_FIELD_CLAUSES; SEX_RAT_PRIME_IDEAL;
    NUMBER_FIELD_VALUATION_DIV; NUMBER_FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
    RATIONAL_FIELD_OPS; REAL_OF_NUM_EQ; SEX_RAT_VAL_NUM;
    NUMBER_FIELD_VALUATION_NEG; RATIONAL_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Levels at pZ over Q.                                                      *)
(* ------------------------------------------------------------------------- *)

let SEX_PMULT_NUM = prove
 (`!p N n.
        prime p
        ==> (nf_pmult rational_field
               (ideal_generated (ring_of_integers rational_field) {&p}) N
               (&n) <=>
             p EXP N divides n)`,
  ASM_SMT_TAC[nf_pmult; IN_RATIONAL_FIELD; RATIONAL_NUM;
    RATIONAL_FIELD_CLAUSES; DIVIDES_0; SEX_RAT_VAL_NUM;
    LE_INDEX; PRIME_1]);;

let SEX_PMULT_NEG = prove
 (`!P N x. nf_pmult rational_field P N (--x) <=>
           nf_pmult rational_field P N x`,
  ASM_SMT_TAC[NF_PMULT_NEG; RATIONAL_FIELD_CLAUSES; REAL_NEG_NEG]);;

let SEX_PMULT_INT = prove
 (`!p N a.
        prime p
        ==> (nf_pmult rational_field
               (ideal_generated (ring_of_integers rational_field) {&p}) N
               (real_of_int a) <=>
             (&p:int) pow N divides a)`,
  ASM_SMT_TAC[INT_IMAGE; int_neg_th; int_of_num_th; SEX_PMULT_NEG;
    INT_DIVIDES_RNEG; SEX_PMULT_NUM; INT_OF_NUM_POW; num_divides]);;

let SEX_PINT_DENOM = prove
 (`!p x. prime p /\
         nf_pint rational_field
           (ideal_generated (ring_of_integers rational_field) {&p}) x
         ==> ?n. ~(p divides n) /\ integer(&n * x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SEX_RAT_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`rational_field`;
                 `ideal_generated (ring_of_integers rational_field) {&p}`;
                 `x:real`] NF_PINT_REPRESENTATION) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD;
                  RING_OF_INTEGERS_RATIONAL_FIELD;
                    RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) o
    GEN_REWRITE_RULE I [INTEGER_CASES] o check ((=) `integer b` o concl)) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED;
    INT_DIVIDES_RNEG;
    num_divides; INTEGER_NEG]);;

let SEX_PMULT_UNIT_MUL = prove
 (`!p N n x.
        prime p /\ ~(p divides n) /\ rational x
        ==> (nf_pmult rational_field
               (ideal_generated (ring_of_integers rational_field) {&p}) N
               (&n * x) <=>
             nf_pmult rational_field
               (ideal_generated (ring_of_integers rational_field) {&p}) N x)`,
  ASM_SMT_TAC[SEX_RAT_PRIME_IDEAL; NF_PMULT_UNIT_MUL;
    NUMBER_FIELD_RATIONAL_FIELD; NF_PMULT_0; IN_RATIONAL_FIELD; SEX_PMULT_NUM;
    EXP; DIVIDES_1; RATIONAL_FIELD_CLAUSES]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nflocal_iface;;
type_invention_error := ellport_nflocal_tie;;
