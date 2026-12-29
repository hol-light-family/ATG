(* ========================================================================= *)
(* Definitions and lemmas on the primes of bad reduction and on the          *)
(* minimal discriminant ideal of an elliptic curve over a number field,      *)
(* for Tate's algorithm over Q and Szpiro's conjecture in this directory.    *)
(*                                                                           *)
(* They belong to Elliptic/nftamagawa.ml, a file that is cut down in this    *)
(* repository (the notice at its head says so): the headline theorems of the *)
(* repository do not need them. Tate's algorithm over Q, the conductor and   *)
(* Szpiro's conjecture (Extras/tate_algorithm.ml, Extras/abc_app_szpiro.ml)  *)
(* do, so they stand here, with the statements and proofs that they have in  *)
(* the full file, in the order of that file.                                 *)
(*                                                                           *)
(* - nf_ec_bad_primes k a: the nonzero primes P of O = ring_of_integers k    *)
(*   where the curve has bad reduction; there are finitely many              *)
(*   (NF_EC_BAD_PRIMES_FINITE).                                              *)
(* - nf_ec_mindisc_ideal k a: the minimal discriminant ideal, the product    *)
(*   of P^v over the bad primes with v the valuation of the minimal          *)
(*   discriminant at P; it has that valuation at every nonzero prime         *)
(*   (NF_EC_MINDISC_IDEAL_VALUATION, with IDEAL_VALUATION_PRODUCT_POW for    *)
(*   products of powers of primes in a Dedekind domain).                     *)
(* - The conductor exponent does not depend on the model                     *)
(*   (NF_EC_CONDUCTOR_EXPONENT_INVARIANT).                                   *)
(* Priority: real, as in that file.                                          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/nftamagawa.ml";;
needs "Extras/tate_restored_nftate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Global invariants: the primes of bad reduction and the minimal            *)
(* discriminant ideal (the product of P^v_P, v_P the valuation of the        *)
(* minimal discriminant at P).                                               *)
(* ------------------------------------------------------------------------- *)

let nf_ec_bad_primes = new_definition
 `nf_ec_bad_primes (k:A ring) a =
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~nf_ec_good_at k P a}`;;

let nf_ec_mindisc_ideal = new_definition
 `nf_ec_mindisc_ideal (k:A ring) a =
        ideal_product (ring_of_integers k) (nf_ec_bad_primes k a)
          (\P. ideal_pow (ring_of_integers k) P (nf_ec_mindisc_pord k P a))`;;

(* ------------------------------------------------------------------------- *)
(* The primes of bad reduction.                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Products of powers of nonzero primes in a Dedekind domain.                *)
(* ------------------------------------------------------------------------- *)

let NMG_IDEAL_PRODUCT_POW_NONZERO = prove
 (`!r s (e:(A->bool)->num).
        dedekind_domain r /\ FINITE s /\
        (!Q. Q IN s ==> prime_ideal r Q /\ ~(Q = {ring_0 r}))
        ==> ring_ideal r (ideal_product r s (\Q. ideal_pow r Q (e Q))) /\
            ~(ideal_product r s (\Q. ideal_pow r Q (e Q)) = {ring_0 r})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT] THEN
  SUBGOAL_THEN
   `!Q:A->bool. Q IN s ==> ~(ideal_pow r Q (e Q) = {ring_0 r})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `Q:A->bool`; `(e:(A->bool)->num) Q`]
      IDEAL_POW_EQ_ZERO) THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(A->bool)->bool`;
                 `\Q. ideal_pow r Q ((e:(A->bool)->num) Q)`]
    IDEAL_PRODUCT_EQ_ZERO) THEN
  ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN; RING_IDEAL_IDEAL_POW] THEN
  ASM_MESON_TAC[]);;

let IDEAL_VALUATION_PRODUCT_POW = prove
 (`!r s (e:(A->bool)->num) P.
        dedekind_domain r /\ FINITE s /\
        (!Q. Q IN s ==> prime_ideal r Q /\ ~(Q = {ring_0 r})) /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> ring_ideal r (ideal_product r s (\Q. ideal_pow r Q (e Q))) /\
            ~(ideal_product r s (\Q. ideal_pow r Q (e Q)) = {ring_0 r}) /\
            ideal_valuation r P (ideal_product r s (\Q. ideal_pow r Q (e Q))) =
            (if P IN s then e P else 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(A->bool)->bool`; `e:(A->bool)->num`]
    NMG_IDEAL_PRODUCT_POW_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ideal_product r s (\Q. ideal_pow r Q ((e:(A->bool)->num) Q)) =
    ideal_product r (monomial_vars (\Q. if Q IN s then e Q else 0))
     (\Q. ideal_pow r Q ((\Q. if Q IN s then e Q else 0) Q))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ideal_product r s
       (\Q. ideal_pow r Q
              ((\Q. if Q IN s then (e:(A->bool)->num) Q else 0) Q))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_PRODUCT_EQ THEN SIMP_TAC[];
      MATCH_MP_TAC IDEAL_PRODUCT_SUPERSET THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; monomial_vars; SUBSET;
                      IN_ELIM_THM] THEN
      CONJ_TAC THENL [MESON_TAC[]; SIMP_TAC[IDEAL_POW_0]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\Q. if Q IN s then (e:(A->bool)->num) Q else 0`;
                 `P:A->bool`] IDEAL_VALUATION_IDEAL_PRODUCT_MONOMIAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[monomial] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The primes of bad reduction: outside the primes where a nonzero a_i or    *)
(* the discriminant has nonzero valuation, the model itself is good.         *)
(* ------------------------------------------------------------------------- *)

let NMG_VALUATION_SUPPORT_FINITE = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier k
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\ ~(x = ring_0 k) /\
                        ~(dedekind_valuation (ring_of_integers k,k) I P
                          x = &0)}`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:A = ring_0 k` THEN
  ASM_REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] NUMBER_FIELD_VALUATION_FINITE) THEN
  ASM_REWRITE_TAC[]);;

let NMG_PINT_VAL0 = prove
 (`!k:A ring P x.
        x IN ring_carrier k /\
        (x = ring_0 k \/ dedekind_valuation (ring_of_integers k,k) I P x = &0)
        ==> nf_pint k P x /\ (~(x = ring_0 k) ==> ~nf_pmult k P 1 x)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `x:A = ring_0 k` THEN
  ASM_REWRITE_TAC[nf_pint; nf_pmult; RING_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let NF_EC_BAD_PRIMES_FINITE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> FINITE(nf_ec_bad_primes k (a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NTS_INVARIANTS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\x:A. {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k}) /\ ~(x = ring_0 k) /\
                               ~(dedekind_valuation (ring_of_integers k,k) I
                                 P x = &0)})
                  {a1,a2,a3,a4,a6,ec_disc(k,a1,a2,a3,a4,a6)})` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS] THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[NMG_VALUATION_SUPPORT_FINITE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; nf_ec_bad_primes; IN_ELIM_THM; UNIONS_IMAGE] THEN
  X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[EXISTS_IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~nf_ec_good_at k P (a1:A,a2,a3,a4,a6)` THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
  REWRITE_TAC[DE_MORGAN_THM; NOT_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[nf_ec_good_at] THEN
  EXISTS_TAC `(a1:A,a2:A,a3:A,a4:A,a6:A)` THEN
  ASM_SIMP_TAC[NF_EC_MODEL_REFL; NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[nf_good_reduction] THEN ASM_SIMP_TAC[NMG_PINT_VAL0]);;

(* ------------------------------------------------------------------------- *)
(* Good reduction, the valuation of the minimal discriminant, the conductor  *)
(* exponent and the set of bad primes do not depend on the model.            *)
(* ------------------------------------------------------------------------- *)

let NF_EC_CONDUCTOR_EXPONENT_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> (nf_ec_good_at k P (b1,b2,b3,b4,b6) <=>
             nf_ec_good_at k P (a1,a2,a3,a4,a6)) /\
            nf_ec_mindisc_pord k P (b1,b2,b3,b4,b6) =
            nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) /\
            nf_ec_conductor_exponent k P (b1,b2,b3,b4,b6) =
            nf_ec_conductor_exponent k P (a1,a2,a3,a4,a6) /\
            nf_ec_bad_primes k (b1,b2,b3,b4,b6) =
            nf_ec_bad_primes k (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_TATE_KODAIRA_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[nf_ec_good_at; nf_ec_mindisc_pord;
                  nf_ec_conductor_exponent; nf_ec_bad_primes]);;

(* ------------------------------------------------------------------------- *)
(* The minimal discriminant ideal.                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts: levels of an integral x as valuations of the ideal       *)
(* (x), the minimal discriminant at a good prime and the level of the        *)
(* discriminant of a P-integral model.                                       *)
(* ------------------------------------------------------------------------- *)

let NMH_PMULT_IDEAL_VALUATION = prove
 (`!k:A ring P n x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier(ring_of_integers k) /\ ~(x = ring_0 k)
        ==> (nf_pmult k P n x <=>
             n <= ideal_valuation (ring_of_integers k) P
                    (ideal_generated (ring_of_integers k) {x}))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; NUMBER_FIELD_VALUATION_RING_OF_INTEGERS;
               INT_OF_NUM_LE]);;

let NMH_GOOD_MINDISC_PORD = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_good_at k P (a1,a2,a3,a4,a6)
        ==> nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `nf_ec_good_at k P (a1:A,a2,a3,a4,a6)` THEN
  REWRITE_TAC[nf_ec_good_at; EXISTS_PAIR_THM; nf_good_reduction] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
   (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
   (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `nf_pminimal k P (b1:A,b2,b3,b4,b6)` ASSUME_TAC THENL
   [MATCH_MP_TAC NF_PMINIMAL_DISC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~nf_pmult k P 1 (ec_disc(k:A ring,b1,b2,b3,b4,b6))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `12:num` THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
         NF_EC_MINDISC_PORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM; LE_0] THEN MATCH_MP_TAC NTS_PMULT_LE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `P:A->bool`; `ec_disc(k:A ring,b1,b2,b3,b4,b6)`] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES]);;

let NMH_MINDISC_PORD_MODEL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        nf_pint k P b1 /\ nf_pint k P b2 /\ nf_pint k P b3 /\
        nf_pint k P b4 /\ nf_pint k P b6
        ==> nf_pmult k P (nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6))
                         (ec_disc(k,b1,b2,b3,b4,b6)) /\
            (nf_pminimal k P (b1,b2,b3,b4,b6) <=>
             ~nf_pmult k P (nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) + 1)
                           (ec_disc(k,b1,b2,b3,b4,b6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_PMINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `c2:A`
   (X_CHOOSE_THEN `c3:A` (X_CHOOSE_THEN `c4:A`
   (X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!d1 d2 d3 d4 d6 n.
      nf_ec_model k (a1,a2,a3,a4,a6) (d1,d2,d3,d4,d6) /\
      nf_pint k P d1 /\ nf_pint k P d2 /\ nf_pint k P d3 /\
      nf_pint k P d4 /\ nf_pint k P d6 /\
      nf_pmult k P n (ec_disc(k,c1,c2,c3,c4,c6))
      ==> nf_pmult k P n (ec_disc(k:A ring,d1,d2,d3,d4,d6))`
  (LABEL_TAC "cmin") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
      NF_EC_MODEL_TRANS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(d1:A,d2:A,d3:A,d4:A,d6:A)`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_ec_model] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
     (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
    UNDISCH_TAC `nf_pminimal k P (c1:A,c2,c3,c4,c6)` THEN
    REWRITE_TAC[nf_pminimal] THEN
    DISCH_THEN(MP_TAC o SPECL [`u:A`; `r:A`; `s:A`; `t:A`; `d1:A`; `d2:A`;
                               `d3:A`; `d4:A`; `d6:A`] o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
         NF_EC_MINDISC_PORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_pmult k P (nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6))
       (ec_disc(k:A ring,b1,b2,b3,b4,b6))`
  ASSUME_TAC THENL
   [USE_THEN "cmin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                  `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
           NF_EC_MINDISC_PORD) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[nf_pminimal] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `r:A`; `s:A`; `t:A`; `e1:A`; `e2:A`; `e3:A`; `e4:A`; `e6:A`] THEN
  STRIP_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "cmin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_MODEL_TRANS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[nf_ec_model] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `nf_ec_mindisc_pord k P (a1:A,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NTS_PMULT_LE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `P:A->bool`; `ec_disc(k:A ring,b1,b2,b3,b4,b6)`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The minimal discriminant ideal.                                           *)
(* ------------------------------------------------------------------------- *)

let NF_EC_MINDISC_IDEAL_VALUATION = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ring_ideal (ring_of_integers k)
              (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6)) /\
            ~(nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6) = {ring_0 k}) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                ==> ideal_valuation (ring_of_integers k) P
                      (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6)) =
                    nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_DOMAIN_RING_OF_INTEGERS) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_BAD_PRIMES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!Q. Q IN nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)
        ==> prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})`
  (LABEL_TAC "bad") THENL
   [SIMP_TAC[nf_ec_bad_primes; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[nf_ec_mindisc_ideal; RING_IDEAL_IDEAL_PRODUCT] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers k:A ring`; `nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)`;
      `\P. ideal_pow (ring_of_integers k) P
             (nf_ec_mindisc_pord k P (a1:A,a2,a3,a4,a6))`]
     IDEAL_PRODUCT_EQ_ZERO) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `Q:A->bool` THEN
    ASM_CASES_TAC `Q IN nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "bad" (MP_TAC o SPEC `Q:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `Q:A->bool`;
                   `nf_ec_mindisc_pord k Q (a1:A,a2,a3,a4,a6)`]
      IDEAL_POW_EQ_ZERO) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`; `nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)`;
    `\P. nf_ec_mindisc_pord k P (a1:A,a2,a3,a4,a6)`; `P:A->bool`]
   IDEAL_VALUATION_PRODUCT_POW) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NMH_GOOD_MINDISC_PORD THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(P IN nf_ec_bad_primes k (a1:A,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[nf_ec_bad_primes; IN_ELIM_THM]);;

prioritize_real();;
prioritize_num();;
