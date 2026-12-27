(* ========================================================================= *)
(* The Chebotarev input of RH/rh_primes_chebotarev.ml holds for Q            *)
(* (RH_PRIMES_CHEBOTAREV).                                                   *)
(*                                                                           *)
(* The general version (RH/erh_primes_chebotarev_proof.ml) derives the       *)
(* Chebotarev input from erh_primes_frob_analytic k by a Tauberian theorem.  *)
(* For Q the band part is Mertens' estimate with constant, sum over primes   *)
(* p <= x of log p / p = log x + c + o(1) (MERTENS_LIMIT of 100/pnt.ml),     *)
(* applied on each interval of the band after removing the factor            *)
(* (p - 1) / p, and the auxiliary primes come from Bertrand's postulate      *)
(* (100/bertrand.ml). No hypothesis is needed.                               *)
(*                                                                           *)
(* Proof: RH_PRIMES_CHEBOTAREV_PROOF_MERTENS is Mertens for real x;          *)
(* RH_PRIMES_CHEBOTAREV_PROOF_WINDOW bounds below the prime weight of the    *)
(* primes p with a < s p <= b (the windows of distinct intervals of a band   *)
(* are disjoint); RH_PRIMES_CHEBOTAREV_PROOF_BAND and                        *)
(* RH_PRIMES_CHEBOTAREV_PROOF_BERTRAND are the two conjuncts.                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "100/pnt.ml";;
needs "100/bertrand.ml";;
needs "RH/rh_primes_chebotarev.ml";;
needs "RH/rh_primes_frob_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Mertens with constant for real x, uniformly for x large (internal).       *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_CHEBOTAREV_PROOF_LOG_SUB_LE = prove
 (`!x y. &0 < y /\ y <= x ==> log x - log y <= (x - y) / y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM LOG_DIV] THEN
  SUBGOAL_THEN `x / y = &1 + (x - y) / y` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC LOG_LE THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC);;

let RH_PRIMES_CHEBOTAREV_PROOF_FINITE_LE = prove
 (`!x. FINITE {p | prime p /\ &p <= x}`,
  GEN_TAC THEN MP_TAC(SPEC_ALL REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..N` THEN
  ASM_SMT_TAC[FINITE_NUMSEG; IN_NUMSEG]);;

let RH_PRIMES_CHEBOTAREV_PROOF_MERTENS = prove
 (`?C. !eps. &0 < eps
             ==> ?X. &1 <= X /\
                     !x. X <= x
                         ==> abs(sum {p | prime p /\ &p <= x}
                                     (\p. log(&p) / &p) - log x - C) <= eps`,
  X_CHOOSE_TAC `C:real` MERTENS_LIMIT THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REALLIM_SEQUENTIALLY]) THEN
  DISCH_THEN(MP_TAC o SPEC `eps / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `&N + &2 / eps + &1` THEN
  SUBGOAL_THEN `&0 < &2 / eps` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `N:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL FLOOR_POS) THEN ANTS_TAC THENL
   [MP_TAC(SPEC `N:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(SPEC_ALL FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(N:num) <= n` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 / eps < &n` ASSUME_TAC THENL
   [MP_TAC(SPEC `N:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `{p | prime p /\ &p <= x} = {p | prime p /\ p <= n}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`x:real`; `&n`] RH_PRIMES_CHEBOTAREV_PROOF_LOG_SUB_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`&n`; `x:real`] LOG_MONO_LE_IMP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x - &n) / &n < eps / &2` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LDIV_EQ]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The prime weight of a window (a,b] at scale s (internal).                 *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_CHEBOTAREV_PROOF_FINITE_WINDOW = prove
 (`!a b s. &0 < s ==> FINITE {p | prime p /\ a < s * &p /\ s * &p <= b}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{p | prime p /\ &p <= b / s}` THEN
  ASM_SMT_TAC[RH_PRIMES_CHEBOTAREV_PROOF_FINITE_LE; REAL_LE_RDIV_EQ]);;

let RH_PRIMES_CHEBOTAREV_PROOF_WINDOW = prove
 (`!C X eps a b s.
        &1 <= X /\
        (!x. X <= x
             ==> abs(sum {p | prime p /\ &p <= x} (\p. log(&p) / &p) -
                     log x - C) <= eps) /\
        &0 < a /\ a < b /\ &0 < s /\ X * s <= a
        ==> (log b - log a) - &2 * eps - s * ((log b - log a) / a) <=
            sum {p | prime p /\ a < s * &p /\ s * &p <= b}
                rh_primes_prime_weight`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "M")
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 <= eps` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(log b - log a) - &2 * eps <=
    sum {p | prime p /\ a < s * &p /\ s * &p <= b} (\p. log(&p) / &p)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{p | prime p /\ a < s * &p /\ s * &p <= b} =
      {p | prime p /\ &p <= b / s} DIFF {p | prime p /\ &p <= a / s}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RDIV_EQ];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_DIFF o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RH_PRIMES_CHEBOTAREV_PROOF_FINITE_LE; SUBSET;
                  IN_ELIM_THM] THEN
      ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_DIV2_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[LOG_DIV; REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN {p | prime p /\ a < s * &p /\ s * &p <= b}
        ==> (\p. (&1 - s / a) * (log(&p) / &p)) p <= rh_primes_prime_weight p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_PRIMES_PRIME_WEIGHT_EQ; rh_primes_d_log] THEN
    SUBGOAL_THEN `&2 <= (&p:real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `((&p:real) - &1) / &p pow 2 * log(&p) =
                  (&1 - &1 / &p) * (log(&p) / &p)` SUBST1_TAC THENL
     [UNDISCH_TAC `&2 <= (&p:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `y <= x ==> &1 - x <= &1 - y`) THEN
      ASM_SMT_TAC[RAT_LEMMA4];
      MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &1 - s / a` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &0 <= &1 - x`) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPECL [`&1`; `X:real`; `s:real`] REAL_LE_RMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\p. (&1 - s / a) * (log(&p) / &p)`; `rh_primes_prime_weight`;
                 `{p | prime p /\ a < s * &p /\ s * &p <= b}`] SUM_LE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_PRIMES_CHEBOTAREV_PROOF_FINITE_WINDOW]; ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  MP_TAC(SPECL [`&1 - s / a`; `(log b - log a) - &2 * eps`;
                `sum {p | prime p /\ a < s * &p /\ s * &p <= b}
                     (\p. log(&p) / &p)`] REAL_LE_LMUL) THEN
  SUBGOAL_THEN `&0 <= s / a * eps` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sums over a disjoint family, minima, linearity.                           *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_CHEBOTAREV_PROOF_SUM_UNIONS = prove
 (`!(f:B->real) (w:A->B->bool) t.
        FINITE t /\ (!i. i IN t ==> FINITE(w i)) /\
        (!i j. i IN t /\ j IN t /\ ~(i = j) ==> DISJOINT (w i) (w j))
        ==> sum (UNIONS (IMAGE w t)) f = sum t (\i. sum (w i) f)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNIONS_NONZERO o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:A`; `j:A`]) THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE_NONZERO o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`i:A`; `j:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:A->B->bool) i = {}` (fun th -> REWRITE_TAC[th; SUM_CLAUSES]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:A`; `j:A`]) THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let RH_PRIMES_CHEBOTAREV_PROOF_SUM_LINEAR = prove
 (`!(t:A->bool) (g:A->real) h eps s.
        FINITE t
        ==> sum t (\i. g i - &2 * eps - s * h i) =
            sum t g - &(CARD t) * (&2 * eps) - s * sum t h`,
  SIMP_TAC[SUM_SUB; SUM_CONST; SUM_LMUL] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The band part: half-open windows of the intervals (internal).             *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_CHEBOTAREV_PROOF_BAND = prove
 (`!(B:real#real->bool) c.
        rh_primes_band B /\ c < rh_primes_band_log_length B
        ==> ?e. &0 < e /\
                !s. &0 < s /\ s < e
                    ==> c <= rh_primes_band_weight B s rh_primes_prime_weight`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_primes_band]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sep")))) THEN
  SUBGOAL_THEN
   `?eps. &0 < eps /\
          (&4 * (&(CARD(B:real#real->bool)) + &1)) * eps =
          rh_primes_band_log_length B - c`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `(rh_primes_band_log_length B - c) /
                (&4 * (&(CARD(B:real#real->bool)) + &1))` THEN
    ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_LMUL];
    ALL_TAC] THEN
  X_CHOOSE_TAC `C:real` RH_PRIMES_CHEBOTAREV_PROOF_MERTENS THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eps:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`FST:real#real->real`; `B:real#real->bool`]
    LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `&0 <= sum B (\i:real#real. (log(SND i) - log(FST i)) / FST i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; REAL_LE_DIV; REAL_SUB_LE; LOG_MONO_LE_IMP]; ALL_TAC] THEN
  EXISTS_TAC
   `min (d / X)
        ((rh_primes_band_log_length B - c) /
         (&2 * (sum B (\i:real#real. (log(SND i) - log(FST i)) / FST i) +
                &1)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MIN; REAL_LT_DIV]; ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum B (\i:real#real. sum {p | prime p /\ FST i < s * &p /\
    s * &p <= SND i} rh_primes_prime_weight)` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sum B (\i:real#real. (log(SND i) - log(FST i)) - &2 * eps
      - s * ((log(SND i) - log(FST i)) / FST i))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`B:real#real->bool`; `\i:real#real. log(SND i) - log(FST i)`;
        `\i:real#real. (log(SND i) - log(FST i)) / FST i`;
        `eps:real`; `s:real`] RH_PRIMES_CHEBOTAREV_PROOF_SUM_LINEAR) THEN
      ASM_SMT_TAC[rh_primes_band_log_length; REAL_LT_RDIV_EQ];
      ASM_SMT_TAC[SUM_LE; RH_PRIMES_CHEBOTAREV_PROOF_WINDOW; REAL_LT_RDIV_EQ]];
    REWRITE_TAC[rh_primes_band_weight; rh_primes_band_primes] THEN
    MP_TAC(ISPECL
     [`rh_primes_prime_weight`;
      `\i:real#real. {p | prime p /\ FST i < s * &p /\ s * &p <= SND i}`;
      `B:real#real->bool`] RH_PRIMES_CHEBOTAREV_PROOF_SUM_UNIONS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_PRIMES_CHEBOTAREV_PROOF_FINITE_WINDOW] THEN
      ASM_SMT_TAC[DISJOINT];
      DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[RH_PRIMES_BAND_FINITE_PRIMES] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
                  RH_PRIMES_BAND_MEM_CARRIER; IN_REAL_INTERVAL] THEN
      MESON_TAC[REAL_LT_IMP_LE];
      SIMP_TAC[IN_DIFF; IN_ELIM_THM; RH_PRIMES_PRIME_WEIGHT_NONNEG]]]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary primes from Bertrand postulate (internal).                      *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_CHEBOTAREV_PROOF_BERTRAND = prove
 (`?M. !m:real. M <= m
                ==> ?p. prime p /\
                        m pow 2 <= log(&p) /\ log(&p) <= &2 * m pow 2 /\
                        rh_primes_splits p`,
  EXISTS_TAC `&2` THEN X_GEN_TAC `m:real` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_primes_splits] THEN
  SUBGOAL_THEN `&4 <= m pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE2]; ALL_TAC] THEN
  SUBGOAL_THEN `&5 <= exp(m pow 2)` ASSUME_TAC THENL
   [MP_TAC(SPEC `m pow 2` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `exp(m pow 2)` FLOOR_POS) THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(SPEC `exp(m pow 2)` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BERTRAND) THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `exp(m pow 2) < &p /\ &p <= &2 * exp(m pow 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP];
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_N] THEN
    MP_TAC(SPECL [`&2`; `exp(m pow 2)`; `exp(m pow 2)`] REAL_LE_RMUL) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Chebotarev input for Q.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_CHEBOTAREV = prove
 (`rh_primes_chebotarev`,
  ASM_SMT_TAC[rh_primes_chebotarev; RH_PRIMES_CHEBOTAREV_PROOF_BAND;
    RH_PRIMES_CHEBOTAREV_PROOF_BERTRAND]);;
