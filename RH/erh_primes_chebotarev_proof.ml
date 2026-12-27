(* ========================================================================= *)
(* Chebotarev lower bound from the prime-weight analytic input, for a        *)
(* general number field K (the general version of                            *)
(* RH/rh_primes_chebotarev_proof.ml, which is the case K = Q, proved there   *)
(* from Mertens and Bertrand without any hypothesis): a Galois number field  *)
(* k with erh_primes_frob_analytic k satisfies the Chebotarev input of       *)
(* RH/erh_primes_chebotarev.ml (ERH_PRIMES_CHEBOTAREV). The Tauberian        *)
(* theorem of Tensor/tr_arith_prime_tauberian.ml gives the asymptotic of the *)
(* partial sums with weight p d w(p) (ERH_PRIMES_CHEB_AUX_DENSITY_ONE);      *)
(* only its lower-bound consequence is needed: subdivide into short          *)
(* logarithmic intervals and bound 1/p from below                            *)
(* (ERH_PRIMES_CHEB_AUX_SHORT, _INTERVAL, _BAND). The auxiliary completely   *)
(* split primes come from the weight of the identity, whose mass is the      *)
(* indicator of complete splitting (ERH_PRIMES_MASS_ONE).                    *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - K is k:A ring with number_field k and                                  *)
(*    galois_extension(subfield_generated k {},k) I.                         *)
(*  - The lemmas ERH_PRIMES_CHEB_AUX_... are independent of number fields:   *)
(*    they are for weights w:num->real used at primes and residue            *)
(*    functions r, with the degree d:num and rh_primes_prime_analytic w r d. *)
(*    erh_primes_cheb_aux_segment s a is the set of primes p with            *)
(*    s p <= a; erh_primes_cheb_aux_density_one w is a conjunction, with     *)
(*    the net atreal (&0) within the positive reals for s tending to 0 from  *)
(*    the right. In the lemmas, for all small s is an explicit e > 0 with    *)
(*    the property for 0 < s < e, and for all large real x is an explicit    *)
(*    threshold.                                                             *)
(*  - Internal lemmas ERH_PRIMES_CHEB_AUX_TAUBERIAN_INPUT, _SHORT and        *)
(*    _INTERVAL: the density limit at the two ends of a short interval       *)
(*    [a,b] with b t <= a bounds the window sum by t (log b - log a); a      *)
(*    long interval is a finite chain of short ones. The band bound sums     *)
(*    the window bounds over the disjoint intervals of the band, with the    *)
(*    finite minimum (LOWER_BOUND_FINITE_SET_REAL_POS of ANT/algmisc.ml)     *)
(*    and the disjoint-union sum of RH/rh_primes_chebotarev_proof.ml         *)
(*    (RH_PRIMES_CHEBOTAREV_PROOF_SUM_UNIONS).                               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_arith_prime_tauberian.ml";;
needs "RH/erh_primes_chebotarev.ml";;
needs "RH/erh_primes_frob_api.ml";;
needs "RH/rh_primes_chebotarev_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Segments and density one.                                                 *)
(* ------------------------------------------------------------------------- *)

let erh_primes_cheb_aux_segment = new_definition
 `erh_primes_cheb_aux_segment (s:real) (a:real) =
        {p | prime p /\ s * &p <= a}`;;

let ERH_PRIMES_CHEB_AUX_MEM_SEGMENT = prove
 (`!s a p. p IN erh_primes_cheb_aux_segment s a <=> prime p /\ s * &p <= a`,
  REWRITE_TAC[erh_primes_cheb_aux_segment; IN_ELIM_THM]);;

let ERH_PRIMES_CHEB_AUX_FINITE_SEGMENT = prove
 (`!s a. &0 < s ==> FINITE(erh_primes_cheb_aux_segment s a)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `n:num` (SPEC `a / s` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p <= n}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LE; SUBSET; erh_primes_cheb_aux_segment;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ]);;

let erh_primes_cheb_aux_density_one = new_definition
 `erh_primes_cheb_aux_density_one (w:num->real) <=>
        (!p. prime p ==> &0 <= w p) /\
        (!a. &0 < a
             ==> ((\s. sum (erh_primes_cheb_aux_segment s a)
                           (\p. s * &p * w p)) ---> a)
                 (atreal (&0) within {s | &0 < s}))`;;

(* ------------------------------------------------------------------------- *)
(* The Tauberian input in the weight convention of this proof.               *)
(* ------------------------------------------------------------------------- *)

(* The hypotheses of the Tauberian theorem for the weight p d w(p) / log p *)
(* (internal).                                                             *)

let ERH_PRIMES_CHEB_AUX_TAUBERIAN_INPUT = prove
 (`!(w:num->real) (r:complex->complex) d.
        0 < d /\ rh_primes_prime_analytic w r d
        ==> tr_arith_prime_pit_tauberian_weight
              (\p. (&d * &p * w p) / log(&p)) (&d) /\
            tr_arith_prime_pit_boundary (\p. (&d * &p * w p) / log(&p))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_primes_prime_analytic; rh_primes_has_residues] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `Fd:complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "an") (LABEL_TAC "sm")))
   (CONJUNCTS_THEN2 (LABEL_TAC "r1") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `&0 < &d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime p ==> &0 < log(&p) /\ &0 < &p` (LABEL_TAC "lp") THENL
   [ASM_SMT_TAC[LOG_POS_LT; PRIME_GE_2];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_arith_prime_pit_tauberian_weight; REAL_LE_LDIV_EQ;
     REAL_LE_RDIV_EQ; REAL_LE_LMUL];
    ALL_TAC] THEN
  REWRITE_TAC[tr_arith_prime_pit_boundary] THEN
  EXISTS_TAC `\s. Cx(&d) * Fd s - Cx(&1) / (s - Cx(&1))` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [ANALYTIC_ON_ANALYTIC_AT] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(Cx(&d) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `z = Cx(&1)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "an" (MP_TAC o SPEC `Cx(&1)`) THEN
    REWRITE_TAC[RE_CX] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "r1" (MP_TAC o SPEC `Cx(&1)`) THEN
    REWRITE_TAC[RE_CX] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP ANALYTIC_ON_MUL o
      CONJ (SPECL [`Cx(&d)`; `{Cx(&1)}`] ANALYTIC_ON_CONST)) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:complex` THEN
    ASM_CASES_TAC `s = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; complex_div; COMPLEX_INV_0;
                    COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO] THEN
    UNDISCH_TAC `~(s = Cx(&1))` THEN UNDISCH_TAC `~(Cx(&d) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
    SUBGOAL_THEN `(r:complex->complex) z = Cx(&0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Fd:complex->complex) analytic_on {z}` ASSUME_TAC THENL
   [REMOVE_THEN "an" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ANALYTIC_ON_SUB; ANALYTIC_ON_MUL; ANALYTIC_ON_CONST; ANALYTIC_ON_DIV;
    IN_SING; ANALYTIC_ON_ID; COMPLEX_SUB_0];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_SUB_ADD] THEN
  REMOVE_THEN "sm" (MP_TAC o SPEC `s:complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\p. Cx(&d) * (Cx((w:num->real) p) *
                            cexp((Cx(&1) - s) * Cx(log(&p))))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REMOVE_THEN "lp" (MP_TAC o SPEC `p:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN
    SUBGOAL_THEN `Cx(&p) = cexp(Cx(log(&p)))` MP_TAC THENL
     [ASM_SIMP_TAC[GSYM CX_EXP; EXP_LOG]; ALL_TAC] THEN
    REWRITE_TAC[CX_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB; complex_sub; CEXP_ADD;
                COMPLEX_MUL_LID; GSYM COMPLEX_MUL_LNEG] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]]]);;

let ERH_PRIMES_CHEB_AUX_DENSITY_ONE = prove
 (`!(w:num->real) (r:complex->complex) d.
        0 < d /\ rh_primes_prime_analytic w r d
        ==> erh_primes_cheb_aux_density_one (\p. &d * w p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[erh_primes_cheb_aux_density_one] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; rh_primes_prime_analytic];
    ALL_TAC] THEN
  X_GEN_TAC `a:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ERH_PRIMES_CHEB_AUX_TAUBERIAN_INPUT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_ARITH_PRIME_PIT_TAUBERIAN_WEIGHT_THETA_TENDSTO) THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REALLIM_WITHINREAL; real_ge;
              IN_ELIM_THM; REAL_SUB_RZERO] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / a`) THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  EXISTS_TAC `a / (abs b + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a / s`) THEN ANTS_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs b + &1` THEN
    ASM_SMT_TAC[REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (erh_primes_cheb_aux_segment s a) (\p. s * &p * &d * (w:num->real) p) =
    s * tr_arith_prime_pit_tauberian_theta (\p. (&d * &p * w p) / log(&p))
          (a / s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_arith_prime_pit_tauberian_theta; erh_primes_cheb_aux_segment;
                GSYM SUM_LMUL] THEN
    SUBGOAL_THEN `{p | prime p /\ s * &p <= a} = {p | prime p /\ &p <= a / s}`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_SYM];
      ALL_TAC] THEN
    ASM_SMT_TAC[SUM_EQ; LOG_POS_LT; PRIME_GE_2; REAL_DIV_RMUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `T0 = tr_arith_prime_pit_tauberian_theta (\p. (&d * &p * (w:num->real) p) /
                                                 log(&p)) (a / s)` THEN
  SUBGOAL_THEN `s * T0 - a = a * (T0 / (a / s) - &1)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < a ==> abs a = a`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `e = a * e / a` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Lower bounds on short and long logarithmic intervals (internal).          *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_CHEB_AUX_LOG_LT = prove
 (`!y. &1 < y ==> log y < y - &1`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `x = log y` THEN
  SUBGOAL_THEN `y = exp(x / &2) pow 2` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_ADD; REAL_HALF; EXP_LOG];
    ALL_TAC] THEN
  MP_TAC(SPEC `x / &2` REAL_EXP_LE_X) THEN ASM_SMT_TAC[REAL_POW_LE2; REAL_POW_LT;
    LOG_POS_LT]);;

let ERH_PRIMES_CHEB_AUX_SEGMENT_MONO = prove
 (`!s a b. a <= b
           ==> erh_primes_cheb_aux_segment s a SUBSET
               erh_primes_cheb_aux_segment s b`,
  REWRITE_TAC[erh_primes_cheb_aux_segment; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[REAL_LE_TRANS]);;

let ERH_PRIMES_CHEB_AUX_SHORT = prove
 (`!(w:num->real) a b t.
        erh_primes_cheb_aux_density_one w /\ &0 < a /\ a < b /\ b * t <= a
        ==> ?e. &0 < e /\
                !s. &0 < s /\ s < e
                    ==> t * (log b - log a) <=
                        sum (erh_primes_cheb_aux_segment s b) w -
                        sum (erh_primes_cheb_aux_segment s a) w`,
  REWRITE_TAC[erh_primes_cheb_aux_density_one] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b * (t * (log b - log a)) < b - a` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `a * (log b - log a)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_SUB_LE; LOG_MONO_LE_IMP];
      ASM_SIMP_TAC[GSYM LOG_DIV] THEN
      SUBGOAL_THEN `b - a = a * (b / a - &1)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[ERH_PRIMES_CHEB_AUX_LOG_LT;
        REAL_LT_RDIV_EQ; REAL_MUL_LID]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `&0 < a`) o SPEC `a:real` o
    check (is_forall o concl)) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `&0 < b`) o SPEC `b:real` o
    check (is_forall o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REALLIM_SUB) THEN
  REWRITE_TAC[REALLIM_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `(b - a) - b * (t * (log b - log a))`) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_DIFF; ERH_PRIMES_CHEB_AUX_FINITE_SEGMENT;
    ERH_PRIMES_CHEB_AUX_SEGMENT_MONO; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN
   `sum (erh_primes_cheb_aux_segment s b DIFF erh_primes_cheb_aux_segment s a)
        (\p. s * &p * (w:num->real) p) <=
    b * sum (erh_primes_cheb_aux_segment s b DIFF
             erh_primes_cheb_aux_segment s a) w`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF; erh_primes_cheb_aux_segment;
                 IN_ELIM_THM; ERH_PRIMES_CHEB_AUX_FINITE_SEGMENT] THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `X = sum (erh_primes_cheb_aux_segment s b DIFF
             erh_primes_cheb_aux_segment s a) (\p. s * &p * (w:num->real) p)` THEN
  ABBREV_TAC
   `Y = sum (erh_primes_cheb_aux_segment s b DIFF
             erh_primes_cheb_aux_segment s a) (w:num->real)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `b * (t * (log b - log a)) <= b * Y` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ]);;

let ERH_PRIMES_CHEB_AUX_INTERVAL = prove
 (`!(w:num->real) a b t.
        erh_primes_cheb_aux_density_one w /\ &0 < a /\ a < b /\ t < &1
        ==> ?e. &0 < e /\
                !s. &0 < s /\ s < e
                    ==> t * (log b - log a) <=
                        sum (erh_primes_cheb_aux_segment s b) w -
                        sum (erh_primes_cheb_aux_segment s a) w`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `t <= &0` THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&0` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= --t * x ==> t * x <= &0`) THEN
      ASM_SMT_TAC[REAL_LE_MUL; LOG_MONO_LE_IMP];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_LE] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_SIMP_TAC[ERH_PRIMES_CHEB_AUX_FINITE_SEGMENT; ERH_PRIMES_CHEB_AUX_SEGMENT_MONO;
      REAL_LT_IMP_LE; IN_DIFF; erh_primes_cheb_aux_segment; IN_ELIM_THM] THEN
    ASM_SMT_TAC[erh_primes_cheb_aux_density_one];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n b. a < b /\ t pow n < a / b
          ==> ?e. &0 < e /\
                  !s. &0 < s /\ s < e
                      ==> t * (log b - log a) <=
                          sum (erh_primes_cheb_aux_segment s b) w -
                          sum (erh_primes_cheb_aux_segment s a) w`
  MATCH_MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[REAL_ARCH_POW_INV; REAL_LT_DIV]] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `b':real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b'` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `b' * t <= a` THENL
   [MATCH_MP_TAC ERH_PRIMES_CHEB_AUX_SHORT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b' * t`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `t pow SUC n < a / b'` THEN
    ASM_SIMP_TAC[real_pow; REAL_LT_RDIV_EQ; REAL_LT_MUL] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`w:num->real`; `b' * t`; `b':real`; `t:real`]
    ERH_PRIMES_CHEB_AUX_SHORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `min e1 e2` THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary primes and the band lower bound.                                *)
(* ------------------------------------------------------------------------- *)

(* A prime in the window exp(x) < p <= exp(x + 1) (internal).              *)

let ERH_PRIMES_CHEB_AUX_LOG_WINDOW = prove
 (`!x p. &1 < exp(--x) * &p /\ exp(--x) * &p <= exp(&1)
         ==> x < log(&p) /\ log(&p) <= x + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_LE; REAL_POS] THEN DISCH_TAC THEN
    UNDISCH_TAC `&1 < exp(--x) * &p` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
    ASM_SIMP_TAC[LOG_MONO_LT; REAL_EXP_POS_LT] THEN
    SUBGOAL_THEN `&p = exp x * (exp(--x) * &p)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC; REAL_EXP_NEG_MUL; REAL_MUL_LID];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN
    ASM_SIMP_TAC[LOG_MONO_LE; REAL_EXP_POS_LT] THEN
    SUBGOAL_THEN `&p = exp x * (exp(--x) * &p)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC; REAL_EXP_NEG_MUL; REAL_MUL_LID];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_EXP_ADD; REAL_LE_LMUL; REAL_EXP_POS_LE]]);;

let ERH_PRIMES_CHEB_AUX_EXISTS_AUX_PRIME = prove
 (`!(w:num->real) (r:complex->complex) d.
        0 < d /\ rh_primes_prime_analytic w r d
        ==> ?X. !x. X <= x
                    ==> ?p. prime p /\ x <= log(&p) /\ log(&p) <= &2 * x /\
                            ~(w p = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\p. &d * (w:num->real) p`; `&1`; `exp(&1)`; `&1 / &2`]
    ERH_PRIMES_CHEB_AUX_INTERVAL) THEN
  ASM_SIMP_TAC[REAL_LT_01; REAL_EXP_LT_1; ERH_PRIMES_CHEB_AUX_DENSITY_ONE] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LOG_EXP; LOG_1; REAL_SUB_RZERO; REAL_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max (&1) (abs(log e0) + &1)` THEN
  X_GEN_TAC `x:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `exp(--x)`) THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[EXP_LOG; REAL_EXP_MONO_LT];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?p. p IN erh_primes_cheb_aux_segment (exp(--x)) (exp(&1)) DIFF
             erh_primes_cheb_aux_segment (exp(--x)) (&1) /\
        ~((\p. &d * (w:num->real) p) p = &0)`
  MP_TAC THENL
   [ASM_SMT_TAC[SUM_EQ_0; SUM_DIFF; ERH_PRIMES_CHEB_AUX_FINITE_SEGMENT; REAL_EXP_POS_LT;
     ERH_PRIMES_CHEB_AUX_SEGMENT_MONO; REAL_EXP_LT_1];
    ALL_TAC] THEN
  REWRITE_TAC[IN_DIFF; ERH_PRIMES_CHEB_AUX_MEM_SEGMENT; REAL_ENTIRE;
              DE_MORGAN_THM] THEN
  ASM_SMT_TAC[ERH_PRIMES_CHEB_AUX_LOG_WINDOW]);;

(* Differences of segment sums are sums over half-open windows (internal). *)

let ERH_PRIMES_CHEB_AUX_WINDOW_SUM = prove
 (`!(f:num->real) s a b.
        &0 < s /\ a <= b
        ==> sum (erh_primes_cheb_aux_segment s b) f -
            sum (erh_primes_cheb_aux_segment s a) f =
            sum {p | prime p /\ a < s * &p /\ s * &p <= b} f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_DIFF; ERH_PRIMES_CHEB_AUX_FINITE_SEGMENT;
               ERH_PRIMES_CHEB_AUX_SEGMENT_MONO] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[ERH_PRIMES_CHEB_AUX_MEM_SEGMENT]);;

let ERH_PRIMES_CHEB_AUX_BAND = prove
 (`!(w:num->real) (r:complex->complex) d (B:real#real->bool) c.
        0 < d /\ rh_primes_prime_analytic w r d /\ rh_primes_band B /\
        c < rh_primes_band_log_length B / &d
        ==> ?e. &0 < e /\
                !s. &0 < s /\ s < e ==> c <= rh_primes_band_weight B s w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_PRIMES_CHEB_AUX_DENSITY_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime p ==> &0 <= (w:num->real) p` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_primes_cheb_aux_density_one; REAL_LE_MUL_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `c <= &0` THENL
   [ASM_SMT_TAC[rh_primes_band_weight; SUM_POS_LE;
      RH_PRIMES_BAND_MEM_PRIMES];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_NOT_LE]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_primes_band]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sep")))) THEN
  ABBREV_TAC `L = rh_primes_band_log_length B` THEN
  SUBGOAL_THEN `&d * c < L` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &d * c` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?t. t < &1 /\ &d * c < t * L` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
    ASM_SIMP_TAC[GSYM REAL_LT_BETWEEN; REAL_LT_LDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(GEN `i:real#real` (ISPECL
   [`\p. &d * (w:num->real) p`; `FST(i:real#real)`; `SND(i:real#real)`;
    `t:real`] ERH_PRIMES_CHEB_AUX_INTERVAL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:real#real->real` (LABEL_TAC "ee") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MP_TAC(ISPECL [`ee:real#real->real`; `B:real#real->bool`]
    LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e0:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&d * c < &d * rh_primes_band_weight B s (w:num->real)`
  MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LTE_TRANS `t * L` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "L" THEN
  REWRITE_TAC[rh_primes_band_log_length; rh_primes_band_weight;
              GSYM SUM_LMUL] THEN
  TRANS_TAC REAL_LE_TRANS `sum B (\i:real#real. sum {p | prime p /\ FST i < s * &p /\ s *
    &p <= SND i} (\p. &d * (w:num->real) p))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE; ERH_PRIMES_CHEB_AUX_WINDOW_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p. &d * (w:num->real) p`;
    `\i:real#real. {p | prime p /\ FST i < s * &p /\ s * &p <= SND i}`;
    `B:real#real->bool`] RH_PRIMES_CHEBOTAREV_PROOF_SUM_UNIONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:real#real` THEN DISCH_TAC THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `erh_primes_cheb_aux_segment s (SND(i:real#real))` THEN
      ASM_SMT_TAC[ERH_PRIMES_CHEB_AUX_FINITE_SEGMENT; ERH_PRIMES_CHEB_AUX_MEM_SEGMENT];
      ASM_SMT_TAC[DISJOINT]];
    DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
  REWRITE_TAC[rh_primes_band_primes] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  ASM_SIMP_TAC[RH_PRIMES_BAND_FINITE_PRIMES] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
                RH_PRIMES_BAND_MEM_CARRIER; IN_REAL_INTERVAL] THEN
    MESON_TAC[REAL_LT_IMP_LE];
    ASM_SMT_TAC[REAL_LE_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The Chebotarev input.                                                     *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_CHEBOTAREV = prove
 (`!k:A ring.
        number_field k /\ galois_extension(subfield_generated k {},k) I /\
        erh_primes_frob_analytic k
        ==> erh_primes_chebotarev k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_primes_chebotarev] THEN
  ABBREV_TAC `n = extension_degree (subfield_generated k {},k) (I:A->A)` THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DEGREE_POS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[erh_primes_frob_analytic; ERH_PRIMES_CHEB_AUX_BAND];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `I:A->A` o
    GEN_REWRITE_RULE I [erh_primes_frob_analytic]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_ID; GALOIS_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `r:complex->complex`) THEN
  MP_TAC(ISPECL [`erh_primes_prime_weight (k:A ring) I`;
                 `r:complex->complex`; `n:num`]
    ERH_PRIMES_CHEB_AUX_EXISTS_AUX_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `X:real`) THEN
  EXISTS_TAC `abs X + &1` THEN X_GEN_TAC `m:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m pow 2`) THEN ANTS_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `m:real` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[erh_primes_prime_weight; ERH_PRIMES_MASS_ONE]);;
