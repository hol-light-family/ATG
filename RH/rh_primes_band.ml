(* ========================================================================= *)
(* Bands: finite unions of nondegenerate closed intervals in the positive    *)
(* reals, with a chosen partition into intervals (allowed to touch at the    *)
(* endpoints).                                                               *)
(*                                                                           *)
(* Encoding: a band is the set B of its intervals, B : real#real->bool, each *)
(* pair (a,b) standing for real_interval[a,b]; the conditions on B (it is    *)
(* finite, the left endpoints are positive, each left endpoint is less than  *)
(* the right one, two different intervals are separated) are the predicate   *)
(* rh_primes_band B. The operations take any B; the lemmas assume            *)
(* rh_primes_band B where they need the conditions.                          *)
(*  - Primes are the numbers p:num with  prime p ; prime weights are         *)
(*    functions w:num->real whose values at non-primes are irrelevant.       *)
(*  - The primes p whose scaled value s * &p lies in the band are the set    *)
(*    rh_primes_band_primes B s, finite by RH_PRIMES_BAND_FINITE_PRIMES;     *)
(*    rh_primes_band_weight B s w is the sum of w over it.                   *)
(*  - rh_primes_band_covers B r uses  r zpow n  (n:int) for the integer      *)
(*    powers of r.                                                           *)
(*  - rh_primes_band_fundamental B r is the conjunction of                   *)
(*    rh_primes_band_covers B r and rh_primes_band_log_length B = log r.     *)
(*  - Compactness is real_compact (RH_PRIMES_BAND_IS_COMPACT).               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/prime.ml";;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The validity predicate on the interval set.                               *)
(* ------------------------------------------------------------------------- *)

let rh_primes_band = new_definition
 `rh_primes_band (B:real#real->bool) <=>
        FINITE B /\
        (!i. i IN B ==> &0 < FST i) /\
        (!i. i IN B ==> FST i < SND i) /\
        (!i j. i IN B /\ j IN B /\ ~(i = j)
               ==> SND i <= FST j \/ SND j <= FST i)`;;

(* ------------------------------------------------------------------------- *)
(* Underlying set, number of intervals, length in log coordinates.           *)
(* ------------------------------------------------------------------------- *)

let rh_primes_band_carrier = new_definition
 `rh_primes_band_carrier (B:real#real->bool) =
        {x:real | ?i. i IN B /\ FST i <= x /\ x <= SND i}`;;

let rh_primes_band_card = new_definition
 `rh_primes_band_card (B:real#real->bool) = CARD B`;;

let rh_primes_band_log_length = new_definition
 `rh_primes_band_log_length (B:real#real->bool) =
        sum B (\i:real#real. log(SND i) - log(FST i))`;;

(* ------------------------------------------------------------------------- *)
(* Covering up to dilation by powers of r, and fundamental bands.            *)
(* ------------------------------------------------------------------------- *)

let rh_primes_band_covers = new_definition
 `rh_primes_band_covers (B:real#real->bool) (r:real) <=>
        !x:real. &0 < x
                 ==> ?n:int. x * r zpow n IN rh_primes_band_carrier B`;;

let rh_primes_band_fundamental = new_definition
 `rh_primes_band_fundamental (B:real#real->bool) (r:real) <=>
        rh_primes_band_covers B r /\ rh_primes_band_log_length B = log r`;;

(* ------------------------------------------------------------------------- *)
(* Basic lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_BAND_MEM_CARRIER = prove
 (`!(B:real#real->bool) x.
        x IN rh_primes_band_carrier B <=>
        ?i. i IN B /\ x IN real_interval[FST i,SND i]`,
  REWRITE_TAC[rh_primes_band_carrier; IN_ELIM_THM; IN_REAL_INTERVAL]);;

let RH_PRIMES_BAND_INTERVAL_SUBSET = prove
 (`!(B:real#real->bool) i.
        i IN B ==> real_interval[FST i,SND i] SUBSET rh_primes_band_carrier B`,
  REWRITE_TAC[SUBSET; RH_PRIMES_BAND_MEM_CARRIER] THEN MESON_TAC[]);;

let RH_PRIMES_BAND_POS_OF_MEM = prove
 (`!(B:real#real->bool) x.
        rh_primes_band B /\ x IN rh_primes_band_carrier B ==> &0 < x`,
  REWRITE_TAC[rh_primes_band; rh_primes_band_carrier; IN_ELIM_THM] THEN
  MESON_TAC[REAL_LTE_TRANS]);;

(* Integer powers of a positive real as exponentials.                        *)

let RH_PRIMES_BAND_OPS_ZPOW_EXP = prove
 (`!r n. &0 < r ==> r zpow n = exp(real_of_int n * log r)`,
  ASM_SMT_TAC[FORALL_INT_CASES; REAL_ZPOW_POW; REAL_EXP_N; EXP_LOG;
    REAL_EXP_NEG]);;

let RH_PRIMES_BAND_IS_COMPACT = prove
 (`!B:real#real->bool.
        rh_primes_band B ==> real_compact(rh_primes_band_carrier B)`,
  GEN_TAC THEN REWRITE_TAC[rh_primes_band] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`B:real#real->bool`,`B:real#real->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [SUBGOAL_THEN `rh_primes_band_carrier {} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; RH_PRIMES_BAND_MEM_CARRIER; NOT_IN_EMPTY];
      MP_TAC(SPECL [`&1`; `&0`] REAL_COMPACT_INTERVAL) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_REAL_INTERVAL; NOT_IN_EMPTY] THEN
      REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`i:real#real`; `B:real#real->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `rh_primes_band_carrier (i INSERT B) =
                  real_interval[FST i,SND i] UNION rh_primes_band_carrier B`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_PRIMES_BAND_MEM_CARRIER];
      ASM_SIMP_TAC[REAL_COMPACT_UNION; REAL_COMPACT_INTERVAL]]]);;

let RH_PRIMES_BAND_FINITE_PRIMES = prove
 (`!(B:real#real->bool) s.
        rh_primes_band B
        ==> FINITE {p | prime p /\ s * &p IN rh_primes_band_carrier B}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_PRIMES_BAND_IS_COMPACT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[real_bounded] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  ASM_CASES_TAC `&0 < s` THENL
   [MP_TAC(SPEC `(M:real) / s` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p <= N}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(s:real) * &p`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    TRANS_TAC REAL_LE_TRANS `(M:real) / s` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:num->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; SUBSET; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`B:real#real->bool`; `(s:real) * &p`] RH_PRIMES_BAND_POS_OF_MEM) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`--s:real`; `&p:real`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Primes whose scaled value lies in the band, and their total weight.       *)
(* ------------------------------------------------------------------------- *)

let rh_primes_band_primes = new_definition
 `rh_primes_band_primes (B:real#real->bool) (s:real) =
        {p | prime p /\ s * &p IN rh_primes_band_carrier B}`;;

let RH_PRIMES_BAND_MEM_PRIMES = prove
 (`!(B:real#real->bool) s p.
        p IN rh_primes_band_primes B s <=>
        prime p /\ s * &p IN rh_primes_band_carrier B`,
  REWRITE_TAC[rh_primes_band_primes; IN_ELIM_THM]);;

let rh_primes_band_weight = new_definition
 `rh_primes_band_weight (B:real#real->bool) (s:real) (w:num->real) =
        sum (rh_primes_band_primes B s) w`;;
