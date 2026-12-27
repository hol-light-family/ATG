(* ========================================================================= *)
(* Exponential rates for the Gaussian argument: the common error rate        *)
(* rh_primes_gaussian_err delta tt = exp((-1/2 + 3 delta) tt), the window    *)
(* of parameters and the truncation estimates in prime-log space and on      *)
(* the rectangle edges.                                                      *)
(*                                                                           *)
(* The window is the predicate rh_primes_gaussian_window delta c tt t (tt    *)
(* is the logarithmic scale T; the name T is a HOL constant). Its first      *)
(* consequences (positivity of tt, t and c * tt, bounds for t and c) are     *)
(* collected in RH_PRIMES_GAUSSIAN_WINDOW_BASIC.                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_gaussian_kernel.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The common error rate and the window of parameters.                       *)
(* ------------------------------------------------------------------------- *)

let rh_primes_gaussian_err = new_definition
 `rh_primes_gaussian_err (delta:real) (tt:real) =
        exp((--(&1) / &2 + &3 * delta) * tt)`;;

let RH_PRIMES_GAUSSIAN_ERR_NONNEG = prove
 (`!delta tt. &0 <= rh_primes_gaussian_err delta tt`,
  REWRITE_TAC[rh_primes_gaussian_err; REAL_EXP_POS_LE]);;

let rh_primes_gaussian_window = new_definition
 `rh_primes_gaussian_window (delta:real) (c:real) (tt:real) (t:real) <=>
        &0 < delta /\ delta < &1 / &1000 /\ &0 < c /\
        c <= delta pow 2 / &10 pow 12 /\ &2 <= c * tt /\
        abs(t - tt) <= &2 * delta * tt`;;

let RH_PRIMES_GAUSSIAN_WINDOW_BASIC = prove
 (`!delta c tt t.
        rh_primes_gaussian_window delta c tt t
        ==> &0 < tt /\ &0 < t /\ t <= &3 / &2 * tt /\
            tt - &2 * delta * tt <= t /\
            c <= delta /\ &0 < c * tt /\ c <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_gaussian_window] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < tt` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN EXISTS_TAC `c:real` THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `c <= delta` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `delta pow 2 / &10 pow 12` THEN
    MP_TAC(SPECL [`delta:real`; `&1 - delta`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&1 / &1000 - delta`; `tt:real`] REAL_LE_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Truncation in prime-log space.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_DENSITY_TAIL = prove
 (`!delta c tt t x.
        rh_primes_gaussian_window delta c tt t /\
        delta * tt / &20000 <= abs(x - t)
        ==> rh_primes_gaussian_density (c * tt) (x - t) <=
            exp(--x) * rh_primes_gaussian_err delta tt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRIMES_GAUSSIAN_WINDOW_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_gaussian_window]) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(--((x - t) pow 2) / (&2 * (c * tt)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRIMES_GAUSSIAN_DENSITY_LE_EXP THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_primes_gaussian_err; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE;
    REAL_LE_LDIV_EQ; REAL_ARITH `&0 < a ==> &0 < &2 * a`] THEN
  SUBGOAL_THEN `&32 * c * tt pow 2 <= (x - t) pow 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `delta * tt / &20000`; `abs(x - t)`] REAL_POW_LE2) THEN
    REWRITE_TAC[REAL_POW2_ABS] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`c:real`; `delta pow 2 / &10 pow 12`; `tt pow 2`] REAL_LE_RMUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPEC `x - t - &2 * c * tt` REAL_LE_POW_2) THEN
  MP_TAC(SPECL [`c * tt:real`; `t:real`; `&3 / &2 * tt`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`c:real`; `&1`; `c * tt pow 2`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`delta:real`; `c * tt pow 2`] REAL_LE_MUL) THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The kernel near the left edge and high up.                                *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_WINDOW_LEFT = prove
 (`!delta c tt t z.
        rh_primes_gaussian_window delta c tt t /\
        &1 / &2 <= Re z /\ Re z <= &1 / &2 + delta
        ==> norm(rh_primes_gaussian_kernel (c * tt) t z) <=
            rh_primes_gaussian_err delta tt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRIMES_GAUSSIAN_WINDOW_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_gaussian_window]) THEN
  REWRITE_TAC[RH_PRIMES_GAUSSIAN_NORM_KERNEL; rh_primes_gaussian_err;
              REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `(Re z - &1) pow 2 - Im z pow 2 <= &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2 - Re z`; `Re z`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c * tt:real`; `(Re z - &1) pow 2 - Im z pow 2`; `&1`]
    REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`c:real`; `delta:real`; `tt:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`Re z`; `&1 / &2 + delta`; `t:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`delta:real`; `t:real`; `&3 / &2 * tt`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[]);;

let RH_PRIMES_GAUSSIAN_WINDOW_HIGH = prove
 (`!delta c tt t z.
        rh_primes_gaussian_window delta c tt t /\
        &1 / &2 <= Re z /\ Re z <= &2 /\ &32 <= c * Im z pow 2
        ==> norm(rh_primes_gaussian_kernel (c * tt) t z) <=
            rh_primes_gaussian_err delta tt * exp(--(&1 / &2) * Im z pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRIMES_GAUSSIAN_WINDOW_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_gaussian_window]) THEN
  REWRITE_TAC[RH_PRIMES_GAUSSIAN_NORM_KERNEL; rh_primes_gaussian_err;
              GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `(Re z - &1) pow 2 <= &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2 - Re z`; `Re z`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c * tt:real`; `(Re z - &1) pow 2`; `&1`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`c:real`; `delta:real`; `tt:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`Re z`; `&2`; `t:real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`&2`; `c * tt:real`; `Im z pow 2`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`&32`; `c * Im z pow 2`; `tt:real`] REAL_LE_RMUL) THEN
  ASM_SMT_TAC[]);;
