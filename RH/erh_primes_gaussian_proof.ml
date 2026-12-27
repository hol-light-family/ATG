(* ========================================================================= *)
(* The Gaussian finite-height explicit formula                               *)
(* (ERH_PRIMES_GAUSSIAN_EXPLICIT) for a finite family of prime weights w g   *)
(* with residue functions r g, each with the analytic properties             *)
(* rh_primes_prime_analytic (w g) (r g) d of RH/rh_primes_dirichlet.ml:      *)
(* choose one rectangle around the pole using only the local finiteness of   *)
(* the poles of the family (ERH_PRIMES_HAS_RESIDUES_FINITE), check the good  *)
(* box for each member and apply the smoothed contour estimate               *)
(* RH_PRIMES_GAUSSIAN_GOOD_BOX_SMOOTHED of                                   *)
(* RH/rh_primes_gaussian_smoothing.ml to each member. This is the general    *)
(* version of RH/rh_primes_gaussian_proof.ml.                                *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The index set is a FINITE carrier set G:A->bool; the hypotheses are    *)
(*    stated for g IN G.                                                     *)
(*  - ERH_PRIMES_GAUSSIAN_AVOID and ERH_PRIMES_GAUSSIAN_RECTANGLE stand at   *)
(*    the end of RH/rh_primes_gaussian_smoothing.ml, where the K = Q file    *)
(*    reaches them too; the second is stated for any set s of poles that     *)
(*    is finite in every compact part of the half-plane Re z > 1/2;          *)
(*    ERH_PRIMES_GAUSSIAN_EXISTS_GOOD_BOX has the pole set                   *)
(*    Cx(&1) INSERT S (the function D is the continuation of                 *)
(*    rh_primes_has_residues).                                               *)
(*  - Internal lemmas (re-derived here; this file does not load the K = Q    *)
(*    file RH/rh_primes_gaussian_proof.ml):                                  *)
(*    ERH_PRIMES_GAUSSIAN_KERNEL_SPEC_FORM,                                  *)
(*    ERH_PRIMES_GAUSSIAN_RE_MUL_CX_RIGHT,                                   *)
(*    ERH_PRIMES_GAUSSIAN_LOG_SUMMABLE (log n / n^2 is summable) and         *)
(*    ERH_PRIMES_GAUSSIAN_MASS_SUMMABLE (the summability hypothesis of the   *)
(*    reused Mellin and contour lemmas, from rh_primes_prime_analytic).      *)
(*  - The pole set S is a set with FINITE S; membership in open and closed   *)
(*    intervals is written with strict and non-strict inequalities.          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_dirichlet.ml";;
needs "RH/erh_primes_dirichlet_api.ml";;
needs "RH/rh_primes_gaussian_smoothing.ml";;
needs "RH/erh_primes_gaussian_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal helpers: the kernel in the form of the specification, real       *)
(* parts, and the absolute summability of the weights on the line Re z = 2   *)
(* (sum of log p / p^2).                                                     *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_GAUSSIAN_KERNEL_SPEC_FORM = prove
 (`!c tt u z. rh_primes_gaussian_kernel (c * tt) (tt - u) z =
              cexp((z - Cx(&1)) * (Cx tt - Cx u) +
                   Cx c * Cx tt / Cx(&2) * (z - Cx(&1)) pow 2)`,
  REWRITE_TAC[rh_primes_gaussian_kernel; CX_SUB; CX_MUL] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD);;

let ERH_PRIMES_GAUSSIAN_RE_MUL_CX_RIGHT = prove
 (`!z x. Re(z * Cx x) = x * Re z`,
  REWRITE_TAC[RE_MUL_CX; REAL_MUL_SYM]);;

let ERH_PRIMES_GAUSSIAN_LOG_SUMMABLE = prove
 (`real_summable (from 1) (\n. log(&n) / &n pow 2)`,
  REWRITE_TAC[REAL_SUMMABLE_COMPLEX; o_DEF] THEN
  MP_TAC(ISPECL [`\n. Cx(log(&n))`; `&1`; `1`; `Cx(&2)`]
    DSERIES_ABS_SUMMABLE) THEN
  ASM_SMT_TAC[RE_CX; COMPLEX_NORM_CX; LOG_POS;
    SUMMABLE_EQ; CPOW_N; CX_DIV; CX_POW]);;

let ERH_PRIMES_GAUSSIAN_MASS_SUMMABLE = prove
 (`!(w:num->real) (r:complex->complex) (d:num).
        rh_primes_prime_analytic w r d
        ==> real_summable {p | prime p} (\p. abs(w p) * exp(--log(&p)))`,
  REWRITE_TAC[rh_primes_prime_analytic] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. log(&n) / &n pow 2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_SUBSET THEN EXISTS_TAC `from 1` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_FROM; IN_ELIM_THM] THEN
      MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    ASM_SMT_TAC[ERH_PRIMES_GAUSSIAN_LOG_SUMMABLE; REAL_LE_DIV; REAL_POW_LE;
      LOG_POS];
    ALL_TAC] THEN
  EXISTS_TAC `0` THEN REWRITE_TAC[IN_ELIM_THM; GE; LE_0] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 <= (&p:real)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_GE_2; REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (w:num->real) p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `exp(--log(&p)) = inv(&p)` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_NEG; EXP_LOG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  SUBGOAL_THEN `log(&p) / &p pow 2 = (log(&p) / &p) * inv(&p)` SUBST1_TAC THENL
   [UNDISCH_TAC `&2 <= (&p:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The good box for one member of the family.                                *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_GAUSSIAN_EXISTS_GOOD_BOX = prove
 (`!(w:num->real) (r:complex->complex) (d:num) (delta:real) (c:real)
    (a:real) (H:real) (S:complex->bool).
        rh_primes_prime_analytic w r d /\ delta < &1 / &1000 /\
        &1 / &2 < a /\ a < &1 / &2 + delta /\ &0 < H /\
        &32 <= c * H pow 2 /\ FINITE S /\
        (!z. z IN S ==> a < Re z /\ Re z < &1 /\ abs(Im z) < H) /\
        (!z. a <= Re z /\ Re z < &1 /\ abs(Im z) <= H /\ ~(r z = Cx(&0))
             ==> z IN S)
        ==> ?D. rh_primes_gaussian_at_two D w /\
                rh_primes_gaussian_good_box D r (Cx(&1) INSERT S) delta c a H`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_primes_prime_analytic; rh_primes_has_residues] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `D:complex->complex` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC)
   STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `D:complex->complex` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_primes_gaussian_at_two];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_primes_gaussian_good_box; FINITE_INSERT; FORALL_IN_INSERT;
    RE_CX; IM_CX; IN_INSERT; DE_MORGAN_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[];
    ASM_SMT_TAC[ERH_PRIMES_DIRICHLET_API_REGULAR];
    MATCH_MP_TAC ERH_PRIMES_HAS_RESIDUES_TENDSTO_RESIDUE THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[ERH_PRIMES_HAS_RESIDUES_TENDSTO_RESIDUE]]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian finite-height explicit formula for a finite family.          *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_GAUSSIAN_EXPLICIT = prove
 (`!(G:A->bool) (w:A->num->real) (r:A->complex->complex) (d:num).
        FINITE G /\
        (!g. g IN G ==> rh_primes_prime_analytic (w g) (r g) d)
        ==> erh_primes_gaussian_explicit G w r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[erh_primes_gaussian_explicit] THEN
  X_GEN_TAC `delta:real` THEN STRIP_TAC THEN
  X_GEN_TAC `rho:complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g0:A` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `delta pow 2 / &10 pow 12` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  X_GEN_TAC `c:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{z | ?g. (g:A) IN G /\ ~((r:A->complex->complex) g z = Cx(&0))}`;
    `rho:complex`; `delta:real`; `c:real`] ERH_PRIMES_GAUSSIAN_RECTANGLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:complex->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\g. k INTER {z | ~((r:A->complex->complex) g z = Cx(&0))})
                    (G:A->bool))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[ERH_PRIMES_HAS_RESIDUES_FINITE; rh_primes_prime_analytic];
      ASM_SIMP_TAC[SUBSET; UNIONS_IMAGE; IN_INTER; IN_ELIM_THM]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `H:real`
    (X_CHOOSE_THEN `S:complex->bool` STRIP_ASSUME_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  EXISTS_TAC `S:complex->bool` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[RE_CNJ; IM_CNJ; ERH_PRIMES_PRIME_ANALYTIC_CONJ;
      CNJ_EQ_0];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  EXISTS_TAC `rh_primes_gaussian_interval_factor b` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_NE_ZERO];
    REWRITE_TAC[RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_CNJ];
    ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN G
        ==> ?T0. !tt. T0 <= tt
                ==> !u R. abs u <= delta * tt /\ delta * tt / &10000 <= R
                    ==> sum (Cx(&1) INSERT S)
                          (\z. Re((r:A->complex->complex) g z *
                                  rh_primes_gaussian_interval_factor b z *
                                  rh_primes_gaussian_kernel (c * tt) (tt - u) z)) -
                        exp((--(&1) / &2 + &5 * delta) * tt) <=
                        sum {p | prime p /\ abs(log(&p) - tt + u) <= R}
                            (\p. (w:A->num->real) g p *
                                 rh_primes_gaussian_weight b (c * tt)
                                   (log(&p) - tt + u))`
  MP_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `rh_primes_prime_analytic ((w:A->num->real) g)
                    ((r:A->complex->complex) g) d` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC_ALL o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] ERH_PRIMES_GAUSSIAN_EXISTS_GOOD_BOX)) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `D:complex->complex` STRIP_ASSUME_TAC)] THEN
    MATCH_MP_TAC RH_PRIMES_GAUSSIAN_GOOD_BOX_SMOOTHED THEN
    MAP_EVERY EXISTS_TAC [`D:complex->complex`; `a:real`; `H:real`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; ETA_AX] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ERH_PRIMES_GAUSSIAN_MASS_SUMMABLE);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `T0:A->real` (LABEL_TAC "T0")) THEN
  MP_TAC(ISPECL [`T0:A->real`; `G:A->bool`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `T1:real`) THEN
  EXISTS_TAC `max T1 (inv c)` THEN X_GEN_TAC `tt:real` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= c * tt` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_MUL_RINV]; ALL_TAC] THEN
  EXISTS_TAC `rh_primes_gaussian_weight b (c * tt)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_WEIGHT_NONNEG];
    REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`b:real`; `c * tt:real`; `x:real`; `y:real`]
      RH_PRIMES_GAUSSIAN_WEIGHT_LIPSCHITZ) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    REPEAT GEN_TAC THEN MATCH_MP_TAC RH_PRIMES_GAUSSIAN_WEIGHT_PERIODIC_SUM THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "T0" (MP_TAC o SPEC `g:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `tt:real`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:real`; `R:real`]) THEN ASM_SIMP_TAC[SUM_CLAUSES;
    RE_CX; RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_ONE; RH_PRIMES_GAUSSIAN_KERNEL_ONE;
    COMPLEX_MUL_RID] THEN
  REWRITE_TAC[ERH_PRIMES_GAUSSIAN_KERNEL_SPEC_FORM;
              ERH_PRIMES_GAUSSIAN_RE_MUL_CX_RIGHT] THEN
  REAL_ARITH_TAC);;
