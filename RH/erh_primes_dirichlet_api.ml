(* ========================================================================= *)
(* Lemmas for the analytic interface rh_primes_has_residues w r of           *)
(* RH/rh_primes_dirichlet.ml (there is no K = Q version of this file):       *)
(* linearity (zero, add, mul, finite sums), changing finitely many           *)
(* coefficients, the residue limit, meromorphy, uniqueness of the residue    *)
(* function, finiteness of the poles in compact parts of the half-plane      *)
(* Re z > 1/2, conjugation symmetry, and the conjugation symmetry of the     *)
(* residues of a real weight (ERH_PRIMES_PRIME_ANALYTIC_CONJ).               *)
(*                                                                           *)
(* Encodings:                                                                *)
(*  - Weights on the primes are functions num->complex used at primes only   *)
(*    (as in RH/rh_primes_dirichlet.ml); that w and w' differ at finitely    *)
(*    many primes is FINITE of the set of primes p with w p <> w' p.         *)
(*  - Finite sums are vsum over a FINITE set t of any type A.                *)
(*  - The residue limit is the HOL limit at z, which excludes the point z    *)
(*    itself.                                                                *)
(*  - Meromorphy at z is written out: some power (s - z) pow n times f s     *)
(*    is analytic at z (no new constant).                                    *)
(*  - Finiteness of the poles in a compact s is FINITE of s INTER the set    *)
(*    of z with r z <> 0.                                                    *)
(*  - The function is named f (F is a HOL constant).                         *)
(*  - Auxiliary lemmas: ERH_PRIMES_DIRICHLET_API_ENTIRE, _REGULAR,           *)
(*    _ISOLATED, _ISOLATED2 (ERH_PRIMES_HAS_RESIDUES_UNIQUE is proved by     *)
(*    isolation of the poles, COUNTABLE_ISOLATED_SET,                        *)
(*    CONNECTED_OPEN_DIFF_COUNTABLE and ANALYTIC_CONTINUATION),              *)
(*    ERH_PRIMES_DIRICHLET_API_CNJ_CNJ.                                      *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_primes_dirichlet.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Linearity (zero, add, mul, finite sums).                                  *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_HAS_RESIDUES_ZERO = prove
 (`rh_primes_has_residues (\p. Cx(&0)) (\z. Cx(&0))`,
  REWRITE_TAC[rh_primes_has_residues] THEN EXISTS_TAC `\s:complex. Cx(&0)` THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; ANALYTIC_ON_CONST;
    GSYM COMPLEX_VEC_0; SERIES_0]);;

let ERH_PRIMES_HAS_RESIDUES_ADD = prove
 (`!(w:num->complex) (w':num->complex) (r:complex->complex)
    (r':complex->complex).
        rh_primes_has_residues w r /\ rh_primes_has_residues w' r'
        ==> rh_primes_has_residues (\p. w p + w' p) (\z. r z + r' z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_has_residues] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `f':complex->complex` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\s:complex. (f:complex->complex) s + f' s` THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `(\s. ((f:complex->complex) s + f' s) -
           ((r:complex->complex) z + r' z) / (s - z)) =
      (\s. (f s - r z / (s - z)) + (f' s - r' z / (s - z)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; complex_div] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC ANALYTIC_ON_ADD THEN ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_RDISTRIB; SERIES_ADD]]);;

let ERH_PRIMES_HAS_RESIDUES_MUL = prove
 (`!(w:num->complex) (r:complex->complex) (c:complex).
        rh_primes_has_residues w r
        ==> rh_primes_has_residues (\p. c * w p) (\z. c * r z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_has_residues] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\s:complex. c * (f:complex->complex) s` THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `(\s. c * (f:complex->complex) s -
           (c * (r:complex->complex) z) / (s - z)) =
      (\s. c * (f s - r z / (s - z)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; complex_div] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC ANALYTIC_ON_MUL THEN ASM_SIMP_TAC[ANALYTIC_ON_CONST]];
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]]);;

let ERH_PRIMES_HAS_RESIDUES_SUM = prove
 (`!(t:A->bool) (w:A->num->complex) (r:A->complex->complex).
        FINITE t /\ (!i. i IN t ==> rh_primes_has_residues (w i) (r i))
        ==> rh_primes_has_residues (\p. vsum t (\i. w i p))
                                   (\z. vsum t (\i. r i z))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; COMPLEX_VEC_0;
    ERH_PRIMES_HAS_RESIDUES_ZERO; ERH_PRIMES_HAS_RESIDUES_ADD; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Changing finitely many coefficients adds an entire function.              *)
(* ------------------------------------------------------------------------- *)

(* Internal: an entire function is analytic at every point.                  *)

let ERH_PRIMES_DIRICHLET_API_ENTIRE = prove
 (`!(f:complex->complex) z.
        (!x. f complex_differentiable at x) ==> f analytic_on {z}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
  EXISTS_TAC `(:complex)` THEN ASM_SMT_TAC[ANALYTIC_ON_OPEN;
    OPEN_UNIV; HOLOMORPHIC_ON_OPEN; complex_differentiable]);;

let ERH_PRIMES_HAS_RESIDUES_CONGR_COFINITE = prove
 (`!(w:num->complex) (w':num->complex) (r:complex->complex).
        rh_primes_has_residues w r /\
        FINITE {p | prime p /\ ~(w p = w' p)}
        ==> rh_primes_has_residues w' r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_has_residues] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC
   `\s. (f:complex->complex) s +
        vsum {p | prime p /\ ~((w:num->complex) p = w' p)}
             (\p. (w' p - w p) * cexp((Cx(&1) - s) * Cx(log(&p))))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o ABS_CONV)
     [COMPLEX_RING `(a + b) - c:complex = (a - c) + b`] THEN
    MATCH_MP_TAC ANALYTIC_ON_ADD THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ANALYTIC_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ERH_PRIMES_DIRICHLET_API_ENTIRE THEN
    GEN_TAC THEN COMPLEX_DIFFERENTIABLE_TAC;
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(\p. (w':num->complex) p * cexp((Cx(&1) - z) * Cx(log(&p)))) =
      (\p. (w:num->complex) p * cexp((Cx(&1) - z) * Cx(log(&p))) +
           (w' p - w p) * cexp((Cx(&1) - z) * Cx(log(&p))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC SERIES_ADD THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`\p. ((w':num->complex) p - w p) * cexp((Cx(&1) - z) * Cx(log(&p)))`;
      `{p | prime p /\ ~((w:num->complex) p = w' p)}`; `{p:num | prime p}`]
     SERIES_FINITE_SUPPORT) THEN
    SUBGOAL_THEN
     `{p | prime p /\ ~((w:num->complex) p = w' p)} INTER {p:num | prime p} =
      {p | prime p /\ ~(w p = w' p)}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO;
      COMPLEX_VEC_0]]);;

(* The residue as a limit.                                                   *)
(* The residue as a limit, and meromorphy.                                   *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_HAS_RESIDUES_TENDSTO_RESIDUE = prove
 (`!(f:complex->complex) (z:complex) (c:complex).
        (\s. f s - c / (s - z)) analytic_on {z}
        ==> ((\s. (s - z) * f s) --> c) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s. (f:complex->complex) s - c / (s - z)`; `{z:complex}`;
                 `z:complex`] ANALYTIC_ON_IMP_DIFFERENTIABLE_AT) THEN
  ASM_REWRITE_TAC[IN_SING] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT) THEN
  REWRITE_TAC[CONTINUOUS_AT] THEN DISCH_TAC THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC `\s. (s - z) * ((f:complex->complex) s - c / (s - z)) + c` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN REWRITE_TAC[GSYM DIST_NZ] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(s:complex = z)` THEN CONV_TAC COMPLEX_FIELD;
    SUBGOAL_THEN
     `((\s. (s - z) * ((f:complex->complex) s - c / (s - z)) + c) -->
       (z - z) * (f z - c / (z - z)) + c) (at z)`
    MP_TAC THENL
     [ASM_SIMP_TAC[LIM_ADD; LIM_CONST; LIM_COMPLEX_MUL; LIM_SUB; LIM_AT_ID];
      REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the residue function.                                       *)
(* ------------------------------------------------------------------------- *)

(* Auxiliary: regularity where the residue vanishes; the poles are isolated  *)
(* in the half-plane (for one and for two residue functions).                *)

let ERH_PRIMES_DIRICHLET_API_REGULAR = prove
 (`!(f:complex->complex) (r:complex->complex) (y:complex).
        (!z. &1 / &2 < Re z ==> (\s. f s - r z / (s - z)) analytic_on {z}) /\
        &1 / &2 < Re y /\ r y = Cx(&0)
        ==> f complex_differentiable at y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:complex`) THEN
  ASM_SMT_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
    ANALYTIC_ON_IMP_DIFFERENTIABLE_AT; IN_SING]);;

let ERH_PRIMES_DIRICHLET_API_ISOLATED = prove
 (`!(f:complex->complex) (r:complex->complex) (z0:complex).
        (!z. &1 / &2 < Re z ==> (\s. f s - r z / (s - z)) analytic_on {z}) /\
        &1 / &2 < Re z0
        ==> ?e. &0 < e /\ ball(z0,e) SUBSET {z | &1 / &2 < Re z} /\
                !z. z IN ball(z0,e) /\ ~(z = z0)
                    ==> r z = Cx(&0) /\ f complex_differentiable at z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. (f:complex->complex) s - (r:complex->complex) z0 / (s - z0))
    analytic_on {z0}`
  MP_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[ANALYTIC_AT_BALL]] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `&1 / &2` OPEN_HALFSPACE_RE_GT) THEN
  REWRITE_TAC[OPEN_CONTAINS_BALL; real_gt] THEN
  DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min e1 e2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  SUBGOAL_THEN
   `ball(z0:complex,min e1 e2) SUBSET ball(z0,e1) /\
    ball(z0,min e1 e2) SUBSET ball(z0,e2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_BALL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) complex_differentiable at z`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\s. ((f:complex->complex) s - (r:complex->complex) z0 / (s - z0)) +
           r z0 / (s - z0)) complex_differentiable at z`
    MP_TAC THENL
     [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_ADD THEN CONJ_TAC THENL
       [ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_BALL];
        COMPLEX_DIFFERENTIABLE_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_SUB_0]];
      REWRITE_TAC[COMPLEX_SUB_ADD; ETA_AX]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `&1 / &2 < Re z` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `at(z:complex)` LIM_UNIQUE) THEN
  EXISTS_TAC `\s. (s - z) * (f:complex->complex) s` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ERH_PRIMES_HAS_RESIDUES_TENDSTO_RESIDUE THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `Cx(&0) = (z - z) * (f:complex->complex) z` SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO]; ALL_TAC] THEN
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_AT_ID; LIM_CONST];
      ASM_SIMP_TAC[GSYM CONTINUOUS_AT;
        COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT]]]);;

let ERH_PRIMES_DIRICHLET_API_ISOLATED2 = prove
 (`!(f:complex->complex) (r:complex->complex) (f':complex->complex)
    (r':complex->complex) (y:complex).
        (!z. &1 / &2 < Re z ==> (\s. f s - r z / (s - z)) analytic_on {z}) /\
        (!z. &1 / &2 < Re z ==> (\s. f' s - r' z / (s - z)) analytic_on {z}) /\
        &1 / &2 < Re y
        ==> ?e. &0 < e /\
                !x. x IN ball(y,e) /\ ~(x = y)
                    ==> &1 / &2 < Re x /\
                        r x = Cx(&0) /\ r' x = Cx(&0) /\
                        f complex_differentiable at x /\
                        f' complex_differentiable at x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `r:complex->complex`; `y:complex`]
    ERH_PRIMES_DIRICHLET_API_ISOLATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f':complex->complex`; `r':complex->complex`; `y:complex`]
    ERH_PRIMES_DIRICHLET_API_ISOLATED) THEN
  ASM_SMT_TAC[IN_BALL]);;

let ERH_PRIMES_HAS_RESIDUES_UNIQUE = prove
 (`!(w:num->complex) (r:complex->complex) (r':complex->complex) (z:complex).
        rh_primes_has_residues w r /\ rh_primes_has_residues w r' /\
        &1 / &2 < Re z
        ==> r z = r' z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_has_residues] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `f':complex->complex` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `COUNTABLE {x:complex | &1 / &2 < Re x /\
                           ~((r:complex->complex) x = Cx(&0) /\
                             (r':complex->complex) x = Cx(&0))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COUNTABLE_ISOLATED_SET THEN
    X_GEN_TAC `a:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `r:complex->complex`;
                   `f':complex->complex`; `r':complex->complex`; `a:complex`]
      ERH_PRIMES_DIRICHLET_API_ISOLATED2) THEN
    ASM_SMT_TAC[LIMPT_APPROACHABLE; IN_BALL; DIST_SYM];
    ALL_TAC] THEN
  ABBREV_TAC
   `U = {x:complex | &1 / &2 < Re x /\ (r:complex->complex) x = Cx(&0) /\
                     (r':complex->complex) x = Cx(&0)}` THEN
  SUBGOAL_THEN
   `!x. x IN U <=> &1 / &2 < Re x /\ (r:complex->complex) x = Cx(&0) /\
                   (r':complex->complex) x = Cx(&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `open(U:complex->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[OPEN_CONTAINS_BALL; SUBSET] THEN X_GEN_TAC `y:complex` THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL ERH_PRIMES_DIRICHLET_API_ISOLATED2) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `connected(U:complex->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `U = {x | &1 / &2 < Re x} DIFF
          {x | &1 / &2 < Re x /\
               ~((r:complex->complex) x = Cx(&0) /\
                 (r':complex->complex) x = Cx(&0))}`
    SUBST1_TAC THENL [EXPAND_TAC "U" THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CONNECTED_OPEN_DIFF_COUNTABLE THEN
    ASM_REWRITE_TAC[DIMINDEX_2; LE_REFL;
      REWRITE_RULE[real_gt] OPEN_HALFSPACE_RE_GT] THEN
    MATCH_MP_TAC CONVEX_CONNECTED THEN
    REWRITE_TAC[REWRITE_RULE[real_gt] CONVEX_HALFSPACE_RE_GT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN U ==> (f:complex->complex) x = (f':complex->complex) x`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!x. x IN ball(Cx(&2),&1 / &2) ==> &1 < Re x`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_BALL; dist; COMPLEX_NORM_GE_RE_IM; RE_SUB; RE_CX];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\s. (f:complex->complex) s - (f':complex->complex) s`;
      `U:complex->bool`; `ball(Cx(&2),&1 / &2)`; `Cx(&2)`]
      ANALYTIC_CONTINUATION) THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LIMPT_BALL; CENTRE_IN_CBALL; SUBSET; RE_CX] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN; GSYM complex_differentiable] THEN
      ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_SUB;
        ERH_PRIMES_DIRICHLET_API_REGULAR];
      ASM_SMT_TAC[SERIES_UNIQUE; RE_CX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `r:complex->complex`;
                 `f':complex->complex`; `r':complex->complex`; `z:complex`]
    ERH_PRIMES_DIRICHLET_API_ISOLATED2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPEC `at(z:complex)` LIM_UNIQUE) THEN
  EXISTS_TAC `\s. (s - z) * (f:complex->complex) s` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ERH_PRIMES_HAS_RESIDUES_TENDSTO_RESIDUE THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    EXISTS_TAC `\s. (s - z) * (f':complex->complex) s` THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_BALL; DIST_NZ; DIST_SYM];
      ASM_SIMP_TAC[ERH_PRIMES_HAS_RESIDUES_TENDSTO_RESIDUE]]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many poles in any compact part of the half-plane.                *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_HAS_RESIDUES_FINITE = prove
 (`!(w:num->complex) (r:complex->complex) (s:complex->bool).
        rh_primes_has_residues w r /\ compact s /\
        (!z. z IN s ==> &1 / &2 < Re z)
        ==> FINITE (s INTER {z | ~(r z = Cx(&0))})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_has_residues] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(MESON[INFINITE]
   `!t:complex->bool. (INFINITE t ==> F) ==> FINITE t`) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [COMPACT_EQ_BOLZANO_WEIERSTRASS]) THEN
  DISCH_THEN(MP_TAC o
    SPEC `s INTER {z | ~((r:complex->complex) z = Cx(&0))}`) THEN
  ASM_REWRITE_TAC[INTER_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `r:complex->complex`; `y:complex`]
    ERH_PRIMES_DIRICHLET_API_ISOLATED) THEN
  ASM_SMT_TAC[LIMPT_APPROACHABLE; IN_BALL; DIST_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation.                                                              *)
(* ------------------------------------------------------------------------- *)

(* Internal: the derivative of the reflected function cnj o f o cnj.         *)

let ERH_PRIMES_DIRICHLET_API_CNJ_CNJ = prove
 (`!(f:complex->complex) f' z.
        (f has_complex_derivative f') (at(cnj z))
        ==> ((\z. cnj(f(cnj z))) has_complex_derivative cnj f') (at z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_AT; LIM_AT] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM FORALL_CNJ] THEN
  REWRITE_TAC[dist; GSYM CNJ_SUB] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM COMPLEX_NORM_CNJ] THEN
  REWRITE_TAC[CNJ_SUB; CNJ_DIV; CNJ_CNJ]);;

let ERH_PRIMES_HAS_RESIDUES_CONJUGATE = prove
 (`!(w:num->complex) (r:complex->complex).
        rh_primes_has_residues w r
        ==> rh_primes_has_residues (\p. cnj(w p)) (\z. cnj(r(cnj z)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_has_residues] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\s. cnj((f:complex->complex)(cnj s))` THEN REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `(\s. (f:complex->complex) s - (r:complex->complex)(cnj z) / (s - cnj z))
      analytic_on {cnj z}`
    MP_TAC THENL [ASM_SIMP_TAC[RE_CNJ]; ALL_TAC] THEN
    REWRITE_TAC[ANALYTIC_AT_BALL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL] THEN
    X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\s. (f:complex->complex) s - (r:complex->complex)(cnj z) / (s - cnj z)`;
      `ball(cnj z,e)`; `cnj y`] HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT) THEN
    ASM_REWRITE_TAC[OPEN_BALL] THEN ANTS_TAC THENL
     [UNDISCH_TAC `(y:complex) IN ball(z,e)` THEN
      REWRITE_TAC[IN_BALL; dist; GSYM CNJ_SUB; COMPLEX_NORM_CNJ];
      ALL_TAC] THEN
    REWRITE_TAC[complex_differentiable] THEN
    DISCH_THEN(X_CHOOSE_THEN `g':complex` ASSUME_TAC) THEN
    EXISTS_TAC `cnj g'` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ERH_PRIMES_DIRICHLET_API_CNJ_CNJ) THEN
    ASM_SIMP_TAC[CNJ_SUB; CNJ_DIV; CNJ_CNJ];
    FIRST_X_ASSUM(MP_TAC o SPEC `cnj z`) THEN ASM_REWRITE_TAC[RE_CNJ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[CNJ_CX] THEN
    FIRST_X_ASSUM(MP_TAC o ONCE_REWRITE_RULE[GSYM SUMS_CNJ]) THEN
    ASM_SIMP_TAC[CNJ_MUL; CNJ_CEXP; CNJ_SUB; CNJ_CX; CNJ_CNJ]]);;

let ERH_PRIMES_PRIME_ANALYTIC_CONJ = prove
 (`!(w:num->real) (r:complex->complex) (d:num) (z:complex).
        rh_primes_prime_analytic w r d /\ &1 / &2 < Re z
        ==> r(cnj z) = cnj(r z)`,
  REWRITE_TAC[rh_primes_prime_analytic] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_PRIMES_HAS_RESIDUES_CONJUGATE) THEN
  REWRITE_TAC[CNJ_CX] THEN
  ASM_SMT_TAC[ERH_PRIMES_HAS_RESIDUES_UNIQUE; CNJ_CNJ]);;
