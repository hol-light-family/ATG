(* ========================================================================= *)
(* Inner product rigidity.  The limiting cost inequality of two shifted      *)
(* crossing placements forces the parallelogram law for a seminorm on        *)
(* real^N, hence the seminorm comes from an inner product.                   *)
(*                                                                           *)
(*   tr_shared_spectral_books_shifted_crossing_cost nrm                      *)
(*                     the limiting cost inequality, for a function          *)
(*                     nrm:real^N->real in place of the norm                 *)
(*                                                                           *)
(* Main result:                                                              *)
(* TR_SHARED_SPECTRAL_BOOKS_SHIFTED_CROSSING_COST_INNER_PRODUCT_SPACE        *)
(* (nrm x = norm(l x) for a linear map l).                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The space is real^N with a function nrm:real^N->real, and the          *)
(*    hypothesis is only that nrm is a seminorm                              *)
(*    (tr_shared_spectral_books_seminorm of                                  *)
(*    Tensor/tr_shared_spectral_books_sector.ml; a norm is a seminorm).  The *)
(*    result is applied to the seminorm of a sector in                       *)
(*    Tensor/tr_tensor_wire_geometry_comparison.ml; no quotient by the       *)
(*    kernel of the seminorm is needed.                                      *)
(*  - That nrm comes from an inner product is stated as: nrm x = norm(l x)   *)
(*    for a linear map l:real^N->real^N.  The inner product is then the dot  *)
(*    product of l x and l y.                                                *)
(*                                                                           *)
(* Proof.  Rademacher (RADEMACHER_UNIV) gives a dense set of                 *)
(* differentiability points of nrm, hence derivatives at unit vectors that   *)
(* nearly norm a given vector (TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_NORMING);   *)
(* at two smooth unit vectors the cost inequality gives the crossing-dual    *)
(* bound (_RIGIDITY_SMOOTH_DUAL).  A direct primal argument with nearly      *)
(* norming derivatives gives the parallelogram inequality                    *)
(* (_RIGIDITY_PRIMAL_LE), hence the law (_RIGIDITY_PARALLELOGRAM_LAW).  The  *)
(* Jordan-von Neumann step TR_SHARED_SPECTRAL_BOOKS_JORDAN_VON_NEUMANN (a    *)
(* seminorm on real^N satisfying the parallelogram law is norm(l x) for a    *)
(* linear map l) uses POSITIVE_SEMIDEFINITE_COVARIANCE_EQ.                   *)
(*                                                                           *)
(* Arithmetic: real and real^N. The file sets prioritize_real() in its       *)
(* preamble and annotates the types of its numeric variables anyway.         *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_shared_spectral_books_sector.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The limiting cost inequality for two shifted crossing factorizations,     *)
(* with arbitrary centers p and m on the cuts.                               *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_shifted_crossing_cost = new_definition
 `tr_shared_spectral_books_shifted_crossing_cost (nrm:real^N->real) <=>
        !x y t u d p m.
          nrm x = &1 /\ nrm y = &1 /\ &0 < t /\ &0 < u /\
          --(t pow 2 + u pow 2) < d /\ d < t pow 2 + u pow 2
          ==> t + u <=
              max (t * nrm(x - p) + u * nrm(y - p) +
                   nrm p * sqrt(t pow 2 + u pow 2 + d))
                  (t * nrm(x - m) + u * nrm(--y - m) +
                   nrm m * sqrt(t pow 2 + u pow 2 - d))`;;

(* ------------------------------------------------------------------------- *)
(* The two crossed placements force the seminorm to come from an inner       *)
(* product.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC = prove
 (`!nrm:real^N->real.
        tr_shared_spectral_books_seminorm nrm
        ==> nrm(vec 0) = &0 /\ (!x. nrm(--x) = nrm x) /\ (!x. &0 <= nrm x) /\
            (!x y. nrm(x - y) = nrm(y - x)) /\
            (!x y. abs(nrm x - nrm y) <= nrm(x - y))`,
  GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_seminorm] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(nrm:real^N->real)(vec 0) = &0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`&0`; `vec 0:real^N`]) THEN
    REWRITE_TAC[VECTOR_MUL_LZERO; REAL_ABS_0; REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^N. (nrm:real^N->real)(--x) = nrm x` ASSUME_TAC THENL
   [ASM_SMT_TAC[VECTOR_MUL_LNEG; VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^N. &0 <= (nrm:real^N->real) x` ASSUME_TAC THENL
   [ASM_SMT_TAC[VECTOR_ADD_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:real^N. (nrm:real^N->real)(x - y) = nrm(y - x)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [VECTOR_ARITH `x - y:real^N = --(y - x)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`x - y:real^N`; `y:real^N`]
   (ASSUME `!x y:real^N. (nrm:real^N->real)(x + y) <= nrm x + nrm y`)) THEN
  MP_TAC(SPECL [`y - x:real^N`; `x:real^N`]
   (ASSUME `!x y:real^N. (nrm:real^N->real)(x + y) <= nrm x + nrm y`)) THEN
  REWRITE_TAC[VECTOR_ARITH `(x - y) + y:real^N = x`] THEN
  ASM_SMT_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BOUND = prove
 (`!nrm:real^N->real.
        tr_shared_spectral_books_seminorm nrm
        ==> ?C. &0 < C /\ !x. nrm x <= C * norm x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_shared_spectral_books_seminorm]) THEN
  SUBGOAL_THEN
   `!s:num->bool f. FINITE s ==> (nrm:real^N->real)(vsum s f) <= sum s (\i. nrm((f:num->real^N) i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`s:num->bool`,`s:num->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[VSUM_CLAUSES; SUM_CLAUSES; REAL_LE_REFL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(nrm:real^N->real)((f:num->real^N) x) + nrm(vsum s f)` THEN
    ASM_REWRITE_TAC[REAL_LE_LADD];
    ALL_TAC] THEN
  EXISTS_TAC `sum(1..dimindex(:N)) (\i. (nrm:real^N->real)(basis i)) + &1` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE_NUMSEG];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^N` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:N)) (\i. (nrm:real^N->real)((x:real^N)$i % basis i))` THEN
  ASM_SIMP_TAC[FINITE_NUMSEG] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:N)) (\i. norm(x:real^N) * (nrm:real^N->real)(basis i))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE_NUMSEG; REAL_LE_RMUL; COMPONENT_LE_NORM];
    ASM_SMT_TAC[SUM_LMUL; NORM_POS_LE]]);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_NORM_LIFT_SUB = prove
 (`!a b (w:real^1). norm(lift a - lift b - w) = abs(a - b - drop w)`,
  REWRITE_TAC[NORM_1; DROP_SUB; LIFT_DROP]);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_DIR_LE = prove
 (`!(nrm:real^N->real) f' x z c.
        ((lift o nrm) has_derivative f') (at x) /\
        (?d. &0 < d /\ !e. &0 < e /\ e < d ==> nrm(x + e % z) <= nrm x + e * c)
        ==> drop(f' z) <= c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_DERIVATIVE_AT_ALT; o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "der"))
    (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  ONCE_REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ASM_CASES_TAC `z:real^N = vec 0` THENL
   [UNDISCH_TAC `c < drop((f':real^N->real^1) z)` THEN
    ASM_REWRITE_TAC[MATCH_MP LINEAR_0 (ASSUME `linear(f':real^N->real^1)`); DROP_VEC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d / &2`) THEN
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID] THEN
    SUBGOAL_THEN `d / &2 * c < &0` MP_TAC THENL
     [REWRITE_TAC[REAL_ARITH `x * c < &0 <=> &0 < x * --c`] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(z:real^N)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `g = drop((f':real^N->real^1) z) - c` THEN
  SUBGOAL_THEN `&0 < g` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "der" (MP_TAC o SPEC `g / (&2 * norm(z:real^N))`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `e = min d (k / norm(z:real^N)) / &2` THEN
  SUBGOAL_THEN `&0 < e /\ e < d /\ e * norm(z:real^N) < k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x + e % z:real^N`) THEN
  REWRITE_TAC[VECTOR_ARITH `(x + e % z) - x:real^N = e % z`] THEN
  ASM_SIMP_TAC[NORM_MUL; REAL_ARITH `&0 < e ==> abs e = e`;
               TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_NORM_LIFT_SUB;
               MATCH_MP LINEAR_CMUL (ASSUME `linear(f':real^N->real^1)`); DROP_CMUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `g / (&2 * norm(z:real^N)) * e * norm z = e * g / &2` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < norm(z:real^N)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_MUL]);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_BOUND = prove
 (`!(nrm:real^N->real) f' x.
        tr_shared_spectral_books_seminorm nrm /\
        ((lift o nrm) has_derivative f') (at x)
        ==> (!z. drop(f' z) <= nrm z) /\ (!z. abs(drop(f' z)) <= nrm z) /\
            drop(f' x) = nrm x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_shared_spectral_books_seminorm]) THEN
  SUBGOAL_THEN `linear(f':real^N->real^1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^N. drop(f' z) <= (nrm:real^N->real) z` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_DIR_LE THEN
    EXISTS_TAC `nrm:real^N->real` THEN EXISTS_TAC `x:real^N` THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(nrm:real^N->real) x + nrm(e % z)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`; REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[LINEAR_NEG; DROP_NEG];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b /\ --a <= --b ==> a = b`) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM DROP_NEG; GSYM(MATCH_MP LINEAR_NEG (ASSUME `linear(f':real^N->real^1)`))] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_DIR_LE THEN
  EXISTS_TAC `nrm:real^N->real` THEN EXISTS_TAC `x:real^N` THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VECTOR_ARITH `x + e % --x:real^N = (&1 - e) % x`] THEN
  ASM_SIMP_TAC[REAL_ARITH `e < &1 ==> abs(&1 - e) = &1 - e`] THEN
  REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_SCALE = prove
 (`!(nrm:real^N->real) f' x c.
        tr_shared_spectral_books_seminorm nrm /\
        ((lift o nrm) has_derivative f') (at x) /\ &0 < c
        ==> ((lift o nrm) has_derivative f') (at (c % x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_shared_spectral_books_seminorm]) THEN
  SUBGOAL_THEN `linear(f':real^N->real^1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. c % ((lift o (nrm:real^N->real)) o (\z. inv c % z)) z) has_derivative
     (\h. c % ((f':real^N->real^1) o (\h. inv c % h)) h)) (at (c % x))`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[linear] THEN
      CONJ_TAC THEN VECTOR_ARITH_TAC;
      REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THEN
  ASM_SMT_TAC[o_THM; LIFT_CMUL; REAL_MUL_ASSOC; REAL_ABS_INV; REAL_MUL_RINV;
    REAL_LT_IMP_NZ; REAL_MUL_LID; LINEAR_CMUL; VECTOR_MUL_ASSOC; VECTOR_MUL_LID]);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_NORMING = prove
 (`!(nrm:real^N->real) v r.
        tr_shared_spectral_books_seminorm nrm /\ &0 <= r /\ r < nrm v
        ==> ?x f'. nrm x = &1 /\ ((lift o nrm) has_derivative f') (at x) /\
                   r < drop(f' v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC o
    MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BOUND) THEN
  MP_TAC(ISPEC `lift o (nrm:real^N->real)` RADEMACHER_UNIV) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `C:real` THEN REWRITE_TAC[o_THM; GSYM LIFT_SUB; NORM_LIFT] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(nrm:real^N->real)(x - y)` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ABBREV_TAC `rad = ((nrm:real^N->real) v - r) / (&2 * C)` THEN
  SUBGOAL_THEN `&0 < rad` ASSUME_TAC THENL
   [EXPAND_TAC "rad" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ball(v:real^N,rad) SUBSET {x | ~((lift o (nrm:real^N->real)) differentiable at x)})`
  MP_TAC THENL
   [ASM_SMT_TAC[OPEN_NOT_NEGLIGIBLE; OPEN_BALL; BALL_EQ_EMPTY; NEGLIGIBLE_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_FORALL_THM; NOT_IMP; IN_BALL; differentiable] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real^N`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `f':real^N->real^1`))) THEN
  MP_TAC(ISPECL [`nrm:real^N->real`; `f':real^N->real^1`; `y:real^N`]
    TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `linear(f':real^N->real^1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN `(nrm:real^N->real)(v - y) < (nrm v - r) / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `C * norm(v - y:real^N)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(nrm(v:real^N) - r) / &2 = C * rad` SUBST1_TAC THENL
     [EXPAND_TAC "rad" THEN UNDISCH_TAC `&0 < C` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[GSYM dist];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (nrm:real^N->real) y` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `inv((nrm:real^N->real) y) % y` THEN EXISTS_TAC `f':real^N->real^1` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_INV; REAL_MUL_LINV; tr_shared_spectral_books_seminorm];
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_SCALE THEN
    ASM_SIMP_TAC[REAL_LT_INV];
    SUBGOAL_THEN
     `drop((f':real^N->real^1) v) = drop(f' y) + drop(f'(v - y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM DROP_ADD;
                  GSYM(MATCH_MP LINEAR_ADD (ASSUME `linear(f':real^N->real^1)`))] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_LOCAL = prove
 (`!(nrm:real^N->real) f' x e.
        ((lift o nrm) has_derivative f') (at x) /\ &0 < e
        ==> ?k. &0 < k /\
                !z. norm z < k ==> nrm(x + z) <= nrm x + drop(f' z) + e * norm z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_DERIVATIVE_AT_ALT; o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `e:real`))
    ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x + z:real^N`) THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `(x + z) - x:real^N = z`;
                  TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_NORM_LIFT_SUB] THEN
  REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SMOOTH_DUAL_CORE = prove
 (`!(nrm:real^N->real) x y f' g' t u p m.
        tr_shared_spectral_books_seminorm nrm /\
        tr_shared_spectral_books_shifted_crossing_cost nrm /\
        nrm x = &1 /\ nrm y = &1 /\
        ((lift o nrm) has_derivative f') (at x) /\
        ((lift o nrm) has_derivative g') (at y) /\
        &0 < t /\ &0 < u /\ nrm p <= &1 /\ nrm m <= &1 /\
        &0 <= t * drop(f' p) + u * drop(g' p) /\
        &0 <= t * drop(f' m) - u * drop(g' m)
        ==> (t * drop(f' p) + u * drop(g' p)) pow 2 +
            (t * drop(f' m) - u * drop(g' m)) pow 2 <= &2 * (t pow 2 + u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_shared_spectral_books_seminorm]) THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nrm:real^N->real`; `g':real^N->real^1`; `y:real^N`]
    TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `linear(f':real^N->real^1) /\ linear(g':real^N->real^1)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[has_derivative]; ALL_TAC] THEN
  ABBREV_TAC `A = t * drop((f':real^N->real^1) p) + u * drop((g':real^N->real^1) p)` THEN
  ABBREV_TAC `B = t * drop((f':real^N->real^1) m) - u * drop((g':real^N->real^1) m)` THEN
  ABBREV_TAC `S = t pow 2 + u pow 2` THEN
  ONCE_REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `A <= t + u /\ B <= t + u` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `abs(drop((f':real^N->real^1) p)) <= &1 /\ abs(drop((g':real^N->real^1) p)) <= &1 /\
      abs(drop(f' m)) <= &1 /\ abs(drop(g' m)) <= &1`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
       [EXISTS_TAC `(nrm:real^N->real) p`; EXISTS_TAC `(nrm:real^N->real) p`;
        EXISTS_TAC `(nrm:real^N->real) m`; EXISTS_TAC `(nrm:real^N->real) m`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `t * drop((f':real^N->real^1) p) <= t * &1 /\ u * drop((g':real^N->real^1) p) <= u * &1 /\
      t * drop(f' m) <= t * &1 /\ u * --drop(g' m) <= u * &1`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `A pow 2 <= &2 * S /\ B pow 2 <= &2 * S` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(t + u) pow 2 <= &2 * S` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN MP_TAC(SPEC `t - u:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(t + u) pow 2` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d = (A pow 2 - B pow 2) / &2` THEN
  SUBGOAL_THEN `--S < d /\ d < S /\ S + d < A pow 2 /\ S - d < B pow 2 /\
                &0 <= S + d /\ &0 <= S - d`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(S + d) < A /\ sqrt(S - d) < B` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THENL
     [EXISTS_TAC `sqrt(A pow 2)`; EXISTS_TAC `sqrt(B pow 2)`] THEN
    ASM_SIMP_TAC[SQRT_MONO_LT; POW_2_SQRT; REAL_LE_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `g1 = A - sqrt(S + d)` THEN ABBREV_TAC `g2 = B - sqrt(S - d)` THEN
  SUBGOAL_THEN `&0 < g1 /\ &0 < g2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g1"; "g2"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `W = norm(p:real^N) + norm(m:real^N) + &1` THEN
  SUBGOAL_THEN `&0 < W /\ norm(p:real^N) <= W /\ norm(m:real^N) <= W`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  ABBREV_TAC `mg = min g1 g2` THEN
  SUBGOAL_THEN `&0 < mg /\ mg <= g1 /\ mg <= g2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "mg" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `e = mg / (&2 * (t + u) * W)` THEN
  SUBGOAL_THEN `&0 < e /\ e * W * (t + u) = mg / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_MUL];
      MAP_EVERY UNDISCH_TAC [`&0 < W`; `&0 < t`; `&0 < u`] THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `e * norm(p:real^N) * (t + u) <= g1 / &2 /\
                e * norm(m:real^N) * (t + u) <= g2 / &2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `e * norm(p:real^N) * (t + u) <= e * W * (t + u) /\
                  e * norm(m:real^N) * (t + u) <= e * W * (t + u)`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kx:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dx"))) THEN
  MP_TAC(ISPECL [`nrm:real^N->real`; `g':real^N->real^1`; `y:real^N`; `e:real`]
    TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ky:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dy"))) THEN
  ABBREV_TAC `ep = min kx ky / (&2 * W)` THEN
  SUBGOAL_THEN
   `&0 < ep /\ ep * norm(p:real^N) < kx /\ ep * norm(p:real^N) < ky /\
    ep * norm(m:real^N) < kx /\ ep * norm(m:real^N) < ky`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < min kx ky` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_MIN]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ep /\ ep * W = min kx ky / &2` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "ep" THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `&0 < W` THEN CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `ep * norm(p:real^N) <= ep * W /\ ep * norm(m:real^N) <= ep * W`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs ep = ep` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "dx" (fun dx -> REMOVE_THEN "dy" (fun dy ->
    MP_TAC(SPEC `--(ep % p):real^N` dx) THEN MP_TAC(SPEC `--(ep % m):real^N` dx) THEN
    MP_TAC(SPEC `--(ep % p):real^N` dy) THEN MP_TAC(SPEC `ep % m:real^N` dy))) THEN
  ASM_SIMP_TAC[NORM_NEG; NORM_MUL; DROP_NEG; DROP_CMUL; LINEAR_NEG; LINEAR_CMUL] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^N`; `y:real^N`; `t:real`; `u:real`; `d:real`;
                                `ep % p:real^N`; `ep % m:real^N`] o
    GEN_REWRITE_RULE I [tr_shared_spectral_books_shifted_crossing_cost]) THEN
  REWRITE_TAC[VECTOR_ARITH `--y - e % m:real^N = --(y + e % m)`] THEN
  REWRITE_TAC[VECTOR_ARITH `x - e % p:real^N = x + --(e % p)`] THEN
  SUBGOAL_THEN `t pow 2 + u pow 2 + d = S + d /\ t pow 2 + u pow 2 - d = S - d`
  (fun th -> REWRITE_TAC[th]) THENL [EXPAND_TAC "S" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `t * nrm(x + --(ep % p)) <=
    t * (&1 + --(ep * drop((f':real^N->real^1) p)) + e * (ep * norm(p:real^N))) /\
    u * nrm(y + --(ep % p)) <=
    u * (&1 + --(ep * drop((g':real^N->real^1) p)) + e * (ep * norm p)) /\
    t * nrm(x + --(ep % m)) <= t * (&1 + --(ep * drop(f' m)) + e * (ep * norm(m:real^N))) /\
    u * (nrm:real^N->real)(y + ep % m) <= u * (&1 + ep * drop(g' m) + e * (ep * norm m))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ep * (nrm:real^N->real) p) * sqrt(S + d) <= ep * sqrt(S + d) /\
    (ep * nrm m) * sqrt(S - d) <= ep * sqrt(S - d)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[SQRT_POS_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ep * (e * norm(p:real^N) * (t + u)) <= ep * (g1 / &2) /\
    ep * (e * norm(m:real^N) * (t + u)) <= ep * (g2 / &2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ep * g1 /\ &0 < ep * g2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ep * g1 = ep * (t * drop((f':real^N->real^1) p) + u * drop((g':real^N->real^1) p)) -
              ep * sqrt(S + d) /\
    ep * g2 = ep * (t * drop(f' m) - u * drop(g' m)) - ep * sqrt(S - d)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g1"; "g2"; "A"; "B"] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SMOOTH_DUAL = prove
 (`!(nrm:real^N->real) x y f' g' t u p m.
        tr_shared_spectral_books_seminorm nrm /\
        tr_shared_spectral_books_shifted_crossing_cost nrm /\
        nrm x = &1 /\ nrm y = &1 /\
        ((lift o nrm) has_derivative f') (at x) /\
        ((lift o nrm) has_derivative g') (at y) /\
        &0 < t /\ &0 < u /\ nrm p <= &1 /\ nrm m <= &1
        ==> (t * drop(f' p) + u * drop(g' p)) pow 2 +
            (t * drop(f' m) - u * drop(g' m)) pow 2 <= &2 * (t pow 2 + u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `linear(f':real^N->real^1) /\ linear(g':real^N->real^1)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^N. (nrm:real^N->real)(--z) = nrm z` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`nrm:real^N->real`; `x:real^N`; `y:real^N`; `f':real^N->real^1`; `g':real^N->real^1`;
    `t:real`; `u:real`;
    `if &0 <= t * drop((f':real^N->real^1) p) + u * drop((g':real^N->real^1) p)
     then p:real^N else --p`;
    `if &0 <= t * drop((f':real^N->real^1) m) - u * drop((g':real^N->real^1) m)
     then m:real^N else --m`]
    TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SMOOTH_DUAL_CORE) THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[LINEAR_NEG; DROP_NEG; REAL_POW_NEG; ARITH;
               REAL_ARITH `t * --a + u * --b = --(t * a + u * b) /\
                           t * --a - u * --b = --(t * a - u * b)`] THEN
  ASM_REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_NORMALIZE = prove
 (`!(nrm:real^N->real) f' a.
        tr_shared_spectral_books_seminorm nrm /\ linear f' /\
        (!z. abs(drop(f' z)) <= nrm z)
        ==> nrm(if nrm a = &0 then vec 0 else inv(nrm a) % a) <= &1 /\
            nrm a * drop(f'(if nrm a = &0 then vec 0 else inv(nrm a) % a)) =
            drop(f' a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_shared_spectral_books_seminorm]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LZERO] THENL
   [ASM_SMT_TAC[];
    SUBGOAL_THEN `&0 < (nrm:real^N->real) a` ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_LT_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < c ==> abs c = c`; REAL_MUL_LINV;
                 REAL_LE_REFL;
                 MATCH_MP LINEAR_CMUL (ASSUME `linear(f':real^N->real^1)`); DROP_CMUL;
                 REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]]);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_PRIMAL_LE = prove
 (`!nrm:real^N->real.
        tr_shared_spectral_books_seminorm nrm /\
        tr_shared_spectral_books_shifted_crossing_cost nrm
        ==> !a b. nrm(a + b) pow 2 + nrm(a - b) pow 2 <=
                  &2 * (nrm a pow 2 + nrm b pow 2)`,
  GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`a:real^N`; `b:real^N`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_shared_spectral_books_seminorm]) THEN
  SUBGOAL_THEN
   `(nrm:real^N->real)(a + b) <= nrm a + nrm b /\ nrm(a - b) <= nrm a + nrm b`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(nrm:real^N->real) a + nrm(--b)` THEN ASM_SMT_TAC[VECTOR_SUB];
    ALL_TAC] THEN
  ABBREV_TAC `al = (nrm:real^N->real)(a + b)` THEN
  ABBREV_TAC `be = (nrm:real^N->real)(a - b)` THEN
  ABBREV_TAC `la = (nrm:real^N->real) a` THEN
  ABBREV_TAC `mu = (nrm:real^N->real) b` THEN
  SUBGOAL_THEN `&0 <= al /\ &0 <= be /\ &0 <= la /\ &0 <= mu` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "be"; "la"; "mu"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(la + mu) pow 2 <= &2 * (la pow 2 + mu pow 2)` ASSUME_TAC THENL
   [MP_TAC(SPEC `la - mu:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `al = &0 \/ be = &0` THENL
   [SUBGOAL_THEN `al pow 2 <= (la + mu) pow 2 /\ be pow 2 <= (la + mu) pow 2`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < al /\ &0 < be` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `K = &2 * (la pow 2 + mu pow 2)` THEN
  ABBREV_TAC `eta_r = al pow 2 + be pow 2 - K` THEN
  SUBGOAL_THEN `&0 < eta_r` ASSUME_TAC THENL
   [EXPAND_TAC "eta_r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `e0 = min (min al be / &2) (eta_r / (&4 * (al + be)))` THEN
  SUBGOAL_THEN `&0 < e0 /\ e0 <= al / &2 /\ e0 <= be / &2 /\ e0 * (&4 * (al + be)) <= eta_r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  MAP_EVERY (fun (z,c,x,f) ->
     MP_TAC(ISPECL [`nrm:real^N->real`; z; c] TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_NORMING) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
     DISCH_THEN(X_CHOOSE_THEN x (X_CHOOSE_THEN f STRIP_ASSUME_TAC)))
   [`a + b:real^N`,`al - e0`,`x:real^N`,`f':real^N->real^1`;
    `a - b:real^N`,`be - e0`,`y:real^N`,`g':real^N->real^1`] THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nrm:real^N->real`; `g':real^N->real^1`; `y:real^N`]
    TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_DERIV_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `linear(f':real^N->real^1) /\ linear(g':real^N->real^1)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[has_derivative]; ALL_TAC] THEN
  ABBREV_TAC `al1 = drop((f':real^N->real^1)(a + b))` THEN
  ABBREV_TAC `be1 = drop((g':real^N->real^1)(a - b))` THEN
  SUBGOAL_THEN `al1 <= al /\ be1 <= be` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al1"; "be1"; "al"; "be"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `tt = al1 pow 2 + be1 pow 2` THEN
  SUBGOAL_THEN `K < tt` ASSUME_TAC THENL
   [SUBGOAL_THEN `(al - e0) pow 2 < al1 pow 2 /\ (be - e0) pow 2 < be1 pow 2`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LT2];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= e0 pow 2` MP_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["tt"; "eta_r"] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < tt` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MAP_EVERY (fun (f,z) ->
    MP_TAC(ISPECL [`nrm:real^N->real`; f; z] TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_NORMALIZE))
   [`f':real^N->real^1`,`a:real^N`; `g':real^N->real^1`,`a:real^N`;
    `f':real^N->real^1`,`b:real^N`; `g':real^N->real^1`,`b:real^N`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = if la = &0 then vec 0 else inv la % (a:real^N)` THEN
  ABBREV_TAC `m = if mu = &0 then vec 0 else inv mu % (b:real^N)` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`nrm:real^N->real`; `x:real^N`; `y:real^N`; `f':real^N->real^1`;
                 `g':real^N->real^1`; `al1:real`; `be1:real`; `p:real^N`; `m:real^N`]
    TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SMOOTH_DUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `X = al1 * drop((f':real^N->real^1) p) + be1 * drop((g':real^N->real^1) p)` THEN
  ABBREV_TAC `Y = al1 * drop((f':real^N->real^1) m) - be1 * drop((g':real^N->real^1) m)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `la * X + mu * Y = tt` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "Y"; "tt"] THEN
    SUBGOAL_THEN
     `al1 = drop((f':real^N->real^1) a) + drop(f' b) /\
      be1 = drop((g':real^N->real^1) a) - drop(g' b)`
    MP_TAC THENL
     [MAP_EVERY EXPAND_TAC ["al1"; "be1"] THEN
      REWRITE_TAC[MATCH_MP LINEAR_ADD (ASSUME `linear(f':real^N->real^1)`);
                  MATCH_MP LINEAR_SUB (ASSUME `linear(g':real^N->real^1)`);
                  DROP_ADD; DROP_SUB];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> MP_TAC(ASSUME t))
     [`la * drop((f':real^N->real^1) p) = drop(f' a)`;
      `la * drop((g':real^N->real^1) p) = drop(g' a)`;
      `mu * drop((f':real^N->real^1) m) = drop(f' b)`;
      `mu * drop((g':real^N->real^1) m) = drop(g' b)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `tt pow 2 <= K * tt` MP_TAC THENL
   [SUBGOAL_THEN `(la * X + mu * Y) pow 2 <= (la pow 2 + mu pow 2) * (X pow 2 + Y pow 2)`
    MP_TAC THENL
     [MP_TAC(SPEC `la * Y - mu * X:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(la pow 2 + mu pow 2) * (X pow 2 + Y pow 2) <=
                  (la pow 2 + mu pow 2) * (&2 * tt)` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "K" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_NOT_LE; REAL_POW_2] THEN
  MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_PARALLELOGRAM_LAW = prove
 (`!nrm:real^N->real.
        tr_shared_spectral_books_seminorm nrm /\
        tr_shared_spectral_books_shifted_crossing_cost nrm
        ==> !x y. nrm(x + y) pow 2 + nrm(x - y) pow 2 =
                  &2 * (nrm x pow 2 + nrm y pow 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_PRIMAL_LE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_shared_spectral_books_seminorm] o
    CONJUNCT1) THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x + y:real^N`; `x - y:real^N`]) THEN
  REWRITE_TAC[VECTOR_ARITH `(x + y) + (x - y):real^N = &2 % x`;
              VECTOR_ARITH `(x + y) - (x - y):real^N = &2 % y`] THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM] THEN REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_CONTINUOUS = prove
 (`!(nrm:real^N->real) z.
        tr_shared_spectral_books_seminorm nrm
        ==> (\x. lift(nrm(x + z))) continuous_on (:real^N)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC o
    MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BOUND) THEN
  MATCH_MP_TAC LIPSCHITZ_IMP_CONTINUOUS_ON THEN EXISTS_TAC `C:real` THEN
  REWRITE_TAC[GSYM LIFT_SUB; NORM_LIFT; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`a:real^N`; `b:real^N`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(nrm:real^N->real)(a - b)` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`a + z:real^N`; `b + z:real^N`] o
      check (fun th -> can (find_term (fun t -> t = `abs`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_ARITH `(a + z) - (b + z):real^N = a - b`];
    ASM_REWRITE_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_JVN_FORM = prove
 (`!nrm:real^N->real.
        tr_shared_spectral_books_seminorm nrm /\
        (!x y. nrm(x + y) pow 2 + nrm(x - y) pow 2 = &2 * (nrm x pow 2 + nrm y pow 2))
        ==> (!x y z. (nrm((x + y) + z) pow 2 - nrm((x + y) - z) pow 2) / &4 =
                     (nrm(x + z) pow 2 - nrm(x - z) pow 2) / &4 +
                     (nrm(y + z) pow 2 - nrm(y - z) pow 2) / &4) /\
            (!x y. (nrm(x + y) pow 2 - nrm(x - y) pow 2) / &4 =
                   (nrm(y + x) pow 2 - nrm(y - x) pow 2) / &4) /\
            (!z. linear (\x. lift((nrm(x + z) pow 2 - nrm(x - z) pow 2) / &4))) /\
            (!x. (nrm(x + x) pow 2 - nrm(x - x) pow 2) / &4 = nrm x pow 2)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_shared_spectral_books_seminorm]) THEN
  ABBREV_TAC `B = \x y:real^N. ((nrm:real^N->real)(x + y) pow 2 - nrm(x - y) pow 2) / &4` THEN
  SUBGOAL_THEN `!x y:real^N. ((nrm:real^N->real)(x + y) pow 2 - nrm(x - y) pow 2) / &4 = B x y`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y z:real^N. (B:real^N->real^N->real) x z + B y z = &2 * B (inv(&2) % (x + y)) z`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "B" THEN
    FIRST_ASSUM(MP_TAC o SPECL [`inv(&2) % (x + y) + z:real^N`; `inv(&2) % (x - y):real^N`] o
      check (fun th -> can (find_term (fun t -> t = `&2`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`inv(&2) % (x + y) - z:real^N`; `inv(&2) % (x - y):real^N`] o
      check (fun th -> can (find_term (fun t -> t = `&2`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_ARITH `(inv(&2) % (x + y) + z) + inv(&2) % (x - y):real^N = x + z`;
                VECTOR_ARITH `(inv(&2) % (x + y) + z) - inv(&2) % (x - y):real^N = y + z`;
                VECTOR_ARITH `(inv(&2) % (x + y) - z) + inv(&2) % (x - y):real^N = x - z`;
                VECTOR_ARITH `(inv(&2) % (x + y) - z) - inv(&2) % (x - y):real^N = y - z`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^N. (B:real^N->real^N->real) (vec 0) z = &0` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "B" THEN
    REWRITE_TAC[VECTOR_ADD_LID; VECTOR_SUB_LZERO] THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y z:real^N. (B:real^N->real^N->real) (x + y) z = B x z + B y z` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x + y:real^N`; `vec 0:real^N`; `z:real^N`] o
      check (fun th -> can (find_term (fun t -> t = `inv(&2)`)) (concl th))) THEN
    REWRITE_TAC[VECTOR_ADD_RID; REAL_ADD_RID;
                ASSUME `!z:real^N. (B:real^N->real^N->real) (vec 0) z = &0`] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:real^N. (B:real^N->real^N->real) x y = B y x` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "B" THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`x:real^N`; `y:real^N`]
      (ASSUME `!x y:real^N. (nrm:real^N->real)(x - y) = nrm(y - x)`)) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_ADD_SYM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ADDITIVE_IMP_LINEAR THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[GSYM LIFT_ADD; LIFT_EQ;
        ASSUME `!x y z:real^N. (B:real^N->real^N->real) (x + y) z = B x z + B y z`]] THEN
    SUBGOAL_THEN
     `(\x. lift(B x (z:real^N))) =
      (\x. inv(&4) % (lift((nrm:real^N->real)(x + z) pow 2) - lift(nrm(x - z) pow 2)))`
    SUBST1_TAC THENL
     [EXPAND_TAC "B" THEN REWRITE_TAC[FUN_EQ_THM] THEN
      REWRITE_TAC[GSYM LIFT_SUB; GSYM LIFT_CMUL] THEN
      GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN REWRITE_TAC[VECTOR_SUB] THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_CONTINUOUS THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN EXPAND_TAC "B" THEN
    REWRITE_TAC[VECTOR_ARITH `x + x:real^N = &2 % x`; VECTOR_SUB_REFL] THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM] THEN REAL_ARITH_TAC]);;

let TR_SHARED_SPECTRAL_BOOKS_JORDAN_VON_NEUMANN = prove
 (`!nrm:real^N->real.
        tr_shared_spectral_books_seminorm nrm /\
        (!x y. nrm(x + y) pow 2 + nrm(x - y) pow 2 = &2 * (nrm x pow 2 + nrm y pow 2))
        ==> ?l:real^N->real^N. linear l /\ !x. nrm x = norm(l x)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_SN_BASIC o
    CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_JVN_FORM) THEN
  ABBREV_TAC `B = \x y:real^N. ((nrm:real^N->real)(x + y) pow 2 - nrm(x - y) pow 2) / &4` THEN
  SUBGOAL_THEN `!x y:real^N. ((nrm:real^N->real)(x + y) pow 2 - nrm(x - y) pow 2) / &4 = B x y`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y:real^N. (B:real^N->real^N->real) x y =
                 sum(1..dimindex(:N)) (\i. x$i * B (basis i) y)`
  (LABEL_TAC "exp") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(MATCH_MP LINEAR_COMPONENTWISE_EXPANSION (SPEC `y:real^N`
     (ASSUME `!z:real^N. linear(\x. lift((B:real^N->real^N->real) x z))`))) THEN
    DISCH_THEN(MP_TAC o SPECL [`x:real^N`; `1`]) THEN
    REWRITE_TAC[LIFT_COMPONENT; DIMINDEX_1; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i y:real^N. (B:real^N->real^N->real) (basis i) y =
                 sum(1..dimindex(:N)) (\j. B (basis i) (basis j) * y$j)`
  (LABEL_TAC "bas") THENL
   [ASM_SMT_TAC[SUM_EQ_NUMSEG];
    ALL_TAC] THEN
  ABBREV_TAC `M = (lambda i j. (B:real^N->real^N->real) (basis i) (basis j)):real^N^N` THEN
  REMOVE_THEN "exp" (fun ex -> REMOVE_THEN "bas" (fun bs ->
    SUBGOAL_THEN `!x y:real^N. (B:real^N->real^N->real) x y = x dot (M ** y)` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ex] THEN
      REWRITE_TAC[dot] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [bs] THEN
      ASM_SMT_TAC[matrix_vector_mul; LAMBDA_BETA; SUM_EQ_NUMSEG];
      ALL_TAC])) THEN
  SUBGOAL_THEN `positive_semidefinite (M:real^N^N)` MP_TAC THENL
   [REWRITE_TAC[positive_semidefinite; symmetric_matrix] THEN ASM_SMT_TAC[CART_EQ; transp;
     LAMBDA_BETA; REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[POSITIVE_SEMIDEFINITE_COVARIANCE_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `S:real^N^N`) THEN
  EXISTS_TAC `\x:real^N. (S:real^N^N) ** x` THEN
  REWRITE_TAC[MATRIX_VECTOR_MUL_LINEAR] THEN X_GEN_TAC `x:real^N` THEN
  MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `2` THEN
  ASM_SMT_TAC[NORM_POS_LE; NORM_POW_2; MATRIX_VECTOR_MUL_ASSOC; DOT_SYM;
    DOT_MATRIX_TRANSP_LMUL]);;

let TR_SHARED_SPECTRAL_BOOKS_SHIFTED_CROSSING_COST_INNER_PRODUCT_SPACE = prove
 (`!nrm:real^N->real.
        tr_shared_spectral_books_seminorm nrm /\
        tr_shared_spectral_books_shifted_crossing_cost nrm
        ==> ?l:real^N->real^N. linear l /\ !x. nrm x = norm(l x)`,
  GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_JORDAN_VON_NEUMANN THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_RIGIDITY_PARALLELOGRAM_LAW THEN
  ASM_REWRITE_TAC[]);;
