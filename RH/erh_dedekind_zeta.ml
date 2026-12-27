(* ========================================================================= *)
(* An entire continuation of the pole-removed Dedekind zeta function of a    *)
(* number field, and the meromorphic function obtained by restoring the      *)
(* pole at 1. The general version of RH/rh_dedekind_zeta.ml (which is the    *)
(* case K = Q, with riemann_zeta).                                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The number field is k:A ring; its Dedekind zeta function is            *)
(*    dedekind_zeta k of ANT/dedekind_zeta.ml (the Dirichlet series of the   *)
(*    ideal counts). That g is an entire continuation is                     *)
(*    erh_is_continuation k g; it does not contain number_field k, and the   *)
(*    lemmas below do not need it (users have it anyway).                    *)
(*  - Entire is  g holomorphic_on (:complex); analytic at s is               *)
(*    f analytic_on {s}.                                                     *)
(*  - The function with the pole restored and its zeros do not involve K:    *)
(*    they are rh_meromorphic_zeta and RH_MEROMORPHIC_ZETA_ZERO_IFF of       *)
(*    RH/rh_dedekind_zeta.ml (not restated here). Division by zero is 0, so  *)
(*    rh_meromorphic_zeta g 1 = 0.                                           *)
(*  - HOL has no meromorphic order. The properties of the continuation are   *)
(*    stated without it:                                                     *)
(*      ERH_IS_CONTINUATION_ANALYTIC_AT: analytic off 1;                     *)
(*      ERH_IS_CONTINUATION_ORDER_NE_TOP (the order at s is finite): the     *)
(*        function does not vanish on a punctured neighbourhood of s, stated *)
(*        with the punctured net at s;                                       *)
(*      the zeros away from 1 are those of g (RH_MEROMORPHIC_ZETA_ZERO_IFF)  *)
(*        and g 1 is nonzero.                                                *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "RH/rh_dedekind_zeta.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Entire continuations of the pole-removed Dedekind zeta function.          *)
(* ------------------------------------------------------------------------- *)

let erh_is_continuation = new_definition
 `erh_is_continuation (k:A ring) (g:complex->complex) <=>
        g holomorphic_on (:complex) /\
        ~(g(Cx(&1)) = Cx(&0)) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)`;;

(* ------------------------------------------------------------------------- *)
(* Uniqueness: the right half-plane condition determines an entire function. *)
(* ------------------------------------------------------------------------- *)

let ERH_IS_CONTINUATION_EQ_OF_AGREES = prove
 (`!(k:A ring) (g:complex->complex) (f:complex->complex).
        erh_is_continuation k g /\
        f holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> f s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> g = f`,
  REWRITE_TAC[erh_is_continuation] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPECL [`\z:complex. g z - f z`; `(:complex)`;
                 `{z:complex | &1 < Re z}`; `Cx(&2)`] ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[IN_UNIV; OPEN_UNIV; CONNECTED_UNIV; SUBSET_UNIV] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LIMPT_OF_OPEN THEN
    REWRITE_TAC[IN_ELIM_THM; RE_CX; GSYM real_gt; OPEN_HALFSPACE_RE_GT] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_SUB_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The meromorphic continuation and its analytic properties.                 *)
(* ------------------------------------------------------------------------- *)

let ERH_IS_CONTINUATION_MEROMORPHIC_ZETA_EQ = prove
 (`!(k:A ring) (g:complex->complex) s.
        erh_is_continuation k g /\ &1 < Re s
        ==> rh_meromorphic_zeta g s = dedekind_zeta k s`,
  REWRITE_TAC[erh_is_continuation] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_meromorphic_zeta] THEN
  SUBGOAL_THEN `~(s = Cx(&1))` MP_TAC THENL
   [ASM_SMT_TAC[RE_CX];
    CONV_TAC COMPLEX_FIELD]);;

let ERH_IS_CONTINUATION_ANALYTIC_AT = prove
 (`!(k:A ring) (g:complex->complex) s.
        erh_is_continuation k g /\ ~(s = Cx(&1))
        ==> (rh_meromorphic_zeta g) analytic_on {s}`,
  REWRITE_TAC[erh_is_continuation] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_meromorphic_zeta g = \z. g z / (z - Cx(&1))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rh_meromorphic_zeta]; ALL_TAC] THEN
  MATCH_MP_TAC ANALYTIC_ON_DIV THEN
  ASM_REWRITE_TAC[IN_SING; COMPLEX_SUB_0] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ANALYTIC_ON_SUBSET; ANALYTIC_ON_OPEN; OPEN_UNIV];
    ASM_SIMP_TAC[ANALYTIC_ON_SUB; ANALYTIC_ON_ID; ANALYTIC_ON_CONST]]);;

let ERH_IS_CONTINUATION_ORDER_NE_TOP = prove
 (`!(k:A ring) (g:complex->complex) s.
        erh_is_continuation k g
        ==> ~(eventually (\z. rh_meromorphic_zeta g z = Cx(&0)) (at s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_is_continuation] THEN STRIP_TAC THEN
  REWRITE_TAC[EVENTUALLY_AT; rh_meromorphic_zeta] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d' = if s = Cx(&1) then d else min d (dist(s,Cx(&1)))` THEN
  SUBGOAL_THEN `!w:complex. g w = Cx(&0)` (fun th -> ASM_SMT_TAC[th]) THEN
  MP_TAC(ISPECL [`g:complex->complex`; `(:complex)`;
                 `ball(s:complex,d') DELETE s`; `s:complex`]
    ANALYTIC_CONTINUATION) THEN
  ASM_SMT_TAC[OPEN_UNIV; CONNECTED_UNIV; LIMPT_DELETE;
    LIMPT_OF_OPEN; OPEN_BALL; IN_BALL; DIST_NZ; DIST_SYM; COMPLEX_DIV_EQ_0;
    COMPLEX_SUB_0]);;
