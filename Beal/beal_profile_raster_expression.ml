(* ========================================================================= *)
(* The lattice expressions in vertical queries (spans), their clipped        *)
(* profiles, the capacity and defect formulas for expressions, the pull of   *)
(* an expression by a scalar, and the clipped representation of a profile by *)
(* an expression.                                                            *)
(*                                                                           *)
(*   BEAL_LM_G_LE_CONST_OF_TENDSTO, BEAL_LM_G_TENDSTO_COST                   *)
(*                              two limit lemmas                             *)
(*   beal_lm_g_span Lm si S a f P                                            *)
(*                              P is a span with the raw temperature f (an   *)
(*                              inductive predicate; BEAL_LM_G_SPAN_RULES,   *)
(*                              _INDUCT, _CASES; the three rules atom, hi,   *)
(*                              lo are BEAL_LM_G_SPAN_ATOM, _HI, _LO)        *)
(*   beal_lm_g_clip a f : real->real                                         *)
(*                              the clipped profile of f                     *)
(*   BEAL_LM_G_SPAN_...         the theorems on spans                        *)
(*   beal_lm_g_rep Lm si S a f P                                             *)
(*                              P represents the profile f: P is in a span   *)
(*                              whose clipped profile is f on the positive   *)
(*                              reals                                        *)
(*   BEAL_LM_G_REP_...          the theorems on representations              *)
(*                              (BEAL_LM_G_REP_DEFECT, _RES, _SHIFT, _PULL   *)
(*                              from the theorems on spans, _LE from         *)
(*                              _DEFECT, _RAISE from _PULL)                  *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_raster_basic.ml).                          *)
(* - beal_lm_g_span is an inductive predicate with the parameters Lm, si, S, *)
(*   a. Its first argument (the raw temperature in inverse-frequency         *)
(*   coordinates) is a function real->real written as a lambda term: the     *)
(*   rule atom has (\u. b - s * u), the rules hi and lo have                 *)
(*   (\u. max (f u) (g u)) and (\u. min (f u) (g u)); a function equal to    *)
(*   one of these pointwise is the same HOL function.                        *)
(* - The typing of the probe is not a rule: for a local model every probe    *)
(*   in a span is a screen (BEAL_LM_G_SPAN_SCREEN, by induction), so the     *)
(*   statements with a hypothesis beal_lm_g_span or beal_lm_g_rep have no    *)
(*   screen hypothesis for that probe.                                       *)
(* - That f is antitone or monotone is written out; eventually for large s   *)
(*   is eventually .. at_posinfinity; that y tends to a along a net l is     *)
(*   (y ---> a) l; that l is not trivial is ~trivial_limit l.                *)
(* - A constant c is (\i. c) with beal_asym_eq / beal_asym_le beal_lm_u; the *)
(*   measure of the costs is beal_lm_mu_shape Lm si S (&1).                  *)
(* - BEAL_LM_G_TENDSTO_COST has the explicit hypothesis that the net l has a *)
(*   countable basis, ?bs:num->J->bool with every bs n eventual and every    *)
(*   eventual property containing some bs n (the two uses are sequentially   *)
(*   and the right neighbourhoods of 0). That j i is measurable is Lebesgue  *)
(*   measurability.                                                          *)
(* - BEAL_LM_G_LE_CONST_OF_TENDSTO has no hypothesis that u is an            *)
(*   ultrafilter (it holds for every net).                                   *)
(* - BEAL_LM_G_SPAN_LAYER_MONO: the four probes are screens.                 *)
(* - BEAL_LM_G_SPAN_LAYER_PT and BEAL_LM_G_SPAN_THROUGH are statements about *)
(*   real functions; BEAL_LM_G_SPAN_LAYER_PT has no hypothesis on r (it      *)
(*   holds at r <= 0 with inv (&0) = &0).                                    *)
(* - BEAL_LM_G_SPAN_PULL_LE: the probe R of the conclusion is in a span,     *)
(*   hence a screen.                                                         *)
(* - BEAL_LM_G_SPAN_RADIAL and BEAL_LM_G_REP_CONGR, _ATOM, _SUP,             *)
(*   _INF are proved without the typing of the model (they hold for every    *)
(*   tuple Lm).                                                              *)
(* The Bose laws: as in Beal/beal_profile_raster_basic.ml (typing only).     *)
(* The needs line of Beal/beal_bose_existence.ml is real: the proof of       *)
(* BEAL_LM_G_SPAN_MAJORANT cites BEAL_BOSE_LAWS (for                         *)
(* BEAL_LM_QUERY_LAWS_QUERY_INTERP); the other uses of the Bose laws go      *)
(* through the statements of Beal/beal_profile_raster_basic.ml.              *)
(* Further theorems.                                                         *)
(* - BEAL_LM_G_SPAN_SCREEN, BEAL_LM_G_REP_SCREEN: the typing of the probe of *)
(*   a span and of a representation.                                         *)
(* - BEAL_LM_G_LE_COST_LIMIT: BEAL_LM_G_LE_CONST_OF_TENDSTO composed with    *)
(*   BEAL_LM_G_TENDSTO_COST along atreal (&0) within the positive reals      *)
(*   (the form of the two uses, BEAL_LM_G_SPAN_CAP_LE and                    *)
(*   BEAL_LM_G_GAP of Beal/beal_profile_raster_inverse.ml).                  *)
(* - BEAL_LM_G_SPAN_INDUCT_STRONG: rule induction in which the hypotheses of *)
(*   the rules hi and lo also say that the two arguments are spans;          *)
(*   BEAL_LM_G_SPAN_ATOM_ADJ, _HI_ADJ, _LO_ADJ: the rules for a raw          *)
(*   temperature that is pointwise equal to the lambda term of the rule.     *)
(* - BEAL_LM_G_SPAN_ANTI_ONTO: the raw temperature of a span is antitone and *)
(*   onto, without the typing of the model;                                  *)
(*   BEAL_LM_G_PULL_Q_RAISE: the pull of a vertical query by a scalar at a   *)
(*   higher floor (BEAL_LM_G_PULL_SC_RAISE, BEAL_LM_G_PULL_Q,                *)
(*   BEAL_LM_G_Q_FLOOR).                                                     *)
(* Inputs: Beal/beal_profile_raster_basic.ml; Beal/beal_bose_existence.ml    *)
(* (the Bose laws: BEAL_BOSE_LAWS).                                          *)
(* Arithmetic priority: real. The only natural number variable is the index  *)
(* n of the countable basis in BEAL_LM_G_TENDSTO_COST (annotated).           *)
(* ========================================================================= *)
(* Pruned for this repository: 49 of the 52 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_raster_basic.ml";;
needs "Beal/beal_bose_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two limit lemmas.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_G_LE_CONST_OF_TENDSTO = prove
 (`!(u:(I)net) (l:(J)net) x y a.
           ~trivial_limit l /\
           (y ---> a) l /\
           eventually (\j. beal_asym_le u x (\i. y j)) l
           ==> beal_asym_le u x (\i. a)`,
  REWRITE_TAC[beal_asym_le; tendsto_real] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_SMT_TAC[EVENTUALLY_HAPPENS;
    EVENTUALLY_AND; EVENTUALLY_MONO]);;

let BEAL_LM_G_TENDSTO_COST = prove
 (`!rho (l:(J)net) a f g j.
           beal_prof_spectrum rho /\
           (?bs:num->J->bool. (!n:num. eventually (\i. i IN bs n) l) /\
              (!P. eventually P l ==> ?n:num. !i. i IN bs n ==> P i)) /\
           beal_prof_radial a f /\
           eventually (\i. j i real_measurable_on (:real) /\ (!r. &0 < r ==> a <= j i r)) l /\
           (!r. &0 < r ==> ((\i. max (f r - j i r) (&0)) ---> max (f r - g r) (&0)) l)
           ==> ((\i. beal_lm_g_cost rho f (j i)) ---> (beal_lm_g_cost rho f g)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tendsto_real] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `eventually (\i:J. abs(beal_lm_g_cost rho f (j i) -
                         beal_lm_g_cost rho f g) < e) l` THEN
  ASM_REWRITE_TAC[] THEN
  (* the finite intersections of the basis, inside the good set *)
  SUBGOAL_THEN
   `!n:num. eventually
             (\i:J. (!m:num. m <= n ==> i IN bs m) /\
                    j i real_measurable_on (:real) /\
                    (!r. &0 < r ==> a <= j i r)) l`
  ASSUME_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[EVENTUALLY_AND] THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THENL
     [ASM_REWRITE_TAC[LE; FORALL_UNWIND_THM2];
      REWRITE_TAC[LE; TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
                  FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
      ONCE_REWRITE_TAC[EVENTUALLY_AND] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:num. ?i:J. ((!m:num. m <= n ==> i IN bs m) /\
                   j i real_measurable_on (:real) /\
                   (!r. &0 < r ==> a <= j i r)) /\
                  ~(abs(beal_lm_g_cost rho f (j i) -
                        beal_lm_g_cost rho f g) < e)`
  MP_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; NOT_EXISTS_THM] THEN
  X_GEN_TAC `s:num->J` THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rho:real->real`; `(:real)`;
    `\(n:num) r. max ((f:real->real) r - j ((s:num->J) n) r) (&0)`;
    `\r. max ((f:real->real) r - g r) (&0)`;
    `\r. (f:real->real) r - a`] BEAL_MEAS_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[IN_UNIV; NOT_IMP] THEN
  SUBGOAL_THEN
   `!n:num. beal_meas_ae rho
      (\r. abs(max ((f:real->real) r - j ((s:num->J) n) r) (&0)) <= f r - a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_SPECTRUM_AE; BEAL_PROF_RADIAL_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_SPECTRUM_MEAS; BEAL_LM_G_INTEGRABLE_BASE] THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_BOUND THEN
      EXISTS_TAC `\r. (f:real->real) r - a` THEN
      ASM_SIMP_TAC[BEAL_PROF_SPECTRUM_MEAS; REAL_LEBESGUE_MEASURABLE_UNIV; IN_UNIV;
        REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST; REAL_MEASURABLE_ON_SUB; ETA_AX;
        BEAL_PROF_RADIAL_MEASURABLE; BEAL_LM_G_INTEGRABLE_BASE];
      MATCH_MP_TAC BEAL_PROF_SPECTRUM_AE THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `d:real` THEN
      DISCH_TAC THEN
      UNDISCH_TAC
       `!r. &0 < r
            ==> ((\i:J. max ((f:real->real) r - j i r) (&0)) --->
                 max (f r - g r) (&0)) l` THEN
      DISCH_THEN(MP_TAC o SPEC `r:real`) THEN
      ASM_SIMP_TAC[tendsto_real] THEN
      ASM_SMT_TAC[]];
    REWRITE_TAC[GSYM beal_lm_g_cost; REALLIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real` o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
    ASM_SIMP_TAC[LE_REFL; ETA_AX]]);;

(* BEAL_LM_G_LE_CONST_OF_TENDSTO with BEAL_LM_G_TENDSTO_COST, along the      *)
(* right neighbourhoods of zero (the form of the two uses:                   *)
(* BEAL_LM_G_SPAN_CAP_LE and BEAL_LM_G_GAP)                                  *)
let BEAL_LM_G_LE_COST_LIMIT = prove
 (`!(u:(I)net) rho a f g j x.
        beal_prof_spectrum rho /\ beal_prof_radial a f /\
        (?d. &0 < d /\
             !t. &0 < t /\ t < d
                 ==> j t real_measurable_on (:real) /\
                     (!r. &0 < r ==> a <= j t r) /\
                     beal_asym_le u x (\i. beal_lm_g_cost rho f (j t))) /\
        (!r e. &0 < r /\ &0 < e
               ==> ?d. &0 < d /\
                       !t. &0 < t /\ t < d
                           ==> abs(max (f r - j t r) (&0) -
                                   max (f r - g r) (&0)) < e)
        ==> beal_asym_le u x (\i. beal_lm_g_cost rho f g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `atreal (&0) within {t | &0 < t}`; `x:I->real`;
    `\t:real. beal_lm_g_cost rho f (j t)`; `beal_lm_g_cost rho f g`]
   BEAL_LM_G_LE_CONST_OF_TENDSTO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[trivial_limit; BEAL_PROF_EVENTUALLY_NHDS_GT] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real` MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `d1 / &2`)) THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC BEAL_LM_G_TENDSTO_COST THEN EXISTS_TAC `a:real` THEN
    ASM_REWRITE_TAC[tendsto_real; BEAL_PROF_EVENTUALLY_NHDS_GT] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `\n:num. {t | &0 < t /\ t < inv(&n + &1)}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LT_INV_EQ];
        X_GEN_TAC `Q:real->bool` THEN
        DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
        MP_TAC(SPEC `d1:real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
        X_GEN_TAC `t:real` THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        TRANS_TAC REAL_LT_TRANS `inv(&n + &1)` THEN
        ASM_REWRITE_TAC[] THEN TRANS_TAC REAL_LT_TRANS `inv(&n)` THEN ASM_SMT_TAC[REAL_LT_INV2]];
      EXISTS_TAC `d:real` THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[BEAL_PROF_EVENTUALLY_NHDS_GT]]);;

(* ------------------------------------------------------------------------- *)
(* Expressions built by joining or meeting vertical queries.                 *)
(* ------------------------------------------------------------------------- *)

(* The spans (rules atom, hi, lo). The first argument (raw temperature) is   *)
(* given on the whole line in inverse-frequency coordinates; negative        *)
(* arguments are used when finding an intersection.                          *)
let BEAL_LM_G_SPAN_RULES,BEAL_LM_G_SPAN_INDUCT,BEAL_LM_G_SPAN_CASES =
  new_inductive_definition
 `(!b s. &0 < s
         ==> beal_lm_g_span (Lm:beal_lm) (si:beal_sector) (S:beal_shape)
                            (a:real)
               (\u:real. b - s * u) (beal_lm_g_q Lm si S a b s)) /\
  (!f g P R.
        beal_lm_g_span Lm si S a f P /\ beal_lm_g_span Lm si S a g R
        ==> beal_lm_g_span Lm si S a
              (\u:real. max (f u) (g u)) (beal_pc_probe_sup P R)) /\
  (!f g P R.
        beal_lm_g_span Lm si S a f P /\ beal_lm_g_span Lm si S a g R
        ==> beal_lm_g_span Lm si S a
              (\u:real. min (f u) (g u))
              (beal_pc_probe_inf
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P R))`;;

(* the three rules atom, hi, lo *)
let [BEAL_LM_G_SPAN_ATOM; BEAL_LM_G_SPAN_HI; BEAL_LM_G_SPAN_LO] =
  map GEN_ALL (CONJUNCTS(SPEC_ALL BEAL_LM_G_SPAN_RULES));;

(* the probe of a span is a screen (by induction)                            *)
let BEAL_LM_G_SPAN_SCREEN = prove
 (`!p (Lm:beal_lm) si S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P
           ==> beal_lm_screen Lm si S P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`P:beal_lm_screen`; `f:real->real`] THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT THEN ASM_SMT_TAC[BEAL_LM_G_Q; beal_lm_screen;
    BEAL_PC_PROBE_SUP; BEAL_LM_SERIES; BEAL_PC_PROBE_INF]);;

(* strong induction: the hypotheses of the rules hi and lo also say that the *)
(* two arguments are spans                                                   *)
let BEAL_LM_G_SPAN_INDUCT_STRONG = prove
 (`!(Lm:beal_lm) si S a (Q:(real->real)->beal_lm_screen->bool).
        (!b s. &0 < s ==> Q (\u. b - s * u) (beal_lm_g_q Lm si S a b s)) /\
        (!f g P R.
              beal_lm_g_span Lm si S a f P /\ beal_lm_g_span Lm si S a g R /\
              Q f P /\ Q g R
              ==> Q (\u. max (f u) (g u)) (beal_pc_probe_sup P R)) /\
        (!f g P R.
              beal_lm_g_span Lm si S a f P /\ beal_lm_g_span Lm si S a g R /\
              Q f P /\ Q g R
              ==> Q (\u. min (f u) (g u))
                    (beal_pc_probe_inf
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P R))
        ==> !f P. beal_lm_g_span Lm si S a f P ==> Q f P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f P. beal_lm_g_span (Lm:beal_lm) si S a f P
          ==> beal_lm_g_span Lm si S a f P /\
              (Q:(real->real)->beal_lm_screen->bool) f P`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT THEN
  ASM_SIMP_TAC[BEAL_LM_G_SPAN_ATOM; BEAL_LM_G_SPAN_HI; BEAL_LM_G_SPAN_LO]);;

(* the three constructors up to pointwise equality of the raw temperature    *)
let BEAL_LM_G_SPAN_ATOM_ADJ = prove
 (`!(Lm:beal_lm) si S a b s j.
        &0 < s /\ (!u. j u = b - s * u)
        ==> beal_lm_g_span Lm si S a j (beal_lm_g_q Lm si S a b s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `j = (\u:real. b - s * u)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ASM_SIMP_TAC[BEAL_LM_G_SPAN_ATOM]]);;

let BEAL_LM_G_SPAN_HI_ADJ = prove
 (`!(Lm:beal_lm) si S a f g j P R.
        beal_lm_g_span Lm si S a f P /\ beal_lm_g_span Lm si S a g R /\
        (!u. j u = max (f u) (g u))
        ==> beal_lm_g_span Lm si S a j (beal_pc_probe_sup P R)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `j = (\u:real. max (f u) (g u))` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ASM_SIMP_TAC[BEAL_LM_G_SPAN_HI]]);;

let BEAL_LM_G_SPAN_LO_ADJ = prove
 (`!(Lm:beal_lm) si S a f g j P R.
        beal_lm_g_span Lm si S a f P /\ beal_lm_g_span Lm si S a g R /\
        (!u. j u = min (f u) (g u))
        ==> beal_lm_g_span Lm si S a j
              (beal_pc_probe_inf
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P R)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `j = (\u:real. min (f u) (g u))` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ASM_SIMP_TAC[BEAL_LM_G_SPAN_LO]]);;

(* the raw temperature of a span is antitone and onto *)
let BEAL_LM_G_SPAN_ANTI_ONTO = prove
 (`!(Lm:beal_lm) si S a f P.
        beal_lm_g_span Lm si S a f P
        ==> (!x y. x <= y ==> f y <= f x) /\ (!h. ?u. f u = h)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`P:beal_lm_screen`; `f:real->real`] THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `s * x <= s * y ==> b - s * y <= b - s * x`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `h:real` THEN EXISTS_TAC `(b - h) / s` THEN
      ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      X_GEN_TAC `h:real` THEN
      UNDISCH_TAC `!h. ?u. (g:real->real) u = h` THEN
      DISCH_THEN(X_CHOOSE_TAC `y:real` o SPEC `h:real`) THEN
      UNDISCH_TAC `!h. ?u. (f:real->real) u = h` THEN
      DISCH_THEN(X_CHOOSE_TAC `x:real` o SPEC `h:real`) THEN
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`])) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      X_GEN_TAC `h:real` THEN
      UNDISCH_TAC `!h. ?u. (g:real->real) u = h` THEN
      DISCH_THEN(X_CHOOSE_TAC `y:real` o SPEC `h:real`) THEN
      UNDISCH_TAC `!h. ?u. (f:real->real) u = h` THEN
      DISCH_THEN(X_CHOOSE_TAC `x:real` o SPEC `h:real`) THEN
      ASM_SMT_TAC[]]]);;

let beal_lm_g_clip = new_definition
 `beal_lm_g_clip (a:real) (f:real->real) = \r. max a (f (inv r))`;;

let BEAL_LM_G_CLIP_HI = prove
 (`!a f g.
           (beal_lm_g_clip a (\u. max (f u) (g u))) =
             (\r. max ((beal_lm_g_clip a f) r) ((beal_lm_g_clip a g) r))`,
  REWRITE_TAC[beal_lm_g_clip; FUN_EQ_THM] THEN REAL_ARITH_TAC);;

let BEAL_LM_G_CLIP_LO = prove
 (`!a f g.
           (beal_lm_g_clip a (\u. min (f u) (g u))) =
             (\r. min ((beal_lm_g_clip a f) r) ((beal_lm_g_clip a g) r))`,
  REWRITE_TAC[beal_lm_g_clip; FUN_EQ_THM] THEN REAL_ARITH_TAC);;

let BEAL_LM_G_CLIP_ATOM = prove
 (`!a b s.
           (beal_lm_g_clip a (\u. b - s * u)) = (beal_lm_g_line a b s)`,
  REWRITE_TAC[beal_lm_g_clip; BEAL_LM_G_LINE; real_div]);;

(* the clipped profile of a span is radial (by induction)                    *)
let BEAL_LM_G_SPAN_RADIAL = prove
 (`!(Lm:beal_lm) si S a h f P.
           beal_lm_g_span Lm si S a f P
           ==> beal_prof_radial h (beal_lm_g_clip h f)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`P:beal_lm_screen`; `f:real->real`] THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT THEN
  REWRITE_TAC[BEAL_LM_G_CLIP_ATOM; BEAL_LM_G_CLIP_HI; BEAL_LM_G_CLIP_LO] THEN
  ASM_SMT_TAC[BEAL_LM_G_RADIAL_LINE; BEAL_PROF_RADIAL_SUP; BEAL_PROF_RADIAL_INF]);;

let BEAL_LM_G_SPAN_LIPSCHITZ = prove
 (`!p (Lm:beal_lm) si S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P
           ==> eventually (\s. !x y. x <= y ==> f x + s * x <= f y + s * y) at_posinfinity`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`P:beal_lm_screen`; `f:real->real`] THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b:real`; `t:real`] THEN DISCH_TAC THEN
    EXISTS_TAC `t:real` THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (s - t) * (y - x)
      ==> (b - t * x) + s * x <= (b - t * y) + s * y`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b1:real`)
                               (X_CHOOSE_TAC `b2:real`)) THEN
    EXISTS_TAC `max b1 b2` THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:real->real) x + s * x <= f y + s * y /\
      (g:real->real) x + s * x <= g y + s * y`
    MP_TAC THENL
     [ASM_MESON_TAC[REAL_ARITH `max b1 b2 <= s ==> b1 <= s /\ b2 <= s`];
      REAL_ARITH_TAC];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b1:real`)
                               (X_CHOOSE_TAC `b2:real`)) THEN
    EXISTS_TAC `max b1 b2` THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:real->real) x + s * x <= f y + s * y /\
      (g:real->real) x + s * x <= g y + s * y`
    MP_TAC THENL
     [ASM_MESON_TAC[REAL_ARITH `max b1 b2 <= s ==> b1 <= s /\ b2 <= s`];
      REAL_ARITH_TAC]]);;

let BEAL_LM_G_SPAN_TAP_LE = prove
 (`!p (Lm:beal_lm) si S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P
           ==> beal_pc_probe_le
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)) P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`P:beal_lm_screen`; `f:real->real`] THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT_STRONG THEN
  ASM_SMT_TAC[BEAL_LM_G_TAP_LE_Q; BEAL_PC_PROBE_LE_TRANS; BEAL_PC_PROBE_LE_SUP_LEFT;
    BEAL_PC_PROBE_LE_INF; beal_lm_screen; BEAL_LM_SERIES; BEAL_LM_G_SPAN_SCREEN;
      BEAL_LM_SCREEN_TAP]);;

let BEAL_LM_G_SPAN_RES = prove
 (`!p (Lm:beal_lm) si sj S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P /\
           beal_cone_sector_le sj si
           ==> beal_lm_g_span Lm sj S a f
                 (beal_pc_probe_res (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P sj)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`P:beal_lm_screen`; `f:real->real`] THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT_STRONG THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_G_RES_Q; REAL_LT_IMP_LE; BEAL_LM_G_SPAN_ATOM];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`; `sj:beal_sector`;
      `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
      `P:beal_lm_screen`; `R:beal_lm_screen`] BEAL_PC_PROBE_RES_SUP) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[beal_lm_screen; BEAL_LM_SERIES; BEAL_LM_G_SPAN_SCREEN];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC BEAL_LM_G_SPAN_HI THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`; `sj:beal_sector`;
      `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
      `P:beal_lm_screen`; `R:beal_lm_screen`] BEAL_PC_PROBE_RES_INF) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[beal_lm_screen; BEAL_LM_SERIES; BEAL_LM_G_SPAN_SCREEN];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC BEAL_LM_G_SPAN_LO THEN ASM_REWRITE_TAC[]]);;

let BEAL_LM_G_SPAN_SHIFT = prove
 (`!p (Lm:beal_lm) si S a f P t.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P
           ==> beal_lm_g_span Lm si S (a + t) (\u. f u + t)
                 (beal_pc_probe_shift (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`P:beal_lm_screen`; `f:real->real`] THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT_STRONG THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_LM_G_SHIFT_Q; REAL_LT_IMP_LE] THEN
    ASM_SMT_TAC[BEAL_LM_G_SPAN_ATOM_ADJ];
    ASM_SMT_TAC[BEAL_PC_PROBE_SHIFT_SUP; beal_lm_screen; BEAL_LM_SERIES; BEAL_LM_G_SPAN_SCREEN;
      BEAL_LM_G_SPAN_HI_ADJ];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
      `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
      `P:beal_lm_screen`; `R:beal_lm_screen`; `beal_cone_up t`]
     BEAL_PC_PROBE_SHIFT_INF) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[beal_lm_screen; BEAL_LM_SERIES; BEAL_LM_G_SPAN_SCREEN];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC BEAL_LM_G_SPAN_LO_ADJ THEN
    ASM_SMT_TAC[]]);;

let BEAL_LM_G_SPAN_MAJORANT = prove
 (`!p (Lm:beal_lm) si S a f P h u.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P /\
           a <= h /\
           f u <= h
           ==> eventually (\s. beal_pc_probe_le P (beal_lm_g_q Lm si S h (h + s * u) s))
                 at_posinfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `(f:real->real) u <= h` THEN
  UNDISCH_TAC `beal_lm_g_span (Lm:beal_lm) si S a f P` THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`P:beal_lm_screen`; `f:real->real`] THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT_STRONG THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b:real`; `t:real`] THEN DISCH_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `t:real` THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_lm_g_q (Lm:beal_lm) si S h b t` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
        `b:real`; `h:real`; `t:real`] BEAL_LM_G_Q_FLOOR) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[BEAL_PC_PROBE_LE_SUP_LEFT];
      ALL_TAC] THEN
    TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_lm_g_q (Lm:beal_lm) si S h (h + t * u) t` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_G_Q_MONO];
      ALL_TAC] THEN
    TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_pc_probe_sup (beal_lm_g_q (Lm:beal_lm) si S h h (&0))
      (beal_lm_g_q (Lm:beal_lm) si S h (h + s * u) s)` THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC_ALL BEAL_BOSE_LAWS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS) THEN
      DISCH_THEN(MP_TAC o SPECL
       [`si:beal_sector`; `S:beal_shape`; `beal_cone_up h`; `beal_cone_up h`;
        `beal_cone_up (h + s * u)`; `&0`; `s:real`; `t / s`] o
       MATCH_MP BEAL_LM_QUERY_LAWS_QUERY_INTERP) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_LDIV_EQ];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM BEAL_CONE_UP_MUL; GSYM BEAL_CONE_UP_ADD;
                  beal_lm_g_q] THEN
      SUBGOAL_THEN
       `(&1 - t / s) * h + t / s * (h + s * u) = h + t * u /\
        (&1 - t / s) * &0 + t / s * s = t`
       (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_PC_PROBE_SUP_LE; BEAL_PC_PROBE_LE_REFL; BEAL_LM_G_Q_EQ_TAP;
      BEAL_LM_G_TAP_LE_Q];
    ASM_SMT_TAC[BEAL_PC_PROBE_SUP_LE];
    REWRITE_TAC[REAL_MIN_LE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN (fun th -> FIRST_X_ASSUM(MP_TAC o C MP th))) THEN
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[BEAL_PC_PROBE_LE_TRANS; BEAL_PC_PROBE_INF_LE_LEFT;
      BEAL_PC_PROBE_INF_LE_RIGHT; BEAL_LM_SERIES;
      BEAL_LM_G_SPAN_SCREEN; beal_lm_screen]]);;

let BEAL_LM_G_SPAN_LE_TAP = prove
 (`!p (Lm:beal_lm) si S a f P h.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P /\
           a <= h /\
           f (&0) <= h
           ==> beal_pc_probe_le P
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `f:real->real`; `P:beal_lm_screen`; `h:real`; `&0`]
   BEAL_LM_G_SPAN_MAJORANT) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge; REAL_MUL_RZERO;
                  REAL_ADD_RID] THEN
  ASM_SMT_TAC[BEAL_LM_G_Q_EQ_TAP]);;

let BEAL_LM_G_SPAN_LAYER_MONO = prove
 (`!p (Lm:beal_lm) si S P R (X:beal_lm_screen) (Y:beal_lm_screen).
           beal_lm_local_model p Lm /\
           beal_lm_screen Lm si S P /\
           beal_lm_screen Lm si S R /\
           beal_lm_screen Lm si S X /\
           beal_lm_screen Lm si S Y /\
           beal_pc_probe_le P R /\
           beal_pc_probe_le X Y
           ==> beal_asym_le beal_lm_u
                 (\i. (beal_pc_probe_defect (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P X) i -
                    (beal_pc_probe_defect (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P Y) i)
                 (\i. (beal_pc_probe_defect (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) R X) i -
                    (beal_pc_probe_defect (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) R Y) i)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_lm_screen]) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `R:beal_lm_screen`; `beal_pc_probe_sup (P:beal_lm_screen) Y`;
    `R:beal_lm_screen`; `beal_pc_probe_sup (P:beal_lm_screen) X`]
   BEAL_PC_PROBE_DEFECT_MONO) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_LE_REFL; BEAL_PC_PROBE_SUP_MONO; BEAL_LM_SERIES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe_sup (R:beal_lm_screen) P = R`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_PROBE_SUP_EQ_LEFT]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_pc_probe_defect; BEAL_LM_SERIES_CLAUSES; GSYM BEAL_PC_PROBE_SUP_ASSOC] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

let BEAL_LM_G_SPAN_LAYER_PT = prove
 (`!f b h s u r de.
           (!x y. x <= y ==> f y <= f x) /\
           f u = h /\
           &0 <= s /\
           &0 <= de
           ==> max ((beal_lm_g_line h (h + s * u) s) r - h) (&0) - max
                 ((beal_lm_g_line h (h + s * u) s) r - (h + de)) (&0) <= max
                 ((beal_lm_g_clip b f) r - (h - de)) (&0) - max ((beal_lm_g_clip b f) r - h) (&0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_LM_G_LINE; beal_lm_g_clip; real_div] THEN
  DISJ_CASES_TAC(REAL_ARITH `inv r <= u \/ u <= inv r`) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`inv r:real`; `u:real`]) THEN
    ASM_SMT_TAC[];
    SUBGOAL_THEN `&0 <= s * (inv r - u)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_LDISTRIB] THEN ASM_REAL_ARITH_TAC]);;

(* The upper estimate on capacity, with the floor lagging by the mesh *)
let BEAL_LM_G_SPAN_LAG = prove
 (`!p (Lm:beal_lm) si S a b h f P de.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P /\
           &0 < de /\
           b <= a - de /\
           a <= h
           ==> beal_asym_le beal_lm_u
                 (beal_pc_probe_defect (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P
                    (beal_pc_probe_tap (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up h)))
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) (beal_lm_g_clip b f)
                         (\r. h - de)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(SPEC `(f:real->real) (&0) - h`
   (MATCH_MP REAL_ARCH (ASSUME `&0 < de`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN REWRITE_TAC[IMP_IMP] THEN
  SUBGOAL_THEN
   `beal_pc_series (beal_lm_series (Lm:beal_lm)) /\
    beal_lm_screen Lm si S P /\
    beal_prof_spectrum (beal_lm_mu_shape Lm si S (&1)) /\
    (!x y. x <= y ==> (f:real->real) y <= f x) /\
    (!c. beal_prof_radial c (beal_lm_g_clip c f))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_G_SPAN_SCREEN;
                  BEAL_LM_G_SPECTRUM_MU_SHAPE; BEAL_LM_G_SPAN_ANTI_ONTO;
                  BEAL_LM_G_SPAN_RADIAL];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`h:real`; `n:num`] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `h:real` THEN REWRITE_TAC[REAL_MUL_LZERO] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_LM_G_SPAN_LE_TAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
      `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
      `P:beal_lm_screen`;
      `beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up h)`]
     BEAL_PC_PROBE_DEFECT_EQ_ZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM beal_lm_screen] THEN
      ASM_MESON_TAC[BEAL_LM_SCREEN_TAP];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `beal_lm_g_clip b f`;
      `(\r. h - de):real->real`] BEAL_LM_G_COST_NONNEG) THEN
    REWRITE_TAC[BEAL_LM_MU_SHAPE_MEAS; BEAL_LM_SERIES_CLAUSES; IMP_IMP] THEN
    DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `h:real` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h + de:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(h + de) - de:real = h`] THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MP_TAC(SPEC `h:real` (CONJUNCT2(MATCH_MP BEAL_LM_G_SPAN_ANTI_ONTO
   (ASSUME `beal_lm_g_span (Lm:beal_lm) si S a f P`)))) THEN
  DISCH_THEN(X_CHOOSE_TAC `u:real`) THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_SPAN_MAJORANT) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:real` (MP_TAC o SPEC `max b0 (&1)`)) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = max b0 (&1)` THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
    `P:beal_lm_screen`; `beal_lm_g_q (Lm:beal_lm) si S h (h + s * u) s`;
    `beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up h)`;
    `beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up (h + de))`]
   BEAL_LM_G_SPAN_LAYER_MONO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_G_Q];
      ASM_MESON_TAC[BEAL_LM_SCREEN_TAP];
      ASM_MESON_TAC[BEAL_LM_SCREEN_TAP];
      MATCH_MP_TAC BEAL_PC_PROBE_TAP_MONO THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[BEAL_LM_QUERY_GROUPS];
        MATCH_MP_TAC BEAL_LM_G_UP_LE THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `h:real`;
    `h + s * u:real`; `h:real`; `s:real`] BEAL_LM_G_DEFECT_Q_TAP) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `h:real`;
    `h + s * u:real`; `h + de:real`; `s:real`] BEAL_LM_G_DEFECT_Q_TAP) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; REAL_LE_ADDR; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN
   `beal_lm_g_cost (beal_lm_mu_shape (Lm:beal_lm) si S (&1))
      (beal_lm_g_line h (h + s * u) s) (\r. h) -
    beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1))
      (beal_lm_g_line h (h + s * u) s) (\r. h + de) <=
    beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1))
      (beal_lm_g_clip b f) (\r. h - de) -
    beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1))
      (beal_lm_g_clip b f) (\r. h)`
  MP_TAC THENL
   [REWRITE_TAC[beal_lm_g_cost] THEN
    SUBGOAL_THEN
     `beal_meas_integrable_on (beal_lm_mu_shape (Lm:beal_lm) si S (&1)) (:real)
        (\r. max (beal_lm_g_line h (h + s * u) s r - h) (&0)) /\
      beal_meas_integrable_on (beal_lm_mu_shape Lm si S (&1)) (:real)
        (\r. max (beal_lm_g_line h (h + s * u) s r - (h + de)) (&0)) /\
      beal_meas_integrable_on (beal_lm_mu_shape Lm si S (&1)) (:real)
        (\r. max (beal_lm_g_clip b f r - (h - de)) (&0)) /\
      beal_meas_integrable_on (beal_lm_mu_shape Lm si S (&1)) (:real)
        (\r. max (beal_lm_g_clip b f r - h) (&0))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC BEAL_LM_G_COST_INT_OF_LE THENL
       [MAP_EVERY EXISTS_TAC [`h:real`; `h:real`];
        MAP_EVERY EXISTS_TAC [`h:real`; `h + de:real`];
        MAP_EVERY EXISTS_TAC [`b:real`; `h - de:real`];
        MAP_EVERY EXISTS_TAC [`b:real`; `h:real`]] THEN
      ASM_SIMP_TAC[ETA_AX; BEAL_PROF_RADIAL_CONST; BEAL_LM_G_RADIAL_LINE] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM BEAL_MEAS_INTEGRAL_SUB] THEN
    MATCH_MP_TAC BEAL_LM_G_INTEGRAL_LE THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUB THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUB THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[BEAL_LM_G_SPAN_LAYER_PT]];
    ALL_TAC] THEN
  REMOVE_THEN "ih" MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

let BEAL_LM_G_SPAN_CAP_LE = prove
 (`!p (Lm:beal_lm) si S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P
           ==> beal_asym_le beal_lm_u
                 (beal_pc_probe_cap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up a))
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) (beal_lm_g_clip a f) (\r. a)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_lm_g_cost (beal_lm_mu_shape (Lm:beal_lm) si S (&1))
      (beal_lm_g_clip a f) (\r. a) =
    beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1))
      (beal_lm_g_clip (a - &1) f) (\r. a)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_LM_G_COST_CONGR THEN
    ASM_SIMP_TAC[beal_lm_g_clip; BEAL_LM_G_SPECTRUM_MU_SHAPE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `P:beal_lm_screen`; `beal_cone_up a`] BEAL_PC_PROBE_DEFECT_TAP_RIGHT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_LM_G_SPAN_TAP_LE THEN ASM_MESON_TAC[];
    REWRITE_TAC[BEAL_LM_SERIES_CLAUSES; beal_asym_eq] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  TRANS_TAC BEAL_ASYM_LE_TRANS `beal_pc_probe_defect (beal_lm_series (Lm:beal_lm)) si (\i.
    beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_pc_probe_tap (beal_lm_series Lm) si (\i.
    beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC BEAL_LM_G_LE_COST_LIMIT THEN
  MAP_EVERY EXISTS_TAC [`a - &1`; `(\t r. a - t):real->real->real`] THEN
  ASM_SIMP_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE; BEAL_LM_G_SPAN_RADIAL] THEN CONJ_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; REAL_MEASURABLE_ON_CONST] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_LM_G_SPAN_LAG THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let BEAL_LM_G_SPAN_CAP_STEP = prove
 (`!p (Lm:beal_lm) si S a f g P R.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P /\
           beal_lm_g_span Lm si S a g R /\
           beal_asym_eq beal_lm_u
             (beal_pc_probe_cap (beal_lm_series Lm) si
                (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up a))
             (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) (beal_lm_g_clip a f) (\r. a))) /\
           beal_asym_eq beal_lm_u
             (beal_pc_probe_cap (beal_lm_series Lm) si
                (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) R (beal_cone_up a))
             (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) (beal_lm_g_clip a g) (\r. a)))
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_cap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_pc_probe_sup P R)
                    (beal_cone_up a))
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1))
                         (beal_lm_g_clip a (\u. max (f u) (g u))) (\r. a))) /\
                 beal_asym_eq beal_lm_u
                 (beal_pc_probe_cap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (beal_pc_probe_inf (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P R)
                    (beal_cone_up a))
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1))
                         (beal_lm_g_clip a (\u. min (f u) (g u))) (\r. a)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `(\u. max (f u) (g u)):real->real`;
    `beal_pc_probe_sup (P:beal_lm_screen) R`] BEAL_LM_G_SPAN_CAP_LE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_LM_G_SPAN_HI]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `(\u. min (f u) (g u)):real->real`;
    `beal_pc_probe_inf
       (\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))
       (P:beal_lm_screen) R`] BEAL_LM_G_SPAN_CAP_LE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_LM_G_SPAN_LO]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `P:beal_lm_screen`; `R:beal_lm_screen`]
   BEAL_PC_PROBE_LEN_SUP_ADD_LEN_INF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_lm_screen; BEAL_LM_SERIES; BEAL_LM_G_SPAN_SCREEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `a:real`;
    `beal_lm_g_clip a f`; `beal_lm_g_clip a g`]
   BEAL_LM_G_COST_SUP_ADD_INF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE; BEAL_LM_G_SPAN_RADIAL];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_LM_G_CLIP_HI; BEAL_LM_G_CLIP_LO; beal_pc_probe_cap;
              BEAL_LM_SERIES_CLAUSES; IMP_IMP; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

let BEAL_LM_G_SPAN_CAP = prove
 (`!p (Lm:beal_lm) si S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_cap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up a))
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) (beal_lm_g_clip a f) (\r. a)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`P:beal_lm_screen`; `f:real->real`] THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT_STRONG THEN
  ASM_SIMP_TAC[BEAL_LM_G_CLIP_ATOM; BEAL_LM_G_CAP_Q; BEAL_LM_G_SPAN_CAP_STEP]);;

let BEAL_LM_G_SPAN_DEFECT = prove
 (`!p (Lm:beal_lm) si S a f g P R.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P /\
           beal_lm_g_span Lm si S a g R
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_defect (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P R)
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) (beal_lm_g_clip a f)
                         (beal_lm_g_clip a g)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `(\u. max (f u) (g u)):real->real`;
    `beal_pc_probe_sup (P:beal_lm_screen) R`] BEAL_LM_G_SPAN_CAP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_LM_G_SPAN_HI]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `g:real->real`; `R:beal_lm_screen`] BEAL_LM_G_SPAN_CAP) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `a:real`;
    `beal_lm_g_clip a f`; `beal_lm_g_clip a g`] BEAL_LM_G_COST_EQ_SUB) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE; BEAL_LM_G_SPAN_RADIAL];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_LM_G_CLIP_HI; beal_pc_probe_cap; beal_pc_probe_defect;
              IMP_IMP; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

(* the pull of a vertical query by a scalar, at a higher floor               *)
let BEAL_LM_G_PULL_Q_RAISE = prove
 (`!p (Lm:beal_lm) si S a b h s c k.
        beal_lm_local_model p Lm /\ beal_lm_g_score Lm c k /\
        &0 <= s /\ a <= h
        ==> beal_pc_probe_pull (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_g_q Lm si S a b s) (beal_cone_up h)
              (beal_lm_g_sc Lm S c) =
            beal_lm_g_q Lm si S h b (s + k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_LM_G_PULL_SC_RAISE; BEAL_LM_G_Q; BEAL_LM_G_PULL_Q] THEN
  MATCH_MP_TAC BEAL_LM_G_Q_FLOOR THEN ASM_SMT_TAC[BEAL_LM_G_SCORE_NONNEG]);;

let BEAL_LM_G_SPAN_PULL_LE = prove
 (`!p (Lm:beal_lm) si S a h f P c k.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P /\
           a <= h /\
           beal_lm_g_score Lm c k
           ==> ?R. beal_lm_g_span Lm si S h (\u. f u - k * u) R /\
                 beal_pc_probe_le
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up h)
                    (beal_lm_g_sc Lm S c)) R`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_G_SCORE_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_series (beal_lm_series (Lm:beal_lm)) /\
    beal_pc_groups (\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)) /\
    (!i. group_homomorphism
           ((\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)) i,
            (\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)) i)
           (beal_lm_g_sc Lm S (c:B) i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS; BEAL_LM_G_SC];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`P:beal_lm_screen`; `f:real->real`] THEN
  MATCH_MP_TAC BEAL_LM_G_SPAN_INDUCT_STRONG THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `beal_lm_g_q (Lm:beal_lm) si S h b (s + k)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_LM_G_SPAN_ATOM_ADJ THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ASM_SIMP_TAC[BEAL_LM_G_PULL_Q_RAISE; REAL_LT_IMP_LE; BEAL_PC_PROBE_LE_REFL]];
    ALL_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `R1:beal_lm_screen` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `R2:beal_lm_screen` STRIP_ASSUME_TAC)))) THENL
   [EXISTS_TAC `beal_pc_probe_sup (R1:beal_lm_screen) R2` THEN ASM_SMT_TAC[BEAL_LM_G_SPAN_HI_ADJ;
      BEAL_PC_PROBE_PULL_SUP; beal_lm_screen; BEAL_LM_G_SPAN_SCREEN; BEAL_PC_PROBE_SUP_MONO];
    EXISTS_TAC
     `beal_pc_probe_inf
        (\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))
        (R1:beal_lm_screen) R2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_LM_G_SPAN_LO_ADJ THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `beal_lm_screen (Lm:beal_lm) si S P /\ beal_lm_screen Lm si S R /\
      beal_lm_screen Lm si S R1 /\ beal_lm_screen Lm si S R2`
    MP_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_G_SPAN_SCREEN]; ALL_TAC] THEN
    REWRITE_TAC[beal_lm_screen] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_PC_PROBE_LE_INF THEN
    MAP_EVERY EXISTS_TAC [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`] THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_PULL; BEAL_PC_PROBE_INF] THEN
    CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_PROBE_LE_TRANS)) THEN
    ASM_SMT_TAC[BEAL_PC_PROBE_PULL_MONO; BEAL_PC_PROBE_INF; BEAL_PC_PROBE_INF_LE_LEFT;
      BEAL_PC_PROBE_INF_LE_RIGHT]]);;

(* Comparing with a steep line through a crossing point                      *)
let BEAL_LM_G_SPAN_THROUGH = prove
 (`!a b h k s f x r.
           a <= h /\
           &0 <= k /\
           (!y z. y <= z ==> f z - k * z <= f y - k * y) /\
           f x - k * x = h /\
           (!y z. y <= z ==> f y + s * y <= f z + s * z) /\
           b = f x + s * x /\
           &0 < r
           ==> max ((beal_lm_g_clip a (\u. b - s * u)) r - (beal_lm_g_clip a f) r) (&0) =
                 ((beal_lm_g_clip h (\u. b - (s + k) * u)) r - h) -
                 ((beal_lm_g_clip h (\u. f u - k * u)) r - h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_g_clip] THEN
  SUBGOAL_THEN `&0 <= k * inv r` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `inv r <= x \/ x <= inv r`) THENL
   [UNDISCH_TAC `!y z. y <= z ==> (f:real->real) z - k * z <= f y - k * y` THEN
    DISCH_THEN(MP_TAC o SPECL [`inv r:real`; `x:real`]) THEN
    UNDISCH_TAC `!y z. y <= z ==> (f:real->real) y + s * y <= f z + s * z` THEN
    DISCH_THEN(MP_TAC o SPECL [`inv r:real`; `x:real`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `!y z. y <= z ==> (f:real->real) z - k * z <= f y - k * y` THEN
    DISCH_THEN(MP_TAC o SPECL [`x:real`; `inv r:real`]) THEN
    UNDISCH_TAC `!y z. y <= z ==> (f:real->real) y + s * y <= f z + s * z` THEN
    DISCH_THEN(MP_TAC o SPECL [`x:real`; `inv r:real`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let BEAL_LM_G_SPAN_PULL = prove
 (`!p (Lm:beal_lm) si S a h f P c k.
           beal_lm_local_model p Lm /\
           beal_lm_g_span Lm si S a f P /\
           a <= h /\
           beal_lm_g_score Lm c k
           ==> beal_lm_g_span Lm si S h (\u. f u - k * u)
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up h)
                    (beal_lm_g_sc Lm S c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_SPAN_PULL_LE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:beal_lm_screen` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_SCORE_NONNEG]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P /\
    beal_pc_probe (beal_lm_series Lm) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_lm_screen; BEAL_LM_G_SPAN_SCREEN]; ALL_TAC] THEN
  ABBREV_TAC
   `PP = beal_pc_probe_pull (beal_lm_series (Lm:beal_lm)) si
           (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
           (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up h)
           (beal_lm_g_sc Lm S (c:B))` THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) PP`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_PULL];
    ALL_TAC] THEN
  SUBGOAL_THEN `PP:beal_lm_screen = R` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC BEAL_PC_PROBE_EQ_OF_LEN_LE THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`] THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN
  (* the crossing point and the steep line through it *)
  MP_TAC(ISPECL
   [`Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `h:real`;
    `(\u. f u - k * u):real->real`; `R:beal_lm_screen`]
   BEAL_LM_G_SPAN_ANTI_ONTO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `x:real` o SPEC `h:real`)) THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_SPAN_LIPSCHITZ) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:real` (MP_TAC o SPEC `max b0 (&1)`)) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = max b0 (&1)` THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  ABBREV_TAC `b = (f:real->real) x + s * x` THEN
  SUBGOAL_THEN
   `beal_lm_g_span (Lm:beal_lm) si S a (\u. b - s * u)
      (beal_lm_g_q Lm si S a b s) /\
    beal_lm_g_span Lm si S h (\u. b - (s + k) * u)
      (beal_lm_g_q Lm si S h b (s + k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC BEAL_LM_G_SPAN_ATOM THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_PULL_Q_RAISE) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
  (* len Qh - len PP <= defect Qh PP <= defect Qa P, which is the cost of    *)
  (* the two clipped profiles; the two capacities at the floor h             *)
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `beal_lm_g_q (Lm:beal_lm) si S h b (s + k)`; `PP:beal_lm_screen`]
   BEAL_PC_PROBE_LEN_SUB_LE_DEFECT) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `beal_lm_g_q (Lm:beal_lm) si S a b s`; `P:beal_lm_screen`;
    `beal_lm_g_sc (Lm:beal_lm) S (c:B)`; `beal_cone_up h`]
   BEAL_PC_PROBE_DEFECT_PULL_LE) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `(\u. b - s * u):real->real`; `f:real->real`;
    `beal_lm_g_q (Lm:beal_lm) si S a b s`; `P:beal_lm_screen`]
   BEAL_LM_G_SPAN_DEFECT) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `h:real`;
    `(\u. b - (s + k) * u):real->real`;
    `beal_lm_g_q (Lm:beal_lm) si S h b (s + k)`] BEAL_LM_G_SPAN_CAP) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `h:real`;
    `(\u. f u - k * u):real->real`; `R:beal_lm_screen`]
   BEAL_LM_G_SPAN_CAP) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES] THEN
  (* E: the identity of the costs *)
  SUBGOAL_THEN
   `beal_lm_g_cost (beal_lm_mu_shape (Lm:beal_lm) si S (&1))
      (beal_lm_g_clip a (\u. b - s * u)) (beal_lm_g_clip a f) =
    beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1))
      (beal_lm_g_clip h (\u. b - (s + k) * u)) (\r. h) -
    beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1))
      (beal_lm_g_clip h (\u. f u - k * u)) (\r. h)`
  MP_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_G_COST_BASE; BEAL_LM_G_SPAN_RADIAL] THEN
    MP_TAC(ISPECL
     [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `(:real)`;
      `(\r. beal_lm_g_clip h (\u. b - (s + k) * u) r - h)`;
      `(\r. beal_lm_g_clip h (\u. (f:real->real) u - k * u) r - h)`]
     BEAL_MEAS_INTEGRAL_SUB) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_G_INTEGRABLE_BASE; ETA_AX; BEAL_LM_G_SPAN_RADIAL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[beal_lm_g_cost] THEN
    MATCH_MP_TAC BEAL_LM_G_INTEGRAL_CONGR THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_LM_G_SPAN_THROUGH THEN
    EXISTS_TAC `x:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pc_probe_cap; beal_pc_probe_defect;
              IMP_IMP; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Clipped representation by a lattice expression.                           *)
(* ------------------------------------------------------------------------- *)

let beal_lm_g_rep = new_definition
 `beal_lm_g_rep (Lm:beal_lm) (si:beal_sector) (S:beal_shape) (a:real)
                (f:real->real) (P:beal_lm_screen) <=>
     ?e. beal_lm_g_span Lm si S a e P /\
         (!r. &0 < r ==> beal_lm_g_clip a e r = f r)`;;

(* the probe of a representation is a screen                                 *)
let BEAL_LM_G_REP_SCREEN = prove
 (`!p (Lm:beal_lm) si S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_rep Lm si S a f P
           ==> beal_lm_screen Lm si S P`,
  REWRITE_TAC[beal_lm_g_rep] THEN MESON_TAC[BEAL_LM_G_SPAN_SCREEN]);;

let BEAL_LM_G_REP_CONGR = prove
 (`!(Lm:beal_lm) si S a f g P.
           beal_lm_g_rep Lm si S a f P /\
           (!r. &0 < r ==> f r = g r)
           ==> beal_lm_g_rep Lm si S a g P`,
  REWRITE_TAC[beal_lm_g_rep] THEN MESON_TAC[]);;

let BEAL_LM_G_REP_ATOM = prove
 (`!(Lm:beal_lm) si S a b s.
           &0 < s
           ==> beal_lm_g_rep Lm si S a (beal_lm_g_line a b s) (beal_lm_g_q Lm si S a b s)`,
  ASM_SMT_TAC[beal_lm_g_rep; BEAL_LM_G_SPAN_ATOM; BEAL_LM_G_CLIP_ATOM]);;

let BEAL_LM_G_REP_SUP = prove
 (`!(Lm:beal_lm) si S a f g P R.
           beal_lm_g_rep Lm si S a f P /\
           beal_lm_g_rep Lm si S a g R
           ==> beal_lm_g_rep Lm si S a (\r. max (f r) (g r)) (beal_pc_probe_sup P R)`,
  REWRITE_TAC[beal_lm_g_rep] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `e1:real->real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `e2:real->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(\u. max (e1 u) (e2 u)):real->real` THEN
  ASM_SIMP_TAC[BEAL_LM_G_SPAN_HI; BEAL_LM_G_CLIP_HI]);;

let BEAL_LM_G_REP_INF = prove
 (`!(Lm:beal_lm) si S a f g P R.
           beal_lm_g_rep Lm si S a f P /\
           beal_lm_g_rep Lm si S a g R
           ==> beal_lm_g_rep Lm si S a (\r. min (f r) (g r))
                 (beal_pc_probe_inf (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P R)`,
  REWRITE_TAC[beal_lm_g_rep] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `e1:real->real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `e2:real->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(\u. min (e1 u) (e2 u)):real->real` THEN
  ASM_SIMP_TAC[BEAL_LM_G_SPAN_LO; BEAL_LM_G_CLIP_LO]);;

let BEAL_LM_G_REP_DEFECT = prove
 (`!p (Lm:beal_lm) si S a f g P R.
           beal_lm_local_model p Lm /\
           beal_lm_g_rep Lm si S a f P /\
           beal_lm_g_rep Lm si S a g R
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_defect (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P R)
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) f g))`,
  REWRITE_TAC[beal_lm_g_rep] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `e1:real->real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `e2:real->real` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `beal_lm_g_cost (beal_lm_mu_shape (Lm:beal_lm) si S (&1)) f g =
    beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1))
                   (beal_lm_g_clip a e1) (beal_lm_g_clip a e2)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_COST_CONGR; BEAL_LM_G_SPECTRUM_MU_SHAPE];
    MATCH_MP_TAC BEAL_LM_G_SPAN_DEFECT THEN ASM_MESON_TAC[]]);;

let BEAL_LM_G_REP_LE = prove
 (`!p (Lm:beal_lm) si S a f g P R.
           beal_lm_local_model p Lm /\
           beal_lm_g_rep Lm si S a f P /\
           beal_lm_g_rep Lm si S a g R /\
           (!r. &0 < r ==> f r <= g r)
           ==> beal_pc_probe_le P R`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `P:beal_lm_screen`; `R:beal_lm_screen`] BEAL_PC_PROBE_DEFECT_EQ_ZERO) THEN
  REWRITE_TAC[GSYM beal_lm_screen; BEAL_LM_SERIES_CLAUSES] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_SERIES; BEAL_LM_G_REP_SCREEN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_REP_DEFECT) THEN
  ASM_SIMP_TAC[BEAL_LM_G_COST_OF_LE; BEAL_LM_G_SPECTRUM_MU_SHAPE]);;

let BEAL_LM_G_REP_RES = prove
 (`!p (Lm:beal_lm) si sj S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_rep Lm si S a f P /\
           beal_cone_sector_le sj si
           ==> beal_lm_g_rep Lm sj S a f
                 (beal_pc_probe_res (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P sj)`,
  ASM_SMT_TAC[beal_lm_g_rep; BEAL_LM_G_SPAN_RES]);;

let BEAL_LM_G_REP_SHIFT = prove
 (`!p (Lm:beal_lm) si S a f P t.
           beal_lm_local_model p Lm /\
           beal_lm_g_rep Lm si S a f P
           ==> beal_lm_g_rep Lm si S (a + t) (\r. f r + t)
                 (beal_pc_probe_shift (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up t))`,
  REWRITE_TAC[beal_lm_g_rep] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `(\u. e u + t):real->real` THEN ASM_SMT_TAC[BEAL_LM_G_SPAN_SHIFT; beal_lm_g_clip]);;

let BEAL_LM_G_REP_PULL = prove
 (`!p (Lm:beal_lm) si S a h f P c k.
           beal_lm_local_model p Lm /\
           beal_lm_g_rep Lm si S a f P /\
           a <= h /\
           beal_lm_g_score Lm c k
           ==> beal_lm_g_rep Lm si S h (beal_lm_g_bend h k f)
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up h)
                    (beal_lm_g_sc Lm S c))`,
  REWRITE_TAC[beal_lm_g_rep] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `(\u. e u - k * u):real->real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_LM_G_SPAN_PULL THEN ASM_MESON_TAC[];
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= k * inv r` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; BEAL_LM_G_SCORE_NONNEG];
      ALL_TAC] THEN
    REWRITE_TAC[beal_lm_g_clip; beal_lm_g_bend; real_div] THEN
    ASM_REAL_ARITH_TAC]);;

let BEAL_LM_G_REP_RAISE = prove
 (`!p (Lm:beal_lm) si S a h f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_rep Lm si S a f P /\
           a <= h
           ==> beal_lm_g_rep Lm si S h (\r. max h (f r))
                 (beal_pc_probe_sup P
                    (beal_pc_probe_tap (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up h)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_LM_G_PULL_ONE; BEAL_LM_G_REP_SCREEN] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `h:real`; `f:real->real`; `P:beal_lm_screen`;
    `ring_1 (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`; `&0`]
   BEAL_LM_G_REP_PULL) THEN
  ASM_SIMP_TAC[BEAL_LM_G_SCORE_ONE; beal_lm_g_bend; real_div; REAL_MUL_LZERO; REAL_SUB_RZERO]);;

type_invention_error := false;;
