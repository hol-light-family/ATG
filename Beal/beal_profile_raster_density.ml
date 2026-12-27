(* ========================================================================= *)
(* The certified profiles are dense among the radial profiles in the defect  *)
(* of a spectrum: approximation from below by a finite supremum of a         *)
(* countable, then of a local, covering family; a lower semicontinuous       *)
(* majorant; the tent functions and their certificates; density.             *)
(*                                                                           *)
(*   BEAL_LM_G_APPROX_OF_COUNTABLE                                           *)
(*       countably many profiles with a property closed under max that cover *)
(*       f from below pointwise: one profile with the property approximates  *)
(*       f from below in defect                                              *)
(*   BEAL_LM_G_APPROX_OF_LOCAL                                               *)
(*       the same for profiles that cover f from below locally               *)
(*   BEAL_LM_G_EXISTS_LSC                                                    *)
(*       a lower semicontinuous majorant arbitrarily close in defect         *)
(*   BEAL_LM_G_RADIAL_TENT, BEAL_LM_G_CERT_TENT                              *)
(*       a tent is radial and has a certified probe                          *)
(*   BEAL_LM_G_LOCAL_TENT                                                    *)
(*       below a lower semicontinuous radial profile f with t < f r there is *)
(*       a tent that is at least t near r                                    *)
(*   BEAL_LM_G_CERT_DENSE                                                    *)
(*       density: a certified profile within e of the radial profile f in    *)
(*       both costs                                                          *)
(*   BEAL_LM_G_DENSITY_INV_NEAR                                              *)
(*       a lemma: inversion is continuous at a positive point, with          *)
(*       positivity of the nearby points                                     *)
(* The file has no definition.                                               *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_raster_basic.ml to                         *)
(* Beal/beal_profile_raster_inverse.ml).                                     *)
(* - The property of profiles is a variable p:(real->real)->bool (these      *)
(*   statements mention no local model, so the letter is free).              *)
(* - The countable nonempty index set of BEAL_LM_G_APPROX_OF_COUNTABLE is a  *)
(*   set k:J->bool with COUNTABLE k and ~(k = {}).                           *)
(* - That g is lower semicontinuous is written out: !x y. y < g x ==> ?d.    *)
(*   &0 < d /\ !x'. abs(x' - x) < d ==> y < g x'; that t <= g x for all x    *)
(*   near r is ?d. &0 < d /\ !x. abs(x - r) < d ==> t <= g x (the point r    *)
(*   included; the net atreal r excludes it).                                *)
(* - The tent is (\r. min (beal_lm_g_line a b s r) (beal_lm_g_line a h (--s) *)
(*   r)); the line with a negative slope is the same lambda term.            *)
(* - Radial profiles are Lebesgue measurable (real_measurable_on in          *)
(*   beal_prof_radial); all seven statements hold for this class             *)
(*   (BEAL_LM_G_EXISTS_LSC: by the statement of the support file named       *)
(*   below).                                                                 *)
(* - BEAL_LM_G_CERT_TENT, BEAL_LM_G_CERT_DENSE: the probe of the conclusion  *)
(*   is stated to be a screen inside the existential.                        *)
(* - The hypothesis of the two approximation lemmas that p is closed under   *)
(*   max is written with bound variables g', h'.                             *)
(* The Bose laws: BEAL_LM_G_CERT_TENT and BEAL_LM_G_CERT_DENSE are stated    *)
(* with the typing only (beal_lm_local_model p Lm), and the needs line of    *)
(* Beal/beal_bose_existence.ml is a comment.                                 *)
(* Proofs.                                                                   *)
(* - BEAL_LM_G_EXISTS_LSC: the theorem of Vitali and Caratheodory,           *)
(*   BEAL_PROF_SUPPORT_LSC_MAJORANT of the support file                      *)
(*   Beal/beal_profile_support_lsc.ml, in the form that avoids the extended  *)
(*   reals (apply it to the measure, the set {r | l < r}, the function equal *)
(*   to f there and to a elsewhere, and the bounds a and M; then g = the     *)
(*   majorant on {r | l < r} and a elsewhere).                               *)
(* - BEAL_LM_G_APPROX_OF_LOCAL: the Lindelof property of subsets of the      *)
(*   plane, LINDELOF (Multivariate/topology.ml) for real^2.                  *)
(* - BEAL_LM_G_APPROX_OF_COUNTABLE: dominated convergence through            *)
(*   BEAL_LM_G_TENDSTO_COST at the net sequentially, whose countable basis   *)
(*   is \n. {m | n <= m}.                                                    *)
(* Inputs: Beal/beal_profile_raster_inverse.ml; the support file             *)
(* Beal/beal_profile_support_lsc.ml.                                         *)
(* Arithmetic priority: real. No natural number variable occurs.             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_raster_inverse.ml";;
needs "Beal/beal_profile_support_lsc.ml";;
(* needs "Beal/beal_bose_existence.ml";; the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Approximation from below in defect.                                       *)
(* ------------------------------------------------------------------------- *)

(* If countably many witnesses cover a target profile from below in the      *)
(* pointwise-sup sense (overshooting is allowed), some finite supremum       *)
(* approximates it from below in defect                                      *)
let BEAL_LM_G_APPROX_OF_COUNTABLE = prove
 (`!rho a f (p:(real->real)->bool) (k:J->bool) (g:J->real->real) e.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           (!g' h'. beal_prof_radial a g' /\
              beal_prof_radial a h' /\ p g' /\ p h' ==> p (\r. max (g' r) (h' r))) /\
           COUNTABLE k /\
           ~ (k = {}) /\
           (!i. i IN k ==> beal_prof_radial a (g i) /\ p (g i)) /\
           (!r t. &0 < r /\ a < t /\ t < f r ==> ?i. i IN k /\ t <= g i r) /\
           &0 < e
           ==> ?j. beal_prof_radial a j /\ p j /\ (beal_lm_g_cost rho f j) <= e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:J->bool` COUNTABLE_AS_IMAGE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `en:num->J`) THEN
  SUBGOAL_THEN
   `(!n:num. (en n:J) IN k) /\ (!i. i IN k ==> ?m:num. i = en m)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
  MP_TAC(ISPECL
   [`(g:J->real->real) (en 0)`;
    `\(j:real->real) (n:num). (\r:real. max (j r) ((g:J->real->real) (en (SUC n)) r))`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `jj:num->real->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n:num. beal_prof_radial a (jj n) /\ (p:(real->real)->bool) (jj n)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[BEAL_PROF_RADIAL_SUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m n:num. m <= n ==> !r:real. jj m r <= jj n r` ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:num r:real. (g:J->real->real) (en n) r <= jj n r`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`rho:real->real`; `sequentially`; `a:real`; `f:real->real`;
                 `f:real->real`; `jj:num->real->real`]
        BEAL_LM_G_TENDSTO_COST) THEN
  ASM_REWRITE_TAC[BEAL_LM_G_COST_SELF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `\n:num. {m:num | n <= m}` THEN
      REWRITE_TAC[IN_ELIM_THM; EVENTUALLY_SEQUENTIALLY] THEN
      MESON_TAC[LE_REFL];
      ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PROF_RADIAL_MEASURABLE; BEAL_PROF_RADIAL_LE];
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_REFL;
                  REAL_ARITH `max (&0) (&0) = &0`; REAL_SUB_RZERO] THEN
      X_GEN_TAC `de:real` THEN DISCH_TAC THEN
      ASM_CASES_TAC `f(r:real) - de / &2 <= a` THENL
       [EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `a <= jj (n:num) (r:real)` MP_TAC THENL
         [ASM_SMT_TAC[BEAL_PROF_RADIAL_LE]; ASM_REAL_ARITH_TAC];
        FIRST_X_ASSUM(MP_TAC o SPECL [`r:real`; `f(r:real) - de / &2`]) THEN
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_SMT_TAC[]);;

(* If one can cover a target from below locally by profiles satisfying some  *)
(* property closed under sup, a single such profile approximates from below  *)
(* in defect                                                                 *)
let BEAL_LM_G_APPROX_OF_LOCAL = prove
 (`!rho a f (p:(real->real)->bool) e.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           p (\r. a) /\
           (!g' h'. beal_prof_radial a g' /\
              beal_prof_radial a h' /\ p g' /\ p h' ==> p (\r. max (g' r) (h' r))) /\
           (!r t. &0 < r /\
              a < t /\
              t < f r ==>
              ?g. beal_prof_radial a g /\ p g /\ ?d. &0 < d /\ !x. abs (x - r) < d ==> t <= g x) /\
           &0 < e
           ==> ?j. beal_prof_radial a j /\ p j /\ (beal_lm_g_cost rho f j) <= e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC
   `IMAGE (\g:real->real. interior {x:real^2 | x$2 <= g (x$1)})
          {g | beal_prof_radial a g /\ p g}` LINDELOF) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; OPEN_INTERIOR] THEN
  DISCH_THEN(X_CHOOSE_THEN `F':(real^2->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\g:real->real. interior {x:real^2 | x$2 <= g (x$1)}`;
    `{g:real->real | beal_prof_radial a g /\ p g}`;
    `F':(real^2->bool)->bool`] COUNTABLE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G':(real->real)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  MATCH_MP_TAC(ISPECL
   [`rho:real->real`; `a:real`; `f:real->real`; `p:(real->real)->bool`;
    `(\r:real. a:real) INSERT G'`; `\i:real->real. i`; `e:real`]
   BEAL_LM_G_APPROX_OF_COUNTABLE) THEN
  ASM_REWRITE_TAC[COUNTABLE_INSERT; NOT_INSERT_EMPTY; FORALL_IN_INSERT;
                  BEAL_PROF_RADIAL_CONST] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r:real`; `(t + f(r:real)) / &2`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:real->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `(vector[r;t]:real^2) IN
    UNIONS (IMAGE (\g:real->real. interior {x:real^2 | x$2 <= g (x$1)}) G')`
  MP_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `g0:real->real` THEN ASM_REWRITE_TAC[IN_INTERIOR; SUBSET; IN_BALL; IN_ELIM_THM] THEN
    EXISTS_TAC `min d ((f(r:real) - t) / &2)` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real^2` THEN REWRITE_TAC[dist] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`vector[r;t] - x:real^2`; `1`] COMPONENT_LE_NORM) THEN
    MP_TAC(ISPECL [`vector[r;t] - x:real^2`; `2`] COMPONENT_LE_NORM) THEN
    ASM_SMT_TAC[VECTOR_SUB_COMPONENT; VECTOR_2];
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
    ASM_SMT_TAC[INTERIOR_SUBSET; VECTOR_2]]);;

(* A lower semicontinuous majorant arbitrarily close in defect *)
let BEAL_LM_G_EXISTS_LSC = prove
 (`!rho a f e.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           &0 < e
           ==> ?g. beal_prof_radial a g /\
                 (!x y. y < g x ==> ?d. &0 < d /\ !x'. abs (x' - x) < d ==> y < g x') /\
                 (!r. &0 < r ==> f r <= g r) /\ (beal_lm_g_cost rho g f) <= e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `M:real` o MATCH_MP BEAL_PROF_RADIAL_BDD) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `l0:real` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PROF_RADIAL_NEAR) THEN
  ABBREV_TAC `l = l0 / &2` THEN
  SUBGOAL_THEN `!r. &0 < r ==> a <= f r` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PROF_RADIAL_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `real_lebesgue_measurable {r:real | l < r}` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_OPEN THEN
    REWRITE_TAC[GSYM real_gt; REAL_OPEN_HALFSPACE_GT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rho:real->real`; `{r:real | l < r}`; `f:real->real`;
                 `a:real`; `M:real`; `e:real`]
        BEAL_PROF_SUPPORT_LSC_MAJORANT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_SPECTRUM_MEAS; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_MEAS_FINITE_SUBSET THEN
      ASM_SMT_TAC[BEAL_PROF_SPECTRUM_TAIL];
      ASM_MESON_TAC[BEAL_PROF_RADIAL_MEASURABLE];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\r:real. if l < r then G r else a:real` THEN
  SUBGOAL_THEN `!r:real. a <= (if l < r then G r else a)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r:real. &0 < r ==> f r <= (if l < r then G r else a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_prof_radial] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_MEASURABLE_ON_CASES; REAL_MEASURABLE_ON_CONST];
      EXISTS_TAC `max M a` THEN ASM_SMT_TAC[];
      EXISTS_TAC `l:real` THEN ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `min d (x - l)` THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    ASM_SIMP_TAC[BEAL_LM_G_COST_OF_GE] THEN
    MP_TAC(ISPECL [`rho:real->real`;
                   `\r:real. (if l < r then G r else a) - f r`;
                   `\r:real. if r IN {r | l < r} then G r - f r else &0`]
          BEAL_LM_G_INTEGRAL_CONGR) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* Tent functions in inverse-frequency coordinates.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_G_RADIAL_TENT = prove
 (`!a b h s.
           &0 < s
           ==> beal_prof_radial a
                 (\r. min ((beal_lm_g_line a b s) r) ((beal_lm_g_line a h (--s)) r))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PROF_RADIAL_OF_LE THEN
  EXISTS_TAC `beal_lm_g_line a b s` THEN
  ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE; BEAL_LM_G_LINE] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MEASURABLE_ON_MIN; REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST;
      REAL_MEASURABLE_ON_SUB; BEAL_PROF_MEASURABLE_DIV];
    REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let BEAL_LM_G_CERT_TENT = prove
 (`!p (Lm:beal_lm) si S a b h s.
           beal_lm_local_model p Lm /\
           &0 < s
           ==> ?P. beal_lm_screen Lm si S P /\
                 beal_lm_g_cert Lm si S a
                 (\r. min ((beal_lm_g_line a b s) r) ((beal_lm_g_line a h (--s)) r)) P`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_G_EXISTS_CERT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s + &1`] THEN
  ASM_SIMP_TAC[BEAL_LM_G_RADIAL_TENT] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `d:real` THEN
  EXISTS_TAC
   `beal_pc_probe_inf (\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))
      (beal_pc_probe_sup (beal_lm_g_q (Lm:beal_lm) si S d a (s + &1))
                         (beal_lm_g_q Lm si S d b (s + (s + &1))))
      (beal_pc_probe_sup (beal_lm_g_q (Lm:beal_lm) si S d a (s + &1))
                         (beal_lm_g_q Lm si S d h (--s + (s + &1))))` THEN
  MATCH_MP_TAC BEAL_LM_G_REP_CONGR THEN
  EXISTS_TAC
   `\r. min ((\r. max (beal_lm_g_line d a (s + &1) r)
                      (beal_lm_g_line d b (s + (s + &1)) r)) r)
            ((\r. max (beal_lm_g_line d a (s + &1) r)
                      (beal_lm_g_line d h (--s + (s + &1)) r)) r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_LM_G_REP_INF THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `d:real`;
      `beal_lm_g_line d a (s + &1)`] BEAL_LM_G_REP_SUP) THEN
    REWRITE_TAC[ETA_AX] THEN
    CONJ_TAC THEN MATCH_MP_TAC BEAL_LM_G_REP_ATOM THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    REWRITE_TAC[BEAL_LM_G_BEND; BEAL_LM_G_LINE; real_div] THEN
    REAL_ARITH_TAC]);;

let BEAL_LM_G_DENSITY_INV_NEAR = prove
 (`!r e. &0 < r /\ &0 < e
         ==> ?d. &0 < d /\
                 !x. abs(x - r) < d ==> &0 < x /\ abs(inv x - inv r) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real. x`; `r:real`] REAL_CONTINUOUS_INV_ATREAL) THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_AT_ID; REAL_LT_IMP_NZ; real_continuous_atreal] THEN
  ASM_SMT_TAC[]);;

let BEAL_LM_G_LOCAL_TENT = prove
 (`!a t f r.
           beal_prof_radial a f /\
           (!x y. y < f x ==> ?d. &0 < d /\ !x'. abs (x' - x) < d ==> y < f x') /\
           &0 < r /\
           a < t /\
           t < f r
           ==> ?j. (?b h s. &0 < s /\
                      j = (\z. min ((beal_lm_g_line a b s) z) ((beal_lm_g_line a h (--s)) z))) /\
                 (!x. &0 < x ==> j x <= f x) /\ (?d. &0 < d /\ !x. abs (x - r) < d ==> t <= j x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `h' = (t + f(r:real)) / &2` THEN
  SUBGOAL_THEN `t < h' /\ h' < f(r:real)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h'" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r:real`; `h':real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`inv r:real`; `d0:real`] BEAL_LM_G_DENSITY_INV_NEAR) THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_INV_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `de:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `s = (h' - a) / de` THEN
  SUBGOAL_THEN `&0 < s /\ s * de = h' - a` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_RMUL];
    ALL_TAC] THEN
  EXISTS_TAC `\z. min ((beal_lm_g_line a (h' + s * inv r) s) z)
                      ((beal_lm_g_line a (h' - s * inv r) (--s)) z)` THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`h' + s * inv r`; `h' - s * inv r`; `s:real`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    REWRITE_TAC[BEAL_LM_G_LINE; real_div] THEN
    SUBGOAL_THEN `a <= f(x:real)` ASSUME_TAC THENL
     [ASM_MESON_TAC[BEAL_PROF_RADIAL_LE]; ALL_TAC] THEN
    ASM_CASES_TAC `abs(inv x - inv r) < de` THENL
     [ASM_SMT_TAC[REAL_INV_INV];
      SUBGOAL_THEN `h' - a <= abs(s * inv x - s * inv r)` MP_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL; REAL_ARITH `&0 < s ==> abs s = s`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    MP_TAC(SPECL [`r:real`; `(h' - t) / s`] BEAL_LM_G_DENSITY_INV_NEAR) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REWRITE_TAC[BEAL_LM_G_LINE; real_div] THEN
    SUBGOAL_THEN `abs(s * inv x - s * inv r) < h' - t` MP_TAC THENL
     [ASM_SMT_TAC[REAL_SUB_LDISTRIB; REAL_ABS_MUL; REAL_LT_RDIV_EQ];
      REAL_ARITH_TAC]]);;

let BEAL_LM_G_CERT_DENSE = prove
 (`!p (Lm:beal_lm) si S a f e.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           &0 < e
           ==> ?j. (?P. beal_lm_screen Lm si S P /\ beal_lm_g_cert Lm si S a j P) /\
                 (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) f j) <= e /\
                 (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) j f) <= e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `nu = beal_lm_mu_shape (Lm:beal_lm) si S (&1)` THEN
  SUBGOAL_THEN `beal_prof_spectrum nu` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`nu:real->real`; `a:real`; `f:real->real`; `e:real`]
        BEAL_LM_G_EXISTS_LSC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`nu:real->real`; `a:real`; `f:real->real`;
    `\j:real->real.
        (?P. beal_lm_screen (Lm:beal_lm) si S P /\
             beal_lm_g_cert Lm si S a j P) /\
        (!r. &0 < r ==> j r <= g r)`;
    `e:real`] BEAL_LM_G_APPROX_OF_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC
       `beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
          (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)` THEN
      ASM_MESON_TAC[BEAL_LM_SCREEN_TAP; BEAL_LM_G_CERT_CONST];
      ASM_MESON_TAC[BEAL_PROF_RADIAL_LE];
      MAP_EVERY X_GEN_TAC [`g1:real->real`; `g2:real->real`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
         (CONJUNCTS_THEN2
           (X_CHOOSE_THEN `P1:beal_lm_screen` STRIP_ASSUME_TAC) ASSUME_TAC)
         (CONJUNCTS_THEN2
           (X_CHOOSE_THEN `P2:beal_lm_screen` STRIP_ASSUME_TAC) ASSUME_TAC)))) THEN
      CONJ_TAC THENL
       [EXISTS_TAC `beal_pc_probe_sup (P1:beal_lm_screen) P2` THEN
        MATCH_MP_TAC(TAUT `(b ==> a) /\ b ==> a /\ b`) THEN CONJ_TAC THENL
         [ASM_SMT_TAC[BEAL_LM_G_CERT_SCREEN];
          MATCH_MP_TAC BEAL_LM_G_CERT_SUP THEN ASM_SMT_TAC[]];
        ASM_SMT_TAC[]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL [`a:real`; `t:real`; `g:real->real`; `r:real`]
            BEAL_LM_G_LOCAL_TENT) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:real->real` (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `b':real` (X_CHOOSE_THEN `h':real`
          (X_CHOOSE_THEN `s':real` STRIP_ASSUME_TAC)))
        STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC BETA_RULE THEN
      EXISTS_TAC
       `\z. min (beal_lm_g_line a b' s' z) (beal_lm_g_line a h' (--s') z)` THEN
      ASM_SIMP_TAC[BEAL_LM_G_RADIAL_TENT] THEN
      REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC BEAL_LM_G_CERT_TENT) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:real->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC))) THEN
  EXISTS_TAC `j:real->real` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`nu:real->real`; `a:real`; `j:real->real`; `g:real->real`;
                `f:real->real`] BEAL_LM_G_COST_TRIANGLE) THEN
  ASM_SMT_TAC[BEAL_LM_G_COST_OF_LE]);;

type_invention_error := false;;
