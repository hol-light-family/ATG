(* ========================================================================= *)
(* The test that a probe represents a profile (through a pull at a low       *)
(* auxiliary floor), the inverse certificate, the comparison of two          *)
(* certified probes by exactness on two intervals, the production of         *)
(* certificates by inverting a pull, and the stability of certificates       *)
(* under restriction, shift and pull.                                        *)
(*                                                                           *)
(*   beal_lm_g_test Lm si S a f P h s c k b                                  *)
(*                              the test representing the profile f by the   *)
(*                              probe P; the parameters are the bounding     *)
(*                              line, the scalar and its score, and the      *)
(*                              auxiliary floor                              *)
(*   beal_lm_g_cert Lm si S a f P                                            *)
(*                              the inverse certificate: for some            *)
(*                              parameters the test passes at all            *)
(*                              sufficiently low auxiliary floors            *)
(*                              (BEAL_LM_G_CERT_RADIAL: the first of its two *)
(*                              conjuncts)                                   *)
(*   The theorems, BEAL_LM_G_...:                                            *)
(*   _BEND_LINE, _EVENTUAL_COST_BEND, _EXISTS_MAJORANT                       *)
(*                              bends of lines, and majorants                *)
(*   _TEST_SCREEN, _CERT_SCREEN the probe of a test and of a certificate     *)
(*                              is a screen                                  *)
(*   _GAP, _GAP_RAISE, _LOWER_PULL, _UPPER_PULL, _EVENTUAL_GAP_PULL,         *)
(*   _EVENTUAL_TEST_DEFECT, _TEST_EXPAND, _CERT_COMMON, _CERT_DEFECT,        *)
(*   _CERT_SUP                  the two intervals                            *)
(*   _EXISTS_TEST, _TEST_RAISE, _EXISTS_CERT, _CERT_LINE, _CERT_CONST        *)
(*                              producing certificates by inverting pull     *)
(*   _TEST_RES, _CERT_RES, _TEST_SHIFT, _CERT_SHIFT, _TEST_PULL, _CERT_PULL  *)
(*                              stability                                    *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_raster_basic.ml,                           *)
(* Beal/beal_profile_raster_expression.ml).                                  *)
(* - beal_lm_g_test: the intermediate probe X of the existential is a        *)
(*   screen INSIDE the existential. Then, for a local model, the probe P of  *)
(*   a test and of a certificate is a screen (BEAL_LM_G_TEST_SCREEN,         *)
(*   BEAL_LM_G_CERT_SCREEN), and the statements with a hypothesis            *)
(*   beal_lm_g_test, beal_lm_g_cert or beal_lm_g_rep have no screen          *)
(*   hypothesis for it.                                                      *)
(* - For all sufficiently low b is eventually (\b. ..) at_neginfinity        *)
(*   (EVENTUALLY_AT_NEGINFINITY, TRIVIAL_LIMIT_AT_NEGINFINITY), also inside  *)
(*   the definition of beal_lm_g_cert.                                       *)
(* - A difference of two lengths is the pointwise difference                 *)
(*   (\i. .. i - .. i) of the two sequences (BEAL_LM_G_GAP, _GAP_RAISE,      *)
(*   _EVENTUAL_GAP_PULL), compared by beal_asym_eq beal_lm_u.                *)
(* - The one and the product c * d of scalars: ring_1 and ring_mul of the    *)
(*   arena.                                                                  *)
(* - BEAL_LM_G_EVENTUAL_TEST_DEFECT: the inner quantifier over the screens   *)
(*   P, R needs no typing (a test types its probe).                          *)
(* - BEAL_LM_G_EXISTS_TEST, BEAL_LM_G_EXISTS_CERT: the probe of the          *)
(*   conclusion is stated to be a screen inside the existential (it follows  *)
(*   from the test; stated for the user); the hypothesis                     *)
(*   ?Y. beal_lm_g_rep .. has no typing conjunct (a representation types     *)
(*   its probe).                                                             *)
(* The Bose laws: as in Beal/beal_profile_raster_basic.ml (the statements    *)
(* have the typing only). The proofs use them only through the statements    *)
(* of the two raster files below (Beal/beal_profile_raster_basic.ml,         *)
(* Beal/beal_profile_raster_expression.ml). The file has the needs line of   *)
(* Beal/beal_bose_existence.ml; the files below load it already.             *)
(* Lemmas.                                                                   *)
(* - BEAL_LM_G_TYPING (it stands in Beal/beal_profile_raster_basic.ml): the  *)
(*   typing facts of a local model that the public probe laws ask for at the *)
(*   family of groups of a screen (series, groups, the scaling maps are      *)
(*   homomorphisms, queries and taps are probes, the shape measure is a      *)
(*   spectrum); the tactic BEAL_LM_G_ASYM_TAC gives the asymptotic relations *)
(*   among the assumptions to BEAL_ASYM_ARITH_TAC.                           *)
(* - BEAL_LM_G_TEST_RES, BEAL_LM_G_TEST_PULL: the steps of                   *)
(*   BEAL_LM_G_CERT_RES and of BEAL_LM_G_CERT_PULL for one test.             *)
(* The proof of BEAL_LM_G_GAP cites BEAL_LM_G_LE_COST_LIMIT of               *)
(* Beal/beal_profile_raster_expression.ml.                                   *)
(* Inputs: Beal/beal_profile_raster_expression.ml. Uses the Bose laws.       *)
(* Arithmetic priority: real. No natural number variable occurs.             *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_raster_expression.ml";;
needs "Beal/beal_bose_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Bends of lines, and majorants.                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_G_BEND_LINE = prove
 (`!a b h k s.
           (beal_lm_g_bend b k (beal_lm_g_line a h s)) =
             (\r. max ((beal_lm_g_line b a k) r) ((beal_lm_g_line b h (s + k)) r))`,
  REWRITE_TAC[BEAL_LM_G_LINE; beal_lm_g_bend; FUN_EQ_THM; real_div;
              REAL_ADD_RDISTRIB] THEN
  REAL_ARITH_TAC);;

let BEAL_LM_G_EVENTUAL_COST_BEND = prove
 (`!rho a k f g.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           beal_prof_radial a g /\
           &0 <= k
           ==> eventually (\b. (beal_lm_g_cost rho (beal_lm_g_bend b k f) (beal_lm_g_bend b k g)) =
                             (beal_lm_g_cost rho f g)) at_neginfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?l. &0 < l /\
        !r. &0 < r /\ r < l ==> (f:real->real) r = a /\ (g:real->real) r = a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_RADIAL_NEAR];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AT_NEGINFINITY] THEN
  EXISTS_TAC `a - k / l` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_LM_G_COST_CONGR THEN ASM_REWRITE_TAC[beal_lm_g_bend] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `r < l` THENL
   [ASM_SMT_TAC[];
    SUBGOAL_THEN `k / r <= k / l` MP_TAC THENL
     [ASM_SMT_TAC[real_div; REAL_LE_LMUL; REAL_LE_INV2];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL BEAL_PROF_RADIAL_LE) THEN
    MP_TAC(ISPECL [`a:real`; `g:real->real`; `r:real`] BEAL_PROF_RADIAL_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* Any radial profile fits under a line of any given slope *)
let BEAL_LM_G_EXISTS_MAJORANT = prove
 (`!a s f.
           beal_prof_radial a f /\
           &0 <= s
           ==> ?h. !r. &0 < r ==> f r <= (beal_lm_g_line a h s) r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PROF_RADIAL_BDD) THEN
  MP_TAC(SPEC_ALL BEAL_PROF_RADIAL_NEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  EXISTS_TAC `M + s / l` THEN REWRITE_TAC[BEAL_LM_G_LINE] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `r < l` THENL
   [SUBGOAL_THEN `(f:real->real) r = a` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; REAL_ARITH_TAC];
    SUBGOAL_THEN `s / r <= s / l` MP_TAC THENL
     [ASM_SMT_TAC[real_div; REAL_LE_LMUL; REAL_LE_INV2];
      ALL_TAC] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Tests and certificates.                                                   *)
(* ------------------------------------------------------------------------- *)

(* The test representing the profile f by the probe P; the parameters are    *)
(* the bounding line, the scalar and its score, and the auxiliary floor      *)
let beal_lm_g_test = new_definition
 `beal_lm_g_test (Lm:beal_lm) (si:beal_sector) (S:beal_shape) (a:real) (f:real->real)
      (P:beal_lm_screen) (h:real) (s:real) (c:B) (k:real) (b:real) <=>
     ?X. beal_lm_screen Lm si S X /\
         beal_pc_probe_le (beal_lm_g_q Lm si S b a (&0)) X /\
         beal_pc_probe_le X
           (beal_pc_probe_sup (beal_lm_g_q Lm si S b a (&0)) (beal_lm_g_q Lm si S b h s)) /\
         (beal_pc_probe_sup X
            (beal_pc_probe_tap (beal_lm_series Lm) si
               (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))) = P /\
         beal_lm_g_rep Lm si S b (beal_lm_g_bend b k f)
           (beal_pc_probe_pull (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) X (beal_cone_up b)
              (beal_lm_g_sc Lm S c))`;;

(* the probe of a test is a screen *)
let BEAL_LM_G_TEST_SCREEN = prove
 (`!p (Lm:beal_lm) si S a f P h s c k b.
           beal_lm_local_model p Lm /\
           beal_lm_g_test Lm si S a f P h s c k b
           ==> beal_lm_screen Lm si S P`,
  REWRITE_TAC[beal_lm_g_test] THEN ASM_SMT_TAC[beal_lm_screen; BEAL_PC_PROBE_SUP; BEAL_LM_SERIES;
    BEAL_LM_SCREEN_TAP]);;

(* The inverse certificate says that for some parameters the test passes     *)
(* at all sufficiently low auxiliary floors                                  *)
let beal_lm_g_cert = new_definition
 `beal_lm_g_cert (Lm:beal_lm) (si:beal_sector) (S:beal_shape) (a:real) (f:real->real)
      (P:beal_lm_screen) <=>
     beal_prof_radial a f /\
     (?h s c k. &0 < s /\
        beal_lm_g_score Lm c k /\
        &0 < k /\ eventually (\b. beal_lm_g_test Lm si S a f P h s c k b) at_neginfinity)`;;

let BEAL_LM_G_CERT_RADIAL = prove
 (`!(Lm:beal_lm) si S a f P.
           beal_lm_g_cert Lm si S a f P
           ==> beal_prof_radial a f`,
  SIMP_TAC[beal_lm_g_cert]);;

(* the probe of a certificate is a screen *)
let BEAL_LM_G_CERT_SCREEN = prove
 (`!p (Lm:beal_lm) si S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_cert Lm si S a f P
           ==> beal_lm_screen Lm si S P`,
  ASM_SMT_TAC[beal_lm_g_cert; EVENTUALLY_HAPPENS; TRIVIAL_LIMIT_AT_NEGINFINITY;
    BEAL_LM_G_TEST_SCREEN]);;

(* ------------------------------------------------------------------------- *)
(* The two intervals (the Bose laws from here on).                           *)
(* ------------------------------------------------------------------------- *)

(* the asymptotic relations among the assumptions, with capacities and       *)
(* defects written in lengths, and the theorems ths, to the arithmetic       *)
(* tactic                                                                    *)
let BEAL_LM_G_ASYM_TAC (ths:thm list) : tactic =
  let is_asym th =
    let c = concl th in
    match strip_comb c with
      (h,[_;_;_]) when is_const h ->
        let n = fst(dest_const h) in n = "beal_asym_le" || n = "beal_asym_eq"
    | _ -> false in
  let rw = REWRITE_RULE[beal_pc_probe_cap; beal_pc_probe_defect;
                        BEAL_LM_SERIES_CLAUSES] in
  REWRITE_TAC[beal_pc_probe_cap; beal_pc_probe_defect;
              BEAL_LM_SERIES_CLAUSES] THEN
  ASSUM_LIST(fun asl ->
    BEAL_ASYM_ARITH_TAC(map rw (filter is_asym asl) @ ths));;

(* At the low floor, the zero-score query has the same effect on the         *)
(* interval length as the tap at a                                           *)
let BEAL_LM_G_GAP = prove
 (`!p (Lm:beal_lm) si S a b h s.
           beal_lm_local_model p Lm /\
           b <= a /\
           &0 < s
           ==> beal_asym_eq beal_lm_u
                 (\i. (beal_pc_probe_len (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                         (beal_pc_probe_sup (beal_lm_g_q Lm si S b a (&0))
                            (beal_lm_g_q Lm si S b h s))) i -
                    (beal_pc_probe_len (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                       (beal_lm_g_q Lm si S b a (&0))) i)
                 (beal_pc_probe_cap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_g_q Lm si S a h s)
                    (beal_cone_up a))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `b:real`;
    `h:real`; `a:real`; `s:real`] BEAL_LM_G_Q_FLOOR) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBST1_TAC(ISPECL
   [`beal_lm_g_q (Lm:beal_lm) si S b a (&0)`;
    `beal_lm_g_q (Lm:beal_lm) si S b h s`] BEAL_PC_PROBE_SUP_SYM) THEN
  (* A: the defect against the tap is at most the defect against the query *)
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `beal_lm_g_q (Lm:beal_lm) si S b h s`;
    `beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)`;
    `beal_lm_g_q (Lm:beal_lm) si S b h s`;
    `beal_lm_g_q (Lm:beal_lm) si S b a (&0)`] BEAL_PC_PROBE_DEFECT_MONO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_PROBE_LE_REFL; BEAL_LM_G_Q_LE_TAP; REAL_LE_REFL];
    REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN DISCH_TAC] THEN
  (* B: the defect against the tap is a cost *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `b:real`;
    `h:real`; `a:real`; `s:real`] BEAL_LM_G_DEFECT_Q_TAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* C: the defect against the query is at most that cost, in the limit of   *)
  (* small positive scores                                                   *)
  SUBGOAL_THEN
   `beal_asym_le (beal_lm_u:((B)beal_lm_iota)net)
      (beal_pc_probe_defect (beal_lm_series (Lm:beal_lm)) si
         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
         (beal_lm_g_q Lm si S b h s) (beal_lm_g_q Lm si S b a (&0)))
      (\i. beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1))
             (beal_lm_g_line b h s) (\r. a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_LM_G_LE_COST_LIMIT THEN
    MAP_EVERY EXISTS_TAC [`b:real`; `\t:real. beal_lm_g_line b a t`] THEN
    ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE] THEN CONJ_TAC THENL
     [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_PROF_RADIAL_MEASURABLE THEN EXISTS_TAC `b:real` THEN
        ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE];
        REWRITE_TAC[BEAL_LM_G_LINE] THEN REAL_ARITH_TAC;
        TRANS_TAC BEAL_ASYM_LE_TRANS `beal_pc_probe_defect (beal_lm_series (Lm:beal_lm)) si (\i.
          beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_g_q Lm si S b h s) (beal_lm_g_q Lm si
          S b a t)` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[BEAL_PC_PROBE_DEFECT_MONO; BEAL_PC_PROBE_LE_REFL; BEAL_LM_SERIES_CLAUSES;
           BEAL_LM_G_Q_MONO; REAL_LE_REFL; REAL_LT_IMP_LE];
          MP_TAC(ISPECL
           [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
            `b:real`; `beal_lm_g_line b h s`; `beal_lm_g_line b a t`;
            `beal_lm_g_q (Lm:beal_lm) si S b h s`;
            `beal_lm_g_q (Lm:beal_lm) si S b a t`] BEAL_LM_G_REP_DEFECT) THEN
          ASM_SIMP_TAC[BEAL_LM_G_REP_ATOM; beal_asym_eq]]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      EXISTS_TAC `e * r:real` THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= t / r /\ t / r < e` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LT_LDIV_EQ];
        ALL_TAC] THEN
      REWRITE_TAC[BEAL_LM_G_LINE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  BEAL_LM_G_ASYM_TAC[]);;

let BEAL_LM_G_GAP_RAISE = prove
 (`!p (Lm:beal_lm) si S a b h s.
           beal_lm_local_model p Lm /\
           b <= a /\
           &0 < s
           ==> beal_asym_eq beal_lm_u
                 (\i. (beal_pc_probe_len (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                         (beal_pc_probe_pull (beal_lm_series Lm) si
                            (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                            (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                            (beal_pc_probe_sup (beal_lm_g_q Lm si S b a (&0))
                               (beal_lm_g_q Lm si S b h s)) (beal_cone_up a)
                            (beal_lm_g_sc Lm S (ring_1 (beal_cone_pm_ring (beal_lm_pm Lm)))))) i -
                    (beal_pc_probe_len (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                       (beal_pc_probe_pull (beal_lm_series Lm) si
                          (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                          (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                          (beal_lm_g_q Lm si S b a (&0)) (beal_cone_up a)
                          (beal_lm_g_sc Lm S (ring_1 (beal_cone_pm_ring (beal_lm_pm Lm)))))) i)
                 (\i. (beal_pc_probe_len (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                         (beal_pc_probe_sup (beal_lm_g_q Lm si S b a (&0))
                            (beal_lm_g_q Lm si S b h s))) i -
                    (beal_pc_probe_len (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                       (beal_lm_g_q Lm si S b a (&0))) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  ASM_SIMP_TAC[BEAL_LM_G_PULL_ONE; beal_lm_screen; BEAL_PC_PROBE_SUP] THEN
  (* the two pulled probes are q a h s and the tap *)
  SUBGOAL_THEN
   `beal_pc_probe_sup (beal_lm_g_q (Lm:beal_lm) si S b a (&0))
      (beal_pc_probe_tap (beal_lm_series Lm) si
         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)) =
    beal_pc_probe_tap (beal_lm_series Lm) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_G_Q_FLOOR; REAL_LE_REFL; BEAL_LM_G_Q_EQ_TAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe_sup
      (beal_pc_probe_sup (beal_lm_g_q (Lm:beal_lm) si S b a (&0))
                         (beal_lm_g_q Lm si S b h s))
      (beal_pc_probe_tap (beal_lm_series Lm) si
         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)) =
    beal_lm_g_q Lm si S a h s`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `b:real`;
      `h:real`; `a:real`; `s:real`] BEAL_LM_G_Q_FLOOR) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[beal_pc_probe_sup; FUN_EQ_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_GAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  BEAL_LM_G_ASYM_TAC[]);;

let BEAL_LM_G_LOWER_PULL = prove
 (`!p (Lm:beal_lm) si S a b c k.
           beal_lm_local_model p Lm /\
           beal_lm_g_score Lm c k /\
           &0 < k
           ==> beal_lm_g_rep Lm si S b (beal_lm_g_bend b k (\r. a))
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_g_q Lm si S b a (&0))
                    (beal_cone_up b) (beal_lm_g_sc Lm S c))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_LM_G_PULL_Q; REAL_LE_REFL; REAL_ADD_LID] THEN
  ASM_SMT_TAC[beal_lm_g_line; BEAL_LM_G_REP_ATOM]);;

let BEAL_LM_G_UPPER_PULL = prove
 (`!p (Lm:beal_lm) si S a b h s c k.
           beal_lm_local_model p Lm /\
           &0 < s /\
           beal_lm_g_score Lm c k /\
           &0 < k
           ==> beal_lm_g_rep Lm si S b (beal_lm_g_bend b k (beal_lm_g_line a h s))
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (beal_pc_probe_sup (beal_lm_g_q Lm si S b a (&0)) (beal_lm_g_q Lm si S b h s))
                    (beal_cone_up b) (beal_lm_g_sc Lm S c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_PULL_SUP; BEAL_LM_G_PULL_Q; REAL_LT_IMP_LE; BEAL_LM_G_BEND_LINE] THEN
  MATCH_MP_TAC BEAL_LM_G_REP_SUP THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_lm_g_line; BEAL_LM_G_LOWER_PULL];
    MATCH_MP_TAC BEAL_LM_G_REP_ATOM THEN ASM_REAL_ARITH_TAC]);;

let BEAL_LM_G_EVENTUAL_GAP_PULL = prove
 (`!p (Lm:beal_lm) si S a h s c k.
           beal_lm_local_model p Lm /\
           &0 < s /\
           beal_lm_g_score Lm c k /\
           &0 < k
           ==> eventually (\b. beal_asym_eq beal_lm_u
                             (\i. (beal_pc_probe_len (beal_lm_series Lm) si
                                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                                     (beal_pc_probe_pull (beal_lm_series Lm) si
                                        (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                                        (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                                        (beal_pc_probe_sup (beal_lm_g_q Lm si S b a (&0))
                                           (beal_lm_g_q Lm si S b h s)) (beal_cone_up b)
                                        (beal_lm_g_sc Lm S c))) i -
                                (beal_pc_probe_len (beal_lm_series Lm) si
                                   (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                                   (beal_pc_probe_pull (beal_lm_series Lm) si
                                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                                      (beal_lm_g_q Lm si S b a (&0)) (beal_cone_up b)
                                      (beal_lm_g_sc Lm S c))) i)
                             (\i. (beal_pc_probe_len (beal_lm_series Lm) si
                                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                                     (beal_pc_probe_sup (beal_lm_g_q Lm si S b a (&0))
                                        (beal_lm_g_q Lm si S b h s))) i -
                                (beal_pc_probe_len (beal_lm_series Lm) si
                                   (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                                   (beal_lm_g_q Lm si S b a (&0))) i)) at_neginfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `a:real`; `k:real`;
    `beal_lm_g_line a h s`; `(\r. a):real->real`]
   BEAL_LM_G_EVENTUAL_COST_BEND) THEN
  ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE; BEAL_PROF_RADIAL_CONST; REAL_LT_IMP_LE;
    EVENTUALLY_AT_NEGINFINITY] THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
  EXISTS_TAC `min b1 a` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `b <= b1 /\ b <= a` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  (* the defect of the two pulls is the cost of the two bent profiles *)
  MP_TAC(SPEC_ALL BEAL_LM_G_LOWER_PULL) THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_UPPER_PULL) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_LM_G_REP_DEFECT o
    CONJ (ASSUME `beal_lm_local_model p (Lm:beal_lm)`)) THEN
  ASM_REWRITE_TAC[] THEN
  (* and it is the difference of the pulled lengths *)
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_PROBE_DEFECT_OF_GE o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_PROBE_PULL_MONO; BEAL_PC_PROBE_LE_SUP_LEFT; BEAL_PC_PROBE_SUP];
    REWRITE_TAC[BEAL_LM_SERIES_CLAUSES]] THEN
  (* the right side is the same cost *)
  MP_TAC(SPEC_ALL BEAL_LM_G_GAP) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `h:real`; `s:real`] BEAL_LM_G_CAP_Q) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_LM_G_ASYM_TAC[]);;

(* Compare tests with the same parameters by exactness on both intervals *)
let BEAL_LM_G_EVENTUAL_TEST_DEFECT = prove
 (`!p (Lm:beal_lm) si S a h s f g c k.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial a g /\
           &0 < s /\
           beal_lm_g_score Lm c k /\
           &0 < k
           ==> eventually (\b. !P R. beal_lm_g_test Lm si S a f P h s c k b /\
                             beal_lm_g_test Lm si S a g R h s c k b ==>
                             beal_asym_eq beal_lm_u
                             (beal_pc_probe_defect (beal_lm_series Lm) si
                                (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P R)
                             (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) f g)))
                 at_neginfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_EVENTUAL_GAP_PULL) THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `a:real`; `k:real`;
    `f:real->real`; `g:real->real`] BEAL_LM_G_EVENTUAL_COST_BEND) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; EVENTUALLY_AT_NEGINFINITY] THEN
  DISCH_THEN(X_CHOOSE_TAC `b2:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
  EXISTS_TAC `min a (min b1 b2)` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `b <= a /\ b <= b1 /\ b <= b2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `b:real`)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_lm_g_test; beal_lm_screen] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:beal_lm_screen` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `Y:beal_lm_screen` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXPAND_TAC ["P"; "R"] THEN
  SUBGOAL_THEN
   `beal_lm_screen (Lm:beal_lm) si S X /\ beal_lm_screen Lm si S Y`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[beal_lm_screen]; ALL_TAC] THEN
  (* the two intervals: the pull by the one of the arena at the floor a and *)
  (* the pull by c at the floor b                                           *)
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `beal_lm_g_q (Lm:beal_lm) si S b a (&0)`;
    `beal_pc_probe_sup (beal_lm_g_q (Lm:beal_lm) si S b a (&0))
                       (beal_lm_g_q Lm si S b h s)`;
    `X:beal_lm_screen`; `Y:beal_lm_screen`]
   BEAL_PC_PROBE_DEFECT_PULL_INTERVAL) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`beal_lm_g_sc (Lm:beal_lm) S (c:B)`; `beal_cone_up b`] th) THEN
    MP_TAC(SPECL
     [`beal_lm_g_sc (Lm:beal_lm) S
         (ring_1 (beal_cone_pm_ring (beal_lm_pm Lm)))`;
      `beal_cone_up a`] th)) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PC_PROBE_SUP; BEAL_LM_G_GAP_RAISE;
               BEAL_LM_G_PULL_ONE] THEN
  DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `b:real`;
      `beal_lm_g_bend b k f`; `beal_lm_g_bend b k g`] BEAL_LM_G_REP_DEFECT) o
    lhand o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_LM_G_ASYM_TAC[]);;

let BEAL_LM_G_TEST_EXPAND = prove
 (`!p (Lm:beal_lm) si S a f P h h' s t c d k j b.
           beal_lm_local_model p Lm /\
           beal_lm_g_test Lm si S a f P h s c k b /\
           beal_lm_g_score Lm c k /\
           beal_lm_g_score Lm d j /\
           h <= h' /\
           &0 < t /\
           t <= s
           ==> beal_lm_g_test Lm si S a f P h' t (ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) c d)
                 (k + j) b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_lm_g_test] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:beal_lm_screen` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `X:beal_lm_screen` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_LE_TRANS; BEAL_PC_PROBE_SUP_MONO; BEAL_LM_G_Q_MONO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_LM_G_PULL_SC_MUL] THEN
  MATCH_MP_TAC BEAL_LM_G_REP_CONGR THEN
  EXISTS_TAC `beal_lm_g_bend b j (beal_lm_g_bend b k f)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_LM_G_REP_PULL THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `b:real`] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ASM_SMT_TAC[BEAL_LM_G_BEND_BEND; BEAL_LM_G_SCORE_NONNEG]]);;

let BEAL_LM_G_CERT_COMMON = prove
 (`!p (Lm:beal_lm) si S a f g P R.
           beal_lm_local_model p Lm /\
           beal_lm_g_cert Lm si S a f P /\
           beal_lm_g_cert Lm si S a g R
           ==> ?h s c k. &0 < s /\
                 beal_lm_g_score Lm c k /\
                 &0 < k /\
                 eventually (\b. beal_lm_g_test Lm si S a f P h s c k b /\
                               beal_lm_g_test Lm si S a g R h s c k b) at_neginfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_lm_g_cert] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `h':real` (X_CHOOSE_THEN `t:real`
   (X_CHOOSE_THEN `d:B` (X_CHOOSE_THEN `j:real` STRIP_ASSUME_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real` (X_CHOOSE_THEN `s:real`
   (X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`max h h'`; `min s t`;
    `ring_mul (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) (c:B) d`;
    `k + j:real`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN];
    ASM_SIMP_TAC[BEAL_LM_G_SCORE_MUL];
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `eventually (\b. beal_lm_g_test (Lm:beal_lm) si S a g R h' t (d:B) j b)
               at_neginfinity` THEN
  UNDISCH_TAC
   `eventually (\b. beal_lm_g_test (Lm:beal_lm) si S a f P h s (c:B) k b)
               at_neginfinity` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_LM_G_TEST_EXPAND; RING_MUL_SYM;
    BEAL_LM_O_SUBRING; subring_of; BEAL_LM_G_SCORE_MEM]);;

let BEAL_LM_G_CERT_DEFECT = prove
 (`!p (Lm:beal_lm) si S a f g P R.
           beal_lm_local_model p Lm /\
           beal_lm_g_cert Lm si S a f P /\
           beal_lm_g_cert Lm si S a g R
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_defect (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P R)
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) f g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_CERT_COMMON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real` (X_CHOOSE_THEN `s:real`
   (X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_EVENTUAL_TEST_DEFECT) THEN
  ASM_SMT_TAC[BEAL_LM_G_CERT_RADIAL; EVENTUALLY_AND; EVENTUALLY_HAPPENS;
    TRIVIAL_LIMIT_AT_NEGINFINITY]);;

let BEAL_LM_G_CERT_SUP = prove
 (`!p (Lm:beal_lm) si S a f g P R.
           beal_lm_local_model p Lm /\
           beal_lm_g_cert Lm si S a f P /\
           beal_lm_g_cert Lm si S a g R
           ==> beal_lm_g_cert Lm si S a (\r. max (f r) (g r)) (beal_pc_probe_sup P R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_CERT_COMMON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real` (X_CHOOSE_THEN `s:real`
   (X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[beal_lm_g_cert] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_RADIAL_SUP; BEAL_LM_G_CERT_RADIAL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `s:real`; `c:B`; `k:real`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
   (ONCE_REWRITE_RULE[CONJ_SYM] EVENTUALLY_MONO))) THEN
  X_GEN_TAC `b:real` THEN REWRITE_TAC[beal_lm_g_test; beal_lm_screen] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:beal_lm_screen` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `Y:beal_lm_screen` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `beal_pc_probe_sup (X:beal_lm_screen) Y` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_SUP THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_PC_PROBE_LE_TRANS; BEAL_PC_PROBE_LE_SUP_LEFT];
    MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN ASM_REWRITE_TAC[];
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[beal_pc_probe_sup; FUN_EQ_THM] THEN SMT_TAC[];
    ASM_SIMP_TAC[BEAL_PC_PROBE_PULL_SUP; BEAL_LM_G_BEND_SUP; BEAL_LM_G_REP_SUP; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Producing certificates by inverting pull.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_G_EXISTS_TEST = prove
 (`!p (Lm:beal_lm) si S a b h s f c k.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           (!r. &0 < r ==> f r <= (beal_lm_g_line a h s) r) /\
           &0 < s /\
           beal_lm_g_score Lm c k /\
           &0 < k /\
           (?Y. beal_lm_g_rep Lm si S b (beal_lm_g_bend b k f) Y)
           ==> ?P. beal_lm_screen Lm si S P /\ beal_lm_g_test Lm si S a f P h s c k b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `Y:beal_lm_screen`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
      (beal_pc_probe_sup (beal_lm_g_q Lm si S b a (&0))
                         (beal_lm_g_q Lm si S b h s)) /\
    beal_pc_probe (beal_lm_series Lm) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) Y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_SUP; beal_lm_screen; BEAL_LM_G_REP_SCREEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `beal_lm_g_q (Lm:beal_lm) si S b a (&0)`;
    `beal_pc_probe_sup (beal_lm_g_q (Lm:beal_lm) si S b a (&0))
                       (beal_lm_g_q Lm si S b h s)`;
    `Y:beal_lm_screen`; `beal_lm_g_sc (Lm:beal_lm) S (c:B)`;
    `beal_cone_up b`] BEAL_PC_PROBE_EXISTS_PULL_INTERVAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_PC_PROBE_LE_SUP_LEFT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_LM_G_REP_LE THEN
      MAP_EVERY EXISTS_TAC
       [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `b:real`;
        `beal_lm_g_bend b k (\r. a)`; `beal_lm_g_bend b k f`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_LM_G_LOWER_PULL];
        X_GEN_TAC `r:real` THEN DISCH_TAC THEN
        MP_TAC(SPEC_ALL BEAL_PROF_RADIAL_LE) THEN
        ASM_REWRITE_TAC[beal_lm_g_bend] THEN REAL_ARITH_TAC];
      MATCH_MP_TAC BEAL_LM_G_REP_LE THEN
      MAP_EVERY EXISTS_TAC
       [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `b:real`;
        `beal_lm_g_bend b k f`;
        `beal_lm_g_bend b k (beal_lm_g_line a h s)`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_LM_G_UPPER_PULL];
        X_GEN_TAC `r:real` THEN DISCH_TAC THEN
        UNDISCH_TAC
         `!r. &0 < r ==> (f:real->real) r <= beal_lm_g_line a h s r` THEN
        DISCH_THEN(MP_TAC o SPEC `r:real`) THEN
        ASM_REWRITE_TAC[beal_lm_g_bend] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:beal_lm_screen` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `beal_pc_probe_sup (X:beal_lm_screen)
      (beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))` THEN
  REWRITE_TAC[beal_lm_g_test; beal_lm_screen] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_SUP THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `X:beal_lm_screen` THEN ASM_REWRITE_TAC[]]);;

let BEAL_LM_G_TEST_RAISE = prove
 (`!p (Lm:beal_lm) si S a f P h s c k b b'.
           beal_lm_local_model p Lm /\
           beal_lm_g_test Lm si S a f P h s c k b /\
           &0 < s /\
           b <= b' /\
           b' <= a
           ==> beal_lm_g_test Lm si S a f P h s c k b'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_lm_g_test] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:beal_lm_screen` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  EXISTS_TAC
   `beal_pc_probe_sup (X:beal_lm_screen)
      (beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up b'))` THEN
  ASM_SIMP_TAC[GSYM(INST [`a0:real`,`a:real`] (SPEC_ALL BEAL_LM_G_Q_FLOOR));
               REAL_LE_REFL; REAL_LT_IMP_LE] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_lm_screen] THEN MATCH_MP_TAC BEAL_PC_PROBE_SUP THEN
    ASM_REWRITE_TAC[GSYM beal_lm_screen];
    ASM_SIMP_TAC[BEAL_PC_PROBE_SUP_MONO; BEAL_PC_PROBE_LE_REFL];
    UNDISCH_TAC
     `beal_pc_probe_le (X:beal_lm_screen)
        (beal_pc_probe_sup (beal_lm_g_q (Lm:beal_lm) si S b a (&0))
                           (beal_lm_g_q Lm si S b h s))` THEN
    REWRITE_TAC[beal_pc_probe_le; beal_pc_probe_sup] THEN SMT_TAC[];
    SUBGOAL_THEN
     `beal_pc_probe_sup
        (beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
           (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up b'))
        (beal_pc_probe_tap (beal_lm_series Lm) si
           (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)) =
      beal_pc_probe_tap (beal_lm_series Lm) si
        (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)`
    MP_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_PROBE_SUP_EQ_RIGHT; BEAL_PC_PROBE_TAP_MONO; BEAL_LM_G_UP_LE];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_PC_PROBE_SUP_ASSOC];
    ASM_SIMP_TAC[BEAL_LM_G_PULL_SC_SUP_TAP; REAL_LE_REFL; BEAL_LM_G_PULL_SC_RAISE] THEN
    MATCH_MP_TAC BEAL_LM_G_REP_CONGR THEN
    EXISTS_TAC `(\r. max b' (beal_lm_g_bend b k f r)):real->real` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_G_REP_RAISE; ETA_AX];
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      REWRITE_TAC[beal_lm_g_bend] THEN ASM_REAL_ARITH_TAC]]);;

(* To represent a (possibly nonmonotone) profile, it is enough that it is    *)
(* representable by expressions after bending                                *)
let BEAL_LM_G_EXISTS_CERT = prove
 (`!p (Lm:beal_lm) si S a k f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           &0 < k /\
           (!b. ?Y. beal_lm_g_rep Lm si S b (beal_lm_g_bend b k f) Y)
           ==> ?P. beal_lm_screen Lm si S P /\ beal_lm_g_cert Lm si S a f P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_EXISTS_SCORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:B`) THEN
  MP_TAC(ISPECL [`a:real`; `&1`; `f:real->real`] BEAL_LM_G_EXISTS_MAJORANT) THEN
  ASM_REWRITE_TAC[REAL_POS] THEN DISCH_THEN(X_CHOOSE_TAC `h:real`) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `h:real`; `&1`; `f:real->real`; `f:real->real`; `c:B`; `k:real`]
   BEAL_LM_G_EVENTUAL_TEST_DEFECT) THEN
  ASM_REWRITE_TAC[REAL_LT_01; EVENTUALLY_AT_NEGINFINITY;
                  BEAL_LM_G_COST_SELF] THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
  ABBREV_TAC `b0 = min b1 a` THEN
  SUBGOAL_THEN `b0 <= b1 /\ b0 <= a` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b0" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b0:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!b. ?P. beal_lm_screen (Lm:beal_lm) si S P /\
            beal_lm_g_test Lm si S a f P h (&1) (c:B) k b`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_LM_G_EXISTS_TEST; REAL_LT_01];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `P:beal_lm_screen` STRIP_ASSUME_TAC o
    SPEC `b0:real`) THEN
  EXISTS_TAC `P:beal_lm_screen` THEN ASM_REWRITE_TAC[beal_lm_g_cert] THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `&1`; `c:B`; `k:real`] THEN
  ASM_REWRITE_TAC[REAL_LT_01; EVENTUALLY_AT_NEGINFINITY] THEN
  EXISTS_TAC `b0:real` THEN X_GEN_TAC `b':real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `R:beal_lm_screen` STRIP_ASSUME_TAC o
    SPEC `b':real`) THEN
  SUBGOAL_THEN `beal_lm_g_test (Lm:beal_lm) si S a f R h (&1) (c:B) k b0`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_G_TEST_RAISE; REAL_LT_01];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_LE_ANTISYM; BEAL_PC_PROBE_DEFECT_EQ_ZERO; beal_lm_screen;
    BEAL_LM_SERIES_CLAUSES]);;

let BEAL_LM_G_CERT_LINE = prove
 (`!p (Lm:beal_lm) si S a h s.
           beal_lm_local_model p Lm /\
           &0 < s
           ==> beal_lm_g_cert Lm si S a (beal_lm_g_line a h s) (beal_lm_g_q Lm si S a h s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_lm_g_cert; BEAL_LM_G_RADIAL_LINE] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `&1`] BEAL_LM_G_EXISTS_SCORE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:B`) THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `s:real`; `c:B`; `&1`] THEN
  ASM_REWRITE_TAC[REAL_LT_01; EVENTUALLY_AT_NEGINFINITY] THEN
  EXISTS_TAC `a:real` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_lm_g_test] THEN
  EXISTS_TAC
   `beal_pc_probe_sup (beal_lm_g_q (Lm:beal_lm) si S b a (&0))
                      (beal_lm_g_q (Lm:beal_lm) si S b h s)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_lm_screen; BEAL_PC_PROBE_SUP; BEAL_LM_SERIES; BEAL_LM_G_Q];
    SIMP_TAC[beal_pc_probe_le; beal_pc_probe_sup];
    REWRITE_TAC[BEAL_PC_PROBE_LE_REFL];
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                  `b:real`; `a:real`; `a:real`; `&0`]
      BEAL_LM_G_Q_LE_TAP) THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                  `b:real`; `h:real`; `a:real`; `s:real`]
      BEAL_LM_G_Q_FLOOR) THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[beal_pc_probe_le; beal_pc_probe_sup; FUN_EQ_THM] THEN
    SMT_TAC[];
    ASM_SIMP_TAC[BEAL_LM_G_UPPER_PULL; REAL_LT_01]]);;

let BEAL_LM_G_CERT_CONST = prove
 (`!p (Lm:beal_lm) si S a.
           beal_lm_local_model p Lm
           ==> beal_lm_g_cert Lm si S a (\r. a)
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_lm_g_cert; BEAL_PROF_RADIAL_CONST] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `&1`] BEAL_LM_G_EXISTS_SCORE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:B`) THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `&1`; `c:B`; `&1`] THEN
  ASM_REWRITE_TAC[REAL_LT_01; EVENTUALLY_AT_NEGINFINITY] THEN
  EXISTS_TAC `a:real` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_lm_g_test] THEN
  EXISTS_TAC `beal_lm_g_q (Lm:beal_lm) si S b a (&0)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_G_Q];
    REWRITE_TAC[BEAL_PC_PROBE_LE_REFL];
    SIMP_TAC[beal_pc_probe_le; beal_pc_probe_sup];
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                  `b:real`; `a:real`; `a:real`; `&0`]
      BEAL_LM_G_Q_LE_TAP) THEN
    ASM_SMT_TAC[beal_pc_probe_le; beal_pc_probe_sup; FUN_EQ_THM];
    ASM_SIMP_TAC[BEAL_LM_G_LOWER_PULL; REAL_LT_01]]);;

(* ------------------------------------------------------------------------- *)
(* Stability.                                                                *)
(* ------------------------------------------------------------------------- *)

(* the restriction of a test to a smaller sector (for BEAL_LM_G_CERT_RES) *)
let BEAL_LM_G_TEST_RES = prove
 (`!p (Lm:beal_lm) si sj S a f P h s c k b.
        beal_lm_local_model p Lm /\
        beal_lm_g_test Lm si S a f P h s c k b /\
        &0 < s /\
        beal_cone_sector_le sj si
        ==> beal_lm_g_test Lm sj S a f
              (beal_pc_probe_res (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P sj)
              h s c k b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_lm_g_test; beal_lm_screen] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:beal_lm_screen` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  EXISTS_TAC
   `beal_pc_probe_res (beal_lm_series (Lm:beal_lm)) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) X sj` THEN
  ASM_SIMP_TAC[GSYM BEAL_LM_G_RES_Q; REAL_LE_REFL; REAL_LT_IMP_LE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_RES THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC BEAL_PC_PROBE_RES_MONO THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[BEAL_PC_PROBE_RES_SUP; BEAL_PC_PROBE_RES_MONO; BEAL_PC_PROBE_SUP];
    ASM_SMT_TAC[BEAL_PC_PROBE_RES_SUP; BEAL_PC_PROBE_RES_TAP];
    ASM_SIMP_TAC[GSYM BEAL_PC_PROBE_RES_PULL; BEAL_LM_G_REP_RES]]);;

let BEAL_LM_G_CERT_RES = prove
 (`!p (Lm:beal_lm) si sj S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_cert Lm si S a f P /\
           beal_cone_sector_le sj si
           ==> beal_lm_g_cert Lm sj S a f
                 (beal_pc_probe_res (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P sj)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_lm_g_cert] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `s:real`; `c:B`; `k:real`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
   (ONCE_REWRITE_RULE[CONJ_SYM] EVENTUALLY_MONO))) THEN
  ASM_SIMP_TAC[BEAL_LM_G_TEST_RES]);;

let BEAL_LM_G_TEST_SHIFT = prove
 (`!p (Lm:beal_lm) si S a f P h s c k b t.
           beal_lm_local_model p Lm /\
           beal_lm_g_test Lm si S a f P h s c k b /\
           &0 < s
           ==> beal_lm_g_test Lm si S (a + t) (\r. f r + t)
                 (beal_pc_probe_shift (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up t)) (h + t) s c
                 k (b + t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_lm_g_test; beal_lm_screen] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:beal_lm_screen` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  EXISTS_TAC
   `beal_pc_probe_shift (beal_lm_series (Lm:beal_lm)) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) X (beal_cone_up t)` THEN
  ASM_SIMP_TAC[GSYM BEAL_LM_G_SHIFT_Q; REAL_LE_REFL; REAL_LT_IMP_LE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_SHIFT THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[BEAL_PC_PROBE_SHIFT_LE_SHIFT_IFF];
    ASM_SMT_TAC[BEAL_PC_PROBE_SHIFT_SUP; BEAL_PC_PROBE_SHIFT_LE_SHIFT_IFF; BEAL_PC_PROBE_SUP];
    ASM_SMT_TAC[BEAL_PC_PROBE_SHIFT_SUP; BEAL_PC_PROBE_SHIFT_TAP; BEAL_CONE_UP_ADD];
    ASM_SIMP_TAC[BEAL_CONE_UP_ADD; BEAL_LM_G_BEND_SHIFT; GSYM BEAL_PC_PROBE_SHIFT_PULL;
      BEAL_LM_G_REP_SHIFT; ETA_AX]]);;

let BEAL_LM_G_CERT_SHIFT = prove
 (`!p (Lm:beal_lm) si S a f P t.
           beal_lm_local_model p Lm /\
           beal_lm_g_cert Lm si S a f P
           ==> beal_lm_g_cert Lm si S (a + t) (\r. f r + t)
                 (beal_pc_probe_shift (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_lm_g_cert] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PROF_RADIAL_SHIFT] THEN
  MAP_EVERY EXISTS_TAC [`h + t:real`; `s:real`; `c:B`; `k:real`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `eventually (\b. beal_lm_g_test (Lm:beal_lm) si S a f P h s (c:B) k b)
               at_neginfinity` THEN
  REWRITE_TAC[EVENTUALLY_AT_NEGINFINITY] THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN EXISTS_TAC `b0 + t:real` THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `f:real->real`; `P:beal_lm_screen`; `h:real`; `s:real`; `c:B`; `k:real`;
    `b - t:real`; `t:real`] BEAL_LM_G_TEST_SHIFT) THEN
  ASM_SMT_TAC[]);;

(* the pull of a test by a scalar, at a higher floor (for                    *)
(* BEAL_LM_G_CERT_PULL)                                                      *)
let BEAL_LM_G_TEST_PULL = prove
 (`!p (Lm:beal_lm) si S a a' f P h s c k b d t.
        beal_lm_local_model p Lm /\
        beal_lm_g_test Lm si S a f P h s c k b /\
        &0 < s /\
        beal_lm_g_score Lm c k /\
        &0 < k /\
        a <= a' /\
        beal_lm_g_score Lm d t /\
        b <= a'
        ==> beal_lm_g_test Lm si S a' (beal_lm_g_bend a' t f)
              (beal_pc_probe_pull (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P
                 (beal_cone_up a') (beal_lm_g_sc Lm S d))
              h s c k b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_lm_g_test] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:beal_lm_screen` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  SUBGOAL_THEN `&0 <= t` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_G_SCORE_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) X`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM beal_lm_screen]; ALL_TAC] THEN
  ABBREV_TAC
   `XP = beal_pc_probe_pull (beal_lm_series (Lm:beal_lm)) si
           (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
           (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) X (beal_cone_up b)
           (beal_lm_g_sc Lm S (d:B))` THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) XP /\
    beal_pc_probe (beal_lm_series Lm) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
      (beal_pc_probe_sup (beal_lm_g_q Lm si S b a (&0))
                         (beal_lm_g_q Lm si S b h s))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "XP" THEN ASM_SIMP_TAC[BEAL_PC_PROBE_PULL];
      MATCH_MP_TAC BEAL_PC_PROBE_SUP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `beal_pc_probe_sup (beal_lm_g_q (Lm:beal_lm) si S b a' (&0))
                      (XP:beal_lm_screen)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_lm_screen; BEAL_PC_PROBE_SUP];
    REWRITE_TAC[BEAL_PC_PROBE_LE_SUP_LEFT];
    MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN
    REWRITE_TAC[BEAL_PC_PROBE_LE_SUP_LEFT] THEN
    TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_pc_probe_pull (beal_lm_series (Lm:beal_lm)) si (\i.
      beal_prof_shape_xgroup S (beal_lm_r Lm i)) (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
      (beal_pc_probe_sup (beal_lm_g_q Lm si S b a (&0)) (beal_lm_g_q Lm si S b h s)) (beal_cone_up
      b) (beal_lm_g_sc Lm S (d:B))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "XP" THEN ASM_SIMP_TAC[BEAL_PC_PROBE_PULL_MONO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_PULL_SUP; BEAL_LM_G_PULL_Q; REAL_LE_REFL;
                 REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC BEAL_PC_PROBE_SUP_MONO THEN CONJ_TAC THEN
    MATCH_MP_TAC BEAL_LM_G_Q_MONO THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `P:beal_lm_screen`)) THEN
    ASM_SIMP_TAC[BEAL_LM_G_PULL_SC_SUP_TAP; BEAL_LM_G_PULL_SC_RAISE] THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `b:real`;
      `a':real`; `a':real`; `&0`] BEAL_LM_G_Q_LE_TAP) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; beal_pc_probe_le; beal_pc_probe_sup; FUN_EQ_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_PULL_SUP] THEN
  MATCH_MP_TAC BEAL_LM_G_REP_CONGR THEN
  EXISTS_TAC
   `(\r. max (beal_lm_g_bend b k (\r. a') r)
             (beal_lm_g_bend b t (beal_lm_g_bend b k f) r)):real->real` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_LM_G_REP_SUP THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_G_LOWER_PULL];
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `b:real`; `d:B`; `t:real`] o MATCH_MP
       (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`]
         BEAL_LM_G_REP_PULL)) THEN
      EXPAND_TAC "XP" THEN ASM_SIMP_TAC[BEAL_LM_G_PULL_SC_MUL; REAL_LE_REFL] THEN
      ASM_SMT_TAC[RING_MUL_SYM; BEAL_LM_O_SUBRING; subring_of; BEAL_LM_G_SCORE_MEM]];
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= t / r` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
    REWRITE_TAC[beal_lm_g_bend] THEN REAL_ARITH_TAC]);;

let BEAL_LM_G_CERT_PULL = prove
 (`!p (Lm:beal_lm) si S a a' f P d t.
           beal_lm_local_model p Lm /\
           beal_lm_g_cert Lm si S a f P /\
           a <= a' /\
           beal_lm_g_score Lm d t
           ==> beal_lm_g_cert Lm si S a' (beal_lm_g_bend a' t f)
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up a')
                    (beal_lm_g_sc Lm S d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_lm_g_cert] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_G_RADIAL_BEND; BEAL_LM_G_SCORE_NONNEG];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `s:real`; `c:B`; `k:real`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `eventually (\b. beal_lm_g_test (Lm:beal_lm) si S a f P h s (c:B) k b)
               at_neginfinity` THEN
  REWRITE_TAC[EVENTUALLY_AT_NEGINFINITY] THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN EXISTS_TAC `min b0 a'` THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_LM_G_TEST_PULL THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `a:real`] THEN ASM_SMT_TAC[]);;

type_invention_error := false;;
