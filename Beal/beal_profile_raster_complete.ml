(* ========================================================================= *)
(* The completion of the correspondence between profiles and probes (a probe *)
(* that is the limit in defect of certified probes whose profiles tend to    *)
(* the given one), its existence, uniqueness and stability, and from it the  *)
(* theorem that the raster of a local model satisfies the raster laws.       *)
(*                                                                           *)
(*   beal_lm_g_completion Lm si S a f P                                      *)
(*       P is a completion of the profile f (BEAL_LM_G_COMPLETION_SCREEN,    *)
(*       _RADIAL, _STEP: the three conjuncts)                                *)
(*   BEAL_LM_G_COMPLETION_OF_CERT                                            *)
(*       a certified probe is a completion                                   *)
(*   BEAL_LM_G_COMPLETION_EX                                                 *)
(*       a radial profile has a completion                                   *)
(*   BEAL_LM_G_COMPLETION_DEFECT                                             *)
(*       the defect of two completions is asymptotically the cost            *)
(*       beal_lm_g_cost of their profiles                                    *)
(*   BEAL_LM_G_COMPLETION_UNIQ                                               *)
(*       two completions of one profile are equal                            *)
(*   BEAL_LM_G_COMPLETION_RES, _PULL, _SHIFT                                 *)
(*       beal_pc_probe_res, beal_pc_probe_pull, beal_pc_probe_shift of a     *)
(*       completion are completions                                          *)
(*   BEAL_LM_RASTER_LAWS                                                     *)
(*       beal_lm_raster_laws Lm (beal_lm_raster Lm) for every local model    *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_raster_basic.ml to                         *)
(* Beal/beal_profile_raster_inverse.ml).                                     *)
(* - beal_lm_g_completion Lm si S a f P has the typing of P as its FIRST     *)
(*   conjunct: beal_lm_screen Lm si S P. The conjunct of                     *)
(*   BEAL_LM_G_COMPLETION_STEP compares P with certified probes through      *)
(*   beal_pc_probe_close, which does not force P to be a probe, and          *)
(*   BEAL_LM_G_COMPLETION_UNIQ would be false for junk predicates. So no     *)
(*   statement with a hypothesis beal_lm_g_completion has a screen           *)
(*   hypothesis, and a statement that concludes it proves the typing         *)
(*   (BEAL_LM_G_COMPLETION_OF_CERT: BEAL_LM_G_CERT_SCREEN; _RES, _PULL,      *)
(*   _SHIFT: the public typing laws BEAL_PC_PROBE_RES, _PULL, _SHIFT). In    *)
(*   BEAL_LM_G_COMPLETION_EX the probe of the conclusion is a screen through *)
(*   the typing conjunct.                                                    *)
(* - That R is close to P within the constant e is                           *)
(*   beal_pc_probe_close .. R P (\i. e).                                     *)
(* - BEAL_LM_RASTER_LAWS: by the definition of beal_lm_raster (a choice      *)
(*   among the TYPED rasters) it follows from the existence of a typed       *)
(*   raster with the laws, BEAL_LM_RASTER_LAWS_EXISTS (?W. beal_lm_is_raster *)
(*   Lm W /\ beal_lm_raster_laws Lm W), by BEAL_LM_RASTER_CHOICE. The raster *)
(*   of that proof is a completion of f if f is radial                       *)
(*   (BEAL_LM_G_COMPLETION_EX), a tap otherwise (BEAL_LM_SCREEN_TAP), chosen *)
(*   by SKOLEM_THM.                                                          *)
(* The Bose laws: the statements have the typing only (beal_lm_local_model p *)
(* Lm); the needs line of Beal/beal_bose_existence.ml is a comment.          *)
(* Proofs. BEAL_LM_G_COMPLETION_EX uses the public law                       *)
(* BEAL_PC_PROBE_EXISTS_LIMIT of the probe calculus (the hypothesis ?n. !m.  *)
(* eventually (\i. m <= n i) is BEAL_LM_EVENTUALLY_GE_MEM with n =           *)
(* beal_lm_prec) and a sequence of positive reals tending to 0               *)
(* (inv (&n + &1)). One tactic: BEAL_LM_G_COMPLETE_ASYM_TAC                  *)
(* (BEAL_ASYM_LINARITH_TAC with the asymptotic relations and the real        *)
(* inequalities among the assumptions). BEAL_LM_G_COMPLETION_RES, _PULL and  *)
(* _SHIFT are instances of one lemma, BEAL_LM_G_COMPLETION_TRANSPORT: a      *)
(* completion is carried along by a map of profiles and a map of screens     *)
(* that take certificates to certificates and do not increase the costs      *)
(* and the defects.                                                          *)
(* Inputs: Beal/beal_profile_raster_density.ml (BEAL_LM_G_CERT_DENSE);       *)
(* through it the raster chain.                                              *)
(* Arithmetic priority: real. No natural number variable occurs in a         *)
(* statement.                                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_raster_density.ml";;
(* needs "Beal/beal_bose_existence.ml";; the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Completion of the correspondence.                                         *)
(* ------------------------------------------------------------------------- *)

(* P is a completion of f: the typing of the probe, f is radial, and for     *)
(* every e > 0 there are a profile g within the cost e of f and a certified  *)
(* probe R of g that is close to P within e                                  *)
let beal_lm_g_completion = new_definition
 `beal_lm_g_completion (Lm:beal_lm) (si:beal_sector) (S:beal_shape) (a:real) (f:real->real)
      (P:beal_lm_screen) <=>
     beal_lm_screen Lm si S P /\
     beal_prof_radial a f /\
     (!e. &0 < e ==>
        ?g R. beal_lm_g_cert Lm si S a g R /\
        (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) f g) <= e /\
        (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) g f) <= e /\
        beal_pc_probe_close (beal_lm_series Lm) si (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
        R P (\i. e))`;;

(* the probe of a completion is a screen (a conjunct of the definition) *)
let BEAL_LM_G_COMPLETION_SCREEN = prove
 (`!(Lm:beal_lm) si S a f P.
           beal_lm_g_completion Lm si S a f P
           ==> beal_lm_screen Lm si S P`,
  SIMP_TAC[beal_lm_g_completion]);;

let BEAL_LM_G_COMPLETION_RADIAL = prove
 (`!(Lm:beal_lm) si S a f P.
           beal_lm_g_completion Lm si S a f P
           ==> beal_prof_radial a f`,
  SIMP_TAC[beal_lm_g_completion]);;

let BEAL_LM_G_COMPLETION_STEP = prove
 (`!(Lm:beal_lm) si S a f P e.
           beal_lm_g_completion Lm si S a f P /\
           &0 < e
           ==> ?g R. beal_lm_g_cert Lm si S a g R /\
                 (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) f g) <= e /\
                 (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) g f) <= e /\
                 beal_pc_probe_close (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) R P (\i. e)`,
  SIMP_TAC[beal_lm_g_completion]);;

let BEAL_LM_G_COMPLETION_OF_CERT = prove
 (`!p (Lm:beal_lm) si S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_cert Lm si S a f P
           ==> beal_lm_g_completion Lm si S a f P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_g_completion] THEN
  ASM_SMT_TAC[BEAL_LM_G_CERT_SCREEN; BEAL_LM_G_CERT_RADIAL; BEAL_LM_G_COST_SELF;
    beal_pc_probe_close; BEAL_ASYM_LE_TRANS; BEAL_ASYM_PRE_EQ; BEAL_PC_PROBE_DEFECT_SELF;
    BEAL_ASYM_MONOTONE_MK]);;

let BEAL_LM_G_COMPLETE_ASYM_TAC : tactic =
  ASSUM_LIST(fun asl -> BEAL_ASYM_LINARITH_TAC
    (filter (fun th ->
       let h,_ = strip_comb (concl th) in
       is_const h &&
       mem (fst(dest_const h))
           ["beal_asym_le"; "beal_asym_eq"; "real_le"; "real_lt"]) asl));;

let BEAL_LM_G_COMPLETION_EX = prove
 (`!p (Lm:beal_lm) si S a f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f
           ==> ?P. beal_lm_g_completion Lm si S a f P`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `nu = beal_lm_mu_shape (Lm:beal_lm) si S (&1)` THEN
  SUBGOAL_THEN `beal_prof_spectrum nu` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:num. ?g R. beal_lm_g_cert (Lm:beal_lm) si S a g R /\
                  beal_lm_g_cost nu f g <= inv(&n + &1) /\
                  beal_lm_g_cost nu g f <= inv(&n + &1)`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_CERT_DENSE; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`gg:num->real->real`; `RR:num->beal_lm_screen`] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e. &0 < e ==> ?N:num. !n. N <= n ==> inv(&n + &1) < e`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC `e:real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LET_TRANS `inv(&N)` THEN
    ASM_SMT_TAC[REAL_LE_INV2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `RR:num->beal_lm_screen`] BEAL_PC_PROBE_EXISTS_LIMIT) THEN
  REWRITE_TAC[BEAL_LM_SERIES_CLAUSES; GSYM beal_lm_screen] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_LM_SERIES];
      ASM_MESON_TAC[BEAL_LM_QUERY_GROUPS];
      EXISTS_TAC `beal_lm_prec:(B)beal_lm_iota->num` THEN X_GEN_TAC `m:num` THEN
      MP_TAC(ISPECL [`m:num`; `{}:(num->B)->bool`] BEAL_LM_EVENTUALLY_GE_MEM) THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET];
      ASM_MESON_TAC[BEAL_LM_G_CERT_SCREEN];
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                     `a:real`; `(gg:num->real->real) m`;
                     `(gg:num->real->real) n`; `(RR:num->beal_lm_screen) m`;
                     `(RR:num->beal_lm_screen) n`] BEAL_LM_G_CERT_DEFECT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`nu:real->real`; `a:real`; `(gg:num->real->real) m`;
                     `f:real->real`; `(gg:num->real->real) n`]
            BEAL_LM_G_COST_TRIANGLE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[BEAL_LM_G_CERT_RADIAL]; DISCH_TAC] THEN
      SUBGOAL_THEN
       `beal_lm_g_cost nu (gg (m:num)) f < e / &2 /\
        beal_lm_g_cost nu f (gg (n:num)) < e / &2`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      BEAL_LM_G_COMPLETE_ASYM_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:beal_lm_screen` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `P:beal_lm_screen` THEN ASM_REWRITE_TAC[beal_lm_g_completion] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_SMT_TAC[]);;

let BEAL_LM_G_COMPLETION_DEFECT = prove
 (`!p (Lm:beal_lm) si S a f g P R.
           beal_lm_local_model p Lm /\
           beal_lm_g_completion Lm si S a f P /\
           beal_lm_g_completion Lm si S a g R
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_defect (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P R)
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) f g))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_EQ_OF_FORALL_ABS_SUB_LE_CONST THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ABBREV_TAC `nu = beal_lm_mu_shape (Lm:beal_lm) si S (&1)` THEN
  SUBGOAL_THEN `beal_prof_spectrum nu` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
                 `f:real->real`; `P:beal_lm_screen`; `e / &4`]
        BEAL_LM_G_COMPLETION_STEP) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &4 <=> &0 < e`; beal_pc_probe_close;
                  BEAL_LM_SERIES_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':real->real`
   (X_CHOOSE_THEN `P':beal_lm_screen` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
                 `g:real->real`; `R:beal_lm_screen`; `e / &4`]
        BEAL_LM_G_COMPLETION_STEP) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &4 <=> &0 < e`; beal_pc_probe_close;
                  BEAL_LM_SERIES_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':real->real`
   (X_CHOOSE_THEN `R':beal_lm_screen` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY (fun (x,y,z) ->
    MP_TAC(ISPECL
     [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
      `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`; x; y; z]
     BEAL_PC_PROBE_DEFECT_TRIANGLE) THEN
    ASM_SIMP_TAC[GSYM beal_lm_screen; BEAL_LM_SERIES_CLAUSES; BEAL_LM_G_COMPLETION_SCREEN;
      BEAL_LM_G_CERT_SCREEN;
        BEAL_LM_SERIES] THEN
    DISCH_TAC)
   [`P:beal_lm_screen`,`P':beal_lm_screen`,`R:beal_lm_screen`;
    `P':beal_lm_screen`,`R':beal_lm_screen`,`R:beal_lm_screen`;
    `P':beal_lm_screen`,`P:beal_lm_screen`,`R':beal_lm_screen`;
    `P:beal_lm_screen`,`R:beal_lm_screen`,`R':beal_lm_screen`] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                 `a:real`; `f':real->real`; `g':real->real`;
                 `P':beal_lm_screen`; `R':beal_lm_screen`]
        BEAL_LM_G_CERT_DEFECT) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun (x,y,z) ->
    MP_TAC(ISPECL [`nu:real->real`; `a:real`; x; y; z]
      BEAL_LM_G_COST_TRIANGLE) THEN
    ASM_SIMP_TAC[BEAL_LM_G_COMPLETION_RADIAL; BEAL_LM_G_CERT_RADIAL] THEN DISCH_TAC)
   [`f:real->real`,`f':real->real`,`g:real->real`;
    `f':real->real`,`g':real->real`,`g:real->real`;
    `f':real->real`,`f:real->real`,`g':real->real`;
    `f:real->real`,`g:real->real`,`g':real->real`] THEN
  BEAL_LM_G_COMPLETE_ASYM_TAC);;

let BEAL_LM_G_COMPLETION_UNIQ = prove
 (`!p (Lm:beal_lm) si S a f P R.
           beal_lm_local_model p Lm /\
           beal_lm_g_completion Lm si S a f P /\
           beal_lm_g_completion Lm si S a f R
           ==> P = R`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!X Y. beal_lm_g_completion (Lm:beal_lm) si S a f X /\
          beal_lm_g_completion Lm si S a f Y
          ==> beal_pc_probe_le X Y`
   (fun th -> ASM_MESON_TAC[th; BEAL_PC_PROBE_LE_ANTISYM]) THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `X:beal_lm_screen`; `Y:beal_lm_screen`] BEAL_PC_PROBE_DEFECT_EQ_ZERO) THEN
  REWRITE_TAC[GSYM beal_lm_screen; BEAL_LM_SERIES_CLAUSES] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_SERIES; BEAL_LM_G_COMPLETION_SCREEN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `f:real->real`; `f:real->real`; `X:beal_lm_screen`; `Y:beal_lm_screen`]
   BEAL_LM_G_COMPLETION_DEFECT) THEN
  ASM_REWRITE_TAC[BEAL_LM_G_COST_SELF]);;

(* A completion is carried along by a map m of profiles and a map M of       *)
(* screens that take certificates to certificates and do not increase the    *)
(* costs and the defects.                                                    *)
let BEAL_LM_G_COMPLETION_TRANSPORT = prove
 (`!p (Lm:beal_lm) si sj S a b f P (m:(real->real)->real->real)
    (M:beal_lm_screen->beal_lm_screen).
           beal_lm_local_model p Lm /\
           beal_lm_g_completion Lm si S a f P /\
           beal_lm_screen Lm sj S (M P) /\
           beal_prof_radial b (m f) /\
           (!g R. beal_lm_g_cert Lm si S a g R
                  ==> beal_lm_g_cert Lm sj S b (m g) (M R)) /\
           (!g g'. beal_prof_radial a g /\ beal_prof_radial a g'
                   ==> beal_lm_g_cost (beal_lm_mu_shape Lm sj S (&1)) (m g) (m g') <=
                       beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) g g') /\
           (!R R'. beal_lm_screen Lm si S R /\ beal_lm_screen Lm si S R'
                   ==> beal_asym_le beal_lm_u
                         (beal_pc_probe_defect (beal_lm_series Lm) sj
                            (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (M R) (M R'))
                         (beal_pc_probe_defect (beal_lm_series Lm) si
                            (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) R R'))
           ==> beal_lm_g_completion Lm sj S b (m f) (M P)`,
  ASM_SMT_TAC[beal_lm_g_completion; beal_pc_probe_close; BEAL_LM_SERIES_CLAUSES;
    BEAL_LM_G_CERT_SCREEN; BEAL_LM_G_CERT_RADIAL; BEAL_ASYM_LE_TRANS]);;

let BEAL_LM_G_COMPLETION_RES = prove
 (`!p (Lm:beal_lm) si sj S a f P.
           beal_lm_local_model p Lm /\
           beal_lm_g_completion Lm si S a f P /\
           beal_cone_sector_le sj si
           ==> beal_lm_g_completion Lm sj S a f
                 (beal_pc_probe_res (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P sj)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `sj:beal_sector`; `S:beal_shape`;
    `a:real`; `a:real`; `f:real->real`; `P:beal_lm_screen`; `\f:real->real. f`;
    `\P. beal_pc_probe_res (beal_lm_series (Lm:beal_lm)) si
           (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P sj`]
   BEAL_LM_G_COMPLETION_TRANSPORT)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_lm_g_completion]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_lm_screen; BEAL_PC_PROBE_RES];
    ASM_MESON_TAC[BEAL_LM_G_CERT_RES];
    ASM_SIMP_TAC[BEAL_LM_G_COST_MONO_MEASURE; BEAL_LM_MU_SHAPE_MEAS; BEAL_LM_G_SPECTRUM_MU_SHAPE;
      BEAL_LM_G_MU_SHAPE_MONO];
    ASM_SMT_TAC[beal_lm_screen; BEAL_PC_PROBE_DEFECT_RES_LE; BEAL_LM_SERIES_CLAUSES]]);;

let BEAL_LM_G_COMPLETION_PULL = prove
 (`!p (Lm:beal_lm) si S a h f P c k.
           beal_lm_local_model p Lm /\
           beal_lm_g_completion Lm si S a f P /\
           a <= h /\
           beal_lm_g_score Lm c k
           ==> beal_lm_g_completion Lm si S h (beal_lm_g_bend h k f)
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up h)
                    (beal_lm_g_sc Lm S c))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `si:beal_sector`; `S:beal_shape`;
    `a:real`; `h:real`; `f:real->real`; `P:beal_lm_screen`; `beal_lm_g_bend h k`;
    `\P. beal_pc_probe_pull (beal_lm_series (Lm:beal_lm)) si
           (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
           (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up h)
           (beal_lm_g_sc Lm S c)`]
   BEAL_LM_G_COMPLETION_TRANSPORT)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_lm_g_completion]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_lm_screen; BEAL_PC_PROBE_PULL; BEAL_LM_QUERY_GROUPS; BEAL_LM_G_SC];
    ASM_SMT_TAC[BEAL_LM_G_RADIAL_BEND; BEAL_LM_G_SCORE_NONNEG];
    ASM_MESON_TAC[BEAL_LM_G_CERT_PULL];
    ASM_SIMP_TAC[BEAL_LM_G_COST_BEND_LE; BEAL_LM_G_SPECTRUM_MU_SHAPE; BEAL_LM_G_SCORE_NONNEG];
    ASM_SMT_TAC[beal_lm_screen; BEAL_PC_PROBE_DEFECT_PULL_LE; BEAL_LM_QUERY_GROUPS;
      BEAL_LM_G_SC; BEAL_LM_SERIES_CLAUSES]]);;

let BEAL_LM_G_COMPLETION_SHIFT = prove
 (`!p (Lm:beal_lm) si S a f P t.
           beal_lm_local_model p Lm /\
           beal_lm_g_completion Lm si S a f P
           ==> beal_lm_g_completion Lm si S (a + t) (\r. f r + t)
                 (beal_pc_probe_shift (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up t))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `si:beal_sector`; `S:beal_shape`;
    `a:real`; `a + t:real`; `f:real->real`; `P:beal_lm_screen`;
    `\(f:real->real) r. f r + t`;
    `\P. beal_pc_probe_shift (beal_lm_series (Lm:beal_lm)) si
           (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up t)`]
   BEAL_LM_G_COMPLETION_TRANSPORT)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_lm_g_completion]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  ASM_SIMP_TAC[BEAL_PROF_RADIAL_SHIFT; BEAL_LM_G_COST_SHIFT; REAL_LE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_lm_screen; BEAL_PC_PROBE_SHIFT];
    ASM_MESON_TAC[BEAL_LM_G_CERT_SHIFT];
    ASM_SMT_TAC[beal_lm_screen; BEAL_ASYM_PRE_EQ; BEAL_PC_PROBE_DEFECT_SHIFT;
      BEAL_LM_SERIES_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* The raster of a local model satisfies the raster laws.                    *)
(* ------------------------------------------------------------------------- *)

(* some typed raster satisfies the laws: the raster of the completions *)
let BEAL_LM_RASTER_LAWS_EXISTS = prove
 (`!p (Lm:beal_lm).
           beal_lm_local_model p Lm
           ==> ?W. beal_lm_is_raster Lm W /\ beal_lm_raster_laws Lm W`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!si S a f. ?P. beal_lm_screen (Lm:beal_lm) si S P /\
                   (beal_prof_radial a f
                    ==> beal_lm_g_completion Lm si S a f P)`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_COMPLETION_EX; BEAL_LM_G_COMPLETION_SCREEN; BEAL_LM_SCREEN_TAP];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:beal_lm_raster` (LABEL_TAC "W")) THEN
  EXISTS_TAC `W:beal_lm_raster` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[beal_lm_is_raster]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!si S a f P. beal_lm_g_completion (Lm:beal_lm) si S a f P
                 ==> W si S a f = P`
  (LABEL_TAC "un") THENL
   [ASM_SMT_TAC[BEAL_LM_G_COMPLETION_UNIQ; BEAL_LM_G_COMPLETION_RADIAL];
    ALL_TAC] THEN
  REWRITE_TAC[beal_lm_raster_laws] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_COMPLETION_OF_CERT; BEAL_LM_G_CERT_CONST];
    ASM_SMT_TAC[BEAL_LM_G_LINE; beal_lm_g_q; BEAL_LM_G_COMPLETION_OF_CERT; BEAL_LM_G_CERT_LINE];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM beal_lm_g_cost] THEN
    ASM_MESON_TAC[BEAL_LM_G_COMPLETION_DEFECT];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[GSYM BEAL_LM_G_BEND; GSYM beal_lm_g_sc] THEN
    USE_THEN "un" MATCH_MP_TAC THEN
    MATCH_MP_TAC BEAL_LM_G_COMPLETION_PULL THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `a:real`] THEN
    ASM_SIMP_TAC[beal_lm_g_score];
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[BEAL_LM_G_COMPLETION_RES];
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[BEAL_LM_G_COMPLETION_SHIFT]]);;

(* the raster of a local model satisfies the raster laws (from the existence *)
(* by BEAL_LM_RASTER_CHOICE)                                                 *)
let BEAL_LM_RASTER_LAWS = prove
 (`!p (Lm:beal_lm).
           beal_lm_local_model p Lm
           ==> beal_lm_raster_laws Lm (beal_lm_raster Lm)`,
  ASM_SMT_TAC[BEAL_LM_RASTER_CHOICE; BEAL_LM_RASTER_LAWS_EXISTS]);;

type_invention_error := false;;
