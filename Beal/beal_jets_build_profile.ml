(* ========================================================================= *)
(* Families of bounded probes indexed by strips that follow the strip        *)
(* (ceilings, sups, cooling, interpolation), and their stability under       *)
(* pulls, joins and finite sups.                                             *)
(*                                                                           *)
(*   beal_jets_build_tracks b L si X P   the family P follows the strips     *)
(*   BEAL_JETS_BUILD_TRACKS_CEIL, _TRACKS_SUP, _TRACKS_COOL, _TRACKS_CURVED  *)
(*                                       its four conditions                 *)
(*   BEAL_JETS_BUILD_READ_ATOM_PULL      the reading of a pull in atomic     *)
(*                                       alphabets                           *)
(*   BEAL_JETS_BUILD_CURVED_PULL, BEAL_JETS_BUILD_TRACKS_PULL                *)
(*                                       the pull of a family along          *)
(*                                       homomorphisms                       *)
(*   BEAL_JETS_BUILD_CURVED_OF_PULL, BEAL_JETS_BUILD_TRACKS_OF_PULL          *)
(*                                       from the pull along surjective      *)
(*                                       homomorphisms back to the family    *)
(*   BEAL_JETS_BUILD_CURVED_SUP, BEAL_JETS_BUILD_TRACKS_JOIN                 *)
(*                                       the sup of two families             *)
(*   BEAL_JETS_BUILD_TRACKS_BOT          the constant family of the bottom   *)
(*                                       probe                               *)
(*   BEAL_JETS_BUILD_TRACKS_FINSET_SUP   the finite sup of families          *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_frame.ml, Beal/beal_jet_bounds_strip.ml,   *)
(* Beal/beal_jet_bounds_bounded_probes.ml).                                  *)
(* - A series is L:beal_series with beal_pc_series L; X, Y are families of   *)
(*   finite abelian groups X:I->(idx)group with beal_pc_groups; a strip is   *)
(*   its function g:real->real with beal_jets_strip b g; a bounded probe is  *)
(*   P:beal_probe with beal_pc_b_probe L si X P.                             *)
(* - A family of bounded probes indexed by strips is                         *)
(*   P:(real->real)->beal_probe, constrained on strips only: the statements  *)
(*   have the hypothesis !g. beal_jets_strip b g ==> beal_pc_b_probe L si X  *)
(*   (P g) (the predicate beal_jets_build_tracks does not contain it, as     *)
(*   beal_jets_curved does not).                                             *)
(* - beal_jets_build_tracks is defined as the conjunction of its four        *)
(*   conditions, with the arguments of beal_jets_curved (b L si X P). The    *)
(*   ceiling of a strip is beal_jets_strip_ceil g t; the ceiling, the        *)
(*   cooling and the pull of a bounded probe, the sup of two, the bottom     *)
(*   probe and a finite sup are beal_pc_b_probe_ceil, _cool, _pull,          *)
(*   beal_pc_probe_sup, beal_pc_b_probe_bot, beal_pc_b_probe_fsup.           *)
(* - A family of additive maps from X to Y is f:I->idx->idx with             *)
(*   group_homomorphism (X i,Y i) (f i) at every i; that the f i are         *)
(*   surjective is relative to the carriers.                                 *)
(* - BEAL_JETS_BUILD_READ_ATOM_PULL: the alphabets A i are finite nonempty   *)
(*   sets of idx (A:I->idx->bool), and x is x:I->idx->idx typed on A i; the  *)
(*   reading of the pull is beal_pc_probe_read L si X                        *)
(*   (\i. beal_cone_env_atom si (A i)) (pull) x.                             *)
(* - BEAL_JETS_BUILD_TRACKS_FINSET_SUP: the finite set is s:D->bool with     *)
(*   FINITE s; the family is F' (F is a HOL constant); the hypotheses are    *)
(*   asked for the d in s only.                                              *)
(* - beal_pc_groups X is a hypothesis where no bounded probe carries the     *)
(*   family (the domain of a pull, bot, a finite sup that may be empty).     *)
(* Lemmas: BEAL_JETS_BUILD_HOM_CARRIER, _SECTION (a section chosen on the    *)
(* carriers), _ENVS_ATOM, _READ_ATOM.                                        *)
(* Inputs: Beal/beal_jet_bounds_strip.ml (strips, ceilings; through it       *)
(* frames, beal_jets_curved, bounded probes and the public laws of the       *)
(* probe calculus).                                                          *)
(* Arithmetic priority: real. No natural-number binder.                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_strip.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Families of bounded probes that follow the strips.                        *)
(* ------------------------------------------------------------------------- *)

(* The family P follows the strips: four conditions *)
let beal_jets_build_tracks = new_definition
 `beal_jets_build_tracks (b:beal_budget) (L:beal_series) (si:beal_sector)
                         (X:I->(idx)group) (P:(real->real)->beal_probe) <=>
    (!t g. beal_jets_strip b g /\ beal_jets_strip_ceil g t
           ==> beal_pc_b_probe_ceil L si X (P g) t) /\
    (!f g h. beal_jets_strip b f /\ beal_jets_strip b g /\
             beal_jets_strip b h /\
             (!r. &0 < r ==> h r = max (f r) (g r))
             ==> P h = beal_pc_probe_sup (P f) (P g)) /\
    (!f g t. beal_jets_strip b f /\ beal_jets_strip b g /\ &0 <= t /\
             (!r. &0 < r ==> g r = max (&0) (f r - t))
             ==> beal_pc_b_probe_cool L si X (P f) t = P g) /\
    beal_jets_curved b L si X P`;;

let BEAL_JETS_BUILD_TRACKS_CEIL = prove
 (`!b (L:beal_series) si X P.
        beal_jets_build_tracks b L si X P
        ==> (!t g. beal_jets_strip b g /\ beal_jets_strip_ceil g t
                   ==> beal_pc_b_probe_ceil L si X (P g) t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_tracks] THEN
  DISCH_THEN(ACCEPT_TAC o el 0 o CONJUNCTS));;

let BEAL_JETS_BUILD_TRACKS_SUP = prove
 (`!b (L:beal_series) si X P.
        beal_jets_build_tracks b L si X P
        ==> (!f g h. beal_jets_strip b f /\ beal_jets_strip b g /\
                     beal_jets_strip b h /\
                     (!r. &0 < r ==> h r = max (f r) (g r))
                     ==> P h = beal_pc_probe_sup (P f) (P g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_tracks] THEN
  DISCH_THEN(ACCEPT_TAC o el 1 o CONJUNCTS));;

let BEAL_JETS_BUILD_TRACKS_COOL = prove
 (`!b (L:beal_series) si X P.
        beal_jets_build_tracks b L si X P
        ==> (!f g t. beal_jets_strip b f /\ beal_jets_strip b g /\ &0 <= t /\
                     (!r. &0 < r ==> g r = max (&0) (f r - t))
                     ==> beal_pc_b_probe_cool L si X (P f) t = P g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_tracks] THEN
  DISCH_THEN(ACCEPT_TAC o el 2 o CONJUNCTS));;

let BEAL_JETS_BUILD_TRACKS_CURVED = prove
 (`!b (L:beal_series) si X P.
        beal_jets_build_tracks b L si X P ==> beal_jets_curved b L si X P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_tracks] THEN
  DISCH_THEN(ACCEPT_TAC o el 3 o CONJUNCTS));;
let BEAL_JETS_BUILD_READ_ATOM_PULL = prove
 (`!(L:beal_series) si X Y (A:I->idx->bool) P f x.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i. FINITE (A i) /\ ~(A i = {})) /\
        (!i a. a IN A i ==> x i a IN group_carrier (X i))
        ==> beal_pc_probe_read L si X (\i. beal_cone_env_atom si (A i))
              (beal_pc_b_probe_pull L si X Y P f) x =
            beal_pc_probe_read L si Y (\i. beal_cone_env_atom si (A i)) P
              (\i a. f i (x i a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (\i:I. beal_cone_env_atom si (A i))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_envs; BEAL_CONE_ENV_ATOM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_b_probe (L:beal_series) si X (beal_pc_b_probe_pull L si X Y P f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i a. a IN (A:I->idx->bool) i
          ==> (f:I->idx->idx) i (x i a) IN group_carrier (Y i)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[group_homomorphism; SUBSET; IN_IMAGE]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `\i:I. beal_cone_env_atom si (A i)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_READ; BEAL_PC_B_PROBE_RAW;
               BEAL_CONE_ENV_ATOM] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `v:beal_val`] THEN
  REWRITE_TAC[BEAL_CONE_ENV_ATOM; ETA_AX] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`; `A:I->idx->bool`;
    `v:beal_val`] BEAL_PC_WORLD_ASSIGNS_ATOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [beal_pc_val]) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ; BEAL_PC_B_PROBE_RAW;
               BEAL_CONE_ENV_ATOM; BEAL_CONE_ENV_TYPED_ATOM; EVENTUALLY_TRUE;
               beal_pc_val; BEAL_PC_B_PROBE_HAS_PULL; BEAL_PC_WORLD_HAS_TAP;
               BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP]);;
(* A homomorphism maps the carrier into the carrier *)
let BEAL_JETS_BUILD_HOM_CARRIER = prove
 (`!(X:(idx)group) (Y:(idx)group) f x.
        group_homomorphism (X,Y) f /\ x IN group_carrier X
        ==> f x IN group_carrier Y`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]);;

let BEAL_JETS_BUILD_CURVED_PULL = prove
 (`!b (L:beal_series) si X Y P f.
        beal_pc_series L /\ beal_pc_groups X /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si Y (P g)) /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_jets_curved b L si Y P
        ==> beal_jets_curved b L si X
              (\g. beal_pc_b_probe_pull L si X Y (P g) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_jets_curved] THEN
  MAP_EVERY X_GEN_TAC
   [`t:real`; `f0:real->real`; `g0:real->real`; `h0:real->real`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`A:I->idx->bool`; `x:I->idx->idx`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_READ_ATOM_PULL] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`t:real`; `f0:real->real`; `g0:real->real`; `h0:real->real`] o
   REWRITE_RULE[beal_jets_curved]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_BUILD_HOM_CARRIER THEN
  EXISTS_TAC `(X:I->(idx)group) i` THEN ASM_SIMP_TAC[]);;
let BEAL_JETS_BUILD_TRACKS_PULL = prove
 (`!b (L:beal_series) si X Y P f.
        beal_pc_series L /\ beal_pc_groups X /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si Y (P g)) /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_jets_build_tracks b L si Y P
        ==> beal_jets_build_tracks b L si X
              (\g. beal_pc_b_probe_pull L si X Y (P g) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[beal_jets_build_tracks]) THEN
  REWRITE_TAC[beal_jets_build_tracks] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:real`; `g0:real->real`] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_PULL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BEAL_JETS_STRIP_CEIL_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`b:beal_budget`; `g0:real->real`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f0:real->real`; `g0:real->real`; `h0:real->real`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(P:(real->real)->beal_probe) h0 = beal_pc_probe_sup (P f0) (P g0)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_SUP THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f0:real->real`; `g0:real->real`; `t:real`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(P:(real->real)->beal_probe) g0 =
      beal_pc_b_probe_cool (L:beal_series) si Y (P f0) t`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PC_B_PROBE_COOL_PULL THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC BEAL_JETS_BUILD_CURVED_PULL THEN ASM_REWRITE_TAC[]]);;
(* A section of a family of maps onto the carriers *)
let BEAL_JETS_BUILD_SECTION = prove
 (`!(X:I->(idx)group) (Y:I->(idx)group) (f:I->idx->idx).
        (!i y. y IN group_carrier (Y i)
               ==> ?x. x IN group_carrier (X i) /\ f i x = y)
        ==> ?s. !i y. y IN group_carrier (Y i)
                      ==> s i y IN group_carrier (X i) /\ f i (s i y) = y`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\(i:I) (y:idx). @x. x IN group_carrier ((X:I->(idx)group) i) /\
                        (f:I->idx->idx) i x = y` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC SELECT_CONV THEN
  ASM_SIMP_TAC[]);;

let BEAL_JETS_BUILD_CURVED_OF_PULL = prove
 (`!b (L:beal_series) si X Y P f.
        beal_pc_series L /\ beal_pc_groups X /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si Y (P g)) /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i y. y IN group_carrier (Y i)
               ==> ?x. x IN group_carrier (X i) /\ f i x = y) /\
        beal_jets_curved b L si X
          (\g. beal_pc_b_probe_pull L si X Y (P g) f)
        ==> beal_jets_curved b L si Y P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_jets_curved] THEN
  MAP_EVERY X_GEN_TAC
   [`t:real`; `f0:real->real`; `g0:real->real`; `h0:real->real`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`A:I->idx->bool`; `x:I->idx->idx`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_BUILD_SECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:I->idx->idx`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`t:real`; `f0:real->real`; `g0:real->real`; `h0:real->real`] o
   REWRITE_RULE[beal_jets_curved]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`A:I->idx->bool`; `\(i:I) (a:idx). (s:I->idx->idx) i (x i a)`]) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_READ_ATOM_PULL] THEN
  MATCH_MP_TAC EQ_IMP THEN
  SUBGOAL_THEN
   `!Q. beal_pc_probe_read (L:beal_series) si Y
          (\i. beal_cone_env_atom si ((A:I->idx->bool) i)) Q
          (\i a. (f:I->idx->idx) i ((s:I->idx->idx) i (x i a))) =
        beal_pc_probe_read L si Y (\i. beal_cone_env_atom si (A i)) Q x`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_READ_AGREE THEN
  REWRITE_TAC[BEAL_CONE_ENV_ATOM] THEN ASM_SIMP_TAC[]);;
let BEAL_JETS_BUILD_TRACKS_OF_PULL = prove
 (`!b (L:beal_series) si X Y P f.
        beal_pc_series L /\ beal_pc_groups X /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si Y (P g)) /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i y. y IN group_carrier (Y i)
               ==> ?x. x IN group_carrier (X i) /\ f i x = y) /\
        beal_jets_build_tracks b L si X
          (\g. beal_pc_b_probe_pull L si X Y (P g) f)
        ==> beal_jets_build_tracks b L si Y P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[beal_jets_build_tracks]) THEN
  SUBGOAL_THEN
   `eventually
     (\i:I. !y. y IN group_carrier (Y i)
                ==> ?x. x IN group_carrier (X i) /\ (f:I->idx->idx) i x = y)
     (FST(L:beal_series))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EVENTUALLY_TRUE]; ALL_TAC] THEN
  REWRITE_TAC[beal_jets_build_tracks] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:real`; `g0:real->real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `beal_pc_b_probe (L:beal_series) si Y (P(g0:real->real))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `beal_pc_groups (Y:I->(idx)group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_B_PROBE_GROUPS]; ALL_TAC] THEN
    MP_TAC(SPEC_ALL BEAL_JETS_BUILD_SECTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `s:I->idx->idx`) THEN
    REWRITE_TAC[beal_pc_b_probe_ceil; BEAL_PC_PROBE_LE_IFF] THEN
    MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `y:beal_val`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
      `beal_pc_probe_tap (L:beal_series) si Y (beal_cone_up t)`;
      `W:beal_pc_world`; `y:beal_val`] BEAL_PC_PROBE_NORMAL) THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; GSYM beal_pc_world_has; beal_pc_val] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
      `Y:I->(idx)group`; `X:I->(idx)group`; `beal_cone_up t`; `y:beal_val`;
      `s:I->idx->idx`] BEAL_PC_B_PROBE_TAP_MAP) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `g0:real->real`]) THEN
    ASM_REWRITE_TAC[beal_pc_b_probe_ceil; BEAL_PC_PROBE_LE_IFF] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`W:beal_pc_world`;
      `\(i:I) (w:beal_pc_samples). (s:I->idx->idx) i ((y:beal_val) i w)`]) THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_HAS_PULL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f0:real->real`; `g0:real->real`; `h0:real->real`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
      `Y:I->(idx)group`; `(P:(real->real)->beal_probe) h0`;
      `beal_pc_probe_sup ((P:(real->real)->beal_probe) f0) (P g0)`;
      `f:I->idx->idx`] BEAL_PC_B_PROBE_PULL_INJ) THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_SUP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_SUP] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`f0:real->real`; `g0:real->real`; `h0:real->real`]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f0:real->real`; `g0:real->real`; `t:real`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
      `Y:I->(idx)group`;
      `beal_pc_b_probe_cool (L:beal_series) si Y
         ((P:(real->real)->beal_probe) f0) t`;
      `(P:(real->real)->beal_probe) g0`;
      `f:I->idx->idx`] BEAL_PC_B_PROBE_PULL_INJ) THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_COOL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM BEAL_PC_B_PROBE_COOL_PULL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`f0:real->real`; `g0:real->real`; `t:real`]) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_JETS_BUILD_CURVED_OF_PULL THEN
    MAP_EVERY EXISTS_TAC [`X:I->(idx)group`; `f:I->idx->idx`] THEN
    ASM_REWRITE_TAC[]]);;
(* The atomic alphabets are a family of environments *)
let BEAL_JETS_BUILD_ENVS_ATOM = prove
 (`!si (A:I->idx->bool).
        (!i. FINITE (A i) /\ ~(A i = {}))
        ==> beal_pc_envs (\i. beal_cone_env_atom si (A i))`,
  SIMP_TAC[beal_pc_envs; BEAL_CONE_ENV_ATOM]);;

(* The reading of a bounded probe in atomic alphabets is a reading *)
let BEAL_JETS_BUILD_READ_ATOM = prove
 (`!(L:beal_series) si Y (A:I->idx->bool) P x.
        beal_pc_b_probe L si Y P /\
        (!i. FINITE (A i) /\ ~(A i = {})) /\
        (!i a. a IN A i ==> x i a IN group_carrier (Y i))
        ==> beal_pc_read L (\i. beal_cone_env_atom si (A i))
              (beal_pc_probe_read L si Y (\i. beal_cone_env_atom si (A i))
                 P x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_READ THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_ENVS_ATOM; BEAL_PC_B_PROBE_RAW;
               BEAL_CONE_ENV_ATOM]);;

let BEAL_JETS_BUILD_CURVED_SUP = prove
 (`!b (L:beal_series) si Y P Q.
        beal_pc_series L /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si Y (P g)) /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si Y (Q g)) /\
        beal_jets_curved b L si Y P /\ beal_jets_curved b L si Y Q
        ==> beal_jets_curved b L si Y (\g. beal_pc_probe_sup (P g) (Q g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_jets_curved] THEN
  MAP_EVERY X_GEN_TAC
   [`t:real`; `f0:real->real`; `g0:real->real`; `h0:real->real`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`A:I->idx->bool`; `x:I->idx->idx`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. beal_jets_strip b g
        ==> beal_pc_probe_read (L:beal_series) si Y
              (\i. beal_cone_env_atom si ((A:I->idx->bool) i))
              (beal_pc_probe_sup (P g) (Q g)) x =
            beal_pc_read_sup
              (beal_pc_probe_read L si Y (\i. beal_cone_env_atom si (A i))
                 (P g) x)
              (beal_pc_probe_read L si Y (\i. beal_cone_env_atom si (A i))
                 (Q g) x)`
   (fun th -> ASM_SIMP_TAC[th])
  THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_READ_SUP THEN
    ASM_SIMP_TAC[BEAL_JETS_BUILD_ENVS_ATOM; BEAL_PC_B_PROBE_RAW;
                 BEAL_CONE_ENV_ATOM; BEAL_CONE_ENV_TYPED_ATOM;
                 EVENTUALLY_TRUE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_SUP THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_READ_ATOM] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `beal_jets_curved b (L:beal_series) si Y
        (P:(real->real)->beal_probe)`;
    UNDISCH_TAC
     `beal_jets_curved b (L:beal_series) si Y
        (Q:(real->real)->beal_probe)`] THEN
  REWRITE_TAC[beal_jets_curved] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`t:real`; `f0:real->real`; `g0:real->real`; `h0:real->real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let BEAL_JETS_BUILD_TRACKS_JOIN = prove
 (`!b (L:beal_series) si Y P Q.
        beal_pc_series L /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si Y (P g)) /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si Y (Q g)) /\
        beal_jets_build_tracks b L si Y P /\
        beal_jets_build_tracks b L si Y Q
        ==> beal_jets_build_tracks b L si Y
              (\g. beal_pc_probe_sup (P g) (Q g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_jets_build_tracks] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_SUP THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f0:real->real`; `g0:real->real`; `h0:real->real`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(P:(real->real)->beal_probe) h0 = beal_pc_probe_sup (P f0) (P g0) /\
      (Q:(real->real)->beal_probe) h0 = beal_pc_probe_sup (Q f0) (Q g0)`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[beal_pc_probe_sup; FUN_EQ_THM] THEN
      REPEAT GEN_TAC THEN CONV_TAC TAUT];
    MAP_EVERY X_GEN_TAC [`f0:real->real`; `g0:real->real`; `t:real`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(P:(real->real)->beal_probe) g0 =
      beal_pc_b_probe_cool (L:beal_series) si Y (P f0) t /\
      (Q:(real->real)->beal_probe) g0 =
      beal_pc_b_probe_cool (L:beal_series) si Y (Q f0) t`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC BEAL_PC_B_PROBE_COOL_SUP THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC BEAL_JETS_BUILD_CURVED_SUP THEN ASM_REWRITE_TAC[]]);;
let BEAL_JETS_BUILD_TRACKS_BOT = prove
 (`!b (L:beal_series) si X.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_jets_build_tracks b L si X
              (\g. beal_pc_b_probe_bot L si X)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_build_tracks] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_BOT THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_JETS_STRIP_CEIL_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`b:beal_budget`; `g:real->real`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_probe_sup; FUN_EQ_THM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_B_PROBE_COOL_BOT THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[beal_jets_curved] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BEAL_PC_READ_INTERP_REFL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_JETS_BUILD_READ_ATOM THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_BOT]]);;
let BEAL_JETS_BUILD_TRACKS_FINSET_SUP = prove
 (`!b (L:beal_series) si X (s:D->bool) F'.
        beal_pc_series L /\ beal_pc_groups X /\ FINITE s /\
        (!d g. d IN s /\ beal_jets_strip b g
               ==> beal_pc_b_probe L si X (F' d g)) /\
        (!d. d IN s ==> beal_jets_build_tracks b L si X (F' d))
        ==> beal_jets_build_tracks b L si X
              (\g. beal_pc_b_probe_fsup L si X s (\d. F' d g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c ==> d ==> e`] THEN
  STRIP_TAC THEN SPEC_TAC(`s:D->bool`,`s:D->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[BEAL_PC_B_PROBE_FSUP_EMPTY; BEAL_PC_B_PROBE_FSUP_INSERT] THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_TRACKS_BOT] THEN
  MAP_EVERY X_GEN_TAC [`d0:D`; `s:D->bool`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`b:beal_budget`; `L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
    `(F':D->(real->real)->beal_probe) d0`;
    `\g:real->real. beal_pc_b_probe_fsup (L:beal_series) si X (s:D->bool)
                      (\d. (F':D->(real->real)->beal_probe) d g)`]
   BEAL_JETS_BUILD_TRACKS_JOIN) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN ASM_SIMP_TAC[]);;

type_invention_error := false;;
