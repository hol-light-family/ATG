(* ========================================================================= *)
(* Readings of bounded probes on atomic alphabets; the consequences of the   *)
(* interpolation property beal_jets_curved (closure under pulls, convexity   *)
(* of the capacity along a chord, saturation from tiny rectangles to strips  *)
(* on a period); the first laws of a frame: the main probes F are stable,    *)
(* monotone, additive on disjoint strips, compatible with sup, cooling and   *)
(* Teichmuller multipliers; the capacity of the ghosts; the literal map.     *)
(*                                                                           *)
(*   beal_pc_b_probe_read L si X Z P g   the reading of the bounded probe P  *)
(*                               (on X) along g (from Z to X), a reading on  *)
(*                               the atoms \i. beal_cone_env_atom si (Z i)   *)
(*                               (BEAL_PC_B_PROBE_READ)                      *)
(* Theorems on readings: BEAL_PC_B_PROBE_ATOM_TYPED, _SEES_READ,             *)
(* _COST_READ_ID, _READ_PULL; on the interpolation property:                 *)
(* BEAL_JETS_CURVED_PULL, _CURVED_CAP_CONVEX, _CURVED_SATURATION; the        *)
(* capacity of a tap: BEAL_JETS_CAP_TAP_PRIME; on frames:                    *)
(* BEAL_JETS_FRAME_STABLE_F, _F_BOT, _F_SUP, _F_MONO, _CAP_SPLIT,            *)
(* _SATURATION, _CAP_GHOST, _F_COOL, _STAR_F, _LIT, _CAP_LIT_F, _CAP_LIT,    *)
(* _LIT_STAR.                                                                *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_frame.ml, _strip.ml, _coefficients.ml).    *)
(* - A bounded probe is P:beal_probe with beal_pc_b_probe L si X P; a strip  *)
(*   is its function g:real->real with beal_jets_strip b g; a family of      *)
(*   bounded probes indexed by strips is P:(real->real)->beal_probe with     *)
(*   !g. beal_jets_strip b g ==> beal_pc_b_probe L si X (P g).               *)
(* - The test alphabets are Z:I->idx->bool with                              *)
(*   !i. FINITE (Z i) /\ ~(Z i = {}); a family of maps from Z i to X i is    *)
(*   g:I->idx->idx typed on Z i at all i.                                    *)
(* - A frame is tt:beal_frame with beal_jets_frame L k p av P b tt. EVERY    *)
(*   statement about a frame has the same block of hypotheses:               *)
(*       beal_pc_series L /\ beal_jets_prism k p av P /\                     *)
(*       beal_jets_budget p b /\ beal_jets_frame L k p av P b tt             *)
(*   (the frame predicate does not contain the validity of its parameters;   *)
(*   the prism gives number_field k and prime p). The probes of a frame      *)
(*   live on \i. ring_additive_group (beal_jets_frame_x tt i); the star of   *)
(*   its coefficients is beal_jets_coeff_star L si (beal_jets_frame_x tt)    *)
(*   (beal_jets_frame_c tt).                                                 *)
(* - The residue ring of the budget is                                       *)
(*   beal_stap_mod_ring k (p EXP beal_jets_budget_n b), the class of a is    *)
(*   beal_stap_mod_map k (p EXP beal_jets_budget_n b) a, and the multiplier  *)
(*   by c is \i x. ring_mul (the ring) c x.                                  *)
(* - The literal map is beal_jets_frame_literal tt (BEAL_JETS_FRAME_LIT: it  *)
(*   is additive).                                                           *)
(* - The degree of k over the rationals is                                   *)
(*   extension_degree (subfield_generated k {},k) I; a slot is               *)
(*   s IN beal_jets_slot k.                                                  *)
(* - Variables: bounded probes on the frame are A, B (P is the prism).       *)
(* - BEAL_JETS_CURVED_SATURATION has the hypotheses prime p and              *)
(*   beal_jets_budget p b.                                                   *)
(* - BEAL_PC_B_PROBE_SEES_READ has the typing of the value z (the right      *)
(*   side does not give it).                                                 *)
(* - BEAL_PC_B_PROBE_COST_READ_ID is an equation of asymptotic values:       *)
(*   beal_asym_eq.                                                           *)
(* - BEAL_PC_B_PROBE_READ_PULL has beal_pc_groups X for the family on which  *)
(*   the pull lives.                                                         *)
(* - BEAL_PC_B_PROBE_ATOM_TYPED holds for every net and every value type.    *)
(* - BEAL_JETS_FRAME_TYPING: what the frame block of hypotheses gives (p     *)
(*   prime, k a number field, the rings finite, the two families of groups,  *)
(*   the coefficient map), with the tactic BEAL_JETS_FRAME_TYPING_TAC for    *)
(*   the proofs.                                                             *)
(* - beal_jets_frame_law th: the statement th at the frame of the goal (the  *)
(*   two assumptions of the frame block are its hypotheses), and             *)
(*   BEAL_JETS_FRAME_SIMP_TAC: the simplifier with such instances and the    *)
(*   typing lemmas of the frame calculus, for the proofs about frames.       *)
(* Inputs: Beal/beal_jet_bounds_strip.ml (the calculus of strips),           *)
(* Beal/beal_jet_bounds_coefficients.ml (stable probes, star); through them  *)
(* Beal/beal_jet_bounds_frame.ml, the bounded probes and the public          *)
(* constants and laws of the probe calculus.                                 *)
(* Auxiliary lemmas: BEAL_JB_CURVED_CHORD_ASYM (the asymptotic arithmetic    *)
(* of BEAL_JETS_CURVED_CAP_CONVEX), BEAL_JB_CURVED_SATURATION_ARITH (the     *)
(* real arithmetic of BEAL_JETS_CURVED_SATURATION), BEAL_JB_CURVED_MUL_HOM   *)
(* (a multiplier of a ring is an additive map), BEAL_JB_CURVED_HOM_COMPOSE   *)
(* (composition of additive maps in lambda form).                            *)
(* Arithmetic priority: real. The natural-number binders p, m are annotated  *)
(* or fixed by a constant.                                                   *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_strip.ml";;
needs "Beal/beal_jet_bounds_coefficients.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Readings of bounded probes on atomic alphabets.                           *)
(* ------------------------------------------------------------------------- *)

(* Reading a bounded probe on an atomic alphabet *)
let beal_pc_b_probe_read = new_definition
 `beal_pc_b_probe_read (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                       (Z:I->idx->bool) (P:beal_probe) (g:I->idx->idx) =
    beal_pc_probe_read L si X (\i. beal_cone_env_atom si (Z i)) P g`;;

(* The reading is a reading on the atoms \i. beal_cone_env_atom si (Z i) *)
let BEAL_PC_B_PROBE_READ = prove
 (`!(L:beal_series) si X Z P g.
        (!i. FINITE (Z i) /\ ~(Z i = {})) /\
        beal_pc_b_probe L si X P /\
        (!i z. z IN Z i ==> g i z IN group_carrier (X i))
        ==> beal_pc_read L (\i. beal_cone_env_atom si (Z i))
              (beal_pc_b_probe_read L si X Z P g)`,
  ASM_SMT_TAC[beal_pc_b_probe_read; BEAL_PC_PROBE_READ; BEAL_PC_ENVS_ATOM; BEAL_CONE_ENV_ATOM;
    BEAL_PC_B_PROBE_RAW]);;

let BEAL_PC_B_PROBE_ATOM_TYPED = prove
 (`!(u:(I)net) si (Z:I->idx->bool) (g:I->idx->B).
        eventually
         (\i. beal_cone_env_typed (beal_cone_env_atom si (Z i)) si (g i)) u`,
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_CONE_ENV_TYPED_ATOM]);;

(* The typing of the value z is a hypothesis *)
let BEAL_PC_B_PROBE_SEES_READ = prove
 (`!(L:beal_series) W si X Z P g z.
        beal_pc_series L /\ (!i. FINITE (Z i) /\ ~(Z i = {})) /\
        beal_pc_b_probe L si X P /\
        (!i c. c IN Z i ==> g i c IN group_carrier (X i)) /\
        beal_pc_val Z z
        ==> (beal_pc_world_sees W (beal_pc_b_probe_read L si X Z P g) z <=>
             beal_pc_world_assigns L W (\i. beal_cone_env_atom si (Z i)) z /\
             beal_pc_world_has W P (\i w. g i (z i w)))`,
  ASM_SIMP_TAC[beal_pc_b_probe_read; BEAL_PC_WORLD_SEES_READ; BEAL_PC_ENVS_ATOM; BEAL_CONE_ENV_ATOM;
    ETA_AX; BEAL_PC_B_PROBE_ATOM_TYPED; BEAL_PC_B_PROBE_RAW]);;

let BEAL_PC_B_PROBE_COST_READ_ID = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L
                 (\i. beal_cone_env_atom si (group_carrier (X i)))
                 (beal_pc_b_probe_read L si X (\i. group_carrier (X i)) P
                    (\i x. x)))
              (beal_pc_b_probe_scale (FST L) si
                 (beal_pc_b_probe_cap L si X P))`,
  ASM_SMT_TAC[beal_pc_b_probe_read; BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_GROUPS;
    BEAL_PC_PROBE_COST_READ_ID; BEAL_PC_B_PROBE_SCALE_DEFECT; BEAL_PC_B_PROBE_BOT;
    BEAL_PC_B_PROBE_DEFECT_BOT; beal_pc_b_probe_bot; BEAL_ASYM_EQ_TRANS; BEAL_ASYM_EQ_SYM]);;

(* P on Y, f from X to Y additive, g from Z to X *)
let BEAL_PC_B_PROBE_READ_PULL = prove
 (`!(L:beal_series) si X Y Z P f g.
        beal_pc_series L /\ (!i. FINITE (Z i) /\ ~(Z i = {})) /\
        beal_pc_groups X /\ beal_pc_b_probe L si Y P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i z. z IN Z i ==> g i z IN group_carrier (X i))
        ==> beal_pc_b_probe_read L si X Z
              (beal_pc_b_probe_pull L si X Y P f) g =
            beal_pc_b_probe_read L si Y Z P (\i z. f i (g i z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i z. z IN (Z:I->idx->bool) i
      ==> (f:I->idx->idx) i (g i z) IN group_carrier ((Y:I->(idx)group) i)`
    ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_MESON_TAC[BEAL_PC_B_PROBE_PULL]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `\i:I. beal_cone_env_atom si ((Z:I->idx->bool) i)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_READ THEN ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL];
    MATCH_MP_TAC BEAL_PC_B_PROBE_READ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_CONE_ENV_ATOM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`; `X:I->(idx)group`;
    `Z:I->idx->bool`; `beal_pc_b_probe_pull (L:beal_series) si X Y P f`;
    `g:I->idx->idx`; `x:beal_val`] BEAL_PC_B_PROBE_SEES_READ) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`; `Y:I->(idx)group`;
    `Z:I->idx->bool`; `P:beal_probe`;
    `\i z. (f:I->idx->idx) i ((g:I->idx->idx) i z)`;
    `x:beal_val`] BEAL_PC_B_PROBE_SEES_READ) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL; BEAL_PC_B_PROBE_HAS_PULL] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_ASSIGNS_ATOM; BEAL_PC_WORLD_HAS_TAP; beal_pc_val;
    BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP]);;

(* ------------------------------------------------------------------------- *)
(* The interpolation property.                                               *)
(* ------------------------------------------------------------------------- *)

(* P on X, e from Y to X additive *)
let BEAL_JETS_CURVED_PULL = prove
 (`!(b:beal_budget) (L:beal_series) si X Y (P:(real->real)->beal_probe) e.
        beal_pc_series L /\ beal_pc_groups Y /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si X (P g)) /\
        (!i. group_homomorphism (Y i,X i) (e i)) /\
        beal_jets_curved b L si X P
        ==> beal_jets_curved b L si Y
              (\g. beal_pc_b_probe_pull L si Y X (P g) e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_jets_curved] THEN
  MAP_EVERY X_GEN_TAC [`t:real`; `f:real->real`; `g:real->real`;
                       `h:real->real`] THEN
  ASM_SIMP_TAC[GSYM beal_pc_b_probe_read; BEAL_PC_B_PROBE_READ_PULL] THEN
  REWRITE_TAC[beal_pc_b_probe_read] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `f:real->real`; `g:real->real`;
     `h:real->real`] o GEN_REWRITE_RULE I [beal_jets_curved]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                              FORALL_IN_IMAGE]) THEN
  ASM_SMT_TAC[]);;

(* The asymptotic arithmetic of BEAL_JETS_CURVED_CAP_CONVEX (costs kh, kf,   *)
(* kg of three readings that are the scaled capacities ch, cf, cg)           *)
let BEAL_JB_CURVED_CHORD_ASYM = prove
 (`!(u:(I)net) m ch cf cg kh kf kg t.
        beal_asym_le u kh (\i. (&1 - t) * kf i + t * kg i) /\
        beal_asym_eq u kh (\i. m * ch) /\
        beal_asym_eq u kg (\i. m * cg) /\
        beal_asym_eq u kf (\i. m * cf)
        ==> beal_asym_le u (\i. m * ch) (\i. m * ((&1 - t) * cf + t * cg))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `&1 - t`; `kf:I->real`; `\i:I. m * cf`]
    BEAL_ASYM_EQ_LMUL) THEN
  MP_TAC(ISPECL [`u:(I)net`; `t:real`; `kg:I->real`; `\i:I. m * cg`]
    BEAL_ASYM_EQ_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_JETS_CURVED_CAP_CONVEX = prove
 (`!(b:beal_budget) (L:beal_series) si X (P:(real->real)->beal_probe)
    t f g h.
        beal_pc_series L /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si X (P g)) /\
        beal_jets_curved b L si X P /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        beal_jets_strip_chord t f g h
        ==> beal_pc_b_probe_cap L si X (P h) <=
            (&1 - t) * beal_pc_b_probe_cap L si X (P f) +
            t * beal_pc_b_probe_cap L si X (P g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_b_probe (L:beal_series) si X (P (f:real->real)) /\
                beal_pc_b_probe L si X (P (g:real->real)) /\
                beal_pc_b_probe L si X (P (h:real->real))`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_groups (X:I->(idx)group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PC_B_PROBE_GROUPS]; ALL_TAC] THEN
  SUBGOAL_THEN `lib_ultrafilter (FST (L:beal_series))` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:I. FINITE (group_carrier ((X:I->(idx)group) i)) /\
                      ~(group_carrier (X i) = {})` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_groups]) THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_NONEMPTY]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `f:real->real`; `g:real->real`;
     `h:real->real`] o GEN_REWRITE_RULE I [beal_jets_curved]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`\i:I. group_carrier ((X:I->(idx)group) i)`;
                             `\(i:I) (x:idx). x`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
     (ONCE_REWRITE_RULE
       [TAUT `a /\ b /\ c /\ d /\ e /\ f <=> (a /\ b /\ c /\ d /\ f) /\ e`]
       BEAL_PC_READ_INTERP_COST))) THEN
  REWRITE_TAC[GSYM beal_pc_b_probe_read] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[beal_jets_strip_chord; IN_REAL_INTERVAL; BEAL_PC_B_PROBE_READ];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`]
    BEAL_PC_B_PROBE_COST_READ_ID) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `(P:(real->real)->beal_probe) f` th) THEN
    MP_TAC(SPEC `(P:(real->real)->beal_probe) g` th) THEN
    MP_TAC(SPEC `(P:(real->real)->beal_probe) h` th)) THEN
  ASM_REWRITE_TAC[beal_pc_b_probe_scale] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`FST(L:beal_series)`; `si:beal_sector`]
    BEAL_PC_B_PROBE_SCALE_LE)] THEN
  REWRITE_TAC[beal_pc_b_probe_scale] THEN
  MATCH_MP_TAC BEAL_JB_CURVED_CHORD_ASYM THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_read_cost (L:beal_series)
       (\i. beal_cone_env_atom si (group_carrier (X i)))
       (beal_pc_b_probe_read L si X (\i. group_carrier (X i))
          (P (h:real->real)) (\i x. x))`;
    `beal_pc_read_cost (L:beal_series)
       (\i. beal_cone_env_atom si (group_carrier (X i)))
       (beal_pc_b_probe_read L si X (\i. group_carrier (X i))
          (P (f:real->real)) (\i x. x))`;
    `beal_pc_read_cost (L:beal_series)
       (\i. beal_cone_env_atom si (group_carrier (X i)))
       (beal_pc_b_probe_read L si X (\i. group_carrier (X i))
          (P (g:real->real)) (\i x. x))`] THEN
  ASM_REWRITE_TAC[]);;

(* The real arithmetic of BEAL_JETS_CURVED_SATURATION (one strict            *)
(* inequality, written as the cancellation of t > 0)                         *)
let BEAL_JB_CURVED_SATURATION_ARITH = prove
 (`!c t af ag ah cf cg ch.
        &0 < t /\ t <= &1 /\
        ch <= (&1 - t) * cf + t * cg /\
        ah = (&1 - t) * af + t * ag /\
        c * ah <= ch /\ cf <= c * af /\ cg <= c * ag
        ==> cg = c * ag`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t * (c * ag) <= t * cg` MP_TAC THENL
   [MP_TAC(ISPECL [`&1 - t`; `cf:real`; `c * af:real`] REAL_LE_LMUL) THEN
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* If capacity is bounded by a multiple of area and saturates on tiny        *)
(* rectangles covering a period, then it saturates on any profile supported  *)
(* in a period                                                               *)
let BEAL_JETS_CURVED_SATURATION = prove
 (`!(p:num) b (L:beal_series) si X (P:(real->real)->beal_probe) c E g.
        beal_pc_series L /\ prime p /\ beal_jets_budget p b /\
        (!g. beal_jets_strip b g ==> beal_pc_b_probe L si X (P g)) /\
        beal_jets_curved b L si X P /\ &0 < E /\
        (!g. beal_jets_strip b g
             ==> beal_pc_b_probe_cap L si X (P g) <=
                 c * beal_jets_strip_area g) /\
        (!g D t. beal_jets_strip b g /\ beal_jets_period p D /\
                 beal_jets_strip_flat g D t /\ beal_jets_strip_low g E
                 ==> c * beal_jets_strip_area g <=
                     beal_pc_b_probe_cap L si X (P g)) /\
        beal_jets_strip b g /\ beal_jets_strip_simple p g
        ==> beal_pc_b_probe_cap L si X (P g) = c * beal_jets_strip_area g`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `D:beal_band` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_jets_strip_simple]) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_STRIP_REFLECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real->real` (X_CHOOSE_THEN `h:real->real`
   (X_CHOOSE_THEN `t:real` (X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC BEAL_JB_CURVED_SATURATION_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`t:real`; `beal_jets_strip_area f`; `beal_jets_strip_area h`;
    `beal_pc_b_probe_cap (L:beal_series) si X (P (f:real->real))`;
    `beal_pc_b_probe_cap (L:beal_series) si X (P (h:real->real))`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [beal_jets_strip_chord]) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC BEAL_JETS_CURVED_CAP_CONVEX THEN
    EXISTS_TAC `b:beal_budget` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC BEAL_JETS_STRIP_CHORD_AREA THEN
    EXISTS_TAC `b:beal_budget` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`D:beal_band`; `u:real`] THEN
    ASM_REWRITE_TAC[] THEN NO_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The capacity of a tap on a residue ring of prime power modulus.           *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_CAP_TAP_PRIME = prove
 (`!(L:beal_series) si (k:K ring) p (m:num) t.
        beal_pc_series L /\ number_field k /\ prime p /\ &0 <= t
        ==> beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP m)))
              (beal_pc_b_probe_tap L si
                 (ring_additive_group (beal_stap_mod_ring k (p EXP m))) t) =
            &m * (&(extension_degree (subfield_generated k {},k) I) * (log(&p) * t))`,
  ASM_SMT_TAC[EXP_EQ_0; PRIME_IMP_NZ; BEAL_PC_B_PROBE_CAP_TAP; beal_pc_groups; RING_ADDITIVE_GROUP;
    ABELIAN_RING_ADDITIVE_GROUP; BEAL_STAP_MOD_RING_FINITE; BEAL_STAP_MOD_RING_CARD;
    BEAL_RESIDUE_MOD_O_CARD; REAL_OF_NUM_POW; LIB_RLOG_POW; LIB_RLOG_POS]);;

(* ------------------------------------------------------------------------- *)
(* Frames: the main probes.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The typing facts that every proof about a frame uses *)
let BEAL_JETS_FRAME_TYPING = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_prism k p av P /\ beal_jets_frame L k p av P b tt
        ==> prime p /\ number_field k /\ ~(p EXP beal_jets_budget_n b = 0) /\
            (!i. FINITE (ring_carrier (beal_jets_frame_x tt i))) /\
            beal_pc_groups (\i. ring_additive_group (beal_jets_frame_x tt i)) /\
            beal_pc_groups
              (\i:I. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b))) /\
            beal_jets_coeff (FST L) (beal_jets_prism_ring P)
              (beal_jets_frame_x tt) (beal_jets_frame_c tt)`,
  ASM_SMT_TAC[BEAL_JETS_PRISM_PABS; BEAL_JETS_PRISM_NUMBER_FIELD; BEAL_JETS_FRAME_GROUPS;
    BEAL_JETS_FRAME_C; beal_pabs; EXP_EQ_0; PRIME_IMP_NZ; beal_pc_groups;
    RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP; BEAL_STAP_MOD_RING_FINITE]);;

(* the tactic that adds these facts to the assumptions of a goal with the    *)
(* frame block of hypotheses                                                 *)
let BEAL_JETS_FRAME_TYPING_TAC : tactic =
  FIRST_ASSUM(fun pr -> FIRST_ASSUM(fun fr ->
    STRIP_ASSUME_TAC(MATCH_MP BEAL_JETS_FRAME_TYPING (CONJ pr fr))));;

(* a statement at the frame of the goal, as a conditional rewrite for the    *)
(* simplifier or for MATCH_MP_TAC: its hypotheses on the prism and the frame *)
(* (and on the coefficient map and the finiteness of the rings, which follow *)
(* from the frame) are matched to the two assumptions of the frame block and *)
(* go; these become hypotheses of the instance, which fixes the variables    *)
(* that stand only in them. The other variables stay quantified in order     *)
let beal_jets_frame_law : thm -> thm =
  let pr = ASSUME `beal_jets_prism (k:K ring) p av (P:beal_prism)`
  and fr = ASSUME
   `beal_jets_frame (L:beal_series) (k:K ring) p av (P:beal_prism) b
      (tt:beal_frame)` in
  let facts =
    [MATCH_MP BEAL_JETS_FRAME_FINITE fr; MATCH_MP BEAL_JETS_FRAME_C fr; fr; pr] in
  let fit f (th,vs) =
    try let i = tryfind (fun h -> term_match [] h (concl f))
                        (conjuncts(fst(dest_imp(concl th)))) in
        INSTANTIATE i th,map (instantiate i) vs
    with Failure _ -> th,vs in
  fun th ->
    let th1,vs = itlist fit facts (SPEC_ALL th,fst(strip_forall(concl th))) in
    let th2 = REWRITE_RULE (ETA_AX::facts) th1 in
    let fixed = freesl(hyp th2) in
    GENL (filter (fun v -> is_var v && not(mem v fixed)) vs) th2;;

(* ASM_SIMP_TAC with the given statements at the frame of the goal and with  *)
(* the typing lemmas of the frame calculus: xi, eta, coeta, Teichmueller     *)
(* elements, powers, products and images of numbers lie in the ring of the   *)
(* prism; the main probes, their pulls by a coefficient, kernels, suprema    *)
(* and the bottom probe are bounded probes. It fails unless the two          *)
(* assumptions of the frame block are there                                  *)
let BEAL_JETS_FRAME_SIMP_TAC : thm list -> tactic =
  let typing =
    map beal_jets_frame_law
     [BEAL_JETS_PRISM_XI; BEAL_JETS_PRISM_ETA; BEAL_JETS_PRISM_COETA;
      BEAL_JETS_PRISM_IS_TEICH; BEAL_JETS_FRAME_F; BEAL_JETS_FRAME_GROUPS;
      BEAL_JETS_COEFF_STAR; BEAL_JETS_COEFF_KER] @
    [RING_POW; RING_MUL; RING_OF_NUM; BEAL_PC_B_PROBE_SUP;
     BEAL_PC_B_PROBE_BOT] in
  let block = itlist (union o hyp) typing [] in
  fun ths (asl,w as g) ->
    if forall (fun h -> exists (fun (_,th) -> concl th = h) asl) block
    then ASM_SIMP_TAC(map beal_jets_frame_law ths @ typing) g
    else failwith "BEAL_JETS_FRAME_SIMP_TAC: no frame block";;

let BEAL_JETS_FRAME_STABLE_F = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_stable L si (beal_jets_frame_x tt) (beal_jets_frame_f tt si g)`,
  ASM_SMT_TAC[beal_pc_b_probe_stable; BEAL_JETS_FRAME_STABLE]);;

let BEAL_JETS_FRAME_F_BOT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt
        ==> beal_jets_frame_f tt si beal_jets_strip_bot =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  ASM_SMT_TAC[BEAL_JETS_STRIP_BOT; BEAL_PC_B_PROBE_CAP_EQ_ZERO; BEAL_JETS_FRAME_F;
    BEAL_JETS_FRAME_CAP_F; BEAL_JETS_STRIP_AREA_BOT]);;

let BEAL_JETS_FRAME_F_SUP = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si f g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b f /\ beal_jets_strip b g
        ==> beal_jets_frame_f tt si (beal_jets_strip_sup f g) =
            beal_pc_probe_sup (beal_jets_frame_f tt si f)
                              (beal_jets_frame_f tt si g)`,
  ASM_SMT_TAC[BEAL_JETS_FRAME_SUP_F; BEAL_JETS_STRIP_SUP_APPLY; BEAL_JETS_STRIP_SUP]);;

(* The main probes are monotone, written out *)
let BEAL_JETS_FRAME_F_MONO = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si f g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip_le f g
        ==> beal_pc_probe_le (beal_jets_frame_f tt si f)
                             (beal_jets_frame_f tt si g)`,
  ASM_SMT_TAC[BEAL_JETS_FRAME_SUP_F; beal_jets_strip_le; BEAL_PC_PROBE_LE_SUP_LEFT]);;

let BEAL_JETS_FRAME_CAP_SPLIT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si f g A B.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b f /\ beal_jets_strip b g /\
        beal_jets_strip_disjoint f g /\
        beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) B /\
        beal_pc_probe_le A (beal_jets_frame_f tt si f) /\
        beal_pc_probe_le B (beal_jets_frame_f tt si g)
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_pc_probe_sup A B) =
            beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A +
            beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i)) B`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `GX = \i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)` THEN
  SUBGOAL_THEN
   `beal_pc_b_probe (L:beal_series) si GX
      (beal_jets_frame_f (tt:beal_frame) si f) /\
    beal_pc_b_probe L si GX (beal_jets_frame_f tt si g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FRAME_F];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_b_probe_cap (L:beal_series) si GX
      (beal_pc_probe_inf GX (beal_jets_frame_f (tt:beal_frame) si f)
                            (beal_jets_frame_f tt si g)) = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_CAP_MODULAR; BEAL_JETS_FRAME_F_SUP; BEAL_JETS_STRIP_SUP;
     BEAL_JETS_FRAME_CAP_F; BEAL_JETS_STRIP_AREA_SUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `GX:I->(idx)group`;
    `A:beal_probe`; `B:beal_probe`] BEAL_PC_B_PROBE_CAP_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x = &0 ==> s + x = a + b ==> s = a + b`) THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= &0 ==> x = &0`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_CAP_NONNEG; BEAL_PC_B_PROBE_INF];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_CAP_MONO THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_INF THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_PC_B_PROBE_INF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_INF THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `si:beal_sector`] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_INF] THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THENL
   [EXISTS_TAC `A:beal_probe`; EXISTS_TAC `B:beal_probe`] THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_INF_LE_LEFT;
    MATCH_MP_TAC BEAL_PC_PROBE_INF_LE_RIGHT] THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `si:beal_sector`] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW]);;

(* A is a family of bounded probes indexed by strips *)
let BEAL_JETS_FRAME_SATURATION = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (A:(real->real)->beal_probe) c E g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        (!g. beal_jets_strip b g
             ==> beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) (A g)) /\
        beal_jets_curved b L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        (!g. beal_jets_strip b g
             ==> beal_pc_probe_le (A g) (beal_jets_frame_f tt si g)) /\
        (!f g. beal_jets_strip b f /\ beal_jets_strip b g
               ==> A (beal_jets_strip_sup f g) = beal_pc_probe_sup (A f) (A g)) /\
        &0 < E /\
        (!g. beal_jets_strip b g
             ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i)) (A g) <=
                 c * beal_jets_strip_area g) /\
        (!g D t. beal_jets_strip b g /\ beal_jets_period p D /\
                 beal_jets_strip_flat g D t /\ beal_jets_strip_low g E
                 ==> c * beal_jets_strip_area g <=
                     beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i)) (A g)) /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i)) (A g) =
            c * beal_jets_strip_area g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT
   `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h /\ i /\ j /\ k /\ l ==> m <=>
    a /\ b /\ c /\ d /\ e /\ f /\ g /\ h /\ i /\ j /\ k ==> l ==> m`] THEN
  STRIP_TAC THEN SPEC_TAC(`g:real->real`,`g:real->real`) THEN
  BEAL_JETS_FRAME_TYPING_TAC THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_INDUCTION_SIMPLE THEN EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:real->real` THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_JETS_CURVED_SATURATION THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `b:beal_budget`; `E:real`] THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_JETS_FRAME_CAP_SPLIT; BEAL_JETS_STRIP_AREA_SUP]]);;

let BEAL_JETS_FRAME_CAP_GHOST = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_ghost tt s si g) =
            beal_jets_strip_area g`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MP_TAC(ISPECL [`si:beal_sector`; `beal_jets_frame_ghost (tt:beal_frame) s si`; `&1`;
    `log(&p) / &p pow (FST(s:num#(K->complex)))`; `g:real->real`]
    (beal_jets_frame_law BEAL_JETS_FRAME_SATURATION)) THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN
  FIRST
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FRAME_GHOST) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FRAME_INTERP_GHOST) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FRAME_GHOST_LE) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FRAME_CAP_GHOST_LE) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FRAME_LE_CAP_GHOST) THEN
    ASM_SMT_TAC[];
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FRAME_SUP_GHOST) THEN
    ASM_REWRITE_TAC[BEAL_JETS_STRIP_SUP_APPLY] THEN
    MATCH_MP_TAC BEAL_JETS_STRIP_SUP THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[BEAL_JETS_LOG_PRIME_POS; REAL_POW_LT; REAL_OF_NUM_LT;
                 LT_NZ; PRIME_IMP_NZ]]);;

let BEAL_JETS_FRAME_F_COOL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si g t.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g /\ &0 <= t
        ==> beal_pc_b_probe_cool L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_f tt si g) t =
            beal_jets_frame_f tt si (beal_jets_strip_cool g t)`,
  ASM_SMT_TAC[BEAL_JETS_FRAME_COOL_F; BEAL_JETS_STRIP_COOL_APPLY; BEAL_JETS_STRIP_COOL]);;

let BEAL_JETS_FRAME_STAR_F = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si c s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_prism_is_teich P c /\
        ~(c = ring_0 (beal_jets_prism_ring P)) /\
        beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt) c
              (beal_jets_frame_f tt si g) =
            beal_jets_frame_f tt si
              (beal_jets_strip_tilt g (beal_jets_prism_w p av P s c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_coeff_star] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FRAME_TEICH) THEN
  EXISTS_TAC `s:num#(K->complex)` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_STRIP_TILT THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_STRIP_TILT_APPLY THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_JETS_PRISM_W_NONNEG THEN
    EXISTS_TAC `k:K ring` THEN ASM_SMT_TAC[BEAL_JETS_PRISM_IS_TEICH]]);;

(* ------------------------------------------------------------------------- *)
(* Frames: the literal map.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The literal map beal_jets_frame_literal tt is additive                    *)
let BEAL_JETS_FRAME_LIT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame).
        beal_jets_frame L k p av P b tt
        ==> !i. group_homomorphism
                 (ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)),
                  ring_additive_group (beal_jets_frame_x tt i))
                 (beal_jets_frame_literal tt i)`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; BEAL_JETS_FRAME_LITERAL]);;

let BEAL_JETS_FRAME_CAP_LIT_F = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g /\ beal_jets_strip_simple p g
        ==> beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (beal_pc_b_probe_pull L si
                 (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (beal_jets_frame_f tt si g) (beal_jets_frame_literal tt)) =
            beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_f tt si g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP BEAL_JETS_FRAME_CAP_F th]) THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC BEAL_JETS_CURVED_SATURATION THEN MAP_EVERY EXISTS_TAC [`p:num`; `b:beal_budget`;
    `log(&p)`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_LIT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_F) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_CURVED_PULL; BEAL_JETS_FRAME_INTERP_F];
    ASM_SIMP_TAC[BEAL_JETS_LOG_PRIME_POS];
    ASM_SMT_TAC[BEAL_JETS_FRAME_CAP_F; BEAL_PC_B_PROBE_CAP_PULL_LE];
    ASM_SMT_TAC[BEAL_JETS_FRAME_SATURATE; beal_jets_strip_flat; BEAL_JETS_CAP_TAP_PRIME;
      BEAL_JETS_STRIP_FLAT_AREA; BEAL_JETS_PERIOD_LEN]]);;

let BEAL_JETS_FRAME_CAP_LIT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si g A.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g /\ beal_jets_strip_simple p g /\
        beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        beal_pc_probe_le A (beal_jets_frame_f tt si g)
        ==> beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (beal_pc_b_probe_pull L si
                 (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 A (beal_jets_frame_literal tt)) =
            beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_CAP_PULL_SUB THEN
  EXISTS_TAC `beal_jets_frame_f (tt:beal_frame) si g` THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_F; BEAL_JETS_FRAME_LIT; BEAL_JETS_FRAME_CAP_LIT_F]);;

(* A multiplier of a ring is an additive map, and additive maps compose (in  *)
(* lambda form, as the pull laws write the composition)                      *)
let BEAL_JB_CURVED_MUL_HOM = prove
 (`!(r:A ring) a.
        a IN ring_carrier r
        ==> group_homomorphism (ring_additive_group r,ring_additive_group r)
                               (\x. ring_mul r a x)`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP; RING_MUL;
    RING_ADD_LDISTRIB]);;

let BEAL_JB_CURVED_HOM_COMPOSE = prove
 (`!(G1:A group) (G2:B group) (G3:C group) f g.
        group_homomorphism (G1,G2) f /\ group_homomorphism (G2,G3) g
        ==> group_homomorphism (G1,G3) (\x. g (f x))`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; o_DEF]);;

let BEAL_JETS_FRAME_LIT_STAR = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si a A.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        a IN ring_carrier (ring_of_integers k) /\
        beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A
        ==> beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 (beal_jets_prism_of P a) A)
              (beal_jets_frame_literal tt) =
            beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (beal_pc_b_probe_pull L si
                 (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 A (beal_jets_frame_literal tt))
              (\i x. ring_mul (beal_stap_mod_ring k (p EXP beal_jets_budget_n b))
                       (beal_stap_mod_map k (p EXP beal_jets_budget_n b) a) x)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  REWRITE_TAC[beal_jets_coeff_star] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_LIT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_LITERAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_OF) THEN
  SUBGOAL_THEN `beal_jets_prism_of (P:beal_prism) (a:K) IN
                ring_carrier (beal_jets_prism_ring P)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:I. group_homomorphism
           (ring_additive_group (beal_jets_frame_x (tt:beal_frame) i),
            ring_additive_group (beal_jets_frame_x tt i))
           (beal_jets_coeff_act (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_of (P:beal_prism) (a:K)) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jets_coeff_act; BEAL_JB_CURVED_MUL_HOM; BEAL_JETS_COEFF_REP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_stap_mod_map (k:K ring) (p EXP beal_jets_budget_n b) a IN
    ring_carrier (beal_stap_mod_ring k (p EXP beal_jets_budget_n b))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_STAP_MOD_MAP_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:I. group_homomorphism
           (ring_additive_group
              (beal_stap_mod_ring (k:K ring) (p EXP beal_jets_budget_n b)),
            ring_additive_group
              (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
           (\x. ring_mul (beal_stap_mod_ring k (p EXP beal_jets_budget_n b))
                  (beal_stap_mod_map k (p EXP beal_jets_budget_n b) a) x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_JB_CURVED_MUL_HOM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_PULL] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_CONGR THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_JB_CURVED_HOM_COMPOSE; ETA_AX];
    GEN_TAC THEN ASM_SIMP_TAC[BEAL_JB_CURVED_HOM_COMPOSE];
    ASM_SMT_TAC[BEAL_JETS_FRAME_COMPATIBLE; EVENTUALLY_MONO; beal_jets_coeff_act;
      RING_ADDITIVE_GROUP; RING_HOMOMORPHISM_MUL]]);;

type_invention_error := false;;
