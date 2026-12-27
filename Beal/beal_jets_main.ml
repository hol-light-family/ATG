(* ========================================================================= *)
(* The main profile probe of the frame (the sup over the coordinates of the  *)
(* base probe pulled along the coordinate projections of X = T tensor O_K)   *)
(* and the frame laws for it: it follows the strips, its values, its         *)
(* capacity, stability under multiplication, the gate, saturation on the     *)
(* literal ring and the action of the Teichmuller elements of a placed       *)
(* prism.                                                                    *)
(*                                                                           *)
(*   BEAL_JETS_BUILD_HAS_FOCUS_SUP   the values of the focus of a finite sup *)
(*                                   of pulls of a bounded probe             *)
(*   beal_jets_build_main_probe k v kappa Z b si g                           *)
(*                                   the main profile probe                  *)
(*                                   (BEAL_JETS_BUILD_MAIN_PROBE: a bounded  *)
(*                                   probe on X)                             *)
(*   BEAL_JETS_BUILD_TRACKS_MAIN     it follows the strips                   *)
(*   BEAL_JETS_BUILD_HAS_FOCUS_MAIN, BEAL_JETS_BUILD_HAS_MAIN                *)
(*                                   its values                              *)
(*   BEAL_JETS_BUILD_CAP_MAIN        its capacity                            *)
(*   BEAL_JETS_BUILD_HAS_MAIN_MUL, BEAL_JETS_BUILD_STABLE_MAIN               *)
(*                                   stability under multiplication          *)
(*   BEAL_JETS_BUILD_GATE_MAIN       the gate                                *)
(*   BEAL_JETS_BUILD_SATURATE_MAIN   saturation on the literal ring          *)
(*   BEAL_JETS_BUILD_TEICH_MAIN      the action of the Teichmuller elements  *)
(*                                   of a placed prism                       *)
(*                                                                           *)
(* Encoding (Beal/beal_jets_tap.ml, Beal/beal_jets_place.ml and the files    *)
(* below).                                                                   *)
(* - Z, kappa, b, p, the world W, the place datum (e,av), the prism P and    *)
(*   the coefficient map C as in Beal/beal_jets_base.ml and                  *)
(*   Beal/beal_jets_place.ml. The main probe and the base probe are          *)
(*   beal_jets_build_main_probe k v kappa Z b and beal_jets_build_base k v   *)
(*   kappa Z b; the laws of the base probe are those of the data of          *)
(*   BEAL_JETS_BUILD_DEEP at the precision beal_jets_budget_n b.             *)
(* - The sup over the coordinates is beal_pc_b_probe_fsup over the set of    *)
(*   the i:num with i < beal_jets_over_ix k; the coordinate projection i is  *)
(*   beal_jets_build_proj k v Z b i z; a quantifier over the coordinates is  *)
(*   over i < beal_jets_over_ix k.                                           *)
(* - The probes with values in X live on                                     *)
(*   \z. ring_additive_group (beal_jets_build_x k v Z b z); the product of   *)
(*   world values is pointwise ring_mul; the multiplication by a sequence zz *)
(*   of scalars is \z y. ring_mul X (zz z) y; the action of a coefficient c  *)
(*   is beal_jets_coeff_act (beal_jets_build_x k v Z b) C c. The statements  *)
(*   have the forms of the conjuncts of the frame predicate beal_jets_frame  *)
(*   (Beal/beal_jet_bounds_frame.ml), which Beal/beal_jets_lower.ml          *)
(*   assembles from them.                                                    *)
(* - BEAL_JETS_BUILD_SATURATE_MAIN: the tap at t on the constant alphabet is *)
(*   beal_pc_b_probe_tap of the additive group of beal_stap_mod_ring k       *)
(*   (p EXP n); the pull is along beal_jets_build_lit k v Z b.               *)
(* - The degree of the field is extension_degree (subfield_generated k {},k) *)
(*   I (= beal_jets_over_ix k).                                              *)
(* - BEAL_JETS_BUILD_HAS_FOCUS_SUP: the families of groups are X, Y; the     *)
(*   finite set is s:D->bool with FINITE s; the order of the sectors is      *)
(*   beal_cone_sector_le sj si.                                              *)
(* - Typing is explicit (the sequences of scalars in the carriers, the       *)
(*   strips, the slot, C a coefficient map).                                 *)
(* Lemmas: BEAL_JETS_MAIN_GROUPS, _PULL_PROJ, _BASE_TRACKS, _BASE_HAS_MUL,   *)
(* _BASE_GATE (the laws BEAL_JETS_BUILD_PROJECT_... of                       *)
(* Beal/beal_jets_project.ml at the base probe); _PI_FLOOR, _PI_LEN,         *)
(* _PI_CAP_PULL (the power of a bounded probe: beal_pc_probe_pi of a         *)
(* constant family over a finite set of codes), _IXFUN_HOM; _PROJ_SURJ,      *)
(* _PROJ_MUL_LEFT, _PROJ_L_MUL, _PROJ_LIT, _MOD_O_COORDS (the coordinate     *)
(* calculus of Beal/beal_jets_over.ml and of beal_residue_mod_o,             *)
(* transported to the codes); _PROJ_IN (typing of the coordinates and of the *)
(* basis), _HAS_SUM_MUL (a probe on the additive groups of rings holds of a  *)
(* finite sum of products). In the proof of BEAL_JETS_BUILD_CAP_MAIN         *)
(* beal_pc_probe_pi is over the index set ixnums (beal_jets_over_ix k), and  *)
(* the map onto the power is \c. ixfun .. (\j. beal_jets_build_proj .. (the  *)
(* i with j = Ixn i) c).                                                     *)
(* Inputs: Beal/beal_jets_tap.ml, Beal/beal_jets_place.ml.                   *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_tap.ml";;
needs "Beal/beal_jets_place.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_JETS_BUILD_HAS_FOCUS_SUP = prove
 (`!(L:beal_series) si sj X Y (s:D->bool) P f W x.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L sj Y P /\
        beal_cone_sector_le sj si /\
        FINITE s /\
        (!d i. d IN s ==> group_homomorphism (X i,Y i) (f d i))
        ==> (beal_pc_world_has W
               (beal_pc_probe_focus L sj X
                  (beal_pc_b_probe_fsup L sj X s
                     (\d. beal_pc_b_probe_pull L sj X Y P (f d)))
                  si (vec 0)) x <=>
             beal_pc_world_has W (beal_pc_probe_tap L si X (vec 0)) x /\
             (!d. d IN s
                  ==> beal_pc_world_has W
                        (beal_pc_probe_focus L sj Y P si (vec 0))
                        (\i w. f d i (x i w))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                    a /\ b /\ c /\ d ==> e ==> f ==> g`] THEN
  STRIP_TAC THEN SPEC_TAC(`s:D->bool`,`s:D->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_FSUP_EMPTY; beal_pc_b_probe_bot;
     BEAL_PC_PROBE_FOCUS_TAP];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`d:D`; `s:D->bool`] THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN REMOVE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  REWRITE_TAC[BEAL_PC_B_PROBE_FSUP_INSERT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_PROBE_FOCUS_SUP o
    rand o rator o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_FSUP; BEAL_PC_B_PROBE_PULL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_SUP; beal_pc_b_probe_pull;
    GSYM BEAL_PC_PROBE_PULL_FOCUS; BEAL_PC_WORLD_HAS_PULL; BEAL_PC_PROBE_FOCUS] THEN
  MESON_TAC[]);;

(* The main profile probe of the frame *)
let beal_jets_build_main_probe = new_definition
 `beal_jets_build_main_probe (k:K ring) (v:K->bool) (kappa:real)
                             (Z:beal_sm) (b:beal_budget) (si:beal_sector)
                             (g:real->real) =
    beal_pc_b_probe_fsup (beal_sm_series Z) si
      (\z. ring_additive_group (beal_jets_build_x k v Z b z))
      {i:num | i < beal_jets_over_ix k}
      (\i. beal_pc_b_probe_pull (beal_sm_series Z) si
             (\z. ring_additive_group (beal_jets_build_x k v Z b z))
             (\z. ring_additive_group
                    (beal_jets_build_t k v Z (beal_jets_budget_n b) z))
             (beal_jets_build_base k v kappa Z b si g)
             (\z. beal_jets_build_proj k v Z b i z))`;;

(* Lemmas: the families of groups of the frame, the pull of the base probe   *)
(* along a coordinate projection                                             *)
let BEAL_JETS_MAIN_GROUPS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_series (beal_sm_series Z) /\
            beal_pc_groups
             (\z. ring_additive_group (beal_jets_build_x k v Z b z)) /\
            beal_pc_groups
             (\z. ring_additive_group
                    (beal_jets_build_t k v Z (beal_jets_budget_n b) z)) /\
            beal_pc_groups
             (\z. ring_additive_group (beal_jets_build_q k v Z b z))`,
  ASM_SIMP_TAC[BEAL_SM_SERIES; BEAL_JETS_BASE_RING_GROUPS; BEAL_JETS_BUILD_X;
    BEAL_JETS_BUILD_T; BEAL_JETS_BUILD_Q]);;
let BEAL_JETS_MAIN_PULL_PROJ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si g (i:num).
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b g /\ i < beal_jets_over_ix k
        ==> beal_pc_b_probe (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (beal_pc_b_probe_pull (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_jets_build_x k v Z b z))
                 (\z. ring_additive_group
                        (beal_jets_build_t k v Z (beal_jets_budget_n b) z))
                 (beal_jets_build_base k v kappa Z b si g)
                 (\z. beal_jets_build_proj k v Z b i z))`,
  ASM_SMT_TAC[BEAL_JETS_MAIN_GROUPS; BEAL_PC_B_PROBE_PULL; BEAL_JETS_BUILD_BASE;
    BEAL_JETS_BUILD_PROJ]);;
(* the main probe is a bounded probe on beal_jets_build_x k v Z b *)
let BEAL_JETS_BUILD_MAIN_PROBE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (beal_jets_build_main_probe k v kappa Z b si g)`,
  ASM_SIMP_TAC[beal_jets_build_main_probe; BEAL_JETS_MAIN_GROUPS;
    BEAL_PC_B_PROBE_FSUP; FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_JETS_MAIN_PULL_PROJ]);;

(* the base probe follows the strips *)
let BEAL_JETS_MAIN_BASE_TRACKS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b
        ==> beal_jets_build_tracks b (beal_sm_series Z) si
              (\z. ring_additive_group
                     (beal_jets_build_t k v Z (beal_jets_budget_n b) z))
              (beal_jets_build_base k v kappa Z b si)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[beal_jets_build_base] THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_PROJECT_TRACKS THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_T; BEAL_JETS_BUILD_DEEP]);;

let BEAL_JETS_BUILD_TRACKS_MAIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b
        ==> beal_jets_build_tracks b (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (beal_jets_build_main_probe k v kappa Z b si)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[beal_jets_build_main_probe] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_TRACKS_FINSET_SUP THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_MAIN_PULL_PROJ];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_TRACKS_PULL; BEAL_JETS_BUILD_BASE;
    BEAL_JETS_BUILD_PROJ; BEAL_JETS_MAIN_BASE_TRACKS]);;

let BEAL_JETS_BUILD_HAS_FOCUS_MAIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si sj g W x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b g /\
        beal_cone_sector_le sj si
        ==> (beal_pc_world_has W
               (beal_pc_probe_focus (beal_sm_series Z) sj
                  (\z. ring_additive_group (beal_jets_build_x k v Z b z))
                  (beal_jets_build_main_probe k v kappa Z b sj g)
                  si (vec 0)) x <=>
             beal_pc_world_has W
               (beal_pc_probe_tap (beal_sm_series Z) si
                  (\z. ring_additive_group (beal_jets_build_x k v Z b z))
                  (vec 0)) x /\
             (!i:num. i < beal_jets_over_ix k
                      ==> beal_pc_world_has W
                            (beal_pc_probe_focus (beal_sm_series Z) sj
                               (\z. ring_additive_group
                                      (beal_jets_build_t k v Z
                                         (beal_jets_budget_n b) z))
                               (beal_jets_build_base k v kappa Z b sj g)
                               si (vec 0))
                            (\z w. beal_jets_build_proj k v Z b i z
                                     (x z w))))`,
  ASM_SIMP_TAC[beal_jets_build_main_probe; BEAL_JETS_MAIN_GROUPS;
    BEAL_JETS_BUILD_HAS_FOCUS_SUP; FINITE_NUMSEG_LT; IN_ELIM_THM;
    BEAL_JETS_BUILD_BASE; BEAL_JETS_BUILD_PROJ]);;

let BEAL_JETS_BUILD_HAS_MAIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si g W x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b g
        ==> (beal_pc_world_has W
               (beal_jets_build_main_probe k v kappa Z b si g) x <=>
             beal_pc_world_has W
               (beal_pc_probe_tap (beal_sm_series Z) si
                  (\z. ring_additive_group (beal_jets_build_x k v Z b z))
                  (vec 0)) x /\
             (!i:num. i < beal_jets_over_ix k
                      ==> beal_pc_world_has W
                            (beal_jets_build_base k v kappa Z b si g)
                            (\z w. beal_jets_build_proj k v Z b i z
                                     (x z w))))`,
  ASM_SMT_TAC[BEAL_SM_SERIES; BEAL_JETS_BUILD_HAS_FOCUS_MAIN;
    BEAL_CONE_SECTOR_LE_REFL; BEAL_PC_PROBE_FOCUS_SELF; BEAL_PC_B_PROBE_RAW;
    BEAL_JETS_BUILD_MAIN_PROBE; BEAL_JETS_BUILD_BASE]);;

(* Lemmas for BEAL_JETS_BUILD_CAP_MAIN: the power of a bounded probe         *)
(* (beal_pc_probe_pi of a constant family over a finite index set of         *)
(* codes): its floor, its length, the capacity of a pull along a surjection  *)
(* onto the power; a tuple of additive maps as an additive map into the      *)
(* product on codes; the coordinate maps of X are jointly onto               *)
let BEAL_JETS_MAIN_PI_FLOOR = prove
 (`!(L:beal_series) si J Y0 Bp.
        beal_pc_series L /\ FINITE J /\ beal_pc_b_probe L si Y0 Bp
        ==> beal_pc_probe_le
              (beal_pc_probe_tap L si
                 (\i. beal_ix_pi_group J (\j:idx. Y0 i)) (vec 0))
              (beal_pc_probe_pi L si J (\j. Y0) (\j. Bp))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`L:beal_series`; `si:beal_sector`; `J:idx->bool`;
    `\j:idx. (Y0:I->(idx)group)`; `\j:idx. (Bp:beal_probe)`]
   BEAL_PC_PROBE_PI)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN ASSUME_TAC(MATCH_MP BEAL_PC_PROBE_GROUPS th)) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. beal_ix_pi_group J (\j:idx. (Y0:I->(idx)group) i)`;
    `beal_pc_probe_pi (L:beal_series) si J (\j. Y0) (\j. Bp)`;
    `W:(A,I)beal_pc_world`; `x:beal_val`] BEAL_PC_PROBE_NORMAL)) THEN
  ASM_REWRITE_TAC[GSYM beal_pc_world_has] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_TAP_HAS_TAP] THEN
  SUBGOAL_THEN
    `beal_pc_val (\i:I. ixpi J (\j:idx. group_carrier ((Y0:I->(idx)group) i)))
                 (x:beal_val)` ASSUME_TAC THENL
    [UNDISCH_TAC
      `beal_pc_val
        (\i:I. group_carrier (beal_ix_pi_group J (\j:idx. (Y0:I->(idx)group) i)))
        (x:beal_val)` THEN
     ASM_SIMP_TAC[BEAL_IX_PI_GROUP_COMPONENTS];
     ALL_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL
    [`L:beal_series`; `W:(A,I)beal_pc_world`; `(vec 0):real^2`;
     `J:idx->bool`; `\(j:idx) (i:I). group_carrier ((Y0:I->(idx)group) i)`;
     `x:beal_val`] BEAL_PC_WORLD_AT_IXPI)) THEN
   ASM_SMT_TAC[BEAL_PC_WORLD_HAS_PI; BEAL_PC_B_PROBE_FLOOR; BEAL_PC_PROBE_LE_IFF;
     BEAL_JETS_BASE_HAS_TAP]);;

let BEAL_JETS_MAIN_PI_LEN = prove
 (`!(L:beal_series) si J Y0 Bp.
        beal_pc_series L /\ FINITE J /\ beal_pc_b_probe L si Y0 Bp
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si
                 (\i. beal_ix_pi_group J (\j:idx. Y0 i))
                 (beal_pc_probe_pi L si J (\j. Y0) (\j. Bp)))
              (beal_pc_b_probe_scale (FST L) si
                 (&(CARD J) * beal_pc_b_probe_cap L si Y0 Bp))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`L:beal_series`; `si:beal_sector`; `J:idx->bool`;
    `\j:idx. (Y0:I->(idx)group)`; `\j:idx. (Bp:beal_probe)`]
   BEAL_PC_PROBE_LEN_PI)) THEN
  ASM_SIMP_TAC[SUM_CONST] THEN
  MATCH_MP_TAC(MESON[BEAL_ASYM_EQ_TRANS]
   `beal_asym_eq (u:I net) b c ==> beal_asym_eq u a b ==> beal_asym_eq u a c`) THEN
  SUBGOAL_THEN
   `beal_pc_b_probe_scale (FST(L:beal_series)) si
      (&(CARD(J:idx->bool)) * beal_pc_b_probe_cap L si Y0 Bp) =
    \i. &(CARD J) *
        beal_pc_b_probe_scale (FST L) si (beal_pc_b_probe_cap L si Y0 Bp) i`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pc_b_probe_scale; FUN_EQ_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_ASYM_EQ_LMUL; BEAL_ASYM_EQ_SYM; BEAL_PC_B_PROBE_SCALE_CAP]);;

let BEAL_JETS_MAIN_PI_CAP_PULL = prove
 (`!(L:beal_series) si X J Y0 Bp f.
        beal_pc_series L /\ beal_pc_groups X /\ FINITE J /\
        beal_pc_b_probe L si Y0 Bp /\
        (!i. group_homomorphism
               (X i,beal_ix_pi_group J (\j:idx. Y0 i)) (f i)) /\
        (!i y. y IN ixpi J (\j. group_carrier (Y0 i))
               ==> ?x. x IN group_carrier (X i) /\ f i x = y) /\
        beal_pc_b_probe L si X
          (beal_pc_probe_pull L si X
             (\i. beal_ix_pi_group J (\j. Y0 i))
             (beal_pc_probe_pi L si J (\j. Y0) (\j. Bp)) (vec 0) f)
        ==> beal_pc_b_probe_cap L si X
              (beal_pc_probe_pull L si X
                 (\i. beal_ix_pi_group J (\j. Y0 i))
                 (beal_pc_probe_pi L si J (\j. Y0) (\j. Bp)) (vec 0) f) =
            &(CARD J) * beal_pc_b_probe_cap L si Y0 Bp`,
  INTRO_TAC "!L si X J Y0 Bp f; ser grp fin bp hom surj bpull" THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_SCALE_INJ THEN
  MAP_EVERY EXISTS_TAC [`FST(L:beal_series)`; `si:beal_sector`] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `beal_pc_series (L:beal_series)` THEN
    SIMP_TAC[beal_pc_series];
    ALL_TAC] THEN
  USE_THEN "bp" (ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`L:beal_series`; `si:beal_sector`; `J:idx->bool`;
    `\j:idx. (Y0:I->(idx)group)`; `\j:idx. (Bp:beal_probe)`]
   BEAL_PC_PROBE_PI)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_PROBE_GROUPS) THEN
  USE_THEN "ser" (fun s -> USE_THEN "bpull" (fun b ->
    MP_TAC(MATCH_MP BEAL_PC_B_PROBE_SCALE_CAP (CONJ s b)))) THEN
  MATCH_MP_TAC(MESON[BEAL_ASYM_EQ_TRANS; BEAL_ASYM_EQ_SYM]
   `beal_asym_eq (u:I net) b c ==> beal_asym_eq u a b ==> beal_asym_eq u a c`) THEN
  W(MP_TAC o PART_MATCH (rand o rand) BEAL_PC_PROBE_CAP_ZERO o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[BEAL_ASYM_EQ_TRANS; BEAL_ASYM_EQ_SYM]
   `beal_asym_eq (u:I net) b c ==> beal_asym_eq u b a ==> beal_asym_eq u a c`) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_MAIN_PI_FLOOR; ALWAYS_EVENTUALLY;
      BEAL_IX_PI_GROUP_COMPONENTS];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_ASYM_EQ_TRANS; BEAL_PC_PROBE_CAP_ZERO;
    BEAL_JETS_MAIN_PI_LEN]);;

let BEAL_JETS_MAIN_IXFUN_HOM = prove
 (`!(G:(idx)group) J H h.
        FINITE J /\
        (!j. j IN J ==> group_homomorphism (G,H j) (h j))
        ==> group_homomorphism (G,beal_ix_pi_group J H)
                               (\c. ixfun J (\j:idx. h j c))`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; BEAL_IX_PI_GROUP_COMPONENTS; SUBSET;
    FORALL_IN_IMAGE; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_EQ;
    TR_BASIC_IXAPP_IXFUN]);;

let BEAL_JETS_MAIN_PROJ_SURJ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z c.
        beal_sm_scaled_model k v kappa Z /\
        (!i. i < beal_jets_over_ix k
             ==> c i IN ring_carrier
                          (beal_jets_build_t k v Z (beal_jets_budget_n b) z))
        ==> ?x. x IN ring_carrier (beal_jets_build_x k v Z b z) /\
                !i. i < beal_jets_over_ix k
                    ==> beal_jets_build_proj k v Z b i z x = c i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  REWRITE_TAC[beal_jets_build_proj; beal_jets_build_x] THEN
  ABBREV_TAC
   `a = beal_jets_build_t (k:K ring) v (Z:beal_sm) (beal_jets_budget_n b) z` THEN
  SUBGOAL_THEN `FINITE (ring_carrier (beal_jets_over (k:K ring) (a:(idx)ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_OVER_FINITE; BEAL_JETS_BUILD_T];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = ring_sum (beal_jets_over (k:K ring) (a:(idx)ring))
          {i | i < beal_jets_over_ix k}
          (\i. ring_mul (beal_jets_over k a)
                 (beal_jets_over_l k a (c i))
                 (beal_jets_over_r k a (beal_jets_over_basis k i)))` THEN
  ASM_SMT_TAC[RING_SUM; BEAL_JETS_IX_CODE_IN; BEAL_JETS_IX_DEC_CODE;
    BEAL_JETS_OVER_PROJ_LEMMA]);;

let BEAL_JETS_BUILD_CAP_MAIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_cap (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (beal_jets_build_main_probe k v kappa Z b si g) =
            &(beal_jets_budget_n b) *
            (&(extension_degree (subfield_generated k {},k) I) *
             beal_jets_strip_area g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  REWRITE_TAC[GSYM beal_jets_over_ix] THEN
  ABBREV_TAC `d = beal_jets_over_ix (k:K ring)` THEN
  ABBREV_TAC `n = beal_jets_budget_n b` THEN
  ABBREV_TAC
   `eq = \z c. ixfun (ixnums d)
                 (\j. beal_jets_build_proj (k:K ring) v (Z:beal_sm) b
                        (@i. j = Ixn i) z c)` THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_MAIN_PROBE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!z. group_homomorphism
          (ring_additive_group (beal_jets_build_x (k:K ring) v (Z:beal_sm) b z),
           beal_ix_pi_group (ixnums d)
             (\j. ring_additive_group (beal_jets_build_t k v Z n z)))
          ((eq:beal_sm_iota->idx->idx) z)) /\
    (!z c. c IN ring_carrier (beal_jets_build_x k v Z b z)
           ==> (eq:beal_sm_iota->idx->idx) z c IN
               ixpi (ixnums d)
                 (\j. ring_carrier (beal_jets_build_t k v Z n z)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[] `(!z:beal_sm_iota. P z) /\ (!z. P z ==> Q z)
                          ==> (!z. P z) /\ (!z. Q z)`) THEN
    CONJ_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "eq" THEN
      MATCH_MP_TAC BEAL_JETS_MAIN_IXFUN_HOM THEN
      REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; ixnums; FORALL_IN_IMAGE;
                  IN_ELIM_THM; TR_BASIC_IDX_INJ;
                  MESON[] `(@n:num. a = n) = a`] THEN
      ASM_SMT_TAC[BEAL_JETS_BUILD_PROJ; ETA_AX];
      SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
               BEAL_IX_PI_GROUP_COMPONENTS; TR_BASIC_FINITE_IXNUMS;
               RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z y. y IN ixpi (ixnums d)
                (\j. ring_carrier (beal_jets_build_t (k:K ring) v (Z:beal_sm) n z))
          ==> ?x. x IN ring_carrier (beal_jets_build_x k v Z b z) /\
                  (eq:beal_sm_iota->idx->idx) z x = y`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[TR_BASIC_FORALL_IN_IXPI] THEN
    X_GEN_TAC `g0:idx->idx` THEN
    REWRITE_TAC[ixnums; FORALL_IN_IMAGE; IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
      `z:beal_sm_iota`; `\i:num. (g0:idx->idx) (Ixn i)`]
     BEAL_JETS_MAIN_PROJ_SURJ) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `x:idx` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "eq" THEN SIMP_TAC[GSYM ixnums; TR_BASIC_IXFUN_EQ;
      TR_BASIC_FINITE_IXNUMS] THEN
    REWRITE_TAC[ixnums; FORALL_IN_IMAGE; IN_ELIM_THM; TR_BASIC_IDX_INJ;
                MESON[] `(@n:num. a = n) = a`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`; `ixnums d`;
    `\j:idx. \z. ring_additive_group
                   (beal_jets_build_t (k:K ring) v (Z:beal_sm) n z)`;
    `\j:idx. beal_jets_build_base (k:K ring) v kappa (Z:beal_sm) b si g`]
   BEAL_PC_PROBE_PI)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; BEAL_PC_B_PROBE_RAW];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_build_main_probe (k:K ring) v kappa (Z:beal_sm) b si g =
    beal_pc_probe_pull (beal_sm_series Z) si
      (\z. ring_additive_group (beal_jets_build_x k v Z b z))
      (\z. beal_ix_pi_group (ixnums d)
             (\j. ring_additive_group (beal_jets_build_t k v Z n z)))
      (beal_pc_probe_pi (beal_sm_series Z) si (ixnums d)
         (\j z. ring_additive_group (beal_jets_build_t k v Z n z))
         (\j. beal_jets_build_base k v kappa Z b si g))
      (vec 0) eq`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN
    REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
    MATCH_MP_TAC(MESON[]
     `(!(W:E) (x:F). P W x <=> Q W x)
      ==> (!(W:E) (x:F). Q W x ==> P W x) /\
          (!(W:E) (x:F). P W x ==> Q W x)`) THEN
    ASM_SIMP_TAC[BEAL_JETS_BUILD_HAS_MAIN; BEAL_PC_WORLD_HAS_PULL;
      BEAL_JETS_TAP_HAS_TAP; beal_pc_val; RING_ADDITIVE_GROUP] THEN
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PI; TR_BASIC_FINITE_IXNUMS;
      BEAL_PC_B_PROBE_RAW; beal_pc_val; RING_ADDITIVE_GROUP] THEN
    EXPAND_TAC "eq" THEN
    SIMP_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_FINITE_IXNUMS; ixnums; FORALL_IN_IMAGE;
      IN_ELIM_THM; TR_BASIC_IDX_INJ; MESON[] `(@n:num. a = n) = a`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `n:num`] BEAL_JETS_BUILD_DEEP) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_MAIN_PI_CAP_PULL; TR_BASIC_FINITE_IXNUMS;
    RING_ADDITIVE_GROUP; TR_BASIC_CARD_IXNUMS; beal_jets_build_base;
    BEAL_JETS_BUILD_PROJECT_CAP; BEAL_JETS_BUILD_T; BEAL_PROF_SHAPE_WITT] THEN
  REAL_ARITH_TAC);;

(* BEAL_JETS_OVER_PROJ_MUL_LEFT at the frame ring, on codes *)
let BEAL_JETS_MAIN_PROJ_MUL_LEFT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z (i:num) x y.
        beal_sm_scaled_model k v kappa Z /\ i < beal_jets_over_ix k /\
        x IN ring_carrier (beal_jets_build_x k v Z b z) /\
        y IN ring_carrier (beal_jets_build_x k v Z b z)
        ==> beal_jets_build_proj k v Z b i z
              (ring_mul (beal_jets_build_x k v Z b z) x y) =
            ring_sum (beal_jets_build_t k v Z (beal_jets_budget_n b) z)
              {j | j < beal_jets_over_ix k}
              (\j. ring_mul (beal_jets_build_t k v Z (beal_jets_budget_n b) z)
                     (beal_jets_build_proj k v Z b j z y)
                     (beal_jets_build_proj k v Z b i z
                        (ring_mul (beal_jets_build_x k v Z b z) x
                           (beal_jets_build_r k v Z b z
                              (beal_jets_over_basis k j)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_jets_build_x]) THEN
  REWRITE_TAC[beal_jets_build_proj; beal_jets_build_x; beal_jets_build_r] THEN
  ABBREV_TAC
   `a = beal_jets_build_t (k:K ring) v (Z:beal_sm) (beal_jets_budget_n b) z` THEN
  SUBGOAL_THEN `FINITE (ring_carrier (beal_jets_over (k:K ring) (a:(idx)ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_OVER_FINITE; BEAL_JETS_BUILD_T];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_JETS_IX_DEC_HOM; RING_HOMOMORPHISM_MUL;
    BEAL_JETS_OVER_R_IN_CARRIER; BEAL_JETS_OVER_BASIS; free_basis; BEAL_JETS_IX_DEC;
    BEAL_JETS_OVER_PROJ_MUL_LEFT; RING_SUM_EQ; BEAL_JETS_IX_CODE_IN;
    BEAL_JETS_IX_DEC_CODE]);;

(* BEAL_JETS_BUILD_PROJECT_HAS_MUL at the base probe *)
let BEAL_JETS_MAIN_BASE_HAS_MUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si g W zz x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b g /\
        (!z. zz z IN ring_carrier
                       (beal_jets_build_t k v Z (beal_jets_budget_n b) z)) /\
        beal_pc_world_has W (beal_jets_build_base k v kappa Z b si g) x
        ==> beal_pc_world_has W (beal_jets_build_base k v kappa Z b si g)
              (\z w. ring_mul
                       (beal_jets_build_t k v Z (beal_jets_budget_n b) z)
                       (zz z) (x z w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_base] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_PROJECT_HAS_MUL THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`] THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_T; BEAL_JETS_BUILD_DEEP]);;

(* Typing of the coordinate projections and of the basis in the frame ring *)
let BEAL_JETS_MAIN_PROJ_IN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b.
        beal_sm_scaled_model k v kappa Z
        ==> (!i z c. i < beal_jets_over_ix k /\
                     c IN ring_carrier (beal_jets_build_x k v Z b z)
                     ==> beal_jets_build_proj k v Z b i z c IN
                         ring_carrier
                           (beal_jets_build_t k v Z (beal_jets_budget_n b) z)) /\
            (!j z. j < beal_jets_over_ix k
                   ==> beal_jets_build_r k v Z b z (beal_jets_over_basis k j) IN
                       ring_carrier (beal_jets_build_x k v Z b z))`,
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_BUILD_PROJ; GROUP_HOMOMORPHISM_IN_CARRIER;
                  RING_ADDITIVE_GROUP];
    ASM_SMT_TAC[BEAL_JETS_OVER_BASIS; BEAL_SM_NUMBER_FIELD; free_basis;
      BEAL_JETS_BUILD_PL_IN]]);;

(* A probe on the additive groups of rings holds of a finite sum of products *)
(* if it holds of each product with the factors exchanged                    *)
let BEAL_JETS_MAIN_HAS_SUM_MUL = prove
 (`!(L:beal_series) W si Y P (d:D->bool) u v.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_probe L si (\z. ring_additive_group (Y z)) P /\ FINITE d /\
        (!j z w. j IN d
                 ==> u j z w IN ring_carrier (Y z) /\
                     v j z w IN ring_carrier (Y z)) /\
        (!j. j IN d
             ==> beal_pc_world_has W P
                   (\z w. ring_mul (Y z) (v j z w) (u j z w)))
        ==> beal_pc_world_has W P
              (\z w. ring_sum (Y z) d
                       (\j. ring_mul (Y z) (u j z w) (v j z w)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`L:beal_series`; `W:(A,I)beal_pc_world`; `si:beal_sector`;
    `\z:I. ring_additive_group (Y z:(idx)ring)`; `P:beal_probe`; `d:D->bool`;
    `\(j:D) (z:I) (w:(A,I)beal_pc_samples).
        ring_mul (Y z) (v j z w) (u j z w):idx`]
   BEAL_PC_WORLD_HAS_SUM)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_pc_val_sum; FUN_EQ_THM] THEN
  ASM_SMT_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RING_SUM_EQ; RING_MUL_SYM]);;

let BEAL_JETS_BUILD_HAS_MAIN_MUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si g W x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b g /\
        (!z. y z IN ring_carrier (beal_jets_build_x k v Z b z)) /\
        beal_pc_world_has W (beal_jets_build_main_probe k v kappa Z b si g) x
        ==> beal_pc_world_has W
              (beal_jets_build_main_probe k v kappa Z b si g)
              (\z w. ring_mul (beal_jets_build_x k v Z b z) (y z) (x z w))`,
  REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_HAS_MAIN; BEAL_JETS_TAP_HAS_TAP; beal_pc_val;
    RING_ADDITIVE_GROUP; RING_MUL; BEAL_PC_WORLD_TYPED_MAP;
    BEAL_PC_WORLD_AT_MAP; BEAL_JETS_MAIN_PROJ_MUL_LEFT] THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_JETS_MAIN_HAS_SUM_MUL THEN
  MAP_EVERY EXISTS_TAC [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW; BEAL_JETS_BUILD_BASE; FINITE_NUMSEG_LT;
    IN_ELIM_THM; BEAL_JETS_MAIN_PROJ_IN; RING_MUL] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_JETS_MAIN_BASE_HAS_MUL THEN
  ASM_SIMP_TAC[BEAL_JETS_MAIN_PROJ_IN; RING_MUL]);;

let BEAL_JETS_BUILD_STABLE_MAIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si g zz.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b g /\
        (!z. zz z IN ring_carrier (beal_jets_build_x k v Z b z))
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_jets_build_x k v Z b z))
                 (\z. ring_additive_group (beal_jets_build_x k v Z b z))
                 (beal_jets_build_main_probe k v kappa Z b si g)
                 (\z y. ring_mul (beal_jets_build_x k v Z b z) (zz z) y))
              (beal_jets_build_main_probe k v kappa Z b si g)`,
  ASM_SMT_TAC[BEAL_JETS_MAIN_GROUPS; BEAL_JETS_BUILD_MAIN_PROBE; BEAL_PC_PROBE_LE_IFF;
    BEAL_PC_B_PROBE_HAS_PULL; BEAL_JETS_BASE_MUL_HOM; BEAL_PC_B_PROBE_FLOOR;
    BEAL_JETS_BUILD_HAS_MAIN_MUL]);;

(* BEAL_JETS_BUILD_PROJECT_GATE at the base probe *)
let BEAL_JETS_MAIN_BASE_GATE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a f g h W x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        beal_jets_strip_gate a f g h /\
        beal_pc_world_has W
          (beal_jets_build_base k v kappa Z b (beal_angle_left a) f) x /\
        beal_pc_world_has W
          (beal_jets_build_base k v kappa Z b (beal_angle_right a) g) y
        ==> beal_pc_world_has W
              (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group
                        (beal_jets_build_t k v Z (beal_jets_budget_n b) z))
                 (beal_jets_build_base k v kappa Z b (beal_angle_mid a) h)
                 (beal_angle_all a) (vec 0))
              (\z w. ring_mul
                       (beal_jets_build_t k v Z (beal_jets_budget_n b) z)
                       (x z w) (y z w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_base] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_PROJECT_GATE THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_T; BEAL_JETS_BUILD_DEEP]);;

let BEAL_JETS_BUILD_GATE_MAIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a f g h W x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        beal_jets_strip_gate a f g h /\
        beal_pc_world_has W
          (beal_jets_build_main_probe k v kappa Z b (beal_angle_left a) f)
          x /\
        beal_pc_world_has W
          (beal_jets_build_main_probe k v kappa Z b (beal_angle_right a) g)
          y
        ==> beal_pc_world_has W
              (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid a)
                 (\z. ring_additive_group (beal_jets_build_x k v Z b z))
                 (beal_jets_build_main_probe k v kappa Z b
                    (beal_angle_mid a) h)
                 (beal_angle_all a) (vec 0))
              (\z w. ring_mul (beal_jets_build_x k v Z b z)
                              (x z w) (y z w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `beal_angle_left a`; `f:real->real`; `W:beal_sm_world`; `x:beal_sm_value`]
   BEAL_JETS_BUILD_HAS_MAIN) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `beal_angle_right a`; `g:real->real`; `W:beal_sm_world`; `y:beal_sm_value`]
   BEAL_JETS_BUILD_HAS_MAIN) THEN
  ASM_SIMP_TAC[BEAL_JETS_TAP_HAS_TAP; beal_pc_val; RING_ADDITIVE_GROUP;
    BEAL_JETS_BUILD_HAS_FOCUS_MAIN; BEAL_ANGLE_MID_LE; RING_MUL;
    BEAL_PC_WORLD_AT_MAP2; BEAL_JETS_MAIN_PROJ_MUL_LEFT] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_TYPED_MAP2 THEN ASM_SMT_TAC[BEAL_PC_WORLD_TYPED_MONO;
      BEAL_ANGLE_LEFT_LE; BEAL_ANGLE_RIGHT_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_MAIN_HAS_SUM_MUL THEN
  MAP_EVERY EXISTS_TAC [`beal_sm_series (Z:beal_sm)`; `beal_angle_all a`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_FOCUS; BEAL_PC_B_PROBE_RAW; BEAL_JETS_BUILD_BASE;
    FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_JETS_MAIN_PROJ_IN; RING_MUL] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_JETS_MAIN_BASE_GATE THEN
  MAP_EVERY EXISTS_TAC [`f:real->real`; `g:real->real`] THEN
  ASM_SIMP_TAC[BEAL_JETS_MAIN_PROJ_IN; BEAL_JETS_BUILD_HAS_MAIN_MUL;
    ISPECL
     [`beal_jets_build_x (k:K ring) v (Z:beal_sm) b z`; `c:idx`;
      `beal_jets_build_r (k:K ring) v (Z:beal_sm) b z
         (beal_jets_over_basis k j)`] RING_MUL_SYM;
    MATCH_MP (TAUT `(h ==> (a <=> b /\ c)) ==> h /\ a ==> c`)
      (SPEC_ALL BEAL_JETS_BUILD_HAS_MAIN)]);;

(* Lemmas for BEAL_JETS_BUILD_SATURATE_MAIN: the coordinates of a literal    *)
(* (BEAL_JETS_OVER_LITERAL, BEAL_JETS_OVER_LITERAL_PROJ on codes) and the    *)
(* coordinates of the codes of beal_residue_mod_o (beal_residue_mod_o_equiv: *)
(* typing, injectivity)                                                      *)
let BEAL_JETS_MAIN_PROJ_LIT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z (i:num) f m.
        beal_sm_scaled_model k v kappa Z /\ i < beal_jets_over_ix k /\
        ring_homomorphism
          (integer_mod_ring
             (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b),
           beal_jets_build_t k v Z (beal_jets_budget_n b) z) f /\
        m IN ring_carrier
               (beal_stap_mod_ring k
                  (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))
        ==> beal_jets_build_proj k v Z b i z (beal_jets_build_lit k v Z b z m) =
            f (beal_residue_mod_o_equiv k (beal_jets_over_ix k)
                 (beal_jets_over_basis k)
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                 (beal_jets_ix_dec
                    (beal_residue_mod_o k
                       (tr_arith_fin_place_res_prime k v EXP
                        beal_jets_budget_n b)) m) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ o
    MATCH_MP BEAL_SM_RES_PRIME) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_stap_mod_ring]) THEN
  REWRITE_TAC[beal_jets_build_proj; beal_jets_build_lit] THEN
  ABBREV_TAC
   `a = beal_jets_build_t (k:K ring) v (Z:beal_sm) (beal_jets_budget_n b) z` THEN
  ABBREV_TAC
   `N = tr_arith_fin_place_res_prime (k:K ring) v EXP beal_jets_budget_n b` THEN
  SUBGOAL_THEN `FINITE (ring_carrier (beal_jets_over (k:K ring) (a:(idx)ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_OVER_FINITE; BEAL_JETS_BUILD_T];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `a:(idx)ring`; `N:num`] BEAL_JETS_OVER_LITERAL) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[BEAL_JETS_IX_DEC_CODE; BEAL_JETS_OVER_LITERAL_PROJ; BEAL_JETS_IX_DEC;
    BEAL_JETS_BUILD_T_CAST; BEAL_RESIDUE_MOD_O_FINITE; EXP_EQ_0]);;

let BEAL_JETS_MAIN_MOD_O_COORDS = prove
 (`!(k:K ring) (N:num).
        number_field k /\ ~(N = 0)
        ==> (!m i. m IN ring_carrier (beal_stap_mod_ring k N) /\
                   i < beal_jets_over_ix k
                   ==> beal_residue_mod_o_equiv k (beal_jets_over_ix k)
                         (beal_jets_over_basis k) N
                         (beal_jets_ix_dec (beal_residue_mod_o k N) m) i IN
                       ring_carrier (integer_mod_ring N)) /\
            (!m m'. m IN ring_carrier (beal_stap_mod_ring k N) /\
                    m' IN ring_carrier (beal_stap_mod_ring k N) /\
                    (!i. i < beal_jets_over_ix k
                         ==> beal_residue_mod_o_equiv k (beal_jets_over_ix k)
                               (beal_jets_over_basis k) N
                               (beal_jets_ix_dec (beal_residue_mod_o k N) m)
                               i =
                             beal_residue_mod_o_equiv k (beal_jets_over_ix k)
                               (beal_jets_over_basis k) N
                               (beal_jets_ix_dec (beal_residue_mod_o k N) m')
                               i)
                    ==> m = m')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_OVER_BASIS) THEN
  REWRITE_TAC[beal_stap_mod_ring] THEN
  SUBGOAL_THEN `FINITE (ring_carrier (beal_residue_mod_o (k:K ring) N))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_RESIDUE_MOD_O_FINITE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_jets_over_ix (k:K ring)`;
                 `beal_jets_over_basis (k:K ring)`; `N:num`]
    BEAL_RESIDUE_MOD_O_EQUIV) THEN
  ASM_REWRITE_TAC[group_isomorphism; group_isomorphisms; GROUP_HOMOMORPHISM;
                  SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP;
                  PRODUCT_GROUP; cartesian_product; IN_ELIM_THM;
                  LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `gi:(num->int)->K->bool` THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[BEAL_JETS_IX_DEC]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_jets_ix_dec (beal_residue_mod_o (k:K ring) N) m =
    beal_jets_ix_dec (beal_residue_mod_o k N) m'`
  MP_TAC THENL [ALL_TAC; ASM_SMT_TAC[BEAL_JETS_IX_DEC]] THEN
  SUBGOAL_THEN
   `beal_residue_mod_o_equiv (k:K ring) (beal_jets_over_ix k)
      (beal_jets_over_basis k) N
      (beal_jets_ix_dec (beal_residue_mod_o k N) m) =
    beal_residue_mod_o_equiv k (beal_jets_over_ix k)
      (beal_jets_over_basis k) N
      (beal_jets_ix_dec (beal_residue_mod_o k N) m')`
  MP_TAC THENL [ALL_TAC; ASM_SMT_TAC[BEAL_JETS_IX_DEC]] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `i < beal_jets_over_ix (k:K ring)` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `EXTENSIONAL {i | i < beal_jets_over_ix (k:K ring)}
      (beal_residue_mod_o_equiv k (beal_jets_over_ix k)
         (beal_jets_over_basis k) N
         (beal_jets_ix_dec (beal_residue_mod_o k N) m)) /\
    EXTENSIONAL {i | i < beal_jets_over_ix k}
      (beal_residue_mod_o_equiv k (beal_jets_over_ix k)
         (beal_jets_over_basis k) N
         (beal_jets_ix_dec (beal_residue_mod_o k N) m'))`
  MP_TAC THENL [ASM_SMT_TAC[BEAL_JETS_IX_DEC]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let BEAL_JETS_BUILD_SATURATE_MAIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si g D t.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_strip b g /\
        beal_jets_period (tr_arith_fin_place_res_prime k v) D /\
        beal_jets_strip_flat g D t
        ==> beal_pc_b_probe_pull (beal_sm_series Z) si
              (\z. ring_additive_group
                     (beal_stap_mod_ring k
                        (tr_arith_fin_place_res_prime k v EXP
                         beal_jets_budget_n b)))
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (beal_jets_build_main_probe k v kappa Z b si g)
              (beal_jets_build_lit k v Z b) =
            beal_pc_b_probe_tap (beal_sm_series Z) si
              (ring_additive_group
                 (beal_stap_mod_ring k
                    (tr_arith_fin_place_res_prime k v EXP
                     beal_jets_budget_n b)))
              t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [beal_jets_strip_flat]) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ABBREV_TAC `n = beal_jets_budget_n b` THEN
  ABBREV_TAC `N = (p:num) EXP n` THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_REWRITE_TAC[EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_groups
     (\z:beal_sm_iota. ring_additive_group (beal_stap_mod_ring (k:K ring) N))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_groups; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
     BEAL_STAP_MOD_RING_FINITE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_MAIN_PROBE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. group_homomorphism
          (ring_additive_group (beal_stap_mod_ring (k:K ring) N),
           ring_additive_group (beal_jets_build_x k v (Z:beal_sm) b z))
          (beal_jets_build_lit k v Z b z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; BEAL_JETS_BUILD_LIT];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_B_PROBE_LE_TAP] THEN
    MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_PULL THEN
    ASM_SMT_TAC[BEAL_JETS_BUILD_TRACKS_MAIN; BEAL_JETS_BUILD_TRACKS_CEIL;
      BEAL_JETS_STRIP_FLAT_CEIL];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_HAS_PULL; BEAL_PC_B_PROBE_RAW_TAP;
    BEAL_JETS_TAP_HAS_TAP; beal_pc_val; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "main")) THEN
  MATCH_MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_cone_up t`;
    `\z (w:beal_sm_samples).
        RESTRICTION {i | i < beal_jets_over_ix (k:K ring)}
          (\i. beal_residue_mod_o_equiv k (beal_jets_over_ix k)
                 (beal_jets_over_basis k) N
                 (beal_jets_ix_dec (beal_residue_mod_o k N)
                   ((x:beal_sm_value)
                    z w)) i)`]
   BEAL_PC_WORLD_AT_OF_FACTORS) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_AT_PI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_JETS_MAIN_MOD_O_COORDS]] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_MAIN_MOD_O_COORDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?f. !z. ring_homomorphism
              (integer_mod_ring N,
               beal_jets_build_t (k:K ring) v (Z:beal_sm) n z) (f z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM;
                RING_HOMOMORPHISM_FROM_INTEGER_MOD_RING;
                GSYM RING_OF_NUM_EQ_0] THEN
    ASM_SMT_TAC[BEAL_JETS_BUILD_T_CAST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `si:beal_sector`; `(vec 0):real^2`; `x:beal_sm_value`;
    `\(z:beal_sm_iota) m.
        beal_residue_mod_o_equiv (k:K ring) (beal_jets_over_ix k)
          (beal_jets_over_basis k) N
          (beal_jets_ix_dec (beal_residue_mod_o k N) m) i`]
   BEAL_JETS_TAP_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_BASE_AT THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`; `si:beal_sector`;
    `D:beal_band`; `g:real->real`; `f:beal_sm_iota->int->idx`] THEN
  ASM_SIMP_TAC[] THEN
  REMOVE_THEN "main" MP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_BUILD_HAS_MAIN] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_JETS_MAIN_PROJ_LIT]);;

(* BEAL_JETS_OVER_PROJ_L_MUL at the frame ring, on codes *)
let BEAL_JETS_MAIN_PROJ_L_MUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z (i:num) c x.
        beal_sm_scaled_model k v kappa Z /\ i < beal_jets_over_ix k /\
        c IN ring_carrier (beal_jets_build_t k v Z (beal_jets_budget_n b) z) /\
        x IN ring_carrier (beal_jets_build_x k v Z b z)
        ==> beal_jets_build_proj k v Z b i z
              (ring_mul (beal_jets_build_x k v Z b z)
                 (beal_jets_build_l k v Z b z c) x) =
            ring_mul (beal_jets_build_t k v Z (beal_jets_budget_n b) z) c
              (beal_jets_build_proj k v Z b i z x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_jets_build_x]) THEN
  REWRITE_TAC[beal_jets_build_proj; beal_jets_build_x; beal_jets_build_l] THEN
  ABBREV_TAC
   `a = beal_jets_build_t (k:K ring) v (Z:beal_sm) (beal_jets_budget_n b) z` THEN
  SUBGOAL_THEN `FINITE (ring_carrier (beal_jets_over (k:K ring) (a:(idx)ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_OVER_FINITE; BEAL_JETS_BUILD_T];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_JETS_IX_DEC_HOM; RING_HOMOMORPHISM_MUL;
    BEAL_JETS_OVER_L_IN_CARRIER; BEAL_JETS_IX_DEC; BEAL_JETS_IX_CODE_IN;
    BEAL_JETS_IX_DEC_CODE; BEAL_JETS_OVER_PROJ_L_MUL]);;

let BEAL_JETS_BUILD_TEICH_MAIN = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b (P:beal_prism) C si c s f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_coeff (beal_sm_uu Z) (beal_jets_prism_ring P)
                        (beal_jets_build_x k v Z b) C /\
        beal_jets_build_placed k v e av Z b P C /\
        s IN beal_jets_slot k /\
        beal_jets_strip b f /\ beal_jets_strip b g /\
        beal_jets_prism_is_teich P c /\
        ~(c = ring_0 (beal_jets_prism_ring P)) /\
        (!r. &0 < r
             ==> g r =
                 max (&0)
                     (f r -
                      beal_jets_prism_w (tr_arith_fin_place_res_prime k v)
                                        av P s c / r))
        ==> beal_pc_b_probe_pull (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (beal_jets_build_main_probe k v kappa Z b si f)
              (beal_jets_coeff_act (beal_jets_build_x k v Z b) C c) =
            beal_jets_build_main_probe k v kappa Z b si g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:R` o MATCH_MP BEAL_JETS_BUILD_PLACED_TEICH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zz:cp` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:num#(K->complex)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_BASE_TEICH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "teich") THEN
  SUBGOAL_THEN
   `(!z. (C:R->beal_sm_iota->idx) c z IN
         ring_carrier (beal_jets_build_x (k:K ring) v (Z:beal_sm) b z)) /\
    (!z. beal_jets_build_teich k v Z (beal_jets_budget_n b) z
           (beal_sm_sec k v e av Z zz z) IN
         ring_carrier (beal_jets_build_t k v Z (beal_jets_budget_n b) z))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_COEFF_REP; BEAL_JETS_BUILD_TEICH; BEAL_SM_SEC;
      BEAL_JETS_PRISM_IS_TEICH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. group_homomorphism
          (ring_additive_group (beal_jets_build_x (k:K ring) v (Z:beal_sm) b z),
           ring_additive_group (beal_jets_build_x k v Z b z))
          (beal_jets_coeff_act (beal_jets_build_x k v Z b)
             (C:R->beal_sm_iota->idx) c z)) /\
    (!z. group_homomorphism
          (ring_additive_group
             (beal_jets_build_t k v Z (beal_jets_budget_n b) z),
           ring_additive_group
             (beal_jets_build_t k v Z (beal_jets_budget_n b) z))
          (ring_mul (beal_jets_build_t k v Z (beal_jets_budget_n b) z)
             (beal_jets_build_teich k v Z (beal_jets_budget_n b) z
                (beal_sm_sec k v e av Z zz z))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_jets_coeff_act; ETA_AX;
                 REWRITE_RULE[ETA_AX] BEAL_JETS_BASE_MUL_HOM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_jets_build_main_probe; BEAL_PC_B_PROBE_PULL_FINSET_SUP;
    FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_JETS_MAIN_PULL_PROJ] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP_AGREE THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `b:beal_budget`; `i:num`] BEAL_JETS_BUILD_PROJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "teich" (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_PULL; BEAL_JETS_BUILD_BASE; ETA_AX] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_CONGR THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_BASE; BEAL_SM_SERIES_U] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:beal_sm_iota` THEN
    ASM_SIMP_TAC[BEAL_JETS_BASE_HOM_COMPOSE; ETA_AX];
    X_GEN_TAC `z:beal_sm_iota` THEN
    ASM_SIMP_TAC[BEAL_JETS_BASE_HOM_COMPOSE; ETA_AX];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ_ALT] EVENTUALLY_MONO)) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; beal_jets_coeff_act;
    BEAL_JETS_MAIN_PROJ_L_MUL]);;

type_invention_error := false;;
