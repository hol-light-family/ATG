(* ========================================================================= *)
(* Bounded probes, SECOND PART: the pull, the ceilings, the taps and the     *)
(* cooling down to the floor. The first part,                                *)
(* Beal/beal_jet_bounds_bounded_probes.ml, has ALL DEFINITIONS (also         *)
(* beal_pc_b_probe_pull, _ceil, _tap, _cool of this part), the table of      *)
(* the constants, the encoding, the lattice and the capacity. A FILE THAT    *)
(* USES BOUNDED PROBES NEEDS THIS FILE (it loads the first part).            *)
(*                                                                           *)
(* The statements (all BEAL_PC_B_PROBE_...), in the order of the file.       *)
(* The pull: _LEN_PULL, _PULL (typing), _PULL_BOT, _PULL_SUP, _PULL_MONO,    *)
(* _PULL_FINSET_SUP, _DEFECT_PULL_LE, _CAP_PULL_LE, _CAP_PULL, _PULL_LE_IFF, *)
(* _PULL_INJ, _PULL_LOSS_MONO, _CAP_PULL_SUB, _HAS_PULL; _EQ_SEMANTIC,       *)
(* _TAP_MAP, _PULL_ID, _PULL_PULL, _PULL_CONGR, _PULL_ZERO, _PULL_ADD_LE.    *)
(* The ceilings: _CEIL_OF_LE, _CEIL_BOT, _CEIL_SUP, _CEIL_FINSET_SUP,        *)
(* _CEIL_PULL.                                                               *)
(* The taps: _LEN_UP, _TAP (typing), _RAW_TAP, _LE_TAP, _CAP_TAP.            *)
(* The cooling: _RAW_COOL_LE, _COOL (typing), _COOL_LE, _RAW_COOL,           *)
(* _COOL_BOT, _COOL_SUP, _COOL_FINSET_SUP, _COOL_PULL, _SHIFT_COOL,          *)
(* _DEFECT_UP.                                                               *)
(*                                                                           *)
(* Encoding (beyond the first part).                                         *)
(* - X, Y, Z:I->(idx)group; bounded probes on Y are F', G (F is a HOL        *)
(*   constant). A family of homomorphisms from X i to Y i is f:I->idx->idx   *)
(*   with !i. group_homomorphism (X i,Y i) (f i); the identity, the          *)
(*   composition, the zero map and the sum of two maps are \i c. c,          *)
(*   \i c. f i (g i c), \i c. group_id (Y i),                                *)
(*   \i c. group_mul (Y i) (f i c) (g i c). The pull of F' along f is        *)
(*   beal_pc_b_probe_pull L si X Y F' f: F' on Y, the result on X, the       *)
(*   families in the order of beal_pc_probe_pull (a swap of X and Y          *)
(*   typechecks: only the hypothesis on f fixes the roles).                  *)
(* - Eventually surjective and eventually equal for maps are relative to     *)
(*   the carriers, in the form of BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE;      *)
(*   both maps of BEAL_PC_B_PROBE_PULL_CONGR are additive at all i.          *)
(* - BEAL_PC_B_PROBE_TAP_MAP takes a family of arbitrary maps from X i to    *)
(*   Y i: they are typed on the carriers at ALL i (the conclusion is a       *)
(*   normalized probe at the value \i w. f i (x i w)).                       *)
(* - BEAL_PC_B_PROBE_HAS_PULL: both sides are normalized probes at W and x,  *)
(*   so the law has no hypothesis on W or x (as the public                   *)
(*   BEAL_PC_WORLD_HAS_PULL). BEAL_PC_B_PROBE_EQ_SEMANTIC quantifies over    *)
(*   all worlds and values: its premise, that W has the tap at the zero      *)
(*   site at x, holds only at worlds of the series and typed values.         *)
(* - The taps: the constant alphabet is G:(idx)group, the family is \i. G    *)
(*   with the hypothesis beal_pc_groups (\i:I. G) (G finite abelian); the    *)
(*   logarithm of the number of letters is                                   *)
(*   lib_rlog(&(CARD(group_carrier G))) (as BEAL_PC_PROBE_LEN_TAP).          *)
(* - The site up t is beal_cone_up t, its negative --(beal_cone_up t), the   *)
(*   zero site is vec 0; the shift of P by a is                              *)
(*   beal_pc_probe_shift L si X P a.                                         *)
(* - The capacity and the defect of bounded probes are real numbers; the     *)
(*   equations of BEAL_PC_B_PROBE_LEN_UP, _DEFECT_UP between asymptotic      *)
(*   quantities are beal_asym_eq.                                            *)
(* - BEAL_PC_B_PROBE_PULL_BOT, _PULL_FINSET_SUP: beal_pc_groups Y is a       *)
(*   hypothesis (bot on Y; the finite sup over d = {});                      *)
(*   BEAL_PC_B_PROBE_COOL_BOT, _COOL_FINSET_SUP, _CEIL_BOT,                  *)
(*   _CEIL_FINSET_SUP: beal_pc_groups X.                                     *)
(* - Hypotheses omitted because the statement is proved without them:        *)
(*   BEAL_PC_B_PROBE_EQ_SEMANTIC has no beal_pc_series L; _CEIL_OF_LE,       *)
(*   _CEIL_SUP, _RAW_TAP, _LE_TAP, _RAW_COOL have no typing at all (they     *)
(*   hold for all predicates); _CEIL_FINSET_SUP has neither FINITE d nor the *)
(*   typing of the family p.                                                 *)
(* - BEAL_PC_B_PROBE_PULL, _TAP, _COOL: the result of each of the three      *)
(*   operations is a bounded probe.                                          *)
(*                                                                           *)
(* Inputs: Beal/beal_jet_bounds_bounded_probes.ml (the definitions and the   *)
(* first part; through it Beal/beal_jet_bounds_descent.ml with the public    *)
(* constants and laws of the probe calculus, and                             *)
(* Beal/beal_cone_geometry.ml). From Beal/beal_jet_bounds_descent.ml:        *)
(* BEAL_PC_PROBE_PULL_LE_IFF_OF_SURJECTIVE and                               *)
(* BEAL_PC_PROBE_PULL_EQ_IFF_OF_SURJECTIVE (for                              *)
(* BEAL_PC_B_PROBE_PULL_LE_IFF, _PULL_INJ). EVERY statement is proved here   *)
(* from the first part, the public laws of the probe calculus and these      *)
(* two; only public constants beal_pc_ occur.                                *)
(* Used as the first part: in Beal/beal_jet_bounds_frame.ml and with it the  *)
(* files of the jet bounds; Beal/beal_jets_base.ml,                          *)
(* Beal/beal_jets_build_profile.ml, Beal/beal_jets_lower.ml,                 *)
(* Beal/beal_jets_main.ml, Beal/beal_jets_project.ml, Beal/beal_jets_tap.ml. *)
(* Arithmetic priority: real. The file has no natural-number binder and no   *)
(* set abstraction.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 41 of the 46 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_bounded_probes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The pull (f a family of homomorphisms from X i to Y i; F', G bounded      *)
(* probes on Y).                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_B_PROBE_LEN_PULL = prove
 (`!(L:beal_series) si X Y F' f.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_asym_le (FST L)
              (beal_pc_probe_len L si X
                 (beal_pc_probe_pull L si X Y F' (vec 0) f))
              (beal_pc_probe_len L si Y F')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `Y:I->(idx)group`; `F':beal_probe`; `f:I->idx->idx`;
                `vec 0:real^2`] BEAL_PC_PROBE_CAP_PULL_LE) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_probe_pull (L:beal_series) si X Y F' (vec 0) f`]
               BEAL_PC_PROBE_CAP_ZERO) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
                `F':beal_probe`] BEAL_PC_PROBE_CAP_ZERO) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_FLOOR] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

(* The pull of a bounded probe is a bounded probe                            *)
let BEAL_PC_B_PROBE_PULL = prove
 (`!(L:beal_series) si X Y F' f.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_b_probe L si X (beal_pc_b_probe_pull L si X Y F' f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_b_probe; beal_pc_b_probe_pull] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_PULL THEN ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW];
    ASM_SIMP_TAC[BEAL_PC_PROBE_TAP_LE_PULL; BEAL_PC_B_PROBE_RAW];
    FIRST_ASSUM(X_CHOOSE_TAC `r:real` o MATCH_MP BEAL_PC_B_PROBE_BD) THEN
    EXISTS_TAC `r:real` THEN MATCH_MP_TAC BEAL_ASYM_LE_TRANS THEN
    EXISTS_TAC `beal_pc_probe_len (L:beal_series) si Y F'` THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_LEN_PULL]]);;

let BEAL_PC_B_PROBE_PULL_BOT = prove
 (`!(L:beal_series) si X Y f.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_groups Y /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_b_probe_pull L si X Y (beal_pc_b_probe_bot L si Y) f =
            beal_pc_b_probe_bot L si X`,
  ASM_SMT_TAC[beal_pc_b_probe_pull; beal_pc_b_probe_bot;
    BEAL_PC_PROBE_PULL_TAP]);;

let BEAL_PC_B_PROBE_PULL_SUP = prove
 (`!(L:beal_series) si X Y F' G f.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L si Y F' /\ beal_pc_b_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_b_probe_pull L si X Y (beal_pc_probe_sup F' G) f =
            beal_pc_probe_sup (beal_pc_b_probe_pull L si X Y F' f)
                              (beal_pc_b_probe_pull L si X Y G f)`,
  ASM_SMT_TAC[beal_pc_b_probe_pull; BEAL_PC_PROBE_PULL_SUP;
    BEAL_PC_B_PROBE_RAW]);;

let BEAL_PC_B_PROBE_PULL_MONO = prove
 (`!(L:beal_series) si X Y F' G f.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L si Y F' /\ beal_pc_b_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le F' G
        ==> beal_pc_probe_le (beal_pc_b_probe_pull L si X Y F' f)
                             (beal_pc_b_probe_pull L si X Y G f)`,
  ASM_SMT_TAC[beal_pc_b_probe_pull; BEAL_PC_PROBE_PULL_MONO;
    BEAL_PC_B_PROBE_RAW]);;

(* The pull of a finite sup (beal_pc_groups Y for d = {}); proved by         *)
(* BEAL_PC_B_PROBE_THROUGH_SUP                                               *)
let BEAL_PC_B_PROBE_PULL_FINSET_SUP = prove
 (`!(L:beal_series) si X Y (d:B->bool) p f.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_groups Y /\
        FINITE d /\ (!j. j IN d ==> beal_pc_b_probe L si Y (p j)) /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_b_probe_pull L si X Y (beal_pc_b_probe_fsup L si Y d p) f =
            beal_pc_b_probe_fsup L si X d
              (\j. beal_pc_b_probe_pull L si X Y (p j) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`; `d:B->bool`;
    `p:B->beal_probe`;
    `\P:beal_probe. beal_pc_b_probe_pull (L:beal_series) si X Y P f`;
    `beal_pc_probe_sup:beal_probe->beal_probe->beal_probe`;
    `beal_pc_b_probe_bot (L:beal_series) si X`;
    `\e:B->bool. beal_pc_b_probe_fsup (L:beal_series) si X e
                   (\j. beal_pc_b_probe_pull L si X Y (p j) f)`]
   BEAL_PC_B_PROBE_THROUGH_SUP) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_SUP; BEAL_PC_B_PROBE_PULL_BOT;
    BEAL_PC_B_PROBE_FSUP_EMPTY; BEAL_PC_B_PROBE_FSUP_INSERT]);;

let BEAL_PC_B_PROBE_DEFECT_PULL_LE = prove
 (`!(L:beal_series) si X Y F' G f.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L si Y F' /\ beal_pc_b_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_b_probe_defect L si X
              (beal_pc_b_probe_pull L si X Y F' f)
              (beal_pc_b_probe_pull L si X Y G f) <=
            beal_pc_b_probe_defect L si Y F' G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lib_ultrafilter (FST(L:beal_series))` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`FST(L:beal_series)`; `si:beal_sector`]
    BEAL_PC_B_PROBE_SCALE_LE)] THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `Y:I->(idx)group`; `F':beal_probe`; `G:beal_probe`;
                `f:I->idx->idx`; `vec 0:real^2`]
               BEAL_PC_PROBE_DEFECT_PULL_LE) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
                `F':beal_probe`; `G:beal_probe`]
               BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_b_probe_pull (L:beal_series) si X Y F' f`;
                `beal_pc_b_probe_pull (L:beal_series) si X Y G f`]
               BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_PULL;
    beal_pc_b_probe_pull] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_CAP_PULL_LE = prove
 (`!(L:beal_series) si X Y F' f.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_b_probe_cap L si X (beal_pc_b_probe_pull L si X Y F' f) <=
            beal_pc_b_probe_cap L si Y F'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lib_ultrafilter (FST(L:beal_series))` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`FST(L:beal_series)`; `si:beal_sector`]
    BEAL_PC_B_PROBE_SCALE_LE)] THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_LEN_PULL) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
                `F':beal_probe`] BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_b_probe_pull (L:beal_series) si X Y F' f`]
               BEAL_PC_B_PROBE_SCALE_CAP) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL; beal_pc_b_probe_pull] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

(* The capacity of a pull along eventually surjective maps (onto carriers) *)
let BEAL_PC_B_PROBE_CAP_PULL = prove
 (`!(L:beal_series) si X Y F' f.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y) (FST L)
        ==> beal_pc_b_probe_cap L si X (beal_pc_b_probe_pull L si X Y F' f) =
            beal_pc_b_probe_cap L si Y F'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lib_ultrafilter (FST(L:beal_series))` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_series]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_SCALE_INJ THEN
  MAP_EVERY EXISTS_TAC [`FST(L:beal_series)`; `si:beal_sector`] THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `Y:I->(idx)group`; `F':beal_probe`; `f:I->idx->idx`;
                `vec 0:real^2`] BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_probe_pull (L:beal_series) si X Y F' (vec 0) f`]
               BEAL_PC_PROBE_CAP_ZERO) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
                `F':beal_probe`] BEAL_PC_PROBE_CAP_ZERO) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
                `F':beal_probe`] BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_b_probe_pull (L:beal_series) si X Y F' f`]
               BEAL_PC_B_PROBE_SCALE_CAP) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL; BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_FLOOR;
    beal_pc_b_probe_pull] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_PULL_LE_IFF = prove
 (`!(L:beal_series) si X Y F' G f.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L si Y F' /\ beal_pc_b_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y) (FST L)
        ==> (beal_pc_probe_le (beal_pc_b_probe_pull L si X Y F' f)
                              (beal_pc_b_probe_pull L si X Y G f) <=>
             beal_pc_probe_le F' G)`,
  ASM_SMT_TAC[beal_pc_b_probe_pull; BEAL_PC_PROBE_PULL_LE_IFF_OF_SURJECTIVE;
    BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_FLOOR]);;

let BEAL_PC_B_PROBE_PULL_INJ = prove
 (`!(L:beal_series) si X Y F' G f.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L si Y F' /\ beal_pc_b_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y) (FST L)
        ==> (beal_pc_b_probe_pull L si X Y F' f =
             beal_pc_b_probe_pull L si X Y G f <=>
             F' = G)`,
  ASM_SMT_TAC[beal_pc_b_probe_pull; BEAL_PC_PROBE_PULL_EQ_IFF_OF_SURJECTIVE;
    BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_FLOOR]);;

let BEAL_PC_B_PROBE_PULL_LOSS_MONO = prove
 (`!(L:beal_series) si X Y F' G f.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L si Y F' /\ beal_pc_b_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le F' G
        ==> beal_pc_b_probe_cap L si Y F' -
            beal_pc_b_probe_cap L si X (beal_pc_b_probe_pull L si X Y F' f) <=
            beal_pc_b_probe_cap L si Y G -
            beal_pc_b_probe_cap L si X (beal_pc_b_probe_pull L si X Y G f)`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_DEFECT_PULL_LE; BEAL_PC_B_PROBE_PULL_MONO;
    BEAL_PC_B_PROBE_DEFECT_OF_GE]);;

let BEAL_PC_B_PROBE_CAP_PULL_SUB = prove
 (`!(L:beal_series) si X Y F' G f.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_b_probe L si Y F' /\ beal_pc_b_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le F' G /\
        beal_pc_b_probe_cap L si X (beal_pc_b_probe_pull L si X Y G f) =
        beal_pc_b_probe_cap L si Y G
        ==> beal_pc_b_probe_cap L si X (beal_pc_b_probe_pull L si X Y F' f) =
            beal_pc_b_probe_cap L si Y F'`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL_LOSS_MONO; BEAL_PC_B_PROBE_CAP_PULL_LE]);;

(* A world has the pull at x exactly when it has the floor at x and F' at    *)
(* the image of x (both sides are normalized: no hypothesis on W, x)         *)
let BEAL_PC_B_PROBE_HAS_PULL = prove
 (`!(L:beal_series) W si X Y F' f x.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> (beal_pc_world_has W (beal_pc_b_probe_pull L si X Y F' f) x <=>
             beal_pc_world_has W (beal_pc_probe_tap L si X (vec 0)) x /\
             beal_pc_world_has W F' (\i w. f i (x i w)))`,
  ASM_SMT_TAC[beal_pc_b_probe_pull; BEAL_PC_WORLD_HAS_PULL;
    BEAL_PC_B_PROBE_RAW]);;

(* Two bounded probes that supply the same values among those of the floor   *)
(* are equal (no hypothesis on the series)                                   *)
let BEAL_PC_B_PROBE_EQ_SEMANTIC = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q /\
        (!W x. beal_pc_world_has W (beal_pc_probe_tap L si X (vec 0)) x
               ==> (beal_pc_world_has W P x <=> beal_pc_world_has W Q x))
        ==> P = Q`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_FLOOR; beal_pc_probe_le; beal_pc_world_has;
    FUN_EQ_THM]);;

(* The image of a tap under any family of maps (not necessarily additive).   *)
(* The maps are typed on the carriers at all i: the conclusion is a          *)
(* normalized probe at the value \i w. f i (x i w).                          *)
let BEAL_PC_B_PROBE_TAP_MAP = prove
 (`!(L:beal_series) W si X Y a x f.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_groups Y /\
        (!i c. c IN group_carrier (X i) ==> f i c IN group_carrier (Y i)) /\
        beal_pc_world_has W (beal_pc_probe_tap L si X a) x
        ==> beal_pc_world_has W (beal_pc_probe_tap L si Y a)
                              (\i w. f i (x i w))`,
  ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; BEAL_PC_PROBE_TAP; beal_pc_world_has;
    BEAL_PC_WORLD_HAS_TAP; beal_pc_val; BEAL_PC_WORLD_TYPED_MAP;
    BEAL_PC_WORLD_AT_MAP]);;

(* The pull along the identity (\c. c) *)
let BEAL_PC_B_PROBE_PULL_ID = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> beal_pc_b_probe_pull L si X X P (\i c. c) = P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_EQ_SEMANTIC THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL; GROUP_HOMOMORPHISM_ID;
    BEAL_PC_B_PROBE_HAS_PULL; ETA_AX]);;

(* The pull of a pull (F' on Z, f from Y to Z, g from X to Y; the            *)
(* composition is \c. f i (g i c))                                           *)
let BEAL_PC_B_PROBE_PULL_PULL = prove
 (`!(L:beal_series) si X Y Z F' f g.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_groups Y /\
        beal_pc_b_probe L si Z F' /\
        (!i. group_homomorphism (Y i,Z i) (f i)) /\
        (!i. group_homomorphism (X i,Y i) (g i))
        ==> beal_pc_b_probe_pull L si X Y
              (beal_pc_b_probe_pull L si Y Z F' f) g =
            beal_pc_b_probe_pull L si X Z F' (\i c. f i (g i c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:I. group_homomorphism ((X:I->(idx)group) i,(Z:I->(idx)group) i)
                             ((\i c. (f:I->idx->idx) i (g i c)) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; o_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_EQ_SEMANTIC THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL];
    MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `beal_pc_b_probe_pull (L:beal_series) si Y Z F' f`;
    `g:I->idx->idx`; `x:beal_val`] BEAL_PC_B_PROBE_HAS_PULL) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_HAS_PULL] THEN
  MP_TAC(SPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `vec 0:real^2`; `x:beal_val`; `g:I->idx->idx`]
   BEAL_PC_B_PROBE_TAP_MAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL];
    SIMP_TAC[]]);;

(* The pulls along maps that agree eventually, on the carriers; both are     *)
(* additive at all i                                                         *)
let BEAL_PC_B_PROBE_PULL_CONGR = prove
 (`!(L:beal_series) si X Y F' f g.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i. group_homomorphism (X i,Y i) (g i)) /\
        eventually (\i. !c. c IN group_carrier (X i) ==> f i c = g i c)
                   (FST L)
        ==> beal_pc_b_probe_pull L si X Y F' f =
            beal_pc_b_probe_pull L si X Y F' g`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_EQ_SEMANTIC THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL; BEAL_PC_B_PROBE_HAS_PULL] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pc_probe_tap (L:beal_series) si X (vec 0)`; `W:beal_pc_world`;
    `x:beal_val`] BEAL_PC_PROBE_NORMAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_TAP; beal_pc_world_has];
    REWRITE_TAC[beal_pc_val] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `(!i w. (f:I->idx->idx) i ((x:beal_val) i w) IN
           group_carrier ((Y:I->(idx)group) i)) /\
    (!i w. (g:I->idx->idx) i (x i w) IN group_carrier (Y i))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually (\i. (\w. (f:I->idx->idx) i ((x:beal_val) i w)) =
                    (\w. (g:I->idx->idx) i (x i w))) (FST(L:beal_series))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  EQ_TAC THEN ASM_SMT_TAC[BEAL_PC_WORLD_HAS_CONGR; BEAL_PC_B_PROBE_RAW;
    beal_pc_val; EVENTUALLY_MONO]);;

(* The pull along the zero map (\c. group_id (Y i)) *)
let BEAL_PC_B_PROBE_PULL_ZERO = prove
 (`!(L:beal_series) si X Y F'.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y F'
        ==> beal_pc_b_probe_pull L si X Y F' (\i c. group_id (Y i)) =
            beal_pc_b_probe_bot L si X`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_TRIVIAL; BEAL_PC_B_PROBE_PULL;
    BEAL_PC_B_PROBE_LE_BOT; BEAL_PC_PROBE_LE_IFF; beal_pc_b_probe_bot;
    BEAL_PC_B_PROBE_HAS_PULL; BEAL_PC_PROBE_NORMAL; BEAL_PC_PROBE_TAP;
    beal_pc_world_has; BEAL_PC_WORLD_HAS_ZERO; BEAL_PC_B_PROBE_RAW;
    beal_pc_val_zero]);;

(* The pull along a sum (f + g is \c. group_mul (Y i) (f i c) (g i c)) *)
let BEAL_PC_B_PROBE_PULL_ADD_LE = prove
 (`!(L:beal_series) si X Y F' f g.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i. group_homomorphism (X i,Y i) (g i))
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si X Y F'
                 (\i c. group_mul (Y i) (f i c) (g i c)))
              (beal_pc_probe_sup (beal_pc_b_probe_pull L si X Y F' f)
                                 (beal_pc_b_probe_pull L si X Y F' g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  SUBGOAL_THEN
   `!i:I. group_homomorphism ((X:I->(idx)group) i,(Y:I->(idx)group) i)
            ((\i c. group_mul (Y i) ((f:I->idx->idx) i c) (g i c)) i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SMT_TAC[ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL;
     beal_pc_groups];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF; BEAL_PC_WORLD_HAS_SUP] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_HAS_PULL] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`; `Y:I->(idx)group`;
    `F':beal_probe`;
    `\(i:I) (w:beal_pc_samples). (f:I->idx->idx) i ((x:beal_val) i w)`;
    `\(i:I) (w:beal_pc_samples). (g:I->idx->idx) i ((x:beal_val) i w)`]
   BEAL_PC_WORLD_HAS_ADD) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW; beal_pc_val_add]);;

(* ------------------------------------------------------------------------- *)
(* The ceilings.                                                             *)
(* ------------------------------------------------------------------------- *)

(* a probe below a probe with the ceiling t has it (for all predicates) *)
let BEAL_PC_B_PROBE_CEIL_OF_LE = prove
 (`!(L:beal_series) si X P Q t.
        beal_pc_b_probe_ceil L si X Q t /\ beal_pc_probe_le P Q
        ==> beal_pc_b_probe_ceil L si X P t`,
  REWRITE_TAC[beal_pc_b_probe_ceil] THEN
  MESON_TAC[BEAL_PC_PROBE_LE_TRANS]);;

let BEAL_PC_B_PROBE_CEIL_BOT = prove
 (`!(L:beal_series) si X t.
        beal_pc_series L /\ beal_pc_groups X /\ &0 <= t
        ==> beal_pc_b_probe_ceil L si X (beal_pc_b_probe_bot L si X) t`,
  ASM_SMT_TAC[beal_pc_b_probe_ceil; beal_pc_b_probe_bot; BEAL_PC_PROBE_TAP_MONO;
    BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO]);;

(* the sup of two probes with the ceiling t has it (for all predicates) *)
let BEAL_PC_B_PROBE_CEIL_SUP = prove
 (`!(L:beal_series) si X P Q t.
        beal_pc_b_probe_ceil L si X P t /\ beal_pc_b_probe_ceil L si X Q t
        ==> beal_pc_b_probe_ceil L si X (beal_pc_probe_sup P Q) t`,
  REWRITE_TAC[beal_pc_b_probe_ceil; BEAL_PC_PROBE_SUP_LE]);;

(* The ceiling of a finite sup (for every index set and every family of      *)
(* predicates; beal_pc_groups X for the ceiling of bot)                      *)
let BEAL_PC_B_PROBE_CEIL_FINSET_SUP = prove
 (`!(L:beal_series) si X (d:B->bool) p t.
        beal_pc_series L /\ beal_pc_groups X /\ &0 <= t /\
        (!j. j IN d ==> beal_pc_b_probe_ceil L si X (p j) t)
        ==> beal_pc_b_probe_ceil L si X (beal_pc_b_probe_fsup L si X d p) t`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_CEIL_BOT; beal_pc_b_probe_ceil;
    beal_pc_b_probe_fsup; BEAL_PC_PROBE_SUP_LE; BEAL_PC_PROBE_FSUP_LE]);;

let BEAL_PC_B_PROBE_CEIL_PULL = prove
 (`!(L:beal_series) si X Y F' f t.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_b_probe_ceil L si Y F' t /\ &0 <= t
        ==> beal_pc_b_probe_ceil L si X (beal_pc_b_probe_pull L si X Y F' f) t`,
  REWRITE_TAC[beal_pc_b_probe_ceil] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_HAS_PULL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
    EXISTS_TAC `beal_pc_probe_tap (L:beal_series) si X (beal_cone_up t)` THEN
    ASM_SMT_TAC[BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO];
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
    EXISTS_TAC `beal_pc_probe_tap (L:beal_series) si Y (beal_cone_up t)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_PC_B_PROBE_TAP_MAP THEN
    EXISTS_TAC `X:I->(idx)group` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The taps: the constant alphabet is a finite abelian group G:(idx)group;   *)
(* the family is \i. G, with the hypothesis beal_pc_groups (\i. G), that is  *)
(* FINITE (group_carrier G) and abelian_group G. The logarithm of the        *)
(* number of letters is lib_rlog(&(CARD(group_carrier G))), as in the        *)
(* public law BEAL_PC_PROBE_LEN_TAP.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_B_PROBE_LEN_UP = prove
 (`!(L:beal_series) si (G:(idx)group) t.
        beal_pc_series L /\ beal_pc_groups (\i:I. G)
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si (\i. G)
                 (beal_pc_probe_tap L si (\i. G) (beal_cone_up t)))
              (beal_pc_b_probe_scale (FST L) si
                 (t * lib_rlog(&(CARD(group_carrier G)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `\i:I. (G:(idx)group)`;
                 `beal_cone_up t`] BEAL_PC_PROBE_LEN_TAP) THEN
  ASM_REWRITE_TAC[beal_pc_b_probe_scale; BEAL_CONE_SECTOR_DOT_UP;
                  REAL_MUL_ASSOC]);;

(* The tap is a bounded probe                                                *)
let BEAL_PC_B_PROBE_TAP = prove
 (`!(L:beal_series) si (G:(idx)group) t.
        beal_pc_series L /\ beal_pc_groups (\i:I. G)
        ==> beal_pc_b_probe L si (\i. G) (beal_pc_b_probe_tap L si G t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_b_probe; beal_pc_b_probe_tap] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_TAP THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO];
    EXISTS_TAC
     `beal_cone_sector_mass si *
      max t (&0) * lib_rlog(&(CARD(group_carrier (G:(idx)group))))` THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_LEN_UP; beal_pc_b_probe_scale; beal_asym_eq]]);;

(* the tap for 0 <= t, as a tap of probes (without typing) *)
let BEAL_PC_B_PROBE_RAW_TAP = prove
 (`!(L:beal_series) si (G:(idx)group) t.
        &0 <= t
        ==> beal_pc_b_probe_tap L si G t =
            beal_pc_probe_tap L si (\i. G) (beal_cone_up t)`,
  SIMP_TAC[beal_pc_b_probe_tap; REAL_ARITH `&0 <= t ==> max t (&0) = t`]);;

(* below the tap is the ceiling (without typing) *)
let BEAL_PC_B_PROBE_LE_TAP = prove
 (`!(L:beal_series) si (G:(idx)group) P t.
        &0 <= t
        ==> (beal_pc_probe_le P (beal_pc_b_probe_tap L si G t) <=>
             beal_pc_b_probe_ceil L si (\i. G) P t)`,
  SIMP_TAC[BEAL_PC_B_PROBE_RAW_TAP; beal_pc_b_probe_ceil]);;

let BEAL_PC_B_PROBE_CAP_TAP = prove
 (`!(L:beal_series) si (G:(idx)group) t.
        beal_pc_series L /\ beal_pc_groups (\i:I. G) /\ &0 <= t
        ==> beal_pc_b_probe_cap L si (\i. G) (beal_pc_b_probe_tap L si G t) =
            t * lib_rlog(&(CARD(group_carrier G)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lib_ultrafilter (FST(L:beal_series))` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_SCALE_INJ THEN
  MAP_EVERY EXISTS_TAC [`FST(L:beal_series)`; `si:beal_sector`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_ASYM_EQ_TRANS THEN
  EXISTS_TAC
   `beal_pc_probe_len (L:beal_series) si (\i. G)
      (beal_pc_b_probe_tap L si G t)` THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_SCALE_CAP; BEAL_PC_B_PROBE_TAP;
    BEAL_PC_B_PROBE_RAW_TAP; BEAL_PC_B_PROBE_LEN_UP]);;

(* ------------------------------------------------------------------------- *)
(* Cooling down to the floor.                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_B_PROBE_RAW_COOL_LE = prove
 (`!(L:beal_series) si X P t.
        beal_pc_series L /\ beal_pc_b_probe L si X P /\ &0 <= t
        ==> beal_pc_probe_le
              (beal_pc_probe_sup
                 (beal_pc_probe_shift L si X P (--(beal_cone_up t)))
                 (beal_pc_probe_tap L si X (vec 0))) P`,
  ASM_SMT_TAC[BEAL_PC_PROBE_SUP_LE; BEAL_PC_B_PROBE_FLOOR;
    BEAL_PC_PROBE_SHIFT_MONO; BEAL_PC_B_PROBE_RAW; BEAL_PC_PROBE_SHIFT_ZERO;
    BEAL_CONE_TEMP_NEG; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO]);;

(* The cooling of a bounded probe is a bounded probe                         *)
let BEAL_PC_B_PROBE_COOL = prove
 (`!(L:beal_series) si X P t.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> beal_pc_b_probe L si X (beal_pc_b_probe_cool L si X P t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  SUBGOAL_THEN
   `beal_pc_probe (L:beal_series) si X (beal_pc_b_probe_cool L si X P t)`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_pc_b_probe_cool] THEN MATCH_MP_TAC BEAL_PC_PROBE_SUP THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_SHIFT; BEAL_PC_PROBE_TAP; BEAL_PC_B_PROBE_RAW];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [beal_pc_b_probe] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[beal_pc_b_probe_cool; BEAL_PC_PROBE_LE_SUP_RIGHT];
    MATCH_MP_TAC BEAL_PC_B_PROBE_BD_OF_LE THEN EXISTS_TAC `P:beal_probe` THEN
    ASM_SMT_TAC[beal_pc_b_probe_cool; BEAL_PC_B_PROBE_RAW_COOL_LE]]);;

let BEAL_PC_B_PROBE_COOL_LE = prove
 (`!(L:beal_series) si X P t.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> beal_pc_probe_le (beal_pc_b_probe_cool L si X P t) P`,
  ASM_SMT_TAC[beal_pc_b_probe_cool; BEAL_PC_B_PROBE_RAW_COOL_LE]);;

(* the cooling for 0 <= t, by the operations of probes (without typing) *)
let BEAL_PC_B_PROBE_RAW_COOL = prove
 (`!(L:beal_series) si X P t.
        &0 <= t
        ==> beal_pc_b_probe_cool L si X P t =
            beal_pc_probe_sup
              (beal_pc_probe_shift L si X P (--(beal_cone_up t)))
              (beal_pc_probe_tap L si X (vec 0))`,
  SIMP_TAC[beal_pc_b_probe_cool; REAL_ARITH `&0 <= t ==> max t (&0) = t`]);;

let BEAL_PC_B_PROBE_COOL_BOT = prove
 (`!(L:beal_series) si X t.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_pc_b_probe_cool L si X (beal_pc_b_probe_bot L si X) t =
            beal_pc_b_probe_bot L si X`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_LE_BOT; BEAL_PC_B_PROBE_COOL; BEAL_PC_B_PROBE_BOT;
    BEAL_PC_B_PROBE_COOL_LE]);;

let BEAL_PC_B_PROBE_COOL_SUP = prove
 (`!(L:beal_series) si X P Q t.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_pc_b_probe_cool L si X (beal_pc_probe_sup P Q) t =
            beal_pc_probe_sup (beal_pc_b_probe_cool L si X P t)
                              (beal_pc_b_probe_cool L si X Q t)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_pc_b_probe_cool;
    BEAL_PC_PROBE_SHIFT_SUP; BEAL_PC_B_PROBE_RAW; beal_pc_probe_sup;
    FUN_EQ_THM] THEN
  CONV_TAC TAUT);;

(* The cooling of a finite sup (beal_pc_groups X for d = {}); proved by      *)
(* BEAL_PC_B_PROBE_THROUGH_SUP                                               *)
let BEAL_PC_B_PROBE_COOL_FINSET_SUP = prove
 (`!(L:beal_series) si X (d:B->bool) p t.
        beal_pc_series L /\ beal_pc_groups X /\ FINITE d /\
        (!j. j IN d ==> beal_pc_b_probe L si X (p j))
        ==> beal_pc_b_probe_cool L si X (beal_pc_b_probe_fsup L si X d p) t =
            beal_pc_b_probe_fsup L si X d
              (\j. beal_pc_b_probe_cool L si X (p j) t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `d:B->bool`;
    `p:B->beal_probe`;
    `\P:beal_probe. beal_pc_b_probe_cool (L:beal_series) si X P t`;
    `beal_pc_probe_sup:beal_probe->beal_probe->beal_probe`;
    `beal_pc_b_probe_bot (L:beal_series) si X`;
    `\e:B->bool. beal_pc_b_probe_fsup (L:beal_series) si X e
                   (\j. beal_pc_b_probe_cool L si X (p j) t)`]
   BEAL_PC_B_PROBE_THROUGH_SUP) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_COOL_SUP; BEAL_PC_B_PROBE_COOL_BOT;
    BEAL_PC_B_PROBE_FSUP_EMPTY; BEAL_PC_B_PROBE_FSUP_INSERT]);;

let BEAL_PC_B_PROBE_COOL_PULL = prove
 (`!(L:beal_series) si X Y F' f t.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_b_probe L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_b_probe_cool L si X
              (beal_pc_b_probe_pull L si X Y F' f) t =
            beal_pc_b_probe_pull L si X Y
              (beal_pc_b_probe_cool L si Y F' t) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  REWRITE_TAC[beal_pc_b_probe_cool; beal_pc_b_probe_pull] THEN
  ABBREV_TAC `u:real^2 = beal_cone_up (max t (&0))` THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SHIFT_PULL; VECTOR_ADD_LID; BEAL_PC_PROBE_SHIFT;
    BEAL_PC_PROBE_PULL_SUP; BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_PULL_TAP] THEN
  MP_TAC(SPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `beal_pc_probe_shift (L:beal_series) si Y F' (--u)`;
    `f:I->idx->idx`; `--u:real^2`; `vec 0:real^2`] BEAL_PC_PROBE_PULL_RAISE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_TEMP_NEG; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO;
     BEAL_PC_PROBE_SHIFT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[beal_pc_probe_sup; FUN_EQ_THM]);;

let BEAL_PC_B_PROBE_SHIFT_COOL = prove
 (`!(L:beal_series) si X P t.
        beal_pc_series L /\ beal_pc_b_probe L si X P /\ &0 <= t
        ==> beal_pc_probe_shift L si X (beal_pc_b_probe_cool L si X P t)
                                (beal_cone_up t) =
            beal_pc_probe_sup P (beal_pc_probe_tap L si X (beal_cone_up t))`,
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_GROUPS; BEAL_PC_B_PROBE_RAW;
    BEAL_PC_B_PROBE_RAW_COOL; BEAL_PC_PROBE_SHIFT_SUP; BEAL_PC_PROBE_SHIFT;
    BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SHIFT_SHIFT; BEAL_PC_PROBE_SHIFT_TAP;
    VECTOR_ADD_LINV; VECTOR_ADD_LID; BEAL_PC_PROBE_SHIFT_ZERO]);;

let BEAL_PC_B_PROBE_DEFECT_UP = prove
 (`!(L:beal_series) si X P t.
        beal_pc_series L /\ beal_pc_b_probe L si X P /\ &0 <= t
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_defect L si X P
                 (beal_pc_probe_tap L si X (beal_cone_up t)))
              (beal_pc_b_probe_scale (FST L) si
                 (beal_pc_b_probe_cap L si X
                    (beal_pc_b_probe_cool L si X P t)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PC_B_PROBE_SHIFT_COOL; beal_pc_probe_defect] THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_b_probe_cool (L:beal_series) si X P t`;
                `beal_cone_up t`] BEAL_PC_PROBE_LEN_SHIFT) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_b_probe_cool (L:beal_series) si X P t`]
               BEAL_PC_B_PROBE_SCALE_CAP) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_COOL; BEAL_PC_B_PROBE_RAW] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
