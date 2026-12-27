(* ========================================================================= *)
(* AN EXACT SECTOR TAP OF A VALUE THAT IS TYPED ON THE TESTING SECTOR IS A   *)
(* LITERAL TAP.                                                              *)
(* For a value x typed on beal_cut_j c the supply                            *)
(* beal_pc_world_has_tap_mod L k W c d 0 x is the tap of x at the site       *)
(* beal_cone_up d, beal_pc_world_at L W (beal_cone_up d) x                   *)
(* (BEAL_PC_WORLD_HAS_TAP_MOD_AT_EXACT, BEAL_PC_WORLD_HAS_TAP_MOD_IFF_AT).   *)
(*                                                                           *)
(* Encoding (as Beal/beal_sector_tap_basic.ml and                            *)
(* Beal/beal_sector_tap_exact.ml).                                           *)
(* - The number field is k:K ring with number_field k; a value is            *)
(*   x:I->beal_pc_samples->K with values in                                  *)
(*   ring_carrier (ring_of_integers k); typed on the testing sector is       *)
(*   beal_pc_world_typed L W (beal_cut_j c) x and the tap at the site is     *)
(*   beal_pc_world_at L W (beal_cone_up d) x (both polymorphic in the type   *)
(*   of the values; not normalized).                                         *)
(* - beal_pc_world_has_tap_mod is normalized (it gives the world and the     *)
(*   typing of x): BEAL_PC_WORLD_HAS_TAP_MOD_AT_EXACT has neither as a       *)
(*   hypothesis; in the equivalence BEAL_PC_WORLD_HAS_TAP_MOD_IFF_AT both    *)
(*   are hypotheses, because the right side does not give them.              *)
(* Inputs: Beal/beal_sector_tap_exact.ml,                                    *)
(* Beal/beal_sector_tap_interpolation.ml (not used by the proofs),           *)
(* Beal/beal_sector_tap_box.ml (BEAL_STAP_EVENTUALLY_INJ_ON_MOD_O),          *)
(* Beal/beal_probe_calculus_identities.ml (BEAL_PC_WORLD_TYPED_FINITE).      *)
(* Proofs. BEAL_PC_WORLD_HAS_TAP_MOD_AT_EXACT: moduli m i on which           *)
(* beal_residue_mod_o_map k (m i) is injective on the finite range of x i    *)
(* (BEAL_STAP_EVENTUALLY_INJ_ON_MOD_O with BEAL_STAP_MOD_MAP_EQ), then       *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT, BEAL_PC_WORLD_AT_OF_MASK,           *)
(* BEAL_PC_WORLD_TYPED_FINITE, BEAL_PC_WORLD_AT_OF_FACTORS.                  *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_IFF_AT: from BEAL_PC_WORLD_HAS_TAP_MOD_AT_EXACT *)
(* and BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT.                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_exact.ml";;
needs "Beal/beal_sector_tap_interpolation.ml";;
needs "Beal/beal_sector_tap_box.ml";;
needs "Beal/beal_probe_calculus_identities.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Exact taps of values typed on the testing sector.                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_WORLD_HAS_TAP_MOD_AT_EXACT = prove
 (`!(L:beal_series) (k:K ring) W c d x.
        beal_pc_series L /\ number_field k /\
        beal_pc_world_has_tap_mod L k W c d 0 x /\
        beal_pc_world_typed L W (beal_cut_j c) x
        ==> beal_pc_world_at L W (beal_cone_up d) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_WORLD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_VAL) THEN
  SUBGOAL_THEN
   `?m:I->num.
        !i. ~(m i = 0) /\
            (FINITE (IMAGE ((x:I->beal_pc_samples->K) i) (:beal_pc_samples))
             ==> !w v. beal_residue_mod_o_map k (m i) (x i w) =
                       beal_residue_mod_o_map k (m i) (x i v)
                       ==> x i w = x i v)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:I` THEN
    ASM_CASES_TAC
     `FINITE (IMAGE ((x:I->beal_pc_samples->K) i) (:beal_pc_samples))` THENL
     [MP_TAC(ISPECL
       [`k:K ring`;
        `IMAGE ((x:I->beal_pc_samples->K) i) (:beal_pc_samples)`]
       BEAL_STAP_EVENTUALLY_INJ_ON_MOD_O) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EVENTUALLY_SEQUENTIALLY] THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
      ASM_SMT_TAC[FUN_IN_IMAGE];
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `W:beal_pc_world`; `c:beal_cut`; `d:real`;
    `x:I->beal_pc_samples->K`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) (m i))`;
    `\i:I. beal_stap_mod_map (k:K ring) (m i)`]
   BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; BEAL_STAP_MOD_MAP_ADDITIVE;
    BEAL_STAP_MOD_RING_GROUPS] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `beal_cut_i c`; `beal_cut_j c`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) (m i))`;
    `vec 0:real^2`; `beal_cone_up d`;
    `\(i:I) (w:beal_pc_samples). beal_stap_mod_map (k:K ring) (m i) (x i w)`]
   BEAL_PC_WORLD_AT_OF_MASK) THEN
  ASM_SIMP_TAC[BEAL_CUT_LE; BEAL_STAP_MOD_RING_GROUPS] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `beal_cone_up d`;
    `\(i:I) (w:beal_pc_samples). beal_stap_mod_map (k:K ring) (m i) (x i w)`;
    `x:I->beal_pc_samples->K`] BEAL_PC_WORLD_AT_OF_FACTORS) THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_TYPED_FINITE; EVENTUALLY_MONO; BEAL_STAP_MOD_MAP_EQ]);;

(* The equivalence (the world W and the typing of x are hypotheses: the      *)
(* right side does not give them)                                            *)
let BEAL_PC_WORLD_HAS_TAP_MOD_IFF_AT = prove
 (`!(L:beal_series) (k:K ring) W c d x.
        beal_pc_series L /\ number_field k /\ beal_pc_world L W /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed L W (beal_cut_j c) x /\
        beal_pc_world_at L W (vec 0) x
        ==> (beal_pc_world_has_tap_mod L k W c d 0 x <=>
             beal_pc_world_at L W (beal_cone_up d) x)`,
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_AT_EXACT; BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT;
    NUMBER_FIELD_IMP_FIELD; BEAL_CONE_TEMP_UP; BEAL_PC_WORLD_TYPED_MONO;
    BEAL_CUT_LE]);;

type_invention_error := false;;
