(* ========================================================================= *)
(* Residue probes, that is probes with values in the finite ring O_K / N of  *)
(* the integers of a number field K modulo N; the supply of the residue of   *)
(* an integral world value by such a probe (beal_pc_world_has_residue), its  *)
(* additive calculus, probes that are stable under multiplication by scalars *)
(* (beal_pc_probe_scalar_stable), and the passage from sector taps           *)
(* (beal_pc_world_has_tap_mod) to residues. The file lives in the directory  *)
(* of the probe calculus but is ABOVE its interface: only public constants   *)
(* beal_pc_...                                                               *)
(*                                                                           *)
(*   beal_pc_world_has_residue k N W P x   the residue probe P supplies the  *)
(*                                         residue of x                      *)
(*                                         (x:I->beal_pc_samples->K)         *)
(*   beal_pc_probe_scalar_stable L si k N P                                  *)
(*                                         the residue probe P is stable     *)
(*                                         under the multiplication by every *)
(*                                         scalar of O_K / N                 *)
(* Theorems: BEAL_PC_PROBE_SCALAR_STABLE_FOCUS;                              *)
(* BEAL_PC_WORLD_HAS_RESIDUE_ADD, _NEG, _SUB, _SMUL, _ZERO, _SUM,            *)
(* _MUL_VEC, _FOCUS;                                                         *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_HAS_RESIDUE, _HAS_RESIDUE_EXACT.                *)
(*                                                                           *)
(* Encoding (Beal/beal_sector_tap_definitions.ml,                            *)
(* Beal/beal_sector_tap_basic.ml and the support file                        *)
(* Beal/beal_sector_tap_support_mod_o.ml have the details).                  *)
(* - K is k:K ring with number_field k; N is not zero: ~(N = 0). A residue   *)
(*   probe on the sector si is a probe P with                                *)
(*     beal_pc_probe L si (\i. ring_additive_group (beal_stap_mod_ring k N)) *)
(*                  P                                                        *)
(*   (the residue ring on codes; ONE family for all files). An integral      *)
(*   world value is x:I->beal_pc_samples->K with                             *)
(*   !i w. x i w IN ring_carrier (ring_of_integers k); its residue is        *)
(*   \i w. beal_stap_mod_map k N (x i w); the ring operations on values are  *)
(*   those of k, pointwise.                                                  *)
(* - beal_pc_world_has_residue k N W P x is beal_pc_world_has W P of the     *)
(*   reduced value. It takes k and N and not the series. It is NOT           *)
(*   normalized in x: it says nothing about x i w outside the ring of        *)
(*   integers. So a statement that uses that beal_stap_mod_map k N is a ring *)
(*   homomorphism (BEAL_PC_WORLD_HAS_RESIDUE_ADD, _NEG, _SUB, _SMUL, the     *)
(*   sums, _MUL_VEC) has the typing of its values as hypotheses; the world   *)
(*   and the typing of the reduced value follow from a hypothesis            *)
(*   beal_pc_world_has_residue because a probe is normalized                 *)
(*   (BEAL_PC_PROBE_NORMAL).                                                 *)
(* - beal_pc_probe_scalar_stable: the multiplication by a scalar c is        *)
(*   \i. ring_mul (beal_stap_mod_ring k N) c, for c in the carrier of the    *)
(*   ring; the pull of a probe P for Y along f is                            *)
(*   beal_pc_probe_pull L si X Y P (vec 0) f (here X = Y); the order of      *)
(*   probes is beal_pc_probe_le P Q. It takes the series and the sector,     *)
(*   then k and N.                                                           *)
(* - Sectors are si, sj; that sj is below si is beal_cone_sector_le sj si;   *)
(*   the focus to si of a probe P on sj is                                   *)
(*   beal_pc_probe_focus L sj X P si (vec 0); a cut c has the sectors        *)
(*   beal_cut_i c, beal_cut_j c.                                             *)
(* - BEAL_PC_WORLD_HAS_RESIDUE_MUL_VEC: the matrix is M:C->B->K, the columns *)
(*   are a finite set J:B->bool, the vector value is                         *)
(*   z:I->beal_pc_samples->B->K (Beal/beal_probe_calculus_tap_matrix.ml);    *)
(*   that an entry is not zero is ~(M a j = ring_0 k).                       *)
(* - BEAL_PC_WORLD_HAS_RESIDUE_SUM (as BEAL_PC_WORLD_HAS_TAP_MOD_SUM in      *)
(*   Beal/beal_sector_tap_basic.ml): the index set s is a finite set of any  *)
(*   type B; because s may be empty the world is a hypothesis. The same in   *)
(*   BEAL_PC_WORLD_HAS_RESIDUE_ZERO and _MUL_VEC.                            *)
(* - BEAL_PC_WORLD_HAS_RESIDUE_FOCUS has not the typing of x in the ring of  *)
(*   integers.                                                               *)
(* Inputs: Beal/beal_sector_tap_basic.ml (it loads the definitions of sector *)
(* taps, the residue ring on codes and the public laws of the probe          *)
(* calculus).                                                                *)
(* Proofs: from the definitions, the statements                              *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_DVD, _HAS_TAP_MOD_SEND_MOD of                   *)
(* Beal/beal_sector_tap_basic.ml and the probe laws                          *)
(* BEAL_PC_WORLD_HAS_CONST, _HAS_ADD, _HAS_NEG, _HAS_SUM, _HAS_PULL,         *)
(* _HAS_RES, BEAL_PC_PROBE_RES_FOCUS, _PULL_FOCUS, _FOCUS_MONO.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The two definitions.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The residue probe P supplies the residue of x *)
let beal_pc_world_has_residue = new_definition
 `beal_pc_world_has_residue (k:K ring) (N:num) (W:beal_pc_world)
                            (P:beal_probe) (x:I->beal_pc_samples->K) <=>
    beal_pc_world_has W P (\i w. beal_stap_mod_map k N (x i w))`;;

(* The residue probe P is stable under the multiplication by every scalar    *)
(* of O_K / N                                                                *)
let beal_pc_probe_scalar_stable = new_definition
 `beal_pc_probe_scalar_stable (L:beal_series) (si:beal_sector) (k:K ring)
                              (N:num) (P:beal_probe) <=>
    !c. c IN ring_carrier (beal_stap_mod_ring k N)
        ==> beal_pc_probe_le
              (beal_pc_probe_pull L si
                 (\i. ring_additive_group (beal_stap_mod_ring k N))
                 (\i. ring_additive_group (beal_stap_mod_ring k N))
                 P (vec 0) (\i. ring_mul (beal_stap_mod_ring k N) c))
              P`;;

(* Scalar stability passes to the focus (P a probe on sj) *)
let BEAL_PC_PROBE_SCALAR_STABLE_FOCUS = prove
 (`!(L:beal_series) (k:K ring) (N:num) si sj P.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_probe L sj
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        beal_pc_probe_scalar_stable L sj k N P /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_scalar_stable L si k N
              (beal_pc_probe_focus L sj
                 (\i. ring_additive_group (beal_stap_mod_ring k N))
                 P si (vec 0))`,
  ASM_SIMP_TAC[beal_pc_probe_scalar_stable; BEAL_STAP_MOD_RING_GROUPS; RING_MUL;
    RING_MUL_RZERO; RING_MUL_RNEG; RING_ADD_LDISTRIB; group_homomorphism;
    RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; BEAL_PC_PROBE_PULL_FOCUS;
    BEAL_PC_PROBE_FOCUS_MONO; BEAL_PC_PROBE_PULL]);;

(* ------------------------------------------------------------------------- *)
(* The additive calculus of residues.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_WORLD_HAS_RESIDUE_ZERO = prove
 (`!(L:beal_series) (k:K ring) (N:num) W si P.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_world L W /\
        beal_pc_probe L si
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P
        ==> beal_pc_world_has_residue k N W P (\i w. ring_0 k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_world_has_residue] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONST THEN
  ASM_SMT_TAC[RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN; RING_0;
    RING_OF_INTEGERS]);;

(* Sums (the typing of x and y is a hypothesis) *)
let BEAL_PC_WORLD_HAS_RESIDUE_ADD = prove
 (`!(L:beal_series) (k:K ring) (N:num) W si P x y.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_probe L si
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        (!i w. y i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_has_residue k N W P x /\
        beal_pc_world_has_residue k N W P y
        ==> beal_pc_world_has_residue k N W P
              (\i w. ring_add k (x i w) (y i w))`,
  REWRITE_TAC[beal_pc_world_has_residue] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) N)`;
    `P:beal_probe`;
    `\(i:I) (w:beal_pc_samples). beal_stap_mod_map (k:K ring) N (x i w)`;
    `\(i:I) (w:beal_pc_samples). beal_stap_mod_map (k:K ring) N (y i w)`]
   BEAL_PC_WORLD_HAS_ADD) THEN
  ASM_REWRITE_TAC[beal_pc_val_add; RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_STAP_MOD_MAP; RING_HOMOMORPHISM_ADD;
    RING_OF_INTEGERS]);;

let BEAL_PC_WORLD_HAS_RESIDUE_NEG = prove
 (`!(L:beal_series) (k:K ring) (N:num) W si P x.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_probe L si
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_has_residue k N W P x
        ==> beal_pc_world_has_residue k N W P (\i w. ring_neg k (x i w))`,
  REWRITE_TAC[beal_pc_world_has_residue] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) N)`;
    `P:beal_probe`;
    `\(i:I) (w:beal_pc_samples). beal_stap_mod_map (k:K ring) N (x i w)`]
   BEAL_PC_WORLD_HAS_NEG) THEN
  ASM_REWRITE_TAC[beal_pc_val_neg; RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[FUN_EQ_THM; BEAL_STAP_MOD_MAP; RING_HOMOMORPHISM_NEG;
    RING_OF_INTEGERS]);;

let BEAL_PC_WORLD_HAS_RESIDUE_SUB = prove
 (`!(L:beal_series) (k:K ring) (N:num) W si P x y.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_probe L si
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        (!i w. y i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_has_residue k N W P x /\
        beal_pc_world_has_residue k N W P y
        ==> beal_pc_world_has_residue k N W P
              (\i w. ring_sub k (x i w) (y i w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_RESIDUE_ADD THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `si:beal_sector`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_NEG; RING_OF_INTEGERS];
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_RESIDUE_NEG]]);;

(* Multiples by an integer a of k *)
let BEAL_PC_WORLD_HAS_RESIDUE_SMUL = prove
 (`!(L:beal_series) (k:K ring) (N:num) W si P x a.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_probe L si
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        beal_pc_probe_scalar_stable L si k N P /\
        a IN ring_carrier (ring_of_integers k) /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_has_residue k N W P x
        ==> beal_pc_world_has_residue k N W P (\i w. ring_mul k a (x i w))`,
  REWRITE_TAC[beal_pc_world_has_residue; beal_pc_probe_scalar_stable] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `beal_stap_mod_map (k:K ring) N a`) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_LE_IFF; BEAL_STAP_MOD_MAP_IN] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`W:beal_pc_world`;
    `\(i:I) (w:beal_pc_samples). beal_stap_mod_map (k:K ring) N (x i w)`]) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) N)`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) N)`;
    `P:beal_probe`; `vec 0:real^2`;
    `\i:I. ring_mul (beal_stap_mod_ring (k:K ring) N)
                    (beal_stap_mod_map k N a)`;
    `\(i:I) (w:beal_pc_samples). beal_stap_mod_map (k:K ring) N (x i w)`]
   BEAL_PC_WORLD_HAS_PULL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_PROBE_GROUPS; RING_MUL; RING_MUL_RZERO; RING_MUL_RNEG;
      RING_ADD_LDISTRIB; group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
      FORALL_IN_IMAGE; BEAL_STAP_MOD_MAP_IN];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_STAP_MOD_MAP; RING_HOMOMORPHISM_MUL;
    RING_OF_INTEGERS]);;

(* Finite sums (for s = {} the sum is zero and the world is needed)          *)
let BEAL_PC_WORLD_HAS_RESIDUE_SUM = prove
 (`!(L:beal_series) (k:K ring) (N:num) W si P (s:B->bool) x.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_world L W /\
        beal_pc_probe L si
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        FINITE s /\
        (!j i w. j IN s ==> x j i w IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN s ==> beal_pc_world_has_residue k N W P (x j))
        ==> beal_pc_world_has_residue k N W P
              (\i w. ring_sum k s (\j. x j i w))`,
  REWRITE_TAC[beal_pc_world_has_residue] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) N)`;
    `P:beal_probe`; `s:B->bool`;
    `\(j:B) (i:I) (w:beal_pc_samples).
        beal_stap_mod_map (k:K ring) N (x j i w)`]
   BEAL_PC_WORLD_HAS_SUM) THEN
  ASM_SIMP_TAC[beal_pc_val_sum; GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `N:num`] BEAL_STAP_MOD_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (INST_TYPE [`:K`,`:A`; `:idx`,`:B`; `:B`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  ASM_SMT_TAC[o_DEF; RING_SUM_RING_OF_INTEGERS]);;

(* The row a of a matrix M of integers of k applied to a vector value z (J   *)
(* is the set of the columns)                                                *)
let BEAL_PC_WORLD_HAS_RESIDUE_MUL_VEC = prove
 (`!(L:beal_series) (k:K ring) (N:num) W si P (J:B->bool) (M:C->B->K)
    (z:I->beal_pc_samples->B->K) (a:C).
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_world L W /\
        beal_pc_probe L si
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        beal_pc_probe_scalar_stable L si k N P /\
        FINITE J /\
        (!j. j IN J ==> M a j IN ring_carrier (ring_of_integers k)) /\
        (!i w j. j IN J ==> z i w j IN ring_carrier (ring_of_integers k)) /\
        (!j. j IN J /\ ~(M a j = ring_0 k)
             ==> beal_pc_world_has_residue k N W P (\i w. z i w j))
        ==> beal_pc_world_has_residue k N W P
              (\i w. ring_sum k J (\j. ring_mul k (M a j) (z i w j)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_RESIDUE_SUM THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `si:beal_sector`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  X_GEN_TAC `j:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(M:C->B->K) a j = ring_0 k` THENL
   [SUBGOAL_THEN
     `(\(i:I) (w:beal_pc_samples).
          ring_mul (k:K ring) ((M:C->B->K) a j) (z i w j)) =
      (\i w. ring_0 k)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_MUL_LZERO; RING_OF_INTEGERS];
      ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_RESIDUE_ZERO]];
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_RESIDUE_SMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Focus, and the passage from sector taps to residues.                      *)
(* ------------------------------------------------------------------------- *)

(* Focus (P a probe on sj; proved without the typing of x in the ring of     *)
(* integers)                                                                 *)
let BEAL_PC_WORLD_HAS_RESIDUE_FOCUS = prove
 (`!(L:beal_series) (k:K ring) (N:num) W si sj P x.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_probe L sj
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        beal_cone_sector_le sj si /\
        beal_pc_world_typed L W sj x
        ==> (beal_pc_world_has_residue k N W
               (beal_pc_probe_focus L sj
                  (\i. ring_additive_group (beal_stap_mod_ring k N))
                  P si (vec 0)) x <=>
             beal_pc_world_has_residue k N W P x)`,
  REWRITE_TAC[beal_pc_world_has_residue] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`; `sj:beal_sector`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) N)`;
    `beal_pc_probe_focus (L:beal_series) sj
       (\i. ring_additive_group (beal_stap_mod_ring (k:K ring) N))
       P si (vec 0)`;
    `\(i:I) (w:beal_pc_samples). beal_stap_mod_map (k:K ring) N (x i w)`]
   BEAL_PC_WORLD_HAS_RES) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_FOCUS; BEAL_PC_PROBE_RES_FOCUS;
    BEAL_PC_WORLD_TYPED_MAP]);;

(* From a sector tap to a residue (P a probe on beal_cut_j c) *)
let BEAL_PC_WORLD_HAS_TAP_MOD_HAS_RESIDUE = prove
 (`!(L:beal_series) (k:K ring) (N:num) W c d (m:num) P x.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_probe L (beal_cut_j c)
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        beal_pc_world_has_tap_mod L k W c d m x /\
        N divides m /\
        beal_pc_probe_le P
          (beal_pc_probe_tap L (beal_cut_j c)
             (\i. ring_additive_group (beal_stap_mod_ring k N))
             (beal_cone_up d))
        ==> beal_pc_world_has_residue k N W
              (beal_pc_probe_focus L (beal_cut_j c)
                 (\i. ring_additive_group (beal_stap_mod_ring k N))
                 P (beal_cut_i c) (vec 0)) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_world_has_residue] THEN
  SUBGOAL_THEN
   `beal_pc_groups (\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_STAP_MOD_RING_GROUPS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_MONO; BEAL_PC_WORLD_HAS_TAP_MOD_SEND_MOD;
    BEAL_PC_WORLD_HAS_TAP_MOD_DVD; NUMBER_FIELD_IMP_FIELD; beal_pc_probe_mask;
    BEAL_PC_PROBE_FOCUS_MONO; BEAL_PC_PROBE_TAP; BEAL_CUT_LE]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_HAS_RESIDUE_EXACT = prove
 (`!(L:beal_series) (k:K ring) (N:num) W c d P x.
        beal_pc_series L /\ number_field k /\ ~(N = 0) /\
        beal_pc_probe L (beal_cut_j c)
          (\i. ring_additive_group (beal_stap_mod_ring k N)) P /\
        beal_pc_world_has_tap_mod L k W c d 0 x /\
        beal_pc_probe_le P
          (beal_pc_probe_tap L (beal_cut_j c)
             (\i. ring_additive_group (beal_stap_mod_ring k N))
             (beal_cone_up d))
        ==> beal_pc_world_has_residue k N W
              (beal_pc_probe_focus L (beal_cut_j c)
                 (\i. ring_additive_group (beal_stap_mod_ring k N))
                 P (beal_cut_i c) (vec 0)) x`,
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_HAS_RESIDUE; DIVIDES_0]);;

type_invention_error := false;;
