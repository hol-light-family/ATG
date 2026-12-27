(* ========================================================================= *)
(* The probe calculus: laws of the restriction of probes to subsectors.      *)
(*                                                                           *)
(* This file defines nothing.                                                *)
(*                                                                           *)
(* The 11 theorems: BEAL_PCI_PROBE_RES_SELF, _RES_RES, _RES_MONO,            *)
(* _RES_TAP_SEQ, _RES_TAP, _DEFECT_RES_LE, _RES_SUP, _RES_SHIFT_SEQ,         *)
(* _RES_SHIFT, _RES_ASK, _RES_PULL.                                          *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; asymptotic        *)
(* quantities are representatives I->real with beal_asym_eq u,               *)
(* beal_asym_le u) are in the header of                                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - sj <= si for sectors is beal_cone_sector_le sj si; the restriction to   *)
(*   sj of a probe P on si is beal_pci_probe_res u L si X P sj (a probe on   *)
(*   sj).                                                                    *)
(* - The sup of probes on si is the INTERNAL                                 *)
(*   beal_pci_probe_sup u L si X P Q (ask along the identity), and the       *)
(*   defect is beal_pci_probe_defect (defined with it). For probes the       *)
(*   internal sup is the sup of predicates (BEAL_PCI_PROBE_SUP_PRED of       *)
(*   Beal/beal_probe_calculus_probe_lattice.ml), which is how the public     *)
(*   laws BEAL_PC_PROBE_RES_SUP, BEAL_PC_PROBE_DEFECT_RES_LE follow.         *)
(* - Typing in the statements: beal_pc_series (u,L) where a proof below      *)
(*   needs it; beal_pci_probe u L si X P for every probe; beal_pc_groups X   *)
(*   where no probe on X is given; !i. group_homomorphism (X i,Y i) (f i)    *)
(*   for additive maps.                                                      *)
(* - Every statement is an equation or an order between probes (normalized   *)
(*   predicates): no junk case arises.                                       *)
(* - BEAL_PCI_PROBE_RES_SELF, _RES_RES, _RES_MONO have no hypothesis         *)
(*   beal_pc_series (u,L) (proved without).                                  *)
(* - BEAL_PCI_PROBE_RES_ASK is stated for the two probes at the same sector  *)
(*   on each side: beal_pci_probe_ask u L si si on the left,                 *)
(*   beal_pci_probe_ask u L sj sj on the right.                              *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_tap.ml.                            *)
(* Proofs. BEAL_PCI_PROBE_DEFECT_RES_LE: BEAL_PCI_PROBE_MK_SURJECTIVE,       *)
(* BEAL_PCI_PROBE_MK_RES, BEAL_PCI_PROBE_DEFECT_MK at the smaller sector,    *)
(* and BEAL_PCI_CTX_INC_LE_DEFECT at beal_pci_raw_port X q sj (sj the        *)
(* smaller sector), typed on the larger sector by BEAL_CONE_ENV_TYPED_MONO.  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_tap.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The theorems (P, Q probes on si; sj <= si is beal_cone_sector_le sj si).  *)
(* ------------------------------------------------------------------------- *)

(* From BEAL_PCI_PROBE_MK_REP *)
let BEAL_PCI_PROBE_RES_SELF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pci_probe u L si X P
        ==> beal_pci_probe_res u L si X P si = P`,
  REWRITE_TAC[beal_pci_probe_res; BEAL_PCI_PROBE_MK_REP]);;

(* From BEAL_PCI_PROBE_MK_RES *)
let BEAL_PCI_PROBE_RES_RES = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P.
        beal_pci_probe u L si X P /\
        beal_cone_sector_le sj si /\ beal_cone_sector_le sk sj
        ==> beal_pci_probe_res u L sj X (beal_pci_probe_res u L si X P sj) sk =
            beal_pci_probe_res u L si X P sk`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_MK_SURJECTIVE; BEAL_CONE_SECTOR_LE_TRANS;
    BEAL_PCI_PROBE_MK_RES]);;

(* From BEAL_PCI_WORLD_HAS_RES *)
let BEAL_PCI_PROBE_RES_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si /\ beal_pci_probe_le P Q
        ==> beal_pci_probe_le (beal_pci_probe_res u L si X P sj)
                              (beal_pci_probe_res u L si X Q sj)`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_LE_IFF; BEAL_PCI_WORLD_HAS_RES]);;

(* BEAL_PCI_PROBE_MK_RES of the raw tap *)
let BEAL_PCI_PROBE_RES_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X s.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X (beal_pci_probe_tap_seq u L si X s) sj =
            beal_pci_probe_tap_seq u L sj X s`,
  ASM_SMT_TAC[beal_pci_probe_tap_seq; BEAL_PCI_PROBE_MK_RES;
    BEAL_PCI_RAW_TAP]);;

(* From BEAL_PCI_PROBE_RES_TAP_SEQ *)
let BEAL_PCI_PROBE_RES_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X (beal_pci_probe_tap u L si X a) sj =
            beal_pci_probe_tap u L sj X a`,
  REWRITE_TAC[beal_pci_probe_tap; BEAL_PCI_PROBE_RES_TAP_SEQ]);;

(* From BEAL_PCI_PROBE_DEFECT_MK and BEAL_PCI_CTX_INC_LE_DEFECT *)
let BEAL_PCI_PROBE_DEFECT_RES_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si
        ==> beal_asym_le u
              (beal_pci_probe_defect u L sj X
                 (beal_pci_probe_res u L si X P sj)
                 (beal_pci_probe_res u L si X Q sj))
              (beal_pci_probe_defect u L si X P Q)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X Q` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:beal_pci_raw` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PCI_PROBE_MK_SURJECTIVE) THEN
  UNDISCH_TAC `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X P` THEN
  DISCH_THEN(X_CHOOSE_THEN `p:beal_pci_raw` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PCI_PROBE_MK_SURJECTIVE) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_MK_RES] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_raw_port (X:I->(idx)group) (q:beal_pci_raw) sj`;
                 `p:beal_pci_raw`; `q:beal_pci_raw`; `\i:I. ixfst`]
        BEAL_PCI_CTX_INC_LE_DEFECT) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_PORT; BEAL_PCI_RAW_SUPPLIES_PORT;
               TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[BEAL_PCI_RAW_TYPED_PORT; beal_pci_ctx_typed; EVENTUALLY_MONO;
    BEAL_CONE_ENV_TYPED_MONO; BEAL_ASYM_LE_TRANS; beal_asym_eq;
      BEAL_PCI_PROBE_DEFECT_MK]);;

(* The sup is the internal beal_pci_probe_sup, on the left at si, on the     *)
(* right at sj. From BEAL_PCI_WORLD_HAS_RES and BEAL_PCI_WORLD_HAS_SUP.      *)
let BEAL_PCI_PROBE_RES_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X (beal_pci_probe_sup u L si X P Q) sj =
            beal_pci_probe_sup u L sj X (beal_pci_probe_res u L si X P sj)
                                        (beal_pci_probe_res u L si X Q sj)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_EXT THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_SUP; BEAL_PCI_WORLD_HAS_RES;
    BEAL_PCI_WORLD_HAS_SUP]);;

(* From BEAL_PCI_PROBE_MK_SHIFT and BEAL_PCI_PROBE_MK_RES *)
let BEAL_PCI_PROBE_RES_SHIFT_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P s.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_shift_seq u L si X P s) sj =
            beal_pci_probe_shift_seq u L sj X
              (beal_pci_probe_res u L si X P sj) s`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_MK_SURJECTIVE; BEAL_PCI_PROBE_MK_SHIFT;
    BEAL_PCI_PROBE_MK_RES; BEAL_PCI_RAW_SHIFT]);;

(* From BEAL_PCI_PROBE_RES_SHIFT_SEQ *)
let BEAL_PCI_PROBE_RES_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X (beal_pci_probe_shift u L si X P a) sj =
            beal_pci_probe_shift u L sj X (beal_pci_probe_res u L si X P sj) a`,
  REWRITE_TAC[beal_pci_probe_shift; BEAL_PCI_PROBE_RES_SHIFT_SEQ]);;

(* P a probe on X, Q a probe on Y, f i a homomorphism from X i to Y i; both  *)
(* asks have their two probes at the same sector. From                       *)
(* BEAL_PCI_WORLD_HAS_RES, BEAL_PCI_WORLD_HAS_ASK and                        *)
(* BEAL_PCI_WORLD_TYPED_SEND.                                                *)
let BEAL_PCI_PROBE_RES_ASK = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X Y P Q f.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_ask u L si si X Y P Q f) sj =
            beal_pci_probe_ask u L sj sj X Y
              (beal_pci_probe_res u L si X P sj)
              (beal_pci_probe_res u L si Y Q sj) f`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_EXT; BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_ASK;
    BEAL_PCI_WORLD_HAS_RES; BEAL_PCI_WORLD_HAS_ASK; BEAL_CONE_SECTOR_LE_REFL;
    BEAL_PCI_WORLD_TYPED_SEND]);;

(* Q a probe on Y. From BEAL_PCI_PROBE_RES_ASK and BEAL_PCI_PROBE_RES_TAP. *)
let BEAL_PCI_PROBE_RES_PULL = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X Y Q a f.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_pull u L si X Y Q a f) sj =
            beal_pci_probe_pull u L sj X Y
              (beal_pci_probe_res u L si Y Q sj) a f`,
  ASM_SMT_TAC[beal_pci_probe_pull; BEAL_PCI_PROBE_RES_ASK; BEAL_PCI_PROBE_TAP;
    BEAL_PCI_PROBE_RES_TAP]);;

type_invention_error := false;;
