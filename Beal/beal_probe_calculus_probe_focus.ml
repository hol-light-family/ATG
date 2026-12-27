(* ========================================================================= *)
(* Probe calculus: the focus of a probe of a subsector into a sector (a      *)
(* choice from the theorem BEAL_PCI_PROBE_SURGERY) and masks.                *)
(*                                                                           *)
(*   beal_pci_probe_focus u L sj X P si a   the focus into si of P on sj,    *)
(*                                          with the tap at a outside        *)
(*   beal_pci_probe_mask u L si X sj a b    the focus on si of the tap at b  *)
(*                                          on sj, with the tap at a outside *)
(*                                                                           *)
(* The theorems (BEAL_PCI_PROBE_...):                                        *)
(*   _RES_FOCUS, _RES_FOCUS_APART, _RES_FOCUS_MID                            *)
(*                               the restrictions of a focus                 *)
(*   _EQ_FOCUS                   the focus is determined by its restrictions *)
(*   _FOCUS_SELF, _FOCUS_FOCUS, _FOCUS_TAP                                   *)
(*   _DEFECT_FOCUS, _CAP_FOCUS   defect and cap                              *)
(*   _FOCUS_MONO, _FOCUS_LE_IFF  the order                                   *)
(*   _FOCUS_SUP, _FOCUS_RAISE    sup and taps                                *)
(*   _SHIFT_FOCUS, _PULL_FOCUS   shift and pull                              *)
(*   _MASK_SELF, _RES_MASK, _RES_MASK_APART, _MASK_MONO, _TAP_LE_MASK,       *)
(*   _MASK_LE_TAP, _SHIFT_MASK   masks                                       *)
(* The typing of focus and mask, BEAL_PCI_PROBE_FOCUS and                    *)
(* BEAL_PCI_PROBE_MASK (a probe on si for EVERY pair of sectors: when        *)
(* beal_cone_sector_le sj si fails the focus is the tap at a), and the lemma *)
(* beal_pci_probe_focus_spec (for beal_cone_sector_le sj si the focus has    *)
(* the property of the choice) are proved from BEAL_PCI_PROBE_SURGERY of     *)
(* Beal/beal_probe_calculus_probe_splice.ml: the typing of the focus rests   *)
(* on it.                                                                    *)
(*                                                                           *)
(* Encoding: the general rules are in the header of                          *)
(* Beal/beal_probe_calculus_raw_probes.ml; sectors, restrictions and the     *)
(* internal lattice operations as in                                         *)
(* Beal/beal_probe_calculus_probe_angular.ml.                                *)
(* - THE ORDER OF THE SECTORS. The focus into si of a probe P on sj is       *)
(*   beal_pci_probe_focus u L sj X P si a (the sector of P first, then the   *)
(*   sector of the result); the mask on si is                                *)
(*   beal_pci_probe_mask u L si X sj a b (the sector of the result first);   *)
(*   the restriction to sj of P on si is beal_pci_probe_res u L si X P sj. A *)
(*   swap of si and sj typechecks: only the hypotheses                       *)
(*   beal_cone_sector_le sj si and the typing of the probes fix the roles.   *)
(* - beal_pci_probe_focus is the choice (the HOL choice operator) of a probe *)
(*   with the property of BEAL_PCI_PROBE_SURGERY, and the tap at a when the  *)
(*   sector condition fails.                                                 *)
(* - sup, defect, cap, the order are the INTERNAL ones                       *)
(*   (beal_pci_probe_sup u L si X P Q, beal_pci_probe_defect,                *)
(*   beal_pci_probe_cap, beal_pci_probe_le); the public laws of              *)
(*   Beal/beal_probe_calculus_reading_laws_b.ml follow with the bridges      *)
(*   BEAL_PCI_PROBE_SUP_PRED, BEAL_PCI_PROBE_INF_PRED. The public            *)
(*   beal_pc_probe_mask unfolds to the internal mask (focus of the tap).     *)
(* - r in the sector si is r IN beal_cone_sector_set si; sites add as        *)
(*   vectors (a + b).                                                        *)
(* - BEAL_PCI_PROBE_EQ_FOCUS, _FOCUS_LE_IFF: P on sj and Q on si, both       *)
(*   typed.                                                                  *)
(* - BEAL_PCI_PROBE_FOCUS_RAISE: the tap on the left is on si, on the right  *)
(*   on sj; the sups are at si and at sj.                                    *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_splice.ml,                         *)
(* Beal/beal_probe_calculus_probe_pull.ml.                                   *)
(*                                                                           *)
(* Proofs. BEAL_PCI_PROBE_RES_FOCUS and _RES_FOCUS_APART are the property of *)
(* the choice (the second with BEAL_PCI_PROBE_RES_TAP); _EQ_FOCUS follows    *)
(* from them and BEAL_PCI_PROBE_EQ_OF_RES. BEAL_PCI_PROBE_RES_FOCUS_MID,     *)
(* _FOCUS_FOCUS, _FOCUS_TAP, _FOCUS_SUP, _SHIFT_FOCUS, _PULL_FOCUS,          *)
(* _FOCUS_RAISE follow from BEAL_PCI_PROBE_EQ_FOCUS with the laws of the     *)
(* restriction (BEAL_PCI_PROBE_RES_RES, _RES_SUP, _RES_SHIFT, _RES_PULL,     *)
(* _RES_TAP) and BEAL_PCI_PROBE_SHIFT_TAP, _PULL_TAP,                        *)
(* _TAP_MONO; BEAL_PCI_PROBE_DEFECT_FOCUS from BEAL_PCI_PROBE_DEFECT_LOCAL;  *)
(* _FOCUS_MONO from _DEFECT_FOCUS and BEAL_PCI_PROBE_DEFECT_EQ_ZERO;         *)
(* _FOCUS_LE_IFF from BEAL_PCI_PROBE_RES_MONO and _LE_OF_RES; _CAP_FOCUS     *)
(* from _FOCUS_TAP, BEAL_PCI_PROBE_DEFECT_SUB_DEFECT and _DEFECT_FOCUS (one  *)
(* step of asymptotic arithmetic, by BEAL_ASYM_CANON_ARITH_TAC). The         *)
(* theorems on masks follow from those on the focus, applied to a tap.       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_splice.ml";;
needs "Beal/beal_probe_calculus_probe_pull.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Focus and masks: the definitions.                                         *)
(* ------------------------------------------------------------------------- *)

(* The focus into si of P, a probe on sj: the choice of                      *)
(* BEAL_PCI_PROBE_SURGERY for P and the tap at a when                        *)
(* beal_cone_sector_le sj si, and the tap at a otherwise                     *)
let beal_pci_probe_focus = new_definition
 `beal_pci_probe_focus (u:(I)net) (L:I->beal_pm) (sj:beal_sector)
                      (X:I->(idx)group) (P:beal_probe)
                      (si:beal_sector) (a:real^2) =
    if beal_cone_sector_le sj si
    then @R. beal_pci_probe u L si X R /\
             beal_pci_probe_res u L si X R sj = P /\
             !sk. beal_cone_sector_le sk si /\ beal_cone_sector_apart sj sk
                  ==> beal_pci_probe_res u L si X R sk =
                      beal_pci_probe_res u L si X
                        (beal_pci_probe_tap u L si X a) sk
    else beal_pci_probe_tap u L si X a`;;

(* The mask: the focus on si of the tap at b on sj *)
let beal_pci_probe_mask = new_definition
 `beal_pci_probe_mask (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                     (X:I->(idx)group) (sj:beal_sector)
                     (a:real^2) (b:real^2) =
    beal_pci_probe_focus u L sj X (beal_pci_probe_tap u L sj X b) si a`;;

(* ------------------------------------------------------------------------- *)
(* The choice of the focus and the typing of focus and mask, from            *)
(* BEAL_PCI_PROBE_SURGERY (Beal/beal_probe_calculus_probe_splice.ml).        *)
(* ------------------------------------------------------------------------- *)

(* For beal_cone_sector_le sj si the focus has the property of the choice *)
let beal_pci_probe_focus_spec = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L sj X P /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe u L si X (beal_pci_probe_focus u L sj X P si a) /\
            beal_pci_probe_res u L si X
              (beal_pci_probe_focus u L sj X P si a) sj = P /\
            (!sk. beal_cone_sector_le sk si /\ beal_cone_sector_apart sj sk
                  ==> beal_pci_probe_res u L si X
                        (beal_pci_probe_focus u L sj X P si a) sk =
                      beal_pci_probe_res u L si X
                        (beal_pci_probe_tap u L si X a) sk)`,
  ASM_SMT_TAC[beal_pci_probe_focus; BEAL_PCI_PROBE_SURGERY; BEAL_PCI_PROBE_TAP;
    BEAL_PCI_PROBE_GROUPS]);;

(* The focus is a probe on si, for EVERY pair of sectors (when               *)
(* beal_cone_sector_le sj si fails the focus is the tap at a)                *)
let BEAL_PCI_PROBE_FOCUS = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L sj X P
        ==> beal_pci_probe u L si X (beal_pci_probe_focus u L sj X P si a)`,
  ASM_SMT_TAC[beal_pci_probe_focus_spec; beal_pci_probe_focus;
    BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_GROUPS]);;

(* The mask is a probe on si *)
let BEAL_PCI_PROBE_MASK = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_probe u L si X (beal_pci_probe_mask u L si X sj a b)`,
  ASM_SIMP_TAC[beal_pci_probe_mask; BEAL_PCI_PROBE_FOCUS; BEAL_PCI_PROBE_TAP]);;

(* ------------------------------------------------------------------------- *)
(* The theorems on the focus. The focus into si of P on sj is                *)
(* beal_pci_probe_focus u L sj X P si a (the sector of P first).             *)
(* ------------------------------------------------------------------------- *)

(* The property of the choice *)
let BEAL_PCI_PROBE_RES_FOCUS = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L sj X P /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_focus u L sj X P si a) sj = P`,
  SIMP_TAC[beal_pci_probe_focus_spec]);;

(* The property of the choice, and BEAL_PCI_PROBE_RES_TAP *)
let BEAL_PCI_PROBE_RES_FOCUS_APART = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L sj X P /\
        beal_cone_sector_le sj si /\ beal_cone_sector_le sk si /\
        beal_cone_sector_apart sj sk
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_focus u L sj X P si a) sk =
            beal_pci_probe_tap u L sk X a`,
  ASM_SMT_TAC[beal_pci_probe_focus_spec; BEAL_PCI_PROBE_RES_TAP;
    BEAL_PCI_PROBE_GROUPS]);;

(* From BEAL_PCI_PROBE_RES_SELF and beal_pci_probe_focus_spec *)
let BEAL_PCI_PROBE_FOCUS_SELF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> beal_pci_probe_focus u L si X P si a = P`,
  ASM_SMT_TAC[beal_pci_probe_focus_spec; BEAL_CONE_SECTOR_LE_REFL;
    BEAL_PCI_PROBE_RES_SELF]);;

(* The focus is determined by its restrictions (P on sj, Q on si) *)
let BEAL_PCI_PROBE_EQ_FOCUS = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si /\
        beal_pci_probe_res u L si X Q sj = P /\
        (!sk. beal_cone_sector_le sk si /\ beal_cone_sector_apart sj sk
              ==> beal_pci_probe_res u L si X Q sk =
                  beal_pci_probe_tap u L sk X a)
        ==> Q = beal_pci_probe_focus u L sj X P si a`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_EQ_OF_RES; BEAL_PCI_PROBE_FOCUS;
    BEAL_PCI_PROBE_RES_FOCUS; BEAL_PCI_PROBE_RES_FOCUS_APART]);;

(* sj below sk below si *)
let BEAL_PCI_PROBE_RES_FOCUS_MID = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L sj X P /\
        beal_cone_sector_le sk si /\ beal_cone_sector_le sj sk
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_focus u L sj X P si a) sk =
            beal_pci_probe_focus u L sj X P sk a`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_LE_TRANS; BEAL_PCI_PROBE_FOCUS;
    BEAL_PCI_PROBE_EQ_FOCUS; BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_RES_RES;
    BEAL_PCI_PROBE_RES_FOCUS; BEAL_PCI_PROBE_RES_FOCUS_APART]);;

(* P on sk; sk below sj below si *)
let BEAL_PCI_PROBE_FOCUS_FOCUS = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L sk X P /\
        beal_cone_sector_le sk sj /\ beal_cone_sector_le sj si
        ==> beal_pci_probe_focus u L sj X
              (beal_pci_probe_focus u L sk X P sj a) si a =
            beal_pci_probe_focus u L sk X P si a`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_EQ_FOCUS; BEAL_CONE_SECTOR_LE_TRANS;
    BEAL_PCI_PROBE_FOCUS; BEAL_PCI_PROBE_RES_FOCUS_MID;
    BEAL_PCI_PROBE_RES_FOCUS_APART; BEAL_CONE_SECTOR_APART_MONO;
    BEAL_CONE_SECTOR_LE_REFL]);;

let BEAL_PCI_PROBE_DEFECT_FOCUS = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L sj X Q /\
        beal_cone_sector_le sj si
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_focus u L sj X P si a)
                 (beal_pci_probe_focus u L sj X Q si a))
              (beal_pci_probe_defect u L sj X P Q)`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_DEFECT_LOCAL; BEAL_PCI_PROBE_FOCUS;
    BEAL_PCI_PROBE_RES_FOCUS; BEAL_PCI_PROBE_RES_FOCUS_APART;
    BEAL_PCI_PROBE_LE_REFL]);;

(* From BEAL_PCI_PROBE_DEFECT_FOCUS, BEAL_PCI_PROBE_DEFECT_EQ_ZERO and the   *)
(* typing of the focus                                                       *)
let BEAL_PCI_PROBE_FOCUS_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L sj X Q /\
        beal_cone_sector_le sj si /\ beal_pci_probe_le P Q
        ==> beal_pci_probe_le (beal_pci_probe_focus u L sj X P si a)
                              (beal_pci_probe_focus u L sj X Q si a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_probe_focus (u:(I)net) (L:I->beal_pm) sj X P si a`;
                 `beal_pci_probe_focus (u:(I)net) (L:I->beal_pm) sj X Q si a`]
                BEAL_PCI_PROBE_DEFECT_EQ_ZERO) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_FOCUS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[BEAL_ASYM_EQ_TRANS; BEAL_PCI_PROBE_DEFECT_FOCUS;
    BEAL_PCI_PROBE_DEFECT_EQ_ZERO]);;

(* P on sj, Q on si *)
let BEAL_PCI_PROBE_FOCUS_LE_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si /\
        beal_pci_probe_le (beal_pci_probe_tap u L si X a) Q
        ==> (beal_pci_probe_le (beal_pci_probe_focus u L sj X P si a) Q <=>
             beal_pci_probe_le P (beal_pci_probe_res u L si X Q sj))`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_GROUPS; BEAL_PCI_PROBE_FOCUS;
    BEAL_PCI_PROBE_RES_MONO; BEAL_PCI_PROBE_RES_FOCUS; BEAL_PCI_PROBE_LE_OF_RES;
    BEAL_PCI_PROBE_RES_FOCUS_APART; BEAL_PCI_PROBE_TAP;
    BEAL_PCI_PROBE_RES_TAP]);;

let BEAL_PCI_PROBE_FOCUS_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_cone_sector_le sj si
        ==> beal_pci_probe_focus u L sj X (beal_pci_probe_tap u L sj X a) si a =
            beal_pci_probe_tap u L si X a`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_EQ_FOCUS; BEAL_PCI_PROBE_TAP;
    BEAL_PCI_PROBE_RES_TAP]);;

let BEAL_PCI_PROBE_CAP_FOCUS = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L sj X P /\
        beal_cone_sector_le sj si
        ==> beal_asym_eq u
              (beal_pci_probe_cap u L si X
                 (beal_pci_probe_focus u L sj X P si a) a)
              (beal_pci_probe_cap u L sj X P a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pci_probe_cap] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pci_probe_focus (u:(I)net) (L:I->beal_pm) sj X P si a`;
    `beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) si X a`]
   BEAL_PCI_PROBE_DEFECT_SUB_DEFECT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `sj:beal_sector`; `X:I->(idx)group`;
    `P:beal_probe`;
    `beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) sj X a`]
   BEAL_PCI_PROBE_DEFECT_SUB_DEFECT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `sj:beal_sector`;
    `X:I->(idx)group`; `P:beal_probe`;
    `beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) sj X a`; `a:real^2`]
   BEAL_PCI_PROBE_DEFECT_FOCUS) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `sj:beal_sector`;
    `X:I->(idx)group`;
    `beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) sj X a`; `P:beal_probe`;
    `a:real^2`]
   BEAL_PCI_PROBE_DEFECT_FOCUS) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_FOCUS; BEAL_PCI_PROBE_TAP;
               BEAL_PCI_PROBE_FOCUS_TAP; BEAL_PCI_PROBE_GROUPS] THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_CANON_ARITH_TAC [] []);;

(* The internal sup, on the left at sj, on the right at si *)
let BEAL_PCI_PROBE_FOCUS_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L sj X Q /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_focus u L sj X
              (beal_pci_probe_sup u L sj X P Q) si a =
            beal_pci_probe_sup u L si X
              (beal_pci_probe_focus u L sj X P si a)
              (beal_pci_probe_focus u L sj X Q si a)`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_EQ_FOCUS; BEAL_PCI_PROBE_SUP;
    BEAL_PCI_PROBE_FOCUS; BEAL_PCI_PROBE_RES_SUP; BEAL_PCI_PROBE_RES_FOCUS;
    BEAL_PCI_PROBE_RES_FOCUS_APART; BEAL_PCI_PROBE_SUP_IDEM]);;

let BEAL_PCI_PROBE_SHIFT_FOCUS = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P a b.
        beal_pc_series (u,L) /\ beal_pci_probe u L sj X P /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_shift u L si X
              (beal_pci_probe_focus u L sj X P si a) b =
            beal_pci_probe_focus u L sj X
              (beal_pci_probe_shift u L sj X P b) si (a + b)`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_GROUPS; BEAL_PCI_PROBE_EQ_FOCUS;
    BEAL_PCI_PROBE_SHIFT; BEAL_PCI_PROBE_FOCUS; BEAL_PCI_PROBE_RES_SHIFT;
    BEAL_PCI_PROBE_RES_FOCUS; BEAL_PCI_PROBE_RES_FOCUS_APART;
    BEAL_PCI_PROBE_SHIFT_TAP]);;

(* Q on sj; the f i are group homomorphisms from X i to Y i *)
let BEAL_PCI_PROBE_PULL_FOCUS = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X Y Q a f.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L sj Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_pull u L si X Y
              (beal_pci_probe_focus u L sj Y Q si a) a f =
            beal_pci_probe_focus u L sj X
              (beal_pci_probe_pull u L sj X Y Q a f) si a`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_GROUPS; BEAL_PCI_PROBE_EQ_FOCUS;
    BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_FOCUS; BEAL_PCI_PROBE_RES_PULL;
    BEAL_PCI_PROBE_RES_FOCUS; BEAL_PCI_PROBE_RES_FOCUS_APART;
    BEAL_PCI_PROBE_PULL_TAP]);;

(* The tap on the left is on si, on the right on sj; the sups are the        *)
(* internal ones, at si and at sj                                            *)
let BEAL_PCI_PROBE_FOCUS_RAISE = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P a b.
        beal_pc_series (u,L) /\ beal_pci_probe u L sj X P /\
        beal_cone_sector_le sj si /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pci_probe_sup u L si X
              (beal_pci_probe_focus u L sj X P si a)
              (beal_pci_probe_tap u L si X b) =
            beal_pci_probe_focus u L sj X
              (beal_pci_probe_sup u L sj X P (beal_pci_probe_tap u L sj X b))
              si b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_EQ_FOCUS THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_FOCUS;
    BEAL_PCI_PROBE_RES_SUP; BEAL_PCI_PROBE_RES_FOCUS; BEAL_PCI_PROBE_RES_TAP;
    BEAL_PCI_PROBE_RES_FOCUS_APART; beal_pci_probe_defect_sup_eq_right;
    BEAL_PCI_PROBE_TAP_MONO; beal_cone_sector_le; BEAL_PCI_PROBE_GROUPS]);;

(* ------------------------------------------------------------------------- *)
(* Masks. The mask on si is beal_pci_probe_mask u L si X sj a b, the focus   *)
(* on si of the tap at b on sj, with the tap at a outside.                   *)
(* ------------------------------------------------------------------------- *)

(* From BEAL_PCI_PROBE_FOCUS_SELF *)
let BEAL_PCI_PROBE_MASK_SELF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_probe_mask u L si X si a b = beal_pci_probe_tap u L si X b`,
  ASM_SIMP_TAC[beal_pci_probe_mask; BEAL_PCI_PROBE_FOCUS_SELF;
    BEAL_PCI_PROBE_TAP]);;

(* From BEAL_PCI_PROBE_RES_FOCUS *)
let BEAL_PCI_PROBE_RES_MASK = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_mask u L si X sj a b) sj =
            beal_pci_probe_tap u L sj X b`,
  ASM_SIMP_TAC[beal_pci_probe_mask; BEAL_PCI_PROBE_RES_FOCUS;
    BEAL_PCI_PROBE_TAP]);;

(* From BEAL_PCI_PROBE_RES_FOCUS_APART *)
let BEAL_PCI_PROBE_RES_MASK_APART = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_cone_sector_le sj si /\ beal_cone_sector_le sk si /\
        beal_cone_sector_apart sj sk
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_mask u L si X sj a b) sk =
            beal_pci_probe_tap u L sk X a`,
  ASM_SIMP_TAC[beal_pci_probe_mask; BEAL_PCI_PROBE_RES_FOCUS_APART;
    BEAL_PCI_PROBE_TAP]);;

(* From BEAL_PCI_PROBE_FOCUS_MONO and BEAL_PCI_PROBE_TAP_MONO *)
let BEAL_PCI_PROBE_MASK_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X a b c.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_cone_sector_le sj si /\
        (!r. r IN beal_cone_sector_set sj
             ==> beal_cone_temp r b <= beal_cone_temp r c)
        ==> beal_pci_probe_le (beal_pci_probe_mask u L si X sj a b)
                              (beal_pci_probe_mask u L si X sj a c)`,
  ASM_SIMP_TAC[beal_pci_probe_mask; BEAL_PCI_PROBE_FOCUS_MONO;
    BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_TAP_MONO]);;

let BEAL_PCI_PROBE_TAP_LE_MASK = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_cone_sector_le sj si /\
        (!r. r IN beal_cone_sector_set sj
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pci_probe_le (beal_pci_probe_tap u L si X a)
                              (beal_pci_probe_mask u L si X sj a b)`,
  ASM_SMT_TAC[beal_pci_probe_mask; BEAL_PCI_PROBE_FOCUS_MONO; BEAL_PCI_PROBE_TAP;
    BEAL_PCI_PROBE_TAP_MONO; BEAL_PCI_PROBE_FOCUS_TAP]);;

let BEAL_PCI_PROBE_MASK_LE_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_cone_sector_le sj si /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pci_probe_le (beal_pci_probe_mask u L si X sj a b)
                              (beal_pci_probe_tap u L si X b)`,
  ASM_SMT_TAC[beal_pci_probe_mask; BEAL_PCI_PROBE_FOCUS_LE_IFF;
    BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_TAP_MONO; BEAL_PCI_PROBE_RES_TAP]);;

(* From BEAL_PCI_PROBE_SHIFT_FOCUS and BEAL_PCI_PROBE_SHIFT_TAP *)
let BEAL_PCI_PROBE_SHIFT_MASK = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X a b c.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_cone_sector_le sj si
        ==> beal_pci_probe_shift u L si X
              (beal_pci_probe_mask u L si X sj a b) c =
            beal_pci_probe_mask u L si X sj (a + c) (b + c)`,
  ASM_SIMP_TAC[beal_pci_probe_mask; BEAL_PCI_PROBE_SHIFT_FOCUS;
    BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_SHIFT_TAP]);;

type_invention_error := false;;
