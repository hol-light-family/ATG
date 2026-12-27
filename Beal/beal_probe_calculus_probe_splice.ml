(* ========================================================================= *)
(* Patching and splicing probes over a bisection; surgery (in the internal   *)
(* model of the probe calculus). The file defines nothing.                   *)
(*                                                                           *)
(* The theorems (BEAL_PCI_PROBE_...): _PATCH_LE, _RES_PATCH, _LEN_PATCH,     *)
(* _RES_PATCH_BISECT, _RES_SURJECTIVE, _SPLICE, _SURGERY, _RES_INF.          *)
(*                                                                           *)
(* Encoding: the general rules are in the head comment of                    *)
(* Beal/beal_probe_calculus_raw_probes.ml; sectors, restrictions and the     *)
(* internal lattice operations as in                                         *)
(* Beal/beal_probe_calculus_probe_angular.ml.                                *)
(* - THE ORDER OF THE SECTORS OF beal_pci_probe_patch. The patch of P, a     *)
(*   probe on si, with Q, a probe on sj, is                                  *)
(*   beal_pci_probe_patch u L si sj X P Q, a probe on sj (the sector of P    *)
(*   first). In this file P is a probe on the SUBSECTOR sj and Q one on si,  *)
(*   so the patch is beal_pci_probe_patch u L sj si X P Q, a probe on si,    *)
(*   with beal_cone_sector_le sj si.                                         *)
(* - The inf is the INTERNAL beal_pci_probe_inf u L si X P Q (the patch at   *)
(*   equal sectors); for probes it is the predicate of                       *)
(*   beal_pc_probe_inf X P Q (BEAL_PCI_PROBE_INF_PRED), which is how the     *)
(*   law BEAL_PC_PROBE_RES_INF follows.                                      *)
(* - An existential probe carries its typing inside the existential          *)
(*   (BEAL_PCI_PROBE_RES_SURJECTIVE, _SPLICE, _SURGERY).                     *)
(* - BEAL_PCI_PROBE_RES_SURJECTIVE is proved without beal_pc_series (u,L).   *)
(* - BEAL_PCI_PROBE_SURGERY is stated in the form of the choice in the       *)
(*   definition of beal_pci_probe_focus                                      *)
(*   (Beal/beal_probe_calculus_probe_focus.ml), so that the typing of the    *)
(*   focus and its restriction laws follow from it by the choice operator    *)
(*   (they are proved there from this theorem).                              *)
(*                                                                           *)
(* Proofs. BEAL_PCI_PROBE_PATCH_LE from BEAL_PCI_WORLD_HAS_PATCH at the      *)
(* value 0; _RES_PATCH by extensionality (BEAL_PCI_PROBE_EXT) from           *)
(* BEAL_PCI_WORLD_HAS_RES, _HAS_PATCH, _HAS_INF; _LEN_PATCH from             *)
(* BEAL_PCI_PROBE_LEN_ASK_ADD_TR and _LEN_SUP_ADD_LEN_INF after the ask      *)
(* along the identity is identified with the sup of P and the restriction    *)
(* of Q; _RES_PATCH_BISECT from BEAL_PCI_PROBE_EQ_OF_LEN and _LEN_BISECT;    *)
(* _SPLICE from _RES_SURJECTIVE, _RES_PATCH and _RES_PATCH_BISECT; _SURGERY  *)
(* by BEAL_CONE_SECTOR_SUBSECTOR_INDUCTION with the induction statement      *)
(* quantified over Q; _RES_INF from _SURGERY and BEAL_PCI_PROBE_LE_OF_RES.   *)
(* The asymptotic arithmetic of _LEN_PATCH and _RES_PATCH_BISECT is by       *)
(* BEAL_ASYM_CANON_ARITH_TAC.                                                *)
(* Lemmas: BEAL_PCI_SPLICE_HAS_FACTS (a value that a probe has is a typed    *)
(* value of a world of the series: the normalization, for                    *)
(* beal_pci_world_has), BEAL_PCI_SPLICE_VAL_SUB_ZERO (x - 0 = x on typed     *)
(* values), BEAL_PCI_SPLICE_INF_EQ_LEFT (the internal inf of P and Q is P if *)
(* P is below Q).                                                            *)
(* Inputs: Beal/beal_probe_calculus_probe_angular.ml.                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 13 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_angular.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The theorems. In BEAL_PCI_PROBE_PATCH_LE .. _RES_PATCH_BISECT and         *)
(* _SURGERY P is a probe on the SUBSECTOR sj and Q one on si; the patch is   *)
(* beal_pci_probe_patch u L sj si X P Q (the sector of P first), a probe on  *)
(* si.                                                                       *)
(* ------------------------------------------------------------------------- *)

(* Lemma: beal_pci_world_has W P x makes W a world of the series and x a     *)
(* typed value in the carriers (the normalization of probes)                 *)
let BEAL_PCI_SPLICE_HAS_FACTS = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P W x.
        beal_pci_probe u L si X P /\ beal_pci_world_has W P x
        ==> beal_pci_world u L W /\
            beal_pc_val (\i. group_carrier (X i)) x /\
            beal_pci_world_typed u L W si x`,
  REWRITE_TAC[beal_pci_world_has; BEAL_PCI_PROBE_NORMAL]);;

(* Lemma: x - 0 = x for a value in the carriers *)
let BEAL_PCI_SPLICE_VAL_SUB_ZERO = prove
 (`!(X:I->(idx)group) (x:I->S->idx).
        beal_pc_val (\i. group_carrier (X i)) x
        ==> beal_pc_val_sub X x (beal_pc_val_zero X) = x`,
  SIMP_TAC[beal_pc_val; beal_pc_val_sub; beal_pc_val_zero; FUN_EQ_THM;
    GROUP_INV_ID; GROUP_MUL_RID]);;

let BEAL_PCI_PROBE_PATCH_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_le (beal_pci_probe_patch u L sj si X P Q) Q`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_LE_IFF; BEAL_PCI_SPLICE_HAS_FACTS;
    BEAL_PCI_WORLD_HAS_PATCH; BEAL_PCI_SPLICE_VAL_SUB_ZERO;
    BEAL_PCI_WORLD_HAS_ZERO]);;

(* The inf is the internal beal_pci_probe_inf, at the sector sj *)
let BEAL_PCI_PROBE_RES_PATCH = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_patch u L sj si X P Q) sj =
            beal_pci_probe_inf u L sj X P
              (beal_pci_probe_res u L si X Q sj)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `sj:beal_sector`; `X:I->(idx)group`;
    `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X
       (beal_pci_probe_patch u L sj si X P Q) sj`;
    `beal_pci_probe_inf (u:(I)net) (L:I->beal_pm) sj X P
       (beal_pci_probe_res u L si X Q sj)`] BEAL_PCI_PROBE_EXT) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_INF; BEAL_PCI_PROBE_PATCH;
    BEAL_PCI_WORLD_HAS_RES; BEAL_PCI_WORLD_HAS_PATCH;
    BEAL_PCI_WORLD_HAS_INF] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_TYPED_SUB; BEAL_PCI_WORLD_HAS_TYPED]);;

let BEAL_PCI_PROBE_LEN_PATCH = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si
        ==> beal_asym_eq u
              (beal_pci_probe_len u L si X
                 (beal_pci_probe_patch u L sj si X P Q))
              (\i. beal_pci_probe_len u L si X Q i -
                   beal_pci_probe_len u L sj X
                     (beal_pci_probe_res u L si X Q sj) i +
                   beal_pci_probe_len u L sj X
                     (beal_pci_probe_res u L si X
                        (beal_pci_probe_patch u L sj si X P Q) sj) i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_probe_ask (u:(I)net) (L:I->beal_pm) sj si X X P Q (\i x. x) =
    beal_pci_probe_sup u L sj X P (beal_pci_probe_res u L si X Q sj)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_EXT; BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_ASK;
     BEAL_PCI_WORLD_HAS_RES; BEAL_PCI_WORLD_HAS_ASK_ID;
     BEAL_PCI_WORLD_HAS_SUP; BEAL_PCI_PROBE_RES; GROUP_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `sj:beal_sector`; `si:beal_sector`;
    `X:I->(idx)group`; `X:I->(idx)group`; `P:beal_probe`; `Q:beal_probe`;
    `(\i x. x):I->idx->idx`] BEAL_PCI_PROBE_LEN_ASK_ADD_TR) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `sj:beal_sector`; `X:I->(idx)group`;
    `P:beal_probe`;
    `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X Q sj`]
   BEAL_PCI_PROBE_LEN_SUP_ADD_LEN_INF) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_RES_PATCH; GSYM beal_pci_probe_patch;
    BEAL_PCI_PROBE_RES; GROUP_HOMOMORPHISM_ID] THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_CANON_ARITH_TAC [] []);;

(* Patching on one half of a bisection does not change the other half *)
let BEAL_PCI_PROBE_RES_PATCH_BISECT = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_bisect si sj sk
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_patch u L sj si X P Q) sk =
            beal_pci_probe_res u L si X Q sk`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_EQ_OF_LEN THEN MAP_EVERY EXISTS_TAC [`u:(I)net`;
    `L:I->beal_pm`; `sk:beal_sector`; `X:I->(idx)group`] THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_PATCH] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_PROBE_RES_MONO; BEAL_PCI_PROBE_PATCH_LE;
      BEAL_PCI_PROBE_PATCH; BEAL_CONE_SECTOR_BISECT_LEFT_LE;
        BEAL_CONE_SECTOR_BISECT_RIGHT_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_LEN_PATCH) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `sj:beal_sector`;
    `sk:beal_sector`; `X:I->(idx)group`;
    `beal_pci_probe_patch (u:(I)net) (L:I->beal_pm) sj si X P Q`]
   BEAL_PCI_PROBE_LEN_BISECT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `sj:beal_sector`;
    `sk:beal_sector`; `X:I->(idx)group`; `Q:beal_probe`]
   BEAL_PCI_PROBE_LEN_BISECT) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_PATCH; BEAL_CONE_SECTOR_BISECT_LEFT_LE] THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_CANON_ARITH_TAC [] []);;

(* Every probe on a subsector is a restriction. Proved with the witness      *)
(* beal_pci_probe_mk u L si X (beal_pci_probe_rep u L sj X P)                *)
(* (BEAL_PCI_PROBE_MK_RES, BEAL_PCI_PROBE_MK_REP).                           *)
let BEAL_PCI_PROBE_RES_SURJECTIVE = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P.
        beal_pci_probe u L sj X P /\ beal_cone_sector_le sj si
        ==> ?R. beal_pci_probe u L si X R /\
                beal_pci_probe_res u L si X R sj = P`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_MK; BEAL_PCI_PROBE_REP; BEAL_PCI_PROBE_MK_RES;
    BEAL_PCI_PROBE_MK_REP]);;

(* Lemma: the internal inf of P and Q is P if P is below Q *)
let BEAL_PCI_SPLICE_INF_EQ_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe_le P Q
        ==> beal_pci_probe_inf u L si X P Q = P`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_LE_ANTISYM; BEAL_PCI_PROBE_INF_LE_LEFT;
    BEAL_PCI_PROBE_LE_INF; BEAL_PCI_PROBE_LE_REFL]);;

(* Two probes on the halves of a bisection are the restrictions of one       *)
(* probe                                                                     *)
let BEAL_PCI_PROBE_SPLICE = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L sk X Q /\
        beal_cone_sector_bisect si sj sk
        ==> ?R. beal_pci_probe u L si X R /\
                beal_pci_probe_res u L si X R sj = P /\
                beal_pci_probe_res u L si X R sk = Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_sector_le sj si /\ beal_cone_sector_le sk si /\
    beal_cone_sector_bisect si sk sj`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_CONE_SECTOR_BISECT_RIGHT_LE;
                  BEAL_CONE_SECTOR_BISECT_SYMM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_RES_SURJECTIVE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `sk:beal_sector`;
    `X:I->(idx)group`; `Q:beal_probe`] BEAL_PCI_PROBE_RES_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q':beal_probe` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `P':beal_probe` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
  ABBREV_TAC
   `S' = beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X P' Q'` THEN
  ABBREV_TAC
   `M = beal_pci_probe_patch (u:(I)net) (L:I->beal_pm) sk si X
          (beal_pci_probe_res u L si X Q' sk) S'` THEN
  EXISTS_TAC
   `beal_pci_probe_patch (u:(I)net) (L:I->beal_pm) sj si X
      (beal_pci_probe_res u L si X P' sj) M` THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_PATCH; BEAL_PCI_PROBE_RES_PATCH;
    BEAL_PCI_PROBE_RES_PATCH_BISECT; BEAL_PCI_SPLICE_INF_EQ_LEFT;
    BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_RES_MONO; BEAL_PCI_PROBE_SUP;
      BEAL_PCI_PROBE_LE_SUP_LEFT; BEAL_PCI_PROBE_LE_SUP_RIGHT]);;

(* Surgery on an arbitrary subsector (P on sj, Q on si: a probe on si that   *)
(* restricts to P on sj and agrees with Q on every subsector of si apart     *)
(* from sj). beal_pci_probe_focus is the choice from this theorem.           *)
let BEAL_PCI_PROBE_SURGERY = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L sj X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si
        ==> ?R. beal_pci_probe u L si X R /\
                beal_pci_probe_res u L si X R sj = P /\
                !sk. beal_cone_sector_le sk si /\ beal_cone_sector_apart sj sk
                     ==> beal_pci_probe_res u L si X R sk =
                         beal_pci_probe_res u L si X Q sk`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X Q` THEN
  SPEC_TAC(`Q:beal_probe`,`Q:beal_probe`) THEN
  UNDISCH_TAC `beal_cone_sector_le sj si` THEN
  SPEC_TAC(`si:beal_sector`,`si:beal_sector`) THEN
  MATCH_MP_TAC BEAL_CONE_SECTOR_SUBSECTOR_INDUCTION THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_RES_SELF; BEAL_CONE_SECTOR_APART_SYMM;
      BEAL_CONE_SECTOR_APART_NOT_LE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN X_GEN_TAC `Q:beal_probe` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X Q si'`) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_RES] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:beal_probe` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `si':beal_sector`;
    `sk:beal_sector`; `X:I->(idx)group`; `R:beal_probe`;
    `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X Q sk`]
   BEAL_PCI_PROBE_SPLICE) THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_RES_RES;
    BEAL_CONE_SECTOR_BISECT_LEFT_LE; BEAL_CONE_SECTOR_BISECT_RIGHT_LE]);;

(* The internal inf, on the left at si, on the right at sj *)
let BEAL_PCI_PROBE_RES_INF = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X (beal_pci_probe_inf u L si X P Q) sj =
            beal_pci_probe_inf u L sj X (beal_pci_probe_res u L si X P sj)
                                        (beal_pci_probe_res u L si X Q sj)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `N = beal_pci_probe_inf (u:(I)net) (L:I->beal_pm) si X P Q` THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X N /\
    beal_pci_probe_le N P /\ beal_pci_probe_le N Q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_INF; BEAL_PCI_PROBE_INF_LE_LEFT;
     BEAL_PCI_PROBE_INF_LE_RIGHT];
    ALL_TAC] THEN
  ABBREV_TAC
   `N' = beal_pci_probe_inf (u:(I)net) (L:I->beal_pm) sj X
           (beal_pci_probe_res u L si X P sj)
           (beal_pci_probe_res u L si X Q sj)` THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) sj X N' /\
    beal_pci_probe_le N' (beal_pci_probe_res u L si X P sj) /\
    beal_pci_probe_le N' (beal_pci_probe_res u L si X Q sj)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_INF; BEAL_PCI_PROBE_INF_LE_LEFT;
     BEAL_PCI_PROBE_INF_LE_RIGHT; BEAL_PCI_PROBE_RES];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_LE_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_LE_INF; BEAL_PCI_PROBE_RES;
     BEAL_PCI_PROBE_RES_MONO];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_SURGERY; BEAL_PCI_PROBE_RES_MONO;
    BEAL_PCI_PROBE_LE_INF; BEAL_PCI_PROBE_LE_OF_RES]);;

type_invention_error := false;;
