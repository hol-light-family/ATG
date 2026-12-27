(* ========================================================================= *)
(* The probe calculus: the values of masks (beal_pci_world_has).             *)
(*                                                                           *)
(* This file defines nothing.                                                *)
(*                                                                           *)
(* The 3 theorems:                                                           *)
(*   BEAL_PCI_WORLD_HAS_MASK_MAP          a family f of homomorphisms sends  *)
(*                                        a value of the mask on X to a      *)
(*                                        value of the mask on Y             *)
(*   BEAL_PCI_WORLD_HAS_MASK_OF_INJECTIVE the converse for an eventually     *)
(*                                        injective f                        *)
(*   BEAL_PCI_WORLD_HAS_MASK_PI           the mask on a product group, by    *)
(*                                        components                         *)
(*                                                                           *)
(* Encoding: the general rules are in the header of                          *)
(* Beal/beal_probe_calculus_raw_probes.ml; sectors, focus and masks as in    *)
(* Beal/beal_probe_calculus_probe_focus.ml (the mask on si with b on sj and  *)
(* a outside is beal_pci_probe_mask u L si X sj a b).                        *)
(* - x is a value of P in W: beal_pci_world_has W P x (it is P W x); the     *)
(*   image of x under f is \i w. f i (x i w).                                *)
(* - A family of homomorphisms from X i to Y i is f:I->idx->idx with         *)
(*   !i. group_homomorphism (X i,Y i) (f i); injective is relative to the    *)
(*   carriers of X i (Beal/beal_sector_tap_basic.ml applies                  *)
(*   BEAL_PC_WORLD_HAS_MASK_OF_INJECTIVE to a subgroup inclusion).           *)
(* - The index set of the product in BEAL_PCI_WORLD_HAS_MASK_PI is a finite  *)
(*   set J of idx: the product group is beal_ix_pi_group J (\j. Y j i), a    *)
(*   value has its values in ixpi J of the carriers, its component at j is   *)
(*   ixapp J (x i w) j.                                                      *)
(*                                                                           *)
(* The hypotheses on the world and on the values.                            *)
(* - BEAL_PCI_WORLD_HAS_MASK_PI: J may be EMPTY; then the conjunction over J *)
(*   is true, and the left side, a normalized probe, is false at a W that is *)
(*   not a world of the series and at a value outside the carriers. The      *)
(*   world and the typing of x are CONJUNCTS OF THE RIGHT SIDE (the form of  *)
(*   BEAL_PCI_WORLD_HAS_PI): the statement is unconditional in W and x, and  *)
(*   the public law BEAL_PC_WORLD_HAS_MASK_PI, which has them as hypotheses, *)
(*   follows by simplification. FINITE J.                                    *)
(* - BEAL_PCI_WORLD_HAS_MASK_OF_INJECTIVE: the typing of x is a hypothesis   *)
(*   (the other hypothesis types f o x only). BEAL_PCI_WORLD_HAS_MASK_MAP    *)
(*   needs neither world nor typing: the hypothesis beal_pci_world_has gives *)
(*   both.                                                                   *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_focus.ml. Used for the three       *)
(* public laws BEAL_PC_WORLD_HAS_MASK_... at the end of                      *)
(* Beal/beal_probe_calculus_reading_laws_b.ml.                               *)
(* Proofs. BEAL_PCI_WORLD_HAS_MASK_MAP: asking the mask on X for the mask on *)
(* Y along f is the mask on X (BEAL_PCI_PROBE_EQ_OF_RES, _RES_ASK,           *)
(* _RES_MASK, _PULL_TAP), then BEAL_PCI_WORLD_HAS_ASK.                       *)
(* BEAL_PCI_WORLD_HAS_MASK_OF_INJECTIVE: the key step is the lemma           *)
(* BEAL_PCI_MASKS_TAP_LE_ASK; the witness probe is the tap sequence of       *)
(* BEAL_PCI_WORLD_ADM_EXISTS_AT. BEAL_PCI_WORLD_HAS_MASK_PI: left to right   *)
(* BEAL_PCI_WORLD_HAS_MASK_MAP along the evaluation at j; right to left the  *)
(* value is the sum over J of its components placed at j                     *)
(* (BEAL_PCI_MASKS_SUM_SINGLE) and BEAL_PCI_WORLD_HAS_SUM; no case           *)
(* distinction at J = {}: the world conjunct of the right side gives         *)
(* BEAL_PCI_WORLD_HAS_SUM of the empty family.                               *)
(* Lemmas (5): BEAL_PCI_MASKS_FACTORS (an eventually injective map: x        *)
(* factors through f o x), BEAL_PCI_MASKS_TAP_LE_ASK,                        *)
(* BEAL_PCI_MASKS_HOM_APP and BEAL_PCI_MASKS_HOM_SINGLE (the evaluation at   *)
(* j and the element with one component, for beal_ix_pi_group),              *)
(* BEAL_PCI_MASKS_SUM_SINGLE.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 13 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_focus.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The theorems. The mask is beal_pci_probe_mask u L si X sj a b; x is a     *)
(* value of P in W: beal_pci_world_has W P x.                                *)
(* ------------------------------------------------------------------------- *)

(* A family f of homomorphisms sends a value of the mask on X to a value of  *)
(* the mask on Y (the hypothesis makes W a world and types x; f maps the     *)
(* carriers of X into those of Y)                                            *)
let BEAL_PCI_WORLD_HAS_MASK_MAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj X Y a b f x.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_pc_groups Y /\
        beal_cone_sector_le sj si /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pci_world_has W (beal_pci_probe_mask u L si X sj a b) x
        ==> beal_pci_world_has W (beal_pci_probe_mask u L si Y sj a b)
                               (\i w. f i (x i w))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `MX = beal_pci_probe_mask (u:(I)net) (L:I->beal_pm) si X sj a b` THEN
  ABBREV_TAC
   `MY = beal_pci_probe_mask (u:(I)net) (L:I->beal_pm) si Y sj a b` THEN
  SUBGOAL_THEN
   `beal_pci_probe_ask (u:(I)net) (L:I->beal_pm) si si X Y MX MY f = MX`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_PROBE_EQ_OF_RES THEN
    ASM_SMT_TAC[BEAL_PCI_PROBE_ASK; BEAL_PCI_PROBE_RES_ASK;
      BEAL_PCI_PROBE_RES_MASK; BEAL_PCI_PROBE_RES_MASK_APART;
      beal_pci_probe_pull; BEAL_PCI_PROBE_PULL_TAP; BEAL_PCI_PROBE_MASK];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_ASK; BEAL_CONE_SECTOR_LE_REFL;
    beal_pci_world_send; BEAL_PCI_PROBE_MASK]);;

(* Lemma: a value in the carriers factors through its image under a map      *)
(* that is eventually injective on the carriers (the hypothesis of           *)
(* BEAL_PCI_WORLD_AT_OF_FACTORS and BEAL_PCI_WORLD_TYPED_OF_FACTORS)         *)
let BEAL_PCI_MASKS_FACTORS = prove
 (`!(u:(I)net) (X:I->(idx)group) (f:I->idx->idx) (x:I->S->idx).
        eventually
         (\i. !y z. y IN group_carrier (X i) /\ z IN group_carrier (X i) /\
                    f i y = f i z ==> y = z) u /\
        beal_pc_val (\i. group_carrier (X i)) x
        ==> eventually
             (\i. !w v. f i (x i w) = f i (x i v) ==> x i w = x i v) u`,
  ASM_SMT_TAC[beal_pc_val; EVENTUALLY_MONO]);;

(* Lemma (the key step of BEAL_PCI_WORLD_HAS_MASK_OF_INJECTIVE): for an      *)
(* eventually injective f the tap at c lies below asking Q for the tap at c  *)
(* on the image                                                              *)
let BEAL_PCI_MASKS_TAP_LE_ASK = prove
 (`!(u:(I)net) (L:I->beal_pm) sk X Y Q c f.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_pc_groups Y /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        eventually
         (\i. !y z. y IN group_carrier (X i) /\ z IN group_carrier (X i) /\
                    f i y = f i z ==> y = z) u /\
        beal_pci_probe u L sk X Q
        ==> beal_pci_probe_le
              (beal_pci_probe_tap u L sk X c)
              (beal_pci_probe_ask u L sk sk X Y Q
                 (beal_pci_probe_tap u L sk Y c) f)`,
  ASM_SIMP_TAC[BEAL_PCI_PROBE_LE_IFF; BEAL_PCI_WORLD_HAS_ASK; BEAL_PCI_PROBE_TAP;
    BEAL_CONE_SECTOR_LE_REFL; BEAL_PCI_WORLD_HAS_TAP; beal_pci_world_send] THEN
  ASM_SMT_TAC[BEAL_PCI_SPLICE_HAS_FACTS; BEAL_PCI_WORLD_AT_OF_FACTORS;
    BEAL_PCI_MASKS_FACTORS]);;

(* The converse for an injective f (injective on the carriers, eventually;   *)
(* the typing of x is a hypothesis, the hypothesis on f o x types f o x      *)
(* only)                                                                     *)
let BEAL_PCI_WORLD_HAS_MASK_OF_INJECTIVE = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj X Y a b f x.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_pc_groups Y /\
        beal_cone_sector_le sj si /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        eventually
         (\i. !y z. y IN group_carrier (X i) /\ z IN group_carrier (X i) /\
                    f i y = f i z ==> y = z) u /\
        beal_pc_val (\i. group_carrier (X i)) x /\
        beal_pci_world_has W (beal_pci_probe_mask u L si Y sj a b)
                           (\i w. f i (x i w))
        ==> beal_pci_world_has W (beal_pci_probe_mask u L si X sj a b) x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `MY = beal_pci_probe_mask (u:(I)net) (L:I->beal_pm) si Y sj a b` THEN
  SUBGOAL_THEN `beal_pci_probe (u:(I)net) (L:I->beal_pm) si Y MY`
  ASSUME_TAC THENL
   [EXPAND_TAC "MY" THEN ASM_SIMP_TAC[BEAL_PCI_PROBE_MASK]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `x:beal_val`]
   BEAL_PCI_WORLD_ADM_EXISTS_AT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_pci_world_typed; BEAL_PCI_SPLICE_HAS_FACTS;
      BEAL_PCI_WORLD_TYPED_OF_FACTORS; BEAL_PCI_MASKS_FACTORS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:I->real`) THEN
  ABBREV_TAC
   `P = beal_pci_probe_tap_seq (u:(I)net) (L:I->beal_pm) si X
          (\i. beal_cone_up (t i))` THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X P /\
    beal_pci_world_has W P x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_TAP_SEQ; BEAL_PCI_WORLD_HAS_TAP_SEQ;
     BEAL_PCI_SPLICE_HAS_FACTS; BEAL_PCI_WORLD_TYPED_OF_FACTORS;
       BEAL_PCI_MASKS_FACTORS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_probe_le
      (beal_pci_probe_mask (u:(I)net) (L:I->beal_pm) si X sj a b)
      (beal_pci_probe_ask u L si si X Y P MY f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_PROBE_LE_OF_RES THEN
    MAP_EVERY EXISTS_TAC
     [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `sj:beal_sector`;
      `X:I->(idx)group`] THEN
    ASM_SMT_TAC[BEAL_PCI_PROBE_MASK; BEAL_PCI_PROBE_ASK; BEAL_PCI_PROBE_RES_ASK;
      BEAL_PCI_PROBE_RES_MASK; BEAL_PCI_PROBE_RES_MASK_APART;
      BEAL_PCI_MASKS_TAP_LE_ASK; BEAL_PCI_PROBE_RES];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_pci_probe_ask (u:(I)net) (L:I->beal_pm) si si X Y P MY f` THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_ASK; BEAL_CONE_SECTOR_LE_REFL;
               beal_pci_world_send]);;

(* Lemma: the evaluation at j of the product group on codes is a             *)
(* homomorphism                                                              *)
let BEAL_PCI_MASKS_HOM_APP = prove
 (`!J (G:idx->(idx)group) j.
        FINITE J /\ j IN J
        ==> group_homomorphism (beal_ix_pi_group J G,G j) (\x. ixapp J x j)`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; BEAL_IX_PI_GROUP;
    TR_BASIC_IXAPP_IN_IXPI]);;

(* Lemma: the element with one component v at j and the neutral element      *)
(* elsewhere                                                                 *)
let BEAL_PCI_MASKS_HOM_SINGLE = prove
 (`!J (G:idx->(idx)group) j.
        FINITE J /\ j IN J
        ==> group_homomorphism (G j,beal_ix_pi_group J G)
              (\v. ixfun J (\k. if k = j then v else group_id (G k)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
    BEAL_IX_PI_GROUP_COMPONENTS; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_EQ;
    TR_BASIC_IXAPP_IXFUN] THEN
  ASM_SMT_TAC[GROUP_ID; GROUP_MUL_LID]);;

(* Lemma: an element of the product group is the sum over J of its           *)
(* components placed at j (also at J = {})                                   *)
let BEAL_PCI_MASKS_SUM_SINGLE = prove
 (`!J (G:idx->(idx)group) v.
        FINITE J /\ (!j. j IN J ==> abelian_group (G j)) /\
        v IN ixpi J (\j. group_carrier (G j))
        ==> group_sum (beal_ix_pi_group J G) J
              (\j. ixfun J (\k. if k = j then ixapp J v j else group_id (G k))) =
            v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_IX_PI_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`J:idx->bool`; `\j:idx. group_carrier ((G:idx->(idx)group) j)`;
    `\j:idx. group_carrier ((G:idx->(idx)group) j)`;
    `group_sum (beal_ix_pi_group J (G:idx->(idx)group)) J
       (\j. ixfun J (\k. if k = j then ixapp J v j else group_id (G k)))`;
    `v:idx`] TR_BASIC_IXPI_EXT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_ix_pi_group J (G:idx->(idx)group)`; `(G:idx->(idx)group) k`;
    `\x:idx. ixapp J x (k:idx)`; `J:idx->bool`;
    `\j:idx. ixfun J (\k. if k = j then ixapp J v j
                          else group_id ((G:idx->(idx)group) k))`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[BEAL_PCI_MASKS_HOM_APP] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET];
      ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; GROUP_ID; TR_BASIC_IXAPP_IN_IXPI]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN TRANS_TAC EQ_TRANS `group_sum ((G:idx->(idx)group)
    k) J (\j:idx. if j = k then ixapp J v k else group_id (G k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_SUM_EQ; o_THM; TR_BASIC_IXAPP_IXFUN];
    ASM_SIMP_TAC[BEAL_PCI_LATTICE_SUM_DELTA; TR_BASIC_IXAPP_IN_IXPI]]);;

(* The mask on a product group (J a finite set of idx, possibly EMPTY: then  *)
(* the conjunction over J is true, so the world and the typing of x are      *)
(* conjuncts of the right side; the value is a code in ixpi J, its           *)
(* components are ixapp J (x i w) j)                                         *)
let BEAL_PCI_WORLD_HAS_MASK_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj J (Y:idx->I->(idx)group) a b x.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pc_groups (Y j)) /\
        beal_cone_sector_le sj si
        ==> (beal_pci_world_has W
               (beal_pci_probe_mask u L si (\i. beal_ix_pi_group J (\j. Y j i))
                                    sj a b) x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. ixpi J (\j. group_carrier (Y j i))) x /\
             !j. j IN J
                 ==> beal_pci_world_has W
                       (beal_pci_probe_mask u L si (Y j) sj a b)
                       (\i w. ixapp J (x i w) j))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `XP = \i:I. beal_ix_pi_group J (\j. (Y:idx->I->(idx)group) j i)` THEN
  SUBGOAL_THEN `beal_pc_groups (XP:I->(idx)group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_GROUPS_PI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. group_carrier ((XP:I->(idx)group) i) =
        ixpi J (\j. group_carrier ((Y:idx->I->(idx)group) j i))`
  ASSUME_TAC THENL
   [EXPAND_TAC "XP" THEN ASM_SIMP_TAC[BEAL_IX_PI_GROUP_COMPONENTS];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `XP:I->(idx)group`;
      `beal_pci_probe_mask (u:(I)net) (L:I->beal_pm) si XP sj a b`;
      `W:beal_pc_world`; `x:beal_val`] BEAL_PCI_SPLICE_HAS_FACTS) THEN
    ASM_SIMP_TAC[BEAL_PCI_PROBE_MASK] THEN STRIP_TAC THEN
    X_GEN_TAC `j:idx` THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
      `sj:beal_sector`; `XP:I->(idx)group`; `(Y:idx->I->(idx)group) j`;
      `a:real^2`; `b:real^2`; `(\i x. ixapp J x (j:idx)):I->idx->idx`;
      `x:beal_val`] BEAL_PCI_WORLD_HAS_MASK_MAP) THEN
    ASM_SMT_TAC[BEAL_PCI_MASKS_HOM_APP];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `x = beal_pc_val_sum (XP:I->(idx)group) J
          (\j i w. ixfun J (\k. if k = j then ixapp J ((x:beal_val) i w) j
                                else group_id ((Y:idx->I->(idx)group) k i)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pc_val_sum; FUN_EQ_THM] THEN
    ASM_SMT_TAC[BEAL_PCI_MASKS_SUM_SINGLE; beal_pc_val; beal_pc_groups];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_HAS_SUM THEN MAP_EVERY EXISTS_TAC [`u:(I)net`;
    `L:I->beal_pm`; `si:beal_sector`] THEN ASM_SIMP_TAC[BEAL_PCI_PROBE_MASK] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
    `sj:beal_sector`; `(Y:idx->I->(idx)group) j`; `XP:I->(idx)group`;
    `a:real^2`; `b:real^2`;
    `(\i v. ixfun J (\k. if k = j then v
                         else group_id ((Y:idx->I->(idx)group) k i))):
     I->idx->idx`;
    `(\i w. ixapp J ((x:beal_val) i w) (j:idx)):beal_val`]
   BEAL_PCI_WORLD_HAS_MASK_MAP) THEN
  ASM_SMT_TAC[BEAL_PCI_MASKS_HOM_SINGLE]);;

type_invention_error := false;;
