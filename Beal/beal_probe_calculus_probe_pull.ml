(* ========================================================================= *)
(* The probe calculus: laws of pull and transfer of probes along additive    *)
(* maps.                                                                     *)
(*                                                                           *)
(* This file defines nothing.                                                *)
(*                                                                           *)
(* The 15 theorems: BEAL_PCI_PROBE_TAP_LE_PULL, _PULL_TAP, _PULL_SUP,        *)
(* _PULL_MONO, _SHIFT_PULL, _PULL_RAISE, _TRANSFER_LE, _LEN_TRANSFER,        *)
(* _PULL_TRANSFER, _LE_TRANSFER_IFF, _EXISTS_PULL_INTERVAL,                  *)
(* _DEFECT_PULL_LE, _CAP_PULL_LE (from _DEFECT_PULL_LE),                     *)
(* _CAP_PULL_OF_SURJECTIVE, _DEFECT_PULL_INTERVAL.                           *)
(* Lemmas (6): BEAL_PCI_PULL_VAL_SUB, _VAL_SUB_ADD, _VAL_SEND, _SEND_SUB     *)
(* (the pointwise group laws on world values: typing of y - z and of the     *)
(* image under an additive map, (y - z) + z = y, f (x - z) = f x - f z),     *)
(* BEAL_PCI_PULL_TRANSFER_TAP (the transfer of the tap along eventually      *)
(* surjective maps is the tap), BEAL_PCI_PULL_LEN_SUB_LE (len (pull V) -     *)
(* len (pull U) <= len V - len U for U <= V).                                *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; asymptotic        *)
(* quantities are representatives I->real with beal_asym_eq u,               *)
(* beal_asym_le u) are in the header of                                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - Additive maps from X i to Y i are f:I->idx->idx with !i.                *)
(*   group_homomorphism (X i,Y i) (f i). The probes on Y are F', G, U, V     *)
(*   (F is a HOL constant); P is a probe on X.                               *)
(*   beal_pci_probe_pull u L si X Y F' a f is a probe on X,                  *)
(*   beal_pci_probe_transfer u L si X Y F' f P a probe on Y.                 *)
(* - The image of a value x under f is beal_pci_world_send f x =             *)
(*   \i w. f i (x i w); y minus this image is                                *)
(*   beal_pc_val_sub Y y (beal_pci_world_send f x).                          *)
(* - The sup and the inf of probes are the INTERNAL                          *)
(*   beal_pci_probe_sup and beal_pci_probe_inf, the defect and the cap the   *)
(*   internal beal_pci_probe_defect and beal_pci_probe_cap. For probes the   *)
(*   internal sup and inf are the operations on predicates                   *)
(*   (BEAL_PCI_PROBE_SUP_PRED, BEAL_PCI_PROBE_INF_PRED), which is how the    *)
(*   public laws BEAL_PC_PROBE_PULL_SUP, _PULL_RAISE, _DEFECT_PULL_LE,       *)
(*   _LEN_TRANSFER, .. follow; the cap unfolds to the same term on both      *)
(*   sides.                                                                  *)
(* - Surjective is surjectivity onto the carrier of Y i from the carrier of  *)
(*   X i (eventually); r in the sector is r IN beal_cone_sector_set si.      *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_probe for      *)
(*   every probe; beal_pc_groups X where no probe on X is given; the         *)
(*   homomorphisms.                                                          *)
(* - BEAL_PCI_PROBE_EXISTS_PULL_INTERVAL: the witness carries beal_pci_probe *)
(*   inside the existential.                                                 *)
(* - BEAL_PCI_PROBE_DEFECT_PULL_INTERVAL: the hypothesis is an equation of   *)
(*   asymptotic values, beal_asym_eq u of the two differences.               *)
(* - BEAL_PCI_PROBE_PULL_MONO is proved directly from                        *)
(*   BEAL_PCI_WORLD_HAS_PULL.                                                *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_shift.ml.                          *)
(* Proofs, two points: (1) for BEAL_PCI_PROBE_CAP_PULL_OF_SURJECTIVE, in the *)
(* lemma BEAL_PCI_PULL_TRANSFER_TAP, the right inverse is chosen on the      *)
(* carrier, with the zero of X i where no preimage exists, so that the       *)
(* witness value is typed at EVERY index (the surjectivity holds only        *)
(* eventually); (2) in BEAL_PCI_PROBE_DEFECT_PULL_INTERVAL the lemma         *)
(* BEAL_PCI_PULL_LEN_SUB_LE is used at four pairs of probes, and the         *)
(* conclusion is one call of the arithmetic of asymptotic values.            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_shift.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The theorems (f i a homomorphism from X i to Y i; F', G, U, V probes on   *)
(* Y; P a probe on X; beal_pci_probe_pull u L si X Y F' a f is the pull of   *)
(* F' to X).                                                                 *)
(* ------------------------------------------------------------------------- *)

(* From BEAL_PCI_WORLD_HAS_PULL *)
let BEAL_PCI_PROBE_TAP_LE_PULL = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' f a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_probe_le (beal_pci_probe_tap u L si X a)
                              (beal_pci_probe_pull u L si X Y F' a f)`,
  ASM_SIMP_TAC[BEAL_PCI_PROBE_LE_IFF; BEAL_PCI_WORLD_HAS_PULL]);;

(* From BEAL_PCI_WORLD_HAS_PULL, BEAL_PCI_WORLD_HAS_TAP,                     *)
(* BEAL_PCI_WORLD_TYPED_MAP and BEAL_PCI_WORLD_AT_MAP                        *)
let BEAL_PCI_PROBE_PULL_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y f a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_pc_groups Y /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_probe_pull u L si X Y (beal_pci_probe_tap u L si Y a) a f =
            beal_pci_probe_tap u L si X a`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_EXT THEN MAP_EVERY EXISTS_TAC [`u:(I)net`;
    `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`] THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_TAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_PULL; BEAL_PCI_PROBE_TAP] THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> (p /\ q <=> p)`) THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_TAP; BEAL_PCI_WORLD_TYPED_MAP;
    BEAL_PCI_WORLD_AT_MAP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [beal_pc_val; group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[beal_pc_val] THEN ASM_MESON_TAC[]);;

(* The internal sup, on the left of probes on Y, on the right of probes on   *)
(* X. From BEAL_PCI_WORLD_HAS_PULL and BEAL_PCI_WORLD_HAS_SUP.               *)
let BEAL_PCI_PROBE_PULL_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' G f a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y F' /\ beal_pci_probe u L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_probe_pull u L si X Y
              (beal_pci_probe_sup u L si Y F' G) a f =
            beal_pci_probe_sup u L si X
              (beal_pci_probe_pull u L si X Y F' a f)
              (beal_pci_probe_pull u L si X Y G a f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_EXT THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_SUP; BEAL_PCI_WORLD_HAS_PULL;
    BEAL_PCI_WORLD_HAS_SUP]);;

(* From BEAL_PCI_WORLD_HAS_PULL *)
let BEAL_PCI_PROBE_PULL_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' G f a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y F' /\ beal_pci_probe u L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pci_probe_le F' G
        ==> beal_pci_probe_le (beal_pci_probe_pull u L si X Y F' a f)
                              (beal_pci_probe_pull u L si X Y G a f)`,
  ASM_SIMP_TAC[BEAL_PCI_PROBE_LE_IFF; BEAL_PCI_WORLD_HAS_PULL]);;

(* From BEAL_PCI_PROBE_EQ_SHIFT_SEQ, BEAL_PCI_WORLD_HAS_PULL,                *)
(* BEAL_PCI_PROBE_SHIFT_TAP and BEAL_PCI_WORLD_HAS_SHIFT_SEQ                 *)
let BEAL_PCI_PROBE_SHIFT_PULL = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' f a b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_probe_shift u L si X
              (beal_pci_probe_pull u L si X Y F' a f) b =
            beal_pci_probe_pull u L si X Y
              (beal_pci_probe_shift u L si Y F' b) (a + b) f`,
  ASM_SMT_TAC[beal_pci_probe_shift; BEAL_PCI_PROBE_EQ_SHIFT_SEQ;
    BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_SHIFT_SEQ; BEAL_PCI_WORLD_HAS_PULL;
    BEAL_PCI_WORLD_HAS_SHIFT_SEQ; BEAL_PCI_PROBE_SHIFT_TAP;
    BEAL_PCI_PROBE_TAP]);;

(* r in the sector is r IN beal_cone_sector_set si; the internal sup. From   *)
(* BEAL_PCI_WORLD_HAS_PULL, BEAL_PCI_WORLD_HAS_SUP, BEAL_PCI_PROBE_TAP_MONO. *)
let BEAL_PCI_PROBE_PULL_RAISE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' f a b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pci_probe_pull u L si X Y F' b f =
            beal_pci_probe_sup u L si X
              (beal_pci_probe_pull u L si X Y F' a f)
              (beal_pci_probe_tap u L si X b)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_EXT THEN MAP_EVERY EXISTS_TAC [`u:(I)net`;
    `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`] THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_TAP;
    BEAL_PCI_WORLD_HAS_PULL; BEAL_PCI_WORLD_HAS_SUP] THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_TAP_MONO; BEAL_PCI_PROBE_LE_IFF]);;

(* From BEAL_PCI_WORLD_HAS_TRANSFER and BEAL_PCI_WORLD_HAS_ZERO *)
let BEAL_PCI_PROBE_TRANSFER_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' P f.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si Y F' /\ beal_pci_probe u L si X P /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pci_probe_le (beal_pci_probe_transfer u L si X Y F' f P) F'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PCI_PROBE_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `y:beal_val`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `F':beal_probe`; `W:beal_pc_world`; `y:beal_val`]
   BEAL_PCI_PROBE_NORMAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[beal_pci_world_has]; STRIP_TAC] THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_TRANSFER] THEN
  EXISTS_TAC `beal_pc_val_zero (X:I->(idx)group):beal_val` THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_ZERO] THEN
  SUBGOAL_THEN
   `beal_pc_val_sub (Y:I->(idx)group) (y:beal_val)
      (\i w. (f:I->idx->idx) i (beal_pc_val_zero X i w)) = y`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; beal_pc_val_sub; beal_pc_val_zero] THEN
  ASM_SMT_TAC[group_homomorphism; GROUP_INV_ID; GROUP_MUL_RID; beal_pc_val]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the pointwise group laws on world values (f (x - z) = f x - f z,  *)
(* (y - z) + z = y) and the typing of y - z and of beal_pci_world_send f x.  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_PULL_VAL_SUB = prove
 (`!(X:I->(idx)group) (x:I->S->idx) z.
        beal_pc_val (\i. group_carrier (X i)) x /\
        beal_pc_val (\i. group_carrier (X i)) z
        ==> beal_pc_val (\i. group_carrier (X i)) (beal_pc_val_sub X x z)`,
  ASM_SIMP_TAC[beal_pc_val; beal_pc_val_sub; GROUP_MUL; GROUP_INV]);;

let BEAL_PCI_PULL_VAL_SUB_ADD = prove
 (`!(X:I->(idx)group) (x:I->S->idx) z.
        beal_pc_val (\i. group_carrier (X i)) x /\
        beal_pc_val (\i. group_carrier (X i)) z
        ==> beal_pc_val_add X (beal_pc_val_sub X x z) z = x`,
  ASM_SMT_TAC[beal_pc_val; beal_pc_val_add; beal_pc_val_sub; FUN_EQ_THM;
    GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID]);;

let BEAL_PCI_PULL_VAL_SEND = prove
 (`!(X:I->(idx)group) (Y:I->(idx)group) f (x:I->S->idx).
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_val (\i. group_carrier (X i)) x
        ==> beal_pc_val (\i. group_carrier (Y i)) (\i w. f i (x i w))`,
  ASM_SMT_TAC[beal_pc_val; BEAL_PCI_HOM_FACTS]);;

let BEAL_PCI_PULL_SEND_SUB = prove
 (`!(X:I->(idx)group) (Y:I->(idx)group) f (x:I->S->idx) z.
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_val (\i. group_carrier (X i)) x /\
        beal_pc_val (\i. group_carrier (X i)) z
        ==> (\i w. f i (beal_pc_val_sub X x z i w)) =
            beal_pc_val_sub Y (\i w. f i (x i w)) (\i w. f i (z i w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_val] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_HOM_FACTS) STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[beal_pc_val_sub; GROUP_INV]);;

(* The length of a transfer (hypothesis: the tap at a lies below P). The     *)
(* sup of the pull and P is the ask (BEAL_PCI_WORLD_HAS_SUP,                 *)
(* BEAL_PCI_WORLD_HAS_PULL, BEAL_PCI_WORLD_HAS_ASK), then                    *)
(* BEAL_PCI_PROBE_LEN_ASK_ADD_TR.                                            *)
let BEAL_PCI_PROBE_LEN_TRANSFER = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' P f a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si Y F' /\ beal_pci_probe u L si X P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pci_probe_le (beal_pci_probe_tap u L si X a) P
        ==> beal_asym_eq u
              (beal_pci_probe_len u L si Y
                 (beal_pci_probe_transfer u L si X Y F' f P))
              (\i. beal_pci_probe_len u L si Y F' i -
                   beal_pci_probe_defect u L si X
                     (beal_pci_probe_pull u L si X Y F' a f) P i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X
      (beal_pci_probe_pull u L si X Y F' a f) P =
    beal_pci_probe_ask u L si si X Y P F' f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_PROBE_EXT THEN ASM_SMT_TAC[BEAL_PCI_PROBE_SUP;
      BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_ASK; BEAL_PCI_WORLD_HAS_SUP;
      BEAL_PCI_WORLD_HAS_PULL; BEAL_PCI_WORLD_HAS_ASK; BEAL_CONE_SECTOR_LE_REFL;
      beal_pci_world_send; BEAL_PCI_PROBE_LE_IFF; BEAL_PCI_PROBE_GROUPS];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_probe_defect; beal_pci_probe_transfer] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `si:beal_sector`;
    `X:I->(idx)group`; `Y:I->(idx)group`; `P:beal_probe`; `F':beal_probe`;
    `f:I->idx->idx`] BEAL_PCI_PROBE_LEN_ASK_ADD_TR) THEN
  ASM_SIMP_TAC[BEAL_CONE_SECTOR_LE_REFL] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

(* The pull of a transfer (the internal inf of probes on X):                 *)
(* BEAL_PCI_WORLD_HAS_PULL, BEAL_PCI_WORLD_HAS_TRANSFER,                     *)
(* BEAL_PCI_WORLD_HAS_INF, BEAL_PCI_WORLD_HAS_SUB, BEAL_PCI_WORLD_HAS_ADD,   *)
(* BEAL_PCI_PULL_SEND_SUB.                                                   *)
let BEAL_PCI_PROBE_PULL_TRANSFER = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' P f a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si Y F' /\ beal_pci_probe u L si X P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pci_probe_le (beal_pci_probe_tap u L si X a) P
        ==> beal_pci_probe_pull u L si X Y
              (beal_pci_probe_transfer u L si X Y F' f P) a f =
            beal_pci_probe_inf u L si X P
              (beal_pci_probe_pull u L si X Y F' a f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_EXT THEN MAP_EVERY EXISTS_TAC [`u:(I)net`;
    `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`] THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_INF;
               BEAL_PCI_PROBE_TRANSFER; BEAL_PCI_PROBE_GROUPS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_PULL; BEAL_PCI_WORLD_HAS_INF;
               BEAL_PCI_WORLD_HAS_TRANSFER; BEAL_PCI_PROBE_PULL;
               BEAL_PCI_PROBE_TRANSFER; BEAL_PCI_PROBE_GROUPS] THEN
  SUBGOAL_THEN
   `!z:beal_val.
        beal_pci_world_has W P z
        ==> beal_pc_val (\i. group_carrier ((X:I->(idx)group) i)) z /\
            beal_pci_world_has W
              (beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) si X a) z /\
            (\i w. (f:I->idx->idx) i (beal_pc_val_sub X x z i w)) =
            beal_pc_val_sub Y (\i w. f i (x i w)) (\i w. f i (z i w))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:beal_val` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
      `P:beal_probe`; `W:beal_pc_world`; `z:beal_val`]
     BEAL_PCI_PROBE_NORMAL) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[beal_pci_world_has];
      STRIP_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_MONO];
      MATCH_MP_TAC BEAL_PCI_PULL_SEND_SUB THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_val (\i. group_carrier ((Y:I->(idx)group) i))
                (\i w. (f:I->idx->idx) i ((x:beal_val) i w))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PULL_VAL_SEND];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_SUB; BEAL_PCI_WORLD_HAS_ADD;
    BEAL_PCI_PULL_VAL_SUB_ADD; BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_GROUPS]);;

(* From BEAL_PCI_PROBE_TRANSFER_LE, BEAL_PCI_PROBE_PULL_MONO,                *)
(* BEAL_PCI_PROBE_PULL_TRANSFER and BEAL_PCI_PROBE_INF_LE_LEFT; back by      *)
(* BEAL_PCI_WORLD_HAS_TRANSFER, BEAL_PCI_WORLD_HAS_PULL,                     *)
(* BEAL_PCI_WORLD_HAS_ADD                                                    *)
let BEAL_PCI_PROBE_LE_TRANSFER_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' G P f a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si Y F' /\ beal_pci_probe u L si Y G /\
        beal_pci_probe u L si X P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pci_probe_le (beal_pci_probe_tap u L si X a) P
        ==> (beal_pci_probe_le G (beal_pci_probe_transfer u L si X Y F' f P) <=>
             beal_pci_probe_le G F' /\
             beal_pci_probe_le (beal_pci_probe_pull u L si X Y G a f) P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_groups (X:I->(idx)group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PCI_PROBE_GROUPS]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PCI_PROBE_LE_TRANS; BEAL_PCI_PROBE_TRANSFER_LE];
      TRANS_TAC BEAL_PCI_PROBE_LE_TRANS `beal_pci_probe_pull (u:(I)net)
        (L:I->beal_pm) si X Y (beal_pci_probe_transfer u L si X Y F' f P) a f`
        THEN
      ASM_SMT_TAC[BEAL_PCI_PROBE_PULL_MONO; BEAL_PCI_PROBE_TRANSFER;
        BEAL_PCI_PROBE_PULL_TRANSFER; BEAL_PCI_PROBE_INF_LE_LEFT;
        BEAL_PCI_PROBE_PULL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_LE_IFF; BEAL_PCI_WORLD_HAS_TRANSFER] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_PULL; BEAL_PCI_PROBE_NORMAL;
    beal_pci_world_has; BEAL_PCI_WORLD_HAS_ADD; BEAL_PCI_PULL_VAL_SUB_ADD]);;

(* The witness is a probe on Y: the transfer of G along f at P. *)
let BEAL_PCI_PROBE_EXISTS_PULL_INTERVAL = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' G P f a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si Y F' /\ beal_pci_probe u L si Y G /\
        beal_pci_probe u L si X P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pci_probe_le F' G /\
        beal_pci_probe_le (beal_pci_probe_pull u L si X Y F' a f) P /\
        beal_pci_probe_le P (beal_pci_probe_pull u L si X Y G a f)
        ==> ?H. beal_pci_probe u L si Y H /\
                beal_pci_probe_le F' H /\ beal_pci_probe_le H G /\
                beal_pci_probe_pull u L si X Y H a f = P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_groups (X:I->(idx)group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PCI_PROBE_GROUPS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_probe_le (beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) si X a) P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_LE_TRANS; BEAL_PCI_PROBE_TAP_LE_PULL];
    ALL_TAC] THEN
  EXISTS_TAC
   `beal_pci_probe_transfer (u:(I)net) (L:I->beal_pm) si X Y G f P` THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_TRANSFER; BEAL_PCI_PROBE_TRANSFER_LE] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_PROBE_LE_TRANSFER_IFF];
    ASM_SMT_TAC[BEAL_PCI_PROBE_PULL_TRANSFER; BEAL_PCI_PROBE_LE_ANTISYM;
      BEAL_PCI_PROBE_INF_LE_LEFT; BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_LE_INF;
      BEAL_PCI_PROBE_LE_REFL]]);;

(* From BEAL_PCI_PROBE_LEN_MONO at the inf of F' and G below the transfer of *)
(* F' at the pull of G, BEAL_PCI_PROBE_LEN_TRANSFER,                         *)
(* BEAL_PCI_PROBE_DEFECT_EQ_SUB_INF                                          *)
let BEAL_PCI_PROBE_DEFECT_PULL_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' G f a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y F' /\ beal_pci_probe u L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_asym_le u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_pull u L si X Y F' a f)
                 (beal_pci_probe_pull u L si X Y G a f))
              (beal_pci_probe_defect u L si Y F' G)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `Pg = beal_pci_probe_pull (u:(I)net) (L:I->beal_pm) si X Y G a f` THEN
  ABBREV_TAC
   `Fg = beal_pci_probe_inf (u:(I)net) (L:I->beal_pm) si Y F' G` THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X Pg /\
    beal_pci_probe u L si Y Fg /\
    beal_pci_probe_le (beal_pci_probe_tap u L si X a) Pg /\
    beal_pci_probe_le Fg F' /\ beal_pci_probe_le Fg G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_INF;
     BEAL_PCI_PROBE_TAP_LE_PULL; BEAL_PCI_PROBE_INF_LE_LEFT;
     BEAL_PCI_PROBE_INF_LE_RIGHT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `F':beal_probe`; `Fg:beal_probe`; `Pg:beal_probe`;
    `f:I->idx->idx`; `a:real^2`] BEAL_PCI_PROBE_LE_TRANSFER_IFF) THEN
  SUBGOAL_THEN
   `beal_pci_probe_le
      (beal_pci_probe_pull (u:(I)net) (L:I->beal_pm) si X Y Fg a f) Pg`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_PULL_MONO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `Fg:beal_probe`;
    `beal_pci_probe_transfer (u:(I)net) (L:I->beal_pm) si X Y F' f Pg`]
   BEAL_PCI_PROBE_LEN_MONO) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `F':beal_probe`; `Pg:beal_probe`;
    `f:I->idx->idx`; `a:real^2`] BEAL_PCI_PROBE_LEN_TRANSFER) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `F':beal_probe`; `G:beal_probe`] BEAL_PCI_PROBE_DEFECT_EQ_SUB_INF) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_TRANSFER] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    BEAL_ASYM_ARITH_TAC[th1; th2; th3]))));;

(* Hypothesis: the tap at a lies below F' on Y. From                         *)
(* BEAL_PCI_PROBE_DEFECT_TAP_RIGHT, BEAL_PCI_PROBE_PULL_TAP and              *)
(* BEAL_PCI_PROBE_DEFECT_PULL_LE.                                            *)
let BEAL_PCI_PROBE_CAP_PULL_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' f a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pci_probe_le (beal_pci_probe_tap u L si Y a) F'
        ==> beal_asym_le u
              (beal_pci_probe_cap u L si X
                 (beal_pci_probe_pull u L si X Y F' a f) a)
              (beal_pci_probe_cap u L si Y F' a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_GROUPS) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `F':beal_probe`;
    `beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) si Y a`;
    `f:I->idx->idx`; `a:real^2`] BEAL_PCI_PROBE_DEFECT_PULL_LE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pci_probe_pull (u:(I)net) (L:I->beal_pm) si X Y F' a f`;
    `a:real^2`] BEAL_PCI_PROBE_DEFECT_TAP_RIGHT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `F':beal_probe`; `a:real^2`] BEAL_PCI_PROBE_DEFECT_TAP_RIGHT) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_TAP;
               BEAL_PCI_PROBE_PULL_TAP; BEAL_PCI_PROBE_TAP_LE_PULL] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

(* Lemma, the first step of BEAL_PCI_PROBE_CAP_PULL_OF_SURJECTIVE: the       *)
(* transfer of the tap along maps that are eventually onto is the tap. The   *)
(* right inverse g is chosen on the carrier where a preimage exists and is   *)
(* the zero of X i elsewhere, so that g maps into the carriers at EVERY      *)
(* index.                                                                    *)
let BEAL_PCI_PULL_TRANSFER_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' f a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pci_probe_le (beal_pci_probe_tap u L si Y a) F' /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y) u
        ==> beal_pci_probe_transfer u L si X Y F' f
              (beal_pci_probe_tap u L si X a) =
            beal_pci_probe_tap u L si Y a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_groups (Y:I->(idx)group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_GROUPS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X
      (beal_pci_probe_tap u L si X a) /\
    beal_pci_probe u L si Y (beal_pci_probe_tap u L si Y a)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_PROBE_TAP]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_LE_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_PCI_PROBE_LE_TRANSFER_IFF; BEAL_PCI_PROBE_LE_REFL;
      BEAL_PCI_PROBE_PULL_TAP]] THEN
  REWRITE_TAC[BEAL_PCI_PROBE_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `y:beal_val`] THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_TRANSFER; BEAL_PCI_WORLD_HAS_TAP] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  ABBREV_TAC
   `g = \(i:I) (c:idx).
          if ?x. x IN group_carrier ((X:I->(idx)group) i) /\
                 (f:I->idx->idx) i x = c
          then @x. x IN group_carrier (X i) /\ f i x = c
          else group_id (X i)` THEN
  SUBGOAL_THEN
   `(!(i:I) (c:idx).
        (g:I->idx->idx) i c IN group_carrier ((X:I->(idx)group) i)) /\
    (!i c. (?x. x IN group_carrier (X i) /\ (f:I->idx->idx) i x = c)
           ==> f i (g i c) = c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID];
    ALL_TAC] THEN
  EXISTS_TAC
   `\(i:I) (w:beal_pc_samples). (g:I->idx->idx) i ((y:beal_val) i w)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_val];
    MATCH_MP_TAC BEAL_PCI_WORLD_TYPED_MAP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_PCI_WORLD_AT_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_HAS_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `beal_pc_val_zero (Y:I->(idx)group):beal_val`] THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_ZERO] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PULL_VAL_SUB; beal_pc_val];
    UNDISCH_TAC
     `eventually
       (\i. !y. y IN group_carrier ((Y:I->(idx)group) i)
                ==> ?x. x IN group_carrier ((X:I->(idx)group) i) /\
                        (f:I->idx->idx) i x = y) (u:(I)net)` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    REWRITE_TAC[beal_pc_val_zero; beal_pc_val_sub; FUN_EQ_THM] THEN
    ASM_SMT_TAC[beal_pc_val; GROUP_MUL_RINV]]);;

(* Surjective onto the carrier, eventually. The transfer of the tap is the   *)
(* tap (BEAL_PCI_PULL_TRANSFER_TAP), BEAL_PCI_PROBE_LEN_TRANSFER at the      *)
(* tap, BEAL_PCI_PROBE_DEFECT_TAP_RIGHT.                                     *)
let BEAL_PCI_PROBE_CAP_PULL_OF_SURJECTIVE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' f a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y F' /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pci_probe_le (beal_pci_probe_tap u L si Y a) F' /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y) u
        ==> beal_asym_eq u
              (beal_pci_probe_cap u L si X
                 (beal_pci_probe_pull u L si X Y F' a f) a)
              (beal_pci_probe_cap u L si Y F' a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PULL_TRANSFER_TAP) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `F':beal_probe`;
    `beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) si X a`;
    `f:I->idx->idx`; `a:real^2`] BEAL_PCI_PROBE_LEN_TRANSFER) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pci_probe_pull (u:(I)net) (L:I->beal_pm) si X Y F' a f`;
    `a:real^2`] BEAL_PCI_PROBE_DEFECT_TAP_RIGHT) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_PULL; BEAL_PCI_PROBE_TAP;
    BEAL_PCI_PROBE_TAP_LE_PULL; BEAL_PCI_PROBE_LE_REFL; beal_pci_probe_cap] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    BEAL_ASYM_ARITH_TAC[th1; th2])));;

(* Lemma for BEAL_PCI_PROBE_DEFECT_PULL_INTERVAL: d T = len (pull T) - len T *)
(* is antitone; from BEAL_PCI_PROBE_DEFECT_PULL_LE and                       *)
(* BEAL_PCI_PROBE_DEFECT_OF_GE                                               *)
let BEAL_PCI_PULL_LEN_SUB_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y U V f a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y U /\ beal_pci_probe u L si Y V /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pci_probe_le U V
        ==> beal_asym_le u
              (\i. beal_pci_probe_len u L si X
                     (beal_pci_probe_pull u L si X Y V a f) i -
                   beal_pci_probe_len u L si X
                     (beal_pci_probe_pull u L si X Y U a f) i)
              (\i. beal_pci_probe_len u L si Y V i -
                   beal_pci_probe_len u L si Y U i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `V:beal_probe`; `U:beal_probe`; `f:I->idx->idx`;
    `a:real^2`] BEAL_PCI_PROBE_DEFECT_PULL_LE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `V:beal_probe`; `U:beal_probe`] BEAL_PCI_PROBE_DEFECT_OF_GE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pci_probe_pull (u:(I)net) (L:I->beal_pm) si X Y V a f`;
    `beal_pci_probe_pull (u:(I)net) (L:I->beal_pm) si X Y U a f`]
   BEAL_PCI_PROBE_DEFECT_OF_GE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `U:beal_probe`; `V:beal_probe`; `f:I->idx->idx`;
    `a:real^2`] BEAL_PCI_PROBE_PULL_MONO) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_PULL] THEN DISCH_TAC THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    BEAL_ASYM_ARITH_TAC[th1; th2; th3]))));;

(* From BEAL_PCI_PROBE_PULL_SUP, and BEAL_PCI_PULL_LEN_SUB_LE at the four    *)
(* pairs F' <= sup U V <= G, F' <= V <= G                                    *)
let BEAL_PCI_PROBE_DEFECT_PULL_INTERVAL = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y F' G U V f a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pci_probe u L si Y F' /\ beal_pci_probe u L si Y G /\
        beal_pci_probe u L si Y U /\ beal_pci_probe u L si Y V /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_asym_eq u
          (\i. beal_pci_probe_len u L si X
                 (beal_pci_probe_pull u L si X Y G a f) i -
               beal_pci_probe_len u L si X
                 (beal_pci_probe_pull u L si X Y F' a f) i)
          (\i. beal_pci_probe_len u L si Y G i -
               beal_pci_probe_len u L si Y F' i) /\
        beal_pci_probe_le F' U /\ beal_pci_probe_le U G /\
        beal_pci_probe_le F' V /\ beal_pci_probe_le V G
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_pull u L si X Y U a f)
                 (beal_pci_probe_pull u L si X Y V a f))
              (beal_pci_probe_defect u L si Y U V)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_pci_probe_defect; GSYM BEAL_PCI_PROBE_PULL_SUP] THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) si Y
      (beal_pci_probe_sup u L si Y U V) /\
    beal_pci_probe_le F' (beal_pci_probe_sup u L si Y U V) /\
    beal_pci_probe_le (beal_pci_probe_sup u L si Y U V) G`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_LE_TRANS;
      BEAL_PCI_PROBE_LE_SUP_LEFT; BEAL_PCI_PROBE_SUP_LE];
    ALL_TAC] THEN
  SPEC_TAC(`beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si Y U V`,
           `UV:beal_probe`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `F':beal_probe`; `UV:beal_probe`; `f:I->idx->idx`;
    `a:real^2`] BEAL_PCI_PULL_LEN_SUB_LE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `UV:beal_probe`; `G:beal_probe`; `f:I->idx->idx`;
    `a:real^2`] BEAL_PCI_PULL_LEN_SUB_LE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `F':beal_probe`; `V:beal_probe`; `f:I->idx->idx`;
    `a:real^2`] BEAL_PCI_PULL_LEN_SUB_LE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `V:beal_probe`; `G:beal_probe`; `f:I->idx->idx`;
    `a:real^2`] BEAL_PCI_PULL_LEN_SUB_LE) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `beal_asym_eq (u:(I)net)
     (\i. beal_pci_probe_len u (L:I->beal_pm) si X
            (beal_pci_probe_pull u L si X Y G a f) i -
          beal_pci_probe_len u L si X
            (beal_pci_probe_pull u L si X Y F' a f) i)
     (\i. beal_pci_probe_len u L si Y G i -
          beal_pci_probe_len u L si Y F' i)` THEN
  DISCH_THEN(fun th0 -> DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    DISCH_THEN(fun th3 -> DISCH_THEN(fun th4 ->
      BEAL_ASYM_ARITH_TAC[th0; th1; th2; th3; th4]))))));;

type_invention_error := false;;
