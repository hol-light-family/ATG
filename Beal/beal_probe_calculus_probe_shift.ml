(* ========================================================================= *)
(* Laws of the shifts of probes, in the internal model of the probe          *)
(* calculus. The file defines nothing.                                       *)
(*                                                                           *)
(* The theorems (BEAL_PCI_PROBE_...): for the shift along a sequence of      *)
(* sites _EQ_SHIFT_SEQ, _SHIFT_SEQ_ZERO, _SHIFT_SEQ_SHIFT_SEQ,               *)
(* _SHIFT_SEQ_TAP_SEQ, _DEFECT_SHIFT_SEQ, _SHIFT_SEQ_LE_SHIFT_SEQ_IFF,       *)
(* _SHIFT_SEQ_SUP, _SHIFT_SEQ_INF, _DEFECT_SUB_DEFECT, _LEN_SHIFT_SEQ; for   *)
(* the shift at a constant site _SHIFT_TAP.                                  *)
(*                                                                           *)
(* Encoding: the general rules (finite sets are sets of idx; the series is   *)
(* the two arguments u:(I)net, L:I->beal_pm; maps between families are       *)
(* x:I->idx->idx, meaningful on the carriers; asymptotic quantities are      *)
(* representatives I->real with beal_asym_eq u, beal_asym_le u) are in the   *)
(* head comment of Beal/beal_probe_calculus_raw_probes.ml.                   *)
(* - Sites: a sequence of sites is a:I->real^2; the zero sequence and the    *)
(*   sum of two sequences are \i. vec 0 and \i. a i + b i; the shift at a    *)
(*   constant site a is the shift along \i. a (the definition                *)
(*   beal_pci_probe_shift).                                                  *)
(* - The sup and the inf of probes are the internal                          *)
(*   beal_pci_probe_sup u L si X P Q and beal_pci_probe_inf u L si X P Q;    *)
(*   the defect is beal_pci_probe_defect (defined with the internal sup).    *)
(*   For probes they are the operations on predicates                        *)
(*   (BEAL_PCI_PROBE_SUP_PRED, BEAL_PCI_PROBE_INF_PRED of                    *)
(*   Beal/beal_probe_calculus_probe_lattice.ml), which is how the laws       *)
(*   BEAL_PC_PROBE_SHIFT_SEQ_SUP, _SHIFT_SEQ_INF, _DEFECT_SHIFT_SEQ, .. of   *)
(*   Beal/beal_probe_calculus_reading_laws_b.ml follow.                      *)
(* - beal_pci_probe_len and beal_pci_probe_defect are sequences I->real:     *)
(*   every equation between them is beal_asym_eq u.                          *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_probe u L si X *)
(*   P for every probe; beal_pc_groups X where no probe on X is given.       *)
(* - BEAL_PCI_PROBE_EQ_SHIFT_SEQ: the hypothesis is asked only at the        *)
(*   worlds W with beal_pci_world u L W and at values in the carriers        *)
(*   (elsewhere both probes are false). P and Q are probes on (si, X).       *)
(* - BEAL_PCI_PROBE_DEFECT_SUB_DEFECT: an asymptotic equation as all the     *)
(*   others, although the two sides are equal as sequences for probes.       *)
(*                                                                           *)
(* Proofs. BEAL_PCI_PROBE_SHIFT_SEQ_TAP_SEQ from _EQ_SHIFT_SEQ,              *)
(* BEAL_PCI_WORLD_HAS_TAP_SEQ, BEAL_PCI_WORLD_SHIFT_SEQ_TYPED and            *)
(* _SHIFT_SEQ_AT_SEQ; BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ from                   *)
(* BEAL_PCI_PROBE_MK_SHIFT, _DEFECT_MK and BEAL_PCI_CTX_INC_SHIFT, where     *)
(* the fact that the shifted raw probe has the shifted port                  *)
(* (beal_pci_raw_port) is an equation of contexts proved with                *)
(* BEAL_PCI_CTX_EQ and the clauses; BEAL_PCI_PROBE_LEN_SHIFT_SEQ and the     *)
(* law of the shift at a constant site from the other laws.                  *)
(* Inputs: Beal/beal_probe_calculus_probe_tap.ml.                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_tap.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The laws of the shift along a sequence of sites (P, Q are probes; sites   *)
(* are a, b:I->real^2 for the sequences and a, b:real^2 for the constant     *)
(* ones; the sum of two sequences is \i. a i + b i).                         *)
(* ------------------------------------------------------------------------- *)

(* Compare against a shifted probe in the shifted world (the hypothesis is   *)
(* over the worlds of the series and the values in the carriers). Proved     *)
(* from BEAL_PCI_WORLD_HAS_SHIFT_SEQ and the surjectivity of the shift of    *)
(* worlds (BEAL_PCI_WORLD_SHIFT_SEQ_SURJECTIVE).                             *)
let BEAL_PCI_PROBE_EQ_SHIFT_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q s.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        (!W x. beal_pci_world u L W /\
               beal_pc_val (\i. group_carrier (X i)) x
               ==> (beal_pci_world_has (beal_pci_world_shift_seq W s) P x <=>
                    beal_pci_world_has W Q x))
        ==> P = beal_pci_probe_shift_seq u L si X Q s`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_EXT; BEAL_PCI_PROBE_SHIFT_SEQ;
    BEAL_PCI_WORLD_SHIFT_SEQ_SURJECTIVE; BEAL_PCI_WORLD_HAS_SHIFT_SEQ]);;

(* From BEAL_PCI_PROBE_MK_SHIFT and BEAL_PCI_RAW_SHIFT_ZERO *)
let BEAL_PCI_PROBE_SHIFT_SEQ_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> beal_pci_probe_shift_seq u L si X P (\i. vec 0) = P`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_MK_SURJECTIVE; BEAL_PCI_PROBE_MK_SHIFT;
    BEAL_PCI_RAW_SHIFT_ZERO]);;

(* From BEAL_PCI_PROBE_MK_SHIFT and BEAL_PCI_RAW_SHIFT_SHIFT *)
let BEAL_PCI_PROBE_SHIFT_SEQ_SHIFT_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P a b.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> beal_pci_probe_shift_seq u L si X
              (beal_pci_probe_shift_seq u L si X P a) b =
            beal_pci_probe_shift_seq u L si X P (\i. a i + b i)`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_MK_SURJECTIVE; BEAL_PCI_PROBE_MK_SHIFT;
    BEAL_PCI_RAW_SHIFT; BEAL_PCI_RAW_SHIFT_SHIFT]);;

(* From BEAL_PCI_PROBE_EQ_SHIFT_SEQ, BEAL_PCI_WORLD_HAS_TAP_SEQ and the      *)
(* shift of worlds (BEAL_PCI_WORLD_SHIFT_SEQ_TYPED, _SHIFT_SEQ_AT_SEQ)       *)
let BEAL_PCI_PROBE_SHIFT_SEQ_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_probe_shift_seq u L si X
              (beal_pci_probe_tap_seq u L si X a) b =
            beal_pci_probe_tap_seq u L si X (\i. a i + b i)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_EQ_SHIFT_SEQ THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_TAP_SEQ; BEAL_PCI_WORLD_HAS_TAP_SEQ;
               BEAL_PCI_WORLD_SHIFT_SEQ; BEAL_PCI_WORLD_SHIFT_SEQ_TYPED] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_SHIFT_SEQ_AT_SEQ;
    VECTOR_ARITH `(a + b) - b:real^2 = a`; ETA_AX]);;

(* From BEAL_PCI_PROBE_MK_SHIFT, BEAL_PCI_PROBE_DEFECT_MK and                *)
(* BEAL_PCI_CTX_INC_SHIFT at beal_pci_raw_port of the raw probe              *)
let BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_shift_seq u L si X P a)
                 (beal_pci_probe_shift_seq u L si X Q a))
              (beal_pci_probe_defect u L si X P Q)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X Q` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:beal_pci_raw` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PCI_PROBE_MK_SURJECTIVE) THEN
  UNDISCH_TAC `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X P` THEN
  DISCH_THEN(X_CHOOSE_THEN `p:beal_pci_raw` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PCI_PROBE_MK_SURJECTIVE) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_MK_SHIFT] THEN
  SUBGOAL_THEN
   `beal_pci_raw_port (X:I->(idx)group)
      (beal_pci_raw_shift (L:I->beal_pm) X q a) si =
    beal_pci_ctx_shift L (beal_pci_raw_port X q si) a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_RAW_PORT_CLAUSES;
      BEAL_PCI_CTX_SHIFT_CLAUSES; BEAL_PCI_RAW_SHIFT_CLAUSES; BEAL_PCI_RAW_PORT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_DEFECT_MK) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_raw_shift (L:I->beal_pm) X p a`;
                 `beal_pci_raw_shift (L:I->beal_pm) X q a`]
        BEAL_PCI_PROBE_DEFECT_MK) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
                 `beal_pci_raw_port (X:I->(idx)group) (q:beal_pci_raw) si`;
                 `p:beal_pci_raw`; `\i:I. ixfst`; `a:I->real^2`]
        BEAL_PCI_CTX_INC_SHIFT) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_SHIFT; BEAL_PCI_RAW_PORT;
               TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  SMT_TAC[BEAL_ASYM_EQ_TRANS; BEAL_ASYM_EQ_SYM]);;

(* From BEAL_PCI_WORLD_HAS_SHIFT_SEQ and the surjectivity of the shift of    *)
(* worlds                                                                    *)
let BEAL_PCI_PROBE_SHIFT_SEQ_LE_SHIFT_SEQ_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> (beal_pci_probe_le (beal_pci_probe_shift_seq u L si X P a)
                               (beal_pci_probe_shift_seq u L si X Q a) <=>
             beal_pci_probe_le P Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PCI_PROBE_LE_IFF] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_SHIFT_SEQ; BEAL_PCI_PROBE_NORMAL;
    BEAL_PCI_PROBE_SHIFT_SEQ; beal_pci_world_has;
    BEAL_PCI_WORLD_SHIFT_SEQ_SURJECTIVE]);;

(* The internal sup; from BEAL_PCI_PROBE_EQ_SHIFT_SEQ,                       *)
(* BEAL_PCI_WORLD_HAS_SUP and BEAL_PCI_WORLD_HAS_SHIFT_SEQ                   *)
let BEAL_PCI_PROBE_SHIFT_SEQ_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe_shift_seq u L si X
              (beal_pci_probe_sup u L si X P Q) a =
            beal_pci_probe_sup u L si X
              (beal_pci_probe_shift_seq u L si X P a)
              (beal_pci_probe_shift_seq u L si X Q a)`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_EQ_SHIFT_SEQ; BEAL_PCI_PROBE_SUP;
    BEAL_PCI_PROBE_SHIFT_SEQ; BEAL_PCI_WORLD_HAS_SUP;
    BEAL_PCI_WORLD_HAS_SHIFT_SEQ]);;

(* The internal inf; from BEAL_PCI_PROBE_EQ_SHIFT_SEQ,                       *)
(* BEAL_PCI_WORLD_HAS_INF and BEAL_PCI_WORLD_HAS_SHIFT_SEQ                   *)
let BEAL_PCI_PROBE_SHIFT_SEQ_INF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q a.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe_shift_seq u L si X
              (beal_pci_probe_inf u L si X P Q) a =
            beal_pci_probe_inf u L si X
              (beal_pci_probe_shift_seq u L si X P a)
              (beal_pci_probe_shift_seq u L si X Q a)`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_EQ_SHIFT_SEQ; BEAL_PCI_PROBE_INF;
    BEAL_PCI_PROBE_SHIFT_SEQ; BEAL_PCI_WORLD_HAS_INF;
    BEAL_PCI_WORLD_HAS_SHIFT_SEQ]);;

(* From the definition of the defect and the commutativity of the sup        *)
(* (BEAL_PCI_PROBE_SUP_SYM)                                                  *)
let BEAL_PCI_PROBE_DEFECT_SUB_DEFECT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_asym_eq u
              (\i. beal_pci_probe_defect u L si X P Q i -
                   beal_pci_probe_defect u L si X Q P i)
              (\i. beal_pci_probe_len u L si X P i -
                   beal_pci_probe_len u L si X Q i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_defect] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_SUP_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ARITH `(s - q) - (s - p):real = p - q`;
              BEAL_ASYM_EQ_REFL]);;

(* From BEAL_PCI_PROBE_SHIFT_SEQ_TAP_SEQ, _DEFECT_SUB_DEFECT,                *)
(* _DEFECT_SHIFT_SEQ, _LEN_TAP_ZERO and the arithmetic of asymptotic values  *)
let BEAL_PCI_PROBE_LEN_SHIFT_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> beal_asym_eq u
              (beal_pci_probe_len u L si X
                 (beal_pci_probe_shift_seq u L si X P a))
              (\i. beal_pci_probe_len u L si X P i +
                   beal_pci_probe_len u L si X
                     (beal_pci_probe_tap_seq u L si X a) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_GROUPS) THEN
  ABBREV_TAC `T0 = beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) si X (vec 0)` THEN
  SUBGOAL_THEN `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X T0` ASSUME_TAC THENL
   [EXPAND_TAC "T0" THEN ASM_SIMP_TAC[BEAL_PCI_PROBE_TAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X T0 a =
    beal_pci_probe_tap_seq u L si X a`
  ASSUME_TAC THENL
   [EXPAND_TAC "T0" THEN REWRITE_TAC[beal_pci_probe_tap] THEN
    ASM_SIMP_TAC[BEAL_PCI_PROBE_SHIFT_SEQ_TAP_SEQ] THEN
    REWRITE_TAC[VECTOR_ADD_LID; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X P a`;
                 `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X T0 a`]
        BEAL_PCI_PROBE_DEFECT_SUB_DEFECT) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `P:beal_probe`; `T0:beal_probe`]
        BEAL_PCI_PROBE_DEFECT_SUB_DEFECT) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `P:beal_probe`; `T0:beal_probe`;
                 `a:I->real^2`] BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `T0:beal_probe`; `P:beal_probe`;
                 `a:I->real^2`] BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_LEN_TAP_ZERO) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SHIFT_SEQ] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The shift of a tap at a constant site: from the law of the shift along a  *)
(* sequence above (beal_pci_probe_shift at a is                              *)
(* beal_pci_probe_shift_seq along \i. a, beal_pci_probe_tap at a is          *)
(* beal_pci_probe_tap_seq along \i. a, by the definitions).                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_PROBE_SHIFT_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_probe_shift u L si X (beal_pci_probe_tap u L si X a) b =
            beal_pci_probe_tap u L si X (a + b)`,
  ASM_SMT_TAC[beal_pci_probe_shift; beal_pci_probe_tap;
    BEAL_PCI_PROBE_SHIFT_SEQ_TAP_SEQ]);;

type_invention_error := false;;
