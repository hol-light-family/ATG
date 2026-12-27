(* ========================================================================= *)
(* Laws of the defect and of the cap of probes. The file defines nothing.    *)
(*                                                                           *)
(* The theorems, in the order of the file: BEAL_PCI_PROBE_DEFECT_NONNEG,     *)
(* _DEFECT_EQ_ZERO, _DEFECT_SELF, _DEFECT_OF_GE, _DEFECT_EQ_SUB_INF,         *)
(* _LEN_SUB_LE_DEFECT, _DEFECT_MONO, _DEFECT_SUP_RIGHT, _CAP_NONNEG,         *)
(* _DEFECT_TAP_RIGHT, _DEFECT_TRIANGLE, and BEAL_PCI_WORLD_HAS_OF_APPROX     *)
(* (supply of probes is closed under approximation in defect).               *)
(*                                                                           *)
(* The proofs are derivations from BEAL_PCI_PROBE_LEN_MONO,                  *)
(* BEAL_PCI_PROBE_EQ_OF_LEN (Beal/beal_probe_calculus_probe_port.ml), the    *)
(* lattice laws of the internal sup and inf                                  *)
(* (Beal/beal_probe_calculus_probe_lattice.ml) and                           *)
(* BEAL_PCI_PROBE_LEN_SUP_ADD_LEN_INF                                        *)
(* (Beal/beal_probe_calculus_probe_valuation.ml), with the asymptotic        *)
(* arithmetic tactic BEAL_ASYM_ASM_ARITH_TAC. Two lemmas (lower case):       *)
(* beal_pci_probe_defect_sup_eq_right, beal_pci_probe_defect_sup_eq_left     *)
(* (sup P Q = Q when P <= Q, sup P Q = P when Q <= P, for the internal       *)
(* sup). The proof of BEAL_PCI_WORLD_HAS_OF_APPROX: the charts above the     *)
(* root on which x is recovered and typed (BEAL_PCI_WORLD_CHARTS_AND,        *)
(* _CHARTS_MONO), then for every extension the increment is nonnegative      *)
(* (BEAL_PCI_CTX_INC_NONNEG) and at most every e > 0                         *)
(* (BEAL_PCI_WORLD_SUPPLIES_EVAL, BEAL_PCI_CTX_SUPPLIES_EXT,                 *)
(* BEAL_PCI_CTX_TYPED_EXT, BEAL_PCI_CTX_INC_LE_DEFECT,                       *)
(* BEAL_PCI_PROBE_MK_REP, BEAL_ASYM_LE_OF_FORALL_LE_ADD_CONST).              *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - The defect, the cap, the sup and the inf in the statements are the      *)
(*   INTERNAL ones (beal_pci_probe_defect u L si X P Q is defined with       *)
(*   beal_pci_probe_sup u L si X P Q, the sup of the lattice of probes). The *)
(*   public defect is defined with the sup of predicates: the public laws of *)
(*   Beal/beal_probe_calculus_reading_laws_b.ml follow from these statements *)
(*   with the bridges BEAL_PCI_PROBE_SUP_PRED, BEAL_PCI_PROBE_INF_PRED of    *)
(*   Beal/beal_probe_calculus_probe_lattice.ml (they are NOT restated here). *)
(* - Typing in the statements: beal_pc_series (u,L) and beal_pci_probe u L   *)
(*   si X P for every probe (it carries beal_pc_groups X). The asymptotic    *)
(*   quantity 0 is \i. &0; a difference of lengths is the difference at the  *)
(*   indices.                                                                *)
(* - BEAL_PCI_PROBE_DEFECT_SELF, _DEFECT_OF_GE, _DEFECT_TAP_RIGHT have the   *)
(*   typing of the probes (the public forms hold for all predicates, because *)
(*   the public sup is the conjunction; the internal sup is a choice of      *)
(*   representatives and needs probes).                                      *)
(* - BEAL_PCI_WORLD_HAS_OF_APPROX: the witnesses Q carry beal_pci_probe      *)
(*   inside the existential; the constant e is \i. e. The conclusion is a    *)
(*   normalized predicate: the world and the typing of x follow from the     *)
(*   hypothesis at e = 1.                                                    *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_valuation.ml.                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_valuation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Laws of the defect and of the cap.                                        *)
(* ------------------------------------------------------------------------- *)

(* The four leading arguments, for the instantiations in the proofs below *)
let beal_pci_probe_defect_sp =
  [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`];;

(* sup P Q = Q when P <= Q and sup P Q = P when Q <= P, for the internal sup *)
(* (lemmas)                                                                  *)
let beal_pci_probe_defect_sup_eq_right = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe_le P Q
        ==> beal_pci_probe_sup u L si X P Q = Q`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_LE_ANTISYM; BEAL_PCI_PROBE_SUP_LE;
    BEAL_PCI_PROBE_LE_REFL; BEAL_PCI_PROBE_LE_SUP_RIGHT]);;

let beal_pci_probe_defect_sup_eq_left = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe_le Q P
        ==> beal_pci_probe_sup u L si X P Q = P`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_LE_ANTISYM; BEAL_PCI_PROBE_SUP_LE;
    BEAL_PCI_PROBE_LE_REFL; BEAL_PCI_PROBE_LE_SUP_LEFT]);;

(* from BEAL_PCI_PROBE_LEN_MONO and BEAL_PCI_PROBE_LE_SUP_RIGHT *)
let BEAL_PCI_PROBE_DEFECT_NONNEG = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_asym_le u (\i. &0) (beal_pci_probe_defect u L si X P Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_defect] THEN
  MP_TAC(ISPECL (beal_pci_probe_defect_sp @
           [`Q:beal_probe`;
            `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X P Q`])
         BEAL_PCI_PROBE_LEN_MONO) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_LE_SUP_RIGHT] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

(* from BEAL_PCI_PROBE_EQ_OF_LEN *)
let BEAL_PCI_PROBE_DEFECT_EQ_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> (beal_asym_eq u (beal_pci_probe_defect u L si X P Q) (\i. &0) <=>
             beal_pci_probe_le P Q)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[beal_pci_probe_defect] THEN DISCH_TAC THEN
    MP_TAC(ISPECL (beal_pci_probe_defect_sp @
             [`Q:beal_probe`;
              `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X P Q`])
           BEAL_PCI_PROBE_EQ_OF_LEN) THEN
    ASM_SIMP_TAC[BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_LE_SUP_RIGHT] THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(fun th -> BEAL_ASYM_LINARITH_TAC[th]); ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_PCI_PROBE_LE_SUP_LEFT];
    DISCH_TAC THEN
    ASM_SIMP_TAC[beal_pci_probe_defect;
                 beal_pci_probe_defect_sup_eq_right] THEN
    BEAL_ASYM_LINARITH_TAC[]]);;

(* from BEAL_PCI_PROBE_DEFECT_EQ_ZERO *)
let BEAL_PCI_PROBE_DEFECT_SELF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> beal_asym_eq u (beal_pci_probe_defect u L si X P P) (\i. &0)`,
  ASM_SIMP_TAC[BEAL_PCI_PROBE_DEFECT_EQ_ZERO; BEAL_PCI_PROBE_LE_REFL]);;

(* from beal_pci_probe_defect_sup_eq_left *)
let BEAL_PCI_PROBE_DEFECT_OF_GE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe_le Q P
        ==> beal_asym_eq u (beal_pci_probe_defect u L si X P Q)
              (\i. beal_pci_probe_len u L si X P i -
                   beal_pci_probe_len u L si X Q i)`,
  ASM_SIMP_TAC[beal_pci_probe_defect; beal_pci_probe_defect_sup_eq_left;
    BEAL_ASYM_EQ_REFL]);;

(* from BEAL_PCI_PROBE_LEN_SUP_ADD_LEN_INF *)
let BEAL_PCI_PROBE_DEFECT_EQ_SUB_INF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_asym_eq u (beal_pci_probe_defect u L si X P Q)
              (\i. beal_pci_probe_len u L si X P i -
                   beal_pci_probe_len u L si X
                     (beal_pci_probe_inf u L si X P Q) i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PCI_PROBE_LEN_SUP_ADD_LEN_INF) THEN
  REWRITE_TAC[beal_pci_probe_defect] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

(* from BEAL_PCI_PROBE_LEN_MONO and BEAL_PCI_PROBE_LE_SUP_LEFT *)
let BEAL_PCI_PROBE_LEN_SUB_LE_DEFECT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_asym_le u
              (\i. beal_pci_probe_len u L si X P i -
                   beal_pci_probe_len u L si X Q i)
              (beal_pci_probe_defect u L si X P Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_defect] THEN
  MP_TAC(ISPECL (beal_pci_probe_defect_sp @
           [`P:beal_probe`;
            `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X P Q`])
         BEAL_PCI_PROBE_LEN_MONO) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_LE_SUP_LEFT] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

(* BEAL_PCI_PROBE_LEN_MONO twice, BEAL_PCI_PROBE_LEN_SUP_ADD_LEN_INF twice *)
let BEAL_PCI_PROBE_DEFECT_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q P' Q'.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe u L si X P' /\ beal_pci_probe u L si X Q' /\
        beal_pci_probe_le P P' /\ beal_pci_probe_le Q' Q
        ==> beal_asym_le u (beal_pci_probe_defect u L si X P Q)
                           (beal_pci_probe_defect u L si X P' Q')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL (beal_pci_probe_defect_sp @
           [`beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X P Q`;
            `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X P' Q`])
         BEAL_PCI_PROBE_LEN_MONO) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_SUP_LE;
      BEAL_PCI_PROBE_LE_TRANS; BEAL_PCI_PROBE_LE_SUP_LEFT;
      BEAL_PCI_PROBE_LE_SUP_RIGHT];
    DISCH_TAC] THEN
  MP_TAC(ISPECL (beal_pci_probe_defect_sp @
           [`beal_pci_probe_inf (u:(I)net) (L:I->beal_pm) si X P' Q'`;
            `beal_pci_probe_inf (u:(I)net) (L:I->beal_pm) si X P' Q`])
         BEAL_PCI_PROBE_LEN_MONO) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_INF; BEAL_PCI_PROBE_LE_INF;
      BEAL_PCI_PROBE_INF_LE_LEFT; BEAL_PCI_PROBE_LE_TRANS;
      BEAL_PCI_PROBE_INF_LE_RIGHT];
    DISCH_TAC] THEN
  MP_TAC(ISPECL (beal_pci_probe_defect_sp @ [`P':beal_probe`; `Q:beal_probe`])
         BEAL_PCI_PROBE_LEN_SUP_ADD_LEN_INF) THEN
  MP_TAC(ISPECL (beal_pci_probe_defect_sp @ [`P':beal_probe`; `Q':beal_probe`])
         BEAL_PCI_PROBE_LEN_SUP_ADD_LEN_INF) THEN
  ASM_REWRITE_TAC[beal_pci_probe_defect] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* from BEAL_PCI_PROBE_DEFECT_MONO and BEAL_PCI_PROBE_SUP_ASSOC *)
let BEAL_PCI_PROBE_DEFECT_SUP_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q R.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe u L si X R
        ==> beal_asym_le u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_sup u L si X P R)
                 (beal_pci_probe_sup u L si X Q R))
              (beal_pci_probe_defect u L si X P Q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_probe_defect (u:(I)net) (L:I->beal_pm) si X
      (beal_pci_probe_sup u L si X P R) (beal_pci_probe_sup u L si X Q R) =
    beal_pci_probe_defect u L si X P (beal_pci_probe_sup u L si X Q R)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pci_probe_defect] THEN
    ASM_SMT_TAC[BEAL_PCI_PROBE_SUP_ASSOC; BEAL_PCI_PROBE_SUP;
      beal_pci_probe_defect_sup_eq_right; BEAL_PCI_PROBE_LE_SUP_RIGHT];
    ASM_SMT_TAC[BEAL_PCI_PROBE_DEFECT_MONO; BEAL_PCI_PROBE_SUP;
      BEAL_PCI_PROBE_LE_REFL; BEAL_PCI_PROBE_LE_SUP_LEFT]]);;

(* from BEAL_PCI_PROBE_LEN_MONO and the typing of the tap *)
let BEAL_PCI_PROBE_CAP_NONNEG = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_pci_probe_le (beal_pci_probe_tap u L si X a) P
        ==> beal_asym_le u (\i. &0) (beal_pci_probe_cap u L si X P a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_cap] THEN
  MP_TAC(SPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                `X:I->(idx)group`;
                `beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) si X a`;
                `P:beal_probe`] BEAL_PCI_PROBE_LEN_MONO) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_GROUPS]; ALL_TAC] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

(* from BEAL_PCI_PROBE_DEFECT_OF_GE *)
let BEAL_PCI_PROBE_DEFECT_TAP_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_pci_probe_le (beal_pci_probe_tap u L si X a) P
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X P (beal_pci_probe_tap u L si X a))
              (beal_pci_probe_cap u L si X P a)`,
  ASM_SMT_TAC[beal_pci_probe_cap; BEAL_PCI_PROBE_DEFECT_OF_GE;
    BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_GROUPS]);;

(* from BEAL_PCI_PROBE_LEN_SUB_LE_DEFECT and BEAL_PCI_PROBE_DEFECT_SUP_RIGHT *)
let BEAL_PCI_PROBE_DEFECT_TRIANGLE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q R.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe u L si X R
        ==> beal_asym_le u (beal_pci_probe_defect u L si X P R)
              (\i. beal_pci_probe_defect u L si X P Q i +
                   beal_pci_probe_defect u L si X Q R i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL (beal_pci_probe_defect_sp @
           [`beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X P R`;
            `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X Q R`])
         BEAL_PCI_PROBE_LEN_SUB_LE_DEFECT) THEN
  MP_TAC(ISPECL (beal_pci_probe_defect_sp @
           [`P:beal_probe`; `Q:beal_probe`; `R:beal_probe`])
         BEAL_PCI_PROBE_DEFECT_SUP_RIGHT) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SUP] THEN
  SPEC_TAC(`beal_pci_probe_defect (u:(I)net) (L:I->beal_pm) si X P Q`,
           `d:I->real`) THEN
  SPEC_TAC(`beal_pci_probe_defect (u:(I)net) (L:I->beal_pm) si X
              (beal_pci_probe_sup u L si X P R)
              (beal_pci_probe_sup u L si X Q R)`,`d':I->real`) THEN
  REWRITE_TAC[beal_pci_probe_defect] THEN REPEAT GEN_TAC THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

(* Supply of probes is closed under approximation in defect *)
let BEAL_PCI_WORLD_HAS_OF_APPROX = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P x.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_pci_world_typed u L W si x /\
        (!e. &0 < e
             ==> ?Q. beal_pci_probe u L si X Q /\ beal_pci_world_has W Q x /\
                     beal_asym_le u (beal_pci_probe_defect u L si X P Q)
                                    (\i. e))
        ==> beal_pci_world_has W P x`,
  REPEAT STRIP_TAC THEN
  (* the world and the typing of x, from the hypothesis at e = 1 *)
  FIRST_ASSUM(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q1:beal_probe` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `Q1:beal_probe`; `W:(A,I)beal_pc_world`;
                 `x:beal_val`] BEAL_PCI_WORLD_HAS_IFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_IFF] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_REP o
    check ((=) `P:beal_probe` o rand o concl)) THEN
  UNDISCH_TAC `beal_pci_world_typed (u:(I)net) (L:I->beal_pm) W si
                                    (x:beal_val)` THEN
  REWRITE_TAC[beal_pci_world_typed; beal_pci_world_supplies;
              beal_pci_world_adm] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_CHARTS_MONO THEN
  EXISTS_TAC
   `\c. beal_pci_chart_le (u:(I)net) (L:I->beal_pm)
          (beal_pci_world_root (W:(A,I)beal_pc_world)) c /\
        beal_pci_chart_recovers u c (x:beal_val) /\
        beal_pci_ctx_typed u (beal_pci_world_ctx L W c) si
                           (beal_pci_chart_eval c x)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_AND;
      BEAL_PCI_WORLD_EVENTUALLY_ROOT_LE]] THEN
  X_GEN_TAC `c:beal_pci_chart` THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_pci_chart (u:(I)net) (L:I->beal_pm) c` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CHART_LE_CHART; beal_pci_world];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_ctx_supplies] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(i:I) d. d IN beal_pci_ctx_car (H:beal_pci_ctx) i
              ==> beal_pci_chart_eval (c:beal_pci_chart) (x:beal_val) i
                                      ((f:I->idx->idx) i d)
                  IN group_carrier ((X:I->(idx)group) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_chart_eval; beal_pc_val];
    ALL_TAC] THEN
  REWRITE_TAC[beal_asym_eq] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BEAL_PCI_CTX_INC_NONNEG]] THEN
  MATCH_MP_TAC BEAL_ASYM_LE_OF_FORALL_LE_ADD_CONST THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ADD_LID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:beal_probe` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:(A,I)beal_pc_world`; `X:I->(idx)group`;
    `beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) si X Q`; `x:beal_val`;
    `c:beal_pci_chart`] BEAL_PCI_WORLD_SUPPLIES_EVAL) THEN
  ASM_SMT_TAC[BEAL_PCI_CTX_SUPPLIES_EXT; BEAL_PCI_CTX_TYPED_EXT;
    BEAL_PCI_CTX_INC_LE_DEFECT; BEAL_PCI_PROBE_MK_REP; BEAL_ASYM_LE_TRANS;
      BEAL_PCI_WORLD_HAS_IFF; BEAL_PCI_PROBE_REP; BEAL_PCI_WORLD_CTX]);;

type_invention_error := false;;
