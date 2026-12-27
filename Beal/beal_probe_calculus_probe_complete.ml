(* ========================================================================= *)
(* Completeness: limits of sequences of probes (a diagonal argument). The    *)
(* file defines nothing.                                                     *)
(*                                                                           *)
(*   BEAL_PCI_DIAGONAL             a diagonal choice respecting countably    *)
(*                                 many eventual truths                      *)
(*   BEAL_PCI_PROBE_EXISTS_LIMIT   completeness of the defect metric, for a  *)
(*                                 countably incomplete ultrafilter          *)
(*                                                                           *)
(* The proofs.                                                               *)
(* - BEAL_PCI_DIAGONAL: an enumeration dd of s (COUNTABLE_AS_IMAGE; the      *)
(*   empty s apart), a common bound KK m of the thresholds of dd j for j <   *)
(*   m, the conjunction over j < m by BEAL_PCI_EVENTUALLY_ALL of             *)
(*   Beal/beal_probe_calculus_raw_products.ml, and at every index i the      *)
(*   greatest m <= n i for which the conjunction holds at i (num_MAX). The   *)
(*   hypothesis lib_ultrafilter u is not used.                               *)
(* - BEAL_PCI_PROBE_EXISTS_LIMIT: the representatives G k of the F' k, the   *)
(*   pointwise defects by BEAL_PCI_PROBE_DEFECT_EQ_MK, the diagonal over the *)
(*   pairs (a,m) of natural numbers with the tolerance 1 / (a + 1) (the      *)
(*   lemma beal_pci_probe_complete_arch), the raw probe whose entry at i is  *)
(*   that of G (k i) (valid by BEAL_PCI_GOOD_MONO), whose defects against G  *)
(*   m are at every index those of G (k i).                                  *)
(*                                                                           *)
(* Encoding: the general rules are in the head of                            *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - That n : I -> num tends to infinity along u is !m. eventually (\i. m <= *)
(*   n i) u; eventually in k on the naturals is ?k0. !k. k0 <= k ==> ..; a   *)
(*   constant asymptotic quantity e is \i. e. EVERY natural-number binder is *)
(*   annotated (the file has real priority).                                 *)
(* - The defect and the closeness are the INTERNAL beal_pci_probe_defect and *)
(*   beal_pci_probe_close (defined with the internal sup); the public law    *)
(*   BEAL_PC_PROBE_EXISTS_LIMIT follows with the bridge                      *)
(*   BEAL_PCI_PROBE_SUP_PRED.                                                *)
(* - The sequence of probes is F' (F is a HOL constant).                     *)
(* - BEAL_PCI_DIAGONAL is for a countable SET s of an arbitrary type D       *)
(*   (possibly empty: the statement is then trivial); the family p is used   *)
(*   on s only. This is what the proof of BEAL_PCI_PROBE_EXISTS_LIMIT needs  *)
(*   (the pairs of natural numbers). lib_ultrafilter u is a hypothesis,      *)
(*   although only filter properties are used.                               *)
(* - BEAL_PCI_PROBE_EXISTS_LIMIT: the limit probe carries its typing inside  *)
(*   the existential; beal_pc_groups X is a hypothesis besides the typing of *)
(*   the F' k (as in the public law; it follows from it).                    *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_displacement.ml.                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_displacement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The two theorems.                                                         *)
(* ------------------------------------------------------------------------- *)

(* A diagonal choice respecting countably many eventual truths. s is a       *)
(* countable set of any type (possibly empty); that n tends to infinity      *)
(* along u is !m. eventually (\i. m <= n i) u; eventually in k on the        *)
(* naturals is ?k0. !k. k0 <= k ==> ...                                      *)
let BEAL_PCI_DIAGONAL = prove
 (`!(u:(I)net) (s:D->bool) (p:D->num->I->bool).
        lib_ultrafilter u /\ COUNTABLE s /\
        (?n:I->num. !m:num. eventually (\i. m <= n i) u) /\
        (!d. d IN s
             ==> ?k0:num. !k:num. k0 <= k ==> eventually (\i. p d k i) u)
        ==> ?k:I->num. !d. d IN s ==> eventually (\i. p d (k i) i) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:D->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPEC `s:D->bool` COUNTABLE_AS_IMAGE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:num->D` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_IMAGE; IN_UNIV]) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `kk:num->num`) THEN
  SUBGOAL_THEN `!m:num. ?K:num. !j:num. j < m ==> kk j <= K` MP_TAC THENL
   [INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
    ASM_SMT_TAC[LT; LE_ADDR; LE_TRANS; LE_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `KK:num->num`) THEN
  SUBGOAL_THEN
   `!m:num. eventually
             (\i:I. !j:num. j < m
                            ==> (p:D->num->I->bool) (dd j) (KK m) i) u`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `{j:num | j < m}`;
      `\(j:num) (i:I). (p:D->num->I->bool) (dd j) (KK (m:num)) i`]
     BEAL_PCI_EVENTUALLY_ALL) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `q = \(i:I) (m:num). !j:num. j < m
                               ==> (p:D->num->I->bool) (dd j) (KK m) i` THEN
  SUBGOAL_THEN
   `!i:I. ?m:num. (m <= n i /\ q i m) /\
                  !m':num. m' <= n i /\ q i m' ==> m' <= m`
  MP_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPEC `\m:num. m <= (n:I->num) i /\ (q:I->num->bool) i m`
      num_MAX) THEN
    ASM_SMT_TAC[LT];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `mm:I->num`) THEN
  EXISTS_TAC `\i:I. (KK:num->num) (mm i)` THEN X_GEN_TAC `j:num` THEN
  SUBGOAL_THEN
   `eventually (\i:I. (q:I->num->bool) i (j + 1) /\ j + 1 <= n i) u`
  MP_TAC THENL
   [ASM_REWRITE_TAC[EVENTUALLY_AND] THEN EXPAND_TAC "q" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

(* The countable family of tolerances in the proof of                        *)
(* BEAL_PCI_PROBE_EXISTS_LIMIT is 1 / (a + 1) for natural numbers a          *)
let beal_pci_probe_complete_arch = prove
 (`!e. &0 < e
       ==> ?a:num. &0 < inv(&a + &1) /\ inv(&a + &1) + inv(&a + &1) <= e`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `e / &2` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n - 1` THEN
  ASM_SMT_TAC[]);;

(* Completeness of the defect metric, for a countably incomplete ultrafilter *)
(* (the sequence of probes is F'; the limit probe carries its typing inside  *)
(* the existential)                                                          *)
let BEAL_PCI_PROBE_EXISTS_LIMIT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X (F':num->beal_probe).
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (?n:I->num. !m:num. eventually (\i. m <= n i) u) /\
        (!k:num. beal_pci_probe u L si X (F' k)) /\
        (!e. &0 < e
             ==> ?N:num. !(m:num) (n:num).
                           N <= m /\ N <= n
                           ==> beal_asym_le u
                                 (beal_pci_probe_defect u L si X (F' m) (F' n))
                                 (\i. e))
        ==> ?P. beal_pci_probe u L si X P /\
                !e. &0 < e
                    ==> ?N:num. !n:num.
                                 N <= n
                                 ==> beal_pci_probe_close u L si X (F' n) P
                                                          (\i. e)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hu") (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cauchy"))))) THEN
  ABBREV_TAC
   `G = \k:num. beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) si X (F' k)` THEN
  SUBGOAL_THEN
   `(!k:num. beal_pci_raw (u:(I)net) (L:I->beal_pm) X (G k)) /\
    (!k:num. beal_pci_probe_mk (u:(I)net) (L:I->beal_pm) si X (G k) = F' k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "raw") ASSUME_TAC) THENL
   [EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[BEAL_PCI_PROBE_REP; BEAL_PCI_PROBE_MK_REP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?NN:num->num.
        !(a:num) (m:num) (n:num).
            NN a <= m /\ NN a <= n
            ==> eventually
                 (\i:I. beal_pci_raw_defect_at (L:I->beal_pm) X si
                          (G m) (G n) i <=
                        inv(&a + &1) + inv(&a + &1)) u`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `a:num` THEN
    SUBGOAL_THEN `&0 < inv(&a + &1)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "cauchy" (MP_TAC o SPEC `inv(&a + &1)`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
      `(G:num->beal_pci_raw) m`; `(G:num->beal_pci_raw) n`]
     BEAL_PCI_PROBE_DEFECT_EQ_MK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `(:num#num)`;
    `\(z:num#num) (k:num) (i:I).
        beal_pc_good ((L:I->beal_pm) i)
          (beal_ix_prod_group (X i) (beal_pci_raw_grp (G k) i))
          (beal_pci_raw_body (G k) i) (inv(&(FST z) + &1)) /\
        ((NN:num->num) (FST z) <= SND z
         ==> beal_pci_raw_defect_at L X si (G (SND z)) (G k) i <=
             inv(&(FST z) + &1) + inv(&(FST z) + &1) /\
             beal_pci_raw_defect_at L X si (G k) (G (SND z)) i <=
             inv(&(FST z) + &1) + inv(&(FST z) + &1))`]
   BEAL_PCI_DIAGONAL) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_UNIV] THEN ANTS_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [BEAL_PC_SERIES_PAIR]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[CROSS_UNIV; COUNTABLE_CROSS; NUM_COUNTABLE];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `m:num`] THEN
    EXISTS_TAC `(NN:num->num) a` THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `eventually
       (\i:I. beal_pc_good ((L:I->beal_pm) i)
                (beal_ix_prod_group (X i) (beal_pci_raw_grp (G (k:num)) i))
                (beal_pci_raw_body (G k) i) (inv(&a + &1))) u`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[beal_pci_raw; BEAL_PC_VALID_PAIR; REAL_LT_INV];
      ALL_TAC] THEN
    ASM_CASES_TAC `(NN:num->num) a <= m` THEN
    ASM_SIMP_TAC[EVENTUALLY_AND; EVENTUALLY_TRUE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kd:I->num` (LABEL_TAC "diag")) THEN
  ABBREV_TAC
   `Pd:beal_pci_raw =
      ((\i:I. beal_pci_raw_grp ((G:num->beal_pci_raw) (kd i)) i),
       (\i:I. beal_pci_raw_env ((G:num->beal_pci_raw) (kd i)) i),
       (\i:I. beal_pci_raw_body ((G:num->beal_pci_raw) (kd i)) i))` THEN
  SUBGOAL_THEN
   `(!i:I. beal_pci_raw_grp Pd i =
           beal_pci_raw_grp ((G:num->beal_pci_raw) (kd i)) i) /\
    (!i:I. beal_pci_raw_env Pd i =
           beal_pci_raw_env ((G:num->beal_pci_raw) (kd i)) i) /\
    (!i:I. beal_pci_raw_body Pd i =
           beal_pci_raw_body ((G:num->beal_pci_raw) (kd i)) i) /\
    (!i:I. beal_pci_raw_car Pd i =
           beal_pci_raw_car ((G:num->beal_pci_raw) (kd i)) i)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Pd" THEN
    REWRITE_TAC[beal_pci_raw_grp; beal_pci_raw_env; beal_pci_raw_body;
                beal_pci_raw_car];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:I. (FINITE (group_carrier
                    (beal_pci_raw_grp ((G:num->beal_pci_raw) (kd i)) i)) /\
           abelian_group (beal_pci_raw_grp (G (kd i)) i)) /\
          beal_pci_additive_env (beal_pci_raw_grp (G (kd i)) i)
                                (beal_pci_raw_env (G (kd i)) i) /\
          beal_cone_body ((L:I->beal_pm) i)
            (ixprod (group_carrier (X i)) (beal_pci_raw_car (G (kd i)) i))
            (beal_pci_raw_body (G (kd i)) i)`
  (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM]) THENL
   [ASM_SMT_TAC[beal_pci_raw; beal_pc_groups];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pci_raw (u:(I)net) (L:I->beal_pm) X Pd` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pci_raw; BEAL_PC_VALID_PAIR; beal_pc_groups] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC o
      MATCH_MP beal_pci_probe_complete_arch) THEN
    USE_THEN "diag" (MP_TAC o SPECL [`a:num`; `0`]) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_PCI_GOOD_MONO];
    ALL_TAC] THEN
  EXISTS_TAC `beal_pci_probe_mk (u:(I)net) (L:I->beal_pm) si X Pd` THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_MK] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC o
    MATCH_MP beal_pci_probe_complete_arch) THEN
  EXISTS_TAC `(NN:num->num) a` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_pci_probe_close] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `(G:num->beal_pci_raw) n`; `Pd:beal_pci_raw`]
   BEAL_PCI_PROBE_DEFECT_EQ_MK) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Pd:beal_pci_raw`; `(G:num->beal_pci_raw) n`]
   BEAL_PCI_PROBE_DEFECT_EQ_MK) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `eventually
     (\i:I. beal_pci_raw_defect_at (L:I->beal_pm) X si (G (n:num)) Pd i <= e /\
            beal_pci_raw_defect_at L X si Pd (G n) i <= e) u`
  MP_TAC THENL
   [USE_THEN "diag" (MP_TAC o SPECL [`a:num`; `n:num`]) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN ASM_REWRITE_TAC[beal_pci_raw_defect_at] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AND] THEN STRIP_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
