(* ========================================================================= *)
(* Admissible, local and typed world values (constants, maps, pairs, tuples, *)
(* group operations) and shifts of worlds. The file defines nothing.         *)
(*                                                                           *)
(*   BEAL_PCI_WORLD_ADM_OF_FACTORS, _ADM_PAIR, _ADM_CONST,                   *)
(*   _ADM_MAP, _ADM_PI, _ADM_IXPI,                                           *)
(*   BEAL_PCI_LINEAR_ADM_IXPAIR        admissible values                     *)
(*   BEAL_PCI_WORLD_LOCAL_MAP, _LOCAL_PROD, _LOCAL_PI, _LOCAL_ATOM           *)
(*                                     local values                          *)
(*   BEAL_PCI_WORLD_TYPED_CONST, _TYPED_OF_FACTORS,                          *)
(*   _TYPED_CONGR, _TYPED_MAP, _TYPED_PAIR, _TYPED_MAP2, _TYPED_PI,          *)
(*   _TYPED_IXPI, _TYPED_NEG, _TYPED_ADD, _TYPED_SUB                         *)
(*                                     typed values                          *)
(*   BEAL_PCI_WORLD_SHIFT_SEQ_ZERO, _SHIFT_SEQ_SHIFT_SEQ, _SHIFT_SEQ_TYPED   *)
(*                                     the shifts of worlds                  *)
(*   BEAL_PCI_WORLD_SHIFT_SEQ, BEAL_PCI_WORLD_SHIFT                          *)
(*                                     a shifted world is a world of the     *)
(*                                     same series                           *)
(*   BEAL_PCI_EVENTUALLY_FORALL        a finite conjunction of eventual      *)
(*                                     properties along a net                *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* LOAD ORDER. The conjunctions of eventual properties along the charts are  *)
(* BEAL_PCI_WORLD_CHARTS_AND, which needs the diamond, so the file needs     *)
(* Beal/beal_probe_calculus_saturation_diamond.ml.                           *)
(* THE FORMS. The statements are in the form of the public laws of           *)
(* Beal/beal_probe_calculus_reading_laws_a.ml (BEAL_PC_WORLD_...) with the   *)
(* series as u, L and beal_pci_world u L W for beal_pc_world L W, so that    *)
(* a public law follows by unfolding the public definition; the laws of      *)
(* beal_pci_world_local and beal_pci_world_adm, which have no public law,    *)
(* are in the same style (they are the local parts of the public laws        *)
(* BEAL_PC_WORLD_ASSIGNS_...).                                               *)
(* - World values are x:I->beal_pc_samples->B for the admissible and the     *)
(*   typed values (any value type B: no typing hypothesis is meaningful) and *)
(*   x:beal_val for the local values.                                        *)
(* - beal_pc_series (u,L) and beal_pci_world u L W are hypotheses exactly of *)
(*   the statements that combine two eventual properties along the charts    *)
(*   (BEAL_PCI_WORLD_ADM_PAIR, _ADM_PI, _ADM_IXPI, _LOCAL_PROD, _LOCAL_PI,   *)
(*   _TYPED_PAIR, _TYPED_MAP2, _TYPED_PI, _TYPED_IXPI, _TYPED_ADD,           *)
(*   _TYPED_SUB: the diamond); the others hold for every W.                  *)
(* - Typing: BEAL_PCI_WORLD_LOCAL_ATOM needs                                 *)
(*   beal_pc_val X x; _LOCAL_PROD and _LOCAL_PI need the typing of the value *)
(*   in the product and in the codes ixpi J (the direction from the          *)
(*   components to the whole); _ADM_IXPI and _TYPED_IXPI need beal_pc_val    *)
(*   into ixpi J and FINITE J.                                               *)
(* - Tuples: BEAL_PCI_WORLD_ADM_PI and _TYPED_PI are for function-valued     *)
(*   values x:I->beal_pc_samples->K->B with a finite set J:K->bool and the   *)
(*   tuple \i w. RESTRICTION J (x i w) (without the restriction the left     *)
(*   side would depend on the values outside J); _ADM_IXPI and _TYPED_IXPI   *)
(*   are for values in the codes ixpi J; _LOCAL_PI is stated for the codes   *)
(*   only (J:idx->bool).                                                     *)
(* - Group operations: BEAL_PCI_WORLD_TYPED_NEG, _TYPED_ADD, _TYPED_SUB are  *)
(*   for the pointwise operations beal_pc_val_neg, beal_pc_val_add,          *)
(*   beal_pc_val_sub of a family X:I->(idx)group, which may be ANY family    *)
(*   (no hypothesis beal_pc_groups X). For other operations use              *)
(*   _TYPED_CONST, _TYPED_MAP, _TYPED_MAP2.                                  *)
(* - The zero shift and the sum of two shifts are \i. vec 0 and              *)
(*   \i. s i + t i.                                                          *)
(* Inputs: Beal/beal_probe_calculus_saturation_world.ml,                     *)
(* Beal/beal_probe_calculus_saturation_diamond.ml                            *)
(* (BEAL_PCI_WORLD_CHARTS_AND).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 41 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_saturation_world.ml";;
needs "Beal/beal_probe_calculus_saturation_diamond.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Admissible values: a value that factors through an admissible one, and    *)
(* pairs.                                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_WORLD_ADM_OF_FACTORS = prove
 (`!(u:(I)net) (L:I->beal_pm) W (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pci_world_adm u L W x /\
        eventually (\i. !w v. x i w = x i v ==> y i w = y i v) u
        ==> beal_pci_world_adm u L W y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_adm] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] BEAL_PCI_WORLD_CHARTS_MONO))) THEN
  X_GEN_TAC `c:beal_pci_chart` THEN
  REWRITE_TAC[beal_pci_chart_recovers; beal_pci_chart_eval] THEN DISCH_TAC THEN
  BEAL_PCI_EVENTUALLY_TAC THEN MESON_TAC[]);;

let BEAL_PCI_WORLD_ADM_PAIR = prove
 (`!(u:(I)net) (L:I->beal_pm) W (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_adm u L W x /\ beal_pci_world_adm u L W y
        ==> beal_pci_world_adm u L W (\i w. x i w,y i w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_adm] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `\c. beal_pci_chart_recovers (u:(I)net) c (x:I->beal_pc_samples->B)`;
    `\c. beal_pci_chart_recovers (u:(I)net) c (y:I->beal_pc_samples->C)`]
   BEAL_PCI_WORLD_CHARTS_AND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_PCI_WORLD_CHARTS_MONO) THEN
  X_GEN_TAC `c:beal_pci_chart` THEN
  REWRITE_TAC[beal_pci_chart_recovers; beal_pci_chart_eval; PAIR_EQ] THEN
  STRIP_TAC THEN BEAL_PCI_EVENTUALLY_TAC THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Admissible and local values. Most proofs are those of the public laws of  *)
(* Beal/beal_probe_calculus_reading_laws_a.ml, which unfold the model, with  *)
(* the series as u, L.                                                       *)
(* ------------------------------------------------------------------------- *)

(* A finite conjunction of properties that hold eventually along a net *)
let BEAL_PCI_EVENTUALLY_FORALL = prove
 (`!(net:(I)net) (J:K->bool) p.
        FINITE J /\ (!j. j IN J ==> eventually (p j) net)
        ==> eventually (\i. !j. j IN J ==> p j i) net`,
  MATCH_ACCEPT_TAC RH_PRICE_LIMIT_FORALL);;

let BEAL_PCI_WORLD_ADM_CONST = prove
 (`!(u:(I)net) (L:I->beal_pm) W (f:I->B).
        beal_pci_world_adm u L W (\i w. f i)`,
  ASM_SIMP_TAC[beal_pci_world_adm; beal_pci_chart_recovers; beal_pci_chart_eval;
    EVENTUALLY_TRUE; BEAL_PCI_WORLD_CHARTS_TRUE]);;

let BEAL_PCI_WORLD_ADM_MAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W (x:I->beal_pc_samples->B) (f:I->B->C).
        beal_pci_world_adm u L W x
        ==> beal_pci_world_adm u L W (\i w. f i (x i w))`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_ADM_OF_FACTORS; ALWAYS_EVENTUALLY]);;

(* BEAL_PCI_WORLD_ADM_PAIR on codes of pairs                                 *)
let BEAL_PCI_LINEAR_ADM_IXPAIR = prove
 (`!(u:(I)net) (L:I->beal_pm) W (x:beal_val) (z:beal_val).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_adm u L W x /\ beal_pci_world_adm u L W z
        ==> beal_pci_world_adm u L W (\i w. ixpair (x i w) (z i w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `\(i:I) (w:beal_pc_samples). (x:beal_val) i w,(z:beal_val) i w`;
    `\(i:I) (p:idx#idx). ixpair (FST p) (SND p)`]
   BEAL_PCI_WORLD_ADM_MAP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_ADM_PAIR THEN ASM_REWRITE_TAC[]);;

(* Tuples of function-valued values: the index set is a finite set J of any  *)
(* type K, the value is the tuple restricted to J                            *)
let BEAL_PCI_WORLD_ADM_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) W (J:K->bool) (x:I->beal_pc_samples->K->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J
        ==> (beal_pci_world_adm u L W (\i w. RESTRICTION J (x i w)) <=>
             !j. j IN J ==> beal_pci_world_adm u L W (\i w. x i w j))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`\(i:I) (g:K->B). g (j:K)`] o MATCH_MP
      BEAL_PCI_WORLD_ADM_MAP) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_world_adm] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `J:K->bool`;
    `\(j:K) (c:beal_pci_chart).
        beal_pci_chart_recovers (u:(I)net) c
          (\i w. (x:I->beal_pc_samples->K->B) i w j)`]
   BEAL_PCI_WORLD_CHARTS_FORALL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_PCI_WORLD_CHARTS_MONO) THEN
  X_GEN_TAC `c:beal_pci_chart` THEN
  REWRITE_TAC[beal_pci_chart_recovers; beal_pci_chart_eval] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    BEAL_PCI_EVENTUALLY_FORALL)) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; FUN_EQ_THM; RESTRICTION]);;

(* Tuples, for values in the codes ixpi J *)
let BEAL_PCI_WORLD_ADM_IXPI = prove
 (`!(u:(I)net) (L:I->beal_pm) W (J:K->bool) (X:K->I->idx->bool) x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J /\
        beal_pc_val (\i. ixpi J (\j. X j i)) x
        ==> (beal_pci_world_adm u L W x <=>
             !j. j IN J
                 ==> beal_pci_world_adm u L W (\i w. ixapp J (x i w) j))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`\(i:I) (z:idx). ixapp (J:K->bool) z (j:K)`] o
      MATCH_MP BEAL_PCI_WORLD_ADM_MAP) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
      `\(i:I) (w:beal_pc_samples).
          RESTRICTION (J:K->bool) (\j. ixapp J ((x:beal_val) i w) j)`;
      `\(i:I) (g:K->idx). ixfun (J:K->bool) g`]
     BEAL_PCI_WORLD_ADM_MAP) THEN
    ASM_SIMP_TAC[BEAL_PCI_WORLD_ADM_PI] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ASM_SMT_TAC[beal_pc_val;
      TR_BASIC_IXFUN_EQ; RESTRICTION; TR_BASIC_IXFUN_IXAPP]]);;

let BEAL_PCI_WORLD_LOCAL_MAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W A B x f.
        beal_pci_world_local u L W A x /\
        eventually (\i. beal_cone_env_local (A i) (B i) (f i)) u
        ==> beal_pci_world_local u L W B (\i w. f i (x i w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_local] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_ADM_MAP];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      (ONCE_REWRITE_RULE[CONJ_SYM] BEAL_PCI_WORLD_CHARTS_MONO))) THEN
    X_GEN_TAC `c:beal_pci_chart` THEN
    REWRITE_TAC[beal_pci_ctx_local; beal_pci_chart_eval] THEN
    UNDISCH_TAC
     `eventually (\i. beal_cone_env_local ((A:I->beal_env) i) (B i)
                        ((f:I->idx->idx) i)) (u:(I)net)` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[beal_cone_env_local]]);;

let BEAL_PCI_WORLD_LOCAL_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) W A B z.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pc_val (\i. ixprod (beal_cone_env_carrier (A i))
                               (beal_cone_env_carrier (B i))) z
        ==> (beal_pci_world_local u L W
               (\i. beal_cone_env_prod (A i) (B i)) z <=>
             beal_pci_world_local u L W A (\i w. ixfst (z i w)) /\
             beal_pci_world_local u L W B (\i w. ixsnd (z i w)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
        `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
        `A:I->beal_env`; `z:beal_val`; `\i:I. ixfst`]
       BEAL_PCI_WORLD_LOCAL_MAP) THEN
      ASM_REWRITE_TAC[BEAL_CONE_ENV_LOCAL_FST; EVENTUALLY_TRUE];
      MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
        `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
        `B:I->beal_env`; `z:beal_val`; `\i:I. ixsnd`]
       BEAL_PCI_WORLD_LOCAL_MAP) THEN
      ASM_REWRITE_TAC[BEAL_CONE_ENV_LOCAL_SND; EVENTUALLY_TRUE]];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_world_local] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_ADM_PAIR; BEAL_PCI_WORLD_ADM_OF_FACTORS;
     ALWAYS_EVENTUALLY; beal_pc_val; TR_BASIC_IXPROD_FST_SND];
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
      `\c. beal_pci_ctx_local (u:(I)net)
             (beal_pci_world_ctx (L:I->beal_pm) W c) A
             (beal_pci_chart_eval c (\i w. ixfst ((z:beal_val) i w)))`;
      `\c. beal_pci_ctx_local (u:(I)net)
             (beal_pci_world_ctx (L:I->beal_pm) W c) B
             (beal_pci_chart_eval c (\i w. ixsnd ((z:beal_val) i w)))`]
     BEAL_PCI_WORLD_CHARTS_AND) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_PCI_WORLD_CHARTS_MONO) THEN
    X_GEN_TAC `c:beal_pci_chart` THEN
    REWRITE_TAC[beal_pci_ctx_local; beal_pci_chart_eval;
                GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; beal_pc_val; BEAL_CONE_ENV_LOCAL_PROD]]);;

(* The index set is a finite set J of idx, the value has its values in the   *)
(* codes ixpi J of the tuples                                                *)
let BEAL_PCI_WORLD_LOCAL_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) W J (A:idx->I->beal_env) x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J /\
        beal_pc_val (\i. ixpi J (\j. beal_cone_env_carrier (A j i))) x
        ==> (beal_pci_world_local u L W
               (\i. beal_cone_env_pi J (\j. A j i)) x <=>
             !j. j IN J
                 ==> beal_pci_world_local u L W (A j)
                       (\i w. ixapp J (x i w) j))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
      `\i:I. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i)`;
      `(A:idx->I->beal_env) j`; `x:beal_val`;
      `\(i:I) (z:idx). ixapp (J:idx->bool) z (j:idx)`]
     BEAL_PCI_WORLD_LOCAL_MAP) THEN
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; beal_cone_env_local; BEAL_CONE_ENV_PI];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
   [FORALL_AND_THM; TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
    beal_pci_world_local]) THEN
  SUBGOAL_THEN
   `!i w. (x:beal_val) i w IN
          ixpi J (\j. beal_cone_env_carrier ((A:idx->I->beal_env) j i))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_world_local] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `J:idx->bool`;
      `\(j:idx) (i:I). beal_cone_env_carrier ((A:idx->I->beal_env) j i)`;
      `x:beal_val`] BEAL_PCI_WORLD_ADM_IXPI) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
      `J:idx->bool`;
      `\(j:idx) (c:beal_pci_chart).
          beal_pci_ctx_local (u:(I)net)
            (beal_pci_world_ctx L W c) ((A:idx->I->beal_env) j)
            (beal_pci_chart_eval c
               (\i w. ixapp (J:idx->bool) ((x:beal_val) i w) j))`]
     BEAL_PCI_WORLD_CHARTS_FORALL) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_PCI_WORLD_CHARTS_MONO) THEN
    X_GEN_TAC `c:beal_pci_chart` THEN
    REWRITE_TAC[beal_pci_ctx_local; beal_pci_chart_eval] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      BEAL_PCI_EVENTUALLY_FORALL)) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; beal_cone_env_local; BEAL_CONE_ENV_PI]]);;

let BEAL_PCI_WORLD_LOCAL_ATOM = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (X:I->idx->bool) x.
        beal_pc_val X x
        ==> (beal_pci_world_local u L W
               (\i. beal_cone_env_atom si (X i)) x <=>
             beal_pci_world_typed u L W si x)`,
  ASM_SIMP_TAC[beal_pci_world_local; beal_pci_world_typed; beal_pci_ctx_local;
    beal_pci_ctx_typed; beal_pci_chart_eval; beal_pc_val;
    BEAL_CONE_ENV_LOCAL_ATOM]);;

(* ------------------------------------------------------------------------- *)
(* Typed values.                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_WORLD_TYPED_CONST = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (f:I->B).
        beal_pci_world_typed u L W si (\i w. f i)`,
  ASM_SIMP_TAC[beal_pci_world_typed; beal_pci_world_adm; beal_pci_chart_recovers;
    beal_pci_chart_eval; beal_pci_ctx_typed; beal_cone_env_typed; EVENTUALLY_TRUE;
    BEAL_PCI_WORLD_CHARTS_TRUE]);;

let BEAL_PCI_WORLD_TYPED_OF_FACTORS = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pci_world_typed u L W si x /\
        eventually (\i. !w v. x i w = x i v ==> y i w = y i v) u
        ==> beal_pci_world_typed u L W si y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_world_typed] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_WORLD_ADM_OF_FACTORS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] BEAL_PCI_WORLD_CHARTS_MONO))) THEN
  X_GEN_TAC `c:beal_pci_chart` THEN
  REWRITE_TAC[beal_pci_ctx_typed; beal_pci_chart_eval] THEN
  UNDISCH_TAC
   `eventually (\i. !w v. (x:I->beal_pc_samples->B) i w = x i v
                          ==> (y:I->beal_pc_samples->C) i w = y i v)
               (u:(I)net)` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; beal_cone_env_typed]);;

let BEAL_PCI_WORLD_TYPED_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (x:I->beal_pc_samples->B) x'.
        beal_pci_world_typed u L W si x /\
        eventually (\i. x i = x' i) u
        ==> beal_pci_world_typed u L W si x'`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_TYPED_OF_FACTORS; EVENTUALLY_MONO]);;

let BEAL_PCI_WORLD_TYPED_MAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (x:I->beal_pc_samples->B) (f:I->B->C).
        beal_pci_world_typed u L W si x
        ==> beal_pci_world_typed u L W si (\i w. f i (x i w))`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_TYPED_OF_FACTORS; ALWAYS_EVENTUALLY]);;

let BEAL_PCI_WORLD_TYPED_PAIR = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_typed u L W si x /\ beal_pci_world_typed u L W si y
        ==> beal_pci_world_typed u L W si (\i w. x i w,y i w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_world_typed] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_WORLD_ADM_PAIR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `\c. beal_pci_ctx_typed (u:(I)net)
           (beal_pci_world_ctx L W c) si
           (beal_pci_chart_eval c (x:I->beal_pc_samples->B))`;
    `\c. beal_pci_ctx_typed (u:(I)net)
           (beal_pci_world_ctx L W c) si
           (beal_pci_chart_eval c (y:I->beal_pc_samples->C))`]
   BEAL_PCI_WORLD_CHARTS_AND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_PCI_WORLD_CHARTS_MONO) THEN
  X_GEN_TAC `c:beal_pci_chart` THEN
  REWRITE_TAC[beal_pci_ctx_typed; beal_pci_chart_eval;
              GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; beal_cone_env_typed]);;

let BEAL_PCI_WORLD_TYPED_MAP2 = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C) (f:I->B->C->D).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_typed u L W si x /\ beal_pci_world_typed u L W si y
        ==> beal_pci_world_typed u L W si (\i w. f i (x i w) (y i w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
    `\(i:I) (w:beal_pc_samples). (x i w:B),(y i w:C)`;
    `\(i:I) (p:B#C). (f:I->B->C->D) i (FST p) (SND p)`]
   BEAL_PCI_WORLD_TYPED_MAP) THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_TYPED_PAIR]);;

(* Tuples of function-valued values: the index set is a finite set J of any  *)
(* type K, the value is the tuple restricted to J                            *)
let BEAL_PCI_WORLD_TYPED_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (J:K->bool) (x:I->beal_pc_samples->K->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J
        ==> (beal_pci_world_typed u L W si (\i w. RESTRICTION J (x i w)) <=>
             !j. j IN J ==> beal_pci_world_typed u L W si (\i w. x i w j))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`\(i:I) (g:K->B). g (j:K)`] o MATCH_MP
      BEAL_PCI_WORLD_TYPED_MAP) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
   [FORALL_AND_THM; TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
    beal_pci_world_typed]) THEN
  ASM_SIMP_TAC[beal_pci_world_typed; BEAL_PCI_WORLD_ADM_PI] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `J:K->bool`;
    `\(j:K) (c:beal_pci_chart).
        beal_pci_ctx_typed (u:(I)net)
          (beal_pci_world_ctx L W c) si
          (beal_pci_chart_eval c
             (\i w. (x:I->beal_pc_samples->K->B) i w j))`]
   BEAL_PCI_WORLD_CHARTS_FORALL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_PCI_WORLD_CHARTS_MONO) THEN
  X_GEN_TAC `c:beal_pci_chart` THEN
  REWRITE_TAC[beal_pci_ctx_typed; beal_pci_chart_eval;
              beal_cone_env_typed] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    BEAL_PCI_EVENTUALLY_FORALL)) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; FUN_EQ_THM; RESTRICTION]);;

(* Tuples, for values in the codes ixpi J *)
let BEAL_PCI_WORLD_TYPED_IXPI = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (J:K->bool) (X:K->I->idx->bool) x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J /\
        beal_pc_val (\i. ixpi J (\j. X j i)) x
        ==> (beal_pci_world_typed u L W si x <=>
             !j. j IN J
                 ==> beal_pci_world_typed u L W si (\i w. ixapp J (x i w) j))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`\(i:I) (z:idx). ixapp (J:K->bool) z (j:K)`] o
      MATCH_MP BEAL_PCI_WORLD_TYPED_MAP) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
      `\(i:I) (w:beal_pc_samples).
          RESTRICTION (J:K->bool) (\j. ixapp J ((x:beal_val) i w) j)`;
      `\(i:I) (g:K->idx). ixfun (J:K->bool) g`]
     BEAL_PCI_WORLD_TYPED_MAP) THEN
    ASM_SIMP_TAC[BEAL_PCI_WORLD_TYPED_PI] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ASM_SMT_TAC[beal_pc_val;
      TR_BASIC_IXFUN_EQ; RESTRICTION; TR_BASIC_IXFUN_IXAPP]]);;

let BEAL_PCI_WORLD_TYPED_NEG = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (X:I->(idx)group) x.
        beal_pci_world_typed u L W si x
        ==> beal_pci_world_typed u L W si (beal_pc_val_neg X x)`,
  ASM_SIMP_TAC[beal_pc_val_neg; BEAL_PCI_WORLD_TYPED_MAP]);;

let BEAL_PCI_WORLD_TYPED_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (X:I->(idx)group) x x'.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_typed u L W si x /\ beal_pci_world_typed u L W si x'
        ==> beal_pci_world_typed u L W si (beal_pc_val_add X x x')`,
  ASM_SIMP_TAC[beal_pc_val_add; BEAL_PCI_WORLD_TYPED_MAP2]);;

let BEAL_PCI_WORLD_TYPED_SUB = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (X:I->(idx)group) x x'.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_typed u L W si x /\ beal_pci_world_typed u L W si x'
        ==> beal_pci_world_typed u L W si (beal_pc_val_sub X x x')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_val_sub] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`; `x:beal_val`;
    `x':beal_val`;
    `\(i:I) a b. group_mul ((X:I->(idx)group) i) a (group_inv (X i) b)`]
   BEAL_PCI_WORLD_TYPED_MAP2) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The shifts of worlds.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_WORLD_SHIFT_SEQ_ZERO = prove
 (`!W:beal_pc_world. beal_pci_world_shift_seq W (\i. vec 0) = W`,
  REWRITE_TAC[beal_pci_world_shift_seq;
              BEAL_PCI_WORLD_EQ; BEAL_PCI_WORLD_MK; VECTOR_ADD_RID; ETA_AX]);;

let BEAL_PCI_WORLD_SHIFT_SEQ_SHIFT_SEQ = prove
 (`!(W:beal_pc_world) s t.
        beal_pci_world_shift_seq (beal_pci_world_shift_seq W s) t =
        beal_pci_world_shift_seq W (\i. s i + t i)`,
  REWRITE_TAC[beal_pci_world_shift_seq;
              BEAL_PCI_WORLD_MK; VECTOR_ADD_ASSOC]);;

let BEAL_PCI_WORLD_SHIFT_SEQ_TYPED = prove
 (`!(u:(I)net) (L:I->beal_pm) W s si (x:I->beal_pc_samples->B).
        beal_pci_world_typed u L (beal_pci_world_shift_seq W s) si x <=>
        beal_pci_world_typed u L W si x`,
  REWRITE_TAC[beal_pci_world_typed; beal_pci_world_adm; beal_pci_world_charts;
              beal_pci_world_shift_seq; BEAL_PCI_WORLD_MK;
              beal_pci_world_ctx; beal_pci_ctx_typed;
              beal_pci_ctx_shift; beal_pci_ctx_env]);;

(* ------------------------------------------------------------------------- *)
(* Shifted worlds: the typing.                                               *)
(* ------------------------------------------------------------------------- *)

(* A shifted world is a world of the same series *)
let BEAL_PCI_WORLD_SHIFT_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) W s.
        beal_pci_world u L (beal_pci_world_shift_seq W s) <=> beal_pci_world u L W`,
  REWRITE_TAC[beal_pci_world; beal_pci_world_shift_seq; BEAL_PCI_WORLD_MK]);;

let BEAL_PCI_WORLD_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) W a.
        beal_pci_world u L (beal_pci_world_shift W a) <=> beal_pci_world u L W`,
  REWRITE_TAC[beal_pci_world_shift; BEAL_PCI_WORLD_SHIFT_SEQ]);;

type_invention_error := false;;
