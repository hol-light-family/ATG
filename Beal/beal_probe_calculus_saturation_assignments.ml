(* ========================================================================= *)
(* The world predicates beal_pci_world_at_seq, beal_pci_world_at and         *)
(* beal_pci_world_assigns: constants, maps, pairs, tuples, shifts;           *)
(* finiteness of typed values; every admissible value sits at some height    *)
(* (part of the internal model of the probe calculus). The file defines      *)
(* nothing.                                                                  *)
(*                                                                           *)
(* THE STATEMENTS ARE THE INTERNAL FORMS OF THE PUBLIC LAWS of               *)
(* Beal/beal_probe_calculus_reading_laws_a.ml: the same text with the series *)
(* as u, L and the internal constants (beal_pci_world_at_seq u L W s x for   *)
(* beal_pc_world_at_seq L W s x, beal_pc_series (u,L), beal_pci_world u L W, *)
(* eventually .. u), so that each public law BEAL_PC_WORLD_... follows from  *)
(* BEAL_PCI_WORLD_... by unfolding the public definitions.                   *)
(*                                                                           *)
(* Theorems (prefix BEAL_PCI_WORLD), in the order of the file:               *)
(* _SHIFT_SEQ_CTX, _ASSIGNS_IFF, _AT_SEQ_CONST, _ASSIGNS_ZERO,               *)
(* _ASSIGNS_LOC, _ASSIGNS_TYPED, _AT_SEQ_COOL, _AT_COOL, _AT_SEQ_COOL_ON,    *)
(* _AT_SEQ_OF_FACTORS, _AT_SEQ_CONGR, _AT_SEQ_MAP, _AT_SEQ_PAIR,             *)
(* _AT_SEQ_PI, _AT_SEQ_IXPI, _AT_OF_FACTORS, _AT_MAP, _AT_IXPI,              *)
(* _ASSIGNS_MAP, _ASSIGNS_PI, _SHIFT_SEQ_AT_SEQ, _ASSIGNS_SHIFT,             *)
(* _TYPED_FINITE, _ADM_EXISTS_AT.                                            *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml. In this file, as in the public    *)
(* laws:                                                                     *)
(* - A world is W with beal_pci_world u L W; it and beal_pc_series (u,L)     *)
(*   are hypotheses of every statement EXCEPT those that are proved without  *)
(*   them (BEAL_PCI_WORLD_ASSIGNS_ZERO, _ASSIGNS_LOC, _ASSIGNS_TYPED hold    *)
(*   for every W).                                                           *)
(* - beal_pci_world_at_seq, beal_pci_world_at (and beal_pci_world_typed,     *)
(*   beal_pci_world_adm) take values of any type: x:I->beal_pc_samples->B    *)
(*   with a type variable B; a family of maps is f:I->B->C, a pair of        *)
(*   values is the pair; these statements have no typing hypothesis.         *)
(*   beal_pci_world_assigns takes x:beal_val; the typing                     *)
(*   beal_pc_val (carriers) x is a hypothesis exactly where the conclusion   *)
(*   or one side of an equivalence needs the carrier                         *)
(*   (BEAL_PCI_WORLD_ASSIGNS_PI).                                            *)
(* - up (t i) is beal_cone_up (t i); the zero site is vec 0; s - t and -s on *)
(*   sequences of sites are \i. s i - t i and \i. --(s i); r in the sector   *)
(*   is r IN beal_cone_sector_set si; the range of x i is                    *)
(*   IMAGE (x i) (:beal_pc_samples).                                         *)
(* - The laws of tuples are stated twice: for function-valued values         *)
(*   x:I->beal_pc_samples->K->B on a finite set J:K->bool, with the tuple    *)
(*   \i w. RESTRICTION J (x i w) (BEAL_PCI_WORLD_AT_SEQ_PI), and             *)
(*   for values in the codes ixpi J (_AT_SEQ_IXPI, _AT_IXPI, proved from     *)
(*   _AT_SEQ_PI and _AT_SEQ_MAP).                                            *)
(* - BEAL_PCI_WORLD_SHIFT_SEQ_CTX is an equation between contexts: it needs  *)
(*   the chart to be a chart of the series (the bodies are shifted twice).   *)
(* - BEAL_PCI_WORLD_TYPED_FINITE needs the world to be a world of the        *)
(*   series.                                                                 *)
(*                                                                           *)
(* Proofs. The seven primitive laws BEAL_PCI_WORLD_AT_SEQ_CONST,             *)
(* _AT_SEQ_COOL, _AT_SEQ_COOL_ON, _AT_SEQ_OF_FACTORS, _AT_SEQ_PAIR,          *)
(* _AT_SEQ_PI, _SHIFT_SEQ_AT_SEQ are proved from the laws                    *)
(* BEAL_PCI_CTX_AT_... of Beal/beal_probe_calculus_free_probes.ml at the     *)
(* charts of the world (with BEAL_PCI_WORLD_CHARTS_MONO_CHART and            *)
(* BEAL_PCI_WORLD_CTX of Beal/beal_probe_calculus_saturation_transport.ml),  *)
(* and BEAL_PCI_WORLD_ADM_EXISTS_AT from BEAL_PCI_CTX_EXISTS_AT,             *)
(* BEAL_PCI_CTX_AT_MAP and BEAL_PCI_WORLD_LIFT_AT. The other statements      *)
(* unfold the model or follow from statements of this file. No proof uses a  *)
(* cost law directly (the proofs use the theorems of                         *)
(* Beal/beal_probe_calculus_free_probes.ml, which has the needs line of      *)
(* Beal/beal_cone.ml).                                                       *)
(* Inputs: Beal/beal_probe_calculus_saturation_transport.ml; the proofs use  *)
(* the theorems of Beal/beal_probe_calculus_saturation_typing.ml and         *)
(* Beal/beal_probe_calculus_saturation_diamond.ml                            *)
(* (BEAL_PCI_WORLD_ADM_OF_FACTORS, _ADM_PAIR, _ADM_CONST, _ADM_PI,           *)
(* _LOCAL_MAP, _LOCAL_PI,                                                    *)
(* _CHARTS_MONO, _CHARTS_TRUE, _CHARTS_AND, _CHARTS_FORALL, _CHARTS_EXISTS,  *)
(* BEAL_PCI_EVENTUALLY_FORALL) and of                                        *)
(* Beal/beal_probe_calculus_free_probes.ml (BEAL_PCI_CTX_AT_CONST,           *)
(* _AT_COOL, _AT_COOL_ON, _AT_OF_FACTORS, _AT_PAIR, _AT_PI, _AT_SHIFT,       *)
(* _AT_MAP, BEAL_PCI_CTX_EXISTS_AT).                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 48 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_saturation_transport.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* An equation of contexts: the bodies of the chart are shifted twice. *)
let BEAL_PCI_WORLD_SHIFT_SEQ_CTX = prove
 (`!(u:(I)net) (L:I->beal_pm) W s c.
        beal_pc_series (u,L) /\ beal_pci_chart u L c
        ==> beal_pci_world_ctx L (beal_pci_world_shift_seq W s) c =
            beal_pci_ctx_shift L (beal_pci_world_ctx L W c) s`,
  ASM_SIMP_TAC[BEAL_PC_SERIES_PAIR; beal_pci_chart; beal_pci_ctx; beal_pci_world_ctx;
    beal_pci_world_shift_seq; BEAL_PCI_WORLD_MK; beal_pci_ctx_shift; beal_pci_ctx_env;
    beal_pci_ctx_body; beal_pci_ctx_car; BEAL_CONE_BODY_SHIFT_SHIFT]);;

(* HELPER LEMMA (not a law: it mentions the model): beal_pci_world_assigns   *)
(* is beal_pci_world_local and beal_pci_world_at at the zero site. The laws  *)
(* of beal_pci_world_assigns below are proved from it, the laws of           *)
(* beal_pci_world_at and the model.                                          *)
let BEAL_PCI_WORLD_ASSIGNS_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) W A x.
        beal_pc_series (u,L) /\ beal_pci_world u L W
        ==> (beal_pci_world_assigns u L W A x <=>
             beal_pci_world_local u L W A x /\
             beal_pci_world_at u L W (vec 0) x)`,
  ASM_SMT_TAC[beal_pci_world_assigns; beal_pci_world_local; beal_pci_world_at;
    beal_pci_world_at_seq;
    beal_pci_ctx_assigns; BEAL_PCI_WORLD_CHARTS_MONO; BEAL_PCI_WORLD_CHARTS_AND]);;

(* From BEAL_PCI_CTX_AT_CONST at the charts. *)
let BEAL_PCI_WORLD_AT_SEQ_CONST = prove
 (`!(u:(I)net) (L:I->beal_pm) W s (f:I->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W
        ==> beal_pci_world_at_seq u L W s (\i w. f i)`,
  ASM_SMT_TAC[beal_pci_world_at_seq; BEAL_PCI_WORLD_ADM_CONST; BEAL_PCI_WORLD_CHARTS_MONO_CHART;
    BEAL_PCI_WORLD_CHARTS_TRUE; beal_pci_chart_eval; BEAL_PCI_CTX_AT_CONST;
    BEAL_PCI_WORLD_CTX]);;

let BEAL_PCI_WORLD_ASSIGNS_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) W A x.
        beal_pci_world_assigns u L W A x
        ==> beal_pci_world_at u L W (vec 0) x`,
  ASM_SMT_TAC[beal_pci_world_assigns; beal_pci_world_at; beal_pci_world_at_seq;
    BEAL_PCI_WORLD_CHARTS_MONO; beal_pci_ctx_assigns]);;

(* For every W. *)
let BEAL_PCI_WORLD_ASSIGNS_LOC = prove
 (`!(u:(I)net) (L:I->beal_pm) W A x.
        beal_pci_world_assigns u L W A x
        ==> beal_pci_world_local u L W A x`,
  ASM_SMT_TAC[beal_pci_world_assigns; beal_pci_world_local; BEAL_PCI_WORLD_CHARTS_MONO;
    beal_pci_ctx_assigns]);;

let BEAL_PCI_WORLD_ASSIGNS_TYPED = prove
 (`!(u:(I)net) (L:I->beal_pm) W A si x (f:I->idx->B).
        beal_pci_world_assigns u L W A x /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u
        ==> beal_pci_world_typed u L W si (\i w. f i (x i w))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_world_assigns;
              beal_pci_world_typed] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_ADM_OF_FACTORS; ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] BEAL_PCI_WORLD_CHARTS_MONO))) THEN
  X_GEN_TAC `c:beal_pci_chart` THEN
  REWRITE_TAC[beal_pci_ctx_assigns; beal_pci_ctx_local; beal_pci_ctx_typed;
              beal_pci_chart_eval] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC
   `eventually (\i. beal_cone_env_typed ((A:I->beal_env) i) si
                      ((f:I->idx->B) i)) ((u:(I)net))` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN
  REWRITE_TAC[beal_cone_env_typed; beal_cone_env_local] THEN MESON_TAC[]);;

(* From BEAL_PCI_CTX_AT_COOL at the charts. *)
let BEAL_PCI_WORLD_AT_SEQ_COOL = prove
 (`!(u:(I)net) (L:I->beal_pm) W s t (x:I->beal_pc_samples->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_at_seq u L W s x /\
        eventually
         (\i. !r. beal_cone_temp r (t i) <= beal_cone_temp r (s i)) u
        ==> beal_pci_world_at_seq u L W t x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_at_seq] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_PCI_WORLD_CHARTS_MONO_CHART_OF) THEN
  ASM_SMT_TAC[BEAL_PCI_CTX_AT_COOL; BEAL_PCI_WORLD_CTX]);;

let BEAL_PCI_WORLD_AT_COOL = prove
 (`!(u:(I)net) (L:I->beal_pm) W a b (x:I->beal_pc_samples->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_at u L W a x /\
        (!r. beal_cone_temp r b <= beal_cone_temp r a)
        ==> beal_pci_world_at u L W b x`,
  REWRITE_TAC[beal_pci_world_at] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_AT_SEQ_COOL THEN
  EXISTS_TAC `(\i. a):I->real^2` THEN
  ASM_REWRITE_TAC[EVENTUALLY_TRUE]);;

(* From BEAL_PCI_CTX_AT_COOL_ON at the charts. *)
let BEAL_PCI_WORLD_AT_SEQ_COOL_ON = prove
 (`!(u:(I)net) (L:I->beal_pm) W si s t (x:I->beal_pc_samples->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_at_seq u L W s x /\ beal_pci_world_typed u L W si x /\
        eventually
         (\i. !r. r IN beal_cone_sector_set si
                  ==> beal_cone_temp r (t i) <= beal_cone_temp r (s i))
         u
        ==> beal_pci_world_at_seq u L W t x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_world_at_seq; beal_pci_world_typed] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_CHARTS_MONO_CHART THEN
  EXISTS_TAC
   `\c. beal_pci_ctx_at (u:(I)net) (L:I->beal_pm) (beal_pci_world_ctx L W c)
          s (beal_pci_chart_eval c (x:I->beal_pc_samples->B)) /\
        beal_pci_ctx_typed u (beal_pci_world_ctx L W c) si
          (beal_pci_chart_eval c x)` THEN
  ASM_SMT_TAC[BEAL_PCI_CTX_AT_COOL_ON; BEAL_PCI_WORLD_CTX; BEAL_PCI_WORLD_CHARTS_AND]);;

(* From BEAL_PCI_WORLD_ADM_OF_FACTORS and BEAL_PCI_CTX_AT_OF_FACTORS at the  *)
(* charts.                                                                   *)
let BEAL_PCI_WORLD_AT_SEQ_OF_FACTORS = prove
 (`!(u:(I)net) (L:I->beal_pm) W s (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_at_seq u L W s x /\
        eventually (\i. !w v. x i w = x i v ==> y i w = y i v) u
        ==> beal_pci_world_at_seq u L W s y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_at_seq] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_WORLD_ADM_OF_FACTORS];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_PCI_WORLD_CHARTS_MONO_CHART_OF) THEN
  ASM_SMT_TAC[BEAL_PCI_CTX_AT_OF_FACTORS; BEAL_PCI_WORLD_CTX; EVENTUALLY_MONO;
    beal_pci_chart_eval]);;

let BEAL_PCI_WORLD_AT_SEQ_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) W s (x:I->beal_pc_samples->B) x'.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_at_seq u L W s x /\
        eventually (\i. x i = x' i) u
        ==> beal_pci_world_at_seq u L W s x'`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_AT_SEQ_OF_FACTORS; EVENTUALLY_MONO]);;

let BEAL_PCI_WORLD_AT_SEQ_MAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W s (x:I->beal_pc_samples->B) (f:I->B->C).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_at_seq u L W s x
        ==> beal_pci_world_at_seq u L W s (\i w. f i (x i w))`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_AT_SEQ_OF_FACTORS; ALWAYS_EVENTUALLY]);;

(* From BEAL_PCI_WORLD_ADM_PAIR and BEAL_PCI_CTX_AT_PAIR at the charts. *)
let BEAL_PCI_WORLD_AT_SEQ_PAIR = prove
 (`!(u:(I)net) (L:I->beal_pm) W s (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_at_seq u L W s x /\ beal_pci_world_at_seq u L W s y
        ==> beal_pci_world_at_seq u L W s (\i w. x i w,y i w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_at_seq] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_WORLD_ADM_PAIR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_CHARTS_MONO_CHART THEN
  EXISTS_TAC
   `\c. beal_pci_ctx_at (u:(I)net) (L:I->beal_pm) (beal_pci_world_ctx L W c)
          s (beal_pci_chart_eval c (x:I->beal_pc_samples->B)) /\
        beal_pci_ctx_at u L (beal_pci_world_ctx L W c)
          s (beal_pci_chart_eval c (y:I->beal_pc_samples->C))` THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_AT_PAIR; BEAL_PCI_WORLD_CTX; beal_pci_chart_eval;
    BEAL_PCI_WORLD_CHARTS_AND]);;

(* Tuples, for function-valued values (from BEAL_PCI_WORLD_ADM_PI and        *)
(* BEAL_PCI_CTX_AT_PI at the charts).                                        *)
let BEAL_PCI_WORLD_AT_SEQ_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) W s (J:K->bool) (x:I->beal_pc_samples->K->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J
        ==> (beal_pci_world_at_seq u L W s (\i w. RESTRICTION J (x i w)) <=>
             !j. j IN J ==> beal_pci_world_at_seq u L W s (\i w. x i w j))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `s:I->real^2`;
      `\(i:I) (w:beal_pc_samples).
          RESTRICTION (J:K->bool) ((x:I->beal_pc_samples->K->B) i w)`;
      `\(i:I) (g:K->B). g (j:K)`]
     BEAL_PCI_WORLD_AT_SEQ_MAP) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
   [FORALL_AND_THM; TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
    beal_pci_world_at_seq]) THEN
  REWRITE_TAC[beal_pci_world_at_seq] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_WORLD_ADM_PI]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_CHARTS_MONO_CHART THEN
  EXISTS_TAC
   `\c. !j:K. j IN J
              ==> beal_pci_ctx_at (u:(I)net) (L:I->beal_pm)
                    (beal_pci_world_ctx L W c) s
                    (beal_pci_chart_eval c
                       (\i w. (x:I->beal_pc_samples->K->B) i w j))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_AT_PI; BEAL_PCI_WORLD_CTX; beal_pci_chart_eval];
    ASM_SIMP_TAC[BEAL_PCI_WORLD_CHARTS_FORALL]]);;

(* Tuples, for values in the codes ixpi J of tuples *)
let BEAL_PCI_WORLD_AT_SEQ_IXPI = prove
 (`!(u:(I)net) (L:I->beal_pm) W s (J:K->bool) (X:K->I->idx->bool) x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J /\
        beal_pc_val (\i. ixpi J (\j. X j i)) x
        ==> (beal_pci_world_at_seq u L W s x <=>
             !j. j IN J
                 ==> beal_pci_world_at_seq u L W s (\i w. ixapp J (x i w) j))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `s:I->real^2`; `x:beal_val`;
      `\(i:I) (z:idx). ixapp (J:K->bool) z (j:K)`]
     BEAL_PCI_WORLD_AT_SEQ_MAP) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `s:I->real^2`;
      `\(i:I) (w:beal_pc_samples).
          RESTRICTION (J:K->bool) (\j. ixapp J ((x:beal_val) i w) j)`;
      `\(i:I) (g:K->idx). ixfun (J:K->bool) g`]
     BEAL_PCI_WORLD_AT_SEQ_MAP) THEN
    ASM_SIMP_TAC[BEAL_PCI_WORLD_AT_SEQ_PI] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ASM_SMT_TAC[beal_pc_val; TR_BASIC_IXFUN_EQ;
      RESTRICTION; TR_BASIC_IXFUN_IXAPP]]);;

let BEAL_PCI_WORLD_AT_OF_FACTORS = prove
 (`!(u:(I)net) (L:I->beal_pm) W a (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_at u L W a x /\
        eventually (\i. !w v. x i w = x i v ==> y i w = y i v) u
        ==> beal_pci_world_at u L W a y`,
  ASM_SMT_TAC[beal_pci_world_at; BEAL_PCI_WORLD_AT_SEQ_OF_FACTORS]);;

let BEAL_PCI_WORLD_AT_MAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W a (x:I->beal_pc_samples->B) (f:I->B->C).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_at u L W a x
        ==> beal_pci_world_at u L W a (\i w. f i (x i w))`,
  ASM_SMT_TAC[beal_pci_world_at; BEAL_PCI_WORLD_AT_SEQ_MAP]);;

(* Tuples, for values in the codes ixpi J of tuples *)
let BEAL_PCI_WORLD_AT_IXPI = prove
 (`!(u:(I)net) (L:I->beal_pm) W a (J:K->bool) (X:K->I->idx->bool) x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J /\
        beal_pc_val (\i. ixpi J (\j. X j i)) x
        ==> (beal_pci_world_at u L W a x <=>
             !j. j IN J
                 ==> beal_pci_world_at u L W a (\i w. ixapp J (x i w) j))`,
  ASM_SIMP_TAC[beal_pci_world_at; BEAL_PCI_WORLD_AT_SEQ_IXPI]);;

let BEAL_PCI_WORLD_ASSIGNS_MAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W A B x f.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_assigns u L W A x /\
        eventually (\i. beal_cone_env_local (A i) (B i) (f i)) u
        ==> beal_pci_world_assigns u L W B (\i w. f i (x i w))`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_ASSIGNS_IFF; BEAL_PCI_WORLD_LOCAL_MAP; BEAL_PCI_WORLD_AT_MAP]);;

(* The index set is a finite set J of idx *)
let BEAL_PCI_WORLD_ASSIGNS_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) W J (A:idx->I->beal_env) x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J /\
        beal_pc_val (\i. ixpi J (\j. beal_cone_env_carrier (A j i))) x
        ==> (beal_pci_world_assigns u L W
               (\i. beal_cone_env_pi J (\j. A j i)) x <=>
             !j. j IN J
                 ==> beal_pci_world_assigns u L W (A j)
                       (\i w. ixapp J (x i w) j))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_PCI_WORLD_ASSIGNS_IFF] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_WORLD_LOCAL_PI) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `vec 0:real^2`; `J:idx->bool`;
    `\(j:idx) (i:I). beal_cone_env_carrier ((A:idx->I->beal_env) j i)`;
    `x:beal_val`] BEAL_PCI_WORLD_AT_IXPI) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN MESON_TAC[]);;

(* From BEAL_PCI_WORLD_SHIFT_SEQ_CTX and BEAL_PCI_CTX_AT_SHIFT at the        *)
(* charts.                                                                   *)
let BEAL_PCI_WORLD_SHIFT_SEQ_AT_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) W s t (x:I->beal_pc_samples->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W
        ==> (beal_pci_world_at_seq u L (beal_pci_world_shift_seq W t) s x <=>
             beal_pci_world_at_seq u L W (\i. s i - t i) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_at_seq] THEN
  SUBGOAL_THEN
   `!p. beal_pci_world_charts (u:(I)net) (L:I->beal_pm)
          (beal_pci_world_shift_seq (W:beal_pc_world) t) p <=>
        beal_pci_world_charts u L W p`
   (fun th -> REWRITE_TAC[th; beal_pci_world_adm])
  THENL
   [REWRITE_TAC[beal_pci_world_charts; beal_pci_world_shift_seq;
                BEAL_PCI_WORLD_MK];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SHIFT_SEQ_CTX; BEAL_PCI_CTX_AT_SHIFT; BEAL_PCI_WORLD_CTX;
    BEAL_PCI_WORLD_CHARTS_MONO_CHART]);;

(* From BEAL_PCI_WORLD_ASSIGNS_IFF and BEAL_PCI_WORLD_SHIFT_SEQ_AT_SEQ. *)
let BEAL_PCI_WORLD_ASSIGNS_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) W s A x.
        beal_pc_series (u,L) /\ beal_pci_world u L W
        ==> (beal_pci_world_assigns u L (beal_pci_world_shift_seq W s) A x <=>
             beal_pci_world_local u L W A x /\
             beal_pci_world_at_seq u L W (\i. --(s i)) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_world (u:(I)net) (L:I->beal_pm)
                   (beal_pci_world_shift_seq (W:beal_pc_world) s)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `beal_pci_world (u:(I)net) (L:I->beal_pm) W` THEN
    REWRITE_TAC[beal_pci_world; beal_pci_world_shift_seq; BEAL_PCI_WORLD_MK];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_ASSIGNS_IFF; beal_pci_world_at; BEAL_PCI_WORLD_SHIFT_SEQ_AT_SEQ;
    VECTOR_SUB_LZERO; beal_pci_world_local; beal_pci_world_adm; beal_pci_world_charts;
    beal_pci_world_shift_seq; BEAL_PCI_WORLD_MK; beal_pci_world_ctx; beal_pci_ctx_local;
    beal_pci_ctx_shift; beal_pci_ctx_env]);;

(* The range of x i is the image of the type of samples; values in any       *)
(* type. The world must be a world of the series: the chart that recovers x  *)
(* has finite carriers.                                                      *)
let BEAL_PCI_WORLD_TYPED_FINITE = prove
 (`!(u:(I)net) (L:I->beal_pm) W si (x:I->beal_pc_samples->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_typed u L W si x
        ==> eventually (\i. FINITE (IMAGE (x i) (:beal_pc_samples))) u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_world_typed; beal_pci_world_adm; beal_pci_world_charts;
              beal_pci_world] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:beal_pci_chart` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:beal_pci_chart`) THEN
  REWRITE_TAC[beal_pci_chart_le; RTC_REFL; beal_pci_chart_recovers] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (beal_pci_chart_eval c (x:I->beal_pc_samples->B) i)
          (beal_pci_chart_car c i)` THEN
  ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE; BEAL_PCI_CHART_LE_CHART;
    beal_pci_chart; beal_pci_ctx; beal_pci_projection; BEAL_PCI_CHART_CAR_CTX]);;

(* From BEAL_PCI_CTX_EXISTS_AT, BEAL_PCI_CTX_AT_MAP and                      *)
(* BEAL_PCI_WORLD_LIFT_AT.                                                   *)
let BEAL_PCI_WORLD_ADM_EXISTS_AT = prove
 (`!(u:(I)net) (L:I->beal_pm) W (x:I->beal_pc_samples->B).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_adm u L W x
        ==> ?t:I->real.
              beal_pci_world_at_seq u L W (\i. beal_cone_up (t i)) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_adm] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:beal_pci_chart` STRIP_ASSUME_TAC o
    BETA_RULE o MATCH_MP BEAL_PCI_WORLD_CHARTS_EXISTS) THEN
  SUBGOAL_THEN `beal_pci_chart (u:(I)net) (L:I->beal_pm) c` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CHART_LE_CHART; beal_pci_world];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_world_ctx (L:I->beal_pm) W c`]
   BEAL_PCI_CTX_EXISTS_AT) THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_CTX] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:I->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_world_ctx (L:I->beal_pm) W c`;
    `(\i. beal_cone_up (t i)):I->real^2`; `\(i:I) (a:idx). a`;
    `beal_pci_chart_eval c (x:I->beal_pc_samples->B)`]
   BEAL_PCI_CTX_AT_MAP) THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_CTX; ETA_AX] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_AT_SEQ_CONGR THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_LIFT_AT; beal_pci_chart_recovers; EVENTUALLY_MONO;
    beal_pci_chart_lift]);;

type_invention_error := false;;
