(* ========================================================================= *)
(* The world predicates beal_pci_world_free and beal_pci_world_supplies:     *)
(* congruence, sums, shifts, taps, products; saturation (supply is           *)
(* occurrence with an actual seed value). The file defines nothing.          *)
(*                                                                           *)
(*   BEAL_PCI_WORLD_FREE_CONGR, _FREE_COMAP, _FREE_SUM                       *)
(*                                     the laws of beal_pci_world_free       *)
(*   BEAL_PCI_WORLD_SUPPLIES_CONGR, _SUPPLIES_CONST, _SUPPLIES_NEG,          *)
(*   _SUPPLIES_ADD, _SUPPLIES_SHIFT, _SUPPLIES_TAP,                          *)
(*   _SUPPLIES_PROD, _SUPPLIES_EVAL    the laws of beal_pci_world_supplies   *)
(*   BEAL_PCI_WORLD_SUPPLIES_IFF       saturation: supply is occurrence,     *)
(*                                     with an actual seed value as witness  *)
(*   BEAL_PCI_WORLD_SUPPLIES_PI        supply by beal_pci_raw_pi, component  *)
(*                                     by component                          *)
(*   BEAL_PCI_WORLD_CHARTS_CONGR_CHART, _CHARTS_AND_IFF, _CHARTS_FORALL_IFF  *)
(*                                     the filter properties of the charts   *)
(*                                     of a world as equivalences            *)
(*                                     (congruence, conjunction, finite      *)
(*                                     universal quantifier)                 *)
(*   BEAL_PCI_WORLD_FREE_RAW_PI        beal_pci_world_free of the body of    *)
(*                                     beal_pci_raw_pi at a pair of tuple    *)
(*                                     values, componentwise                 *)
(*                                                                           *)
(* Proofs. BEAL_PCI_WORLD_SUPPLIES_CONST, _SUPPLIES_NEG, _SUPPLIES_ADD,      *)
(* _SUPPLIES_SHIFT, _SUPPLIES_TAP, _SUPPLIES_PROD: the                       *)
(* law of the same name of beal_pci_ctx_supplies (BEAL_PCI_CTX_SUPPLIES_...  *)
(* in Beal/beal_probe_calculus_occurrence.ml,                                *)
(* Beal/beal_probe_calculus_attachment.ml,                                   *)
(* Beal/beal_probe_calculus_raw_products.ml) at the charts of the world,     *)
(* with BEAL_PCI_WORLD_CHARTS_MONO_CHART and BEAL_PCI_WORLD_CTX of           *)
(* Beal/beal_probe_calculus_saturation_transport.ml;                         *)
(* BEAL_PCI_WORLD_SUPPLIES_EVAL from BEAL_PCI_WORLD_LIFT_SUPPLIES.           *)
(* BEAL_PCI_WORLD_FREE_COMAP, _FREE_SUM: the same pattern with               *)
(* BEAL_CONE_BODY_COMAP_COMAP, _COMAP_SUM and                                *)
(* BEAL_PCI_CTX_FREE_SUM at the charts.                                      *)
(* BEAL_PCI_WORLD_SUPPLIES_IFF is the saturation argument: a chart c above   *)
(* the root that recovers x; BEAL_PCI_WORLD_SUPPLIES_EVAL and                *)
(* BEAL_PCI_WORLD_CTX_SUPPLIES; BEAL_PCI_EXISTS_ATT of                       *)
(* Beal/beal_probe_calculus_saturation_chart.ml gives the chart d with the   *)
(* probe attached at a fresh address; BEAL_PCI_CTX_OCCURS_ATT and            *)
(* BEAL_PCI_CTX_OCCURS_SHIFT give the occurrence in the context of the       *)
(* world at d; the seed value is the lift of the seed coordinate, by         *)
(* BEAL_PCI_WORLD_LIFT_LOCAL and BEAL_PCI_WORLD_LIFT_FREE; conversely        *)
(* BEAL_PCI_CTX_OCCURS_SUPPLIES at the charts. BEAL_PCI_WORLD_SUPPLIES_PI    *)
(* follows from BEAL_PCI_WORLD_SUPPLIES_IFF, BEAL_PCI_WORLD_FREE_RAW_PI      *)
(* (which is from BEAL_PCI_WORLD_FREE_SUM and BEAL_PCI_WORLD_FREE_COMAP),    *)
(* BEAL_PCI_WORLD_LOCAL_PI and BEAL_PCI_WORLD_ADM_IXPI; the seed values are  *)
(* chosen for the j in J and put into a tuple code.                          *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml. In this file:                     *)
(* - A world is W with beal_pci_world u L W. beal_pci_world_supplies and     *)
(*   beal_pci_world_free are NOT normalized (they hold at some W that are    *)
(*   not worlds and for values that leave the carriers outside the sets of   *)
(*   the ultrafilter), so every statement has beal_pc_series (u,L),          *)
(*   beal_pci_world u L W and the typing of its world values, except the two *)
(*   that are proved without (BEAL_PCI_WORLD_FREE_CONGR,                     *)
(*   BEAL_PCI_WORLD_SUPPLIES_CONGR: they hold for EVERY W, body, raw probe   *)
(*   and value). The proofs use exactly these hypotheses.                    *)
(* - World values are x:beal_val with                                        *)
(*   beal_pc_val (\i. group_carrier (X i)) x (values in a family of groups)  *)
(*   or beal_pc_val X x (a family of sets X:I->idx->bool, for                *)
(*   beal_pci_world_free); equality of world values (x i = x' i) is HOL      *)
(*   equality of the functions on samples.                                   *)
(* - A family of bodies is b with !i. beal_cone_body (L i) (X i) (b i); the  *)
(*   family of carriers is the argument X of beal_pci_world_free u L W X b   *)
(*   x. A raw probe is P with beal_pci_raw u L X P.                          *)
(* - The negative and the sum of values are beal_pc_val_neg X x,             *)
(*   beal_pc_val_add X x x'; the pair is ixpair (x i w) (y i w); a tuple     *)
(*   value has values in ixpi J (\j. group_carrier (X j i)), its components  *)
(*   are \i w. ixapp J (x i w) j; the index set is a finite set J of idx in  *)
(*   BEAL_PCI_WORLD_SUPPLIES_PI (the index set of beal_pci_raw_pi) and a     *)
(*   finite set of any type in BEAL_PCI_WORLD_FREE_SUM.                      *)
(* - BEAL_PCI_WORLD_SUPPLIES_IFF: the existential seed value y carries its   *)
(*   typing beal_pc_val (beal_pci_raw_car P) y inside the existential; the   *)
(*   environments and the bodies of P are beal_pci_raw_env P,                *)
(*   beal_pci_raw_body P, a family of bodies on the sets                     *)
(*   ixprod (group_carrier (X i)) (beal_pci_raw_car P i).                    *)
(* - BEAL_PCI_WORLD_FREE_COMAP, _FREE_SUM are for families of                *)
(*   sets X, Y:I->idx->bool with the typing of the bodies and of the maps.   *)
(* - Every equivalence carries the world and the typing of its values: at    *)
(*   the empty index set (BEAL_PCI_WORLD_FREE_SUM,                           *)
(*   BEAL_PCI_WORLD_SUPPLIES_PI) one side is vacuous and the other needs     *)
(*   beal_pci_world_adm of the value.                                        *)
(* The cost laws (Beal/beal_cone.ml): no STATEMENT of this file mentions     *)
(* them and no proof uses a law directly (the proofs use the theorems of     *)
(* Beal/beal_probe_calculus_free_probes.ml,                                  *)
(* Beal/beal_probe_calculus_attachment.ml,                                   *)
(* Beal/beal_probe_calculus_occurrence.ml,                                   *)
(* Beal/beal_probe_calculus_raw_products.ml): no needs line of its own;      *)
(* Beal/beal_cone.ml is loaded through                                       *)
(* Beal/beal_probe_calculus_raw_products.ml.                                 *)
(* Inputs: Beal/beal_probe_calculus_saturation_assignments.ml,               *)
(* Beal/beal_probe_calculus_raw_products.ml.                                 *)
(* Used in Beal/beal_probe_calculus_probe_basic.ml                           *)
(* (BEAL_PCI_WORLD_SUPPLIES_CONST, _SUPPLIES_CONGR, _SUPPLIES_ADD,           *)
(* _SUPPLIES_NEG), Beal/beal_probe_calculus_probe_elementary.ml              *)
(* (BEAL_PCI_WORLD_SUPPLIES_TAP, _SUPPLIES_SHIFT, _SUPPLIES_PI),             *)
(* Beal/beal_probe_calculus_probe_linear.ml (BEAL_PCI_WORLD_SUPPLIES_IFF,    *)
(* _SUPPLIES_PROD, _FREE_COMAP),                                             *)
(* Beal/beal_probe_calculus_probe_defect.ml (BEAL_PCI_WORLD_SUPPLIES_EVAL).  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_saturation_assignments.ml";;
needs "Beal/beal_probe_calculus_raw_products.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The world predicate beal_pci_world_free.                                  *)
(* ------------------------------------------------------------------------- *)

(* For every W, b and values of x, x' *)
let BEAL_PCI_WORLD_FREE_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) W X b x x'.
        beal_pci_world_free u L W X b x /\
        eventually (\i. x i = x' i) u
        ==> beal_pci_world_free u L W X b x'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_free] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_ADM_OF_FACTORS; EVENTUALLY_MONO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] BEAL_PCI_WORLD_CHARTS_MONO))) THEN
  X_GEN_TAC `c:beal_pci_chart` THEN REWRITE_TAC[beal_pci_ctx_free] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`H:beal_pci_ctx`; `f:I->idx->idx`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_ASYM_EQ_TRANS) THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] EVENTUALLY_MONO))) THEN
  ASM_SIMP_TAC[beal_pci_ctx_price; beal_pci_ctx_more; beal_pci_ctx_car;
    beal_pci_ctx_body; beal_pci_ctx_env; beal_pci_chart_eval]);;

(* That a property holds for all large charts of W: congruence along         *)
(* equivalences that hold at the charts of the series above the root, and    *)
(* the conjunction and the finite universal quantifier as equivalences.      *)
let BEAL_PCI_WORLD_CHARTS_CONGR_CHART = prove
 (`!(u:(I)net) (L:I->beal_pm) W p q.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        (!c. beal_pci_chart u L c /\
             beal_pci_chart_le u L (beal_pci_world_root W) c
             ==> (p c <=> q c))
        ==> (beal_pci_world_charts u L W p <=> beal_pci_world_charts u L W q)`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO_CHART]);;

let BEAL_PCI_WORLD_CHARTS_AND_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) W p q.
        beal_pc_series (u,L) /\ beal_pci_world u L W
        ==> (beal_pci_world_charts u L W (\c. p c /\ q c) <=>
             beal_pci_world_charts u L W p /\ beal_pci_world_charts u L W q)`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO; BEAL_PCI_WORLD_CHARTS_AND]);;

let BEAL_PCI_WORLD_CHARTS_FORALL_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) W (J:K->bool) p.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J
        ==> (beal_pci_world_charts u L W (\c. !j. j IN J ==> p j c) <=>
             !j. j IN J ==> beal_pci_world_charts u L W (p j))`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO; BEAL_PCI_WORLD_CHARTS_FORALL]);;

(* b is a family of bodies on X, f maps Y into X *)
let BEAL_PCI_WORLD_FREE_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W X Y b f y.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        (!i. beal_cone_body (L i) (X i) (b i)) /\
        (!i a. a IN Y i ==> f i a IN X i) /\
        beal_pc_val Y y
        ==> (beal_pci_world_free u L W Y
               (\i. beal_cone_body_comap (L i) (X i) (Y i) (b i) (f i)) y <=>
             beal_pci_world_adm u L W y /\
             beal_pci_world_free u L W X b (\i w. f i (y i w)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_free] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  SUBGOAL_THEN
   `!(c:beal_pci_chart) (i:I).
        beal_cone_body_comap ((L:I->beal_pm) i) (Y i) (beal_pci_chart_car c i)
          (beal_cone_body_comap (L i) (X i) (Y i) (b i) (f i))
          (beal_pci_chart_eval c (y:beal_val) i) =
        beal_cone_body_comap (L i) (X i) (beal_pci_chart_car c i) (b i)
          (beal_pci_chart_eval c (\i w. (f:I->idx->idx) i (y i w)) i)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_COMAP; beal_pci_chart_eval];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_ADM_MAP]);;

(* The index set is a finite set J of any type *)
let BEAL_PCI_WORLD_FREE_SUM = prove
 (`!(u:(I)net) (L:I->beal_pm) W X (J:K->bool) b x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J /\
        (!j i. j IN J ==> beal_cone_body (L i) (X i) (b j i)) /\
        beal_pc_val X x
        ==> (beal_pci_world_free u L W X
               (\i. beal_cone_body_sum (L i) (X i) J (\j. b j i)) x <=>
             beal_pci_world_adm u L W x /\
             !j. j IN J ==> beal_pci_world_free u L W X (b j) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_free] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  MATCH_MP_TAC(MESON[]
   `(p <=> !j:K. j IN J ==> q j)
    ==> (a /\ p <=> a /\ !j. j IN J ==> a /\ q j)`) THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_WORLD_CHARTS_FORALL_IFF] THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_CHARTS_CONGR_CHART THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:beal_pci_chart` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_world_ctx (L:I->beal_pm) (W:beal_pc_world) (c:beal_pci_chart)`;
    `J:K->bool`;
    `\(j:K) i. beal_cone_body_comap ((L:I->beal_pm) i) (X i)
           (beal_pci_chart_car (c:beal_pci_chart) i)
           (b j i) (beal_pci_chart_eval c (x:beal_val) i)`]
   BEAL_PCI_CTX_FREE_SUM) THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_CTX; BEAL_CONE_BODY_COMAP; beal_pci_chart_eval;
    BEAL_CONE_BODY_COMAP_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The world predicate beal_pci_world_supplies.                              *)
(* ------------------------------------------------------------------------- *)

(* For every W, P and values of x, x' *)
let BEAL_PCI_WORLD_SUPPLIES_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) W X P x x'.
        beal_pci_world_supplies u L W X P x /\
        eventually (\i. x i = x' i) u
        ==> beal_pci_world_supplies u L W X P x'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_supplies] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_ADM_OF_FACTORS; EVENTUALLY_MONO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] BEAL_PCI_WORLD_CHARTS_MONO))) THEN
  X_GEN_TAC `c:beal_pci_chart` THEN REWRITE_TAC[beal_pci_ctx_supplies] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`H:beal_pci_ctx`; `f:I->idx->idx`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_ASYM_EQ_TRANS) THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (ONCE_REWRITE_RULE[CONJ_SYM] EVENTUALLY_MONO))) THEN
  ASM_SIMP_TAC[beal_pci_ctx_inc; beal_pci_ctx_price; beal_pci_ctx_att;
    beal_pci_ctx_car; beal_pci_ctx_body; beal_pci_ctx_env; beal_pci_chart_eval]);;

(* From BEAL_PCI_CTX_SUPPLIES_CONST at the charts *)
let BEAL_PCI_WORLD_SUPPLIES_CONST = prove
 (`!(u:(I)net) (L:I->beal_pm) W X P (f:I->idx).
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_raw u L X P /\ (!i. f i IN group_carrier (X i))
        ==> beal_pci_world_supplies u L W X P (\i w. f i)`,
  ASM_SMT_TAC[beal_pci_world_supplies; BEAL_PCI_WORLD_ADM_CONST;
    BEAL_PCI_WORLD_CHARTS_MONO_CHART; BEAL_PCI_WORLD_CHARTS_TRUE;
    beal_pci_chart_eval; BEAL_PCI_CTX_SUPPLIES_CONST; BEAL_PCI_WORLD_CTX]);;

(* From BEAL_PCI_WORLD_ADM_MAP and BEAL_PCI_CTX_SUPPLIES_NEG at the charts *)
let BEAL_PCI_WORLD_SUPPLIES_NEG = prove
 (`!(u:(I)net) (L:I->beal_pm) W X P x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_raw u L X P /\
        beal_pc_val (\i. group_carrier (X i)) x /\
        beal_pci_world_supplies u L W X P x
        ==> beal_pci_world_supplies u L W X P (beal_pc_val_neg X x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_supplies; beal_pc_val] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_pc_val_neg; BEAL_PCI_WORLD_ADM_MAP];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_PCI_WORLD_CHARTS_MONO_CHART_OF) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_SUPPLIES_NEG; BEAL_PCI_WORLD_CTX; beal_pci_chart_eval;
    beal_pc_val_neg]);;

(* From BEAL_PCI_WORLD_ADM_PAIR, BEAL_PCI_WORLD_ADM_MAP and                  *)
(* BEAL_PCI_CTX_SUPPLIES_ADD at the charts                                   *)
let BEAL_PCI_WORLD_SUPPLIES_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) W X P x x'.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_raw u L X P /\
        beal_pc_val (\i. group_carrier (X i)) x /\
        beal_pc_val (\i. group_carrier (X i)) x' /\
        beal_pci_world_supplies u L W X P x /\
        beal_pci_world_supplies u L W X P x'
        ==> beal_pci_world_supplies u L W X P (beal_pc_val_add X x x')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_world_supplies; beal_pc_val] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_pc_val_add] THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
      `\(i:I) (w:beal_pc_samples). (x:beal_val) i w,(x':beal_val) i w`;
      `\(i:I) (p:idx#idx). group_mul ((X:I->(idx)group) i) (FST p) (SND p)`]
     BEAL_PCI_WORLD_ADM_MAP) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC BEAL_PCI_WORLD_ADM_PAIR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_CHARTS_MONO_CHART THEN
  EXISTS_TAC
   `\c. beal_pci_ctx_supplies (u:(I)net) (L:I->beal_pm) X
          (beal_pci_world_ctx L W c) P (beal_pci_chart_eval c (x:beal_val)) /\
        beal_pci_ctx_supplies u L X
          (beal_pci_world_ctx L W c) P (beal_pci_chart_eval c (x':beal_val))` THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_SUPPLIES_ADD; BEAL_PCI_WORLD_CTX; beal_pci_chart_eval;
    beal_pc_val_add; BEAL_PCI_WORLD_CHARTS_AND]);;

(* From BEAL_PCI_WORLD_SHIFT_SEQ_CTX and BEAL_PCI_CTX_SUPPLIES_SHIFT at the  *)
(* charts                                                                    *)
let BEAL_PCI_WORLD_SUPPLIES_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) W X P s x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_raw u L X P /\
        beal_pc_val (\i. group_carrier (X i)) x
        ==> (beal_pci_world_supplies u L (beal_pci_world_shift_seq W s) X
               (beal_pci_raw_shift L X P s) x <=>
             beal_pci_world_supplies u L W X P x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_supplies] THEN
  SUBGOAL_THEN
   `!p. beal_pci_world_charts (u:(I)net) (L:I->beal_pm)
          (beal_pci_world_shift_seq (W:beal_pc_world) s) p <=>
        beal_pci_world_charts u L W p`
   (fun th -> REWRITE_TAC[th; beal_pci_world_adm])
  THENL
   [REWRITE_TAC[beal_pci_world_charts; beal_pci_world_shift_seq;
                BEAL_PCI_WORLD_MK];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SHIFT_SEQ_CTX; BEAL_PCI_CTX_SUPPLIES_SHIFT;
    BEAL_PCI_WORLD_CTX; beal_pc_val; beal_pci_chart_eval;
    BEAL_PCI_WORLD_CHARTS_MONO_CHART_OF]);;

(* From BEAL_PCI_CTX_SUPPLIES_TAP at the charts *)
let BEAL_PCI_WORLD_SUPPLIES_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W X s x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ beal_pc_groups X /\
        beal_pc_val (\i. group_carrier (X i)) x
        ==> (beal_pci_world_supplies u L W X (beal_pci_raw_tap L X s) x <=>
             beal_pci_world_at_seq u L W s x)`,
  ASM_SMT_TAC[beal_pci_world_supplies; beal_pci_world_at_seq;
    BEAL_PCI_CTX_SUPPLIES_TAP; BEAL_PCI_WORLD_CTX; beal_pc_val;
    beal_pci_chart_eval; BEAL_PCI_WORLD_CHARTS_MONO_CHART_OF]);;

(* From BEAL_PCI_WORLD_ADM_PAIR, BEAL_PCI_WORLD_ADM_MAP and                  *)
(* BEAL_PCI_CTX_SUPPLIES_PROD at the charts                                  *)
let BEAL_PCI_WORLD_SUPPLIES_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) W X Y P Q x y.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_raw u L X P /\ beal_pci_raw u L Y Q /\
        beal_pc_val (\i. group_carrier (X i)) x /\
        beal_pc_val (\i. group_carrier (Y i)) y
        ==> (beal_pci_world_supplies u L W
               (\i. beal_ix_prod_group (X i) (Y i))
               (beal_pci_raw_prod L X Y P Q)
               (\i w. ixpair (x i w) (y i w)) <=>
             beal_pci_world_supplies u L W X P x /\
             beal_pci_world_supplies u L W Y Q y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_world_supplies] THEN
  SUBGOAL_THEN
   `!c. beal_pci_chart (u:(I)net) (L:I->beal_pm) c
        ==> (beal_pci_ctx_supplies u L (\i. beal_ix_prod_group (X i) (Y i))
               (beal_pci_world_ctx L W c) (beal_pci_raw_prod L X Y P Q)
               (beal_pci_chart_eval c
                  (\i w. ixpair ((x:beal_val) i w) ((y:beal_val) i w))) <=>
             beal_pci_ctx_supplies u L X (beal_pci_world_ctx L W c) P
               (beal_pci_chart_eval c x) /\
             beal_pci_ctx_supplies u L Y (beal_pci_world_ctx L W c) Q
               (beal_pci_chart_eval c y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `Y:I->(idx)group`;
      `beal_pci_world_ctx (L:I->beal_pm) W c`; `P:beal_pci_raw`;
      `Q:beal_pci_raw`; `beal_pci_chart_eval c (x:beal_val)`;
      `beal_pci_chart_eval c (y:beal_val)`] BEAL_PCI_CTX_SUPPLIES_PROD) THEN
    ASM_SIMP_TAC[BEAL_PCI_WORLD_CTX] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    ASM_REWRITE_TAC[beal_pci_chart_eval];
    ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o ISPECL [`\i:I. ixfst`] o MATCH_MP
        BEAL_PCI_WORLD_ADM_MAP) THEN
      ASM_REWRITE_TAC[TR_BASIC_IXPAIR; ETA_AX];
      ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO_CHART_OF];
      FIRST_ASSUM(MP_TAC o ISPECL [`\i:I. ixsnd`] o MATCH_MP
        BEAL_PCI_WORLD_ADM_MAP) THEN
      ASM_REWRITE_TAC[TR_BASIC_IXPAIR; ETA_AX];
      ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO_CHART_OF]];
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PCI_LINEAR_ADM_IXPAIR THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO_CHART; BEAL_PCI_WORLD_CHARTS_AND]]]);;

(* From BEAL_PCI_WORLD_SUPPLIES_CONGR and BEAL_PCI_WORLD_LIFT_SUPPLIES *)
let BEAL_PCI_WORLD_SUPPLIES_EVAL = prove
 (`!(u:(I)net) (L:I->beal_pm) W X P x c.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_raw u L X P /\
        beal_pc_val (\i. group_carrier (X i)) x /\
        beal_pci_world_supplies u L W X P x /\
        beal_pci_chart_le u L (beal_pci_world_root W) c /\
        beal_pci_chart_recovers u c x
        ==> beal_pci_ctx_supplies u L X (beal_pci_world_ctx L W c) P
              (beal_pci_chart_eval c x)`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_LIFT_SUPPLIES; beal_pc_val; beal_pci_chart_eval;
    BEAL_PCI_WORLD_SUPPLIES_CONGR; beal_pci_chart_recovers; EVENTUALLY_MONO;
    beal_pci_chart_lift; FUN_EQ_THM]);;

(* Saturation: supply is occurrence, with an actual seed value as witness *)
let BEAL_PCI_WORLD_SUPPLIES_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) W X P x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_raw u L X P /\
        beal_pc_val (\i. group_carrier (X i)) x
        ==> (beal_pci_world_supplies u L W X P x <=>
             ?y. beal_pc_val (beal_pci_raw_car P) y /\
                 beal_pci_world_local u L W (beal_pci_raw_env P) y /\
                 beal_pci_world_free u L W
                   (\i. ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
                   (beal_pci_raw_body P) (\i w. ixpair (x i w) (y i w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_RAW_FACTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  REWRITE_TAC[beal_pc_val] THEN EQ_TAC THENL
   [ALL_TAC;
    (* Occurrence at the charts gives supply (BEAL_PCI_CTX_OCCURS_SUPPLIES) *)
    DISCH_THEN(X_CHOOSE_THEN `y:beal_val`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[beal_pci_world_local; beal_pci_world_free] THEN STRIP_TAC THEN
    REWRITE_TAC[beal_pci_world_supplies] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
        `\(i:I) (w:beal_pc_samples).
            ixpair ((x:beal_val) i w) ((y:beal_val) i w)`;
        `\i:I. ixfst`] BEAL_PCI_WORLD_ADM_MAP) THEN
      ASM_REWRITE_TAC[TR_BASIC_IXPAIR; ETA_AX];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PCI_WORLD_CHARTS_MONO_CHART THEN
    EXISTS_TAC
     `\c. beal_pci_ctx_local (u:(I)net)
            (beal_pci_world_ctx (L:I->beal_pm) (W:beal_pc_world) c)
            (beal_pci_raw_env (P:beal_pci_raw))
            (beal_pci_chart_eval c (y:beal_val)) /\
          beal_pci_ctx_free u L (beal_pci_world_ctx L W c)
            (\i. beal_cone_body_comap (L i)
                   (ixprod (group_carrier ((X:I->(idx)group) i))
                           (beal_pci_raw_car P i))
                   (beal_pci_chart_car c i) (beal_pci_raw_body P i)
                   (beal_pci_chart_eval c
                      (\i w. ixpair ((x:beal_val) i w) (y i w)) i))` THEN
    ASM_SIMP_TAC[BEAL_PCI_WORLD_CHARTS_AND_IFF] THEN
    X_GEN_TAC `c:beal_pci_chart` THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_PCI_CTX_OCCURS_SUPPLIES THEN
    ASM_SIMP_TAC[BEAL_PCI_WORLD_CTX] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[beal_pci_chart_eval]; ALL_TAC] THEN
    REWRITE_TAC[beal_pci_ctx_occurs] THEN
    EXISTS_TAC `beal_pci_chart_eval (c:beal_pci_chart) (y:beal_val)` THEN
    ASM_SIMP_TAC[BEAL_PCI_WORLD_CTX] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[beal_pci_chart_eval]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_chart_eval]) THEN
    ASM_REWRITE_TAC[beal_pci_chart_eval]] THEN
  (* Saturation: a chart c above the root that recovers x *)
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_world_supplies]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PCI_WORLD_CHARTS_EXISTS o
    GEN_REWRITE_RULE I [beal_pci_world_adm]) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:beal_pci_chart` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `beal_pci_chart (u:(I)net) (L:I->beal_pm) c` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CHART_LE_CHART; beal_pci_world];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i t. beal_pci_chart_eval (c:beal_pci_chart) (x:beal_val) (i:I) t IN
          group_carrier ((X:I->(idx)group) i)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[beal_pci_chart_eval]; ALL_TAC] THEN
  (* x is supplied in the context of the chart, by the probe shifted back *)
  MP_TAC(SPEC_ALL BEAL_PCI_WORLD_SUPPLIES_EVAL) THEN
  ASM_SIMP_TAC[beal_pc_val; BEAL_PCI_WORLD_CTX_SUPPLIES] THEN
  ABBREV_TAC
   `P':beal_pci_raw =
    beal_pci_raw_shift (L:I->beal_pm) X P
      (\i. --(beal_pci_world_offset (W:beal_pc_world) i))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pci_raw (u:(I)net) (L:I->beal_pm) X P' /\
    beal_pci_raw_car (P':beal_pci_raw) = beal_pci_raw_car (P:beal_pci_raw)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_SHIFT_CLAUSES; BEAL_PCI_RAW_SHIFT];
    ALL_TAC] THEN
  (* The chart d with the probe attached at a fresh address *)
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `c:beal_pci_chart`; `X:I->(idx)group`;
    `P':beal_pci_raw`; `beal_pci_chart_eval (c:beal_pci_chart) (x:beal_val)`]
   BEAL_PCI_EXISTS_ATT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:beal_pci_proj` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `d:beal_pci_chart =
    (beal_pci_ctx_att (L:I->beal_pm) X (beal_pci_chart_ctx c) P'
       (beal_pci_chart_eval (c:beal_pci_chart) (x:beal_val)),
     (p:beal_pci_proj))` THEN
  SUBGOAL_THEN
   `beal_pci_chart_le (u:(I)net) (L:I->beal_pm)
      (beal_pci_world_root (W:beal_pc_world)) d`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CHART_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pci_chart (u:(I)net) (L:I->beal_pm) d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CHART_LE_CHART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) (beal_pci_chart_ctx c) /\
    beal_pci_ctx u L (beal_pci_chart_ctx d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_chart];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_chart_ctx (d:beal_pci_chart) =
    beal_pci_ctx_att (L:I->beal_pm) X (beal_pci_chart_ctx c) P'
      (beal_pci_chart_eval (c:beal_pci_chart) (x:beal_val)) /\
    beal_pci_chart_proj d = (p:beal_pci_proj)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[beal_pci_chart_ctx; beal_pci_chart_proj];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_chart_car (d:beal_pci_chart) =
    (\i:I. ixprod (beal_pci_chart_car (c:beal_pci_chart) i)
                  (beal_pci_raw_car (P:beal_pci_raw) i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_ATT; BEAL_PCI_CHART_CAR_CTX];
    ALL_TAC] THEN
  (* The probe occurs in the context of the world at d                      *)
  (* (BEAL_PCI_CTX_OCCURS_ATT, BEAL_PCI_CTX_OCCURS_SHIFT)                   *)
  SUBGOAL_THEN
   `beal_pci_ctx_occurs (u:(I)net) (L:I->beal_pm) X
      (beal_pci_world_ctx L (W:beal_pc_world) (d:beal_pci_chart))
      (P:beal_pci_raw)
      (\i t. beal_pci_chart_eval (c:beal_pci_chart) (x:beal_val) i (ixfst t))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
      `beal_pci_world_ctx (L:I->beal_pm) (W:beal_pc_world) (d:beal_pci_chart)`;
      `P:beal_pci_raw`;
      `\(i:I) (t:idx).
          beal_pci_chart_eval (c:beal_pci_chart) (x:beal_val) i (ixfst t)`;
      `(\i. --(beal_pci_world_offset (W:beal_pc_world) i)):I->real^2`]
     BEAL_PCI_CTX_OCCURS_SHIFT) THEN
    ASM_SIMP_TAC[BEAL_PCI_WORLD_CTX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `beal_pci_ctx_shift (L:I->beal_pm)
        (beal_pci_world_ctx L (W:beal_pc_world) (d:beal_pci_chart))
        (\i. --(beal_pci_world_offset W i)) = beal_pci_chart_ctx d`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_pci_world_ctx] THEN
      MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`; `beal_pci_chart_ctx (d:beal_pci_chart)`;
        `beal_pci_world_offset (W:beal_pc_world)`;
        `(\i. --(beal_pci_world_offset (W:beal_pc_world) i)):I->real^2`]
       BEAL_PCI_CTX_SHIFT_SHIFT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[VECTOR_ADD_RINV] THEN
      ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT_ZERO];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_PCI_CTX_OCCURS_ATT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_pci_ctx_occurs; BEAL_PCI_WORLD_CTX] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:I->idx->idx` STRIP_ASSUME_TAC) THEN
  (* The seed value: the lift of the seed coordinate of d *)
  EXISTS_TAC `beal_pci_chart_lift (d:beal_pci_chart) (y:I->idx->idx)` THEN
  SUBGOAL_THEN
   `!(i:I) w. beal_pci_proj_map (p:beal_pci_proj) i w IN
              ixprod (beal_pci_chart_car (c:beal_pci_chart) i)
                     (beal_pci_raw_car (P:beal_pci_raw) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_projection];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_pci_chart_lift];
    MATCH_MP_TAC BEAL_PCI_WORLD_LIFT_LOCAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_FREE_CONGR THEN
  EXISTS_TAC
   `beal_pci_chart_lift (d:beal_pci_chart)
      (\(i:I) (t:idx).
          ixpair (beal_pci_chart_eval (c:beal_pci_chart) (x:beal_val) i
                    (ixfst t))
                 ((y:I->idx->idx) i t))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_WORLD_LIFT_FREE; TR_BASIC_IXPAIR_IN_IXPROD];
    ASM_SMT_TAC[beal_pci_chart_recovers; IMP_CONJ; EVENTUALLY_MONO;
      beal_pci_chart_lift]]);;

(* beal_pci_world_free of the body of beal_pci_raw_pi at a pair of tuple     *)
(* values, from BEAL_PCI_WORLD_FREE_SUM and BEAL_PCI_WORLD_FREE_COMAP        *)
let BEAL_PCI_WORLD_FREE_RAW_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) W J X P x y.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J /\
        (!j. j IN J ==> beal_pci_raw u L (X j) (P j)) /\
        beal_pc_val (\i. ixpi J (\j. group_carrier (X j i))) x /\
        beal_pc_val (\i. ixpi J (\j. beal_pci_raw_car (P j) i)) y
        ==> (beal_pci_world_free u L W
               (\i. ixprod (ixpi J (\j. group_carrier (X j i)))
                           (ixpi J (\j. beal_pci_raw_car (P j) i)))
               (beal_pci_raw_body (beal_pci_raw_pi L J X P))
               (\i w. ixpair (x i w) (y i w)) <=>
             beal_pci_world_adm u L W (\i w. ixpair (x i w) (y i w)) /\
             !j. j IN J
                 ==> beal_pci_world_free u L W
                       (\i. ixprod (group_carrier (X j i))
                                   (beal_pci_raw_car (P j) i))
                       (beal_pci_raw_body (P j))
                       (\i w. ixpair (ixapp J (x i w) j)
                                     (ixapp J (y i w) j)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  SUBGOAL_THEN
   `!j i. j IN J
          ==> beal_cone_body ((L:I->beal_pm) i)
                (ixprod (group_carrier ((X:idx->I->(idx)group) j i))
                        (beal_pci_raw_car ((P:idx->beal_pci_raw) j) i))
                (beal_pci_raw_body (P j) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_FACTS];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PCI_RAW_PI_CLAUSES] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `\i:I. ixprod (ixpi J (\j. group_carrier ((X:idx->I->(idx)group) j i)))
                  (ixpi J (\j. beal_pci_raw_car ((P:idx->beal_pci_raw) j) i))`;
    `J:idx->bool`;
    `\(j:idx) (i:I).
        beal_cone_body_comap ((L:I->beal_pm) i)
          (ixprod (group_carrier ((X:idx->I->(idx)group) j i))
                  (beal_pci_raw_car ((P:idx->beal_pci_raw) j) i))
          (ixprod (ixpi J (\j. group_carrier (X j i)))
                  (ixpi J (\j. beal_pci_raw_car (P j) i)))
          (beal_pci_raw_body (P j) i)
          (\p. ixpair (ixapp J (ixfst p) j) (ixapp J (ixsnd p) j))`;
    `\(i:I) (w:beal_pc_samples).
        ixpair ((x:beal_val) i w) ((y:beal_val) i w)`]
   BEAL_PCI_WORLD_FREE_SUM) THEN
  ASM_SIMP_TAC[beal_pc_val; TR_BASIC_IXPAIR_IN_IXPROD; RIGHT_FORALL_IMP_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXAPP_IN_IXPI];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MATCH_MP_TAC(MESON[]
   `(!j:idx. j IN J ==> (p j <=> a /\ q j))
    ==> (a /\ (!j. j IN J ==> p j) <=> a /\ (!j. j IN J ==> q j))`) THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `\i:I. ixprod (group_carrier ((X:idx->I->(idx)group) j i))
                  (beal_pci_raw_car ((P:idx->beal_pci_raw) j) i)`;
    `\i:I. ixprod (ixpi J (\j. group_carrier ((X:idx->I->(idx)group) j i)))
                  (ixpi J (\j. beal_pci_raw_car ((P:idx->beal_pci_raw) j) i))`;
    `beal_pci_raw_body ((P:idx->beal_pci_raw) j)`;
    `\(i:I) p. ixpair (ixapp J (ixfst p) (j:idx)) (ixapp J (ixsnd p) j)`;
    `\(i:I) (w:beal_pc_samples).
        ixpair ((x:beal_val) i w) ((y:beal_val) i w)`]
   BEAL_PCI_WORLD_FREE_COMAP) THEN
  ASM_SIMP_TAC[beal_pc_val; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR;
    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXAPP_IN_IXPI]);;

(* The index set is a finite set J of idx; values in the codes ixpi J *)
let BEAL_PCI_WORLD_SUPPLIES_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) W J X P x.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\ FINITE J /\
        (!j. j IN J ==> beal_pci_raw u L (X j) (P j)) /\
        beal_pc_val (\i. ixpi J (\j. group_carrier (X j i))) x
        ==> (beal_pci_world_supplies u L W
               (\i. beal_ix_pi_group J (\j. X j i))
               (beal_pci_raw_pi L J X P) x <=>
             !j. j IN J
                 ==> beal_pci_world_supplies u L W (X j) (P j)
                       (\i w. ixapp J (x i w) j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `\i:I. beal_ix_pi_group J (\j. (X:idx->I->(idx)group) j i)`;
    `beal_pci_raw_pi (L:I->beal_pm) J X P`; `x:beal_val`]
   BEAL_PCI_WORLD_SUPPLIES_IFF) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_PI; BEAL_IX_PI_GROUP; BEAL_PCI_RAW_PI_CLAUSES] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> (beal_pci_world_supplies (u:(I)net) (L:I->beal_pm) W
               ((X:idx->I->(idx)group) j) ((P:idx->beal_pci_raw) j)
               (\i w. ixapp J ((x:beal_val) i w) j) <=>
             ?y. beal_pc_val (beal_pci_raw_car (P j)) y /\
                 beal_pci_world_local u L W (beal_pci_raw_env (P j)) y /\
                 beal_pci_world_free u L W
                   (\i. ixprod (group_carrier (X j i))
                               (beal_pci_raw_car (P j) i))
                   (beal_pci_raw_body (P j))
                   (\i w. ixpair (ixapp J (x i w) j) (y i w)))`
   (fun th -> SIMP_TAC[th])
  THENL
   [ASM_SMT_TAC[BEAL_PCI_WORLD_SUPPLIES_IFF; beal_pc_val; TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  SUBGOAL_THEN
   `!j i. j IN J
          ==> beal_cone_env_carrier
                (beal_pci_raw_env ((P:idx->beal_pci_raw) j) (i:I)) =
              beal_pci_raw_car (P j) i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_FACTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. beal_pc_val
          (\i:I. ixpi J (\j. beal_pci_raw_car ((P:idx->beal_pci_raw) j) i)) y
        ==> (beal_pci_world_local (u:(I)net) (L:I->beal_pm) W
               (\i. beal_cone_env_pi J (\j. beal_pci_raw_env (P j) i)) y <=>
             !j. j IN J
                 ==> beal_pci_world_local u L W (beal_pci_raw_env (P j))
                       (\i w. ixapp J (y i w) j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `J:idx->bool`;
      `\j:idx. beal_pci_raw_env ((P:idx->beal_pci_raw) j)`; `y:beal_val`]
     BEAL_PCI_WORLD_LOCAL_PI) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `!i:I. ixpi J (\j. beal_cone_env_carrier
                          (beal_pci_raw_env ((P:idx->beal_pci_raw) j) i)) =
            ixpi J (\j. beal_pci_raw_car (P j) i)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    GEN_TAC THEN MATCH_MP_TAC TR_BASIC_IXPI_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `yy:beal_val` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\(i:I) (w:beal_pc_samples). ixapp J ((yy:beal_val) i w) (j:idx)` THEN
    ASM_SMT_TAC[beal_pc_val; TR_BASIC_IXAPP_IN_IXPI; BEAL_PCI_RAW_PI_CLAUSES;
      BEAL_PCI_WORLD_FREE_RAW_PI];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:idx->beal_val` (LABEL_TAC "hy")) THEN
  EXISTS_TAC
   `\(i:I) (w:beal_pc_samples). ixfun J (\j:idx. (y:idx->beal_val) j i w)` THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> (\(i:I) (w:beal_pc_samples).
                ixapp J (ixfun J (\j:idx. (y:idx->beal_val) j i w)) j) = y j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_val
      (\i:I. ixpi J (\j. beal_pci_raw_car ((P:idx->beal_pci_raw) j) i))
      (\(i:I) (w:beal_pc_samples). ixfun J (\j:idx. (y:idx->beal_val) j i w))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_val; TR_BASIC_IXFUN_IN_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_world_local (u:(I)net) (L:I->beal_pm) W
      (\i. beal_cone_env_pi J
             (\j. beal_pci_raw_env ((P:idx->beal_pci_raw) j) i))
      (\(i:I) (w:beal_pc_samples). ixfun J (\j:idx. (y:idx->beal_val) j i w))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `J:idx->bool`;
    `X:idx->I->(idx)group`; `P:idx->beal_pci_raw`; `x:beal_val`;
    `\(i:I) (w:beal_pc_samples). ixfun J (\j:idx. (y:idx->beal_val) j i w)`]
   (REWRITE_RULE[BEAL_PCI_RAW_PI_CLAUSES] BEAL_PCI_WORLD_FREE_RAW_PI)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_LINEAR_ADM_IXPAIR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `J:idx->bool`;
        `\(j:idx) (i:I). group_carrier ((X:idx->I->(idx)group) j i)`;
        `x:beal_val`] BEAL_PCI_WORLD_ADM_IXPI) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
        `\(i:I) (w:beal_pc_samples).
            ixpair (ixapp J ((x:beal_val) i w) (j:idx))
                   ((y:idx->beal_val) j i w)`;
        `\i:I. ixfst`] BEAL_PCI_WORLD_ADM_MAP) THEN
      REWRITE_TAC[TR_BASIC_IXPAIR] THEN ASM_SMT_TAC[beal_pci_world_free];
      ASM_SMT_TAC[beal_pci_world_local]];
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN]]);;

type_invention_error := false;;
