(* ========================================================================= *)
(* Frame bounds with vanishing error and weak validity of a family of        *)
(* bodies (part of the internal model of the probe calculus).                *)
(*                                                                           *)
(*   beal_pci_fle u L C b c   for every e > 0 eventually                     *)
(*                            beal_cone_body_frame_le with error e, on the   *)
(*                            family C of carriers (an argument)             *)
(*   beal_pci_weak u L X b    the conjunction of three conditions (taps,     *)
(*                            neg, shear; the last two stated with           *)
(*                            beal_pci_fle), for a family of groups          *)
(*                            X:I->(idx)group                                *)
(* Theorems:                                                                 *)
(*   frame bounds: BEAL_PCI_FLE_EQ, _FLE_TRANS, _FLE_ADD, _FLE_COMAP,        *)
(*     _FLE_ADD_RIGHT, _FLE_ADD_LEFT, _FLE_SHIFT,                            *)
(*     BEAL_PCI_CTX_PRICE_LE_OF_FLE;                                         *)
(*   weak validity: BEAL_PCI_WEAK, _WEAK_VALID, _WEAK_NEG_FST,               *)
(*     _WEAK_NEG_SND, _WEAK_SHEAR_FST, _WEAK_SHEAR_SND, BEAL_PCI_TAPS_CONST, *)
(*     BEAL_PCI_WEAK_CONST, _WEAK_IDEM;                                      *)
(*   construction of weakly valid families: BEAL_PCI_WEAK_COMAP, _WEAK_ADD,  *)
(*     _WEAK_ZERO, _WEAK_SUM, _WEAK_SHIFT, _WEAK_TAP.                        *)
(* Lemmas: BEAL_PCI_HOM_FACTS (what a family of homomorphisms gives:         *)
(* typing, additivity, inverses, the neutral element; a rule for             *)
(* BEAL_PC_FACTS_TAC) and BEAL_PCI_BODY_ADD_MONO2 (the sum of bodies is      *)
(* monotone in both arguments).                                              *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - A family of bodies on C is b with the hypothesis !i. beal_cone_body     *)
(*   (L i) (C i) (b i) (at every index); BEAL_PCI_FLE_EQ, _FLE_TRANS,        *)
(*   BEAL_PCI_WEAK, _WEAK_VALID are proved without any typing hypothesis.    *)
(* - The second family of carriers in BEAL_PCI_FLE_COMAP,                    *)
(*   BEAL_PCI_WEAK_NEG_FST, _WEAK_NEG_SND, _WEAK_SHEAR_FST,                  *)
(*   _WEAK_SHEAR_SND, _WEAK_CONST is a family D of sets of idx, not assumed  *)
(*   finite except in BEAL_PCI_WEAK_CONST; the maps x, y, f are typed on D.  *)
(* - Negation and addition in X i are group_inv (X i), group_mul (X i); the  *)
(*   additive map of BEAL_PCI_WEAK_COMAP is !i. group_homomorphism (Y i,X i) *)
(*   (f i) (typing, additivity).                                             *)
(* - BEAL_PCI_CTX_PRICE_LE_OF_FLE: the two contexts have the same            *)
(*   environments, hence the same carriers. The conclusion is                *)
(*   beal_asym_le u.                                                         *)
(* - BEAL_PCI_TAPS_CONST: s is a finite set (FINITE s); the value y is of    *)
(*   any type.                                                               *)
(* - BEAL_PCI_WEAK_SUM: p is p:K->bool with FINITE p (any type K); the       *)
(*   hypotheses on b j are asked for j IN p only (the sum does not look      *)
(*   outside p).                                                             *)
(* Proofs. BEAL_PCI_FLE_SHIFT and BEAL_PCI_CTX_PRICE_LE_OF_FLE use           *)
(* BEAL_CONE_BODY_FRAME_LE_SHIFT, _COST of Beal/beal_cone_costs_b.ml         *)
(* (consequences of the cost laws), and BEAL_PCI_WEAK_SHIFT uses             *)
(* BEAL_PCI_FLE_SHIFT. Hence the needs lines of Beal/beal_cone.ml and        *)
(* Beal/beal_cone_costs_b.ml (no load cycle: the cone files do not load      *)
(* probe files). BEAL_PCI_TAPS_CONST is proved by induction on the finite    *)
(* set of sites (BEAL_CONE_BODY_TAPS_UNION, BEAL_CONE_BODY_TAP_CONST).       *)
(* Inputs: Beal/beal_probe_calculus_raw_probes.ml, the cost laws             *)
(* (Beal/beal_cone.ml) and Beal/beal_cone_costs_b.ml.                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_raw_probes.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Frame bounds with vanishing error, weak validity: the definitions.        *)
(* ------------------------------------------------------------------------- *)

let beal_pci_fle = new_definition
 `beal_pci_fle (u:(I)net) (L:I->beal_pm) (C:I->idx->bool)
              (b:I->beal_body) (c:I->beal_body) <=>
    !e. &0 < e
        ==> eventually
              (\i. beal_cone_body_frame_le (L i) (C i) (b i) (c i) e) u`;;

let beal_pci_weak = new_definition
 `beal_pci_weak (u:(I)net) (L:I->beal_pm) (X:I->(idx)group)
               (b:I->beal_body) <=>
    eventually
     (\i. ?s. FINITE s /\
              b i SUBSET
              beal_cone_body_taps (L i) (group_carrier (X i)) s (\x:idx. x))
     u /\
    beal_pci_fle u L (\i. group_carrier (X i))
      (\i. beal_cone_body_comap (L i) (group_carrier (X i))
             (group_carrier (X i)) (b i) (group_inv (X i))) b /\
    beal_pci_fle u L (\i. ixprod (group_carrier (X i)) (group_carrier (X i)))
      (\i. beal_cone_body_add (L i)
             (ixprod (group_carrier (X i)) (group_carrier (X i)))
             (beal_cone_body_comap (L i) (group_carrier (X i))
                (ixprod (group_carrier (X i)) (group_carrier (X i)))
                (b i) ixfst)
             (beal_cone_body_comap (L i) (group_carrier (X i))
                (ixprod (group_carrier (X i)) (group_carrier (X i)))
                (b i) (\p. group_mul (X i) (ixfst p) (ixsnd p))))
      (\i. beal_cone_body_add (L i)
             (ixprod (group_carrier (X i)) (group_carrier (X i)))
             (beal_cone_body_comap (L i) (group_carrier (X i))
                (ixprod (group_carrier (X i)) (group_carrier (X i)))
                (b i) ixfst)
             (beal_cone_body_comap (L i) (group_carrier (X i))
                (ixprod (group_carrier (X i)) (group_carrier (X i)))
                (b i) ixsnd))`;;

(* ------------------------------------------------------------------------- *)
(* Frame bounds with vanishing error. The family of carriers is C; a family  *)
(* of bodies on it is b with !i. beal_cone_body (L i) (C i) (b i).           *)
(* ------------------------------------------------------------------------- *)

(* True for any b, c: no typing hypothesis is needed *)
let BEAL_PCI_FLE_EQ = prove
 (`!(u:(I)net) (L:I->beal_pm) C b c.
        eventually (\i. b i = c i) u ==> beal_pci_fle u L C b c`,
  ASM_SMT_TAC[beal_pci_fle; EVENTUALLY_MONO;
    beal_cone_body_frame_le]);;

(* No typing hypothesis is needed *)
let BEAL_PCI_FLE_TRANS = prove
 (`!(u:(I)net) (L:I->beal_pm) C b c d.
        beal_pci_fle u L C b c /\ beal_pci_fle u L C c d
        ==> beal_pci_fle u L C b d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_fle] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`)) THEN
  ASM_REWRITE_TAC[REAL_HALF; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_CONE_BODY_FRAME_LE_TRANS]);;

let BEAL_PCI_FLE_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) C b c b' c'.
        beal_pc_series (u,L) /\
        (!i. beal_cone_body (L i) (C i) (b i)) /\
        (!i. beal_cone_body (L i) (C i) (c i)) /\
        (!i. beal_cone_body (L i) (C i) (b' i)) /\
        (!i. beal_cone_body (L i) (C i) (c' i)) /\
        beal_pci_fle u L C b c /\ beal_pci_fle u L C b' c'
        ==> beal_pci_fle u L C
              (\i. beal_cone_body_add (L i) (C i) (b i) (b' i))
              (\i. beal_cone_body_add (L i) (C i) (c i) (c' i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_fle] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `eventually (\i. beal_cone_body_frame_le ((L:I->beal_pm) i) (C i)
                      (b i) (c i) (e / &2)) (u:(I)net) /\
    eventually (\i. beal_cone_body_frame_le (L i) (C i)
                      (b' i) (c' i) (e / &2)) u`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_HALF]; ALL_TAC] THEN
  BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[REAL_HALF;
    BEAL_CONE_BODY_FRAME_LE_ADD]);;

(* f i maps D i into C i *)
let BEAL_PCI_FLE_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) C D b c f.
        beal_pc_series (u,L) /\
        (!i. beal_cone_body (L i) (C i) (b i)) /\
        (!i. beal_cone_body (L i) (C i) (c i)) /\
        (!i y. y IN D i ==> f i y IN C i) /\
        beal_pci_fle u L C b c
        ==> beal_pci_fle u L D
              (\i. beal_cone_body_comap (L i) (C i) (D i) (b i) (f i))
              (\i. beal_cone_body_comap (L i) (C i) (D i) (c i) (f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_fle] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN ASM_SMT_TAC[EVENTUALLY_MONO;
    BEAL_CONE_BODY_FRAME_LE_COMAP]);;

let BEAL_PCI_FLE_ADD_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) C b c d.
        beal_pc_series (u,L) /\
        (!i. beal_cone_body (L i) (C i) (b i)) /\
        (!i. beal_cone_body (L i) (C i) (c i)) /\
        (!i. beal_cone_body (L i) (C i) (d i)) /\
        beal_pci_fle u L C b c
        ==> beal_pci_fle u L C
              (\i. beal_cone_body_add (L i) (C i) (b i) (d i))
              (\i. beal_cone_body_add (L i) (C i) (c i) (d i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_fle] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN ASM_SMT_TAC[EVENTUALLY_MONO;
    BEAL_CONE_BODY_FRAME_LE_ADD_RIGHT]);;

let BEAL_PCI_FLE_ADD_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) C b c d.
        beal_pc_series (u,L) /\
        (!i. beal_cone_body (L i) (C i) (b i)) /\
        (!i. beal_cone_body (L i) (C i) (c i)) /\
        (!i. beal_cone_body (L i) (C i) (d i)) /\
        beal_pci_fle u L C b c
        ==> beal_pci_fle u L C
              (\i. beal_cone_body_add (L i) (C i) (d i) (b i))
              (\i. beal_cone_body_add (L i) (C i) (d i) (c i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_fle] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN ASM_SMT_TAC[EVENTUALLY_MONO;
    BEAL_CONE_BODY_FRAME_LE_ADD_LEFT]);;

(* By BEAL_CONE_BODY_FRAME_LE_SHIFT (a consequence of the cost laws) *)
let BEAL_PCI_FLE_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) C b c s.
        beal_pc_series (u,L) /\
        (!i. beal_cone_body (L i) (C i) (b i)) /\
        (!i. beal_cone_body (L i) (C i) (c i)) /\
        beal_pci_fle u L C b c
        ==> beal_pci_fle u L C
              (\i. beal_cone_body_shift (L i) (C i) (b i) (s i))
              (\i. beal_cone_body_shift (L i) (C i) (c i) (s i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_fle] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN ASM_SMT_TAC[EVENTUALLY_MONO;
    BEAL_CONE_BODY_FRAME_LE_SHIFT]);;

(* By BEAL_CONE_BODY_FRAME_LE_COST (a consequence of the cost laws). The two *)
(* contexts are on the same family of carriers: it follows from the equality *)
(* of the environments.                                                      *)
let BEAL_PCI_CTX_PRICE_LE_OF_FLE = prove
 (`!(u:(I)net) (L:I->beal_pm) G H.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx_env G = beal_pci_ctx_env H /\
        beal_pci_fle u L (beal_pci_ctx_car G)
                     (beal_pci_ctx_body G) (beal_pci_ctx_body H)
        ==> beal_asym_le u (beal_pci_ctx_price L G) (beal_pci_ctx_price L H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx_car (H:beal_pci_ctx) = beal_pci_ctx_car (G:beal_pci_ctx)`
  (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THENL
   [UNDISCH_TAC
     `beal_pci_ctx_env (G:beal_pci_ctx) = beal_pci_ctx_env (H:beal_pci_ctx)` THEN
    SIMP_TAC[beal_pci_ctx_env; beal_pci_ctx_car];
    ALL_TAC] THEN
  REWRITE_TAC[beal_asym_le] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o GEN_REWRITE_RULE I [beal_pci_fle]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
  ASM_SMT_TAC[beal_pci_ctx_price; BEAL_CONE_BODY_FRAME_LE_COST]);;

(* ------------------------------------------------------------------------- *)
(* Weak validity.                                                            *)
(* ------------------------------------------------------------------------- *)

(* Validity gives weak validity (no typing hypothesis is needed) *)
let BEAL_PCI_WEAK = prove
 (`!(u:(I)net) (L:I->beal_pm) X b.
        beal_pc_valid (u,L) X b ==> beal_pci_weak u L X b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_PC_VALID_PAIR; beal_pci_weak; beal_pci_fle] THEN
  ASM_SMT_TAC[REAL_LT_01; IMP_CONJ; EVENTUALLY_MONO; beal_pc_good]);;

(* Weak validity gives validity if the bodies are eventually separating (no  *)
(* typing hypothesis is needed)                                              *)
let BEAL_PCI_WEAK_VALID = prove
 (`!(u:(I)net) (L:I->beal_pm) X b.
        beal_pci_weak u L X b /\
        eventually
          (\i. beal_cone_body_sep (L i) (group_carrier (X i)) (b i)) u
        ==> beal_pc_valid (u,L) X b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_PC_VALID_PAIR; beal_pci_weak; beal_pci_fle] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `e:real`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_PCI_EVENTUALLY_TAC THEN SIMP_TAC[beal_pc_good]);;

(* x i maps D i into the carrier of X i *)
let BEAL_PCI_WEAK_NEG_FST = prove
 (`!(u:(I)net) (L:I->beal_pm) X D b x.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        (!i c. c IN D i ==> x i c IN group_carrier (X i)) /\
        beal_pci_weak u L X b
        ==> beal_pci_fle u L D
              (\i. beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                     (b i) (\c. group_inv (X i) (x i c)))
              (\i. beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                     (b i) (x i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_weak]) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. group_carrier ((X:I->(idx)group) i)`; `D:I->idx->bool`;
    `\i:I. beal_cone_body_comap ((L:I->beal_pm) i) (group_carrier (X i))
             (group_carrier (X i)) ((b:I->beal_body) i)
             (group_inv ((X:I->(idx)group) i))`;
    `b:I->beal_body`; `x:I->idx->idx`] BEAL_PCI_FLE_COMAP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `i:I` THEN BETA_TAC THEN BEAL_PC_BODY_TAC[]);;

let BEAL_PCI_WEAK_NEG_SND = prove
 (`!(u:(I)net) (L:I->beal_pm) X D b x.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        (!i c. c IN D i ==> x i c IN group_carrier (X i)) /\
        beal_pci_weak u L X b
        ==> beal_pci_fle u L D
              (\i. beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                     (b i) (x i))
              (\i. beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                     (b i) (\c. group_inv (X i) (x i c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `D:I->idx->bool`;
    `b:I->beal_body`;
    `\(i:I) (c:idx). group_inv ((X:I->(idx)group) i) (x i c)`]
   BEAL_PCI_WEAK_NEG_FST) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_CONGR; GROUP_INV_INV]);;

let BEAL_PCI_WEAK_SHEAR_FST = prove
 (`!(u:(I)net) (L:I->beal_pm) X D b x y.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        (!i c. c IN D i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN D i ==> y i c IN group_carrier (X i)) /\
        beal_pci_weak u L X b
        ==> beal_pci_fle u L D
              (\i. beal_cone_body_add (L i) (D i)
                     (beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                        (b i) (x i))
                     (beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                        (b i) (\c. group_mul (X i) (x i c) (y i c))))
              (\i. beal_cone_body_add (L i) (D i)
                     (beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                        (b i) (x i))
                     (beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                        (b i) (y i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`D:I->idx->bool`; `\(i:I) (c:idx). ixpair ((x:I->idx->idx) i c) (y i c)`] o
   MATCH_MP (ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c /\ d /\ e ==> f <=> e ==> a /\ b /\ c /\ d ==> f`]
    BEAL_PCI_FLE_COMAP) o
   CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [beal_pci_weak]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `i:I` THEN BETA_TAC THEN BEAL_PC_BODY_TAC[]);;

let BEAL_PCI_WEAK_SHEAR_SND = prove
 (`!(u:(I)net) (L:I->beal_pm) X D b x y.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        (!i c. c IN D i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN D i ==> y i c IN group_carrier (X i)) /\
        beal_pci_weak u L X b
        ==> beal_pci_fle u L D
              (\i. beal_cone_body_add (L i) (D i)
                     (beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                        (b i) (x i))
                     (beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                        (b i) (y i)))
              (\i. beal_cone_body_add (L i) (D i)
                     (beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                        (b i) (x i))
                     (beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                        (b i) (\c. group_mul (X i) (x i c) (y i c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `(!i. beal_cone_body ((L:I->beal_pm) i) (D i)
           (beal_cone_body_comap (L i) (group_carrier ((X:I->(idx)group) i))
              (D i) ((b:I->beal_body) i) ((x:I->idx->idx) i))) /\
    (!i. beal_cone_body (L i) (D i)
           (beal_cone_body_comap (L i) (group_carrier (X i)) (D i) (b i)
              (\c. group_inv (X i) (x i c)))) /\
    (!i. beal_cone_body (L i) (D i)
           (beal_cone_body_comap (L i) (group_carrier (X i)) (D i) (b i)
              ((y:I->idx->idx) i))) /\
    (!i. beal_cone_body (L i) (D i)
           (beal_cone_body_comap (L i) (group_carrier (X i)) (D i) (b i)
              (\c. group_mul (X i) (x i c) (y i c))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  TRANS_TAC BEAL_PCI_FLE_TRANS `\i:I. beal_cone_body_add ((L:I->beal_pm) i) (D i)
    (beal_cone_body_comap (L i) (group_carrier ((X:I->(idx)group) i)) (D i)
    ((b:I->beal_body) i) (\c. group_inv (X i) ((x:I->idx->idx) i c)))
    (beal_cone_body_comap (L i) (group_carrier (X i)) (D i) (b i)
    ((y:I->idx->idx) i))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_FLE_ADD_RIGHT; BEAL_PCI_WEAK_NEG_SND];
    ALL_TAC] THEN
  TRANS_TAC BEAL_PCI_FLE_TRANS `\i:I. beal_cone_body_add ((L:I->beal_pm) i) (D i)
    (beal_cone_body_comap (L i) (group_carrier ((X:I->(idx)group) i)) (D i)
    ((b:I->beal_body) i) (\c. group_inv (X i) ((x:I->idx->idx) i c)))
    (beal_cone_body_comap (L i) (group_carrier (X i)) (D i) (b i) (\c. group_mul
    (X i) (x i c) ((y:I->idx->idx) i c)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `D:I->idx->bool`;
      `b:I->beal_body`;
      `\(i:I) (c:idx). group_inv ((X:I->(idx)group) i) (x i c)`;
      `\(i:I) (c:idx). group_mul ((X:I->(idx)group) i) (x i c) (y i c)`]
     BEAL_PCI_WEAK_SHEAR_FST) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC BEAL_CONE_BODY_COMAP_CONGR THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ASM_SIMP_TAC[BEAL_PCI_FLE_ADD_RIGHT; BEAL_PCI_WEAK_NEG_FST]]);;

(* s is a finite set of sites; y of any type *)
let BEAL_PCI_TAPS_CONST = prove
 (`!(M:beal_pm) X s (y:B).
        beal_cone_price_model M /\ FINITE X /\ FINITE s
        ==> beal_cone_body_taps M X s (\x:idx. y) = beal_cone_body_zero M X`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> p /\ q ==> r ==> s`] THEN
  STRIP_TAC THEN SPEC_TAC(`s:real^2->bool`,`s:real^2->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`a:real^2`; `s:real^2->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:real^2) INSERT s = {a} UNION s` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS_UNION; FINITE_SING;
               BEAL_CONE_BODY_TAPS_SINGLETON; BEAL_CONE_BODY_TAP_CONST;
               BEAL_CONE_BODY_ADD_LZERO; BEAL_CONE_BODY_ZERO]);;

(* D i is finite; x i is in the carrier of X i *)
let BEAL_PCI_WEAK_CONST = prove
 (`!(u:(I)net) (L:I->beal_pm) X D b x.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        (!i. FINITE (D i)) /\ (!i. x i IN group_carrier (X i)) /\
        beal_pci_weak u L X b
        ==> eventually
              (\i. beal_cone_body_comap (L i) (group_carrier (X i)) (D i)
                     (b i) (\c:idx. x i) =
                   beal_cone_body_zero (L i) (D i)) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_weak]) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    EVENTUALLY_MONO)) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real^2->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_CONE_BODY_NONNEG; BEAL_CONE_BODY_COMAP]] THEN
  MP_TAC(ISPECL
   [`(L:I->beal_pm) i`; `group_carrier ((X:I->(idx)group) i)`;
    `(D:I->idx->bool) i`; `(b:I->beal_body) i`;
    `beal_cone_body_taps ((L:I->beal_pm) i)
       (group_carrier ((X:I->(idx)group) i)) s (\x:idx. x)`;
    `\c:idx. (x:I->idx) i`] BEAL_CONE_BODY_COMAP_MONO) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_BODY_COMAP_TAPS;
    BEAL_PCI_TAPS_CONST]);;

let BEAL_PCI_WEAK_IDEM = prove
 (`!(u:(I)net) (L:I->beal_pm) X b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pci_weak u L X b
        ==> beal_pci_fle u L (\i. group_carrier (X i))
              (\i. beal_cone_body_add (L i) (group_carrier (X i)) (b i) (b i))
              b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  TRANS_TAC BEAL_PCI_FLE_TRANS `\i:I. beal_cone_body_add ((L:I->beal_pm) i)
    (group_carrier ((X:I->(idx)group) i)) (beal_cone_body_comap (L i)
    (group_carrier (X i)) (group_carrier (X i)) ((b:I->beal_body) i) (\c. c))
    (beal_cone_body_comap (L i) (group_carrier (X i)) (group_carrier (X i)) (b i)
    (\c. group_id (X i)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
      `\i:I. group_carrier ((X:I->(idx)group) i)`; `b:I->beal_body`;
      `\(i:I) (c:idx). c`;
      `\(i:I) (c:idx). group_id ((X:I->(idx)group) i)`]
     BEAL_PCI_WEAK_SHEAR_FST) THEN
    ASM_SIMP_TAC[GROUP_ID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    BEAL_PC_BODY_TAC[GROUP_MUL_RID];
    MATCH_MP_TAC BEAL_PCI_FLE_EQ THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
      `\i:I. group_carrier ((X:I->(idx)group) i)`; `b:I->beal_body`;
      `\i:I. group_id ((X:I->(idx)group) i)`] BEAL_PCI_WEAK_CONST) THEN
    ASM_SMT_TAC[GROUP_ID; EVENTUALLY_MONO; BEAL_CONE_BODY_COMAP_ID;
      BEAL_CONE_BODY_ADD_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Construction of weakly valid families.                                    *)
(* ------------------------------------------------------------------------- *)

(* What a family of homomorphisms gives: typing, additivity, inverses, the   *)
(* neutral element (a rule for BEAL_PC_FACTS_TAC)                            *)
let BEAL_PCI_HOM_FACTS = prove
 (`!(Y:I->(idx)group) (X:I->(idx)group) f.
        (!i. group_homomorphism (Y i,X i) (f i))
        ==> (!i y. y IN group_carrier (Y i) ==> f i y IN group_carrier (X i)) /\
            (!i y z. y IN group_carrier (Y i) /\ z IN group_carrier (Y i)
                     ==> f i (group_mul (Y i) y z) =
                         group_mul (X i) (f i y) (f i z)) /\
            (!i y. y IN group_carrier (Y i)
                   ==> f i (group_inv (Y i) y) = group_inv (X i) (f i y)) /\
            (!i. f i (group_id (Y i)) = group_id (X i))`,
  SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

(* The additive map f is a map with group_homomorphism (Y i,X i) (f i) *)
let BEAL_PCI_WEAK_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y b f.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ beal_pc_groups Y /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        (!i. group_homomorphism (Y i,X i) (f i)) /\
        beal_pci_weak u L X b
        ==> beal_pci_weak u L Y
              (\i. beal_cone_body_comap (L i) (group_carrier (X i))
                     (group_carrier (Y i)) (b i) (f i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_weak]) THEN
  REWRITE_TAC[beal_pci_weak] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      EVENTUALLY_MONO)) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:real^2->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC SUBSET_TRANS `beal_cone_body_comap ((L:I->beal_pm) i)
      (group_carrier ((X:I->(idx)group) i)) (group_carrier ((Y:I->(idx)group) i))
      (beal_cone_body_taps (L i) (group_carrier (X i)) s (\x:idx. x))
      ((f:I->idx->idx) i)` THEN
    ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_MONO; BEAL_CONE_BODY_TAPS;
      BEAL_CONE_BODY_COMAP_TAPS; BEAL_CONE_BODY_TAPS_MONO];
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
      `\i:I. group_carrier ((Y:I->(idx)group) i)`; `b:I->beal_body`;
      `f:I->idx->idx`] BEAL_PCI_WEAK_NEG_FST) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_COMAP; GROUP_INV;
      BEAL_CONE_BODY_COMAP_CONGR];
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
      `\i:I. ixprod (group_carrier ((Y:I->(idx)group) i))
                    (group_carrier (Y i))`;
      `b:I->beal_body`;
      `\(i:I) (p:idx). (f:I->idx->idx) i (ixfst p)`;
      `\(i:I) (p:idx). (f:I->idx->idx) i (ixsnd p)`]
     BEAL_PCI_WEAK_SHEAR_FST) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN ABS_TAC THEN
    BEAL_PC_BODY_TAC[]]);;

(* The sum of bodies is monotone in both arguments *)
let BEAL_PCI_BODY_ADD_MONO2 = prove
 (`!(M:beal_pm) X b c b' c'.
        beal_cone_price_model M /\ beal_cone_body M X b /\
        beal_cone_body M X c /\ beal_cone_body M X b' /\
        beal_cone_body M X c' /\ b SUBSET b' /\ c SUBSET c'
        ==> beal_cone_body_add M X b c SUBSET beal_cone_body_add M X b' c'`,
  ASM_SMT_TAC[BEAL_CONE_SEPARATION_ADD_MONO2]);;

let BEAL_PCI_WEAK_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) X b c.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (c i)) /\
        beal_pci_weak u L X b /\ beal_pci_weak u L X c
        ==> beal_pci_weak u L X
              (\i. beal_cone_body_add (L i) (group_carrier (X i)) (b i) (c i))`,
  let add_of = ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c /\ d /\ e /\ f /\ g ==> h <=>
     f /\ g ==> a /\ b /\ c /\ d /\ e ==> h`] BEAL_PCI_FLE_ADD in
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  UNDISCH_TAC `beal_pci_weak (u:(I)net) (L:I->beal_pm) X c` THEN
  UNDISCH_TAC `beal_pci_weak (u:(I)net) (L:I->beal_pm) X b` THEN
  REWRITE_TAC[beal_pci_weak] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tb")
   (CONJUNCTS_THEN2 (LABEL_TAC "nb") (LABEL_TAC "sb"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc")
   (CONJUNCTS_THEN2 (LABEL_TAC "nc") (LABEL_TAC "sc"))) THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "tb" MP_TAC THEN REMOVE_THEN "tc" MP_TAC THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:real^2->bool` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `s:real^2->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `(s:real^2->bool) UNION t` THEN
    ASM_SMT_TAC[FINITE_UNION; BEAL_CONE_BODY_TAPS_UNION; BEAL_PCI_BODY_ADD_MONO2;
      BEAL_CONE_BODY_TAPS];
    USE_THEN "nb" (fun nb -> USE_THEN "nc" (fun nc ->
      MP_TAC(MATCH_MP add_of (CONJ nb nc)))) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    BEAL_PC_BODY_TAC[];
    USE_THEN "sb" (fun sb -> USE_THEN "sc" (fun sc ->
      MP_TAC(MATCH_MP add_of (CONJ sb sc)))) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN ABS_TAC THEN
    BEAL_PC_BODY_TAC[]]);;

let BEAL_PCI_WEAK_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) X.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_weak u L X
              (\i. beal_cone_body_zero (L i) (group_carrier (X i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_weak] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; FINITE_EMPTY; BEAL_CONE_BODY_TAPS_EMPTY];
    MATCH_MP_TAC BEAL_PCI_FLE_EQ THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN BEAL_PC_BODY_TAC[];
    MATCH_MP_TAC BEAL_PCI_FLE_EQ THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN BEAL_PC_BODY_TAC[]]);;

(* p is a finite set of any type K; the hypothesis is asked for the j in p   *)
(* only                                                                      *)
let BEAL_PCI_WEAK_SUM = prove
 (`!(u:(I)net) (L:I->beal_pm) X (p:K->bool) b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\ FINITE p /\
        (!j i. j IN p ==> beal_cone_body (L i) (group_carrier (X i)) (b j i)) /\
        (!j. j IN p ==> beal_pci_weak u L X (b j))
        ==> beal_pci_weak u L X
              (\i. beal_cone_body_sum (L i) (group_carrier (X i)) p
                     (\j. b j i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c ==> d ==> e`] THEN
  STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  SPEC_TAC(`p:K->bool`,`p:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES;
    BEAL_PCI_WEAK_ZERO; BEAL_PCI_WEAK_ADD; ETA_AX;
    IN_INSERT; BEAL_CONE_BODY_SUM]);;

(* By BEAL_PCI_FLE_SHIFT *)
let BEAL_PCI_WEAK_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X b s.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pci_weak u L X b
        ==> beal_pci_weak u L X
              (\i. beal_cone_body_shift (L i) (group_carrier (X i))
                     (b i) (s i))`,
  let shift_of = ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`] BEAL_PCI_FLE_SHIFT in
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_pci_weak]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nb") (LABEL_TAC "sb"))) THEN
  REWRITE_TAC[beal_pci_weak] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      EVENTUALLY_MONO)) THEN
    ASM_SMT_TAC[FINITE_IMAGE; BEAL_CONE_BODY_SHIFT_MONO; BEAL_CONE_BODY_TAPS;
      BEAL_CONE_BODY_SHIFT_TAPS];
    USE_THEN "nb" (MP_TAC o SPEC `s:I->real^2` o MATCH_MP shift_of) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_SHIFT; GROUP_INV];
    USE_THEN "sb" (MP_TAC o SPEC `s:I->real^2` o MATCH_MP shift_of) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN ABS_TAC THEN
    (SUBGOAL_THEN
      `(!y. y IN ixprod (group_carrier ((X:I->(idx)group) i))
                        (group_carrier (X i))
            ==> ixfst y IN group_carrier (X i)) /\
       (!y. y IN ixprod (group_carrier (X i)) (group_carrier (X i))
            ==> ixsnd y IN group_carrier (X i)) /\
       (!y. y IN ixprod (group_carrier (X i)) (group_carrier (X i))
            ==> group_mul (X i) (ixfst y) (ixsnd y) IN group_carrier (X i)) /\
       beal_cone_body ((L:I->beal_pm) i)
         (ixprod (group_carrier (X i)) (group_carrier (X i)))
         (beal_cone_body_comap (L i) (group_carrier (X i))
            (ixprod (group_carrier (X i)) (group_carrier (X i)))
            ((b:I->beal_body) i) ixfst) /\
       beal_cone_body (L i)
         (ixprod (group_carrier (X i)) (group_carrier (X i)))
         (beal_cone_body_comap (L i) (group_carrier (X i))
            (ixprod (group_carrier (X i)) (group_carrier (X i)))
            (b i) ixsnd) /\
       beal_cone_body (L i)
         (ixprod (group_carrier (X i)) (group_carrier (X i)))
         (beal_cone_body_comap (L i) (group_carrier (X i))
            (ixprod (group_carrier (X i)) (group_carrier (X i)))
            (b i) (\p. group_mul (X i) (ixfst p) (ixsnd p)))`
     STRIP_ASSUME_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD_SHIFT; BEAL_CONE_BODY_COMAP_SHIFT]]);;

let BEAL_PCI_WEAK_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X s.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_weak u L X
              (\i. beal_cone_body_tap (L i) (group_carrier (X i)) (s i)
                     (\x:idx. x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_weak] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; FINITE_SING; BEAL_CONE_BODY_TAPS_SINGLETON];
    ASM_SMT_TAC[BEAL_PCI_FLE_EQ; ALWAYS_EVENTUALLY; BEAL_CONE_BODY_COMAP_TAP;
      GROUP_INV; BEAL_CONE_BODY_TAP_CONGR; GROUP_INV_EQ];
    MATCH_MP_TAC BEAL_PCI_FLE_EQ THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(!y. y IN ixprod (group_carrier ((X:I->(idx)group) i))
                       (group_carrier (X i))
           ==> ixfst y IN group_carrier (X i)) /\
      (!y. y IN ixprod (group_carrier (X i)) (group_carrier (X i))
           ==> ixsnd y IN group_carrier (X i)) /\
      (!y. y IN ixprod (group_carrier (X i)) (group_carrier (X i))
           ==> group_mul (X i) (ixfst y) (ixsnd y) IN group_carrier (X i)) /\
      FINITE (ixprod (group_carrier (X i)) (group_carrier (X i)))`
    STRIP_ASSUME_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_TAP; BEAL_CONE_BODY_TAP_PAIR;
      BEAL_CONE_BODY_TAP_CONGR; GROUP_MUL_LCANCEL]]);;

type_invention_error := false;;
