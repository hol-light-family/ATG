(* ========================================================================= *)
(* Free bodies of a context (congruence, monotonicity, sums, shifts) and the *)
(* predicates beal_pci_ctx_at and beal_pci_ctx_assigns of contexts           *)
(* (extension, congruence, maps, pairs, tuples, cooling, existence).         *)
(*                                                                           *)
(* This file defines nothing. Two statements come in two forms:              *)
(*   BEAL_PCI_TAP_PI            (f function-valued, restricted to J)         *)
(*   BEAL_PCI_TAP_IXPI          (f with values in the codes ixpi J Y)        *)
(*   BEAL_PCI_CTX_FREE_ADD      (the implication)                            *)
(*   BEAL_PCI_CTX_FREE_ADD_IFF  (the equivalence)                            *)
(*                                                                           *)
(* Encoding: the general rules in the head of                                *)
(* Beal/beal_probe_calculus_raw_probes.ml. In particular:                    *)
(* - A context is G:beal_pci_ctx with beal_pci_ctx u L G; a family of bodies *)
(* on its carriers is b:I->beal_body with !i. beal_cone_body (L i)           *)
(* (beal_pci_ctx_car G i) (b i) (typed at ALL i); the order, zero, sum,      *)
(* finite sums, comap and shift of bodies are SUBSET, beal_cone_body_zero,   *)
(* _add, _sum, _comap, _shift at the carriers.                               *)
(* - An equation between contexts (BEAL_PCI_CTX_MORE_MORE, _CTX_SHIFT_MORE)  *)
(* is the equation between the pairs; an equation between prices is          *)
(* beal_asym_eq u, an inequality beal_asym_le u.                             *)
(* - The values x of beal_pci_ctx_at are x:I->idx->B for ANY type B          *)
(* (beal_pci_ctx_at is polymorphic; a tap depends on x through its fibres on *)
(* the carrier only, BEAL_CONE_BODY_TAP_CONGR), so its laws have no typing   *)
(* hypothesis for x, and the pair (x i c, y i c) is the HOL pair.            *)
(* beal_pci_ctx_assigns takes x:I->idx->idx.                                 *)
(* - Eventual equality of maps on the carriers is agreement ON THE CARRIER:  *)
(* eventually (\i. !c. c IN beal_pci_ctx_car G i ==> x i c = x' i c) u;      *)
(* likewise the hypothesis of BEAL_PCI_CTX_AT_OF_FACTORS is needed for       *)
(* points of the carrier only. These hypotheses are weaker than equality of  *)
(* the functions.                                                            *)
(* - A point r of a sector si is r IN beal_cone_sector_set si; tt is a       *)
(* family of finite sets: !i. FINITE (tt i).                                 *)
(* - BEAL_PCI_TAP_PI and BEAL_PCI_CTX_AT_PI: the index set of the tuple is a *)
(* finite set J:K->bool of any type K and the tuple of f x (or x i c) is     *)
(* RESTRICTION J (f x) (without the restriction the left side would depend   *)
(* on the values outside J); this is the form of BEAL_PC_WORLD_TYPED_PI and  *)
(* BEAL_PC_WORLD_AT_SEQ_PI. BEAL_PCI_TAP_IXPI is the same statement for f    *)
(* with values in the codes ixpi J Y (the form that BEAL_PCI_CTX_BASE_PI of  *)
(* Beal/beal_probe_calculus_read_product.ml applies).                        *)
(* - BEAL_PCI_CTX_FREE_SUM: the index set of the sum is p:K->bool with       *)
(* FINITE p; the bodies b j i are typed for j IN p only (the sum does not    *)
(* look outside p).                                                          *)
(* - BEAL_PCI_CTX_PRICE_CONGR, _CTX_FREE_CONGR, _CTX_AT_CONGR,               *)
(* _CTX_ASSIGNS_CONGR have NO typing hypothesis: they are proved here        *)
(* without (they hold for all L, G, b).                                      *)
(*                                                                           *)
(* The cost laws. No statement mentions them; they are used in the proofs:   *)
(* BEAL_CONE_COSTS_COST_MONO (Beal/beal_cone_costs_b.ml) in                  *)
(* BEAL_PCI_CTX_PRICE_MONO, BEAL_CONE_COSTS_COST_TAPS_EQ in                  *)
(* BEAL_PCI_CTX_FREE_TAPS_OF_AT, BEAL_CONE_COSTS_FREE_LOW in                 *)
(* BEAL_PCI_CTX_EXISTS_AT, BEAL_CONE_COSTS_COST_SHIFT through                *)
(* BEAL_PCI_CTX_PRICE_SHIFT of Beal/beal_probe_calculus_context.ml in        *)
(* BEAL_PCI_CTX_FREE_SHIFT_IMP; no other proof of the file cites a cost law  *)
(* directly. Hence the two needs lines Beal/beal_cone.ml (the cost laws) and *)
(* Beal/beal_cone_costs_b.ml. No load cycle: the cone files do not load      *)
(* probe files.                                                              *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_context.ml and the two files of the      *)
(* cost laws.                                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_context.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The tap of a tuple, sectors that type the identity.                       *)
(* ------------------------------------------------------------------------- *)

(* The tap of a tuple, for a function-valued f: the index set is a finite    *)
(* set J of any type K, the tuple is the restriction to J                    *)
let BEAL_PCI_TAP_PI = prove
 (`!(M:beal_pm) X (J:K->bool) a (f:idx->K->B).
        beal_cone_price_model M /\ FINITE X /\ FINITE J
        ==> beal_cone_body_tap M X a (\x. RESTRICTION J (f x)) =
            beal_cone_body_sum M X J
              (\j. beal_cone_body_tap M X a (\x. f x j))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_cone_body_tap; GSYM BEAL_CONE_BODY_VIEW_JOIN;
    RH_VIEW_REL_COPY] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPY; FUN_EQ_THM;
    RESTRICTION] THEN MESON_TAC[]);;

(* The tap of a tuple, for f with values in the codes ixpi J Y of tuples *)
let BEAL_PCI_TAP_IXPI = prove
 (`!(M:beal_pm) X (J:K->bool) Y a f.
        beal_cone_price_model M /\ FINITE X /\ FINITE J /\
        (!x. x IN X ==> f x IN ixpi J Y)
        ==> beal_cone_body_tap M X a f =
            beal_cone_body_sum M X J
              (\j. beal_cone_body_tap M X a (\x. ixapp J (f x) j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_TAP_PI] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_TAP_CONGR; FUN_EQ_THM; RESTRICTION; TR_BASIC_IXPI_EXT]);;

let BEAL_PCI_ENV_I_EXISTS = prove
 (`!A:I->beal_env. ?si. !i. beal_cone_env_typed (A i) (si i) (\x:idx. x)`,
  REWRITE_TAC[GSYM SKOLEM_THM; BEAL_CONE_ENV_TYPED_EXISTS]);;

(* ------------------------------------------------------------------------- *)
(* Contexts: prices, free bodies, beal_pci_ctx_at and beal_pci_ctx_assigns.  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_PRICE_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) G H.
        beal_pci_ctx_env G = beal_pci_ctx_env H /\
        eventually (\i. beal_pci_ctx_body G i = beal_pci_ctx_body H i) u
        ==> beal_asym_eq u (beal_pci_ctx_price L G) (beal_pci_ctx_price L H)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_env] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN BEAL_PCI_EVENTUALLY_TAC THEN
  ASM_SMT_TAC[beal_pci_ctx_price; beal_pci_ctx_car; beal_pci_ctx_env]);;

let BEAL_PCI_CTX_MORE_MORE = prove
 (`!(u:(I)net) (L:I->beal_pm) G b c.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (c i))
        ==> beal_pci_ctx_more L (beal_pci_ctx_more L G b) c =
            beal_pci_ctx_more L G
              (\i. beal_cone_body_add (L i) (beal_pci_ctx_car G i)
                     (b i) (c i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx] THEN
  STRIP_TAC THEN
  REWRITE_TAC[beal_pci_ctx_more; beal_pci_ctx_env; beal_pci_ctx_body;
              beal_pci_ctx_car; PAIR_EQ] THEN
  ABS_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_ctx_car; beal_pci_ctx_body]) THEN
  MATCH_MP_TAC BEAL_CONE_BODY_ADD_ASSOC THEN ASM_REWRITE_TAC[]);;

let BEAL_PCI_CTX_SHIFT_MORE = prove
 (`!(u:(I)net) (L:I->beal_pm) G b s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i))
        ==> beal_pci_ctx_shift L (beal_pci_ctx_more L G b) s =
            beal_pci_ctx_more L (beal_pci_ctx_shift L G s)
              (\i. beal_cone_body_shift (L i) (beal_pci_ctx_car G i)
                     (b i) (s i))`,
  ASM_SIMP_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx; beal_pci_ctx_more; beal_pci_ctx_shift;
    beal_pci_ctx_env; beal_pci_ctx_body; beal_pci_ctx_car; BEAL_CONE_BODY_ADD_SHIFT]);;

let BEAL_PCI_CTX_FREE_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H b f.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        beal_pci_ctx_free u L G b /\ beal_pci_ctx_ext u L G H f
        ==> beal_pci_ctx_free u L H
              (\i. beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
                     (beal_pci_ctx_car H i) (b i) (f i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_pci_ctx_free] THEN
  MAP_EVERY X_GEN_TAC [`K:beal_pci_ctx`; `g:I->idx->idx`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`K:beal_pci_ctx`; `\(i:I) (c:idx). (f:I->idx->idx) i (g i c):idx`] o
   GEN_REWRITE_RULE I [beal_pci_ctx_free]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[BEAL_PCI_CTX_EXT_TRANS];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_COMAP;
    BEAL_PC_SERIES_PAIR; beal_pci_ctx_ext]);;

let BEAL_PCI_CTX_FREE_PRICE = prove
 (`!(u:(I)net) (L:I->beal_pm) G b.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        beal_pci_ctx_free u L G b
        ==> beal_asym_eq u (beal_pci_ctx_price L (beal_pci_ctx_more L G b))
                           (beal_pci_ctx_price L G)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`G:beal_pci_ctx`; `\(i:I) (x:idx). x`] o
    GEN_REWRITE_RULE I [beal_pci_ctx_free]) THEN
  ASM_SMT_TAC[BEAL_PCI_CTX_EXT_REFL; FUN_EQ_THM; BEAL_CONE_BODY_COMAP_ID;
    BEAL_PC_SERIES_PAIR]);;

let BEAL_PCI_CTX_FREE_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) G b c.
        beal_pci_ctx_free u L G b /\ eventually (\i. b i = c i) u
        ==> beal_pci_ctx_free u L G c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_free] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`H:beal_pci_ctx`; `f:I->idx->idx`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_ASYM_EQ_TRANS) THEN
  MATCH_MP_TAC BEAL_PCI_CTX_PRICE_CONGR THEN
  REWRITE_TAC[beal_pci_ctx_more; beal_pci_ctx_env; beal_pci_ctx_body] THEN
  BEAL_PCI_EVENTUALLY_TAC THEN SIMP_TAC[]);;

let BEAL_PCI_CTX_FREE_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) G.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> beal_pci_ctx_free u L G
              (\i. beal_cone_body_zero (L i) (beal_pci_ctx_car G i))`,
  ASM_SIMP_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx_free; beal_pci_ctx; beal_pci_ctx_ext;
    BEAL_PCI_CTX_PRICE_CONGR; beal_pci_ctx_more; beal_pci_ctx_env; ALWAYS_EVENTUALLY;
    beal_pci_ctx_body; BEAL_CONE_BODY_COMAP_ZERO; BEAL_CONE_BODY_ADD_RZERO]);;

let BEAL_PCI_CTX_FREE_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) G b c.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (c i)) /\
        beal_pci_ctx_free u L G b /\ beal_pci_ctx_free u L G c
        ==> beal_pci_ctx_free u L G
              (\i. beal_cone_body_add (L i) (beal_pci_ctx_car G i)
                     (b i) (c i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_pci_ctx_free] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `cb = \i. beal_cone_body_comap ((L:I->beal_pm) i)
               (beal_pci_ctx_car (G:beal_pci_ctx) i)
               (beal_pci_ctx_car (H:beal_pci_ctx) i) (b i)
               ((f:I->idx->idx) i)` THEN
  ABBREV_TAC
   `cc = \i. beal_cone_body_comap ((L:I->beal_pm) i)
               (beal_pci_ctx_car (G:beal_pci_ctx) i)
               (beal_pci_ctx_car (H:beal_pci_ctx) i) (c i)
               ((f:I->idx->idx) i)` THEN
  SUBGOAL_THEN
   `(!i. beal_cone_price_model ((L:I->beal_pm) i)) /\
    (!i d. d IN beal_pci_ctx_car (H:beal_pci_ctx) i
           ==> (f:I->idx->idx) i d IN beal_pci_ctx_car (G:beal_pci_ctx) i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx_ext];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. beal_cone_body ((L:I->beal_pm) i)
           (beal_pci_ctx_car (H:beal_pci_ctx) i) (cb i)) /\
    (!i. beal_cone_body (L i) (beal_pci_ctx_car H i) (cc i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_more (L:I->beal_pm) H
      (\i. beal_cone_body_comap (L i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
             (beal_pci_ctx_car H i)
             (beal_cone_body_add (L i) (beal_pci_ctx_car G i) (b i) (c i))
             ((f:I->idx->idx) i)) =
    beal_pci_ctx_more L (beal_pci_ctx_more L H cb) cc`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_MORE_MORE] THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_ASYM_EQ_TRANS THEN
  EXISTS_TAC `beal_pci_ctx_price (L:I->beal_pm) (beal_pci_ctx_more L H cb)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[beal_pci_ctx_free]] THEN
  UNDISCH_TAC
   `beal_pci_ctx_free (u:(I)net) (L:I->beal_pm) (G:beal_pci_ctx) c` THEN
  REWRITE_TAC[beal_pci_ctx_free] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`beal_pci_ctx_more (L:I->beal_pm) H cb`; `f:I->idx->idx`]) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_MORE_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `H:beal_pci_ctx`;
    `beal_pci_ctx_more (L:I->beal_pm) H cb`; `f:I->idx->idx`;
    `\(i:I) (x:idx). x`] BEAL_PCI_CTX_EXT_TRANS) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_MORE_EXT; ETA_AX]);;

let BEAL_PCI_CTX_AT_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H s (x:I->idx->B) f.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx_at u L G s x /\ beal_pci_ctx_ext u L G H f
        ==> beal_pci_ctx_at u L H s (\i d. x i (f i d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_at] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `H:beal_pci_ctx`;
    `\i. beal_cone_body_tap ((L:I->beal_pm) i) (beal_pci_ctx_car (G:beal_pci_ctx) i) (s i)
           ((x:I->idx->B) i)`;
    `f:I->idx->idx`] BEAL_PCI_CTX_FREE_EXT) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [BEAL_PC_SERIES_PAIR; beal_pci_ctx; beal_pci_ctx_ext]) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_COMAP_TAP]);;

(* Congruence: equality of maps is agreement on the carrier *)
let BEAL_PCI_CTX_AT_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) G s (x:I->idx->B) x'.
        beal_pci_ctx_at u L G s x /\
        eventually (\i. !c. c IN beal_pci_ctx_car G i ==> x i c = x' i c) u
        ==> beal_pci_ctx_at u L G s x'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_at] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    BEAL_PCI_CTX_FREE_CONGR)) THEN
  BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_TAP_CONGR]);;

let BEAL_PCI_CTX_ASSIGNS_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H A x f.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx_assigns u L G A x /\ beal_pci_ctx_ext u L G H f
        ==> beal_pci_ctx_assigns u L H A (\i d. x i (f i d))`,
  ASM_SMT_TAC[beal_pci_ctx_assigns; BEAL_PCI_CTX_LOCAL_EXT; BEAL_PCI_CTX_AT_EXT]);;

(* Congruence: equality of maps is agreement on the carrier *)
let BEAL_PCI_CTX_ASSIGNS_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) G A x x'.
        beal_pci_ctx_assigns u L G A x /\
        eventually (\i. !c. c IN beal_pci_ctx_car G i ==> x i c = x' i c) u
        ==> beal_pci_ctx_assigns u L G A x'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_assigns] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[BEAL_PCI_CTX_AT_CONGR]] THEN
  UNDISCH_TAC `beal_pci_ctx_local (u:(I)net) (G:beal_pci_ctx) A x` THEN
  REWRITE_TAC[beal_pci_ctx_local] THEN DISCH_TAC THEN
  BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
  REWRITE_TAC[beal_cone_env_local; beal_pci_ctx_car; beal_pci_ctx_env] THEN
  MESON_TAC[BEAL_CONE_ENV_REL_IN]);;

let BEAL_PCI_CTX_AT_CONST = prove
 (`!(u:(I)net) (L:I->beal_pm) G s (x:I->B).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> beal_pci_ctx_at u L G s (\i (c:idx). x i)`,
  ASM_SIMP_TAC[beal_pci_ctx_at; BEAL_PCI_CTX_FREE_ZERO; BEAL_PC_SERIES_PAIR; beal_pci_ctx;
    BEAL_CONE_BODY_TAP_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Contexts, the part that uses the cost laws: monotonicity of the price,    *)
(* free bodies under sums and shifts, cooling.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_PRICE_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) G H.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_ctx_env G = beal_pci_ctx_env H /\
        eventually
          (\i. beal_pci_ctx_body G i SUBSET beal_pci_ctx_body H i) u
        ==> beal_asym_le u (beal_pci_ctx_price L G) (beal_pci_ctx_price L H)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `beal_pci_ctx_car (H:beal_pci_ctx) = beal_pci_ctx_car (G:beal_pci_ctx)`
  ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN SIMP_TAC[beal_pci_ctx_env; beal_pci_ctx_car];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_ASYM_PRE_EV THEN REWRITE_TAC[beal_pci_ctx_price] THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_COSTS_COST_MONO; beal_pci_ctx_car;
    beal_pci_ctx_env]);;

let BEAL_PCI_CTX_PRICE_LE_MORE = prove
 (`!(u:(I)net) (L:I->beal_pm) G b.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i))
        ==> beal_asym_le u (beal_pci_ctx_price L G)
                           (beal_pci_ctx_price L (beal_pci_ctx_more L G b))`,
  ASM_SMT_TAC[BEAL_PCI_CTX_PRICE_MONO; BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_MORE_CLAUSES;
    ALWAYS_EVENTUALLY; BEAL_CONE_BODY_LE_ADD; BEAL_PC_SERIES_PAIR; beal_pci_ctx]);;

let BEAL_PCI_CTX_PRICE_MORE_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) G b c.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (c i)) /\
        eventually (\i. b i SUBSET c i) u
        ==> beal_asym_le u (beal_pci_ctx_price L (beal_pci_ctx_more L G b))
                           (beal_pci_ctx_price L (beal_pci_ctx_more L G c))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PCI_CTX_PRICE_MONO THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_MORE_CLAUSES] THEN
  BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx;
    BEAL_CONE_BODY_ADD_MONO; BEAL_CONE_BODY_ADD_SYM]);;

let BEAL_PCI_CTX_FREE_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) G b c.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (c i)) /\
        beal_pci_ctx_free u L G b /\ eventually (\i. c i SUBSET b i) u
        ==> beal_pci_ctx_free u L G c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_pci_ctx_free] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`H:beal_pci_ctx`; `f:I->idx->idx`] o
    GEN_REWRITE_RULE I [beal_pci_ctx_free]) THEN
  ASM_REWRITE_TAC[beal_asym_eq] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. beal_cone_body ((L:I->beal_pm) i) (beal_pci_ctx_car H i)
           (beal_cone_body_comap (L i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
              (beal_pci_ctx_car (H:beal_pci_ctx) i) (b i)
              ((f:I->idx->idx) i))) /\
    (!i. beal_cone_body (L i) (beal_pci_ctx_car H i)
           (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
              (beal_pci_ctx_car H i) (c i) (f i))) /\
    (!i d. d IN beal_pci_ctx_car H i ==> f i d IN beal_pci_ctx_car G i) /\
    (!i. beal_cone_price_model (L i))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BEAL_PC_SERIES_PAIR; beal_pci_ctx_ext]) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      (ONCE_REWRITE_RULE[CONJ_SYM] BEAL_ASYM_LE_TRANS))) THEN
    MATCH_MP_TAC BEAL_PCI_CTX_PRICE_MORE_MONO THEN ASM_REWRITE_TAC[] THEN
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_MONO];
    MATCH_MP_TAC BEAL_PCI_CTX_PRICE_LE_MORE THEN ASM_REWRITE_TAC[]]);;

(* The equivalence (BEAL_PCI_CTX_FREE_ADD is the implication) *)
let BEAL_PCI_CTX_FREE_ADD_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) G b c.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (c i))
        ==> (beal_pci_ctx_free u L G
               (\i. beal_cone_body_add (L i) (beal_pci_ctx_car G i)
                      (b i) (c i)) <=>
             beal_pci_ctx_free u L G b /\ beal_pci_ctx_free u L G c)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC BEAL_PCI_CTX_FREE_MONO THEN
    EXISTS_TAC
     `\i. beal_cone_body_add ((L:I->beal_pm) i)
            (beal_pci_ctx_car (G:beal_pci_ctx) i) (b i) (c i)` THEN
    ASM_SMT_TAC[BEAL_PC_SERIES_PAIR; BEAL_CONE_BODY_ADD; ALWAYS_EVENTUALLY;
      BEAL_CONE_BODY_LE_ADD; BEAL_CONE_BODY_ADD_SYM];
    ASM_SMT_TAC[BEAL_PCI_CTX_FREE_ADD]]);;

(* The index set p of the sum is a finite set of any type K *)
let BEAL_PCI_CTX_FREE_SUM = prove
 (`!(u:(I)net) (L:I->beal_pm) G (p:K->bool) b.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ FINITE p /\
        (!j i. j IN p
               ==> beal_cone_body (L i) (beal_pci_ctx_car G i) (b j i))
        ==> (beal_pci_ctx_free u L G
               (\i. beal_cone_body_sum (L i) (beal_pci_ctx_car G i) p
                      (\j. b j i)) <=>
             !j. j IN p ==> beal_pci_ctx_free u L G (b j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`p:K->bool`,`p:K->bool`) THEN
  SUBGOAL_THEN `!i. beal_cone_price_model ((L:I->beal_pm) i)` ASSUME_TAC THENL
   [UNDISCH_TAC `beal_pc_series ((u:(I)net),(L:I->beal_pm))` THEN
    SIMP_TAC[BEAL_PC_SERIES_PAIR];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NOT_IN_EMPTY; BEAL_CONE_BODY_SUM_CLAUSES; BEAL_PCI_CTX_FREE_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_SIMP_TAC[IN_INSERT] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES] THEN
  ASM_SMT_TAC[BEAL_PCI_CTX_FREE_ADD_IFF; BEAL_CONE_BODY_SUM]);;

let BEAL_PCI_CTX_FREE_SHIFT_IMP = prove
 (`!(u:(I)net) (L:I->beal_pm) G b s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        beal_pci_ctx_free u L (beal_pci_ctx_shift L G s)
          (\i. beal_cone_body_shift (L i) (beal_pci_ctx_car G i)
                 (b i) (s i))
        ==> beal_pci_ctx_free u L G b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_pci_ctx_free] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. beal_cone_price_model ((L:I->beal_pm) i)) /\
    (!i d. d IN beal_pci_ctx_car (H:beal_pci_ctx) i
           ==> (f:I->idx->idx) i d IN beal_pci_ctx_car (G:beal_pci_ctx) i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_SERIES_PAIR; beal_pci_ctx_ext];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`beal_pci_ctx_shift (L:I->beal_pm) H s`; `f:I->idx->idx`] o
   GEN_REWRITE_RULE I [beal_pci_ctx_free]) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT; BEAL_PCI_CTX_EXT_SHIFT; BEAL_PCI_CTX_SHIFT_CLAUSES;
    BEAL_CONE_BODY_COMAP_SHIFT; BEAL_CONE_BODY_COMAP; GSYM BEAL_PCI_CTX_SHIFT_MORE] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_more (L:I->beal_pm) H
       (\i. beal_cone_body_comap (L i)
              (beal_pci_ctx_car (G:beal_pci_ctx) i)
              (beal_pci_ctx_car (H:beal_pci_ctx) i) (b i)
              ((f:I->idx->idx) i))`;
    `s:I->real^2`] BEAL_PCI_CTX_PRICE_SHIFT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `H:beal_pci_ctx`; `s:I->real^2`]
   BEAL_PCI_CTX_PRICE_SHIFT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_MORE_CLAUSES; BEAL_CONE_BODY_COMAP] THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_CTX_FREE_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) G b s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i))
        ==> (beal_pci_ctx_free u L (beal_pci_ctx_shift L G s)
               (\i. beal_cone_body_shift (L i) (beal_pci_ctx_car G i)
                      (b i) (s i)) <=>
             beal_pci_ctx_free u L G b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[BEAL_PCI_CTX_FREE_SHIFT_IMP];
    DISCH_TAC] THEN
  SUBGOAL_THEN `!i. beal_cone_price_model ((L:I->beal_pm) i)` ASSUME_TAC THENL
   [UNDISCH_TAC `beal_pc_series ((u:(I)net),(L:I->beal_pm))` THEN
    SIMP_TAC[BEAL_PC_SERIES_PAIR];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_CTX_FREE_SHIFT_IMP THEN
  EXISTS_TAC `\i. --((s:I->real^2) i)` THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT; BEAL_PCI_CTX_SHIFT_CLAUSES;
               BEAL_PCI_CTX_SHIFT_SHIFT; VECTOR_ADD_RINV;
               BEAL_PCI_CTX_SHIFT_ZERO; beal_cone_body_shift;
               BEAL_CONE_BODY_MAP] THEN
  ASM_SIMP_TAC[GSYM beal_cone_body_shift; BEAL_CONE_BODY_SHIFT_SHIFT;
               VECTOR_ADD_RINV; BEAL_CONE_BODY_SHIFT_ZERO; ETA_AX]);;

let BEAL_PCI_CTX_AT_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) G s t (x:I->idx->B).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> (beal_pci_ctx_at u L (beal_pci_ctx_shift L G t) s x <=>
             beal_pci_ctx_at u L G (\i. s i - t i) x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pci_ctx_at; BEAL_PCI_CTX_SHIFT_CLAUSES] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `\i. beal_cone_body_tap ((L:I->beal_pm) i)
           (beal_pci_ctx_car (G:beal_pci_ctx) i) (s i - t i)
           ((x:I->idx->B) i)`;
    `t:I->real^2`] BEAL_PCI_CTX_FREE_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BEAL_PC_SERIES_PAIR; beal_pci_ctx]) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SHIFT_TAP;
               VECTOR_SUB_ADD]);;

(* y factors through x; the hypothesis is needed on the carrier only *)
let BEAL_PCI_CTX_AT_OF_FACTORS = prove
 (`!(u:(I)net) (L:I->beal_pm) G s (x:I->idx->B) (y:I->idx->C).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_ctx_at u L G s x /\
        eventually
          (\i. !a b. a IN beal_pci_ctx_car G i /\ b IN beal_pci_ctx_car G i /\
                     x i a = x i b
                     ==> y i a = y i b) u
        ==> beal_pci_ctx_at u L G s y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_at] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_CTX_FREE_MONO THEN
  EXISTS_TAC
   `\i. beal_cone_body_tap ((L:I->beal_pm) i) (beal_pci_ctx_car (G:beal_pci_ctx) i) (s i)
          ((x:I->idx->B) i)` THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BEAL_PC_SERIES_PAIR; beal_pci_ctx]) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAP] THEN
  BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_TAP_MONO]);;

let BEAL_PCI_CTX_AT_MAP = prove
 (`!(u:(I)net) (L:I->beal_pm) G s (x:I->idx->B) (f:I->B->C).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_ctx_at u L G s x
        ==> beal_pci_ctx_at u L G s (\i c. f i (x i c))`,
  ASM_SMT_TAC[BEAL_PCI_CTX_AT_OF_FACTORS; ALWAYS_EVENTUALLY]);;

let BEAL_PCI_CTX_AT_PAIR = prove
 (`!(u:(I)net) (L:I->beal_pm) G s (x:I->idx->B) (y:I->idx->C).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_ctx_at u L G s x /\ beal_pci_ctx_at u L G s y
        ==> beal_pci_ctx_at u L G s (\i c. x i c,y i c)`,
  ASM_SIMP_TAC[beal_pci_ctx_at; BEAL_PCI_CTX_FREE_ADD; BEAL_PC_SERIES_PAIR; beal_pci_ctx;
    BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_TAP_PAIR; ETA_AX]);;

(* Tuples: the index set is a finite set J of any type K, the value is the   *)
(* tuple restricted to J                                                     *)
let BEAL_PCI_CTX_AT_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) G s (J:K->bool) (x:I->idx->K->B).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ FINITE J
        ==> (beal_pci_ctx_at u L G s (\i c. RESTRICTION J (x i c)) <=>
             !j. j IN J ==> beal_pci_ctx_at u L G s (\i c. x i c j))`,
  ASM_SIMP_TAC[beal_pci_ctx_at; BEAL_PCI_CTX_FREE_SUM; BEAL_PC_SERIES_PAIR; beal_pci_ctx;
    BEAL_CONE_BODY_TAP; BEAL_PCI_TAP_PI]);;

let BEAL_PCI_CTX_FREE_TAPS_OF_AT = prove
 (`!(u:(I)net) (L:I->beal_pm) G s (x:I->idx->B) si tt.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ (!i. FINITE (tt i)) /\
        beal_pci_ctx_at u L G s x /\
        eventually
          (\i. beal_cone_env_typed (beal_pci_ctx_env G i) (si i) (x i)) u /\
        eventually
          (\i. !r a. r IN beal_cone_sector_set (si i) /\ a IN tt i
                     ==> beal_cone_temp r a <= beal_cone_temp r (s i)) u
        ==> beal_pci_ctx_free u L G
              (\i. beal_cone_body_taps (L i) (beal_pci_ctx_car G i)
                     (tt i) (x i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_pci_ctx_free] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx_ext]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`H:beal_pci_ctx`; `f:I->idx->idx`] o
    GEN_REWRITE_RULE I [beal_pci_ctx_free] o
    GEN_REWRITE_RULE I [beal_pci_ctx_at]) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_TAPS; BEAL_CONE_BODY_COMAP_TAP] THEN
  ABBREV_TAC
   `b = \i. beal_cone_body_tap ((L:I->beal_pm) i)
              (beal_pci_ctx_car (H:beal_pci_ctx) i) (s i)
              (\z. (x:I->idx->B) i ((f:I->idx->idx) i z))` THEN
  ABBREV_TAC
   `c = \i. beal_cone_body_taps ((L:I->beal_pm) i)
              (beal_pci_ctx_car (H:beal_pci_ctx) i) (tt i)
              (\z. (x:I->idx->B) i ((f:I->idx->idx) i z))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(!i. beal_cone_body ((L:I->beal_pm) i)
           (beal_pci_ctx_car (H:beal_pci_ctx) i) (b i)) /\
    (!i. beal_cone_body (L i) (beal_pci_ctx_car H i) (c i))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["b"; "c"] THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_TAPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_le (u:(I)net)
      (beal_pci_ctx_price (L:I->beal_pm) (beal_pci_ctx_more L H c))
      (beal_pci_ctx_price L (beal_pci_ctx_more L (beal_pci_ctx_more L H b) c))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_PRICE_MONO; BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_MORE_CLAUSES;
     ALWAYS_EVENTUALLY; BEAL_CONE_BODY_ADD_MONO; BEAL_CONE_BODY_ADD;
     BEAL_CONE_BODY_LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_le (u:(I)net)
      (beal_pci_ctx_price (L:I->beal_pm) H)
      (beal_pci_ctx_price L (beal_pci_ctx_more L H c))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_PRICE_LE_MORE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_price (L:I->beal_pm)
         (beal_pci_ctx_more L (beal_pci_ctx_more L H b) c))
      (beal_pci_ctx_price L (beal_pci_ctx_more L H b))`
  ASSUME_TAC THENL
   [ALL_TAC;
    POP_ASSUM_LIST(fun ths -> BEAL_ASYM_ARITH_TAC
      (filter (fun th ->
         let n = try fst(dest_const(fst(strip_comb(concl th))))
                 with Failure _ -> "" in
         n = "beal_asym_eq" || n = "beal_asym_le") ths))] THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN
  ASM_SIMP_TAC[beal_pci_ctx_price; BEAL_PCI_CTX_MORE_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_ctx_local]) THEN
  BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY EXPAND_TAC ["b"; "c"] THEN
  MATCH_MP_TAC BEAL_CONE_COSTS_COST_TAPS_EQ THEN
  MAP_EVERY EXISTS_TAC [`(si:I->beal_sector) i`; `{(s:I->real^2) i}`] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; FINITE_SING; NOT_INSERT_EMPTY;
               BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_TOP_TEMP_SINGLETON;
               BEAL_CONE_BODY_TAPS_SINGLETON; BEAL_CONE_BODY_TAP] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_ENV_TYPED_COMP; ETA_AX];
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_TAP;
                 BEAL_CONE_BODY_TAP_ADD_SELF; SUBSET_REFL]]);;

let BEAL_PCI_CTX_AT_COOL_TYPED = prove
 (`!(u:(I)net) (L:I->beal_pm) G s t (x:I->idx->B) si.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_ctx_at u L G s x /\
        eventually
          (\i. beal_cone_env_typed (beal_pci_ctx_env G i) (si i) (x i)) u /\
        eventually
          (\i. !r. r IN beal_cone_sector_set (si i)
                   ==> beal_cone_temp r (t i) <= beal_cone_temp r (s i)) u
        ==> beal_pci_ctx_at u L G t x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `s:I->real^2`;
    `x:I->idx->B`; `si:I->beal_sector`; `\i:I. {(t:I->real^2) i}`]
   BEAL_PCI_CTX_FREE_TAPS_OF_AT) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING; BEAL_CONE_BODY_TAPS_SINGLETON;
                  beal_pci_ctx_at] THEN
  DISCH_THEN MATCH_MP_TAC THEN BEAL_PCI_EVENTUALLY_TAC THEN MESON_TAC[]);;

let BEAL_PCI_CTX_AT_COOL_ON = prove
 (`!(u:(I)net) (L:I->beal_pm) G s t (x:I->idx->B) si.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_ctx_at u L G s x /\ beal_pci_ctx_typed u G si x /\
        eventually
          (\i. !r. r IN beal_cone_sector_set si
                   ==> beal_cone_temp r (t i) <= beal_cone_temp r (s i)) u
        ==> beal_pci_ctx_at u L G t x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_typed] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_CTX_AT_COOL_TYPED THEN
  MAP_EVERY EXISTS_TAC [`s:I->real^2`; `(\i. si):I->beal_sector`] THEN
  ASM_REWRITE_TAC[]);;

let BEAL_PCI_CTX_AT_COOL = prove
 (`!(u:(I)net) (L:I->beal_pm) G s t (x:I->idx->B).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_ctx_at u L G s x /\
        eventually
          (\i. !r. beal_cone_temp r (t i) <= beal_cone_temp r (s i)) u
        ==> beal_pci_ctx_at u L G t x`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `si:I->beal_sector`
   (SPEC `beal_pci_ctx_env (G:beal_pci_ctx)` BEAL_PCI_ENV_I_EXISTS) THEN
  MATCH_MP_TAC BEAL_PCI_CTX_AT_COOL_TYPED THEN
  MAP_EVERY EXISTS_TAC [`s:I->real^2`; `si:I->beal_sector`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_POST; ETA_AX];
    BEAL_PCI_EVENTUALLY_TAC THEN SIMP_TAC[]]);;

let BEAL_PCI_CTX_AT_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) G s (x:I->idx->B).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        eventually
          (\i. beal_cone_body_add (L i) (beal_pci_ctx_car G i)
                 (beal_pci_ctx_body G i)
                 (beal_cone_body_tap (L i) (beal_pci_ctx_car G i)
                    (s i) (x i)) SUBSET
               beal_pci_ctx_body G i) u
        ==> beal_pci_ctx_at u L G s x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_pci_ctx_at; beal_pci_ctx_free] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx_ext]) THEN
  SUBGOAL_THEN
   `!i. beal_cone_body ((L:I->beal_pm) i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
          (beal_cone_body_tap (L i) (beal_pci_ctx_car G i) (s i)
             ((x:I->idx->B) i))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_CONE_BODY_TAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. beal_cone_body ((L:I->beal_pm) i) (beal_pci_ctx_car (H:beal_pci_ctx) i)
          (beal_cone_body_comap (L i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
             (beal_pci_ctx_car H i)
             (beal_cone_body_tap (L i) (beal_pci_ctx_car G i) (s i)
                ((x:I->idx->B) i)) ((f:I->idx->idx) i))`
  ASSUME_TAC THENL [GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[beal_asym_eq] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_PRICE_MONO THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_MORE_CLAUSES];
    MATCH_MP_TAC BEAL_PCI_CTX_PRICE_LE_MORE THEN ASM_REWRITE_TAC[]] THEN
  BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b':beal_body` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV) [th] THEN
                          GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
  SUBGOAL_THEN
   `beal_cone_body_add ((L:I->beal_pm) i) (beal_pci_ctx_car (H:beal_pci_ctx) i)
      (beal_cone_body_add (L i) (beal_pci_ctx_car H i)
         (beal_cone_body_comap (L i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
            (beal_pci_ctx_car H i) (beal_pci_ctx_body G i)
            ((f:I->idx->idx) i)) b')
      (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
         (beal_pci_ctx_car H i)
         (beal_cone_body_tap (L i) (beal_pci_ctx_car G i) (s i)
            ((x:I->idx->B) i)) (f i)) =
    beal_cone_body_add (L i) (beal_pci_ctx_car H i)
      (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
         (beal_pci_ctx_car H i)
         (beal_cone_body_add (L i) (beal_pci_ctx_car G i)
            (beal_pci_ctx_body G i)
            (beal_cone_body_tap (L i) (beal_pci_ctx_car G i) (s i) (x i)))
         (f i)) b'`
  SUBST1_TAC THENL [BEAL_PC_BODY_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_ADD_MONO THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_COMAP_MONO THEN ASM_SIMP_TAC[] THEN
  BEAL_PC_TYPING_TAC[]);;

let BEAL_PCI_CTX_EXISTS_AT = prove
 (`!(u:(I)net) (L:I->beal_pm) G.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> ?t. beal_pci_ctx_at u L G (\i. beal_cone_up (t i))
                  (\i (c:idx). c)`,
  let htm =
   `@h. !Y A f c tt.
              FINITE Y /\ ~(Y = {}) /\ beal_cone_env_carrier A = Y /\
              (!y. y IN Y ==> f y IN beal_pci_ctx_car (G:beal_pci_ctx) i) /\
              beal_cone_env_typed A ((si:I->beal_sector) i) f /\
              beal_cone_body ((L:I->beal_pm) i) Y c /\
              beal_cone_body_sep (L i) Y
                (beal_cone_body_add (L i) Y c
                   (beal_cone_body_comap (L i) (beal_pci_ctx_car G i) Y
                      (beal_pci_ctx_body G i) f)) /\
              FINITE tt /\
              (!a s. a IN tt /\ s IN beal_cone_sector_set (si i)
                     ==> beal_cone_temp s a <= h)
              ==> beal_cone_body_cost (L i) Y
                    (beal_cone_body_add (L i) Y
                       (beal_cone_body_add (L i) Y c
                          (beal_cone_body_comap (L i) (beal_pci_ctx_car G i) Y
                             (beal_pci_ctx_body G i) f))
                       (beal_cone_body_taps (L i) Y tt f)) A =
                  beal_cone_body_cost (L i) Y
                    (beal_cone_body_add (L i) Y c
                       (beal_cone_body_comap (L i) (beal_pci_ctx_car G i) Y
                          (beal_pci_ctx_body G i) f)) A` in
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `si:I->beal_sector`
   (SPEC `beal_pci_ctx_env (G:beal_pci_ctx)` BEAL_PCI_ENV_I_EXISTS) THEN
  BEAL_PCI_FACTS_TAC THEN
  EXISTS_TAC (mk_abs(`i:I`,htm)) THEN
  REWRITE_TAC[beal_pci_ctx_at; beal_pci_ctx_free] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx_ext]) THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN
  ASM_SIMP_TAC[beal_pci_ctx_price; BEAL_PCI_CTX_MORE_CLAUSES;
               BEAL_CONE_BODY_COMAP_TAP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_ctx_local]) THEN
  BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b':beal_body` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `beal_cone_body_add ((L:I->beal_pm) i) (beal_pci_ctx_car (H:beal_pci_ctx) i)
      (beal_cone_body_comap (L i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
         (beal_pci_ctx_car H i) (beal_pci_ctx_body G i) ((f:I->idx->idx) i))
      b' =
    beal_cone_body_add (L i) (beal_pci_ctx_car H i) b'
      (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
         (beal_pci_ctx_car H i) (beal_pci_ctx_body G i) (f i))`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_ADD_SYM THEN ASM_REWRITE_TAC[] THEN
    BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(L:I->beal_pm) i`; `beal_pci_ctx_car (G:beal_pci_ctx) (i:I)`;
    `beal_pci_ctx_body (G:beal_pci_ctx) (i:I)`; `(si:I->beal_sector) i`]
   BEAL_CONE_COSTS_FREE_LOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  SPEC_TAC(htm,`h:real`) THEN X_GEN_TAC `h:real` THEN
  DISCH_THEN(MP_TAC o SPECL
   [`beal_pci_ctx_car (H:beal_pci_ctx) (i:I)`;
    `beal_pci_ctx_env (H:beal_pci_ctx) (i:I)`; `(f:I->idx->idx) i`;
    `b':beal_body`; `{beal_cone_up h}`]) THEN
  REWRITE_TAC[BEAL_CONE_BODY_TAPS_SINGLETON; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN
  ASM_SMT_TAC[BEAL_CONE_TEMP_UP; BEAL_CONE_ENV_TYPED_COMP; ETA_AX]);;

type_invention_error := false;;
