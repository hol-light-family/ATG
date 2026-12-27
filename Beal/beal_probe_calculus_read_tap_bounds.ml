(* ========================================================================= *)
(* Bounds for moving the taps of readings (means, the Kraft inequality of a  *)
(* range).                                                                   *)
(*                                                                           *)
(* This file defines nothing.                                                *)
(*                                                                           *)
(* Theorems (names BEAL_PCI_...; in brackets what the proof rests on):       *)
(*   _MEAN_CONST, _MEAN_PROD, _KRAFT_RANGE                                   *)
(*   _MOVE_TAP_LE               (BEAL_CONE_COSTS_COST_TAPS_LE)               *)
(*   _READ_EVAL_MOVE_TAP_LE     (_MOVE_TAP_LE)                               *)
(*   _READ_TAP_SEQ_UB           (_READ_EVAL_MOVE_TAP_LE)                     *)
(*   _READ_TAP_SEQ_BOUND        (BEAL_PCI_CTX_EVAL_SUP)                      *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; asymptotic quantities are  *)
(* representatives I->real with beal_asym_eq u, beal_asym_le u) are in the   *)
(* head of Beal/beal_probe_calculus_raw_probes.ml.                           *)
(* - The tapped maps have values in any type (f:I->idx->B), as in            *)
(*   beal_pci_read_tap_seq; the code lengths are c:I->B->real.               *)
(* - The range of f i is IMAGE (f i) (beal_cone_env_carrier (A i)) (the      *)
(*   image of the carrier), its cardinal is CARD of it; a finite set inside  *)
(*   the range is a finite set s SUBSET that image, exactly as in the cost   *)
(*   law BEAL_CONE_COSTS_COST_TAPS_LE of Beal/beal_cone.ml.                  *)
(* - Sums over the letters are sum over the carrier; the number of letters   *)
(*   is CARD (the carriers are finite by hypothesis); the logarithm is       *)
(*   lib_rlog (its argument is a positive cardinal under the hypotheses).    *)
(* - An asymptotic quantity given by a sequence is the sequence itself; the  *)
(*   two bounds of a reading R against S by d are                            *)
(*   beal_pci_read_ub u L A R S d and beal_pci_read_bound u L A R S d (the   *)
(*   latter with the internal sup beal_pci_read_sup; for readings it is the  *)
(*   sup of predicates by BEAL_PCI_READ_SUP_PRED, which is how the public    *)
(*   laws BEAL_PC_READ_TAP_SEQ_BOUND, _READ_TAP_BOUND follow).               *)
(* - Typing: beal_pc_series (u,L); beal_pc_envs A (the letters are finite    *)
(*   and not empty); beal_pci_ctx u L G with x typed on its carriers into    *)
(*   the carriers of A (BEAL_PCI_READ_EVAL_MOVE_TAP_LE).                     *)
(* - BEAL_PCI_MEAN_CONST is stated for a finite nonempty set of any type;    *)
(*   BEAL_PCI_MEAN_PROD for the set of codes ixprod X Y of two sets of idx   *)
(*   (the only use: the context of a request over the base context in        *)
(*   BEAL_PCI_READ_TAP_SEQ_BOUND).                                           *)
(* - BEAL_PCI_MOVE_TAP_LE has the hypotheses beal_cone_price_model M,        *)
(*   FINITE X, X nonempty, d a body on X, A an environment on X (the forms   *)
(*   of the laws of Beal/beal_cone.ml).                                      *)
(*                                                                           *)
(* The cost laws. No statement mentions them. One proof cites cost laws:     *)
(* BEAL_PCI_MOVE_TAP_LE uses BEAL_CONE_COSTS_COST_TAPS_LE of                 *)
(* Beal/beal_cone.ml and BEAL_CONE_COSTS_COST_MONO of                        *)
(* Beal/beal_cone_costs_b.ml. So this file has the needs lines of both (no   *)
(* load cycle: no file in the needs closure of the law files is a probe      *)
(* file, and both are already loaded by                                      *)
(* Beal/beal_probe_calculus_free_probes.ml). Inputs:                         *)
(* Beal/beal_probe_calculus_read_tap.ml and the two law files.               *)
(*                                                                           *)
(* The proofs. BEAL_PCI_MOVE_TAP_LE: BEAL_CONE_COSTS_COST_TAPS_LE at the     *)
(* body d + tap b f with S = {b}, T = {a} (its hypothesis on the taps is     *)
(* tap + tap = tap, BEAL_CONE_BODY_TAP_ADD_SELF), the width of the pair by   *)
(* BEAL_CONE_SECTOR_W_PAIR_SUB and _W_PAIR, then BEAL_CONE_COSTS_COST_MONO.  *)
(* BEAL_PCI_READ_EVAL_MOVE_TAP_LE: BEAL_PCI_READ_REALIZES_TAP_SEQ for both   *)
(* readings, the comap of a tap (BEAL_CONE_BODY_COMAP_TAP),                  *)
(* BEAL_PCI_MOVE_TAP_LE at the indices where the body of the context is      *)
(* separated, the composed map is typed (BEAL_PCI_CTX_ASSIGNS_TYPED) and the *)
(* Kraft inequality holds (the range of f o x is inside the image of the     *)
(* carrier). BEAL_PCI_READ_TAP_SEQ_BOUND: BEAL_PCI_CTX_EVAL_SUP over the     *)
(* base context for both sups, BEAL_PCI_READ_EVAL_MOVE_TAP_LE in the request *)
(* context of the representative of T along ixfst, and BEAL_PCI_MEAN_PROD.   *)
(* Lemma and helper: BEAL_PCI_READ_TAP_BOUNDS_MOVE_ARITH (the linear         *)
(* arithmetic of BEAL_PCI_READ_EVAL_MOVE_TAP_LE on variables); the OCaml     *)
(* helper beal_pci_read_tap_bounds_asym_tac (as                              *)
(* beal_pci_read_product_asym_tac of                                         *)
(* Beal/beal_probe_calculus_read_product.ml: bound variables renamed by the  *)
(* height of their abstraction, then BEAL_ASYM_LINARITH_TAC on the           *)
(* asymptotic assumptions).                                                  *)
(*                                                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_tap.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Three lemmas on means and on the Kraft sum of a range (finite types are   *)
(* finite sets; the product is the set of codes ixprod X Y).                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_MEAN_CONST = prove
 (`!(X:K->bool) c.
        FINITE X /\ ~(X = {}) ==> sum X (\x. c) / &(CARD X) = c`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_CONST] THEN
  SUBGOAL_THEN `~(&(CARD(X:K->bool)) = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; CONV_TAC REAL_FIELD]);;

(* X may be empty: both sides are then 0 *)
let BEAL_PCI_MEAN_PROD = prove
 (`!(X:idx->bool) (Y:idx->bool) f.
        FINITE X /\ FINITE Y /\ ~(Y = {})
        ==> sum (ixprod X Y) (\z. f (ixfst z)) / &(CARD (ixprod X Y)) =
            sum X f / &(CARD X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum (ixprod X Y) (\z. (f:idx->real) (ixfst z)) = &(CARD Y) * sum X f`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_ARCH_SUM_IXPROD_LEMMA; TR_BASIC_IXPAIR; SUM_CONST;
                 SUM_LMUL];
    ASM_SIMP_TAC[TR_BASIC_CARD_IXPROD; GSYM REAL_OF_NUM_MUL; real_div;
      REAL_INV_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH
     `(y * s) * (ix * iy):real = (s * ix) * (y * iy)`] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_OF_NUM_EQ; CARD_EQ_0; REAL_MUL_RID]]);;

(* The Kraft sum of a range (the cardinal is that of the image of the        *)
(* carrier; the logarithm is lib_rlog)                                       *)
let BEAL_PCI_KRAFT_RANGE = prove
 (`!(X:idx->bool) (f:idx->B) s.
        FINITE X /\ ~(X = {}) /\ FINITE s /\ s SUBSET IMAGE f X
        ==> sum s (\y. exp(--(lib_rlog(&(CARD(IMAGE f X)))))) <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(IMAGE (f:idx->B) X) /\ ~(IMAGE f X = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(CARD(IMAGE (f:idx->B) X))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; CARD_EQ_0; ARITH_RULE `0 < n <=> ~(n = 0)`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[lib_rlog; REAL_LT_IMP_NZ; REAL_EXP_NEG; EXP_LOG;
               REAL_ARITH `&0 < x ==> abs x = x`; SUM_CONST] THEN
  ASM_SMT_TAC[real_div; REAL_LE_LDIV_EQ; CARD_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Moving a tap of a separated body (a real inequality in one laboratory M,  *)
(* from the cost laws BEAL_CONE_COSTS_COST_TAPS_LE and                       *)
(* BEAL_CONE_COSTS_COST_MONO).                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_MOVE_TAP_LE = prove
 (`!(M:beal_pm) X d A si (f:idx->B) a b c.
        beal_cone_price_model M /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body M X d /\ beal_cone_env_carrier A = X /\
        beal_cone_body_sep M X d /\ beal_cone_env_typed A si f /\
        (!s. FINITE s /\ s SUBSET IMAGE f X
             ==> sum s (\y. exp(--(c y))) <= &1)
        ==> beal_cone_body_cost M X
              (beal_cone_body_add M X d (beal_cone_body_tap M X a f)) A <=
            beal_cone_body_cost M X
              (beal_cone_body_add M X d (beal_cone_body_tap M X b f)) A +
            beal_cone_sector_width si
              (\r. max (beal_cone_temp r a - beal_cone_temp r b) (&0)) *
            (sum X (\x. c (f x)) / &(CARD X))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:beal_pm`; `X:idx->bool`;
    `beal_cone_body_add (M:beal_pm) X d (beal_cone_body_tap M X b (f:idx->B))`;
    `A:beal_env`; `si:beal_sector`; `{b:real^2}`; `f:idx->B`; `{a:real^2}`;
    `c:B->real`] BEAL_CONE_COSTS_COST_TAPS_LE) THEN
  ASM_SIMP_TAC[FINITE_SING; NOT_INSERT_EMPTY;
                  BEAL_CONE_BODY_TAPS_SINGLETON; BEAL_CONE_BODY_ADD;
                    BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_TAP] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_TAP_ADD_SELF;
                 SUBSET_REFL; BEAL_CONE_BODY_TAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_sector_w si ({b} UNION {a}) - beal_cone_sector_w si {b} =
    beal_cone_sector_width si
      (\r. max (beal_cone_temp r a - beal_cone_temp r b) (&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SET_RULE `{b:real^2} UNION {a} = {a,b}`;
      BEAL_CONE_SECTOR_W_SINGLETON; BEAL_CONE_SECTOR_W_PAIR_SUB] THEN
    REWRITE_TAC[BEAL_CONE_SECTOR_W_PAIR; BEAL_CONE_TEMP_SUB;
                BEAL_CONE_TEMP_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= z ==> x <= z`) THEN
  ASM_SMT_TAC[BEAL_CONE_COSTS_COST_MONO; BEAL_CONE_BODY_ADD;
    BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_ADD_MONO;
    BEAL_CONE_BODY_LE_ADD; BEAL_CONE_BODY_TAP]);;

(* ------------------------------------------------------------------------- *)
(* The bounds for readings. f has values in any type; its range is the image *)
(* of the carrier of A i.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The linear arithmetic of BEAL_PCI_READ_EVAL_MOVE_TAP_LE, on variables *)
let BEAL_PCI_READ_TAP_BOUNDS_MOVE_ARITH = prove
 (`!(u:(I)net) ea eb pa pb pg w.
        beal_asym_eq u ea (\i. pa i - pg i) /\
        beal_asym_eq u eb (\i. pb i - pg i) /\
        beal_asym_le u pa (\i. pb i + w i)
        ==> beal_asym_le u ea (\i. eb i + w i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_PCI_READ_EVAL_MOVE_TAP_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) A G si a b (f:I->idx->B) (c:I->B->real) x.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pci_ctx u L G /\
        (!i z. z IN beal_pci_ctx_car G i
               ==> x i z IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u /\
        eventually
         (\i. !s. FINITE s /\
                  s SUBSET IMAGE (f i) (beal_cone_env_carrier (A i))
                  ==> sum s (\y. exp(--(c i y))) <= &1) u
        ==> beal_asym_le u
              (beal_pci_ctx_eval u L G A (beal_pci_read_tap_seq u L A a f) x)
              (\i. beal_pci_ctx_eval u L G A
                     (beal_pci_read_tap_seq u L A b f) x i +
                   beal_cone_sector_width si
                     (\r. max (beal_cone_temp r (a i) -
                               beal_cone_temp r (b i)) (&0)) *
                   (sum (beal_pci_ctx_car G i) (\z. c i (f i (x i z))) /
                    &(CARD (beal_pci_ctx_car G i))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
                 `a:I->real^2`; `f:I->idx->B`]
    BEAL_PCI_READ_REALIZES_TAP_SEQ) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
                 `b:I->real^2`; `f:I->idx->B`]
    BEAL_PCI_READ_REALIZES_TAP_SEQ) THEN
  ASM_REWRITE_TAC[beal_pci_read_realizes] THEN
  DISCH_THEN(MP_TAC o SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
                 `A:I->beal_env`; `si:beal_sector`; `x:I->idx->idx`;
                 `f:I->idx->B`] BEAL_PCI_CTX_ASSIGNS_TYPED) THEN
  ASM_REWRITE_TAC[beal_pci_ctx_typed] THEN DISCH_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  MATCH_MP_TAC BEAL_PCI_READ_TAP_BOUNDS_MOVE_ARITH THEN
  MAP_EVERY EXISTS_TAC [`beal_pci_ctx_price (L:I->beal_pm) (beal_pci_ctx_more L
    G (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
    (beal_pci_ctx_car G i) (beal_cone_body_tap (L i) (beal_cone_env_carrier (A
    i)) (a i) ((f:I->idx->B) i)) (x i)))`;
    `beal_pci_ctx_price (L:I->beal_pm) (beal_pci_ctx_more L G (\i.
    beal_cone_body_comap (L i) (beal_cone_env_carrier (A i)) (beal_pci_ctx_car
    G i) (beal_cone_body_tap (L i) (beal_cone_env_carrier (A i)) (b i)
    ((f:I->idx->B) i)) (x i)))`; `beal_pci_ctx_price (L:I->beal_pm) G`] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC BEAL_ASYM_PRE_EV THEN
  REWRITE_TAC[beal_pci_ctx_price; BEAL_PCI_CTX_MORE_CLAUSES] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check ((=) `eventually:(I->bool)->(I)net->bool`
    o fst o strip_comb o concl))) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_TAP] THEN
  MP_TAC(ISPECL
   [`(L:I->beal_pm) i`; `beal_pci_ctx_car (G:beal_pci_ctx) i`;
    `beal_pci_ctx_body (G:beal_pci_ctx) i`;
    `beal_pci_ctx_env (G:beal_pci_ctx) i`; `si:beal_sector`;
    `\z:idx. (f:I->idx->B) i ((x:I->idx->idx) i z)`;
    `(a:I->real^2) i`; `(b:I->real^2) i`; `(c:I->B->real) i`]
   BEAL_PCI_MOVE_TAP_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[IN_IMAGE]);;

(* From BEAL_PCI_READ_EVAL_MOVE_TAP_LE with BEAL_PCI_KRAFT_RANGE and         *)
(* BEAL_PCI_MEAN_CONST                                                       *)
let BEAL_PCI_READ_TAP_SEQ_UB = prove
 (`!(u:(I)net) (L:I->beal_pm) A si a b (f:I->idx->B).
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u
        ==> beal_pci_read_ub u L A
              (beal_pci_read_tap_seq u L A a f)
              (beal_pci_read_tap_seq u L A b f)
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r (a i) -
                               beal_cone_temp r (b i)) (&0)) *
                   lib_rlog(&(CARD(IMAGE (f i)
                                         (beal_cone_env_carrier (A i))))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_ub] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `si:beal_sector`; `a:I->real^2`; `b:I->real^2`; `f:I->idx->B`;
    `\(i:I) (y:B). lib_rlog(&(CARD(IMAGE ((f:I->idx->B) i)
                                   (beal_cone_env_carrier (A i)))))`;
    `x:I->idx->idx`] BEAL_PCI_READ_EVAL_MOVE_TAP_LE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx]) THEN
  ASM_SIMP_TAC[BEAL_PCI_MEAN_CONST] THEN ASM_SMT_TAC[ALWAYS_EVENTUALLY;
    BEAL_PCI_KRAFT_RANGE; beal_pc_envs]);;

(* Asymptotic linear arithmetic from the asymptotic relations among the      *)
(* assumptions, after rewriting them and the goal with rw and making bound   *)
(* variables canonical                                                       *)
let beal_pci_read_tap_bounds_asym_tac (rw:thm list) : tactic =
  BEAL_ASYM_CANON_ARITH_TAC rw [];;

(* c is a family of code lengths with the Kraft inequality on the range of   *)
(* f i, eventually                                                           *)
let BEAL_PCI_READ_TAP_SEQ_BOUND = prove
 (`!(u:(I)net) (L:I->beal_pm) A si a b (f:I->idx->B) (c:I->B->real).
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u /\
        eventually
         (\i. !s. FINITE s /\
                  s SUBSET IMAGE (f i) (beal_cone_env_carrier (A i))
                  ==> sum s (\y. exp(--(c i y))) <= &1) u
        ==> beal_pci_read_bound u L A
              (beal_pci_read_tap_seq u L A a f)
              (beal_pci_read_tap_seq u L A b f)
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r (a i) -
                               beal_cone_temp r (b i)) (&0)) *
                   (sum (beal_cone_env_carrier (A i)) (\x. c i (f i x)) /
                    &(CARD(beal_cone_env_carrier (A i)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_bound] THEN
  X_GEN_TAC `tt:beal_probe` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. beal_pci_read (u:(I)net) (L:I->beal_pm) A
          (beal_pci_read_tap_seq u L A s (f:I->idx->B))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_PCI_READ_TAP_SEQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. beal_pci_read_sup (u:(I)net) (L:I->beal_pm) A
          (beal_pci_read_tap_seq u L A s (f:I->idx->B)) tt =
        beal_pci_read_sup u L A tt (beal_pci_read_tap_seq u L A s f)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_PCI_READ_SUP_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_read_cost] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p = beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A tt` THEN
  SUBGOAL_THEN
   `beal_pci_request (u:(I)net) (L:I->beal_pm)
      (\i. beal_cone_env_carrier (A i)) p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_REP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
    `beal_pci_ctx_base (L:I->beal_pm) A`; `p:beal_pci_request`;
    `\(i:I) (x:idx). x`] BEAL_PCI_EVALUATION_REQUEST_FACTS) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_ASSIGNS_BASE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
    `beal_pci_ctx_base (L:I->beal_pm) A`; `tt:beal_probe`;
    `beal_pci_read_tap_seq (u:(I)net) (L:I->beal_pm) A a (f:I->idx->B)`;
    `\(i:I) (x:idx). x`] BEAL_PCI_CTX_EVAL_SUP) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
    `beal_pci_ctx_base (L:I->beal_pm) A`; `tt:beal_probe`;
    `beal_pci_read_tap_seq (u:(I)net) (L:I->beal_pm) A b (f:I->idx->B)`;
    `\(i:I) (x:idx). x`] BEAL_PCI_CTX_EVAL_SUP) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_ASSIGNS_BASE] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
    `beal_pci_ctx_request (L:I->beal_pm) (beal_pci_ctx_base L A) p
       (\(i:I) (x:idx). x)`;
    `si:beal_sector`; `a:I->real^2`; `b:I->real^2`; `f:I->idx->B`;
    `c:I->B->real`; `\(i:I) (z:idx). ixfst z`]
   BEAL_PCI_READ_EVAL_MOVE_TAP_LE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. beal_pci_ctx_car
          (beal_pci_ctx_request (L:I->beal_pm) (beal_pci_ctx_base L A) p
             (\i x. x)) i =
        ixprod (beal_cone_env_carrier (A i))
               (beal_pci_raw_car (beal_pci_request_raw p) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_REQUEST];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_request]) THEN
  BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `!i. sum (ixprod (beal_cone_env_carrier ((A:I->beal_env) i))
                    (beal_pci_raw_car
                       (beal_pci_request_raw (p:beal_pci_request)) i))
            (\z. (c:I->B->real) i ((f:I->idx->B) i (ixfst z))) /
        &(CARD (ixprod (beal_cone_env_carrier (A i))
                       (beal_pci_raw_car (beal_pci_request_raw p) i))) =
        sum (beal_cone_env_carrier (A i)) (\x. c i (f i x)) /
        &(CARD (beal_cone_env_carrier (A i)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_MEAN_PROD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
     fst(dest_const(fst(strip_comb(concl th)))) = "beal_asym_le")) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  beal_pci_read_tap_bounds_asym_tac []);;

type_invention_error := false;;
