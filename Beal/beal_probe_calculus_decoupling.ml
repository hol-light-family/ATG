(* ========================================================================= *)
(* Saturation high up: prices along rays; a raw probe is supplied on every   *)
(* value that sits high enough; the increments of a product with a context   *)
(* that is translated upward are bounded and monotone (decoupling);          *)
(* increments are nonnegative. Part of the internal model of the probe       *)
(* calculus; the file has no definition.                                     *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   adversarial choice along rays, the doubling argument:                   *)
(*     BEAL_PCI_RAY_UNIFORM, BEAL_PCI_RAY_GROWTH, BEAL_PCI_RAY_BOUND;        *)
(*   prices along rays: BEAL_PCI_CTX_PRICE_MID, BEAL_PCI_SLIDE_MID_SHIFT,    *)
(*     BEAL_PCI_CTX_PRICE_SHIFT_DOUBLE;                                      *)
(*   saturation high up: BEAL_PCI_EXISTS_BOUND_TEMP,                         *)
(*     BEAL_PCI_RAW_EXISTS_HIGH_VAR, BEAL_PCI_RAW_EXISTS_HIGH,               *)
(*     BEAL_PCI_CTX_AT_SHIFT_UP, BEAL_PCI_CTX_SUPPLIES_SHIFT_UP;             *)
(*   decoupling: BEAL_PCI_CTX_INC_PROD_BDD, BEAL_PCI_CTX_INC_PROD_MID,       *)
(*     BEAL_PCI_CTX_INC_PROD_SHIFT_LE, BEAL_PCI_CTX_INC_NONNEG,              *)
(*     BEAL_PCI_CTX_INC_LE_INC_ADD.                                          *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml. In this file:                     *)
(* - A context is G with beal_pci_ctx u L G; a raw probe for X is P with     *)
(*   beal_pci_raw u L X P; a map from the carriers of G into X is x with     *)
(*   !i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i); a map *)
(*   z on the carriers of a product context is typed on ixprod               *)
(*   (beal_pci_ctx_car G i) (beal_pci_ctx_car H i).                          *)
(* - Sequences of reals are t:I->real with the pointwise order (0 <= t is    *)
(*   !i. &0 <= t i; t + t is \i. t i + t i; 0 is \i. &0). For all            *)
(*   sufficiently large sequences t is ?t0. !t. (!i. t0 i <= t i) ==> ...;   *)
(*   for a real variable it is eventually ... at_posinfinity.                *)
(* - BEAL_PCI_RAY_BOUND: the function from sequences to asymptotic           *)
(*   quantities is ff:(I->real)->I->real (a representative for every         *)
(*   sequence); that ff t is given by f i (t i) is an equation with          *)
(*   beal_asym_eq u; the bound is c:I->real.                                 *)
(* - The upward translation is beal_cone_up (t i); the identity value is     *)
(*   \i c. c; the sum of two values on a product is group_mul (X i) (x i     *)
(*   (ixfst p)) (y i (ixsnd p)); a finite set of sites is S with FINITE S; a *)
(*   point of the sector is r IN beal_cone_sector_set si.                    *)
(* - BEAL_PCI_RAW_EXISTS_HIGH_VAR, BEAL_PCI_RAW_EXISTS_HIGH: the quantifier  *)
(*   over all contexts inside the existential is the quantifier over the     *)
(*   contexts on subsets of idx.                                             *)
(* - BEAL_PCI_RAY_UNIFORM is proved for every net (no ultrafilter is         *)
(*   needed); the other statements have the hypotheses beal_pc_series (u,L)  *)
(*   or lib_ultrafilter u, the validity of contexts and raw probes, the      *)
(*   typing of the maps.                                                     *)
(* - BEAL_PCI_SLIDE_MID_SHIFT has the hypotheses beal_cone_price_model M     *)
(*   and beal_cone_body M X b, which the proof uses.                         *)
(*                                                                           *)
(* Proofs. BEAL_PCI_RAY_GROWTH: doubling and REAL_ARCH_POW2;                 *)
(* BEAL_PCI_RAY_BOUND: BEAL_PCI_RAY_UNIFORM twice and BEAL_PCI_RAY_GROWTH    *)
(* at each index, with BEAL_ASYM_ARITH_TAC for the passage between ff and    *)
(* its representative; BEAL_PCI_CTX_PRICE_MID: BEAL_CONE_COSTS_COST_SLIDE    *)
(* at each index; BEAL_PCI_EXISTS_BOUND_TEMP: by induction on the finite     *)
(* set (the temperature is affine in r; no compactness);                     *)
(* BEAL_PCI_RAW_EXISTS_HIGH_VAR: the finite sets of sites are chosen by @    *)
(* (the empty set where there is none), then BEAL_PCI_CTX_OCCURS_SUPPLIES    *)
(* with the constant seed 0, BEAL_PCI_CTX_FREE_TAPS_OF_AT,                   *)
(* BEAL_CONE_BODY_COMAP_TAPS, BEAL_CONE_BODY_TAPS_MONO;                      *)
(* BEAL_PCI_CTX_INC_PROD_BDD: the body inclusion by the monotonicity rules   *)
(* of add and comap with BEAL_PC_TYPING_TAC; BEAL_PCI_CTX_INC_PROD_MID: the  *)
(* slide of the three attached bodies from BEAL_PCI_SLIDE_MID_SHIFT by       *)
(* BEAL_CONE_BODY_SLIDE_COMAP, _SLIDE_ADD, _SLIDE_REFL;                      *)
(* BEAL_PCI_CTX_INC_PROD_SHIFT_LE: BEAL_PCI_RAY_BOUND for ff s = the         *)
(* increment of the product with H shifted by beal_cone_up (s i), the        *)
(* representative f i r being the same increment with the constant sequence  *)
(* r (equal at the index i by unfolding).                                    *)
(* The cost laws: the proofs use one directly (BEAL_CONE_COSTS_COST_SLIDE    *)
(* in BEAL_PCI_CTX_PRICE_MID) and others through the theorems of             *)
(* Beal/beal_probe_calculus_context.ml, _free_probes.ml, _attachment.ml,     *)
(* _occurrence.ml. The file has the needs line of Beal/beal_cone.ml (no      *)
(* load cycle: no file that Beal/beal_cone.ml loads is a probe file, and     *)
(* Beal/beal_probe_calculus_free_probes.ml below this file loads it          *)
(* already).                                                                 *)
(* Inputs: Beal/beal_probe_calculus_occurrence.ml and the cost laws          *)
(* (Beal/beal_cone.ml).                                                      *)
(* Used in Beal/beal_probe_calculus_raw_products.ml                          *)
(* (BEAL_PCI_CTX_INC_NONNEG), _probe_port.ml (BEAL_PCI_CTX_INC_NONNEG,       *)
(* BEAL_PCI_CTX_INC_LE_INC_ADD), _probe_tap.ml (BEAL_PCI_RAW_EXISTS_HIGH),   *)
(* _probe_displacement.ml (BEAL_PCI_RAY_BOUND, BEAL_PCI_CTX_PRICE_MID,       *)
(* BEAL_PCI_SLIDE_MID_SHIFT, BEAL_PCI_CTX_PRICE_SHIFT_DOUBLE),               *)
(* _read_evaluation.ml, _probe_defect.ml (BEAL_PCI_CTX_INC_NONNEG),          *)
(* _read_fresh.ml (BEAL_PCI_CTX_SUPPLIES_SHIFT_UP,                           *)
(* BEAL_PCI_CTX_INC_PROD_SHIFT_LE).                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_occurrence.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Adversarial choice along rays, the doubling argument.                     *)
(* ------------------------------------------------------------------------- *)

(* For any net. *)
let BEAL_PCI_RAY_UNIFORM = prove
 (`!(u:(I)net) (s:I->real) (p:I->real->bool).
        (!t. (!i. s i <= t i) ==> eventually (\i. p i (t i)) u)
        ==> eventually (\i. !t. s i <= t ==> p i t) u`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\i:I. if !t. s i <= t ==> (p:I->real->bool) i t then s i
          else @t. s i <= t /\ ~(p i t)`) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

(* The bound for all large t is eventually .. at_posinfinity *)
let BEAL_PCI_RAY_GROWTH = prove
 (`!(g:real->real) c t.
        (!t. &0 <= t ==> &2 * g t <= g (t + t)) /\ g (&0) <= &0 /\
        eventually (\t. g t <= c) at_posinfinity /\ &0 <= t
        ==> g t <= &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dbl") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:real` (LABEL_TAC "bd")) ASSUME_TAC))) THEN
  ASM_CASES_TAC `t = &0` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. &2 pow n * (g:real->real) t <= g (&2 pow n * t)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[real_pow; REAL_MUL_LID; REAL_LE_REFL] THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `max (b / t) (c / (g:real->real) t)` REAL_ARCH_POW2) THEN
  ASM_SMT_TAC[REAL_MAX_LT; REAL_LT_LDIV_EQ]);;

(* ff is a function from sequences of reals to asymptotic quantities         *)
(* (representatives); the order on I->real is the pointwise one, and a       *)
(* condition for all large t on I->real is: for all t above some s           *)
let BEAL_PCI_RAY_BOUND = prove
 (`!(u:(I)net) (ff:(I->real)->I->real) t.
        lib_ultrafilter u /\
        (?f. !t. beal_asym_eq u (ff t) (\i. f i (t i))) /\
        (!t. (!i. &0 <= t i)
             ==> beal_asym_le u (\i. ff t i + ff t i)
                   (\i. ff (\i. &0) i + ff (\i. t i + t i) i)) /\
        (?c s. !t. (!i. s i <= t i) ==> beal_asym_le u (ff t) c) /\
        (!i. &0 <= t i)
        ==> beal_asym_le u (ff t) (ff (\i. &0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f:I->real->real` (LABEL_TAC "rep"))
   (CONJUNCTS_THEN2 (LABEL_TAC "mid") (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:I->real` (X_CHOOSE_THEN `s:I->real` (LABEL_TAC "bd")))
     ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `beal_asym_le (u:(I)net) (\i. (f:I->real->real) i (t i)) (\i. f i (&0))`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th ->
      USE_THEN "rep" (fun r -> BEAL_ASYM_ARITH_TAC
       [th; SPEC `t:I->real` r; REWRITE_RULE[] (SPEC `\i:I. &0` r)]))] THEN
  REWRITE_TAC[beal_asym_le] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `s:I->real`;
    `\(i:I) r. (f:I->real->real) i r <= c i + e`] BEAL_PCI_RAY_UNIFORM) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `(\i. &0):I->real`;
    `\(i:I) r. (f:I->real->real) i r + f i r <= f i (&0) + f i (r + r) + e`]
   BEAL_PCI_RAY_UNIFORM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `t':I->real` THEN DISCH_TAC THEN
    USE_THEN "mid" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `!i:I. &0 <= (t':I->real) i`))) THEN
    DISCH_THEN(fun th ->
      USE_THEN "rep" (fun r -> BEAL_ASYM_ARITH_TAC
       [th; SPEC `t':I->real` r; REWRITE_RULE[] (SPEC `\i:I. &0` r);
        REWRITE_RULE[] (SPEC `\i:I. (t':I->real) i + t' i` r);
        ASSUME `&0 < e`]));
    DISCH_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t':I->real` THEN DISCH_TAC THEN
    USE_THEN "bd" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `!i:I. (s:I->real) i <= (t':I->real) i`))) THEN
    DISCH_THEN(fun th ->
      USE_THEN "rep" (fun r -> BEAL_ASYM_ARITH_TAC
       [th; SPEC `t':I->real` r; ASSUME `&0 < e`]));
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i:I. (!r. &0 <= r
                 ==> (f:I->real->real) i r + f i r <=
                     f i (&0) + f i (r + r) + e) /\
            (!r. s i <= r ==> f i r <= c i + e)) u`
  MP_TAC THENL [ASM_REWRITE_TAC[EVENTUALLY_AND]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\r. (f:I->real->real) i r - (f i (&0) + e)`;
    `(c:I->real) i - (f:I->real->real) i (&0)`; `(t:I->real) i`]
   BEAL_PCI_RAY_GROWTH) THEN
  ASM_SMT_TAC[EVENTUALLY_AT_POSINFINITY]);;

(* ------------------------------------------------------------------------- *)
(* Prices along rays.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_PRICE_MID = prove
 (`!(u:(I)net) (L:I->beal_pm) G0 G1 Gm.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G0 /\ beal_pci_ctx u L G1 /\
        beal_pci_ctx u L Gm /\
        beal_pci_ctx_env G0 = beal_pci_ctx_env Gm /\
        beal_pci_ctx_env G1 = beal_pci_ctx_env Gm /\
        eventually
         (\i. beal_cone_body_slide (L i) (&1 / &2) (beal_pci_ctx_car Gm i)
                (beal_pci_ctx_body G0 i) (beal_pci_ctx_body G1 i)
                (beal_pci_ctx_body Gm i)) u
        ==> beal_asym_le u
              (\i. beal_pci_ctx_price L Gm i + beal_pci_ctx_price L Gm i)
              (\i. beal_pci_ctx_price L G0 i + beal_pci_ctx_price L G1 i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx_car (G0:beal_pci_ctx) = beal_pci_ctx_car (Gm:beal_pci_ctx) /\
    beal_pci_ctx_car (G1:beal_pci_ctx) = beal_pci_ctx_car Gm`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `beal_pci_ctx_env (G1:beal_pci_ctx) = beal_pci_ctx_env (Gm:beal_pci_ctx)` THEN
    UNDISCH_TAC
     `beal_pci_ctx_env (G0:beal_pci_ctx) = beal_pci_ctx_env (Gm:beal_pci_ctx)` THEN
    SIMP_TAC[beal_pci_ctx_env; beal_pci_ctx_car];
    ALL_TAC] THEN
  BEAL_PCI_FACTS_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_PRE_EV THEN
  ASM_REWRITE_TAC[beal_pci_ctx_price] THEN
  MAP_EVERY (fun tm -> UNDISCH_THEN tm SUBST_ALL_TAC)
   [`beal_pci_ctx_car (G0:beal_pci_ctx) = beal_pci_ctx_car (Gm:beal_pci_ctx)`;
    `beal_pci_ctx_car (G1:beal_pci_ctx) = beal_pci_ctx_car (Gm:beal_pci_ctx)`] THEN
  BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_COSTS_COST_SLIDE]);;

let BEAL_PCI_SLIDE_MID_SHIFT = prove
 (`!(M:beal_pm) X b s.
        beal_cone_price_model M /\ beal_cone_body M X b
        ==> beal_cone_body_slide M (&1 / &2) X b
              (beal_cone_body_shift M X b (s + s))
              (beal_cone_body_shift M X b s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`vec 0:real^2`; `(s:real^2) + s`]
   (MATCH_MP BEAL_CONE_BODY_SLIDE_SHIFT
     (ISPEC `&1 / &2` (MATCH_MP BEAL_CONE_BODY_SLIDE_REFL
       (ASSUME `beal_cone_body (M:beal_pm) X b`))))) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_SHIFT_ZERO] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  VECTOR_ARITH_TAC);;

let BEAL_PCI_CTX_PRICE_SHIFT_DOUBLE = prove
 (`!(u:(I)net) (L:I->beal_pm) G s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> beal_asym_eq u
              (\i. beal_pci_ctx_price L (beal_pci_ctx_shift L G s) i +
                   beal_pci_ctx_price L (beal_pci_ctx_shift L G s) i)
              (\i. beal_pci_ctx_price L G i +
                   beal_pci_ctx_price L
                     (beal_pci_ctx_shift L G (\i. s i + s i)) i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_CTX_SHIFT_SHIFT] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PRICE_SHIFT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_shift (L:I->beal_pm) G s`; `s:I->real^2`]
   BEAL_PCI_CTX_PRICE_SHIFT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT; BEAL_PCI_CTX_SHIFT_CLAUSES] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    BEAL_ASYM_ARITH_TAC[th1; th2])));;

(* ------------------------------------------------------------------------- *)
(* Saturation high up.                                                       *)
(* ------------------------------------------------------------------------- *)

(* S is a finite set of sites *)
let BEAL_PCI_EXISTS_BOUND_TEMP = prove
 (`!si (S:real^2->bool).
        FINITE S
        ==> ?t. !r a. r IN beal_cone_sector_set si /\ a IN S
                      ==> beal_cone_temp r a <= t`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`a:real^2`; `S:real^2->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `t:real`) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `max t (abs((a:real^2)$1) *
           max (abs(beal_cone_sector_lo si)) (abs(beal_cone_sector_hi si)) +
           abs(a$2))` THEN
  MAP_EVERY X_GEN_TAC [`r:real`; `b:real^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [ASM_REWRITE_TAC[beal_cone_temp] THEN
    MATCH_MP_TAC(REAL_ARITH
     `x <= y ==> x + a <= max t (y + abs a)`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs((a:real^2)$1) * abs r` THEN ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL;
      beal_cone_sector_set; IN_REAL_INTERVAL];
    ASM_SMT_TAC[]]);;

let BEAL_PCI_RAW_EXISTS_HIGH_VAR = prove
 (`!(u:(I)net) (L:I->beal_pm) X P (si:I->beal_sector).
        beal_pc_series (u,L) /\ beal_pci_raw u L X P
        ==> ?t:I->real.
              !G x. beal_pci_ctx u L G /\
                    (!i c. c IN beal_pci_ctx_car G i
                           ==> x i c IN group_carrier (X i)) /\
                    eventually
                     (\i. beal_cone_env_typed (beal_pci_ctx_env G i) (si i)
                                              (x i)) u /\
                    beal_pci_ctx_at u L G (\i. beal_cone_up (t i)) x
                    ==> beal_pci_ctx_supplies u L X G P x`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  (* The finite sets of sites that bound the body of P *)
  SUBGOAL_THEN
   `?S:I->real^2->bool.
        (!i. FINITE (S i)) /\
        eventually
         (\i. beal_pci_raw_body (P:beal_pci_raw) i SUBSET
              beal_cone_body_taps ((L:I->beal_pm) i)
                (ixprod (group_carrier ((X:I->(idx)group) i))
                        (beal_pci_raw_car P i))
                (S i) (\x. x)) u`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_pci_weak] o
      MATCH_MP BEAL_PCI_WEAK) THEN
    ASM_REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES] THEN DISCH_TAC THEN
    EXISTS_TAC
     `\i:I. if ?s. FINITE s /\
                   beal_pci_raw_body (P:beal_pci_raw) i SUBSET
                   beal_cone_body_taps ((L:I->beal_pm) i)
                     (ixprod (group_carrier ((X:I->(idx)group) i))
                             (beal_pci_raw_car P i))
                     s (\x. x)
            then @s. FINITE s /\
                     beal_pci_raw_body P i SUBSET
                     beal_cone_body_taps (L i)
                       (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
                       s (\x. x)
            else {}` THEN
    ASM_SMT_TAC[FINITE_EMPTY; EVENTUALLY_MONO];
    ALL_TAC] THEN
  MP_TAC(GEN `i:I` (ISPECL [`(si:I->beal_sector) i`; `(S:I->real^2->bool) i`]
    BEAL_PCI_EXISTS_BOUND_TEMP)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t:I->real` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_CTX_FACTS) THEN
  MATCH_MP_TAC BEAL_PCI_CTX_OCCURS_SUPPLIES THEN ASM_REWRITE_TAC[beal_pci_ctx_occurs] THEN
  EXISTS_TAC `\(i:I) (c:idx). group_id (beal_pci_raw_grp (P:beal_pci_raw) i)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i:I. group_id (beal_pci_raw_grp (P:beal_pci_raw) i) IN
          beal_pci_raw_car P i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_LOCAL_CONST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_CTX_FREE_MONO THEN
  EXISTS_TAC
   `\i:I. beal_cone_body_taps ((L:I->beal_pm) i)
            (beal_pci_ctx_car (G:beal_pci_ctx) i) ((S:I->real^2->bool) i)
            ((x:I->idx->idx) i)` THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_TAPS THEN ASM_SIMP_TAC[];
    GEN_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_COMAP THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD];
    ASM_SMT_TAC[BEAL_PCI_CTX_FREE_TAPS_OF_AT; BEAL_CONE_TEMP_UP; ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN STRIP_TAC THEN
  TRANS_TAC SUBSET_TRANS `beal_cone_body_comap ((L:I->beal_pm) i) (ixprod (group_carrier
    ((X:I->(idx)group) i)) (beal_pci_raw_car (P:beal_pci_raw) i)) (beal_pci_ctx_car
    (G:beal_pci_ctx) i) (beal_cone_body_taps (L i) (ixprod (group_carrier (X i))
    (beal_pci_raw_car P i)) ((S:I->real^2->bool) i) (\x. x)) (\c. ixpair ((x:I->idx->idx) i c)
    (group_id (beal_pci_raw_grp P i)))` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_MONO; BEAL_CONE_BODY_TAPS; TR_BASIC_FINITE_IXPROD;
    BEAL_CONE_BODY_COMAP_TAPS; BEAL_CONE_BODY_TAPS_MONO; TR_BASIC_IXPAIR_IN_IXPROD]);;

(* From BEAL_PCI_RAW_EXISTS_HIGH_VAR. *)
let BEAL_PCI_RAW_EXISTS_HIGH = prove
 (`!(u:(I)net) (L:I->beal_pm) X P si.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P
        ==> ?t:I->real.
              !G x. beal_pci_ctx u L G /\
                    (!i c. c IN beal_pci_ctx_car G i
                           ==> x i c IN group_carrier (X i)) /\
                    beal_pci_ctx_typed u G si x /\
                    beal_pci_ctx_at u L G (\i. beal_cone_up (t i)) x
                    ==> beal_pci_ctx_supplies u L X G P x`,
  ASM_SIMP_TAC[BEAL_PCI_RAW_EXISTS_HIGH_VAR; beal_pci_ctx_typed]);;

(* A condition for all large t on I->real is: for all t above some t0 *)
let BEAL_PCI_CTX_AT_SHIFT_UP = prove
 (`!(u:(I)net) (L:I->beal_pm) G (s:I->real).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> ?t0. !t. (!i. t0 i <= t i)
                     ==> beal_pci_ctx_at u L
                           (beal_pci_ctx_shift L G (\i. beal_cone_up (t i)))
                           (\i. beal_cone_up (s i)) (\i (c:idx). c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_EXISTS_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `r:I->real`) THEN
  EXISTS_TAC `\i:I. (s:I->real) i - r i` THEN REWRITE_TAC[] THEN
  X_GEN_TAC `t:I->real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_AT_SHIFT] THEN
  ASM_SMT_TAC[BEAL_PCI_CTX_AT_COOL; ALWAYS_EVENTUALLY; BEAL_CONE_UP_SUB; BEAL_CONE_TEMP_UP]);;

let BEAL_PCI_CTX_SUPPLIES_SHIFT_UP = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> ?t0. !t. (!i. t0 i <= t i)
                     ==> beal_pci_ctx_supplies u L X
                           (beal_pci_ctx_shift L G (\i. beal_cone_up (t i)))
                           P x`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `si:I->beal_sector`
   (ISPEC `beal_pci_ctx_env (G:beal_pci_ctx)` BEAL_PCI_ENV_I_EXISTS) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_EXISTS_HIGH_VAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:I->real` (LABEL_TAC "hs")) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_AT_SHIFT_UP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t0:I->real` THEN DISCH_TAC THEN
  X_GEN_TAC `t:I->real` THEN DISCH_TAC THEN
  REMOVE_THEN "hs" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT; BEAL_PCI_CTX_SHIFT_CLAUSES] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_POST; ETA_AX];
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`;
      `beal_pci_ctx_shift (L:I->beal_pm) G (\i. beal_cone_up (t i))`;
      `\i:I. beal_cone_up ((s:I->real) i)`; `\(i:I) (c:idx). c`;
      `x:I->idx->idx`] BEAL_PCI_CTX_AT_MAP) THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Decoupling: translate upward the second of two independent contexts; the  *)
(* increment on any value cannot increase.                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_INC_PROD_BDD = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P z.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i p. p IN ixprod (beal_pci_ctx_car G i) (beal_pci_ctx_car H i)
               ==> z i p IN group_carrier (X i))
        ==> ?c t0. !t. (!i. t0 i <= t i)
                       ==> beal_asym_le u
                             (beal_pci_ctx_inc L X
                                (beal_pci_ctx_prod L G
                                   (beal_pci_ctx_shift L H
                                      (\i. beal_cone_up (t i)))) P z) c`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  X_CHOOSE_TAC `si:I->beal_sector`
   (ISPEC `beal_pci_ctx_env (beal_pci_ctx_prod (L:I->beal_pm) G H)`
      BEAL_PCI_ENV_I_EXISTS) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_EXISTS_HIGH_VAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:I->real` (LABEL_TAC "hs")) THEN
  ABBREV_TAC
   `G':beal_pci_ctx =
    beal_pci_ctx_more (L:I->beal_pm) G
      (\i. beal_cone_body_tap (L i) (beal_pci_ctx_car G i)
             (beal_cone_up (s i)) (\c. c))` THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) G' /\
    beal_pci_ctx_car (G':beal_pci_ctx) = beal_pci_ctx_car (G:beal_pci_ctx) /\
    beal_pci_ctx_env G' = beal_pci_ctx_env G /\
    beal_pci_ctx_body G' =
    (\i. beal_cone_body_add (L i) (beal_pci_ctx_car G i)
           (beal_pci_ctx_body G i)
           (beal_cone_body_tap (L i) (beal_pci_ctx_car G i)
              (beal_cone_up (s i)) (\c. c)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_MORE_CLAUSES; BEAL_PCI_CTX_MORE; BEAL_CONE_BODY_TAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_at (u:(I)net) (L:I->beal_pm) G'
      (\i. beal_cone_up (s i)) (\i (c:idx). c)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_AT_BODY; ALWAYS_EVENTUALLY; BEAL_CONE_BODY_ADD_ASSOC;
     BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_TAP_ADD_SELF];
    ALL_TAC] THEN
  EXISTS_TAC
   `\i:I. beal_pci_ctx_price (L:I->beal_pm) G' i - beal_pci_ctx_price L G i` THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `H:beal_pci_ctx`; `s:I->real`]
   BEAL_PCI_CTX_AT_SHIFT_UP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t0:I->real` THEN DISCH_THEN(LABEL_TAC "ht0") THEN
  X_GEN_TAC `t:I->real` THEN DISCH_TAC THEN
  REMOVE_THEN "ht0" (MP_TAC o SPEC `t:I->real`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `H':beal_pci_ctx =
    beal_pci_ctx_shift (L:I->beal_pm) H (\i. beal_cone_up (t i))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) H' /\
    beal_pci_ctx_car (H':beal_pci_ctx) = beal_pci_ctx_car (H:beal_pci_ctx) /\
    beal_pci_ctx_env H' = beal_pci_ctx_env H`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_SHIFT_CLAUSES; BEAL_PCI_CTX_SHIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) (beal_pci_ctx_prod L G' H') /\
    beal_pci_ctx u L (beal_pci_ctx_prod L G H')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC BEAL_PCI_CTX_PROD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_supplies (u:(I)net) (L:I->beal_pm) X
      (beal_pci_ctx_prod L G' H') P z`
  (LABEL_TAC "he") THENL
   [REMOVE_THEN "hs" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[BEAL_PCI_CTX_PROD_CLAUSES] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
      ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_POST; ETA_AX; BEAL_PCI_CTX_PROD_CLAUSES];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PCI_CTX_AT_CONGR THEN
    EXISTS_TAC
     `\(i:I) (c:idx). (z:I->idx->idx) i (ixpair (ixfst c) (ixsnd c))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`;
        `beal_pci_ctx_prod (L:I->beal_pm) G' H'`;
        `\i:I. beal_cone_up ((s:I->real) i)`;
        `\(i:I) (c:idx). ixfst c,ixsnd c`;
        `\(i:I) (p:idx#idx). (z:I->idx->idx) i (ixpair (FST p) (SND p))`]
       BEAL_PCI_CTX_AT_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC BEAL_PCI_CTX_AT_PAIR THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`u:(I)net`; `L:I->beal_pm`; `G':beal_pci_ctx`;
          `beal_pci_ctx_prod (L:I->beal_pm) G' H'`;
          `\i:I. beal_cone_up ((s:I->real) i)`; `\(i:I) (c:idx). c`;
          `(\i. ixfst):I->idx->idx`] BEAL_PCI_CTX_AT_EXT) THEN
        ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_EXT_LEFT];
        MP_TAC(ISPECL
         [`u:(I)net`; `L:I->beal_pm`; `H':beal_pci_ctx`;
          `beal_pci_ctx_prod (L:I->beal_pm) G' H'`;
          `\i:I. beal_cone_up ((s:I->real) i)`; `\(i:I) (c:idx). c`;
          `(\i. ixsnd):I->idx->idx`] BEAL_PCI_CTX_AT_EXT) THEN
        ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_EXT_RIGHT]];
      ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PCI_CTX_PROD_CLAUSES; RH_PRICE_JOINT_SPLIT_IN_IXPROD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_le (u:(I)net)
      (beal_pci_ctx_price (L:I->beal_pm)
         (beal_pci_ctx_att L X (beal_pci_ctx_prod L G H') P z))
      (beal_pci_ctx_price L
         (beal_pci_ctx_att L X (beal_pci_ctx_prod L G' H') P z))`
  (LABEL_TAC "hm") THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_PRICE_MONO THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
      `beal_pci_ctx_prod (L:I->beal_pm) G H'`; `P:beal_pci_raw`;
      `z:I->idx->idx`] BEAL_PCI_CTX_ATT) THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
      `beal_pci_ctx_prod (L:I->beal_pm) G' H'`; `P:beal_pci_raw`;
      `z:I->idx->idx`] BEAL_PCI_CTX_ATT) THEN
    ASM_REWRITE_TAC[BEAL_PCI_CTX_PROD_CLAUSES] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_CTX_PROD_CLAUSES] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!i:I. beal_cone_body ((L:I->beal_pm) i)
              (beal_pci_ctx_car (H:beal_pci_ctx) i)
              (beal_pci_ctx_body (H':beal_pci_ctx) i)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_PCI_CTX_FACTS];
      ALL_TAC] THEN
    REPEAT(FIRST
     [MATCH_MP_TAC BEAL_CONE_BODY_ADD_MONO THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC BEAL_CONE_BODY_COMAP_MONO THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC BEAL_CONE_BODY_LE_ADD THEN REPEAT CONJ_TAC;
      BEAL_PC_TYPING_TAC[BEAL_CONE_BODY_TAP]]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G' H'`; `P:beal_pci_raw`;
    `z:I->idx->idx`] BEAL_PCI_CTX_SUPPLIES_INC) THEN
  ASM_REWRITE_TAC[BEAL_PCI_CTX_PROD_CLAUSES] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G':beal_pci_ctx`; `H':beal_pci_ctx`]
   BEAL_PCI_CTX_PRICE_PROD) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `H':beal_pci_ctx`]
   BEAL_PCI_CTX_PRICE_PROD) THEN
  ASM_REWRITE_TAC[beal_pci_ctx_inc] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    USE_THEN "hm" (fun th4 -> BEAL_ASYM_ARITH_TAC[th1; th2; th3; th4])))));;

let BEAL_PCI_CTX_INC_PROD_MID = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P z s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i p. p IN ixprod (beal_pci_ctx_car G i) (beal_pci_ctx_car H i)
               ==> z i p IN group_carrier (X i))
        ==> beal_asym_le u
              (\i. beal_pci_ctx_inc L X
                     (beal_pci_ctx_prod L G (beal_pci_ctx_shift L H s))
                     P z i +
                   beal_pci_ctx_inc L X
                     (beal_pci_ctx_prod L G (beal_pci_ctx_shift L H s))
                     P z i)
              (\i. beal_pci_ctx_inc L X (beal_pci_ctx_prod L G H) P z i +
                   beal_pci_ctx_inc L X
                     (beal_pci_ctx_prod L G
                        (beal_pci_ctx_shift L H (\i. s i + s i))) P z i)`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ABBREV_TAC
   `Hs:beal_pci_ctx = beal_pci_ctx_shift (L:I->beal_pm) H s` THEN
  ABBREV_TAC
   `Hd:beal_pci_ctx = beal_pci_ctx_shift (L:I->beal_pm) H (\i. s i + s i)` THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) Hs /\
    beal_pci_ctx_car (Hs:beal_pci_ctx) = beal_pci_ctx_car (H:beal_pci_ctx) /\
    beal_pci_ctx_env Hs = beal_pci_ctx_env H /\
    beal_pci_ctx_body Hs =
    (\i. beal_cone_body_shift (L i) (beal_pci_ctx_car H i)
           (beal_pci_ctx_body H i) (s i)) /\
    beal_pci_ctx u L Hd /\
    beal_pci_ctx_car (Hd:beal_pci_ctx) = beal_pci_ctx_car H /\
    beal_pci_ctx_env Hd = beal_pci_ctx_env H /\
    beal_pci_ctx_body Hd =
    (\i. beal_cone_body_shift (L i) (beal_pci_ctx_car H i)
           (beal_pci_ctx_body H i) (s i + s i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_SHIFT_CLAUSES; BEAL_PCI_CTX_SHIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) (beal_pci_ctx_prod L G H) /\
    beal_pci_ctx u L (beal_pci_ctx_prod L G Hs) /\
    beal_pci_ctx u L (beal_pci_ctx_prod L G Hd)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_PROD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_att (L:I->beal_pm) X (beal_pci_ctx_prod L G H) P z`;
    `beal_pci_ctx_att (L:I->beal_pm) X (beal_pci_ctx_prod L G Hd) P z`;
    `beal_pci_ctx_att (L:I->beal_pm) X (beal_pci_ctx_prod L G Hs) P z`]
   BEAL_PCI_CTX_PRICE_MID) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_CTX_PROD_CLAUSES; BEAL_PCI_CTX_ATT] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_ADD THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_REFL THEN BEAL_PC_TYPING_TAC[]] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_COMAP THEN CONJ_TAC THENL
     [ALL_TAC; BEAL_PC_TYPING_TAC[]] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_REFL THEN BEAL_PC_TYPING_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_COMAP THEN CONJ_TAC THENL
     [ALL_TAC; BEAL_PC_TYPING_TAC[]] THEN
    MATCH_MP_TAC BEAL_PCI_SLIDE_MID_SHIFT THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `H:beal_pci_ctx`; `s:I->real^2`]
   BEAL_PCI_CTX_PRICE_SHIFT_DOUBLE) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PRICE_PROD) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `Hs:beal_pci_ctx`]
   BEAL_PCI_CTX_PRICE_PROD) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `Hd:beal_pci_ctx`]
   BEAL_PCI_CTX_PRICE_PROD) THEN
  ASM_REWRITE_TAC[beal_pci_ctx_inc] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    DISCH_THEN(fun th4 -> FIRST_X_ASSUM(fun th5 ->
      BEAL_ASYM_ARITH_TAC[th1; th2; th3; th4; th5]))))));;

let BEAL_PCI_CTX_INC_PROD_SHIFT_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P z (t:I->real).
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i p. p IN ixprod (beal_pci_ctx_car G i) (beal_pci_ctx_car H i)
               ==> z i p IN group_carrier (X i)) /\
        (!i. &0 <= t i)
        ==> beal_asym_le u
              (beal_pci_ctx_inc L X
                 (beal_pci_ctx_prod L G
                    (beal_pci_ctx_shift L H (\i. beal_cone_up (t i)))) P z)
              (beal_pci_ctx_inc L X (beal_pci_ctx_prod L G H) P z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  MP_TAC(ISPECL
   [`u:(I)net`;
    `\(s:I->real).
        beal_pci_ctx_inc (L:I->beal_pm) X
          (beal_pci_ctx_prod L G
             (beal_pci_ctx_shift L H (\i. beal_cone_up (s i)))) P z`;
    `t:I->real`] BEAL_PCI_RAY_BOUND) THEN
  ASM_SIMP_TAC[BEAL_CONE_UP_ZERO; BEAL_PCI_CTX_SHIFT_ZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC
     `\(i:I) (r:real).
         beal_pci_ctx_inc (L:I->beal_pm) X
           (beal_pci_ctx_prod L G
              (beal_pci_ctx_shift L H (\j:I. beal_cone_up r))) P z i` THEN
    ASM_SIMP_TAC[BEAL_ASYM_MK_CONGR; ALWAYS_EVENTUALLY; beal_pci_ctx_inc; beal_pci_ctx_price;
      beal_pci_ctx_att; beal_pci_ctx_prod; beal_pci_ctx_shift; beal_pci_ctx_car;
      beal_pci_ctx_body; beal_pci_ctx_env];
    ASM_SIMP_TAC[BEAL_PCI_CTX_INC_PROD_MID; BEAL_CONE_UP_ADD];
    MATCH_MP_TAC BEAL_PCI_CTX_INC_PROD_BDD THEN ASM_REWRITE_TAC[]]);;

let BEAL_PCI_CTX_INC_NONNEG = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_asym_le u (\i. &0) (beal_pci_ctx_inc L X G P x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_SUPPLIES_SHIFT_UP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t0:I->real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i:I. max ((t0:I->real) i) (&0)`) THEN
  REWRITE_TAC[REAL_ARITH `t <= max t (&0)`] THEN
  ABBREV_TAC
   `Gt:beal_pci_ctx =
    beal_pci_ctx_shift (L:I->beal_pm) G
      (\i. beal_cone_up (max ((t0:I->real) i) (&0)))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) Gt /\
    beal_pci_ctx_car (Gt:beal_pci_ctx) = beal_pci_ctx_car (G:beal_pci_ctx)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_SHIFT_CLAUSES; BEAL_PCI_CTX_SHIFT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `G:beal_pci_ctx`; `P:beal_pci_raw`;
    `\(i:I) (p:idx). (x:I->idx->idx) i (ixsnd p)`;
    `\i:I. max ((t0:I->real) i) (&0)`] BEAL_PCI_CTX_INC_PROD_SHIFT_LE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `Gt:beal_pci_ctx`; `P:beal_pci_raw`; `x:I->idx->idx`]
   BEAL_PCI_CTX_INC_PROD_RIGHT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `G:beal_pci_ctx`; `P:beal_pci_raw`; `x:I->idx->idx`]
   BEAL_PCI_CTX_INC_PROD_RIGHT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `Gt:beal_pci_ctx`;
    `P:beal_pci_raw`; `x:I->idx->idx`] BEAL_PCI_CTX_SUPPLIES_INC) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= max t (&0)`; RH_PRICE_JOINT_SPLIT_IN_IXPROD] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    DISCH_THEN(fun th4 -> BEAL_ASYM_ARITH_TAC[th1; th2; th3; th4])))));;

let BEAL_PCI_CTX_INC_LE_INC_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) X G H P x y.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i d. d IN beal_pci_ctx_car H i ==> y i d IN group_carrier (X i))
        ==> beal_asym_le u
              (beal_pci_ctx_inc L X G P x)
              (beal_pci_ctx_inc L X (beal_pci_ctx_prod L G H) P
                 (\i p. group_mul (X i) (x i (ixfst p)) (y i (ixsnd p))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_RAW_FACTS) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `H:beal_pci_ctx`;
    `P:beal_pci_raw`; `y:I->idx->idx`] BEAL_PCI_CTX_SUPPLIES_SHIFT_UP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t0:I->real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i:I. max ((t0:I->real) i) (&0)`) THEN
  REWRITE_TAC[REAL_ARITH `t <= max t (&0)`] THEN
  ABBREV_TAC
   `Ht:beal_pci_ctx =
    beal_pci_ctx_shift (L:I->beal_pm) H
      (\i. beal_cone_up (max ((t0:I->real) i) (&0)))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) Ht /\
    beal_pci_ctx_car (Ht:beal_pci_ctx) = beal_pci_ctx_car (H:beal_pci_ctx)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_SHIFT_CLAUSES; BEAL_PCI_CTX_SHIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_supplies (u:(I)net) (L:I->beal_pm) X
      (beal_pci_ctx_prod L G Ht) P (\i d. (y:I->idx->idx) i (ixsnd d))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `Ht:beal_pci_ctx`;
      `beal_pci_ctx_prod (L:I->beal_pm) G Ht`; `P:beal_pci_raw`;
      `y:I->idx->idx`; `(\i. ixsnd):I->idx->idx`]
     BEAL_PCI_CTX_SUPPLIES_EXT) THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_EXT_RIGHT; BEAL_PCI_CTX_PROD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `H:beal_pci_ctx`; `P:beal_pci_raw`;
    `\(i:I) (p:idx). group_mul ((X:I->(idx)group) i)
                       ((x:I->idx->idx) i (ixfst p))
                       ((y:I->idx->idx) i (ixsnd p))`;
    `\i:I. max ((t0:I->real) i) (&0)`] BEAL_PCI_CTX_INC_PROD_SHIFT_LE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `Ht:beal_pci_ctx`; `P:beal_pci_raw`; `x:I->idx->idx`]
   BEAL_PCI_CTX_INC_PROD_LEFT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G Ht`; `P:beal_pci_raw`;
    `\(i:I) (d:idx). (y:I->idx->idx) i (ixsnd d)`;
    `\(i:I) (p:idx). (x:I->idx->idx) i (ixfst p)`]
   BEAL_PCI_CTX_SUPPLIES_INC_ADD) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_ctx_prod (L:I->beal_pm) G Ht`; `P:beal_pci_raw`;
    `\(i:I) (c:idx). group_mul ((X:I->(idx)group) i)
                       ((y:I->idx->idx) i (ixsnd c))
                       ((x:I->idx->idx) i (ixfst c))`;
    `\(i:I) (p:idx). group_mul ((X:I->(idx)group) i)
                       ((x:I->idx->idx) i (ixfst p))
                       ((y:I->idx->idx) i (ixsnd p))`]
   BEAL_PCI_CTX_INC_CONGR) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_CLAUSES;
                  REAL_ARITH `&0 <= max t (&0)`; BEAL_PCI_CTX_PROD] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; abelian_group; RH_PRICE_JOINT_SPLIT_IN_IXPROD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; RH_PRICE_JOINT_SPLIT_IN_IXPROD] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    DISCH_THEN(fun th4 -> BEAL_ASYM_ARITH_TAC[th1; th2; th3; th4])))));;

type_invention_error := false;;
