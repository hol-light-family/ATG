(* ========================================================================= *)
(* The calculus of the action of a coefficient map on bounded probes over a  *)
(* sequence of finite commutative rings: stable probes, the pull star a P    *)
(* by a coefficient, its kernel ker a P (the largest subprobe killed by a),  *)
(* the loss of capacity, and nilpotents of full rank.                        *)
(*                                                                           *)
(*   beal_pc_b_probe_stable L si X P     P is stable: closed under pull by   *)
(*                                       arbitrary sequences of scalars      *)
(*     BEAL_PC_B_PROBE_STABLE_SUP, _STABLE_FINSET_SUP, _STABLE_PULL,         *)
(*     _STABLE_PULL_MUL                                                      *)
(*   the coefficient map: BEAL_JETS_COEFF_ZERO                               *)
(*   beal_jets_coeff_star L si X C a P   the pull of P by the coefficient a  *)
(*     BEAL_JETS_COEFF_STAR_MONO, _STAR_LE, _STABLE_STAR, _STAR_BOT,         *)
(*     _STAR_SUP, _STAR_FINSET_SUP, _COOL_STAR, _STAR_ONE, _STAR_MUL,        *)
(*     _STAR_SWAP, _STAR_ANTI, _KILL_DVD, _KILL_DOWN, _STAR_ZERO_OF,         *)
(*     _STAR_ZERO, _STAR_ADD, _STAR_SUM, _KILL_SUM, _STAR_CONGR              *)
(*   beal_jets_coeff_ker L si X C a P    the largest subprobe killed by a    *)
(*     BEAL_JETS_COEFF_HAS_KER, _LE_KER, _KER_LE, _KILL_KER, _KER_MONO,      *)
(*     _KER_INTERVAL, _KER_DVD                                               *)
(*   beal_jets_coeff_loss L si X C a P : real   the loss of capacity         *)
(*     BEAL_JETS_COEFF_CAP_STAR, _CAP_KER, _CAP_ADD, _LOSS_ONE,              *)
(*     _LOSS_OF_KILL, _LOSS_EQ_DEFECT, _LOSS_MUL_EQ, _LOSS_MUL,              *)
(*     _LOSS_MUL_OF_LE, _LOSS_POW, _LOSS_FINSET_SUP                          *)
(*   beal_jets_coeff_full L si r X C x n P   x is a nilpotent attaining      *)
(*                                       full rank on P                      *)
(*     BEAL_JETS_COEFF_FULL_STABLE, _NILP, _RANK (its three conditions),     *)
(*     BEAL_JETS_COEFF_FULL_LOSS_POW_EQ, _KER_POW, _KER_LE_STAR,             *)
(*     _LOSS_MUL_EQ_OF_DVD, _LOSS_PROD_EQ_OF_DVD, _KER_FACTOR                *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_frame.ml).                                 *)
(* - L:beal_series with beal_pc_series L; the sequence of finite             *)
(*   commutative rings is X:I->(idx)ring with                                *)
(*   !i. FINITE (ring_carrier (X i)); the family of groups of the probes is  *)
(*   \i. ring_additive_group (X i); a bounded probe is P:beal_probe with     *)
(*   beal_pc_b_probe L si (\i. ring_additive_group (X i)) P; the order,      *)
(*   sup, bottom, finite sup, capacity, defect, pull and cooling are         *)
(*   beal_pc_probe_le, beal_pc_probe_sup, beal_pc_b_probe_bot, _fsup, _cap,  *)
(*   _defect, _pull, _cool. The index set of a finite sup is a finite set    *)
(*   d:D->bool of any type.                                                  *)
(* - The ring of coefficients is r:R ring; a, b, x are elements of its       *)
(*   carrier; divisibility is ring_divides r a b; sums, products and powers  *)
(*   in it are ring_sum, ring_product, ring_pow. A coefficient map is        *)
(*   C:R->I->idx with beal_jets_coeff (FST L) r X C; its action is           *)
(*   beal_jets_coeff_act X C a; a sequence of scalars is c:I->idx in the     *)
(*   carriers, and the multiplier by it is \i x. ring_mul (X i) (c i) x.     *)
(* - beal_jets_coeff_star, _ker, _loss take L, the sector, the ring family   *)
(*   and the map; they do not take r (their definitions do not need it).     *)
(*   beal_jets_coeff_ker is the transfer of P along the action from the tap  *)
(*   at the zero site; that it is a bounded probe (floor and bound) is the   *)
(*   statement BEAL_JETS_COEFF_KER.                                          *)
(* - beal_jets_coeff_full is the conjunction of its three conditions.        *)
(*   Natural-number subtraction n - i is truncated; the statements have      *)
(*   i <= n or 2 * i <= n.                                                   *)
(* - Typing: the series, the finiteness of the rings, beal_pc_b_probe for    *)
(*   every probe variable, the coefficient map and the membership of a, b,   *)
(*   x, f j in the carrier of r. BEAL_JETS_COEFF_HAS_KER: the typing of the  *)
(*   value x is a hypothesis (the right side does not give it), the world    *)
(*   is not (both sides give it).                                            *)
(* - BEAL_JETS_COEFF_ZERO holds for every net (no ultrafilter is needed).    *)
(* - BEAL_JETS_COEFF_CAP_STAR is an identity of real numbers and has no      *)
(*   hypothesis.                                                             *)
(* - BEAL_JETS_COEFF_STAR, BEAL_JETS_COEFF_KER: star and ker are bounded     *)
(*   probes.                                                                 *)
(* Inputs: Beal/beal_jet_bounds_frame.ml (beal_jets_coeff,                   *)
(* beal_jets_coeff_act; through it Beal/beal_jet_bounds_bounded_probes_b.ml  *)
(* and the public constants and laws of the probe calculus).                 *)
(* Auxiliary lemmas (prefix BEAL_JB_COEFFICIENTS_):                          *)
(* BEAL_JB_COEFFICIENTS_GROUPS (the additive groups of a family of finite    *)
(* rings are a family of finite abelian groups), _MUL_HOM (a multiplier is   *)
(* additive), _RING_HOM (a ring homomorphism is additive), _TAP_ZERO (the    *)
(* tap at the zero site is a probe), _PULL_MUL (the pull along a multiplier  *)
(* is a bounded probe), _PULL_MUL_CONGR (it depends on the scalars           *)
(* eventually only), _PULL_MUL_MUL (two multipliers compose to the           *)
(* multiplier by the product), _STAR_CONGR_LE (one half of                   *)
(* BEAL_JETS_COEFF_STAR_CONGR).                                              *)
(* Proofs: from the laws of Beal/beal_jet_bounds_bounded_probes.ml and       *)
(* _b.ml and the laws BEAL_PC_PROBE_LE_TRANSFER_IFF,                         *)
(* BEAL_PC_WORLD_HAS_TRANSFER, BEAL_PC_PROBE_LEN_TRANSFER,                   *)
(* BEAL_PC_PROBE_TRANSFER_LE of the probe calculus. Pulls along maps that    *)
(* agree on the carriers are identified by BEAL_PC_PROBE_PULL_AGREE.         *)
(* Arithmetic priority: real. Natural-number binders (n, i) are annotated.   *)
(* ========================================================================= *)
(* Pruned for this repository: 66 of the 67 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_frame.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas (prefix BEAL_JB_COEFFICIENTS_): the additive groups of   *)
(* a family of finite rings, the multipliers as additive maps, and the pull  *)
(* of a bounded probe along a multiplier (it depends on the scalars          *)
(* eventually only, and two multipliers compose to the multiplier by the     *)
(* product).                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The additive groups of a family of finite rings are a family of finite    *)
(* abelian groups                                                            *)
let BEAL_JB_COEFFICIENTS_GROUPS = prove
 (`!(X:I->(idx)ring).
        (!i. FINITE (ring_carrier (X i)))
        ==> beal_pc_groups (\i. ring_additive_group (X i))`,
  SIMP_TAC[beal_pc_groups; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP]);;

(* A multiplier is additive *)
let BEAL_JB_COEFFICIENTS_MUL_HOM = prove
 (`!(r:(idx)ring) c.
        c IN ring_carrier r
        ==> group_homomorphism (ring_additive_group r,ring_additive_group r)
                               (\x. ring_mul r c x)`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
    RING_MUL; RING_ADD_LDISTRIB]);;

(* A ring homomorphism is additive *)
let BEAL_JB_COEFFICIENTS_RING_HOM = prove
 (`!(r:(idx)ring) (r':(idx)ring) f.
        ring_homomorphism (r,r') f
        ==> group_homomorphism (ring_additive_group r,ring_additive_group r')
                               f`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ring_homomorphism; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP]);;

(* The tap at the zero site is a probe on a family of finite rings *)
let BEAL_JB_COEFFICIENTS_TAP_ZERO = prove
 (`!(L:beal_series) si (X:I->(idx)ring).
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i)))
        ==> beal_pc_probe L si (\i. ring_additive_group (X i))
              (beal_pc_probe_tap L si (\i. ring_additive_group (X i))
                                 (vec 0))`,
  ASM_SMT_TAC[beal_pc_b_probe_bot; BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_BOT;
    BEAL_JB_COEFFICIENTS_GROUPS]);;

(* The pull along a multiplier is a bounded probe *)
let BEAL_JB_COEFFICIENTS_PULL_MUL = prove
 (`!(L:beal_series) si (X:I->(idx)ring) P c.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        (!i. c i IN ring_carrier (X i))
        ==> beal_pc_b_probe L si (\i. ring_additive_group (X i))
              (beal_pc_b_probe_pull L si (\i. ring_additive_group (X i))
                 (\i. ring_additive_group (X i)) P
                 (\i x. ring_mul (X i) (c i) x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN
  ASM_SIMP_TAC[BEAL_JB_COEFFICIENTS_GROUPS; BEAL_JB_COEFFICIENTS_MUL_HOM]);;

(* The pull along a multiplier depends on the scalars eventually only *)
let BEAL_JB_COEFFICIENTS_PULL_MUL_CONGR = prove
 (`!(L:beal_series) si (X:I->(idx)ring) P c e.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        (!i. c i IN ring_carrier (X i)) /\ (!i. e i IN ring_carrier (X i)) /\
        eventually (\i. c i = e i) (FST L)
        ==> beal_pc_b_probe_pull L si (\i. ring_additive_group (X i))
              (\i. ring_additive_group (X i)) P
              (\i x. ring_mul (X i) (c i) x) =
            beal_pc_b_probe_pull L si (\i. ring_additive_group (X i))
              (\i. ring_additive_group (X i)) P
              (\i x. ring_mul (X i) (e i) x)`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL_CONGR; BEAL_JB_COEFFICIENTS_GROUPS;
    BEAL_JB_COEFFICIENTS_MUL_HOM; EVENTUALLY_MONO]);;

(* Two multipliers compose to the multiplier by the product *)
let BEAL_JB_COEFFICIENTS_PULL_MUL_MUL = prove
 (`!(L:beal_series) si (X:I->(idx)ring) P c e.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        (!i. c i IN ring_carrier (X i)) /\ (!i. e i IN ring_carrier (X i))
        ==> beal_pc_b_probe_pull L si (\i. ring_additive_group (X i))
              (\i. ring_additive_group (X i))
              (beal_pc_b_probe_pull L si (\i. ring_additive_group (X i))
                 (\i. ring_additive_group (X i)) P
                 (\i x. ring_mul (X i) (c i) x))
              (\i x. ring_mul (X i) (e i) x) =
            beal_pc_b_probe_pull L si (\i. ring_additive_group (X i))
              (\i. ring_additive_group (X i)) P
              (\i x. ring_mul (X i) (ring_mul (X i) (c i) (e i)) x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_PULL; BEAL_JB_COEFFICIENTS_GROUPS;
    BEAL_JB_COEFFICIENTS_MUL_HOM; beal_pc_b_probe_pull] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC BEAL_PC_PROBE_PULL_AGREE THEN
  ASM_SIMP_TAC[BEAL_JB_COEFFICIENTS_GROUPS; BEAL_JB_COEFFICIENTS_MUL_HOM;
               BEAL_PC_B_PROBE_RAW; RING_ADDITIVE_GROUP; RING_MUL;
               RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Stable bounded probes.                                                    *)
(* ------------------------------------------------------------------------- *)

(* Stable probes: closed under pull by arbitrary sequences of scalars *)
let beal_pc_b_probe_stable = new_definition
 `beal_pc_b_probe_stable (L:beal_series) (si:beal_sector) (X:I->(idx)ring)
                         (P:beal_probe) <=>
    !c. (!i. c i IN ring_carrier (X i))
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si (\i. ring_additive_group (X i))
                 (\i. ring_additive_group (X i)) P
                 (\i x. ring_mul (X i) (c i) x))
              P`;;

let BEAL_PC_B_PROBE_STABLE_SUP = prove
 (`!(L:beal_series) si (X:I->(idx)ring) P Q.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q /\
        beal_pc_b_probe_stable L si X P /\ beal_pc_b_probe_stable L si X Q
        ==> beal_pc_b_probe_stable L si X (beal_pc_probe_sup P Q)`,
  ASM_SMT_TAC[beal_pc_b_probe_stable; BEAL_PC_B_PROBE_PULL_SUP;
    BEAL_JB_COEFFICIENTS_GROUPS; BEAL_JB_COEFFICIENTS_MUL_HOM;
    BEAL_PC_PROBE_SUP_MONO]);;

let BEAL_PC_B_PROBE_STABLE_FINSET_SUP = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (d:D->bool) p.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        FINITE d /\
        (!j. j IN d ==> beal_pc_b_probe L si (\i. ring_additive_group (X i)) (p j)) /\
        (!j. j IN d ==> beal_pc_b_probe_stable L si X (p j))
        ==> beal_pc_b_probe_stable L si X
              (beal_pc_b_probe_fsup L si (\i. ring_additive_group (X i)) d p)`,
  ASM_SMT_TAC[beal_pc_b_probe_stable; BEAL_PC_B_PROBE_PULL_FINSET_SUP;
    BEAL_JB_COEFFICIENTS_GROUPS; BEAL_JB_COEFFICIENTS_MUL_HOM;
    BEAL_PC_B_PROBE_FSUP_MONO]);;

(* f is a family of ring homomorphisms from Y i to X i *)
let BEAL_PC_B_PROBE_STABLE_PULL = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (Y:I->(idx)ring) P f.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        (!i. FINITE (ring_carrier (Y i))) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe_stable L si X P /\
        (!i. ring_homomorphism (Y i,X i) (f i))
        ==> beal_pc_b_probe_stable L si Y
              (beal_pc_b_probe_pull L si (\i. ring_additive_group (Y i))
                 (\i. ring_additive_group (X i)) P f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_b_probe_stable] THEN STRIP_TAC THEN
  X_GEN_TAC `c:I->idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!i. group_homomorphism
           (ring_additive_group ((Y:I->(idx)ring) i),
            ring_additive_group ((X:I->(idx)ring) i)) ((f:I->idx->idx) i)) /\
    (!i x. x IN ring_carrier (Y i) ==> f i x IN ring_carrier (X i)) /\
    (!i x y. x IN ring_carrier (Y i) /\ y IN ring_carrier (Y i)
             ==> f i (ring_mul (Y i) x y) = ring_mul (X i) (f i x) (f i y))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JB_COEFFICIENTS_RING_HOM; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  (* the scalars f i (c i) *)
  FIRST_X_ASSUM(MP_TAC o SPEC `\i:I. (f:I->idx->idx) i (c i)` o
    check (fun th -> is_forall(concl th) &&
                     fst(dest_var(fst(dest_forall(concl th)))) = "c")) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`;
                 `\i:I. ring_additive_group ((Y:I->(idx)ring) i)`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `beal_pc_b_probe_pull (L:beal_series) si
                    (\i:I. ring_additive_group ((X:I->(idx)ring) i))
                    (\i:I. ring_additive_group ((X:I->(idx)ring) i)) P
                    (\i x. ring_mul (X i) ((f:I->idx->idx) i ((c:I->idx) i)) x)`;
                 `P:beal_probe`; `f:I->idx->idx`]
        BEAL_PC_B_PROBE_PULL_MONO) THEN
  ASM_SIMP_TAC[BEAL_JB_COEFFICIENTS_GROUPS; BEAL_JB_COEFFICIENTS_PULL_MUL;
    BEAL_PC_B_PROBE_PULL_PULL; BEAL_JB_COEFFICIENTS_MUL_HOM] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_pc_b_probe_pull] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_PULL_AGREE THEN
  ASM_SIMP_TAC[BEAL_JB_COEFFICIENTS_GROUPS; BEAL_PC_B_PROBE_RAW;
               RING_ADDITIVE_GROUP] THEN
  X_GEN_TAC `i:I` THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; BEAL_JB_COEFFICIENTS_MUL_HOM; o_DEF]);;

let BEAL_PC_B_PROBE_STABLE_PULL_MUL = prove
 (`!(L:beal_series) si (X:I->(idx)ring) P c.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe_stable L si X P /\
        (!i. c i IN ring_carrier (X i))
        ==> beal_pc_b_probe_stable L si X
              (beal_pc_b_probe_pull L si (\i. ring_additive_group (X i))
                 (\i. ring_additive_group (X i)) P
                 (\i x. ring_mul (X i) (c i) x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_b_probe_stable] THEN STRIP_TAC THEN
  X_GEN_TAC `e:I->idx` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_COEFFICIENTS_PULL_MUL_MUL) THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`;
                 `P:beal_probe`; `e:I->idx`; `c:I->idx`]
        BEAL_JB_COEFFICIENTS_PULL_MUL_MUL) THEN
  SUBGOAL_THEN
   `!i:I. ring_mul (X i) (e i) (c i) =
          ring_mul ((X:I->(idx)ring) i) (c i) (e i)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL_MONO; BEAL_JB_COEFFICIENTS_GROUPS;
    BEAL_JB_COEFFICIENTS_MUL_HOM; BEAL_JB_COEFFICIENTS_PULL_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Pull by a coefficient.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_COEFF_ZERO = prove
 (`!(u:(I)net) (r:R ring) X C.
        beal_jets_coeff u r X C
        ==> eventually (\i. C (ring_0 r) i = ring_0 (X i)) u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ring_0 (r:R ring)`; `ring_0 (r:R ring)`] o
    MATCH_MP BEAL_JETS_COEFF_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  SIMP_TAC[RING_0; RING_ADD_LZERO] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `!r (x:idx). x IN ring_carrier r
                ==> x = ring_add r x x ==> x = ring_0 r`) THEN
  ASM_SIMP_TAC[RING_0]);;

(* Pull by a coefficient *)
let beal_jets_coeff_star = new_definition
 `beal_jets_coeff_star (L:beal_series) (si:beal_sector) (X:I->(idx)ring)
                       (C:R->I->idx) (a:R) (P:beal_probe) =
    beal_pc_b_probe_pull L si (\i. ring_additive_group (X i))
      (\i. ring_additive_group (X i)) P (beal_jets_coeff_act X C a)`;;

(* It is a bounded probe *)
let BEAL_JETS_COEFF_STAR = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_pc_b_probe L si (\i. ring_additive_group (X i))
              (beal_jets_coeff_star L si X C a P)`,
  ASM_SIMP_TAC[BEAL_JETS_COEFF_REP; beal_jets_coeff_star; beal_jets_coeff_act;
    BEAL_JB_COEFFICIENTS_PULL_MUL]);;

let BEAL_JETS_COEFF_STAR_MONO = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P Q.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q /\
        beal_pc_probe_le P Q
        ==> beal_pc_probe_le (beal_jets_coeff_star L si X C a P)
                             (beal_jets_coeff_star L si X C a Q)`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_REP; beal_jets_coeff_star; beal_jets_coeff_act;
    BEAL_PC_B_PROBE_PULL_MONO; BEAL_JB_COEFFICIENTS_GROUPS;
    BEAL_JB_COEFFICIENTS_MUL_HOM]);;

let BEAL_JETS_COEFF_STAR_LE = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe_stable L si X P
        ==> beal_pc_probe_le (beal_jets_coeff_star L si X C a P) P`,
  ASM_SIMP_TAC[beal_pc_b_probe_stable; BEAL_JETS_COEFF_REP; beal_jets_coeff_star;
    beal_jets_coeff_act]);;

let BEAL_JETS_COEFF_STABLE_STAR = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe_stable L si X P
        ==> beal_pc_b_probe_stable L si X (beal_jets_coeff_star L si X C a P)`,
  ASM_SIMP_TAC[BEAL_JETS_COEFF_REP; beal_jets_coeff_star; beal_jets_coeff_act;
    BEAL_PC_B_PROBE_STABLE_PULL_MUL]);;

let BEAL_JETS_COEFF_STAR_BOT = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r
        ==> beal_jets_coeff_star L si X C a
              (beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))) =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_REP; beal_jets_coeff_star; beal_jets_coeff_act;
    BEAL_PC_B_PROBE_PULL_BOT; BEAL_JB_COEFFICIENTS_GROUPS;
    BEAL_JB_COEFFICIENTS_MUL_HOM]);;

let BEAL_JETS_COEFF_STAR_SUP = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P Q.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q
        ==> beal_jets_coeff_star L si X C a (beal_pc_probe_sup P Q) =
            beal_pc_probe_sup (beal_jets_coeff_star L si X C a P)
                              (beal_jets_coeff_star L si X C a Q)`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_REP; beal_jets_coeff_star; beal_jets_coeff_act;
    BEAL_PC_B_PROBE_PULL_SUP; BEAL_JB_COEFFICIENTS_GROUPS;
    BEAL_JB_COEFFICIENTS_MUL_HOM]);;

let BEAL_JETS_COEFF_STAR_FINSET_SUP = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a (d:D->bool) p.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        FINITE d /\
        (!j. j IN d ==> beal_pc_b_probe L si (\i. ring_additive_group (X i)) (p j))
        ==> beal_jets_coeff_star L si X C a
              (beal_pc_b_probe_fsup L si (\i. ring_additive_group (X i)) d p) =
            beal_pc_b_probe_fsup L si (\i. ring_additive_group (X i)) d
              (\j. beal_jets_coeff_star L si X C a (p j))`,
  ASM_SIMP_TAC[BEAL_JETS_COEFF_REP; beal_jets_coeff_star; beal_jets_coeff_act;
    BEAL_PC_B_PROBE_PULL_FINSET_SUP; BEAL_JB_COEFFICIENTS_GROUPS;
    BEAL_JB_COEFFICIENTS_MUL_HOM]);;

let BEAL_JETS_COEFF_COOL_STAR = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P t.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_pc_b_probe_cool L si (\i. ring_additive_group (X i))
              (beal_jets_coeff_star L si X C a P) t =
            beal_jets_coeff_star L si X C a
              (beal_pc_b_probe_cool L si (\i. ring_additive_group (X i)) P t)`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_REP; beal_jets_coeff_star; beal_jets_coeff_act;
    BEAL_PC_B_PROBE_COOL_PULL; BEAL_JB_COEFFICIENTS_GROUPS;
    BEAL_JB_COEFFICIENTS_MUL_HOM]);;

let BEAL_JETS_COEFF_STAR_ONE = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_jets_coeff_star L si X C (ring_1 r) P = P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_ONE) THEN
  REWRITE_TAC[beal_jets_coeff_star; beal_jets_coeff_act] THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`;
                 `P:beal_probe`; `(C:R->I->idx) (ring_1 r)`;
                 `\i:I. ring_1 ((X:I->(idx)ring) i)`]
        BEAL_JB_COEFFICIENTS_PULL_MUL_CONGR) THEN
  ASM_SIMP_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `beal_pc_b_probe_pull (L:beal_series) si
      (\i:I. ring_additive_group ((X:I->(idx)ring) i))
      (\i:I. ring_additive_group ((X:I->(idx)ring) i)) P (\i c. c)` THEN
  ASM_SMT_TAC[beal_pc_b_probe_pull; BEAL_PC_PROBE_PULL_AGREE;
    BEAL_JB_COEFFICIENTS_GROUPS; BEAL_JB_COEFFICIENTS_MUL_HOM; BEAL_PC_B_PROBE_RAW;
    RING_ADDITIVE_GROUP; RING_1; RING_MUL_LID; BEAL_PC_B_PROBE_PULL_ID]);;

let BEAL_JETS_COEFF_STAR_MUL = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_jets_coeff_star L si X C (ring_mul r a b) P =
            beal_jets_coeff_star L si X C b (beal_jets_coeff_star L si X C a P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  ASM_SIMP_TAC[beal_jets_coeff_star; beal_jets_coeff_act;
    BEAL_JB_COEFFICIENTS_PULL_MUL_MUL] THEN
  MATCH_MP_TAC BEAL_JB_COEFFICIENTS_PULL_MUL_CONGR THEN
  ASM_SMT_TAC[RING_MUL; BEAL_JETS_COEFF_MUL]);;

let BEAL_JETS_COEFF_STAR_SWAP = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_jets_coeff_star L si X C a (beal_jets_coeff_star L si X C b P) =
            beal_jets_coeff_star L si X C b (beal_jets_coeff_star L si X C a P)`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_MUL; RING_MUL_SYM]);;

let BEAL_JETS_COEFF_STAR_ANTI = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe_stable L si X P /\ ring_divides r a b
        ==> beal_pc_probe_le (beal_jets_coeff_star L si X C b P)
                             (beal_jets_coeff_star L si X C a P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:R` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[BEAL_JETS_COEFF_STAR_MUL] THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_STAR_LE THEN EXISTS_TAC `r:R ring` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_COEFF_STAR; MATCH_MP_TAC BEAL_JETS_COEFF_STABLE_STAR] THEN
  EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[]);;

let BEAL_JETS_COEFF_KILL_DVD = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_jets_coeff_star L si X C a P =
        beal_pc_b_probe_bot L si (\i. ring_additive_group (X i)) /\
        ring_divides r a b
        ==> beal_jets_coeff_star L si X C b P =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))`,
  ASM_SMT_TAC[ring_divides; BEAL_JETS_COEFF_STAR_MUL; BEAL_JETS_COEFF_STAR_BOT]);;

let BEAL_JETS_COEFF_KILL_DOWN = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P Q.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q /\
        beal_pc_probe_le P Q /\
        beal_jets_coeff_star L si X C a Q =
        beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))
        ==> beal_jets_coeff_star L si X C a P =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_MONO; BEAL_PC_B_PROBE_LE_BOT;
    BEAL_JETS_COEFF_STAR]);;

let BEAL_JETS_COEFF_STAR_ZERO_OF = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        eventually (\i. C a i = ring_0 (X i)) (FST L)
        ==> beal_jets_coeff_star L si X C a P =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  REWRITE_TAC[beal_jets_coeff_star; beal_jets_coeff_act] THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`;
                 `P:beal_probe`; `(C:R->I->idx) a`;
                 `\i:I. ring_0 ((X:I->(idx)ring) i)`]
        BEAL_JB_COEFFICIENTS_PULL_MUL_CONGR) THEN
  ASM_SIMP_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PC_B_PROBE_PULL_ZERO; BEAL_JB_COEFFICIENTS_GROUPS;
    RING_ADDITIVE_GROUP; beal_pc_b_probe_pull] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_PULL_AGREE THEN
  ASM_SIMP_TAC[BEAL_JB_COEFFICIENTS_GROUPS; BEAL_JB_COEFFICIENTS_MUL_HOM;
               BEAL_PC_B_PROBE_RAW; RING_ADDITIVE_GROUP; RING_0;
               RING_MUL_LZERO]);;

let BEAL_JETS_COEFF_STAR_ZERO = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_jets_coeff_star L si X C (ring_0 r) P =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_COEFF_STAR_ZERO_OF THEN
  EXISTS_TAC `r:R ring` THEN ASM_SIMP_TAC[RING_0; BEAL_JETS_COEFF_ZERO]);;

let BEAL_JETS_COEFF_STAR_ADD = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_pc_probe_le
              (beal_jets_coeff_star L si X C (ring_add r a b) P)
              (beal_pc_probe_sup (beal_jets_coeff_star L si X C a P)
                                 (beal_jets_coeff_star L si X C b P))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  REWRITE_TAC[beal_jets_coeff_star; beal_jets_coeff_act] THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`;
                 `P:beal_probe`; `(C:R->I->idx) (ring_add r a b)`;
                 `\i:I. ring_add ((X:I->(idx)ring) i) ((C:R->I->idx) a i)
                                 (C b i)`]
        BEAL_JB_COEFFICIENTS_PULL_MUL_CONGR) THEN
  ASM_SIMP_TAC[RING_ADD] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_COEFF_ADD];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `P:beal_probe`;
                 `\(i:I) (x:idx). ring_mul ((X:I->(idx)ring) i)
                                           ((C:R->I->idx) a i) x`;
                 `\(i:I) (x:idx). ring_mul ((X:I->(idx)ring) i)
                                           ((C:R->I->idx) b i) x`]
        BEAL_PC_B_PROBE_PULL_ADD_LE) THEN
  ASM_SIMP_TAC[BEAL_JB_COEFFICIENTS_GROUPS; BEAL_JB_COEFFICIENTS_MUL_HOM;
               RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[beal_pc_b_probe_pull] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_PULL_AGREE THEN
  ASM_SIMP_TAC[BEAL_JB_COEFFICIENTS_GROUPS; BEAL_JB_COEFFICIENTS_MUL_HOM;
               BEAL_PC_B_PROBE_RAW; RING_ADDITIVE_GROUP; RING_ADD;
               RING_ADD_RDISTRIB]);;

let BEAL_JETS_COEFF_STAR_SUM = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C (d:D->bool) f P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\
        FINITE d /\ (!j. j IN d ==> f j IN ring_carrier r) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_pc_probe_le
              (beal_jets_coeff_star L si X C (ring_sum r d f) P)
              (beal_pc_b_probe_fsup L si (\i. ring_additive_group (X i)) d
                 (\j. beal_jets_coeff_star L si X C (f j) P))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                    a /\ b /\ c /\ f ==> d ==> e ==> g`] THEN
  STRIP_TAC THEN SPEC_TAC(`d:D->bool`,`d:D->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[BEAL_PC_B_PROBE_FSUP_EMPTY; BEAL_PC_B_PROBE_FSUP_INSERT;
              FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES; BEAL_JETS_COEFF_STAR_ZERO; BEAL_PC_PROBE_LE_REFL];
    MAP_EVERY X_GEN_TAC [`k:D`; `d:D->bool`] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC
     `beal_pc_probe_sup
        (beal_jets_coeff_star (L:beal_series) si (X:I->(idx)ring)
           (C:R->I->idx) (f (k:D)) P)
        (beal_jets_coeff_star L si X C (ring_sum r d f) P)` THEN
    ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_ADD; RING_SUM; BEAL_PC_PROBE_SUP_MONO;
      BEAL_PC_PROBE_LE_REFL]]);;

let BEAL_JETS_COEFF_KILL_SUM = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C (d:D->bool) f P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\
        FINITE d /\ (!j. j IN d ==> f j IN ring_carrier r) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        (!j. j IN d
             ==> beal_jets_coeff_star L si X C (f j) P =
                 beal_pc_b_probe_bot L si (\i. ring_additive_group (X i)))
        ==> beal_jets_coeff_star L si X C (ring_sum r d f) P =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `beal_jets_coeff_star (L:beal_series) si (X:I->(idx)ring)
                    (C:R->I->idx) (ring_sum r (d:D->bool) f) P`]
        BEAL_PC_B_PROBE_LE_BOT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_COEFF_STAR THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[RING_SUM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC
   `beal_pc_b_probe_fsup (L:beal_series) si
      (\i:I. ring_additive_group ((X:I->(idx)ring) i)) (d:D->bool)
      (\j. beal_jets_coeff_star L si X (C:R->I->idx) (f j) P)` THEN
  ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_SUM; BEAL_PC_B_PROBE_FSUP_LE; BEAL_PC_B_PROBE_BOT;
    BEAL_JB_COEFFICIENTS_GROUPS; BEAL_PC_PROBE_LE_REFL]);;

(* One half of BEAL_JETS_COEFF_STAR_CONGR                                    *)
let BEAL_JB_COEFFICIENTS_STAR_CONGR_LE = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_jets_coeff_star L si X C (ring_sub r a b) P =
        beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))
        ==> beal_pc_probe_le (beal_jets_coeff_star L si X C a P)
                             (beal_jets_coeff_star L si X C b P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`;
                 `r:R ring`; `C:R->I->idx`; `ring_sub r a b:R`; `b:R`;
                 `P:beal_probe`] BEAL_JETS_COEFF_STAR_ADD) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  SUBGOAL_THEN `ring_add r (ring_sub r a b) b:R = a` SUBST1_TAC THENL
   [UNDISCH_TAC `(b:R) IN ring_carrier r` THEN
    UNDISCH_TAC `(a:R) IN ring_carrier r` THEN
    SPEC_TAC(`r:R ring`,`r:R ring`) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_BOT_SUP; BEAL_JETS_COEFF_STAR]);;

let BEAL_JETS_COEFF_STAR_CONGR = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_jets_coeff_star L si X C (ring_sub r a b) P =
        beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))
        ==> beal_jets_coeff_star L si X C a P = beal_jets_coeff_star L si X C b P`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_JB_COEFFICIENTS_STAR_CONGR_LE THEN
  EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_KILL_DVD THEN
  MAP_EVERY EXISTS_TAC [`r:R ring`; `ring_sub r a b:R`] THEN
  ASM_SMT_TAC[RING_SUB; RING_DIVIDES_NEG; RING_DIVIDES_REFL; RING_NEG_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Kernel.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The largest subprobe killed by a coefficient *)
let beal_jets_coeff_ker = new_definition
 `beal_jets_coeff_ker (L:beal_series) (si:beal_sector) (X:I->(idx)ring)
                      (C:R->I->idx) (a:R) (P:beal_probe) =
    beal_pc_probe_transfer L si (\i. ring_additive_group (X i))
      (\i. ring_additive_group (X i)) P (beal_jets_coeff_act X C a)
      (beal_pc_probe_tap L si (\i. ring_additive_group (X i)) (vec 0))`;;

(* It is a bounded probe (floor and bound) *)
let BEAL_JETS_COEFF_KER = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_pc_b_probe L si (\i. ring_additive_group (X i))
              (beal_jets_coeff_ker L si X C a P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_FLOOR) THEN
  MP_TAC(SPEC_ALL BEAL_JB_COEFFICIENTS_TAP_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_jets_coeff_ker; beal_jets_coeff_act; beal_pc_b_probe] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_TRANSFER THEN
    ASM_SIMP_TAC[BEAL_JB_COEFFICIENTS_MUL_HOM];
    ASM_SMT_TAC[BEAL_PC_PROBE_LE_TRANSFER_IFF; BEAL_JB_COEFFICIENTS_MUL_HOM;
      BEAL_PC_PROBE_LE_REFL; BEAL_PC_B_PROBE_PULL_BOT; BEAL_JB_COEFFICIENTS_GROUPS;
      beal_pc_b_probe_pull; beal_pc_b_probe_bot];
    MATCH_MP_TAC BEAL_PC_B_PROBE_BD_OF_LE THEN
    EXISTS_TAC `P:beal_probe` THEN ASM_SMT_TAC[BEAL_PC_PROBE_TRANSFER;
      BEAL_PC_PROBE_TRANSFER_LE; BEAL_JB_COEFFICIENTS_MUL_HOM]]);;

(* The typing of the value x is a hypothesis *)
let BEAL_JETS_COEFF_HAS_KER = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P W x.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_val (\i. ring_carrier (X i)) x
        ==> (beal_pc_world_has W (beal_jets_coeff_ker L si X C a P) x <=>
             ?y. beal_pc_world_has W
                   (beal_pc_probe_tap L si (\i. ring_additive_group (X i))
                                      (vec 0)) y /\
                 beal_pc_world_has W P
                   (\i w. ring_sub (X i) (x i w)
                            (ring_mul (X i) (C a i) (y i w))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  MP_TAC(SPEC_ALL BEAL_JB_COEFFICIENTS_TAP_ZERO) THEN
  ASM_SIMP_TAC[beal_jets_coeff_ker; beal_jets_coeff_act; BEAL_PC_WORLD_HAS_TRANSFER;
    BEAL_JB_COEFFICIENTS_MUL_HOM; RING_ADDITIVE_GROUP; beal_pc_val_sub; ring_sub]);;

let BEAL_JETS_COEFF_LE_KER = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P Q.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q
        ==> (beal_pc_probe_le P (beal_jets_coeff_ker L si X C a Q) <=>
             beal_pc_probe_le P Q /\
             beal_jets_coeff_star L si X C a P =
             beal_pc_b_probe_bot L si (\i. ring_additive_group (X i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  MP_TAC(SPEC_ALL BEAL_JB_COEFFICIENTS_TAP_ZERO) THEN
  REWRITE_TAC[beal_jets_coeff_ker; beal_jets_coeff_star;
              beal_jets_coeff_act] THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `Q:beal_probe`; `P:beal_probe`;
                 `beal_pc_probe_tap (L:beal_series) si
                    (\i:I. ring_additive_group ((X:I->(idx)ring) i))
                    (vec 0)`;
                 `\(i:I) (x:idx). ring_mul ((X:I->(idx)ring) i)
                                           ((C:R->I->idx) a i) x`;
                 `vec 0:real^2`]
        BEAL_PC_PROBE_LE_TRANSFER_IFF) THEN
  ASM_SIMP_TAC[BEAL_JB_COEFFICIENTS_MUL_HOM; BEAL_PC_PROBE_LE_REFL;
               BEAL_PC_B_PROBE_RAW] THEN
  ASM_SIMP_TAC[GSYM beal_pc_b_probe_pull; GSYM beal_pc_b_probe_bot;
    BEAL_PC_B_PROBE_LE_BOT; BEAL_JB_COEFFICIENTS_PULL_MUL]);;

let BEAL_JETS_COEFF_KER_LE = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_pc_probe_le (beal_jets_coeff_ker L si X C a P) P`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_LE_KER; BEAL_PC_PROBE_LE_REFL; BEAL_JETS_COEFF_KER]);;

let BEAL_JETS_COEFF_KILL_KER = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_jets_coeff_star L si X C a (beal_jets_coeff_ker L si X C a P) =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_LE_KER; BEAL_PC_PROBE_LE_REFL; BEAL_JETS_COEFF_KER]);;

let BEAL_JETS_COEFF_KER_MONO = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P Q.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q /\
        beal_pc_probe_le P Q
        ==> beal_pc_probe_le (beal_jets_coeff_ker L si X C a P)
                             (beal_jets_coeff_ker L si X C a Q)`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_LE_KER; BEAL_JETS_COEFF_KER; BEAL_JETS_COEFF_KER_LE;
    BEAL_JETS_COEFF_KILL_KER; BEAL_PC_PROBE_LE_TRANS]);;

let BEAL_JETS_COEFF_KER_INTERVAL = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P Q.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q /\
        beal_pc_probe_le (beal_jets_coeff_ker L si X C a Q) P /\
        beal_pc_probe_le P Q
        ==> beal_jets_coeff_ker L si X C a P = beal_jets_coeff_ker L si X C a Q`,
  ASM_SMT_TAC[BEAL_PC_PROBE_LE_ANTISYM; BEAL_JETS_COEFF_KER_MONO;
    BEAL_JETS_COEFF_LE_KER; BEAL_JETS_COEFF_KER; BEAL_JETS_COEFF_KILL_KER]);;

let BEAL_JETS_COEFF_KER_DVD = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        ring_divides r a b
        ==> beal_pc_probe_le (beal_jets_coeff_ker L si X C a P)
                             (beal_jets_coeff_ker L si X C b P)`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_LE_KER; BEAL_JETS_COEFF_KER; BEAL_JETS_COEFF_KER_LE;
    BEAL_JETS_COEFF_KILL_KER; BEAL_JETS_COEFF_KILL_DVD]);;

(* ------------------------------------------------------------------------- *)
(* Loss.                                                                     *)
(* ------------------------------------------------------------------------- *)

let beal_jets_coeff_loss = new_definition
 `beal_jets_coeff_loss (L:beal_series) (si:beal_sector) (X:I->(idx)ring)
                       (C:R->I->idx) (a:R) (P:beal_probe) =
    beal_pc_b_probe_cap L si (\i. ring_additive_group (X i)) P -
    beal_pc_b_probe_cap L si (\i. ring_additive_group (X i))
      (beal_jets_coeff_star L si X C a P)`;;

(* An identity of real numbers: no hypothesis *)
let BEAL_JETS_COEFF_CAP_STAR = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (C:R->I->idx) a P.
        beal_pc_b_probe_cap L si (\i. ring_additive_group (X i))
          (beal_jets_coeff_star L si X C a P) =
        beal_pc_b_probe_cap L si (\i. ring_additive_group (X i)) P -
        beal_jets_coeff_loss L si X C a P`,
  REWRITE_TAC[beal_jets_coeff_loss] THEN REAL_ARITH_TAC);;

let BEAL_JETS_COEFF_CAP_KER = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (X i))
              (beal_jets_coeff_ker L si X C a P) =
            beal_jets_coeff_loss L si X C a P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_SCALE_INJ THEN
  MAP_EVERY EXISTS_TAC [`FST(L:beal_series)`; `si:beal_sector`] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[beal_pc_series];
    ALL_TAC] THEN
  REWRITE_TAC[beal_jets_coeff_loss; BEAL_PC_B_PROBE_SCALE_SUB] THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `beal_jets_coeff_ker (L:beal_series) si (X:I->(idx)ring)
                    (C:R->I->idx) a P`] BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `P:beal_probe`] BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `beal_jets_coeff_star (L:beal_series) si (X:I->(idx)ring)
                    (C:R->I->idx) a P`;
                 `beal_pc_b_probe_bot (L:beal_series) si
                    (\i:I. ring_additive_group ((X:I->(idx)ring) i))`]
        BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `\i:I. ring_additive_group ((X:I->(idx)ring) i)`;
                 `P:beal_probe`;
                 `beal_pc_probe_tap (L:beal_series) si
                    (\i:I. ring_additive_group ((X:I->(idx)ring) i))
                    (vec 0)`;
                 `\(i:I) (x:idx). ring_mul ((X:I->(idx)ring) i)
                                           ((C:R->I->idx) a i) x`;
                 `vec 0:real^2`]
        BEAL_PC_PROBE_LEN_TRANSFER) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_DEFECT_BOT; BEAL_JB_COEFFICIENTS_MUL_HOM;
    BEAL_PC_PROBE_LE_REFL; BEAL_JB_COEFFICIENTS_TAP_ZERO; BEAL_JETS_COEFF_KER;
    BEAL_JETS_COEFF_STAR; BEAL_PC_B_PROBE_BOT; BEAL_JB_COEFFICIENTS_GROUPS;
    beal_jets_coeff_ker; beal_jets_coeff_star; beal_jets_coeff_act;
    beal_pc_b_probe_pull; beal_pc_b_probe_bot] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_JETS_COEFF_CAP_ADD = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (X i))
              (beal_jets_coeff_star L si X C a P) +
            beal_pc_b_probe_cap L si (\i. ring_additive_group (X i))
              (beal_jets_coeff_ker L si X C a P) =
            beal_pc_b_probe_cap L si (\i. ring_additive_group (X i)) P`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_CAP_KER; beal_jets_coeff_loss]);;

let BEAL_JETS_COEFF_LOSS_ONE = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_jets_coeff_loss L si X C (ring_1 r) P = &0`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_ONE; beal_jets_coeff_loss]);;

let BEAL_JETS_COEFF_LOSS_OF_KILL = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_jets_coeff_star L si X C a P =
        beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))
        ==> beal_jets_coeff_loss L si X C a P =
            beal_pc_b_probe_cap L si (\i. ring_additive_group (X i)) P`,
  ASM_SMT_TAC[beal_jets_coeff_loss; BEAL_PC_B_PROBE_CAP_BOT;
    BEAL_JB_COEFFICIENTS_GROUPS]);;

let BEAL_JETS_COEFF_LOSS_EQ_DEFECT = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe_stable L si X P
        ==> beal_jets_coeff_loss L si X C a P =
            beal_pc_b_probe_defect L si (\i. ring_additive_group (X i)) P
              (beal_jets_coeff_star L si X C a P)`,
  ASM_SMT_TAC[beal_jets_coeff_loss; BEAL_PC_B_PROBE_DEFECT_OF_GE;
    BEAL_JETS_COEFF_STAR_LE]);;

let BEAL_JETS_COEFF_LOSS_MUL_EQ = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P
        ==> beal_jets_coeff_loss L si X C (ring_mul r a b) P =
            beal_jets_coeff_loss L si X C a P +
            beal_jets_coeff_loss L si X C b (beal_jets_coeff_star L si X C a P)`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_MUL; beal_jets_coeff_loss]);;

let BEAL_JETS_COEFF_LOSS_MUL = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe_stable L si X P
        ==> beal_jets_coeff_loss L si X C (ring_mul r a b) P <=
            beal_jets_coeff_loss L si X C a P + beal_jets_coeff_loss L si X C b P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  ASM_SIMP_TAC[BEAL_JETS_COEFF_LOSS_MUL_EQ; REAL_LE_LADD; beal_jets_coeff_loss] THEN
  GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV o RAND_CONV)
   [beal_jets_coeff_star] THEN
  REWRITE_TAC[beal_jets_coeff_act] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_LOSS_MONO THEN
  ASM_SIMP_TAC[BEAL_JB_COEFFICIENTS_GROUPS; BEAL_JB_COEFFICIENTS_MUL_HOM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_COEFF_STAR; MATCH_MP_TAC BEAL_JETS_COEFF_STAR_LE] THEN
  EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[]);;

let BEAL_JETS_COEFF_LOSS_MUL_OF_LE = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a b P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe_stable L si X P /\
        beal_pc_probe_le (beal_jets_coeff_ker L si X C b P)
                         (beal_jets_coeff_star L si X C a P)
        ==> beal_jets_coeff_loss L si X C (ring_mul r a b) P =
            beal_jets_coeff_loss L si X C a P + beal_jets_coeff_loss L si X C b P`,
  ASM_SMT_TAC[BEAL_JETS_COEFF_LOSS_MUL_EQ; BEAL_JETS_COEFF_CAP_KER;
    BEAL_JETS_COEFF_KER_INTERVAL; BEAL_JETS_COEFF_STAR; BEAL_JETS_COEFF_STAR_LE]);;

let BEAL_JETS_COEFF_LOSS_POW = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a P (n:num).
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_pc_b_probe_stable L si X P
        ==> beal_jets_coeff_loss L si X C (ring_pow r a n) P <=
            &n * beal_jets_coeff_loss L si X C a P`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[ring_pow; BEAL_JETS_COEFF_LOSS_ONE;
    BEAL_JETS_COEFF_LOSS_MUL; RING_POW]);;

let BEAL_JETS_COEFF_LOSS_FINSET_SUP = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C a (d:D->bool) p.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ a IN ring_carrier r /\
        FINITE d /\
        (!j. j IN d ==> beal_pc_b_probe L si (\i. ring_additive_group (X i)) (p j)) /\
        (!j. j IN d ==> beal_pc_b_probe_stable L si X (p j))
        ==> beal_jets_coeff_loss L si X C a
              (beal_pc_b_probe_fsup L si (\i. ring_additive_group (X i)) d p) <=
            sum d (\j. beal_jets_coeff_loss L si X C a (p j))`,
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP; BEAL_JB_COEFFICIENTS_GROUPS;
    BEAL_PC_B_PROBE_STABLE_FINSET_SUP; BEAL_JETS_COEFF_LOSS_EQ_DEFECT;
    BEAL_JETS_COEFF_STAR_FINSET_SUP; BEAL_PC_B_PROBE_DEFECT_FINSET_SUP;
    BEAL_JETS_COEFF_STAR]);;

(* ------------------------------------------------------------------------- *)
(* Full rank.                                                                *)
(* ------------------------------------------------------------------------- *)

(* A nilpotent attaining full rank (morally, with all Jordan blocks of       *)
(* maximal size); the three conditions are BEAL_JETS_COEFF_FULL_STABLE,      *)
(* _NILP, _RANK                                                              *)
let beal_jets_coeff_full = new_definition
 `beal_jets_coeff_full (L:beal_series) (si:beal_sector) (r:R ring)
                       (X:I->(idx)ring) (C:R->I->idx) (x:R) (n:num)
                       (P:beal_probe) <=>
    beal_pc_b_probe_stable L si X P /\
    beal_jets_coeff_star L si X C (ring_pow r x n) P =
    beal_pc_b_probe_bot L si (\i. ring_additive_group (X i)) /\
    beal_pc_b_probe_cap L si (\i. ring_additive_group (X i)) P =
    &n * beal_jets_coeff_loss L si X C x P`;;

let BEAL_JETS_COEFF_FULL_STABLE = prove
 (`!(L:beal_series) si (r:R ring) (X:I->(idx)ring) C x n P.
        beal_jets_coeff_full L si r X C x n P
        ==> beal_pc_b_probe_stable L si X P`,
  SIMP_TAC[beal_jets_coeff_full]);;

let BEAL_JETS_COEFF_FULL_NILP = prove
 (`!(L:beal_series) si (r:R ring) (X:I->(idx)ring) C x n P.
        beal_jets_coeff_full L si r X C x n P
        ==> beal_jets_coeff_star L si X C (ring_pow r x n) P =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))`,
  SIMP_TAC[beal_jets_coeff_full]);;

let BEAL_JETS_COEFF_FULL_RANK = prove
 (`!(L:beal_series) si (r:R ring) (X:I->(idx)ring) C x n P.
        beal_jets_coeff_full L si r X C x n P
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (X i)) P =
            &n * beal_jets_coeff_loss L si X C x P`,
  SIMP_TAC[beal_jets_coeff_full]);;

let BEAL_JETS_COEFF_FULL_LOSS_POW_EQ = prove
 (`!(L:beal_series) si (r:R ring) (X:I->(idx)ring) C x (n:num) P (i:num).
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ x IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_jets_coeff_full L si r X C x n P /\ i <= n
        ==> beal_jets_coeff_loss L si X C (ring_pow r x i) P =
            &i * beal_jets_coeff_loss L si X C x P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_coeff_full; LE_EXISTS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`;
                 `r:R ring`; `C:R->I->idx`; `x:R`; `P:beal_probe`; `i:num`]
        BEAL_JETS_COEFF_LOSS_POW) THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`;
                 `r:R ring`; `C:R->I->idx`; `x:R`; `P:beal_probe`; `j:num`]
        BEAL_JETS_COEFF_LOSS_POW) THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`;
                 `r:R ring`; `C:R->I->idx`; `ring_pow r x i:R`;
                 `ring_pow r x j:R`; `P:beal_probe`]
        BEAL_JETS_COEFF_LOSS_MUL) THEN
  ASM_SMT_TAC[BEAL_JETS_COEFF_LOSS_OF_KILL; RING_POW; RING_POW_ADD]);;

let BEAL_JETS_COEFF_FULL_KER_POW = prove
 (`!(L:beal_series) si (r:R ring) (X:I->(idx)ring) C x (n:num) P (i:num).
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ x IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_jets_coeff_full L si r X C x n P /\ i <= n
        ==> beal_jets_coeff_ker L si X C (ring_pow r x i) P =
            beal_jets_coeff_star L si X C (ring_pow r x (n - i)) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_FULL_STABLE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_FULL_NILP) THEN
  SUBGOAL_THEN
   `beal_pc_b_probe (L:beal_series) si
      (\i:I. ring_additive_group ((X:I->(idx)ring) i))
      (beal_jets_coeff_star L si X (C:R->I->idx) (ring_pow r x (n - i)) P) /\
    beal_pc_b_probe L si (\i. ring_additive_group (X i))
      (beal_jets_coeff_ker L si X C (ring_pow r x i) P)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_COEFF_STAR; MATCH_MP_TAC BEAL_JETS_COEFF_KER] THEN
    EXISTS_TAC `r:R ring` THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC BEAL_PC_B_PROBE_EQ_OF_CAP_LE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group ((X:I->(idx)ring) i)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`;
                   `r:R ring`; `C:R->I->idx`; `ring_pow r x i:R`;
                   `beal_jets_coeff_star (L:beal_series) si (X:I->(idx)ring)
                      (C:R->I->idx) (ring_pow r x (n - i)) P`;
                   `P:beal_probe`] BEAL_JETS_COEFF_LE_KER) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_COEFF_STAR_LE THEN EXISTS_TAC `r:R ring` THEN
      ASM_SIMP_TAC[RING_POW];
      ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_MUL; RING_POW; RING_POW_ADD]];
    ASM_SMT_TAC[BEAL_JETS_COEFF_CAP_KER; RING_POW; BEAL_JETS_COEFF_CAP_STAR;
      BEAL_JETS_COEFF_FULL_LOSS_POW_EQ; BEAL_JETS_COEFF_FULL_RANK]]);;

(* In the lower half the kernel is contained in the image                    *)
let BEAL_JETS_COEFF_FULL_KER_LE_STAR = prove
 (`!(L:beal_series) si (r:R ring) (X:I->(idx)ring) C x (n:num) P (i:num).
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ x IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_jets_coeff_full L si r X C x n P /\ 2 * i <= n
        ==> beal_pc_probe_le
              (beal_jets_coeff_ker L si X C (ring_pow r x i) P)
              (beal_jets_coeff_star L si X C (ring_pow r x i) P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_COEFF_FULL_KER_POW) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 * i <= n ==> i <= n`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_STAR_ANTI THEN EXISTS_TAC `r:R ring` THEN
  ASM_SMT_TAC[RING_POW; BEAL_JETS_COEFF_FULL_STABLE; RING_DIVIDES_POW_LE]);;

let BEAL_JETS_COEFF_FULL_LOSS_MUL_EQ_OF_DVD = prove
 (`!(L:beal_series) si (r:R ring) (X:I->(idx)ring) C x (n:num) P (i:num)
    a b.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ x IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_jets_coeff_full L si r X C x n P /\ 2 * i <= n /\
        ring_divides r (ring_mul r a b) (ring_pow r x i)
        ==> beal_jets_coeff_loss L si X C (ring_mul r a b) P =
            beal_jets_coeff_loss L si X C a P + beal_jets_coeff_loss L si X C b P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_FULL_STABLE) THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_LOSS_MUL_OF_LE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC
   `beal_jets_coeff_ker (L:beal_series) si (X:I->(idx)ring) (C:R->I->idx)
      (ring_pow r x i) P` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_COEFF_KER_DVD THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[RING_POW; RING_DIVIDES_LMUL_REV];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC
   `beal_jets_coeff_star (L:beal_series) si (X:I->(idx)ring) (C:R->I->idx)
      (ring_pow r x i) P` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_COEFF_FULL_KER_LE_STAR];
    MATCH_MP_TAC BEAL_JETS_COEFF_STAR_ANTI THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[RING_POW; RING_DIVIDES_RMUL_REV]]);;

let BEAL_JETS_COEFF_FULL_LOSS_PROD_EQ_OF_DVD = prove
 (`!(L:beal_series) si (r:R ring) (X:I->(idx)ring) C x (n:num) P (i:num)
    (d:D->bool) f.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ x IN ring_carrier r /\
        FINITE d /\ (!j. j IN d ==> f j IN ring_carrier r) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_jets_coeff_full L si r X C x n P /\ 2 * i <= n /\
        ring_divides r (ring_product r d f) (ring_pow r x i)
        ==> beal_jets_coeff_loss L si X C (ring_product r d f) P =
            sum d (\j. beal_jets_coeff_loss L si X C (f j) P)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT
   `p1 /\ p2 /\ p3 /\ p4 /\ p5 /\ p6 /\ p7 /\ p8 /\ p9 /\ p10 ==> q <=>
    p1 /\ p2 /\ p3 /\ p4 /\ p7 /\ p8 /\ p9 ==> p5 ==> p6 ==> p10 ==> q`] THEN
  STRIP_TAC THEN SPEC_TAC(`d:D->bool`,`d:D->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN ASM_SMT_TAC[RING_PRODUCT_CLAUSES;
    SUM_CLAUSES; BEAL_JETS_COEFF_LOSS_ONE; BEAL_JETS_COEFF_FULL_LOSS_MUL_EQ_OF_DVD;
    RING_PRODUCT; RING_DIVIDES_LMUL_REV]);;

(* Formula for the kernel of a factor *)
let BEAL_JETS_COEFF_FULL_KER_FACTOR = prove
 (`!(L:beal_series) si (r:R ring) (X:I->(idx)ring) C x (n:num) P (i:num)
    a b.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ x IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) P /\
        beal_jets_coeff_full L si r X C x n P /\ 2 * i <= n /\
        ring_mul r b a = ring_pow r x i
        ==> beal_jets_coeff_ker L si X C a P =
            beal_jets_coeff_star L si X C (ring_mul r (ring_pow r x (n - i)) b) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_FULL_STABLE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_FULL_NILP) THEN
  SUBGOAL_THEN
   `beal_pc_b_probe (L:beal_series) si
      (\i:I. ring_additive_group ((X:I->(idx)ring) i))
      (beal_jets_coeff_star L si X (C:R->I->idx)
         (ring_mul r (ring_pow r x (n - i)) b) P) /\
    beal_pc_b_probe L si (\i. ring_additive_group (X i))
      (beal_jets_coeff_ker L si X C a P)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_COEFF_STAR; MATCH_MP_TAC BEAL_JETS_COEFF_KER] THEN
    EXISTS_TAC `r:R ring` THEN ASM_SIMP_TAC[RING_POW; RING_MUL];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC BEAL_PC_B_PROBE_EQ_OF_CAP_LE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group ((X:I->(idx)ring) i)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_COEFF_LE_KER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_COEFF_STAR_LE THEN EXISTS_TAC `r:R ring` THEN
      ASM_SIMP_TAC[RING_POW; RING_MUL];
      ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_MUL; RING_POW; RING_MUL; RING_MUL_ASSOC;
        RING_POW_ADD]];
    ASM_SIMP_TAC[BEAL_JETS_COEFF_CAP_KER; BEAL_JETS_COEFF_CAP_STAR] THEN
    MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`;
                   `r:R ring`; `C:R->I->idx`; `ring_pow r x (n - i):R`;
                   `b:R`; `P:beal_probe`] BEAL_JETS_COEFF_LOSS_MUL) THEN
    MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `r:R ring`;
                   `X:I->(idx)ring`; `C:R->I->idx`; `x:R`; `n:num`;
                   `P:beal_probe`; `i:num`; `b:R`; `a:R`]
          BEAL_JETS_COEFF_FULL_LOSS_MUL_EQ_OF_DVD) THEN
    MP_TAC(SPEC_ALL BEAL_JETS_COEFF_FULL_LOSS_POW_EQ) THEN
    MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `r:R ring`;
                   `X:I->(idx)ring`; `C:R->I->idx`; `x:R`; `n:num`;
                   `P:beal_probe`; `n - i:num`]
          BEAL_JETS_COEFF_FULL_LOSS_POW_EQ) THEN
    ASM_SMT_TAC[BEAL_JETS_COEFF_FULL_RANK; RING_POW;
      RING_DIVIDES_REFL]]);;

type_invention_error := false;;
