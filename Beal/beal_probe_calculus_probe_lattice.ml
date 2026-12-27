(* ========================================================================= *)
(* Probe calculus: the lattice of probes: patch, sup (ask along the          *)
(* identity), inf (patch); modularity.                                       *)
(*                                                                           *)
(*   beal_pci_probe_patch u L si sj X P Q  the patch of P on si and Q on sj: *)
(*                                         beal_pci_probe_tr along the       *)
(*                                         identity                          *)
(*   beal_pci_probe_sup u L si X P Q       the sup: beal_pci_probe_ask along *)
(*                                         the identity                      *)
(*   beal_pci_probe_inf u L si X P Q       the inf: the patch at si = sj     *)
(*   beal_pci_probe_fsup d P               the finite sup of the P j, j in d *)
(*                                                                           *)
(* The theorems:                                                             *)
(* - typing: BEAL_PCI_PROBE_PATCH, _PROBE_SUP, _PROBE_INF, _PROBE_FSUP (from *)
(*   the typing of ask and tr, BEAL_PCI_PROBE_ASK and BEAL_PCI_PROBE_TR);    *)
(* - the predicates of the operations: BEAL_PCI_WORLD_HAS_ASK_ID,            *)
(*   _WORLD_HAS_PATCH, _WORLD_HAS_SUP, _WORLD_HAS_INF;                       *)
(* - THE BRIDGES to the operations on predicates, which are the public sup   *)
(*   and inf: BEAL_PCI_PROBE_SUP_PRED, _PROBE_INF_PRED (from                 *)
(*   BEAL_PCI_WORLD_HAS_ASK_ID and _WORLD_HAS_PATCH at si = sj);             *)
(* - the laws of a lattice: BEAL_PCI_PROBE_LE_SUP_LEFT, _PROBE_LE_SUP_RIGHT, *)
(*   _PROBE_SUP_LE, BEAL_PCI_PROBE_INF_LE_LEFT, _PROBE_INF_LE_RIGHT,         *)
(*   _PROBE_LE_INF (the three of the inf from BEAL_PCI_WORLD_HAS_ZERO,       *)
(*   _WORLD_HAS_ADD and BEAL_PCI_PROBE_NORMAL of                             *)
(*   Beal/beal_probe_calculus_probe_basic.ml); reflexivity, transitivity and *)
(*   antisymmetry of beal_pci_probe_le are BEAL_PCI_PROBE_LE_REFL,           *)
(*   _PROBE_LE_TRANS, _PROBE_LE_ANTISYM of that file;                        *)
(* - the laws of the sup that proofs rewrite with: BEAL_PCI_PROBE_SUP_SYM,   *)
(*   _PROBE_SUP_ASSOC, _PROBE_SUP_IDEM;                                      *)
(* - BEAL_PCI_PROBE_MODULAR: an equation between the internal sup and inf;   *)
(* - the finite sup: BEAL_PCI_PROBE_FSUP_SING, with the lemma                *)
(*   beal_pci_probe_fsup_insert.                                             *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with               *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml. beal_pci_probe_sup and            *)
(* beal_pci_probe_inf (ask and patch along the identity) are the INTERNAL    *)
(* sup and inf. The public ones (beal_pc_probe_sup, beal_pc_probe_inf of     *)
(* Beal/beal_probe_calculus_definitions.ml) are operations on predicates;    *)
(* BEAL_PCI_WORLD_HAS_SUP and _WORLD_HAS_INF say that they agree on probes.  *)
(* The finite sup is defined by its predicate.                               *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_probe u L si X *)
(*   P for every probe. The identity maps are \i x. x. The order of sectors  *)
(*   is beal_cone_sector_le si sj.                                           *)
(* - BEAL_PCI_WORLD_HAS_PATCH, _WORLD_HAS_INF: the typing                    *)
(*   beal_pc_val (carriers) x is a conjunct of the right side (the rest of   *)
(*   the right side types only x - y). So BEAL_PCI_WORLD_HAS_SUP and         *)
(*   _WORLD_HAS_INF hold for every W and x.                                  *)
(* - The typing BEAL_PCI_PROBE_FSUP needs FINITE d, d nonempty and probes:   *)
(*   at d = {} the predicate is true everywhere and is not a probe.          *)
(* - THE MODEL HAS NO CONSTANT FOR THE FINITE INF (the public                *)
(*   beal_pc_probe_finf X d P is defined by its predicate in                 *)
(*   Beal/beal_probe_calculus_definitions.ml).                               *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_linear.ml. The proofs use          *)
(* BEAL_PCI_PROBE_NORMAL, BEAL_PCI_WORLD_HAS_ZERO, _WORLD_HAS_ADD,           *)
(* _WORLD_HAS_SUB (Beal/beal_probe_calculus_probe_basic.ml)                  *)
(* and BEAL_PCI_PROBE_ASK, BEAL_PCI_PROBE_TR, BEAL_PCI_WORLD_HAS_ASK,        *)
(* _WORLD_HAS_TR (Beal/beal_probe_calculus_probe_linear.ml).                 *)
(* Lemmas: BEAL_PCI_LATTICE_SUM_INSERT (group_sum over j INSERT d),          *)
(* BEAL_PCI_LATTICE_SUM_DELTA (the sum of a family with one nonzero          *)
(* member). The lower-case beal_pci_probe_lattice_group_lemma (two           *)
(* identities in an abelian group) serves BEAL_PCI_PROBE_MODULAR.            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_linear.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The lattice of probes: the definitions.                                   *)
(* ------------------------------------------------------------------------- *)

(* The patch of P on si and Q on sj, a probe on sj *)
let beal_pci_probe_patch = new_definition
 `beal_pci_probe_patch (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                      (sj:beal_sector) (X:I->(idx)group)
                      (P:beal_probe) (Q:beal_probe) =
    beal_pci_probe_tr u L si sj X X P Q (\i x. x)`;;

(* The sup and the inf of probes on si *)
let beal_pci_probe_sup = new_definition
 `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                    (X:I->(idx)group) (P:beal_probe) (Q:beal_probe) =
    beal_pci_probe_ask u L si si X X P Q (\i x. x)`;;

let beal_pci_probe_inf = new_definition
 `beal_pci_probe_inf (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                    (X:I->(idx)group) (P:beal_probe) (Q:beal_probe) =
    beal_pci_probe_patch u L si si X P Q`;;

(* The finite sup of the P j, j in d (d nonempty), through its predicate; as *)
(* for the finite sups of readings                                           *)
let beal_pci_probe_fsup = new_definition
 `beal_pci_probe_fsup (d:B->bool) (P:B->beal_probe) =
    \(W:beal_pc_world) (x:beal_val). !j. j IN d ==> P j W x`;;

(* ------------------------------------------------------------------------- *)
(* Typing: patch, sup and inf of probes are probes (from the typing of ask   *)
(* and tr).                                                                  *)
(* ------------------------------------------------------------------------- *)

(* P on si, Q on sj: the patch is a probe on sj *)
let BEAL_PCI_PROBE_PATCH = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L sj X Q
        ==> beal_pci_probe u L sj X (beal_pci_probe_patch u L si sj X P Q)`,
  ASM_SMT_TAC[beal_pci_probe_patch; BEAL_PCI_PROBE_TR; GROUP_HOMOMORPHISM_ID]);;

let BEAL_PCI_PROBE_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe u L si X (beal_pci_probe_sup u L si X P Q)`,
  ASM_SMT_TAC[beal_pci_probe_sup; BEAL_PCI_PROBE_ASK; GROUP_HOMOMORPHISM_ID]);;

let BEAL_PCI_PROBE_INF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe u L si X (beal_pci_probe_inf u L si X P Q)`,
  ASM_SMT_TAC[beal_pci_probe_inf; BEAL_PCI_PROBE_PATCH]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The predicate of ask along the identity (si below sj) *)
let BEAL_PCI_WORLD_HAS_ASK_ID = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj X P Q x.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L sj X Q /\
        beal_cone_sector_le si sj
        ==> (beal_pci_world_has W
               (beal_pci_probe_ask u L si sj X X P Q (\i x. x)) x <=>
             beal_pci_world_has W P x /\ beal_pci_world_has W Q x)`,
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_ASK; GROUP_HOMOMORPHISM_ID;
    beal_pci_world_send; ETA_AX]);;

(* The predicate of the patch (the typing of x is a conjunct of the right    *)
(* side, which otherwise types only x - y)                                   *)
let BEAL_PCI_WORLD_HAS_PATCH = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj X P Q x.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L sj X Q /\
        beal_cone_sector_le si sj
        ==> (beal_pci_world_has W (beal_pci_probe_patch u L si sj X P Q) x <=>
             beal_pc_val (\i. group_carrier (X i)) x /\
             ?y. beal_pci_world_has W P y /\
                 beal_pci_world_has W Q (beal_pc_val_sub X x y))`,
  ASM_SIMP_TAC[beal_pci_probe_patch; BEAL_PCI_WORLD_HAS_TR;
    GROUP_HOMOMORPHISM_ID; beal_pci_world_send; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The probes on si are a lattice: the laws, and the two bridges to the      *)
(* operations on predicates (the public sup and inf of                       *)
(* Beal/beal_probe_calculus_definitions.ml are the right sides). The laws of *)
(* the inf use BEAL_PCI_WORLD_HAS_ZERO and BEAL_PCI_WORLD_HAS_ADD.           *)
(* ------------------------------------------------------------------------- *)

(* The sup of probes is the conjunction of the predicates *)
let BEAL_PCI_PROBE_SUP_PRED = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe_sup u L si X P Q = (\W x. P W x /\ Q W x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; beal_pci_probe_sup] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_ASK_ID; BEAL_CONE_SECTOR_LE_REFL;
    beal_pci_world_has]);;

(* The inf of probes is the predicate "x is in the carriers and is the sum   *)
(* of a value of P and a value of Q"                                         *)
let BEAL_PCI_PROBE_INF_PRED = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe_inf u L si X P Q =
            (\W x. beal_pc_val (\i. group_carrier (X i)) x /\
                   ?y. P W y /\ Q W (beal_pc_val_sub X x y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; beal_pci_probe_inf] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_PATCH; BEAL_CONE_SECTOR_LE_REFL;
    beal_pci_world_has]);;

(* The laws of the sup *)
let BEAL_PCI_PROBE_LE_SUP_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe_le P (beal_pci_probe_sup u L si X P Q)`,
  SIMP_TAC[BEAL_PCI_PROBE_SUP_PRED; beal_pci_probe_le]);;

let BEAL_PCI_PROBE_LE_SUP_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe_le Q (beal_pci_probe_sup u L si X P Q)`,
  SIMP_TAC[BEAL_PCI_PROBE_SUP_PRED; beal_pci_probe_le]);;

let BEAL_PCI_PROBE_SUP_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q R.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe_le P R /\ beal_pci_probe_le Q R
        ==> beal_pci_probe_le (beal_pci_probe_sup u L si X P Q) R`,
  SIMP_TAC[BEAL_PCI_PROBE_SUP_PRED; beal_pci_probe_le]);;

(* The laws of the inf *)
let BEAL_PCI_PROBE_INF_LE_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe_le (beal_pci_probe_inf u L si X P Q) P`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_INF_PRED; beal_pci_probe_le] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `x:beal_val` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `beal_pc_val_sub X (x:beal_val) x = beal_pc_val_zero X`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_pc_val_sub; beal_pc_val_zero; FUN_EQ_THM; beal_pc_val;
     GROUP_MUL_RINV];
    ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_ZERO; beal_pci_world_has]]);;

let BEAL_PCI_PROBE_INF_LE_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe_le (beal_pci_probe_inf u L si X P Q) Q`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_INF_PRED; beal_pci_probe_le] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `Q:beal_probe`; `W:beal_pc_world`; `x:beal_val`]
   BEAL_PCI_PROBE_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `beal_pc_val_zero (X:I->(idx)group):beal_val` THEN
  SUBGOAL_THEN
   `beal_pc_val_sub X (x:beal_val) (beal_pc_val_zero X) = x`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_pc_val_sub; beal_pc_val_zero; FUN_EQ_THM; beal_pc_val;
     GROUP_INV_ID; GROUP_MUL_RID];
    ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_ZERO; beal_pci_world_has]]);;

let BEAL_PCI_PROBE_LE_INF = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q R.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe u L si X R /\
        beal_pci_probe_le R P /\ beal_pci_probe_le R Q
        ==> beal_pci_probe_le R (beal_pci_probe_inf u L si X P Q)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_PCI_PROBE_INF_PRED] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_probe_le]) THEN
  REWRITE_TAC[beal_pci_probe_le] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:beal_val` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `P:beal_probe`; `W:beal_pc_world`; `y:beal_val`]
   BEAL_PCI_PROBE_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(R:beal_probe) W (y:beal_val) /\ R W (beal_pc_val_sub X x y)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
    `X:I->(idx)group`; `R:beal_probe`; `beal_pc_val_sub X (x:beal_val) y`;
    `y:beal_val`] BEAL_PCI_WORLD_HAS_ADD) THEN
  ASM_REWRITE_TAC[beal_pci_world_has] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[beal_pc_val_add; beal_pc_val_sub; FUN_EQ_THM; beal_pc_val;
    GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID]);;

(* The laws of the sup that proofs rewrite with: it is commutative,          *)
(* associative and idempotent                                                *)
let BEAL_PCI_PROBE_SUP_SYM = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_pci_probe_sup u L si X P Q = beal_pci_probe_sup u L si X Q P`,
  SIMP_TAC[BEAL_PCI_PROBE_SUP_PRED; CONJ_ACI]);;

let BEAL_PCI_PROBE_SUP_ASSOC = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q R.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_pci_probe u L si X Q /\ beal_pci_probe u L si X R
        ==> beal_pci_probe_sup u L si X (beal_pci_probe_sup u L si X P Q) R =
            beal_pci_probe_sup u L si X P (beal_pci_probe_sup u L si X Q R)`,
  SIMP_TAC[BEAL_PCI_PROBE_SUP_PRED; BEAL_PCI_PROBE_SUP; CONJ_ACI]);;

let BEAL_PCI_PROBE_SUP_IDEM = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> beal_pci_probe_sup u L si X P P = P`,
  SIMP_TAC[BEAL_PCI_PROBE_SUP_PRED; FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* The theorems, continued.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_WORLD_HAS_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P Q x.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> (beal_pci_world_has W (beal_pci_probe_sup u L si X P Q) x <=>
             beal_pci_world_has W P x /\ beal_pci_world_has W Q x)`,
  SIMP_TAC[BEAL_PCI_PROBE_SUP_PRED; beal_pci_world_has]);;

(* The typing of x is a conjunct of the right side *)
let BEAL_PCI_WORLD_HAS_INF = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P Q x.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> (beal_pci_world_has W (beal_pci_probe_inf u L si X P Q) x <=>
             beal_pc_val (\i. group_carrier (X i)) x /\
             ?y. beal_pci_world_has W P y /\
                 beal_pci_world_has W Q (beal_pc_val_sub X x y))`,
  SIMP_TAC[BEAL_PCI_PROBE_INF_PRED; beal_pci_world_has]);;

(* group_sum over j INSERT d, j not in d                                     *)
let BEAL_PCI_LATTICE_SUM_INSERT = prove
 (`!(G:(idx)group) (d:K->bool) j f.
        abelian_group G /\ FINITE d /\ ~(j IN d) /\ f j IN group_carrier G
        ==> group_sum G (j INSERT d) f =
            group_mul G (f j) (group_sum G d f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(idx)group`; `j:K`; `d:K->bool`; `f:K->idx`]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[FINITE_SUBSET]);;

(* The sum of a family with one nonzero member                               *)
let BEAL_PCI_LATTICE_SUM_DELTA = prove
 (`!(G:(idx)group) (d:K->bool) j a.
        abelian_group G /\ FINITE d /\ j IN d /\ a IN group_carrier G
        ==> group_sum G d (\k. if k = j then a else group_id G) = a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `d = (j:K) INSERT (d DELETE j)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_LATTICE_SUM_INSERT; FINITE_DELETE; GROUP_SUM_EQ_ID;
    GROUP_MUL_RID]);;

(* Two identities in an abelian group (lemma for the next statement) *)
let beal_pci_probe_lattice_group_lemma = prove
 (`!(G:A group) x y.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G x (group_inv G (group_mul G x (group_inv G y))) = y /\
            group_mul G (group_mul G x (group_inv G y)) y = x`,
  ASM_SMT_TAC[GROUP_INV; abelian_group;
    GROUP_MUL_ASSOC; GROUP_MUL; GROUP_MUL_RID; GROUP_MUL_LINV]);;

(* Modularity (from the two bridges, BEAL_PCI_WORLD_HAS_SUB and              *)
(* BEAL_PCI_WORLD_HAS_ADD)                                                   *)
let BEAL_PCI_PROBE_MODULAR = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q R.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe u L si X R /\ beal_pci_probe_le P R
        ==> beal_pci_probe_sup u L si X P (beal_pci_probe_inf u L si X Q R) =
            beal_pci_probe_inf u L si X (beal_pci_probe_sup u L si X P Q) R`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X
      (beal_pci_probe_inf u L si X Q R) /\
    beal_pci_probe u L si X (beal_pci_probe_sup u L si X P Q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_PROBE_INF; BEAL_PCI_PROBE_SUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:I. abelian_group ((X:I->(idx)group) i)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_probe; beal_pci_raw; beal_pc_groups];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `P:beal_probe`; `beal_pci_probe_inf (u:(I)net) (L:I->beal_pm) si X Q R`]
   BEAL_PCI_PROBE_SUP_PRED) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X P Q`; `R:beal_probe`]
   BEAL_PCI_PROBE_INF_PRED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SUP_PRED; BEAL_PCI_PROBE_INF_PRED; FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_probe_le]) THEN
  ASM_CASES_TAC
   `beal_pc_val (\i. group_carrier ((X:I->(idx)group) i)) (x:beal_val)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:beal_val` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `y:beal_val` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
      `Q:beal_probe`; `W:beal_pc_world`; `y:beal_val`]
     BEAL_PCI_PROBE_NORMAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
      `X:I->(idx)group`; `P:beal_probe`; `x:beal_val`;
      `beal_pc_val_sub X (x:beal_val) y`] BEAL_PCI_WORLD_HAS_SUB) THEN
    ASM_SIMP_TAC[beal_pci_world_has] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[beal_pc_val_sub; FUN_EQ_THM; beal_pc_val;
      beal_pci_probe_lattice_group_lemma];
    DISCH_THEN(X_CHOOSE_THEN `y:beal_val` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `y:beal_val` THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
      `Q:beal_probe`; `W:beal_pc_world`; `y:beal_val`]
     BEAL_PCI_PROBE_NORMAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
      `X:I->(idx)group`; `P:beal_probe`; `beal_pc_val_sub X (x:beal_val) y`;
      `y:beal_val`] BEAL_PCI_WORLD_HAS_ADD) THEN
    ASM_SIMP_TAC[beal_pci_world_has] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[beal_pc_val_add; beal_pc_val_sub; FUN_EQ_THM; beal_pc_val;
      beal_pci_probe_lattice_group_lemma]]);;

(* ------------------------------------------------------------------------- *)
(* The finite sup (d nonempty). The constant is defined by its predicate.    *)
(* ------------------------------------------------------------------------- *)

(* The finite sup over a singleton *)
let BEAL_PCI_PROBE_FSUP_SING = prove
 (`!(P:K->beal_probe) j. beal_pci_probe_fsup {j} P = P j`,
  REWRITE_TAC[beal_pci_probe_fsup; IN_SING; FORALL_UNWIND_THM2; ETA_AX]);;

(* The finite sup over j INSERT d, when the smaller sup is known to be a     *)
(* probe (lemma for the next statement)                                      *)
let beal_pci_probe_fsup_insert = prove
 (`!(u:(I)net) (L:I->beal_pm) si X (d:K->bool) P j.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X (P j) /\
        beal_pci_probe u L si X (beal_pci_probe_fsup d P)
        ==> beal_pci_probe_fsup (j INSERT d) P =
            beal_pci_probe_sup u L si X (P j) (beal_pci_probe_fsup d P)`,
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SUP_PRED; beal_pci_probe_fsup; FORALL_IN_INSERT]);;

(* The finite sup is a probe (d finite and nonempty) *)
let BEAL_PCI_PROBE_FSUP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X (d:K->bool) P.
        beal_pc_series (u,L) /\ FINITE d /\ ~(d = {}) /\
        (!j. j IN d ==> beal_pci_probe u L si X (P j))
        ==> beal_pci_probe u L si X (beal_pci_probe_fsup d P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`d:K->bool`,`d:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[BEAL_PCI_PROBE_FSUP_SING;
    beal_pci_probe_fsup_insert; BEAL_PCI_PROBE_SUP]);;

type_invention_error := false;;
