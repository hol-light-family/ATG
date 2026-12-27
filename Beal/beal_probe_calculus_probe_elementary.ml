(* ========================================================================= *)
(* Probe calculus: the elementary probes: taps, restriction to a subsector,  *)
(* products, finite products, the probe of a valid family of bodies, shifts. *)
(*                                                                           *)
(*   beal_pci_probe_tap_seq u L si X s      the tap at the sites s           *)
(*   beal_pci_probe_tap u L si X a          the tap at the constant site a   *)
(*   beal_pci_probe_res u L si X P sj       the restriction of P to sj       *)
(*   beal_pci_probe_prod u L si X Y P Q     the product of P and Q           *)
(*   beal_pci_probe_pi u L si J Y Q         the product of the Q j, j in J   *)
(*   beal_pci_probe_of_body u L si X b      the probe of the bodies b        *)
(*   beal_pci_probe_shift_seq u L si X P s  the shift of P by the sites s    *)
(*   beal_pci_probe_shift u L si X P a      the shift of P by the constant a *)
(*                                                                           *)
(* The typing of the operations: BEAL_PCI_PROBE_TAP_SEQ, _PROBE_TAP,         *)
(* _PROBE_RES (for every sector sj), _PROBE_PROD, _PROBE_PI, _PROBE_OF_BODY, *)
(* _PROBE_SHIFT_SEQ, _PROBE_SHIFT.                                           *)
(* The theorems:                                                             *)
(*   BEAL_PCI_PROBE_MK_TAP, _PROBE_MK_OF_BODY, _PROBE_MK_RES,                *)
(*   _PROBE_MK_SHIFT                                                         *)
(*         beal_pci_probe_mk of an operation on raw probes is the operation  *)
(*         on the probes                                                     *)
(*   BEAL_PCI_WORLD_HAS_RES, _WORLD_HAS_TAP_SEQ, _WORLD_HAS_TAP,             *)
(*   _WORLD_HAS_SHIFT_SEQ, _WORLD_HAS_MK_PI, _WORLD_HAS_PI                   *)
(*         beal_pci_world_has for elementary probes (equivalences)           *)
(*   BEAL_PCI_WORLD_SHIFT_SEQ_SURJECTIVE                                     *)
(*         every world of the series is the shift by s of one                *)
(* Two lemmas with lower-case names serve the proofs:                        *)
(* beal_pci_probe_elementary_rep (the representative of a probe is a raw     *)
(* probe and beal_pci_probe_mk of it is the probe: BEAL_PCI_PROBE_REP and    *)
(* _PROBE_MK_REP of Beal/beal_probe_calculus_probe_basic.ml in one) and      *)
(* beal_pci_probe_elementary_typed_mono (the monotonicity of                 *)
(* beal_pci_world_typed in the sector), both proved from the definitions.    *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with               *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml. Every operation is                *)
(* beal_pci_probe_mk of an operation on raw representatives. The index type  *)
(* of beal_pci_probe_pi is a finite set J of idx. beal_pci_probe_of_body has *)
(* a case distinction (the probe of the raw probe of b if b is valid, the    *)
(* tap at 0 otherwise).                                                      *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_probe u L si X *)
(*   P for every probe (it contains beal_pc_groups X); beal_pci_raw u L X p  *)
(*   for every raw probe (raw probes are p, q; probes P, Q); beal_pc_groups  *)
(*   X where neither carries it. World values are x:beal_val with            *)
(*   beal_pc_val (carriers) x; a value in a product is a code in ixprod with *)
(*   components ixfst, ixsnd, a tuple a code in ixpi J with components ixapp *)
(*   J.                                                                      *)
(* - The order of sectors is beal_cone_sector_le sj si.                      *)
(* - A probe applied to W and x is false unless W is a world and x is in the *)
(*   carriers; beal_pci_world_typed, beal_pci_world_at_seq and               *)
(*   beal_pci_world_at are not normalized. An                                *)
(*   equivalence whose right side would not be normalized or could hold      *)
(*   vacuously (BEAL_PCI_WORLD_HAS_TAP_SEQ, _WORLD_HAS_TAP,                  *)
(*   _WORLD_HAS_MK_PI, _WORLD_HAS_PI) has the conjuncts                      *)
(*   beal_pci_world u L W and beal_pc_val (carriers) x ON ITS RIGHT SIDE:    *)
(*   elsewhere both sides are false. BEAL_PCI_WORLD_HAS_RES,                 *)
(*   _WORLD_HAS_SHIFT_SEQ need neither (both sides normalized; a shifted     *)
(*   world is a world iff the world is).                                     *)
(* - BEAL_PCI_WORLD_HAS_RES, _PROBE_MK_RES: no hypothesis                    *)
(*   beal_pc_series (u,L) (proved without).                                  *)
(* - BEAL_PCI_WORLD_SHIFT_SEQ_SURJECTIVE: stated on the worlds of the series *)
(*   (the witness is the shift by the negative sequence, which has the same  *)
(*   root).                                                                  *)
(* - BEAL_PCI_PROBE_OF_BODY: b is a body at EVERY index (a hypothesis;       *)
(*   beal_pc_valid constrains b only along the ultrafilter).                 *)
(* - BEAL_PCI_WORLD_HAS_MK_PI, _WORLD_HAS_PI: FINITE J; for J = {} the group *)
(*   is the one-point group on ixpi {} and beal_pci_raw_pi is the zero body  *)
(*   on it.                                                                  *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_basic.ml. The proofs use           *)
(* BEAL_PCI_RAW_TAP, _RAW_PROD, _RAW_PI, _RAW_OF_BODY, _RAW_SHIFT            *)
(* (Beal/beal_probe_calculus_constructors.ml), BEAL_PCI_WORLD_HAS_MK         *)
(* (Beal/beal_probe_calculus_probe_basic.ml), BEAL_PCI_WORLD_SUPPLIES_TAP,   *)
(* _WORLD_SUPPLIES_SHIFT, _WORLD_SUPPLIES_PI                                 *)
(* (Beal/beal_probe_calculus_saturation_supplies.ml),                        *)
(* BEAL_PCI_WORLD_SHIFT_SEQ, _WORLD_SHIFT_SEQ_TYPED, _WORLD_TYPED_IXPI       *)
(* (Beal/beal_probe_calculus_saturation_typing.ml).                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 35 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The elementary probes: the definitions.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_pci_probe_tap_seq = new_definition
 `beal_pci_probe_tap_seq (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                        (X:I->(idx)group) (s:I->real^2) =
    beal_pci_probe_mk u L si X (beal_pci_raw_tap L X s)`;;

let beal_pci_probe_tap = new_definition
 `beal_pci_probe_tap (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                    (X:I->(idx)group) (a:real^2) =
    beal_pci_probe_tap_seq u L si X (\i. a)`;;

(* The restriction of P to the sector sj *)
let beal_pci_probe_res = new_definition
 `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                    (X:I->(idx)group) (P:beal_probe) (sj:beal_sector) =
    beal_pci_probe_mk u L sj X (beal_pci_probe_rep u L si X P)`;;

(* The product of P and Q, on the product groups *)
let beal_pci_probe_prod = new_definition
 `beal_pci_probe_prod (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                     (X:I->(idx)group) (Y:I->(idx)group)
                     (P:beal_probe) (Q:beal_probe) =
    beal_pci_probe_mk u L si (\i. beal_ix_prod_group (X i) (Y i))
      (beal_pci_raw_prod L X Y (beal_pci_probe_rep u L si X P)
                              (beal_pci_probe_rep u L si Y Q))`;;

(* The product of the probes Q j, j in J *)
let beal_pci_probe_pi = new_definition
 `beal_pci_probe_pi (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                   (J:idx->bool) (Y:idx->I->(idx)group)
                   (Q:idx->beal_probe) =
    beal_pci_probe_mk u L si (\i. beal_ix_pi_group J (\j. Y j i))
      (beal_pci_raw_pi L J Y (\j. beal_pci_probe_rep u L si (Y j) (Q j)))`;;

(* The probe of the bodies b (the tap at 0 if b is not valid) *)
let beal_pci_probe_of_body = new_definition
 `beal_pci_probe_of_body (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                        (X:I->(idx)group) (b:I->beal_body) =
    if beal_pc_valid (u,L) X b
    then beal_pci_probe_mk u L si X (beal_pci_raw_of_body L X b)
    else beal_pci_probe_tap u L si X (vec 0)`;;

let beal_pci_probe_shift_seq = new_definition
 `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                          (X:I->(idx)group) (P:beal_probe) (s:I->real^2) =
    beal_pci_probe_mk u L si X
      (beal_pci_raw_shift L X (beal_pci_probe_rep u L si X P) s)`;;

let beal_pci_probe_shift = new_definition
 `beal_pci_probe_shift (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                      (X:I->(idx)group) (P:beal_probe) (a:real^2) =
    beal_pci_probe_shift_seq u L si X P (\i. a)`;;

(* ------------------------------------------------------------------------- *)
(* Two lemmas for the proofs of this file (lower-case names): the            *)
(* representative of a probe (BEAL_PCI_PROBE_MK_REP of                       *)
(* Beal/beal_probe_calculus_probe_basic.ml, with the typing of the           *)
(* representative), and the monotonicity of beal_pci_world_typed in the      *)
(* sector.                                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_pci_probe_elementary_rep = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pci_probe u L si X P
        ==> beal_pci_raw u L X (beal_pci_probe_rep u L si X P) /\
            beal_pci_probe_mk u L si X (beal_pci_probe_rep u L si X P) = P`,
  ASM_SMT_TAC[beal_pci_probe; beal_pci_probe_rep]);;

let beal_pci_probe_elementary_typed_mono = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj (x:I->beal_pc_samples->B).
        beal_pci_world_typed u L W sj x /\ beal_cone_sector_le sj si
        ==> beal_pci_world_typed u L W si x`,
  ASM_SMT_TAC[beal_pci_world_typed; BEAL_PCI_WORLD_CHARTS_MONO;
    beal_pci_ctx_typed; EVENTUALLY_MONO; BEAL_CONE_ENV_TYPED_MONO]);;

(* ------------------------------------------------------------------------- *)
(* The typing of the operations (each is beal_pci_probe_mk of a raw probe    *)
(* whose typing is a theorem of Beal/beal_probe_calculus_constructors.ml).   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_PROBE_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X s.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_probe u L si X (beal_pci_probe_tap_seq u L si X s)`,
  ASM_SMT_TAC[beal_pci_probe_tap_seq; beal_pci_probe; BEAL_PCI_RAW_TAP]);;

let BEAL_PCI_PROBE_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X a.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_probe u L si X (beal_pci_probe_tap u L si X a)`,
  REWRITE_TAC[beal_pci_probe_tap; BEAL_PCI_PROBE_TAP_SEQ]);;

(* For every sector sj *)
let BEAL_PCI_PROBE_RES = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P.
        beal_pci_probe u L si X P
        ==> beal_pci_probe u L sj X (beal_pci_probe_res u L si X P sj)`,
  ASM_SMT_TAC[beal_pci_probe; beal_pci_probe_res;
    beal_pci_probe_elementary_rep]);;

let BEAL_PCI_PROBE_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) si X Y P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si Y Q
        ==> beal_pci_probe u L si (\i. beal_ix_prod_group (X i) (Y i))
                           (beal_pci_probe_prod u L si X Y P Q)`,
  ASM_SMT_TAC[beal_pci_probe_prod; beal_pci_probe; BEAL_PCI_RAW_PROD;
    beal_pci_probe_elementary_rep]);;

let BEAL_PCI_PROBE_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) si J (Y:idx->I->(idx)group) Q.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_probe u L si (Y j) (Q j))
        ==> beal_pci_probe u L si (\i. beal_ix_pi_group J (\j. Y j i))
                           (beal_pci_probe_pi u L si J Y Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_pi] THEN
  ASM_SMT_TAC[beal_pci_probe; BEAL_PCI_RAW_PI; beal_pci_probe_elementary_rep]);;

(* For every family of bodies: the probe of b if b is valid, the tap at 0    *)
(* otherwise                                                                 *)
let BEAL_PCI_PROBE_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) si X b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i))
        ==> beal_pci_probe u L si X (beal_pci_probe_of_body u L si X b)`,
  ASM_SMT_TAC[beal_pci_probe_of_body; BEAL_PCI_PROBE_TAP; beal_pci_probe;
    BEAL_PCI_RAW_OF_BODY]);;

let BEAL_PCI_PROBE_SHIFT_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P s.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> beal_pci_probe u L si X (beal_pci_probe_shift_seq u L si X P s)`,
  ASM_SMT_TAC[beal_pci_probe_shift_seq; beal_pci_probe; BEAL_PCI_RAW_SHIFT;
    beal_pci_probe_elementary_rep]);;

let BEAL_PCI_PROBE_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P a.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> beal_pci_probe u L si X (beal_pci_probe_shift u L si X P a)`,
  REWRITE_TAC[beal_pci_probe_shift; BEAL_PCI_PROBE_SHIFT_SEQ]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

(* By the definition of beal_pci_probe_tap_seq *)
let BEAL_PCI_PROBE_MK_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X s.
        beal_pci_probe_mk u L si X (beal_pci_raw_tap L X s) =
        beal_pci_probe_tap_seq u L si X s`,
  REWRITE_TAC[beal_pci_probe_tap_seq]);;

let BEAL_PCI_PROBE_MK_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) si X b.
        beal_pc_valid (u,L) X b
        ==> beal_pci_probe_mk u L si X (beal_pci_raw_of_body L X b) =
            beal_pci_probe_of_body u L si X b`,
  SIMP_TAC[beal_pci_probe_of_body]);;

(* Both sides are false unless W is a world and x is in the carriers *)
let BEAL_PCI_WORLD_HAS_RES = prove
 (`!(u:(I)net) (L:I->beal_pm) W si sj X P x.
        beal_pci_probe u L si X P /\ beal_cone_sector_le sj si
        ==> (beal_pci_world_has W (beal_pci_probe_res u L si X P sj) x <=>
             beal_pci_world_typed u L W sj x /\ beal_pci_world_has W P x)`,
  ASM_SMT_TAC[beal_pci_probe_elementary_rep; beal_pci_world_has;
    beal_pci_probe_res; beal_pci_probe_mk;
      beal_pci_probe_elementary_typed_mono]);;

let BEAL_PCI_PROBE_MK_RES = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X p.
        beal_pci_raw u L X p /\ beal_cone_sector_le sj si
        ==> beal_pci_probe_mk u L sj X p =
            beal_pci_probe_res u L si X (beal_pci_probe_mk u L si X p) sj`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_RES; beal_pci_probe; beal_pci_world_has;
    beal_pci_probe_mk; beal_pci_probe_elementary_typed_mono]);;

(* Every world of the series is the shift by s of one *)
let BEAL_PCI_WORLD_SHIFT_SEQ_SURJECTIVE = prove
 (`!(u:(I)net) (L:I->beal_pm) s W.
        beal_pci_world u L W
        ==> ?W'. beal_pci_world u L W' /\ beal_pci_world_shift_seq W' s = W`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `beal_pci_world_shift_seq (W:beal_pc_world) (\i. --(s i))` THEN
  REWRITE_TAC[BEAL_PCI_WORLD_EQ; beal_pci_world_shift_seq; BEAL_PCI_WORLD_MK;
              beal_pci_world] THEN
  ASM_REWRITE_TAC[GSYM beal_pci_world] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC);;

(* The world and the typing of x are conjuncts of the right side (the other  *)
(* two conjuncts are not normalized)                                         *)
let BEAL_PCI_WORLD_HAS_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X s x.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> (beal_pci_world_has W (beal_pci_probe_tap_seq u L si X s) x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. group_carrier (X i)) x /\
             beal_pci_world_typed u L W si x /\
             beal_pci_world_at_seq u L W s x)`,
  ASM_SMT_TAC[beal_pci_probe_tap_seq; BEAL_PCI_WORLD_HAS_MK;
    BEAL_PCI_WORLD_SUPPLIES_TAP]);;

let BEAL_PCI_WORLD_HAS_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X a x.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> (beal_pci_world_has W (beal_pci_probe_tap u L si X a) x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. group_carrier (X i)) x /\
             beal_pci_world_typed u L W si x /\
             beal_pci_world_at u L W a x)`,
  REWRITE_TAC[beal_pci_probe_tap; beal_pci_world_at;
              BEAL_PCI_WORLD_HAS_TAP_SEQ]);;

(* Both sides are false unless W is a world and x is in the carriers: the    *)
(* shifted world is a world iff W is                                         *)
let BEAL_PCI_WORLD_HAS_SHIFT_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) W si X P s x.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> (beal_pci_world_has (beal_pci_world_shift_seq W s)
               (beal_pci_probe_shift_seq u L si X P s) x <=>
             beal_pci_world_has W P x)`,
  ASM_SMT_TAC[beal_pci_probe_elementary_rep; beal_pci_probe_shift_seq;
    BEAL_PCI_WORLD_HAS_MK; BEAL_PCI_WORLD_SHIFT_SEQ;
    BEAL_PCI_WORLD_SHIFT_SEQ_TYPED; BEAL_PCI_WORLD_SUPPLIES_SHIFT]);;

(* The index type is a finite set J of idx; the world and the typing of x    *)
(* are conjuncts (without them the right side is true for J = {})            *)
let BEAL_PCI_WORLD_HAS_MK_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) W si J (Y:idx->I->(idx)group) p x.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_raw u L (Y j) (p j))
        ==> (beal_pci_world_has W
               (beal_pci_probe_mk u L si (\i. beal_ix_pi_group J (\j. Y j i))
                  (beal_pci_raw_pi L J Y p)) x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. ixpi J (\j. group_carrier (Y j i))) x /\
             !j. j IN J
                 ==> beal_pci_world_has W
                       (beal_pci_probe_mk u L si (Y j) (p j))
                       (\i w. ixapp J (x i w) j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_HAS_MK; BEAL_IX_PI_GROUP] THEN
  ASM_CASES_TAC `beal_pci_world (u:(I)net) (L:I->beal_pm) W` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `beal_pc_val (\i. ixpi J (\j. group_carrier ((Y:idx->I->(idx)group) j i)))
                (x:beal_val)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `J:idx->bool`;
    `Y:idx->I->(idx)group`; `p:idx->beal_pci_raw`; `x:beal_val`]
   BEAL_PCI_WORLD_SUPPLIES_PI) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`; `si:beal_sector`;
    `J:idx->bool`; `\(j:idx) (i:I). group_carrier ((Y:idx->I->(idx)group) j i)`;
    `x:beal_val`] BEAL_PCI_WORLD_TYPED_IXPI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[beal_pc_val; TR_BASIC_IXAPP_IN_IXPI]);;

(* The world and the typing of x are conjuncts (without them the right side  *)
(* is true for J = {})                                                       *)
let BEAL_PCI_WORLD_HAS_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) W si J (Y:idx->I->(idx)group) Q x.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_probe u L si (Y j) (Q j))
        ==> (beal_pci_world_has W (beal_pci_probe_pi u L si J Y Q) x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. ixpi J (\j. group_carrier (Y j i))) x /\
             !j. j IN J
                 ==> beal_pci_world_has W (Q j) (\i w. ixapp J (x i w) j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_pi] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_MK_PI; beal_pci_probe_elementary_rep]);;

let BEAL_PCI_PROBE_MK_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X p s.
        beal_pc_series (u,L) /\ beal_pci_raw u L X p
        ==> beal_pci_probe_mk u L si X (beal_pci_raw_shift L X p s) =
            beal_pci_probe_shift_seq u L si X (beal_pci_probe_mk u L si X p) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN
  ASM_CASES_TAC `beal_pci_world (u:(I)net) (L:I->beal_pm) W` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[beal_pci_probe_shift_seq; beal_pci_probe_mk]] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SHIFT_SEQ_SURJECTIVE; BEAL_PCI_WORLD_HAS_SHIFT_SEQ;
    beal_pci_probe; beal_pci_world_has; BEAL_PCI_WORLD_HAS_MK;
    BEAL_PCI_WORLD_SHIFT_SEQ_TYPED;
    BEAL_PCI_WORLD_SUPPLIES_SHIFT]);;

type_invention_error := false;;
