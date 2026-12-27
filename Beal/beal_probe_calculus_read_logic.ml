(* ========================================================================= *)
(* Probe requests and readings: the normalized predicate of a request        *)
(* (beal_pci_read_mk), the readings, representatives, the order, sup and     *)
(* bot; what a world sees (beal_pci_world_sees).                             *)
(*                                                                           *)
(*   p:beal_pci_request = (Y,P,f)      a probe request (type abbreviation;   *)
(*                                     beal_pci_request_j on J)              *)
(*   beal_pci_request_grp p            its component Y                       *)
(*   beal_pci_request_raw p            its component P                       *)
(*   beal_pci_request_fun p            its component f                       *)
(*   beal_pci_request u L X p          the typing of a request               *)
(*   beal_pci_request_join L p q       the join of two requests              *)
(*   beal_pci_request_empty L          the empty request                     *)
(*   beal_pci_read_mk u L A p          the normalized predicate of a request *)
(*                                     (its semantics has no constant of its *)
(*                                     own: it is the body of this one)      *)
(*   beal_pci_read u L A R             R is a reading on A                   *)
(*   beal_pci_world_sees W R x         the world W sees R at x               *)
(*   beal_pci_read_rep u L A R         a representative of R                 *)
(*   beal_pci_read_le R S              the order                             *)
(*   beal_pci_read_sup u L A R S       the sup                               *)
(*   beal_pci_read_bot u L A           the bot                               *)
(*   beal_pci_read_fsup u L A d R      the finite sup                        *)
(*                                                                           *)
(* The main theorems (in brackets what a proof rests on):                    *)
(*   BEAL_PCI_READ_MK_REP, _WORLD_SEES_MK, _READ_EXT,                        *)
(*   _WORLD_SEES_JOIN (BEAL_PCI_WORLD_SUPPLIES_PROD),                        *)
(*   _WORLD_SEES_JOIN_REP (from _WORLD_SEES_JOIN),                           *)
(*   _WORLD_SEES_EMPTY (BEAL_PCI_WORLD_SUPPLIES_CONST),                      *)
(*   _WORLD_SEES_BOT (from _WORLD_SEES_EMPTY),                               *)
(*   _WORLD_SEES_SUP (from _WORLD_SEES_JOIN_REP),                            *)
(*   _WORLD_SEES_FINSET_SUP (from _READ_BOT_PRED),                           *)
(*   _READ_MK_JOIN (from _WORLD_SEES_JOIN).                                  *)
(*                                                                           *)
(* The other statements:                                                     *)
(* - typing: BEAL_PCI_READ_ENVS, _READ_MK, _READ_REP, _READ_NORMAL,          *)
(*   BEAL_PCI_REQUEST_JOIN, _REQUEST_EMPTY (from BEAL_PCI_RAW_PROD,          *)
(*   BEAL_PCI_RAW_TAP of Beal/beal_probe_calculus_constructors.ml),          *)
(*   BEAL_PCI_READ_SUP, _READ_BOT, _READ_FSUP;                               *)
(* - the unfolding clauses of the constructed requests:                      *)
(*   BEAL_PCI_REQUEST_JOIN_CLAUSES, _REQUEST_EMPTY_CLAUSES;                  *)
(* - the laws of the order and of sup: BEAL_PCI_READ_LE_REFL,                *)
(*   _LE_ANTISYM, _LE_SUP_LEFT, _LE_SUP_RIGHT;                               *)
(* - the bridges to the operations on predicates, which are the public sup   *)
(*   and bot: BEAL_PCI_READ_SUP_PRED, _READ_BOT_PRED (from                   *)
(*   BEAL_PCI_WORLD_SEES_JOIN_REP and BEAL_PCI_WORLD_SEES_EMPTY);            *)
(* - the laws of the sup that the proofs of the files on readings rewrite    *)
(*   with: BEAL_PCI_READ_SUP_SYM, _SUP_ASSOC, _SUP_IDEM, _SUP_BOT;           *)
(* - the finite sup: BEAL_PCI_READ_FSUP_CLAUSES (the empty set and an        *)
(*   insertion), with the lemma beal_pci_read_fsup_insert.                   *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with               *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - A reading on A is a predicate on (world, value) that is the predicate   *)
(*   of some probe request, so equality of readings is equality of           *)
(*   predicates. As for probes the predicate is normalized (false unless W   *)
(*   is a world of the series and x takes its values in the carriers of A),  *)
(*   and beal_pci_read u L A R says that R is such a predicate; it contains  *)
(*   that the carriers of A are finite and nonempty.                         *)
(* - A probe request is the triple (Y,P,f): a family of groups, a raw probe  *)
(*   on it and a map from the letters.                                       *)
(* - beal_pci_read_sup and beal_pci_read_bot are the internal sup and bot    *)
(*   (the predicates of the join of the representatives and of the empty     *)
(*   request); the public ones are operations on predicates. The finite sup  *)
(*   is defined by its predicate (BEAL_PCI_WORLD_SEES_FINSET_SUP).           *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_read u L A R   *)
(*   for every reading; beal_pc_envs A where no reading carries it;          *)
(*   beal_pci_request u L (carriers of A) p for every request; world values  *)
(*   are x:beal_val with beal_pc_val (carriers) x.                           *)
(* - Normalization. A reading applied to W and x is false unless W is a      *)
(*   world and x is in the carriers; beal_pci_world_assigns is not           *)
(*   normalized. An equivalence whose right side would not be normalized     *)
(*   (BEAL_PCI_WORLD_SEES_MK, _SEES_EMPTY, _SEES_BOT, _SEES_FINSET_SUP) has  *)
(*   the conjuncts beal_pci_world u L W and beal_pc_val (carriers) x on its  *)
(*   right side: elsewhere both sides are false. So these equivalences are   *)
(*   unconditional in W and x and give the bridges BEAL_PCI_READ_SUP_PRED,   *)
(*   _READ_BOT_PRED at once. Equivalences with both sides normalized         *)
(*   (BEAL_PCI_WORLD_SEES_JOIN, _SEES_JOIN_REP, _SEES_SUP) need neither.     *)
(* - BEAL_PCI_WORLD_SEES_JOIN, _SEES_EMPTY, BEAL_PCI_READ_MK_JOIN:           *)
(*   beal_pc_envs A is a hypothesis (the carriers of A are finite and        *)
(*   nonempty).                                                              *)
(* - BEAL_PCI_WORLD_SEES_FINSET_SUP holds for every d and R (it is the       *)
(*   definition of the finite sup with BEAL_PCI_READ_BOT_PRED); the typing   *)
(*   BEAL_PCI_READ_FSUP and the insert clause need FINITE d, beal_pc_envs A  *)
(*   and readings.                                                           *)
(* - The index type of finite sups is the type variable K.                   *)
(*                                                                           *)
(* The cost laws (Beal/beal_cone.ml). No statement of this file mentions     *)
(* them and no proof of the file cites one: the proofs of                    *)
(* BEAL_PCI_WORLD_SEES_JOIN and _SEES_EMPTY use them through                 *)
(* BEAL_PCI_WORLD_SUPPLIES_PROD and _SUPPLIES_CONST. The file has no needs   *)
(* line for Beal/beal_cone.ml (it is loaded by the files below:              *)
(* Beal/beal_probe_calculus_free_probes.ml). Inputs:                         *)
(* Beal/beal_probe_calculus_saturation_supplies.ml. The proofs use           *)
(* BEAL_PCI_RAW_PROD, BEAL_PCI_RAW_TAP                                       *)
(* (Beal/beal_probe_calculus_constructors.ml),                               *)
(* BEAL_PCI_WORLD_SUPPLIES_PROD, _SUPPLIES_CONST                             *)
(* (Beal/beal_probe_calculus_saturation_supplies.ml).                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 57 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_saturation_supplies.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

new_type_abbrev("beal_pci_request",
 `:(I->(idx)group)#beal_pci_raw#(I->idx->idx)`);;

(* The same type for a series indexed by J (for beal_pci_read_pack)          *)
new_type_abbrev("beal_pci_request_j",
  type_subst [`:J`,`:I`] `:beal_pci_request`);;

(* ------------------------------------------------------------------------- *)
(* Probe requests and readings.                                              *)
(* ------------------------------------------------------------------------- *)

let beal_pci_request_grp = new_definition
 `beal_pci_request_grp (p:beal_pci_request) = FST p`;;

let beal_pci_request_raw = new_definition
 `beal_pci_request_raw (p:beal_pci_request) = FST(SND p)`;;

let beal_pci_request_fun = new_definition
 `beal_pci_request_fun (p:beal_pci_request) = SND(SND p)`;;

(* The typing of a probe request *)
let beal_pci_request = new_definition
 `beal_pci_request (u:(I)net) (L:I->beal_pm) (X:I->idx->bool)
                  (p:beal_pci_request) <=>
    beal_pci_raw u L (beal_pci_request_grp p) (beal_pci_request_raw p) /\
    !i x. x IN X i
          ==> beal_pci_request_fun p i x IN
              group_carrier (beal_pci_request_grp p i)`;;

let beal_pci_request_join = new_definition
 `beal_pci_request_join (L:I->beal_pm) (p:beal_pci_request)
                       (q:beal_pci_request) =
    ((\i. beal_ix_prod_group (beal_pci_request_grp p i)
                             (beal_pci_request_grp q i)),
     beal_pci_raw_prod L (beal_pci_request_grp p) (beal_pci_request_grp q)
                        (beal_pci_request_raw p) (beal_pci_request_raw q),
     (\i x. ixpair (beal_pci_request_fun p i x) (beal_pci_request_fun q i x)))`;;

let beal_pci_request_empty = new_definition
 `(beal_pci_request_empty:(I->beal_pm)->beal_pci_request) L =
    ((\i. beal_ix_unit_group),
     beal_pci_raw_tap L (\i. beal_ix_unit_group) (\i. vec 0),
     (\i x. ixunit))`;;

(* The normalized predicate of a request *)
let beal_pci_read_mk = new_definition
 `beal_pci_read_mk (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                  (p:beal_pci_request) =
    \(W:beal_pc_world) (x:beal_val).
        beal_pci_world u L W /\
        (!i w. x i w IN beal_cone_env_carrier (A i)) /\
        beal_pci_world_assigns u L W A x /\
        beal_pci_world_supplies u L W (beal_pci_request_grp p)
          (beal_pci_request_raw p) (\i w. beal_pci_request_fun p i (x i w))`;;

(* R is a reading on A *)
let beal_pci_read = new_definition
 `beal_pci_read (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
               (R:beal_probe) <=>
    (!i. FINITE (beal_cone_env_carrier (A i)) /\
         ~(beal_cone_env_carrier (A i) = {})) /\
    ?p. beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        R = beal_pci_read_mk u L A p`;;

let beal_pci_world_sees = new_definition
 `beal_pci_world_sees (W:beal_pc_world) (R:beal_probe) (x:beal_val) <=>
    R W x`;;

let beal_pci_read_rep = new_definition
 `beal_pci_read_rep (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                   (R:beal_probe) =
    @p. beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        R = beal_pci_read_mk u L A p`;;

(* The order, the sup and the bot of readings *)
let beal_pci_read_le = new_definition
 `beal_pci_read_le (R:beal_probe) (S:beal_probe) <=>
    !W x. S W x ==> R W x`;;

let beal_pci_read_sup = new_definition
 `beal_pci_read_sup (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                   (R:beal_probe) (S:beal_probe) =
    beal_pci_read_mk u L A
      (beal_pci_request_join L (beal_pci_read_rep u L A R)
                              (beal_pci_read_rep u L A S))`;;

let beal_pci_read_bot = new_definition
 `beal_pci_read_bot (u:(I)net) (L:I->beal_pm) (A:I->beal_env) =
    beal_pci_read_mk u L A (beal_pci_request_empty L)`;;

(* The finite sup, through its predicate (BEAL_PCI_WORLD_SEES_FINSET_SUP) *)
let beal_pci_read_fsup = new_definition
 `beal_pci_read_fsup (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                    (d:B->bool) (R:B->beal_probe) =
    \(W:beal_pc_world) (x:beal_val).
        beal_pci_read_bot u L A W x /\ !j. j IN d ==> R j W x`;;

(* ------------------------------------------------------------------------- *)
(* Typing and normalization.                                                 *)
(* ------------------------------------------------------------------------- *)

(* A reading is a reading on a family of finite nonempty assignment types *)
let BEAL_PCI_READ_ENVS = prove
 (`!(u:(I)net) (L:I->beal_pm) A R. beal_pci_read u L A R ==> beal_pc_envs A`,
  REWRITE_TAC[beal_pci_read; beal_pc_envs] THEN SIMP_TAC[]);;

(* The predicate of a request is a reading *)
let BEAL_PCI_READ_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) A p.
        beal_pc_envs A /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p
        ==> beal_pci_read u L A (beal_pci_read_mk u L A p)`,
  REWRITE_TAC[beal_pci_read; beal_pc_envs] THEN MESON_TAC[]);;

(* The representative of a reading is a request *)
let BEAL_PCI_READ_REP = prove
 (`!(u:(I)net) (L:I->beal_pm) A R.
        beal_pci_read u L A R
        ==> beal_pci_request u L (\i. beal_cone_env_carrier (A i))
                             (beal_pci_read_rep u L A R)`,
  ASM_SMT_TAC[beal_pci_read; beal_pci_read_rep]);;

(* A reading holds only at worlds of the series and at values in the         *)
(* carriers, where the value is assigned (the normalization)                 *)
let BEAL_PCI_READ_NORMAL = prove
 (`!(u:(I)net) (L:I->beal_pm) A R W x.
        beal_pci_read u L A R /\ beal_pci_world_sees W R x
        ==> beal_pci_world u L W /\
            beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
            beal_pci_world_assigns u L W A x`,
  ASM_SMT_TAC[beal_pci_read; beal_pci_world_sees; beal_pc_val;
    beal_pci_read_mk]);;

(* The components of the constructed requests (unfolding clauses, as the     *)
(* clauses of Beal/beal_probe_calculus_constructors.ml: rewrite with these,  *)
(* not with the definitions)                                                 *)
let BEAL_PCI_REQUEST_JOIN_CLAUSES = prove
 (`!(L:I->beal_pm) p q.
        beal_pci_request_grp (beal_pci_request_join L p q) =
        (\i. beal_ix_prod_group (beal_pci_request_grp p i)
                                (beal_pci_request_grp q i)) /\
        beal_pci_request_raw (beal_pci_request_join L p q) =
        beal_pci_raw_prod L (beal_pci_request_grp p) (beal_pci_request_grp q)
                            (beal_pci_request_raw p) (beal_pci_request_raw q) /\
        beal_pci_request_fun (beal_pci_request_join L p q) =
        (\i x. ixpair (beal_pci_request_fun p i x)
                      (beal_pci_request_fun q i x))`,
  REWRITE_TAC[beal_pci_request_join; beal_pci_request_grp;
              beal_pci_request_raw; beal_pci_request_fun]);;

let BEAL_PCI_REQUEST_EMPTY_CLAUSES = prove
 (`!(L:I->beal_pm).
        beal_pci_request_grp (beal_pci_request_empty L) =
        (\i. beal_ix_unit_group) /\
        beal_pci_request_raw (beal_pci_request_empty L) =
        beal_pci_raw_tap L (\i. beal_ix_unit_group) (\i. vec 0) /\
        beal_pci_request_fun (beal_pci_request_empty L) = (\i x. ixunit)`,
  REWRITE_TAC[beal_pci_request_empty; beal_pci_request_grp;
              beal_pci_request_raw; beal_pci_request_fun]);;

(* The join of two requests is a request (the product of the two raw probes  *)
(* is a raw probe on the product groups: BEAL_PCI_RAW_PROD)                  *)
let BEAL_PCI_REQUEST_JOIN = prove
 (`!(u:(I)net) (L:I->beal_pm) X p q.
        beal_pc_series (u,L) /\
        beal_pci_request u L X p /\ beal_pci_request u L X q
        ==> beal_pci_request u L X (beal_pci_request_join L p q)`,
  ASM_SIMP_TAC[beal_pci_request; BEAL_PCI_REQUEST_JOIN_CLAUSES;
    BEAL_PCI_RAW_PROD; BEAL_IX_PROD_GROUP; TR_BASIC_IXPAIR_IN_IXPROD]);;

(* The empty request is a request (the tap at 0 on the unit groups is a raw  *)
(* probe: BEAL_PCI_RAW_TAP)                                                  *)
let BEAL_PCI_REQUEST_EMPTY = prove
 (`!(u:(I)net) (L:I->beal_pm) (X:I->idx->bool).
        beal_pc_series (u,L)
        ==> beal_pci_request u L X (beal_pci_request_empty L)`,
  ASM_SMT_TAC[beal_pci_request; BEAL_PCI_REQUEST_EMPTY_CLAUSES;
    BEAL_IX_UNIT_GROUP; BEAL_PCI_RAW_TAP; beal_pc_groups; FINITE_SING]);;

(* ------------------------------------------------------------------------- *)
(* Representatives, extensionality, what a world sees of a join and of the   *)
(* empty request.                                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_READ_MK_REP = prove
 (`!(u:(I)net) (L:I->beal_pm) A R.
        beal_pci_read u L A R
        ==> beal_pci_read_mk u L A (beal_pci_read_rep u L A R) = R`,
  ASM_SMT_TAC[beal_pci_read; beal_pci_read_rep]);;

(* What a world sees of the predicate of a request (with the normalization   *)
(* of beal_pci_read_mk)                                                      *)
let BEAL_PCI_WORLD_SEES_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) W A p x.
        beal_pci_world_sees W (beal_pci_read_mk u L A p) x <=>
        beal_pci_world u L W /\
        beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
        beal_pci_world_assigns u L W A x /\
        beal_pci_world_supplies u L W (beal_pci_request_grp p)
          (beal_pci_request_raw p) (\i w. beal_pci_request_fun p i (x i w))`,
  REWRITE_TAC[beal_pci_world_sees; beal_pci_read_mk; beal_pc_val]);;

(* Extensionality (the world and the typing of x are hypotheses of the       *)
(* inner statement)                                                          *)
let BEAL_PCI_READ_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        (!W x. beal_pci_world u L W /\
               beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
               beal_pci_world_assigns u L W A x
               ==> (beal_pci_world_sees W R x <=> beal_pci_world_sees W S x))
        ==> R = S`,
  ASM_SMT_TAC[FUN_EQ_THM; BEAL_PCI_READ_NORMAL; beal_pci_world_sees]);;

(* What a world sees of a join (both sides are false unless W is a world     *)
(* and x is in the carriers)                                                 *)
let BEAL_PCI_WORLD_SEES_JOIN = prove
 (`!(u:(I)net) (L:I->beal_pm) W A p q x.
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) q
        ==> (beal_pci_world_sees W
               (beal_pci_read_mk u L A (beal_pci_request_join L p q)) x <=>
             beal_pci_world_sees W (beal_pci_read_mk u L A p) x /\
             beal_pci_world_sees W (beal_pci_read_mk u L A q) x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_PCI_WORLD_SEES_MK; BEAL_PCI_REQUEST_JOIN_CLAUSES] THEN
  ASM_CASES_TAC `beal_pci_world (u:(I)net) (L:I->beal_pm) W` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `beal_pc_val (\i. beal_cone_env_carrier ((A:I->beal_env) i))
                (x:beal_val)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `beal_pci_request_grp (p:beal_pci_request)`;
    `beal_pci_request_grp (q:beal_pci_request)`;
    `beal_pci_request_raw (p:beal_pci_request)`;
    `beal_pci_request_raw (q:beal_pci_request)`;
    `\i w. beal_pci_request_fun (p:beal_pci_request) i ((x:beal_val) i w)`;
    `\i w. beal_pci_request_fun (q:beal_pci_request) i ((x:beal_val) i w)`]
   BEAL_PCI_WORLD_SUPPLIES_PROD) THEN
  ASM_SMT_TAC[beal_pci_request; beal_pc_val]);;

let BEAL_PCI_WORLD_SEES_JOIN_REP = prove
 (`!(u:(I)net) (L:I->beal_pm) W A R S x.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S
        ==> (beal_pci_world_sees W
               (beal_pci_read_mk u L A
                  (beal_pci_request_join L (beal_pci_read_rep u L A R)
                                           (beal_pci_read_rep u L A S))) x <=>
             beal_pci_world_sees W R x /\ beal_pci_world_sees W S x)`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_SEES_JOIN; BEAL_PCI_READ_REP; BEAL_PCI_READ_MK_REP;
    BEAL_PCI_READ_ENVS]);;

(* What a world sees of the empty request (beal_pci_world_assigns is not     *)
(* normalized: the world and the typing of x are conjuncts)                  *)
let BEAL_PCI_WORLD_SEES_EMPTY = prove
 (`!(u:(I)net) (L:I->beal_pm) W A x.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> (beal_pci_world_sees W
               (beal_pci_read_mk u L A (beal_pci_request_empty L)) x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
             beal_pci_world_assigns u L W A x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_PCI_WORLD_SEES_MK; BEAL_PCI_REQUEST_EMPTY_CLAUSES] THEN
  ASM_CASES_TAC `beal_pci_world (u:(I)net) (L:I->beal_pm) W` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `c ==> (a /\ b /\ c <=> a /\ b)`) THEN
  MATCH_MP_TAC BEAL_PCI_WORLD_SUPPLIES_CONST THEN
  ASM_SMT_TAC[BEAL_IX_UNIT_GROUP; BEAL_PCI_RAW_TAP; beal_pc_groups;
    FINITE_SING]);;

(* ------------------------------------------------------------------------- *)
(* The order of readings with sup and bot: the typing of sup and bot, the    *)
(* laws, and the two bridges to the operations on predicates (the public sup *)
(* and bot of Beal/beal_probe_calculus_definitions.ml are the right sides).  *)
(* The laws are proved through the bridges, which come from                  *)
(* BEAL_PCI_WORLD_SEES_JOIN_REP and BEAL_PCI_WORLD_SEES_EMPTY.               *)
(* ------------------------------------------------------------------------- *)

(* The sup of two readings is a reading *)
let BEAL_PCI_READ_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S
        ==> beal_pci_read u L A (beal_pci_read_sup u L A R S)`,
  ASM_SMT_TAC[beal_pci_read_sup; BEAL_PCI_READ_MK; BEAL_PCI_READ_ENVS;
    BEAL_PCI_REQUEST_JOIN; BEAL_PCI_READ_REP]);;

(* The bot is a reading *)
let BEAL_PCI_READ_BOT = prove
 (`!(u:(I)net) (L:I->beal_pm) A.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_pci_read u L A (beal_pci_read_bot u L A)`,
  ASM_SMT_TAC[beal_pci_read_bot; BEAL_PCI_READ_MK; BEAL_PCI_REQUEST_EMPTY]);;

(* The sup of readings is the conjunction of the predicates *)
let BEAL_PCI_READ_SUP_PRED = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S
        ==> beal_pci_read_sup u L A R S = (\W x. R W x /\ S W x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; beal_pci_read_sup] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SEES_JOIN_REP; beal_pci_world_sees]);;

(* The bot of readings is the predicate: W is a world, x is in the carriers  *)
(* and is assigned                                                           *)
let BEAL_PCI_READ_BOT_PRED = prove
 (`!(u:(I)net) (L:I->beal_pm) A.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_pci_read_bot u L A =
            (\W x. beal_pci_world u L W /\
                   beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
                   beal_pci_world_assigns u L W A x)`,
  ASM_SMT_TAC[beal_pci_read_bot; BEAL_PCI_WORLD_SEES_EMPTY;
    beal_pci_world_sees]);;

(* The order is reflexive and antisymmetric *)
let BEAL_PCI_READ_LE_REFL = prove
 (`!R:beal_probe. beal_pci_read_le R R`,
  REWRITE_TAC[beal_pci_read_le]);;

let BEAL_PCI_READ_LE_ANTISYM = prove
 (`!R S:beal_probe.
        beal_pci_read_le R S /\ beal_pci_read_le S R ==> R = S`,
  REWRITE_TAC[beal_pci_read_le; FUN_EQ_THM] THEN MESON_TAC[]);;

(* The sup is an upper bound *)
let BEAL_PCI_READ_LE_SUP_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S
        ==> beal_pci_read_le R (beal_pci_read_sup u L A R S)`,
  SIMP_TAC[BEAL_PCI_READ_SUP_PRED; beal_pci_read_le]);;

let BEAL_PCI_READ_LE_SUP_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S
        ==> beal_pci_read_le S (beal_pci_read_sup u L A R S)`,
  SIMP_TAC[BEAL_PCI_READ_SUP_PRED; beal_pci_read_le]);;

(* The laws of the sup that the proofs of the files on readings rewrite with *)
(* (commutative, associative, idempotent, the sup with bot)                  *)
let BEAL_PCI_READ_SUP_SYM = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S
        ==> beal_pci_read_sup u L A R S = beal_pci_read_sup u L A S R`,
  SIMP_TAC[BEAL_PCI_READ_SUP_PRED; CONJ_ACI]);;

let BEAL_PCI_READ_SUP_ASSOC = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S U.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\
        beal_pci_read u L A S /\ beal_pci_read u L A U
        ==> beal_pci_read_sup u L A (beal_pci_read_sup u L A R S) U =
            beal_pci_read_sup u L A R (beal_pci_read_sup u L A S U)`,
  SIMP_TAC[BEAL_PCI_READ_SUP_PRED; BEAL_PCI_READ_SUP; CONJ_ACI]);;

let BEAL_PCI_READ_SUP_IDEM = prove
 (`!(u:(I)net) (L:I->beal_pm) A R.
        beal_pc_series (u,L) /\ beal_pci_read u L A R
        ==> beal_pci_read_sup u L A R R = R`,
  SIMP_TAC[BEAL_PCI_READ_SUP_PRED; FUN_EQ_THM]);;

let BEAL_PCI_READ_SUP_BOT = prove
 (`!(u:(I)net) (L:I->beal_pm) A R.
        beal_pc_series (u,L) /\ beal_pci_read u L A R
        ==> beal_pci_read_sup u L A R (beal_pci_read_bot u L A) = R`,
  ASM_SMT_TAC[BEAL_PCI_READ_ENVS; BEAL_PCI_READ_SUP_PRED; BEAL_PCI_READ_BOT;
    BEAL_PCI_READ_BOT_PRED; FUN_EQ_THM; BEAL_PCI_READ_NORMAL;
    beal_pci_world_sees]);;

(* ------------------------------------------------------------------------- *)
(* What a world sees of bot, of a sup and of a finite sup; the predicate of  *)
(* a join.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* What a world sees of bot (the world and the typing of x are conjuncts of  *)
(* the right side: beal_pci_world_assigns is not normalized)                 *)
let BEAL_PCI_WORLD_SEES_BOT = prove
 (`!(u:(I)net) (L:I->beal_pm) W A x.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> (beal_pci_world_sees W (beal_pci_read_bot u L A) x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
             beal_pci_world_assigns u L W A x)`,
  REWRITE_TAC[beal_pci_read_bot; BEAL_PCI_WORLD_SEES_EMPTY]);;

let BEAL_PCI_WORLD_SEES_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) W A R S x.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S
        ==> (beal_pci_world_sees W (beal_pci_read_sup u L A R S) x <=>
             beal_pci_world_sees W R x /\ beal_pci_world_sees W S x)`,
  REWRITE_TAC[beal_pci_read_sup; BEAL_PCI_WORLD_SEES_JOIN_REP]);;

(* What a world sees of a finite sup. The finite sup is defined by this      *)
(* predicate, so no hypothesis on d and R is needed; for d = {} the right    *)
(* side is beal_pci_world_assigns alone: the world and the typing of x are   *)
(* conjuncts.                                                                *)
let BEAL_PCI_WORLD_SEES_FINSET_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) W A (d:K->bool) R x.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> (beal_pci_world_sees W (beal_pci_read_fsup u L A d R) x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
             beal_pci_world_assigns u L W A x /\
             !j. j IN d ==> beal_pci_world_sees W (R j) x)`,
  ASM_SMT_TAC[beal_pci_world_sees; beal_pci_read_fsup; BEAL_PCI_READ_BOT_PRED]);;

let BEAL_PCI_READ_MK_JOIN = prove
 (`!(u:(I)net) (L:I->beal_pm) A p q.
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) q
        ==> beal_pci_read_mk u L A (beal_pci_request_join L p q) =
            beal_pci_read_sup u L A (beal_pci_read_mk u L A p)
                                    (beal_pci_read_mk u L A q)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_SUP_PRED; BEAL_PCI_READ_MK] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SEES_JOIN; beal_pci_world_sees]);;

(* ------------------------------------------------------------------------- *)
(* The finite sup. The constant is defined by the predicate of               *)
(* BEAL_PCI_WORLD_SEES_FINSET_SUP.                                           *)
(* ------------------------------------------------------------------------- *)

(* The finite sup of an insertion, when the smaller sup is known to be a     *)
(* reading (lemma for the next two statements)                               *)
let beal_pci_read_fsup_insert = prove
 (`!(u:(I)net) (L:I->beal_pm) A (d:K->bool) R j.
        beal_pc_series (u,L) /\ beal_pci_read u L A (R j) /\
        beal_pci_read u L A (beal_pci_read_fsup u L A d R)
        ==> beal_pci_read_fsup u L A (j INSERT d) R =
            beal_pci_read_sup u L A (R j) (beal_pci_read_fsup u L A d R)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_PCI_READ_SUP_PRED; beal_pci_read_fsup;
    FUN_EQ_THM; FORALL_IN_INSERT] THEN
  REPEAT GEN_TAC THEN CONV_TAC TAUT);;

(* The finite sup is a reading (for d = {} it is bot: beal_pc_envs A is a    *)
(* hypothesis)                                                               *)
let BEAL_PCI_READ_FSUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A (d:K->bool) R.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ FINITE d /\
        (!j. j IN d ==> beal_pci_read u L A (R j))
        ==> beal_pci_read u L A (beal_pci_read_fsup u L A d R)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:K->bool`,`d:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `beal_pci_read_fsup (u:(I)net) (L:I->beal_pm) A {} (R:K->beal_probe) =
      beal_pci_read_bot u L A`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_pci_read_fsup; NOT_IN_EMPTY; FUN_EQ_THM];
      ASM_SIMP_TAC[BEAL_PCI_READ_BOT]];
    ASM_SMT_TAC[beal_pci_read_fsup_insert; BEAL_PCI_READ_SUP]]);;

(* The finite sup of the empty set and of an insertion *)
let BEAL_PCI_READ_FSUP_CLAUSES = prove
 (`(!(u:(I)net) (L:I->beal_pm) A (R:K->beal_probe).
        beal_pci_read_fsup u L A {} R = beal_pci_read_bot u L A) /\
   (!(u:(I)net) (L:I->beal_pm) A (d:K->bool) R j.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ FINITE d /\
        (!k. k IN j INSERT d ==> beal_pci_read u L A (R k))
        ==> beal_pci_read_fsup u L A (j INSERT d) R =
            beal_pci_read_sup u L A (R j) (beal_pci_read_fsup u L A d R))`,
  CONJ_TAC THENL
   [REWRITE_TAC[beal_pci_read_fsup; NOT_IN_EMPTY; FUN_EQ_THM];
    ASM_SMT_TAC[beal_pci_read_fsup_insert; BEAL_PCI_READ_FSUP]]);;

type_invention_error := false;;
