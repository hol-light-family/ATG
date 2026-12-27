(* ========================================================================= *)
(* The sample space: addresses (an inductive type), samples (the functions   *)
(* from addresses to naturals, an opaque type), projections of the sample    *)
(* space onto a family of finite types, the root projection and the          *)
(* projection with a fresh variable.                                         *)
(*                                                                           *)
(*   (T)beal_pci_address               the type of addresses, with the       *)
(*                                     constructors Beal_pci_root,           *)
(*                                     Beal_pci_fresh r t l                  *)
(*                                     (BEAL_PCI_ADDRESS_INDUCT, _RECURSION) *)
(*   :beal_pci_addr                    (beal_pci_tag#(I->num                 *)
(*                                     list->idx))beal_pci_address: the      *)
(*                                     addresses of the series               *)
(*   :beal_pci_tag                     the type of tags t = (X,P) (the type  *)
(*                                     abbreviation only)                    *)
(*   :beal_pc_samples                  the opaque type of samples (the       *)
(*                                     abbreviation of (A,I)beal_pc_samples) *)
(*                                     with the bijections                   *)
(*                                     beal_pci_samples_mk,                  *)
(*                                     beal_pci_samples_at; the value of the *)
(*                                     sample w at the address a is          *)
(*                                     beal_pci_samples_at w a               *)
(*   :beal_pci_proj                    the projections p = (map,supp)        *)
(*   beal_pci_address_nonce a          the nonce of an address               *)
(*   beal_pci_address_request a        the request of an address             *)
(*   beal_pci_proj_map p, beal_pci_proj_supp p                               *)
(*                                     the two components of a projection    *)
(*   beal_pci_projection C p           p is a projection onto the family C   *)
(*   beal_pci_enum s                   a surjection from the naturals onto s *)
(*   beal_pci_letter Y a               the address a as a variable with      *)
(*                                     values in Y                           *)
(*   beal_pci_proj_root Y              the root projection                   *)
(*   beal_pci_proj_fresh p Y a         p with the fresh variable a           *)
(*                                                                           *)
(*   BEAL_PCI_SAMPLES_AT_MK            the bijections of the opaque type     *)
(*   BEAL_PCI_PROJECTION_EXISTS_ADDRESS                                      *)
(*                                     coordinates request (tag,x) at some   *)
(*                                     fresh address                         *)
(*   BEAL_PCI_ENUM                     beal_pci_enum s is a surjection onto  *)
(*                                     a finite nonempty s                   *)
(*   BEAL_PCI_PROJ_ROOT, BEAL_PCI_PROJ_FRESH                                 *)
(*                                     the root projection and the           *)
(*                                     projection with a fresh variable are  *)
(*                                     projections                           *)
(*   BEAL_PCI_PROJ_FRESH_CLAUSES       unfolding                             *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - The children of a fresh address are a LIST, the number of the children  *)
(*   is its length, and the function of the payload takes a list of          *)
(*   naturals: (T)beal_pci_address = Beal_pci_root |                         *)
(*   Beal_pci_fresh num T ((T)beal_pci_address list), with the payload type  *)
(*   T instantiated to tag # (I -> num list -> idx), which does not mention  *)
(*   addresses, so define_type applies (nested recursion through list). The  *)
(*   values of a sample w at the children l are                              *)
(*   MAP (beal_pci_samples_at w) l.                                          *)
(* - The type has junk (values of the function of the payload on lists of    *)
(*   the wrong length or outside the carrier of the tag, invalid tags). It   *)
(*   is harmless: the model uses addresses only through equality, nonce,     *)
(*   request and the existence of a fresh address with a prescribed request  *)
(*   (BEAL_PCI_PROJECTION_EXISTS_ADDRESS, proved here).                      *)
(* - The request of an address is NONE or SOME (tag,y) with                  *)
(*   y:I->beal_pc_samples->idx, and requests are compared by equality of     *)
(*   pairs.                                                                  *)
(* - Samples are an OPAQUE type: new_type_definition over beal_pci_addr->num *)
(*   with the trivial predicate; BEAL_PCI_SAMPLES_AT_MK is the fact about    *)
(*   the bijections.                                                         *)
(* - A projection is the pair p = (map,supp) with beal_pci_projection C p:   *)
(*   the typing of the map, that it is surjective, the finiteness of the     *)
(*   support, and that the map depends on the support only.                  *)
(* - LOAD ORDER. The type of addresses is used at the tags of the series, so *)
(*   the TYPE abbreviation beal_pci_tag is defined here (its validity        *)
(*   predicate is in Beal/beal_probe_calculus_saturation_chart.ml) and the   *)
(*   file needs Beal/beal_probe_calculus_raw_probes.ml (the type             *)
(*   beal_pci_raw in the type of tags).                                      *)
(* Inputs: Beal/beal_probe_calculus_raw_probes.ml.                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_raw_probes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Addresses and samples.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_ADDRESS_INDUCT,BEAL_PCI_ADDRESS_RECURSION = define_type
 "beal_pci_address = Beal_pci_root
                  | Beal_pci_fresh num T (beal_pci_address list)";;

(* The type of tags *)
new_type_abbrev("beal_pci_tag", `:(I->(idx)group)#beal_pci_raw`);;

new_type_abbrev("beal_pci_addr",
 `:(beal_pci_tag#(I->num list->idx))beal_pci_address`);;

(* Samples: the functions from addresses to naturals, as an OPAQUE type      *)
(* (A,I)beal_pc_samples (the files above the interface must not see the      *)
(* model). beal_pci_samples_at w a is the value of w at a;                   *)
(* beal_pci_samples_mk builds a sample from a function.                      *)
let BEAL_PCI_SAMPLES_TYBIJ = new_type_definition "beal_pc_samples"
  ("beal_pci_samples_mk","beal_pci_samples_at")
  (prove(`?w:beal_pci_addr->num. T`,REWRITE_TAC[]));;

new_type_abbrev("beal_pc_samples",
  snd(dest_fun_ty(type_of(mk_const("beal_pci_samples_mk",[])))));;

let BEAL_PCI_SAMPLES_AT_MK = prove
 (`!f:beal_pci_addr->num. beal_pci_samples_at (beal_pci_samples_mk f) = f`,
  REWRITE_TAC[GSYM(CONJUNCT2 BEAL_PCI_SAMPLES_TYBIJ)]);;

new_type_abbrev("beal_pci_proj",
 `:(I->beal_pc_samples->idx)#(beal_pci_addr->bool)`);;

let beal_pci_address_nonce = define
 `beal_pci_address_nonce (Beal_pci_root:(T)beal_pci_address) = 0 /\
  (!r (t:T) l. beal_pci_address_nonce (Beal_pci_fresh r t l) = r)`;;

let beal_pci_address_request = define
 `beal_pci_address_request (Beal_pci_root:beal_pci_addr) = NONE /\
  (!r t l. beal_pci_address_request (Beal_pci_fresh r t l:beal_pci_addr) =
           SOME(FST t,(\(i:I) (w:beal_pc_samples).
                           SND t i (MAP (beal_pci_samples_at w) l))))`;;

let beal_pci_proj_map = new_definition
 `beal_pci_proj_map (p:beal_pci_proj) = FST p`;;

let beal_pci_proj_supp = new_definition
 `beal_pci_proj_supp (p:beal_pci_proj) = SND p`;;

(* Projections: the typing of the map, its surjectivity, the finiteness of   *)
(* the support, the dependence on the support only                           *)
let beal_pci_projection = new_definition
 `beal_pci_projection (C:I->idx->bool) (p:beal_pci_proj) <=>
    (!i w. beal_pci_proj_map p i w IN C i) /\
    (!i c. c IN C i ==> ?w. beal_pci_proj_map p i w = c) /\
    FINITE (beal_pci_proj_supp p) /\
    (!i w w'. (!a. a IN beal_pci_proj_supp p
                   ==> beal_pci_samples_at w a = beal_pci_samples_at w' a)
              ==> beal_pci_proj_map p i w = beal_pci_proj_map p i w')`;;

(* A surjection from the naturals onto a nonempty countable set *)
let beal_pci_enum = new_definition
 `beal_pci_enum (s:idx->bool) =
    @f:num->idx. (!n. f n IN s) /\ (!y. y IN s ==> ?n. f n = y)`;;

(* Use an address as a variable *)
let beal_pci_letter = new_definition
 `beal_pci_letter (Y:I->idx->bool) (a:beal_pci_addr) =
    \i (w:beal_pc_samples). beal_pci_enum (Y i) (beal_pci_samples_at w a)`;;

(* The root projection *)
let beal_pci_proj_root = new_definition
 `(beal_pci_proj_root:(I->idx->bool)->beal_pci_proj) Y =
    (beal_pci_letter Y Beal_pci_root,{Beal_pci_root})`;;

(* The projection with a fresh variable, onto the product family *)
let beal_pci_proj_fresh = new_definition
 `beal_pci_proj_fresh (p:beal_pci_proj) (Y:I->idx->bool) (a:beal_pci_addr) =
    ((\i w. ixpair (beal_pci_proj_map p i w) (beal_pci_letter Y a i w)),
     a INSERT beal_pci_proj_supp p)`;;

(* ------------------------------------------------------------------------- *)
(* A fresh address: coordinates request (tag,x) at some fresh address.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_PROJECTION_EXISTS_ADDRESS = prove
 (`!(C:I->idx->bool) (p:beal_pci_proj) (t:beal_pci_tag) (x:I->idx->idx).
        beal_pci_projection C p
        ==> ?a. ~(a IN beal_pci_proj_supp p) /\
                beal_pci_address_request a =
                SOME(t,(\i w. x i (beal_pci_proj_map p i w)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_projection] THEN STRIP_TAC THEN
  ABBREV_TAC `l = list_of_set (beal_pci_proj_supp (p:beal_pci_proj))` THEN
  SUBGOAL_THEN
   `?r. !a:beal_pci_addr. a IN beal_pci_proj_supp (p:beal_pci_proj)
                         ==> ~(beal_pci_address_nonce a = r)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (beal_pci_address_nonce:beal_pci_addr->num)
                        (beal_pci_proj_supp (p:beal_pci_proj))` num_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN EXISTS_TAC `m + 1` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `Beal_pci_fresh r
      ((t:beal_pci_tag),
       (\(i:I) (ns:num list).
           (x:I->idx->idx) i
             (beal_pci_proj_map (p:beal_pci_proj) i
                (beal_pci_samples_mk
                  (\b. if MEM b l
                       then EL (@k. k < LENGTH l /\ EL k l = b) ns else 0)))))
      (l:beal_pci_addr list)` THEN
  CONJ_TAC THENL
   [DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN REWRITE_TAC[beal_pci_address_nonce];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_address_request; injectivity "option"; PAIR_EQ;
              FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `w:beal_pc_samples`] THEN
  ASM_SMT_TAC[BEAL_PCI_SAMPLES_AT_MK; MEM_LIST_OF_SET; MEM_EXISTS_EL; EL_MAP]);;

(* ------------------------------------------------------------------------- *)
(* The root projection and the projection with a fresh variable are          *)
(* projections.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_ENUM = prove
 (`!s:idx->bool.
        FINITE s /\ ~(s = {})
        ==> (!n. beal_pci_enum s n IN s) /\
            (!y. y IN s ==> ?n. beal_pci_enum s n = y)`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_pci_enum] THEN
  CONV_TAC SELECT_CONV THEN
  ASM_SMT_TAC[COUNTABLE_AS_IMAGE; FINITE_IMP_COUNTABLE; IN_IMAGE]);;

let BEAL_PCI_PROJ_ROOT = prove
 (`!Y:I->idx->bool.
        (!i. FINITE (Y i) /\ ~(Y i = {}))
        ==> beal_pci_projection Y (beal_pci_proj_root Y:beal_pci_proj)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_pci_projection; beal_pci_proj_root; beal_pci_proj_map;
    beal_pci_proj_supp; beal_pci_letter; FINITE_SING; IN_SING;
    FORALL_UNWIND_THM2; BEAL_PCI_ENUM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `(Y:I->idx->bool) i` BEAL_PCI_ENUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:idx` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  EXISTS_TAC `beal_pci_samples_mk (\a:beal_pci_addr. (n:num))` THEN
  ASM_REWRITE_TAC[BEAL_PCI_SAMPLES_AT_MK]);;

let BEAL_PCI_PROJ_FRESH = prove
 (`!(C:I->idx->bool) (p:beal_pci_proj) Y a.
        beal_pci_projection C p /\ ~(a IN beal_pci_proj_supp p) /\
        (!i. FINITE (Y i) /\ ~(Y i = {}))
        ==> beal_pci_projection (\i. ixprod (C i) (Y i))
                               (beal_pci_proj_fresh p Y a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_projection; beal_pci_proj_fresh; beal_pci_proj_map;
              beal_pci_proj_supp; beal_pci_letter] THEN
  REWRITE_TAC[GSYM beal_pci_proj_map; GSYM beal_pci_proj_supp] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; BEAL_PCI_ENUM; FINITE_INSERT;
               TR_BASIC_IXPAIR; IN_INSERT] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:idx` (X_CHOOSE_THEN `c2:idx`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:I`; `c1:idx`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `w0:beal_pc_samples`) THEN
    MP_TAC(ISPEC `(Y:I->idx->bool) i` BEAL_PCI_ENUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c2:idx` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    EXISTS_TAC
     `beal_pci_samples_mk
        (\b:beal_pci_addr. if b = a then (n:num)
                          else beal_pci_samples_at w0 b)` THEN
    ASM_SMT_TAC[BEAL_PCI_SAMPLES_AT_MK];
    ASM_SMT_TAC[]]);;

(* Unfolding of the components of a target and of a fresh projection *)
let BEAL_PCI_PROJ_FRESH_CLAUSES = prove
 (`!(p:beal_pci_proj) Y a.
        beal_pci_proj_supp (beal_pci_proj_fresh p Y a) =
        a INSERT beal_pci_proj_supp p /\
        beal_pci_proj_map (beal_pci_proj_fresh p Y a) =
        (\i w. ixpair (beal_pci_proj_map p i w) (beal_pci_letter Y a i w))`,
  REWRITE_TAC[beal_pci_proj_fresh; beal_pci_proj_supp; beal_pci_proj_map]);;

type_invention_error := false;;
