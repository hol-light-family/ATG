(* ========================================================================= *)
(* The internal model of the probe calculus: contexts (a family of           *)
(* environments with a family of bodies that separates), their price,        *)
(* products, extensions, isomorphisms and free bodies; raw probes (a seed    *)
(* group with an additive environment and a valid body on port x seed), the  *)
(* attachment of a raw probe to a context, its increment, universal supply   *)
(* and occurrence.                                                           *)
(*                                                                           *)
(*   G:beal_pci_ctx = (A,b)           a context: the environments and the    *)
(*                                    bodies (type abbreviation;             *)
(*                                    beal_pci_ctx_j the same on the index   *)
(*                                    type J)                                *)
(*   P:beal_pci_raw = (Y,B,b)         a raw probe: the seed groups, the      *)
(*                                    environments and the bodies (type      *)
(*                                    abbreviation; beal_pci_raw_j on J)     *)
(*   beal_pci_ctx_env G               the environments of G                  *)
(*   beal_pci_ctx_body G              the bodies of G                        *)
(*   beal_pci_ctx_car G               the carriers of the environments       *)
(*   beal_pci_ctx u L G               G is a context (the typing; the        *)
(*                                    bodies separate eventually)            *)
(*   beal_pci_ctx_price L G           the price                              *)
(*   beal_pci_ctx_prod L G H          the product of two contexts            *)
(*   beal_pci_ctx_more L G b          G with the bodies b added              *)
(*   beal_pci_ctx_shift L G s         G with the bodies shifted by s         *)
(*   beal_pci_ctx_typed u G si x      x is eventually typed at si            *)
(*   beal_pci_ctx_local u G A x       x is eventually local for A            *)
(*   beal_pci_ctx_ext u L G H f       H is an extension of G along f         *)
(*   beal_pci_ctx_iso u L G H e       e is an isomorphism from H to G        *)
(*   beal_pci_ctx_free u L G b        b is free: adding it in any extension  *)
(*                                    does not change the price              *)
(*   beal_pci_ctx_at u L G s x        the tap of x at s is free              *)
(*   beal_pci_ctx_assigns u L G A x   x is local for A and at the site 0     *)
(*   beal_pci_additive_env Y B        B is an additive environment on the    *)
(*                                    group Y                                *)
(*   beal_pci_raw_grp P               the seed groups of P                   *)
(*   beal_pci_raw_env P               the environments of P                  *)
(*   beal_pci_raw_body P              the bodies of P                        *)
(*   beal_pci_raw_car P               the carriers of the seed groups        *)
(*   beal_pci_raw u L X P             P is a raw probe on the family X of    *)
(*                                    ports                                  *)
(*                                    (the typing; additive; valid)          *)
(*   beal_pci_raw_seed L X P          the seed: P attached on port zero      *)
(*   beal_pci_ctx_att L X G P x       G with P attached on the value x       *)
(*   beal_pci_ctx_inc L X G P x       the increment on attaching             *)
(*   beal_pci_ctx_supplies u L X G P x  the increment vanishes in every      *)
(*                                    extension                              *)
(*   beal_pci_ctx_occurs u L X G P x  P occurs in G at x                     *)
(*   beal_pci_raw_pack P              the pack of a family of raw probes, on *)
(*                                    the index type I#J                     *)
(*                                                                           *)
(* Theorems.                                                                 *)
(*   BEAL_PCI_SEP_PROD_LEMMA, BEAL_PCI_ENCODES_COMAP_SND_LEMMA               *)
(*                                    lemmas for the next                    *)
(*   BEAL_PCI_CTX_ATT                 the attached context is a context      *)
(*   BEAL_PCI_VALID_SEP, BEAL_PCI_RAW_SEP                                    *)
(*                                    valid bodies and the bodies of raw     *)
(*                                    probes separate eventually             *)
(*   BEAL_PCI_CTX_PROD_CLAUSES, _CTX_MORE_CLAUSES, _CTX_SHIFT_CLAUSES,       *)
(*   BEAL_PCI_RAW_SEED_CLAUSES, BEAL_PCI_CTX_ATT_CLAUSES,                    *)
(*   BEAL_PCI_RAW_PACK_CLAUSES        the unfolding clauses                  *)
(*   BEAL_PCI_CTX_FACTS, _RAW_FACTS, _SERIES_FACTS, _GROUPS_FACTS            *)
(*                                    what the validity predicates and       *)
(*                                    beal_pc_groups give                    *)
(*   BEAL_PCI_CTX_PROD, _CTX_MORE, _CTX_SHIFT, BEAL_PCI_RAW_SEED,            *)
(*   BEAL_PCI_RAW_PACK                the operations give contexts and raw   *)
(*                                    probes                                 *)
(* and the tactic BEAL_PCI_FACTS_TAC (BEAL_PC_FACTS_TAC of the support file  *)
(* with the four .._FACTS theorems): the first step of a proof with the      *)
(* tactics of Beal/beal_probe_calculus_support.ml.                           *)
(* - The unfolding clauses give the components of the constructed contexts   *)
(*   with the PROJECTIONS FOLDED (beal_pci_ctx_env, beal_pci_ctx_body,       *)
(*   beal_pci_ctx_car; never FST, SND). Proofs unfold a constructed context  *)
(*   with them, not with the definitions. The carrier of beal_pci_ctx_att    *)
(*   and of beal_pci_raw_seed needs the validity of the raw probe:           *)
(*   BEAL_PCI_CTX_ATT, BEAL_PCI_RAW_SEED.                                    *)
(* - BEAL_PCI_CTX_FACTS, BEAL_PCI_RAW_FACTS: what a valid context or raw     *)
(*   probe gives, as one conjunction with folded projections (for            *)
(*   STRIP_ASSUME_TAC o MATCH_MP; the tactics of the support file work with  *)
(*   these facts in the assumptions).                                        *)
(* - BEAL_PCI_CTX_PROD, _CTX_MORE, _CTX_SHIFT, BEAL_PCI_RAW_SEED,            *)
(*   BEAL_PCI_RAW_PACK: the constructed tuple is shown valid.                *)
(*                                                                           *)
(* Encoding (the general rules; they hold for every file of the internal     *)
(* model).                                                                   *)
(* - A finite type is a finite set of idx; a family of finite types is       *)
(*   C:I->idx->bool; products, function types on a finite index set and the  *)
(*   one-point type are ixprod, ixpi J, {ixunit} of Tensor/tr_basic.ml. A    *)
(*   family of finite abelian groups is X:I->(idx)group with beal_pc_groups  *)
(*   X; its elements at i are those of group_carrier (X i), and 0, -x,       *)
(*   x + y are group_id, group_inv, group_mul.                               *)
(* - The index type of the series is the type variable I, the ultrafilter a  *)
(*   net u with lib_ultrafilter u; eventually along u is eventually p u.     *)
(*   The series is the two arguments u:(I)net and L:I->beal_pm of every      *)
(*   internal constant (the public constants take the pair L:beal_series);   *)
(*   the public predicates are used at the pair: beal_pc_series (u,L),       *)
(*   beal_pc_valid (u,L) X b (BEAL_PC_SERIES_PAIR, BEAL_PC_VALID_PAIR unfold *)
(*   them).                                                                  *)
(* - A context is the pair G = (A,b) with the validity predicate             *)
(*   beal_pci_ctx u L G, which also says that the carriers are finite and    *)
(*   not empty. An environment knows its carrier, so the family of the       *)
(*   carriers is not an argument: it is beal_pci_ctx_car G, and a context    *)
(*   on the family C is beal_pci_ctx u L G /\ beal_pci_ctx_car G = C.        *)
(* - A raw probe is the triple P = (Y,B,b), Y:I->(idx)group, with            *)
(*   beal_pci_raw u L X P; the family X of ports is an explicit argument of  *)
(*   the operations that need it. Its validity is beal_pc_valid at the       *)
(*   product groups beal_ix_prod_group (X i) (Y i) of Beal/beal_lib_ix.ml.   *)
(* - Maps between families are x:I->idx->idx, meaningful on the carriers;    *)
(*   the typing of a map is a hypothesis of the theorems and a conjunct of   *)
(*   the predicates that quantify over maps existentially or have the map    *)
(*   as data (beal_pci_ctx_ext, beal_pci_ctx_iso, beal_pci_ctx_occurs).      *)
(*   Equality of maps is agreement on the carrier. Equivalences between      *)
(*   families D and C are maps e with BIJ (e i) (D i) (C i).                 *)
(* - Asymptotic quantities are representatives I->real with beal_asym_eq u   *)
(*   and beal_asym_le u: beal_pci_ctx_price, beal_pci_ctx_inc are sequences; *)
(*   the equations between them inside beal_pci_ctx_free and                 *)
(*   beal_pci_ctx_supplies are beal_asym_eq.                                 *)
(* - THE UNIVERSE. beal_pci_ctx_free and beal_pci_ctx_supplies quantify      *)
(*   over all H:beal_pci_ctx with beal_pci_ctx u L H, the contexts on finite *)
(*   nonempty SUBSETS OF idx: all contexts on the coded finite types.        *)
(* - beal_pci_ctx_ext and beal_pci_ctx_iso are predicates on the data, the   *)
(*   map f or e.                                                             *)
(* Inputs: Beal/beal_probe_calculus_series_products.ml,                      *)
(* Beal/beal_probe_calculus_partition.ml, Beal/beal_cone_costs.ml,           *)
(* Beal/beal_lib_ix.ml (the groups on codes),                                *)
(* Beal/beal_probe_calculus_support.ml (the tactic                           *)
(* BEAL_PCI_EVENTUALLY_TAC).                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_series_products.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_probe_calculus_partition.ml";;
needs "Beal/beal_lib_ix.ml";;
needs "Beal/beal_probe_calculus_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

new_type_abbrev("beal_pci_ctx", `:(I->beal_env)#(I->beal_body)`);;

new_type_abbrev("beal_pci_raw",
 `:(I->(idx)group)#(I->beal_env)#(I->beal_body)`);;

(* The same types for a series indexed by J (for beal_pci_raw_pack,          *)
(* beal_pci_probe_pack, beal_pci_read_pack)                                  *)
new_type_abbrev("beal_pci_raw_j",
  type_subst [`:J`,`:I`] `:beal_pci_raw`);;

new_type_abbrev("beal_pci_ctx_j",
  type_subst [`:J`,`:I`] `:beal_pci_ctx`);;

(* ------------------------------------------------------------------------- *)
(* Contexts.                                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_pci_ctx_env = new_definition
 `beal_pci_ctx_env (G:beal_pci_ctx) = FST G`;;

let beal_pci_ctx_body = new_definition
 `beal_pci_ctx_body (G:beal_pci_ctx) = SND G`;;

let beal_pci_ctx_car = new_definition
 `beal_pci_ctx_car (G:beal_pci_ctx) = \i. beal_cone_env_carrier (FST G i)`;;

(* A context: the typing, and the bodies separate eventually *)
let beal_pci_ctx = new_definition
 `beal_pci_ctx (u:(I)net) (L:I->beal_pm) (G:beal_pci_ctx) <=>
    (!i. FINITE (beal_pci_ctx_car G i) /\ ~(beal_pci_ctx_car G i = {})) /\
    (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (beal_pci_ctx_body G i)) /\
    eventually
      (\i. beal_cone_body_sep (L i) (beal_pci_ctx_car G i)
                              (beal_pci_ctx_body G i)) u`;;

let beal_pci_ctx_price = new_definition
 `beal_pci_ctx_price (L:I->beal_pm) (G:beal_pci_ctx) =
    \i. beal_cone_body_cost (L i) (beal_pci_ctx_car G i)
          (beal_pci_ctx_body G i) (beal_pci_ctx_env G i)`;;

let beal_pci_ctx_prod = new_definition
 `beal_pci_ctx_prod (L:I->beal_pm) (G:beal_pci_ctx) (H:beal_pci_ctx) =
    ((\i. beal_cone_env_prod (beal_pci_ctx_env G i) (beal_pci_ctx_env H i)),
     (\i. beal_cone_body_add (L i)
            (ixprod (beal_pci_ctx_car G i) (beal_pci_ctx_car H i))
            (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
               (ixprod (beal_pci_ctx_car G i) (beal_pci_ctx_car H i))
               (beal_pci_ctx_body G i) ixfst)
            (beal_cone_body_comap (L i) (beal_pci_ctx_car H i)
               (ixprod (beal_pci_ctx_car G i) (beal_pci_ctx_car H i))
               (beal_pci_ctx_body H i) ixsnd)))`;;

let beal_pci_ctx_more = new_definition
 `beal_pci_ctx_more (L:I->beal_pm) (G:beal_pci_ctx) (b:I->beal_body) =
    (beal_pci_ctx_env G,
     (\i. beal_cone_body_add (L i) (beal_pci_ctx_car G i)
            (beal_pci_ctx_body G i) (b i)))`;;

let beal_pci_ctx_shift = new_definition
 `beal_pci_ctx_shift (L:I->beal_pm) (G:beal_pci_ctx) (s:I->real^2) =
    (beal_pci_ctx_env G,
     (\i. beal_cone_body_shift (L i) (beal_pci_ctx_car G i)
            (beal_pci_ctx_body G i) (s i)))`;;

let beal_pci_ctx_typed = new_definition
 `beal_pci_ctx_typed (u:(I)net) (G:beal_pci_ctx) (si:beal_sector)
                    (x:I->idx->B) <=>
    eventually (\i. beal_cone_env_typed (beal_pci_ctx_env G i) si (x i)) u`;;

let beal_pci_ctx_local = new_definition
 `beal_pci_ctx_local (u:(I)net) (G:beal_pci_ctx) (A:I->beal_env)
                    (x:I->idx->idx) <=>
    eventually (\i. beal_cone_env_local (beal_pci_ctx_env G i) (A i) (x i)) u`;;

(* H is an extension of G along f: the typing of f, f is local, and the      *)
(* body of H is the comap of the body of G with a further body added         *)
let beal_pci_ctx_ext = new_definition
 `beal_pci_ctx_ext (u:(I)net) (L:I->beal_pm) (G:beal_pci_ctx) (H:beal_pci_ctx)
                  (f:I->idx->idx) <=>
    (!i d. d IN beal_pci_ctx_car H i ==> f i d IN beal_pci_ctx_car G i) /\
    beal_pci_ctx_local u H (beal_pci_ctx_env G) f /\
    eventually
     (\i. ?b'. beal_cone_body (L i) (beal_pci_ctx_car H i) b' /\
               beal_pci_ctx_body H i =
               beal_cone_body_add (L i) (beal_pci_ctx_car H i)
                 (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
                    (beal_pci_ctx_car H i) (beal_pci_ctx_body G i) (f i))
                 b') u`;;

(* e is an isomorphism from H to G *)
let beal_pci_ctx_iso = new_definition
 `beal_pci_ctx_iso (u:(I)net) (L:I->beal_pm) (G:beal_pci_ctx) (H:beal_pci_ctx)
                  (e:I->idx->idx) <=>
    (!i. BIJ (e i) (beal_pci_ctx_car H i) (beal_pci_ctx_car G i)) /\
    eventually
     (\i. beal_cone_env_is_iso (beal_pci_ctx_env H i) (beal_pci_ctx_env G i)
                               (e i)) u /\
    eventually
     (\i. beal_pci_ctx_body H i =
          beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
            (beal_pci_ctx_car H i) (beal_pci_ctx_body G i) (e i)) u`;;

(* A free body: adding the body in any extension does not change the         *)
(* price. The quantifier is over the contexts H on subsets of idx.           *)
let beal_pci_ctx_free = new_definition
 `beal_pci_ctx_free (u:(I)net) (L:I->beal_pm) (G:beal_pci_ctx)
                   (b:I->beal_body) <=>
    !H f. beal_pci_ctx u L H /\ beal_pci_ctx_ext u L G H f
          ==> beal_asym_eq u
                (beal_pci_ctx_price L
                   (beal_pci_ctx_more L H
                      (\i. beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
                             (beal_pci_ctx_car H i) (b i) (f i))))
                (beal_pci_ctx_price L H)`;;

let beal_pci_ctx_at = new_definition
 `beal_pci_ctx_at (u:(I)net) (L:I->beal_pm) (G:beal_pci_ctx) (s:I->real^2)
                 (x:I->idx->B) <=>
    beal_pci_ctx_free u L G
      (\i. beal_cone_body_tap (L i) (beal_pci_ctx_car G i) (s i) (x i))`;;

let beal_pci_ctx_assigns = new_definition
 `beal_pci_ctx_assigns (u:(I)net) (L:I->beal_pm) (G:beal_pci_ctx)
                      (A:I->beal_env) (x:I->idx->idx) <=>
    beal_pci_ctx_local u G A x /\
    beal_pci_ctx_at u L G (\i. vec 0) x`;;

(* ------------------------------------------------------------------------- *)
(* Raw probes.                                                               *)
(* ------------------------------------------------------------------------- *)

(* An additive environment (for the group structure of its carrier) *)
let beal_pci_additive_env = new_definition
 `beal_pci_additive_env (Y:(idx)group) (B:beal_env) <=>
    beal_cone_env_carrier B = group_carrier Y /\
    (!si x x' y y'.
        beal_cone_env_rel B si x x' /\ beal_cone_env_rel B si y y'
        ==> beal_cone_env_rel B si (group_mul Y x y) (group_mul Y x' y')) /\
    (!si x x'.
        beal_cone_env_rel B si x x'
        ==> beal_cone_env_rel B si (group_inv Y x) (group_inv Y x'))`;;

let beal_pci_raw_grp = new_definition
 `beal_pci_raw_grp (P:beal_pci_raw) = FST P`;;

let beal_pci_raw_env = new_definition
 `beal_pci_raw_env (P:beal_pci_raw) = FST(SND P)`;;

let beal_pci_raw_body = new_definition
 `beal_pci_raw_body (P:beal_pci_raw) = SND(SND P)`;;

let beal_pci_raw_car = new_definition
 `beal_pci_raw_car (P:beal_pci_raw) = \i. group_carrier (FST P i)`;;

(* A raw probe: the typing of X and Y, the environments are additive, the    *)
(* typing of b, and b is valid (for the product group on port x seed)        *)
let beal_pci_raw = new_definition
 `beal_pci_raw (u:(I)net) (L:I->beal_pm) (X:I->(idx)group) (P:beal_pci_raw) <=>
    beal_pc_groups X /\ beal_pc_groups (beal_pci_raw_grp P) /\
    (!i. beal_pci_additive_env (beal_pci_raw_grp P i) (beal_pci_raw_env P i)) /\
    (!i. beal_cone_body (L i)
           (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
           (beal_pci_raw_body P i)) /\
    beal_pc_valid (u,L) (\i. beal_ix_prod_group (X i) (beal_pci_raw_grp P i))
                  (beal_pci_raw_body P)`;;

(* The seed: attach on port zero *)
let beal_pci_raw_seed = new_definition
 `beal_pci_raw_seed (L:I->beal_pm) (X:I->(idx)group) (P:beal_pci_raw) =
    (beal_pci_raw_env P,
     (\i. beal_cone_body_comap (L i)
            (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
            (beal_pci_raw_car P i) (beal_pci_raw_body P i)
            (\y. ixpair (group_id (X i)) y)))`;;

(* Attach a probe on a value *)
let beal_pci_ctx_att = new_definition
 `beal_pci_ctx_att (L:I->beal_pm) (X:I->(idx)group) (G:beal_pci_ctx)
                  (P:beal_pci_raw) (x:I->idx->idx) =
    ((\i. beal_cone_env_prod (beal_pci_ctx_env G i) (beal_pci_raw_env P i)),
     (\i. beal_cone_body_add (L i)
            (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))
            (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
               (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))
               (beal_pci_ctx_body G i) ixfst)
            (beal_cone_body_comap (L i)
               (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
               (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))
               (beal_pci_raw_body P i)
               (\p. ixpair (x i (ixfst p)) (ixsnd p)))))`;;

(* The increment on attaching *)
let beal_pci_ctx_inc = new_definition
 `beal_pci_ctx_inc (L:I->beal_pm) (X:I->(idx)group) (G:beal_pci_ctx)
                  (P:beal_pci_raw) (x:I->idx->idx) =
    \i. beal_pci_ctx_price L (beal_pci_ctx_att L X G P x) i -
        beal_pci_ctx_price L G i -
        beal_pci_ctx_price L (beal_pci_raw_seed L X P) i`;;

(* Supply: universal vanishing of the increment *)
let beal_pci_ctx_supplies = new_definition
 `beal_pci_ctx_supplies (u:(I)net) (L:I->beal_pm) (X:I->(idx)group)
                       (G:beal_pci_ctx) (P:beal_pci_raw) (x:I->idx->idx) <=>
    !H f. beal_pci_ctx u L H /\ beal_pci_ctx_ext u L G H f
          ==> beal_asym_eq u
                (beal_pci_ctx_inc L X H P (\i d. x i (f i d))) (\i. &0)`;;

let beal_pci_ctx_occurs = new_definition
 `beal_pci_ctx_occurs (u:(I)net) (L:I->beal_pm) (X:I->(idx)group)
                     (G:beal_pci_ctx) (P:beal_pci_raw) (x:I->idx->idx) <=>
    ?y. (!i c. c IN beal_pci_ctx_car G i ==> y i c IN beal_pci_raw_car P i) /\
        beal_pci_ctx_local u G (beal_pci_raw_env P) y /\
        beal_pci_ctx_free u L G
          (\i. beal_cone_body_comap (L i)
                 (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
                 (beal_pci_ctx_car G i) (beal_pci_raw_body P i)
                 (\c. ixpair (x i c) (y i c)))`;;

(* The pack of a family of raw probes: a raw probe of the packed series on   *)
(* the index type I#J                                                        *)
let beal_pci_raw_pack = new_definition
 `beal_pci_raw_pack
    (P:I->beal_pci_raw_j) =
    ((\z:I#J. beal_pci_raw_grp (P (FST z)) (SND z)),
     (\z:I#J. beal_pci_raw_env (P (FST z)) (SND z)),
     (\z:I#J. beal_pci_raw_body (P (FST z)) (SND z)))`;;

(* ------------------------------------------------------------------------- *)
(* The attached context is a context. The proofs use                         *)
(* BEAL_CONE_BODY_ENCODES_MONO, _ADD_RIGHT, _ADD_LEFT, _PAIR,                *)
(* BEAL_CONE_BODY_SEP_ENCODES_COMAP, BEAL_CONE_BODY_ADD, _COMAP,             *)
(* BEAL_CONE_ENV_PROD, BEAL_IX_PROD_GROUP.                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_SEP_PROD_LEMMA = prove
 (`!(L:beal_pm) C Y b.
        beal_cone_price_model L /\ FINITE C /\ FINITE Y /\
        beal_cone_body L (ixprod C Y) b /\
        beal_cone_body_encodes L (ixprod C Y) b ixfst /\
        beal_cone_body_encodes L (ixprod C Y) b ixsnd
        ==> beal_cone_body_sep L (ixprod C Y) b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_body_sep] THEN
  MATCH_MP_TAC(ISPECL
   [`L:beal_pm`; `ixprod (C:idx->bool) Y`; `b:beal_body`;
    `\p:idx. ixfst p,ixsnd p`; `\x:idx. x`] BEAL_CONE_BODY_ENCODES_MONO) THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_ENCODES_PAIR; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR]);;

let BEAL_PCI_ENCODES_COMAP_SND_LEMMA = prove
 (`!(L:beal_pm) X Y C b x.
        beal_cone_price_model L /\ FINITE X /\ FINITE C /\ FINITE Y /\
        beal_cone_body L (ixprod X Y) b /\
        beal_cone_body_sep L (ixprod X Y) b /\
        (!c. c IN C ==> x c IN X)
        ==> beal_cone_body_encodes L (ixprod C Y)
              (beal_cone_body_comap L (ixprod X Y) (ixprod C Y) b
                 (\p. ixpair (x (ixfst p)) (ixsnd p))) ixsnd`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`L:beal_pm`; `ixprod (C:idx->bool) Y`;
    `beal_cone_body_comap (L:beal_pm) (ixprod X Y) (ixprod C Y) b
       (\p. ixpair ((x:idx->idx) (ixfst p)) (ixsnd p))`;
    `\p. ixpair ((x:idx->idx) (ixfst p)) (ixsnd p)`; `ixsnd`]
   BEAL_CONE_BODY_ENCODES_MONO) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_SEP_ENCODES_COMAP; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD]);;

let BEAL_PCI_CTX_ATT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_pci_ctx u L (beal_pci_ctx_att L X G P x) /\
            beal_pci_ctx_car (beal_pci_ctx_att L X G P x) =
            (\i. ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx_car (beal_pci_ctx_att (L:I->beal_pm) X G P x) =
    (\i. ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_raw; beal_pci_additive_env]) THEN
    ASM_SIMP_TAC[beal_pci_ctx_car; beal_pci_ctx_att; BEAL_CONE_ENV_PROD;
      beal_pci_raw_car; beal_pci_ctx_env; beal_pci_raw_grp];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_pci_ctx] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PC_SERIES_PAIR]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_raw]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_groups; beal_pci_raw_grp;
                              beal_pci_raw_car]) THEN
  REWRITE_TAC[beal_pci_ctx_att; beal_pci_ctx_body; beal_pci_raw_car] THEN
  REWRITE_TAC[GSYM beal_pci_ctx_body] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
                 GROUP_CARRIER_NONEMPTY];
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP;
      TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD];
    FIRST_X_ASSUM(MP_TAC o SPEC `&1` o GEN_REWRITE_RULE I [BEAL_PC_VALID_PAIR]) THEN
    REWRITE_TAC[REAL_LT_01] THEN DISCH_TAC THEN
    BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[beal_pc_good; BEAL_IX_PROD_GROUP] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_PCI_SEP_PROD_LEMMA THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP;
      TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
      BEAL_CONE_BODY_ENCODES_ADD_RIGHT; TR_BASIC_FINITE_IXPROD;
      BEAL_CONE_BODY_SEP_ENCODES_COMAP; BEAL_CONE_BODY_ENCODES_ADD_LEFT;
      BEAL_PCI_ENCODES_COMAP_SND_LEMMA]]);;

(* ------------------------------------------------------------------------- *)
(* Valid bodies and the bodies of raw probes separate eventually.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_VALID_SEP = prove
 (`!(u:(I)net) (L:I->beal_pm) X b.
        beal_pc_valid (u,L) X b
        ==> eventually
              (\i. beal_cone_body_sep (L i) (group_carrier (X i)) (b i)) u`,
  ASM_SMT_TAC[BEAL_PC_VALID_PAIR; REAL_LT_01; EVENTUALLY_MONO;
    beal_pc_good]);;

let BEAL_PCI_RAW_SEP = prove
 (`!(u:(I)net) (L:I->beal_pm) X P.
        beal_pci_raw u L X P
        ==> eventually
              (\i. beal_cone_body_sep (L i)
                     (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
                     (beal_pci_raw_body P i)) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_raw] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PCI_VALID_SEP o last o CONJUNCTS) THEN
  REWRITE_TAC[BEAL_IX_PROD_GROUP; beal_pci_raw_car; beal_pci_raw_grp]);;

(* ------------------------------------------------------------------------- *)
(* The unfolding clauses of beal_pci_ctx_prod, beal_pci_ctx_more,            *)
(* beal_pci_ctx_shift, beal_pci_raw_seed, beal_pci_ctx_att,                  *)
(* beal_pci_raw_pack. Proofs should rewrite with these and keep the          *)
(* projections folded (beal_pci_ctx_body G, never SND G).                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_PROD_CLAUSES = prove
 (`!(L:I->beal_pm) G H.
        beal_pci_ctx_env (beal_pci_ctx_prod L G H) =
        (\i. beal_cone_env_prod (beal_pci_ctx_env G i) (beal_pci_ctx_env H i)) /\
        beal_pci_ctx_body (beal_pci_ctx_prod L G H) =
        (\i. beal_cone_body_add (L i)
               (ixprod (beal_pci_ctx_car G i) (beal_pci_ctx_car H i))
               (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
                  (ixprod (beal_pci_ctx_car G i) (beal_pci_ctx_car H i))
                  (beal_pci_ctx_body G i) ixfst)
               (beal_cone_body_comap (L i) (beal_pci_ctx_car H i)
                  (ixprod (beal_pci_ctx_car G i) (beal_pci_ctx_car H i))
                  (beal_pci_ctx_body H i) ixsnd)) /\
        beal_pci_ctx_car (beal_pci_ctx_prod L G H) =
        (\i. ixprod (beal_pci_ctx_car G i) (beal_pci_ctx_car H i))`,
  REWRITE_TAC[beal_pci_ctx_prod; beal_pci_ctx_env; beal_pci_ctx_body;
              beal_pci_ctx_car; BEAL_CONE_ENV_PROD]);;

let BEAL_PCI_CTX_MORE_CLAUSES = prove
 (`!(L:I->beal_pm) G b.
        beal_pci_ctx_env (beal_pci_ctx_more L G b) = beal_pci_ctx_env G /\
        beal_pci_ctx_body (beal_pci_ctx_more L G b) =
        (\i. beal_cone_body_add (L i) (beal_pci_ctx_car G i)
               (beal_pci_ctx_body G i) (b i)) /\
        beal_pci_ctx_car (beal_pci_ctx_more L G b) = beal_pci_ctx_car G`,
  REWRITE_TAC[beal_pci_ctx_more; beal_pci_ctx_env; beal_pci_ctx_body;
              beal_pci_ctx_car]);;

let BEAL_PCI_CTX_SHIFT_CLAUSES = prove
 (`!(L:I->beal_pm) G s.
        beal_pci_ctx_env (beal_pci_ctx_shift L G s) = beal_pci_ctx_env G /\
        beal_pci_ctx_body (beal_pci_ctx_shift L G s) =
        (\i. beal_cone_body_shift (L i) (beal_pci_ctx_car G i)
               (beal_pci_ctx_body G i) (s i)) /\
        beal_pci_ctx_car (beal_pci_ctx_shift L G s) = beal_pci_ctx_car G`,
  REWRITE_TAC[beal_pci_ctx_shift; beal_pci_ctx_env; beal_pci_ctx_body;
              beal_pci_ctx_car]);;

let BEAL_PCI_RAW_SEED_CLAUSES = prove
 (`!(L:I->beal_pm) X P.
        beal_pci_ctx_env (beal_pci_raw_seed L X P) = beal_pci_raw_env P /\
        beal_pci_ctx_body (beal_pci_raw_seed L X P) =
        (\i. beal_cone_body_comap (L i)
               (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
               (beal_pci_raw_car P i) (beal_pci_raw_body P i)
               (\y. ixpair (group_id (X i)) y))`,
  REWRITE_TAC[beal_pci_raw_seed; beal_pci_ctx_env; beal_pci_ctx_body]);;

let BEAL_PCI_CTX_ATT_CLAUSES = prove
 (`!(L:I->beal_pm) X G P x.
        beal_pci_ctx_env (beal_pci_ctx_att L X G P x) =
        (\i. beal_cone_env_prod (beal_pci_ctx_env G i) (beal_pci_raw_env P i)) /\
        beal_pci_ctx_body (beal_pci_ctx_att L X G P x) =
        (\i. beal_cone_body_add (L i)
               (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))
               (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
                  (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))
                  (beal_pci_ctx_body G i) ixfst)
               (beal_cone_body_comap (L i)
                  (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
                  (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))
                  (beal_pci_raw_body P i)
                  (\p. ixpair (x i (ixfst p)) (ixsnd p))))`,
  REWRITE_TAC[beal_pci_ctx_att; beal_pci_ctx_env; beal_pci_ctx_body]);;

let BEAL_PCI_RAW_PACK_CLAUSES = prove
 (`!(P:I->beal_pci_raw_j).
        beal_pci_raw_grp (beal_pci_raw_pack P) =
        (\z. beal_pci_raw_grp (P (FST z)) (SND z)) /\
        beal_pci_raw_env (beal_pci_raw_pack P) =
        (\z. beal_pci_raw_env (P (FST z)) (SND z)) /\
        beal_pci_raw_body (beal_pci_raw_pack P) =
        (\z. beal_pci_raw_body (P (FST z)) (SND z)) /\
        beal_pci_raw_car (beal_pci_raw_pack P) =
        (\z. beal_pci_raw_car (P (FST z)) (SND z))`,
  REWRITE_TAC[beal_pci_raw_pack; beal_pci_raw_grp; beal_pci_raw_env;
              beal_pci_raw_body; beal_pci_raw_car]);;

(* The facts that the validity predicates give, with the projections folded  *)
(* (for STRIP_ASSUME_TAC o MATCH_MP)                                         *)
let BEAL_PCI_CTX_FACTS = prove
 (`!(u:(I)net) (L:I->beal_pm) G.
        beal_pci_ctx u L G
        ==> (!i. FINITE (beal_pci_ctx_car G i)) /\
            (!i. ~(beal_pci_ctx_car G i = {})) /\
            (!i. beal_cone_env_carrier (beal_pci_ctx_env G i) =
                 beal_pci_ctx_car G i) /\
            (!i. beal_cone_body (L i) (beal_pci_ctx_car G i)
                                (beal_pci_ctx_body G i)) /\
            eventually
              (\i. beal_cone_body_sep (L i) (beal_pci_ctx_car G i)
                                      (beal_pci_ctx_body G i)) u`,
  ASM_SMT_TAC[beal_pci_ctx; beal_pci_ctx_car; beal_pci_ctx_env]);;

let BEAL_PCI_RAW_FACTS = prove
 (`!(u:(I)net) (L:I->beal_pm) X P.
        beal_pci_raw u L X P
        ==> (!i. FINITE (group_carrier (X i))) /\
            (!i. abelian_group (X i)) /\
            (!i. FINITE (beal_pci_raw_car P i)) /\
            (!i. ~(beal_pci_raw_car P i = {})) /\
            (!i. abelian_group (beal_pci_raw_grp P i)) /\
            (!i. group_carrier (beal_pci_raw_grp P i) = beal_pci_raw_car P i) /\
            (!i. beal_cone_env_carrier (beal_pci_raw_env P i) =
                 beal_pci_raw_car P i) /\
            (!i. beal_pci_additive_env (beal_pci_raw_grp P i)
                                       (beal_pci_raw_env P i)) /\
            (!i. beal_cone_body (L i)
                   (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
                   (beal_pci_raw_body P i)) /\
            beal_pc_valid (u,L)
              (\i. beal_ix_prod_group (X i) (beal_pci_raw_grp P i))
              (beal_pci_raw_body P) /\
            eventually
              (\i. beal_cone_body_sep (L i)
                     (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
                     (beal_pci_raw_body P i)) u`,
  ASM_SIMP_TAC[BEAL_PCI_RAW_SEP; beal_pci_raw; beal_pc_groups;
    beal_pci_additive_env; beal_pci_raw_car; beal_pci_raw_grp;
    GROUP_CARRIER_NONEMPTY]);;

let BEAL_PCI_SERIES_FACTS = prove
 (`!(u:(I)net) (L:I->beal_pm).
        beal_pc_series (u,L)
        ==> lib_ultrafilter u /\ (!i. beal_cone_price_model (L i))`,
  REWRITE_TAC[BEAL_PC_SERIES_PAIR]);;

let BEAL_PCI_GROUPS_FACTS = prove
 (`!X:I->(idx)group.
        beal_pc_groups X
        ==> (!i. FINITE (group_carrier (X i))) /\ (!i. abelian_group (X i))`,
  SIMP_TAC[beal_pc_groups]);;

(* The facts of all validity assumptions of the goal (series, families of    *)
(* groups, contexts, raw probes): the first step of a proof with the tactics *)
(* of Beal/beal_probe_calculus_support.ml                                    *)
let BEAL_PCI_FACTS_TAC : tactic =
  BEAL_PC_FACTS_TAC
   [BEAL_PCI_SERIES_FACTS; BEAL_PCI_GROUPS_FACTS; BEAL_PCI_CTX_FACTS;
    BEAL_PCI_RAW_FACTS];;

(* ------------------------------------------------------------------------- *)
(* The operations give contexts and raw probes (for beal_pci_ctx_att this    *)
(* is BEAL_PCI_CTX_ATT above).                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) G H.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H
        ==> beal_pci_ctx u L (beal_pci_ctx_prod L G H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_ctx; BEAL_PCI_CTX_PROD_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_SEP_PROD]]);;

let BEAL_PCI_CTX_MORE = prove
 (`!(u:(I)net) (L:I->beal_pm) G b.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i))
        ==> beal_pci_ctx u L (beal_pci_ctx_more L G b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_REWRITE_TAC[beal_pci_ctx; BEAL_PCI_CTX_MORE_CLAUSES] THEN CONJ_TAC THENL
   [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_SEP_ADD_RIGHT]]);;

let BEAL_PCI_CTX_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) G s.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G
        ==> beal_pci_ctx u L (beal_pci_ctx_shift L G s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_REWRITE_TAC[beal_pci_ctx; BEAL_PCI_CTX_SHIFT_CLAUSES] THEN CONJ_TAC THENL
   [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_SEP_SHIFT]]);;

let BEAL_PCI_RAW_SEED = prove
 (`!(u:(I)net) (L:I->beal_pm) X P.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P
        ==> beal_pci_ctx u L (beal_pci_raw_seed L X P) /\
            beal_pci_ctx_car (beal_pci_raw_seed L X P) = beal_pci_raw_car P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx_car (beal_pci_raw_seed (L:I->beal_pm) X P) =
    beal_pci_raw_car P`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pci_ctx_car; GSYM beal_pci_ctx_env;
      BEAL_PCI_RAW_SEED_CLAUSES; ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_pci_ctx; BEAL_PCI_RAW_SEED_CLAUSES] THEN CONJ_TAC THENL
   [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SEP_COMAP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    SIMP_TAC[TR_BASIC_IXPAIR]]);;

let BEAL_PCI_RAW_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) X (P:I->beal_pci_raw_j).
        (!i. beal_pci_raw v (lab i) (X i) (P i))
        ==> beal_pci_raw (beal_asym_tensor u v) (\z. lab (FST z) (SND z))
              (\z. X (FST z) (SND z)) (beal_pci_raw_pack P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_pci_raw; BEAL_PCI_RAW_PACK_CLAUSES; beal_pc_groups] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_raw; beal_pc_groups]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`;
    `\(i:I) (j:J). beal_ix_prod_group ((X:I->J->(idx)group) i j)
                     (beal_pci_raw_grp ((P:I->beal_pci_raw_j) i) j)`;
    `\(i:I). beal_pci_raw_body ((P:I->beal_pci_raw_j) i)`]
   BEAL_PC_VALID_PACK) THEN
  ASM_SMT_TAC[beal_pc_series_pack; ALWAYS_EVENTUALLY]);;

type_invention_error := false;;
