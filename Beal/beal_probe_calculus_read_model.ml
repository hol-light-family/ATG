(* ========================================================================= *)
(* Rigs (bodies on X x B with fees, encoding the second component), the run  *)
(* of a rig in a context, models of a reading; the basic rig, the ticket,    *)
(* comap and join of rigs.                                                   *)
(*                                                                           *)
(*   r:beal_pci_rig = (body,fee)       a rig (type abbreviation;             *)
(*                                     beal_pci_rig_j on J)                  *)
(*   beal_pci_rig_body r               its body                              *)
(*   beal_pci_rig_fee r                its fee                               *)
(*   beal_pci_rig u L X B r            the typing of a rig: the body encodes *)
(*                                     the second component                  *)
(*   beal_pci_ctx_run L X G B r x      the run of r in the context G         *)
(*   beal_pci_read_models u L A B R r  r is a model of the reading R         *)
(*   beal_pci_rig_basic L X b          the basic rig                         *)
(*   beal_pci_rig_ticket L X p         the ticket of a request               *)
(*   beal_pci_rig_comap L X Z B r f    the comap of a rig                    *)
(*   beal_pci_rig_join L X B C r s     the join of two rigs                  *)
(*                                                                           *)
(* The main theorems: BEAL_PCI_CTX_RUN_EXT, _CTX_RUN_TICKET,                 *)
(* _CTX_RUN_SWAP, _CTX_RUN_JOIN, _CTX_FREE_RUN, BEAL_PCI_READ_MODELS_BASIC,  *)
(* _READ_MODELS_TICKET, _READ_MODELS_COMAP, _READ_MODELS_EVAL_SUP,           *)
(* _READ_MODELS_SUP.                                                         *)
(*                                                                           *)
(* The other statements:                                                     *)
(* - the unfolding clauses BEAL_PCI_CTX_RUN_CLAUSES (environment, body and   *)
(*   carrier of the run), BEAL_PCI_RIG_BASIC_CLAUSES, _RIG_TICKET_CLAUSES,   *)
(*   _RIG_COMAP_CLAUSES, _RIG_JOIN_CLAUSES (body and fee); projections       *)
(*   folded (rewrite with them, never with FST, SND);                        *)
(* - the typing of the constructions: BEAL_PCI_CTX_RUN (the run is a         *)
(*   context), BEAL_PCI_RIG_BASIC, _RIG_TICKET, _RIG_JOIN (each              *)
(*   is a rig, on the environment family named below).                       *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with               *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - A rig is the pair r = (body,fee); its letters X:I->idx->bool and its    *)
(*   environment family B are explicit arguments. beal_pci_read_models       *)
(*   quantifies over the contexts on subsets of idx.                         *)
(* - beal_pci_rig does not contain that the letters X are finite and         *)
(*   nonempty. This is the hypothesis !i. FINITE (X i) /\ ~(X i = {}) of     *)
(*   every statement with a rig on an arbitrary family X; where X is the     *)
(*   family of carriers of A and a reading on A is given, the reading        *)
(*   carries it.                                                             *)
(* - The environment family of the basic rig is \i. beal_cone_env_atom       *)
(*   beal_cone_sector_default {ixunit}, of the ticket                        *)
(*   beal_pci_raw_env (beal_pci_request_raw p), of the join                  *)
(*   \i. beal_cone_env_prod (B i) (C i).                                     *)
(* - An isomorphism of contexts is the predicate beal_pci_ctx_iso u L G H e  *)
(*   on the explicit forward map: the swap of BEAL_PCI_CTX_RUN_SWAP is       *)
(*   beal_pci_swap3 of Beal/beal_probe_calculus_attachment.ml, the           *)
(*   reassociation of BEAL_PCI_CTX_RUN_JOIN is ((d,y),z) |-> (d,(y,z)) as in *)
(*   BEAL_PCI_CTX_PROD_ATT_RIGHT.                                            *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_ctx u L G;     *)
(*   beal_pci_rig u L X B r for every rig; beal_pci_request u L X p;         *)
(*   beal_pci_read u L A R; the map x typed on the carriers of G at every    *)
(*   index; the sup is the internal one.                                     *)
(* - BEAL_PCI_CTX_RUN_TICKET: an equation of contexts is the equation of the *)
(*   pairs (it uses that the seed environment of a raw probe has the carrier *)
(*   of its seed group, part of beal_pci_raw).                               *)
(* - BEAL_PCI_READ_MODELS_BASIC: the family of bodies is typed at every      *)
(*   index.                                                                  *)
(* - BEAL_PCI_READ_MODELS_COMAP: the map f is typed on the carriers at every *)
(*   index, and C has finite nonempty carriers (beal_pc_envs C).             *)
(*                                                                           *)
(* Proofs. Of the five typing statements, BEAL_PCI_CTX_RUN (the body of the  *)
(* run is separating) comes from BEAL_CONE_BODY_SEP_ENCODES_COMAP,           *)
(* BEAL_CONE_BODY_ENCODES_COMAP, _ENCODES_ADD_RIGHT, _ENCODES_ADD_LEFT and   *)
(* BEAL_PCI_SEP_PROD_LEMMA of Beal/beal_probe_calculus_raw_probes.ml; the    *)
(* encoding of the basic rig holds because the relation of a view holds on   *)
(* its carrier only, so that a body on ixprod X {ixunit} encodes ixsnd by    *)
(* the bottom view; the encoding of the ticket is                            *)
(* BEAL_PCI_ENCODES_COMAP_SND_LEMMA. BEAL_PCI_CTX_RUN_TICKET and the         *)
(* equations of contexts in the proofs of BEAL_PCI_CTX_FREE_RUN and          *)
(* BEAL_PCI_READ_MODELS_COMAP are exact equations of the pairs               *)
(* (BEAL_PCI_CTX_EQ, ABS_TAC and one call of BEAL_PC_BODY_TAC); the          *)
(* conditions on the bodies in BEAL_PCI_CTX_RUN_SWAP, BEAL_PCI_CTX_RUN_JOIN  *)
(* and in the isomorphism of BEAL_PCI_READ_MODELS_BASIC (along ixfst:        *)
(* BEAL_PCI_BIJ_PROD_UNIT, BEAL_PCI_ENV_IS_ISO_PROD_UNIT of                  *)
(* Beal/beal_probe_calculus_raw_products.ml) are one call of                 *)
(* BEAL_PC_BODY_TAC each. The five laws BEAL_PCI_READ_MODELS_... are chains  *)
(* of asymptotic equations, closed by the helper                             *)
(* beal_pci_read_model_asym_tac (the pattern of                              *)
(* Beal/beal_probe_calculus_read_product.ml: bound variables renamed by the  *)
(* height of their abstraction, then BEAL_ASYM_LINARITH_TAC).                *)
(* Lemmas (prefix BEAL_PCI_READ_MODEL_): BEAL_PCI_READ_MODEL_RIG_FACTS (the  *)
(* conditions of a rig as one conjunction), _ENCODES_UNIT,                   *)
(* _ENCODES_COMAP_SND, _SEP_RUN, _ENCODES_JOIN (the typing conditions at one *)
(* index).                                                                   *)
(*                                                                           *)
(* The cost laws (Beal/beal_cone.ml). No statement of this file mentions     *)
(* them and no proof of the file cites one: the proofs use them through      *)
(* BEAL_PCI_CTX_ISO_PRICE, _CTX_EVAL_MK, _CTX_EVAL_COMAP, _CTX_EVAL_SUP,     *)
(* _CTX_ASSIGNS_MAP, _CTX_ASSIGNS_EXT. The file has no needs line for        *)
(* Beal/beal_cone.ml (it is loaded by the files below:                       *)
(* Beal/beal_probe_calculus_read_realization.ml has the line). Inputs:       *)
(* Beal/beal_probe_calculus_read_realization.ml; the proofs also use the     *)
(* two lemmas named above of Beal/beal_probe_calculus_raw_products.ml,       *)
(* which is loaded below it. An OCaml helper: beal_pci_read_model_asym_tac.  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 34 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_realization.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A rig is the pair (body,fee); beal_pci_rig_j is the same type for a       *)
(* series indexed by J (for beal_pci_read_pack)                              *)
new_type_abbrev("beal_pci_rig", `:(I->beal_body)#(I->real)`);;

new_type_abbrev("beal_pci_rig_j",
  type_subst [`:J`,`:I`] `:beal_pci_rig`);;

(* ------------------------------------------------------------------------- *)
(* Rigs.                                                                     *)
(* ------------------------------------------------------------------------- *)

let beal_pci_rig_body = new_definition
 `beal_pci_rig_body (r:beal_pci_rig) = FST r`;;

let beal_pci_rig_fee = new_definition
 `beal_pci_rig_fee (r:beal_pci_rig) = SND r`;;

(* The typing of a rig *)
let beal_pci_rig = new_definition
 `beal_pci_rig (u:(I)net) (L:I->beal_pm) (X:I->idx->bool) (B:I->beal_env)
              (r:beal_pci_rig) <=>
    (!i. FINITE (beal_cone_env_carrier (B i)) /\
         ~(beal_cone_env_carrier (B i) = {})) /\
    (!i. beal_cone_body (L i) (ixprod (X i) (beal_cone_env_carrier (B i)))
                        (beal_pci_rig_body r i)) /\
    eventually
     (\i. beal_cone_body_encodes (L i)
            (ixprod (X i) (beal_cone_env_carrier (B i)))
            (beal_pci_rig_body r i) ixsnd) u`;;

(* The run of a rig in a context *)
let beal_pci_ctx_run = new_definition
 `beal_pci_ctx_run (L:I->beal_pm) (X:I->idx->bool) (G:beal_pci_ctx)
                  (B:I->beal_env) (r:beal_pci_rig) (x:I->idx->idx) =
    ((\i. beal_cone_env_prod (beal_pci_ctx_env G i) (B i)),
     (\i. beal_cone_body_add (L i)
            (ixprod (beal_pci_ctx_car G i) (beal_cone_env_carrier (B i)))
            (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
               (ixprod (beal_pci_ctx_car G i) (beal_cone_env_carrier (B i)))
               (beal_pci_ctx_body G i) ixfst)
            (beal_cone_body_comap (L i)
               (ixprod (X i) (beal_cone_env_carrier (B i)))
               (ixprod (beal_pci_ctx_car G i) (beal_cone_env_carrier (B i)))
               (beal_pci_rig_body r i)
               (\p. ixpair (x i (ixfst p)) (ixsnd p)))))`;;

(* The rig r is a model of the reading R *)
let beal_pci_read_models = new_definition
 `beal_pci_read_models (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                      (B:I->beal_env) (R:beal_probe) (r:beal_pci_rig) <=>
    !G x. beal_pci_ctx u L G /\
          (!i c. c IN beal_pci_ctx_car G i
                 ==> x i c IN beal_cone_env_carrier (A i)) /\
          beal_pci_ctx_assigns u L G A x
          ==> beal_asym_eq u (beal_pci_ctx_eval u L G A R x)
                (\i. beal_pci_ctx_price L
                       (beal_pci_ctx_run L (\i. beal_cone_env_carrier (A i))
                                        G B r x) i -
                     beal_pci_ctx_price L G i - beal_pci_rig_fee r i)`;;

(* The basic rig of a family of bodies (a rig on the unit atoms) *)
let beal_pci_rig_basic = new_definition
 `beal_pci_rig_basic (L:I->beal_pm) (X:I->idx->bool) (b:I->beal_body) =
    ((\i. beal_cone_body_comap (L i) (X i) (ixprod (X i) {ixunit}) (b i)
                               ixfst),
     (\i:I. &0))`;;

(* The ticket of a request (a rig on the seed environments of its raw probe) *)
let beal_pci_rig_ticket = new_definition
 `beal_pci_rig_ticket (L:I->beal_pm) (X:I->idx->bool) (p:beal_pci_request) =
    ((\i. beal_cone_body_comap (L i)
            (ixprod (group_carrier (beal_pci_request_grp p i))
                    (beal_pci_raw_car (beal_pci_request_raw p) i))
            (ixprod (X i) (beal_pci_raw_car (beal_pci_request_raw p) i))
            (beal_pci_raw_body (beal_pci_request_raw p) i)
            (\z. ixpair (beal_pci_request_fun p i (ixfst z)) (ixsnd z))),
     beal_pci_ctx_price L
       (beal_pci_raw_seed L (beal_pci_request_grp p) (beal_pci_request_raw p)))`;;

(* The comap of a rig along f from the letters Z to the letters X *)
let beal_pci_rig_comap = new_definition
 `beal_pci_rig_comap (L:I->beal_pm) (X:I->idx->bool) (Z:I->idx->bool)
                    (B:I->beal_env) (r:beal_pci_rig) (f:I->idx->idx) =
    ((\i. beal_cone_body_comap (L i)
            (ixprod (X i) (beal_cone_env_carrier (B i)))
            (ixprod (Z i) (beal_cone_env_carrier (B i)))
            (beal_pci_rig_body r i)
            (\p. ixpair (f i (ixfst p)) (ixsnd p))),
     beal_pci_rig_fee r)`;;

(* The join of two rigs (a rig on the product environments) *)
let beal_pci_rig_join = new_definition
 `beal_pci_rig_join (L:I->beal_pm) (X:I->idx->bool) (B:I->beal_env)
                   (C:I->beal_env) (r:beal_pci_rig) (s:beal_pci_rig) =
    ((\i. beal_cone_body_add (L i)
            (ixprod (X i) (ixprod (beal_cone_env_carrier (B i))
                                  (beal_cone_env_carrier (C i))))
            (beal_cone_body_comap (L i)
               (ixprod (X i) (beal_cone_env_carrier (B i)))
               (ixprod (X i) (ixprod (beal_cone_env_carrier (B i))
                                     (beal_cone_env_carrier (C i))))
               (beal_pci_rig_body r i)
               (\p. ixpair (ixfst p) (ixfst (ixsnd p))))
            (beal_cone_body_comap (L i)
               (ixprod (X i) (beal_cone_env_carrier (C i)))
               (ixprod (X i) (ixprod (beal_cone_env_carrier (B i))
                                     (beal_cone_env_carrier (C i))))
               (beal_pci_rig_body s i)
               (\p. ixpair (ixfst p) (ixsnd (ixsnd p))))),
     (\i. beal_pci_rig_fee r i + beal_pci_rig_fee s i))`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding clauses of the run and of the four rigs, projections folded.    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_RUN_CLAUSES = prove
 (`!(L:I->beal_pm) X G B r x.
        beal_pci_ctx_env (beal_pci_ctx_run L X G B r x) =
        (\i. beal_cone_env_prod (beal_pci_ctx_env G i) (B i)) /\
        beal_pci_ctx_body (beal_pci_ctx_run L X G B r x) =
        (\i. beal_cone_body_add (L i)
               (ixprod (beal_pci_ctx_car G i) (beal_cone_env_carrier (B i)))
               (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
                  (ixprod (beal_pci_ctx_car G i) (beal_cone_env_carrier (B i)))
                  (beal_pci_ctx_body G i) ixfst)
               (beal_cone_body_comap (L i)
                  (ixprod (X i) (beal_cone_env_carrier (B i)))
                  (ixprod (beal_pci_ctx_car G i) (beal_cone_env_carrier (B i)))
                  (beal_pci_rig_body r i)
                  (\p. ixpair (x i (ixfst p)) (ixsnd p)))) /\
        beal_pci_ctx_car (beal_pci_ctx_run L X G B r x) =
        (\i. ixprod (beal_pci_ctx_car G i) (beal_cone_env_carrier (B i)))`,
  REWRITE_TAC[beal_pci_ctx_run; beal_pci_ctx_env; beal_pci_ctx_body;
              beal_pci_ctx_car; BEAL_CONE_ENV_PROD]);;

let BEAL_PCI_RIG_BASIC_CLAUSES = prove
 (`!(L:I->beal_pm) X b.
        beal_pci_rig_body (beal_pci_rig_basic L X b) =
        (\i. beal_cone_body_comap (L i) (X i) (ixprod (X i) {ixunit}) (b i)
                                  ixfst) /\
        beal_pci_rig_fee (beal_pci_rig_basic L X b) = (\i. &0)`,
  REWRITE_TAC[beal_pci_rig_basic; beal_pci_rig_body; beal_pci_rig_fee]);;

let BEAL_PCI_RIG_TICKET_CLAUSES = prove
 (`!(L:I->beal_pm) X p.
        beal_pci_rig_body (beal_pci_rig_ticket L X p) =
        (\i. beal_cone_body_comap (L i)
               (ixprod (group_carrier (beal_pci_request_grp p i))
                       (beal_pci_raw_car (beal_pci_request_raw p) i))
               (ixprod (X i) (beal_pci_raw_car (beal_pci_request_raw p) i))
               (beal_pci_raw_body (beal_pci_request_raw p) i)
               (\z. ixpair (beal_pci_request_fun p i (ixfst z)) (ixsnd z))) /\
        beal_pci_rig_fee (beal_pci_rig_ticket L X p) =
        beal_pci_ctx_price L
          (beal_pci_raw_seed L (beal_pci_request_grp p)
                             (beal_pci_request_raw p))`,
  REWRITE_TAC[beal_pci_rig_ticket; beal_pci_rig_body; beal_pci_rig_fee]);;

let BEAL_PCI_RIG_COMAP_CLAUSES = prove
 (`!(L:I->beal_pm) X Z B r f.
        beal_pci_rig_body (beal_pci_rig_comap L X Z B r f) =
        (\i. beal_cone_body_comap (L i)
               (ixprod (X i) (beal_cone_env_carrier (B i)))
               (ixprod (Z i) (beal_cone_env_carrier (B i)))
               (beal_pci_rig_body r i)
               (\p. ixpair (f i (ixfst p)) (ixsnd p))) /\
        beal_pci_rig_fee (beal_pci_rig_comap L X Z B r f) =
        beal_pci_rig_fee r`,
  REWRITE_TAC[beal_pci_rig_comap; beal_pci_rig_body; beal_pci_rig_fee]);;

let BEAL_PCI_RIG_JOIN_CLAUSES = prove
 (`!(L:I->beal_pm) X B C r s.
        beal_pci_rig_body (beal_pci_rig_join L X B C r s) =
        (\i. beal_cone_body_add (L i)
               (ixprod (X i) (ixprod (beal_cone_env_carrier (B i))
                                     (beal_cone_env_carrier (C i))))
               (beal_cone_body_comap (L i)
                  (ixprod (X i) (beal_cone_env_carrier (B i)))
                  (ixprod (X i) (ixprod (beal_cone_env_carrier (B i))
                                        (beal_cone_env_carrier (C i))))
                  (beal_pci_rig_body r i)
                  (\p. ixpair (ixfst p) (ixfst (ixsnd p))))
               (beal_cone_body_comap (L i)
                  (ixprod (X i) (beal_cone_env_carrier (C i)))
                  (ixprod (X i) (ixprod (beal_cone_env_carrier (B i))
                                        (beal_cone_env_carrier (C i))))
                  (beal_pci_rig_body s i)
                  (\p. ixpair (ixfst p) (ixsnd (ixsnd p))))) /\
        beal_pci_rig_fee (beal_pci_rig_join L X B C r s) =
        (\i. beal_pci_rig_fee r i + beal_pci_rig_fee s i)`,
  REWRITE_TAC[beal_pci_rig_join; beal_pci_rig_body; beal_pci_rig_fee]);;

(* ------------------------------------------------------------------------- *)
(* Typing of the constructions: the run is a context and the four rigs are   *)
(* rigs. That the letters X are finite and nonempty is the hypothesis on X   *)
(* of every statement with a rig on an arbitrary family.                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Proof tools of this file (OCaml helpers; the pattern of                   *)
(* Beal/beal_probe_calculus_read_product.ml, which this file does not load). *)
(* ------------------------------------------------------------------------- *)

(* Asymptotic linear arithmetic from the asymptotic relations among the      *)
(* assumptions, after rewriting them and the goal with rw and making bound   *)
(* variables canonical                                                       *)
let beal_pci_read_model_asym_tac (rw:thm list) : tactic =
  BEAL_ASYM_CANON_ARITH_TAC rw [];;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs: the conditions of a rig as one conjunction, and the *)
(* statements at one index behind the typing of the run and of the four rigs *)
(* (from the lemmas BEAL_CONE_BODY_ENCODES_... of                            *)
(* Beal/beal_cone_separation.ml).                                            *)
(* ------------------------------------------------------------------------- *)

(* The conditions of a rig as one conjunction (for STRIP_ASSUME_TAC o        *)
(* MATCH_MP, as BEAL_PCI_CTX_FACTS)                                          *)
let BEAL_PCI_READ_MODEL_RIG_FACTS = prove
 (`!(u:(I)net) (L:I->beal_pm) X B r.
        beal_pci_rig u L X B r
        ==> (!i. FINITE (beal_cone_env_carrier (B i))) /\
            (!i. ~(beal_cone_env_carrier (B i) = {})) /\
            (!i. beal_cone_body (L i)
                   (ixprod (X i) (beal_cone_env_carrier (B i)))
                   (beal_pci_rig_body r i)) /\
            eventually
             (\i. beal_cone_body_encodes (L i)
                    (ixprod (X i) (beal_cone_env_carrier (B i)))
                    (beal_pci_rig_body r i) ixsnd) u`,
  SIMP_TAC[beal_pci_rig]);;

(* A body on pairs with a one-point second component encodes that component  *)
(* (the relation of a view holds on its carrier only, RH_VIEW_REL_BOT)       *)
let BEAL_PCI_READ_MODEL_ENCODES_UNIT = prove
 (`!(M:beal_pm) C b.
        beal_cone_price_model M /\ FINITE C /\
        beal_cone_body M (ixprod C {ixunit}) b
        ==> beal_cone_body_encodes M (ixprod C {ixunit}) b ixsnd`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_body_encodes] THEN
  EXISTS_TAC `rh_view_bot (ixprod C {ixunit}):(real^2)view` THEN
  ASM_SMT_TAC[RH_VIEW_REL_BOT; BEAL_CONE_BODY_VIEW_BOT; BEAL_CONE_BODY_ADD_RZERO;
    TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_FINITE_IXPROD; FINITE_SING]);;

(* BEAL_CONE_BODY_ENCODES_COMAP along (c,y) |-> (x c,y), read on the second  *)
(* component                                                                 *)
let BEAL_PCI_READ_MODEL_ENCODES_COMAP_SND = prove
 (`!(M:beal_pm) X Y C b x.
        beal_cone_price_model M /\ FINITE X /\ FINITE C /\ FINITE Y /\
        beal_cone_body M (ixprod X Y) b /\
        beal_cone_body_encodes M (ixprod X Y) b ixsnd /\
        (!c. c IN C ==> x c IN X)
        ==> beal_cone_body_encodes M (ixprod C Y)
              (beal_cone_body_comap M (ixprod X Y) (ixprod C Y) b
                 (\p. ixpair (x (ixfst p)) (ixsnd p))) ixsnd`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:beal_pm`; `ixprod (X:idx->bool) Y`; `ixprod (C:idx->bool) Y`;
    `b:beal_body`; `ixsnd`;
    `\p. ixpair ((x:idx->idx) (ixfst p)) (ixsnd p)`]
   BEAL_CONE_BODY_ENCODES_COMAP) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FORALL_IN_IXPROD;
               TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; ETA_AX]);;

(* The body of a run is separating, at one index (from                       *)
(* BEAL_CONE_BODY_SEP_ENCODES_COMAP, BEAL_CONE_BODY_ENCODES_ADD_RIGHT,       *)
(* _ENCODES_ADD_LEFT and BEAL_PCI_SEP_PROD_LEMMA)                            *)
let BEAL_PCI_READ_MODEL_SEP_RUN = prove
 (`!(M:beal_pm) X Y C bG rb x.
        beal_cone_price_model M /\ FINITE X /\ FINITE C /\ FINITE Y /\
        beal_cone_body M C bG /\ beal_cone_body_sep M C bG /\
        beal_cone_body M (ixprod X Y) rb /\
        beal_cone_body_encodes M (ixprod X Y) rb ixsnd /\
        (!c. c IN C ==> x c IN X)
        ==> beal_cone_body_sep M (ixprod C Y)
              (beal_cone_body_add M (ixprod C Y)
                 (beal_cone_body_comap M C (ixprod C Y) bG ixfst)
                 (beal_cone_body_comap M (ixprod X Y) (ixprod C Y) rb
                    (\p. ixpair (x (ixfst p)) (ixsnd p))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_body (M:beal_pm) (ixprod C Y)
      (beal_cone_body_comap M C (ixprod C Y) bG ixfst) /\
    beal_cone_body M (ixprod C Y)
      (beal_cone_body_comap M (ixprod X Y) (ixprod C Y) rb
         (\p. ixpair ((x:idx->idx) (ixfst p)) (ixsnd p)))`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_SEP_PROD_LEMMA THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_ENCODES_ADD_RIGHT;
    TR_BASIC_FINITE_IXPROD; BEAL_CONE_BODY_SEP_ENCODES_COMAP;
    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; BEAL_CONE_BODY_ENCODES_ADD_LEFT;
    BEAL_PCI_READ_MODEL_ENCODES_COMAP_SND]);;

(* The encoding condition of the join of two rigs at one index (from         *)
(* BEAL_CONE_BODY_ENCODES_COMAP, _ENCODES_ADD_RIGHT, _ENCODES_ADD_LEFT,      *)
(* _ENCODES_PAIR)                                                            *)
let BEAL_PCI_READ_MODEL_ENCODES_JOIN = prove
 (`!(M:beal_pm) X Y Z rb sb.
        beal_cone_price_model M /\ FINITE X /\ FINITE Y /\ FINITE Z /\
        beal_cone_body M (ixprod X Y) rb /\ beal_cone_body M (ixprod X Z) sb /\
        beal_cone_body_encodes M (ixprod X Y) rb ixsnd /\
        beal_cone_body_encodes M (ixprod X Z) sb ixsnd
        ==> beal_cone_body_encodes M (ixprod X (ixprod Y Z))
              (beal_cone_body_add M (ixprod X (ixprod Y Z))
                 (beal_cone_body_comap M (ixprod X Y) (ixprod X (ixprod Y Z))
                    rb (\p. ixpair (ixfst p) (ixfst (ixsnd p))))
                 (beal_cone_body_comap M (ixprod X Z) (ixprod X (ixprod Y Z))
                    sb (\p. ixpair (ixfst p) (ixsnd (ixsnd p)))))
              ixsnd`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!p. p IN ixprod X (ixprod Y Z)
         ==> ixpair (ixfst p) (ixfst (ixsnd p)) IN ixprod X Y) /\
    (!p. p IN ixprod X (ixprod Y Z)
         ==> ixpair (ixfst p) (ixsnd (ixsnd p)) IN ixprod X Z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`M:beal_pm`; `ixprod X (ixprod Y Z)`;
    `beal_cone_body_add (M:beal_pm) (ixprod X (ixprod Y Z))
       (beal_cone_body_comap M (ixprod X Y) (ixprod X (ixprod Y Z))
          rb (\p. ixpair (ixfst p) (ixfst (ixsnd p))))
       (beal_cone_body_comap M (ixprod X Z) (ixprod X (ixprod Y Z))
          sb (\p. ixpair (ixfst p) (ixsnd (ixsnd p))))`;
    `\p:idx. ixfst (ixsnd p),ixsnd (ixsnd p)`; `ixsnd`]
   BEAL_CONE_BODY_ENCODES_MONO) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_ENCODES_PAIR THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP;
      TR_BASIC_FINITE_IXPROD] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_BODY_ENCODES_ADD_RIGHT THEN
      ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP; TR_BASIC_FINITE_IXPROD] THEN
      MP_TAC(ISPECL
       [`M:beal_pm`; `ixprod (X:idx->bool) Y`; `ixprod X (ixprod Y Z)`;
        `rb:beal_body`; `ixsnd`; `\p. ixpair (ixfst p) (ixfst (ixsnd p))`]
       BEAL_CONE_BODY_ENCODES_COMAP) THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_FINITE_IXPROD];
      MATCH_MP_TAC BEAL_CONE_BODY_ENCODES_ADD_LEFT THEN
      ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP; TR_BASIC_FINITE_IXPROD] THEN
      MP_TAC(ISPECL
       [`M:beal_pm`; `ixprod (X:idx->bool) Z`; `ixprod X (ixprod Y Z)`;
        `sb:beal_body`; `ixsnd`; `\p. ixpair (ixfst p) (ixsnd (ixsnd p))`]
       BEAL_CONE_BODY_ENCODES_COMAP) THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_FINITE_IXPROD]];
    ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND]]);;

(* The run of a rig in a context is a context on the pairs *)
let BEAL_PCI_CTX_RUN = prove
 (`!(u:(I)net) (L:I->beal_pm) X G B r x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. FINITE (X i) /\ ~(X i = {})) /\ beal_pci_rig u L X B r /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i)
        ==> beal_pci_ctx u L (beal_pci_ctx_run L X G B r x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_READ_MODEL_RIG_FACTS) THEN
  REWRITE_TAC[beal_pci_ctx; BEAL_PCI_CTX_RUN_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SIMP_TAC[BEAL_PCI_READ_MODEL_SEP_RUN]]);;

let BEAL_PCI_RIG_BASIC = prove
 (`!(u:(I)net) (L:I->beal_pm) X b.
        beal_pc_series (u,L) /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i. beal_cone_body (L i) (X i) (b i))
        ==> beal_pci_rig u L X
              (\i. beal_cone_env_atom beal_cone_sector_default {ixunit})
              (beal_pci_rig_basic L X b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[beal_pci_rig; BEAL_PCI_RIG_BASIC_CLAUSES; BEAL_CONE_ENV_ATOM;
              FINITE_SING; NOT_INSERT_EMPTY] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PCI_READ_MODEL_ENCODES_UNIT]]);;

let BEAL_PCI_RIG_TICKET = prove
 (`!(u:(I)net) (L:I->beal_pm) X p.
        beal_pc_series (u,L) /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        beal_pci_request u L X p
        ==> beal_pci_rig u L X (beal_pci_raw_env (beal_pci_request_raw p))
                         (beal_pci_rig_ticket L X p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM; beal_pci_request] THEN
  STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_REWRITE_TAC[beal_pci_rig; BEAL_PCI_RIG_TICKET_CLAUSES] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    DISCH_TAC THEN BEAL_PCI_EVENTUALLY_TAC THEN
    ASM_SIMP_TAC[BEAL_PCI_ENCODES_COMAP_SND_LEMMA]]);;

let BEAL_PCI_RIG_JOIN = prove
 (`!(u:(I)net) (L:I->beal_pm) X B C r s.
        beal_pc_series (u,L) /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        beal_pci_rig u L X B r /\ beal_pci_rig u L X C s
        ==> beal_pci_rig u L X (\i. beal_cone_env_prod (B i) (C i))
                         (beal_pci_rig_join L X B C r s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PCI_READ_MODEL_RIG_FACTS)) THEN
  REWRITE_TAC[beal_pci_rig; BEAL_PCI_RIG_JOIN_CLAUSES; BEAL_CONE_ENV_PROD] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_PCI_READ_MODEL_ENCODES_JOIN]]);;

(* ------------------------------------------------------------------------- *)
(* The run of a rig and the models of a reading.                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_RUN_EXT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G B r x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. FINITE (X i) /\ ~(X i = {})) /\ beal_pci_rig u L X B r /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i)
        ==> beal_pci_ctx_ext u L G (beal_pci_ctx_run L X G B r x) (\i. ixfst)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_READ_MODEL_RIG_FACTS) THEN
  REWRITE_TAC[beal_pci_ctx_ext; beal_pci_ctx_local;
              BEAL_PCI_CTX_RUN_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [BEAL_PC_TYPING_TAC[];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[BEAL_CONE_ENV_LOCAL_FST];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
    EXISTS_TAC
     `beal_cone_body_comap ((L:I->beal_pm) i)
        (ixprod (X i) (beal_cone_env_carrier ((B:I->beal_env) i)))
        (ixprod (beal_pci_ctx_car (G:beal_pci_ctx) i)
                (beal_cone_env_carrier (B i)))
        (beal_pci_rig_body (r:beal_pci_rig) i)
        (\p. ixpair ((x:I->idx->idx) i (ixfst p)) (ixsnd p))` THEN
    CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; BEAL_PC_BODY_TAC[]]]);;

let BEAL_PCI_CTX_RUN_TICKET = prove
 (`!(u:(I)net) (L:I->beal_pm) X G p x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_request u L X p /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i)
        ==> beal_pci_ctx_run L X G (beal_pci_raw_env (beal_pci_request_raw p))
                             (beal_pci_rig_ticket L X p) x =
            beal_pci_ctx_request L G p x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_request] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  ASM_REWRITE_TAC[BEAL_PCI_CTX_EQ; beal_pci_ctx_request;
                  BEAL_PCI_CTX_RUN_CLAUSES; BEAL_PCI_CTX_ATT_CLAUSES;
                  BEAL_PCI_RIG_TICKET_CLAUSES] THEN
  ABS_TAC THEN BEAL_PC_BODY_TAC[]);;

(* The run of a rig and the context of a request commute, along              *)
(* beal_pci_swap3 ((d,p),y) |-> ((d,y),p)                                    *)
let BEAL_PCI_CTX_RUN_SWAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X G B r p x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. FINITE (X i) /\ ~(X i = {})) /\ beal_pci_rig u L X B r /\
        beal_pci_request u L X p /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i)
        ==> beal_pci_ctx_iso u L
              (beal_pci_ctx_request L (beal_pci_ctx_run L X G B r x) p
                 (\i z. x i (ixfst z)))
              (beal_pci_ctx_run L X (beal_pci_ctx_request L G p x) B r
                 (\i z. x i (ixfst z)))
              (\i. beal_pci_swap3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_REQUEST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->idx->bool`;
    `beal_pci_ctx_run (L:I->beal_pm) X G B r x`;
    `p:beal_pci_request`; `\(i:I) (z:idx). (x:I->idx->idx) i (ixfst z)`]
   BEAL_PCI_CTX_REQUEST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_PCI_CTX_RUN_CLAUSES] THEN REPEAT GEN_TAC THEN
    BEAL_PC_TYPING_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_RUN_CLAUSES;
    beal_pci_ctx_request; BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_BIJ_SWAP3] THEN
  UNDISCH_TAC `beal_pci_request (u:(I)net) (L:I->beal_pm) X p` THEN
  REWRITE_TAC[beal_pci_request] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_AND_THM]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_READ_MODEL_RIG_FACTS) THEN
  CONJ_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  REWRITE_TAC[BEAL_PCI_ENV_IS_ISO_SWAP3] THEN
  X_GEN_TAC `i:I` THEN BEAL_PC_BODY_TAC[beal_pci_swap3]);;

(* The run of a join is the run of the second rig in the run of the first,   *)
(* along the reassociation ((d,y),z) |-> (d,(y,z))                           *)
let BEAL_PCI_CTX_RUN_JOIN = prove
 (`!(u:(I)net) (L:I->beal_pm) X G B C r s x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. FINITE (X i) /\ ~(X i = {})) /\
        beal_pci_rig u L X B r /\ beal_pci_rig u L X C s /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i)
        ==> beal_pci_ctx_iso u L
              (beal_pci_ctx_run L X G (\i. beal_cone_env_prod (B i) (C i))
                 (beal_pci_rig_join L X B C r s) x)
              (beal_pci_ctx_run L X (beal_pci_ctx_run L X G B r x) C s
                 (\i z. x i (ixfst z)))
              (\i p. ixpair (ixfst (ixfst p))
                            (ixpair (ixsnd (ixfst p)) (ixsnd p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PCI_READ_MODEL_RIG_FACTS)) THEN
  REWRITE_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_RUN_CLAUSES;
              BEAL_PCI_RIG_JOIN_CLAUSES; BEAL_CONE_ENV_PROD;
              BEAL_PCI_BIJ_PROD_ASSOC] THEN
  CONJ_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  REWRITE_TAC[BEAL_PCI_ENV_IS_ISO_PROD_ASSOC] THEN
  X_GEN_TAC `i:I` THEN BEAL_PC_BODY_TAC[]);;

let BEAL_PCI_CTX_FREE_RUN = prove
 (`!(u:(I)net) (L:I->beal_pm) X G B b r x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        beal_pci_ctx_free u L G b /\ beal_pci_rig u L X B r /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i)
        ==> beal_asym_eq u
              (beal_pci_ctx_price L
                 (beal_pci_ctx_run L X (beal_pci_ctx_more L G b) B r x))
              (beal_pci_ctx_price L (beal_pci_ctx_run L X G B r x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_RUN_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the run of beal_pci_ctx_more L G b is beal_pci_ctx_more of the run of   *)
  (* G, with b pulled back along ixfst                                       *)
  SUBGOAL_THEN
   `beal_pci_ctx_run (L:I->beal_pm) X (beal_pci_ctx_more L G b) B r x =
    beal_pci_ctx_more L (beal_pci_ctx_run L X G B r x)
      (\i. beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
             (beal_pci_ctx_car (beal_pci_ctx_run L X G B r x) i) (b i) ixfst)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `beal_pci_ctx (u:(I)net) (L:I->beal_pm) G` THEN
    UNDISCH_TAC `beal_pci_rig (u:(I)net) (L:I->beal_pm) X B r` THEN
    UNDISCH_TAC `beal_pc_series ((u:(I)net),(L:I->beal_pm))` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let h,_ = strip_comb(concl th) in
      is_const h && mem (fst(dest_const h))
        ["beal_pci_ctx"; "beal_pci_ctx_ext"; "beal_pci_ctx_free"]))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FORALL_AND_THM]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
    REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_READ_MODEL_RIG_FACTS) THEN
    REWRITE_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_RUN_CLAUSES;
                BEAL_PCI_CTX_MORE_CLAUSES] THEN
    ABS_TAC THEN BEAL_PC_BODY_TAC[];
    ASM_SMT_TAC[beal_pci_ctx_free]]);;

let BEAL_PCI_READ_MODELS_BASIC = prove
 (`!(u:(I)net) (L:I->beal_pm) A R b.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i))
        ==> (beal_pci_read_models u L A
               (\i. beal_cone_env_atom beal_cone_sector_default {ixunit}) R
               (beal_pci_rig_basic L (\i. beal_cone_env_carrier (A i)) b) <=>
             beal_pci_read_realizes u L A R b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_pc_envs] o
              MATCH_MP BEAL_PCI_READ_ENVS) THEN
  REWRITE_TAC[beal_pci_read_models; beal_pci_read_realizes] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `G:beal_pci_ctx` THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:I->idx->idx` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> q')) ==> ((p ==> q) <=> (p ==> q'))`) THEN
  STRIP_TAC THEN
  (* G with one more body, b pulled back along x, is isomorphic to the run   *)
  (* of the basic rig (along ixfst), so the two prices agree                 *)
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_price (L:I->beal_pm)
         (beal_pci_ctx_run L (\i. beal_cone_env_carrier (A i)) G
            (\i. beal_cone_env_atom beal_cone_sector_default {ixunit})
            (beal_pci_rig_basic L (\i. beal_cone_env_carrier (A i)) b) x))
      (beal_pci_ctx_price L
         (beal_pci_ctx_more L G
            (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
                   (beal_pci_ctx_car G i) (b i) (x i))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_ISO_PRICE THEN EXISTS_TAC `\i:I. ixfst` THEN
    BEAL_PCI_FACTS_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FORALL_AND_THM]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PCI_CTX_MORE THEN ASM_SIMP_TAC[] THEN
      GEN_TAC THEN BEAL_PC_TYPING_TAC[];
      MATCH_MP_TAC BEAL_PCI_CTX_RUN THEN ASM_SIMP_TAC[BEAL_PCI_RIG_BASIC];
      REWRITE_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_RUN_CLAUSES;
                  BEAL_PCI_CTX_MORE_CLAUSES; BEAL_PCI_RIG_BASIC_CLAUSES;
                  BEAL_CONE_ENV_ATOM; BEAL_PCI_BIJ_PROD_UNIT] THEN
      CONJ_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
      REWRITE_TAC[BEAL_PCI_ENV_IS_ISO_PROD_UNIT] THEN
      X_GEN_TAC `i:I` THEN BEAL_PC_BODY_TAC[]];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THEN
  beal_pci_read_model_asym_tac [BEAL_PCI_RIG_BASIC_CLAUSES]);;

let BEAL_PCI_READ_MODELS_TICKET = prove
 (`!(u:(I)net) (L:I->beal_pm) A p.
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p
        ==> beal_pci_read_models u L A
              (beal_pci_raw_env (beal_pci_request_raw p))
              (beal_pci_read_mk u L A p)
              (beal_pci_rig_ticket L (\i. beal_cone_env_carrier (A i)) p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_models] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_EVAL_MK) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_RUN_TICKET; beal_pci_ctx_charge; beal_pci_ctx_inc;
    beal_pci_ctx_request; BEAL_PCI_RIG_TICKET_CLAUSES]);;

let BEAL_PCI_READ_MODELS_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) A B C R r f.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\ beal_pc_envs C /\
        beal_pci_rig u L (\i. beal_cone_env_carrier (A i)) B r /\
        (!i z. z IN beal_cone_env_carrier (C i)
               ==> f i z IN beal_cone_env_carrier (A i)) /\
        beal_pci_read_models u L A B R r /\
        eventually (\i. beal_cone_env_local (C i) (A i) (f i)) u
        ==> beal_pci_read_models u L C B (beal_pci_read_comap u L A C R f)
              (beal_pci_rig_comap L (\i. beal_cone_env_carrier (A i))
                 (\i. beal_cone_env_carrier (C i)) B r f)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [beal_pci_read_models] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `C:I->beal_env`;
    `A:I->beal_env`; `R:beal_probe`; `f:I->idx->idx`; `x:I->idx->idx`]
   BEAL_PCI_CTX_EVAL_COMAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `C:I->beal_env`;
    `A:I->beal_env`; `x:I->idx->idx`; `f:I->idx->idx`]
   BEAL_PCI_CTX_ASSIGNS_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`G:beal_pci_ctx`; `\(i:I) (z:idx). (f:I->idx->idx) i ((x:I->idx->idx) i z)`] o
   GEN_REWRITE_RULE I [beal_pci_read_models]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  (* the run of the pulled back rig is the run along f o x *)
  SUBGOAL_THEN
   `beal_pci_ctx_run (L:I->beal_pm) (\i. beal_cone_env_carrier (C i)) G B
      (beal_pci_rig_comap L (\i. beal_cone_env_carrier (A i))
         (\i. beal_cone_env_carrier (C i)) B r f) x =
    beal_pci_ctx_run L (\i. beal_cone_env_carrier (A i)) G B r
      (\i z. f i (x i z))`
  SUBST1_TAC THENL
   [BEAL_PCI_FACTS_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_READ_MODEL_RIG_FACTS) THEN
    REWRITE_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_RUN_CLAUSES;
                BEAL_PCI_RIG_COMAP_CLAUSES] THEN
    ABS_TAC THEN BEAL_PC_BODY_TAC[];
    ALL_TAC] THEN
  beal_pci_read_model_asym_tac [BEAL_PCI_RIG_COMAP_CLAUSES]);;

(* Telescope with a rig *)
let BEAL_PCI_READ_MODELS_EVAL_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A B G R S r x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_rig u L (\i. beal_cone_env_carrier (A i)) B r /\
        beal_pci_read_models u L A B R r /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L G A (beal_pci_read_sup u L A R S) x)
              (\i. beal_pci_ctx_eval u L G A R x i +
                   beal_pci_ctx_eval u L
                     (beal_pci_ctx_run L (\i. beal_cone_env_carrier (A i))
                                       G B r x)
                     A S (\i z. x i (ixfst z)) i)`,
  let ss = vsubst
   [`beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A S`,`p:beal_pci_request`;
    `\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`,`XA:I->idx->bool`] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_pc_envs] o
              MATCH_MP BEAL_PCI_READ_ENVS) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `S:beal_probe`]
                BEAL_PCI_READ_REP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* BEAL_PCI_READ_SUP_SYM, then BEAL_PCI_CTX_EVAL_SUP *)
  MP_TAC(SPEC_ALL BEAL_PCI_READ_SUP_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `S:beal_probe`; `R:beal_probe`; `x:I->idx->idx`] BEAL_PCI_CTX_EVAL_SUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the model hypothesis at G, x and at the request context of the          *)
  (* representative of S                                                     *)
  FIRST_ASSUM(MP_TAC o SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`] o
   GEN_REWRITE_RULE I [beal_pci_read_models]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `p:beal_pci_request`; `x:I->idx->idx`])
   BEAL_PCI_EVALUATION_REQUEST_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL (map ss
   [`beal_pci_ctx_request (L:I->beal_pm) G p x`;
    `\(i:I) (z:idx). (x:I->idx->idx) i (ixfst z)`]) o
   GEN_REWRITE_RULE I [beal_pci_read_models]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the price equation of the isomorphism BEAL_PCI_CTX_RUN_SWAP *)
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `XA:I->idx->bool`; `G:beal_pci_ctx`;
    `B:I->beal_env`; `r:beal_pci_rig`; `x:I->idx->idx`]) BEAL_PCI_CTX_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `XA:I->idx->bool`;
    `beal_pci_ctx_request (L:I->beal_pm) G p x`;
    `B:I->beal_env`; `r:beal_pci_rig`;
    `\(i:I) (z:idx). (x:I->idx->idx) i (ixfst z)`]) BEAL_PCI_CTX_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `XA:I->idx->bool`;
    `beal_pci_ctx_run (L:I->beal_pm) XA G B r x`;
    `p:beal_pci_request`; `\(i:I) (z:idx). (x:I->idx->idx) i (ixfst z)`])
   BEAL_PCI_CTX_REQUEST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_PCI_CTX_RUN_CLAUSES] THEN REPEAT GEN_TAC THEN
    BEAL_PC_TYPING_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `XA:I->idx->bool`; `G:beal_pci_ctx`;
    `B:I->beal_env`; `r:beal_pci_rig`; `p:beal_pci_request`;
    `x:I->idx->idx`]) BEAL_PCI_CTX_RUN_SWAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_PCI_CTX_ISO_PRICE_OF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  beal_pci_read_model_asym_tac
   [beal_pci_ctx_eval; beal_pci_ctx_charge; beal_pci_ctx_inc;
    beal_pci_ctx_request]);;

let BEAL_PCI_READ_MODELS_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A B C R S r s.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_rig u L (\i. beal_cone_env_carrier (A i)) B r /\
        beal_pci_rig u L (\i. beal_cone_env_carrier (A i)) C s /\
        beal_pci_read_models u L A B R r /\ beal_pci_read_models u L A C S s
        ==> beal_pci_read_models u L A (\i. beal_cone_env_prod (B i) (C i))
              (beal_pci_read_sup u L A R S)
              (beal_pci_rig_join L (\i. beal_cone_env_carrier (A i)) B C r s)`,
  let ss = vsubst
   [`\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`,`XA:I->idx->bool`] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_pc_envs] o
              MATCH_MP BEAL_PCI_READ_ENVS) THEN
  GEN_REWRITE_TAC I [beal_pci_read_models] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* BEAL_PCI_READ_MODELS_EVAL_SUP, and the model hypothesis of r at G, x *)
  MP_TAC(SPEC_ALL BEAL_PCI_READ_MODELS_EVAL_SUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  UNDISCH_TAC
   `beal_pci_read_models (u:(I)net) (L:I->beal_pm) A B R r` THEN
  GEN_REWRITE_TAC LAND_CONV [beal_pci_read_models] THEN
  DISCH_THEN(MP_TAC o SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the model hypothesis of s at the run of r (BEAL_PCI_CTX_RUN_EXT,        *)
  (* BEAL_PCI_CTX_ASSIGNS_EXT)                                               *)
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `XA:I->idx->bool`; `G:beal_pci_ctx`;
    `B:I->beal_env`; `r:beal_pci_rig`; `x:I->idx->idx`]) BEAL_PCI_CTX_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `XA:I->idx->bool`; `G:beal_pci_ctx`;
    `B:I->beal_env`; `r:beal_pci_rig`; `x:I->idx->idx`])
   BEAL_PCI_CTX_RUN_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `beal_pci_ctx_run (L:I->beal_pm) XA G B r x`; `A:I->beal_env`;
    `x:I->idx->idx`; `\i:I. ixfst`]) BEAL_PCI_CTX_ASSIGNS_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN (ss
   `!i c. c IN beal_pci_ctx_car (beal_pci_ctx_run (L:I->beal_pm) XA G B r x) i
          ==> (x:I->idx->idx) i (ixfst c) IN
              beal_cone_env_carrier ((A:I->beal_env) i)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_PCI_CTX_RUN_CLAUSES] THEN REPEAT GEN_TAC THEN
    BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `beal_pci_read_models (u:(I)net) (L:I->beal_pm) A C S s` THEN
  GEN_REWRITE_TAC LAND_CONV [beal_pci_read_models] THEN
  DISCH_THEN(MP_TAC o SPECL (map ss
   [`beal_pci_ctx_run (L:I->beal_pm) XA G B r x`;
    `\(i:I) (z:idx). (x:I->idx->idx) i (ixfst z)`])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the price equation of the isomorphism BEAL_PCI_CTX_RUN_JOIN *)
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `XA:I->idx->bool`; `B:I->beal_env`;
    `C:I->beal_env`; `r:beal_pci_rig`; `s:beal_pci_rig`]) BEAL_PCI_RIG_JOIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `XA:I->idx->bool`; `G:beal_pci_ctx`;
    `\i:I. beal_cone_env_prod ((B:I->beal_env) i) ((C:I->beal_env) i)`;
    `beal_pci_rig_join (L:I->beal_pm) XA B C r s`; `x:I->idx->idx`])
   BEAL_PCI_CTX_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `XA:I->idx->bool`;
    `beal_pci_ctx_run (L:I->beal_pm) XA G B r x`;
    `C:I->beal_env`; `s:beal_pci_rig`;
    `\(i:I) (z:idx). (x:I->idx->idx) i (ixfst z)`]) BEAL_PCI_CTX_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `XA:I->idx->bool`; `G:beal_pci_ctx`;
    `B:I->beal_env`; `C:I->beal_env`; `r:beal_pci_rig`; `s:beal_pci_rig`;
    `x:I->idx->idx`]) BEAL_PCI_CTX_RUN_JOIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_PCI_CTX_ISO_PRICE_OF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  beal_pci_read_model_asym_tac [BEAL_PCI_RIG_JOIN_CLAUSES]);;

type_invention_error := false;;
