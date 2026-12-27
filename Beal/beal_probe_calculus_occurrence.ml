(* ========================================================================= *)
(* Occurrence of a raw probe in a context and universal supply: the shear    *)
(* equivalence, additivity of supplies.                                      *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - beal_pci_shear_equiv V f is the shear on codes, p |-> (p.1, f p.1 +     *)
(* p.2) in the group V. That it is a bijection of ixprod U (group_carrier    *)
(* V), with the shear along -f as its inverse, is BEAL_PCI_BIJ_SHEAR_EQUIV.  *)
(* - The statements: as in Beal/beal_probe_calculus_attachment.ml            *)
(* (P:beal_pci_raw with beal_pci_raw u L X P; maps x typed on the carrier of *)
(* the context; increments are sequences, their equations beal_asym_eq u).   *)
(* The sum x + x' and the negative -x of maps into the groups X i are \i c.  *)
(* group_mul (X i) (x i c) (x' i c) and \i c. group_inv (X i) (x i c).       *)
(* - In BEAL_PCI_CTX_FREE_VALID X is a family of finite abelian groups       *)
(* (beal_pc_groups X) and b a family of bodies on its carriers with          *)
(* beal_pc_valid (u,L) X b; the hypothesis that the body of the context is   *)
(* d + .. for some d has the typing of d (a body on the carrier) inside the  *)
(* existential.                                                              *)
(* - In BEAL_PCI_CTX_PRICE_EQ_ON the two hypotheses beal_pci_fle u L are on  *)
(* the carriers of the second context and the equivalence is e with !i. BIJ  *)
(* (e i) (carrier of H) (carrier of G).                                      *)
(* - BEAL_PCI_IS_ISO_SHEAR_EQUIV: the group is V:(idx)group; the statement   *)
(* is proved here for every group V (commutativity is not used) and for      *)
(* every f with beal_cone_env_local A B f (which gives the typing of f on    *)
(* the carrier).                                                             *)
(*                                                                           *)
(* The cost laws. No statement mentions them; the proofs use them through    *)
(* theorems of other files only: BEAL_PCI_CTX_PRICE_LE_OF_FLE of             *)
(* Beal/beal_probe_calculus_frames.ml (BEAL_CONE_BODY_FRAME_LE_COST of       *)
(* Beal/beal_cone_limit.ml) and BEAL_PCI_CTX_PRICE_LE_MORE of                *)
(* Beal/beal_probe_calculus_free_probes.ml in BEAL_PCI_CTX_FREE_VALID,       *)
(* BEAL_PCI_CTX_ISO_PRICE of Beal/beal_probe_calculus_context.ml             *)
(* (BEAL_CONE_COSTS_COST_ISO) and BEAL_PCI_CTX_PRICE_LE_OF_FLE in            *)
(* BEAL_PCI_CTX_PRICE_EQ_ON, the others through these two and through        *)
(* theorems of Beal/beal_probe_calculus_attachment.ml (increments) and       *)
(* Beal/beal_probe_calculus_free_probes.ml. The file has the needs line of   *)
(* Beal/beal_cone.ml, which Beal/beal_probe_calculus_free_probes.ml loads    *)
(* anyway; no load cycle arises (the cone files do not load probe files).    *)
(*                                                                           *)
(* Proofs. In BEAL_PCI_CTX_OCCURS_INC_ADD the two body identities of the     *)
(* shear are proved by BEAL_PC_BODY_TAC of                                   *)
(* Beal/beal_probe_calculus_support.ml with the definition of                *)
(* beal_pci_shear_equiv as a rewrite rule.                                   *)
(* Inputs: Beal/beal_probe_calculus_attachment.ml and the cost laws          *)
(* (Beal/beal_cone.ml).                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_attachment.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* U x V = U x V, p |-> (p.1, f p.1 + p.2) *)
let beal_pci_shear_equiv = new_definition
 `beal_pci_shear_equiv (V:(idx)group) (f:idx->idx) (p:idx) =
    ixpair (ixfst p) (group_mul V (f (ixfst p)) (ixsnd p))`;;

(* ------------------------------------------------------------------------- *)
(* The shear of U x V along a map U -> V.                                    *)
(* ------------------------------------------------------------------------- *)

(* The shear is a bijection of U x V, with inverse the shear along -f *)
let BEAL_PCI_BIJ_SHEAR_EQUIV = prove
 (`!U (V:(idx)group) f.
        (!a. a IN U ==> f a IN group_carrier V)
        ==> BIJ (beal_pci_shear_equiv V f)
                (ixprod U (group_carrier V)) (ixprod U (group_carrier V)) /\
            (!p. p IN ixprod U (group_carrier V)
                 ==> beal_pci_shear_equiv V (\a. group_inv V (f a))
                       (beal_pci_shear_equiv V f p) = p) /\
            (!p. p IN ixprod U (group_carrier V)
                 ==> beal_pci_shear_equiv V f
                       (beal_pci_shear_equiv V (\a. group_inv V (f a)) p) =
                     p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!p. p IN ixprod U (group_carrier V)
         ==> beal_pci_shear_equiv (V:(idx)group) f p IN
             ixprod U (group_carrier V)) /\
    (!p. p IN ixprod U (group_carrier V)
         ==> beal_pci_shear_equiv V (\a. group_inv V (f a)) p IN
             ixprod U (group_carrier V)) /\
    (!p. p IN ixprod U (group_carrier V)
         ==> beal_pci_shear_equiv V (\a. group_inv V (f a))
               (beal_pci_shear_equiv V f p) = p) /\
    (!p. p IN ixprod U (group_carrier V)
         ==> beal_pci_shear_equiv V f
               (beal_pci_shear_equiv V (\a. group_inv V (f a)) p) = p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; beal_pci_shear_equiv;
      TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; GROUP_MUL; GROUP_INV;
      GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ASM_REWRITE_TAC[BIJ; INJ; SURJ] THEN ASM_MESON_TAC[]]);;

let BEAL_PCI_IS_ISO_SHEAR_EQUIV = prove
 (`!A B (V:(idx)group) f.
        beal_pci_additive_env V B /\ beal_cone_env_local A B f
        ==> beal_cone_env_is_iso (beal_cone_env_prod A B)
                                 (beal_cone_env_prod A B)
                                 (beal_pci_shear_equiv V f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_additive_env] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN beal_cone_env_carrier A ==> (f:idx->idx) a IN group_carrier V`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_env_local; BEAL_CONE_ENV_REL_REFL;
     BEAL_CONE_ENV_REL_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_BIJ_SHEAR_EQUIV; beal_cone_env_is_iso;
    BEAL_CONE_ENV_PROD; beal_pci_shear_equiv; TR_BASIC_IXPAIR;
    beal_cone_env_local]);;

(* ------------------------------------------------------------------------- *)
(* Contexts: a valid body is free once present; occurrence gives supply;     *)
(* additivity of supply.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_CTX_FREE_VALID = prove
 (`!(u:(I)net) (L:I->beal_pm) X G b x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pc_valid (u,L) X b /\
        eventually
          (\i. ?d. beal_cone_body (L i) (beal_pci_ctx_car G i) d /\
                   beal_pci_ctx_body G i =
                   beal_cone_body_add (L i) (beal_pci_ctx_car G i) d
                     (beal_cone_body_comap (L i) (group_carrier (X i))
                        (beal_pci_ctx_car G i) (b i) (x i))) u
        ==> beal_pci_ctx_free u L G
              (\i. beal_cone_body_comap (L i) (group_carrier (X i))
                     (beal_pci_ctx_car G i) (b i) (x i))`,
  let comap_of = ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c /\ d /\ e ==> f <=> e ==> a /\ b /\ c /\ d ==> f`]
    BEAL_PCI_FLE_COMAP in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_pci_ctx_free] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_ctx_ext]) THEN
  SUBGOAL_THEN
   `!i. beal_cone_body ((L:I->beal_pm) i)
          (beal_pci_ctx_car (H:beal_pci_ctx) i)
          (beal_cone_body_comap (L i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
             (beal_pci_ctx_car H i)
             (beal_cone_body_comap (L i) (group_carrier ((X:I->(idx)group) i))
                (beal_pci_ctx_car G i) (b i) ((x:I->idx->idx) i))
             ((f:I->idx->idx) i))`
  ASSUME_TAC THENL [GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[beal_asym_eq] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC BEAL_PCI_CTX_PRICE_LE_MORE THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC BEAL_PCI_CTX_PRICE_LE_OF_FLE THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_MORE_CLAUSES] THEN
  SUBGOAL_THEN
   `beal_pci_fle (u:(I)net) (L:I->beal_pm) (beal_pci_ctx_car (H:beal_pci_ctx))
      (\i. beal_cone_body_comap (L i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
             (beal_pci_ctx_car H i)
             (beal_cone_body_comap (L i) (group_carrier ((X:I->(idx)group) i))
                (beal_pci_ctx_car G i)
                (beal_cone_body_add (L i) (group_carrier (X i)) (b i) (b i))
                ((x:I->idx->idx) i))
             ((f:I->idx->idx) i))
      (\i. beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
             (beal_pci_ctx_car H i)
             (beal_cone_body_comap (L i) (group_carrier (X i))
                (beal_pci_ctx_car G i) (b i) (x i))
             (f i))`
  MP_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_PCI_WEAK_IDEM) THEN ASM_SIMP_TAC[BEAL_PCI_WEAK] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`beal_pci_ctx_car (G:beal_pci_ctx)`; `x:I->idx->idx`] o
     MATCH_MP comap_of) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_ADD] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`beal_pci_ctx_car (H:beal_pci_ctx)`; `f:I->idx->idx`] o
     MATCH_MP comap_of) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_fle] THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:beal_body` STRIP_ASSUME_TAC o check
   (fun th -> is_exists (concl th) &&
              fst(dest_var(fst(dest_exists(concl th)))) = "d")) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b':beal_body` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `beal_pci_ctx_body (H:beal_pci_ctx) (i:I) =
    beal_cone_body_add ((L:I->beal_pm) i) (beal_pci_ctx_car H i)
      (beal_cone_body_add (L i) (beal_pci_ctx_car H i)
         (beal_cone_body_comap (L i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
            (beal_pci_ctx_car H i) d ((f:I->idx->idx) i)) b')
      (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
         (beal_pci_ctx_car H i)
         (beal_cone_body_comap (L i) (group_carrier ((X:I->(idx)group) i))
            (beal_pci_ctx_car G i) (b i) ((x:I->idx->idx) i))
         (f i))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq (concl th) &&
      lhs (concl th) = `beal_pci_ctx_body (H:beal_pci_ctx) (i:I)`)) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    BEAL_PC_BODY_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_add ((L:I->beal_pm) i) (beal_pci_ctx_car (H:beal_pci_ctx) i)
      (beal_cone_body_add (L i) (beal_pci_ctx_car H i)
         (beal_cone_body_add (L i) (beal_pci_ctx_car H i)
            (beal_cone_body_comap (L i) (beal_pci_ctx_car (G:beal_pci_ctx) i)
               (beal_pci_ctx_car H i) d ((f:I->idx->idx) i)) b')
         (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
            (beal_pci_ctx_car H i)
            (beal_cone_body_comap (L i) (group_carrier ((X:I->(idx)group) i))
               (beal_pci_ctx_car G i) (b i) ((x:I->idx->idx) i))
            (f i)))
      (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
         (beal_pci_ctx_car H i)
         (beal_cone_body_comap (L i) (group_carrier (X i))
            (beal_pci_ctx_car G i) (b i) (x i))
         (f i)) =
    beal_cone_body_add (L i) (beal_pci_ctx_car H i)
      (beal_cone_body_add (L i) (beal_pci_ctx_car H i)
         (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
            (beal_pci_ctx_car H i) d (f i)) b')
      (beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
         (beal_pci_ctx_car H i)
         (beal_cone_body_comap (L i) (group_carrier (X i))
            (beal_pci_ctx_car G i)
            (beal_cone_body_add (L i) (group_carrier (X i)) (b i) (b i))
            (x i))
         (f i))`
  SUBST1_TAC THENL [BEAL_PC_BODY_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_ADD_LEFT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN BEAL_PC_TYPING_TAC[]);;

let BEAL_PCI_CTX_OCCURS_ATT = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_pci_ctx_occurs u L X (beal_pci_ctx_att L X G P x) P
              (\i p. x i (ixfst p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ATT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_pci_ctx_occurs] THEN
  EXISTS_TAC `(\i. ixsnd):I->idx->idx` THEN
  ASM_REWRITE_TAC[beal_pci_ctx_local; BEAL_PCI_CTX_ATT_CLAUSES;
                  BEAL_CONE_ENV_LOCAL_SND; EVENTUALLY_TRUE] THEN
  CONJ_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i. beal_ix_prod_group ((X:I->(idx)group) i)
                            (beal_pci_raw_grp (P:beal_pci_raw) i)`;
    `beal_pci_ctx_att (L:I->beal_pm) X G P x`;
    `beal_pci_raw_body (P:beal_pci_raw)`;
    `\(i:I) (c:idx). ixpair ((x:I->idx->idx) i (ixfst c)) (ixsnd c)`]
   BEAL_PCI_CTX_FREE_VALID) THEN
  ASM_REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES; BEAL_PCI_CTX_ATT_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_pc_groups; BEAL_PC_CARRIER_CLAUSES] THEN GEN_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; BEAL_IX_PROD_GROUP];
    BEAL_PC_TYPING_TAC[];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN
    EXISTS_TAC
     `beal_cone_body_comap ((L:I->beal_pm) i)
        (beal_pci_ctx_car (G:beal_pci_ctx) i)
        (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car (P:beal_pci_raw) i))
        (beal_pci_ctx_body G i) ixfst` THEN
    REWRITE_TAC[] THEN BEAL_PC_TYPING_TAC[]]);;

let BEAL_PCI_CTX_PRICE_EQ_ON = prove
 (`!(u:(I)net) (L:I->beal_pm) G H b c e.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car H i) (b i)) /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car H i) (c i)) /\
        (!i. BIJ (e i) (beal_pci_ctx_car H i) (beal_pci_ctx_car G i)) /\
        beal_pci_fle u L (beal_pci_ctx_car H) b c /\
        beal_pci_fle u L (beal_pci_ctx_car H) c b /\
        eventually
          (\i. beal_cone_env_is_iso (beal_pci_ctx_env H i)
                                    (beal_pci_ctx_env G i) (e i)) u /\
        (!i. beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
               (beal_pci_ctx_car H i) (beal_pci_ctx_body G i) (e i) = b i) /\
        (!i. beal_pci_ctx_body H i = c i)
        ==> beal_asym_eq u (beal_pci_ctx_price L G) (beal_pci_ctx_price L H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ABBREV_TAC `K:beal_pci_ctx = (beal_pci_ctx_env (H:beal_pci_ctx),b)` THEN
  SUBGOAL_THEN
   `beal_pci_ctx_env (K:beal_pci_ctx) = beal_pci_ctx_env (H:beal_pci_ctx) /\
    beal_pci_ctx_body K = b /\
    beal_pci_ctx_car K = beal_pci_ctx_car H`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    REWRITE_TAC[beal_pci_ctx_env; beal_pci_ctx_body; beal_pci_ctx_car];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pci_ctx_body (H:beal_pci_ctx) = c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_pci_ctx (u:(I)net) (L:I->beal_pm) K` ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pci_ctx] THEN
    BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_SEP_COMAP; BIJ;
      INJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `K:beal_pci_ctx`;
    `e:I->idx->idx`] BEAL_PCI_CTX_ISO_PRICE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `K:beal_pci_ctx`; `H:beal_pci_ctx`]
   BEAL_PCI_CTX_PRICE_LE_OF_FLE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `H:beal_pci_ctx`; `K:beal_pci_ctx`]
   BEAL_PCI_CTX_PRICE_LE_OF_FLE) THEN
  ASM_SIMP_TAC[beal_pci_ctx_iso; ALWAYS_EVENTUALLY] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM_LIST(fun ths -> BEAL_ASYM_ARITH_TAC
    (filter (fun th ->
       let n = try fst(dest_const(fst(strip_comb(concl th))))
               with Failure _ -> "" in
       n = "beal_asym_eq" || n = "beal_asym_le") ths)));;

let BEAL_PCI_CTX_OCCURS_INC_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x x'.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> x' i c IN group_carrier (X i)) /\
        beal_pci_ctx_occurs u L X G P x
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L X G P
                 (\i c. group_mul (X i) (x i c) (x' i c)))
              (beal_pci_ctx_inc L X G P x')`,
  (* the carriers D i = C i x Y i, the product groups Z i = X i x Y i, the   *)
  (* maps amap, bmap into Z, the body base and the two sides of the shear    *)
  (* law of the valid body of P                                              *)
  let dfam =
    `\i. ixprod (beal_pci_ctx_car (G:beal_pci_ctx) (i:I))
                (beal_pci_raw_car (P:beal_pci_raw) i)`
  and zfam =
    `\i. beal_ix_prod_group ((X:I->(idx)group) i)
                            (beal_pci_raw_grp (P:beal_pci_raw) i)`
  and amap = `\(i:I) p. ixpair ((x:I->idx->idx) i (ixfst p))
                               ((y:I->idx->idx) i (ixfst p))`
  and bmap = `\(i:I) p. ixpair ((x':I->idx->idx) i (ixfst p)) (ixsnd p)`
  and base =
    `\i. beal_cone_body_comap ((L:I->beal_pm) i)
           (beal_pci_ctx_car (G:beal_pci_ctx) i)
           (ixprod (beal_pci_ctx_car G i)
                   (beal_pci_raw_car (P:beal_pci_raw) i))
           (beal_pci_ctx_body G i) ixfst`
  and s1 =
    `\i. beal_cone_body_add ((L:I->beal_pm) i)
           (ixprod (beal_pci_ctx_car (G:beal_pci_ctx) i)
                   (beal_pci_raw_car (P:beal_pci_raw) i))
           (beal_cone_body_comap (L i)
              (ixprod (group_carrier ((X:I->(idx)group) i))
                      (beal_pci_raw_car P i))
              (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))
              (beal_pci_raw_body P i)
              (\p. ixpair ((x:I->idx->idx) i (ixfst p))
                          ((y:I->idx->idx) i (ixfst p))))
           (beal_cone_body_comap (L i)
              (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
              (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))
              (beal_pci_raw_body P i)
              (\p. ixpair (group_mul (X i) (x i (ixfst p))
                                     ((x':I->idx->idx) i (ixfst p)))
                          (group_mul (beal_pci_raw_grp P i) (y i (ixfst p))
                                     (ixsnd p))))`
  and s2 =
    `\i. beal_cone_body_add ((L:I->beal_pm) i)
           (ixprod (beal_pci_ctx_car (G:beal_pci_ctx) i)
                   (beal_pci_raw_car (P:beal_pci_raw) i))
           (beal_cone_body_comap (L i)
              (ixprod (group_carrier ((X:I->(idx)group) i))
                      (beal_pci_raw_car P i))
              (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))
              (beal_pci_raw_body P i)
              (\p. ixpair ((x:I->idx->idx) i (ixfst p))
                          ((y:I->idx->idx) i (ixfst p))))
           (beal_cone_body_comap (L i)
              (ixprod (group_carrier (X i)) (beal_pci_raw_car P i))
              (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i))
              (beal_pci_raw_body P i)
              (\p. ixpair ((x':I->idx->idx) i (ixfst p)) (ixsnd p)))` in
  let at_i t = mk_comb(t,`i:I`) in
  let beta tm = rhs(concl(DEPTH_CONV BETA_CONV tm)) in
  let mk_side s =
    mk_abs(`i:I`,beta(list_mk_comb
     (`beal_cone_body_add:
         beal_pm->(idx->bool)->beal_body->beal_body->beal_body`,
      [`(L:I->beal_pm) i`; at_i dfam; at_i base; at_i s]))) in
  let mk_typed s =
    mk_forall(`i:I`,beta(list_mk_comb
     (`beal_cone_body:beal_pm->(idx->bool)->beal_body->bool`,
      [`(L:I->beal_pm) i`; at_i dfam; at_i s]))) in
  let bside = mk_side s1 and cside = mk_side s2 in
  let fle = `beal_pci_fle (u:(I)net) (L:I->beal_pm)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:I->idx->idx` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_pci_ctx_occurs]) THEN
  ABBREV_TAC
   `xx = \(i:I) (c:idx). group_mul ((X:I->(idx)group) i)
                           ((x:I->idx->idx) i c) ((x':I->idx->idx) i c)` THEN
  SUBGOAL_THEN
   `!i c. c IN beal_pci_ctx_car (G:beal_pci_ctx) i
          ==> (xx:I->idx->idx) i c IN group_carrier ((X:I->(idx)group) i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "xx" THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i a b. a IN beal_pci_raw_car (P:beal_pci_raw) (i:I) /\
            b IN beal_pci_raw_car P i
            ==> group_mul (beal_pci_raw_grp P i) a b IN beal_pci_raw_car P i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `P:beal_pci_raw`; `xx:I->idx->idx`] BEAL_PCI_CTX_ATT) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`; `G:beal_pci_ctx`;
    `P:beal_pci_raw`; `x':I->idx->idx`] BEAL_PCI_CTX_ATT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  (* keep the occurring body on each side *)
  ABBREV_TAC
   `w = \i. beal_cone_body_comap ((L:I->beal_pm) i)
              (beal_pci_ctx_car (G:beal_pci_ctx) i)
              (ixprod (beal_pci_ctx_car G i)
                      (beal_pci_raw_car (P:beal_pci_raw) i))
              (beal_cone_body_comap (L i)
                 (ixprod (group_carrier ((X:I->(idx)group) i))
                         (beal_pci_raw_car P i))
                 (beal_pci_ctx_car G i) (beal_pci_raw_body P i)
                 (\c. ixpair ((x:I->idx->idx) i c) ((y:I->idx->idx) i c)))
              ixfst` THEN
  SUBGOAL_THEN
   `(!i. beal_cone_body ((L:I->beal_pm) i)
           (beal_pci_ctx_car (G:beal_pci_ctx) i)
           (beal_cone_body_comap (L i)
              (ixprod (group_carrier ((X:I->(idx)group) i))
                      (beal_pci_raw_car (P:beal_pci_raw) i))
              (beal_pci_ctx_car G i) (beal_pci_raw_body P i)
              (\c. ixpair ((x:I->idx->idx) i c) ((y:I->idx->idx) i c)))) /\
    (!i. beal_cone_body (L i)
           (ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i)) (w i))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    CONJ_TAC THEN GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_free (u:(I)net) (L:I->beal_pm)
      (beal_pci_ctx_att L X G P xx) w /\
    beal_pci_ctx_free u L (beal_pci_ctx_att L X G P x') w`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
        `beal_pci_ctx_att (L:I->beal_pm) X G P xx`;
        `\i. beal_cone_body_comap ((L:I->beal_pm) i)
               (ixprod (group_carrier ((X:I->(idx)group) i))
                       (beal_pci_raw_car (P:beal_pci_raw) i))
               (beal_pci_ctx_car (G:beal_pci_ctx) i) (beal_pci_raw_body P i)
               (\c. ixpair ((x:I->idx->idx) i c) ((y:I->idx->idx) i c))`;
        `(\i. ixfst):I->idx->idx`] BEAL_PCI_CTX_FREE_EXT);
      MP_TAC(ISPECL
       [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
        `beal_pci_ctx_att (L:I->beal_pm) X G P x'`;
        `\i. beal_cone_body_comap ((L:I->beal_pm) i)
               (ixprod (group_carrier ((X:I->(idx)group) i))
                       (beal_pci_raw_car (P:beal_pci_raw) i))
               (beal_pci_ctx_car (G:beal_pci_ctx) i) (beal_pci_raw_body P i)
               (\c. ixpair ((x:I->idx->idx) i c) ((y:I->idx->idx) i c))`;
        `(\i. ixfst):I->idx->idx`] BEAL_PCI_CTX_FREE_EXT)] THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_ATT_EXT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_ctx_att (L:I->beal_pm) X G P xx`;
    `w:I->beal_body`] BEAL_PCI_CTX_FREE_PRICE) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_ctx_att (L:I->beal_pm) X G P x'`;
    `w:I->beal_body`] BEAL_PCI_CTX_FREE_PRICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  (* the two frame bounds of the shear law, with base added on the left *)
  SUBGOAL_THEN
   `(!i c. c IN ixprod (beal_pci_ctx_car (G:beal_pci_ctx) (i:I))
                       (beal_pci_raw_car (P:beal_pci_raw) i)
           ==> ixpair ((x:I->idx->idx) i (ixfst c))
                      ((y:I->idx->idx) i (ixfst c)) IN
               ixprod (group_carrier ((X:I->(idx)group) i))
                      (beal_pci_raw_car P i)) /\
    (!i c. c IN ixprod (beal_pci_ctx_car G i) (beal_pci_raw_car P i)
           ==> ixpair ((x':I->idx->idx) i (ixfst c)) (ixsnd c) IN
               ixprod (group_carrier (X i)) (beal_pci_raw_car P i))`
  STRIP_ASSUME_TAC THENL [BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(`beal_pc_groups:(I->(idx)group)->bool`,zfam))
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_pc_groups; BEAL_PC_CARRIER_CLAUSES] THEN GEN_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; BEAL_IX_PROD_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_conj (map mk_typed [s1; s2; base]))
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_conj(list_mk_comb(fle,[dfam; bside; cside]),
            list_mk_comb(fle,[dfam; cside; bside])))
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; zfam; dfam;
                   `beal_pci_raw_body (P:beal_pci_raw)`; amap; bmap]
      BEAL_PCI_WEAK_SHEAR_FST) THEN
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; zfam; dfam;
                   `beal_pci_raw_body (P:beal_pci_raw)`; amap; bmap]
      BEAL_PCI_WEAK_SHEAR_SND) THEN
    ASM_SIMP_TAC[BEAL_IX_PROD_GROUP_COMPONENTS; TR_BASIC_IXPAIR; BEAL_PCI_WEAK;
      BEAL_PCI_FLE_ADD_LEFT];
    ALL_TAC] THEN
  (* reindex the seed: BEAL_PCI_CTX_PRICE_EQ_ON along the shear by y *)
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_more (L:I->beal_pm) (beal_pci_ctx_att L X G P xx) w`;
    `beal_pci_ctx_more (L:I->beal_pm) (beal_pci_ctx_att L X G P x') w`;
    bside; cside;
    `\i. beal_pci_shear_equiv (beal_pci_raw_grp (P:beal_pci_raw) (i:I))
                              ((y:I->idx->idx) i)`]
   BEAL_PCI_CTX_PRICE_EQ_ON) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_MORE_CLAUSES;
               BEAL_PCI_CTX_ATT_CLAUSES; BEAL_CONE_BODY_ADD] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PCI_BIJ_SHEAR_EQUIV];
      RULE_ASSUM_TAC(REWRITE_RULE[beal_pci_ctx_local]) THEN
      BEAL_PCI_EVENTUALLY_TAC THEN ASM_SMT_TAC[BEAL_PCI_IS_ISO_SHEAR_EQUIV];
      X_GEN_TAC `i:I` THEN MAP_EVERY EXPAND_TAC ["xx"; "w"] THEN
      BEAL_PC_BODY_TAC[beal_pci_shear_equiv];
      X_GEN_TAC `i:I` THEN EXPAND_TAC "w" THEN
      BEAL_PC_BODY_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[beal_pci_ctx_inc] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_CTX_OCCURS_SUPPLIES = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_occurs u L X G P x
        ==> beal_pci_ctx_supplies u L X G P x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_ctx_supplies] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X H P
         (\i c. group_mul (X i) ((x:I->idx->idx) i ((f:I->idx->idx) i c))
                          (group_id (X i))))
      (beal_pci_ctx_inc L X H P (\i c. group_id (X i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_OCCURS_INC_ADD THEN
    ASM_SMT_TAC[GROUP_ID; BEAL_PCI_CTX_OCCURS_EXT; beal_pci_ctx_ext];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X H P (\i c. group_id (X i)))
      (\i. &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_INC_ZERO THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X H P
         (\i c. group_mul (X i) ((x:I->idx->idx) i ((f:I->idx->idx) i c))
                          (group_id (X i))))
      (beal_pci_ctx_inc L X H P (\i d. x i (f i d)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_INC_CONGR; ALWAYS_EVENTUALLY; GROUP_MUL_RID;
      beal_pci_ctx_ext];
    ALL_TAC] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* The context with P attached at x supplies P at x                          *)
(* (BEAL_PCI_CTX_SUPPLIES_ATT is a theorem of                                *)
(* Beal/beal_probe_calculus_attachment.ml)                                   *)
let BEAL_PCI_CTX_SUPPLIES_ATT_SELF = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i))
        ==> beal_pci_ctx_supplies u L X (beal_pci_ctx_att L X G P x) P
              (\i p. x i (ixfst p))`,
  ASM_SIMP_TAC[BEAL_PCI_CTX_OCCURS_SUPPLIES; BEAL_PCI_CTX_OCCURS_ATT;
    BEAL_PCI_CTX_ATT; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR]);;

let BEAL_PCI_CTX_SUPPLIES_INC_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x x'.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> x' i c IN group_carrier (X i)) /\
        beal_pci_ctx_supplies u L X G P x
        ==> beal_asym_eq u
              (beal_pci_ctx_inc L X G P
                 (\i c. group_mul (X i) (x i c) (x' i c)))
              (beal_pci_ctx_inc L X G P x')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X (beal_pci_ctx_att L X G P x) P
         (\i p. group_mul (X i) ((x:I->idx->idx) i (ixfst p))
                          ((x':I->idx->idx) i (ixfst p))))
      (beal_pci_ctx_inc L X (beal_pci_ctx_att L X G P x) P
         (\i p. x' i (ixfst p)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_OCCURS_INC_ADD; BEAL_PCI_CTX_OCCURS_ATT;
      TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; BEAL_PCI_CTX_ATT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X (beal_pci_ctx_att L X G P x) P
         (\i p. (x':I->idx->idx) i (ixfst p)))
      (beal_pci_ctx_inc L X G P x')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_SUPPLIES_INC_ATT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X (beal_pci_ctx_att L X G P x) P
         (\i p. group_mul (X i) ((x:I->idx->idx) i (ixfst p))
                          ((x':I->idx->idx) i (ixfst p))))
      (beal_pci_ctx_inc L X G P
         (\i c. group_mul (X i) (x i c) (x' i c)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_SUPPLIES_INC_ATT; GROUP_MUL];
    ALL_TAC] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_CTX_SUPPLIES_CONST = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i. x i IN group_carrier (X i))
        ==> beal_pci_ctx_supplies u L X G P (\i c. x i)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PCI_CTX_OCCURS_SUPPLIES THEN
  ASM_REWRITE_TAC[] THEN BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `!i. group_id (beal_pci_raw_grp (P:beal_pci_raw) (i:I)) IN
        beal_pci_raw_car P i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_ctx_occurs] THEN
  EXISTS_TAC
   `\(i:I) (c:idx). group_id (beal_pci_raw_grp (P:beal_pci_raw) i)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_LOCAL_CONST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_CTX_FREE_CONGR THEN
  EXISTS_TAC
   `\i. beal_cone_body_zero ((L:I->beal_pm) i)
          (beal_pci_ctx_car (G:beal_pci_ctx) i)` THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_FREE_ZERO] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i. beal_ix_prod_group ((X:I->(idx)group) i)
                            (beal_pci_raw_grp (P:beal_pci_raw) i)`;
    `beal_pci_ctx_car (G:beal_pci_ctx)`;
    `beal_pci_raw_body (P:beal_pci_raw)`;
    `\i. ixpair ((x:I->idx) i)
                (group_id (beal_pci_raw_grp (P:beal_pci_raw) i))`]
   BEAL_PCI_WEAK_CONST) THEN
  ASM_REWRITE_TAC[BEAL_PC_CARRIER_CLAUSES; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ASM_SMT_TAC[beal_pc_groups; TR_BASIC_FINITE_IXPROD;
    BEAL_IX_PROD_GROUP; BEAL_PCI_WEAK; EVENTUALLY_MONO]);;

let BEAL_PCI_CTX_SUPPLIES_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x x'.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        (!i c. c IN beal_pci_ctx_car G i ==> x' i c IN group_carrier (X i)) /\
        beal_pci_ctx_supplies u L X G P x /\
        beal_pci_ctx_supplies u L X G P x'
        ==> beal_pci_ctx_supplies u L X G P
              (\i c. group_mul (X i) (x i c) (x' i c))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [beal_pci_ctx_supplies] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!i d. d IN beal_pci_ctx_car (H:beal_pci_ctx) i
           ==> (x:I->idx->idx) i ((f:I->idx->idx) i d) IN
               group_carrier ((X:I->(idx)group) i)) /\
    (!i d. d IN beal_pci_ctx_car H i
           ==> (x':I->idx->idx) i (f i d) IN group_carrier (X i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_ctx_ext];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_supplies (u:(I)net) (L:I->beal_pm) X H P
      (\i d. (x:I->idx->idx) i ((f:I->idx->idx) i d)) /\
    beal_pci_ctx_supplies u L X H P (\i d. (x':I->idx->idx) i (f i d))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[BEAL_PCI_CTX_SUPPLIES_EXT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X H P
         (\i d. group_mul (X i) ((x:I->idx->idx) i ((f:I->idx->idx) i d))
                          ((x':I->idx->idx) i (f i d))))
      (beal_pci_ctx_inc L X H P (\i d. x' i (f i d)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_SUPPLIES_INC_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X H P
         (\i d. (x':I->idx->idx) i ((f:I->idx->idx) i d)))
      (\i. &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_SUPPLIES_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_CTX_SUPPLIES_NEG = prove
 (`!(u:(I)net) (L:I->beal_pm) X G P x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_raw u L X P /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN group_carrier (X i)) /\
        beal_pci_ctx_supplies u L X G P x
        ==> beal_pci_ctx_supplies u L X G P (\i c. group_inv (X i) (x i c))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [beal_pci_ctx_supplies] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_supplies (u:(I)net) (L:I->beal_pm) X H P
      (\i d. (x:I->idx->idx) i ((f:I->idx->idx) i d))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_SUPPLIES_EXT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X H P
         (\i d. group_mul (X i) ((x:I->idx->idx) i ((f:I->idx->idx) i d))
                          (group_inv (X i) (x i (f i d)))))
      (beal_pci_ctx_inc L X H P (\i d. group_inv (X i) (x i (f i d))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_SUPPLIES_INC_ADD; GROUP_INV; beal_pci_ctx_ext];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X H P
         (\i d. group_mul (X i) ((x:I->idx->idx) i ((f:I->idx->idx) i d))
                          (group_inv (X i) (x i (f i d)))))
      (beal_pci_ctx_inc L X H P (\i c. group_id (X i)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_INC_CONGR; ALWAYS_EVENTUALLY; GROUP_MUL_RINV;
      beal_pci_ctx_ext];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
      (beal_pci_ctx_inc (L:I->beal_pm) X H P (\i c. group_id (X i)))
      (\i. &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_INC_ZERO THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
