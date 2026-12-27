(* ========================================================================= *)
(* Packing a family of readings of the series (v,lab i) into a reading of    *)
(* the packed series; packing commutes with the operations on readings.      *)
(*                                                                           *)
(*   beal_pci_read_pack u v L A R    the pack of the readings R i            *)
(*                                                                           *)
(* The theorems: BEAL_PCI_READ_PACK (the pack of readings of the series      *)
(* (v,lab i) is a reading of the packed series; from BEAL_PCI_READ_MK,       *)
(* BEAL_PCI_READ_REP and BEAL_PCI_REQUEST_PACK; it holds without the         *)
(* hypotheses on u and on the series), and then BEAL_PCI_READ_UB_MK_PACK,    *)
(* _MK_PACK_MONO, _UB_PACK, _PACK_MONO, _PACK_EQ_MK, _COST_PACK, _PACK_SUP,  *)
(* _PACK_TAP_SEQ, _MODELS_PACK, _REALIZES_PACK, _BLEND_PACK, _INTERP_PACK.   *)
(*                                                                           *)
(* Encoding: the general rules are in the head of                            *)
(* Beal/beal_probe_calculus_raw_probes.ml; for the packed series this file   *)
(* follows Beal/beal_probe_calculus_read_split.ml and the public file        *)
(* Beal/beal_probe_calculus_pack.ml.                                         *)
(* - The family of series is lab:I->J->beal_pm with the nets u:(I)net,       *)
(*   v:(J)net; the series at i is (v,lab i), with the hypothesis !i.         *)
(*   beal_pc_series (v,lab i), and lib_ultrafilter u. The packed series is   *)
(*   the pair of beal_asym_tensor u v and \z. lab (FST z) (SND z): the two   *)
(*   first arguments of every internal constant on the packed side (index    *)
(*   type I#J). The public beal_pc_series_pack u v lab is this pair, so each *)
(*   public law of Beal/beal_probe_calculus_pack.ml is the statement here    *)
(*   after unfolding the public definitions (FST and SND of the pairs).      *)
(* - Families over the two index types are curried: A:I->J->beal_env,        *)
(*   R:I->beal_probe_j (R i a reading of (v,lab i) on A i),                  *)
(*   p:I->beal_pci_request_j, r:I->beal_pci_rig_j, d:I->J->real; on the      *)
(*   packed side \z. A (FST z) (SND z), beal_pci_request_pack p,             *)
(*   beal_pci_rig_pack r, beal_asym_pack d, compared along beal_asym_tensor  *)
(*   u v.                                                                    *)
(* - The order and the sup of readings are the INTERNAL                      *)
(*   beal_pci_read_le R S, beal_pci_read_sup u L A R S, at the series        *)
(*   (v,lab i) on the left sides and at the packed series on the right       *)
(*   sides. For readings the sup is the operation on predicates              *)
(*   (BEAL_PCI_READ_SUP_PRED of Beal/beal_probe_calculus_read_logic.ml):     *)
(*   this is how the public laws with beal_pc_read_sup follow.               *)
(* - That the carriers are finite and not empty is the hypothesis !i.        *)
(*   beal_pc_envs (A i) where no reading carries it                          *)
(*   (BEAL_PCI_READ_UB_MK_PACK, _MK_PACK_MONO, _PACK_TAP_SEQ).               *)
(* - BEAL_PCI_READ_MODELS_PACK: the rigs r i are rigs on the carriers of A i *)
(*   with the seed environments B i.                                         *)
(* - BEAL_PCI_READ_BLEND_PACK: the data of the blends are the families B,    *)
(*   r0, r1, rm, and the conclusion NAMES the blend of the packs (the packs  *)
(*   of the three families of rigs on \z. B (FST z) (SND z)); this implies   *)
(*   the existential form of beal_pci_read_interp.                           *)
(* - BEAL_PCI_READ_REALIZES_PACK: the bodies b i j are typed at every i, j.  *)
(*                                                                           *)
(* The proofs. BEAL_PCI_READ_UB_MK_PACK and BEAL_PCI_READ_MODELS_PACK rest   *)
(* on the lemma BEAL_PCI_READ_PACK_SLICES (the slices of a context in which  *)
(* a value is assigned, from BEAL_PCI_CTX_ASSIGNS_SLICES_EXISTS of           *)
(* Beal/beal_probe_calculus_read_split.ml with BEAL_PCI_CTX_EVAL_MK,         *)
(* BEAL_PCI_CTX_FREE_CHARGE, _FREE_RUN, _FREE_PRICE and                      *)
(* BEAL_PCI_CTX_SLICES_CHARGE, _SLICES_RUN, _SLICES_PRICE),                  *)
(* BEAL_ASYM_PACK_MONO and BEAL_ASYM_PACK_CONGR and one call of the          *)
(* arithmetic tactic each. The equations of packed readings                  *)
(* (BEAL_PCI_READ_PACK_SUP, _PACK_TAP_SEQ) are BEAL_PCI_READ_PACK_EQ_MK and  *)
(* the lemmas BEAL_PCI_READ_PACK_EQ_JOIN, _EQ_TAP:                           *)
(* packing commutes with the constructors of requests as an equation of the  *)
(* tuples (they are pointwise in the index).                                 *)
(* BEAL_PCI_READ_REALIZES_PACK is BEAL_PCI_READ_MODELS_PACK at the basic     *)
(* rigs (BEAL_PCI_READ_PACK_EQ_BASIC); BEAL_PCI_READ_BLEND_PACK is           *)
(* BEAL_PCI_READ_MODELS_PACK three times, BEAL_ASYM_EVENTUALLY_TENSOR and    *)
(* BEAL_ASYM_PACK_CONGR; BEAL_PCI_READ_INTERP_PACK chooses the approximating *)
(* blends at every index (BEAL_PCI_READ_BLEND_REFL where the hypothesis      *)
(* fails).                                                                   *)
(* Auxiliary lemmas: BEAL_PCI_READ_PACK_TENSOR_SERIES, _TENSOR_ENVS,         *)
(* _SLICES, _MK_READ, _EQ_JOIN, _EQ_TAP,                                     *)
(* _EQ_BASIC; proof tools beal_pci_read_pack_asym_gen_tac,                   *)
(* beal_pci_read_pack_asym_tac, beal_pci_read_pack_has.                      *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_read_split.ml,                           *)
(* Beal/beal_probe_calculus_read_interpolation.ml.                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_split.ml";;
needs "Beal/beal_probe_calculus_read_interpolation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The pack of a family of readings.                                         *)
(* ------------------------------------------------------------------------- *)

(* The pack of the readings R i, on the packed family \z. A (FST z) (SND z) *)
let beal_pci_read_pack = new_definition
 `beal_pci_read_pack (u:(I)net) (v:(J)net) (L:I->J->beal_pm)
                    (A:I->J->beal_env) (R:I->beal_probe_j) =
    beal_pci_read_mk (beal_asym_tensor u v) (\z. L (FST z) (SND z))
      (\z. A (FST z) (SND z))
      (beal_pci_request_pack (\i. beal_pci_read_rep v (L i) (A i) (R i)))`;;

(* ------------------------------------------------------------------------- *)
(* The typing of beal_pci_read_pack: a reading of the packed series (from    *)
(* BEAL_PCI_READ_MK, BEAL_PCI_READ_REP and BEAL_PCI_REQUEST_PACK).           *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_READ_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A (R:I->beal_probe_j).
        (!i. beal_pci_read v (lab i) (A i) (R i))
        ==> beal_pci_read (beal_asym_tensor u v) (\z. lab (FST z) (SND z))
              (\z. A (FST z) (SND z)) (beal_pci_read_pack u v lab A R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_pack] THEN
  MATCH_MP_TAC BEAL_PCI_READ_MK THEN CONJ_TAC THENL
   [ASM_SMT_TAC[beal_pc_envs; BEAL_PCI_READ_ENVS];
    ASM_SIMP_TAC[BEAL_PCI_REQUEST_PACK; BEAL_PCI_READ_REP]]);;

(* ------------------------------------------------------------------------- *)
(* The theorems (p, q are families of requests on the carriers of A i; R, S  *)
(* families of readings of the series (v,lab i) on A i).                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Proof tools of this file (the pattern of                                  *)
(* Beal/beal_probe_calculus_read_realization.ml under this file's name).     *)
(* ------------------------------------------------------------------------- *)

(* Asymptotic linear arithmetic from the asymptotic relations among the      *)
(* assumptions and the further facts ths, after rewriting all of them and    *)
(* the goal with rw and making bound variables canonical                     *)
let beal_pci_read_pack_asym_gen_tac = BEAL_ASYM_CANON_ARITH_TAC;;

let beal_pci_read_pack_asym_tac (rw:thm list) : tactic =
  beal_pci_read_pack_asym_gen_tac rw [];;

(* The assumption of the goal that mentions the constant c *)
let beal_pci_read_pack_has (c:string) (th:thm) : bool =
  can (find_term (fun t -> is_const t && fst(dest_const t) = c)) (concl th);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The packed pair of the nets and the laboratories is a series, with the    *)
(* two facts that the hypotheses give at the inner net                       *)
let BEAL_PCI_READ_PACK_TENSOR_SERIES = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i))
        ==> lib_ultrafilter v /\
            (!i j. beal_cone_price_model (lab i j)) /\
            beal_pc_series (beal_asym_tensor u v,(\z. lab (FST z) (SND z)))`,
  ASM_SMT_TAC[BEAL_PC_SERIES_PAIR; BEAL_ASYM_TENSOR_ULTRAFILTER]);;

(* The packed family of environments has finite nonempty carriers *)
let BEAL_PCI_READ_PACK_TENSOR_ENVS = prove
 (`!(A:I->J->beal_env).
        (!i. beal_pc_envs (A i))
        ==> beal_pc_envs (\z. A (FST z) (SND z))`,
  GEN_TAC THEN SIMP_TAC[beal_pc_envs]);;

(* The slices of a context of the packed series in which a value is assigned *)
(* (from BEAL_PCI_CTX_ASSIGNS_SLICES_EXISTS, BEAL_PCI_CTX_EVAL_MK,           *)
(* BEAL_PCI_CTX_FREE_CHARGE, _FREE_RUN, _FREE_PRICE,                         *)
(* BEAL_PCI_CTX_SLICES_CHARGE, _SLICES_RUN, _SLICES_PRICE). The slices H i   *)
(* are contexts of the series (v,lab i) on the carriers of G in which the    *)
(* restricted value is typed and, eventually along u, assigned; the          *)
(* evaluation of a packed request in G is the pack of the evaluations in the *)
(* slices, and the price increment of a packed rig is the pack of the price  *)
(* increments.                                                               *)
let BEAL_PCI_READ_PACK_SLICES = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
    (G:(I#J->beal_env)#(I#J->beal_body)) (A:I->J->beal_env) x.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_envs (A i)) /\
        beal_pci_ctx (beal_asym_tensor u v) (\z. lab (FST z) (SND z)) G /\
        (!z c. c IN beal_pci_ctx_car G z
               ==> x z c IN beal_cone_env_carrier (A (FST z) (SND z))) /\
        beal_pci_ctx_assigns (beal_asym_tensor u v)
          (\z. lab (FST z) (SND z)) G (\z. A (FST z) (SND z)) x
        ==> ?H. (!i. beal_pci_ctx v (lab i) (H i)) /\
                (!i j c. c IN beal_pci_ctx_car (H i) j
                         ==> x (i,j) c IN beal_cone_env_carrier (A i j)) /\
                eventually
                 (\i. beal_pci_ctx_assigns v (lab i) (H i) (A i)
                        (\j. x (i,j))) u /\
                (!(p:I->beal_pci_request_j).
                    (!i. beal_pci_request v (lab i)
                           (\j. beal_cone_env_carrier (A i j)) (p i))
                    ==> beal_asym_eq (beal_asym_tensor u v)
                          (beal_pci_ctx_eval (beal_asym_tensor u v)
                             (\z. lab (FST z) (SND z)) G
                             (\z. A (FST z) (SND z))
                             (beal_pci_read_mk (beal_asym_tensor u v)
                                (\z. lab (FST z) (SND z))
                                (\z. A (FST z) (SND z))
                                (beal_pci_request_pack p)) x)
                          (beal_asym_pack
                             (\i. beal_pci_ctx_eval v (lab i) (H i) (A i)
                                    (beal_pci_read_mk v (lab i) (A i) (p i))
                                    (\j. x (i,j))))) /\
                (!(B:I->J->beal_env) (r:I->beal_pci_rig_j).
                    (!i. beal_pci_rig v (lab i)
                           (\j. beal_cone_env_carrier (A i j)) (B i) (r i))
                    ==> beal_asym_eq (beal_asym_tensor u v)
                          (\z. beal_pci_ctx_price (\z. lab (FST z) (SND z))
                                 (beal_pci_ctx_run (\z. lab (FST z) (SND z))
                                    (\z. beal_cone_env_carrier
                                           (A (FST z) (SND z)))
                                    G (\z. B (FST z) (SND z))
                                    (beal_pci_rig_pack r) x) z -
                               beal_pci_ctx_price (\z. lab (FST z) (SND z))
                                 G z)
                          (beal_asym_pack
                             (\i j. beal_pci_ctx_price (lab i)
                                      (beal_pci_ctx_run (lab i)
                                         (\j. beal_cone_env_carrier (A i j))
                                         (H i) (B i) (r i) (\j. x (i,j))) j -
                                    beal_pci_ctx_price (lab i) (H i) j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_PACK_TENSOR_SERIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_PACK_TENSOR_ENVS) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ASSIGNS_SLICES_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:I#J->beal_body`
   (X_CHOOSE_THEN `H:I->beal_pci_ctx_j` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `H:I->beal_pci_ctx_j` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i j c. c IN beal_pci_ctx_car (G:(I#J->beal_env)#(I#J->beal_body)) (i,j)
            ==> (x:I#J->idx->idx) (i,j) c IN
                beal_cone_env_carrier ((A:I->J->beal_env) i j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!(p:I->beal_pci_request_j).
        (!i. beal_pci_request v (lab i)
               (\j. beal_cone_env_carrier ((A:I->J->beal_env) i j)) (p i))
        ==> beal_pci_request (beal_asym_tensor (u:(I)net) (v:(J)net))
              (\z. (lab:I->J->beal_pm) (FST z) (SND z))
              (\z. beal_cone_env_carrier (A (FST z) (SND z)))
              (beal_pci_request_pack p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_REQUEST_PACK];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:I->beal_pci_request_j` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_asym_tensor (u:(I)net) (v:(J)net)`;
      `\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z)`;
      `\z:I#J. (A:I->J->beal_env) (FST z) (SND z)`;
      `G:(I#J->beal_env)#(I#J->beal_body)`;
      `beal_pci_request_pack (p:I->beal_pci_request_j)`;
      `x:I#J->idx->idx`] BEAL_PCI_CTX_EVAL_MK) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_asym_tensor (u:(I)net) (v:(J)net)`;
      `\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z)`;
      `\z:I#J. beal_cone_env_carrier ((A:I->J->beal_env) (FST z) (SND z))`;
      `G:(I#J->beal_env)#(I#J->beal_body)`; `b:I#J->beal_body`;
      `beal_pci_request_pack (p:I->beal_pci_request_j)`;
      `x:I#J->idx->idx`] BEAL_PCI_CTX_FREE_CHARGE) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`;
      `beal_pci_ctx_more (\z. (lab:I->J->beal_pm) (FST z) (SND z))
         (G:(I#J->beal_env)#(I#J->beal_body)) b`;
      `H:I->beal_pci_ctx_j`; `p:I->beal_pci_request_j`;
      `x:I#J->idx->idx`] BEAL_PCI_CTX_SLICES_CHARGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `v:(J)net`;
      `\i:I. beal_pci_ctx_charge ((lab:I->J->beal_pm) i)
               ((H:I->beal_pci_ctx_j) i) ((p:I->beal_pci_request_j) i)
               (\j. (x:I#J->idx->idx) (i,j))`;
      `\i:I. beal_pci_ctx_eval (v:(J)net) ((lab:I->J->beal_pm) i)
               ((H:I->beal_pci_ctx_j) i) ((A:I->J->beal_env) i)
               (beal_pci_read_mk v (lab i) (A i)
                  ((p:I->beal_pci_request_j) i))
               (\j. (x:I#J->idx->idx) (i,j))`]
     BEAL_ASYM_PACK_CONGR) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_ASYM_EQ_SYM;
       BEAL_PCI_CTX_EVAL_MK];
      DISCH_TAC] THEN
    beal_pci_read_pack_asym_tac [];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`;
    `\(i:I) (j:J). beal_cone_env_carrier ((A:I->J->beal_env) i j)`;
    `B:I->J->beal_env`; `r:I->beal_pci_rig_j`] BEAL_PCI_RIG_PACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_asym_tensor (u:(I)net) (v:(J)net)`;
    `\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z)`;
    `\z:I#J. beal_cone_env_carrier ((A:I->J->beal_env) (FST z) (SND z))`;
    `G:(I#J->beal_env)#(I#J->beal_body)`;
    `\z:I#J. (B:I->J->beal_env) (FST z) (SND z)`; `b:I#J->beal_body`;
    `beal_pci_rig_pack (r:I->beal_pci_rig_j)`;
    `x:I#J->idx->idx`] BEAL_PCI_CTX_FREE_RUN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_pc_envs];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`beal_asym_tensor (u:(I)net) (v:(J)net)`;
    `\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z)`;
    `G:(I#J->beal_env)#(I#J->beal_body)`; `b:I#J->beal_body`]
   BEAL_PCI_CTX_FREE_PRICE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `lab:I->J->beal_pm`;
    `\(i:I) (j:J). beal_cone_env_carrier ((A:I->J->beal_env) i j)`;
    `B:I->J->beal_env`;
    `beal_pci_ctx_more (\z. (lab:I->J->beal_pm) (FST z) (SND z))
       (G:(I#J->beal_env)#(I#J->beal_body)) b`;
    `H:I->beal_pci_ctx_j`; `r:I->beal_pci_rig_j`;
    `x:I#J->idx->idx`] BEAL_PCI_CTX_SLICES_RUN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:(J)net`; `lab:I->J->beal_pm`] o
    MATCH_MP (SMT[BEAL_PCI_CTX_SLICES_PRICE]
     `!(u:(I)net) (G:(I#J->beal_env)#(I#J->beal_body)) H.
        beal_pci_ctx_slices u G H
        ==> !(v:(J)net) (lab:I->J->beal_pm).
              beal_asym_eq (beal_asym_tensor u v)
                (beal_pci_ctx_price (\z. lab (FST z) (SND z)) G)
                (beal_asym_pack (\i. beal_pci_ctx_price (lab i) (H i)))`)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`;
    `beal_pci_ctx_more (\z. (lab:I->J->beal_pm) (FST z) (SND z))
       (G:(I#J->beal_env)#(I#J->beal_body)) b`;
    `H:I->beal_pci_ctx_j`] BEAL_PCI_CTX_SLICES_PRICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  beal_pci_read_pack_asym_tac [beal_asym_pack]);;

(* d is a family of asymptotic quantities along v: d:I->J->real *)
let BEAL_PCI_READ_UB_MK_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (p:I->beal_pci_request_j) (q:I->beal_pci_request_j) d.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_envs (A i)) /\
        (!i. beal_pci_request v (lab i)
               (\j. beal_cone_env_carrier (A i j)) (p i)) /\
        (!i. beal_pci_request v (lab i)
               (\j. beal_cone_env_carrier (A i j)) (q i)) /\
        eventually
         (\i. beal_pci_read_ub v (lab i) (A i)
                (beal_pci_read_mk v (lab i) (A i) (p i))
                (beal_pci_read_mk v (lab i) (A i) (q i)) (d i)) u
        ==> beal_pci_read_ub (beal_asym_tensor u v) (\z. lab (FST z) (SND z))
              (\z. A (FST z) (SND z))
              (beal_pci_read_mk (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z))
                 (beal_pci_request_pack p))
              (beal_pci_read_mk (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z))
                 (beal_pci_request_pack q))
              (beal_asym_pack d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [beal_pci_read_ub] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_PACK_SLICES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:I->beal_pci_ctx_j` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `p:I->beal_pci_request_j` th) THEN
    MP_TAC(SPEC `q:I->beal_pci_request_j` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`;
    `\i:I. beal_pci_ctx_eval (v:(J)net) ((lab:I->J->beal_pm) i)
             ((H:I->beal_pci_ctx_j) i) ((A:I->J->beal_env) i)
             (beal_pci_read_mk v (lab i) (A i) ((p:I->beal_pci_request_j) i))
             (\j. (x:I#J->idx->idx) (i,j))`;
    `\(i:I) (j:J).
        beal_pci_ctx_eval (v:(J)net) ((lab:I->J->beal_pm) i)
          ((H:I->beal_pci_ctx_j) i) ((A:I->J->beal_env) i)
          (beal_pci_read_mk v (lab i) (A i) ((q:I->beal_pci_request_j) i))
          (\j. (x:I#J->idx->idx) (i,j)) j + (d:I->J->real) i j`]
   BEAL_ASYM_PACK_MONO) THEN
  ANTS_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check ((=)
      `eventually:(I->bool)->(I)net->bool` o fst o strip_comb o concl))) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; beal_pci_read_ub];
    DISCH_TAC] THEN
  beal_pci_read_pack_asym_tac [beal_asym_pack]);;

(* The packed family of requests is a request of the packed series on the    *)
(* carriers of the packed environments, and its reading is a reading         *)
let BEAL_PCI_READ_PACK_MK_READ = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A (p:I->beal_pci_request_j).
        (!i. beal_pc_envs (A i)) /\
        (!i. beal_pci_request v (lab i)
               (\j. beal_cone_env_carrier (A i j)) (p i))
        ==> beal_pci_request (beal_asym_tensor u v) (\z. lab (FST z) (SND z))
              (\z. beal_cone_env_carrier (A (FST z) (SND z)))
              (beal_pci_request_pack p) /\
            beal_pci_read (beal_asym_tensor u v) (\z. lab (FST z) (SND z))
              (\z. A (FST z) (SND z))
              (beal_pci_read_mk (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z))
                 (beal_pci_request_pack p))`,
  ASM_SIMP_TAC[BEAL_PCI_REQUEST_PACK; BEAL_PCI_READ_MK;
    BEAL_PCI_READ_PACK_TENSOR_ENVS]);;

let BEAL_PCI_READ_MK_PACK_MONO = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (p:I->beal_pci_request_j) (q:I->beal_pci_request_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_envs (A i)) /\
        (!i. beal_pci_request v (lab i)
               (\j. beal_cone_env_carrier (A i j)) (p i)) /\
        (!i. beal_pci_request v (lab i)
               (\j. beal_cone_env_carrier (A i j)) (q i)) /\
        eventually
         (\i. beal_pci_read_le (beal_pci_read_mk v (lab i) (A i) (p i))
                               (beal_pci_read_mk v (lab i) (A i) (q i))) u
        ==> beal_pci_read_le
              (beal_pci_read_mk (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z))
                 (beal_pci_request_pack p))
              (beal_pci_read_mk (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z))
                 (beal_pci_request_pack q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_asym_tensor (u:(I)net) (v:(J)net)`;
    `\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z)`;
    `\z:I#J. (A:I->J->beal_env) (FST z) (SND z)`;
    `beal_pci_read_mk (beal_asym_tensor (u:(I)net) (v:(J)net))
       (\z. (lab:I->J->beal_pm) (FST z) (SND z))
       (\z. (A:I->J->beal_env) (FST z) (SND z))
       (beal_pci_request_pack (p:I->beal_pci_request_j))`;
    `beal_pci_read_mk (beal_asym_tensor (u:(I)net) (v:(J)net))
       (\z. (lab:I->J->beal_pm) (FST z) (SND z))
       (\z. (A:I->J->beal_env) (FST z) (SND z))
       (beal_pci_request_pack (q:I->beal_pci_request_j))`]
   BEAL_PCI_READ_LE_IFF_UB_ZERO) THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_PACK_MK_READ;
    BEAL_PCI_READ_PACK_TENSOR_SERIES] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `A:I->J->beal_env`;
    `p:I->beal_pci_request_j`; `q:I->beal_pci_request_j`;
    `\(i:I) (j:J). &0`] BEAL_PCI_READ_UB_MK_PACK) THEN
  ASM_SMT_TAC[beal_asym_pack; EVENTUALLY_MONO; BEAL_PCI_READ_UB_ZERO;
    BEAL_PCI_READ_MK]);;

let BEAL_PCI_READ_UB_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (R:I->beal_probe_j) (S:I->beal_probe_j) d.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_read v (lab i) (A i) (R i)) /\
        (!i. beal_pci_read v (lab i) (A i) (S i)) /\
        eventually (\i. beal_pci_read_ub v (lab i) (A i) (R i) (S i) (d i)) u
        ==> beal_pci_read_ub (beal_asym_tensor u v) (\z. lab (FST z) (SND z))
              (\z. A (FST z) (SND z))
              (beal_pci_read_pack u v lab A R) (beal_pci_read_pack u v lab A S)
              (beal_asym_pack d)`,
  ASM_SIMP_TAC[beal_pci_read_pack; BEAL_PCI_READ_UB_MK_PACK; BEAL_PCI_READ_REP;
    BEAL_PCI_READ_MK_REP; BEAL_PCI_READ_ENVS]);;

let BEAL_PCI_READ_PACK_MONO = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (R:I->beal_probe_j) (S:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_read v (lab i) (A i) (R i)) /\
        (!i. beal_pci_read v (lab i) (A i) (S i)) /\
        eventually (\i. beal_pci_read_le (R i) (S i)) u
        ==> beal_pci_read_le (beal_pci_read_pack u v lab A R)
                             (beal_pci_read_pack u v lab A S)`,
  ASM_SIMP_TAC[beal_pci_read_pack; BEAL_PCI_READ_MK_PACK_MONO;
    BEAL_PCI_READ_REP; BEAL_PCI_READ_MK_REP; BEAL_PCI_READ_ENVS]);;

(* The representative rule *)
let BEAL_PCI_READ_PACK_EQ_MK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (R:I->beal_probe_j) (p:I->beal_pci_request_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_read v (lab i) (A i) (R i)) /\
        (!i. beal_pci_request v (lab i)
               (\j. beal_cone_env_carrier (A i j)) (p i)) /\
        eventually (\i. R i = beal_pci_read_mk v (lab i) (A i) (p i)) u
        ==> beal_pci_read_pack u v lab A R =
            beal_pci_read_mk (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z))
              (beal_pci_request_pack p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_pack] THEN
  ASM_SMT_TAC[BEAL_PCI_READ_LE_ANTISYM; BEAL_PCI_READ_MK_PACK_MONO;
    BEAL_PCI_READ_REP; BEAL_PCI_READ_MK_REP; BEAL_PCI_READ_ENVS;
      EVENTUALLY_MONO; BEAL_PCI_READ_LE_REFL]);;

let BEAL_PCI_READ_COST_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A (R:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_read v (lab i) (A i) (R i))
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_pci_read_cost (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z))
                 (beal_pci_read_pack u v lab A R))
              (beal_asym_pack (\i. beal_pci_read_cost v (lab i) (A i) (R i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_PACK_TENSOR_SERIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i:I. beal_pc_envs ((A:I->J->beal_env) i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PCI_READ_ENVS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_PACK_TENSOR_ENVS) THEN
  REWRITE_TAC[beal_pci_read_cost; beal_pci_read_pack] THEN
  MP_TAC(ISPECL
   [`beal_asym_tensor (u:(I)net) (v:(J)net)`;
    `\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z)`;
    `\z:I#J. (A:I->J->beal_env) (FST z) (SND z)`;
    `beal_pci_ctx_base (\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z))
                       (\z. (A:I->J->beal_env) (FST z) (SND z))`;
    `beal_pci_request_pack
       (\i:I. beal_pci_read_rep (v:(J)net) ((lab:I->J->beal_pm) i)
                ((A:I->J->beal_env) i) ((R:I->beal_probe_j) i))`;
    `\(z:I#J) (x:idx). x`] BEAL_PCI_CTX_EVAL_MK) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_ASSIGNS_BASE; BEAL_PCI_CTX_BASE;
    BEAL_PCI_READ_PACK_MK_READ; BEAL_PCI_READ_REP] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`;
    `beal_pci_ctx_base (\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z))
                       (\z. (A:I->J->beal_env) (FST z) (SND z))`;
    `\i:I. beal_pci_ctx_base ((lab:I->J->beal_pm) i) ((A:I->J->beal_env) i)`;
    `\i:I. beal_pci_read_rep (v:(J)net) ((lab:I->J->beal_pm) i)
             ((A:I->J->beal_env) i) ((R:I->beal_probe_j) i)`;
    `\(z:I#J) (x:idx). x`] BEAL_PCI_CTX_SLICES_CHARGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[beal_pci_ctx_slices; BEAL_PCI_CTX_BASE_CLAUSES] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  beal_pci_read_pack_asym_tac [beal_pci_ctx_eval; beal_asym_pack]);;

(* The constructors of requests and rigs are pointwise in the index, so      *)
(* packing commutes with them as an EQUATION of the tuples (used in the      *)
(* proofs of BEAL_PCI_READ_PACK_SUP, _PACK_TAP_SEQ,                          *)
(* BEAL_PCI_READ_REALIZES_PACK): unfold the definitions                      *)
let BEAL_PCI_READ_PACK_EQ_JOIN = prove
 (`!(lab:I->J->beal_pm) (p:I->beal_pci_request_j) (q:I->beal_pci_request_j).
        beal_pci_request_pack
          (\i. beal_pci_request_join (lab i) (p i) (q i)) =
        beal_pci_request_join (\z. lab (FST z) (SND z))
          (beal_pci_request_pack p) (beal_pci_request_pack q)`,
  REWRITE_TAC[beal_pci_request_pack; beal_pci_request_join;
              beal_pci_raw_pack; beal_pci_raw_prod;
              beal_pci_request_grp; beal_pci_request_raw;
              beal_pci_request_fun; beal_pci_raw_grp; beal_pci_raw_env;
              beal_pci_raw_body; beal_pci_raw_car]);;

let BEAL_PCI_READ_PACK_EQ_TAP = prove
 (`!(lab:I->J->beal_pm) (X:I->J->idx->bool) a (f:I->J->idx->B).
        beal_pci_request_pack
          (\i. beal_pci_request_tap (lab i) (X i) (a i) (f i)) =
        beal_pci_request_tap (\z. lab (FST z) (SND z))
          (\z. X (FST z) (SND z)) (\z. a (FST z) (SND z))
          (\z. f (FST z) (SND z))`,
  REWRITE_TAC[beal_pci_request_pack; beal_pci_request_tap;
              beal_pci_request_of_body;
              beal_pci_raw_pack; beal_pci_raw_of_body;
              beal_pci_request_grp; beal_pci_request_raw;
              beal_pci_request_fun; beal_pci_raw_grp; beal_pci_raw_env;
              beal_pci_raw_body]);;

let BEAL_PCI_READ_PACK_EQ_BASIC = prove
 (`!(lab:I->J->beal_pm) (X:I->J->idx->bool) (b:I->J->beal_body).
        beal_pci_rig_pack (\i. beal_pci_rig_basic (lab i) (X i) (b i)) =
        beal_pci_rig_basic (\z. lab (FST z) (SND z))
          (\z. X (FST z) (SND z)) (\z. b (FST z) (SND z))`,
  REWRITE_TAC[beal_pci_rig_pack; beal_pci_rig_basic; beal_pci_rig_body;
              beal_pci_rig_fee; beal_asym_pack]);;

(* The sup is the internal beal_pci_read_sup, on the left of the series      *)
(* (v,lab i), on the right of the packed series                              *)
let BEAL_PCI_READ_PACK_SUP = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (R:I->beal_probe_j) (S:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_read v (lab i) (A i) (R i)) /\
        (!i. beal_pci_read v (lab i) (A i) (S i))
        ==> beal_pci_read_pack u v lab A
              (\i. beal_pci_read_sup v (lab i) (A i) (R i) (S i)) =
            beal_pci_read_sup (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z))
              (beal_pci_read_pack u v lab A R)
              (beal_pci_read_pack u v lab A S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i:I. beal_pc_envs ((A:I->J->beal_env) i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PCI_READ_ENVS];
      ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_PACK_TENSOR_ENVS) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `A:I->J->beal_env`;
    `\i:I. beal_pci_read_sup (v:(J)net) ((lab:I->J->beal_pm) i)
             ((A:I->J->beal_env) i) ((R:I->beal_probe_j) i)
             ((S:I->beal_probe_j) i)`;
    `\i:I. beal_pci_request_join ((lab:I->J->beal_pm) i)
             (beal_pci_read_rep (v:(J)net) (lab i) ((A:I->J->beal_env) i)
                ((R:I->beal_probe_j) i))
             (beal_pci_read_rep v (lab i) (A i) ((S:I->beal_probe_j) i))`]
   BEAL_PCI_READ_PACK_EQ_MK) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_SUP; BEAL_PCI_REQUEST_JOIN; ALWAYS_EVENTUALLY;
     beal_pci_read_sup; BEAL_PCI_READ_REP];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[BEAL_PCI_READ_PACK_EQ_JOIN; beal_pci_read_pack] THEN
  ASM_SMT_TAC[BEAL_PCI_READ_MK_JOIN; BEAL_PCI_READ_PACK_MK_READ;
    BEAL_PCI_READ_REP; BEAL_PCI_READ_PACK_TENSOR_SERIES]);;

(* f with values in any types *)
let BEAL_PCI_READ_PACK_TAP_SEQ = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A a (f:I->J->idx->B).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_envs (A i))
        ==> beal_pci_read_pack u v lab A
              (\i. beal_pci_read_tap_seq v (lab i) (A i) (a i) (f i)) =
            beal_pci_read_tap_seq (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z))
              (\z. a (FST z) (SND z)) (\z. f (FST z) (SND z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `A:I->J->beal_env`;
    `\i:I. beal_pci_read_tap_seq (v:(J)net) ((lab:I->J->beal_pm) i)
             ((A:I->J->beal_env) i) ((a:I->J->real^2) i)
             ((f:I->J->idx->B) i)`;
    `\i:I. beal_pci_request_tap ((lab:I->J->beal_pm) i)
             (\j. beal_cone_env_carrier ((A:I->J->beal_env) i j))
             ((a:I->J->real^2) i) ((f:I->J->idx->B) i)`]
   BEAL_PCI_READ_PACK_EQ_MK) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_TAP_SEQ; BEAL_PCI_REQUEST_TAP; beal_pc_envs;
     ALWAYS_EVENTUALLY; beal_pci_read_tap_seq];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[BEAL_PCI_READ_PACK_EQ_TAP; beal_pci_read_tap_seq]);;

(* The r i are rigs on the carriers of A i with the seed environments B i *)
let BEAL_PCI_READ_MODELS_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A B (R:I->beal_probe_j)
    (r:I->beal_pci_rig_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_read v (lab i) (A i) (R i)) /\
        (!i. beal_pci_rig v (lab i) (\j. beal_cone_env_carrier (A i j))
                          (B i) (r i)) /\
        eventually
         (\i. beal_pci_read_models v (lab i) (A i) (B i) (R i) (r i)) u
        ==> beal_pci_read_models (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z))
              (\z. A (FST z) (SND z)) (\z. B (FST z) (SND z))
              (beal_pci_read_pack u v lab A R) (beal_pci_rig_pack r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [beal_pci_read_models] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_PACK_SLICES) THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_ENVS] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:I->beal_pci_ctx_j` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `\i:I. beal_pci_read_rep (v:(J)net) ((lab:I->J->beal_pm) i)
             ((A:I->J->beal_env) i) ((R:I->beal_probe_j) i)`) THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_MK_REP; BEAL_PCI_READ_REP] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`B:I->J->beal_env`;
    `r:I->beal_pci_rig_j`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`;
    `\i:I. beal_pci_ctx_eval (v:(J)net) ((lab:I->J->beal_pm) i)
             ((H:I->beal_pci_ctx_j) i) ((A:I->J->beal_env) i)
             ((R:I->beal_probe_j) i) (\j. (x:I#J->idx->idx) (i,j))`;
    `\(i:I) (j:J).
        beal_pci_ctx_price ((lab:I->J->beal_pm) i)
          (beal_pci_ctx_run (lab i)
             (\j. beal_cone_env_carrier ((A:I->J->beal_env) i j))
             ((H:I->beal_pci_ctx_j) i) ((B:I->J->beal_env) i)
             ((r:I->beal_pci_rig_j) i) (\j. (x:I#J->idx->idx) (i,j))) j -
        beal_pci_ctx_price (lab i) (H i) j - beal_pci_rig_fee (r i) j`]
   BEAL_ASYM_PACK_CONGR) THEN
  ANTS_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check ((=)
      `eventually:(I->bool)->(I)net->bool` o fst o strip_comb o concl))) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; beal_pci_read_models];
    DISCH_TAC] THEN
  beal_pci_read_pack_asym_tac
   [beal_pci_read_pack; BEAL_PCI_RIG_PACK_CLAUSES; beal_asym_pack]);;

(* b i j is a body on the carrier of A i j for the laboratory lab i j *)
let BEAL_PCI_READ_REALIZES_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A (R:I->beal_probe_j) b.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_read v (lab i) (A i) (R i)) /\
        (!i j. beal_cone_body (lab i j) (beal_cone_env_carrier (A i j))
                              (b i j)) /\
        eventually (\i. beal_pci_read_realizes v (lab i) (A i) (R i) (b i)) u
        ==> beal_pci_read_realizes (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z))
              (beal_pci_read_pack u v lab A R) (\z. b (FST z) (SND z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_asym_tensor (u:(I)net) (v:(J)net)`;
    `\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z)`;
    `\z:I#J. (A:I->J->beal_env) (FST z) (SND z)`;
    `beal_pci_read_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
       (A:I->J->beal_env) (R:I->beal_probe_j)`;
    `\z:I#J. (b:I->J->beal_body) (FST z) (SND z)`]
   BEAL_PCI_READ_MODELS_BASIC) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_PACK; BEAL_PCI_READ_PACK_TENSOR_SERIES];
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `A:I->J->beal_env`;
    `\(i:I) (j:J). beal_cone_env_atom beal_cone_sector_default {ixunit}`;
    `R:I->beal_probe_j`;
    `\i:I. beal_pci_rig_basic ((lab:I->J->beal_pm) i)
             (\j. beal_cone_env_carrier ((A:I->J->beal_env) i j))
             ((b:I->J->beal_body) i)`]
   BEAL_PCI_READ_MODELS_PACK) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RIG_BASIC; beal_pc_envs; EVENTUALLY_MONO;
     BEAL_PCI_READ_MODELS_BASIC; BEAL_PCI_READ_ENVS];
    REWRITE_TAC[BEAL_PCI_READ_PACK_EQ_BASIC]]);;

(* The data of the blends are the families B, r0, r1, rm; the blend of the   *)
(* packs is made of their packs, which the statement names                   *)
let BEAL_PCI_READ_BLEND_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A t
    (R:I->beal_probe_j) (S:I->beal_probe_j) (Rm:I->beal_probe_j)
    B (r0:I->beal_pci_rig_j) (r1:I->beal_pci_rig_j) (rm:I->beal_pci_rig_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_read v (lab i) (A i) (R i)) /\
        (!i. beal_pci_read v (lab i) (A i) (S i)) /\
        (!i. beal_pci_read v (lab i) (A i) (Rm i)) /\
        (!i. beal_pci_read_blend v (lab i) (A i) t (R i) (S i) (Rm i)
                                 (B i) (r0 i) (r1 i) (rm i))
        ==> beal_pci_read_blend (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z)) t
              (beal_pci_read_pack u v lab A R)
              (beal_pci_read_pack u v lab A S)
              (beal_pci_read_pack u v lab A Rm)
              (\z. B (FST z) (SND z))
              (beal_pci_rig_pack r0) (beal_pci_rig_pack r1)
              (beal_pci_rig_pack rm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[beal_pci_read_blend; FORALL_AND_THM] o
    check (beal_pci_read_pack_has "beal_pci_read_blend")) THEN
  ASM_SIMP_TAC[beal_pci_read_blend; BEAL_PCI_RIG_PACK] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_MODELS_PACK; ALWAYS_EVENTUALLY];
    ASM_SMT_TAC[BEAL_PCI_READ_MODELS_PACK; ALWAYS_EVENTUALLY];
    ASM_SMT_TAC[BEAL_PCI_READ_MODELS_PACK; ALWAYS_EVENTUALLY];
    REWRITE_TAC[BEAL_ASYM_EVENTUALLY_TENSOR; BEAL_PCI_RIG_PACK_CLAUSES] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`u:(I)net`; `v:(J)net`;
      `\i:I. beal_pci_rig_fee ((rm:I->beal_pci_rig_j) i)`;
      `\(i:I) (j:J). (&1 - t) * beal_pci_rig_fee ((r0:I->beal_pci_rig_j) i) j +
                     t * beal_pci_rig_fee ((r1:I->beal_pci_rig_j) i) j`]
     BEAL_ASYM_PACK_CONGR) THEN
    ASM_SIMP_TAC[ALWAYS_EVENTUALLY; BEAL_PCI_RIG_PACK_CLAUSES;
      beal_asym_pack]]);;

let BEAL_PCI_READ_INTERP_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (R:I->beal_probe_j) (S:I->beal_probe_j) (Rm:I->beal_probe_j) t.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_read v (lab i) (A i) (R i)) /\
        (!i. beal_pci_read v (lab i) (A i) (S i)) /\
        (!i. beal_pci_read v (lab i) (A i) (Rm i)) /\
        eventually
         (\i. beal_pci_read_interp v (lab i) (A i) t (R i) (S i) (Rm i)) u
        ==> beal_pci_read_interp (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) (\z. A (FST z) (SND z)) t
              (beal_pci_read_pack u v lab A R)
              (beal_pci_read_pack u v lab A S)
              (beal_pci_read_pack u v lab A Rm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [beal_pci_read_interp] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i:I. ?a b c Bd r0 r1 rm.
        beal_pci_read (v:(J)net) ((lab:I->J->beal_pm) i)
                      ((A:I->J->beal_env) i) a /\
        beal_pci_read v (lab i) (A i) b /\
        beal_pci_read v (lab i) (A i) c /\
        beal_pci_read_blend v (lab i) (A i) t a b c Bd r0 r1 rm /\
        (beal_pci_read_interp v (lab i) (A i) t
           ((R:I->beal_probe_j) i) ((S:I->beal_probe_j) i)
           ((Rm:I->beal_probe_j) i)
         ==> beal_pci_read_ub v (lab i) (A i) a (R i) (\j. e) /\
             beal_pci_read_ub v (lab i) (A i) b (S i) (\j. e) /\
             beal_pci_read_ub v (lab i) (A i) (Rm i) c (\j. e))`
  MP_TAC THENL
   [X_GEN_TAC `i:I` THEN
    ASM_CASES_TAC
     `beal_pci_read_interp (v:(J)net) ((lab:I->J->beal_pm) i)
        ((A:I->J->beal_env) i) t ((R:I->beal_probe_j) i)
        ((S:I->beal_probe_j) i) ((Rm:I->beal_probe_j) i)` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_SMT_TAC[beal_pci_read_interp];
      MP_TAC(ISPECL
       [`v:(J)net`; `(lab:I->J->beal_pm) i`; `(A:I->J->beal_env) i`;
        `t:real`; `(R:I->beal_probe_j) i`] BEAL_PCI_READ_BLEND_REFL) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pci_read_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
       (A:I->J->beal_env) (a:I->beal_probe_j)`;
    `beal_pci_read_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
       (A:I->J->beal_env) (b:I->beal_probe_j)`;
    `beal_pci_read_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
       (A:I->J->beal_env) (c:I->beal_probe_j)`] THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_PACK] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`\z:I#J. (Bd:I->J->beal_env) (FST z) (SND z)`;
      `beal_pci_rig_pack (r0:I->beal_pci_rig_j)`;
      `beal_pci_rig_pack (r1:I->beal_pci_rig_j)`;
      `beal_pci_rig_pack (rm:I->beal_pci_rig_j)`] THEN
    MATCH_MP_TAC BEAL_PCI_READ_BLEND_PACK THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `A:I->J->beal_env`;
      `a:I->beal_probe_j`; `R:I->beal_probe_j`; `\(i:I) (j:J). (e:real)`]
     BEAL_PCI_READ_UB_PACK);
    MP_TAC(ISPECL
     [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `A:I->J->beal_env`;
      `b:I->beal_probe_j`; `S:I->beal_probe_j`; `\(i:I) (j:J). (e:real)`]
     BEAL_PCI_READ_UB_PACK);
    MP_TAC(ISPECL
     [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `A:I->J->beal_env`;
      `Rm:I->beal_probe_j`; `c:I->beal_probe_j`; `\(i:I) (j:J). (e:real)`]
     BEAL_PCI_READ_UB_PACK)] THEN
  ASM_SMT_TAC[beal_asym_pack; EVENTUALLY_MONO]);;

type_invention_error := false;;
