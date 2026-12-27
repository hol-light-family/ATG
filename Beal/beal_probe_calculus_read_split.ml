(* ========================================================================= *)
(* Packed requests and rigs; the slices of a context of the packed series.   *)
(*                                                                           *)
(*   beal_pci_request_pack p       the pack of a family p of requests        *)
(*   beal_pci_rig_pack r           the pack of a family r of rigs            *)
(*   beal_pci_ctx_slices u G H     for almost all i along u the context H i  *)
(*                                 is the slice at i of the context G of the *)
(*                                 packed series                             *)
(*                                                                           *)
(* Theorems: BEAL_PCI_CTX_SLICES_EXISTS, _CTX_SLICES_PRICE,                  *)
(* _CTX_SLICES_CHARGE, _CTX_SLICES_RUN,                                      *)
(* _CTX_ASSIGNS_SLICES_EXISTS; BEAL_PCI_REQUEST_PACK_CLAUSES,                *)
(* BEAL_PCI_RIG_PACK_CLAUSES (the components of the packed request and rig,  *)
(* with the projections folded: rewrite with these, not with the             *)
(* definitions) and BEAL_PCI_REQUEST_PACK, BEAL_PCI_RIG_PACK (a packed       *)
(* family of requests or rigs of the series (v,lab i) is a request or rig of *)
(* the packed series). The lemma beal_pci_read_split_ctx serves the proof of *)
(* BEAL_PCI_CTX_SLICES_EXISTS.                                               *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; maps    *)
(* between families are x:I->idx->idx, meaningful on the carriers;           *)
(* asymptotic quantities are representatives with beal_asym_eq,              *)
(* beal_asym_le) are in the head of Beal/beal_probe_calculus_raw_probes.ml.  *)
(* - A family of series is lab:I->J->beal_pm with the nets u:(I)net,         *)
(*   v:(J)net; the series number i is (v,lab i) and the packed series is the *)
(*   pair of beal_asym_tensor u v and \z. lab (FST z) (SND z) (the two       *)
(*   arguments of the internal constants on the packed side, index type I#J; *)
(*   beal_pc_series_pack u v lab is this pair).                              *)
(* - A context of the packed series is G:(I#J->beal_env)#(I#J->beal_body);   *)
(*   a family of contexts of the series (v,lab i) is H:I->beal_pci_ctx_j;    *)
(*   the maps on the carriers of G are x:I#J->idx->idx, and their part at i  *)
(*   is \j. x (i,j). Families A, B, X indexed by i and j are curried         *)
(*   (A:I->J->beal_env) and \z. A (FST z) (SND z) on the packed side.        *)
(* - The pack of a family d of asymptotic quantities is beal_asym_pack d,    *)
(*   compared along beal_asym_tensor u v.                                    *)
(* - BEAL_PCI_CTX_SLICES_PRICE, _CTX_SLICES_CHARGE,                          *)
(*   _CTX_SLICES_RUN have no typing hypothesis: they are proved from the     *)
(*   definitions for arbitrary G, H, p, r, x.                                *)
(* - BEAL_PCI_CTX_SLICES_EXISTS: the conclusion says that the slices are     *)
(*   contexts of the series (v,lab i) and have the carriers of G at every    *)
(*   (i,j). No hypothesis on u (it holds for every net u).                   *)
(* - BEAL_PCI_CTX_ASSIGNS_SLICES_EXISTS: the same two typing conjuncts for   *)
(*   the slices, and b is a family of bodies on the carriers of G;           *)
(*   hypotheses lib_ultrafilter u, the series (v,lab i), G a context of the  *)
(*   packed series, x typed on the carriers of G.                            *)
(*                                                                           *)
(* The cost laws. No statement mentions them and no proof of the file cites  *)
(* one: BEAL_PCI_CTX_ASSIGNS_SLICES_EXISTS uses them through                 *)
(* BEAL_PCI_CTX_AT_BODY of Beal/beal_probe_calculus_free_probes.ml. The file *)
(* has no needs line for Beal/beal_cone.ml (it is loaded by                  *)
(* Beal/beal_probe_calculus_free_probes.ml).                                 *)
(* Inputs: Beal/beal_probe_calculus_read_model.ml.                           *)
(*                                                                           *)
(* The proof of BEAL_PCI_CTX_ASSIGNS_SLICES_EXISTS: b is the family of the   *)
(* taps at 0 along x, the slices are those of the context with b added       *)
(* (BEAL_PCI_CTX_SLICES_EXISTS), that b is free is the second half of        *)
(* beal_pci_ctx_assigns, and on the indices i where the slices agree the     *)
(* assignment is local by the environments and holds by                      *)
(* BEAL_PCI_CTX_AT_BODY (the body of the slice ends with the tap, and        *)
(* tap + tap = tap). The packed pair of the nets and laboratories is a       *)
(* series by BEAL_ASYM_TENSOR_ULTRAFILTER. A helper (OCaml, no theorem):     *)
(* beal_pci_read_split_has (picks the assumption that mentions a constant).  *)
(*                                                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_model.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Packed requests and rigs, slices of a context of the packed series.       *)
(* ------------------------------------------------------------------------- *)

let beal_pci_request_pack = new_definition
 `beal_pci_request_pack (p:I->beal_pci_request_j) =
    ((\z:I#J. beal_pci_request_grp (p (FST z)) (SND z)),
     beal_pci_raw_pack (\i. beal_pci_request_raw (p i)),
     (\z:I#J. beal_pci_request_fun (p (FST z)) (SND z)))`;;

let beal_pci_rig_pack = new_definition
 `beal_pci_rig_pack (r:I->beal_pci_rig_j) =
    ((\z:I#J. beal_pci_rig_body (r (FST z)) (SND z)),
     beal_asym_pack (\i. beal_pci_rig_fee (r i)))`;;

(* For almost all i along u the context H i is the slice of G at i *)
let beal_pci_ctx_slices = new_definition
 `beal_pci_ctx_slices (u:(I)net)
                     (G:(I#J->beal_env)#(I#J->beal_body))
                     (H:I->beal_pci_ctx_j) <=>
    eventually
     (\i. !j. beal_pci_ctx_env G (i,j) = beal_pci_ctx_env (H i) j /\
              beal_pci_ctx_body G (i,j) = beal_pci_ctx_body (H i) j) u`;;

(* ------------------------------------------------------------------------- *)
(* The unfolding clauses of the packed requests and rigs, and their typing.  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_REQUEST_PACK_CLAUSES = prove
 (`(!(p:I->beal_pci_request_j).
        beal_pci_request_grp (beal_pci_request_pack p) =
        (\z:I#J. beal_pci_request_grp (p (FST z)) (SND z))) /\
   (!(p:I->beal_pci_request_j).
        beal_pci_request_raw (beal_pci_request_pack p) =
        beal_pci_raw_pack (\i. beal_pci_request_raw (p i))) /\
   (!(p:I->beal_pci_request_j).
        beal_pci_request_fun (beal_pci_request_pack p) =
        (\z:I#J. beal_pci_request_fun (p (FST z)) (SND z)))`,
  REWRITE_TAC[beal_pci_request_pack; beal_pci_request_grp;
              beal_pci_request_raw; beal_pci_request_fun]);;

let BEAL_PCI_RIG_PACK_CLAUSES = prove
 (`(!(r:I->beal_pci_rig_j).
        beal_pci_rig_body (beal_pci_rig_pack r) =
        (\z:I#J. beal_pci_rig_body (r (FST z)) (SND z))) /\
   (!(r:I->beal_pci_rig_j).
        beal_pci_rig_fee (beal_pci_rig_pack r) =
        beal_asym_pack (\i. beal_pci_rig_fee (r i)))`,
  REWRITE_TAC[beal_pci_rig_pack; beal_pci_rig_body; beal_pci_rig_fee]);;

(* A packed family of requests is a request of the packed series *)
let BEAL_PCI_REQUEST_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) X (p:I->beal_pci_request_j).
        (!i. beal_pci_request v (lab i) (X i) (p i))
        ==> beal_pci_request (beal_asym_tensor u v) (\z. lab (FST z) (SND z))
              (\z. X (FST z) (SND z)) (beal_pci_request_pack p)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_request; BEAL_PCI_REQUEST_PACK_CLAUSES;
    FORALL_AND_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o ISPECL [`u:(I)net`] o MATCH_MP BEAL_PCI_RAW_PACK) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* A packed family of rigs is a rig of the packed series (by                 *)
(* BEAL_ASYM_EVENTUALLY_TENSOR)                                              *)
let BEAL_PCI_RIG_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) X B (r:I->beal_pci_rig_j).
        (!i. beal_pci_rig v (lab i) (X i) (B i) (r i))
        ==> beal_pci_rig (beal_asym_tensor u v) (\z. lab (FST z) (SND z))
              (\z. X (FST z) (SND z)) (\z. B (FST z) (SND z))
              (beal_pci_rig_pack r)`,
  ASM_SIMP_TAC[beal_pci_rig; BEAL_PCI_RIG_PACK_CLAUSES;
    BEAL_ASYM_EVENTUALLY_TENSOR; ALWAYS_EVENTUALLY]);;

(* ------------------------------------------------------------------------- *)
(* The theorems on the slices.                                               *)
(* ------------------------------------------------------------------------- *)

(* A pair of a family of environments and a family of bodies is a context    *)
(* (the definition of beal_pci_ctx at a pair; helper of                      *)
(* BEAL_PCI_CTX_SLICES_EXISTS)                                               *)
let beal_pci_read_split_ctx = prove
 (`!(v:(J)net) (L:J->beal_pm) A b.
        (!j. FINITE (beal_cone_env_carrier (A j)) /\
             ~(beal_cone_env_carrier (A j) = {})) /\
        (!j. beal_cone_body (L j) (beal_cone_env_carrier (A j)) (b j)) /\
        eventually
         (\j. beal_cone_body_sep (L j) (beal_cone_env_carrier (A j)) (b j)) v
        ==> beal_pci_ctx v L (A,b)`,
  REWRITE_TAC[beal_pci_ctx; beal_pci_ctx_car; beal_pci_ctx_body]);;

(* The slices exist, and have the carriers of G. The witness: the slice of   *)
(* G at i where its bodies are separated along v, the base context of the    *)
(* environments of G at i otherwise.                                         *)
let BEAL_PCI_CTX_SLICES_EXISTS = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
    (G:(I#J->beal_env)#(I#J->beal_body)).
        (!i. beal_pc_series (v,lab i)) /\
        beal_pci_ctx (beal_asym_tensor u v) (\z. lab (FST z) (SND z)) G
        ==> ?H. (!i. beal_pci_ctx v (lab i) (H i)) /\
                (!i j. beal_pci_ctx_car (H i) j = beal_pci_ctx_car G (i,j)) /\
                beal_pci_ctx_slices u G H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [beal_pci_ctx; beal_pci_ctx_car; beal_pci_ctx_body;
    BEAL_ASYM_EVENTUALLY_TENSOR; FORALL_PAIR_THM]) THEN
  EXISTS_TAC
   `\i:I. if eventually
            (\k:J. beal_cone_body_sep (lab i k)
                    (beal_cone_env_carrier
                      (FST (G:(I#J->beal_env)#(I#J->beal_body)) (i,k)))
                    (SND G (i,k))) v
          then ((\j. FST G (i,j)),(\j. SND G (i,j)))
          else beal_pci_ctx_base (lab i) (\j. FST G (i,j))` THEN
  REWRITE_TAC[beal_pci_ctx_slices; beal_pci_ctx_car; beal_pci_ctx_env;
              beal_pci_ctx_body] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_pci_read_split_ctx; BEAL_PCI_CTX_BASE; beal_pc_envs];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[beal_pci_ctx_base];
    FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[]]);;

let BEAL_PCI_CTX_SLICES_PRICE = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
    (G:(I#J->beal_env)#(I#J->beal_body)) H.
        beal_pci_ctx_slices u G H
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_pci_ctx_price (\z. lab (FST z) (SND z)) G)
              (beal_asym_pack (\i. beal_pci_ctx_price (lab i) (H i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_slices] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN
  REWRITE_TAC[BEAL_ASYM_EVENTUALLY_TENSOR] THEN POP_ASSUM MP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SIMP_TAC[ALWAYS_EVENTUALLY; beal_asym_pack; beal_pci_ctx_price;
    beal_pci_ctx_car; beal_pci_ctx_env]);;

let BEAL_PCI_CTX_SLICES_CHARGE = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
    (G:(I#J->beal_env)#(I#J->beal_body)) H (p:I->beal_pci_request_j) x.
        beal_pci_ctx_slices u G H
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_pci_ctx_charge (\z. lab (FST z) (SND z)) G
                 (beal_pci_request_pack p) x)
              (beal_asym_pack
                 (\i. beal_pci_ctx_charge (lab i) (H i) (p i) (\j. x (i,j))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_slices] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_MK_CONGR THEN
  REWRITE_TAC[BEAL_ASYM_EVENTUALLY_TENSOR] THEN POP_ASSUM MP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `j:J` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:J`) THEN
  REWRITE_TAC[beal_asym_pack; beal_pci_ctx_charge; beal_pci_ctx_inc;
              beal_pci_ctx_price; beal_pci_ctx_att; beal_pci_raw_seed;
              BEAL_PCI_REQUEST_PACK_CLAUSES; beal_pci_raw_pack;
              beal_pci_ctx_env; beal_pci_ctx_body; beal_pci_ctx_car;
              beal_pci_raw_grp; beal_pci_raw_env; beal_pci_raw_body;
              beal_pci_raw_car] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let BEAL_PCI_CTX_SLICES_RUN = prove
 (`!(u:(I)net) (lab:I->J->beal_pm) (X:I->J->idx->bool) (B:I->J->beal_env)
    (G:(I#J->beal_env)#(I#J->beal_body)) H (r:I->beal_pci_rig_j) x.
        beal_pci_ctx_slices u G H
        ==> beal_pci_ctx_slices u
              (beal_pci_ctx_run (\z. lab (FST z) (SND z))
                 (\z. X (FST z) (SND z)) G (\z. B (FST z) (SND z))
                 (beal_pci_rig_pack r) x)
              (\i. beal_pci_ctx_run (lab i) (X i) (H i) (B i) (r i)
                     (\j. x (i,j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_slices] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SMT_TAC[beal_pci_ctx_run; BEAL_PCI_RIG_PACK_CLAUSES; beal_pci_ctx_env;
    beal_pci_ctx_body; beal_pci_ctx_car]);;

(* The assumption of the goal that mentions the constant c *)
let beal_pci_read_split_has (c:string) (th:thm) : bool =
  can (find_term (fun t -> is_const t && fst(dest_const t) = c)) (concl th);;

(* Assignments split after a free addition (b is a family of bodies on the   *)
(* carriers of G, the slices have the carriers of G)                         *)
let BEAL_PCI_CTX_ASSIGNS_SLICES_EXISTS = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm)
    (G:(I#J->beal_env)#(I#J->beal_body)) (A:I->J->beal_env) x.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        beal_pci_ctx (beal_asym_tensor u v) (\z. lab (FST z) (SND z)) G /\
        (!z c. c IN beal_pci_ctx_car G z
               ==> x z c IN beal_cone_env_carrier (A (FST z) (SND z))) /\
        beal_pci_ctx_assigns (beal_asym_tensor u v)
          (\z. lab (FST z) (SND z)) G (\z. A (FST z) (SND z)) x
        ==> ?b H. (!z. beal_cone_body (lab (FST z) (SND z))
                         (beal_pci_ctx_car G z) (b z)) /\
                  (!i. beal_pci_ctx v (lab i) (H i)) /\
                  (!i j. beal_pci_ctx_car (H i) j = beal_pci_ctx_car G (i,j)) /\
                  beal_pci_ctx_free (beal_asym_tensor u v)
                    (\z. lab (FST z) (SND z)) G b /\
                  beal_pci_ctx_slices u
                    (beal_pci_ctx_more (\z. lab (FST z) (SND z)) G b) H /\
                  eventually
                   (\i. beal_pci_ctx_assigns v (lab i) (H i) (A i)
                          (\j. x (i,j))) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `lib_ultrafilter (v:(J)net) /\
    (!i j. beal_cone_price_model ((lab:I->J->beal_pm) i j))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_SERIES_PAIR];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_CTX_FACTS) THEN
  ABBREV_TAC
   `b = \z:I#J. beal_cone_body_tap ((lab:I->J->beal_pm) (FST z) (SND z))
                  (beal_pci_ctx_car (G:(I#J->beal_env)#(I#J->beal_body)) z)
                  (vec 0) ((x:I#J->idx->idx) z)` THEN
  SUBGOAL_THEN
   `!z. beal_cone_body ((lab:I->J->beal_pm) (FST z) (SND z))
          (beal_pci_ctx_car (G:(I#J->beal_env)#(I#J->beal_body)) z)
          ((b:I#J->beal_body) z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_TAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`;
    `beal_pci_ctx_more (\z. (lab:I->J->beal_pm) (FST z) (SND z))
        (G:(I#J->beal_env)#(I#J->beal_body)) b`]
   BEAL_PCI_CTX_SLICES_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_MORE; BEAL_PC_SERIES_PAIR;
      BEAL_ASYM_TENSOR_ULTRAFILTER];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PCI_CTX_MORE_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:I->beal_pci_ctx_j` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`b:I#J->beal_body`; `H:I->beal_pci_ctx_j`] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[beal_pci_ctx_assigns; beal_pci_ctx_at; beal_pci_ctx_local;
                 BEAL_ASYM_EVENTUALLY_TENSOR] o
    check (beal_pci_read_split_has "beal_pci_ctx_assigns")) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    REWRITE_RULE[beal_pci_ctx_slices; BEAL_PCI_CTX_MORE_CLAUSES] o
    check (beal_pci_read_split_has "beal_pci_ctx_slices")) THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `eventually:(I->bool)->(I)net->bool` o fst o
    strip_comb o concl)) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SMT_TAC[beal_pci_ctx_assigns; beal_pci_ctx_local; EVENTUALLY_MONO;
    BEAL_PCI_CTX_AT_BODY; BEAL_CONE_BODY_ADD_ASSOC;
      BEAL_CONE_BODY_TAP_ADD_SELF]);;

type_invention_error := false;;
