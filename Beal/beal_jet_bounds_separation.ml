(* ========================================================================= *)
(* Additivity of the capacity of a finite sup of bounded probes (inherited   *)
(* from a larger family; assembled fibrewise); the finite sup of strips;     *)
(* for a frame: the sup of probes below the main probes of strips,           *)
(* additivity over pairwise disjoint strips, and, at an unramified prime,    *)
(* over the branches of one shift (the joint of all branches is the block)   *)
(* and over slots with disjoint strips on equal branches.                    *)
(*                                                                           *)
(*   BEAL_PC_B_PROBE_ADDITIVE_DOWN, _ADDITIVE_FIBERWISE                      *)
(*                               additivity of the capacity of a finite sup  *)
(*   beal_jets_strip_fsup S g    the finite sup of a family of strips, with  *)
(*                               BEAL_JETS_STRIP_FSUP (a strip),             *)
(*                               _FSUP_EMPTY, _FSUP_INSERT, _LE_FSUP,        *)
(*                               _FSUP_LE, _DISJOINT_FSUP                    *)
(*   BEAL_JETS_FRAME_LE_F_SUP, _ADDITIVE_SPLIT, _ADDITIVE_UNRAM,             *)
(*   _JOINT_UNRAM, _ADDITIVE_SLOTS                                           *)
(*                               frames: additivity over disjoint strips and *)
(*                               over the branches                           *)
(*                                                                           *)
(* Encoding (as in Beal/beal_jet_bounds_aligned.ml, _jet.ml, _curved.ml).    *)
(* - The index types are type variables J, C; a finite index set is          *)
(*   S:J->bool with FINITE S; in BEAL_PC_B_PROBE_ADDITIVE_FIBERWISE the      *)
(*   second index set is a finite set U:C->bool, f maps S into U, and the    *)
(*   fibre of f over j is {i | i IN S /\ f i = j}; the finite sup of         *)
(*   bounded probes is beal_pc_b_probe_fsup; pairwise conditions are         *)
(*   written with pairwise.                                                  *)
(* - A family of strips is g:J->real->real with beal_jets_strip b (g i)      *)
(*   for i IN S; its finite sup is beal_jets_strip_fsup S g, the pointwise   *)
(*   sup with zero (the least strip, beal_jets_strip_bot),                   *)
(*   \r. sup (&0 INSERT IMAGE (\i. g i r) S).                                *)
(* - Frames: the block of hypotheses of Beal/beal_jet_bounds_curved.ml.      *)
(* - The branches are the complex embeddings of k                            *)
(*   (Beal/beal_jets_prism.ml): the set of all branches is                   *)
(*   complex_embeddings k, the slots of the shift m are \sg. (m,sg), a       *)
(*   family of branches is sg:J->K->complex with                             *)
(*   sg i IN complex_embeddings k on S. That the prime is unramified is      *)
(*   av (Cx (real_of_int (number_field_discriminant k))) = &1, the form of   *)
(*   BEAL_JETS_PRISM_CONTACT_UNRAM (BEAL_JETS_DISCR_NORM of                  *)
(*   Beal/beal_jet_bounds_bridge.ml turns it into the absolute value of the  *)
(*   place).                                                                 *)
(* - THE ORDER. The proof of BEAL_JETS_FRAME_ADDITIVE_UNRAM needs a linear   *)
(*   order on the branches to apply BEAL_JETS_FRAME_CAP_JOINT; the           *)
(*   statement does not mention it. The proof takes beal_jb_order_lt of      *)
(*   Beal/beal_jet_bounds_support_order.ml (BEAL_JB_ORDER_LT; any lt with    *)
(*   beal_jets_linear_order (complex_embeddings k) lt would do) and passes   *)
(*   it to BEAL_JETS_FRAME_CAP_JOINT and beal_jets_prism_contacts.           *)
(* - BEAL_PC_B_PROBE_ADDITIVE_DOWN, _ADDITIVE_FIBERWISE have the hypothesis  *)
(*   beal_pc_groups X (the sups may be empty) and ask that the families are  *)
(*   bounded probes on S and U.                                              *)
(* - The conditions on g, A, sg are asked on S only (the statements depend   *)
(*   on their values on S only).                                             *)
(* - The laws of the finite sup of strips hold for every family of real      *)
(*   functions where no condition is stated.                                 *)
(* Inputs: Beal/beal_jet_bounds_aligned.ml (beal_jets_frame_joint, the       *)
(* contacts; through it jets, blocks, frames, strips, bounded probes),       *)
(* Beal/beal_jet_bounds_support_order.ml (the chosen linear order, for the   *)
(* proof of BEAL_JETS_FRAME_ADDITIVE_UNRAM).                                 *)
(* Arithmetic priority: real. The natural-number binders m, j are            *)
(* annotated; p is fixed by the predicates.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_aligned.ml";;
needs "Beal/beal_jet_bounds_support_order.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Additivity of the capacity of a finite sup.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_B_PROBE_ADDITIVE_DOWN = prove
 (`!(L:beal_series) si X (S:J->bool) (A:J->beal_probe) (B:J->beal_probe).
        beal_pc_series L /\ beal_pc_groups X /\ FINITE S /\
        (!i. i IN S ==> beal_pc_b_probe L si X (A i)) /\
        (!i. i IN S ==> beal_pc_b_probe L si X (B i)) /\
        beal_pc_b_probe_cap L si X (beal_pc_b_probe_fsup L si X S B) =
        sum S (\i. beal_pc_b_probe_cap L si X (B i)) /\
        (!i. i IN S ==> beal_pc_probe_le (A i) (B i))
        ==> beal_pc_b_probe_cap L si X (beal_pc_b_probe_fsup L si X S A) =
            sum S (\i. beal_pc_b_probe_cap L si X (A i))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `!d b. c <= a /\ b - c <= d /\ d <= b - a ==> c = a`) THEN
  EXISTS_TAC `beal_pc_b_probe_defect (L:beal_series) si X
                (beal_pc_b_probe_fsup L si X (S:J->bool) B)
                (beal_pc_b_probe_fsup L si X S A)` THEN
  EXISTS_TAC `sum (S:J->bool)
                (\i. beal_pc_b_probe_cap (L:beal_series) si X (B i))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_CAP_FINSET_SUP_LE THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_PC_B_PROBE_CAP_SUB_LE_DEFECT; BEAL_PC_B_PROBE_FSUP];
    ASM_SIMP_TAC[GSYM SUM_SUB] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum (S:J->bool)
          (\i. beal_pc_b_probe_defect (L:beal_series) si X (B i) (A i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_B_PROBE_DEFECT_FINSET_SUP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
      ASM_SIMP_TAC[BEAL_PC_B_PROBE_DEFECT_OF_GE]]]);;

(* Additivity assembled fibrewise (the second index set is the finite set U) *)
let BEAL_PC_B_PROBE_ADDITIVE_FIBERWISE = prove
 (`!(L:beal_series) si X (S:J->bool) (U:C->bool) (A:J->beal_probe) (f:J->C)
    (B:C->beal_probe).
        beal_pc_series L /\ beal_pc_groups X /\ FINITE S /\ FINITE U /\
        (!i. i IN S ==> beal_pc_b_probe L si X (A i)) /\
        (!j. j IN U ==> beal_pc_b_probe L si X (B j)) /\
        (!i. i IN S ==> f i IN U) /\
        (!i. i IN S ==> beal_pc_probe_le (A i) (B (f i))) /\
        beal_pc_b_probe_cap L si X (beal_pc_b_probe_fsup L si X U B) =
        sum U (\j. beal_pc_b_probe_cap L si X (B j)) /\
        (!j. j IN U
             ==> beal_pc_b_probe_cap L si X
                   (beal_pc_b_probe_fsup L si X {i | i IN S /\ f i = j} A) =
                 sum {i | i IN S /\ f i = j}
                     (\i. beal_pc_b_probe_cap L si X (A i)))
        ==> beal_pc_b_probe_cap L si X (beal_pc_b_probe_fsup L si X S A) =
            sum S (\i. beal_pc_b_probe_cap L si X (A i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_b_probe_fsup (L:beal_series) si X (S:J->bool) A =
    beal_pc_b_probe_fsup L si X (U:C->bool)
      (\j. beal_pc_b_probe_fsup L si X {i | i IN S /\ (f:J->C) i = j} A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pc_b_probe_fsup; beal_pc_probe_sup; beal_pc_probe_fsup;
                FUN_EQ_THM; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:J->C`; `\i:J. beal_pc_b_probe_cap (L:beal_series) si X (A i)`;
    `S:J->bool`; `U:C->bool`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `U:C->bool`;
    `\j:C. beal_pc_b_probe_fsup (L:beal_series) si X
             {i | i IN S /\ (f:J->C) i = j} (A:J->beal_probe)`;
    `B:C->beal_probe`] BEAL_PC_B_PROBE_ADDITIVE_DOWN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `j:C` THEN DISCH_TAC THENL
     [MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM];
      ASM_SMT_TAC[BEAL_PC_B_PROBE_FSUP_LE]];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lattice of strips: finite sups.                                       *)
(* ------------------------------------------------------------------------- *)

(* The finite sup of a family of strips (the sup of the lattice of strips    *)
(* with its least element, the zero strip)                                   *)
let beal_jets_strip_fsup = new_definition
 `beal_jets_strip_fsup (S:J->bool) (g:J->real->real) =
    \r. sup (&0 INSERT IMAGE (\i. g i r) S)`;;

(* The sup over the empty set is the least strip *)
let BEAL_JETS_STRIP_FSUP_EMPTY = prove
 (`!g:J->real->real. beal_jets_strip_fsup {} g = beal_jets_strip_bot`,
  REWRITE_TAC[beal_jets_strip_fsup; beal_jets_strip_bot; IMAGE_CLAUSES;
              SUP_SING]);;

(* The sup over i INSERT S *)
let BEAL_JETS_STRIP_FSUP_INSERT = prove
 (`!(S:J->bool) (g:J->real->real) i.
        FINITE S
        ==> beal_jets_strip_fsup (i INSERT S) g =
            beal_jets_strip_sup (g i) (beal_jets_strip_fsup S g)`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[beal_jets_strip_fsup; beal_jets_strip_sup; FUN_EQ_THM;
              IMAGE_CLAUSES; SUP_INSERT_FINITE; FINITE_INSERT; FINITE_IMAGE;
              NOT_INSERT_EMPTY]);;

(* A member is below the sup *)
let BEAL_JETS_STRIP_LE_FSUP = prove
 (`!(S:J->bool) (g:J->real->real) i.
        FINITE S /\ i IN S
        ==> beal_jets_strip_le (g i) (beal_jets_strip_fsup S g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_strip_le; beal_jets_strip_fsup] THEN
  X_GEN_TAC `r:real` THEN
  ASM_SIMP_TAC[REAL_LE_SUP_FINITE; FINITE_INSERT; FINITE_IMAGE;
               NOT_INSERT_EMPTY] THEN
  EXISTS_TAC `(g:J->real->real) i r` THEN
  REWRITE_TAC[REAL_LE_REFL; IN_INSERT; IN_IMAGE] THEN ASM_MESON_TAC[]);;

(* The sup is below a strip h iff all members are *)
let BEAL_JETS_STRIP_FSUP_LE = prove
 (`!b (S:J->bool) (g:J->real->real) h.
        FINITE S /\ beal_jets_strip b h
        ==> (beal_jets_strip_le (beal_jets_strip_fsup S g) h <=>
             !i. i IN S ==> beal_jets_strip_le (g i) h)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_strip_le; beal_jets_strip_fsup] THEN
  ASM_SIMP_TAC[REAL_SUP_LE_FINITE; FINITE_INSERT; FINITE_IMAGE;
               NOT_INSERT_EMPTY] THEN
  REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[BEAL_JETS_STRIP_NONNEG]);;

(* The finite sup of strips is a strip *)
let BEAL_JETS_STRIP_FSUP = prove
 (`!(p:num) b (S:J->bool) (g:J->real->real).
        beal_jets_budget p b /\ FINITE S /\
        (!i. i IN S ==> beal_jets_strip b (g i))
        ==> beal_jets_strip b (beal_jets_strip_fsup S g)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; BEAL_JETS_STRIP_FSUP_EMPTY;
    BEAL_JETS_STRIP_BOT; BEAL_JETS_STRIP_FSUP_INSERT; BEAL_JETS_STRIP_SUP]);;

(* Disjointness from the finite sup is disjointness from all members         *)
let BEAL_JETS_STRIP_DISJOINT_FSUP = prove
 (`!(f:real->real) (S:J->bool) (g:J->real->real).
        FINITE S
        ==> (beal_jets_strip_disjoint f (beal_jets_strip_fsup S g) <=>
             !i. i IN S ==> beal_jets_strip_disjoint f (g i))`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[BEAL_JETS_STRIP_FSUP_EMPTY; NOT_IN_EMPTY] THEN
    REWRITE_TAC[beal_jets_strip_disjoint; beal_jets_strip_le;
                beal_jets_strip_inf; beal_jets_strip_bot] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_STRIP_FSUP_INSERT] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [GSYM(SPEC `g:J->real->real` th)]) THEN
  REWRITE_TAC[beal_jets_strip_disjoint; beal_jets_strip_le;
              beal_jets_strip_inf; beal_jets_strip_sup;
              beal_jets_strip_bot] THEN
  REWRITE_TAC[GSYM FORALL_AND_THM] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Frames: additivity over disjoint strips and over the branches.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_FRAME_LE_F_SUP = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (S:J->bool) (g:J->real->real) (A:J->beal_probe).
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN S ==> beal_jets_strip b (g i)) /\
        (!i. i IN S
             ==> beal_pc_b_probe L si
                   (\i. ring_additive_group (beal_jets_frame_x tt i)) (A i)) /\
        (!i. i IN S
             ==> beal_pc_probe_le (A i) (beal_jets_frame_f tt si (g i)))
        ==> beal_pc_probe_le
              (beal_pc_b_probe_fsup L si
                 (\i. ring_additive_group (beal_jets_frame_x tt i)) S A)
              (beal_jets_frame_f tt si (beal_jets_strip_fsup S g))`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[BEAL_JETS_STRIP_FSUP; BEAL_PC_B_PROBE_FSUP_LE; BEAL_JETS_FRAME_F;
              BEAL_PC_PROBE_LE_TRANS; BEAL_JETS_FRAME_F_MONO;
              BEAL_JETS_STRIP_LE_FSUP]);;

let BEAL_JETS_FRAME_ADDITIVE_SPLIT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (S:J->bool) (g:J->real->real) (A:J->beal_probe).
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN S ==> beal_jets_strip b (g i)) /\
        (!i. i IN S
             ==> beal_pc_b_probe L si
                   (\i. ring_additive_group (beal_jets_frame_x tt i)) (A i)) /\
        (!i. i IN S
             ==> beal_pc_probe_le (A i) (beal_jets_frame_f tt si (g i))) /\
        pairwise (\i l. beal_jets_strip_disjoint (g i) (g l)) S
        ==> beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_pc_b_probe_fsup L si
                 (\i. ring_additive_group (beal_jets_frame_x tt i)) S A) =
            sum S (\i. beal_pc_b_probe_cap L si
                         (\i. ring_additive_group (beal_jets_frame_x tt i))
                         (A i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                    a /\ b /\ c /\ d ==> e ==> f ==> g`] THEN
  STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  SPEC_TAC(`S:J->bool`,`S:J->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_FSUP_EMPTY; SUM_CLAUSES;
     BEAL_PC_B_PROBE_CAP_BOT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:J`; `S:J->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT; PAIRWISE_INSERT] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES; BEAL_PC_B_PROBE_FSUP_INSERT] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC BEAL_JETS_FRAME_CAP_SPLIT THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`; `b:beal_budget`;
    `(g:J->real->real) x`; `beal_jets_strip_fsup (S:J->bool) g`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_STRIP_FSUP];
    ASM_SMT_TAC[BEAL_JETS_STRIP_DISJOINT_FSUP];
    MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_JETS_FRAME_LE_F_SUP THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`;
      `b:beal_budget`] THEN
    ASM_REWRITE_TAC[]]);;

(* Additivity over the branches of one shift at an unramified prime (the     *)
(* sum over all branches)                                                    *)
let BEAL_JETS_FRAME_ADDITIVE_UNRAM = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        av (Cx (real_of_int (number_field_discriminant k))) = &1 /\
        m <= beal_jets_budget_shifts b /\ 1 <= j /\ j <= 2 /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_joint L k P b tt si j (complex_embeddings k)
                 (\sg. (m,sg)) g) =
            sum (complex_embeddings k)
                (\sg. beal_pc_b_probe_cap L si
                        (\i. ring_additive_group (beal_jets_frame_x tt i))
                        (beal_jets_frame_jet L k P b tt si (m,sg) j g))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_STRIP_EXISTS_ON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D:beal_band`) THEN
  ABBREV_TAC `lt = (beal_jb_order_lt:(K->complex)->(K->complex)->bool)` THEN
  SUBGOAL_THEN `beal_jets_linear_order (complex_embeddings (k:K ring)) lt`
  ASSUME_TAC THENL
   [EXPAND_TAC "lt" THEN REWRITE_TAC[BEAL_JB_ORDER_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_contacts p av (P:beal_prism) lt (complex_embeddings k)
      (\sg:K->complex. (m:num,sg)) = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jets_prism_contacts; SUM_EQ_0; beal_jets_prism_w;
     BEAL_JETS_PRISM_CONTACT_UNRAM; beal_jets_linear_order;
     LIB_RLOG_1];
    ALL_TAC] THEN
  beal_jets_frame_inst
   [`j:num`; `lt:(K->complex)->(K->complex)->bool`;
    `complex_embeddings (k:K ring)`; `\sg:K->complex. (m:num,sg)`;
    `g:real->real`; `D:beal_band`] BEAL_JETS_FRAME_CAP_JOINT THEN
  REWRITE_TAC[BEAL_JETS_SLOT; PAIR_EQ; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_jets_strip_high; REAL_LE_MUL; BEAL_BAND_MEM_POS;
     BEAL_JETS_STRIP_NONNEG];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `sum (complex_embeddings (k:K ring))
        (\sg. &j * beal_jets_strip_area g)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; BEAL_JETS_FRAME_CAP_JET; BEAL_JETS_SLOT];
    ASM_SIMP_TAC[SUM_CONST] THEN REAL_ARITH_TAC]);;

let BEAL_JETS_FRAME_JOINT_UNRAM = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        av (Cx (real_of_int (number_field_discriminant k))) = &1 /\
        m <= beal_jets_budget_shifts b /\ 1 <= j /\ j <= 2 /\
        beal_jets_strip b g
        ==> beal_jets_frame_joint L k P b tt si j (complex_embeddings k)
              (\sg. (m,sg)) g =
            beal_jets_frame_block L P b tt si m j g`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i))
      (beal_jets_frame_block (L:beal_series) (P:beal_prism) b (tt:beal_frame)
         si m j g)`
  ASSUME_TAC THENL
   [beal_jets_frame_inst [`m:num`; `j:num`; `g:real->real`]
      BEAL_JETS_FRAME_BLOCK;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_EQ_OF_CAP_LE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FRAME_JOINT; BEAL_JETS_SLOT];
    ASM_SMT_TAC[beal_jets_frame_joint; BEAL_PC_B_PROBE_FSUP_LE;
      BEAL_JETS_FRAME_JET_LE_BLOCK; BEAL_JETS_SLOT];
    beal_jets_frame_inst [`m:num`; `j:num`; `g:real->real`]
      BEAL_JETS_FRAME_ADDITIVE_UNRAM THEN
    DISCH_THEN SUBST1_TAC THEN
    beal_jets_frame_inst [`m:num`; `j:num`; `g:real->real`]
      BEAL_JETS_FRAME_CAP_BLOCK THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    TRANS_TAC EQ_TRANS
     `sum (complex_embeddings (k:K ring))
          (\sg. &j * beal_jets_strip_area g)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SUM_CONST] THEN REAL_ARITH_TAC;
      ASM_SMT_TAC[SUM_EQ; BEAL_JETS_FRAME_CAP_JET; BEAL_JETS_SLOT]]]);;

(* Additivity over slots with disjoint strips on equal branches (sg a        *)
(* family of branches)                                                       *)
let BEAL_JETS_FRAME_ADDITIVE_SLOTS = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) (S:J->bool) (sg:J->K->complex) (g:J->real->real)
    (A:J->beal_probe).
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        av (Cx (real_of_int (number_field_discriminant k))) = &1 /\
        m <= beal_jets_budget_shifts b /\ 1 <= j /\ j <= 2 /\
        FINITE S /\ (!i. i IN S ==> sg i IN complex_embeddings k) /\
        (!i. i IN S ==> beal_jets_strip b (g i)) /\
        (!i. i IN S
             ==> beal_pc_b_probe L si
                   (\i. ring_additive_group (beal_jets_frame_x tt i)) (A i)) /\
        (!i. i IN S
             ==> beal_pc_probe_le (A i)
                   (beal_jets_frame_jet L k P b tt si (m,sg i) j (g i))) /\
        pairwise (\i l. sg i = sg l ==> beal_jets_strip_disjoint (g i) (g l)) S
        ==> beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_pc_b_probe_fsup L si
                 (\i. ring_additive_group (beal_jets_frame_x tt i)) S A) =
            sum S (\i. beal_pc_b_probe_cap L si
                         (\i. ring_additive_group (beal_jets_frame_x tt i))
                         (A i))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN `beal_jets_strip b (beal_jets_strip_fsup (S:J->bool) g)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_STRIP_FSUP];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:K->complex`,`:C`]
    BEAL_PC_B_PROBE_ADDITIVE_FIBERWISE) THEN
  MAP_EVERY EXISTS_TAC
   [`complex_embeddings (k:K ring)`; `sg:J->K->complex`;
    `\h:K->complex. beal_jets_frame_jet (L:beal_series) (k:K ring)
        (P:beal_prism) b (tt:beal_frame) si (m,h) j
        (beal_jets_strip_fsup (S:J->bool) g)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FRAME_JET; BEAL_JETS_SLOT];
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC `beal_jets_frame_jet (L:beal_series) (k:K ring) (P:beal_prism)
                  b (tt:beal_frame) si (m,(sg:J->K->complex) i) j
                  ((g:J->real->real) i)` THEN
    ASM_SMT_TAC[BEAL_JETS_FRAME_JET_MONO; BEAL_JETS_SLOT;
      BEAL_JETS_STRIP_LE_FSUP];
    beal_jets_frame_inst
     [`m:num`; `j:num`; `beal_jets_strip_fsup (S:J->bool) g`]
     BEAL_JETS_FRAME_ADDITIVE_UNRAM THEN
    REWRITE_TAC[beal_jets_frame_joint];
    X_GEN_TAC `h:K->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_JETS_FRAME_ADDITIVE_SPLIT THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`;
      `b:beal_budget`; `g:J->real->real`] THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:J` THEN STRIP_TAC THEN
      MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
      EXISTS_TAC `beal_jets_frame_jet (L:beal_series) (k:K ring)
                    (P:beal_prism) b (tt:beal_frame) si
                    (m,(sg:J->K->complex) i) j ((g:J->real->real) i)` THEN
      ASM_SMT_TAC[BEAL_JETS_FRAME_JET_LE; BEAL_JETS_SLOT];
      ASM_SMT_TAC[pairwise]]]);;

type_invention_error := false;;
