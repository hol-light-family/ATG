(* ========================================================================= *)
(* The proof of the transfer theorem from virtual spectral algebras.         *)
(* Failure to certify cheaply is reduced to failure in some virtual          *)
(* spectral algebra: stages are built from the finite-depth pool             *)
(* construction (RH/rh_activation_transfer_pools.ml) and combined by         *)
(* compactness (RH/rh_activation_transfer_compactness.ml).                   *)
(*                                                                           *)
(*   RH_TRANSFER_TRANSFER        the transfer theorem                        *)
(*                                                                           *)
(* Encoding (RH/rh_activation_transfer_statement.ml,                         *)
(* RH/rh_activation_transfer_compactness.ml). The statement of the           *)
(* transfer theorem has no constant of its own: RH_TRANSFER_TRANSFER states  *)
(* it, for all coefficient types A and field types K; its spectral algebras  *)
(* live on the carrier type of RH_TRANSFER_COMPACTNESS with labels idx and   *)
(* the stage type B = idx->(idx->num)->A of the signals of Bose systems.     *)
(* The problem is the explicit problem record                                *)
(* RhTransferProblem D (RESTRICTION Ls z) n cons of the internal lemmas (z   *)
(* is restricted to the labels so that it lies in the product ring); the     *)
(* stage is the internal lemma RH_ACTIVATION_TRANSFER_MAIN_STAGE (its pools  *)
(* are the chain pools cut down to the signal ring), the closedness of the   *)
(* problem is RH_ACTIVATION_TRANSFER_MAIN_PROBLEM_VALID.                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_statement.ml";;
needs "RH/rh_activation_transfer_pools.ml";;
needs "RH/rh_activation_transfer_compactness.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the problem and its stages.                              *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_TRANSFER_MAIN_SIGNAL_C_RESTRICTION = prove
 (`!(r:A ring) (Ls:L->bool) (f:L->A).
        (rh_signal_c r Ls (RESTRICTION Ls f):L->(X->num)->A) =
        rh_signal_c r Ls f`,
  SIMP_TAC[rh_signal_c; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_ACTIVATION_TRANSFER_MAIN_STAGE = prove
 (`!(r:A ring) (k:K ring) (pr:A->K) (TT:(A)rh_bose) (p:num) (m:num)
    (z:idx->A) (n:num) (D:momentum->bool) (g:momentum->real) (d:num)
    (C:(real^2#real)->bool) (Fs:(idx->A)->bool) (UU:(A)rh_bose) (e:idx->idx)
    (H:real) (S:(idx->(idx->num)->A)->bool)
    (pool:num->(idx->(idx->num)->A)->bool).
     field k /\ ring_homomorphism (r,k) pr /\ rh_bose r TT /\
     (!x. x IN ring_carrier r /\ pr x = ring_0 k
          ==> ring_divides r (ring_of_num r p) x) /\
     (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r) /\
     n <= m /\
     compact_in rh_momentum_topology D /\
     continuous_map (subtopology rh_momentum_topology D,euclideanreal) g /\
     (!P. P IN D ==> &0 < g P) /\
     FINITE C /\ (!c. c IN C ==> rh_transfer_cut c) /\
     Fs SUBSET ring_carrier (product_ring (rh_bose_l TT) (\l. r)) /\
     rh_bose r UU /\ rh_bose_embeds r TT UU e /\
     ~(?f. rh_bose_tag r UU p n (rh_signal_c r (rh_bose_l UU) z) f /\
           !P. P IN D ==> lib_ereal_lt (lib_ereal (g P)) (rh_pl_eval f P)) /\
     (!P. P IN D ==> g P <= H) /\
     (!y. y IN Fs ==> rh_signal_c r (rh_bose_l UU) y IN S) /\
     rh_transfer_chain r UU C H d S pool
     ==> ?(rb:(idx->(idx->num)->A) ring) label spec P pool'.
           rh_transfer_stage r k pr (rh_bose_l TT) m
             (RhTransferProblem D (RESTRICTION (rh_bose_l TT) z) n
                (\y i P Q. !f. rh_bose_tag r TT p i
                                 (rh_signal_c r (rh_bose_l TT) y) f
                               ==> P IN D /\
                                   lib_ereal_le (rh_pl_eval f Q)
                                     (lib_ereal (g P))))
             d C Fs rb label spec P pool'`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_l (UU:(A)rh_bose) = rh_bose_l (TT:(A)rh_bose)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
             ASSUME_TAC th) THENL
   [ASM_SMT_TAC[rh_bose_embeds]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?P0. P0 IN D /\
         !f. rh_bose_tag (r:A ring) (UU:(A)rh_bose) p n
               (rh_signal_c r (rh_bose_l (TT:(A)rh_bose)) (z:idx->A)) f
             ==> lib_ereal_le (rh_pl_eval f P0) (lib_ereal ((g:momentum->real) P0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `UU:(A)rh_bose`; `p:num`; `n:num`;
                   `rh_signal_c (r:A ring) (rh_bose_l (TT:(A)rh_bose)) z
                    :idx->(idx->num)->A`;
                   `D:momentum->bool`; `g:momentum->real`]
       RH_TRANSFER_COMPACT_TAG) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `?f. rh_bose_tag (r:A ring) (UU:(A)rh_bose) p n
            (rh_signal_c r (rh_bose_l (TT:(A)rh_bose)) (z:idx->A)) f`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXISTS_TAC `rh_pair_pl (vec 0)` THEN
      ASM_SMT_TAC[RH_BOSE_TAG_RULES; RH_BOSE_READ_RULES; RH_BOSE_TAPS_CENTER];
      ALL_TAC] THEN
    ASM_SMT_TAC[LIB_EREAL_NOT_LT];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `rh_transfer_gap (r:A ring) (k:K ring) pr ((p:num),(g:momentum->real) P0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_transfer_gap; rh_transfer_gap_p; rh_transfer_gap_g];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:momentum->real) P0 <= H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `rh_transfer_chain (r:A ring) UU C H d S pool` THEN
  REWRITE_TAC[rh_transfer_chain] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j x. j < d /\ x IN (pool:num->(idx->(idx->num)->A)->bool) j
          ==> ?u. rh_transfer_resolution (r:A ring) UU H C x u /\
                  !A. A SUBSET {s | s SUBSET C}
                      ==> ring_sum (rh_bose_signals r UU) A u IN pool (j + 1)`
  (LABEL_TAC "res") THENL
   [ASM_SMT_TAC[rh_transfer_step];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`rh_bose_signals (r:A ring) (UU:(A)rh_bose)`;
    `(rh_signal_c (r:A ring) (rh_bose_l (TT:(A)rh_bose))
      :(idx->A)->idx->(idx->num)->A)`;
    `rh_transfer_gap_spec (r:A ring) (UU:(A)rh_bose) m ((p:num),(g:momentum->real) P0)`;
    `P0:momentum`;
    `\j. (pool:num->(idx->(idx->num)->A)->bool) j INTER
         ring_carrier (rh_bose_signals (r:A ring) (UU:(A)rh_bose))`] THEN
  REWRITE_TAC[rh_transfer_stage; rh_transfer_problem_d; rh_transfer_problem_z;
              rh_transfer_problem_n; rh_transfer_problem_constraint] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_TRANSFER_GAP_SPECTRA];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_ACTIVATION_TRANSFER_MAIN_SIGNAL_C_RESTRICTION; rh_transfer_gap_spec;
      IN_ELIM_THM; rh_transfer_gap_p; rh_transfer_gap_g; ARITH_RULE `n <= m ==> MIN n m = n`];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `f':pl` THEN
    MP_TAC(ISPECL [`r:A ring`; `UU:(A)rh_bose`; `m:num`;
                   `((p:num),(g:momentum->real) P0)`; `i:num`;
                   `rh_signal_c (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (f:idx->A)
                    :idx->(idx->num)->A`; `f':pl`; `Q:momentum`]
       RH_TRANSFER_GAP_BOUND) THEN
    ASM_REWRITE_TAC[rh_transfer_gap_p; rh_transfer_gap_g] THEN
    SUBGOAL_THEN `!l. l IN rh_bose_l (TT:(A)rh_bose) ==> (f:idx->A) l IN ring_carrier r`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `UU:(A)rh_bose`; `e:idx->idx`;
                   `p:num`; `i:num`;
                   `rh_signal_c (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (f:idx->A)
                    :idx->(idx->num)->A`; `f':pl`]
       RH_BOSE_EMBEDS_TAG) THEN
    ASM_SIMP_TAC[RH_SIGNAL_RENAME_C];
    ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_TRANSFER_GAP_SIGNAL_C_IN; PRODUCT_RING;
     IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_transfer_step];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_INTER]) THEN
    USE_THEN "res" (MP_TAC o SPECL [`j:num`; `x:idx->(idx->num)->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:((real^2#real)->bool)->idx->(idx->num)->A`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC RH_TRANSFER_RESOLUTION_SPLIT THEN
    ASM_SMT_TAC[RING_SUM; rh_transfer_gap_g];
    ALL_TAC] THEN
  INTRO_TAC "!j x y i Q" THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  USE_THEN "res" (MP_TAC o SPECL [`j:num`; `x:idx->(idx->num)->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((real^2#real)->bool)->idx->(idx->num)->A`
    STRIP_ASSUME_TAC) THEN
  USE_THEN "res" (MP_TAC o SPECL [`j:num`; `y:idx->(idx->num)->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:((real^2#real)->bool)->idx->(idx->num)->A`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RH_TRANSFER_RESOLUTION_PRODUCT THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `pr:A->K`; `H:real`;
    `u:((real^2#real)->bool)->idx->(idx->num)->A`;
    `v:((real^2#real)->bool)->idx->(idx->num)->A`] THEN
  ASM_REWRITE_TAC[rh_transfer_gap_g]));;

let RH_ACTIVATION_TRANSFER_MAIN_CLOSED_LE = prove
 (`!(D:momentum->bool) (g:momentum->real) (f:pl).
        closed_in rh_momentum_topology D /\
        continuous_map (subtopology rh_momentum_topology D,euclideanreal) g
        ==> closed_in (prod_topology rh_momentum_topology rh_momentum_topology)
              {x | FST x IN D /\
                   lib_ereal_le (rh_pl_eval f (SND x)) (lib_ereal (g (FST x)))}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_IN_TRANS_FULL THEN
  EXISTS_TAC `(D:momentum->bool) CROSS (:momentum)` THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[CLOSED_IN_CROSS; GSYM RH_MOMENTUM_TOPOLOGY_TOPSPACE;
      CLOSED_IN_TOPSPACE]] THEN
  REWRITE_TAC[SUBTOPOLOGY_CROSS; SUBTOPOLOGY_UNIV] THEN
  MP_TAC(ISPECL
   [`prod_topology (subtopology rh_momentum_topology D) rh_momentum_topology`;
    `\x:momentum#momentum. rh_pl_eval f (SND x)`;
    `\x:momentum#momentum. lib_ereal (g (FST x))`]
   RH_TRANSFER_CELL_CLOSED_LE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(\x:momentum#momentum. rh_pl_eval f (SND x)) =
                    rh_pl_eval f o SND` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_SND; RH_PL_CONTINUOUS_EVAL];
      SUBGOAL_THEN `(\x:momentum#momentum. lib_ereal (g (FST x))) =
                    lib_ereal o g o FST` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; RH_MOMENTUM_CONTINUOUS_LIB_EREAL;
        CONTINUOUS_MAP_FST]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY;
                TOPSPACE_SUBTOPOLOGY; RH_MOMENTUM_TOPOLOGY_TOPSPACE; IN_CROSS;
                IN_INTER; IN_UNIV]]);;

let RH_ACTIVATION_TRANSFER_MAIN_PROBLEM_VALID = prove
 (`!(r:A ring) (TT:(A)rh_bose) (p:num) (z:idx->A) (n:num)
    (D:momentum->bool) (g:momentum->real).
        compact_in rh_momentum_topology D /\
        continuous_map (subtopology rh_momentum_topology D,euclideanreal) g
        ==> rh_transfer_problem_valid
              (RhTransferProblem D z n
                 (\y i P Q. !f. rh_bose_tag r TT p i
                                  (rh_signal_c r (rh_bose_l TT) y) f
                                ==> P IN D /\
                                    lib_ereal_le (rh_pl_eval f Q)
                                      (lib_ereal (g P))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_transfer_problem_valid; rh_transfer_problem_d;
                  rh_transfer_problem_constraint; COMPACT_IN_IMP_CLOSED_IN;
                    RH_MOMENTUM_HAUSDORFF_SPACE] THEN
  MAP_EVERY X_GEN_TAC [`y:idx->A`; `i:num`] THEN
  SUBGOAL_THEN
   `{x:momentum#momentum |
       !f. rh_bose_tag (r:A ring) TT p i (rh_signal_c r (rh_bose_l TT) y) f
           ==> FST x IN D /\
               lib_ereal_le (rh_pl_eval f (SND x)) (lib_ereal (g (FST x)))} =
    INTERS ((:momentum#momentum) INSERT
            {{x | FST x IN D /\
                  lib_ereal_le (rh_pl_eval f (SND x)) (lib_ereal (g (FST x)))} |
             f | rh_bose_tag r TT p i (rh_signal_c r (rh_bose_l TT) y) f})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTERS; FORALL_IN_INSERT; IN_UNIV;
                FORALL_IN_GSPEC; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[CLOSED_IN_INTERS; NOT_INSERT_EMPTY; CROSS_UNIV;
    RH_MOMENTUM_TOPOLOGY_TOPSPACE; TOPSPACE_PROD_TOPOLOGY; CLOSED_IN_TOPSPACE;
    RH_ACTIVATION_TRANSFER_MAIN_CLOSED_LE; COMPACT_IN_IMP_CLOSED_IN;
      RH_MOMENTUM_HAUSDORFF_SPACE]);;

(* ------------------------------------------------------------------------- *)
(* The transfer theorem.                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_TRANSFER_TRANSFER = prove
 (`!(r:A ring) (k:K ring) (TT:(A)rh_bose) (pr:A->K) (p:num) (m:num)
     (z:idx->A) (n:num) (D:momentum->bool) (g:momentum->real).
       field k /\ ring_homomorphism (r,k) pr /\
       (!y. y IN ring_carrier k ==> ?x. x IN ring_carrier r /\ pr x = y) /\
       rh_bose r TT /\ FINITE (rh_bose_x TT) /\
       (!x. x IN ring_carrier r /\ pr x = ring_0 k
            ==> ring_divides r (ring_of_num r p) x) /\
       (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r) /\
       n <= m /\
       compact_in rh_momentum_topology D /\
       continuous_map (subtopology rh_momentum_topology D,euclideanreal) g /\
       (!P. P IN D ==> &0 < g P) /\
       (!P. P IN D
            ==> !(sa:((num#((real^2#real)->bool)#((idx->A)->bool)->
                       idx->(idx->num)->A)->bool) ring)
                 alg spec phi.
                  rh_spectral_algebra k m sa alg spec /\
                  ring_homomorphism
                    (product_ring (rh_bose_l TT) (\l. k),sa) phi /\
                  (!c. c IN ring_carrier k
                       ==> phi (RESTRICTION (rh_bose_l TT) (\l. c)) = alg c) /\
                  (!y i f.
                     (!l. l IN rh_bose_l TT ==> y l IN ring_carrier r) /\
                     rh_bose_tag r TT p i (rh_signal_c r (rh_bose_l TT) y) f
                     ==> !Q. lib_ereal_lt (lib_ereal (g P)) (rh_pl_eval f Q)
                             ==> rh_spectral_algebra_pass spec i
                                   (phi (RESTRICTION (rh_bose_l TT)
                                           (\l. pr (y l)))) Q)
                  ==> rh_spectral_algebra_pass spec n
                        (phi (RESTRICTION (rh_bose_l TT) (\l. pr (z l)))) P)
       ==> rh_bose_vtag r TT p n z
             (\f. !P. P IN D
                      ==> lib_ereal_lt (lib_ereal (g P)) (rh_pl_eval f P))`,
  (REWRITE_TAC[rh_bose_vtag] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_bose_l (UU:(A)rh_bose) = rh_bose_l (TT:(A)rh_bose)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_embeds]; ALL_TAC] THEN
  ABBREV_TAC
   `pb = RhTransferProblem (D:momentum->bool)
           (RESTRICTION (rh_bose_l (TT:(A)rh_bose)) (z:idx->A)) (n:num)
           (\(y:idx->A) (i:num) (P:momentum) (Q:momentum).
              !f:pl. rh_bose_tag (r:A ring) TT p i
                       (rh_signal_c r (rh_bose_l TT) y) f
                     ==> P IN D /\
                         lib_ereal_le (rh_pl_eval f Q)
                           (lib_ereal ((g:momentum->real) P)))`) THEN
  (SUBGOAL_THEN `?B. &0 < B /\ !P. P IN D ==> (g:momentum->real) P <= B`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subtopology rh_momentum_topology D`; `euclideanreal`;
                   `g:momentum->real`; `D:momentum->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL; COMPACT_IN_EUCLIDEANREAL;
                    MBOUNDED_REAL_EUCLIDEAN_METRIC; REAL_BOUNDED_POS;
                    FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d C Fs. FINITE C /\ ~(C = {}) /\ (!c. c IN C ==> rh_transfer_cut c) /\
             FINITE Fs /\
             Fs SUBSET ring_carrier (product_ring (rh_bose_l (TT:(A)rh_bose))
                                                 (\l. (r:A ring)))
             ==> ?(rb:(idx->(idx->num)->A) ring) label spec P pool.
                   rh_transfer_stage r (k:K ring) pr (rh_bose_l TT) m pb d C Fs
                     rb label spec P pool`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `UU:(A)rh_bose`; `C:(real^2#real)->bool`;
                   `B:real`; `eps:real`; `d:num`;
                   `IMAGE (rh_signal_c (r:A ring) (rh_bose_l (UU:(A)rh_bose)))
                      (Fs:(idx->A)->bool) :(idx->(idx->num)->A)->bool`]
       RH_TRANSFER_BUILD_CHAIN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[rh_transfer_pool; FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[rh_bose_signals; RH_TRANSFER_GAP_SIGNAL_C_IN; RH_BOSE_TAPS_CENTER;
        PRODUCT_RING; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`VV:(A)rh_bose`; `f:idx->idx`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `pool:num->(idx->(idx->num)->A)->bool`)) THEN
    EXPAND_TAC "pb" THEN MATCH_MP_TAC RH_ACTIVATION_TRANSFER_MAIN_STAGE THEN
    MAP_EVERY EXISTS_TAC
     [`VV:(A)rh_bose`; `(f:idx->idx) o (e:idx->idx)`; `B:real`;
      `IMAGE (rh_signal_rename (r:A ring) (rh_bose_l (UU:(A)rh_bose)) (f:idx->idx))
         (IMAGE (rh_signal_c r (rh_bose_l UU)) (Fs:(idx->A)->bool))
       :(idx->(idx->num)->A)->bool`;
      `pool:num->(idx->(idx->num)->A)->bool`] THEN
    ASM_SIMP_TAC[RH_BOSE_PATH_BOSE; RH_BOSE_PATH_L] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_EMBEDS_TRANS; RH_BOSE_PATH_EMBEDS];
      ASM_SMT_TAC[RH_BOSE_PATH_L];
      X_GEN_TAC `y:idx->A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      ASM_SMT_TAC[RH_SIGNAL_RENAME_C; PRODUCT_RING; IN_CARTESIAN_PRODUCT]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `pr:A->K`; `rh_bose_l (TT:(A)rh_bose)`;
                 `m:num`; `pb:(idx,A)rh_transfer_problem`]
     (INST_TYPE [`:idx->(idx->num)->A`,`:B`] RH_TRANSFER_COMPACTNESS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "pb" THEN MATCH_MP_TAC RH_ACTIVATION_TRANSFER_MAIN_PROBLEM_VALID THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[rh_transfer_problem_z; PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT]];
    ALL_TAC] THEN
  EXPAND_TAC "pb" THEN
  REWRITE_TAC[rh_transfer_problem_d; rh_transfer_problem_z; rh_transfer_problem_n;
              rh_transfer_problem_constraint] THEN
  SUBGOAL_THEN
   `!y:idx->A. RESTRICTION (rh_bose_l (TT:(A)rh_bose))
                 (\l. (pr:A->K) (RESTRICTION (rh_bose_l TT) y l)) =
               RESTRICTION (rh_bose_l TT) (\l. pr (y l))`
  (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [GEN_TAC THEN SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  INTRO_TAC "![sa/A] alg spec' [ph/phi] [P0/P]" THEN
  STRIP_TAC) THEN
  (FIRST_ASSUM(MP_TAC o SPECL
   [`sa:((num#((real^2#real)->bool)#((idx->A)->bool)->idx->(idx->num)->A)->bool) ring`;
    `alg:K->((num#((real^2#real)->bool)#((idx->A)->bool)->idx->(idx->num)->A)->bool)`;
    `spec':num->((num#((real^2#real)->bool)#((idx->A)->bool)->idx->(idx->num)->A)->bool)->
           momentum->bool`;
    `ph:(idx->K)->((num#((real^2#real)->bool)#((idx->A)->bool)->idx->(idx->num)->A)->bool)`] o
    C MP (ASSUME `(P0:momentum) IN D`) o SPEC `P0:momentum`) THEN
  ASM_REWRITE_TAC[rh_spectral_algebra_pass] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `Q:momentum` THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`RESTRICTION (rh_bose_l (TT:(A)rh_bose)) (y:idx->A)`;
                                `i:num`; `Q:momentum`]) THEN
  ASM_REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                  RH_ACTIVATION_TRANSFER_MAIN_SIGNAL_C_RESTRICTION] THEN
  DISCH_THEN(MP_TAC o SPEC `f:pl`) THEN
  ASM_REWRITE_TAC[GSYM LIB_EREAL_NOT_LT]));;
