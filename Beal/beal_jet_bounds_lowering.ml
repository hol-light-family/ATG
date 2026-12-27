(* ========================================================================= *)
(* Descent of a bounded probe along a surjective family of additive maps     *)
(* whose kernel is the image of a family that kills the probe;               *)
(* multiplication by a global integer on the residue rings; the literal pull *)
(* of a probe of a frame that is killed by a natural number m descends to    *)
(* the ring modulo m.                                                        *)
(*                                                                           *)
(*   BEAL_PC_B_PROBE_EXISTS_DESCEND  the descent of a bounded probe          *)
(*   beal_jets_mul_by k n a : I->idx->idx                                    *)
(*                                   the multiplication by a on the ring     *)
(*                                   modulo n (BEAL_JETS_MUL_BY: additive at *)
(*                                   every i)                                *)
(*   BEAL_JETS_DOWN_KER              the kernel of beal_jets_down k m n is   *)
(*                                   in the image of the multiplication by m *)
(*   BEAL_JETS_FRAME_LIT_MUL_BY      the literal pull and the multiplication *)
(*                                   by a                                    *)
(*   BEAL_JETS_FRAME_LOWER           the descent to the ring modulo m        *)
(*   BEAL_JETS_DOWN_MUL_BY           reduction commutes with multiplication  *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_full_rank.ml: beal_jets_reduce,            *)
(* beal_jets_down; Beal/beal_jet_bounds_curved.ml: frames, the literal map). *)
(* - beal_jets_mul_by k n a is, at every index i, the multiplication by the  *)
(*   residue of a: \i x. ring_mul (beal_stap_mod_ring k n)                   *)
(*   (beal_stap_mod_map k n a) x; the arguments are the field, the modulus,  *)
(*   then the integer a.                                                     *)
(* - A bounded probe with values in the ring modulo m is a bounded probe on  *)
(*   the constant family \i. ring_additive_group (beal_stap_mod_ring k m).   *)
(* - A natural number m as an element of O_K and of the ring of the prism is *)
(*   ring_of_num k m and ring_of_num (beal_jets_prism_ring P) m.             *)
(* - In BEAL_PC_B_PROBE_EXISTS_DESCEND the surjectivity, the kernel          *)
(*   condition and its existential z are relative to the carriers; the       *)
(*   existential probe Q carries its typing; beal_pc_groups Y (the target    *)
(*   family) is a hypothesis.                                                *)
(* - BEAL_JETS_DOWN_KER, BEAL_JETS_DOWN_MUL_BY, BEAL_JETS_MUL_BY have        *)
(*   number_field k and nonzero moduli (the rings on codes).                 *)
(* - BEAL_JETS_DOWN_KER is stated in the ring (ring_carrier, ring_0); the    *)
(*   kernel condition of BEAL_PC_B_PROBE_EXISTS_DESCEND is in the groups:    *)
(*   for the additive group of a ring the two are equal by                   *)
(*   RING_ADDITIVE_GROUP.                                                    *)
(* The proof of BEAL_PC_B_PROBE_EXISTS_DESCEND: BEAL_PC_PROBE_EXISTS_DESCEND *)
(* of Beal/beal_jet_bounds_descent.ml at the floor vec 0 and the ceiling     *)
(* beal_cone_up t (the kernel condition through a chosen section of d,       *)
(* BEAL_PC_B_PROBE_TAP_MAP and BEAL_PC_B_PROBE_HAS_PULL), the bound of the   *)
(* length from BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE and                      *)
(* BEAL_PC_PROBE_CAP_ZERO. Three auxiliary lemmas: BEAL_JB_LOWERING_MUL_HOM  *)
(* (multiplication by an element is a homomorphism of the additive group),   *)
(* _GROUPS (the constant family of the additive groups of the ring modulo n  *)
(* is a family of finite abelian groups), _HOM_COMPOSE (composition of group *)
(* homomorphisms in lambda form).                                            *)
(* Inputs: Beal/beal_jet_bounds_full_rank.ml.                                *)
(* Arithmetic priority: real. The natural-number binders m, n are annotated; *)
(* p is fixed by the predicates.                                             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_full_rank.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Descent of a bounded probe.                                               *)
(* ------------------------------------------------------------------------- *)

(* P on X, f : X -> Y surjective, d : X -> X *)
let BEAL_PC_B_PROBE_EXISTS_DESCEND = prove
 (`!(L:beal_series) si X Y P t f d.
        beal_pc_series L /\ beal_pc_groups Y /\ &0 <= t /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe_ceil L si X P t /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y)
         (FST L) /\
        (!i. group_homomorphism (X i,X i) (d i)) /\
        beal_pc_b_probe_pull L si X X P d = beal_pc_b_probe_bot L si X /\
        (!i x. x IN group_carrier (X i) /\ f i x = group_id (Y i)
               ==> ?z. z IN group_carrier (X i) /\ d i z = x)
        ==> ?Q. beal_pc_b_probe L si Y Q /\
                beal_pc_b_probe_pull L si X Y Q f = P /\
                beal_pc_b_probe_ceil L si Y Q t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_FLOOR) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  SUBGOAL_THEN
   `?g:I->idx->idx.
        (!i c. g i c IN group_carrier (X i)) /\
        (!i c. c IN group_carrier (X i) /\
               (f:I->idx->idx) i c = group_id ((Y:I->(idx)group) i)
               ==> (d:I->idx->idx) i (g i c) = c)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\(i:I) (c:idx).
         if ?z. z IN group_carrier ((X:I->(idx)group) i) /\
                (d:I->idx->idx) i z = c
         then @z. z IN group_carrier (X i) /\ d i z = c
         else group_id (X i)` THEN
    ASM_SMT_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `P:beal_probe`; `f:I->idx->idx`; `(vec 0):real^2`; `beal_cone_up t`]
   BEAL_PC_PROBE_EXISTS_DESCEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_CONE_TEMP_ZERO; BEAL_CONE_TEMP_UP] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `beal_pc_b_probe_ceil (L:beal_series) si X P t` THEN
      REWRITE_TAC[beal_pc_b_probe_ceil];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
      `beal_pc_probe_tap (L:beal_series) si X (vec 0)`; `W:beal_pc_world`;
      `x:beal_val`] BEAL_PC_PROBE_NORMAL) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_PROBE_TAP; beal_pc_world_has];
      REWRITE_TAC[beal_pc_val] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
      `X:I->(idx)group`; `X:I->(idx)group`; `(vec 0):real^2`; `x:beal_val`;
      `g:I->idx->idx`] BEAL_PC_B_PROBE_TAP_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
      `X:I->(idx)group`; `X:I->(idx)group`; `P:beal_probe`;
      `d:I->idx->idx`;
      `(\i w. (g:I->idx->idx) i ((x:beal_val) i w)):beal_val`]
     BEAL_PC_B_PROBE_HAS_PULL) THEN
    ASM_REWRITE_TAC[beal_pc_b_probe_bot] THEN
    SUBGOAL_THEN
     `(\i w. (d:I->idx->idx) i ((g:I->idx->idx) i ((x:beal_val) i w))) = x`
     (fun th -> SIMP_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:beal_probe` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Q:beal_probe` THEN
  ASM_REWRITE_TAC[beal_pc_b_probe; beal_pc_b_probe_pull;
                  beal_pc_b_probe_ceil] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `r:real` o MATCH_MP BEAL_PC_B_PROBE_BD) THEN
  EXISTS_TAC `r:real` THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `Q:beal_probe`; `f:I->idx->idx`; `(vec 0):real^2`]
   BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_CAP_ZERO) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`; `Q:beal_probe`]
   BEAL_PC_PROBE_CAP_ZERO) THEN
  ASM_REWRITE_TAC[beal_asym_eq] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[BEAL_ASYM_LE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by a global integer on residue alphabets.                  *)
(* ------------------------------------------------------------------------- *)

let beal_jets_mul_by = new_definition
 `beal_jets_mul_by (k:K ring) (n:num) (a:K) =
    \(i:I) x. ring_mul (beal_stap_mod_ring k n) (beal_stap_mod_map k n a) x`;;

let BEAL_JB_LOWERING_MUL_HOM = prove
 (`!(r:A ring) a.
        a IN ring_carrier r
        ==> group_homomorphism (ring_additive_group r,ring_additive_group r)
                               (\x. ring_mul r a x)`,
  SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
           RING_MUL; RING_ADD_LDISTRIB]);;

(* beal_jets_mul_by k n a i is additive on the ring modulo n *)
let BEAL_JETS_MUL_BY = prove
 (`!(k:K ring) (n:num) a (i:I).
        number_field k /\ ~(n = 0) /\ a IN ring_carrier (ring_of_integers k)
        ==> group_homomorphism
              (ring_additive_group (beal_stap_mod_ring k n),
               ring_additive_group (beal_stap_mod_ring k n))
              (beal_jets_mul_by k n a i)`,
  ASM_SMT_TAC[beal_jets_mul_by; BEAL_JB_LOWERING_MUL_HOM; BEAL_STAP_MOD_MAP_IN]);;

let BEAL_JETS_DOWN_KER = prove
 (`!(k:K ring) (m:num) (n:num) (i:I) x.
        number_field k /\ ~(n = 0) /\ m divides n /\
        x IN ring_carrier (beal_stap_mod_ring k n) /\
        beal_jets_down k m n i x = ring_0 (beal_stap_mod_ring k m)
        ==> ?z. z IN ring_carrier (beal_stap_mod_ring k n) /\
                beal_jets_mul_by k n (ring_of_num k m) i z = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `x:idx`]
    BEAL_STAP_MOD_MAP_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:K`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  UNDISCH_TAC
   `beal_jets_down (k:K ring) m n (i:I) (beal_stap_mod_map k n x0) =
    ring_0 (beal_stap_mod_ring k m)` THEN
  ASM_SIMP_TAC[BEAL_JETS_DOWN_MOD_O; BEAL_STAP_MOD_MAP_EQ_ZERO] THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `beal_stap_mod_map (k:K ring) n y` THEN
  ASM_SMT_TAC[BEAL_STAP_MOD_MAP_IN; beal_jets_mul_by; BEAL_STAP_MOD_MAP; RING_HOMOMORPHISM_MUL;
    RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Frames.                                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_FRAME_LIT_MUL_BY = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si A a.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        a IN ring_carrier (ring_of_integers k)
        ==> beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (beal_pc_b_probe_pull L si
                 (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 A (beal_jets_frame_literal tt))
              (beal_jets_mul_by k (p EXP beal_jets_budget_n b) a) =
            beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 (beal_jets_prism_of P a) A)
              (beal_jets_frame_literal tt)`,
  ASM_SMT_TAC[beal_jets_mul_by; BEAL_JETS_FRAME_LIT_STAR]);;

let BEAL_JB_LOWERING_GROUPS = prove
 (`!(k:K ring) (n:num).
        number_field k /\ ~(n = 0)
        ==> beal_pc_groups
              (\i:I. ring_additive_group (beal_stap_mod_ring k n))`,
  SIMP_TAC[beal_pc_groups; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
           BEAL_STAP_MOD_RING_FINITE]);;

(* A probe of the frame that is killed by m descends along the reduction to  *)
(* the ring modulo m                                                         *)
let BEAL_JETS_FRAME_LOWER = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    A (m:num) t.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        ~(m = 0) /\ m divides (p EXP beal_jets_budget_n b) /\
        beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        beal_pc_b_probe_ceil L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A t /\
        &0 <= t /\
        beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
          (ring_of_num (beal_jets_prism_ring P) m) A =
        beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))
        ==> ?Q. beal_pc_b_probe L si (\i. ring_additive_group (beal_stap_mod_ring k m)) Q /\
                beal_pc_b_probe_pull L si
                  (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                  (\i. ring_additive_group (beal_stap_mod_ring k m))
                  Q (beal_jets_down k m (p EXP beal_jets_budget_n b)) =
                beal_pc_b_probe_pull L si
                  (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
                  (\i. ring_additive_group (beal_jets_frame_x tt i))
                  A (beal_jets_frame_literal tt) /\
                beal_pc_b_probe_ceil L si (\i. ring_additive_group (beal_stap_mod_ring k m)) Q t`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_LIT) THEN
  SUBGOAL_THEN
   `ring_of_num (k:K ring) m IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `m:num`] RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_EXISTS_DESCEND THEN
  EXISTS_TAC
   `beal_jets_mul_by (k:K ring) (p EXP beal_jets_budget_n b)
      (ring_of_num k m):I->idx->idx` THEN
  ASM_SIMP_TAC[BEAL_JB_LOWERING_GROUPS; BEAL_PC_B_PROBE_PULL; BEAL_PC_B_PROBE_CEIL_PULL;
               BEAL_JETS_DOWN; BEAL_JETS_SURJ_DOWN; BEAL_JETS_MUL_BY;
               BEAL_JETS_FRAME_LIT_MUL_BY] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; BEAL_JETS_PRISM_OF; RING_OF_INTEGERS;
      BEAL_PC_B_PROBE_PULL_BOT];
    ASM_SMT_TAC[RING_ADDITIVE_GROUP; BEAL_JETS_DOWN_KER]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction commutes with multiplication.                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_JB_LOWERING_HOM_COMPOSE = prove
 (`!(G1:A group) (G2:B group) (G3:C group) f g.
        group_homomorphism (G1,G2) f /\ group_homomorphism (G2,G3) g
        ==> group_homomorphism (G1,G3) (\x. g (f x))`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; o_DEF]);;

let BEAL_JETS_DOWN_MUL_BY = prove
 (`!(L:beal_series) si (k:K ring) (m:num) (n:num) Q a.
        beal_pc_series L /\ number_field k /\ ~(m = 0) /\ ~(n = 0) /\
        m divides n /\
        beal_pc_b_probe L si (\i. ring_additive_group (beal_stap_mod_ring k m)) Q /\
        a IN ring_carrier (ring_of_integers k)
        ==> beal_pc_b_probe_pull L si (\i. ring_additive_group (beal_stap_mod_ring k n))
              (\i. ring_additive_group (beal_stap_mod_ring k n))
              (beal_pc_b_probe_pull L si (\i. ring_additive_group (beal_stap_mod_ring k n))
                 (\i. ring_additive_group (beal_stap_mod_ring k m))
                 Q (beal_jets_down k m n))
              (beal_jets_mul_by k n a) =
            beal_pc_b_probe_pull L si (\i. ring_additive_group (beal_stap_mod_ring k n))
              (\i. ring_additive_group (beal_stap_mod_ring k m))
              (beal_pc_b_probe_pull L si (\i. ring_additive_group (beal_stap_mod_ring k m))
                 (\i. ring_additive_group (beal_stap_mod_ring k m))
                 Q (beal_jets_mul_by k m a))
              (beal_jets_down k m n)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_PULL; BEAL_JB_LOWERING_GROUPS; BEAL_JETS_DOWN;
               BEAL_JETS_MUL_BY] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_CONGR THEN
  ASM_SIMP_TAC[BEAL_JB_LOWERING_GROUPS] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_JB_LOWERING_HOM_COMPOSE THEN
    REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[BEAL_JETS_DOWN; BEAL_JETS_MUL_BY];
    GEN_TAC THEN MATCH_MP_TAC BEAL_JB_LOWERING_HOM_COMPOSE THEN
    REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[BEAL_JETS_DOWN; BEAL_JETS_MUL_BY];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; beal_jets_down; beal_jets_mul_by] THEN
    X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_JETS_REDUCE) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; BEAL_STAP_MOD_MAP_IN; BEAL_JB_FULL_RANK_REDUCE_APPLY]]);;

type_invention_error := false;;
