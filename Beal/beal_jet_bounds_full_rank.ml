(* ========================================================================= *)
(* The reduction maps between the residue rings of the integers modulo n;    *)
(* taps pulled along them; the threshold log p / p^m; the Teichmuller        *)
(* element of p kills low strips; the kernel generator xi m is nilpotent of  *)
(* full rank on the main probes of a frame; every branch contributes: the    *)
(* ghost at a slot is the kernel of its branch parameter eta.                *)
(*                                                                           *)
(* The constants.                                                            *)
(*   beal_jets_reduce k m n : idx->idx   the reduction from the residue      *)
(*                               ring modulo n to the one modulo m, on the   *)
(*                               codes (BEAL_JETS_REDUCE: a ring             *)
(*                               homomorphism)                               *)
(*   beal_jets_down k m n : I->idx->idx  the constant family                 *)
(*                               \i. beal_jets_reduce k m n (BEAL_JETS_DOWN: *)
(*                               additive at every i)                        *)
(*   beal_jets_threshold p m : real      the threshold log p / p^m           *)
(* The theorems, by sections.                                                *)
(*   Reduction: BEAL_JETS_REDUCE, _SURJ_REDUCE,                              *)
(*     BEAL_JB_FULL_RANK_REDUCE_APPLY,                                       *)
(*     BEAL_JETS_DOWN, _DOWN_MOD_O, _SURJ_DOWN, BEAL_JETS_TAP_PULL_LE,       *)
(*     _TAP_MUL.                                                             *)
(*   Teichmuller term: BEAL_JETS_CP_NORM_P, BEAL_JETS_THRESHOLD_POS,         *)
(*     _THRESHOLD_LE, BEAL_JETS_FRAME_TEICH_P_POW,                           *)
(*     _KILL_TEICH_P_POW, _KILL_P_SUB_XI, _STAR_P.                           *)
(*   Nilpotence: BEAL_JETS_FRAME_DVD_CHOOSE, _NILP_P, _NILP.                 *)
(*   Full rank: BEAL_JETS_FRAME_LIT_XI_POW, _LOSS_XI_GE, _CAP_STAR_XI,       *)
(*     _LOSS_XI, _FULL.                                                      *)
(*   Each branch contributes: BEAL_JETS_FRAME_GHOST_LE_KER, _LOSS_ETA_GE,    *)
(*     _LOSS_ETA, _GHOST_EQ_KER.                                             *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_curved.ml: the frame block, the groups).   *)
(* - The residue ring of the integers modulo n is the ring on codes          *)
(*   beal_stap_mod_ring k n (Beal/beal_sector_tap_support_mod_o.ml), with    *)
(*   the map beal_stap_mod_map k n of the integers to it. On codes           *)
(*   beal_jets_reduce is defined by choice: beal_jets_reduce k m n y is      *)
(*   beal_stap_mod_map k m x for a chosen integer x with                     *)
(*   beal_stap_mod_map k n x = y; BEAL_JB_FULL_RANK_REDUCE_APPLY determines  *)
(*   the map on the carrier. THE ARGUMENTS ARE k m n WITH m DIVIDING n: the  *)
(*   map goes from the ring modulo n to the ring modulo m; m divides n is a  *)
(*   hypothesis of the statements. beal_jets_down k m n i is the same map    *)
(*   for every index i:I.                                                    *)
(* - The tap at t is beal_pc_b_probe_tap L si A t for the group              *)
(*   A:(idx)group, a bounded probe on the family \i:I. A; maps between       *)
(*   constant families are \i. f.                                            *)
(* - The multiplication by a natural number c on the residues modulo n is    *)
(*   \i x. ring_mul (beal_stap_mod_ring k n)                                 *)
(*                  (beal_stap_mod_map k n (ring_of_num k c)) x.             *)
(* - The field C_p is pbeal_cp av for the absolute value av of the prism;    *)
(*   the prime p in it is ring_of_num (pbeal_cp av) p, and in the ring of    *)
(*   the prism it is ring_of_num (beal_jets_prism_ring P) p (as in           *)
(*   Beal/beal_jets_prism.ml, BEAL_JETS_PRISM_XI_DEF).                       *)
(* - Frames: the block of hypotheses of Beal/beal_jet_bounds_curved.ml.      *)
(*   The star, the kernel, the loss and the fullness of a coefficient are    *)
(*   beal_jets_coeff_star, _coeff_ker, _coeff_loss, _coeff_full at           *)
(*   beal_jets_frame_x tt and beal_jets_frame_c tt; a slot is                *)
(*   s IN beal_jets_slot k, with the first component FST s.                  *)
(* - beal_jets_reduce, beal_jets_down and their lemmas have number_field k   *)
(*   and ~(n = 0) (the ring on codes has no meaning otherwise). With m       *)
(*   dividing n this gives ~(m = 0).                                         *)
(* - BEAL_JETS_SURJ_REDUCE, _SURJ_DOWN: surjective relative to the           *)
(*   carriers; _SURJ_DOWN in the form that the pull laws ask (group_carrier  *)
(*   of the additive groups), for every net.                                 *)
(* - BEAL_JETS_TAP_PULL_LE: the three groups are finite abelian groups on    *)
(*   codes; the hypothesis on the kernels is asked on the carrier of A       *)
(*   only.                                                                   *)
(* - BEAL_JETS_CP_NORM_P: for every absolute value av above p.               *)
(* Inputs: Beal/beal_jet_bounds_curved.ml (through it strips, coefficients,  *)
(* frames, bounded probes, the prism, the residue rings on codes).           *)
(* Auxiliary lemmas (prefix BEAL_JB_FULL_RANK): _HOM_FACTOR (a map that      *)
(* agrees with a ring homomorphism after a surjective one is a ring          *)
(* homomorphism), _MOD_MAP_EQ (equal residues iff n divides the              *)
(* difference), _NUM_DIVIDES, _NUM_IN (natural numbers in the ring of        *)
(* integers), _REDUCE_LIFT, _REDUCE_APPLY (the map on the carrier, proved    *)
(* before BEAL_JETS_REDUCE), _KER_FACTOR (a                                  *)
(* homomorphism that vanishes on a kernel is constant on the fibres),        *)
(* _MUL_KER (the kernel of the multiplication by c modulo c * m is the       *)
(* kernel of the reduction to m), _BINOM_HIGH, _BINOM_LOW (divisibility of   *)
(* the terms of the binomial expansion in BEAL_JETS_FRAME_NILP).             *)
(* The proofs: beal_jets_reduce is by choice, so its laws go through         *)
(* _HOM_FACTOR; BEAL_JETS_TAP_PULL_LE uses a guarded chosen preimage;        *)
(* BEAL_JETS_FRAME_LIT_XI_POW treats i = 0 apart (the law of a - b dividing  *)
(* a^n - b^n has n nonzero); BEAL_JETS_FRAME_LOSS_ETA gets the termwise      *)
(* equality from SUM_LT.                                                     *)
(* Arithmetic priority: real. The natural-number binders (p, m, n, c, d,     *)
(* q, i, j) are annotated or fixed by a constant.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 40 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_curved.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Reduction.                                                                *)
(* ------------------------------------------------------------------------- *)

(* The reduction of the residue rings, modulo n to modulo m, for m | n *)
let beal_jets_reduce = new_definition
 `beal_jets_reduce (k:K ring) (m:num) (n:num) =
    \y. beal_stap_mod_map k m
          (@x. x IN ring_carrier (ring_of_integers k) /\
               beal_stap_mod_map k n x = y)`;;

(* A map that agrees with a ring homomorphism g after a surjective ring      *)
(* homomorphism f is a ring homomorphism                                     *)
let BEAL_JB_FULL_RANK_HOM_FACTOR = prove
 (`!(r:A ring) (s:B ring) (t:C ring) f g h.
        ring_homomorphism (r,s) f /\ ring_homomorphism (r,t) g /\
        (!y. y IN ring_carrier s ==> ?a. a IN ring_carrier r /\ f a = y) /\
        (!a. a IN ring_carrier r ==> h (f a) = g a)
        ==> ring_homomorphism (s,t) h`,
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RING_0; RING_1;
    RING_NEG; RING_ADD; RING_MUL]);;

(* Two integers have the same residue modulo n iff n divides their           *)
(* difference in the ring of integers                                        *)
let BEAL_JB_FULL_RANK_MOD_MAP_EQ = prove
 (`!(k:K ring) n x y.
        number_field k /\ ~(n = 0) /\
        x IN ring_carrier (ring_of_integers k) /\
        y IN ring_carrier (ring_of_integers k)
        ==> (beal_stap_mod_map k n x = beal_stap_mod_map k n y <=>
             ring_divides (ring_of_integers k) (ring_of_num k n)
                          (ring_sub (ring_of_integers k) x y))`,
  ASM_SMT_TAC[BEAL_STAP_MOD_MAP_EQ_ZERO; RING_SUB; BEAL_STAP_MOD_MAP;
    RING_HOMOMORPHISM_SUB; RING_SUB_EQ_0; BEAL_STAP_MOD_MAP_IN]);;

(* Divisibility of natural numbers passes to the ring of integers *)
let BEAL_JB_FULL_RANK_NUM_DIVIDES = prove
 (`!(k:K ring) (m:num) (n:num).
        m divides n
        ==> ring_divides (ring_of_integers k) (ring_of_num k m)
                         (ring_of_num k n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
  SUBGOAL_THEN `ring_of_num (k:K ring) = ring_of_num (ring_of_integers k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_MUL; ring_divides; RING_OF_NUM] THEN
  EXISTS_TAC `ring_of_num (ring_of_integers (k:K ring)) q` THEN
  REWRITE_TAC[RING_OF_NUM]);;

(* The chosen integer lift of a residue *)
let BEAL_JB_FULL_RANK_REDUCE_LIFT = prove
 (`!(k:K ring) (n:num) y.
        number_field k /\ ~(n = 0) /\
        y IN ring_carrier (beal_stap_mod_ring k n)
        ==> (@x. x IN ring_carrier (ring_of_integers k) /\
                 beal_stap_mod_map k n x = y) IN
            ring_carrier (ring_of_integers k) /\
            beal_stap_mod_map k n
              (@x. x IN ring_carrier (ring_of_integers k) /\
                   beal_stap_mod_map k n x = y) = y`,
  ASM_SMT_TAC[BEAL_STAP_MOD_MAP_SURJECTIVE]);;

(* The reduction of the residue of an integer, proved before                 *)
(* BEAL_JETS_REDUCE (whose proof needs it)                                   *)
let BEAL_JB_FULL_RANK_REDUCE_APPLY = prove
 (`!(k:K ring) (m:num) (n:num) x.
        number_field k /\ ~(n = 0) /\ m divides n /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_reduce k m n (beal_stap_mod_map k n x) =
            beal_stap_mod_map k m x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_reduce] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `beal_stap_mod_map (k:K ring) n x`]
    BEAL_JB_FULL_RANK_REDUCE_LIFT) THEN
  ASM_SIMP_TAC[BEAL_STAP_MOD_MAP_IN] THEN
  SPEC_TAC(`@x'. x' IN ring_carrier (ring_of_integers (k:K ring)) /\
                 beal_stap_mod_map k n x' = beal_stap_mod_map k n x`,
           `z:K`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `z:K`; `x:K`]
    BEAL_JB_FULL_RANK_MOD_MAP_EQ) THEN
  MP_TAC(ISPECL [`k:K ring`; `m:num`; `z:K`; `x:K`]
    BEAL_JB_FULL_RANK_MOD_MAP_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_TRANS THEN
  EXISTS_TAC `ring_of_num (k:K ring) n` THEN
  ASM_SIMP_TAC[BEAL_JB_FULL_RANK_NUM_DIVIDES]);;

(* The reduction is a ring homomorphism *)
let BEAL_JETS_REDUCE = prove
 (`!(k:K ring) (m:num) (n:num).
        number_field k /\ ~(n = 0) /\ m divides n
        ==> ring_homomorphism
              (beal_stap_mod_ring k n,beal_stap_mod_ring k m)
              (beal_jets_reduce k m n)`,
  ASM_SMT_TAC[DIVIDES_ZERO; BEAL_JB_FULL_RANK_HOM_FACTOR; BEAL_STAP_MOD_MAP;
    BEAL_JB_FULL_RANK_REDUCE_APPLY; BEAL_STAP_MOD_MAP_SURJECTIVE]);;

(* The reduction is surjective (relative to the carriers) *)
let BEAL_JETS_SURJ_REDUCE = prove
 (`!(k:K ring) (m:num) (n:num).
        number_field k /\ ~(n = 0) /\ m divides n
        ==> !y. y IN ring_carrier (beal_stap_mod_ring k m)
                ==> ?x. x IN ring_carrier (beal_stap_mod_ring k n) /\
                        beal_jets_reduce k m n x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `m:num`; `y:idx`]
    BEAL_STAP_MOD_MAP_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:K` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST_ALL_TAC o SYM))) THEN
  EXISTS_TAC `beal_stap_mod_map (k:K ring) n x` THEN
  ASM_SIMP_TAC[BEAL_STAP_MOD_MAP_IN; BEAL_JB_FULL_RANK_REDUCE_APPLY]);;

(* The reduction as a family of additive maps *)
let beal_jets_down = new_definition
 `beal_jets_down (k:K ring) (m:num) (n:num) =
    \i:I. beal_jets_reduce k m n`;;

(* Every member of the family is a homomorphism of the additive groups *)
let BEAL_JETS_DOWN = prove
 (`!(k:K ring) (m:num) (n:num) (i:I).
        number_field k /\ ~(n = 0) /\ m divides n
        ==> group_homomorphism
              (ring_additive_group (beal_stap_mod_ring k n),
               ring_additive_group (beal_stap_mod_ring k m))
              (beal_jets_down k m n i)`,
  ASM_SMT_TAC[beal_jets_down; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; BEAL_JETS_REDUCE]);;

let BEAL_JETS_DOWN_MOD_O = prove
 (`!(k:K ring) (m:num) (n:num) (i:I) x.
        number_field k /\ ~(n = 0) /\ m divides n /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_down k m n i (beal_stap_mod_map k n x) =
            beal_stap_mod_map k m x`,
  SIMP_TAC[beal_jets_down; BEAL_JB_FULL_RANK_REDUCE_APPLY]);;

(* The family is surjective (in the form of the hypothesis of the pull laws) *)
let BEAL_JETS_SURJ_DOWN = prove
 (`!(u:(I)net) (k:K ring) (m:num) (n:num).
        number_field k /\ ~(n = 0) /\ m divides n
        ==> eventually
             (\i. !y. y IN group_carrier
                             (ring_additive_group (beal_stap_mod_ring k m))
                      ==> ?x. x IN group_carrier
                                     (ring_additive_group
                                        (beal_stap_mod_ring k n)) /\
                              beal_jets_down k m n i x = y)
             u`,
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; beal_jets_down; RING_ADDITIVE_GROUP;
    BEAL_JETS_SURJ_REDUCE]);;

(* A homomorphism f that vanishes on the kernel of g is constant on the      *)
(* fibres of g                                                               *)
let BEAL_JB_FULL_RANK_KER_FACTOR = prove
 (`!(A:X group) (B:Y group) (C:Z group) f g.
        group_homomorphism (A,B) f /\ group_homomorphism (A,C) g /\
        (!x. x IN group_carrier A /\ g x = group_id C ==> f x = group_id B)
        ==> !x y. x IN group_carrier A /\ y IN group_carrier A /\ g x = g y
                  ==> f x = f y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_div (A:X group) x y`) THEN
  SUBGOAL_THEN `(f:X->Y) x IN group_carrier B /\ f y IN group_carrier B /\
                (g:X->Z) y IN group_carrier C`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_DIV; GROUP_DIV; GROUP_DIV_EQ_ID]);;

(* The tap pulled along f is below the tap pulled along g when f vanishes    *)
(* on the kernel of g (A, B, C finite abelian groups on codes)               *)
let BEAL_JETS_TAP_PULL_LE = prove
 (`!(L:beal_series) si (A:(idx)group) (B:(idx)group) (C:(idx)group) t f g.
        beal_pc_series L /\ beal_pc_groups (\i:I. A) /\
        beal_pc_groups (\i:I. B) /\ beal_pc_groups (\i:I. C) /\
        &0 <= t /\
        group_homomorphism (A,B) f /\ group_homomorphism (A,C) g /\
        (!x. x IN group_carrier A /\ g x = group_id C ==> f x = group_id B)
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si (\i. A) (\i. B)
                 (beal_pc_b_probe_tap L si B t) (\i. f))
              (beal_pc_b_probe_pull L si (\i. A) (\i. C)
                 (beal_pc_b_probe_tap L si C t) (\i. g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
    `\i:I. (A:(idx)group)`; `\i:I. (B:(idx)group)`;
    `beal_pc_b_probe_tap (L:beal_series) si (B:(idx)group) t`;
    `\i:I. (f:idx->idx)`; `x:beal_val`] BEAL_PC_B_PROBE_HAS_PULL) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
    `\i:I. (A:(idx)group)`; `\i:I. (C:(idx)group)`;
    `beal_pc_b_probe_tap (L:beal_series) si (C:(idx)group) t`;
    `\i:I. (g:idx->idx)`; `x:beal_val`] BEAL_PC_B_PROBE_HAS_PULL) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_TAP] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW_TAP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(i:I) (w:beal_pc_samples). (x:beal_val) i w IN group_carrier (A:(idx)group)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; BEAL_PC_PROBE_TAP; beal_pc_world_has; beal_pc_val];
     ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
    `\i:I. (C:(idx)group)`; `\i:I. (B:(idx)group)`; `beal_cone_up t`;
    `\(i:I) (w:beal_pc_samples). (g:idx->idx) ((x:beal_val) i w)`;
    `\(i:I) (c:idx).
        if ?a. a IN group_carrier (A:(idx)group) /\ (g:idx->idx) a = c
        then (f:idx->idx) (@a. a IN group_carrier A /\ g a = c)
        else group_id (B:(idx)group)`]
   BEAL_PC_B_PROBE_TAP_MAP) THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier (A:(idx)group)
        ==> (f:idx->idx) a IN group_carrier (B:(idx)group)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_JB_FULL_RANK_KER_FACTOR]);;

(* A natural number is an integer of k *)
let BEAL_JB_FULL_RANK_NUM_IN = prove
 (`!(k:K ring) (c:num). ring_of_num k c IN ring_carrier (ring_of_integers k)`,
  MATCH_ACCEPT_TAC BEAL_RESIDUE_NUM_IN);;

(* The kernel of the multiplication by c on the residues modulo c * m is     *)
(* the kernel of the reduction modulo m (for BEAL_JETS_TAP_MUL)              *)
let BEAL_JB_FULL_RANK_MUL_KER = prove
 (`!(k:K ring) (m:num) (c:num) x.
        number_field k /\ ~(m = 0) /\ ~(c = 0) /\
        x IN ring_carrier (beal_stap_mod_ring k (c * m))
        ==> (ring_mul (beal_stap_mod_ring k (c * m))
               (beal_stap_mod_map k (c * m) (ring_of_num k c)) x =
             ring_0 (beal_stap_mod_ring k (c * m)) <=>
             beal_jets_reduce k m (c * m) x = ring_0 (beal_stap_mod_ring k m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(c * m = 0) /\ m divides (c * m)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `c * m:num`; `x:idx`]
    BEAL_STAP_MOD_MAP_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:K` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST_ALL_TAC o SYM))) THEN
  ASM_SIMP_TAC[BEAL_JB_FULL_RANK_REDUCE_APPLY; BEAL_STAP_MOD_MAP_EQ_ZERO] THEN
  MP_TAC(ISPECL [`k:K ring`; `c * m:num`] BEAL_STAP_MOD_MAP) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; BEAL_JB_FULL_RANK_NUM_IN; BEAL_STAP_MOD_MAP_EQ_ZERO;
    RING_MUL; RING_OF_INTEGERS; RING_OF_NUM_MUL; INTEGRAL_DOMAIN_DIVIDES_LMUL2;
    INTEGRAL_DOMAIN_RING_OF_INTEGERS; NUMBER_FIELD_IMP_FIELD; RING_OF_NUM_EQ_0;
    number_field; DIVIDES_ZERO]);;

(* Tapping through multiplication *)
let BEAL_JETS_TAP_MUL = prove
 (`!(L:beal_series) si (k:K ring) (m:num) (n:num) t (c:num).
        beal_pc_series L /\ number_field k /\ ~(m = 0) /\ ~(n = 0) /\
        &0 <= t /\ m divides n /\ n = c * m
        ==> beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_stap_mod_ring k n))
              (\i. ring_additive_group (beal_stap_mod_ring k n))
              (beal_pc_b_probe_tap L si
                 (ring_additive_group (beal_stap_mod_ring k n)) t)
              (\i x. ring_mul (beal_stap_mod_ring k n)
                       (beal_stap_mod_map k n (ring_of_num k c)) x) =
            beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_stap_mod_ring k n))
              (\i. ring_additive_group (beal_stap_mod_ring k m))
              (beal_pc_b_probe_tap L si
                 (ring_additive_group (beal_stap_mod_ring k m)) t)
              (beal_jets_down k m n)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[beal_jets_down] THEN
  SUBGOAL_THEN
   `beal_pc_groups
      (\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) (c * m))) /\
    beal_pc_groups
      (\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) m))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pc_groups; RING_ADDITIVE_GROUP;
                 ABELIAN_RING_ADDITIVE_GROUP; BEAL_STAP_MOD_RING_FINITE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_JETS_TAP_PULL_LE THEN
  ASM_SMT_TAC[RING_ADDITIVE_GROUP; BEAL_JB_FULL_RANK_MUL_KER; BEAL_JB_CURVED_MUL_HOM;
    BEAL_STAP_MOD_MAP_IN; BEAL_JB_FULL_RANK_NUM_IN; GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
    BEAL_JETS_REDUCE]);;

(* ------------------------------------------------------------------------- *)
(* Teichmuller term.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_CP_NORM_P = prove
 (`!(p:num) av.
        beal_pabs p av
        ==> pbeal_cnorm av (ring_of_num (pbeal_cp av) p) = inv(&p)`,
  ASM_SMT_TAC[BEAL_PABS; PBEAL_M4_CP_NORM_P]);;

let beal_jets_threshold = new_definition
 `beal_jets_threshold (p:num) (m:num) = log(&p) / &p pow m`;;

let BEAL_JETS_THRESHOLD_POS = prove
 (`!(p:num) (m:num). prime p ==> &0 < beal_jets_threshold p m`,
  ASM_SMT_TAC[beal_jets_threshold; REAL_LT_DIV; BEAL_JETS_LOG_PRIME_POS; REAL_POW_LT;
    PRIME_IMP_NZ]);;

let BEAL_JETS_THRESHOLD_LE = prove
 (`!(p:num) (m:num). prime p ==> beal_jets_threshold p m <= log(&p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_threshold] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `&0 < &p pow m /\ &1 <= &p pow m /\ &0 < log(&p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_LOG_PRIME_POS; REAL_POW_LT; REAL_POW_LE_1;
                 REAL_OF_NUM_LT; REAL_OF_NUM_LE;
                 ARITH_RULE `2 <= p ==> 0 < p /\ 1 <= p`];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_MUL_RID; REAL_LE_LMUL; REAL_LT_IMP_LE]);;

let BEAL_JETS_FRAME_TEICH_P_POW = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (d:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_pow (beal_jets_prism_ring P)
                 (beal_jets_prism_teich P m (ring_of_num (pbeal_cp av) p)) d)
              (beal_jets_frame_f tt si g) =
            beal_jets_frame_f tt si
              (beal_jets_strip_tilt g (&d * beal_jets_threshold p m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `sg:K->complex` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  ABBREV_TAC `pc = ring_of_num (pbeal_cp av) p` THEN
  ABBREV_TAC `tp = beal_jets_prism_teich (P:beal_prism) m pc` THEN
  SUBGOAL_THEN `beal_jets_prism_is_teich (P:beal_prism) tp /\
                tp IN ring_carrier (beal_jets_prism_ring P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_IS_TEICH_TEICH; BEAL_JETS_PRISM_TEICH; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_jets_prism_ev (P:beal_prism) (m,sg) tp = pc`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_EV_TEICH; REAL_INV_LE_1; RING_OF_NUM; BEAL_JETS_CP_NORM_P;
     BEAL_PABS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`si:beal_sector`; `ring_pow (beal_jets_prism_ring (P:beal_prism)) tp d`;
    `(m:num,sg:K->complex)`; `g:real->real`] (beal_jets_frame_law BEAL_JETS_FRAME_STAR_F))
    THEN ASM_SIMP_TAC[BEAL_JETS_SLOT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_JETS_PRISM_TEICH_POW];
      ALL_TAC] THEN
    MP_TAC(ISPEC `(m:num,sg:K->complex)` (beal_jets_frame_law BEAL_JETS_PRISM_EV)) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_0; PBEAL_M4_CP_NORM_POW;
      PBEAL_M4_CP_NORM_0; REAL_POW_EQ_0; REAL_INV_EQ_0; RING_OF_NUM; BEAL_JETS_SLOT;
      BEAL_JETS_CP_NORM_P; BEAL_PABS];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[BEAL_JETS_PRISM_W_POW; beal_jets_prism_w; beal_jets_threshold; LIB_RLOG_INV;
    REAL_NEG_NEG; LIB_RLOG_POS; RING_OF_NUM; BEAL_JETS_SLOT; BEAL_JETS_CP_NORM_P;
    BEAL_PABS]);;

let BEAL_JETS_FRAME_KILL_TEICH_P_POW = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (d:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g /\
        beal_jets_strip_low g (&d * beal_jets_threshold p m)
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_pow (beal_jets_prism_ring P)
                 (beal_jets_prism_teich P m (ring_of_num (pbeal_cp av) p)) d)
              (beal_jets_frame_f tt si g) =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  ASM_SMT_TAC[BEAL_JETS_FRAME_TEICH_P_POW; BEAL_JETS_STRIP_TILT_EQ_BOT;
    BEAL_JETS_FRAME_F_BOT]);;

let BEAL_JETS_FRAME_KILL_P_SUB_XI = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g /\ beal_jets_strip_low g (beal_jets_threshold p m)
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_sub (beal_jets_prism_ring P) (ring_of_num (beal_jets_prism_ring P) p)
                 (beal_jets_prism_xi P m))
              (beal_jets_frame_f tt si g) =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_jets_prism_teich (P:beal_prism) m (ring_of_num (pbeal_cp av) p) IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_TEICH; RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_JETS_PRISM_XI_DEF th]) THEN
  SUBGOAL_THEN
   `ring_sub (beal_jets_prism_ring (P:beal_prism))
      (ring_of_num (beal_jets_prism_ring P) p)
      (ring_sub (beal_jets_prism_ring P)
         (ring_of_num (beal_jets_prism_ring P) p)
         (beal_jets_prism_teich P m (ring_of_num (pbeal_cp av) p))) =
    beal_jets_prism_teich P m (ring_of_num (pbeal_cp av) p)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!a b. a IN ring_carrier (r:R ring) /\ b IN ring_carrier r
            ==> ring_sub r a (ring_sub r a b) = b`) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_KILL_TEICH_P_POW; RING_POW_1]);;

let BEAL_JETS_FRAME_STAR_P = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g A.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g /\ beal_jets_strip_low g (beal_jets_threshold p m) /\
        beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A /\
        beal_pc_probe_le A (beal_jets_frame_f tt si g)
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_of_num (beal_jets_prism_ring P) p) A =
            beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_xi P m) A`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_STAR_CONGR THEN
  EXISTS_TAC `beal_jets_prism_ring (P:beal_prism)` THEN
  ASM_SIMP_TAC[RING_OF_NUM; BEAL_JETS_PRISM_XI] THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_KILL_DOWN THEN
  MAP_EVERY EXISTS_TAC [`beal_jets_prism_ring (P:beal_prism)`;
    `beal_jets_frame_f (tt:beal_frame) si g`] THEN
  ASM_SMT_TAC[RING_SUB; RING_OF_NUM; BEAL_JETS_FRAME_F; BEAL_JETS_FRAME_KILL_P_SUB_XI;
    BEAL_JETS_PRISM_XI]);;

(* ------------------------------------------------------------------------- *)
(* Nilpotence.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_FRAME_DVD_CHOOSE = prove
 (`!(q:num) (d:num) (n:num) (i:num).
        i <= d /\ d <= n /\ (q EXP d * FACT d) divides n
        ==> (q EXP i) divides binom(n,i)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP; DIVIDES_1]; ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN STRIP_TAC THEN
  SUBGOAL_THEN `?n'. n = SUC n'` (X_CHOOSE_THEN `n':num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `n - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`q EXP (SUC i)`; `binom(SUC n',SUC i)`; `SUC i`]
    DIVIDES_RMUL2_EQ) THEN
  REWRITE_TAC[NOT_SUC] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `binom(SUC n',SUC i) * SUC i = SUC n' * binom(n',i)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BINOM_BOTTOM_STEP; BINOM_TOP_STEP];
    ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_RMUL THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    DIVIDES_TRANS)) THEN
  ASM_SMT_TAC[DIVIDES_MUL2; DIVIDES_EXP_LE_IMP; DIVIDES_FACT]);;

let BEAL_JETS_FRAME_NILP_P = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si A.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) A
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_pow (beal_jets_prism_ring P) (ring_of_num (beal_jets_prism_ring P) p)
                        (beal_jets_budget_n b)) A =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_STAR_ZERO_OF THEN
  EXISTS_TAC `beal_jets_prism_ring (P:beal_prism)` THEN
  BEAL_JETS_FRAME_SIMP_TAC[] THEN
  ASM_SMT_TAC[RING_OF_NUM_EXP; BEAL_JETS_PRISM_OF; RING_HOMOMORPHISM_RING_OF_NUM;
    RING_OF_INTEGERS; BEAL_JETS_FRAME_COMPATIBLE; BEAL_JB_FULL_RANK_NUM_IN;
      EVENTUALLY_MONO; BEAL_STAP_MOD_MAP_EQ_ZERO; RING_DIVIDES_REFL; RING_HOMOMORPHISM_0;
    BEAL_JETS_FRAME_LITERAL]);;

(* The two divisibilities of the terms of the binomial expansion of          *)
(* (-t + q)^n that the proof of BEAL_JETS_FRAME_NILP uses: a term with       *)
(* exponent j >= d of -t is divisible by t^d, and a term whose binomial      *)
(* coefficient is divisible by q^j is divisible by q^n                       *)
let BEAL_JB_FULL_RANK_BINOM_HIGH = prove
 (`!(r:A ring) t y c (d:num) (j:num) (e:num).
        t IN ring_carrier r /\ y IN ring_carrier r /\ c IN ring_carrier r /\
        d <= j
        ==> ring_divides r (ring_pow r t d)
              (ring_mul r c
                 (ring_mul r (ring_pow r (ring_neg r t) j) (ring_pow r y e)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_DIVIDES_LMUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_DIVIDES_RMUL THEN
  ASM_SIMP_TAC[RING_POW] THEN MATCH_MP_TAC RING_DIVIDES_TRANS THEN
  EXISTS_TAC `ring_pow r (ring_neg r t:A) d` THEN ASM_SMT_TAC[RING_DIVIDES_POW_POW;
    RING_DIVIDES_NEG; RING_DIVIDES_REFL; RING_DIVIDES_POW_LE; RING_NEG]);;

let BEAL_JB_FULL_RANK_BINOM_LOW = prove
 (`!(r:A ring) (q:num) x (N:num) (n:num) (j:num).
        x IN ring_carrier r /\ j <= n /\ (q EXP j) divides N
        ==> ring_divides r (ring_pow r (ring_of_num r q) n)
              (ring_mul r (ring_of_num r N)
                 (ring_mul r x (ring_pow r (ring_of_num r q) (n - j))))`,
  ASM_SMT_TAC[divides; RING_POW_ADD; RING_OF_NUM; RING_OF_NUM_MUL; RING_OF_NUM_EXP;
    RING_DIVIDES_MUL2; RING_DIVIDES_REFL; RING_DIVIDES_LMUL]);;

let BEAL_JETS_FRAME_NILP = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\ beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_xi P m)
                        (beal_jets_budget_n b))
              (beal_jets_frame_f tt si g) =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_JETS_BUDGET_ENOUGH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_POS) THEN
  SUBGOAL_THEN `beal_jets_strip_low g (&d * beal_jets_threshold p m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_jets_strip_low; beal_jets_threshold] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `r:real` o MATCH_MP BEAL_JETS_STRIP_LOW) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `e <= y ==> x <= e ==> x <= y`) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN
     `&0 < &p pow m /\ &p pow m <= &p pow (beal_jets_budget_shifts b)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
        ASM_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `a * b / c = (a * b) / c`] THEN
    ASM_SMT_TAC[REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `tp = beal_jets_prism_teich (P:beal_prism) m
           (ring_of_num (pbeal_cp av) p)` THEN
  SUBGOAL_THEN `tp IN ring_carrier (beal_jets_prism_ring (P:beal_prism))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_TEICH; RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_JETS_PRISM_XI_DEF th]) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub (beal_jets_prism_ring (P:beal_prism))
      (ring_of_num (beal_jets_prism_ring P) p) tp =
    ring_add (beal_jets_prism_ring P) (ring_neg (beal_jets_prism_ring P) tp)
      (ring_of_num (beal_jets_prism_ring P) p)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ring_sub; RING_ADD_SYM; RING_NEG; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_BINOMIAL_THEOREM; RING_NEG; RING_OF_NUM] THEN
  SUBGOAL_THEN `ring_neg (beal_jets_prism_ring (P:beal_prism)) tp IN
                ring_carrier (beal_jets_prism_ring P)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_KILL_SUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; BEAL_JETS_FRAME_F] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `d <= j \/ j < d:num`) THENL
   [MATCH_MP_TAC BEAL_JETS_COEFF_KILL_DVD THEN
    MAP_EVERY EXISTS_TAC
     [`beal_jets_prism_ring (P:beal_prism)`;
      `ring_pow (beal_jets_prism_ring (P:beal_prism)) tp d`] THEN
    ASM_SMT_TAC[RING_MUL; RING_POW; RING_OF_NUM; BEAL_JETS_FRAME_KILL_TEICH_P_POW;
      BEAL_JB_FULL_RANK_BINOM_HIGH; BEAL_JETS_FRAME_F];
    MATCH_MP_TAC BEAL_JETS_COEFF_KILL_DVD THEN
    MAP_EVERY EXISTS_TAC
     [`beal_jets_prism_ring (P:beal_prism)`;
      `ring_pow (beal_jets_prism_ring (P:beal_prism))
         (ring_of_num (beal_jets_prism_ring P) p) (beal_jets_budget_n b)`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM; BEAL_JETS_FRAME_F] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_JETS_FRAME_NILP_P; BEAL_JETS_FRAME_F];
      MATCH_MP_TAC BEAL_JB_FULL_RANK_BINOM_LOW THEN
      ASM_SIMP_TAC[RING_POW] THEN
      MATCH_MP_TAC BEAL_JETS_FRAME_DVD_CHOOSE THEN
      EXISTS_TAC `d:num` THEN ASM_SIMP_TAC[LT_IMP_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* Full rank.                                                                *)
(* ------------------------------------------------------------------------- *)

(* The tap lives on the ring modulo p^j, the map beal_jets_down goes from    *)
(* the ring modulo p^(beal_jets_budget_n b) to it                            *)
let BEAL_JETS_FRAME_LIT_XI_POW = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g D t (i:num) (j:num).
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g /\ beal_jets_period p D /\
        beal_jets_strip_flat g D t /\
        beal_jets_strip_low g (beal_jets_threshold p m) /\
        beal_jets_budget_n b = i + j
        ==> beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_xi P m) i)
                 (beal_jets_frame_f tt si g))
              (beal_jets_frame_literal tt) =
            beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP j)))
              (beal_pc_b_probe_tap L si
                 (ring_additive_group (beal_stap_mod_ring k (p EXP j))) t)
              (beal_jets_down k (p EXP j) (p EXP beal_jets_budget_n b))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_eq o concl)) THEN
  BEAL_JETS_FRAME_TYPING_TAC THEN
  SUBGOAL_THEN
   `beal_jets_coeff_star (L:beal_series) si (beal_jets_frame_x (tt:beal_frame))
      (beal_jets_frame_c tt)
      (ring_pow (beal_jets_prism_ring (P:beal_prism)) (beal_jets_prism_xi P m) i)
      (beal_jets_frame_f tt si g) =
    beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
      (beal_jets_prism_of P (ring_of_num (k:K ring) (p EXP i)))
      (beal_jets_frame_f tt si g)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_OF) THEN
    SUBGOAL_THEN
     `beal_jets_prism_of (P:beal_prism) (ring_of_num (k:K ring) (p EXP i)) =
      ring_pow (beal_jets_prism_ring P)
               (ring_of_num (beal_jets_prism_ring P) p) i`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_OF_NUM_EXP; RING_HOMOMORPHISM_RING_OF_NUM; RING_OF_INTEGERS];
      ALL_TAC] THEN
    ASM_CASES_TAC `i = 0` THENL [ASM_SIMP_TAC[ring_pow]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC BEAL_JETS_COEFF_STAR_CONGR THEN
    EXISTS_TAC `beal_jets_prism_ring (P:beal_prism)` THEN
    ASM_SMT_TAC[RING_POW; RING_OF_NUM; BEAL_JETS_COEFF_KILL_DVD; RING_SUB;
      BEAL_JETS_FRAME_KILL_P_SUB_XI; RING_DIVIDES_SUB_POW; BEAL_JETS_FRAME_F;
      BEAL_JETS_PRISM_XI];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_LIT_STAR; BEAL_JB_FULL_RANK_NUM_IN; BEAL_JETS_FRAME_F] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`si:beal_sector`; `g:real->real`;
     `D:beal_band`; `t:real`] o MATCH_MP BEAL_JETS_FRAME_SATURATE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BEAL_JETS_STRIP_LOW_MONO THEN
    EXISTS_TAC `beal_jets_threshold p m` THEN
    ASM_SIMP_TAC[BEAL_JETS_THRESHOLD_LE];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_TAP_MUL THEN
  ASM_SMT_TAC[beal_jets_strip_flat; DIVIDES_EXP_LE_IMP; EXP_ADD]);;

let BEAL_JETS_FRAME_LOSS_XI_GE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\ beal_jets_strip b g
        ==> &(extension_degree (subfield_generated k {},k) I) *
            beal_jets_strip_area g <=
            beal_jets_coeff_loss L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_xi P m) (beal_jets_frame_f tt si g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_BIG) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `beal_jets_frame_x (tt:beal_frame)`;
    `beal_jets_prism_ring (P:beal_prism)`;
    `beal_jets_frame_c (tt:beal_frame)`;
    `beal_jets_prism_xi (P:beal_prism) m`;
    `beal_jets_frame_f (tt:beal_frame) si g`; `beal_jets_budget_n b`]
   BEAL_JETS_COEFF_LOSS_POW) THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_STABLE_F; BEAL_JETS_COEFF_LOSS_OF_KILL; RING_POW;
    BEAL_JETS_FRAME_NILP; BEAL_JETS_FRAME_CAP_F; REAL_LE_LMUL_EQ; BEAL_JETS_FRAME_F;
    BEAL_JETS_PRISM_XI]);;

let BEAL_JETS_FRAME_CAP_STAR_XI = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\ beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 (beal_jets_prism_xi P m) (beal_jets_frame_f tt si g)) =
            (&(beal_jets_budget_n b) - &1) *
            &(extension_degree (subfield_generated k {},k) I) *
            beal_jets_strip_area g`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_F) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_BIG) THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC BEAL_JETS_FRAME_SATURATION THEN MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`;
    `av:complex->real`; `P:beal_prism`; `b:beal_budget`; `beal_jets_threshold p m`] THEN
  BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_THRESHOLD_POS] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_jets_coeff_star] THEN
    ASM_SMT_TAC[BEAL_JETS_CURVED_PULL; beal_jets_coeff_act; BEAL_JB_CURVED_MUL_HOM;
      BEAL_JETS_COEFF_REP; BEAL_JETS_FRAME_INTERP_F; BEAL_JETS_PRISM_XI];
    ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_LE; BEAL_JETS_FRAME_STABLE_F; BEAL_JETS_PRISM_XI];
    ASM_SMT_TAC[BEAL_JETS_FRAME_F_SUP; BEAL_JETS_COEFF_STAR_SUP; BEAL_JETS_PRISM_XI];
    X_GEN_TAC `f:real->real` THEN DISCH_TAC THEN
    REWRITE_TAC[BEAL_JETS_COEFF_CAP_STAR] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`si:beal_sector`; `f:real->real`] o
      MATCH_MP BEAL_JETS_FRAME_CAP_F) THEN
    MP_TAC(ISPECL [`si:beal_sector`; `m:num`;
      `f:real->real`] (beal_jets_frame_law BEAL_JETS_FRAME_LOSS_XI_GE)) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:real->real`; `D:beal_band`; `t:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= t` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jets_strip_flat]; ALL_TAC] THEN
  MP_TAC(ISPECL [`si:beal_sector`; `m:num`; `f:real->real`; `D:beal_band`; `t:real`; `1`;
    `beal_jets_budget_n b - 1`] (beal_jets_frame_law BEAL_JETS_FRAME_LIT_XI_POW)) THEN
  ASM_SIMP_TAC[RING_POW_1; BEAL_JETS_PRISM_XI] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group
             (beal_stap_mod_ring (k:K ring) (p EXP beal_jets_budget_n b))`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    `beal_jets_coeff_star (L:beal_series) si
       (beal_jets_frame_x (tt:beal_frame))
       (beal_jets_frame_c tt) (beal_jets_prism_xi (P:beal_prism) m)
       (beal_jets_frame_f tt si f)`;
    `beal_jets_frame_literal (tt:beal_frame)`] BEAL_PC_B_PROBE_CAP_PULL_LE) THEN
  ANTS_TAC THENL
   [BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_FRAME_LIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(p EXP (beal_jets_budget_n b - 1) = 0) /\
    (p EXP (beal_jets_budget_n b - 1)) divides (p EXP beal_jets_budget_n b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0; DIVIDES_EXP_LE_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_groups
     (\i:I. ring_additive_group
              (beal_stap_mod_ring (k:K ring)
                 (p EXP (beal_jets_budget_n b - 1))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pc_groups; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
     BEAL_STAP_MOD_RING_FINITE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_CAP_PULL; BEAL_PC_B_PROBE_TAP; BEAL_JETS_DOWN;
    BEAL_JETS_SURJ_DOWN] THEN
  ASM_SMT_TAC[BEAL_JETS_CAP_TAP_PRIME; BEAL_JETS_STRIP_FLAT_AREA; BEAL_JETS_PERIOD_LEN]);;

let BEAL_JETS_FRAME_LOSS_XI = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\ beal_jets_strip b g
        ==> beal_jets_coeff_loss L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_xi P m) (beal_jets_frame_f tt si g) =
            &(extension_degree (subfield_generated k {},k) I) *
            beal_jets_strip_area g`,
  ASM_SMT_TAC[beal_jets_coeff_loss; BEAL_JETS_FRAME_CAP_STAR_XI; BEAL_JETS_FRAME_CAP_F]);;

let BEAL_JETS_FRAME_FULL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\ beal_jets_strip b g
        ==> beal_jets_coeff_full L si (beal_jets_prism_ring P)
              (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_xi P m) (beal_jets_budget_n b)
              (beal_jets_frame_f tt si g)`,
  ASM_SMT_TAC[beal_jets_coeff_full; BEAL_JETS_FRAME_STABLE_F; BEAL_JETS_FRAME_NILP;
    BEAL_JETS_FRAME_LOSS_XI; BEAL_JETS_FRAME_CAP_F]);;

(* ------------------------------------------------------------------------- *)
(* Each branch contributes.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_FRAME_GHOST_LE_KER = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_probe_le (beal_jets_frame_ghost tt s si g)
              (beal_jets_coeff_ker L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 (beal_jets_prism_eta P s) (beal_jets_frame_f tt si g))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_COEFF_LE_KER;
    BEAL_JETS_FRAME_GHOST; BEAL_JETS_FRAME_GHOST_LE; beal_jets_coeff_star;
    BEAL_JETS_FRAME_GHOST_KILLED]);;

let BEAL_JETS_FRAME_LOSS_ETA_GE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_jets_strip_area g <=
            beal_jets_coeff_loss L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_eta P s) (beal_jets_frame_f tt si g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ASM_SMT_TAC[BEAL_JETS_PRISM_ETA; BEAL_JETS_FRAME_F; BEAL_JETS_FRAME_CAP_GHOST;
    BEAL_JETS_COEFF_CAP_KER; BEAL_PC_B_PROBE_CAP_MONO; BEAL_JETS_FRAME_GHOST;
    BEAL_JETS_COEFF_KER; BEAL_JETS_FRAME_GHOST_LE_KER]);;

let BEAL_JETS_FRAME_LOSS_ETA = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_jets_coeff_loss L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_eta P s) (beal_jets_frame_f tt si g) =
            beal_jets_strip_area g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?(m:num) (sg:K->complex). s = (m,sg)`
   (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `sg:K->complex` SUBST_ALL_TAC))
  THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BEAL_JETS_SLOT; FST]) THEN
  BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_BIG) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `beal_jets_prism_ring (P:beal_prism)`;
    `beal_jets_frame_x (tt:beal_frame)`; `beal_jets_frame_c (tt:beal_frame)`;
    `beal_jets_prism_xi (P:beal_prism) m`; `beal_jets_budget_n b`;
    `beal_jets_frame_f (tt:beal_frame) si g`; `1`;
    `complex_embeddings (k:K ring)`;
    `\h:K->complex. beal_jets_prism_eta (P:beal_prism) (m,h)`]
   BEAL_JETS_COEFF_FULL_LOSS_PROD_EQ_OF_DVD) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP BEAL_JETS_PRISM_XI_EQ_PROD th)]) THEN
  ASM_SIMP_TAC[RING_POW_1; RING_DIVIDES_REFL; BEAL_JETS_FRAME_F; BEAL_JETS_PRISM_XI;
    BEAL_JETS_PRISM_ETA; BEAL_JETS_SLOT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    ASM_SIMP_TAC[BEAL_JETS_FRAME_FULL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_LOSS_XI] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a <= x /\ ~(a < x) ==> x = a`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_LOSS_ETA_GE; BEAL_JETS_SLOT];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\h:K->complex. beal_jets_strip_area g`;
    `\h:K->complex.
       beal_jets_coeff_loss (L:beal_series) si (beal_jets_frame_x (tt:beal_frame))
         (beal_jets_frame_c tt) (beal_jets_prism_eta (P:beal_prism) (m,h))
         (beal_jets_frame_f tt si g)`;
    `complex_embeddings (k:K ring)`] SUM_LT) THEN
  ASM_SIMP_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FRAME_LOSS_ETA_GE; BEAL_JETS_SLOT];
    EXISTS_TAC `sg:K->complex` THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[SUM_CONST; COMPLEX_EMBEDDINGS_HAS_SIZE; HAS_SIZE]]);;

let BEAL_JETS_FRAME_GHOST_EQ_KER = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_jets_frame_ghost tt s si g =
            beal_jets_coeff_ker L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_eta P s) (beal_jets_frame_f tt si g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ASM_SMT_TAC[BEAL_JETS_PRISM_ETA; BEAL_JETS_FRAME_F; BEAL_PC_B_PROBE_EQ_OF_CAP_LE;
    BEAL_JETS_FRAME_GHOST; BEAL_JETS_COEFF_KER; BEAL_JETS_FRAME_GHOST_LE_KER;
    BEAL_JETS_COEFF_CAP_KER; BEAL_JETS_FRAME_LOSS_ETA; BEAL_JETS_FRAME_CAP_GHOST]);;

type_invention_error := false;;
