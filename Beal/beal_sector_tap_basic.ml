(* ========================================================================= *)
(* The calculus of the supply predicate beal_pc_world_has_tap_mod of sector  *)
(* taps (constants, sums, additive images, divisors of the modulus, depth,   *)
(* division by a nonzero scalar for exact taps) and the semantics of the     *)
(* reading beal_pc_read_tap_mod for a nonzero modulus.                       *)
(*                                                                           *)
(* Theorems: BEAL_PC_WORLD_HAS_TAP_MOD_CONST, _ZERO, _CONGR, _MONO, _DVD,    *)
(* _SEND_EXACT, _ADD, _MAP, _NEG, _SUB, _ADD_EQ, _SUB_EQ, _MUL_LEFT, _SUM,   *)
(* _OF_MUL, _SEND_MOD, _IFF_MOD, _OF_AT, _OF_NONPOS;                         *)
(* BEAL_PC_WORLD_HAS_MASK_OF_KER_LE, BEAL_PC_WORLD_AT_OF_MASK,               *)
(* BEAL_PC_WORLD_HAS_CHANGE_FOCUS,                                           *)
(* BEAL_PC_WORLD_SEES_READ_MASK_MOD, BEAL_PC_WORLD_SEES_TAP_MOD_NE_ZERO,     *)
(* BEAL_PC_WORLD_SEES_TAP_MOD_OF.                                            *)
(* (_ADD_EQ, _SUB_EQ: a value that is at every index and sample the sum,     *)
(* the difference, of two supplied values is supplied; the forms of _ADD     *)
(* and _SUB that MATCH_MP_TAC applies to any goal.)                          *)
(*                                                                           *)
(* Encoding (Beal/beal_sector_tap_definitions.ml has the details).           *)
(* - The statements have k:K ring with field k or number_field k; a nonzero  *)
(*   modulus is ~(m = 0). A value is x:I->beal_pc_samples->K with            *)
(*   !i w. x i w IN ring_carrier (ring_of_integers k); the ring operations   *)
(*   on such values are those of k, pointwise (ring_add k (x i w) (y i w),   *)
(*   ring_sum k s (\j. x j i w)); 0 is \i w. ring_0 k.                       *)
(* - beal_pc_world_has_tap_mod is NORMALIZED: it implies beal_pc_world L W   *)
(*   and the typing of its value. So a statement with it as a hypothesis has *)
(*   neither; a statement that concludes it of a value that is not built     *)
(*   from supplied ones has both (of BEAL_PC_WORLD_HAS_TAP_MOD_...: _CONST,  *)
(*   _ZERO, _SUM over a possibly empty set, _OF_AT, _OF_NONPOS: the world;   *)
(*   _CONGR, _OF_MUL, _IFF_MOD, _OF_AT, _OF_NONPOS: the typing of the        *)
(*   value). An equivalence has the typing exactly where one side does not   *)
(*   give it (_IFF_MOD, BEAL_PC_WORLD_SEES_TAP_MOD_NE_ZERO: the typing of z  *)
(*   in the carrier of A).                                                   *)
(* - A family G of finite abelian groups is G:I->(idx)group with             *)
(*   beal_pc_groups G; an additive map from the integers of k to G i is ph i *)
(*   with group_homomorphism (ring_additive_group (ring_of_integers k),G i)  *)
(*   (ph i) (the variables are ph, ps: phi is a HOL constant).               *)
(* - The value of the masked probe is beal_stap_mod_map k m (x i w), in the  *)
(*   family \i. ring_additive_group (beal_stap_mod_ring k m)                 *)
(*   (Beal/beal_sector_tap_support_mod_o.ml).                                *)
(* - Sectors are si, sj; a cut c has beal_cut_i c, beal_cut_j c. A point r   *)
(*   of sj is r IN beal_cone_sector_set sj. A mask is beal_pc_probe_mask L   *)
(*   si G sj a b, a probe on si; the focus of a probe P on sj is             *)
(*   beal_pc_probe_focus L sj G P si a.                                      *)
(* - The environment is one environment A:beal_env; the reading              *)
(*   beal_pc_read_tap_mod is on the constant family \i. A; its carrier is    *)
(*   finite and nonempty: FINITE (beal_cone_env_carrier A) and               *)
(*   ~(beal_cone_env_carrier A = {}); the map is f:idx->K with f y an        *)
(*   integer for y in the carrier; f typed on beal_cut_i c is                *)
(*   beal_cone_env_typed A (beal_cut_i c) f.                                 *)
(* - BEAL_PC_WORLD_HAS_TAP_MOD_SUM: the sum of world values is the pointwise *)
(*   sum (there is no constant for the sum of values in an infinite ring).   *)
(*   The index set s is a finite set of any type B; because s may be         *)
(*   empty the world is a hypothesis.                                        *)
(* - BEAL_PC_WORLD_HAS_MASK_OF_KER_LE: the X i are arbitrary groups (not     *)
(*   finite, not commutative): X:I->(B)group for any type B, x with values   *)
(*   in the carriers; the kernel condition is relative to the carriers.      *)
(* - BEAL_PC_WORLD_HAS_TAP_MOD_MAP: the second field is k':M ring (type      *)
(*   variable M).                                                            *)
(* - BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT, _OF_NONPOS need field k only.          *)
(* - The typing hypotheses are written out (the world, the values, a in the  *)
(*   ring of integers).                                                      *)
(* BEAL_PC_WORLD_SEES_READ_MASK_MOD is the reading of a masked residue probe *)
(* with nonzero moduli n i (BEAL_PC_WORLD_SEES_READ at the probe and the map *)
(* of beal_pc_read_tap_mod); it unfolds both cases of beal_pc_read_tap_mod   *)
(* and is used by the proofs of BEAL_PC_WORLD_SEES_TAP_MOD_NE_ZERO and       *)
(* BEAL_PC_WORLD_SEES_TAP_MOD_OF.                                            *)
(* Inputs: Beal/beal_sector_tap_definitions.ml (it loads the support file of *)
(* the residue ring on codes, Beal/beal_cut.ml, Beal/beal_residue.ml and the *)
(* public constants and laws of the probe calculus:                          *)
(* Beal/beal_probe_calculus_reading_laws.ml).                                *)
(* Lemmas (prefix BEAL_STAP_BASIC_): BEAL_STAP_BASIC_HOM_IN, _HOM_ADD,       *)
(* _HOM_NSMUL (an additive map on the integers of k: typing, sums,           *)
(* multiples), _IN (closure of the integers under the operations of k),      *)
(* _KER_LIFT (the lift of q along p to the image of p), _DIVIDES_NUM (a      *)
(* nonzero integer divides a positive rational integer), _MUL_LCANCEL,       *)
(* _MUL_LEFT_HOM, _MASK_LE_OF_AT, _FOCUS_LE_CHANGE (order facts of masks),   *)
(* _HAS_TAP_HOM, _ASSIGNS_POST (a function that is typed on an environment,  *)
(* at the values that a world assigns: it is typed in the world and supplied *)
(* at the origin; used with the membership in the integers for the three     *)
(* typing conjuncts of beal_pc_world_has_tap_mod), _MASK_WORLD (a world that *)
(* holds a mask is a world of the series: BEAL_PC_PROBE_NORMAL at a mask).   *)
(* Proof of BEAL_PC_WORLD_HAS_TAP_MOD_OF_MUL: it takes a positive integer M  *)
(* that a divides (BEAL_STAP_BASIC_DIVIDES_NUM, from                         *)
(* RING_OF_INTEGERS_IDEAL_INTEGER) and the residue ring modulo M * card G,   *)
(* where the kernel of z |-> beal_stap_mod_map k (M * card G) (a * z) lies   *)
(* in (card G) times the integers of k.                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 47 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_definitions.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Constants, congruence, depth, modulus.                                    *)
(* ------------------------------------------------------------------------- *)

(* Lemmas: additive maps on the integers of k.                               *)
let BEAL_STAP_BASIC_HOM_IN = prove
 (`!(k:K ring) (G:B group) ph z.
        group_homomorphism (ring_additive_group (ring_of_integers k),G) ph /\
        z IN ring_carrier (ring_of_integers k)
        ==> ph z IN group_carrier G`,
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP]);;

let BEAL_STAP_BASIC_HOM_ADD = prove
 (`!(k:K ring) (G:B group) ph y z.
        group_homomorphism (ring_additive_group (ring_of_integers k),G) ph /\
        y IN ring_carrier (ring_of_integers k) /\
        z IN ring_carrier (ring_of_integers k)
        ==> ph (ring_add k y z) = group_mul G (ph y) (ph z)`,
  ASM_SMT_TAC[group_homomorphism; RING_ADDITIVE_GROUP;
    RING_OF_INTEGERS]);;

let BEAL_STAP_BASIC_HOM_NSMUL = prove
 (`!(k:K ring) (G:B group) ph n z.
        group_homomorphism (ring_additive_group (ring_of_integers k),G) ph /\
        z IN ring_carrier (ring_of_integers k)
        ==> ph (ring_mul k (ring_of_num k n) z) = group_pow G (ph z) n`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; RING_ADDITIVE_GROUP;
    GROUP_POW_RING_ADDITIVE_GROUP; RING_OF_INTEGERS]);;

let BEAL_STAP_BASIC_IN = prove
 (`!(k:K ring) y z n.
        y IN ring_carrier (ring_of_integers k) /\
        z IN ring_carrier (ring_of_integers k)
        ==> ring_add k y z IN ring_carrier (ring_of_integers k) /\
            ring_mul k y z IN ring_carrier (ring_of_integers k) /\
            ring_neg k y IN ring_carrier (ring_of_integers k) /\
            ring_sub k y z IN ring_carrier (ring_of_integers k) /\
            ring_0 k IN ring_carrier (ring_of_integers k) /\
            ring_of_num k n IN ring_carrier (ring_of_integers k) /\
            y IN ring_carrier k`,
  ASM_SMT_TAC[RING_ADD; RING_MUL; RING_SUB; RING_NEG; RING_0; RING_OF_NUM;
    RING_OF_INTEGERS_SUBSET; RING_OF_INTEGERS]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_CONST = prove
 (`!(L:beal_series) (k:K ring) W c d m (x:I->K).
        beal_pc_series L /\ field k /\ beal_pc_world L W /\
        (!i. x i IN ring_carrier (ring_of_integers k))
        ==> beal_pc_world_has_tap_mod L k W c d m (\i w. x i)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_pc_world_has_tap_mod; BEAL_PC_WORLD_TYPED_CONST] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_AT_CONST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONST THEN ASM_SMT_TAC[BEAL_PC_PROBE_MASK;
    BEAL_STAP_BASIC_HOM_IN]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_ZERO = prove
 (`!(L:beal_series) (k:K ring) W c d m.
        beal_pc_series L /\ field k /\ beal_pc_world L W
        ==> beal_pc_world_has_tap_mod L k W c d m (\i w. ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_CONST THEN ASM_SMT_TAC[RING_0;
    RING_OF_INTEGERS]);;

(* Congruence (the typing of y is a hypothesis) *)
let BEAL_PC_WORLD_HAS_TAP_MOD_CONGR = prove
 (`!(L:beal_series) (k:K ring) W c d m x y.
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d m x /\
        (!i w. y i w IN ring_carrier (ring_of_integers k)) /\
        eventually (\i. x i = y i) (FST L)
        ==> beal_pc_world_has_tap_mod L k W c d m y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_world_has_tap_mod] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_CONGR];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_CONGR];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_CONGR; BEAL_PC_PROBE_MASK; beal_pc_val;
    BEAL_STAP_BASIC_HOM_IN; EVENTUALLY_MONO]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_MONO = prove
 (`!(L:beal_series) (k:K ring) W c (d:real) (e:real) m x.
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d m x /\ e <= d
        ==> beal_pc_world_has_tap_mod L k W c e m x`,
  ASM_SMT_TAC[beal_pc_world_has_tap_mod; BEAL_PC_WORLD_HAS_MONO;
    BEAL_PC_PROBE_MASK_MONO; BEAL_CUT_LE; BEAL_CONE_TEMP_UP]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_DVD = prove
 (`!(L:beal_series) (k:K ring) W c d (m:num) (n:num) x.
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d m x /\ n divides m
        ==> beal_pc_world_has_tap_mod L k W c d n x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_world_has_tap_mod] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `(n:num) divides m` THEN REWRITE_TAC[divides] THEN
  ASM_SMT_TAC[BEAL_STAP_BASIC_HOM_NSMUL; BEAL_STAP_BASIC_HOM_IN; GROUP_POW_MUL;
    GROUP_POW_ID]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT = prove
 (`!(L:beal_series) (k:K ring) W c d x (G:I->(idx)group) ph.
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d 0 x /\
        beal_pc_groups G /\
        (!i. group_homomorphism
               (ring_additive_group (ring_of_integers k),G i) (ph i))
        ==> beal_pc_world_has W
              (beal_pc_probe_mask L (beal_cut_i c) G (beal_cut_j c)
                                  (vec 0) (beal_cone_up d))
              (\i w. ph i (x i w))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SEND THEN ASM_SMT_TAC[RING_OF_NUM_0;
    RING_MUL_LZERO; RING_OF_INTEGERS; group_homomorphism; RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Additive structure.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_WORLD_HAS_TAP_MOD_ADD = prove
 (`!(L:beal_series) (k:K ring) W c d m x y.
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d m x /\
        beal_pc_world_has_tap_mod L k W c d m y
        ==> beal_pc_world_has_tap_mod L k W c d m
              (\i w. ring_add k (x i w) (y i w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_world_has_tap_mod] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_STAP_BASIC_IN];
    ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP2];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP2];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\(i:I) (w:beal_pc_samples).
        (ph:I->K->idx) i (ring_add k (x i w) (y i w))) =
    beal_pc_val_add G (\i w. ph i (x i w)) (\i w. ph i (y i w))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_pc_val_add; BEAL_STAP_BASIC_HOM_ADD];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_ADD; BEAL_PC_PROBE_MASK]);;

(* Additive images (f i additive from the integers of k to those of k') *)
let BEAL_PC_WORLD_HAS_TAP_MOD_MAP = prove
 (`!(L:beal_series) (k:K ring) (k':M ring) W c d m x (f:I->K->M).
        beal_pc_series L /\ field k /\ field k' /\
        beal_pc_world_has_tap_mod L k W c d m x /\
        (!i. group_homomorphism
               (ring_additive_group (ring_of_integers k),
                ring_additive_group (ring_of_integers k')) (f i))
        ==> beal_pc_world_has_tap_mod L k' W c d m (\i w. f i (x i w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_world_has_tap_mod] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_STAP_BASIC_HOM_IN; RING_ADDITIVE_GROUP];
    ASM_SMT_TAC[BEAL_PC_WORLD_TYPED_MAP];
    ASM_SMT_TAC[BEAL_PC_WORLD_AT_MAP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`G:I->(idx)group`; `\(i:I) (z:K). (ph:I->M->idx) i ((f:I->K->M) i z)`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; o_DEF];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `ring_additive_group (ring_of_integers (k':M ring))`;
      `(f:I->K->M) i`; `m:num`; `z:K`] BEAL_STAP_BASIC_HOM_NSMUL) THEN
    ASM_SMT_TAC[BEAL_STAP_BASIC_HOM_IN; RING_ADDITIVE_GROUP;
      GROUP_POW_RING_ADDITIVE_GROUP; RING_OF_INTEGERS]]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_NEG = prove
 (`!(L:beal_series) (k:K ring) W c d m x.
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d m x
        ==> beal_pc_world_has_tap_mod L k W c d m
              (\i w. ring_neg k (x i w))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_MAP THEN
  ASM_SMT_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION; ABELIAN_RING_ADDITIVE_GROUP;
    RING_ADDITIVE_GROUP; RING_OF_INTEGERS]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_SUB = prove
 (`!(L:beal_series) (k:K ring) W c d m x y.
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d m x /\
        beal_pc_world_has_tap_mod L k W c d m y
        ==> beal_pc_world_has_tap_mod L k W c d m
              (\i w. ring_sub k (x i w) (y i w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_ADD; BEAL_PC_WORLD_HAS_TAP_MOD_NEG]);;

(* A value that is pointwise the sum (the difference) of two supplied ones   *)
let BEAL_PC_WORLD_HAS_TAP_MOD_ADD_EQ = prove
 (`!(L:beal_series) (k:K ring) W c d m x y z.
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d m x /\
        beal_pc_world_has_tap_mod L k W c d m y /\
        (!i w. ring_add k (x i w) (y i w) = z i w)
        ==> beal_pc_world_has_tap_mod L k W c d m z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `z = \(i:I) (w:beal_pc_samples). ring_add (k:K ring) (x i w) (y i w)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM];
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_ADD]]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_SUB_EQ = prove
 (`!(L:beal_series) (k:K ring) W c d m x y z.
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d m x /\
        beal_pc_world_has_tap_mod L k W c d m y /\
        (!i w. ring_sub k (x i w) (y i w) = z i w)
        ==> beal_pc_world_has_tap_mod L k W c d m z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `z = \(i:I) (w:beal_pc_samples). ring_sub (k:K ring) (x i w) (y i w)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM];
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_SUB]]);;

(* Lemma: the multiplication by an integer of k is additive on the integers  *)
let BEAL_STAP_BASIC_MUL_LEFT_HOM = prove
 (`!(k:K ring) a.
        a IN ring_carrier (ring_of_integers k)
        ==> group_homomorphism
              (ring_additive_group (ring_of_integers k),
               ring_additive_group (ring_of_integers k))
              (\z. ring_mul k a z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:K ring)` RING_MUL) THEN
  MP_TAC(ISPEC `ring_of_integers (k:K ring)` RING_ADD_LDISTRIB) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
    RING_OF_INTEGERS]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_MUL_LEFT = prove
 (`!(L:beal_series) (k:K ring) W c d m x a.
        beal_pc_series L /\ field k /\
        beal_pc_world_has_tap_mod L k W c d m x /\
        a IN ring_carrier (ring_of_integers k)
        ==> beal_pc_world_has_tap_mod L k W c d m
              (\i w. ring_mul k a (x i w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `k:K ring`; `W:beal_pc_world`; `c:beal_cut`;
    `d:real`; `m:num`; `x:I->beal_pc_samples->K`;
    `\(i:I) (z:K). ring_mul (k:K ring) a z`] BEAL_PC_WORLD_HAS_TAP_MOD_MAP) THEN
  ASM_SIMP_TAC[BEAL_STAP_BASIC_MUL_LEFT_HOM]);;

(* Finite sums (s a finite set; for s = {} the sum is zero and the world is  *)
(* needed)                                                                   *)
let BEAL_PC_WORLD_HAS_TAP_MOD_SUM = prove
 (`!(L:beal_series) (k:K ring) W c d m (s:B->bool) x.
        beal_pc_series L /\ field k /\ beal_pc_world L W /\ FINITE s /\
        (!j. j IN s ==> beal_pc_world_has_tap_mod L k W c d m (x j))
        ==> beal_pc_world_has_tap_mod L k W c d m
              (\i w. ring_sum k s (\j. x j i w))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i w. (x:B->I->beal_pc_samples->K) a i w IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_VAL; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Masked homomorphism readings are ordered by kernels.                      *)
(* ------------------------------------------------------------------------- *)

(* The lift of q along p to the image of p, when the kernel of p lies in the *)
(* kernel of q                                                               *)
let BEAL_STAP_BASIC_KER_LIFT = prove
 (`!(X:B group) (G:C group) (H:D group) p q.
        group_homomorphism (X,G) p /\ group_homomorphism (X,H) q /\
        (!z. z IN group_carrier X /\ p z = group_id G ==> q z = group_id H)
        ==> group_carrier (subgroup_generated G (IMAGE p (group_carrier X))) =
            IMAGE p (group_carrier X) /\
            (!z. z IN group_carrier X
                 ==> q (@z'. z' IN group_carrier X /\ p z' = p z) = q z) /\
            group_homomorphism
              (subgroup_generated G (IMAGE p (group_carrier X)),H)
              (\y. q (@z. z IN group_carrier X /\ p z = y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_OF_HOMOMORPHIC_IMAGE;
      CARRIER_SUBGROUP_OF];
    DISCH_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `\z':B. z' IN group_carrier X /\ (p:B->C) z' = p z`
      SELECT_AX) THEN
    DISCH_THEN(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `z' = @z':B. z' IN group_carrier X /\ (p:B->C) z' = p z` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`H:D group`; `(q:B->D) z'`; `(q:B->D) z`]
      GROUP_DIV_EQ_ID) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
        FORALL_IN_IMAGE]) THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_DIV; GROUP_DIV; GROUP_DIV_REFL;
      group_homomorphism];
    STRIP_TAC THEN ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBGROUP_GENERATED; SUBSET;
      FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET;
        FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[] THEN
    X_GEN_TAC `z1:B` THEN DISCH_TAC THEN X_GEN_TAC `z2:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul G ((p:B->C) z1) (p z2) = p (group_mul X z1 z2)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL]]);;

(* The X i are any groups; p, q are homomorphisms                            *)
let BEAL_PC_WORLD_HAS_MASK_OF_KER_LE = prove
 (`!(L:beal_series) W si sj (X:I->(B)group) G H a b x p q.
        beal_pc_series L /\ beal_pc_groups G /\ beal_pc_groups H /\
        beal_cone_sector_le sj si /\
        (!i w. x i w IN group_carrier (X i)) /\
        (!i. group_homomorphism (X i,G i) (p i)) /\
        (!i. group_homomorphism (X i,H i) (q i)) /\
        (!i z. z IN group_carrier (X i) /\ p i z = group_id (G i)
               ==> q i z = group_id (H i)) /\
        beal_pc_world_has W (beal_pc_probe_mask L si G sj a b)
                          (\i w. p i (x i w))
        ==> beal_pc_world_has W (beal_pc_probe_mask L si H sj a b)
                              (\i w. q i (x i w))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `R = \i:I. subgroup_generated ((G:I->(idx)group) i)
                 (IMAGE ((p:I->B->idx) i) (group_carrier ((X:I->(B)group) i)))` THEN
  ABBREV_TAC
   `f = \(i:I) (y:idx).
          (q:I->B->idx) i (@z. z IN group_carrier ((X:I->(B)group) i) /\
                               (p:I->B->idx) i z = y)` THEN
  SUBGOAL_THEN
   `!i:I. group_carrier ((R:I->(idx)group) i) =
          IMAGE ((p:I->B->idx) i) (group_carrier ((X:I->(B)group) i)) /\
          (!z. z IN group_carrier (X i)
               ==> (f:I->idx->idx) i (p i z) = (q:I->B->idx) i z) /\
          group_homomorphism (R i,(H:I->(idx)group) i) (f i)`
  MP_TAC THENL
   [X_GEN_TAC `i:I` THEN MAP_EVERY EXPAND_TAC ["R"; "f"] THEN
    MP_TAC(ISPECL
     [`(X:I->(B)group) i`; `(G:I->(idx)group) i`; `(H:I->(idx)group) i`;
      `(p:I->B->idx) i`; `(q:I->B->idx) i`] BEAL_STAP_BASIC_KER_LIFT) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `beal_pc_groups (R:I->(idx)group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_groups; FINITE_SUBGROUP_GENERATED;
     ABELIAN_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_has W (beal_pc_probe_mask (L:beal_series) si R sj a b)
      (\(i:I) (w:beal_pc_samples). (p:I->B->idx) i (x i w))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`; `sj:beal_sector`;
      `R:I->(idx)group`; `G:I->(idx)group`; `a:real^2`; `b:real^2`;
      `\(i:I) (y:idx). y`;
      `\(i:I) (w:beal_pc_samples). (p:I->B->idx) i (x i w)`]
     BEAL_PC_WORLD_HAS_MASK_OF_INJECTIVE) THEN
    ASM_SMT_TAC[beal_pc_val; ALWAYS_EVENTUALLY; FUN_IN_IMAGE;
      GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`; `sj:beal_sector`;
    `R:I->(idx)group`; `H:I->(idx)group`; `a:real^2`; `b:real^2`;
    `f:I->idx->idx`;
    `\(i:I) (w:beal_pc_samples). (p:I->B->idx) i (x i w)`]
   BEAL_PC_WORLD_HAS_MASK_MAP) THEN
  ASM_SIMP_TAC[]);;

(* A nonzero integer of a number field divides a positive rational integer *)
let BEAL_STAP_BASIC_DIVIDES_NUM = prove
 (`!(k:K ring) a.
        number_field k /\ a IN ring_carrier (ring_of_integers k) /\
        ~(a = ring_0 k)
        ==> ?M a'. ~(M = 0) /\ a' IN ring_carrier (ring_of_integers k) /\
                   ring_of_num k M = ring_mul k a a'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ideal_generated (ring_of_integers (k:K ring)) {a:K}`]
   RING_OF_INTEGERS_IDEAL_INTEGER) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_IDEAL_IDEAL_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:K ring`; `a:K`; `b:K`; `0`] BEAL_STAP_BASIC_IN) THEN
  MP_TAC(ISPECL [`k:K ring`; `b:K`; `b:K`; `0`] BEAL_STAP_BASIC_IN) THEN
  ASM_SMT_TAC[INT_IMAGE; RING_OF_INT_CASES;
    RING_MUL_RNEG; RING_NEG_NEG; RING_OF_NUM]);;

let BEAL_STAP_BASIC_MUL_LCANCEL = prove
 (`!(k:K ring) a y z.
        field k /\ a IN ring_carrier (ring_of_integers k) /\
        ~(a = ring_0 k) /\
        y IN ring_carrier (ring_of_integers k) /\
        z IN ring_carrier (ring_of_integers k) /\
        ring_mul k a y = ring_mul k a z
        ==> y = z`,
  ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL; INTEGRAL_DOMAIN_RING_OF_INTEGERS;
    RING_OF_INTEGERS]);;

(* Exact sector taps allow division by any nonzero scalar (the typing of x   *)
(* is a hypothesis)                                                          *)
let BEAL_PC_WORLD_HAS_TAP_MOD_OF_MUL = prove
 (`!(L:beal_series) (k:K ring) W c d x a.
        beal_pc_series L /\ number_field k /\
        a IN ring_carrier (ring_of_integers k) /\ ~(a = ring_0 k) /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_has_tap_mod L k W c d 0 (\i w. ring_mul k a (x i w))
        ==> beal_pc_world_has_tap_mod L k W c d 0 x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [beal_pc_world_has_tap_mod]) THEN
  ASM_REWRITE_TAC[beal_pc_world_has_tap_mod] THEN
  SUBGOAL_THEN
   `!(i:I) w v. ring_mul k a ((x:I->beal_pc_samples->K) i w) =
                ring_mul k a (x i v) ==> x i w = x i v`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_STAP_BASIC_MUL_LCANCEL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_TYPED_OF_FACTORS; ALWAYS_EVENTUALLY];
    ASM_SMT_TAC[BEAL_PC_WORLD_AT_OF_FACTORS; ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_STAP_BASIC_DIVIDES_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `a':K`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `n = \i:I. M * CARD (group_carrier ((G:I->(idx)group) i))` THEN
  SUBGOAL_THEN `!i:I. ~((n:I->num) i = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_EQ_0; beal_pc_groups; CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MASK_OF_KER_LE THEN
  MAP_EVERY EXISTS_TAC [`\i:I. ring_additive_group (ring_of_integers (k:K ring))`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) (n i))`;
    `\(i:I) (z:K). beal_stap_mod_map (k:K ring) (n i) (ring_mul k a z)`] THEN
  ASM_REWRITE_TAC[BEAL_CUT_LE; RING_ADDITIVE_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_STAP_MOD_RING_GROUPS THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:I` THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; BEAL_STAP_BASIC_MUL_LEFT_HOM;
      BEAL_STAP_MOD_MAP_ADDITIVE; o_DEF];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `a:K`; `z:K`; `0`] BEAL_STAP_BASIC_IN) THEN
    ASM_CASES_TAC `(z:K) IN ring_carrier (ring_of_integers k)` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_STAP_MOD_MAP_EQ_ZERO] THEN
    REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:K` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2) THEN
    SUBGOAL_THEN
     `z = ring_mul k
           (ring_of_num k (CARD (group_carrier ((G:I->(idx)group) i))))
           (ring_mul (k:K ring) a' t)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC BEAL_STAP_BASIC_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `a:K`] THEN
      ASM_SIMP_TAC[BEAL_STAP_BASIC_IN] THEN
      EXPAND_TAC "n" THEN ASM_REWRITE_TAC[RING_OF_NUM_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b n t:A.
          a IN ring_carrier r /\ b IN ring_carrier r /\
          n IN ring_carrier r /\ t IN ring_carrier r
          ==> ring_mul r (ring_mul r (ring_mul r a b) n) t =
              ring_mul r a (ring_mul r n (ring_mul r b t))`) THEN
      ASM_SIMP_TAC[BEAL_STAP_BASIC_IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `a':K`; `t:K`; `0`] BEAL_STAP_BASIC_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `(G:I->(idx)group) i`; `(ph:I->K->idx) i`;
      `CARD (group_carrier ((G:I->(idx)group) i))`;
      `ring_mul (k:K ring) a' t`] BEAL_STAP_BASIC_HOM_NSMUL) THEN
    ASM_SMT_TAC[GROUP_POW_GROUP_ORDER; beal_pc_groups; BEAL_STAP_BASIC_HOM_IN];
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT THEN
    ASM_SMT_TAC[BEAL_STAP_MOD_RING_GROUPS; BEAL_STAP_MOD_MAP_ADDITIVE]]);;

(* ------------------------------------------------------------------------- *)
(* Residue taps: a nonzero modulus.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_WORLD_HAS_TAP_MOD_SEND_MOD = prove
 (`!(L:beal_series) (k:K ring) W c d m x.
        beal_pc_series L /\ number_field k /\ ~(m = 0) /\
        beal_pc_world_has_tap_mod L k W c d m x
        ==> beal_pc_world_has W
              (beal_pc_probe_mask L (beal_cut_i c)
                 (\i. ring_additive_group (beal_stap_mod_ring k m))
                 (beal_cut_j c) (vec 0) (beal_cone_up d))
              (\i w. beal_stap_mod_map k m (x i w))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SEND THEN MAP_EVERY EXISTS_TAC [`k:K ring`;
    `m:num`] THEN ASM_SIMP_TAC[BEAL_STAP_MOD_MAP_ADDITIVE; RING_ADDITIVE_GROUP;
      BEAL_STAP_MOD_MAP_SMUL_SELF; BEAL_STAP_MOD_RING_GROUPS]);;

(* Lemma: a world that holds a mask is a world of the series *)
let BEAL_STAP_BASIC_MASK_WORLD = prove
 (`!(L:beal_series) W si sj (X:I->(idx)group) a b x.
        beal_pc_world_has W (beal_pc_probe_mask L si X sj a b) x /\
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_pc_world L W`,
  ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; BEAL_PC_PROBE_MASK; beal_pc_world_has]);;

(* The equivalence for a nonzero modulus (the typing of x is a hypothesis) *)
let BEAL_PC_WORLD_HAS_TAP_MOD_IFF_MOD = prove
 (`!(L:beal_series) (k:K ring) W c d m x.
        beal_pc_series L /\ number_field k /\ ~(m = 0) /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed L W (beal_cut_i c) x /\
        beal_pc_world_at L W (vec 0) x
        ==> (beal_pc_world_has_tap_mod L k W c d m x <=>
             beal_pc_world_has W
               (beal_pc_probe_mask L (beal_cut_i c)
                  (\i. ring_additive_group (beal_stap_mod_ring k m))
                  (beal_cut_j c) (vec 0) (beal_cone_up d))
               (\i w. beal_stap_mod_map k m (x i w)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SEND_MOD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_groups (\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) m))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_STAP_MOD_RING_GROUPS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_STAP_BASIC_MASK_WORLD)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[beal_pc_world_has_tap_mod] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `beal_cut_i c`; `beal_cut_j c`;
    `\i:I. ring_additive_group (ring_of_integers (k:K ring))`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) m)`;
    `G:I->(idx)group`; `vec 0:real^2`; `beal_cone_up d`;
    `x:I->beal_pc_samples->K`;
    `\i:I. beal_stap_mod_map (k:K ring) m`;
    `ph:I->K->idx`] BEAL_PC_WORLD_HAS_MASK_OF_KER_LE) THEN
  ASM_SMT_TAC[BEAL_CUT_LE; RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_ADDITIVE;
    BEAL_STAP_MOD_MAP_EQ_ZERO; ring_divides; RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Taps that are known at a site.                                            *)
(* ------------------------------------------------------------------------- *)

(* The order facts between masks, taps and focuses *)

(* For BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT: mask sj 0 (up d) <= tap 0 sup tap a  *)
(* when d <= temp r a on sj                                                  *)
let BEAL_STAP_BASIC_MASK_LE_OF_AT = prove
 (`!(L:beal_series) si sj X a d.
        beal_pc_series L /\ beal_pc_groups X /\ beal_cone_sector_le sj si /\
        (!r. r IN beal_cone_sector_set sj ==> d <= beal_cone_temp r a)
        ==> beal_pc_probe_le
              (beal_pc_probe_mask L si X sj (vec 0) (beal_cone_up d))
              (beal_pc_probe_sup (beal_pc_probe_tap L si X (vec 0))
                                 (beal_pc_probe_tap L si X a))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_pc_probe_mask; BEAL_PC_PROBE_FOCUS_LE_IFF;
    BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_LE_SUP_LEFT;
    BEAL_PC_PROBE_RES_SUP; BEAL_PC_PROBE_RES_TAP] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_LE_TRANS; BEAL_PC_PROBE_LE_SUP_RIGHT;
    BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_UP]);;

(* For BEAL_PC_WORLD_HAS_CHANGE_FOCUS: focus P si b <= focus P si a sup      *)
(* tap b                                                                     *)
let BEAL_STAP_BASIC_FOCUS_LE_CHANGE = prove
 (`!(L:beal_series) si sj X P a b.
        beal_pc_series L /\ beal_pc_probe L sj X P /\ beal_cone_sector_le sj si
        ==> beal_pc_probe_le
              (beal_pc_probe_focus L sj X P si b)
              (beal_pc_probe_sup (beal_pc_probe_focus L sj X P si a)
                                 (beal_pc_probe_tap L si X b))`,
  ASM_SMT_TAC[BEAL_PC_PROBE_GROUPS; BEAL_PC_PROBE_FOCUS_LE_IFF; BEAL_PC_PROBE_TAP;
    BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_FOCUS; BEAL_PC_PROBE_LE_SUP_RIGHT;
    BEAL_PC_PROBE_RES_SUP; BEAL_PC_PROBE_RES_FOCUS; BEAL_PC_PROBE_LE_SUP_LEFT]);;

(* The tap of an additive image of a value of integers that is typed and     *)
(* known at a site                                                           *)
let BEAL_STAP_BASIC_HAS_TAP_HOM = prove
 (`!(L:beal_series) (k:K ring) W si (G:I->(idx)group) ph a x.
        beal_pc_series L /\ beal_pc_world L W /\ beal_pc_groups G /\
        (!i. group_homomorphism
               (ring_additive_group (ring_of_integers k),G i) (ph i)) /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed L W si x /\ beal_pc_world_at L W a x
        ==> beal_pc_world_has W (beal_pc_probe_tap L si G a)
                              (\i w. ph i (x i w))`,
  ASM_SMT_TAC[beal_pc_val; BEAL_STAP_BASIC_HOM_IN; BEAL_PC_WORLD_HAS_TAP;
    BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP]);;

(* A function that is typed on an environment, at the values that a world   *)
(* assigns: it is typed in the world and supplied at the origin              *)
let BEAL_STAP_BASIC_ASSIGNS_POST = prove
 (`!(L:beal_series) W A si z (g:idx->C).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_assigns L W (\i. A) z /\ beal_cone_env_typed A si g
        ==> beal_pc_world_typed L W si (\i w. g (z i w)) /\
            beal_pc_world_at L W (vec 0) (\i w. g (z i w))`,
  REPEAT STRIP_TAC THENL
   [BEAL_PC_MAP_TAC[];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP; BEAL_PC_WORLD_ASSIGNS_ZERO]]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT = prove
 (`!(L:beal_series) (k:K ring) W c d m x a.
        beal_pc_series L /\ field k /\ beal_pc_world L W /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed L W (beal_cut_i c) x /\
        beal_pc_world_at L W (vec 0) x /\
        beal_pc_world_at L W a x /\
        (!r. r IN beal_cone_sector_set (beal_cut_j c)
             ==> d <= beal_cone_temp r a)
        ==> beal_pc_world_has_tap_mod L k W c d m x`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_pc_world_has_tap_mod] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_SUP; BEAL_STAP_BASIC_HAS_TAP_HOM;
    BEAL_STAP_BASIC_MASK_LE_OF_AT; BEAL_CUT_LE]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_OF_NONPOS = prove
 (`!(L:beal_series) (k:K ring) W c d m x.
        beal_pc_series L /\ field k /\ beal_pc_world L W /\
        (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
        beal_pc_world_typed L W (beal_cut_i c) x /\
        beal_pc_world_at L W (vec 0) x /\
        d <= &0
        ==> beal_pc_world_has_tap_mod L k W c d m x`,
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT; beal_cone_temp; VEC_COMPONENT]);;

(* x with values in finite abelian groups G i *)
let BEAL_PC_WORLD_AT_OF_MASK = prove
 (`!(L:beal_series) W si sj G a b x.
        beal_pc_series L /\ beal_pc_groups G /\
        beal_cone_sector_le sj si /\
        beal_pc_world_typed L W sj x /\
        beal_pc_world_has W (beal_pc_probe_mask L si G sj a b) x
        ==> beal_pc_world_at L W b x`,
  ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; BEAL_PC_PROBE_MASK; beal_pc_world_has;
    BEAL_PC_WORLD_HAS_RES; BEAL_PC_PROBE_RES_MASK; BEAL_PC_WORLD_HAS_TAP]);;

(* Changing the exterior tap of a focus when the new tap is known (P a probe *)
(* on sj)                                                                    *)
let BEAL_PC_WORLD_HAS_CHANGE_FOCUS = prove
 (`!(L:beal_series) W si sj G P a b x.
        beal_pc_series L /\ beal_pc_probe L sj G P /\
        beal_cone_sector_le sj si /\
        beal_pc_world_has W (beal_pc_probe_focus L sj G P si a) x /\
        beal_pc_world_at L W b x
        ==> beal_pc_world_has W (beal_pc_probe_focus L sj G P si b) x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_SUP; BEAL_PC_WORLD_HAS_TAP;
    BEAL_STAP_BASIC_FOCUS_LE_CHANGE; BEAL_PC_PROBE_NORMAL; beal_pc_world_has;
      BEAL_PC_PROBE_FOCUS; BEAL_PC_PROBE_GROUPS]);;

(* ------------------------------------------------------------------------- *)
(* The semantics of the reading, for a nonzero modulus.                      *)
(* ------------------------------------------------------------------------- *)

(* The reading of a masked residue probe with nonzero moduli n i             *)
(* (BEAL_PC_WORLD_SEES_READ at the probe and the map of                      *)
(* beal_pc_read_tap_mod; with n = \i. m and n = beal_stap_seq (FST L) it     *)
(* unfolds the two cases of beal_pc_read_tap_mod)                            *)
let BEAL_PC_WORLD_SEES_READ_MASK_MOD = prove
 (`!(L:beal_series) (k:K ring) W A c d (n:I->num) f z.
        beal_pc_series L /\ number_field k /\ (!i. ~(n i = 0)) /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        beal_pc_val (\i. beal_cone_env_carrier A) z
        ==> (beal_pc_world_sees W
               (beal_pc_probe_read L (beal_cut_i c)
                  (\i. ring_additive_group (beal_stap_mod_ring k (n i)))
                  (\i. A)
                  (beal_pc_probe_mask L (beal_cut_i c)
                     (\i. ring_additive_group (beal_stap_mod_ring k (n i)))
                     (beal_cut_j c) (vec 0) (beal_cone_up d))
                  (\i y. beal_stap_mod_map k (n i) (f y))) z <=>
             beal_pc_world_assigns L W (\i. A) z /\
             beal_pc_world_has W
               (beal_pc_probe_mask L (beal_cut_i c)
                  (\i. ring_additive_group (beal_stap_mod_ring k (n i)))
                  (beal_cut_j c) (vec 0) (beal_cone_up d))
               (\i w. beal_stap_mod_map k (n i) (f (z i w))))`,
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ; beal_pc_envs; RING_ADDITIVE_GROUP;
    BEAL_PC_PROBE_MASK; BEAL_STAP_MOD_RING_GROUPS; BEAL_STAP_MOD_MAP_IN;
    ALWAYS_EVENTUALLY; BEAL_CONE_ENV_TYPED_POST]);;

(* The semantics for a nonzero modulus (the typing of z is a hypothesis, the *)
(* right side does not give it)                                              *)
let BEAL_PC_WORLD_SEES_TAP_MOD_NE_ZERO = prove
 (`!(L:beal_series) (k:K ring) W A c d m f z.
        beal_pc_series L /\ number_field k /\ ~(m = 0) /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        beal_pc_val (\i. beal_cone_env_carrier A) z
        ==> (beal_pc_world_sees W (beal_pc_read_tap_mod L k A c d m f) z <=>
             beal_pc_world_assigns L W (\i. A) z /\
             beal_pc_world_has_tap_mod L k W c d m (\i w. f (z i w)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_pc_read_tap_mod;
    BEAL_PC_WORLD_SEES_READ_MASK_MOD] THEN
  ASM_CASES_TAC `beal_pc_world_assigns (L:beal_series) W (\i. A) z` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_STAP_BASIC_MASK_WORLD)) THEN
    ASM_SIMP_TAC[BEAL_STAP_MOD_RING_GROUPS] THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
        BEAL_PC_WORLD_HAS_TAP_MOD_IFF_MOD o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    ASM_SIMP_TAC[BEAL_STAP_BASIC_ASSIGNS_POST];
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_SEND_MOD]]);;

(* Every modulus, also the exact tap m = 0 *)
let BEAL_PC_WORLD_SEES_TAP_MOD_OF = prove
 (`!(L:beal_series) (k:K ring) W A c d m f z.
        beal_pc_series L /\ number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> f y IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        beal_pc_val (\i. beal_cone_env_carrier A) z /\
        beal_pc_world_assigns L W (\i. A) z /\
        beal_pc_world_has_tap_mod L k W c d m (\i w. f (z i w))
        ==> beal_pc_world_sees W (beal_pc_read_tap_mod L k A c d m f) z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_read_tap_mod] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ_MASK_MOD; BEAL_STAP_SEQ_NE_ZERO] THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_SEND_EXACT THEN
    EXISTS_TAC `k:K ring` THEN ASM_SIMP_TAC[BEAL_STAP_MOD_RING_GROUPS;
      BEAL_STAP_SEQ_NE_ZERO; BEAL_STAP_MOD_MAP_ADDITIVE; NUMBER_FIELD_IMP_FIELD];
    ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ_MASK_MOD] THEN
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP_MOD_SEND_MOD]]);;

type_invention_error := false;;
