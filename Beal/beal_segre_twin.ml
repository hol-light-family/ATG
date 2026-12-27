(* ========================================================================= *)
(* The comparison of the output costs of one convolution gate over two       *)
(* families of rings R and S that are tied by a labelling S i -> R i         *)
(* (BEAL_SEGRE_TWIN_COMPARE): the outputs over R with the probe P cost no    *)
(* more than the outputs over S with the probe Q, when the side probes A, B  *)
(* and the probes P, Q form a twin.                                          *)
(*                                                                           *)
(*   beal_segre_base L R W sj x      the world W has the tap at the origin   *)
(*                                   on the sector sj                        *)
(*   beal_segre_label_all n label y  the labelling applied to every input    *)
(*   beal_segre_twin L g n R S A B P Q label   the twin: four conditions,    *)
(*         BEAL_SEGRE_TWIN_MATCH_CAP, _RECOVER, _MUL, _DESCEND               *)
(* Theorems: BEAL_SEGRE_BASE_MAP, BEAL_SEGRE_TWIN_SEE_OUTPUT,                *)
(* BEAL_SEGRE_TWIN_SEE_RECOVERY, BEAL_SEGRE_TWIN_COMPARE.                    *)
(*                                                                           *)
(* Encoding (that of Beal/beal_segre_read.ml and Beal/beal_segre_laws.ml).   *)
(* - The families of rings are R, S:I->(idx)ring with finite carriers; the   *)
(*   labelling is label:I->idx->idx with                                     *)
(*   !z s. s IN ring_carrier (S z) ==> label z s IN ring_carrier (R z) (an   *)
(*   arbitrary family of maps: no homomorphism). It is only applied on the   *)
(*   carriers.                                                               *)
(* - beal_segre_base: the world is its third argument, after the series and  *)
(*   the family.                                                             *)
(* - beal_segre_label_all n label y is the world value of the codes of the   *)
(*   labelled vectors: beal_segre_enc n of                                   *)
(*   \p. label z (beal_segre_dec n (y z w) p); its laws are                  *)
(*   BEAL_SEGRE_LABEL_ALL (typing), BEAL_SEGRE_GET_LABEL_ALL (its            *)
(*   components) and BEAL_SEGRE_PROD_COEFF_LABEL_ALL (its coefficients).     *)
(* - A twin is the predicate beal_segre_twin, the conjunction of the four    *)
(*   conditions, with one projection theorem per condition. It has NO typing *)
(*   conjunct: the typing of A, B (beal_segre_sides), of P, Q (probes on     *)
(*   beal_angle_all g) and of label are separate hypotheses of every         *)
(*   statement about a twin. Inside the conditions the quantifiers over      *)
(*   worlds and over typed world values carry their typing as premises       *)
(*   (beal_pc_world L W, beal_pc_val, beal_segre_vector), and the index of a *)
(*   coefficient is m:num with m < 2 * n - 1.                                *)
(* - The product of world values is \z w. ring_mul (R z) (x z w) (y z w);    *)
(*   the difference x - beal_segre_label_all n label y of vectors is         *)
(*   beal_pc_val_sub (beal_segre_vgroup n R) x (..)                          *)
(*   (Beal/beal_segre_read.ml).                                              *)
(* - Costs and defects are sequences up to beal_asym_eq (FST L); their order *)
(*   is beal_asym_le (FST L).                                                *)
(* - BEAL_SEGRE_BASE_MAP: the family of maps f is typed (carrier to          *)
(*   carrier); the world is not a hypothesis.                                *)
(* - The premises beal_pc_world L W and the typing of the values in the      *)
(*   conditions BEAL_SEGRE_TWIN_RECOVER and BEAL_SEGRE_TWIN_MUL are implied  *)
(*   by their other premises when A is typed.                                *)
(* Lemmas of the proof of BEAL_SEGRE_TWIN_COMPARE: the map that sends the    *)
(* code p of a pair of vectors to the first component minus the labelled     *)
(* second component is the constant beal_segre_twin_diff n R label, with     *)
(* BEAL_SEGRE_TWIN_VSUB (differences of coded vectors, componentwise),       *)
(* BEAL_SEGRE_TWIN_DIFF (typing and components), BEAL_SEGRE_TWIN_DIFF_VAL    *)
(* (the world value along the map is x - beal_segre_label_all n label y),    *)
(* BEAL_SEGRE_TWIN_DIFF_LOCAL (the map is local).                            *)
(* Inputs: Beal/beal_segre_read.ml (beal_segre_sides, beal_segre_inputs,     *)
(* beal_segre_vector, beal_segre_get, beal_segre_prod_coeff,                 *)
(* beal_segre_vgroup and the lemmas BEAL_SEGRE_SEES_OUTPUTS, _SEES_INPUTS,   *)
(* _ASSIGNS_IFF, _HAS_COEFF_DIFF, _INPUTS_UB, _INPUTS_COST; through it the   *)
(* public laws of the probe calculus: for BEAL_SEGRE_TWIN_COMPARE            *)
(* BEAL_PC_READ_COMAP, _RIGHT, _COST_DECOUPLE_P, _UB_BOUND, _UB_COMAP,       *)
(* _COMAP_BOT, _COST_RIGHT, BEAL_PC_WORLD_SEES_COMAP, _ASSIGNS_PROD).        *)
(* Used in Beal/beal_segre_thermal.ml (BEAL_SEGRE_TRANSFER builds a twin     *)
(* from the window laws and applies BEAL_SEGRE_TWIN_COMPARE;                 *)
(* BEAL_SEGRE_DESCEND uses beal_segre_label_all).                            *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_read.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The floor condition and the labelled vectors.                             *)
(* ------------------------------------------------------------------------- *)

(* The floor condition: the world has the tap at the origin on the sector *)
let beal_segre_base = new_definition
 `beal_segre_base (L:beal_series) (R:I->(idx)ring) (W:beal_pc_world)
                  (sj:beal_sector) (x:beal_val) <=>
    beal_pc_world_has W
      (beal_pc_probe_tap L sj (\i. ring_additive_group (R i)) (vec 0)) x`;;

(* The labelling applied to every input *)
let beal_segre_label_all = new_definition
 `beal_segre_label_all (n:num) (label:I->idx->idx) (y:beal_val) =
    (\z (w:beal_pc_samples).
        beal_segre_enc n (\p. label z (beal_segre_dec n (y z w) p))):beal_val`;;

(* The typing of beal_segre_label_all *)
let BEAL_SEGRE_LABEL_ALL = prove
 (`!(n:num) (R:I->(idx)ring) (S:I->(idx)ring) label (y:beal_val).
        (!z s. s IN ring_carrier (S z) ==> label z s IN ring_carrier (R z)) /\
        beal_segre_vector n S y
        ==> beal_segre_vector n R (beal_segre_label_all n label y)`,
  ASM_SIMP_TAC[beal_segre_vector; beal_pc_val; beal_segre_label_all;
    BEAL_SEGRE_ENC_IN; BEAL_SEGRE_DEC_IN]);;

(* The components of beal_segre_label_all *)
let BEAL_SEGRE_GET_LABEL_ALL = prove
 (`!(n:num) (label:I->idx->idx) (y:beal_val) b (i:num).
        i < n
        ==> beal_segre_get n (beal_segre_label_all n label y) (b,i) =
            (\z w. label z (beal_segre_get n y (b,i) z w))`,
  ASM_SIMP_TAC[beal_segre_get; beal_segre_label_all; BEAL_SEGRE_DEC_ENC]);;

(* The coefficients of beal_segre_label_all *)
let BEAL_SEGRE_PROD_COEFF_LABEL_ALL = prove
 (`!(R:I->(idx)ring) (n:num) (label:I->idx->idx) (y:beal_val) (m:num).
        beal_segre_prod_coeff R n (beal_segre_label_all n label y) m =
        (\z w. beal_segre_coeff (R z) n
                 (\p. label z (beal_segre_dec n (y z w) p)) m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_segre_prod_coeff; beal_segre_label_all; FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_SEGRE_COEFF_CONGR; BEAL_SEGRE_DEC_ENC]);;

(* ------------------------------------------------------------------------- *)
(* The twin.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The twin: the four conditions BEAL_SEGRE_TWIN_MATCH_CAP, _RECOVER, _MUL,  *)
(* _DESCEND, in this order                                                   *)
let beal_segre_twin = new_definition
 `beal_segre_twin (L:beal_series) (g:beal_angle) (n:num)
                  (R:I->(idx)ring) (S:I->(idx)ring)
                  (A:bool->beal_probe) (B:bool->beal_probe)
                  (P:beal_probe) (Q:beal_probe) (label:I->idx->idx) <=>
    (!b. beal_asym_le (FST L)
           (beal_pc_probe_defect L (beal_angle_side g b)
              (\i. ring_additive_group (R i)) (A b)
              (beal_pc_probe_tap L (beal_angle_side g b)
                 (\i. ring_additive_group (R i)) (vec 0)))
           (beal_pc_probe_defect L (beal_angle_side g b)
              (\i. ring_additive_group (S i)) (B b)
              (beal_pc_probe_tap L (beal_angle_side g b)
                 (\i. ring_additive_group (S i)) (vec 0)))) /\
    (!W b y. beal_pc_world L W /\ beal_pc_val (\i. ring_carrier (S i)) y /\
             beal_segre_base L S W (beal_angle_side g b) y /\
             beal_pc_world_has W (A b) (\z w. label z (y z w))
             ==> beal_pc_world_has W (B b) y) /\
    (!W b x y. beal_pc_world L W /\
               beal_pc_val (\i. ring_carrier (R i)) x /\
               beal_pc_val (\i. ring_carrier (R i)) y /\
               beal_pc_world_has W (A b) x /\
               beal_segre_base L R W (beal_angle_side g (~b)) y
               ==> beal_pc_world_has W P
                     (\z w. ring_mul (R z) (x z w) (y z w))) /\
    (!W y (m:num).
        beal_pc_world L W /\ beal_segre_vector n S y /\ m < 2 * n - 1 /\
        beal_pc_world_assigns L W
          (\i. beal_segre_env g n (ring_carrier (S i))) y /\
        beal_pc_world_has W Q (beal_segre_prod_coeff S n y m)
        ==> beal_pc_world_has W P
              (beal_segre_prod_coeff R n (beal_segre_label_all n label y) m))`;;

let BEAL_SEGRE_TWIN_MATCH_CAP = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) (S:I->(idx)ring) A B P Q label.
        beal_segre_twin L g n R S A B P Q label
        ==> !b. beal_asym_le (FST L)
                  (beal_pc_probe_defect L (beal_angle_side g b)
                     (\i. ring_additive_group (R i)) (A b)
                     (beal_pc_probe_tap L (beal_angle_side g b)
                        (\i. ring_additive_group (R i)) (vec 0)))
                  (beal_pc_probe_defect L (beal_angle_side g b)
                     (\i. ring_additive_group (S i)) (B b)
                     (beal_pc_probe_tap L (beal_angle_side g b)
                        (\i. ring_additive_group (S i)) (vec 0)))`,
  SIMP_TAC[beal_segre_twin]);;

let BEAL_SEGRE_TWIN_RECOVER = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) (S:I->(idx)ring) A B P Q label.
        beal_segre_twin L g n R S A B P Q label
        ==> !W b y.
                beal_pc_world L W /\ beal_pc_val (\i. ring_carrier (S i)) y /\
                beal_segre_base L S W (beal_angle_side g b) y /\
                beal_pc_world_has W (A b) (\z w. label z (y z w))
                ==> beal_pc_world_has W (B b) y`,
  SIMP_TAC[beal_segre_twin]);;

let BEAL_SEGRE_TWIN_MUL = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) (S:I->(idx)ring) A B P Q label.
        beal_segre_twin L g n R S A B P Q label
        ==> !W b x y.
                beal_pc_world L W /\
                beal_pc_val (\i. ring_carrier (R i)) x /\
                beal_pc_val (\i. ring_carrier (R i)) y /\
                beal_pc_world_has W (A b) x /\
                beal_segre_base L R W (beal_angle_side g (~b)) y
                ==> beal_pc_world_has W P
                      (\z w. ring_mul (R z) (x z w) (y z w))`,
  SIMP_TAC[beal_segre_twin]);;

let BEAL_SEGRE_TWIN_DESCEND = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) (S:I->(idx)ring) A B P Q label.
        beal_segre_twin L g n R S A B P Q label
        ==> !W y (m:num).
                beal_pc_world L W /\ beal_segre_vector n S y /\
                m < 2 * n - 1 /\
                beal_pc_world_assigns L W
                  (\i. beal_segre_env g n (ring_carrier (S i))) y /\
                beal_pc_world_has W Q (beal_segre_prod_coeff S n y m)
                ==> beal_pc_world_has W P
                      (beal_segre_prod_coeff R n
                         (beal_segre_label_all n label y) m)`,
  SIMP_TAC[beal_segre_twin]);;

(* ------------------------------------------------------------------------- *)
(* The comparison.                                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_BASE_MAP = prove
 (`!(L:beal_series) (R:I->(idx)ring) (S:I->(idx)ring) W sj y f.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        (!i. FINITE (ring_carrier (S i))) /\
        (!z s. s IN ring_carrier (S z) ==> f z s IN ring_carrier (R z)) /\
        beal_segre_base L S W sj y
        ==> beal_segre_base L R W sj (\z w. f z (y z w))`,
  REWRITE_TAC[beal_segre_base] THEN REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; BEAL_PC_PROBE_TAP; beal_pc_world_has;
    RING_ADDITIVE_GROUP; BEAL_PC_WORLD_HAS_TAP; beal_pc_val;
    BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP; beal_pc_groups;
      ABELIAN_RING_ADDITIVE_GROUP]);;

let BEAL_SEGRE_TWIN_SEE_OUTPUT = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) (S:I->(idx)ring) A B P Q label
    W x y.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        (!i. FINITE (ring_carrier (S i))) /\
        beal_segre_sides L g R A /\ beal_segre_sides L g S B /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (S i)) Q /\
        (!z s. s IN ring_carrier (S z) ==> label z s IN ring_carrier (R z)) /\
        beal_segre_twin L g n R S A B P Q label /\
        beal_pc_world L W /\
        beal_segre_vector n R x /\ beal_segre_vector n S y /\
        beal_pc_world_assigns L W
          (\i. beal_segre_env g n (ring_carrier (R i))) x /\
        beal_pc_world_sees W (beal_segre_outputs L g n S Q) y /\
        beal_pc_world_sees W (beal_segre_inputs L g n R A)
          (beal_pc_val_sub (beal_segre_vgroup n R) x
             (beal_segre_label_all n label y))
        ==> beal_pc_world_sees W (beal_segre_outputs L g n R P) x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `zz:beal_val = beal_segre_label_all n (label:I->idx->idx) y` THEN
  SUBGOAL_THEN `beal_segre_vector n (R:I->(idx)ring) (zz:beal_val)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_LABEL_ALL];
    ALL_TAC] THEN
  (* the side probes on the differences of the inputs *)
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `g:beal_angle`; `n:num`;
    `R:I->(idx)ring`; `A:bool->beal_probe`;
    `beal_pc_val_sub (beal_segre_vgroup n (R:I->(idx)ring)) x (zz:beal_val)`]
   BEAL_SEGRE_SEES_INPUTS) THEN
  ASM_SIMP_TAC[BEAL_SEGRE_VECTOR_SUB; BEAL_SEGRE_GET_SUB] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `g:beal_angle`; `n:num`;
    `S:I->(idx)ring`; `Q:beal_probe`; `y:beal_val`]
   BEAL_SEGRE_SEES_OUTPUTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_ASSIGNS_IFF) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `g:beal_angle`; `n:num`;
    `S:I->(idx)ring`; `y:beal_val`] BEAL_SEGRE_ASSIGNS_IFF) THEN
  ASM_REWRITE_TAC[GSYM beal_segre_base] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_SEGRE_SEES_OUTPUTS] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  (* the condition BEAL_SEGRE_TWIN_DESCEND *)
  SUBGOAL_THEN
   `beal_pc_world_has W (P:beal_probe)
      (beal_segre_prod_coeff (R:I->(idx)ring) n (zz:beal_val) k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_TWIN_DESCEND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_segre_prod_coeff (R:I->(idx)ring) n (x:beal_val) k =
    beal_pc_val_add (\i. ring_additive_group (R i))
      (beal_pc_val_sub (\i. ring_additive_group (R i))
         (beal_segre_prod_coeff R n x k)
         (beal_segre_prod_coeff R n (zz:beal_val) k))
      (beal_segre_prod_coeff R n zz k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pc_val_add; beal_pc_val_sub; beal_segre_prod_coeff;
                FUN_EQ_THM; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
    REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (r:idx ring) (ring_sub r a b) b = a`) THEN
    REWRITE_TAC[BEAL_SEGRE_COEFF];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_ADD THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `beal_angle_all g`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `g:beal_angle`; `n:num`;
    `R:I->(idx)ring`; `P:beal_probe`; `x:beal_val`; `zz:beal_val`]
   BEAL_SEGRE_HAS_COEFF_DIFF) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `R:I->(idx)ring`; `x:beal_val`]
     BEAL_SEGRE_GET) THEN
  MP_TAC(ISPECL [`n:num`; `R:I->(idx)ring`; `zz:beal_val`]
     BEAL_SEGRE_GET) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`a:beal_val = beal_segre_get n x (F,i)`;
    `b:beal_val = beal_segre_get n x (T,j)`;
    `c:beal_val = beal_segre_get n zz (F,i)`;
    `d:beal_val = beal_segre_get n zz (T,j)`] THEN
  SUBGOAL_THEN
   `beal_pc_val (\i:I. ring_carrier ((R:I->(idx)ring) i)) (a:beal_val) /\
    beal_pc_val (\i:I. ring_carrier ((R:I->(idx)ring) i)) (b:beal_val) /\
    beal_pc_val (\i:I. ring_carrier ((R:I->(idx)ring) i)) (c:beal_val) /\
    beal_pc_val (\i:I. ring_carrier ((R:I->(idx)ring) i)) (d:beal_val)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"; "d"] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_has W ((A:bool->beal_probe) F)
      (beal_pc_val_sub (\i:I. ring_additive_group ((R:I->(idx)ring) i))
         (a:beal_val) c) /\
    beal_pc_world_has W (A T)
      (beal_pc_val_sub (\i:I. ring_additive_group (R i)) (b:beal_val) d) /\
    beal_segre_base (L:beal_series) R W (beal_angle_side g T) b /\
    beal_segre_base L R W (beal_angle_side g F) c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      EXPAND_TAC "c" THEN EXPAND_TAC "zz" THEN
      ASM_SIMP_TAC[BEAL_SEGRE_GET_LABEL_ALL] THEN
      MATCH_MP_TAC BEAL_SEGRE_BASE_MAP THEN
      EXISTS_TAC `S:I->(idx)ring` THEN ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  (* a b - c d = (a - c) b + (b - d) c, and BEAL_SEGRE_TWIN_MUL twice *)
  SUBGOAL_THEN
   `beal_pc_val_sub (\i:I. ring_additive_group ((R:I->(idx)ring) i))
      (\z w. ring_mul (R z) ((a:beal_val) z w) ((b:beal_val) z w))
      (\z w. ring_mul (R z) ((c:beal_val) z w) ((d:beal_val) z w)) =
    beal_pc_val_add (\i. ring_additive_group (R i))
      (\z w. ring_mul (R z)
               (beal_pc_val_sub (\i. ring_additive_group (R i)) a c z w)
               (b z w))
      (\z w. ring_mul (R z)
               (beal_pc_val_sub (\i. ring_additive_group (R i)) b d z w)
               (c z w))`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pc_val_add; beal_pc_val_sub; FUN_EQ_THM;
                RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
    MAP_EVERY X_GEN_TAC [`z:I`; `w:beal_pc_samples`] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (r:idx ring) (ring_mul r a b) (ring_mul r c d) =
      ring_add r (ring_mul r (ring_sub r a c) b)
                 (ring_mul r (ring_sub r b d) c)`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_ADD THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `beal_angle_all g`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_pc_val (\i:I. ring_carrier ((R:I->(idx)ring) i))
      (beal_pc_val_sub (\i. ring_additive_group (R i)) (a:beal_val) c) /\
    beal_pc_val (\i:I. ring_carrier ((R:I->(idx)ring) i))
      (beal_pc_val_sub (\i. ring_additive_group (R i)) (b:beal_val) d)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[beal_pc_val; beal_pc_val_sub; RING_ADDITIVE_GROUP;
                GSYM ring_sub] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_SEGRE_TWIN_MUL) THENL
   [EXISTS_TAC `F` THEN ASM_REWRITE_TAC[ETA_AX];
    EXISTS_TAC `T` THEN ASM_REWRITE_TAC[ETA_AX]]);;

let BEAL_SEGRE_TWIN_SEE_RECOVERY = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) (S:I->(idx)ring) A B P Q label
    W x y.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        (!i. FINITE (ring_carrier (S i))) /\
        beal_segre_sides L g R A /\ beal_segre_sides L g S B /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (S i)) Q /\
        (!z s. s IN ring_carrier (S z) ==> label z s IN ring_carrier (R z)) /\
        beal_segre_twin L g n R S A B P Q label /\
        beal_pc_world L W /\
        beal_segre_vector n R x /\ beal_segre_vector n S y /\
        beal_pc_world_assigns L W
          (\i. beal_segre_env g n (ring_carrier (S i))) y /\
        beal_pc_world_sees W (beal_segre_inputs L g n R A) x /\
        beal_pc_world_sees W (beal_segre_inputs L g n R A)
          (beal_pc_val_sub (beal_segre_vgroup n R) x
             (beal_segre_label_all n label y))
        ==> beal_pc_world_sees W (beal_segre_inputs L g n S B) y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `zz:beal_val = beal_segre_label_all n (label:I->idx->idx) y` THEN
  SUBGOAL_THEN `beal_segre_vector n (R:I->(idx)ring) (zz:beal_val)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_LABEL_ALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_segre_vector n (R:I->(idx)ring)
      (beal_pc_val_sub (beal_segre_vgroup n R) x (zz:beal_val))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_SEGRE_VECTOR_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_SEGRE_SEES_INPUTS] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  (* the condition BEAL_SEGRE_TWIN_RECOVER *)
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_SEGRE_TWIN_RECOVER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SEGRE_GET THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_SEGRE_ASSIGNS_IFF; beal_segre_base];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\(z:I) (w:beal_pc_samples).
        (label:I->idx->idx) z (beal_segre_get n (y:beal_val) (b,i) z w)) =
    beal_pc_val_sub (\i:I. ring_additive_group ((R:I->(idx)ring) i))
      (beal_segre_get n x (b,i))
      (beal_pc_val_sub (\i. ring_additive_group (R i))
         (beal_segre_get n x (b,i)) (beal_segre_get n (zz:beal_val) (b,i)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "zz" THEN ASM_SIMP_TAC[BEAL_SEGRE_GET_LABEL_ALL; beal_pc_val_sub;
      FUN_EQ_THM; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
    MAP_EVERY X_GEN_TAC [`z:I`; `w:beal_pc_samples`] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (r:idx ring) a (ring_sub r a c) = c`) THEN
    MP_TAC(SPEC_ALL BEAL_SEGRE_GET) THEN
    MP_TAC(ISPECL [`n:num`; `S:I->(idx)ring`; `y:beal_val`; `b:bool`; `i:num`]
      BEAL_SEGRE_GET) THEN
    ASM_SIMP_TAC[beal_pc_val];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_SUB; beal_segre_sides; BEAL_SEGRE_SEES_INPUTS;
    BEAL_SEGRE_GET_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proof of BEAL_SEGRE_TWIN_COMPARE: the map that sends the    *)
(* code p of a pair of vectors to the first component minus the labelled     *)
(* second component.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The difference of two coded vectors in the group of vectors is a coded    *)
(* vector, and its components are the differences in the ring                *)
let BEAL_SEGRE_TWIN_VSUB = prove
 (`!(n:num) (r:(idx)ring) u v.
        u IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. ring_carrier r) /\
        v IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. ring_carrier r)
        ==> group_mul (beal_ix_pi_group (ixprod (ixnums 2) (ixnums n))
                         (\k. ring_additive_group r)) u
              (group_inv (beal_ix_pi_group (ixprod (ixnums 2) (ixnums n))
                            (\k. ring_additive_group r)) v) IN
            ixpi (ixprod (ixnums 2) (ixnums n)) (\k. ring_carrier r) /\
            !b (i:num).
               i < n
               ==> beal_segre_dec n
                     (group_mul (beal_ix_pi_group (ixprod (ixnums 2) (ixnums n))
                                   (\k. ring_additive_group r)) u
                        (group_inv (beal_ix_pi_group
                                      (ixprod (ixnums 2) (ixnums n))
                                      (\k. ring_additive_group r)) v)) (b,i) =
                   ring_sub r (beal_segre_dec n u (b,i))
                              (beal_segre_dec n v (b,i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ixprod (ixnums 2) (ixnums n)`;
    `\k:idx. ring_additive_group (r:(idx)ring)`] BEAL_IX_PI_GROUP) THEN
  SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
           RING_ADDITIVE_GROUP] THEN
  ASM_SMT_TAC[GROUP_INV; GROUP_MUL; BEAL_SEGRE_DEC_PAIR; ring_sub;
    BEAL_SEGRE_IX_IN]);;

(* The map on the code p of a pair of vectors: the first component minus     *)
(* the labelled second component                                             *)
let beal_segre_twin_diff = new_definition
 `beal_segre_twin_diff (n:num) (R:I->(idx)ring) (label:I->idx->idx) =
    \(z:I) (p:idx).
       group_mul (beal_segre_vgroup n R z) (ixfst p)
         (group_inv (beal_segre_vgroup n R z)
            (beal_segre_enc n
               (\q. label z (beal_segre_dec n (ixsnd p) q))))`;;

(* The world value along the map is the difference                           *)
(* x - beal_segre_label_all n label y of the components of the world value   *)
let BEAL_SEGRE_TWIN_DIFF_VAL = prove
 (`!(n:num) (R:I->(idx)ring) (label:I->idx->idx) (p:beal_val).
        (\i w. beal_segre_twin_diff n R label i (p i w)) =
        beal_pc_val_sub (beal_segre_vgroup n R) (\i w. ixfst (p i w))
          (beal_segre_label_all n label (\i w. ixsnd (p i w)))`,
  REWRITE_TAC[beal_segre_twin_diff; beal_pc_val_sub; beal_segre_label_all]);;

(* The typing of the map and its components *)
let BEAL_SEGRE_TWIN_DIFF = prove
 (`!(n:num) (R:I->(idx)ring) (S:I->(idx)ring) (label:I->idx->idx) z p.
        (!z s. s IN ring_carrier (S z) ==> label z s IN ring_carrier (R z)) /\
        p IN ixprod (ixpi (ixprod (ixnums 2) (ixnums n))
                          (\k. ring_carrier (R z)))
                    (ixpi (ixprod (ixnums 2) (ixnums n))
                          (\k. ring_carrier (S z)))
        ==> beal_segre_twin_diff n R label z p IN
            ixpi (ixprod (ixnums 2) (ixnums n)) (\k. ring_carrier (R z)) /\
            !b (i:num).
               i < n
               ==> beal_segre_dec n (beal_segre_twin_diff n R label z p)
                                    (b,i) =
                   ring_sub (R z) (beal_segre_dec n (ixfst p) (b,i))
                                  (label z (beal_segre_dec n (ixsnd p) (b,i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  ASM_SIMP_TAC[BEAL_SEGRE_TWIN_VSUB; beal_segre_twin_diff; beal_segre_vgroup;
    BEAL_SEGRE_ENC_IN; BEAL_SEGRE_DEC_IN; BEAL_SEGRE_DEC_ENC]);;

(* The map is local, at every index *)
let BEAL_SEGRE_TWIN_DIFF_LOCAL = prove
 (`!g (n:num) (R:I->(idx)ring) (S:I->(idx)ring) (label:I->idx->idx) z.
        (!z s. s IN ring_carrier (S z) ==> label z s IN ring_carrier (R z))
        ==> beal_cone_env_local
              (beal_cone_env_prod (beal_segre_env g n (ring_carrier (R z)))
                                  (beal_segre_env g n (ring_carrier (S z))))
              (beal_segre_env g n (ring_carrier (R z)))
              (beal_segre_twin_diff n R label z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_env_local; BEAL_CONE_ENVIRONMENT_PROD_REL;
              BEAL_SEGRE_ENV_REL; BEAL_SEGRE_ENV_CARRIER] THEN
  ASM_SMT_TAC[BEAL_SEGRE_TWIN_DIFF]);;

let BEAL_SEGRE_TWIN_COMPARE = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) (S:I->(idx)ring) A B P Q label.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        (!i. FINITE (ring_carrier (S i))) /\
        beal_segre_sides L g R A /\ beal_segre_sides L g S B /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (S i)) Q /\
        (!z s. s IN ring_carrier (S z) ==> label z s IN ring_carrier (R z)) /\
        beal_segre_twin L g n R S A B P Q label
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier (R i)))
                 (beal_segre_outputs L g n R P))
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier (S i)))
                 (beal_segre_outputs L g n S Q))`,
  REPEAT STRIP_TAC THEN
  (* the readings, their typing, the bound of the inputs *)
  MP_TAC(SPEC_ALL BEAL_SEGRE_INPUTS) THEN
  MP_TAC(ISPECL [`L:beal_series`; `g:beal_angle`; `n:num`; `S:I->(idx)ring`;
                 `B:bool->beal_probe`] BEAL_SEGRE_INPUTS) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_OUTPUTS) THEN
  MP_TAC(ISPECL [`L:beal_series`; `g:beal_angle`; `n:num`; `S:I->(idx)ring`;
                 `Q:beal_probe`] BEAL_SEGRE_OUTPUTS) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_INPUTS_UB) THEN
  MP_TAC(ISPECL [`g:beal_angle`; `n:num`;
                 `\i:I. ring_carrier ((R:I->(idx)ring) i)`] BEAL_SEGRE_ENVS) THEN
  MP_TAC(ISPECL [`g:beal_angle`; `n:num`;
                 `\i:I. ring_carrier ((S:I->(idx)ring) i)`] BEAL_SEGRE_ENVS) THEN
  ASM_REWRITE_TAC[RING_CARRIER_NONEMPTY] THEN
  ABBREV_TAC
   `X = \i:I. beal_segre_env g n (ring_carrier ((R:I->(idx)ring) i))` THEN
  ABBREV_TAC
   `Y = \i:I. beal_segre_env g n (ring_carrier ((S:I->(idx)ring) i))` THEN
  REPEAT DISCH_TAC THEN
  (* the costs of the inputs: the condition BEAL_SEGRE_TWIN_MATCH_CAP, summed *)
  SUBGOAL_THEN
   `beal_asym_le (FST(L:beal_series))
      (beal_pc_read_cost L X (beal_segre_inputs L g n (R:I->(idx)ring) A))
      (beal_pc_read_cost L Y (beal_segre_inputs L g n (S:I->(idx)ring) B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:beal_series`; `g:beal_angle`; `n:num`; `S:I->(idx)ring`;
                   `B:bool->beal_probe`] BEAL_SEGRE_INPUTS_COST) THEN
    MP_TAC(SPEC_ALL BEAL_SEGRE_INPUTS_COST) THEN
    ASM_SIMP_TAC[BEAL_ASYM_LE_CONG; BEAL_ASYM_LE_SUM;
      TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_SEGRE_TWIN_MATCH_CAP;
      ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i:I. beal_cone_env_carrier (X i) =
           ixpi (ixprod (ixnums 2) (ixnums n))
                (\k. ring_carrier ((R:I->(idx)ring) i))) /\
    (!i:I. beal_cone_env_carrier (Y i) =
           ixpi (ixprod (ixnums 2) (ixnums n))
                (\k. ring_carrier ((S:I->(idx)ring) i)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN
    REWRITE_TAC[BEAL_SEGRE_ENV_CARRIER];
    ALL_TAC] THEN
  (* the product environment and the map beal_segre_twin_diff n R label *)
  ABBREV_TAC `XY = \i:I. beal_cone_env_prod (X i) (Y i)` THEN
  SUBGOAL_THEN `beal_pc_envs (XY:I->beal_env)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PROD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:I. beal_cone_env_carrier (XY i) =
          ixprod (ixpi (ixprod (ixnums 2) (ixnums n))
                       (\k. ring_carrier ((R:I->(idx)ring) i)))
                 (ixpi (ixprod (ixnums 2) (ixnums n))
                       (\k. ring_carrier ((S:I->(idx)ring) i)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "XY" THEN ASM_REWRITE_TAC[BEAL_CONE_ENV_PROD];
    ALL_TAC] THEN
  ABBREV_TAC `ff = beal_segre_twin_diff n (R:I->(idx)ring) label` THEN
  SUBGOAL_THEN
   `(!(i:I) y. y IN beal_cone_env_carrier (XY i)
               ==> (ff:I->idx->idx) i y IN beal_cone_env_carrier (X i)) /\
    eventually (\i:I. beal_cone_env_local (XY i) (X i) (ff i))
               (FST(L:beal_series))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_TWIN_DIFF; ALWAYS_EVENTUALLY;
     BEAL_SEGRE_TWIN_DIFF_LOCAL];
    ALL_TAC] THEN
  (* the readings D and Q' *)
  ABBREV_TAC
   `D = beal_pc_read_comap (L:beal_series) X XY
          (beal_segre_inputs L g n (R:I->(idx)ring) A) ff` THEN
  ABBREV_TAC
   `Q' = beal_pc_read_right (L:beal_series) X Y
          (beal_segre_outputs L g n (S:I->(idx)ring) Q)` THEN
  SUBGOAL_THEN
   `beal_pc_read (L:beal_series) XY D /\ beal_pc_read L XY Q'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_COMAP; BEAL_PC_READ_RIGHT];
    ALL_TAC] THEN
  (* BEAL_PC_READ_UB_COMAP, BEAL_PC_READ_UB_BOUND at Q', BEAL_PC_READ_BOT_SUP *)
  FIRST_ASSUM(MP_TAC o SPECL [`XY:I->beal_env`; `ff:I->idx->idx`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_UB_COMAP)) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_PC_READ_COMAP_BOT] THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_UB_BOUND)) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOT; beal_pc_read_bound; BEAL_PC_READ_BOT_SUP] THEN
  DISCH_THEN(MP_TAC o SPEC `Q':beal_probe`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `X:I->beal_env`; `Y:I->beal_env`;
    `beal_segre_outputs (L:beal_series) g n (S:I->(idx)ring) Q`]
   BEAL_PC_READ_COST_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `X:I->beal_env`; `Y:I->beal_env`;
    `beal_segre_outputs (L:beal_series) g n (R:I->(idx)ring) P`;
    `beal_segre_inputs (L:beal_series) g n (S:I->(idx)ring) B`;
    `beal_pc_read_sup (D:beal_probe) Q'`;
    `beal_segre_inputs (L:beal_series) g n (R:I->(idx)ring) A`]
   BEAL_PC_READ_COST_DECOUPLE_P) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_LE_IFF;
               BEAL_PC_WORLD_SEES_SUP] THEN
  ANTS_TAC THENL
   [(* what a world that sees D and Q' knows of the two components *)
    CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `p:beal_val`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `XY:I->beal_env`; `Q':beal_probe`;
      `W:beal_pc_world`; `p:beal_val`] BEAL_PC_READ_NORMAL) THEN
    ASM_REWRITE_TAC[GSYM beal_pc_world_sees] THEN STRIP_TAC THEN
    (SUBGOAL_THEN
      `beal_segre_vector n (R:I->(idx)ring) (\i w. ixfst ((p:beal_val) i w)) /\
       beal_segre_vector n (S:I->(idx)ring) (\i w. ixsnd ((p:beal_val) i w))`
     STRIP_ASSUME_TAC THENL
      [ASM_SMT_TAC[beal_pc_val; beal_segre_vector; TR_BASIC_IXPROD_FST_SND];
       ALL_TAC]) THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `X:I->beal_env`; `Y:I->beal_env`;
      `p:beal_val`] BEAL_PC_WORLD_ASSIGNS_PROD) THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `X:I->beal_env`; `Y:I->beal_env`;
      `beal_segre_outputs (L:beal_series) g n (S:I->(idx)ring) Q`;
      `p:beal_val`] BEAL_PC_WORLD_SEES_RIGHT) THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `XY:I->beal_env`;
      `X:I->beal_env`;
      `beal_segre_inputs (L:beal_series) g n (R:I->(idx)ring) A`;
      `ff:I->idx->idx`; `p:beal_val`] BEAL_PC_WORLD_SEES_COMAP) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "ff" THEN
    REWRITE_TAC[BEAL_SEGRE_TWIN_DIFF_VAL] THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_LEFT] THEN
      ASM_SMT_TAC[BEAL_SEGRE_TWIN_SEE_OUTPUT];
      MP_TAC(ISPECL
       [`L:beal_series`; `W:beal_pc_world`; `X:I->beal_env`; `Y:I->beal_env`;
        `beal_segre_inputs (L:beal_series) g n (R:I->(idx)ring) A`;
        `p:beal_val`] BEAL_PC_WORLD_SEES_LEFT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_RIGHT] THEN
      ASM_SMT_TAC[BEAL_SEGRE_TWIN_SEE_RECOVERY]];
    DISCH_TAC] THEN
  (* the linear arithmetic of the costs *)
  BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
