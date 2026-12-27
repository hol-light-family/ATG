(* ========================================================================= *)
(* The reading that asks a probe of the left sector on every left input and  *)
(* a probe of the right sector on every right input of a convolution gate    *)
(* (beal_segre_inputs), what a world sees of the two readings                *)
(* beal_segre_inputs and beal_segre_outputs, their costs, and the supply of  *)
(* the output coefficients from the products of a left and a right input.    *)
(*                                                                           *)
(*   beal_segre_sides L g R A        the typing of A: a probe on each of the *)
(*                                   two sides                               *)
(*   beal_segre_inputs L g n R A     the reading of the inputs               *)
(*   beal_segre_vector n R x         the typing of x: a world value in the   *)
(*                                   vectors                                 *)
(*   beal_segre_get n x z            the world value of one input            *)
(*                                   (z:bool#num)                            *)
(*   beal_segre_prod_coeff R n x k   the world value of one coefficient of   *)
(*                                   the product                             *)
(*   beal_segre_vgroup n R           the family of the groups of vectors     *)
(* Theorems, by the sections of the file.                                    *)
(*   The typing of the maps of the two readings:                             *)
(*     BEAL_SEGRE_TYPED_INPUT, _TYPED_OUTPUT                                 *)
(*   What a world sees of the two readings:                                  *)
(*     BEAL_SEGRE_SEES_OUTPUTS, _SEES_INPUTS, _ASSIGNS_IFF                   *)
(*   The reading of the outputs as a function of the probe:                  *)
(*     BEAL_SEGRE_OUTPUTS_SUP, _OUTPUTS_LE, _OUTPUTS_COST_LE                 *)
(*   The reading of the inputs, the least reading and its cost:              *)
(*     BEAL_SEGRE_INPUTS_TAP_ZERO, _INPUTS_COST                              *)
(*   Supply of the coefficients from the left-right products:                *)
(*     BEAL_SEGRE_HAS_COEFF_DIFF, _HAS_COEFF, _OUTPUTS_LE_INPUTS, _INPUTS_UB *)
(*                                                                           *)
(* Encoding (that of Beal/beal_segre_laws.ml).                               *)
(* - A family of finite commutative rings is R:I->(idx)ring with             *)
(*   !i. FINITE (ring_carrier (R i)); the probes on it live on the groups    *)
(*   \i. ring_additive_group (R i), the environments on the carriers. The    *)
(*   environments have no constant: they are written out, in the form of     *)
(*   Beal/beal_segre_laws.ml, as                                             *)
(*   \i. beal_segre_env g n (ring_carrier (R i)).                            *)
(* - The indices of the inputs (a side b and a number i < n) are the codes   *)
(*   in ixprod (ixnums 2) (ixnums n), false = Ixn 0, true = Ixn 1; a         *)
(*   function x from the indices to R i is a code in                         *)
(*   ixpi (ixprod (ixnums 2) (ixnums n)) (\k. ring_carrier (R i)), and its   *)
(*   value at (b,i) is beal_segre_dec n x (b,i) (i < n).                     *)
(* - The side probes are A:bool->beal_probe with the typing predicate        *)
(*   beal_segre_sides (A b is a probe on the sector beal_angle_side g b).    *)
(*   The world values in the vectors are x:beal_val with the typing          *)
(*   predicate beal_segre_vector (the world is not an argument).             *)
(*   BEAL_SEGRE_VECTOR gives the form of the interface laws (values in the   *)
(*   carriers of the environments), for every angle g;                       *)
(*   BEAL_SEGRE_VECTOR_VGROUP the form with the group of vectors.            *)
(* - beal_segre_inputs is the finite sup of the readings over the set of     *)
(*   codes ixprod (ixnums 2) (ixnums n) (the bottom reading for n = 0); at   *)
(*   the code k the side is (ixfst k = Ixn 1) and the map of the reading is  *)
(*   \i x. ixapp (ixprod (ixnums 2) (ixnums n)) x k (so beal_segre_inputs is *)
(*   beal_pc_read_pi of the identity readings by BEAL_PC_READ_COMAP_READ:    *)
(*   the proof of BEAL_SEGRE_INPUTS_COST). A statement for all indices is    *)
(*   !b (i:num). i < n ==> .. at the index (b,i) (BEAL_SEGRE_FORALL_IX,      *)
(*   BEAL_SEGRE_IX_PROJ, BEAL_SEGRE_DEC_PAIR of Beal/beal_segre_laws.ml      *)
(*   convert); a sum over the indices is the sum over the set of codes.      *)
(* - beal_segre_get and beal_segre_prod_coeff are world values (beal_val);   *)
(*   the world W is not an argument. The product and the difference of       *)
(*   world values a, b are \z w. ring_mul (R z) (a z w) (b z w) (written     *)
(*   out) and beal_pc_val_sub (\i. ring_additive_group (R i)) a b (the       *)
(*   constant of the interface; BEAL_PC_WORLD_HAS_SUB). The difference of    *)
(*   vectors x, y is beal_pc_val_sub (beal_segre_vgroup n R) x y.            *)
(* - Costs and defects are sequences I->real up to beal_asym_eq (FST L);     *)
(*   the multiple of a defect d by 2 n - 1 is \i. &(2 * n - 1) * d i (the    *)
(*   truncated subtraction of the natural numbers).                          *)
(* Side hypotheses.                                                          *)
(* - BEAL_SEGRE_SEES_OUTPUTS, _SEES_INPUTS, _ASSIGNS_IFF have                *)
(*   beal_pc_world L W and the typing of x: for n = 0 the right sides are    *)
(*   void or the unnormalized beal_pc_world_assigns alone, the left sides of *)
(*   the first two are normalized.                                           *)
(* - BEAL_SEGRE_HAS_COEFF_DIFF, _HAS_COEFF have beal_pc_world L W (for       *)
(*   n = 0 the conclusion is beal_pc_world_has at the zero value) and the    *)
(*   typing of the vectors (the products of untyped values are junk).        *)
(* - BEAL_SEGRE_OUTPUTS_LE_INPUTS: the hypothesis on the products is         *)
(*   quantified over all W, x, y (its two hypotheses beal_pc_world_has imply *)
(*   the world and the typing: probes are normalized), so a file that uses   *)
(*   the theorem proves it without typing hypotheses.                        *)
(* - The equations BEAL_SEGRE_OUTPUTS_SUP, _INPUTS_TAP_ZERO are equations of *)
(*   predicates: both sides are readings on the environments under the       *)
(*   hypotheses.                                                             *)
(* - BEAL_SEGRE_TYPED_INPUT is stated at a code k of the index set, in the   *)
(*   form in which the definition of beal_segre_inputs has the map;          *)
(*   BEAL_SEGRE_TYPED_INPUT and _TYPED_OUTPUT are stated for an arbitrary    *)
(*   net u.                                                                  *)
(* Further theorems.                                                         *)
(*   BEAL_SEGRE_SIDES_TAP    the taps are sides                              *)
(*   BEAL_SEGRE_INPUTS       beal_segre_inputs is a reading                  *)
(*   BEAL_SEGRE_VECTOR, BEAL_SEGRE_GET, BEAL_SEGRE_PROD_COEFF   typing of    *)
(*       the world values                                                    *)
(*   BEAL_SEGRE_VGROUP_CARRIER, BEAL_SEGRE_VECTOR_VGROUP,                    *)
(*   BEAL_SEGRE_VECTOR_SUB, BEAL_SEGRE_GET_SUB   the laws of the groups of   *)
(*       vectors (Beal/beal_segre_twin.ml uses the difference of two vectors *)
(*       and its components)                                                 *)
(*   BEAL_SEGRE_READ_HAS_SUM2   (lemma of the proofs) the common part of the *)
(*       proofs of BEAL_SEGRE_HAS_COEFF_DIFF and BEAL_SEGRE_HAS_COEFF, both  *)
(*       proved from it directly: supply of a double sum over i, j < n of    *)
(*       terms with i + j = k                                                *)
(* Inputs: Beal/beal_segre_laws.ml (beal_segre_env, beal_segre_outputs,      *)
(* beal_segre_dec, the coding lemmas, BEAL_SEGRE_TYPED, BEAL_SEGRE_ENVS,     *)
(* BEAL_SEGRE_ENVS_RING);                                                    *)
(* Beal/beal_probe_calculus_tuples.ml (beal_pc_read_pi and its cost law;     *)
(* through it Beal/beal_probe_calculus_reading_laws.ml, the public laws of   *)
(* the probe calculus, and Beal/beal_lib_ix.ml: beal_ix_pi_group).           *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_laws.ml";;
needs "Beal/beal_probe_calculus_tuples.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The side probes and the reading of the inputs.                            *)
(* ------------------------------------------------------------------------- *)

(* The typing of the side probes A: a probe on each of the two sides *)
let beal_segre_sides = new_definition
 `beal_segre_sides (L:beal_series) (g:beal_angle) (R:I->(idx)ring)
                   (A:bool->beal_probe) <=>
    !b. beal_pc_probe L (beal_angle_side g b)
                      (\i. ring_additive_group (R i)) (A b)`;;

(* The taps at a site are sides *)
let BEAL_SEGRE_SIDES_TAP = prove
 (`!(L:beal_series) g (R:I->(idx)ring) a.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i)))
        ==> beal_segre_sides L g R
              (\b. beal_pc_probe_tap L (beal_angle_side g b)
                     (\i. ring_additive_group (R i)) a)`,
  ASM_SMT_TAC[beal_segre_sides; BEAL_PC_PROBE_TAP; beal_pc_groups;
    RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP]);;

(* The inputs: read the appropriate side probe on each input *)
let beal_segre_inputs = new_definition
 `beal_segre_inputs (L:beal_series) (g:beal_angle) (n:num)
                    (R:I->(idx)ring) (A:bool->beal_probe) =
    beal_pc_read_fsup L (\i. beal_segre_env g n (ring_carrier (R i)))
      (ixprod (ixnums 2) (ixnums n))
      (\k. beal_pc_probe_read L (beal_angle_side g (ixfst k = Ixn 1))
             (\i. ring_additive_group (R i))
             (\i. beal_segre_env g n (ring_carrier (R i)))
             (A (ixfst k = Ixn 1))
             (\i x. ixapp (ixprod (ixnums 2) (ixnums n)) x k))`;;

(* The typing of the inputs *)
let BEAL_SEGRE_INPUTS = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) A.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_segre_sides L g R A
        ==> beal_pc_read L (\i. beal_segre_env g n (ring_carrier (R i)))
                         (beal_segre_inputs L g n R A)`,
  REWRITE_TAC[beal_segre_sides] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_segre_inputs] THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`g:beal_angle`; `n:num`] o
    MATCH_MP BEAL_SEGRE_ENVS_RING) THEN
  ASM_SMT_TAC[BEAL_PC_READ_FSUP; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
    BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_SEGRE_ENV_CARRIER;
    TR_BASIC_IXAPP_IN_IXPI]);;

(* ------------------------------------------------------------------------- *)
(* World values in the vectors.                                              *)
(* ------------------------------------------------------------------------- *)

(* The typing predicate of a world value x in the vectors *)
let beal_segre_vector = new_definition
 `beal_segre_vector (n:num) (R:I->(idx)ring) (x:beal_val) <=>
    beal_pc_val (\i. ixpi (ixprod (ixnums 2) (ixnums n))
                          (\k. ring_carrier (R i))) x`;;

(* The same typing in the form of the interface laws, for every angle *)
let BEAL_SEGRE_VECTOR = prove
 (`!g (n:num) (R:I->(idx)ring) (x:beal_val).
        beal_segre_vector n R x <=>
        beal_pc_val (\i. beal_cone_env_carrier
                           (beal_segre_env g n (ring_carrier (R i)))) x`,
  REWRITE_TAC[beal_segre_vector; BEAL_SEGRE_ENV_CARRIER]);;

(* The world value of one input *)
let beal_segre_get = new_definition
 `beal_segre_get (n:num) (x:beal_val) (z:bool#num) =
    (\i (w:beal_pc_samples). beal_segre_dec n (x i w) z):beal_val`;;

(* The typing of beal_segre_get *)
let BEAL_SEGRE_GET = prove
 (`!(n:num) (R:I->(idx)ring) (x:beal_val) b (i:num).
        beal_segre_vector n R x /\ i < n
        ==> beal_pc_val (\i. ring_carrier (R i)) (beal_segre_get n x (b,i))`,
  ASM_SIMP_TAC[beal_segre_vector; beal_segre_get; beal_pc_val;
    BEAL_SEGRE_DEC_IN]);;

(* The world value of one coefficient of the product *)
let beal_segre_prod_coeff = new_definition
 `beal_segre_prod_coeff (R:I->(idx)ring) (n:num) (x:beal_val) (k:num) =
    (\i (w:beal_pc_samples).
        beal_segre_coeff (R i) n (beal_segre_dec n (x i w)) k):beal_val`;;

(* The typing of beal_segre_prod_coeff; for every x *)
let BEAL_SEGRE_PROD_COEFF = prove
 (`!(R:I->(idx)ring) (n:num) (x:beal_val) (k:num).
        beal_pc_val (\i. ring_carrier (R i)) (beal_segre_prod_coeff R n x k)`,
  REWRITE_TAC[beal_segre_prod_coeff; beal_pc_val; BEAL_SEGRE_COEFF]);;

(* The groups of vectors: the family of the pointwise groups on the codes *)
let beal_segre_vgroup = new_definition
 `beal_segre_vgroup (n:num) (R:I->(idx)ring) =
    \i. beal_ix_pi_group (ixprod (ixnums 2) (ixnums n))
                         (\k. ring_additive_group (R i))`;;

let BEAL_SEGRE_VGROUP_CARRIER = prove
 (`!(n:num) (R:I->(idx)ring) i.
        group_carrier (beal_segre_vgroup n R i) =
        ixpi (ixprod (ixnums 2) (ixnums n)) (\k. ring_carrier (R i))`,
  ASM_SIMP_TAC[beal_segre_vgroup; BEAL_IX_PI_GROUP; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS; RING_ADDITIVE_GROUP]);;

(* The typing of a vector as a value in the groups of vectors *)
let BEAL_SEGRE_VECTOR_VGROUP = prove
 (`!(n:num) (R:I->(idx)ring) (x:beal_val).
        beal_segre_vector n R x <=>
        beal_pc_val (\i. group_carrier (beal_segre_vgroup n R i)) x`,
  REWRITE_TAC[beal_segre_vector; BEAL_SEGRE_VGROUP_CARRIER]);;

(* The difference of two vectors is a vector *)
let BEAL_SEGRE_VECTOR_SUB = prove
 (`!(n:num) (R:I->(idx)ring) (x:beal_val) y.
        beal_segre_vector n R x /\ beal_segre_vector n R y
        ==> beal_segre_vector n R
              (beal_pc_val_sub (beal_segre_vgroup n R) x y)`,
  REWRITE_TAC[BEAL_SEGRE_VECTOR_VGROUP; beal_pc_val; beal_pc_val_sub] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* The components of a difference of vectors *)
let BEAL_SEGRE_GET_SUB = prove
 (`!(n:num) (R:I->(idx)ring) (x:beal_val) y b (i:num).
        beal_segre_vector n R x /\ beal_segre_vector n R y /\ i < n
        ==> beal_segre_get n (beal_pc_val_sub (beal_segre_vgroup n R) x y)
                           (b,i) =
            beal_pc_val_sub (\i. ring_additive_group (R i))
              (beal_segre_get n x (b,i)) (beal_segre_get n y (b,i))`,
  REWRITE_TAC[beal_segre_vector; beal_pc_val] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_segre_get; beal_pc_val_sub; FUN_EQ_THM;
              BEAL_SEGRE_DEC_PAIR; beal_segre_vgroup] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `w:beal_pc_samples`] THEN
  MP_TAC(ISPECL
   [`ixprod (ixnums 2) (ixnums n)`;
    `\k:idx. ring_additive_group ((R:I->(idx)ring) j)`]
   BEAL_IX_PI_GROUP) THEN
  SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
           RING_ADDITIVE_GROUP] THEN
  ASM_SMT_TAC[GROUP_INV; BEAL_SEGRE_IX_IN]);;

(* ------------------------------------------------------------------------- *)
(* The typing of the maps of the two readings.                               *)
(* ------------------------------------------------------------------------- *)

(* The map of the inputs, at the code k of an index *)
let BEAL_SEGRE_TYPED_INPUT = prove
 (`!(u:(I)net) g (n:num) (X:I->idx->bool) k.
        k IN ixprod (ixnums 2) (ixnums n)
        ==> eventually
              (\z. beal_cone_env_typed (beal_segre_env g n (X z))
                     (beal_angle_side g (ixfst k = Ixn 1))
                     (\x. ixapp (ixprod (ixnums 2) (ixnums n)) x k)) u`,
  ASM_SIMP_TAC[BEAL_SEGRE_FORALL_IX; BEAL_SEGRE_IX_PROJ; ALWAYS_EVENTUALLY;
    beal_cone_env_typed; BEAL_SEGRE_ENV_REL; BEAL_SEGRE_DEC_PAIR;
    BEAL_CONE_SECTOR_LE_REFL]);;

let BEAL_SEGRE_TYPED_OUTPUT = prove
 (`!(u:(I)net) g (n:num) (R:I->(idx)ring) (k:num).
        eventually
          (\z. beal_cone_env_typed (beal_segre_env g n (ring_carrier (R z)))
                 (beal_angle_all g)
                 (\x. beal_segre_coeff (R z) n (beal_segre_dec n x) k)) u`,
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_SEGRE_TYPED]);;

(* ------------------------------------------------------------------------- *)
(* What a world sees of the two readings.                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_SEES_OUTPUTS = prove
 (`!(L:beal_series) W g (n:num) (R:I->(idx)ring) P x.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P /\
        beal_pc_world L W /\ beal_segre_vector n R x
        ==> (beal_pc_world_sees W (beal_segre_outputs L g n R P) x <=>
             beal_pc_world_assigns L W
               (\i. beal_segre_env g n (ring_carrier (R i))) x /\
             !k:num. k < 2 * n - 1
                     ==> beal_pc_world_has W P
                           (beal_segre_prod_coeff R n x k))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I
   [ISPEC `g:beal_angle` BEAL_SEGRE_VECTOR]) THEN
  ASM_SIMP_TAC[beal_segre_outputs; beal_segre_prod_coeff;
    BEAL_PC_WORLD_SEES_FINSET_SUP; BEAL_PC_WORLD_SEES_READ;
    BEAL_SEGRE_ENVS_RING; RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF;
    BEAL_SEGRE_TYPED_OUTPUT; IN_ELIM_THM] THEN
  SMT_TAC[]);;

let BEAL_SEGRE_SEES_INPUTS = prove
 (`!(L:beal_series) W g (n:num) (R:I->(idx)ring) A x.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_segre_sides L g R A /\
        beal_pc_world L W /\ beal_segre_vector n R x
        ==> (beal_pc_world_sees W (beal_segre_inputs L g n R A) x <=>
             beal_pc_world_assigns L W
               (\i. beal_segre_env g n (ring_carrier (R i))) x /\
             !b (i:num). i < n
                         ==> beal_pc_world_has W (A b)
                               (beal_segre_get n x (b,i)))`,
  REWRITE_TAC[beal_segre_sides] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I
   [ISPEC `g:beal_angle` BEAL_SEGRE_VECTOR]) THEN
  SUBGOAL_THEN
   `!(i:I) c k.
        c IN beal_cone_env_carrier (beal_segre_env g n (ring_carrier (R i))) /\
        k IN ixprod (ixnums 2) (ixnums n)
        ==> ixapp (ixprod (ixnums 2) (ixnums n)) c k IN
            group_carrier (ring_additive_group ((R:I->(idx)ring) i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ADDITIVE_GROUP; BEAL_SEGRE_ENV_CARRIER;
      TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_segre_inputs; BEAL_PC_WORLD_SEES_FINSET_SUP;
    BEAL_PC_WORLD_SEES_READ; BEAL_SEGRE_ENVS_RING; BEAL_SEGRE_TYPED_INPUT] THEN
  ASM_CASES_TAC
   `beal_pc_world_assigns (L:beal_series) W
      (\i. beal_segre_env g n (ring_carrier ((R:I->(idx)ring) i))) x` THEN
  ASM_SIMP_TAC[BEAL_SEGRE_FORALL_IX; BEAL_SEGRE_IX_PROJ; beal_segre_get;
    BEAL_SEGRE_DEC_PAIR]);;

let BEAL_SEGRE_ASSIGNS_IFF = prove
 (`!(L:beal_series) W g (n:num) (R:I->(idx)ring) x.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_pc_world L W /\ beal_segre_vector n R x
        ==> (beal_pc_world_assigns L W
               (\i. beal_segre_env g n (ring_carrier (R i))) x <=>
             !b (i:num).
                i < n
                ==> beal_pc_world_has W
                      (beal_pc_probe_tap L (beal_angle_side g b)
                         (\i. ring_additive_group (R i)) (vec 0))
                      (beal_segre_get n x (b,i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_groups (\i:I. ring_additive_group ((R:I->(idx)ring) i))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_groups; RING_ADDITIVE_GROUP;
                    ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  (* the assignment of a tuple, component by component; then both sides are  *)
  (* the typing and the position of the component beal_segre_get n x (b,i)   *)
  ASM_SIMP_TAC[beal_segre_env; BEAL_PC_WORLD_ASSIGNS_PI; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS; BEAL_CONE_ENV_ATOM; GSYM beal_segre_vector;
    BEAL_SEGRE_FORALL_IX; BEAL_SEGRE_IX_PROJ; GSYM BEAL_SEGRE_DEC_PAIR;
    GSYM beal_segre_get; BEAL_PC_WORLD_ASSIGNS_ATOM; BEAL_PC_WORLD_HAS_TAP;
    RING_ADDITIVE_GROUP; BEAL_SEGRE_GET]);;

(* ------------------------------------------------------------------------- *)
(* The reading of the outputs as a function of the probe.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_OUTPUTS_SUP = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) P Q.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) Q
        ==> beal_segre_outputs L g n R (beal_pc_probe_sup P Q) =
            beal_pc_read_sup (beal_segre_outputs L g n R P)
                             (beal_segre_outputs L g n R Q)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_segre_outputs; BEAL_PC_PROBE_READ_SUP;
    BEAL_SEGRE_ENVS_RING; RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF;
    BEAL_SEGRE_TYPED_OUTPUT; beal_pc_read_fsup; beal_pc_read_sup;
    FUN_EQ_THM] THEN
  SMT_TAC[]);;

let BEAL_SEGRE_OUTPUTS_LE = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) P Q.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) Q /\
        beal_pc_probe_le P Q
        ==> beal_pc_read_le (beal_segre_outputs L g n R P)
                            (beal_segre_outputs L g n R Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `k:num` (ISPECL
   [`L:beal_series`; `beal_angle_all g`;
    `\i:I. ring_additive_group ((R:I->(idx)ring) i)`;
    `\i:I. beal_segre_env g n (ring_carrier ((R:I->(idx)ring) i))`;
    `P:beal_probe`; `Q:beal_probe`;
    `\(i:I) x. beal_segre_coeff ((R:I->(idx)ring) i) n (beal_segre_dec n x) k`]
   BEAL_PC_PROBE_READ_MONO)) THEN
  ASM_SIMP_TAC[BEAL_SEGRE_ENVS_RING; RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF;
               BEAL_SEGRE_TYPED_OUTPUT] THEN
  REWRITE_TAC[beal_segre_outputs; beal_pc_read_le; beal_pc_read_fsup] THEN
  SMT_TAC[]);;

let BEAL_SEGRE_OUTPUTS_COST_LE = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) P Q.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) Q
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier (R i)))
                 (beal_segre_outputs L g n R P))
              (\i. beal_pc_read_cost L
                     (\i. beal_segre_env g n (ring_carrier (R i)))
                     (beal_segre_outputs L g n R Q) i +
                   &(2 * n - 1) *
                   beal_pc_probe_defect L (beal_angle_all g)
                     (\i. ring_additive_group (R i)) P Q i)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_READ_UB_COST THEN
  ASM_SIMP_TAC[BEAL_SEGRE_OUTPUTS] THEN
  (* the bound as a sum over the outputs, then BEAL_PC_READ_UB_FINSET_SUP *)
  REWRITE_TAC[beal_segre_outputs;
              GSYM(REWRITE_RULE[FINITE_NUMSEG_LT; CARD_NUMSEG_LT]
                    (ISPECL [`c:real`; `{k:num | k < 2 * n - 1}`]
                            SUM_CONST))] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN ASM_SIMP_TAC[ETA_AX;
    FINITE_NUMSEG_LT; BEAL_SEGRE_ENVS_RING; BEAL_PC_PROBE_READ;
    BEAL_PC_PROBE_READ_UB; RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF;
    BEAL_SEGRE_TYPED_OUTPUT]);;

(* ------------------------------------------------------------------------- *)
(* The reading of the inputs: the least reading, its cost.                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_SEGRE_INPUTS_TAP_ZERO = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring).
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i)))
        ==> beal_segre_inputs L g n R
              (\b. beal_pc_probe_tap L (beal_angle_side g b)
                     (\i. ring_additive_group (R i)) (vec 0)) =
            beal_pc_read_bot L (\i. beal_segre_env g n (ring_carrier (R i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`g:beal_angle`; `n:num`] o
    MATCH_MP BEAL_SEGRE_ENVS_RING) THEN
  ASM_SMT_TAC[BEAL_SEGRE_SIDES_TAP; BEAL_PC_READ_EXT; BEAL_SEGRE_INPUTS;
    BEAL_PC_READ_BOT; BEAL_SEGRE_VECTOR; BEAL_SEGRE_SEES_INPUTS;
    BEAL_SEGRE_ASSIGNS_IFF; BEAL_PC_WORLD_SEES_BOT]);;

(* The cost of the inputs; the sum is over the set of codes *)
let BEAL_SEGRE_INPUTS_COST = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) A.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_segre_sides L g R A
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier (R i)))
                 (beal_segre_inputs L g n R A))
              (\i. sum (ixprod (ixnums 2) (ixnums n))
                     (\k. beal_pc_probe_defect L
                            (beal_angle_side g (ixfst k = Ixn 1))
                            (\i. ring_additive_group (R i))
                            (A (ixfst k = Ixn 1))
                            (beal_pc_probe_tap L
                               (beal_angle_side g (ixfst k = Ixn 1))
                               (\i. ring_additive_group (R i)) (vec 0)) i))`,
  REWRITE_TAC[beal_segre_sides] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = ixprod (ixnums 2) (ixnums n)` THEN
  SUBGOAL_THEN `FINITE (K:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  ABBREV_TAC
   `AA = \(k:idx) (i:I). beal_cone_env_atom
           (beal_angle_side g (ixfst k = Ixn 1))
           (ring_carrier ((R:I->(idx)ring) i))` THEN
  ABBREV_TAC
   `FF = \k:idx. beal_pc_probe_read (L:beal_series)
           (beal_angle_side g (ixfst k = Ixn 1))
           (\i. ring_additive_group ((R:I->(idx)ring) i))
           ((AA:idx->I->beal_env) k)
           ((A:bool->beal_probe) (ixfst k = Ixn 1)) (\i x. x)` THEN
  SUBGOAL_THEN
   `(\i:I. beal_segre_env g n (ring_carrier ((R:I->(idx)ring) i))) =
    (\i. beal_cone_env_pi K (\j. (AA:idx->I->beal_env) j i))`
  ASSUME_TAC THENL
   [EXPAND_TAC "AA" THEN ASM_SIMP_TAC[beal_segre_env];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. beal_cone_env_pi K (\j. (AA:idx->I->beal_env) j i))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[BEAL_SEGRE_ENVS; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:idx. beal_pc_envs ((AA:idx->I->beal_env) k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "AA" THEN
    ASM_REWRITE_TAC[beal_pc_envs; BEAL_CONE_ENV_ATOM; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:idx. beal_pc_read (L:beal_series) ((AA:idx->I->beal_env) k)
                         ((FF:idx->beal_probe) k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  (* beal_segre_inputs is the tuple of the identity readings on the atoms *)
  SUBGOAL_THEN
   `beal_segre_inputs (L:beal_series) g n (R:I->(idx)ring) A =
    beal_pc_read_pi L K (AA:idx->I->beal_env) (FF:idx->beal_probe)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[beal_segre_inputs; beal_pc_read_pi; beal_pc_read_fsup;
      FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(!j:idx. j IN K ==> (P j <=> Q j))
      ==> ((!j. j IN K ==> P j) <=> (!j. j IN K ==> Q j))`) THEN
    X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `(AA:idx->I->beal_env) k`;
      `\i:I. beal_cone_env_pi K (\j. (AA:idx->I->beal_env) j i)`;
      `beal_angle_side g (ixfst (k:idx) = Ixn 1)`;
      `\i:I. ring_additive_group ((R:I->(idx)ring) i)`;
      `(A:bool->beal_probe) (ixfst (k:idx) = Ixn 1)`;
      `\(i:I) (x:idx). ixapp K x (k:idx)`;
      `\(i:I) (x:idx). x`] BEAL_PC_READ_COMAP_READ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "FF" THEN REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_READ_PI_APP];
      MATCH_MP_TAC BEAL_PC_READ_PI_LOCAL THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "AA" THEN
      SIMP_TAC[BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP];
      ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_CONE_ENV_TYPED_ATOM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN TRANS_TAC BEAL_ASYM_EQ_TRANS `\i:I. sum K (\j:idx.
    beal_pc_read_cost (L:beal_series) ((AA:idx->I->beal_env) j)
    ((FF:idx->beal_probe) j) i)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_PI_COST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_ASYM_EQ_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `beal_angle_side g (ixfst (k:idx) = Ixn 1)`;
    `\i:I. ring_additive_group ((R:I->(idx)ring) i)`;
    `(A:bool->beal_probe) (ixfst (k:idx) = Ixn 1)`]
   BEAL_PC_PROBE_COST_READ_ID) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  EXPAND_TAC "FF" THEN EXPAND_TAC "AA" THEN REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Supply of the coefficients from the left-right products.                  *)
(* ------------------------------------------------------------------------- *)

(* The common part of the proofs of BEAL_SEGRE_HAS_COEFF_DIFF and            *)
(* BEAL_SEGRE_HAS_COEFF: a world supplies a probe on the value whose         *)
(* components are the double sums over i, j < n of the terms q i j with      *)
(* i + j = k, if it supplies it on every such term (BEAL_PC_WORLD_HAS_SUM    *)
(* twice, BEAL_PC_WORLD_HAS_ZERO for the other terms)                        *)
let BEAL_SEGRE_READ_HAS_SUM2 = prove
 (`!(L:beal_series) W si (R:I->(idx)ring) P (n:num) (k:num)
     (q:num->num->beal_val).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_probe L si (\i. ring_additive_group (R i)) P /\
        (!(i:num) (j:num). i < n /\ j < n /\ i + j = k
                           ==> beal_pc_world_has W P (q i j))
        ==> beal_pc_world_has W P
              (\z w. ring_sum (R z) {i:num | i < n}
                       (\i. ring_sum (R z) {j:num | j < n}
                              (\j. if i + j = k then q i j z w
                                   else ring_0 (R z))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\(z:I) (w:beal_pc_samples).
        ring_sum ((R:I->(idx)ring) z) {i:num | i < n}
          (\i. ring_sum (R z) {j:num | j < n}
                 (\j. if i + j = k then (q:num->num->beal_val) i j z w
                      else ring_0 (R z)))) =
    beal_pc_val_sum (\i. ring_additive_group (R i)) {i:num | i < n}
      (\i. beal_pc_val_sum (\i. ring_additive_group (R i)) {j:num | j < n}
             (\j. if i + j = k then q i j
                  else beal_pc_val_zero (\i. ring_additive_group (R i))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pc_val_sum; beal_pc_val_zero; FUN_EQ_THM] THEN
    SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_NUMSEG_LT;
             RING_ADDITIVE_GROUP] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_SUM THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; BEAL_PC_WORLD_HAS_SUM;
    BEAL_PC_WORLD_HAS_ZERO]);;

(* Supply changes of the coefficients given supply of changes of all         *)
(* left-right products                                                       *)
let BEAL_SEGRE_HAS_COEFF_DIFF = prove
 (`!(L:beal_series) W g (n:num) (R:I->(idx)ring) P x y.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P /\
        beal_pc_world L W /\
        beal_segre_vector n R x /\ beal_segre_vector n R y /\
        (!(i:num) (j:num).
            i < n /\ j < n
            ==> beal_pc_world_has W P
                  (beal_pc_val_sub (\i. ring_additive_group (R i))
                     (\z w. ring_mul (R z) (beal_segre_get n x (F,i) z w)
                                           (beal_segre_get n x (T,j) z w))
                     (\z w. ring_mul (R z) (beal_segre_get n y (F,i) z w)
                                           (beal_segre_get n y (T,j) z w))))
        ==> !k:num. beal_pc_world_has W P
                      (beal_pc_val_sub (\i. ring_additive_group (R i))
                         (beal_segre_prod_coeff R n x k)
                         (beal_segre_prod_coeff R n y k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `beal_angle_all g`;
    `R:I->(idx)ring`; `P:beal_probe`; `n:num`; `k:num`;
    `\(i:num) (j:num).
        beal_pc_val_sub (\i:I. ring_additive_group ((R:I->(idx)ring) i))
          (\z w. ring_mul (R z) (beal_segre_get n (x:beal_val) (F,i) z w)
                                (beal_segre_get n x (T,j) z w))
          (\z w. ring_mul (R z) (beal_segre_get n (y:beal_val) (F,i) z w)
                                (beal_segre_get n y (T,j) z w))`]
   BEAL_SEGRE_READ_HAS_SUM2) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_pc_val_sub; beal_segre_prod_coeff; beal_segre_coeff;
              beal_segre_get; FUN_EQ_THM; RING_ADDITIVE_GROUP;
              GSYM ring_sub] THEN
  MAP_EVERY X_GEN_TAC [`z:I`; `w:beal_pc_samples`] THEN
  SUBGOAL_THEN
   `(!b (i:num). i < n ==> beal_segre_dec n ((x:beal_val) z w) (b,i) IN
                           ring_carrier ((R:I->(idx)ring) z)) /\
    (!b (i:num). i < n ==> beal_segre_dec n ((y:beal_val) z w) (b,i) IN
                           ring_carrier ((R:I->(idx)ring) z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SMT_TAC[BEAL_SEGRE_DEC_IN; beal_segre_vector;
     beal_pc_val];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; RING_SUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[RING_MUL; RING_0;
    RING_SUM_EQ; RING_SUB_REFL]);;

let BEAL_SEGRE_HAS_COEFF = prove
 (`!(L:beal_series) W g (n:num) (R:I->(idx)ring) P x.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P /\
        beal_pc_world L W /\ beal_segre_vector n R x /\
        (!(i:num) (j:num).
            i < n /\ j < n
            ==> beal_pc_world_has W P
                  (\z w. ring_mul (R z) (beal_segre_get n x (F,i) z w)
                                        (beal_segre_get n x (T,j) z w)))
        ==> !k:num. beal_pc_world_has W P (beal_segre_prod_coeff R n x k)`,
  ASM_SIMP_TAC[beal_segre_prod_coeff; beal_segre_coeff;
    BEAL_SEGRE_READ_HAS_SUM2; beal_segre_get]);;

let BEAL_SEGRE_OUTPUTS_LE_INPUTS = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) P A.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P /\
        beal_segre_sides L g R A /\
        (!W x y. beal_pc_world_has W (A F) x /\ beal_pc_world_has W (A T) y
                 ==> beal_pc_world_has W P
                       (\z w. ring_mul (R z) (x z w) (y z w)))
        ==> beal_pc_read_le (beal_segre_outputs L g n R P)
                            (beal_segre_inputs L g n R A)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  BEAL_PC_NORMAL_TAC[BEAL_SEGRE_INPUTS; GSYM BEAL_SEGRE_VECTOR] THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_SEES_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_SEGRE_SEES_OUTPUTS] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_HAS_COEFF) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
    SIMP_TAC[]]);;

let BEAL_SEGRE_INPUTS_UB = prove
 (`!(L:beal_series) g (n:num) (R:I->(idx)ring) A.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_segre_sides L g R A
        ==> beal_pc_read_ub L (\i. beal_segre_env g n (ring_carrier (R i)))
              (beal_segre_inputs L g n R A)
              (beal_pc_read_bot L
                 (\i. beal_segre_env g n (ring_carrier (R i))))
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier (R i)))
                 (beal_segre_inputs L g n R A))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_INPUTS_COST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC I [MATCH_MP BEAL_PC_READ_UB_CONGR th]) THEN
  ASM_SIMP_TAC[GSYM BEAL_SEGRE_INPUTS_TAP_ZERO; beal_segre_inputs] THEN
  MP_TAC(ISPECL [`L:beal_series`; `g:beal_angle`; `R:I->(idx)ring`;
                 `(vec 0):real^2`] BEAL_SEGRE_SIDES_TAP) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_segre_sides]) THEN
  ASM_REWRITE_TAC[beal_segre_sides] THEN DISCH_TAC THEN
  (* BEAL_PC_READ_UB_FINSET_SUP over the codes, BEAL_PC_PROBE_READ_UB *)
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN ASM_SIMP_TAC[ETA_AX;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_SEGRE_ENVS_RING;
    AND_FORALL_THM; TAUT `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_READ; BEAL_PC_PROBE_READ_UB; BEAL_SEGRE_ENVS_RING;
               BEAL_SEGRE_TYPED_INPUT; RING_ADDITIVE_GROUP;
                 BEAL_SEGRE_ENV_CARRIER; TR_BASIC_IXAPP_IN_IXPI;
                 TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS]);;

type_invention_error := false;;
