(* ========================================================================= *)
(* Upper unitriangular matrices over a commutative ring: the group they form *)
(* under matrix multiplication, construction from the entries strictly above *)
(* the diagonal, entrywise images under ring homomorphisms                   *)
(* (oai_linear_algebra_unitriangular_map) and the dilations                  *)
(* oai_linear_algebra_unitriangular_scale r n c, which multiply entry i j by *)
(* c to the power j - i.                                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The unitriangular matrices are the set                                  *)
(*   oai_linear_algebra_unitriangular r n of matrices of Library/rmatrix.ml  *)
(*   over the index set of the numbers below n (0-based) with diagonal 1 and *)
(*   zeros below the diagonal. Equality of two elements is                   *)
(*   OAI_LINEAR_ALGEBRA_UNITRIANGULAR_EXT (or RMATRIX_EQ).                   *)
(* - The group is oai_linear_algebra_unitriangular_group r n, a subgroup of  *)
(*   rmatrix_general_linear_group; by OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP *)
(*   its carrier is the set above, its identity rmatrix_1, its product       *)
(*   rmatrix_mul and its inverse rmatrix_inv.                                *)
(* - The construction from the upper entries is                              *)
(*   oai_linear_algebra_unitriangular_of_upper r n f: f is any num->num->A   *)
(*   and only its entries f i j with i < j < n are used; the membership      *)
(*   needs those entries in the carrier                                      *)
(*   (OAI_LINEAR_ALGEBRA_UNITRIANGULAR_OF_UPPER). An element is determined   *)
(*   by its entries above the diagonal                                       *)
(*   (OAI_LINEAR_ALGEBRA_UNITRIANGULAR_EXT_LT).                              *)
(* - The image under f is oai_linear_algebra_unitriangular_map f n, the      *)
(*   entrywise image rmatrix_map f; it is a group_homomorphism between the   *)
(*   groups, for ring_homomorphism(r,r') f                                   *)
(*   (OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP). Likewise the dilation by c is a *)
(*   group endomorphism for any c in the carrier, with no unit hypothesis    *)
(*   (OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE).                               *)
(* Priority: prioritize_num, the indices are numbers.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The set, the group and extensionality.                                    *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_unitriangular = new_definition
 `oai_linear_algebra_unitriangular (r:A ring) n =
        {a:num->num->A | a IN rmatrix r {i | i < n} {i | i < n} /\
                         (!i. i < n ==> a i i = ring_1 r) /\
                         (!i j. j < i /\ i < n ==> a i j = ring_0 r)}`;;

let oai_linear_algebra_unitriangular_group = new_definition
 `oai_linear_algebra_unitriangular_group (r:A ring) n =
        subgroup_generated (rmatrix_general_linear_group r {i | i < n})
                           (oai_linear_algebra_unitriangular r n)`;;

(* Helpers: entries, closure of the set under products, inverses (through *)
(* cofactors: the determinant is 1) and the identity; it is a subgroup of *)
(* the general linear group. *)

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ENTRY = prove
 (`!(r:A ring) n x i j.
        x IN oai_linear_algebra_unitriangular r n /\ i < n /\ j < n
        ==> x i j IN ring_carrier r`,
  REWRITE_TAC[oai_linear_algebra_unitriangular; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RMATRIX_ENTRY]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MUL_CLOSED = prove
 (`!(r:A ring) n x y.
        x IN oai_linear_algebra_unitriangular r n /\
        y IN oai_linear_algebra_unitriangular r n
        ==> rmatrix_mul r {i | i < n} {i | i < n} {i | i < n} x y IN
            oai_linear_algebra_unitriangular r n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i j. i < n /\ j < n ==> (x:num->num->A) i j IN ring_carrier r) /\
    (!i j. i < n /\ j < n ==> (y:num->num->A) i j IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ENTRY]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[oai_linear_algebra_unitriangular; IN_ELIM_THM]) THEN
  REWRITE_TAC[oai_linear_algebra_unitriangular; IN_ELIM_THM; RMATRIX_MUL] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_ELIM_THM] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r {k | k < n}
        (\k. if k = i then ring_1 r else ring_0 (r:A ring))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO;
       RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_1]];
    SUBGOAL_THEN `j < n:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_SUM_EQ_0; RING_MUL_LZERO; RING_MUL_RZERO]]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_DET = prove
 (`!(r:A ring) n x.
        x IN oai_linear_algebra_unitriangular r n
        ==> ring_det r {i | i < n} x = ring_1 r`,
  ASM_SIMP_TAC[oai_linear_algebra_unitriangular; IN_ELIM_THM;
    RING_DET_UPPERTRIANGULAR; FINITE_NUMSEG_LT; RING_PRODUCT_EQ_1]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_INV_CLOSED = prove
 (`!(r:A ring) n x.
        x IN oai_linear_algebra_unitriangular r n
        ==> rmatrix_inv r {i | i < n} x IN
            oai_linear_algebra_unitriangular r n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP OAI_LINEAR_ALGEBRA_UNITRIANGULAR_DET) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[oai_linear_algebra_unitriangular; IN_ELIM_THM]) THEN
  REWRITE_TAC[oai_linear_algebra_unitriangular; IN_ELIM_THM; RMATRIX_INV] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `j < n /\ ~(j:num = i)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC]] THEN
  ASM_SIMP_TAC[RMATRIX_INV_COMPONENT; IN_ELIM_THM; RING_INV_1; RING_MUL_LID;
               RING_COFACTOR] THEN
  REWRITE_TAC[ring_cofactor] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_UPPERTRIANGULAR o
    lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  (ANTS_TAC THENL
    [ASM_SMT_TAC[];
     DISCH_THEN SUBST1_TAC]) THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ_1];
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ONE_CLOSED = prove
 (`!(r:A ring) n.
        rmatrix_1 r {i | i < n} IN oai_linear_algebra_unitriangular r n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[oai_linear_algebra_unitriangular; IN_ELIM_THM; RMATRIX_1] THEN
  ASM_SMT_TAC[RMATRIX_1_COMPONENT]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SUBGROUP = prove
 (`!(r:A ring) n.
        oai_linear_algebra_unitriangular r n subgroup_of
        rmatrix_general_linear_group r {i | i < n}`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[subgroup_of; RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT; SUBSET;
    IN_ELIM_THM; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ONE_CLOSED;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_INV_CLOSED;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MUL_CLOSED] THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_DET; RING_UNIT_1;
    oai_linear_algebra_unitriangular; IN_ELIM_THM]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP = prove
 (`!(r:A ring) n.
        group_carrier(oai_linear_algebra_unitriangular_group r n) =
          oai_linear_algebra_unitriangular r n /\
        group_id(oai_linear_algebra_unitriangular_group r n) =
          rmatrix_1 r {i | i < n} /\
        group_inv(oai_linear_algebra_unitriangular_group r n) =
          rmatrix_inv r {i | i < n} /\
        group_mul(oai_linear_algebra_unitriangular_group r n) =
          rmatrix_mul r {i | i < n} {i | i < n} {i | i < n}`,
  ASM_SMT_TAC[oai_linear_algebra_unitriangular_group;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SUBGROUP; SUBGROUP_GENERATED;
    RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_EXT = prove
 (`!(r:A ring) n x y.
        x IN oai_linear_algebra_unitriangular r n /\
        y IN oai_linear_algebra_unitriangular r n /\
        (!i j. i < n /\ j < n ==> x i j = y i j)
        ==> x = y`,
  REWRITE_TAC[oai_linear_algebra_unitriangular; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RMATRIX_EQ]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_EXT_LT = prove
 (`!(r:A ring) n x y.
        x IN oai_linear_algebra_unitriangular r n /\
        y IN oai_linear_algebra_unitriangular r n /\
        (!i j. i < j /\ j < n ==> x i j = y i j)
        ==> x = y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC OAI_LINEAR_ALGEBRA_UNITRIANGULAR_EXT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[oai_linear_algebra_unitriangular; IN_ELIM_THM]) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Construction from the upper entries.                                      *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_unitriangular_of_upper = new_definition
 `oai_linear_algebra_unitriangular_of_upper (r:A ring) n (f:num->num->A) =
        RESTRICTION {i | i < n} (\i. RESTRICTION {j | j < n}
          (\j. if i < j then f i j
               else if i = j then ring_1 r else ring_0 r))`;;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_OF_UPPER = prove
 (`!(r:A ring) n (f:num->num->A).
        (!i j. i < j /\ j < n ==> f i j IN ring_carrier r)
        ==> oai_linear_algebra_unitriangular_of_upper r n f IN
            oai_linear_algebra_unitriangular r n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_linear_algebra_unitriangular;
              oai_linear_algebra_unitriangular_of_upper; IN_ELIM_THM;
              RMATRIX_RESTRICTION] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_1; RING_0];
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; LT_REFL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `j < n /\ ~(i < j) /\ ~(i:num = j)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]]]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_OF_UPPER_APPLY = prove
 (`!(r:A ring) n (f:num->num->A) i j.
        i < j /\ j < n
        ==> oai_linear_algebra_unitriangular_of_upper r n f i j = f i j`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `i < n:num` ASSUME_TAC THENL
   [ASM_ARITH_TAC;
    ASM_REWRITE_TAC[oai_linear_algebra_unitriangular_of_upper; RESTRICTION;
                    IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Identity and product.                                                     *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ONE_APPLY = prove
 (`!(r:A ring) n i j.
        i < n /\ j < n
        ==> group_id(oai_linear_algebra_unitriangular_group r n) i j =
            if i = j then ring_1 r else ring_0 r`,
  SIMP_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP; RMATRIX_1_COMPONENT;
           IN_ELIM_THM]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ONE_APPLY_NE = prove
 (`!(r:A ring) n i j.
        i < n /\ j < n /\ ~(i = j)
        ==> group_id(oai_linear_algebra_unitriangular_group r n) i j =
            ring_0 r`,
  SIMP_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ONE_APPLY]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MUL_APPLY = prove
 (`!(r:A ring) n x y i j.
        i < n /\ j < n
        ==> group_mul(oai_linear_algebra_unitriangular_group r n) x y i j =
            ring_sum r {k | k < n} (\k. ring_mul r (x i k) (y k j))`,
  SIMP_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP; RMATRIX_MUL_COMPONENT;
           IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Entrywise images under ring homomorphisms.                                *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_unitriangular_map = new_definition
 `oai_linear_algebra_unitriangular_map (f:A->B) n (x:num->num->A) =
        rmatrix_map f {i | i < n} {i | i < n} x`;;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP = prove
 (`!(r:A ring) (r':B ring) f n.
        ring_homomorphism(r,r') f
        ==> group_homomorphism
              (oai_linear_algebra_unitriangular_group r n,
               oai_linear_algebra_unitriangular_group r' n)
              (oai_linear_algebra_unitriangular_map f n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP; SUBSET;
    FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:num->num->A` THEN
    REWRITE_TAC[oai_linear_algebra_unitriangular; IN_ELIM_THM;
                oai_linear_algebra_unitriangular_map] THEN
    ASM_SMT_TAC[RMATRIX_MAP; RING_HOMOMORPHISM_IN_CARRIER; RMATRIX_MAP_COMPONENT;
      RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0];
    ASM_SIMP_TAC[oai_linear_algebra_unitriangular; IN_ELIM_THM;
      oai_linear_algebra_unitriangular_map; RMATRIX_MAP_MUL; FINITE_NUMSEG_LT]]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP_APPLY = prove
 (`!(f:A->B) n x i j.
        i < n /\ j < n
        ==> oai_linear_algebra_unitriangular_map f n x i j = f(x i j)`,
  SIMP_TAC[oai_linear_algebra_unitriangular_map; RMATRIX_MAP_COMPONENT;
           IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Dilations.                                                                *)
(* ------------------------------------------------------------------------- *)

let oai_linear_algebra_unitriangular_scale = new_definition
 `oai_linear_algebra_unitriangular_scale (r:A ring) n (c:A) (x:num->num->A) =
        RESTRICTION {i | i < n} (\i. RESTRICTION {j | j < n}
          (\j. ring_mul r (ring_pow r c (j - i)) (x i j)))`;;

(* Helpers: dilations preserve the set and products. *)

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_CLOSED = prove
 (`!(r:A ring) n c x.
        c IN ring_carrier r /\ x IN oai_linear_algebra_unitriangular r n
        ==> oai_linear_algebra_unitriangular_scale r n c x IN
            oai_linear_algebra_unitriangular r n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n ==> (x:num->num->A) i j IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ENTRY]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[oai_linear_algebra_unitriangular; IN_ELIM_THM]) THEN
  REWRITE_TAC[oai_linear_algebra_unitriangular;
              oai_linear_algebra_unitriangular_scale; IN_ELIM_THM;
              RMATRIX_RESTRICTION] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW];
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; SUB_REFL; RING_POW_0; RING_MUL_LID;
      RING_1];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `j < n:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_MUL_RZERO; RING_POW]]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_MUL_HOM = prove
 (`!(r:A ring) n c x y.
        c IN ring_carrier r /\
        x IN oai_linear_algebra_unitriangular r n /\
        y IN oai_linear_algebra_unitriangular r n
        ==> oai_linear_algebra_unitriangular_scale r n c
              (rmatrix_mul r {i | i < n} {i | i < n} {i | i < n} x y) =
            rmatrix_mul r {i | i < n} {i | i < n} {i | i < n}
              (oai_linear_algebra_unitriangular_scale r n c x)
              (oai_linear_algebra_unitriangular_scale r n c y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i j. i < n /\ j < n ==> (x:num->num->A) i j IN ring_carrier r) /\
    (!i j. i < n /\ j < n ==> (y:num->num->A) i j IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ENTRY]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[oai_linear_algebra_unitriangular; IN_ELIM_THM]) THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `{i:num | i < n}`; `{i:num | i < n}`] THEN
  REWRITE_TAC[RMATRIX_MUL] THEN CONJ_TAC THENL
   [REWRITE_TAC[oai_linear_algebra_unitriangular_scale; RMATRIX_RESTRICTION] THEN
    ASM_MESON_TAC[RING_MUL; RING_POW; RMATRIX_ENTRY; RMATRIX_MUL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_ELIM_THM;
               oai_linear_algebra_unitriangular_scale; RESTRICTION] THEN
  MP_TAC(ISPECL [`r:A ring`;
    `\k. ring_mul r ((x:num->num->A) i k) ((y:num->num->A) k j)`;
    `ring_pow r (c:A) (j - i)`; `{k:num | k < n}`] RING_SUM_LMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `k < i:num` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_POW; RING_MUL];
    ALL_TAC] THEN
  ASM_CASES_TAC `j < k:num` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `j - i = (k - i) + (j - k):num` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE = prove
 (`!(r:A ring) n c.
        c IN ring_carrier r
        ==> group_homomorphism
              (oai_linear_algebra_unitriangular_group r n,
               oai_linear_algebra_unitriangular_group r n)
              (oai_linear_algebra_unitriangular_scale r n c)`,
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP; SUBSET;
    FORALL_IN_IMAGE; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_CLOSED;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_MUL_HOM]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_APPLY = prove
 (`!(r:A ring) n c x i j.
        i < n /\ j < n
        ==> oai_linear_algebra_unitriangular_scale r n c x i j =
            ring_mul r (ring_pow r c (j - i)) (x i j)`,
  SIMP_TAC[oai_linear_algebra_unitriangular_scale; RESTRICTION; IN_ELIM_THM]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_ONE = prove
 (`!(r:A ring) n x.
        x IN oai_linear_algebra_unitriangular r n
        ==> oai_linear_algebra_unitriangular_scale r n (ring_1 r) x = x`,
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_EXT;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_CLOSED; RING_1;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_APPLY; RING_POW_ONE; RING_MUL_LID;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ENTRY]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_ZERO = prove
 (`!(r:A ring) n x.
        x IN oai_linear_algebra_unitriangular r n
        ==> oai_linear_algebra_unitriangular_scale r n (ring_0 r) x =
            rmatrix_1 r {i | i < n}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n ==> (x:num->num->A) i j IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ENTRY]; ALL_TAC] THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_UNITRIANGULAR_EXT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `n:num`] THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_CLOSED; RING_0;
               OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ONE_CLOSED] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[oai_linear_algebra_unitriangular; IN_ELIM_THM]) THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_APPLY; RMATRIX_1_COMPONENT;
    RING_POW_ZERO; SUB_REFL; RING_MUL_LID; RING_MUL_LZERO]);;

let OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP_SCALE = prove
 (`!(r:A ring) (r':B ring) f n c x.
        ring_homomorphism(r,r') f /\ c IN ring_carrier r /\
        x IN oai_linear_algebra_unitriangular r n
        ==> oai_linear_algebra_unitriangular_map f n
              (oai_linear_algebra_unitriangular_scale r n c x) =
            oai_linear_algebra_unitriangular_scale r' n (f c)
              (oai_linear_algebra_unitriangular_map f n x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_linear_algebra_unitriangular_map;
    oai_linear_algebra_unitriangular_scale; rmatrix_map; RMATRIX_RESTRICTION_EQ;
    IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW;
      OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ENTRY]));;
