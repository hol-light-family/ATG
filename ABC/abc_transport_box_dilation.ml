(* ========================================================================= *)
(* Carnot dilation and growth. To estimate relative displacements in a mask  *)
(* box, the group's dilation with parameter exp(-L) is applied to the        *)
(* integral masks; then ordinary matrix product estimates suffice, and       *)
(* products of many dilated factors (up to the word length) have polynomial  *)
(* growth (TR_MATRIX_ENTRY_NORM_PROD_LE of                                   *)
(* Tensor/tr_shared_matrix_unitriangular_growth.ml).                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The groups of the integral and of the real masks are                    *)
(*   abc_decoder_g s integer_ring and abc_decoder_g s real_ring; their       *)
(*   elements are matrices num->num->int and num->num->real over the         *)
(*   indices below s + 1 (ABC/abc_decoder_group_defs.ml). Real matrices are  *)
(*   num->num->real on that index set; products are rmatrix_mul real_ring,   *)
(*   1 is rmatrix_1 real_ring and A - B is rmatrix_sub real_ring over the    *)
(*   index set (as in Tensor/tr_matrix_approx_basic.ml).                     *)
(* - abc_transport_box_aux_dil s L g is the scale by exp(-L) of the          *)
(*   entrywise image of g in the reals                                       *)
(*   (oai_linear_algebra_unitriangular_scale and _map); it is a group        *)
(*   homomorphism from abc_decoder_g s integer_ring to                       *)
(*   abc_decoder_g s real_ring (ABC_TRANSPORT_BOX_AUX_DIL_HOMOMORPHISM).     *)
(* - abc_transport_box_aux_bound s A E: all entries of A are at most exp E   *)
(*   in absolute value; the size s is explicit.                              *)
(* - The power S^n of a set S of masks is abc_transport_box_aux_set_pow of   *)
(*   ABC/abc_transport_box_arithmetic.ml. ABC_TRANSPORT_BOX_AUX_BOUND_POW    *)
(*   is proved through products of lists                                     *)
(*   (ABC_TRANSPORT_BOX_AUX_SET_POW_LIST, ABC_TRANSPORT_BOX_AUX_DIL_ITLIST). *)
(* - That g is a mask is the hypothesis                                      *)
(*   g IN group_carrier(abc_decoder_g s integer_ring) where the proof needs  *)
(*   it.                                                                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_group_defs.ml";;
needs "ABC/abc_transport_box_arithmetic.ml";;
needs "Tensor/tr_shared_matrix_unitriangular_growth.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Dilation of integral masks.                                               *)
(* ------------------------------------------------------------------------- *)

let abc_transport_box_aux_dil = new_definition
 `abc_transport_box_aux_dil (s:num) (L:real) (g:num->num->int) =
        oai_linear_algebra_unitriangular_scale real_ring (s + 1) (exp(--L))
          (oai_linear_algebra_unitriangular_map real_of_int (s + 1) g)`;;

let ABC_TRANSPORT_BOX_AUX_DIL_HOMOMORPHISM = prove
 (`!s L. group_homomorphism
           (abc_decoder_g s integer_ring,abc_decoder_g s real_ring)
           (abc_transport_box_aux_dil s L)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `abc_transport_box_aux_dil s L =
    oai_linear_algebra_unitriangular_scale real_ring (s + 1) (exp(--L)) o
    oai_linear_algebra_unitriangular_map real_of_int (s + 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; abc_transport_box_aux_dil]; ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; abc_decoder_g;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP; REAL_RING_OF_INT;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE; REAL_RING_CLAUSES]);;

let ABC_TRANSPORT_BOX_AUX_DIL_ROOT = prove
 (`!s L g rt.
        rt IN abc_decoder_root s
        ==> abc_transport_box_aux_dil s L g (FST rt) (SND rt) =
            exp(--(&(abc_decoder_root_step rt) * L)) *
            real_of_int(abc_decoder_entry g rt)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_entry;
              abc_decoder_root_step] THEN
  MAP_EVERY X_GEN_TAC
   [`s:num`; `L:real`; `g:num->num->int`; `i:num`; `j:num`] THEN
  STRIP_TAC THEN REWRITE_TAC[abc_transport_box_aux_dil] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_SCALE_APPLY;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP_APPLY; REAL_FIELD_CLAUSES;
      REAL_EXP_N]);;

(* ------------------------------------------------------------------------- *)
(* Entrywise bounds in log scale.                                            *)
(* ------------------------------------------------------------------------- *)

let abc_transport_box_aux_bound = new_definition
 `abc_transport_box_aux_bound (s:num) (A:num->num->real) (E:real) <=>
        !i j. i < s + 1 /\ j < s + 1 ==> abs(A i j) <= exp E`;;

let ABC_TRANSPORT_BOX_AUX_BOUND_MONO = prove
 (`!s A E E'.
        abc_transport_box_aux_bound s A E /\ E <= E'
        ==> abc_transport_box_aux_bound s A E'`,
  REWRITE_TAC[abc_transport_box_aux_bound] THEN
  MESON_TAC[REAL_LE_TRANS; REAL_EXP_MONO_LE]);;

let ABC_TRANSPORT_BOX_AUX_BOUND_MUL = prove
 (`!s A B E E'.
        abc_transport_box_aux_bound s A E /\ abc_transport_box_aux_bound s B E'
        ==> abc_transport_box_aux_bound s
              (rmatrix_mul real_ring {i | i < s + 1} {i | i < s + 1}
                 {i | i < s + 1} A B)
              ((&s + E) + E')`,
  REWRITE_TAC[abc_transport_box_aux_bound] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_ELIM_THM; REAL_RING_SUM;
               REAL_RING_CLAUSES] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum {k | k < s + 1} (\k. exp E * exp E')` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN
     REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_MUL2];
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    ASM_SMT_TAC[REAL_EXP_ADD; REAL_MUL_ASSOC; REAL_LE_RMUL;
      REAL_EXP_LE_X]]);;

(* To bound deviation from the identity, bound the undilated entries.       *)

let ABC_TRANSPORT_BOX_AUX_DIL_IN = prove
 (`!s L g.
        g IN group_carrier(abc_decoder_g s integer_ring)
        ==> abc_transport_box_aux_dil s L g IN
            group_carrier(abc_decoder_g s real_ring)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_BOX_AUX_DIL_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]);;

let ABC_TRANSPORT_BOX_AUX_DIL_TRI = prove
 (`!s L g i j.
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        i < s + 1 /\ j < s + 1 /\ ~(i < j)
        ==> abc_transport_box_aux_dil s L g i j = if i = j then &1 else &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `L:real` o
    MATCH_MP ABC_TRANSPORT_BOX_AUX_DIL_IN) THEN
  REWRITE_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP;
              oai_linear_algebra_unitriangular; IN_ELIM_THM;
              REAL_RING_CLAUSES] THEN
  ASM_SMT_TAC[]);;

let ABC_TRANSPORT_BOX_AUX_EXP_UNSCALE = prove
 (`!a x E. x <= exp(E + a) ==> exp(--a) * x <= exp E`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(--a) * exp(E + a)` THEN ASM_SMT_TAC[REAL_LE_LMUL;
    REAL_EXP_POS_LE; REAL_EXP_ADD]);;

let ABC_TRANSPORT_BOX_AUX_BOUND_DIL_SUB = prove
 (`!s L E g.
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        (!rt. rt IN abc_decoder_root s
              ==> abs(real_of_int(abc_decoder_entry g rt)) <=
                  exp(E + &(abc_decoder_root_step rt) * L))
        ==> abc_transport_box_aux_bound s
              (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
                 (abc_transport_box_aux_dil s L g)
                 (rmatrix_1 real_ring {i | i < s + 1}))
              E`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_transport_box_aux_bound] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_SUB_COMPONENT; RMATRIX_1_COMPONENT; IN_ELIM_THM;
               REAL_FIELD_CLAUSES] THEN
  ASM_CASES_TAC `i:num < j` THENL
   [ASM_SIMP_TAC[LT_IMP_NE; REAL_SUB_RZERO] THEN
    MP_TAC(SPECL [`s:num`; `L:real`; `g:num->num->int`; `(i:num,j:num)`]
      ABC_TRANSPORT_BOX_AUX_DIL_ROOT) THEN
    ASM_SMT_TAC[IN_ABC_DECODER_ROOT; REAL_ABS_MUL; REAL_ABS_EXP;
      ABC_TRANSPORT_BOX_AUX_EXP_UNSCALE];
    ASM_SIMP_TAC[ABC_TRANSPORT_BOX_AUX_DIL_TRI; REAL_SUB_REFL; REAL_ABS_0;
                 REAL_EXP_POS_LE]]);;

let ABC_TRANSPORT_BOX_AUX_BOUND_OF_SUB = prove
 (`!s L E g.
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        abc_transport_box_aux_bound s
          (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
             (abc_transport_box_aux_dil s L g)
             (rmatrix_1 real_ring {i | i < s + 1}))
          E /\
        &0 <= E
        ==> abc_transport_box_aux_bound s (abc_transport_box_aux_dil s L g) E`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_box_aux_bound] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_SIMP_TAC[RMATRIX_SUB_COMPONENT; RMATRIX_1_COMPONENT; IN_ELIM_THM;
               REAL_FIELD_CLAUSES] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_DIL_TRI; REAL_EXP_LE_X]);;

let ABC_TRANSPORT_BOX_AUX_EXP_SCALE = prove
 (`!a x E. exp(--a) * x <= exp E ==> x <= exp(E + a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_EXP_ADD] THEN
  SUBGOAL_THEN `x = (exp(--a) * x) * exp a` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG] THEN MP_TAC(SPEC `a:real` REAL_EXP_POS_LT) THEN
    CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]]);;

let ABC_TRANSPORT_BOX_AUX_BOUND_ROOT_SUB = prove
 (`!s L E g g' rt.
        abc_transport_box_aux_bound s
          (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
             (abc_transport_box_aux_dil s L g)
             (abc_transport_box_aux_dil s L g'))
          E /\
        rt IN abc_decoder_root s
        ==> abs(real_of_int(abc_decoder_entry g rt - abc_decoder_entry g' rt))
            <= exp(E + &(abc_decoder_root_step rt) * L)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT] THEN
  MAP_EVERY X_GEN_TAC
   [`s:num`; `L:real`; `E:real`; `g:num->num->int`; `g':num->num->int`;
    `i:num`; `j:num`] THEN
  REWRITE_TAC[abc_transport_box_aux_bound] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_SIMP_TAC[RMATRIX_SUB_COMPONENT; IN_ELIM_THM; REAL_FIELD_CLAUSES] THEN
  MP_TAC(SPECL [`s:num`; `L:real`; `g:num->num->int`; `(i:num,j:num)`]
    ABC_TRANSPORT_BOX_AUX_DIL_ROOT) THEN
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_DIL_ROOT; IN_ABC_DECODER_ROOT;
    ABC_TRANSPORT_BOX_AUX_EXP_SCALE]);;

(* Conjugation of a small element by a moderately large one. *)

let ABC_TRANSPORT_BOX_AUX_DIL_RMATRIX = prove
 (`!s L g.
        g IN group_carrier(abc_decoder_g s integer_ring)
        ==> abc_transport_box_aux_dil s L g IN
            rmatrix real_ring {i | i < s + 1} {i | i < s + 1}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `L:real` o
    MATCH_MP ABC_TRANSPORT_BOX_AUX_DIL_IN) THEN
  SIMP_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP;
           oai_linear_algebra_unitriangular; IN_ELIM_THM]);;

let ABC_TRANSPORT_BOX_AUX_DIL_MUL = prove
 (`!s L x y.
        x IN group_carrier(abc_decoder_g s integer_ring) /\
        y IN group_carrier(abc_decoder_g s integer_ring)
        ==> abc_transport_box_aux_dil s L
              (group_mul (abc_decoder_g s integer_ring) x y) =
            rmatrix_mul real_ring {i | i < s + 1} {i | i < s + 1}
              {i | i < s + 1}
              (abc_transport_box_aux_dil s L x)
              (abc_transport_box_aux_dil s L y)`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_DIL_HOMOMORPHISM; GROUP_HOMOMORPHISM;
    abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP]);;

let ABC_TRANSPORT_BOX_AUX_DIL_ID = prove
 (`!s L. abc_transport_box_aux_dil s L
           (group_id(abc_decoder_g s integer_ring)) =
         rmatrix_1 real_ring {i | i < s + 1}`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_DIL_HOMOMORPHISM; GROUP_HOMOMORPHISM_OF_ID;
    abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP]);;

let ABC_TRANSPORT_BOX_AUX_SUB_RDISTRIB = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) (a:K->L->A) a'
    (b:L->M->A).
        FINITE t /\ a IN rmatrix r s t /\ a' IN rmatrix r s t /\
        b IN rmatrix r t u
        ==> rmatrix_mul r s t u (rmatrix_sub r s t a a') b =
            rmatrix_sub r s u (rmatrix_mul r s t u a b)
                              (rmatrix_mul r s t u a' b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_SUB_ADD_NEG; RMATRIX_ADD_RDISTRIB;
    RMATRIX_NEG; RMATRIX_MUL_LNEG]);;

let ABC_TRANSPORT_BOX_AUX_SUB_LDISTRIB = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) (a:K->L->A)
    (b:L->M->A) b'.
        FINITE t /\ a IN rmatrix r s t /\ b IN rmatrix r t u /\
        b' IN rmatrix r t u
        ==> rmatrix_mul r s t u a (rmatrix_sub r t u b b') =
            rmatrix_sub r s u (rmatrix_mul r s t u a b)
                              (rmatrix_mul r s t u a b')`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_SUB_ADD_NEG; RMATRIX_ADD_LDISTRIB;
    RMATRIX_NEG; RMATRIX_MUL_RNEG]);;

let ABC_TRANSPORT_BOX_AUX_SUB_ONE_MUL = prove
 (`!(r:A ring) (s:K->bool) (a:K->K->A) b.
        FINITE s /\ a IN rmatrix r s s /\ b IN rmatrix r s s
        ==> rmatrix_sub r s s (rmatrix_mul r s s s a b) b =
            rmatrix_mul r s s s (rmatrix_sub r s s a (rmatrix_1 r s)) b /\
            rmatrix_sub r s s (rmatrix_mul r s s s b a) b =
            rmatrix_mul r s s s b (rmatrix_sub r s s a (rmatrix_1 r s))`,
  SIMP_TAC[ABC_TRANSPORT_BOX_AUX_SUB_RDISTRIB; RMATRIX_1; RMATRIX_MUL_LID;
    ABC_TRANSPORT_BOX_AUX_SUB_LDISTRIB; RMATRIX_MUL_RID]);;

let ABC_TRANSPORT_BOX_AUX_BOUND_CONJ = prove
 (`!s L d g z.
        abc_transport_box_aux_scales s L d /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        z IN group_carrier(abc_decoder_g s integer_ring) /\
        abc_transport_box_aux_bound s
          (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
             (abc_transport_box_aux_dil s L z)
             (rmatrix_1 real_ring {i | i < s + 1}))
          (--L + L / &4) /\
        abc_transport_box_aux_bound s (abc_transport_box_aux_dil s L g)
          (L / &4) /\
        abc_transport_box_aux_bound s
          (abc_transport_box_aux_dil s L
             (group_inv (abc_decoder_g s integer_ring) g))
          (L / &4)
        ==> abc_transport_box_aux_bound s
              (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
                 (abc_transport_box_aux_dil s L
                    (group_mul (abc_decoder_g s integer_ring)
                       (group_mul (abc_decoder_g s integer_ring) g z)
                       (group_inv (abc_decoder_g s integer_ring) g)))
                 (rmatrix_1 real_ring {i | i < s + 1}))
              (--d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
      (abc_transport_box_aux_dil s L
         (group_mul (abc_decoder_g s integer_ring)
            (group_mul (abc_decoder_g s integer_ring) g z)
            (group_inv (abc_decoder_g s integer_ring) g)))
      (rmatrix_1 real_ring {i | i < s + 1}) =
    rmatrix_mul real_ring {i | i < s + 1} {i | i < s + 1} {i | i < s + 1}
      (rmatrix_mul real_ring {i | i < s + 1} {i | i < s + 1}
         {i | i < s + 1}
         (abc_transport_box_aux_dil s L g)
         (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
            (abc_transport_box_aux_dil s L z)
            (rmatrix_1 real_ring {i | i < s + 1})))
      (abc_transport_box_aux_dil s L
         (group_inv (abc_decoder_g s integer_ring) g))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ABC_TRANSPORT_BOX_AUX_SUB_LDISTRIB; FINITE_NUMSEG_LT;
      ABC_TRANSPORT_BOX_AUX_DIL_RMATRIX; RMATRIX_1; RMATRIX_MUL_RID;
      GSYM ABC_TRANSPORT_BOX_AUX_DIL_MUL; ABC_TRANSPORT_BOX_AUX_SUB_RDISTRIB;
      GROUP_MUL_RINV; ABC_TRANSPORT_BOX_AUX_DIL_ID; GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BOUND_MONO THEN
  EXISTS_TAC `(&s + (&s + L / &4) + --L + L / &4) + L / &4` THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_AUX_SCALES_CONJ_BUDGET] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BOUND_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BOUND_MUL THEN ASM_REWRITE_TAC[]);;

(* Growth bound for the words used (powers of a set of masks). *)

let ABC_TRANSPORT_BOX_AUX_SET_POW_LIST = prove
 (`!(grp:G group) S n g.
        g IN abc_transport_box_aux_set_pow grp S n
        ==> ?l. LENGTH l = n /\ ALL (\x. x IN S) l /\
                g = ITLIST (group_mul grp) l (group_id grp)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[abc_transport_box_aux_set_pow; IN_SING] THENL
   [ASM_SMT_TAC[LENGTH; ALL; ITLIST];
    REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:G`) THEN ASM_SMT_TAC[LENGTH; ALL;
      ITLIST]]);;

let ABC_TRANSPORT_BOX_AUX_DIL_ITLIST = prove
 (`!s L l.
        ALL (\x. x IN group_carrier(abc_decoder_g s integer_ring)) l
        ==> ITLIST (group_mul (abc_decoder_g s integer_ring)) l
              (group_id(abc_decoder_g s integer_ring)) IN
            group_carrier(abc_decoder_g s integer_ring) /\
            abc_transport_box_aux_dil s L
              (ITLIST (group_mul (abc_decoder_g s integer_ring)) l
                 (group_id(abc_decoder_g s integer_ring))) =
            ITLIST (rmatrix_mul real_ring {i | i < s + 1} {i | i < s + 1}
                      {i | i < s + 1})
              (MAP (abc_transport_box_aux_dil s L) l)
              (rmatrix_1 real_ring {i | i < s + 1})`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[ALL; ITLIST; MAP; GROUP_ID; ABC_TRANSPORT_BOX_AUX_DIL_ID;
    ABC_TRANSPORT_BOX_AUX_DIL_MUL; GROUP_MUL]);;

let ABC_TRANSPORT_BOX_AUX_BOUND_POW = prove
 (`!s L d S n g.
        abc_transport_box_aux_scales s L d /\
        S SUBSET group_carrier(abc_decoder_g s integer_ring) /\
        (!x. x IN S
             ==> abc_transport_box_aux_bound s
                   (abc_transport_box_aux_dil s L x) (&1 + d)) /\
        &n <= exp(&s pow 2) /\
        g IN abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring) S n
        ==> abc_transport_box_aux_bound s (abc_transport_box_aux_dil s L g)
              (L / &4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ABC_TRANSPORT_BOX_AUX_SET_POW_LIST) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(num->num->int)list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ALL (\x. x IN group_carrier(abc_decoder_g s integer_ring)) l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALL_IMP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_AUX_DIL_ITLIST;
    abc_transport_box_aux_bound] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`real_ring`; `abs:real->real`; `{i | i < s + 1}`; `\i j:num. i < j`;
    `MAP (abc_transport_box_aux_dil s L) l`; `exp(&1 + d)`;
    `i:num`; `j:num`] TR_MATRIX_ENTRY_NORM_PROD_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_RING_CLAUSES;
                    REAL_ABS_POS; REAL_ABS_NUM; REAL_ABS_TRIANGLE;
                    REAL_ABS_MUL; REAL_LE_REFL; REAL_EXP_POS_LE; IN_UNIV] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[tr_matrix_block_order] THEN MESON_TAC[LT_REFL; LT_TRANS];
      ALL_TAC] THEN
    ASM_SMT_TAC[ALL_MAP; ALL_IMP; o_THM; tr_matrix_block_unitriangular;
      REAL_RING_CLAUSES; ABC_TRANSPORT_BOX_AUX_DIL_TRI;
      abc_transport_box_aux_bound];
    ALL_TAC] THEN
  REWRITE_TAC[LENGTH_MAP; CARD_NUMSEG_LT] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SMT_TAC[REAL_OF_NUM_ADD; ABC_TRANSPORT_BOX_AUX_SCALES_PREFIX_BUDGET]);;
