(* ========================================================================= *)
(* Tuples of isometries with entries in a stage subring (beal_deg_mixes,     *)
(* beal_deg_mixers), the block representation beal_deg_rep of a tuple of     *)
(* isometries is an isometry (BEAL_DEG_REP_ISO), and the quantitative span   *)
(* test for the block representations of the mixers (BEAL_DEG_REP_SPAN): a   *)
(* linear test on all beal_deg_rep k n u d G controls every matrix unit,     *)
(* with loss sum over i of 6 a d i - (n t + d i / t) log (v p).              *)
(*                                                                           *)
(*   beal_deg_mixes k v n u S G      G is a tuple of isometries with entries *)
(*                                   in S                                    *)
(*   beal_deg_mixers k v n u S       the set of these tuples                 *)
(* Theorems: BEAL_DEG_MIXES_MUL, BEAL_DEG_MAT_MEM, BEAL_DEG_REP_ISO,         *)
(* BEAL_DEG_MIXES_INVOLUTION, BEAL_DEG_HUB_ACTIONS, BEAL_DEG_DIAG_ACTION,    *)
(* BEAL_DEG_SELECT, BEAL_DEG_PICK, BEAL_DEG_REP_SPAN; BEAL_DEG_IN_MIXERS     *)
(* (membership of the set of the mixers).                                    *)
(*                                                                           *)
(* Encoding (that of Beal/beal_degree_action.ml and                          *)
(* Beal/beal_degree_singular_values.ml for matrices; of                      *)
(* Beal/beal_degree_interpolation.ml for subrings).                          *)
(* - The field with its absolute value is k:A ring with field k and          *)
(*   v:A->real with absolute_value k v; that v is nonarchimedean is          *)
(*   nonarchimedean_absolute_value k v (it contains absolute_value k v).     *)
(*   A subring is S:A->bool with S subring_of k.                             *)
(* - The index set of the tuples is a set u:I->bool (with FINITE u in        *)
(*   BEAL_DEG_REP_ISO and in the span test); the indices of the matrices are *)
(*   {j | j < n}; d is d:I->num.                                             *)
(* - A tuple of invertible matrices is G:I->num->num->A, used at the indices *)
(*   in u only and not normalized outside u (as the argument of              *)
(*   beal_deg_rep). The pointwise product of G and H is                      *)
(*   \i. rmatrix_mul k {j | j < n} {j | j < n} {j | j < n} (G i) (H i).      *)
(* - beal_deg_mixes k v n u S G contains the typing of the tuple: for        *)
(*   i IN u, G i is in                                                       *)
(*   group_carrier (rmatrix_general_linear_group k {j | j < n}), it is an    *)
(*   isometry (beal_deg_iso) and its entries G i a b, a b < n, are in S. The *)
(*   mixers are the set                                                      *)
(*   beal_deg_mixers k v n u S = {G | beal_deg_mixes k v n u S G}, which is  *)
(*   the index set gs of the family \G. beal_deg_rep k n u d G in            *)
(*   beal_deg_span_test (Beal/beal_degree_determinant.ml); a quantifier over *)
(*   the mixers is over the members of the set. Tuples that differ outside u *)
(*   only are different members of the set; this does not matter for an      *)
(*   index set of a family.                                                  *)
(* - The keys are beal_deg_keys n u d (codes in idx); functions on the keys  *)
(*   are c:idx->A, z:idx->idx->A with values in the carrier on the keys;     *)
(*   sums over the keys are ring_sum k (beal_deg_keys n u d); the diagonal   *)
(*   matrix of w is rmatrix_diagonal k (keys) w.                             *)
(* - The standing hypotheses of the span test are                            *)
(*   !x. x IN S ==> v x <= &1 and &0 < a /\ ?w. w IN S /\ v w = exp(--a)     *)
(*   (the form of BEAL_DEG_INTERPOLATE); the real sum over i of d i is       *)
(*   sum u (\i. &(d i)).                                                     *)
(* - BEAL_DEG_REP_SPAN: characteristic 0 is ring_char k = 0; the number p in *)
(*   the field is ring_of_num k p; log (v p) is log (v (ring_of_num k p)),   *)
(*   as in BEAL_DEG_AV_MULTINOMIAL (the argument is positive: p is not 0 in  *)
(*   a field of characteristic 0).                                           *)
(* - BEAL_DEG_REP_ISO: the hypothesis on O (x IN O <=> v x <= &1) is stated  *)
(*   for x in the carrier of k.                                              *)
(* - BEAL_DEG_SELECT: in the hypothesis on the diagonal representations the  *)
(*   typing of w (values in the carrier on the keys) is a premise; it        *)
(*   follows from the equation                                               *)
(*   beal_deg_rep k n u d G = rmatrix_diagonal k (keys) w.                   *)
(* - The typing of the matrix A of BEAL_DEG_MAT_MEM and                      *)
(*   BEAL_DEG_MIXES_INVOLUTION is A IN rmatrix k {j | j < n} {j | j < n}.    *)
(* Inputs: Beal/beal_degree_action.ml (beal_deg_keys, beal_deg_rep,          *)
(* beal_deg_homog_mat, beal_deg_homog_hub, BEAL_DEG_HOMOG_TO_HUB,            *)
(* BEAL_DEG_HOMOG_FROM_HUB, BEAL_DEG_REP_APPLY, BEAL_DEG_REP_DIAGONAL, the   *)
(* laws of beal_deg_rep); Beal/beal_degree_determinant.ml                    *)
(* (beal_deg_span_test; through it Beal/beal_degree_singular_values.ml:      *)
(* beal_deg_iso, beal_deg_size); Beal/beal_degree_interpolation.ml           *)
(* (BEAL_DEG_INTERPOLATE, for BEAL_DEG_SELECT);                              *)
(* Beal/beal_degree_multinomial.ml (BEAL_DEG_AV_MULTINOMIAL, for             *)
(* BEAL_DEG_REP_SPAN).                                                       *)
(* Used in Beal/beal_degree_ordinary_determinant.ml (beal_deg_scene_symmetry *)
(* quantifies over beal_deg_mixers; BEAL_DEG_SCENE_GOOD_GAIN applies         *)
(* BEAL_DEG_REP_ISO and BEAL_DEG_REP_SPAN for the hypotheses of              *)
(* BEAL_DEG_STAGE_DET of Beal/beal_degree_tensor.ml) and in                  *)
(* Beal/beal_degree_rear.ml (BEAL_DEG_REAR_SYMMETRY builds a symmetry from a *)
(* mixer).                                                                   *)
(* The proofs: BEAL_DEG_MIXES_MUL, BEAL_DEG_MIXES_INVOLUTION and             *)
(* BEAL_DEG_DIAG_ACTION rest on BEAL_DEG_ISO_MUL, BEAL_DEG_ISO_MK,           *)
(* BEAL_DEG_DIA and the matrix library; BEAL_DEG_SELECT applies              *)
(* BEAL_DEG_INTERPOLATE at the index set u CROSS {j | j < n}. Auxiliary      *)
(* lemmas: BEAL_DEG_SPAN_SUM_DELTA_MUL (a sum of products with a delta       *)
(* factor), BEAL_DEG_SPAN_HUB_SQ (the hub matrix is an involution, by        *)
(* entries), BEAL_DEG_SPAN_PRODUCT_CROSS, BEAL_DEG_SPAN_NSUM_CROSS (a ring   *)
(* product, a sum of numbers over s CROSS t as an iterated one).             *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_action.ml";;
needs "Beal/beal_degree_determinant.ml";;
needs "Beal/beal_degree_interpolation.ml";;
needs "Beal/beal_degree_multinomial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Mixers: tuples of isometries with entries in the stage ring. The inverse  *)
(* entries are not required to be in the ring.                               *)
(* ------------------------------------------------------------------------- *)

let beal_deg_mixes = new_definition
 `beal_deg_mixes (k:A ring) (v:A->real) (n:num) (u:I->bool) (S:A->bool)
                 (G:I->num->num->A) <=>
    !i. i IN u
        ==> G i IN group_carrier (rmatrix_general_linear_group k {j | j < n}) /\
            beal_deg_iso k v {j | j < n} (G i) /\
            !a b. a < n /\ b < n ==> G i a b IN S`;;

(* The mixers: the set of the tuples *)
let beal_deg_mixers = new_definition
 `beal_deg_mixers (k:A ring) (v:A->real) (n:num) (u:I->bool) (S:A->bool) =
    {G | beal_deg_mixes k v n u S G}`;;

(* Membership of the set of the mixers *)
let BEAL_DEG_IN_MIXERS = prove
 (`!(k:A ring) v (n:num) (u:I->bool) S G.
        G IN beal_deg_mixers k v n u S <=> beal_deg_mixes k v n u S G`,
  REWRITE_TAC[beal_deg_mixers; IN_ELIM_THM]);;

let BEAL_DEG_MIXES_MUL = prove
 (`!(k:A ring) v (n:num) (u:I->bool) S G H.
        field k /\ nonarchimedean_absolute_value k v /\ S subring_of k /\
        beal_deg_mixes k v n u S G /\ beal_deg_mixes k v n u S H
        ==> beal_deg_mixes k v n u S
              (\i. rmatrix_mul k {j | j < n} {j | j < n} {j | j < n}
                     (G i) (H i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_deg_mixes] THEN STRIP_TAC THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `i:I`)) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT];
    MATCH_MP_TAC BEAL_DEG_ISO_MUL THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; IN_SUBRING_SUM;
      IN_SUBRING_MUL]]);;

let BEAL_DEG_MAT_MEM = prove
 (`!(k:A ring) (n:num) S A d a b.
        field k /\ S subring_of k /\
        A IN rmatrix k {j | j < n} {j | j < n} /\
        (!i j. i < n /\ j < n ==> A i j IN S) /\
        a IN beal_wc n d /\ b IN beal_wc n d
        ==> beal_deg_homog_mat k n d A a b IN S`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) S`; `k:A ring`; `\x:A. x`; `n:num`;
    `d:num`; `A:num->num->A`] BEAL_DEG_HOMOG_MAT_MAP) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_ID;
    RMATRIX_MAP_ID; BEAL_DEG_HOMOG_MAT;
    RMATRIX_SUBRING]);;

let BEAL_DEG_REP_ISO = prove
 (`!(k:A ring) v (n:num) (u:I->bool) O d G.
        field k /\ absolute_value k v /\ FINITE u /\ O subring_of k /\
        (!x. x IN ring_carrier k ==> (x IN O <=> v x <= &1)) /\
        (!i. i IN u
             ==> G i IN group_carrier
                          (rmatrix_general_linear_group k {j | j < n}) /\
                 beal_deg_iso k v {j | j < n} (G i))
        ==> beal_deg_iso k v (beal_deg_keys n u d) (beal_deg_rep k n u d G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!H:I->num->num->A.
        (!i. i IN u
             ==> H i IN rmatrix k {j | j < n} {j | j < n} /\
                 beal_deg_size v {j | j < n} (H i) (&1))
        ==> beal_deg_size v (beal_deg_keys n u d)
              (beal_deg_rep k n u d H) (&1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_size; BEAL_DEG_REP_APPLY; IN_SUBRING_PRODUCT;
     BEAL_DEG_MAT_MEM; RMATRIX_ENTRY; beal_deg_keys; TR_BASIC_IXAPP_IN_IXPI;
     BEAL_DEG_REP_IN_RMATRIX];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_deg_iso; IN_RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT;
    BEAL_DEG_REP_INV; RMATRIX_INV]);;

(* ------------------------------------------------------------------------- *)
(* Matrices for hub transitions.                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_MIXES_INVOLUTION = prove
 (`!(k:A ring) v (n:num) (u:I->bool) S A.
        field k /\ absolute_value k v /\ S subring_of k /\
        (!x. x IN S ==> v x <= &1) /\
        A IN rmatrix k {j | j < n} {j | j < n} /\
        rmatrix_mul k {j | j < n} {j | j < n} {j | j < n} A A =
        rmatrix_1 k {j | j < n} /\
        (!i j. i < n /\ j < n ==> A i j IN S)
        ==> ?G. G IN beal_deg_mixers k v n u S /\ !i. i IN u ==> G i = A`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `(\i. A):I->num->num->A` THEN
  ASM_SMT_TAC[BEAL_DEG_IN_MIXERS; beal_deg_mixes; RMATRIX_RINV_UNIQUE;
    FINITE_NUMSEG_LT; IN_RMATRIX_GENERAL_LINEAR_GROUP; beal_deg_iso;
    beal_deg_size]);;

let BEAL_DEG_SPAN_SUM_DELTA_MUL = prove
 (`!(k:A ring) (s:N->bool) a c t.
        a IN s /\ c IN ring_carrier k /\
        (!l. l IN s ==> t l IN ring_carrier k)
        ==> ring_sum k s
              (\l. ring_mul k (if l = a then c else ring_0 k) (t l)) =
            ring_mul k c (t a)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (s:N->bool)
      (\l. if l = a then ring_mul k c (t a) else ring_0 k:A)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

let BEAL_DEG_SPAN_HUB_SQ = prove
 (`!(k:A ring) (n:num) i j.
        i < n /\ j < n
        ==> ring_sum k {l | l < n}
              (\l. ring_mul k
                    (ring_sub k
                      (if l = 0
                       then ring_add k (ring_1 k)
                              (if i = 0 then ring_1 k else ring_0 k)
                       else ring_0 k)
                      (if l = i then ring_1 k else ring_0 k))
                    (ring_sub k
                      (if j = 0
                       then ring_add k (ring_1 k)
                              (if l = 0 then ring_1 k else ring_0 k)
                       else ring_0 k)
                      (if j = l then ring_1 k else ring_0 k))) =
            if i = j then ring_1 k else ring_0 k`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `t = \l:num. ring_sub k
                 (if j = 0
                  then ring_add k (ring_1 k)
                         (if l = 0 then ring_1 k else ring_0 k)
                  else ring_0 k)
                 (if j = l then ring_1 k else ring_0 k):A` THEN
  SUBGOAL_THEN `!l:num. (t:num->A) l IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_ADD; RING_1; RING_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `c:A = ring_add k (ring_1 k) (if i = 0 then ring_1 k else ring_0 k)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN COND_CASES_TAC THEN SIMP_TAC[RING_ADD; RING_1; RING_0];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k {l:num | l < n}
      (\l. ring_sub k
             (ring_mul k (if l = 0 then c else ring_0 k) (t l))
             (ring_mul k (if l = i then ring_1 k else ring_0 k) (t l)):A)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUB_RDISTRIB; RING_1;
     RING_0];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[RING_MUL; RING_1; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{l:num | l < n}`; `0`; `c:A`; `t:num->A`]
   BEAL_DEG_SPAN_SUM_DELTA_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{l:num | l < n}`; `i:num`; `ring_1 k:A`; `t:num->A`]
   BEAL_DEG_SPAN_SUM_DELTA_MUL) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LID] THEN
  EXPAND_TAC "t" THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `j = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r
          (ring_mul r c
             (ring_sub r (ring_add r (ring_1 r) (ring_1 r)) (ring_1 r)))
          (ring_sub r c (ring_1 r)) = ring_1 r:A`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(RING_RULE
       `ring_sub r
          (ring_mul r c
             (ring_sub r (ring_add r (ring_1 r) (ring_1 r)) (ring_1 r)))
          (ring_sub r c (ring_0 r)) = ring_0 r:A`) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r
          (ring_mul r c (ring_sub r (ring_0 r) (ring_0 r)))
          (ring_sub r (ring_0 r) (ring_1 r)) = ring_1 r:A`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(RING_RULE
       `ring_sub r
          (ring_mul r c (ring_sub r (ring_0 r) (ring_0 r)))
          (ring_sub r (ring_0 r) (ring_0 r)) = ring_0 r:A`) THEN
      ASM_REWRITE_TAC[]]]);;

let BEAL_DEG_HUB_ACTIONS = prove
 (`!(k:A ring) v (n:num) (u:I->bool) S.
        field k /\ absolute_value k v /\ S subring_of k /\ ~(n = 0) /\
        (!x. x IN S ==> v x <= &1)
        ==> ?G H. G IN beal_deg_mixers k v n u S /\
                  H IN beal_deg_mixers k v n u S /\
                  (!i a. i IN u /\ a < n ==> G i a 0 = ring_1 k) /\
                  (!i a. i IN u /\ a < n ==> H i 0 a = ring_1 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `AA = RESTRICTION {j:num | j < n}
          (\i. RESTRICTION {j:num | j < n}
            (\j. ring_sub k
                  (if j = 0
                   then ring_add k (ring_1 k)
                          (if i = 0 then ring_1 k else ring_0 k)
                   else ring_0 k)
                  (if j = i then ring_1 k else ring_0 k):A))` THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n
          ==> (AA:num->num->A) i j =
              ring_sub k
                (if j = 0
                 then ring_add k (ring_1 k)
                        (if i = 0 then ring_1 k else ring_0 k)
                 else ring_0 k)
                (if j = i then ring_1 k else ring_0 k)`
  (LABEL_TAC "ent") THENL
   [EXPAND_TAC "AA" THEN
    SIMP_TAC[RMATRIX_RESTRICTION_COMPONENT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i < n /\ j < n ==> (AA:num->num->A) i j IN S`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_SUB; IN_SUBRING_ADD; IN_SUBRING_1; IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(AA:num->num->A) IN rmatrix k {j | j < n} {j | j < n}`
  ASSUME_TAC THENL
   [EXPAND_TAC "AA" THEN REWRITE_TAC[RMATRIX_RESTRICTION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_SUB; RING_ADD; RING_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_mul k {j | j < n} {j | j < n} {j | j < n} (AA:num->num->A) AA =
    rmatrix_1 k {j | j < n}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RMATRIX_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `{j:num | j < n}`; `{j:num | j < n}`] THEN
    SIMP_TAC[RMATRIX_MUL; RMATRIX_1; RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT;
      IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM BEAL_DEG_SPAN_HUB_SQ] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a < n ==> (AA:num->num->A) a 0 = ring_1 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  REMOVE_THEN "ent" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `n:num`; `u:I->bool`; `S:A->bool`;
    `AA:num->num->A`] BEAL_DEG_MIXES_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:I->num->num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `n:num`; `u:I->bool`; `S:A->bool`;
    `rmatrix_transp {j:num | j < n} {j:num | j < n} (AA:num->num->A)`]
   BEAL_DEG_MIXES_INVOLUTION) THEN
  ASM_SIMP_TAC[RMATRIX_TRANSP] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RMATRIX_TRANSP_MUL; RMATRIX_TRANSP_1; RMATRIX_TRANSP_COMPONENT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:I->num->num->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`G:I->num->num->A`; `H:I->num->num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_TRANSP_COMPONENT; IN_ELIM_THM]);;

let BEAL_DEG_DIAG_ACTION = prove
 (`!(k:A ring) v (n:num) (u:I->bool) S x.
        field k /\ nonarchimedean_absolute_value k v /\ S subring_of k /\
        (!i j. i IN u /\ j < n ==> x i j IN S /\ v (x i j) = &1)
        ==> ?G. G IN beal_deg_mixers k v n u S /\
                !i. i IN u ==> G i = rmatrix_diagonal k {j | j < n} (x i)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `(\i. rmatrix_diagonal k {j:num | j < n} (x i)):I->num->num->A` THEN
  REWRITE_TAC[BEAL_DEG_IN_MIXERS; beal_deg_mixes] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!j. j IN {j:num | j < n} ==> ring_unit k ((x:I->num->A) i j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; subring_of; ABSOLUTE_VALUE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | j < n}`; `(x:I->num->A) i`]
    BEAL_DEG_DIA) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; beal_deg_dia] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_DEG_ISO_MK THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[beal_deg_size; RMATRIX_DIAGONAL_COMPONENT;
       ABSOLUTE_VALUE_0];
      ALL_TAC];
    ASM_SMT_TAC[RMATRIX_DIAGONAL_COMPONENT; IN_SUBRING_0]] THEN
  SIMP_TAC[RING_DET_RMATRIX_DIAGONAL; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `(x:I->num->A) i`;
                 `{j:num | j < n}`] ABSOLUTE_VALUE_RING_PRODUCT) THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; RING_UNIT_IN_CARRIER; field; PRODUCT_EQ_1]);;

(* ------------------------------------------------------------------------- *)
(* The span test. BEAL_DEG_SELECT, BEAL_DEG_PICK and BEAL_DEG_REP_SPAN have  *)
(* the standing hypotheses: v nonarchimedean, v x <= &1 on S, &0 < a, some   *)
(* w in S with v w = exp(--a), and FINITE u.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_SPAN_PRODUCT_CROSS = prove
 (`!(k:A ring) (t:J->bool) f (u:I->bool).
        FINITE u /\ FINITE t
        ==> ring_product k (u CROSS t) (\p. f (FST p) (SND p)) =
            ring_product k u (\i. ring_product k t (f i))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CROSS_EMPTY; RING_PRODUCT_CLAUSES]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `u:I->bool`] THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a INSERT u) CROSS (t:J->bool) =
    IMAGE (\j. (a:I,j)) t UNION (u CROSS t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_UNION; IN_IMAGE;
                IN_INSERT; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; FINITE_CROSS; DISJOINT; IN_IMAGE; IN_CROSS];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_PRODUCT; RING_PRODUCT_IMAGE; PAIR_EQ;
    o_DEF; ETA_AX]);;

let BEAL_DEG_SPAN_NSUM_CROSS = prove
 (`!(t:J->bool) f (u:I->bool).
        FINITE u /\ FINITE t
        ==> nsum (u CROSS t) (\p. f (FST p) (SND p)) =
            nsum u (\i. nsum t (f i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p:I#J. (f:I->J->num) (FST p) (SND p)) = (\(i,j). f i j)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[CROSS; NSUM_NSUM_PRODUCT]);;

let BEAL_DEG_SELECT = prove
 (`!(k:A ring) v (n:num) (u:I->bool) S a d c b m.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE u /\
        S subring_of k /\ (!x. x IN S ==> v x <= &1) /\
        &0 < a /\ (?w. w IN S /\ v w = exp(--a)) /\
        (!m. m IN beal_deg_keys n u d ==> c m IN ring_carrier k) /\
        (!G w. beal_deg_mixes k v n u S G /\
               (!m. m IN beal_deg_keys n u d ==> w m IN ring_carrier k) /\
               beal_deg_rep k n u d G =
               rmatrix_diagonal k (beal_deg_keys n u d) w
               ==> v (ring_sum k (beal_deg_keys n u d)
                        (\i. ring_mul k (c i) (w i))) <= exp b) /\
        m IN beal_deg_keys n u d
        ==> v (c m) <= exp(b + &2 * a * sum u (\i. &(d i)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `S:A->bool`; `a:real`;
    `(u:I->bool) CROSS {j:num | j < n}`;
    `beal_deg_keys n (u:I->bool) d`;
    `\(m:idx) (p:I#num).
        beal_wc_val n (ixapp (u:I->bool) m (FST p)) (SND p)`;
    `nsum (u:I->bool) d`; `c:idx->A`; `b:real`; `m:idx`]
   BEAL_DEG_INTERPOLATE) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; BEAL_DEG_KEYS_FINITE;
               REAL_OF_NUM_SUM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!m1 i. m1 IN beal_deg_keys n (u:I->bool) d /\ i IN u
           ==> ixapp u m1 i IN beal_wc n (d i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_keys; TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m1:idx`; `m2:idx`] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`u:I->bool`; `\i:I. beal_wc n (d i)`; `\i:I. beal_wc n (d i)`;
      `m1:idx`; `m2:idx`] TR_BASIC_IXPI_EXT) THEN
    ASM_SMT_TAC[beal_deg_keys; BEAL_WC_VAL_INJ];
    X_GEN_TAC `m1:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`{j:num | j < n}`;
      `\(i:I) (j:num). beal_wc_val n (ixapp (u:I->bool) m1 i) j`;
      `u:I->bool`] BEAL_DEG_SPAN_NSUM_CROSS) THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT; NSUM_EQ; BEAL_WC_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `x:I#num->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `n:num`; `u:I->bool`; `S:A->bool`;
    `\(i:I) (j:num). (x:I#num->A) (i,j)`] BEAL_DEG_DIAG_ACTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_CROSS; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:I->num->num->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`G:I->num->num->A`;
    `beal_deg_block_mon k n u d (\(i:I) (j:num). (x:I#num->A) (i,j))`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_IN_MIXERS; BEAL_DEG_BLOCK_MON; IN_RVECTOR;
     BEAL_DEG_REP_DIAGONAL; SUBRING_OF_IMP_SUBSET; IN_CROSS];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m1:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[beal_deg_block_mon; RESTRICTION] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{j:num | j < n}`;
    `\(i:I) (j:num). ring_pow k ((x:I#num->A) (i,j))
                       (beal_wc_val n (ixapp (u:I->bool) m1 i) j)`;
    `u:I->bool`] BEAL_DEG_SPAN_PRODUCT_CROSS) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT]);;

let BEAL_DEG_PICK = prove
 (`!(k:A ring) v (n:num) (u:I->bool) S a d z b m l h G H.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE u /\
        S subring_of k /\ (!x. x IN S ==> v x <= &1) /\
        &0 < a /\ (?w. w IN S /\ v w = exp(--a)) /\
        (!i j. i IN beal_deg_keys n u d /\ j IN beal_deg_keys n u d
               ==> z i j IN ring_carrier k) /\
        (!G. G IN beal_deg_mixers k v n u S
             ==> v (ring_sum k (beal_deg_keys n u d)
                      (\i. ring_sum k (beal_deg_keys n u d)
                             (\j. ring_mul k (z i j)
                                    (beal_deg_rep k n u d G i j)))) <=
                 exp b) /\
        m IN beal_deg_keys n u d /\ l IN beal_deg_keys n u d /\
        h IN beal_deg_keys n u d /\
        G IN beal_deg_mixers k v n u S /\ H IN beal_deg_mixers k v n u S
        ==> v (ring_mul k (z m l)
                 (ring_mul k (beal_deg_rep k n u d G m h)
                             (beal_deg_rep k n u d H h l))) <=
            exp(b + &6 * a * sum u (\i. &(d i)))`,
  (* BEAL_DEG_SELECT at the coefficients c, the bound b and the key m *)
  let sel c b m = MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `n:num`; `u:I->bool`; `S:A->bool`; `a:real`;
    `d:I->num`; c; b; m] BEAL_DEG_SELECT) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BEAL_DEG_IN_MIXERS]) THEN
  SUBGOAL_THEN `FINITE (beal_deg_keys n (u:I->bool) d)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_KEYS_FINITE]; ALL_TAC] THEN
  ABBREV_TAC `K = beal_deg_keys n (u:I->bool) d` THEN
  ABBREV_TAC `dl = &2 * a * sum (u:I->bool) (\i. &(d i))` THEN
  FIRST_X_ASSUM(LABEL_TAC "hz" o check (fun th ->
    is_forall(concl th) &&
    name_of(fst(dest_forall(concl th))) = "G")) THEN
  SUBGOAL_THEN
   `!ff. beal_deg_rep k n u d (ff:I->num->num->A) IN rmatrix k K K`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[BEAL_DEG_REP_IN_RMATRIX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!ff i j. i IN K /\ j IN K
             ==> beal_deg_rep k n u d (ff:I->num->num->A) i j IN
                 ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_ENTRY];
    ALL_TAC] THEN
  (* products of mixers: BEAL_DEG_MIXES_MUL and BEAL_DEG_REP_MUL *)
  SUBGOAL_THEN
   `!(D:I->num->num->A) ff.
          beal_deg_mixes k v n (u:I->bool) S D /\ beal_deg_mixes k v n u S ff
          ==> beal_deg_mixes k v n u S
                (\i. rmatrix_mul k {j | j < n} {j | j < n} {j | j < n}
                       (D i) (ff i)) /\
              beal_deg_rep k n u d
                (\i. rmatrix_mul k {j | j < n} {j | j < n} {j | j < n}
                       (D i) (ff i)) =
              rmatrix_mul k K K K (beal_deg_rep k n u d D)
                                  (beal_deg_rep k n u d ff)`
  (LABEL_TAC "mul") THENL
   [ASM_SIMP_TAC[BEAL_DEG_MIXES_MUL; BEAL_DEG_REP_MUL; beal_deg_mixes;
      IN_RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ff:I->num->num->A) m.
        beal_deg_mixes k v n u S ff /\ m IN K
        ==> v (ring_sum k K
                 (\j. ring_mul k (z m j) (beal_deg_rep k n u d ff m j))) <=
            exp(b + dl)`
  (LABEL_TAC "row") THENL
   [MAP_EVERY X_GEN_TAC [`ff:I->num->num->A`; `m1:idx`] THEN STRIP_TAC THEN
    sel `\i:idx. ring_sum k K
                (\j. ring_mul k ((z:idx->idx->A) i j)
                       (beal_deg_rep k n u d (ff:I->num->num->A) i j))`
        `b:real` `m1:idx` THEN
    ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`D:I->num->num->A`; `w:idx->A`] THEN STRIP_TAC THEN
    REMOVE_THEN "mul" (MP_TAC o SPECL
     [`D:I->num->num->A`; `ff:I->num->num->A`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "hz" (MP_TAC o SPEC
     `\i:I. rmatrix_mul k {j | j < n} {j | j < n} {j | j < n}
              ((D:I->num->num->A) i) (ff i)`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RMATRIX_DIAGONAL_MUL_ENTRY] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r z (ring_mul r w x) = ring_mul r (ring_mul r z x) w:A`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ff:I->num->num->A) m l.
        beal_deg_mixes k v n u S ff /\ m IN K /\ l IN K
        ==> v (ring_mul k (z m l) (beal_deg_rep k n u d ff m l)) <=
            exp((b + dl) + dl)`
  (LABEL_TAC "col") THENL
   [MAP_EVERY X_GEN_TAC [`ff:I->num->num->A`; `m1:idx`; `l1:idx`] THEN
    STRIP_TAC THEN
    sel `\j:idx. ring_mul k ((z:idx->idx->A) m1 j)
                 (beal_deg_rep k n u d (ff:I->num->num->A) m1 j)`
        `b + dl:real` `l1:idx` THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`D:I->num->num->A`; `w:idx->A`] THEN STRIP_TAC THEN
    REMOVE_THEN "mul" (MP_TAC o SPECL
     [`ff:I->num->num->A`; `D:I->num->num->A`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "row" (MP_TAC o SPECL
     [`\i:I. rmatrix_mul k {j | j < n} {j | j < n} {j | j < n}
               ((ff:I->num->num->A) i) (D i)`; `m1:idx`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_ASSOC; RMATRIX_MUL_DIAGONAL_ENTRY];
    ALL_TAC] THEN
  (* the entry *)
  sel `\i:idx. ring_mul k ((z:idx->idx->A) m l)
               (ring_mul k (beal_deg_rep k n u d (G:I->num->num->A) m i)
                           (beal_deg_rep k n u d (H:I->num->num->A) i l))`
      `(b + dl) + dl:real` `h:idx` THEN
  ASM_SIMP_TAC[RING_MUL] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`D:I->num->num->A`; `w:idx->A`] THEN STRIP_TAC THEN
    REMOVE_THEN "mul" (fun th ->
      MP_TAC(SPECL
       [`G:I->num->num->A`;
        `\i:I. rmatrix_mul k {j | j < n} {j | j < n} {j | j < n}
                 ((D:I->num->num->A) i) (H i)`] th) THEN
      MP_TAC(SPECL [`D:I->num->num->A`; `H:I->num->num->A`] th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "col" (MP_TAC o SPECL
     [`\i:I. rmatrix_mul k {j | j < n} {j | j < n} {j | j < n}
               ((G:I->num->num->A) i)
               (rmatrix_mul k {j | j < n} {j | j < n} {j | j < n}
                 ((D:I->num->num->A) i) (H i))`; `m:idx`; `l:idx`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RMATRIX_DIAGONAL_MUL_ENTRY; RMATRIX_MUL_COMPONENT] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r z (ring_mul r g (ring_mul r w x)) =
      ring_mul r (ring_mul r z (ring_mul r g x)) w:A`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BEAL_DEG_REP_SPAN = prove
 (`!(k:A ring) v (n:num) (u:I->bool) S a d (p:num) t.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE u /\
        S subring_of k /\ (!x. x IN S ==> v x <= &1) /\
        &0 < a /\ (?w. w IN S /\ v w = exp(--a)) /\
        ring_char k = 0 /\ ~(n = 0) /\
        prime p /\ v (ring_of_num k p) < &1 /\ &0 < t
        ==> beal_deg_span_test k v (beal_deg_keys n u d)
              (beal_deg_mixers k v n u S) (\G. beal_deg_rep k n u d G)
              (sum u (\i. &6 * a * &(d i) -
                          (&n * t + &(d i) / t) *
                          log (v (ring_of_num k p))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[beal_deg_span_test] THEN
  MAP_EVERY X_GEN_TAC [`z:idx->idx->A`; `b:real`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:idx`; `l:idx`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(SPEC_ALL BEAL_DEG_HUB_ACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:I->num->num->A`
   (X_CHOOSE_THEN `H:I->num->num->A` STRIP_ASSUME_TAC)) THEN
  (* the key all of whose components are the hub *)
  ABBREV_TAC `hk = ixfun (u:I->bool) (\i. beal_deg_homog_hub n (d i))` THEN
  SUBGOAL_THEN `hk IN beal_deg_keys n (u:I->bool) d` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_keys; TR_BASIC_IXFUN_IN_IXPI; BEAL_DEG_HOMOG_HUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN u ==> ixapp (u:I->bool) hk i = beal_deg_homog_hub n (d i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "hk" THEN ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m1 i. m1 IN beal_deg_keys n (u:I->bool) d /\ i IN u
           ==> ixapp u m1 i IN beal_wc n (d i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_keys; TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ff:I->num->num->A) i.
        ff IN beal_deg_mixers k v n u S /\ i IN u
        ==> ff i IN rmatrix k {j | j < n} {j | j < n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_DEG_IN_MIXERS; beal_deg_mixes] THEN
   ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_deg_rep k n u d (G:I->num->num->A) m hk = ring_1 k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_REP_APPLY; RING_PRODUCT_EQ_1; BEAL_DEG_HOMOG_TO_HUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(sum u (\i. (&n * t + &(d i) / t) * log (v (ring_of_num k p)))) <=
    v (beal_deg_rep k n u d (H:I->num->num->A) hk l)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_REP_APPLY; REAL_EXP_SUM; BEAL_DEG_HOMOG_FROM_HUB] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABSOLUTE_VALUE_RING_PRODUCT o
      rand o snd) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[field]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `p:num`; `{j:num | j < n}`;
      `beal_wc_val n (ixapp (u:I->bool) l i)`; `t:real`]
     BEAL_DEG_AV_MULTINOMIAL) THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; BEAL_WC_SUM_VAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `n:num`; `u:I->bool`; `S:A->bool`; `a:real`;
    `d:I->num`; `z:idx->idx->A`; `b:real`; `m:idx`; `l:idx`; `hk:idx`;
    `G:I->num->num->A`; `H:I->num->num->A`] BEAL_DEG_PICK) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_deg_rep k n u d (H:I->num->num->A) hk l IN ring_carrier k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RMATRIX_ENTRY THEN
    ASM_SMT_TAC[BEAL_DEG_REP_IN_RMATRIX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LID; ABSOLUTE_VALUE_MUL] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[SUM_SUB; SUM_LMUL;
    REAL_ARITH `b + (x - y):real = (b + x) - y`; REAL_EXP_SUB; REAL_LE_RDIV_EQ;
    REAL_EXP_POS_LT] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    REAL_LE_TRANS)) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; ABSOLUTE_VALUE_POS]);;

type_invention_error := false;;
