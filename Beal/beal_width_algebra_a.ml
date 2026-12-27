(* ========================================================================= *)
(* Support file of Beal/beal_width_algebra.ml: general lemmas on finite sums *)
(* in a commutative ring and on bilinear forms                               *)
(*   sum_i sum_j t i j * (u i * w j)                                         *)
(* that the proofs of BEAL_WIDTH_STAGE_MUL_LLINEAR, _STAGE_MUL_RLINEAR,      *)
(* BEAL_WIDTH_SETUP_GATE_MIX, _LAUNCH_RED, _GATE_CONTRIB, _CONTRIB_HIGH and  *)
(* _CARRY use. No definition; nothing here mentions the constants of the     *)
(* width files.                                                              *)
(*                                                                           *)
(*   BEAL_WIDTH_RING_SUM_LINEAR    sum (c * f i + g i) = c * sum f + sum g   *)
(*   BEAL_WIDTH_BILIN_LLINEAR,     the bilinear form is linear in each       *)
(*   BEAL_WIDTH_BILIN_RLINEAR      vector                                    *)
(*   BEAL_WIDTH_APPLY_LINEAR       rmatrix_apply on a linear combination, by *)
(*                                 components                                *)
(*   BEAL_WIDTH_HOM_BILIN          a ring homomorphism applied to the form   *)
(*   BEAL_WIDTH_BILIN_TRUNC        vectors that vanish from d on: the form   *)
(*                                 over i, j < q is the form over i, j < d   *)
(*   BEAL_WIDTH_RING_SUM_FIBER,    U j = sum over the fibre of s at j: a sum *)
(*   BEAL_WIDTH_BILIN_FIBER        over j < q, and the form on such vectors, *)
(*                                 as sums over the index set                *)
(*   BEAL_WIDTH_DIV_LT_OF_MOD_EQ   r < n with equal residues mod q have      *)
(*                                 r DIV q < n DIV q                         *)
(*   BEAL_WIDTH_SUM_INL_INR        a ring sum over the set                   *)
(*                                 IMAGE INL {a | a < n} UNION               *)
(*                                 IMAGE INR {j | j < q} of num+num          *)
(*   BEAL_WIDTH_ADDITIVE_SUM       an additive map (a homomorphism of the    *)
(*                                 additive groups) commutes with finite     *)
(*                                 sums                                      *)
(*   BEAL_WIDTH_HOM_SUM2           a ring homomorphism on a double sum       *)
(*   BEAL_WIDTH_SUM2_SPLIT         a double sum split by a condition on the  *)
(*                                 pair of indices                           *)
(*   BEAL_WIDTH_CARRY_CORE         a double sum over that set whose terms    *)
(*                                 vanish outside the pairs INL a, INL b and *)
(*                                 are images of an additive map there (the  *)
(*                                 core of BEAL_WIDTH_SETUP_CARRY)           *)
(*                                                                           *)
(* The index types are type variables N (K is the type of the number field   *)
(* in the files that use the lemmas; RING_HOMOMORPHISM_SUM of                *)
(* Library/ringtheory.ml has the index type K and is instantiated first).    *)
(* Inputs: Library/ringtheory.ml, Library/grouptheory.ml, Library/rmatrix.ml *)
(* (through the prelude).                                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A linear combination under a ring sum *)
let BEAL_WIDTH_RING_SUM_LINEAR = prove
 (`!(r:A ring) (s:K->bool) c f g.
        FINITE s /\ c IN ring_carrier r /\
        (!i. i IN s ==> f i IN ring_carrier r /\ g i IN ring_carrier r)
        ==> ring_sum r s (\i. ring_add r (ring_mul r c (f i)) (g i)) =
            ring_add r (ring_mul r c (ring_sum r s f)) (ring_sum r s g)`,
  ASM_SMT_TAC[RING_SUM_ADD; RING_MUL; RING_SUM_LMUL]);;

(* A bilinear form sum_i sum_j t i j * (u i * w j) is linear on the left *)
let BEAL_WIDTH_BILIN_LLINEAR = prove
 (`!(r:A ring) (s:K->bool) (t:K->K->A) c a b w.
        FINITE s /\ c IN ring_carrier r /\
        (!i j. i IN s /\ j IN s ==> t i j IN ring_carrier r) /\
        (!i. i IN s
             ==> a i IN ring_carrier r /\ b i IN ring_carrier r /\
                 w i IN ring_carrier r)
        ==> ring_sum r s
              (\i. ring_sum r s
                     (\j. ring_mul r (t i j)
                            (ring_mul r (ring_add r (ring_mul r c (a i)) (b i))
                                        (w j)))) =
            ring_add r
              (ring_mul r c
                 (ring_sum r s
                    (\i. ring_sum r s
                           (\j. ring_mul r (t i j)
                                           (ring_mul r (a i) (w j))))))
              (ring_sum r s
                 (\i. ring_sum r s
                        (\j. ring_mul r (t i j) (ring_mul r (b i) (w j)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:K->bool`; `c:A`;
    `\i:K. ring_sum r s
             (\j:K. ring_mul r ((t:K->K->A) i j) (ring_mul r (a i) (w j)))`;
    `\i:K. ring_sum r s
             (\j:K. ring_mul r ((t:K->K->A) i j) (ring_mul r (b i) (w j)))`]
   BEAL_WIDTH_RING_SUM_LINEAR) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:K->bool`; `c:A`;
    `\j:K. ring_mul r ((t:K->K->A) i j) (ring_mul r (a i) (w j))`;
    `\j:K. ring_mul r ((t:K->K->A) i j) (ring_mul r (b i) (w j))`]
   BEAL_WIDTH_RING_SUM_LINEAR) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[]);;

(* ... and on the right *)
let BEAL_WIDTH_BILIN_RLINEAR = prove
 (`!(r:A ring) (s:K->bool) (t:K->K->A) c u a b.
        FINITE s /\ c IN ring_carrier r /\
        (!i j. i IN s /\ j IN s ==> t i j IN ring_carrier r) /\
        (!i. i IN s
             ==> a i IN ring_carrier r /\ b i IN ring_carrier r /\
                 u i IN ring_carrier r)
        ==> ring_sum r s
              (\i. ring_sum r s
                     (\j. ring_mul r (t i j)
                            (ring_mul r (u i)
                               (ring_add r (ring_mul r c (a j)) (b j))))) =
            ring_add r
              (ring_mul r c
                 (ring_sum r s
                    (\i. ring_sum r s
                           (\j. ring_mul r (t i j)
                                           (ring_mul r (u i) (a j))))))
              (ring_sum r s
                 (\i. ring_sum r s
                        (\j. ring_mul r (t i j) (ring_mul r (u i) (b j)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:K->bool`; `c:A`;
    `\i:K. ring_sum r s
             (\j:K. ring_mul r ((t:K->K->A) i j) (ring_mul r (u i) (a j)))`;
    `\i:K. ring_sum r s
             (\j:K. ring_mul r ((t:K->K->A) i j) (ring_mul r (u i) (b j)))`]
   BEAL_WIDTH_RING_SUM_LINEAR) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:K->bool`; `c:A`;
    `\j:K. ring_mul r ((t:K->K->A) i j) (ring_mul r (u i) (a j))`;
    `\j:K. ring_mul r ((t:K->K->A) i j) (ring_mul r (u i) (b j))`]
   BEAL_WIDTH_RING_SUM_LINEAR) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[]);;

(* The action of a matrix on a linear combination, by components *)
let BEAL_WIDTH_APPLY_LINEAR = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) M c x y i.
        FINITE t /\ i IN s /\ c IN ring_carrier r /\
        (!j. j IN t
             ==> M i j IN ring_carrier r /\ x j IN ring_carrier r /\
                 y j IN ring_carrier r)
        ==> rmatrix_apply r s t M
              (\j. ring_add r (ring_mul r c (x j)) (y j)) i =
            ring_add r (ring_mul r c (rmatrix_apply r s t M x i))
                       (rmatrix_apply r s t M y i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT;
    GSYM BEAL_WIDTH_RING_SUM_LINEAR; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[]);;

(* A ring homomorphism applied to a bilinear form *)
let BEAL_WIDTH_HOM_BILIN = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (s:N->bool) t u w.
        ring_homomorphism (r,r') h /\ FINITE s /\
        (!i j. i IN s /\ j IN s ==> t i j IN ring_carrier r) /\
        (!i. i IN s ==> u i IN ring_carrier r /\ w i IN ring_carrier r)
        ==> h (ring_sum r s
                 (\i. ring_sum r s
                        (\j. ring_mul r (t i j) (ring_mul r (u i) (w j))))) =
            ring_sum r' s
              (\i. ring_sum r' s
                     (\j. ring_mul r' (h (t i j))
                            (ring_mul r' (h (u i)) (h (w j)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(ISPECL
   [`\i:N. ring_sum (r:A ring) s
             (\j:N. ring_mul r (t i j) (ring_mul r (u i) (w j)))`;
    `s:N->bool`]
   (MATCH_MP (INST_TYPE [`:N`,`:K`] RING_HOMOMORPHISM_SUM) th))) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:N` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(fun th -> MP_TAC(ISPECL
   [`\j:N. ring_mul (r:A ring) (t (i:N) j) (ring_mul r (u i) (w j))`;
    `s:N->bool`]
   (MATCH_MP (INST_TYPE [`:N`,`:K`] RING_HOMOMORPHISM_SUM) th))) THEN
  ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; o_THM; RING_HOMOMORPHISM_MUL]);;

(* A bilinear form on vectors that vanish from d on *)
let BEAL_WIDTH_BILIN_TRUNC = prove
 (`!(r:A ring) (q:num) (d:num) t u w.
        d <= q /\
        (!(i:num) (j:num). i < q /\ j < q ==> t i j IN ring_carrier r) /\
        (!i. i < q ==> u i IN ring_carrier r /\ w i IN ring_carrier r) /\
        (!i. d <= i /\ i < q ==> u i = ring_0 r /\ w i = ring_0 r)
        ==> ring_sum r {i | i < q}
              (\i. ring_sum r {j | j < q}
                     (\j. ring_mul r (t i j) (ring_mul r (u i) (w j)))) =
            ring_sum r {i | i < d}
              (\i. ring_sum r {j | j < d}
                     (\j. ring_mul r (t i j) (ring_mul r (u i) (w j))))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) {i:num | i < d}
      (\i. ring_sum r {j:num | j < q}
             (\j. ring_mul r (t i j) (ring_mul r (u i) (w j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_SMT_TAC[RING_SUM_EQ_0;
     RING_MUL_LZERO; RING_MUL_RZERO];
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_SUM_SUPERSET;
      RING_MUL_RZERO]]);;

(* Pulling a sum over j < q back along a map s into the fibres *)
let BEAL_WIDTH_RING_SUM_FIBER = prove
 (`!(r:A ring) (I':N->bool) (q:num) (s:N->num) (f:N->A) (g:num->A).
        FINITE I' /\
        (!a. a IN I' ==> s a < q /\ f a IN ring_carrier r) /\
        (!j. j < q ==> g j IN ring_carrier r)
        ==> ring_sum r {j | j < q}
              (\j. ring_mul r (g j)
                     (ring_sum r I' (\a. if s a = j then f a else ring_0 r))) =
            ring_sum r I' (\a. ring_mul r (g (s a)) (f a))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) {j:num | j < q}
      (\j. ring_sum r (I':N->bool)
             (\a. ring_mul r (g j) (if s a = j then f a else ring_0 r)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_LMUL; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\(j:num) (a:N). ring_mul (r:A ring) (g j)
                       (if s a = j then f a else ring_0 r)`;
    `{j:num | j < q}`; `I':N->bool`] RING_SUM_SWAP) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:N` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) {j:num | j < q}
      (\j. if j = (s:N->num) a then ring_mul r (g (s a)) (f a)
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_MUL]]);;

(* A bilinear form on vectors given by sums over the fibres of s *)
let BEAL_WIDTH_BILIN_FIBER = prove
 (`!(r:A ring) (I':N->bool) (q:num) (s:N->num) (f:N->A) (f':N->A)
    (t:num->num->A) (U:num->A) (V:num->A).
        FINITE I' /\
        (!a. a IN I'
             ==> s a < q /\ f a IN ring_carrier r /\ f' a IN ring_carrier r) /\
        (!j k. j < q /\ k < q ==> t j k IN ring_carrier r) /\
        (!j. j < q
             ==> U j = ring_sum r I'
                         (\a. if s a = j then f a else ring_0 r)) /\
        (!j. j < q
             ==> V j = ring_sum r I'
                         (\a. if s a = j then f' a else ring_0 r))
        ==> ring_sum r {j | j < q}
              (\j. ring_sum r {k | k < q}
                     (\k. ring_mul r (t j k) (ring_mul r (U j) (V k)))) =
            ring_sum r I'
              (\a. ring_sum r I'
                     (\b. ring_mul r (t (s a) (s b))
                                     (ring_mul r (f a) (f' b))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o GSYM) (ASSUME_TAC o GSYM))))) THEN
  SUBGOAL_THEN
   `!j:num. j < q
            ==> (U:num->A) j IN ring_carrier r /\ (V:num->A) j IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_SUM]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) {j:num | j < q}
      (\j. ring_sum r (I':N->bool)
             (\b. ring_mul r (ring_mul r (t j ((s:N->num) b)) (U j))
                             (f' b)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `I':N->bool`; `q:num`; `s:N->num`; `f':N->A`;
      `\k:num. ring_mul (r:A ring) (t (j:num) k) ((U:num->A) j)`]
     BEAL_WIDTH_RING_SUM_FIBER) THEN
    ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; RING_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\(j:num) (b:N). ring_mul (r:A ring)
                       (ring_mul r (t j ((s:N->num) b)) ((U:num->A) j))
                       (f' b)`;
    `{j:num | j < q}`; `I':N->bool`] RING_SUM_SWAP) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (I':N->bool)
      (\b. ring_sum r I'
             (\a. ring_mul r
                    (ring_mul r (t ((s:N->num) a) (s b)) (f' b)) (f a)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:N` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `I':N->bool`; `q:num`; `s:N->num`; `f:N->A`;
      `\j:num. ring_mul (r:A ring) (t j ((s:N->num) b)) ((f':N->A) b)`]
     BEAL_WIDTH_RING_SUM_FIBER) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    RING_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\(b:N) (a:N). ring_mul (r:A ring)
                     (ring_mul r (t ((s:N->num) a) (s b)) (f' b)) (f a)`;
    `I':N->bool`; `I':N->bool`] RING_SUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:N` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:N` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[]);;

(* Two numbers with the same residue: the quotients are ordered as they are *)
let BEAL_WIDTH_DIV_LT_OF_MOD_EQ = prove
 (`!(q:num) (r:num) (n:num).
        ~(q = 0) /\ r < n /\ n MOD q = r MOD q ==> r DIV q < n DIV q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:num`; `q:num`] DIVISION) THEN
  MP_TAC(SPECL [`n:num`; `q:num`] DIVISION) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n DIV q`; `r DIV q`; `q:num`] LE_MULT_RCANCEL) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `r:num < n` THEN ARITH_TAC);;

(* A sum over the set IMAGE INL {a | a < n} UNION IMAGE INR {j | j < q} *)
let BEAL_WIDTH_SUM_INL_INR = prove
 (`!(r:A ring) (n:num) (q:num) (f:num+num->A).
        ring_sum r (IMAGE INL {a | a < n} UNION IMAGE INR {j | j < q}) f =
        ring_add r (ring_sum r {a | a < n} (\a. f (INL a)))
                   (ring_sum r {j | j < q} (\j. f (INR j)))`,
  REPEAT GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[DISJOINT; IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_SUM_IMAGE; o_DEF]);;

(* An additive map commutes with finite sums *)
let BEAL_WIDTH_ADDITIVE_SUM = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (s:N->bool) f.
        group_homomorphism (ring_additive_group r,ring_additive_group r') h /\
        FINITE s /\ (!a. a IN s ==> f a IN ring_carrier r)
        ==> h (ring_sum r s f) = ring_sum r' s (\a. h (f a))`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
    IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_IMP_FORALL_THM; IMP_IMP] THEN
  GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:N->bool`,`s:N->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; RING_SUM]);;

(* A ring homomorphism applied to a double sum *)
let BEAL_WIDTH_HOM_SUM2 = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (s:N->bool) c.
        ring_homomorphism (r,r') h /\ FINITE s /\
        (!a b. a IN s /\ b IN s ==> c a b IN ring_carrier r)
        ==> h (ring_sum r s (\a. ring_sum r s (\b. c a b))) =
            ring_sum r' s (\a. ring_sum r' s (\b. h (c a b)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(ISPECL
   [`\a:N. ring_sum (r:A ring) s (\b:N. c a b)`; `s:N->bool`]
   (MATCH_MP (INST_TYPE [`:N`,`:K`] RING_HOMOMORPHISM_SUM) th))) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_HOMOMORPHISM_SUM; o_DEF]);;

(* Splitting a double sum by a condition on the pair of indices *)
let BEAL_WIDTH_SUM2_SPLIT = prove
 (`!(r:A ring) (s:N->bool) (p:N->N->bool) c.
        FINITE s /\ (!a b. a IN s /\ b IN s ==> c a b IN ring_carrier r)
        ==> ring_sum r s (\a. ring_sum r s (\b. c a b)) =
            ring_add r
              (ring_sum r s
                 (\a. ring_sum r s (\b. if p a b then ring_0 r else c a b)))
              (ring_sum r s
                 (\a. ring_sum r s (\b. if p a b then c a b else ring_0 r)))`,
  ASM_SMT_TAC[RING_SUM_ADD; RING_SUM; RING_SUM_EQ; RING_0; RING_ADD_LZERO;
    RING_ADD_RZERO]);;

(* The core of BEAL_WIDTH_SETUP_CARRY: a double sum over the same set whose  *)
(* terms vanish outside the pairs INL a, INL b, where they are images of an  *)
(* additive map                                                              *)
let BEAL_WIDTH_CARRY_CORE = prove
 (`!(rp:B ring) (rs:C ring) (ins:C->B) (n:num) (q:num)
    (e:num+num->num+num->B) (h:num->num->C).
        group_homomorphism
          (ring_additive_group rs,ring_additive_group rp) ins /\
        (!a b. a < n /\ b < n
               ==> h a b IN ring_carrier rs /\
                   e (INL a) (INL b) = ins (h a b)) /\
        (!a j. a IN IMAGE INL {a | a < n} UNION IMAGE INR {j | j < q} /\
               j < q
               ==> e a (INR j) = ring_0 rp /\ e (INR j) a = ring_0 rp)
        ==> ring_sum rp (IMAGE INL {a | a < n} UNION IMAGE INR {j | j < q})
              (\a. ring_sum rp
                     (IMAGE INL {a | a < n} UNION IMAGE INR {j | j < q})
                     (\b. e a b)) =
            ins (ring_sum rs {a | a < n}
                   (\a. ring_sum rs {b | b < n} (\b. h a b)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2") o
    REWRITE_RULE[TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`;
                 FORALL_AND_THM]))) THEN
  FIRST_ASSUM(fun th -> MP_TAC(ISPECL
   [`{a:num | a < n}`;
    `\a:num. ring_sum (rs:C ring) {b:num | b < n} (\b. h a b)`]
   (MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_WIDTH_ADDITIVE_SUM) th))) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[BEAL_WIDTH_SUM_INL_INR] THEN
  SUBGOAL_THEN
   `ring_sum (rp:B ring) {j:num | j < q}
      (\j. ring_add rp
             (ring_sum rp {a:num | a < n}
                (\a. (e:num+num->num+num->B) (INR j) (INL a)))
             (ring_sum rp {j':num | j' < q} (\j'. e (INR j) (INR j')))) =
    ring_0 rp`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ_0; RING_ADD_LZERO; RING_0; IN_IMAGE];
    ALL_TAC] THEN
  SIMP_TAC[RING_ADD_RZERO; RING_SUM] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum (rp:B ring) {j:num | j < q}
      (\j. (e:num+num->num+num->B) (INL a) (INR j)) = ring_0 rp`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ_0; IN_IMAGE];
    ALL_TAC] THEN
  SIMP_TAC[RING_ADD_RZERO; RING_SUM] THEN
  FIRST_ASSUM(fun th -> MP_TAC(ISPECL
   [`{b:num | b < n}`; `\b:num. (h:num->num->C) a b`]
   (MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_WIDTH_ADDITIVE_SUM) th))) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_SUM_EQ]);;

type_invention_error := false;;
