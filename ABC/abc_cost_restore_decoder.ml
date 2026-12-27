(* ========================================================================= *)
(* Decoding a packet input up to the stacked tail error (section 12.1 of the *)
(* abc paper). abc_cost_restore_robust is the specification of the modified  *)
(* decoder (with up to beta n arbitrary packet inputs it projects the        *)
(* packets and turns the probe P into Q); ABC_COST_RESTORE_DECODE_MINUS: all *)
(* but the high-discrepancy terms decode to the ideal output, because the    *)
(* discrepancies project to zero; ABC_COST_RESTORE_RESTORING_DECODER: from   *)
(* robust decoding (abc_decoder_has_decode), postcompose with the target     *)
(* probe to restore it.                                                      *)
(*                                                                           *)
(*   abc_cost_restore_robust r n bs vs hs ds beta dec proj plus P Q          *)
(*                                       the specification of the decoder    *)
(*   ABC_COST_RESTORE_DECODE_MINUS       decoding up to the tail             *)
(*   ABC_COST_RESTORE_ROBUST_ZERO        it holds for P = Q = 0              *)
(*   ABC_COST_RESTORE_RESTORING_DECODER  the restoring decoder               *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_decoder_decode.ml).                      *)
(* - Matrices are those of Library/rmatrix.ml over a ring r:A ring (with     *)
(*   field r in ABC_COST_RESTORE_DECODE_MINUS and                            *)
(*   ABC_COST_RESTORE_RESTORING_DECODER); the index sets bs, vs, hs, ds are  *)
(*   sets of any types; the n-tuples that index rows and columns are         *)
(*   functions on the j < n, with the index sets                             *)
(*   cartesian_product {j | j < n} (\j. X); pairs are HOL pairs with CROSS   *)
(*   index sets. The Kronecker product is tr_matrix_kronecker                *)
(*   (Tensor/tr_shared_kronecker_rank.ml), that of a family is               *)
(*   tr_matrix_approx_pi_kronecker over {j | j < n}; matrix products, sums,  *)
(*   differences, 0 and 1 are rmatrix_mul, rmatrix_add, rmatrix_sub,         *)
(*   rmatrix_0, rmatrix_1 (all extensional), so the matrix equations are     *)
(*   equations of HOL functions.                                             *)
(* - abc_cost_restore_robust: the decoder dec is a matrix over the rows      *)
(*   cartesian_product {j | j < n} (\j. bs) CROSS hs and the columns         *)
(*   cartesian_product {j | j < n} (\j. vs) CROSS hs; the projection is the  *)
(*   matrix proj over bs and vs. As in abc_decoder_has_decode, the arbitrary *)
(*   inputs g have entries in the carrier on vs x bs, J is a subset of the   *)
(*   j < n with &(CARD J) <= beta * &n, and g j = plus j (j not in J) is     *)
(*   equality of the entries on vs x bs.                                     *)
(* - The lemmas ask that the matrices have entries in the carrier on their   *)
(*   index sets and that index sets are FINITE (bs, vs, hs in                *)
(*   ABC_COST_RESTORE_DECODE_MINUS; bs, ds, vs, hs in                        *)
(*   ABC_COST_RESTORE_RESTORING_DECODER). The difference S i first - S i j   *)
(*   is rmatrix_sub r hs ds (S i first) (S i j). In                          *)
(*   ABC_COST_RESTORE_RESTORING_DECODER the decoder produced is in rmatrix,  *)
(*   and first IN alts, target IN ls, delta k IN ms for k < n.               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_tail.ml";;
needs "ABC/abc_decoder_decode.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_restore_robust = new_definition
 `abc_cost_restore_robust (r:A ring) (n:num) (bs:B->bool) (vs:V->bool)
       (hs:H->bool) (ds:D->bool) (beta:real) (dec:(num->B)#H->(num->V)#H->A)
       (proj:B->V->A) (plus:num->V->B->A) (P:H->D->A) (Q:H->D->A) <=>
    !(g:num->V->B->A) J.
        (!j v b. j < n /\ v IN vs /\ b IN bs ==> g j v b IN ring_carrier r) /\
        J SUBSET {j | j < n} /\ &(CARD J) <= beta * &n /\
        (!j v b. j < n /\ ~(j IN J) /\ v IN vs /\ b IN bs
                 ==> g j v b = plus j v b)
        ==> rmatrix_mul r
              (cartesian_product {j | j < n} (\j. bs) CROSS hs)
              (cartesian_product {j | j < n} (\j. vs) CROSS hs)
              (cartesian_product {j | j < n} (\j. bs) CROSS ds)
              dec
              (tr_matrix_kronecker r
                 (cartesian_product {j | j < n} (\j. vs))
                 (cartesian_product {j | j < n} (\j. bs)) hs ds
                 (tr_matrix_approx_pi_kronecker r {j | j < n}
                    (\j. vs) (\j. bs) g)
                 P) =
            tr_matrix_kronecker r
              (cartesian_product {j | j < n} (\j. bs))
              (cartesian_product {j | j < n} (\j. bs)) hs ds
              (tr_matrix_approx_pi_kronecker r {j | j < n}
                 (\j. bs) (\j. bs) (\j. rmatrix_mul r bs vs bs proj (g j)))
              Q`;;

let ABC_COST_RESTORE_KRONECKER_EQ_LEMMA = prove
 (`!(r:A ring) (s1:K1->bool) (t1:L1->bool) (s2:K2->bool) (t2:L2->bool)
    a a' b b'.
        (!i j. i IN s1 /\ j IN t1 ==> a i j = a' i j) /\
        (!i j. i IN s2 /\ j IN t2 ==> b i j = b' i j)
        ==> tr_matrix_kronecker r s1 t1 s2 t2 a b =
            tr_matrix_kronecker r s1 t1 s2 t2 a' b'`,
  ASM_SIMP_TAC[tr_matrix_kronecker; RMATRIX_RESTRICTION_EQ; FORALL_PAIR_THM; IN_CROSS]);;

let ABC_COST_RESTORE_KRONECKER_ZERO_LEFT_LEMMA = prove
 (`!(r:A ring) (s1:K1->bool) (t1:L1->bool) (s2:K2->bool) (t2:L2->bool) b.
        (!i j. i IN s2 /\ j IN t2 ==> b i j IN ring_carrier r)
        ==> tr_matrix_kronecker r s1 t1 s2 t2 (rmatrix_0 r s1 t1) b =
            rmatrix_0 r (s1 CROSS s2) (t1 CROSS t2)`,
  ASM_SIMP_TAC[tr_matrix_kronecker; rmatrix_0; RMATRIX_RESTRICTION_EQ; FORALL_PAIR_THM;
    IN_CROSS; RESTRICTION; RING_MUL_LZERO]);;

let ABC_COST_RESTORE_KRONECKER_SUM_LEMMA = prove
 (`!(r:A ring) (s1:K1->bool) (t1:L1->bool) (s2:K2->bool) (t2:L2->bool)
    (d:P->bool) f b.
        FINITE d /\
        (!p i j. p IN d /\ i IN s1 /\ j IN t1 ==> f p i j IN ring_carrier r) /\
        (!i j. i IN s2 /\ j IN t2 ==> b i j IN ring_carrier r)
        ==> tr_matrix_kronecker r s1 t1 s2 t2 (rmatrix_sum r s1 t1 d f) b =
            rmatrix_sum r (s1 CROSS s2) (t1 CROSS t2) d
              (\p. tr_matrix_kronecker r s1 t1 s2 t2 (f p) b)`,
  ASM_SIMP_TAC[tr_matrix_kronecker; rmatrix_sum; RMATRIX_RESTRICTION_EQ; FORALL_PAIR_THM;
    IN_CROSS; RESTRICTION; RING_SUM_RMUL]);;

let ABC_COST_RESTORE_FINITE_CP_LEMMA = prove
 (`!n (s:B->bool).
        FINITE s ==> FINITE(cartesian_product {j:num | j < n} (\j. s))`,
  ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT; FINITE_RESTRICT; FINITE_NUMSEG_LT]);;

let ABC_COST_RESTORE_PI_KRONECKER_ENTRY_LEMMA = prove
 (`!(r:A ring) (u:I->bool) (mu:I->K->bool) (nu:I->L->bool) a i j.
        i IN cartesian_product u mu /\ j IN cartesian_product u nu
        ==> tr_matrix_approx_pi_kronecker r u mu nu a i j IN ring_carrier r`,
  SMT_TAC[TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX; IN_RMATRIX]);;

let ABC_COST_RESTORE_SUM_UNION_LEMMA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (d1:P->bool) d2 f.
        FINITE d1 /\ FINITE d2 /\ DISJOINT d1 d2
        ==> rmatrix_sum r s t (d1 UNION d2) f =
            rmatrix_add r s t (rmatrix_sum r s t d1 f)
                              (rmatrix_sum r s t d2 f)`,
  REWRITE_TAC[rmatrix_sum; rmatrix_add; RMATRIX_RESTRICTION_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; RING_SUM_UNION]);;

let ABC_COST_RESTORE_MUL_SUB_ZERO_LEMMA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) p a b.
        FINITE t /\ p IN rmatrix r s t /\
        a IN rmatrix r t s /\ b IN rmatrix r t s /\
        rmatrix_mul r s t s p a = rmatrix_1 r s /\
        rmatrix_mul r s t s p b = rmatrix_1 r s
        ==> rmatrix_mul r s t s p (rmatrix_sub r t s a b) = rmatrix_0 r s s`,
  ASM_SMT_TAC[RMATRIX_SUB_ADD_NEG; RMATRIX_ADD_LDISTRIB; RMATRIX_NEG; RMATRIX_MUL_RNEG;
    RMATRIX_ADD_RNEG; RMATRIX_1]);;

let ABC_COST_RESTORE_MUL_KRONECKER_SUM_LEMMA = prove
 (`!(r:A ring) (u:M->bool) (s1:K1->bool) (t1:L1->bool) (s2:K2->bool)
    (t2:L2->bool) (d:P->bool) x f b.
        FINITE d /\ FINITE s1 /\ FINITE s2 /\
        x IN rmatrix r u (s1 CROSS s2) /\
        (!p i j. p IN d /\ i IN s1 /\ j IN t1 ==> f p i j IN ring_carrier r) /\
        (!i j. i IN s2 /\ j IN t2 ==> b i j IN ring_carrier r)
        ==> rmatrix_mul r u (s1 CROSS s2) (t1 CROSS t2) x
              (tr_matrix_kronecker r s1 t1 s2 t2 (rmatrix_sum r s1 t1 d f) b) =
            rmatrix_sum r u (t1 CROSS t2) d
              (\p. rmatrix_mul r u (s1 CROSS s2) (t1 CROSS t2) x
                     (tr_matrix_kronecker r s1 t1 s2 t2 (f p) b))`,
  ASM_SMT_TAC[ABC_COST_RESTORE_KRONECKER_SUM_LEMMA; RMATRIX_SUM_LMUL; FINITE_CROSS;
    TR_MATRIX_KRONECKER_IN_RMATRIX]);;

let ABC_COST_RESTORE_DECODE_MINUS = prove
 (`!(r:A ring) n (bs:B->bool) (vs:V->bool) (hs:H->bool) (ds:D->bool) beta
    dec proj minus plus P Q.
        field r /\ FINITE bs /\ FINITE vs /\ FINITE hs /\ &0 <= beta /\
        proj IN rmatrix r bs vs /\
        (!j. j < n
             ==> minus j IN rmatrix r vs bs /\ plus j IN rmatrix r vs bs) /\
        (!h d. h IN hs /\ d IN ds
               ==> P h d IN ring_carrier r /\ Q h d IN ring_carrier r) /\
        dec IN rmatrix r (cartesian_product {j | j < n} (\j. bs) CROSS hs)
                         (cartesian_product {j | j < n} (\j. vs) CROSS hs) /\
        (!j. j < n
             ==> rmatrix_mul r bs vs bs proj (minus j) = rmatrix_1 r bs) /\
        (!j. j < n
             ==> rmatrix_mul r bs vs bs proj (plus j) = rmatrix_1 r bs) /\
        abc_cost_restore_robust r n bs vs hs ds beta dec proj plus P Q
        ==> rmatrix_mul r
              (cartesian_product {j | j < n} (\j. bs) CROSS hs)
              (cartesian_product {j | j < n} (\j. vs) CROSS hs)
              (cartesian_product {j | j < n} (\j. bs) CROSS ds)
              dec
              (tr_matrix_kronecker r
                 (cartesian_product {j | j < n} (\j. vs))
                 (cartesian_product {j | j < n} (\j. bs)) hs ds
                 (tr_matrix_approx_pi_kronecker r {j | j < n}
                    (\j. vs) (\j. bs) minus)
                 P) =
            rmatrix_add r
              (cartesian_product {j | j < n} (\j. bs) CROSS hs)
              (cartesian_product {j | j < n} (\j. bs) CROSS ds)
              (tr_matrix_kronecker r
                 (cartesian_product {j | j < n} (\j. bs))
                 (cartesian_product {j | j < n} (\j. bs)) hs ds
                 (rmatrix_1 r (cartesian_product {j | j < n} (\j. bs))) Q)
              (rmatrix_mul r
                 (cartesian_product {j | j < n} (\j. bs) CROSS hs)
                 (cartesian_product {j | j < n} (\j. vs) CROSS hs)
                 (cartesian_product {j | j < n} (\j. bs) CROSS ds)
                 dec
                 (tr_matrix_kronecker r
                    (cartesian_product {j | j < n} (\j. vs))
                    (cartesian_product {j | j < n} (\j. bs)) hs ds
                    (abc_cost_tail r n vs bs beta minus plus)
                    P))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_cost_tail] THEN
  SUBGOAL_THEN
   `!j v b. j < n /\ v IN vs /\ b IN bs
            ==> (minus:num->V->B->A) j v b IN ring_carrier r /\
                (plus:num->V->B->A) j v b IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[RMATRIX_ENTRY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(cartesian_product {j:num | j < n} (\j. (bs:B->bool))) /\
    FINITE(cartesian_product {j:num | j < n} (\j. (vs:V->bool))) /\
    FINITE {J | J SUBSET {j:num | j < n}}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_RESTORE_FINITE_CP_LEMMA; FINITE_POWERSET;
                 FINITE_NUMSEG_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_matrix_approx_pi_kronecker (r:A ring) {j | j < n} (\j. vs) (\j. bs)
      (minus:num->V->B->A) =
    rmatrix_sum r (cartesian_product {j | j < n} (\j. vs))
      (cartesian_product {j | j < n} (\j. bs)) {J | J SUBSET {j | j < n}}
      (\J. tr_matrix_approx_pi_kronecker r {j | j < n} (\j. vs) (\j. bs)
             (\j. if j IN J then rmatrix_sub r vs bs (minus j) (plus j)
                  else plus j))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `{j:num | j < n}`; `(\j:num. (vs:V->bool))`;
                   `(\j:num. (bs:B->bool))`;
                   `\j:num. rmatrix_sub (r:A ring) (vs:V->bool) (bs:B->bool)
                              ((minus:num->V->B->A) j)
                              ((plus:num->V->B->A) j)`;
                   `plus:num->V->B->A`]
       TR_MATRIX_APPROX_PI_KRONECKER_MULTI_ADD_UNIV) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RMATRIX_SUB] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ THEN
    ASM_SMT_TAC[RMATRIX_ADD_COMPONENT; RMATRIX_SUB_COMPONENT; ring_sub;
      RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG; RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {J | J SUBSET {j:num | j < n} /\ &(CARD J) <= beta * &n} /\
    FINITE {J | J SUBSET {j:num | j < n} /\ beta * &n < &(CARD J)}`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_COST_RESTORE_MUL_KRONECKER_SUM_LEMMA;
               ABC_COST_RESTORE_PI_KRONECKER_ENTRY_LEMMA] THEN
  SUBGOAL_THEN
   `{J | J SUBSET {j:num | j < n}} =
    {J | J SUBSET {j:num | j < n} /\ &(CARD J) <= beta * &n} UNION
    {J | J SUBSET {j:num | j < n} /\ beta * &n < &(CARD J)}`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; GSYM REAL_NOT_LE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_COST_RESTORE_SUM_UNION_LEMMA o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY;
                    GSYM REAL_NOT_LE] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_cost_restore_robust]) THEN
  TRANS_TAC EQ_TRANS
   `rmatrix_sum (r:A ring)
      (cartesian_product {j | j < n} (\j. (bs:B->bool)) CROSS (hs:H->bool))
      (cartesian_product {j | j < n} (\j. bs) CROSS (ds:D->bool))
      {J | J SUBSET {j:num | j < n} /\ &(CARD J) <= beta * &n}
      (\J. if J = {}
           then tr_matrix_kronecker r (cartesian_product {j | j < n} (\j. bs))
                  (cartesian_product {j | j < n} (\j. bs)) hs ds
                  (rmatrix_1 r (cartesian_product {j | j < n} (\j. bs)))
                  (Q:H->D->A)
           else rmatrix_0 r (cartesian_product {j | j < n} (\j. bs) CROSS hs)
                  (cartesian_product {j | j < n} (\j. bs) CROSS ds))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RMATRIX_SUM_EQ THEN X_GEN_TAC `J:num->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`\j. if j IN J then rmatrix_sub (r:A ring) vs bs
                            ((minus:num->V->B->A) j) (plus j)
           else (plus:num->V->B->A) j`; `J:num->bool`]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RMATRIX_SUB_COMPONENT; RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[NOT_IN_EMPTY; GSYM TR_MATRIX_APPROX_PI_KRONECKER_ONE;
        FINITE_NUMSEG_LT] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `k:num` o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    SUBGOAL_THEN `(k:num) < n` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `tr_matrix_approx_pi_kronecker (r:A ring) {j:num | j < n}
        (\j. (bs:B->bool)) (\j. bs)
        (\j. rmatrix_mul r bs (vs:V->bool) bs (proj:B->V->A)
               (if j IN J
                then rmatrix_sub r vs bs ((minus:num->V->B->A) j) (plus j)
                else plus j)) =
      rmatrix_0 r (cartesian_product {j | j < n} (\j. bs))
                  (cartesian_product {j | j < n} (\j. bs))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TR_MATRIX_APPROX_PI_KRONECKER_EQ_ZERO THEN
      EXISTS_TAC `k:num` THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; ABC_COST_RESTORE_MUL_SUB_ZERO_LEMMA;
        rmatrix_0; RESTRICTION];
      ASM_SIMP_TAC[ABC_COST_RESTORE_KRONECKER_ZERO_LEFT_LEMMA]];
    MATCH_MP_TAC RMATRIX_SUM_DELTA THEN
    ASM_SMT_TAC[CARD_CLAUSES; REAL_LE_MUL; TR_MATRIX_KRONECKER_IN_RMATRIX; RMATRIX_1;
      IN_RMATRIX]]);;

let ABC_COST_RESTORE_KRONECKER_ZERO_LEMMA = prove
 (`!(r:A ring) (s1:K1->bool) (t1:L1->bool) (s2:K2->bool) (t2:L2->bool) a.
        (!i j. i IN s1 /\ j IN t1 ==> a i j IN ring_carrier r)
        ==> tr_matrix_kronecker r s1 t1 s2 t2 a (rmatrix_0 r s2 t2) =
            rmatrix_0 r (s1 CROSS s2) (t1 CROSS t2)`,
  ASM_SIMP_TAC[tr_matrix_kronecker; rmatrix_0; RESTRICTION_EXTENSION; FORALL_PAIR_THM;
    IN_CROSS; RESTRICTION; RING_MUL_RZERO]);;

let ABC_COST_RESTORE_MUL_ZERO_LEMMA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a.
        (!i j. i IN s /\ j IN t ==> a i j IN ring_carrier r)
        ==> rmatrix_mul r s t u a (rmatrix_0 r t u) = rmatrix_0 r s u`,
  ASM_SIMP_TAC[rmatrix_mul; rmatrix_0; RESTRICTION_EXTENSION; RING_SUM_EQ_0; RESTRICTION;
    RING_MUL_RZERO]);;

let ABC_COST_RESTORE_ROBUST_ZERO = prove
 (`!(r:A ring) n (bs:B->bool) (vs:V->bool) (hs:H->bool) (ds:D->bool) beta
    dec proj plus.
        (!x y. x IN cartesian_product {j | j < n} (\j. bs) CROSS hs /\
               y IN cartesian_product {j | j < n} (\j. vs) CROSS hs
               ==> dec x y IN ring_carrier r)
        ==> abc_cost_restore_robust r n bs vs hs ds beta dec proj plus
              (rmatrix_0 r hs ds) (rmatrix_0 r hs ds)`,
  ASM_SMT_TAC[abc_cost_restore_robust; ABC_COST_RESTORE_KRONECKER_ZERO_LEMMA; IN_RMATRIX;
    TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX; ABC_COST_RESTORE_MUL_ZERO_LEMMA]);;

let ABC_COST_RESTORE_RESTORING_DECODER = prove
 (`!(r:A ring) n (hs:H->bool) (ds:D->bool) (bs:B->bool) (vs:V->bool)
    (ls:I->bool) (alts:J->bool) (ms:C->bool) beta S first proj g target
    (delta:num->C).
        field r /\ FINITE bs /\ FINITE ds /\ FINITE vs /\ FINITE hs /\
        (!i a h d. i IN ls /\ a IN alts /\ h IN hs /\ d IN ds
                   ==> S i a h d IN ring_carrier r) /\
        proj IN rmatrix r bs vs /\
        (!i j c. i IN ls /\ j < n /\ c IN ms
                 ==> g i j c IN rmatrix r vs bs) /\
        first IN alts /\ target IN ls /\ (!k. k < n ==> delta k IN ms) /\
        abc_decoder_has_decode r n hs ds bs vs ls alts ms beta S first proj g
        ==> ?dec. dec IN rmatrix r
                           (cartesian_product {j | j < n} (\j. bs) CROSS hs)
                           (cartesian_product {j | j < n} (\j. vs) CROSS hs) /\
                  (!i j. i IN ls /\ j IN alts
                         ==> abc_cost_restore_robust r n bs vs hs ds beta dec
                               proj (\k. g i k (delta k))
                               (rmatrix_sub r hs ds (S i first) (S i j))
                               (rmatrix_0 r hs ds)) /\
                  abc_cost_restore_robust r n bs vs hs ds beta dec proj
                    (\k. g target k (delta k)) (S target first)
                    (S target first)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`target:I`; `delta:num->C`] o
                REWRITE_RULE[abc_decoder_has_decode]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dec0:(num->B)#D->(num->V)#H->A`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `FINITE(cartesian_product {j:num | j < n} (\j. (bs:B->bool))) /\
    FINITE(cartesian_product {j:num | j < n} (\j. (vs:V->bool)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_RESTORE_FINITE_CP_LEMMA]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION hs (\i. RESTRICTION ds (\j. (S:I->J->H->D->A) target first i j))
    IN rmatrix r hs ds`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_RESTRICTION]; ALL_TAC] THEN
  EXISTS_TAC
   `rmatrix_mul (r:A ring)
      (cartesian_product {j | j < n} (\j. (bs:B->bool)) CROSS (hs:H->bool))
      (cartesian_product {j | j < n} (\j. bs) CROSS (ds:D->bool))
      (cartesian_product {j | j < n} (\j. (vs:V->bool)) CROSS hs)
      (tr_matrix_kronecker r
         (cartesian_product {j | j < n} (\j. bs))
         (cartesian_product {j | j < n} (\j. bs)) hs ds
         (rmatrix_1 r (cartesian_product {j | j < n} (\j. bs)))
         (RESTRICTION hs (\i. RESTRICTION ds
            (\j. (S:I->J->H->D->A) target first i j))))
      (dec0:(num->B)#D->(num->V)#H->A)` THEN
  REWRITE_TAC[RMATRIX_MUL; abc_cost_restore_robust] THEN
  REPEAT STRIP_TAC THEN
  (W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand) RMATRIX_MUL_ASSOC
                                      (lhand w))) THEN
   ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_CROSS; TR_MATRIX_KRONECKER_IN_RMATRIX;
     ABC_COST_RESTORE_PI_KRONECKER_ENTRY_LEMMA; RMATRIX_SUB_COMPONENT; RING_SUB;
       RMATRIX_1; IN_RMATRIX];
    DISCH_THEN(SUBST1_TAC o SYM)]) THENL
   [ASM_SMT_TAC[RMATRIX_MUL_RZERO; ABC_COST_RESTORE_KRONECKER_ZERO_LEMMA;
     ABC_COST_RESTORE_PI_KRONECKER_ENTRY_LEMMA; TR_MATRIX_KRONECKER_IN_RMATRIX;
       RMATRIX_1; IN_RMATRIX];
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`target:I`; `g':num->V->B->A`; `J:num->bool`]) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[TR_MATRIX_KRONECKER_MUL; RMATRIX_1;
      TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX; RMATRIX_MUL_LID; RMATRIX_MUL_RID] THEN
    MATCH_MP_TAC ABC_COST_RESTORE_KRONECKER_EQ_LEMMA THEN
    SIMP_TAC[RESTRICTION]]);;
