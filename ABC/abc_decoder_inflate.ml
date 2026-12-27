(* ========================================================================= *)
(* Reading blockwise coefficients of a polynomial matrix (robust decoding,   *)
(* paper, section 6): a polynomial matrix F becomes a larger scalar matrix   *)
(* recording the coefficients of M F for each chosen test monomial M. This   *)
(* commutes with right multiplication by scalar matrices; feeding blockwise  *)
(* product inputs (Kronecker products) attached to blockwise substitutions   *)
(* reduces the decoder identity to local coefficient identities after        *)
(* substitution (ABC_DECODER_INFLATE_CORRECT).                               *)
(*                                                                           *)
(* The constants: abc_decoder_in_blocks r f (the blockwise substitution, a   *)
(* function on polynomials; a ring homomorphism: ABC_DECODER_IN_BLOCKS_HOM), *)
(* abc_decoder_subst_matrix r vs addr f (the substitution matrix),           *)
(* abc_decoder_joint u addr v (the joint monomial:                           *)
(* abc_decoder_join_add_equiv u (addr o v), of ABC/abc_decoder_block.ml),    *)
(* abc_decoder_coeff_row u addr g v (the coefficient of g at the joint       *)
(* monomial of v), abc_decoder_test_monomial r u addr incl b (the test       *)
(* monomial) and abc_decoder_inflate r u bs vs ds rs addr incl FF (the       *)
(* inflated matrix).                                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials as in ABC/abc_witt_weight.ml and ABC/abc_witt_defs.ml:      *)
(*   polynomials over r:A ring in all variables of a type, ring_polynomial r *)
(*   f; the variables have the type X, the blocks are a FINITE set           *)
(*   u:I->bool, polynomials in the product variables are functions           *)
(*   (I#X->num)->A. The evaluation of g at y is                              *)
(*   poly_extend (r,poly_ring r (:W)) (poly_const r) y g; the renaming of    *)
(*   variables is tr_mv_polynomial_rename of                                 *)
(*   Tensor/tr_shared_mv_polynomial_sum.ml; a monomial is                    *)
(*   tr_mv_polynomial_monomial r m a; the coefficient of g at m is g m.      *)
(* - Matrices as in ABC/abc_decoder_decode.ml (Library/rmatrix.ml, index     *)
(*   sets): the index sets are vs (addresses), bs, ds, rs; the families of   *)
(*   addresses over the blocks are cartesian_product u (\i. vs); the         *)
(*   Kronecker product of a family is tr_matrix_approx_pi_kronecker, the     *)
(*   Kronecker product tr_matrix_kronecker                                   *)
(*   (Tensor/tr_shared_kronecker_rank.ml). A polynomial matrix times a       *)
(*   scalar matrix S is rmatrix_mul over poly_ring r (:I#X) with             *)
(*   rmatrix_map (poly_const r) of S.                                        *)
(* - In ABC_DECODER_INFLATE_CORRECT the typing is explicit (finite index     *)
(*   sets, entries of S, target, P i, Q i in the carrier, polynomial entries *)
(*   of FF and substitutions f i x, finitely supported addresses, incl into  *)
(*   vs); addr is injective on vs; the matrix equations                      *)
(*   P i = abc_decoder_subst_matrix r vs addr (f i) times Q i are entrywise  *)
(*   on vs x bs; the residual g is bound by a let; its monomials are joint   *)
(*   monomials abc_decoder_joint u addr v with v in                          *)
(*   cartesian_product u (\i. vs); the vanishing condition ranges over v, c  *)
(*   in the cartesian products (where tr_matrix_approx_pi_kronecker is       *)
(*   defined).                                                               *)
(* - The lemmas of the proof are ABC_DECODER_IN_BLOCKS_... and               *)
(*   ABC_DECODER_INFLATE_... .                                               *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_block.ml";;
needs "Tensor/tr_matrix_approx_pi_kronecker.ml";;
needs "ABC/abc_decoder_decode.ml";;
needs "Tensor/tr_shared_kronecker_rank.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Blockwise substitution.                                                   *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_in_blocks = new_definition
 `abc_decoder_in_blocks (r:A ring) (f:I->X->(X->num)->A)
                        (g:(I#X->num)->A) =
        poly_extend (r,poly_ring r (:I#X)) (poly_const r)
          (\x. tr_mv_polynomial_rename r (\y. (FST x,y))
                                        (f (FST x) (SND x))) g`;;

let ABC_DECODER_IN_BLOCKS_ALT = prove
 (`!(r:A ring) (f:I->X->(X->num)->A).
        abc_decoder_in_blocks r f =
        poly_extend (r,poly_ring r (:I#X)) (poly_const r)
          (\x. tr_mv_polynomial_rename r (\y. (FST x,y))
                                        (f (FST x) (SND x)))`,
  REWRITE_TAC[FUN_EQ_THM; abc_decoder_in_blocks]);;

let ABC_DECODER_IN_BLOCKS_HOM = prove
 (`!(r:A ring) (f:I->X->(X->num)->A).
        ring_homomorphism (poly_ring r (:I#X),poly_ring r (:I#X))
                          (abc_decoder_in_blocks r f)`,
  ASM_SMT_TAC[ABC_DECODER_IN_BLOCKS_ALT; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST; tr_mv_polynomial_rename; POLY_EXTEND]);;

let ABC_DECODER_IN_BLOCKS_RENAME = prove
 (`!(r:A ring) (f:I->X->(X->num)->A) i g.
        ring_polynomial r g /\ (!x. ring_polynomial r (f i x))
        ==> abc_decoder_in_blocks r f
              (tr_mv_polynomial_rename r (\y. (i,y)) g) =
            tr_mv_polynomial_rename r (\y. (i,y))
              (poly_extend (r,poly_ring r (:X)) (poly_const r) (f i) g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`abc_decoder_in_blocks (r:A ring) (f:I->X->(X->num)->A) o
     tr_mv_polynomial_rename r (\y:X. (i:I,y))`;
    `tr_mv_polynomial_rename r (\y:X. (i:I,y)) o
     poly_extend (r,poly_ring r (:X)) (poly_const r)
       ((f:I->X->(X->num)->A) i)`;
    `r:A ring`; `(:X)`; `poly_ring (r:A ring) (:I#X)`]
   RING_HOMOMORPHISMS_EQ_FROM_POLY_RING) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]] THEN
  SUBGOAL_THEN
   `!x. (f:I->X->(X->num)->A) i x IN ring_carrier(poly_ring r (:X))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; ABC_DECODER_IN_BLOCKS_HOM;
      TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM];
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM;
      RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST];
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_RENAME_CONST; POLY_EXTEND_CONST;
      RING_HOMOMORPHISM_POLY_CONST; ABC_DECODER_IN_BLOCKS_ALT];
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_RENAME_VAR; ABC_DECODER_IN_BLOCKS_ALT;
      POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST; tr_mv_polynomial_rename;
      POLY_EXTEND]]);;

(* ------------------------------------------------------------------------- *)
(* Substitution matrices, joint monomials, coefficient rows.                 *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_subst_matrix = new_definition
 `abc_decoder_subst_matrix (r:A ring) (vs:V->bool) (addr:V->X->num)
                           (f:X->(X->num)->A) =
        RESTRICTION vs (\v. RESTRICTION vs (\w.
          poly_extend (r,poly_ring r (:X)) (poly_const r) f
            (tr_mv_polynomial_monomial r (addr v) (ring_1 r)) (addr w)))`;;

let abc_decoder_joint = new_definition
 `abc_decoder_joint (u:I->bool) (addr:V->X->num) (v:I->V) =
        abc_decoder_join_add_equiv u (addr o v)`;;

let abc_decoder_coeff_row = new_definition
 `abc_decoder_coeff_row (u:I->bool) (addr:V->X->num) (g:(I#X->num)->A)
                        (v:I->V) =
        g (abc_decoder_joint u addr v)`;;

(* ------------------------------------------------------------------------- *)
(* Test monomials and the inflated matrix.                                   *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_test_monomial = new_definition
 `abc_decoder_test_monomial (r:A ring) (u:I->bool) (addr:V->X->num)
                            (incl:B->V) (b:I->B) =
        tr_mv_polynomial_monomial r (abc_decoder_joint u addr (incl o b))
                                  (ring_1 r)`;;

let abc_decoder_inflate = new_definition
 `abc_decoder_inflate (r:A ring) (u:I->bool) (bs:B->bool) (vs:V->bool)
                      (ds:D->bool) (rs:R->bool) (addr:V->X->num) (incl:B->V)
                      (FF:D->R->(I#X->num)->A) =
        RESTRICTION (cartesian_product u (\i. bs) CROSS ds)
          (\x. RESTRICTION (cartesian_product u (\i. vs) CROSS rs)
             (\y. abc_decoder_coeff_row u addr
                    (poly_mul r
                       (abc_decoder_test_monomial r u addr incl (FST x))
                       (FF (SND x) (SND y)))
                    (FST y)))`;;

(* ------------------------------------------------------------------------- *)
(* Correctness criterion, entrywise on the residual polynomials.             *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_INFLATE_IN_POLY_UNIV = prove
 (`!(r:A ring) (f:(W->num)->A).
        f IN ring_carrier(poly_ring r (:W)) <=> ring_polynomial r f`,
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let ABC_DECODER_INFLATE_JOIN_FINITE = prove
 (`!(u:I->bool) (d:I->X->num).
        FINITE u /\ (!i. i IN u ==> FINITE(monomial_vars (d i)))
        ==> FINITE(monomial_vars (abc_decoder_join_add_equiv u d))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(i,x) | i IN u /\ x IN monomial_vars ((d:I->X->num) i)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; monomial_vars;
      IN_ELIM_THM; abc_decoder_join_add_equiv] THEN
    MESON_TAC[]]);;

let ABC_DECODER_INFLATE_JOINT_FINITE = prove
 (`!(u:I->bool) (vs:V->bool) (addr:V->X->num) v.
        FINITE u /\ (!v. v IN vs ==> FINITE(monomial_vars (addr v))) /\
        v IN cartesian_product u (\i. vs)
        ==> FINITE(monomial_vars (abc_decoder_joint u addr v))`,
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; abc_decoder_joint;
    ABC_DECODER_INFLATE_JOIN_FINITE; o_THM]);;

let ABC_DECODER_INFLATE_JOINT_INJ = prove
 (`!(u:I->bool) (vs:V->bool) (addr:V->X->num).
        (!v w. v IN vs /\ w IN vs /\ addr v = addr w ==> v = w)
        ==> !v w. v IN cartesian_product u (\i. vs) /\
                  w IN cartesian_product u (\i. vs)
                  ==> (abc_decoder_joint u addr v = abc_decoder_joint u addr w
                       <=> v = w)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[abc_decoder_joint;
    abc_decoder_join_add_equiv; FUN_EQ_THM; FORALL_PAIR_THM; o_THM]) THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC [`u:I->bool`; `\i:I. (vs:V->bool)`] THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; FUN_EQ_THM]);;

let ABC_DECODER_INFLATE_JOINT_RESTRICT = prove
 (`!(u:I->bool) (addr:V->X->num) g.
        abc_decoder_joint u addr (RESTRICTION u g) =
        abc_decoder_joint u addr g`,
  ASM_SIMP_TAC[abc_decoder_joint; abc_decoder_join_add_equiv; o_THM;
    RESTRICTION]);;

let ABC_DECODER_INFLATE_MONO_IN = prove
 (`!(r:A ring) (u:I->bool) (vs:V->bool) (addr:V->X->num) v a.
        FINITE u /\ (!v. v IN vs ==> FINITE(monomial_vars (addr v))) /\
        v IN cartesian_product u (\i. vs) /\ a IN ring_carrier r
        ==> tr_mv_polynomial_monomial r (abc_decoder_joint u addr v) a IN
            ring_carrier(poly_ring r (:I#X))`,
  ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING;
    ABC_DECODER_INFLATE_JOINT_FINITE]);;

let ABC_DECODER_INFLATE_SUM_JOINT = prove
 (`!(r:A ring) (u:I->bool) (vs:V->bool) (addr:V->X->num) g.
        FINITE u /\ FINITE vs /\
        (!v w. v IN vs /\ w IN vs /\ addr v = addr w ==> v = w) /\
        (!v. v IN vs ==> FINITE(monomial_vars (addr v))) /\
        ring_polynomial r g /\
        (!m. ~(g m = ring_0 r)
             ==> ?v. v IN cartesian_product u (\i. vs) /\
                     m = abc_decoder_joint u addr v)
        ==> g = ring_sum (poly_ring r (:I#X)) (cartesian_product u (\i. vs))
                  (\v. tr_mv_polynomial_monomial r
                         (abc_decoder_joint u addr v)
                         (g (abc_decoder_joint u addr v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP ABC_DECODER_INFLATE_JOINT_INJ) THEN
  SUBGOAL_THEN `!m. (g:(I#X->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:I#X->num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC
       ABC_DECODER_INFLATE_MONO_IN THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY] THEN
  ASM_CASES_TAC
   `?v. v IN cartesian_product (u:I->bool) (\i. (vs:V->bool)) /\
        m = abc_decoder_joint u (addr:V->X->num) v` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v0:I->V` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_SUM_DELTA];
    ASM_SMT_TAC[RING_SUM_EQ_0]]);;

let ABC_DECODER_INFLATE_JOINT_ACTION = prove
 (`!(r:A ring) (u:I->bool) (vs:V->bool) (addr:V->X->num)
    (f:I->X->(X->num)->A) v w.
        FINITE u /\ (!v. v IN vs ==> FINITE(monomial_vars (addr v))) /\
        (!i x. i IN u ==> ring_polynomial r (f i x)) /\
        v IN cartesian_product u (\i. vs) /\
        w IN cartesian_product u (\i. vs)
        ==> abc_decoder_in_blocks r f
              (tr_mv_polynomial_monomial r (abc_decoder_joint u addr v)
                 (ring_1 r))
              (abc_decoder_joint u addr w) =
            ring_product r u
              (\i. poly_extend (r,poly_ring r (:X)) (poly_const r) (f i)
                     (tr_mv_polynomial_monomial r (addr (v i)) (ring_1 r))
                     (addr (w i)))`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
  MP_TAC(ISPECL [`r:A ring`; `u:I->bool`; `(addr:V->X->num) o (v:I->V)`;
                 `\i:I. ring_1 (r:A ring)`] ABC_DECODER_PROD_RENAME_MONOMIAL)
                     THEN
  ASM_SIMP_TAC[o_THM; RING_1; RING_PRODUCT_1; GSYM abc_decoder_joint] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!i. i IN u
        ==> ring_polynomial r
              (tr_mv_polynomial_monomial r ((addr:V->X->num) ((v:I->V) i))
                 (ring_1 r):(X->num)->A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(:X)`; `(addr:V->X->num) ((v:I->V) i)`;
                   `ring_1 (r:A ring)`]
                       TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING) THEN
    ASM_SIMP_TAC[RING_1; SUBSET_UNIV; POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i. tr_mv_polynomial_rename r (\x:X. (i:I,x))
          (tr_mv_polynomial_monomial r ((addr:V->X->num) ((v:I->V) i))
             (ring_1 (r:A ring)))`; `u:I->bool`]
   (MATCH_MP RING_HOMOMORPHISM_PRODUCT
     (SPEC_ALL ABC_DECODER_IN_BLOCKS_HOM)))
         THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_mv_polynomial_rename; POLY_EXTEND];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN
   `ring_product (poly_ring r (:I#X)) u
      (\x. abc_decoder_in_blocks r (f:I->X->(X->num)->A)
             (tr_mv_polynomial_rename r (\y. x,y)
                (tr_mv_polynomial_monomial r ((addr:V->X->num) ((v:I->V) x))
                   (ring_1 r)))) =
    ring_product (poly_ring r (:I#X)) u
      (\x. tr_mv_polynomial_rename r (\y. x,y)
             (poly_extend (r,poly_ring r (:X)) (poly_const r) (f x)
                (tr_mv_polynomial_monomial r (addr (v x)) (ring_1 r))))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ; ABC_DECODER_IN_BLOCKS_RENAME];
    ALL_TAC] THEN
  REWRITE_TAC[abc_decoder_joint] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:I->bool`;
    `\i:I. poly_extend (r,poly_ring r (:X)) (poly_const r)
             ((f:I->X->(X->num)->A) i)
             (tr_mv_polynomial_monomial r ((addr:V->X->num) ((v:I->V) i))
                (ring_1 r))`;
    `(addr:V->X->num) o (w:I->V)`] ABC_DECODER_COEFF_PROD_RENAME) THEN
  ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[ABC_DECODER_INFLATE_IN_POLY_UNIV;
    POLY_EXTEND]);;

let ABC_DECODER_INFLATE_MONO_SCALE = prove
 (`!(r:A ring) (n:V->num) a.
        FINITE(monomial_vars n) /\ a IN ring_carrier r
        ==> tr_mv_polynomial_monomial r n a =
            poly_mul r (poly_const r a)
              (tr_mv_polynomial_monomial r n (ring_1 r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (ISPEC `(:V)` (INST_TYPE [`:V`,`:V`] (SPEC `r:A ring`
       TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY))) o rand o snd) THEN
  ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1;
    TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY; RING_MUL_RID; RING_MUL_RZERO]);;

let ABC_DECODER_INFLATE_TRANSLATE = prove
 (`!(r:A ring) (u:I->bool) (vs:V->bool) (addr:V->X->num)
    (f:I->X->(X->num)->A) g w.
        FINITE u /\ FINITE vs /\
        (!v w. v IN vs /\ w IN vs /\ addr v = addr w ==> v = w) /\
        (!v. v IN vs ==> FINITE(monomial_vars (addr v))) /\
        (!i x. i IN u ==> ring_polynomial r (f i x)) /\
        ring_polynomial r g /\
        (!m. ~(g m = ring_0 r)
             ==> ?v. v IN cartesian_product u (\i. vs) /\
                     m = abc_decoder_joint u addr v) /\
        w IN cartesian_product u (\i. vs)
        ==> abc_decoder_in_blocks r f g (abc_decoder_joint u addr w) =
            ring_sum r (cartesian_product u (\i. vs))
              (\v. ring_mul r (g (abc_decoder_joint u addr v))
                     (ring_product r u
                        (\i. poly_extend (r,poly_ring r (:X)) (poly_const r)
                               (f i)
                               (tr_mv_polynomial_monomial r (addr (v i))
                                  (ring_1 r))
                               (addr (w i)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_DECODER_INFLATE_SUM_JOINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
    [th]) THEN
  SUBGOAL_THEN `FINITE(cartesian_product (u:I->bool) (\i. (vs:V->bool)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. (g:(I#X->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\v. tr_mv_polynomial_monomial r
           (abc_decoder_joint (u:I->bool) (addr:V->X->num) v)
           ((g:(I#X->num)->A) (abc_decoder_joint u addr v))`;
    `cartesian_product (u:I->bool) (\i. (vs:V->bool))`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
     (SPEC_ALL ABC_DECODER_IN_BLOCKS_HOM)))
         THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC
       ABC_DECODER_INFLATE_MONO_IN THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM; ABC_DECODER_IN_BLOCKS_ALT; POLY_EXTEND];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:I->V` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `FINITE(monomial_vars(abc_decoder_joint (u:I->bool) (addr:V->X->num) v))`
  ASSUME_TAC THENL [ASM_SMT_TAC[ABC_DECODER_INFLATE_JOINT_FINITE];
                    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_DECODER_INFLATE_MONO_SCALE] THEN
  MP_TAC(ISPECL [`poly_const r ((g:(I#X->num)->A)
                     (abc_decoder_joint (u:I->bool) (addr:V->X->num) v)):
                   (I#X->num)->A`;
                 `tr_mv_polynomial_monomial r
                     (abc_decoder_joint (u:I->bool) (addr:V->X->num) v)
                     (ring_1 (r:A ring))`]
   (MATCH_MP RING_HOMOMORPHISM_MUL
     (SPEC_ALL ABC_DECODER_IN_BLOCKS_HOM)))
         THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[POLY_CONST] THEN MATCH_MP_TAC ABC_DECODER_INFLATE_MONO_IN
       THEN
    ASM_SMT_TAC[RING_1];
    REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `abc_decoder_in_blocks r (f:I->X->(X->num)->A)
      (poly_const r ((g:(I#X->num)->A)
         (abc_decoder_joint (u:I->bool) (addr:V->X->num) v))) =
    poly_const r (g (abc_decoder_joint u addr v))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ABC_DECODER_IN_BLOCKS_ALT] THEN ASM_SMT_TAC[POLY_EXTEND_CONST;
     RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (ISPEC `(:I#X)` (SPEC `r:A ring` TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY)) o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABC_DECODER_IN_BLOCKS_ALT; POLY_EXTEND];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_INFLATE_JOINT_ACTION]);;

let ABC_DECODER_INFLATE_SUBST_ENTRY = prove
 (`!(r:A ring) (vs:V->bool) (addr:V->X->num) (g:X->(X->num)->A) v w.
        v IN vs /\ w IN vs
        ==> abc_decoder_subst_matrix r vs addr g v w =
            poly_extend (r,poly_ring r (:X)) (poly_const r) g
              (tr_mv_polynomial_monomial r (addr v) (ring_1 r)) (addr w)`,
  SIMP_TAC[abc_decoder_subst_matrix; RESTRICTION]);;

let ABC_DECODER_INFLATE_POLY_COEFF_IN = prove
 (`!(r:A ring) (p:(W->num)->A) m.
        p IN ring_carrier(poly_ring r (:W)) ==> p m IN ring_carrier r`,
  MATCH_ACCEPT_TAC POLY_MONOMIAL_IN_CARRIER);;

let ABC_DECODER_INFLATE_SUBST_IN_RMATRIX = prove
 (`!(r:A ring) (vs:V->bool) (addr:V->X->num) (g:X->(X->num)->A).
        abc_decoder_subst_matrix r vs addr g IN rmatrix r vs vs`,
  REWRITE_TAC[abc_decoder_subst_matrix; RMATRIX_RESTRICTION] THEN
  ASM_SMT_TAC[ABC_DECODER_INFLATE_POLY_COEFF_IN; POLY_EXTEND]);;

let ABC_DECODER_INFLATE_PK_FACTOR = prove
 (`!(r:A ring) (u:I->bool) (vs:V->bool) (bs:B->bool) (addr:V->X->num)
    (f:I->X->(X->num)->A) (P:I->V->B->A) (Q:I->V->B->A) v c.
        FINITE u /\ FINITE vs /\
        (!i v b. i IN u /\ v IN vs /\ b IN bs ==> Q i v b IN ring_carrier r) /\
        (!i v b. i IN u /\ v IN vs /\ b IN bs
                 ==> P i v b =
                     rmatrix_mul r vs vs bs
                       (abc_decoder_subst_matrix r vs addr (f i)) (Q i) v b) /\
        v IN cartesian_product u (\i. vs) /\
        c IN cartesian_product u (\i. bs)
        ==> tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) P v c =
            ring_sum r (cartesian_product u (\i. vs))
              (\w. ring_mul r
                     (ring_product r u
                        (\i. poly_extend (r,poly_ring r (:X)) (poly_const r)
                               (f i)
                               (tr_mv_polynomial_monomial r (addr (v i))
                                  (ring_1 r))
                               (addr (w i))))
                     (tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) Q
                        w c))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `Q' = \i:I. RESTRICTION vs
           (\v:V. RESTRICTION bs (\b:B. (Q:I->V->B->A) i v b))` THEN
  SUBGOAL_THEN
   `tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) (Q:I->V->B->A) =
    tr_matrix_approx_pi_kronecker r u (\i:I. (vs:V->bool)) (\i. (bs:B->bool))
      Q'`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ THEN
    EXPAND_TAC "Q'" THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) (P:I->V->B->A) =
    tr_matrix_approx_pi_kronecker r u (\i:I. (vs:V->bool)) (\i. (bs:B->bool))
      (\i. rmatrix_mul r vs vs bs
             (abc_decoder_subst_matrix r vs (addr:V->X->num)
                ((f:I->X->(X->num)->A) i)) (Q' i))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    EXPAND_TAC "Q'" THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `u:I->bool`; `\i:I. (vs:V->bool)`; `\i:I. (vs:V->bool)`;
    `\i:I. (bs:B->bool)`;
    `\i:I. abc_decoder_subst_matrix (r:A ring) (vs:V->bool) (addr:V->X->num)
             ((f:I->X->(X->num)->A) i)`;
    `Q':I->V->B->A`] TR_MATRIX_APPROX_PI_KRONECKER_MUL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABC_DECODER_INFLATE_SUBST_IN_RMATRIX] THEN REPEAT
       STRIP_TAC THEN
    EXPAND_TAC "Q'" THEN ASM_SIMP_TAC[RMATRIX_RESTRICTION];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `w:I->V` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RING_PRODUCT_EQ;
    ABC_DECODER_INFLATE_SUBST_ENTRY; IN_CARTESIAN_PRODUCT]);;

let ABC_DECODER_INFLATE_PAIRING_ZERO = prove
 (`!(r:A ring) (u:I->bool) (vs:V->bool) (bs:B->bool) (addr:V->X->num)
    (f:I->X->(X->num)->A) (P:I->V->B->A) (Q:I->V->B->A) g c.
        FINITE u /\ FINITE vs /\
        (!v w. v IN vs /\ w IN vs /\ addr v = addr w ==> v = w) /\
        (!v. v IN vs ==> FINITE(monomial_vars (addr v))) /\
        (!i x. i IN u ==> ring_polynomial r (f i x)) /\
        (!i v b. i IN u /\ v IN vs /\ b IN bs ==> Q i v b IN ring_carrier r) /\
        (!i v b. i IN u /\ v IN vs /\ b IN bs
                 ==> P i v b =
                     rmatrix_mul r vs vs bs
                       (abc_decoder_subst_matrix r vs addr (f i)) (Q i) v b) /\
        ring_polynomial r g /\
        (!m. ~(g m = ring_0 r)
             ==> ?v. v IN cartesian_product u (\i. vs) /\
                     m = abc_decoder_joint u addr v) /\
        (!v c. v IN cartesian_product u (\i. vs) /\
               c IN cartesian_product u (\i. bs) /\
               ~(tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) Q v c =
                 ring_0 r)
               ==> abc_decoder_in_blocks r f g (abc_decoder_joint u addr v) =
                   ring_0 r) /\
        c IN cartesian_product u (\i. bs)
        ==> ring_sum r (cartesian_product u (\i. vs))
              (\v. ring_mul r (g (abc_decoder_joint u addr v))
                     (tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) P
                        v c)) =
            ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(cartesian_product (u:I->bool) (\i. (vs:V->bool)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. (g:(I#X->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  ABBREV_TAC
   `ks = \(v:I->V) (w:I->V).
          ring_product r u
            (\i. poly_extend (r,poly_ring r (:X)) (poly_const r)
                   ((f:I->X->(X->num)->A) i)
                   (tr_mv_polynomial_monomial r ((addr:V->X->num) (v i))
                      (ring_1 r))
                   (addr (w i)))` THEN
  ABBREV_TAC
   `kq = \w:I->V. tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs)
                    (Q:I->V->B->A) w (c:I->B)` THEN
  SUBGOAL_THEN
   `(!v w. (ks:(I->V)->(I->V)->A) v w IN ring_carrier r) /\
    (!w. w IN cartesian_product u (\i. vs)
         ==> (kq:(I->V)->A) w IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ks"; "kq"] THEN ASM_SMT_TAC[RING_PRODUCT;
     TR_MATRIX_APPROX_PI_KRONECKER_APPLY];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product u (\i. vs))
      (\v. ring_sum r (cartesian_product u (\i. vs))
         (\w. ring_mul r ((g:(I#X->num)->A)
                            (abc_decoder_joint u (addr:V->X->num) v))
                 (ring_mul r ((ks:(I->V)->(I->V)->A) v w)
                    ((kq:(I->V)->A) w))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:I->V` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL ABC_DECODER_INFLATE_PK_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXPAND_TAC ["ks"; "kq"] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_SMT_TAC[RING_MUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `w:I->V` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r (abc_decoder_in_blocks r (f:I->X->(X->num)->A)
                  (g:(I#X->num)->A) (abc_decoder_joint u (addr:V->X->num) w))
               ((kq:(I->V)->A) w)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL ABC_DECODER_INFLATE_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXPAND_TAC ["ks"] THEN ASM_SMT_TAC[RING_SUM_RMUL; RING_MUL;
      RING_PRODUCT; RING_SUM_EQ; RING_MUL_ASSOC];
    ASM_CASES_TAC `(kq:(I->V)->A) w = ring_0 r` THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO; ABC_DECODER_IN_BLOCKS_ALT;
        ABC_DECODER_INFLATE_POLY_COEFF_IN; POLY_EXTEND];
      ASM_SMT_TAC[RING_MUL_LZERO]]]);;

let ABC_DECODER_INFLATE_PAIRING_TEST = prove
 (`!(r:A ring) (u:I->bool) (vs:V->bool) (bs:B->bool) (addr:V->X->num)
    (incl:B->V) (proj:B->V->A) (P:I->V->B->A) b c t.
        FINITE u /\ FINITE vs /\
        (!v w. v IN vs /\ w IN vs /\ addr v = addr w ==> v = w) /\
        (!v. v IN vs ==> FINITE(monomial_vars (addr v))) /\
        (!b. b IN bs ==> incl b IN vs) /\
        (!b v. b IN bs /\ v IN vs
               ==> proj b v = if incl b = v then ring_1 r else ring_0 r) /\
        (!i v b. i IN u /\ v IN vs /\ b IN bs ==> P i v b IN ring_carrier r) /\
        b IN cartesian_product u (\i. bs) /\
        c IN cartesian_product u (\i. bs) /\ t IN ring_carrier r
        ==> ring_sum r (cartesian_product u (\i. vs))
              (\v. ring_mul r
                     (poly_mul r (abc_decoder_test_monomial r u addr incl b)
                        (poly_const r t) (abc_decoder_joint u addr v))
                     (tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) P
                        v c)) =
            ring_mul r
              (tr_matrix_approx_pi_kronecker r u (\i. bs) (\i. bs)
                 (\i. rmatrix_mul r bs vs bs proj (P i)) b c) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP ABC_DECODER_INFLATE_JOINT_INJ) THEN
  ABBREV_TAC `v0 = RESTRICTION u ((incl:B->V) o (b:I->B))` THEN
  SUBGOAL_THEN `(v0:I->V) IN cartesian_product u (\i. vs)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL; IN;
     RESTRICTION; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_decoder_joint u (addr:V->X->num) ((incl:B->V) o (b:I->B)) =
    abc_decoder_joint u addr v0`
  ASSUME_TAC THENL
   [EXPAND_TAC "v0" THEN REWRITE_TAC[ABC_DECODER_INFLATE_JOINT_RESTRICT];
       ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN cartesian_product (u:I->bool) (\i. (vs:V->bool))
        ==> poly_mul r (abc_decoder_test_monomial r u addr (incl:B->V)
                          (b:I->B))
              (poly_const r t) (abc_decoder_joint u (addr:V->X->num) v) =
            if v = v0 then t else ring_0 (r:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:I->V` THEN DISCH_TAC THEN
    REWRITE_TAC[abc_decoder_test_monomial] THEN
    SUBGOAL_THEN
     `tr_mv_polynomial_monomial r
        (abc_decoder_joint u (addr:V->X->num) ((incl:B->V) o (b:I->B)))
        (ring_1 r) IN ring_carrier(poly_ring (r:A ring) (:I#X))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ABC_DECODER_INFLATE_MONO_IN THEN ASM_SMT_TAC[RING_1];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_MUL_SYM o rator o lhand o snd)
        THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_POWERSERIES_CONST; RING_POLYNOMIAL_IMP_POWERSERIES;
       ABC_DECODER_INFLATE_IN_POLY_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPEC `(:I#X)` (SPEC `r:A ring` TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY)) o
      lhand o snd) THEN
    ASM_SMT_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY; RING_MUL_RID;
      RING_MUL_RZERO];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product u (\i. vs))
      (\v. if v = v0
           then ring_mul r t (tr_matrix_approx_pi_kronecker r u (\i. vs)
                  (\i. bs) (P:I->V->B->A) v0 c)
           else ring_0 (r:A ring))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LZERO;
     TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RING_PRODUCT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_DELTA; TR_MATRIX_APPROX_PI_KRONECKER_APPLY;
    RING_PRODUCT; RING_MUL] THEN
  MATCH_MP_TAC(MESON[]
   `ring_mul r t y = ring_mul r y t /\ y = x
    ==> ring_mul (r:A ring) t y = ring_mul r x t`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
  EXPAND_TAC "v0" THEN ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; RESTRICTION; o_THM]
      THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r vs (\w. if w = (incl:B->V) ((b:I->B) i)
                       then (P:I->V->B->A) i (incl (b i)) ((c:I->B) i)
                       else ring_0 r)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DELTA];
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO]]);;

let ABC_DECODER_INFLATE_RING_SUM_CROSS = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) f.
        FINITE s /\ FINITE t /\
        (!i j. i IN s /\ j IN t ==> f(i,j) IN ring_carrier r)
        ==> ring_sum r (s CROSS t) f =
            ring_sum r s (\i. ring_sum r t (\j. f(i,j)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_SUM_PRODUCT; CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let ABC_DECODER_INFLATE_COEFF_MUL_C = prove
 (`!(r:A ring) (p:(W->num)->A) a m.
        ring_polynomial r p /\ a IN ring_carrier r
        ==> poly_mul r p (poly_const r a) m = ring_mul r (p m) a`,
  ASM_SMT_TAC[POLY_MUL_SYM; RING_POWERSERIES_CONST;
    TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY;
    ABC_DECODER_INFLATE_IN_POLY_UNIV; RING_MUL_SYM; ring_polynomial;
    ring_powerseries]);;

let ABC_DECODER_INFLATE_TEST_POLY = prove
 (`!(r:A ring) (u:I->bool) (vs:V->bool) (bs:B->bool) (addr:V->X->num)
    (incl:B->V) b.
        FINITE u /\ (!v. v IN vs ==> FINITE(monomial_vars (addr v))) /\
        (!b. b IN bs ==> incl b IN vs) /\
        b IN cartesian_product u (\i. bs)
        ==> ring_polynomial r (abc_decoder_test_monomial r u addr incl b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_decoder_test_monomial] THEN
  ONCE_REWRITE_TAC[GSYM ABC_DECODER_INFLATE_JOINT_RESTRICT] THEN
  REWRITE_TAC[GSYM ABC_DECODER_INFLATE_IN_POLY_UNIV] THEN MATCH_MP_TAC
      ABC_DECODER_INFLATE_MONO_IN THEN
  EXISTS_TAC `vs:V->bool` THEN ASM_SMT_TAC[RING_1; IN_CARTESIAN_PRODUCT; IN;
    RESTRICTION_IN_EXTENSIONAL; RESTRICTION; o_THM]);;

let ABC_DECODER_INFLATE_POLY_SUB_LDISTRIB = prove
 (`!(r:A ring) (p:(W->num)->A) q s.
        ring_polynomial r p /\ ring_polynomial r q /\ ring_polynomial r s
        ==> poly_mul r p (poly_sub r q s) =
            poly_sub r (poly_mul r p q) (poly_mul r p s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:W)`; `p:(W->num)->A`;
                 `q:(W->num)->A`; `s:(W->num)->A`] RING_SUB_LDISTRIB) THEN
  ASM_REWRITE_TAC[ABC_DECODER_INFLATE_IN_POLY_UNIV; CONJUNCT2
      POLY_RING_CLAUSES]);;

let ABC_DECODER_INFLATE_G_EXPAND = prove
 (`!(r:A ring) (ds:D->bool) (rs:R->bool) (FF:D->R->(W->num)->A)
    (S:R->D->A) d d'.
        d IN ds /\ d' IN ds
        ==> rmatrix_mul (poly_ring r (:W)) ds rs ds FF
              (rmatrix_map (poly_const r) rs ds S) d d' =
            ring_sum (poly_ring r (:W)) rs
              (\e. poly_mul r (FF d e) (poly_const r (S e d')))`,
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RING_SUM_EQ; RMATRIX_MAP_COMPONENT;
    POLY_RING_CLAUSES]);;

let ABC_DECODER_INFLATE_TG_COEFF = prove
 (`!(r:A ring) (ds:D->bool) (rs:R->bool) (FF:D->R->(W->num)->A)
    (S:R->D->A) d d' t m.
        FINITE rs /\ d IN ds /\ d' IN ds /\ ring_polynomial r t /\
        (!e. e IN rs ==> ring_polynomial r (FF d e)) /\
        (!e. e IN rs ==> S e d' IN ring_carrier r)
        ==> poly_mul r t
              (rmatrix_mul (poly_ring r (:W)) ds rs ds FF
                 (rmatrix_map (poly_const r) rs ds S) d d') m =
            ring_sum r rs
              (\e. ring_mul r (poly_mul r t (FF d e) m) (S e d'))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_DECODER_INFLATE_G_EXPAND] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:W)`;
     `\e. poly_mul r ((FF:D->R->(W->num)->A) d e)
                     (poly_const r ((S:R->D->A) e d'))`;
     `t:(W->num)->A`; `rs:R->bool`] RING_SUM_LMUL) THEN
  ASM_SIMP_TAC[ABC_DECODER_INFLATE_IN_POLY_UNIV; RING_POLYNOMIAL_MUL;
      RING_POLYNOMIAL_CONST;
               CONJUNCT2 POLY_RING_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    lhand o snd) THEN
  ASM_SIMP_TAC[ABC_DECODER_INFLATE_IN_POLY_UNIV; RING_POLYNOMIAL_MUL;
      RING_POLYNOMIAL_CONST] THEN
  ASM_SMT_TAC[RING_SUM_EQ; POLY_MUL_ASSOC; RING_POLYNOMIAL_IMP_POWERSERIES;
    RING_POWERSERIES_CONST; ABC_DECODER_INFLATE_COEFF_MUL_C;
    RING_POLYNOMIAL_MUL]);;

let ABC_DECODER_INFLATE_COEFF_POLY_IN = prove
 (`!(r:A ring) (p:(W->num)->A) m.
        ring_polynomial r p ==> p m IN ring_carrier r`,
  SMT_TAC[ring_polynomial; ring_powerseries]);;

let ABC_DECODER_INFLATE_SUM_SUB_EQ = prove
 (`!(r:A ring) (s:K->bool) x y z.
        FINITE s /\
        (!v. v IN s
             ==> x v IN ring_carrier r /\ y v IN ring_carrier r /\
                 z v IN ring_carrier r) /\
        ring_sum r s (\v. ring_mul r (ring_sub r (x v) (y v)) (z v)) =
        ring_0 r
        ==> ring_sum r s (\v. ring_mul r (x v) (z v)) =
            ring_sum r s (\v. ring_mul r (y v) (z v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum r s (\v. ring_mul r (ring_sub r (x v) (y v)) (z v)) =
    ring_sub r (ring_sum r s (\v. ring_mul r (x v) (z v)))
               (ring_sum r (s:K->bool) (\v. ring_mul r (y v) (z v):A))`
  MP_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUB_RDISTRIB; RING_SUM_SUB;
     RING_MUL];
    ASM_SMT_TAC[RING_SUB_EQ_0; RING_SUM]]);;

let ABC_DECODER_INFLATE_FINAL = prove
 (`!(r:A ring) (u:I->bool) (vs:V->bool) (bs:B->bool) (addr:V->X->num)
    (incl:B->V) (proj:B->V->A) (f:I->X->(X->num)->A) (P:I->V->B->A)
    (Q:I->V->B->A) G t b c.
        FINITE u /\ FINITE vs /\
        (!v w. v IN vs /\ w IN vs /\ addr v = addr w ==> v = w) /\
        (!v. v IN vs ==> FINITE(monomial_vars (addr v))) /\
        (!b. b IN bs ==> incl b IN vs) /\
        (!b v. b IN bs /\ v IN vs
               ==> proj b v = if incl b = v then ring_1 r else ring_0 r) /\
        (!i x. i IN u ==> ring_polynomial r (f i x)) /\
        (!i v b. i IN u /\ v IN vs /\ b IN bs
                 ==> P i v b IN ring_carrier r /\ Q i v b IN ring_carrier r) /\
        (!i v b. i IN u /\ v IN vs /\ b IN bs
                 ==> P i v b =
                     rmatrix_mul r vs vs bs
                       (abc_decoder_subst_matrix r vs addr (f i)) (Q i) v b) /\
        ring_polynomial r G /\ t IN ring_carrier r /\
        b IN cartesian_product u (\i. bs) /\
        c IN cartesian_product u (\i. bs) /\
        (!m. ~(poly_mul r (abc_decoder_test_monomial r u addr incl b)
                 (poly_sub r G (poly_const r t)) m = ring_0 r)
             ==> ?v. v IN cartesian_product u (\i. vs) /\
                     m = abc_decoder_joint u addr v) /\
        (!v c. v IN cartesian_product u (\i. vs) /\
               c IN cartesian_product u (\i. bs) /\
               ~(tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) Q v c =
                 ring_0 r)
               ==> abc_decoder_in_blocks r f
                     (poly_mul r (abc_decoder_test_monomial r u addr incl b)
                        (poly_sub r G (poly_const r t)))
                     (abc_decoder_joint u addr v) = ring_0 r)
        ==> ring_sum r (cartesian_product u (\i. vs))
              (\v. ring_mul r
                     (poly_mul r (abc_decoder_test_monomial r u addr incl b) G
                        (abc_decoder_joint u addr v))
                     (tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) P
                        v c)) =
            ring_mul r
              (tr_matrix_approx_pi_kronecker r u (\i. bs) (\i. bs)
                 (\i. rmatrix_mul r bs vs bs proj (P i)) b c) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_polynomial r (abc_decoder_test_monomial r u (addr:V->X->num)
      (incl:B->V) (b:I->B):(I#X->num)->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_INFLATE_TEST_POLY THEN
    MAP_EVERY EXISTS_TAC [`vs:V->bool`; `bs:B->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN cartesian_product u (\i. vs)
        ==> tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. (bs:B->bool))
              (P:I->V->B->A) v (c:I->B) IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RING_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `u:I->bool`; `vs:V->bool`; `bs:B->bool`; `addr:V->X->num`;
    `f:I->X->(X->num)->A`; `P:I->V->B->A`; `Q:I->V->B->A`;
    `poly_mul r (abc_decoder_test_monomial r u (addr:V->X->num) (incl:B->V)
       (b:I->B)) (poly_sub r G (poly_const r t)):(I#X->num)->A`;
    `c:I->B`] ABC_DECODER_INFLATE_PAIRING_ZERO) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_SUB;
     RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_DECODER_INFLATE_POLY_SUB_LDISTRIB; RING_POLYNOMIAL_CONST;
               TR_MV_POLYNOMIAL_COEFF_SUB_APPLY] THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product (u:I->bool) (\i. (vs:V->bool)))
      (\v. ring_mul r
             (poly_mul r (abc_decoder_test_monomial r u (addr:V->X->num)
                (incl:B->V) (b:I->B)) (poly_const r t)
                (abc_decoder_joint u addr v))
             (tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs)
                (P:I->V->B->A) v (c:I->B)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_INFLATE_SUM_SUB_EQ THEN
    ASM_SIMP_TAC[ABC_DECODER_INFLATE_COEFF_POLY_IN; RING_POLYNOMIAL_MUL;
      RING_POLYNOMIAL_CONST; FINITE_CARTESIAN_PRODUCT_FINITE];
    MATCH_MP_TAC ABC_DECODER_INFLATE_PAIRING_TEST THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[]]);;

let ABC_DECODER_INFLATE_CORRECT = prove
 (`!(r:A ring) (u:I->bool) (vs:V->bool) (bs:B->bool) (ds:D->bool)
    (rs:R->bool) (addr:V->X->num) (incl:B->V) (proj:B->V->A)
    (f:I->X->(X->num)->A) (FF:D->R->(I#X->num)->A) (S:R->D->A)
    (target:D->D->A) (P:I->V->B->A) (Q:I->V->B->A).
        FINITE u /\ FINITE vs /\ FINITE rs /\
        (!v w. v IN vs /\ w IN vs /\ addr v = addr w ==> v = w) /\
        (!v. v IN vs ==> FINITE(monomial_vars (addr v))) /\
        (!b. b IN bs ==> incl b IN vs) /\
        (!b v. b IN bs /\ v IN vs
               ==> proj b v = if incl b = v then ring_1 r else ring_0 r) /\
        (!i x. i IN u ==> ring_polynomial r (f i x)) /\
        (!d e. d IN ds /\ e IN rs ==> ring_polynomial r (FF d e)) /\
        (!e d. e IN rs /\ d IN ds ==> S e d IN ring_carrier r) /\
        (!d d'. d IN ds /\ d' IN ds ==> target d d' IN ring_carrier r) /\
        (!i v b. i IN u /\ v IN vs /\ b IN bs
                 ==> P i v b IN ring_carrier r /\ Q i v b IN ring_carrier r) /\
        (!i v b. i IN u /\ v IN vs /\ b IN bs
                 ==> P i v b =
                     rmatrix_mul r vs vs bs
                       (abc_decoder_subst_matrix r vs addr (f i)) (Q i) v b) /\
        (!b d d'.
           b IN cartesian_product u (\i. bs) /\ d IN ds /\ d' IN ds
           ==> let g = poly_mul r (abc_decoder_test_monomial r u addr incl b)
                         (poly_sub r
                            (rmatrix_mul (poly_ring r (:I#X)) ds rs ds FF
                               (rmatrix_map (poly_const r) rs ds S) d d')
                            (poly_const r (target d d'))) in
               (!m. ~(g m = ring_0 r)
                    ==> ?v. v IN cartesian_product u (\i. vs) /\
                            m = abc_decoder_joint u addr v) /\
               (!v c. v IN cartesian_product u (\i. vs) /\
                      c IN cartesian_product u (\i. bs) /\
                      ~(tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) Q
                          v c = ring_0 r)
                      ==> abc_decoder_in_blocks r f g
                            (abc_decoder_joint u addr v) = ring_0 r))
        ==> rmatrix_mul r (cartesian_product u (\i. bs) CROSS ds)
              (cartesian_product u (\i. vs) CROSS rs)
              (cartesian_product u (\i. bs) CROSS ds)
              (abc_decoder_inflate r u bs vs ds rs addr incl FF)
              (tr_matrix_kronecker r (cartesian_product u (\i. vs))
                 (cartesian_product u (\i. bs)) rs ds
                 (tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs) P) S) =
            tr_matrix_kronecker r (cartesian_product u (\i. bs))
              (cartesian_product u (\i. bs)) ds ds
              (tr_matrix_approx_pi_kronecker r u (\i. bs) (\i. bs)
                 (\i. rmatrix_mul r bs vs bs proj (P i)))
              target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `cartesian_product (u:I->bool) (\i. (bs:B->bool)) CROSS
                 (ds:D->bool)`;
    `cartesian_product (u:I->bool) (\i. (bs:B->bool)) CROSS (ds:D->bool)`] THEN
  REWRITE_TAC[RMATRIX_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_MATRIX_KRONECKER_IN_RMATRIX THEN
    ASM_SIMP_TAC[TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RING_PRODUCT];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`b:I->B`; `d:D`; `c:I->B`; `d':D`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_CROSS; TR_MATRIX_KRONECKER_COMPONENT]
      THEN
  SUBGOAL_THEN
   `ring_polynomial r (abc_decoder_test_monomial r u (addr:V->X->num)
      (incl:B->V) (b:I->B):(I#X->num)->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_INFLATE_TEST_POLY THEN
    MAP_EVERY EXISTS_TAC [`vs:V->bool`; `bs:B->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product (u:I->bool) (\i. (vs:V->bool)) CROSS
                (rs:R->bool))
      (\k. ring_mul r
             (poly_mul r (abc_decoder_test_monomial r u (addr:V->X->num)
                            (incl:B->V) (b:I->B))
                ((FF:D->R->(I#X->num)->A) d (SND k))
                (abc_decoder_joint u addr (FST k)))
             (ring_mul r (tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs)
                            (P:I->V->B->A) (FST k) c)
                ((S:R->D->A) (SND k) d')))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS;
      abc_decoder_inflate; RESTRICTION; abc_decoder_coeff_row;
      TR_MATRIX_KRONECKER_COMPONENT];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_DECODER_INFLATE_RING_SUM_CROSS o
      lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; ABC_DECODER_INFLATE_POLY_COEFF_IN;
     ABC_DECODER_INFLATE_IN_POLY_UNIV; RING_POLYNOMIAL_MUL;
     TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RING_PRODUCT;
     FINITE_CARTESIAN_PRODUCT_FINITE];
    DISCH_THEN SUBST1_TAC] THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!e m. e IN rs
           ==> poly_mul r (abc_decoder_test_monomial r u (addr:V->X->num)
                 (incl:B->V) (b:I->B)) ((FF:D->R->(I#X->num)->A) d e) m IN
               ring_carrier r) /\
    (!v. v IN cartesian_product u (\i. vs)
         ==> tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs)
               (P:I->V->B->A) v c IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_INFLATE_COEFF_POLY_IN; RING_POLYNOMIAL_MUL;
     TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RING_PRODUCT];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product (u:I->bool) (\i. (vs:V->bool)))
      (\v. ring_mul r
             (poly_mul r (abc_decoder_test_monomial r u (addr:V->X->num)
                            (incl:B->V) (b:I->B))
                (rmatrix_mul (poly_ring r (:I#X)) ds rs ds
                   (FF:D->R->(I#X->num)->A)
                   (rmatrix_map (poly_const r) rs ds (S:R->D->A)) d d')
                (abc_decoder_joint u addr v))
             (tr_matrix_approx_pi_kronecker r u (\i. vs) (\i. bs)
                (P:I->V->B->A) v c))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:I->V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_DECODER_INFLATE_TG_COEFF] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (GSYM RING_SUM_RMUL) o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:R` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    RING_TAC
         THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:I->B`; `d:D`; `d':D`]) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_DECODER_INFLATE_FINAL THEN
  MAP_EVERY EXISTS_TAC [`f:I->X->(X->num)->A`; `Q:I->V->B->A`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM ABC_DECODER_INFLATE_IN_POLY_UNIV] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:I#X)`; `ds:D->bool`; `rs:R->bool`;
    `ds:D->bool`; `FF:D->R->(I#X->num)->A`;
    `rmatrix_map (poly_const r:A->(I#X->num)->A) (rs:R->bool) (ds:D->bool)
       (S:R->D->A)`]
    RMATRIX_MUL) THEN
  ASM_SIMP_TAC[IN_RMATRIX]);;
