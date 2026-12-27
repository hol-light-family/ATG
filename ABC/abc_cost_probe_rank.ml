(* ========================================================================= *)
(* Rectangular left inverses. A left inverse modulo a quotient detects full  *)
(* column rank in any field containing the original ring; a left inverse of  *)
(* a Kronecker product gives one of the right factor; subtracting off-group  *)
(* rows keeps a left inverse. Used to derive the probe ranks from a decoder. *)
(*                                                                           *)
(*   ABC_COST_LEFT_INVERSE_DETECT        modulo a quotient                   *)
(*   ABC_COST_LEFT_INVERSE_OF_KRONECKER  of a Kronecker product              *)
(*   ABC_COST_LEFT_INVERSE_SUB           after subtracting rows              *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_matrix_approx_defs.ml).                *)
(* - Matrices are those of Library/rmatrix.ml: a matrix is a function        *)
(*   a:I->J->A with rows indexed by a set s:I->bool and columns by           *)
(*   t:J->bool (sets of any types; the hypotheses say which are FINITE).     *)
(*   Only the entries on s x t matter; the hypotheses ask that the entries   *)
(*   on s x t are in the ring carrier. That B is a left inverse of A is      *)
(*   rmatrix_mul r t s t B A = rmatrix_1 r t; the left inverses produced are *)
(*   in rmatrix (extensional, entries in the carrier).                       *)
(* - The rings r, a, k are rings on any types (HOL rings are commutative).   *)
(*   The surjective homomorphism q is ring_homomorphism (r,a) q with         *)
(*   IMAGE q (ring_carrier r) = ring_carrier a; that a is not trivial is     *)
(*   ~(ring_1 a = ring_0 a); i is injective on the carrier of r; the image   *)
(*   of the matrix S under q is rmatrix_map q s t S.                         *)
(* - The Kronecker product of P and S is tr_matrix_kronecker r u v s t P S   *)
(*   of Tensor/tr_shared_kronecker_rank.ml, with rows u CROSS s and columns  *)
(*   v CROSS t; that v is not empty is ~(v = {}).                            *)
(* Arithmetic priority: num.                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/rmatrix.ml";;
needs "Tensor/tr_shared_kronecker_rank.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let ABC_COST_LEFT_INVERSE_SUM_CROSS_LEMMA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) f.
        FINITE s /\ FINITE t /\
        (!i j. i IN s /\ j IN t ==> f(i,j) IN ring_carrier r)
        ==> ring_sum r (s CROSS t) f =
            ring_sum r s (\i. ring_sum r t (\j. f(i,j)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_SUM_PRODUCT; GSYM CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let ABC_COST_LEFT_INVERSE_DETECT = prove
 (`!(r:R ring) (a:A ring) (k:K ring) (q:R->A) (i:R->K)
    (s:I->bool) (t:J->bool) (S:I->J->R) (B:J->I->A).
        ring_homomorphism (r,a) q /\
        IMAGE q (ring_carrier r) = ring_carrier a /\
        ~(ring_1 a = ring_0 a) /\
        field k /\ ring_homomorphism (r,k) i /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\ i x = i y
               ==> x = y) /\
        FINITE s /\ FINITE t /\
        (!x y. x IN s /\ y IN t ==> S x y IN ring_carrier r) /\
        (!y x. y IN t /\ x IN s ==> B y x IN ring_carrier a) /\
        rmatrix_mul a t s t B (rmatrix_map q s t S) = rmatrix_1 a t
        ==> ?C. C IN rmatrix k t s /\
                rmatrix_mul k t s t C (rmatrix_map i s t S) = rmatrix_1 k t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?T0:J->I->R. T0 IN rmatrix r t s /\
                 (!y x. y IN t /\ x IN s ==> q (T0 y x) = (B:J->I->A) y x)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!y x. ?z. y IN t /\ x IN s
                ==> z IN ring_carrier r /\ (q:R->A) z = (B:J->I->A) y x`
    MP_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `T1:J->I->R`) THEN
      EXISTS_TAC `RESTRICTION (t:J->bool) (\y. RESTRICTION (s:I->bool)
                    (\x. (T1:J->I->R) y x))` THEN
      ASM_SIMP_TAC[RMATRIX_RESTRICTION; RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?S0:I->J->R. S0 IN rmatrix r s t /\
                 (!x y. x IN s /\ y IN t ==> S0 x y = S x y)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `RESTRICTION (s:I->bool) (\x. RESTRICTION (t:J->bool)
                  (\y. (S:I->J->R) x y))` THEN
    ASM_SIMP_TAC[RMATRIX_RESTRICTION; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_map (q:R->A) s t S = rmatrix_map q s t (S0:I->J->R) /\
    rmatrix_map (i:R->K) s t S = rmatrix_map i s t S0`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_SIMP_TAC[rmatrix_map; RMATRIX_RESTRICTION_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_map (q:R->A) t t (rmatrix_mul r t s t (T0:J->I->R) (S0:I->J->R)) =
    rmatrix_1 a t`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_MAP_MUL] THEN
    TRANS_TAC EQ_TRANS
     `rmatrix_mul (a:A ring) t s t (B:J->I->A)
        (rmatrix_map (q:R->A) s t (S0:I->J->R))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[rmatrix_mul; RMATRIX_RESTRICTION_EQ] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[rmatrix_map; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit k (ring_det k t (rmatrix_map (i:R->K) t t
      (rmatrix_mul r t s t (T0:J->I->R) (S0:I->J->R))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DET_RMATRIX_MAP; RMATRIX_MUL; FIELD_UNIT] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_DET; RING_0;
      RING_HOMOMORPHISM_0; RING_DET_RMATRIX_MAP; RMATRIX_MUL; RING_DET_RMATRIX_1];
    ALL_TAC] THEN
  EXISTS_TAC
   `rmatrix_mul (k:K ring) t t s
      (rmatrix_inv k t (rmatrix_map (i:R->K) t t
         (rmatrix_mul r t s t (T0:J->I->R) (S0:I->J->R))))
      (rmatrix_map i t s T0)` THEN
  REWRITE_TAC[RMATRIX_MUL] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RMATRIX_MUL_ASSOC o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RMATRIX_INV; RMATRIX_MAP; RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[GSYM RMATRIX_MAP_MUL] THEN
  ASM_SMT_TAC[RMATRIX_MUL_LINV; RMATRIX_MAP; RMATRIX_MUL;
    RING_HOMOMORPHISM_IN_CARRIER]);;

let ABC_COST_LEFT_INVERSE_OF_KRONECKER = prove
 (`!(r:A ring) (u:U->bool) (v:V->bool) (s:I->bool) (t:J->bool)
    (P:U->V->A) (S:I->J->A) (B:V#J->U#I->A).
        FINITE u /\ FINITE s /\ ~(v = {}) /\
        (!x y. x IN u /\ y IN v ==> P x y IN ring_carrier r) /\
        (!x y. x IN s /\ y IN t ==> S x y IN ring_carrier r) /\
        (!x y. x IN v CROSS t /\ y IN u CROSS s ==> B x y IN ring_carrier r) /\
        rmatrix_mul r (v CROSS t) (u CROSS s) (v CROSS t) B
          (tr_matrix_kronecker r u v s t P S) =
        rmatrix_1 r (v CROSS t)
        ==> ?C. C IN rmatrix r t s /\ rmatrix_mul r t s t C S = rmatrix_1 r t`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `v0:V` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  EXISTS_TAC
   `RESTRICTION (t:J->bool) (\j. RESTRICTION (s:I->bool)
      (\i. ring_sum (r:A ring) (u:U->bool)
             (\x. ring_mul r ((B:V#J->U#I->A) (v0,j) (x,i))
                             ((P:U->V->A) x v0))))` THEN
  CONJ_TAC THENL [REWRITE_TAC[RMATRIX_RESTRICTION; RING_SUM]; ALL_TAC] THEN
  MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `t:J->bool`; `t:J->bool`] THEN
  REWRITE_TAC[RMATRIX_MUL; RMATRIX_1] THEN
  MAP_EVERY X_GEN_TAC [`j0:J`; `k0:J`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `(v0:V,k0:J)` o C AP_THM `(v0:V,j0:J)`) THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT; IN_CROSS; PAIR_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_COST_LEFT_INVERSE_SUM_CROSS_LEMMA o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_MATRIX_KRONECKER_COMPONENT; RING_MUL; IN_CROSS];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) s (\i. ring_sum r u
      (\x. ring_mul r ((B:V#J->U#I->A) (v0,j0) (x,i))
             (ring_mul r ((P:U->V->A) x v0) ((S:I->J->A) i k0))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GSYM RING_SUM_RMUL; RING_MUL; IN_CROSS] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:U` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[IN_CROSS];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; IN_CROSS];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ; TR_MATRIX_KRONECKER_COMPONENT]);;

let ABC_COST_LEFT_INVERSE_SUB = prove
 (`!(r:A ring) (s:I->bool) (t:J->bool) (S:I->J->A) (TT:I->J->A) (B:J->I->A).
        FINITE s /\
        (!x y. x IN s /\ y IN t
               ==> S x y IN ring_carrier r /\ TT x y IN ring_carrier r) /\
        (!y x. y IN t /\ x IN s ==> B y x IN ring_carrier r) /\
        (!x. x IN s
             ==> (!y. y IN t ==> S x y = ring_0 r) \/
                 (!y. y IN t ==> TT x y = ring_0 r)) /\
        rmatrix_mul r t s t B S = rmatrix_1 r t
        ==> ?C. C IN rmatrix r t s /\
                rmatrix_mul r t s t C (rmatrix_sub r s t S TT) =
                rmatrix_1 r t`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `RESTRICTION (t:J->bool) (\j. RESTRICTION (s:I->bool)
      (\i. if !y. y IN t ==> (TT:I->J->A) i y = ring_0 r
           then (B:J->I->A) j i else ring_0 r))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RMATRIX_RESTRICTION] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rmatrix_mul; RMATRIX_RESTRICTION_EQ] THEN
  MAP_EVERY X_GEN_TAC [`j:J`; `k:J`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  ASM_SIMP_TAC[RESTRICTION; RMATRIX_SUB_COMPONENT] THEN
  ASM_SMT_TAC[RING_SUB_RZERO; RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB]);;
