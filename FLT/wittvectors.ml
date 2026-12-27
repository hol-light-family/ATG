(* ========================================================================= *)
(* Witt vectors: the ghost polynomials and the addition polynomials.         *)
(*                                                                           *)
(* The ghost polynomials w_k = sum_{i <= k} p^i X_i^(p^(k-i)) are            *)
(* witt_polynomial p k, integer polynomials in X_0, X_1, ... (variables of   *)
(* type num). The addition polynomials witt_add_poly p k are integer         *)
(* polynomials in X_i = (T,i) and Y_i = (F,i) (variables of type bool#num),  *)
(* characterized by                                                          *)
(* w_k(S_0,...,S_k) = w_k(X) + w_k(Y); S_k only involves X_0, ..., X_k and   *)
(* Y_0, ..., Y_k (WITT_ADD_POLY). The constant is defined by choice from     *)
(* that characterization. Its integrality is Dwork's lemma                   *)
(* (WITT_POLYNOMIAL_GHOST_EXISTS), from the congruence f(X^p) == f^p (mod p) *)
(* over the integers (POLY_FROBENIUS_CONGRUENCE) and the power congruences   *)
(* (RING_POW_PRIME_POW_CONGRUENCE).                                          *)
(*                                                                           *)
(* The identities between the addition polynomials (disjoint supports and    *)
(* the shift) are proved over integer polynomial rings, where the ghost map  *)
(* is injective (WITT_GHOST_INJECTIVE), and moved to any ring by evaluation  *)
(* (WITT_ADD_POLY_HOMOMORPHIC_IMAGE). No rational numbers are used.          *)
(*                                                                           *)
(* The first section (sums over {i | i <= k}, divisibility and power         *)
(* congruences in rings) and the second (integer polynomial rings) are       *)
(* general ring theory.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 48 of the 69 theorems of this file are kept.  *)

needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Sums over {i | i <= k}, divisibility and power congruences in rings.      *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_CLAUSES_LE = prove
 (`!r (f:num->A) k.
        f k IN ring_carrier r
        ==> ring_sum r {i | i <= k} f =
            ring_add r (ring_sum r {i | i < k} f) (f k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:num | i <= k} = k INSERT {i | i < k}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[RING_SUM]);;

let RING_DIVIDES_RING_SUM_GEN = prove
 (`!r d (f:K->A) s.
        d IN ring_carrier r /\ (!i. i IN s ==> ring_divides r d (f i))
        ==> ring_divides r d (ring_sum r s f)`,
  (* Library/ringtheory.ml *)
  MATCH_ACCEPT_TAC RING_DIVIDES_SUM);;

let RING_DIVIDES_SUB_TRANS = prove
 (`!r d a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        ring_divides r d (ring_sub r a b) /\ ring_divides r d (ring_sub r b c)
        ==> ring_divides r d (ring_sub r a c)`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPECL
   [`r:A ring`; `ring_sub r a b:A`; `ring_sub r b c:A`; `d:A`]
   RING_DIVIDES_ADD) THEN
  ASM_SIMP_TAC[RING_RULE
   `ring_add r (ring_sub r a b) (ring_sub r b c):A = ring_sub r a c`]);;

let RING_DIVIDES_SUB_ADD = prove
 (`!r d a b a' b':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\
        ring_divides r d (ring_sub r a a') /\ ring_divides r d (ring_sub r b b')
        ==> ring_divides r d (ring_sub r (ring_add r a b) (ring_add r a' b'))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_DIVIDES_ADD; RING_RULE
   `ring_sub r (ring_add r a b) (ring_add r a' b'):A =
    ring_add r (ring_sub r a a') (ring_sub r b b')`]);;

let RING_DIVIDES_SUB_MUL = prove
 (`!r d a b a' b':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\
        ring_divides r d (ring_sub r a a') /\ ring_divides r d (ring_sub r b b')
        ==> ring_divides r d (ring_sub r (ring_mul r a b) (ring_mul r a' b'))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_DIVIDES_ADD; RING_DIVIDES_RMUL; RING_DIVIDES_LMUL;
   RING_RULE
    `ring_sub r (ring_mul r a b) (ring_mul r a' b'):A =
     ring_add r (ring_mul r (ring_sub r a a') b)
                (ring_mul r a' (ring_sub r b b'))`]);;

let RING_DIVIDES_OF_NUM_LMUL = prove
 (`!(r:A ring) m n d.
        ring_divides r (ring_of_num r n) d
        ==> ring_divides r (ring_of_num r (m * n))
                           (ring_mul r (ring_of_num r m) d)`,
  ASM_SMT_TAC[RING_OF_NUM_MUL; RING_DIVIDES_LMUL2; RING_OF_NUM]);;

let RING_DIVIDES_OF_NUM_POW_CANCEL = prove
 (`!(R:A ring) p k d.
        integral_domain R /\ ring_char R = 0 /\ ~(p = 0) /\
        d IN ring_carrier R /\
        ring_divides R (ring_of_num R (p EXP (k + 1)))
                       (ring_mul R (ring_of_num R (p EXP k)) d)
        ==> ring_divides R (ring_of_num R p) d`,
  ASM_SMT_TAC[ring_divides; RING_OF_NUM; INTEGRAL_DOMAIN_MUL_LCANCEL; RING_MUL;
    RING_CHAR_EQ_0; EXP_EQ_0; EXP_ADD; RING_OF_NUM_MUL; RING_MUL_ASSOC]);;

let RING_OF_NUM_MUL_REARRANGE = prove
 (`!(R:A ring) B Pm P1 q X Z.
        B * Pm = P1 * q /\ X IN ring_carrier R /\ Z IN ring_carrier R
        ==> ring_mul R (ring_of_num R B)
             (ring_mul R (ring_mul R (ring_of_num R Pm) X) Z) =
            ring_mul R (ring_of_num R P1)
             (ring_mul R (ring_of_num R q) (ring_mul R X Z))`,
  ASM_SMT_TAC[RING_OF_NUM_MUL; RING_MUL_ASSOC; RING_MUL; RING_OF_NUM]);;

let RING_POW_PRIME_CONGRUENCE = prove
 (`!(R:A ring) p m a b.
        prime p /\ ~(m = 0) /\ a IN ring_carrier R /\ b IN ring_carrier R /\
        ring_divides R (ring_of_num R (p EXP m)) (ring_sub R a b)
        ==> ring_divides R (ring_of_num R (p EXP (m + 1)))
                         (ring_sub R (ring_pow R a p) (ring_pow R b p))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ring_divides] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `a = ring_add R (ring_mul R (ring_of_num R (p EXP m)) x) (b:A)`
  SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[RING_EQ_SUB_RADD];
    ALL_TAC] THEN
  ABBREV_TAC `y = ring_mul R (ring_of_num R (p EXP m)) (x:A)` THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier R` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_BINOMIAL_THEOREM; RING_POW; RING_SUM_CLAUSES_LEFT; LE_0;
    binom; ring_pow; SUB_0; RING_MUL_LID;
    RING_OF_NUM_1; ADD_CLAUSES; RING_SUM;
    RING_RULE `ring_sub R (ring_add R x y) x:A = y`] THEN
  MATCH_MP_TAC RING_DIVIDES_RING_SUM_GEN THEN
  REWRITE_TAC[RING_OF_NUM; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p EXP (m + 1)) divides (binom(p,j) * (p EXP m) EXP j)`
  MP_TAC THENL
   [ASM_CASES_TAC `j:num = p` THENL
     [ASM_SIMP_TAC[BINOM_REFL; MULT_CLAUSES; EXP_EXP; DIVIDES_EXP_LE] THEN
      MP_TAC(SPECL [`m:num`; `2`; `p:num`] LE_MULT_LCANCEL) THEN
      ASM_ARITH_TAC;
      ASM_SMT_TAC[EXP_ADD; EXP_1; DIVIDES_MUL2; EXP_EXP;
        DIVIDES_EXP_LE_IMP; DIVIDES_PRIME_BINOM]];
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN
    ASM_SIMP_TAC[ring_divides; RING_OF_NUM; RING_MUL; RING_POW] THEN
    EXISTS_TAC
     `ring_mul R (ring_of_num R q)
       (ring_mul R (ring_pow R (x:A) j) (ring_pow R b (p - j)))` THEN
    ASM_SMT_TAC[RING_MUL; RING_OF_NUM; RING_POW; RING_MUL_POW;
      RING_OF_NUM_EXP; RING_OF_NUM_MUL_REARRANGE]]);;

let RING_POW_PRIME_POW_CONGRUENCE = prove
 (`!(R:A ring) p a b j.
        prime p /\ a IN ring_carrier R /\ b IN ring_carrier R /\
        ring_divides R (ring_of_num R p) (ring_sub R a b)
        ==> ring_divides R (ring_of_num R (p EXP (j + 1)))
              (ring_sub R (ring_pow R a (p EXP j)) (ring_pow R b (p EXP j)))`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[EXP; ADD_CLAUSES; EXP_1; RING_POW_1];
    ASM_SMT_TAC[RING_POW_PRIME_CONGRUENCE; RING_POW; RING_POW_POW; EXP]]);;

let RING_FRESHMAN_DIVIDES = prove
 (`!(R:A ring) p x y.
        prime p /\ x IN ring_carrier R /\ y IN ring_carrier R
        ==> ring_divides R (ring_of_num R p)
             (ring_sub R (ring_pow R (ring_add R x y) p)
                         (ring_add R (ring_pow R x p) (ring_pow R y p)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_BINOMIAL_THEOREM; RING_SUM_CLAUSES_RIGHT; LE_0; LT_NZ;
    PRIME_IMP_NZ] THEN
  ASM_SIMP_TAC[RING_POW; LE_0; RING_SUM_CLAUSES_LEFT;
    binom; BINOM_REFL; SUB_0; SUB_REFL; ring_pow; RING_OF_NUM_1; RING_MUL_LID;
    RING_MUL_RID; ADD_CLAUSES; RING_SUM;
    RING_RULE `ring_sub r (ring_add r (ring_add r a s) b) (ring_add r b a):A =
    s`] THEN
  ASM_SMT_TAC[RING_DIVIDES_RING_SUM_GEN; RING_OF_NUM; IN_NUMSEG;
    DIVIDES_PRIME_BINOM; divides; RING_OF_NUM_MUL; RING_DIVIDES_RMUL; RING_MUL;
    RING_POW; RING_DIVIDES_REFL; PRIME_IMP_NZ]);;

let INT_POW_PRIME_CONG = prove
 (`!p (c:int). prime p ==> (c pow p == c) (mod &p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. (&p:int) divides (&n pow p - &n)` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[INT_POW_ZERO; PRIME_IMP_NZ] THEN CONV_TAC INTEGER_RULE;
      MP_TAC(ISPECL [`integer_ring`; `p:num`; `&n:int`; `&1:int`]
        RING_FRESHMAN_DIVIDES) THEN
      ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; INTEGER_RING_DIVIDES;
        INTEGER_RING_OF_NUM; INTEGER_RING_POW; ring_sub; GSYM INT_OF_NUM_SUC;
        INT_POW_ONE] THEN
      UNDISCH_TAC `(&p:int) divides (&n pow p - &n)` THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
   (SPEC `c:int` INT_IMAGE) THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN CONV_TAC INTEGER_RULE;
    MP_TAC(ISPECL [`integer_ring`; `p:num`; `--(&n):int`; `&n:int`]
      RING_FRESHMAN_DIVIDES) THEN
    ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; INTEGER_RING_DIVIDES;
      INTEGER_RING_OF_NUM; INTEGER_RING_POW; ring_sub; INT_ADD_LINV;
      INT_POW_ZERO; PRIME_IMP_NZ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Integer polynomial rings: subrings, constants and the Frobenius           *)
(* congruence.                                                               *)
(* ------------------------------------------------------------------------- *)

let POLY_RING_SUBRING_OF_POLY_RING = prove
 (`!(r:A ring) (s:V->bool) t.
        s SUBSET t ==> ring_carrier(poly_ring r s) subring_of poly_ring r t`,
  ASM_SMT_TAC[subring_of; POLY_RING_MONO; RING_0; RING_1; RING_NEG;
    RING_ADD; RING_MUL; POLY_RING]);;

let RING_OF_INT_POLY_RING = prove
 (`!(r:A ring) (s:V->bool) n.
        ring_of_int (poly_ring r s) n = poly_const r (ring_of_int r n)`,
  MESON_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_HOMOMORPHISM_POLY_CONST]);;

let RING_OF_INT_INTEGER_POLY_RING = prove
 (`!s:V->bool.
        ring_of_int (poly_ring integer_ring s) = poly_const integer_ring`,
  REWRITE_TAC[FUN_EQ_THM; RING_OF_INT_POLY_RING; INTEGER_RING_OF_INT; I_THM]);;

let POLY_CONST_DIVIDES_POLY_RING_RESTRICT = prove
 (`!(r:A ring) (s:V->bool) t c p.
        p IN ring_carrier(poly_ring r s) /\
        ring_divides (poly_ring r t) (poly_const r c) p
        ==> ring_divides (poly_ring r s) (poly_const r c) p`,
  SIMP_TAC[POLY_CONST_DIVIDES_COEFFS_EQ]);;

let RING_HOMOMORPHISM_POLY_FROBENIUS = prove
 (`!p (s:V->bool).
        ring_homomorphism (poly_ring integer_ring s,poly_ring integer_ring s)
         (poly_extend (integer_ring,poly_ring integer_ring s)
           (poly_const integer_ring)
           (\i. ring_pow (poly_ring integer_ring s)
                  (poly_var integer_ring i) p))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
  SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_POW; POLY_VAR]);;

let POLY_FROBENIUS_CONGRUENCE = prove
 (`!p (s:V->bool) f.
        prime p /\ f IN ring_carrier(poly_ring integer_ring s)
        ==> ring_divides (poly_ring integer_ring s)
             (ring_of_num (poly_ring integer_ring s) p)
             (ring_sub (poly_ring integer_ring s)
               (poly_extend (integer_ring,poly_ring integer_ring s)
                 (poly_const integer_ring)
                 (\i. ring_pow (poly_ring integer_ring s)
                        (poly_var integer_ring i) p) f)
               (ring_pow (poly_ring integer_ring s) f p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_POLY_FROBENIUS) THEN
  ABBREV_TAC
   `sg = poly_extend (integer_ring,poly_ring integer_ring (s:V->bool))
          (poly_const integer_ring)
          (\i. ring_pow (poly_ring integer_ring s)
           (poly_var integer_ring i) p)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `s:V->bool`;
    `\f. f IN ring_carrier(poly_ring integer_ring (s:V->bool)) /\
         ring_divides (poly_ring integer_ring s)
          (ring_of_num (poly_ring integer_ring s) p)
          (ring_sub (poly_ring integer_ring s) (sg f)
            (ring_pow (poly_ring integer_ring s) f p))`]
   POLY_RING_INDUCT) THEN
  BETA_TAC THEN MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [(X_GEN_TAC `c:int` THEN DISCH_TAC THEN ASM_REWRITE_TAC[POLY_CONST] THEN
   EXPAND_TAC "sg" THEN
   SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST; INTEGER_RING;
            IN_UNIV] THEN
   SUBGOAL_THEN
    `ring_sub (poly_ring integer_ring (s:V->bool)) (poly_const integer_ring c)
       (ring_pow (poly_ring integer_ring s) (poly_const integer_ring c) p) =
     poly_const integer_ring (c - c pow p)`
   SUBST1_TAC THENL
    [ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_SUB;
      RING_HOMOMORPHISM_POLY_CONST; INTEGER_RING; INTEGER_RING_POW;
      ring_sub; INT_SUB];
     ALL_TAC] THEN
   REWRITE_TAC[RING_OF_NUM_POLY_RING; INTEGER_RING_OF_NUM;
               POLY_CONST_DIVIDES_CONST; INTEGER_RING_DIVIDES] THEN
   MP_TAC(SPEC_ALL INT_POW_PRIME_CONG) THEN
   ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE);
    (X_GEN_TAC `i:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[POLY_VAR] THEN
   EXPAND_TAC "sg" THEN
   ASM_SIMP_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST; RING_POW;
     POLY_VAR; RING_SUB_REFL; RING_DIVIDES_0; RING_OF_NUM]);
    (REPEAT GEN_TAC THEN
     STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
     FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
     MP_TAC(ISPECL [`poly_ring integer_ring (s:V->bool)`; `p:num`;
                    `x:(V->num)->int`; `y:(V->num)->int`]
                      RING_FRESHMAN_DIVIDES) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP RING_DIVIDES_NEG) THEN
     ASM_SIMP_TAC[RING_NEG_SUB; RING_POW; RING_ADD] THEN DISCH_TAC THEN
     MATCH_MP_TAC RING_DIVIDES_SUB_TRANS THEN
     EXISTS_TAC
      `ring_add (poly_ring integer_ring (s:V->bool))
        (ring_pow (poly_ring integer_ring s) x p)
        (ring_pow (poly_ring integer_ring s) y p)` THEN
     FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_ADD; RING_POW;
       RING_DIVIDES_SUB_ADD;
       MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th]));
    (REPEAT GEN_TAC THEN
     STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
     FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_MUL_POW; RING_POW;
       RING_DIVIDES_SUB_MUL; MATCH_MP RING_HOMOMORPHISM_MUL th;
       MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th]))]);;

(* ------------------------------------------------------------------------- *)
(* Witt polynomials and ghost components.                                    *)
(* ------------------------------------------------------------------------- *)

let witt_polynomial = new_definition
 `witt_polynomial p k =
    ring_sum (poly_ring integer_ring (:num)) {i | i <= k}
     (\i. ring_mul (poly_ring integer_ring (:num))
            (poly_const integer_ring (&(p EXP i)))
            (ring_pow (poly_ring integer_ring (:num)) (poly_var integer_ring i)
                      (p EXP (k - i))))`;;

let WITT_POLYNOMIAL = prove
 (`!p k. witt_polynomial p k IN ring_carrier(poly_ring integer_ring (:num))`,
  REWRITE_TAC[witt_polynomial; RING_SUM]);;

let RING_HOMOMORPHISM_WITT_GHOST = prove
 (`!(R:A ring) (R':B ring) f.
        ring_homomorphism(R,R') f
        ==> !p (a:num->A) k.
              (!i. a i IN ring_carrier R)
              ==> f(ring_sum R {i | i <= k}
                     (\i. ring_mul R (ring_of_num R (p EXP i))
                            (ring_pow R (a i) (p EXP (k - i))))) =
                  ring_sum R' {i | i <= k}
                     (\i. ring_mul R' (ring_of_num R' (p EXP i))
                            (ring_pow R' (f(a i)) (p EXP (k - i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o
    PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
    lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LE; RING_MUL; RING_OF_NUM;
                 RING_POW];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN ASM_SMT_TAC[RING_OF_NUM; RING_POW;
    RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_NUM;
    RING_HOMOMORPHISM_POW]);;

let POLY_EXTEND_WITT_POLYNOMIAL = prove
 (`!p k (R:A ring) a.
        (!i. a i IN ring_carrier R)
        ==> poly_extend (integer_ring,R) (ring_of_int R) a
          (witt_polynomial p k) =
            ring_sum R {i | i <= k}
             (\i. ring_mul R (ring_of_num R (p EXP i))
                    (ring_pow R (a i) (p EXP (k - i))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `R:A ring`; `(:num)`; `ring_of_int (R:A ring)`;
                 `a:num->A`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`p:num`; `\i. poly_var integer_ring i:(num->num)->int`; `k:num`] o
   MATCH_MP RING_HOMOMORPHISM_WITT_GHOST) THEN
  ASM_SIMP_TAC[POLY_VAR_UNIV; witt_polynomial; RING_OF_NUM_POLY_RING;
    INTEGER_RING_OF_NUM; POLY_EXTEND_VAR;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let POLY_EXTEND_WITT_POLYNOMIAL_POLY_RING = prove
 (`!p k (s:V->bool) a.
        (!i. a i IN ring_carrier(poly_ring integer_ring s))
        ==> poly_extend (integer_ring,poly_ring integer_ring s)
              (poly_const integer_ring) a (witt_polynomial p k) =
            ring_sum (poly_ring integer_ring s) {i | i <= k}
             (\i. ring_mul (poly_ring integer_ring s)
                    (ring_of_num (poly_ring integer_ring s) (p EXP i))
                    (ring_pow (poly_ring integer_ring s) (a i)
                     (p EXP (k - i))))`,
  ASM_SMT_TAC[POLY_EXTEND_WITT_POLYNOMIAL; RING_OF_INT_INTEGER_POLY_RING]);;

let WITT_GHOST_SUC = prove
 (`!(R:A ring) p a k.
        (!i. a i IN ring_carrier R)
        ==> ring_sum R {i | i <= SUC k}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (a i) (p EXP (SUC k - i)))) =
            ring_add R
             (ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (ring_pow R (a i) p) (p EXP (k - i)))))
             (ring_mul R (ring_of_num R (p EXP SUC k)) (a(SUC k)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_LE; RING_MUL; RING_OF_NUM; RING_POW] THEN
  ASM_SIMP_TAC[SUB_REFL; EXP; RING_POW_1] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[LT_SUC_LE] THEN ASM_SMT_TAC[RING_SUM_EQ; RING_POW_POW; EXP]);;

let WITT_GHOST_SUC_FROBENIUS = prove
 (`!(R:A ring) sg p a k.
        ring_homomorphism(R,R) sg /\
        (!i. a i IN ring_carrier R) /\
        (!i. sg(a i) = ring_pow R (a i) p)
        ==> ring_sum R {i | i <= SUC k}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (a i) (p EXP (SUC k - i)))) =
            ring_add R
             (sg(ring_sum R {i | i <= k}
                  (\i. ring_mul R (ring_of_num R (p EXP i))
                         (ring_pow R (a i) (p EXP (k - i))))))
             (ring_mul R (ring_of_num R (p EXP SUC k)) (a(SUC k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[WITT_GHOST_SUC;
    MATCH_MP RING_HOMOMORPHISM_WITT_GHOST th]));;

let WITT_GHOST_VAR_FROBENIUS = prove
 (`!p (c:num->V) k.
        ring_divides (poly_ring integer_ring (:V))
         (ring_of_num (poly_ring integer_ring (:V)) (p EXP SUC k))
         (ring_sub (poly_ring integer_ring (:V))
           (ring_sum (poly_ring integer_ring (:V)) {i | i <= SUC k}
             (\i. ring_mul (poly_ring integer_ring (:V))
                    (ring_of_num (poly_ring integer_ring (:V)) (p EXP i))
                    (ring_pow (poly_ring integer_ring (:V))
                       (poly_var integer_ring (c i)) (p EXP (SUC k - i)))))
           (poly_extend (integer_ring,poly_ring integer_ring (:V))
             (poly_const integer_ring)
             (\v. ring_pow (poly_ring integer_ring (:V))
                    (poly_var integer_ring v) p)
             (ring_sum (poly_ring integer_ring (:V)) {i | i <= k}
               (\i. ring_mul (poly_ring integer_ring (:V))
                      (ring_of_num (poly_ring integer_ring (:V)) (p EXP i))
                      (ring_pow (poly_ring integer_ring (:V))
                         (poly_var integer_ring (c i)) (p EXP (k - i)))))))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`p:num`; `(:V)`] RING_HOMOMORPHISM_POLY_FROBENIUS) THEN
  ABBREV_TAC
   `sg = poly_extend (integer_ring,poly_ring integer_ring (:V))
          (poly_const integer_ring)
          (\v. ring_pow (poly_ring integer_ring (:V))
           (poly_var integer_ring v) p)` THEN
  DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`poly_ring integer_ring (:V)`; `sg:((V->num)->int)->((V->num)->int)`;
    `p:num`; `\i. poly_var integer_ring ((c:num->V) i):(V->num)->int`;
    `k:num`] WITT_GHOST_SUC_FROBENIUS)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST; RING_POW;
     POLY_VAR_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[RING_SUM; RING_MUL; RING_OF_NUM;
    POLY_VAR_UNIV; RING_DIVIDES_RMUL; RING_DIVIDES_REFL;
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th;
    RING_RULE `ring_sub r (ring_add r a b) a = b:A`]));;

let WITT_GHOST_ZERO = prove
 (`!(R:A ring) p k.
        ~(p = 0)
        ==> ring_sum R {i | i <= k}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (ring_0 R) (p EXP (k - i)))) =
            ring_0 R`,
  SIMP_TAC[RING_POW_ZERO; EXP_EQ_0; RING_MUL_RZERO; RING_OF_NUM; RING_SUM_0]);;

let WITT_GHOST_NEG = prove
 (`!(R:A ring) p a k.
        ODD p /\ (!i. a i IN ring_carrier R)
        ==> ring_sum R {i | i <= k}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (ring_neg R (a i)) (p EXP (k - i)))) =
            ring_neg R
             (ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (a i) (p EXP (k - i)))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_NEG; GSYM NOT_ODD; ODD_EXP;
    RING_MUL_RNEG; RING_OF_NUM; RING_POW] THEN
  MATCH_MP_TAC RING_SUM_NEG THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LE; RING_MUL; RING_OF_NUM; RING_POW]);;

let WITT_GHOST_SELECT = prove
 (`!(R:A ring) p P a k.
        ~(p = 0) /\ (!i. a i IN ring_carrier R)
        ==> ring_add R
             (ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (if P i then a i else ring_0 R)
                                  (p EXP (k - i)))))
             (ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (if P i then ring_0 R else a i)
                                  (p EXP (k - i))))) =
            ring_sum R {i | i <= k}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (a i) (p EXP (k - i))))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LE; RING_MUL; RING_OF_NUM; RING_POW; RING_0];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_POW_ZERO; EXP_EQ_0; RING_MUL_RZERO; RING_OF_NUM;
    RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL; RING_POW]);;

let WITT_GHOST_SHIFT = prove
 (`!(R:A ring) p a k.
        (!i. a i IN ring_carrier R) /\ ~(p = 0)
        ==> ring_sum R {i | i <= k}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (if i = 0 then ring_0 R else a(i - 1))
                                 (p EXP (k - i)))) =
            if k = 0 then ring_0 R
            else ring_mul R (ring_of_num R p)
                  (ring_sum R {i | i <= k - 1}
                    (\i. ring_mul R (ring_of_num R (p EXP i))
                           (ring_pow R (a i) (p EXP (k - 1 - i)))))`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `k:num` num_CASES) THEN
  REWRITE_TAC[NOT_SUC; SUC_SUB1; NUMSEG_LE] THENL
   [SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; SUB_REFL; CONJUNCT1 EXP;
             RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO; RING_OF_NUM; COND_ID];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_CLAUSES_LEFT o lhand o snd) THEN
  REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_0; RING_POW_ZERO; EXP_EQ_0; RING_MUL_RZERO;
    RING_ADD_LZERO; RING_SUM] THEN
  REWRITE_TAC[ADD1; RING_SUM_OFFSET] THEN
  REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB;
              ARITH_RULE `(m + 1) - (i + 1) = m - i`] THEN
  ASM_SMT_TAC[RING_SUM_LMUL; RING_OF_NUM; FINITE_NUMSEG; RING_MUL; RING_POW;
    RING_SUM_EQ; EXP_ADD; RING_OF_NUM_MUL; RING_MUL_AC]);;

let WITT_GHOST_INJECTIVE = prove
 (`!(R:A ring) p a b.
        integral_domain R /\ ring_char R = 0 /\ ~(p = 0) /\
        (!i. a i IN ring_carrier R /\ b i IN ring_carrier R) /\
        (!k. ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (a i) (p EXP (k - i)))) =
             ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (b i) (p EXP (k - i)))))
        ==> !k. a k = b k`,
  REPEAT GEN_TAC THEN INTRO_TAC "dom char p0 ab gh" THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REMOVE_THEN "gh" (MP_TAC o SPEC `k:num`) THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_LE; RING_MUL; RING_OF_NUM; SUB_REFL;
    CONJUNCT1 EXP; RING_POW_1] THEN
  SUBGOAL_THEN
   `ring_sum R {i | i < k}
     (\i. ring_mul R (ring_of_num R (p EXP i))
            (ring_pow R ((a:num->A) i) (p EXP (k - i)))) =
    ring_sum R {i | i < k}
     (\i. ring_mul R (ring_of_num R (p EXP i))
            (ring_pow R (b i) (p EXP (k - i))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_ADD_LCANCEL; RING_SUM; RING_MUL; RING_OF_NUM;
    INTEGRAL_DOMAIN_MUL_LCANCEL; RING_CHAR_EQ_0; EXP_EQ_0]);;

let WITT_GHOST_INJECTIVE_POLY_RING = prove
 (`!p (s:V->bool) a b.
        ~(p = 0) /\
        (!i. a i IN ring_carrier(poly_ring integer_ring s) /\
             b i IN ring_carrier(poly_ring integer_ring s)) /\
        (!k. ring_sum (poly_ring integer_ring s) {i | i <= k}
               (\i. ring_mul (poly_ring integer_ring s)
                      (ring_of_num (poly_ring integer_ring s) (p EXP i))
                      (ring_pow (poly_ring integer_ring s) (a i)
                                (p EXP (k - i)))) =
             ring_sum (poly_ring integer_ring s) {i | i <= k}
               (\i. ring_mul (poly_ring integer_ring s)
                      (ring_of_num (poly_ring integer_ring s) (p EXP i))
                      (ring_pow (poly_ring integer_ring s) (b i)
                                (p EXP (k - i)))))
        ==> !k. a k = b k`,
  ASM_SMT_TAC[WITT_GHOST_INJECTIVE; INTEGRAL_DOMAIN_POLY_RING;
    INTEGRAL_DOMAIN_INTEGER_RING; RING_CHAR_POLY_RING; INTEGER_RING_CHAR]);;

let WITT_GHOST_CONGRUENCE = prove
 (`!(R:A ring) p n a b.
        integral_domain R /\ ring_char R = 0 /\ prime p /\
        (!i. a i IN ring_carrier R /\ b i IN ring_carrier R) /\
        (!k. k < n
             ==> ring_divides R (ring_of_num R (p EXP (k + 1)))
                  (ring_sub R
                    (ring_sum R {i | i <= k}
                      (\i. ring_mul R (ring_of_num R (p EXP i))
                             (ring_pow R (a i) (p EXP (k - i)))))
                    (ring_sum R {i | i <= k}
                      (\i. ring_mul R (ring_of_num R (p EXP i))
                             (ring_pow R (b i) (p EXP (k - i)))))))
        ==> !k. k < n
                ==> ring_divides R (ring_of_num R p) (ring_sub R (a k) (b k))`,
  REPEAT GEN_TAC THEN INTRO_TAC "dom char pr ab gh" THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_OF_NUM_POW_CANCEL THEN
  EXISTS_TAC `k:num` THEN ASM_SIMP_TAC[RING_SUB; PRIME_IMP_NZ] THEN
  REMOVE_THEN "gh" (MP_TAC o SPEC `k:num`) THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_LE; RING_MUL; RING_OF_NUM; SUB_REFL;
    CONJUNCT1 EXP; RING_POW_1] THEN
  ABBREV_TAC
   `sa = ring_sum R {i | i < k}
          (\i. ring_mul R (ring_of_num R (p EXP i))
                 (ring_pow R ((a:num->A) i) (p EXP (k - i))))` THEN
  ABBREV_TAC
   `sb = ring_sum R {i | i < k}
          (\i. ring_mul R (ring_of_num R (p EXP i))
                 (ring_pow R ((b:num->A) i) (p EXP (k - i))))` THEN
  SUBGOAL_THEN
   `ring_divides R (ring_of_num R (p EXP (k + 1))) (ring_sub R sa sb:A)`
  MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["sa"; "sb"] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; RING_OF_NUM; RING_POW];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_DIVIDES_RING_SUM_GEN THEN
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUB_LDISTRIB; RING_OF_NUM; RING_POW] THEN
    SUBGOAL_THEN `p EXP (k + 1) = p EXP i * p EXP ((k - i) + 1)` SUBST1_TAC
    THENL [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
           ALL_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_OF_NUM_LMUL THEN
    MATCH_MP_TAC RING_POW_PRIME_POW_CONGRUENCE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sa:A) IN ring_carrier R /\ sb IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["sa"; "sb"] THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_DIVIDES_SUB o
             ONCE_REWRITE_RULE[CONJ_SYM]) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_OF_NUM;
    RING_RULE `ring_sub r (ring_sub r (ring_add r a x) (ring_add r b y))
    (ring_sub r a b):A = ring_sub r x y`; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The addition polynomials and their integrality (Dwork's lemma).           *)
(* ------------------------------------------------------------------------- *)

let witt_add_poly = new_definition
 `witt_add_poly p =
    @S. !k. S k IN
            ring_carrier(poly_ring integer_ring {v:bool#num | SND v <= k}) /\
            poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
              (poly_const integer_ring) S (witt_polynomial p k) =
            ring_add (poly_ring integer_ring (:bool#num))
             (poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
                (poly_const integer_ring) (\i. poly_var integer_ring (T,i))
                (witt_polynomial p k))
             (poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
                (poly_const integer_ring) (\i. poly_var integer_ring (F,i))
                (witt_polynomial p k))`;;

let WITT_POLYNOMIAL_GHOST_EXISTS = prove
 (`!p (u:num->V->bool) t.
     prime p /\
     (!i k. i <= k ==> u i SUBSET u k) /\
     (!k. t k IN ring_carrier(poly_ring integer_ring (u k))) /\
     (!k. ring_divides (poly_ring integer_ring (:V))
            (ring_of_num (poly_ring integer_ring (:V)) (p EXP SUC k))
            (ring_sub (poly_ring integer_ring (:V)) (t (SUC k))
              (poly_extend (integer_ring,poly_ring integer_ring (:V))
                 (poly_const integer_ring)
                 (\v. ring_pow (poly_ring integer_ring (:V))
                        (poly_var integer_ring v) p) (t k))))
     ==> ?S. !k. S k IN ring_carrier(poly_ring integer_ring (u k)) /\
                 ring_sum (poly_ring integer_ring (:V)) {i | i <= k}
                  (\i. ring_mul (poly_ring integer_ring (:V))
                         (ring_of_num (poly_ring integer_ring (:V)) (p EXP i))
                         (ring_pow (poly_ring integer_ring (:V)) (S i)
                                   (p EXP (k - i)))) = t k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `(:V)`] POLY_FROBENIUS_CONGRUENCE) THEN
  MP_TAC(ISPECL [`p:num`; `(:V)`] RING_HOMOMORPHISM_POLY_FROBENIUS) THEN
  ABBREV_TAC
   `sg = poly_extend (integer_ring,poly_ring integer_ring (:V))
          (poly_const integer_ring)
          (\v. ring_pow (poly_ring integer_ring (:V))
           (poly_var integer_ring v) p)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "frob") THEN
  SUBGOAL_THEN
   `(!k. ring_carrier(poly_ring integer_ring ((u:num->V->bool) k)) subring_of
         poly_ring integer_ring (:V)) /\
    (!i k x. i <= k /\ x IN ring_carrier(poly_ring integer_ring (u i))
             ==> x IN ring_carrier(poly_ring integer_ring (u k)) /\
                 x IN ring_carrier(poly_ring integer_ring (:V))) /\
    (!k n x. x IN ring_carrier(poly_ring integer_ring (u k)) /\
             ring_divides (poly_ring integer_ring (:V))
               (ring_of_num (poly_ring integer_ring (:V)) n) x
             ==> ?q. q IN ring_carrier(poly_ring integer_ring (u k)) /\
                     ring_mul (poly_ring integer_ring (:V))
                       (ring_of_num (poly_ring integer_ring (:V)) n) q = x)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mono")
    (LABEL_TAC "sat"))) THENL
   [SIMP_TAC[POLY_RING_SUBRING_OF_POLY_RING; SUBSET_UNIV] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[POLY_RING_MONO; SUBSET_UNIV];
      ASM_SMT_TAC[RING_OF_NUM_POLY_RING; POLY_CONST_DIVIDES_POLY_RING_RESTRICT;
        ring_divides; POLY_RING]];
    ALL_TAC] THEN
  ABBREV_TAC `R = poly_ring integer_ring (:V)` THEN
  MP_TAC(ISPEC
   `\f k. @q. q IN ring_carrier(poly_ring integer_ring ((u:num->V->bool) k)) /\
              ring_mul R (ring_of_num R (p EXP k)) q =
              ring_sub R ((t:num->(V->num)->int) k)
               (ring_sum R {i | i < k}
                 (\i. ring_mul R (ring_of_num R (p EXP i))
                        (ring_pow R ((f:num->(V->num)->int) i)
                                  (p EXP (k - i)))))`
   WF_REC_num) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `S:num->(V->num)->int` (LABEL_TAC "wf")) THEN
    EXISTS_TAC `S:num->(V->num)->int`] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  SUBGOAL_THEN
   `(S:num->(V->num)->int) k IN
    ring_carrier(poly_ring integer_ring ((u:num->V->bool) k)) /\
    ring_mul R (ring_of_num R (p EXP k)) (S k) =
    ring_sub R ((t:num->(V->num)->int) k)
     (ring_sum R {i | i < k}
       (\i. ring_mul R (ring_of_num R (p EXP i))
              (ring_pow R (S i) (p EXP (k - i)))))`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "wf" (SUBST1_TAC o SPEC `k:num`) THEN BETA_TAC THEN
    CONV_TAC SELECT_CONV THEN USE_THEN "sat" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_SUB; IN_SUBRING_SUM; IN_SUBRING_MUL;
       IN_SUBRING_NUM; IN_SUBRING_POW];
      ALL_TAC] THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)
     (SPEC `k:num` num_CASES) THENL
     [ASM_SMT_TAC[RING_OF_NUM_1; RING_DIVIDES_1; RING_SUB; RING_SUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i <= j ==> (S:num->(V->num)->int) i IN ring_carrier R /\
                     sg(S i) IN ring_carrier R`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[LT_SUC_LE; LE_REFL; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_SUB_TRANS THEN
    EXISTS_TAC `sg((t:num->(V->num)->int) j):(V->num)->int` THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[LE_REFL];
      ASM_MESON_TAC[LE_REFL; RING_HOMOMORPHISM_IN_CARRIER];
      REWRITE_TAC[RING_SUM];
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ih" (SUBST1_TAC o SYM o CONJUNCT2 o
      C MATCH_MP (ARITH_RULE `j < SUC j`)) THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o
      PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
      lhand o rand o snd)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM; RING_MUL; RING_OF_NUM;
        RING_POW];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[LT_SUC_LE] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM; o_THM] THEN
      ASM_SMT_TAC[RING_MUL; RING_OF_NUM; RING_POW;
        RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_DIVIDES_RING_SUM_GEN THEN
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM; o_THM] THEN
    ASM_SMT_TAC[RING_POW; RING_OF_NUM; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_NUM; EXP_ADD;
      RING_SUB_LDISTRIB; EXP; RING_POW_POW; RING_DIVIDES_OF_NUM_LMUL;
      RING_POW_PRIME_POW_CONGRUENCE];
    REMOVE_THEN "wf" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `(S:num->(V->num)->int) k IN ring_carrier R /\
    (t:num->(V->num)->int) k IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LE_REFL]; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_LE; RING_MUL; RING_OF_NUM; RING_POW] THEN
  ASM_SIMP_TAC[SUB_REFL; EXP; RING_POW_1; RING_SUM; RING_RULE
   `ring_add r a (ring_sub r b a):A = b`]);;

(* The existence of the Witt polynomials of a binary operation by Dwork's    *)
(* lemma: the operation keeps subrings (sth), commutes with ring             *)
(* homomorphisms (hth) and respects congruences (cth).                       *)
let WITT_PAIR_POLY_EXISTS_TAC sth hth cth =
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC WITT_POLYNOMIAL_GHOST_EXISTS THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_TRANS];
    X_GEN_TAC `k:num` THEN MATCH_MP_TAC sth THEN
    ASM_SMT_TAC[POLY_RING_SUBRING_OF_POLY_RING; IN_SUBRING_SUM;
      IN_SUBRING_MUL; IN_SUBRING_NUM; IN_SUBRING_POW; POLY_VAR];
    X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`p:num`; `(:bool#num)`]
      RING_HOMOMORPHISM_POLY_FROBENIUS) THEN
    DISCH_THEN(fun th ->
      SIMP_TAC[RING_SUM; MATCH_MP hth th] THEN MATCH_MP_TAC cth THEN
      SIMP_TAC[WITT_GHOST_VAR_FROBENIUS; RING_SUM;
        MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th])];;

let WITT_ADD_POLY_EXISTS = prove
 (`!p. prime p
       ==> ?S. !k. S k IN
                   ring_carrier(poly_ring integer_ring
                                {v:bool#num | SND v <= k}) /\
                   ring_sum (poly_ring integer_ring (:bool#num)) {i | i <= k}
                    (\i. ring_mul (poly_ring integer_ring (:bool#num))
                           (ring_of_num (poly_ring integer_ring
                                         (:bool#num)) (p EXP i))
                           (ring_pow (poly_ring integer_ring (:bool#num)) (S i)
                                     (p EXP (k - i)))) =
                   ring_add (poly_ring integer_ring (:bool#num))
                    (ring_sum (poly_ring integer_ring (:bool#num)) {i | i <= k}
                      (\i. ring_mul (poly_ring integer_ring (:bool#num))
                             (ring_of_num (poly_ring integer_ring (:bool#num))
                                (p EXP i))
                             (ring_pow (poly_ring integer_ring (:bool#num))
                                (poly_var integer_ring (T,i)) (p EXP (k - i)))))
                    (ring_sum (poly_ring integer_ring (:bool#num)) {i | i <= k}
                      (\i. ring_mul (poly_ring integer_ring (:bool#num))
                             (ring_of_num (poly_ring integer_ring (:bool#num))
                                (p EXP i))
                             (ring_pow (poly_ring integer_ring (:bool#num))
                                (poly_var integer_ring (F,i))
                                  (p EXP (k - i)))))`,
  WITT_PAIR_POLY_EXISTS_TAC IN_SUBRING_ADD RING_HOMOMORPHISM_ADD
    RING_DIVIDES_SUB_ADD);;

(* The characterization of a family of Witt polynomials that is defined by   *)
(* choice (dth), from their existence with ghost components as sums (eth).   *)
let WITT_POLY_SELECT_TAC =
  let uth = MESON[POLY_RING_MONO; SUBSET_UNIV]
   `!(r:A ring) (s:V->bool) p.
        p IN ring_carrier(poly_ring r s)
        ==> p IN ring_carrier(poly_ring r (:V))` in
  fun dth eth ->
    REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
    REWRITE_TAC[dth] THEN CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP eth) THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o GEN `i:num` o MATCH_MP uth o CONJUNCT1 o
                SPEC `i:num`) THEN
    ASM_SIMP_TAC[POLY_EXTEND_WITT_POLYNOMIAL_POLY_RING; POLY_VAR_UNIV];;

let WITT_ADD_POLY = prove
 (`!p k. prime p
         ==> witt_add_poly p k IN
             ring_carrier(poly_ring integer_ring {v:bool#num | SND v <= k}) /\
             poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
               (poly_const integer_ring) (witt_add_poly p)
                 (witt_polynomial p k) =
             ring_add (poly_ring integer_ring (:bool#num))
              (poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
                 (poly_const integer_ring) (\i. poly_var integer_ring (T,i))
                 (witt_polynomial p k))
              (poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
                 (poly_const integer_ring) (\i. poly_var integer_ring (F,i))
                 (witt_polynomial p k))`,
  WITT_POLY_SELECT_TAC witt_add_poly WITT_ADD_POLY_EXISTS);;

(* From the characterization th of a family of Witt polynomials: they lie in *)
(* the ring of polynomials in all the variables, with the ghost components   *)
(* written as sums.                                                          *)
let WITT_POLY_SUM_TAC th =
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[th; POLY_RING_MONO; SUBSET_UNIV];
    ASM_SMT_TAC[th; POLY_EXTEND_WITT_POLYNOMIAL_POLY_RING; POLY_VAR_UNIV]];;

let WITT_ADD_POLY_SUM = prove
 (`!p. prime p
       ==> (!k. witt_add_poly p k IN
                ring_carrier(poly_ring integer_ring (:bool#num))) /\
           (!k. ring_sum (poly_ring integer_ring (:bool#num)) {i | i <= k}
                 (\i. ring_mul (poly_ring integer_ring (:bool#num))
                        (ring_of_num (poly_ring integer_ring (:bool#num))
                           (p EXP i))
                        (ring_pow (poly_ring integer_ring (:bool#num))
                           (witt_add_poly p i) (p EXP (k - i)))) =
                ring_add (poly_ring integer_ring (:bool#num))
                 (ring_sum (poly_ring integer_ring (:bool#num)) {i | i <= k}
                   (\i. ring_mul (poly_ring integer_ring (:bool#num))
                          (ring_of_num (poly_ring integer_ring (:bool#num))
                             (p EXP i))
                          (ring_pow (poly_ring integer_ring (:bool#num))
                             (poly_var integer_ring (T,i)) (p EXP (k - i)))))
                 (ring_sum (poly_ring integer_ring (:bool#num)) {i | i <= k}
                   (\i. ring_mul (poly_ring integer_ring (:bool#num))
                          (ring_of_num (poly_ring integer_ring (:bool#num))
                             (p EXP i))
                          (ring_pow (poly_ring integer_ring (:bool#num))
                             (poly_var integer_ring (F,i)) (p EXP (k - i))))))`,
  WITT_POLY_SUM_TAC WITT_ADD_POLY);;

(* ------------------------------------------------------------------------- *)
(* Evaluating the addition polynomials: naturality, ghost components and     *)
(* locality.                                                                 *)
(* ------------------------------------------------------------------------- *)

let POLY_EXTEND_RING_OF_INT_HOMOMORPHIC_IMAGE = prove
 (`!(R:A ring) (R':B ring) f (x:V->A) q.
        ring_homomorphism(R,R') f /\ (!v. x v IN ring_carrier R) /\
        q IN ring_carrier(poly_ring integer_ring (:V))
        ==> f(poly_extend (integer_ring,R) (ring_of_int R) x q) =
            poly_extend (integer_ring,R') (ring_of_int R') (\v. f(x v)) q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `R:A ring`; `R':B ring`;
                 `ring_of_int (R:A ring)`; `(:V)`; `x:V->A`;
                 `f:A->B`; `q:(V->num)->int`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; SUBSET;
                  FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[POLY_EXTEND_EQ; o_THM; RING_HOMOMORPHISM_RING_OF_INT;
    RING_HOMOMORPHISM_IN_CARRIER]);;

let WITT_ADD_POLY_HOMOMORPHIC_IMAGE = prove
 (`!p (R:A ring) (R':B ring) f x y i.
        prime p /\ ring_homomorphism(R,R') f /\
        (!j. x j IN ring_carrier R /\ y j IN ring_carrier R)
        ==> f(poly_extend (integer_ring,R) (ring_of_int R)
               (\v. if FST v then x(SND v) else y(SND v))
               (witt_add_poly p i)) =
            poly_extend (integer_ring,R') (ring_of_int R')
               (\v. if FST v then f(x(SND v)) else f(y(SND v)))
               (witt_add_poly p i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_RING_OF_INT_HOMOMORPHIC_IMAGE; WITT_ADD_POLY_SUM;
    COND_RAND; COND_RATOR; COND_ID]);;

let RING_HOMOMORPHISM_WITT_PAIR_EVAL = prove
 (`!(R:A ring) x y.
        (!j. x j IN ring_carrier R /\ y j IN ring_carrier R)
        ==> ring_homomorphism(poly_ring integer_ring (:bool#num),R)
             (poly_extend (integer_ring,R) (ring_of_int R)
               (\v. if FST v then x(SND v) else y(SND v))) /\
            (!b j. poly_extend (integer_ring,R) (ring_of_int R)
                    (\v. if FST v then x(SND v) else y(SND v))
                    (poly_var integer_ring (b,j)) =
                   if b then x j else y j)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_VAR;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

(* The evaluation of Z[X,Y] at the sequences x and y gets the name ev, with  *)
(* the facts of RING_HOMOMORPHISM_WITT_PAIR_EVAL about it as assumptions.    *)
let WITT_PAIR_EVAL_TAC =
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_WITT_PAIR_EVAL) THEN
  ABBREV_TAC
   `ev = poly_extend (integer_ring,R) (ring_of_int R)
          (\v. if FST v then (x:num->A)(SND v) else y(SND v))` THEN
  STRIP_TAC;;

let WITT_ADD_POLY_GHOST = prove
 (`!p (R:A ring) x y k.
        prime p /\ (!j. x j IN ring_carrier R /\ y j IN ring_carrier R)
        ==> ring_sum R {i | i <= k}
             (\i. ring_mul R (ring_of_num R (p EXP i))
                    (ring_pow R
                      (poly_extend (integer_ring,R) (ring_of_int R)
                        (\v. if FST v then x(SND v) else y(SND v))
                        (witt_add_poly p i)) (p EXP (k - i)))) =
            ring_add R
             (ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (x i) (p EXP (k - i)))))
             (ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (y i) (p EXP (k - i)))))`,
  REPEAT STRIP_TAC THEN WITT_PAIR_EVAL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WITT_ADD_POLY_SUM) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ev:(((bool#num)->num)->int)->A` o
                SPEC `k:num`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
    MATCH_MP RING_HOMOMORPHISM_WITT_GHOST th; RING_SUM; POLY_VAR_UNIV]));;

let WITT_ADD_POLY_LOCAL = prove
 (`!p (R:A ring) x y x' y' i.
        prime p /\
        (!j. j <= i ==> x j IN ring_carrier R /\ y j IN ring_carrier R /\
                        x' j = x j /\ y' j = y j)
        ==> poly_extend (integer_ring,R) (ring_of_int R)
              (\v. if FST v then x'(SND v) else y'(SND v))
              (witt_add_poly p i) =
            poly_extend (integer_ring,R) (ring_of_int R)
              (\v. if FST v then x(SND v) else y(SND v))
              (witt_add_poly p i)`,
  ASM_SMT_TAC[POLY_EXTEND_EQ; WITT_ADD_POLY]);;

let WITT_ADD_POLY_0 = prove
 (`!p (R:A ring) x y.
        prime p /\ (!j. x j IN ring_carrier R /\ y j IN ring_carrier R)
        ==> poly_extend (integer_ring,R) (ring_of_int R)
              (\v. if FST v then x(SND v) else y(SND v)) (witt_add_poly p 0) =
            ring_add R (x 0) (y 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `R:A ring`; `x:num->A`; `y:num->A`; `0`]
    WITT_ADD_POLY_GHOST) THEN
  ASM_SIMP_TAC[LE; SING_GSPEC; RING_SUM_SING; SUB_REFL; EXP; RING_OF_NUM_1;
    RING_POW_1; RING_MUL_LID; POLY_EXTEND]);;

(* ------------------------------------------------------------------------- *)
(* The identities of the addition polynomials, universally and in any ring.  *)
(* ------------------------------------------------------------------------- *)

let WITT_ADD_POLY_SELECT_UNIVERSAL = prove
 (`!p. prime p
       ==> !P i.
             poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
               (ring_of_int (poly_ring integer_ring (:bool#num)))
               (\v. if FST v
                    then if P(SND v) then poly_var integer_ring (T,SND v)
                         else ring_0 (poly_ring integer_ring (:bool#num))
                    else if P(SND v)
                         then ring_0 (poly_ring integer_ring (:bool#num))
                         else poly_var integer_ring (T,SND v))
               (witt_add_poly p i) = poly_var integer_ring (T,i)`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `P:num->bool` THEN
  MATCH_MP_TAC WITT_GHOST_INJECTIVE_POLY_RING THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `(:bool#num)`] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; POLY_EXTEND; POLY_VAR_UNIV] THEN
  X_GEN_TAC `k:num` THEN
  MP_TAC(BETA_RULE(ISPECL
   [`p:num`; `poly_ring integer_ring (:bool#num)`;
    `\j. if P j then (poly_var integer_ring (T,j):((bool#num)->num)->int)
         else ring_0 (poly_ring integer_ring (:bool#num))`;
    `\j. if P j then ring_0 (poly_ring integer_ring (:bool#num))
         else (poly_var integer_ring (T,j):((bool#num)->num)->int)`; `k:num`]
   WITT_ADD_POLY_GHOST)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[POLY_VAR_UNIV; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[WITT_GHOST_SELECT; PRIME_IMP_NZ; POLY_VAR_UNIV]);;

let WITT_ADD_POLY_DISJOINT = prove
 (`!p (R:A ring) x y i.
        prime p /\ (!j. x j IN ring_carrier R /\ y j IN ring_carrier R) /\
        (!j. x j = ring_0 R \/ y j = ring_0 R)
        ==> poly_extend (integer_ring,R) (ring_of_int R)
              (\v. if FST v then x(SND v) else y(SND v)) (witt_add_poly p i) =
            ring_add R (x i) (y i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:A ring`; `\j. ring_add R ((x:num->A) j) (y j)`;
    `\j. ring_add R ((x:num->A) j) (y j)`]
   RING_HOMOMORPHISM_WITT_PAIR_EVAL) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  ABBREV_TAC
   `ev = poly_extend (integer_ring,R) (ring_of_int R)
          (\v. if FST v then ring_add R ((x:num->A)(SND v)) (y(SND v))
               else ring_add R (x(SND v)) (y(SND v)))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. (if ~((x:num->A) j = ring_0 R) then ring_add R (x j) (y j)
         else ring_0 R) = x j /\
        (if ~(x j = ring_0 R) then ring_0 R else ring_add R (x j) (y j)) =
        y j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ADD_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`p:num`; `poly_ring integer_ring (:bool#num)`; `R:A ring`;
    `ev:(((bool#num)->num)->int)->A`;
    `\j. if ~((x:num->A) j = ring_0 R)
         then (poly_var integer_ring (T,j):((bool#num)->num)->int)
         else ring_0 (poly_ring integer_ring (:bool#num))`;
    `\j. if ~((x:num->A) j = ring_0 R)
         then ring_0 (poly_ring integer_ring (:bool#num))
         else (poly_var integer_ring (T,j):((bool#num)->num)->int)`; `i:num`]
   WITT_ADD_POLY_HOMOMORPHIC_IMAGE)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[POLY_VAR_UNIV; RING_0];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o DEPTH_CONV)
   [GEN `b:bool` (ISPECL [`b:bool`; `ev:(((bool#num)->num)->int)->A`]
                    COND_RAND)] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  ASM_SIMP_TAC[WITT_ADD_POLY_SELECT_UNIVERSAL]);;

let WITT_ADD_POLY_SHIFT_UNIVERSAL = prove
 (`!p. prime p
       ==> !i. poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
                 (ring_of_int (poly_ring integer_ring (:bool#num)))
                 (\v. if FST v
                      then if SND v = 0
                           then ring_0 (poly_ring integer_ring (:bool#num))
                           else poly_var integer_ring (T,SND v - 1)
                      else if SND v = 0
                           then ring_0 (poly_ring integer_ring (:bool#num))
                           else poly_var integer_ring (F,SND v - 1))
                 (witt_add_poly p i) =
               if i = 0 then ring_0 (poly_ring integer_ring (:bool#num))
               else witt_add_poly p (i - 1)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC WITT_GHOST_INJECTIVE_POLY_RING THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `(:bool#num)`] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; POLY_EXTEND] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; WITT_ADD_POLY_SUM];
    X_GEN_TAC `k:num`] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`p:num`; `poly_ring integer_ring (:bool#num)`;
    `\j. if j = 0 then ring_0 (poly_ring integer_ring (:bool#num))
         else (poly_var integer_ring (T,j - 1):((bool#num)->num)->int)`;
    `\j. if j = 0 then ring_0 (poly_ring integer_ring (:bool#num))
         else (poly_var integer_ring (F,j - 1):((bool#num)->num)->int)`;
    `k:num`]
   WITT_ADD_POLY_GHOST)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[POLY_VAR_UNIV; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(BETA_RULE(ISPECL
   [`poly_ring integer_ring (:bool#num)`; `p:num`; t; `k:num`]
   WITT_GHOST_SHIFT)))
   [`\j. (poly_var integer_ring (T,j):((bool#num)->num)->int)`;
    `\j. (poly_var integer_ring (F,j):((bool#num)->num)->int)`;
    `witt_add_poly p`] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; POLY_VAR_UNIV; WITT_ADD_POLY_SUM] THEN
  ASM_SMT_TAC[RING_ADD_LZERO; RING_ADD_LDISTRIB; RING_OF_NUM; RING_SUM]);;

let WITT_ADD_POLY_SHIFT = prove
 (`!p (R:A ring) x y i.
        prime p /\ (!j. x j IN ring_carrier R /\ y j IN ring_carrier R)
        ==> poly_extend (integer_ring,R) (ring_of_int R)
              (\v. if FST v
                   then if SND v = 0 then ring_0 R else x(SND v - 1)
                   else if SND v = 0 then ring_0 R else y(SND v - 1))
              (witt_add_poly p i) =
            if i = 0 then ring_0 R
            else poly_extend (integer_ring,R) (ring_of_int R)
                   (\v. if FST v then x(SND v) else y(SND v))
                   (witt_add_poly p (i - 1))`,
  REPEAT STRIP_TAC THEN WITT_PAIR_EVAL_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`p:num`; `poly_ring integer_ring (:bool#num)`; `R:A ring`;
    `ev:(((bool#num)->num)->int)->A`;
    `\j. if j = 0 then ring_0 (poly_ring integer_ring (:bool#num))
         else (poly_var integer_ring (T,j - 1):((bool#num)->num)->int)`;
    `\j. if j = 0 then ring_0 (poly_ring integer_ring (:bool#num))
         else (poly_var integer_ring (F,j - 1):((bool#num)->num)->int)`;
    `i:num`]
   WITT_ADD_POLY_HOMOMORPHIC_IMAGE)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[POLY_VAR_UNIV; RING_0];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o DEPTH_CONV)
   [GEN `b:bool` (ISPECL [`b:bool`; `ev:(((bool#num)->num)->int)->A`]
                    COND_RAND)] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  ASM_SIMP_TAC[WITT_ADD_POLY_SHIFT_UNIVERSAL] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0]);;
