(* ========================================================================= *)
(* The Witt ring W(R) for odd primes p.                                      *)
(*                                                                           *)
(* A Witt vector over a ring R is a sequence x : num -> A of elements of R;  *)
(* its ghost component k is ring_sum R {i | i <= k} (p^i x_i^(p^(k-i))), as  *)
(* in FLT/wittvectors.ml. witt_mul_poly p n are the multiplication           *)
(* polynomials, in the variables (T,i) = X_i and (F,i) = Y_i of              *)
(* witt_add_poly, characterized by w_n(P) = w_n(X) w_n(Y), and               *)
(* witt_frobenius_poly p n the Frobenius polynomials, w_n(Phi) = w_(n+1)(X), *)
(* in the variables X_i; both are integral by Dwork's lemma                  *)
(* (WITT_POLYNOMIAL_GHOST_EXISTS), and Phi_n == X_n^p (mod p)                *)
(* (WITT_FROBENIUS_POLY_CONGRUENCE). witt_ring p R is the ring of all        *)
(* sequences with zero, unit (1,0,0,...), coordinatewise negation (p odd)    *)
(* and the addition and multiplication polynomials (WITT_RING).              *)
(*                                                                           *)
(* The ring axioms are proved for integral domains of characteristic 0 by    *)
(* the injectivity of the ghost map, then for any R as the image of W(Z[A])  *)
(* under y |-> h o y, h the evaluation Z[A] -> R with X_a |-> a (the         *)
(* transport lemmas WITT_RING_PULLBACK and WITT_RING_PUSHFORWARD). The same  *)
(* route (WITT_RING_LIFT, with WITT_RING_GHOST_INJECTIVE) gives the          *)
(* identities below: WITT_RING_LIFT_DOMAIN states the lifting together with  *)
(* the rules that move h o _ out of the operations of W(R), so that an       *)
(* identity over R is the image of the identity over the domain Z[A]; no     *)
(* universal polynomial identities are stated.                               *)
(*                                                                           *)
(* Then: x |-> h o x for a ring map h (RING_HOMOMORPHISM_WITT_MAP) and the   *)
(* ghost components are ring homomorphisms. The Frobenius witt_frobenius has *)
(* w_k(F x) = w_(k+1)(x) (WITT_FROBENIUS_GHOST), is natural in R, and is the *)
(* coordinatewise p-th power in characteristic p (WITT_FROBENIUS_CHAR). The  *)
(* Verschiebung witt_verschiebung, the shift, has w_(k+1)(V x) = p w_k(x)    *)
(* (WITT_VERSCHIEBUNG_GHOST); F (V x) = p x, V (F x) = p x in characteristic *)
(* p and V (x F y) = (V x) y. The Teichmuller representative                 *)
(* witt_teichmuller is multiplicative with w_k([a]) = a^(p^k)                *)
(* (WITT_TEICHMULLER), natural, with [a] x = (a^(p^n) x_n)                   *)
(* (WITT_TEICHMULLER_MUL_COEFF).                                             *)
(*                                                                           *)
(* The file needs FLT/wittvectors.ml and Library/ring_groups.ml.             *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 65 theorems of this file are kept.  *)

needs "FLT/wittvectors.ml";;
needs "Library/ring_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* The multiplication polynomials.                                           *)
(* ------------------------------------------------------------------------- *)

let witt_mul_poly = new_definition
 `witt_mul_poly p =
    @q. !k. q k IN
            ring_carrier(poly_ring integer_ring {v:bool#num | SND v <= k}) /\
            poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
              (poly_const integer_ring) q (witt_polynomial p k) =
            ring_mul (poly_ring integer_ring (:bool#num))
             (poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
                (poly_const integer_ring) (\i. poly_var integer_ring (T,i))
                (witt_polynomial p k))
             (poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
                (poly_const integer_ring) (\i. poly_var integer_ring (F,i))
                (witt_polynomial p k))`;;

let WITT_MUL_POLY_EXISTS = prove
 (`!p. prime p
       ==> ?q. !k. q k IN
                   ring_carrier(poly_ring integer_ring
                                {v:bool#num | SND v <= k}) /\
                   ring_sum (poly_ring integer_ring (:bool#num)) {i | i <= k}
                    (\i. ring_mul (poly_ring integer_ring (:bool#num))
                           (ring_of_num (poly_ring integer_ring
                                         (:bool#num)) (p EXP i))
                           (ring_pow (poly_ring integer_ring (:bool#num)) (q i)
                                     (p EXP (k - i)))) =
                   ring_mul (poly_ring integer_ring (:bool#num))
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
  WITT_PAIR_POLY_EXISTS_TAC IN_SUBRING_MUL RING_HOMOMORPHISM_MUL
    RING_DIVIDES_SUB_MUL);;

let WITT_MUL_POLY = prove
 (`!p k. prime p
         ==> witt_mul_poly p k IN
             ring_carrier(poly_ring integer_ring {v:bool#num | SND v <= k}) /\
             poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
               (poly_const integer_ring) (witt_mul_poly p)
                 (witt_polynomial p k) =
             ring_mul (poly_ring integer_ring (:bool#num))
              (poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
                 (poly_const integer_ring) (\i. poly_var integer_ring (T,i))
                 (witt_polynomial p k))
              (poly_extend (integer_ring,poly_ring integer_ring (:bool#num))
                 (poly_const integer_ring) (\i. poly_var integer_ring (F,i))
                 (witt_polynomial p k))`,
  WITT_POLY_SELECT_TAC witt_mul_poly WITT_MUL_POLY_EXISTS);;

let WITT_MUL_POLY_SUM = prove
 (`!p. prime p
       ==> (!k. witt_mul_poly p k IN
                ring_carrier(poly_ring integer_ring (:bool#num))) /\
           (!k. ring_sum (poly_ring integer_ring (:bool#num)) {i | i <= k}
                 (\i. ring_mul (poly_ring integer_ring (:bool#num))
                        (ring_of_num (poly_ring integer_ring (:bool#num))
                           (p EXP i))
                        (ring_pow (poly_ring integer_ring (:bool#num))
                           (witt_mul_poly p i) (p EXP (k - i)))) =
                ring_mul (poly_ring integer_ring (:bool#num))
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
  WITT_POLY_SUM_TAC WITT_MUL_POLY);;

let WITT_MUL_POLY_HOMOMORPHIC_IMAGE = prove
 (`!p (R:A ring) (R':B ring) f x y i.
        prime p /\ ring_homomorphism(R,R') f /\
        (!j. x j IN ring_carrier R /\ y j IN ring_carrier R)
        ==> f(poly_extend (integer_ring,R) (ring_of_int R)
               (\v. if FST v then x(SND v) else y(SND v))
               (witt_mul_poly p i)) =
            poly_extend (integer_ring,R') (ring_of_int R')
               (\v. if FST v then f(x(SND v)) else f(y(SND v)))
               (witt_mul_poly p i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_RING_OF_INT_HOMOMORPHIC_IMAGE; WITT_MUL_POLY_SUM;
    COND_RAND; COND_RATOR; COND_ID]);;

let WITT_MUL_POLY_GHOST = prove
 (`!p (R:A ring) x y k.
        prime p /\ (!j. x j IN ring_carrier R /\ y j IN ring_carrier R)
        ==> ring_sum R {i | i <= k}
             (\i. ring_mul R (ring_of_num R (p EXP i))
                    (ring_pow R
                      (poly_extend (integer_ring,R) (ring_of_int R)
                        (\v. if FST v then x(SND v) else y(SND v))
                        (witt_mul_poly p i)) (p EXP (k - i)))) =
            ring_mul R
             (ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (x i) (p EXP (k - i)))))
             (ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (y i) (p EXP (k - i)))))`,
  REPEAT STRIP_TAC THEN WITT_PAIR_EVAL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WITT_MUL_POLY_SUM) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ev:(((bool#num)->num)->int)->A` o
                SPEC `k:num`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_WITT_GHOST th; RING_SUM; POLY_VAR_UNIV]));;

let WITT_MUL_POLY_LOCAL = prove
 (`!p (R:A ring) x y x' y' i.
        prime p /\
        (!j. j <= i ==> x j IN ring_carrier R /\ y j IN ring_carrier R /\
                        x' j = x j /\ y' j = y j)
        ==> poly_extend (integer_ring,R) (ring_of_int R)
              (\v. if FST v then x'(SND v) else y'(SND v))
              (witt_mul_poly p i) =
            poly_extend (integer_ring,R) (ring_of_int R)
              (\v. if FST v then x(SND v) else y(SND v))
              (witt_mul_poly p i)`,
  ASM_SMT_TAC[POLY_EXTEND_EQ; WITT_MUL_POLY]);;

let WITT_MUL_POLY_0 = prove
 (`!p (R:A ring) x y.
        prime p /\ (!j. x j IN ring_carrier R /\ y j IN ring_carrier R)
        ==> poly_extend (integer_ring,R) (ring_of_int R)
              (\v. if FST v then x(SND v) else y(SND v)) (witt_mul_poly p 0) =
            ring_mul R (x 0) (y 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `R:A ring`; `x:num->A`; `y:num->A`; `0`]
    WITT_MUL_POLY_GHOST) THEN
  ASM_SIMP_TAC[LE; SING_GSPEC; RING_SUM_SING; SUB_REFL; EXP; RING_OF_NUM_1;
    RING_POW_1; RING_MUL_LID; POLY_EXTEND]);;


(* ------------------------------------------------------------------------- *)
(* The Frobenius polynomials and their congruence modulo p.                  *)
(* ------------------------------------------------------------------------- *)

let WITT_POLYNOMIAL_POLY_RING = prove
 (`!p n. witt_polynomial p n IN
         ring_carrier(poly_ring integer_ring {i:num | i <= n})`,
  ASM_SMT_TAC[POLY_RING_SUBRING_OF_POLY_RING; witt_polynomial;
    IN_SUBRING_SUM; IN_SUBRING_MUL; POLY_CONST; INTEGER_RING;
    IN_SUBRING_POW; POLY_VAR]);;

let WITT_POLYNOMIAL_GHOST_FORM = prove
 (`!p k. witt_polynomial p k =
         ring_sum (poly_ring integer_ring (:num)) {i | i <= k}
          (\i. ring_mul (poly_ring integer_ring (:num))
                 (ring_of_num (poly_ring integer_ring (:num)) (p EXP i))
                 (ring_pow (poly_ring integer_ring (:num))
                    (poly_var integer_ring i) (p EXP (k - i))))`,
  ASM_SMT_TAC[POLY_EXTEND_WITT_POLYNOMIAL_POLY_RING; POLY_VAR_UNIV;
    POLY_EXTEND_ID; WITT_POLYNOMIAL]);;

let witt_frobenius_poly = new_definition
 `witt_frobenius_poly p =
    @q. !k. q k IN ring_carrier(poly_ring integer_ring {i:num | i <= k + 1}) /\
            poly_extend (integer_ring,poly_ring integer_ring (:num))
              (poly_const integer_ring) q (witt_polynomial p k) =
            witt_polynomial p (k + 1)`;;

let WITT_FROBENIUS_POLY_EXISTS = prove
 (`!p. prime p
       ==> ?q. !k. q k IN
                   ring_carrier(poly_ring integer_ring {i:num | i <= k + 1}) /\
                   ring_sum (poly_ring integer_ring (:num)) {i | i <= k}
                    (\i. ring_mul (poly_ring integer_ring (:num))
                           (ring_of_num (poly_ring integer_ring (:num))
                              (p EXP i))
                           (ring_pow (poly_ring integer_ring (:num)) (q i)
                                     (p EXP (k - i)))) =
                   witt_polynomial p (k + 1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC WITT_POLYNOMIAL_GHOST_EXISTS THEN
  ASM_REWRITE_TAC[WITT_POLYNOMIAL_POLY_RING] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    X_GEN_TAC `k:num`] THEN
  TRANS_TAC RING_DIVIDES_TRANS `ring_of_num (poly_ring integer_ring (:num)) (p
    EXP SUC(k + 1))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[GSYM ADD1; EXP; RING_OF_NUM_MUL; RING_DIVIDES_LMUL;
      RING_DIVIDES_REFL; RING_OF_NUM; RING_MUL];
    MP_TAC(ISPECL [`p:num`; `\i:num. i`; `k + 1`] WITT_GHOST_VAR_FROBENIUS) THEN
    REWRITE_TAC[GSYM WITT_POLYNOMIAL_GHOST_FORM; ADD1]]);;

let WITT_FROBENIUS_POLY = prove
 (`!p k. prime p
         ==> witt_frobenius_poly p k IN
             ring_carrier(poly_ring integer_ring {i:num | i <= k + 1}) /\
             poly_extend (integer_ring,poly_ring integer_ring (:num))
               (poly_const integer_ring) (witt_frobenius_poly p)
               (witt_polynomial p k) =
             witt_polynomial p (k + 1)`,
  WITT_POLY_SELECT_TAC witt_frobenius_poly WITT_FROBENIUS_POLY_EXISTS);;

let WITT_FROBENIUS_POLY_SUM = prove
 (`!p. prime p
       ==> (!k. witt_frobenius_poly p k IN
                ring_carrier(poly_ring integer_ring (:num))) /\
           (!k. ring_sum (poly_ring integer_ring (:num)) {i | i <= k}
                 (\i. ring_mul (poly_ring integer_ring (:num))
                        (ring_of_num (poly_ring integer_ring (:num))
                           (p EXP i))
                        (ring_pow (poly_ring integer_ring (:num))
                           (witt_frobenius_poly p i) (p EXP (k - i)))) =
                witt_polynomial p (k + 1))`,
  WITT_POLY_SUM_TAC WITT_FROBENIUS_POLY);;

let WITT_FROBENIUS_POLY_HOMOMORPHIC_IMAGE = prove
 (`!p (R:A ring) (R':B ring) f x i.
        prime p /\ ring_homomorphism(R,R') f /\
        (!j. x j IN ring_carrier R)
        ==> f(poly_extend (integer_ring,R) (ring_of_int R) x
               (witt_frobenius_poly p i)) =
            poly_extend (integer_ring,R') (ring_of_int R') (\j. f(x j))
               (witt_frobenius_poly p i)`,
  SIMP_TAC[POLY_EXTEND_RING_OF_INT_HOMOMORPHIC_IMAGE;
           WITT_FROBENIUS_POLY_SUM]);;

let WITT_FROBENIUS_POLY_GHOST = prove
 (`!p (R:A ring) x k.
        prime p /\ (!j. x j IN ring_carrier R)
        ==> ring_sum R {i | i <= k}
             (\i. ring_mul R (ring_of_num R (p EXP i))
                    (ring_pow R
                      (poly_extend (integer_ring,R) (ring_of_int R) x
                        (witt_frobenius_poly p i)) (p EXP (k - i)))) =
            ring_sum R {i | i <= k + 1}
             (\i. ring_mul R (ring_of_num R (p EXP i))
                    (ring_pow R (x i) (p EXP ((k + 1) - i))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ev = poly_extend (integer_ring,R) (ring_of_int R) (x:num->A)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring integer_ring (:num),R:A ring) ev`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WITT_FROBENIUS_POLY_SUM) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ev:((num->num)->int)->A` o
                SPEC `k:num`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_WITT_GHOST th])
    THEN
  ASM_SMT_TAC[POLY_EXTEND_WITT_POLYNOMIAL]);;

let WITT_FROBENIUS_POLY_CONGRUENCE = prove
 (`!p k. prime p
         ==> ring_divides (poly_ring integer_ring (:num))
              (ring_of_num (poly_ring integer_ring (:num)) p)
              (ring_sub (poly_ring integer_ring (:num))
                (witt_frobenius_poly p k)
                (ring_pow (poly_ring integer_ring (:num))
                   (poly_var integer_ring k) p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring integer_ring (:num)`; `p:num`; `SUC k`;
    `witt_frobenius_poly p`;
    `\i. ring_pow (poly_ring integer_ring (:num))
           (poly_var integer_ring i:(num->num)->int) p`]
   WITT_GHOST_CONGRUENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `k:num`) THEN REWRITE_TAC[LT]] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; INTEGRAL_DOMAIN_INTEGER_RING;
    RING_CHAR_POLY_RING; INTEGER_RING_CHAR; WITT_FROBENIUS_POLY_SUM; RING_POW;
    POLY_VAR_UNIV] THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`poly_ring integer_ring (:num)`; `p:num`;
    `\i. (poly_var integer_ring i:(num->num)->int)`; `j:num`]
   WITT_GHOST_SUC)) THEN
  REWRITE_TAC[POLY_VAR_UNIV; GSYM WITT_POLYNOMIAL_GHOST_FORM; ADD1] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_SUM; RING_MUL; RING_OF_NUM; POLY_VAR_UNIV; RING_DIVIDES_RMUL;
           RING_DIVIDES_REFL;
           RING_RULE `ring_sub r (ring_add r a b) a = b:A`]);;

let WITT_FROBENIUS_POLY_CHAR = prove
 (`!p (R:A ring) x k.
        prime p /\ ring_char R = p /\ (!j. x j IN ring_carrier R)
        ==> poly_extend (integer_ring,R) (ring_of_int R) x
              (witt_frobenius_poly p k) =
            ring_pow R (x k) p`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ev = poly_extend (integer_ring,R) (ring_of_int R) (x:num->A)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring integer_ring (:num),R:A ring) ev`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:num` o
              MATCH_MP WITT_FROBENIUS_POLY_CONGRUENCE) THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->num)->int` STRIP_ASSUME_TAC o
    last o CONJUNCTS) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ev:((num->num)->int)->A`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
    MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
    WITT_FROBENIUS_POLY_SUM; RING_POW; POLY_VAR_UNIV; RING_OF_NUM]) THEN
  ASM_SMT_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL; RING_MUL_LZERO; POLY_EXTEND_VAR;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    RING_SUB_EQ_0; RING_POW; POLY_EXTEND]);;


(* ------------------------------------------------------------------------- *)
(* The ring W(R).                                                            *)
(* ------------------------------------------------------------------------- *)

let WITT_GHOST_TEICHMULLER = prove
 (`!(R:A ring) p a k.
        ~(p = 0) /\ a IN ring_carrier R
        ==> ring_sum R {i | i <= k}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (if i = 0 then a else ring_0 R)
                                 (p EXP (k - i)))) =
            ring_pow R a (p EXP k)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (R:A ring) {i | i <= k}
     (\i. if i = 0 then ring_pow R a (p EXP k) else ring_0 R)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; EXP; RING_OF_NUM_1;
     RING_MUL_LID; RING_POW; RING_POW_ZERO; EXP_EQ_0; RING_MUL_RZERO;
     RING_OF_NUM];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; LE_0; RING_POW]]);;

let witt_ring = new_definition
 `witt_ring p (R:A ring) =
    ring({x:num->A | !i. x i IN ring_carrier R},
         (\i. ring_0 R),
         (\i. if i = 0 then ring_1 R else ring_0 R),
         (\x i. ring_neg R (x i)),
         (\x y i. poly_extend (integer_ring,R) (ring_of_int R)
                    (\v. if FST v then x(SND v) else y(SND v))
                    (witt_add_poly p i)),
         (\x y i. poly_extend (integer_ring,R) (ring_of_int R)
                    (\v. if FST v then x(SND v) else y(SND v))
                    (witt_mul_poly p i)))`;;

let WITT_RING_PULLBACK = prove
 (`!(U:C ring) (s:D->bool) z w n a m (gh:num->D->C).
      z IN s /\ w IN s /\ (!x. x IN s ==> n x IN s) /\
      (!x y. x IN s /\ y IN s ==> a x y IN s) /\
      (!x y. x IN s /\ y IN s ==> m x y IN s) /\
      (!k x. x IN s ==> gh k x IN ring_carrier U) /\
      (!k. gh k z = ring_0 U) /\ (!k. gh k w = ring_1 U) /\
      (!k x. x IN s ==> gh k (n x) = ring_neg U (gh k x)) /\
      (!k x y. x IN s /\ y IN s
               ==> gh k (a x y) = ring_add U (gh k x) (gh k y)) /\
      (!k x y. x IN s /\ y IN s
               ==> gh k (m x y) = ring_mul U (gh k x) (gh k y)) /\
      (!x y. x IN s /\ y IN s /\ (!k. gh k x = gh k y) ==> x = y)
      ==> ring_operations(ring(s,z,w,n,a,m)) = (s,z,w,n,a,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2 ring_tybij)] THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[RING_ADD_LZERO; RING_ADD_LNEG;
    RING_MUL_LID; RING_ADD_AC; RING_MUL_AC; RING_ADD_LDISTRIB]);;

let WITT_RING_PUSHFORWARD = prove
 (`!(r:C ring) (s:D->bool) z w n a m (e:C->D).
      IMAGE e (ring_carrier r) = s /\ e(ring_0 r) = z /\
      e(ring_1 r) = w /\
      (!x. x IN ring_carrier r ==> e(ring_neg r x) = n(e x)) /\
      (!x y. x IN ring_carrier r /\ y IN ring_carrier r
             ==> e(ring_add r x y) = a (e x) (e y)) /\
      (!x y. x IN ring_carrier r /\ y IN ring_carrier r
             ==> e(ring_mul r x y) = m (e x) (e y))
      ==> ring_operations(ring(s,z,w,n,a,m)) = (s,z,w,n,a,m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o GSYM)) THEN
  REWRITE_TAC[GSYM(CONJUNCT2 ring_tybij)] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE; RING_0; RING_1; RING_NEG; RING_ADD;
               RING_MUL] THEN
  ASM_SMT_TAC[RING_ADD_LZERO; RING_ADD_LNEG; RING_MUL_LID; RING_ADD_AC;
    RING_MUL_AC; RING_ADD_LDISTRIB]);;

let WITT_RING_DOMAIN = prove
 (`!p (U:A ring).
      prime p /\ ~(p = 2) /\ integral_domain U /\ ring_char U = 0
      ==> ring_operations(witt_ring p U) =
          ({x | !i. x i IN ring_carrier U},
           (\i. ring_0 U),
           (\i. if i = 0 then ring_1 U else ring_0 U),
           (\x i. ring_neg U (x i)),
           (\x y i. poly_extend (integer_ring,U) (ring_of_int U)
                      (\v. if FST v then x(SND v) else y(SND v))
                      (witt_add_poly p i)),
           (\x y i. poly_extend (integer_ring,U) (ring_of_int U)
                      (\v. if FST v then x(SND v) else y(SND v))
                      (witt_mul_poly p i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[witt_ring] THEN
  MATCH_MP_TAC(INST_TYPE [`:A`,`:C`] WITT_RING_PULLBACK) THEN
  EXISTS_TAC `U:A ring` THEN
  EXISTS_TAC
   `\k (x:num->A). ring_sum U {i | i <= k}
                    (\i. ring_mul U (ring_of_num U (p EXP i))
                           (ring_pow U (x i) (p EXP (k - i))))` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `~(p = 0) /\ ODD p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_ODD]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_0; RING_NEG; POLY_EXTEND; RING_SUM;
               COND_RAND; WITT_GHOST_ZERO; WITT_GHOST_NEG;
               WITT_ADD_POLY_GHOST; WITT_MUL_POLY_GHOST] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    GEN_TAC THEN
    MP_TAC(ISPECL [`U:A ring`; `p:num`; `ring_1 U:A`; `k:num`]
      WITT_GHOST_TEICHMULLER) THEN
    ASM_SIMP_TAC[RING_1; RING_POW_ONE; COND_RAND];
    ASM_SMT_TAC[FUN_EQ_THM; WITT_GHOST_INJECTIVE]]);;

let WITT_RING_OPSPLIT = prove
 (`!(r:C ring) s z w n a m.
      ring_operations r = (s,z,w,n,a,m)
      ==> ring_carrier r = s /\ ring_0 r = z /\ ring_1 r = w /\
          ring_neg r = n /\ ring_add r = a /\ ring_mul r = m`,
  SIMP_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul]);;

(* Every ring is an image of an integer polynomial ring: the evaluation at   *)
(* the elements themselves.                                                  *)
let INTEGER_POLY_RING_EVALUATION_EXISTS = prove
 (`!(R:A ring).
        ?h. ring_homomorphism(poly_ring integer_ring (:A),R) h /\
            (!a. a IN ring_carrier R ==> h(poly_var integer_ring a) = a)`,
  GEN_TAC THEN
  EXISTS_TAC
   `poly_extend (integer_ring,R) (ring_of_int R)
      (\a:A. if a IN ring_carrier R then a else ring_0 R)` THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_VAR;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_0]);;

let WITT_RING =
  prove
   (`!p (R:A ring).
        prime p /\ ~(p = 2)
        ==> ring_carrier(witt_ring p R) = {x | !i. x i IN ring_carrier R} /\
            ring_0(witt_ring p R) = (\i. ring_0 R) /\
            ring_1(witt_ring p R) =
              (\i. if i = 0 then ring_1 R else ring_0 R) /\
            ring_neg(witt_ring p R) = (\x i. ring_neg R (x i)) /\
            ring_add(witt_ring p R) =
              (\x y i. poly_extend (integer_ring,R) (ring_of_int R)
                         (\v. if FST v then x(SND v) else y(SND v))
                         (witt_add_poly p i)) /\
            ring_mul(witt_ring p R) =
              (\x y i. poly_extend (integer_ring,R) (ring_of_int R)
                         (\v. if FST v then x(SND v) else y(SND v))
                         (witt_mul_poly p i))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC WITT_RING_OPSPLIT THEN
    REWRITE_TAC[witt_ring] THEN
    X_CHOOSE_THEN `ev:((A->num)->int)->A` STRIP_ASSUME_TAC
     (SPEC_ALL INTEGER_POLY_RING_EVALUATION_EXISTS) THEN
    ABBREV_TAC `U = poly_ring integer_ring (:A)` THEN
    MP_TAC(ISPECL [`p:num`; `U:((A->num)->int) ring`] WITT_RING_DOMAIN) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_DOMAIN_POLY_RING; INTEGRAL_DOMAIN_INTEGER_RING;
       RING_CHAR_POLY_RING; INTEGER_RING_CHAR];
      DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP WITT_RING_OPSPLIT)] THEN
    MATCH_MP_TAC(INST_TYPE [`:num->(A->num)->int`,`:C`] WITT_RING_PUSHFORWARD)
      THEN
    EXISTS_TAC `witt_ring p (U:((A->num)->int) ring)` THEN
    EXISTS_TAC
     `\(x:num->(A->num)->int) i. (ev:((A->num)->int)->A) (x i)` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:num->A` THEN EQ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        DISCH_TAC THEN
        EXISTS_TAC `\i. poly_var integer_ring ((x:num->A) i)` THEN
        EXPAND_TAC "U" THEN ASM_SIMP_TAC[POLY_VAR_UNIV; FUN_EQ_THM]];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[COND_RAND];
      ASM_SMT_TAC[RING_HOMOMORPHISM_NEG];
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      MATCH_MP_TAC WITT_ADD_POLY_HOMOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      MATCH_MP_TAC WITT_MUL_POLY_HOMOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Maps, ghost components and the lifting to W(Z[A]).                        *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_WITT_MAP = prove
 (`!p (R:A ring) (R':B ring) h.
        prime p /\ ~(p = 2) /\ ring_homomorphism(R,R') h
        ==> ring_homomorphism(witt_ring p R,witt_ring p R') (\x. h o x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  ASM_SIMP_TAC[ring_homomorphism; WITT_RING] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM; FUN_EQ_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_REWRITE_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[RING_HOMOMORPHISM_NEG];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WITT_ADD_POLY_HOMOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[WITT_MUL_POLY_HOMOMORPHIC_IMAGE]]);;

let RING_HOMOMORPHISM_WITT_GHOST_COMPONENT = prove
 (`!p (R:A ring) k.
        prime p /\ ~(p = 2)
        ==> ring_homomorphism(witt_ring p R,R)
             (\x. ring_sum R {i | i <= k}
                   (\i. ring_mul R (ring_of_num R (p EXP i))
                          (ring_pow R (x i) (p EXP (k - i)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ODD p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_ODD]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_homomorphism; WITT_RING; SUBSET; FORALL_IN_IMAGE;
    IN_ELIM_THM; RING_SUM; WITT_GHOST_ZERO; WITT_GHOST_NEG; WITT_ADD_POLY_GHOST;
    WITT_MUL_POLY_GHOST] THEN
  ASM_SMT_TAC[WITT_GHOST_TEICHMULLER; RING_1; RING_POW_ONE]);;

let WITT_GHOST_COMPONENT_CLAUSES = prove
 (`!p (R:A ring).
        prime p /\ ~(p = 2)
        ==> (!k x. x IN ring_carrier(witt_ring p R)
                   ==> ring_sum R {i | i <= k}
                        (\i. ring_mul R (ring_of_num R (p EXP i))
                               (ring_pow R (x i) (p EXP (k - i)))) IN
                       ring_carrier R) /\
            (!k. ring_sum R {i | i <= k}
                  (\i. ring_mul R (ring_of_num R (p EXP i))
                         (ring_pow R (ring_0(witt_ring p R) i)
                                     (p EXP (k - i)))) = ring_0 R) /\
            (!k. ring_sum R {i | i <= k}
                  (\i. ring_mul R (ring_of_num R (p EXP i))
                         (ring_pow R (ring_1(witt_ring p R) i)
                                     (p EXP (k - i)))) = ring_1 R) /\
            (!k n. ring_sum R {i | i <= k}
                    (\i. ring_mul R (ring_of_num R (p EXP i))
                           (ring_pow R (ring_of_num(witt_ring p R) n i)
                                       (p EXP (k - i)))) =
                   ring_of_num R n) /\
            (!k x. x IN ring_carrier(witt_ring p R)
                   ==> ring_sum R {i | i <= k}
                        (\i. ring_mul R (ring_of_num R (p EXP i))
                               (ring_pow R (ring_neg(witt_ring p R) x i)
                                           (p EXP (k - i)))) =
                       ring_neg R
                        (ring_sum R {i | i <= k}
                          (\i. ring_mul R (ring_of_num R (p EXP i))
                                 (ring_pow R (x i) (p EXP (k - i)))))) /\
            (!k x y.
               x IN ring_carrier(witt_ring p R) /\
               y IN ring_carrier(witt_ring p R)
               ==> ring_sum R {i | i <= k}
                    (\i. ring_mul R (ring_of_num R (p EXP i))
                           (ring_pow R (ring_add(witt_ring p R) x y i)
                                       (p EXP (k - i)))) =
                   ring_add R
                    (ring_sum R {i | i <= k}
                      (\i. ring_mul R (ring_of_num R (p EXP i))
                             (ring_pow R (x i) (p EXP (k - i)))))
                    (ring_sum R {i | i <= k}
                      (\i. ring_mul R (ring_of_num R (p EXP i))
                             (ring_pow R (y i) (p EXP (k - i)))))) /\
            (!k x y.
               x IN ring_carrier(witt_ring p R) /\
               y IN ring_carrier(witt_ring p R)
               ==> ring_sum R {i | i <= k}
                    (\i. ring_mul R (ring_of_num R (p EXP i))
                           (ring_pow R (ring_mul(witt_ring p R) x y i)
                                       (p EXP (k - i)))) =
                   ring_mul R
                    (ring_sum R {i | i <= k}
                      (\i. ring_mul R (ring_of_num R (p EXP i))
                             (ring_pow R (x i) (p EXP (k - i)))))
                    (ring_sum R {i | i <= k}
                      (\i. ring_mul R (ring_of_num R (p EXP i))
                             (ring_pow R (y i) (p EXP (k - i))))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(GEN `k:num` (SPEC_ALL RING_HOMOMORPHISM_WITT_GHOST_COMPONENT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th) THEN
                       MP_TAC th) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let WITT_RING_LIFT = prove
 (`!p (R:A ring).
        prime p /\ ~(p = 2)
        ==> ?h. ring_homomorphism(poly_ring integer_ring (:A),R) h /\
                (!a. a IN ring_carrier R
                     ==> h(poly_var integer_ring a) = a) /\
                ring_homomorphism
                 (witt_ring p (poly_ring integer_ring (:A)),witt_ring p R)
                 (\y. h o y) /\
                IMAGE (\y. h o y)
                  (ring_carrier(witt_ring p (poly_ring integer_ring (:A)))) =
                ring_carrier(witt_ring p R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL INTEGER_POLY_RING_EVALUATION_EXISTS) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:((A->num)->int)->A` THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_WITT_MAP; WITT_RING; EXTENSION; IN_IMAGE;
    IN_ELIM_THM] THEN
  X_GEN_TAC `x:num->A` THEN EQ_TAC THENL
   [ASM_SMT_TAC[o_THM; RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_TAC THEN
    EXISTS_TAC `\i. poly_var integer_ring ((x:num->A) i)` THEN
    ASM_SIMP_TAC[POLY_VAR_UNIV; FUN_EQ_THM; o_THM]]);;

let WITT_RING_GHOST_INJECTIVE = prove
 (`!p (R:A ring) x y.
        prime p /\ ~(p = 2) /\ integral_domain R /\ ring_char R = 0 /\
        x IN ring_carrier(witt_ring p R) /\
        y IN ring_carrier(witt_ring p R) /\
        (!k. ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (x i) (p EXP (k - i)))) =
             ring_sum R {i | i <= k}
               (\i. ring_mul R (ring_of_num R (p EXP i))
                      (ring_pow R (y i) (p EXP (k - i)))))
        ==> x = y`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `prime p /\ ~(p = 2)` THEN
  ASM_SIMP_TAC[WITT_RING; IN_ELIM_THM] THEN ASM_SMT_TAC[FUN_EQ_THM;
    WITT_GHOST_INJECTIVE; PRIME_IMP_NZ]);;


(* ------------------------------------------------------------------------- *)
(* The Frobenius endomorphism.                                               *)
(* ------------------------------------------------------------------------- *)

let witt_frobenius = new_definition
 `witt_frobenius p (R:A ring) (x:num->A) =
    \n. poly_extend (integer_ring,R) (ring_of_int R) x
          (witt_frobenius_poly p n)`;;

let WITT_FROBENIUS_IN_CARRIER = prove
 (`!p (R:A ring) x.
        prime p /\ ~(p = 2)
        ==> witt_frobenius p R x IN ring_carrier(witt_ring p R)`,
  SIMP_TAC[WITT_RING; IN_ELIM_THM; witt_frobenius; POLY_EXTEND]);;

let WITT_FROBENIUS_GHOST = prove
 (`!p (R:A ring) x k.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(witt_ring p R)
        ==> ring_sum R {i | i <= k}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (witt_frobenius p R x i) (p EXP (k - i)))) =
            ring_sum R {i | i <= k + 1}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (x i) (p EXP ((k + 1) - i))))`,
  SIMP_TAC[IMP_CONJ; WITT_RING; IN_ELIM_THM; witt_frobenius;
    WITT_FROBENIUS_POLY_GHOST]);;

let WITT_FROBENIUS_MAP = prove
 (`!p (R:A ring) (R':B ring) h x.
        prime p /\ ~(p = 2) /\ ring_homomorphism(R,R') h /\
        x IN ring_carrier(witt_ring p R)
        ==> h o witt_frobenius p R x = witt_frobenius p R' (h o x)`,
  SIMP_TAC[IMP_CONJ; WITT_RING; IN_ELIM_THM; witt_frobenius; FUN_EQ_THM;
    o_THM] THEN
  ASM_SMT_TAC[WITT_FROBENIUS_POLY_HOMOMORPHIC_IMAGE; o_DEF]);;

let WITT_FROBENIUS_CHAR = prove
 (`!p (R:A ring) x.
        prime p /\ ~(p = 2) /\ ring_char R = p /\
        x IN ring_carrier(witt_ring p R)
        ==> witt_frobenius p R x = (\i. ring_pow R (x i) p)`,
  ASM_SIMP_TAC[IMP_CONJ; WITT_RING; IN_ELIM_THM; witt_frobenius;
    WITT_FROBENIUS_POLY_CHAR]);;

(* ------------------------------------------------------------------------- *)
(* The Verschiebung; F V = p, V F = p in characteristic p, V(x F y) = (V x)  *)
(* y.                                                                        *)
(* ------------------------------------------------------------------------- *)

let witt_verschiebung = new_definition
 `witt_verschiebung (R:A ring) (x:num->A) =
    \n. if n = 0 then ring_0 R else x(n - 1)`;;

let WITT_VERSCHIEBUNG_IN_CARRIER = prove
 (`!p (R:A ring) x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(witt_ring p R)
        ==> witt_verschiebung R x IN ring_carrier(witt_ring p R)`,
  SIMP_TAC[IMP_CONJ; WITT_RING; IN_ELIM_THM; witt_verschiebung] THEN
  ASM_SMT_TAC[RING_0]);;

let WITT_VERSCHIEBUNG_GHOST = prove
 (`!p (R:A ring) x k.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(witt_ring p R)
        ==> ring_sum R {i | i <= k}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (witt_verschiebung R x i) (p EXP (k - i)))) =
            if k = 0 then ring_0 R
            else ring_mul R (ring_of_num R p)
                  (ring_sum R {i | i <= k - 1}
                    (\i. ring_mul R (ring_of_num R (p EXP i))
                           (ring_pow R (x i) (p EXP (k - 1 - i)))))`,
  ASM_SIMP_TAC[IMP_CONJ; WITT_RING; IN_ELIM_THM; witt_verschiebung;
    WITT_GHOST_SHIFT; PRIME_IMP_NZ]);;

let WITT_VERSCHIEBUNG_MAP = prove
 (`!(R:A ring) (R':B ring) h x.
        ring_homomorphism(R,R') h
        ==> h o witt_verschiebung R x = witt_verschiebung R' (h o x)`,
  ASM_SMT_TAC[witt_verschiebung; FUN_EQ_THM; o_THM; RING_HOMOMORPHISM_0]);;

let WITT_VERSCHIEBUNG_ITER = prove
 (`!(R:A ring) n x.
        ITER n (witt_verschiebung R) x =
        (\i. if i < n then ring_0 R else x(i - n))`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER; LT; SUB_0; ETA_AX] THEN
  ASM_SMT_TAC[witt_verschiebung]);;

let WITT_FROBENIUS_VERSCHIEBUNG_DOMAIN = prove
 (`!p (U:A ring) x.
      prime p /\ ~(p = 2) /\ integral_domain U /\ ring_char U = 0 /\
      x IN ring_carrier(witt_ring p U)
      ==> witt_frobenius p U (witt_verschiebung U x) =
          ring_mul (witt_ring p U) (ring_of_num (witt_ring p U) p) x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`p:num`; `U:A ring`] WITT_RING_GHOST_INJECTIVE) THEN
  ASM_SIMP_TAC[WITT_FROBENIUS_IN_CARRIER; RING_MUL; RING_OF_NUM;
    WITT_FROBENIUS_GHOST; WITT_VERSCHIEBUNG_GHOST; WITT_GHOST_COMPONENT_CLAUSES;
    WITT_VERSCHIEBUNG_IN_CARRIER; ADD_EQ_0; ARITH_EQ; ADD_SUB]);;

(* The lifting to a domain of characteristic 0, with the rules that move the *)
(* map h o _ out of the operations of W(R).                                  *)
let WITT_RING_LIFT_DOMAIN = prove
 (`!p (R:A ring).
        prime p /\ ~(p = 2)
        ==> ?U (h:((A->num)->int)->A).
                integral_domain U /\ ring_char U = 0 /\
                ring_homomorphism(U,R) h /\
                (!a. a IN ring_carrier R
                     ==> ?b. b IN ring_carrier U /\ h b = a) /\
                (!x. x IN ring_carrier(witt_ring p R)
                     ==> ?y. y IN ring_carrier(witt_ring p U) /\ h o y = x) /\
                (!n. ring_of_num (witt_ring p R) n =
                     h o ring_of_num (witt_ring p U) n) /\
                (!y z. y IN ring_carrier(witt_ring p U) /\
                       z IN ring_carrier(witt_ring p U)
                       ==> ring_mul (witt_ring p R) (h o y) (h o z) =
                           h o ring_mul (witt_ring p U) y z) /\
                (!y. y IN ring_carrier(witt_ring p U)
                     ==> witt_frobenius p R (h o y) =
                         h o witt_frobenius p U y) /\
                (!y. witt_verschiebung R (h o y) =
                     h o witt_verschiebung U y)`,
  ASM_SMT_TAC[WITT_RING_LIFT; INTEGRAL_DOMAIN_POLY_RING;
    INTEGRAL_DOMAIN_INTEGER_RING; RING_CHAR_POLY_RING; INTEGER_RING_CHAR;
    IN_IMAGE; RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_MUL;
    POLY_VAR_UNIV; WITT_FROBENIUS_MAP; WITT_VERSCHIEBUNG_MAP]);;

(* The lifting to the domain U of WITT_RING_LIFT_DOMAIN: each element given  *)
(* by its membership t is replaced in the goal by the image of a new v.      *)
let WITT_RING_LIFT_TAC vts =
  MP_TAC(SPEC_ALL WITT_RING_LIFT_DOMAIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:((A->num)->int)ring`
   (X_CHOOSE_THEN `h:((A->num)->int)->A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY (fun (v,t) -> FIRST_ASSUM(X_CHOOSE_THEN v
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) o C MATCH_MP (ASSUME t)))
   vts;;

let WITT_FROBENIUS_VERSCHIEBUNG =
  prove
   (`!p (R:A ring) x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(witt_ring p R)
        ==> witt_frobenius p R (witt_verschiebung R x) =
            ring_mul (witt_ring p R) (ring_of_num (witt_ring p R) p) x`,
    REPEAT STRIP_TAC THEN
    WITT_RING_LIFT_TAC
     [`y:num->(A->num)->int`,`x IN ring_carrier(witt_ring p (R:A ring))`] THEN
    ASM_SIMP_TAC[WITT_VERSCHIEBUNG_IN_CARRIER; RING_OF_NUM;
                 WITT_FROBENIUS_VERSCHIEBUNG_DOMAIN]);;

let WITT_VERSCHIEBUNG_FROBENIUS_CHAR = prove
 (`!p (R:A ring) x.
        prime p /\ ~(p = 2) /\ ring_char R = p /\
        x IN ring_carrier(witt_ring p R)
        ==> witt_verschiebung R (witt_frobenius p R x) =
            ring_mul (witt_ring p R) (ring_of_num (witt_ring p R) p) x`,
  ASM_SMT_TAC[WITT_FROBENIUS_VERSCHIEBUNG; WITT_FROBENIUS_CHAR;
    WITT_VERSCHIEBUNG_IN_CARRIER; witt_verschiebung; FUN_EQ_THM; RING_POW_ZERO;
    PRIME_IMP_NZ]);;

let WITT_VERSCHIEBUNG_MUL_FROBENIUS_DOMAIN = prove
 (`!p (U:A ring) x y.
      prime p /\ ~(p = 2) /\ integral_domain U /\ ring_char U = 0 /\
      x IN ring_carrier(witt_ring p U) /\ y IN ring_carrier(witt_ring p U)
      ==> witt_verschiebung U
            (ring_mul (witt_ring p U) x (witt_frobenius p U y)) =
          ring_mul (witt_ring p U) (witt_verschiebung U x) y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`p:num`; `U:A ring`] WITT_RING_GHOST_INJECTIVE) THEN
  ASM_SIMP_TAC[WITT_FROBENIUS_IN_CARRIER; WITT_VERSCHIEBUNG_IN_CARRIER;
               RING_MUL] THEN
  X_GEN_TAC `k:num` THEN
  ASM_SIMP_TAC[WITT_VERSCHIEBUNG_GHOST; WITT_GHOST_COMPONENT_CLAUSES;
               WITT_FROBENIUS_IN_CARRIER; WITT_VERSCHIEBUNG_IN_CARRIER;
               RING_MUL; WITT_FROBENIUS_GHOST] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; WITT_GHOST_COMPONENT_CLAUSES;
               ARITH_RULE `~((k:num) = 0) ==> k - 1 + 1 = k`] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM;
               WITT_GHOST_COMPONENT_CLAUSES]);;

let WITT_VERSCHIEBUNG_MUL_FROBENIUS =
  prove
   (`!p (R:A ring) x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(witt_ring p R) /\ y IN ring_carrier(witt_ring p R)
        ==> witt_verschiebung R
              (ring_mul (witt_ring p R) x (witt_frobenius p R y)) =
            ring_mul (witt_ring p R) (witt_verschiebung R x) y`,
    REPEAT STRIP_TAC THEN
    WITT_RING_LIFT_TAC
     [`y1:num->(A->num)->int`,`x IN ring_carrier(witt_ring p (R:A ring))`;
      `y2:num->(A->num)->int`,`y IN ring_carrier(witt_ring p (R:A ring))`] THEN
    ASM_SIMP_TAC[WITT_FROBENIUS_IN_CARRIER; WITT_VERSCHIEBUNG_IN_CARRIER;
                 WITT_VERSCHIEBUNG_MUL_FROBENIUS_DOMAIN]);;


(* ------------------------------------------------------------------------- *)
(* Teichmuller representatives.                                              *)
(* ------------------------------------------------------------------------- *)

let witt_teichmuller = new_definition
 `witt_teichmuller (R:A ring) (a:A) = \n. if n = 0 then a else ring_0 R`;;

let WITT_TEICHMULLER_MAP = prove
 (`!(R:A ring) (R':B ring) h a.
        ring_homomorphism(R,R') h
        ==> h o witt_teichmuller R a = witt_teichmuller R' (h a)`,
  ASM_SMT_TAC[witt_teichmuller; FUN_EQ_THM; o_THM; RING_HOMOMORPHISM_0]);;

let WITT_TEICHMULLER_IN_CARRIER = prove
 (`!p (R:A ring) a.
        prime p /\ ~(p = 2) /\ a IN ring_carrier R
        ==> witt_teichmuller R a IN ring_carrier(witt_ring p R)`,
  SIMP_TAC[WITT_RING; IN_ELIM_THM; witt_teichmuller] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]);;

let WITT_TEICHMULLER_GHOST = prove
 (`!p (R:A ring) a k.
        prime p /\ a IN ring_carrier R
        ==> ring_sum R {i | i <= k}
              (\i. ring_mul R (ring_of_num R (p EXP i))
                     (ring_pow R (witt_teichmuller R a i) (p EXP (k - i)))) =
            ring_pow R a (p EXP k)`,
  ASM_SIMP_TAC[witt_teichmuller; WITT_GHOST_TEICHMULLER; PRIME_IMP_NZ]);;

let WITT_TEICHMULLER_DOMAIN = prove
 (`!p (U:A ring) a b.
      prime p /\ ~(p = 2) /\ integral_domain U /\ ring_char U = 0 /\
      a IN ring_carrier U /\ b IN ring_carrier U
      ==> witt_teichmuller U (ring_mul U a b) =
          ring_mul (witt_ring p U) (witt_teichmuller U a)
            (witt_teichmuller U b)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`p:num`; `U:A ring`] WITT_RING_GHOST_INJECTIVE) THEN
  ASM_SIMP_TAC[WITT_TEICHMULLER_IN_CARRIER; RING_MUL;
    WITT_GHOST_COMPONENT_CLAUSES; WITT_TEICHMULLER_GHOST; RING_MUL_POW]);;

let WITT_TEICHMULLER =
  prove
   (`!p (R:A ring).
        prime p /\ ~(p = 2)
        ==> (!a. a IN ring_carrier R
                 ==> witt_teichmuller R a IN ring_carrier(witt_ring p R)) /\
            witt_teichmuller R (ring_1 R) = ring_1(witt_ring p R) /\
            witt_teichmuller R (ring_0 R) = ring_0(witt_ring p R) /\
            (!a b. a IN ring_carrier R /\ b IN ring_carrier R
                   ==> witt_teichmuller R (ring_mul R a b) =
                       ring_mul (witt_ring p R) (witt_teichmuller R a)
                         (witt_teichmuller R b)) /\
            (!a k. a IN ring_carrier R
                   ==> ring_sum R {i | i <= k}
                         (\i. ring_mul R (ring_of_num R (p EXP i))
                                (ring_pow R (witt_teichmuller R a i)
                                            (p EXP (k - i)))) =
                       ring_pow R a (p EXP k))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[WITT_TEICHMULLER_IN_CARRIER; WITT_TEICHMULLER_GHOST] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[WITT_RING; witt_teichmuller];
      ASM_SIMP_TAC[WITT_RING; witt_teichmuller; COND_ID];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    WITT_RING_LIFT_TAC
     [`c:(A->num)->int`,`(a:A) IN ring_carrier R`;
      `d:(A->num)->int`,`(b:A) IN ring_carrier R`] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
      GSYM(MATCH_MP WITT_TEICHMULLER_MAP th); WITT_TEICHMULLER_IN_CARRIER;
      WITT_TEICHMULLER_DOMAIN]));;

let WITT_TEICHMULLER_MUL_COEFF_GHOST = prove
 (`!p (R:A ring) a x k.
      a IN ring_carrier R /\ (!i. x i IN ring_carrier R)
      ==> ring_sum R {i | i <= k}
            (\i. ring_mul R (ring_of_num R (p EXP i))
                   (ring_pow R (ring_mul R (ring_pow R a (p EXP i)) (x i))
                               (p EXP (k - i)))) =
          ring_mul R (ring_pow R a (p EXP k))
           (ring_sum R {i | i <= k}
             (\i. ring_mul R (ring_of_num R (p EXP i))
                    (ring_pow R (x i) (p EXP (k - i)))))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM; FINITE_NUMSEG_LE] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_POW; RING_POW; RING_POW_POW;
    EXP_ADD; RING_MUL_AC; RING_OF_NUM]);;

let WITT_TEICHMULLER_MUL_COEFF_DOMAIN = prove
 (`!p (U:A ring) a x.
      prime p /\ ~(p = 2) /\ integral_domain U /\ ring_char U = 0 /\
      a IN ring_carrier U /\ x IN ring_carrier(witt_ring p U)
      ==> ring_mul (witt_ring p U) (witt_teichmuller U a) x =
          (\n. ring_mul U (ring_pow U a (p EXP n)) (x n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. (x:num->A) i IN ring_carrier U` ASSUME_TAC THENL
   [UNDISCH_TAC `x IN ring_carrier(witt_ring p (U:A ring))` THEN
    ASM_SIMP_TAC[WITT_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`p:num`; `U:A ring`] WITT_RING_GHOST_INJECTIVE) THEN
  ASM_SIMP_TAC[RING_MUL; WITT_TEICHMULLER_IN_CARRIER; WITT_RING; IN_ELIM_THM;
    RING_POW; WITT_TEICHMULLER_MUL_COEFF_GHOST; WITT_GHOST_COMPONENT_CLAUSES;
    WITT_TEICHMULLER_GHOST]);;

let WITT_TEICHMULLER_MUL_COEFF =
  prove
   (`!p (R:A ring) a x.
        prime p /\ ~(p = 2) /\ a IN ring_carrier R /\
        x IN ring_carrier(witt_ring p R)
        ==> ring_mul (witt_ring p R) (witt_teichmuller R a) x =
            (\n. ring_mul R (ring_pow R a (p EXP n)) (x n))`,
    REPEAT STRIP_TAC THEN
    WITT_RING_LIFT_TAC
     [`c:(A->num)->int`,`(a:A) IN ring_carrier R`;
      `y:num->(A->num)->int`,`x IN ring_carrier(witt_ring p (R:A ring))`] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [GSYM(MATCH_MP WITT_TEICHMULLER_MAP th); WITT_TEICHMULLER_IN_CARRIER;
      WITT_TEICHMULLER_MUL_COEFF_DOMAIN]) THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `n:num` THEN
    UNDISCH_TAC `y IN ring_carrier(witt_ring p (U:((A->num)->int) ring))` THEN
    ASM_SIMP_TAC[WITT_RING; IN_ELIM_THM] THEN ASM_SMT_TAC[RING_POW;
      RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW]);;
