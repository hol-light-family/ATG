(* ========================================================================= *)
(* The file needs Multivariate/realanalysis.ml: the size-bound section       *)
(* (K1-K5) uses the complex and transcendental stack (COMPLEX_ROOTS_UNITY    *)
(* and the like, cexp, cproduct, vsum) and REAL_CONVEX_ON_EXP.               *)
(* prioritize_num() and type_invention_error := true stand inside a wrapper: *)
(* the interface and the flag are saved before them and restored at the end  *)
(* of the file. A prioritize_real() goes before prioritize_num(), so that    *)
(* real comes right after num whatever the session's order was (without it,  *)
(* an int priority left by an earlier file makes & mean int_of_num in the    *)
(* real and complex terms of K1-K5, and the file fails).                     *)
(* ========================================================================= *)
(* Pruned for this repository: 228 of 245 theorems of this file are kept.    *)

(* ========================================================================= *)
(* Zsigmondy's theorem (1000+ Q8074796).                                      *)
(*                                                                            *)
(* For coprime a > b >= 1 and n >= 1, a^n - b^n has a PRIMITIVE prime divisor *)
(* -- a prime p dividing a^n - b^n but not a^k - b^k for any 1 <= k < n --    *)
(* EXCEPT in the three classical cases:                                       *)
(*   (i)   n = 1 and a - b = 1;                                               *)
(*   (ii)  n = 2 and a + b is a power of 2;                                   *)
(*   (iii) n = 6, a = 2, b = 1.                                              *)
(*                                                                            *)
(* Elementary statement.                                                     *)
(* Route: multiplicative order (ORDER_DIVIDES_EXPDIFF) + lifting-the-exponent *)
(* via the p-adic valuation `index` -- all from Library/pocklington.ml.      *)
(* No cyclotomic polynomials needed.                                         *)
(* ========================================================================= *)

needs "Library/pocklington.ml";;
needs "Library/products.ml";;
needs "Multivariate/realanalysis.ml";;

let zsigmondy_saved_interface = !the_interface;;
let zsigmondy_saved_tie = !type_invention_error;;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A prime p is a primitive prime divisor of a^n - b^n.                       *)
(* We work throughout with a > b >= 1, coprime(a,b).  Because gcd(a,b)=1 any  *)
(* prime dividing some a^k - b^k is coprime to both a and b, so it has a      *)
(* multiplicative order mod p for the unit  a * b^{-1}.                        *)
(* ------------------------------------------------------------------------- *)

let primitive_divisor = new_definition
 `primitive_divisor p a b n <=>
    prime p /\ p divides (a EXP n - b EXP n) /\
    (!k. 1 <= k /\ k < n ==> ~(p divides (a EXP k - b EXP k)))`;;

(* ========================================================================= *)
(* CRUX BRIDGE.  For a prime p not dividing a*b, and c an inverse of b mod p, *)
(* p | a^k - b^k  <=>  (a*c)^k == 1 (mod p)  <=>  order p (a*c) divides k.    *)
(* This converts the whole problem into orders of the single unit t = a*c.    *)
(* ========================================================================= *)

(* Step 1: p | a^k - b^k  <=>  a^k == b^k (mod p)   (for a >= b, standard). *)
let PDIV_EXPDIFF_CONG = prove
 (`!p a b k. b <= a ==> (p divides (a EXP k - b EXP k) <=> (a EXP k == b EXP k) (mod p))`,
  ASM_SMT_TAC[EXP_MONO_LE_IMP; CONG_SUB_CASES; CONG_0]);;

(* Helper: b*c == 1 (mod p) => coprime(c,p). *)
let COPRIME_FROM_INV = prove
 (`!p b c. (b * c == 1) (mod p) ==> coprime(c,p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONG_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `q:num`)) THEN
  POP_ASSUM MP_TAC THEN NUMBER_TAC);;

(* Step 2: with b*c == 1 (mod p): a^k == b^k (mod p) <=> (a*c)^k == 1 (mod p). *)
(* (Both directions via cancelling the unit c^k.)                            *)
let CONG_EXPDIFF_UNIT = prove
 (`!p a b c k. (b * c == 1) (mod p)
        ==> ((a EXP k == b EXP k) (mod p) <=> ((a * c) EXP k == 1) (mod p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((b * c) EXP k == 1) (mod p)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(1 EXP k == 1) (mod p)` MP_TAC THENL
     [REWRITE_TAC[EXP_ONE; CONG_REFL]; ALL_TAC] THEN
    ASM_MESON_TAC[CONG_EXP; CONG_TRANS; CONG_SYM]; ALL_TAC] THEN
  ASM_SMT_TAC[COPRIME_FROM_INV; MULT_EXP; CONG_MULT; CONG_REFL;
    CONG_TRANS; CONG_SYM; CONG_MULT_RCANCEL]);;

(* Step 3 (assembled): the order bridge.  For prime p, ~(p divides a*b),      *)
(* c an inverse of b: p | a^k - b^k  <=>  order p (a*c) divides k.             *)
(* (Steps 1+2 + ORDER_DIVIDES.)                                              *)
let PDIV_ORDER_BRIDGE = prove
 (`!p a b c k. b <= a /\ prime p /\ ~(p divides (a * b)) /\ (b * c == 1) (mod p)
        ==> (p divides (a EXP k - b EXP k) <=> (order p (a * c)) divides k)`,
  ASM_SMT_TAC[PDIV_EXPDIFF_CONG; CONG_EXPDIFF_UNIT; ORDER_DIVIDES]);;

(* ========================================================================= *)
(* LIFTING THE EXPONENT (the analytic core of the non-primitive bound).       *)
(* For an odd prime p with p | a - b (and p not dividing a,b):                 *)
(*   index p (a^n - b^n) = index p (a - b) + index p n.                        *)
(* This bounds how much a non-primitive prime can contribute.                  *)
(*                                                                            *)
(* We build it from:                                                         *)
(*   - GEOM_SUM_FACTOR: a^(SUC n) - b^(SUC n) = (a-b) * sum.                    *)
(*   - CONG_BINOM_REMAINDER: B*A^n == B*B^n + n*B^n*(A-B)  (mod q^2)   when     *)
(*       A == B (mod q). The `binomial remainder' mod q^2 (multiplied by B     *)
(*       to avoid B^(n-1)).                                                    *)
(*   - LTE_COPRIME: the p-coprime case v_p(a^n-b^n)=v_p(a-b).                   *)
(*   - LTE_STEP: the prime-exponent case v_p(A^p-B^p)=v_p(A-B)+1 (odd p).       *)
(* ========================================================================= *)

(* Geometric-sum factorization (SUC form to dodge cutoff subtraction). *)
let GEOM_SUM_FACTOR = prove
 (`!a b n. b <= a
        ==> a EXP (SUC n) - b EXP (SUC n) =
            (a - b) * nsum(0..n) (\i. a EXP i * b EXP (n - i))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[NSUM_CLAUSES_NUMSEG];
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `b <= a`))) THEN
    DISCH_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THEN
    SUBGOAL_THEN `nsum (0..n) (\i. a EXP i * b EXP (SUC n - i)) =
                  b * nsum (0..n) (\i. a EXP i * b EXP (n - i))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_EQ_NUMSEG THEN
      ASM_SMT_TAC[EXP];
      ALL_TAC] THEN
    ASM_SMT_TAC[EXP; EXP_MONO_LE_IMP]]);;

(* Congruence of a finite sum, term-by-term. *)
let CONG_NSUM_GEN = prove
 (`!p (f:num->num) g s. FINITE s /\ (!i. i IN s ==> (f i == g i) (mod p))
        ==> (nsum s f == nsum s g) (mod p)`,
  (* iterate.ml *)
  MATCH_ACCEPT_TAC CONG_NSUM);;

let CONG_IMP_DIVIDES_SUB = prove
 (`!q A B. B <= A /\ (A == B) (mod q) ==> q divides (A - B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONG_CASES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `(k * q + B) - B = k * q`] THEN NUMBER_TAC;
    ASM_SMT_TAC[DIVIDES_0]]);;

(* The p-coprime case sum: sum_{i=0}^{m} a^i b^{m-i} == (m+1) b^m (mod p). *)
let SUM_CONG_LTE = prove
 (`!p a b m. (a == b) (mod p)
      ==> (nsum(0..m) (\i. a EXP i * b EXP (m - i)) == (SUC m) * b EXP m) (mod p)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `nsum(0..m) (\i:num. b EXP m)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CONG_NSUM_GEN; FINITE_NUMSEG; IN_NUMSEG; EXP_ADD; CONG_MULT; CONG_REFL; CONG_EXP];
    SIMP_TAC[NSUM_CONST; FINITE_NUMSEG; CARD_NUMSEG; ARITH_RULE `(m + 1) - 0 = SUC m`;
      CONG_REFL]]);;

(* p-coprime lifting: if p | a-b, p not | b, p not | (SUC m), then           *)
(*   v_p(a^(SUC m) - b^(SUC m)) = v_p(a-b).                                    *)
let LTE_COPRIME = prove
 (`!p a b m. prime p /\ p divides (a - b) /\ ~(p divides b) /\ b <= a /\ ~(p divides (SUC m))
      ==> index p (a EXP (SUC m) - b EXP (SUC m)) = index p (a - b)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a:num = b` THENL
   [ASM_REWRITE_TAC[SUB_REFL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GEOM_SUM_FACTOR] THEN
  ABBREV_TAC `S = nsum(0..m) (\i. a EXP i * b EXP (m - i))` THEN
  SUBGOAL_THEN `~(p divides S)` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL SUM_CONG_LTE) THEN
    ASM_SMT_TAC[CONG_DIVIDES; PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; CONG_SUB_CASES; CONG_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[INDEX_MUL; DIVIDES_0; INDEX_ZERO]);;

(* Binomial-remainder congruence mod q^2 (multiplied by B). *)
let CONG_BINOM_REMAINDER = prove
 (`!q A B n. B <= A /\ (A == B) (mod q)
      ==> (B * A EXP n == B * B EXP n + n * B EXP n * (A - B)) (mod (q * q))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES; CONG_REFL]; ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (CONJ (ASSUME `B <= A`)
    (ASSUME `(A == B) (mod q)`))) THEN
  REWRITE_TAC[EXP; ADD1] THEN
  ABBREV_TAC `d = A - B` THEN
  SUBGOAL_THEN `A = B + d` (LABEL_TAC "AB") THENL
   [EXPAND_TAC "d" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(q * q) divides ((n * B EXP n) * (d * d))` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_LMUL; DIVIDES_MUL2; CONG_IMP_DIVIDES_SUB]; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `A * (B * B EXP n + n * B EXP n * d)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `B * A * A EXP n = A * (B * A EXP n)` SUBST1_TAC THENL
     [CONV_TAC NUM_RING; ALL_TAC] THEN
    MATCH_MP_TAC CONG_MULT THEN ASM_SIMP_TAC[CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `A * (B * B EXP n + n * B EXP n * d) =
    (B * B * B EXP n + (n + 1) * (B * B EXP n) * d) + (n * B EXP n) * (d * d)`
   SUBST1_TAC THENL
   [USE_THEN "AB" SUBST1_TAC THEN CONV_TAC NUM_RING; ALL_TAC] THEN
  UNDISCH_TAC `(q * q) divides ((n * B EXP n) * (d * d))` THEN CONV_TAC NUMBER_RULE);;

(* Summed binomial remainder: B * sum_{i=0}^{m} A^i B^{m-i}                    *)
(*   == (SUC m) B^(SUC m) + (sum i) B^m (A-B)   (mod p^2).                     *)
let SUM_CONG_LTE2 = prove
 (`!p A B m. B <= A /\ (A == B) (mod p)
      ==> (B * nsum(0..m) (\i. A EXP i * B EXP (m - i))
           == (SUC m) * B EXP (SUC m) + nsum(0..m)(\i. i) * B EXP m * (A - B)) (mod (p * p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NSUM_LMUL] THEN
  SUBGOAL_THEN
   `SUC m * B EXP SUC m + nsum(0..m)(\i. i) * B EXP m * (A - B) =
    nsum(0..m) (\i. B EXP (SUC m) + i * B EXP m * (A - B))`
   SUBST1_TAC THENL
   [REWRITE_TAC[NSUM_ADD_NUMSEG] THEN BINOP_TAC THENL
     [SIMP_TAC[NSUM_CONST; FINITE_NUMSEG; CARD_NUMSEG; ARITH_RULE `(m + 1) - 0 = SUC m`] THEN
      ARITH_TAC;
      REWRITE_TAC[GSYM NSUM_RMUL]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONG_NSUM_GEN THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CONG_TRANS THEN
  EXISTS_TAC `(B * B EXP i + i * B EXP i * (A - B)) * B EXP (m - i)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `B * A EXP i * B EXP (m - i) = (B * A EXP i) * B EXP (m - i)`
     SUBST1_TAC THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
    ASM_SMT_TAC[CONG_MULT; CONG_REFL; CONG_BINOM_REMAINDER];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP_CONG THEN
  ASM_SMT_TAC[EXP_ADD; EXP]);;

(* Gauss sum and its divisibility by an odd prime. *)
let GAUSS_SUM = prove
 (`!n. 2 * nsum(0..n) (\i. i) = n * (n + 1)`,
  INDUCT_TAC THEN ASM_SMT_TAC[NSUM_CLAUSES_NUMSEG]);;

let SUM_INDEX_DIVIDES = prove
 (`!p. 3 <= p /\ ODD p ==> p divides nsum(0..(p-1)) (\i. i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p - 1` GAUSS_SUM) THEN
  SUBGOAL_THEN `(p - 1) + 1 = p` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `2` THEN
  ASM_SMT_TAC[DIVIDES_RMUL; DIVIDES_REFL; COPRIME_2]);;

(* Valuation transfer: if x == y (mod p^2) and v_p(y)=1 then v_p(x)=1. *)
let INDEX_TRANSFER_1 = prove
 (`!p x y. prime p /\ (x == y) (mod (p * p)) /\ index p y = 1 ==> index p x = 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `index p y = 1` THEN ASM_REWRITE_TAC[INDEX_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `p divides y /\ ~((p * p) divides y)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`y:num`; `p:num`; `1`] INDEX_UNIQUE_ALT) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 + 1 = 2`; EXP_1; EXP_2]; ALL_TAC] THEN
  SUBGOAL_THEN `p divides x` ASSUME_TAC THENL
   [SUBGOAL_THEN `(x == y) (mod p)` MP_TAC THENL
     [MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `p * p` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP CONG_DIVIDES th)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[CONG_DIVIDES; DIVIDES_0; INDEX_UNIQUE_ALT; EXP_1; EXP_2]);;

(* Prime-exponent LTE step (odd prime): v_p(A^p-B^p) = v_p(A-B)+1.             *)
(* NOTE: needs B < A strictly (statement is false at A=B: gives 0 = 0+1).      *)
let LTE_STEP = prove
 (`!p A B. prime p /\ 3 <= p /\ ~(p divides B) /\ B < A /\ p divides (A - B)
      ==> index p (A EXP p - B EXP p) = index p (A - B) + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `A EXP p - B EXP p = (A - B) * nsum(0..(p-1)) (\i. A EXP i * B EXP ((p-1) - i))`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`A:num`; `B:num`; `p - 1`] GEOM_SUM_FACTOR) THEN
    ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `3 <= p ==> SUC(p - 1) = p`]; ALL_TAC] THEN
  ABBREV_TAC `S = nsum(0..(p-1)) (\i. A EXP i * B EXP ((p-1) - i))` THEN
  SUBGOAL_THEN `(A == B) (mod p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONG_SUB_CASES; GSYM NOT_LT; CONG_0];
      ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `A:num`; `B:num`; `p - 1`] SUM_CONG_LTE2) THEN
  ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `3 <= p ==> SUC(p - 1) = p`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p * p) divides (nsum (0..p - 1) (\i. i) * B EXP (p - 1) * (A - B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_RMUL; DIVIDES_MUL2; SUM_INDEX_DIVIDES; PRIME_ODD]; ALL_TAC] THEN
  SUBGOAL_THEN `(B * S == p * B EXP p) (mod (p * p))` ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_TRANS THEN
    EXISTS_TAC `p * B EXP p + nsum (0..p - 1) (\i. i) * B EXP (p - 1) * (A - B)` THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `p * p divides nsum (0..p - 1) (\i. i) * B EXP (p - 1) * (A - B)` THEN
    CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  ASM_SMT_TAC[INDEX_TRANSFER_1; INDEX_MUL; INDEX_EQ_0; EXP_EQ_0; DIVIDES_0; INDEX_EXP;
    INDEX_REFL; PRIME_ODD]);;

(* The induction shared by the odd and the 2-adic lifting of the exponent:    *)
(* given the prime-exponent step for all the pairs (A^m, B^m), strong         *)
(* induction on n; if p | n write n = p * m, else use LTE_COPRIME.            *)
let LTE_INDUCT = prove
 (`!p A B. prime p /\ B < A /\ ~(p divides B) /\ p divides (A - B) /\
          (!m. 1 <= m
               ==> index p ((A EXP m) EXP p - (B EXP m) EXP p) =
                   index p (A EXP m - B EXP m) + 1)
          ==> !n. 1 <= n
                  ==> index p (A EXP n - B EXP n) = index p (A - B) + index p n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  ASM_CASES_TAC `p divides n` THENL
   [UNDISCH_TAC `p divides n` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `1 <= m /\ m < p * m` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`2`; `p:num`; `m:num`] LE_MULT_RCANCEL) THEN
      ASM_CASES_TAC `m = 0` THENL
       [UNDISCH_TAC `1 <= p * m` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SMT_TAC[EXP_EXP; INDEX_MUL; INDEX_REFL];
    SUBGOAL_THEN `index p n = 0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INDEX_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `n = SUC(n - 1)`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LTE_COPRIME THEN
    ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `1 <= n ==> SUC(n - 1) = n`]]);;

(* Full LTE (odd prime), strict b < a.  NOTE: strengthened hypothesis         *)
(* `b < a` (`b <= a` is FALSE at a=b: it would give                          *)
(* 0 = 0 + index p n).  For Zsigmondy a > b strictly, so this is faithful.     *)
(* Proof: LTE_INDUCT, with LTE_STEP as the step for the pairs (a^m, b^m).      *)
let LTE_ODD = prove
 (`!p a b n. prime p /\ 3 <= p /\ ~(p divides a) /\ p divides (a - b) /\ b < a /\ 1 <= n
        ==> index p (a EXP n - b EXP n) = index p (a - b) + index p n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a == b) (mod p)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a:num`; `b:num`; `1`] PDIV_EXPDIFF_CONG) THEN
    ASM_SIMP_TAC[EXP_1; LT_IMP_LE]; ALL_TAC] THEN
  UNDISCH_TAC `1 <= n` THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC LTE_INDUCT THEN ASM_SMT_TAC[LTE_STEP; EXP_MONO_LT_IMP; PRIME_DIVEXP;
    CONG_IMP_DIVIDES_SUB; CONG_EXP; DIVIDES_ADD]);;

(* ========================================================================= *)
(* SMALL-n CASES.                                                            *)
(* ========================================================================= *)

(* n = 1: a primitive divisor is any prime of a - b (no smaller k). *)
let PRIMITIVE_1 = prove
 (`!p a b. primitive_divisor p a b 1 <=> prime p /\ p divides (a - b)`,
  ASM_SMT_TAC[primitive_divisor]);;

let ZSIG_N1 = prove
 (`!a b. b < a /\ ~(a - b = 1) ==> ?p. primitive_divisor p a b 1`,
  ASM_SMT_TAC[PRIMITIVE_1; PRIME_FACTOR]);;

(* a^2 - b^2 = (a - b)(a + b). *)
let A2_B2 = prove
 (`!a b. b <= a ==> a EXP 2 - b EXP 2 = (a - b) * (a + b)`,
  ASM_SMT_TAC[EXP_2]);;

(* n = 2 characterization: primitive divisor = odd-part prime of a+b. *)
let PRIMITIVE_2 = prove
 (`!p a b. b < a
      ==> (primitive_divisor p a b 2 <=>
           prime p /\ p divides (a + b) /\ ~(p divides (a - b)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[primitive_divisor; A2_B2; LT_IMP_LE;
    ARITH_RULE `1 <= k /\ k < 2 <=> k = 1`; EXP_1;
    MESON[] `(!k. k = 1 ==> P k) <=> P 1`] THEN
  ASM_SMT_TAC[PRIME_DIVPROD; DIVIDES_LMUL]);;

(* If n >= 1 is not a power of 2, it has an odd prime factor. *)
let ODD_PRIME_FACTOR = prove
 (`!n. 1 <= n /\ ~(?j. n = 2 EXP j) ==> ?q. prime q /\ ODD q /\ q divides n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k m. ODD m /\ n = 2 EXP k * m` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EVEN_ODD_DECOMPOSITION] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `m:num` PRIME_FACTOR) THEN ASM_SMT_TAC[ODD_MULT; divides;
    DIVIDES_LMUL]);;

let PRIME_ODD_NOT_DIV2 = prove
 (`!q. prime q /\ ODD q /\ q divides 2 ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q = 2` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    UNDISCH_TAC `ODD 2` THEN REWRITE_TAC[ARITH]]);;

(* n = 2 existence: unless a+b is a power of 2, an odd prime of a+b is        *)
(* primitive (it cannot divide a-b, since gcd(a+b,a-b) | 2 by coprimality).    *)
let ZSIG_N2 = prove
 (`!a b. coprime(a,b) /\ b < a /\ 1 <= b /\ ~(?j. a + b = 2 EXP j)
      ==> ?p. primitive_divisor p a b 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `a + b` ODD_PRIME_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:num` THEN ASM_SIMP_TAC[PRIMITIVE_2] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC PRIME_ODD_NOT_DIV2 THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `q divides (2 * a) /\ q divides (2 * b)` MP_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `2 * a = (a + b) + (a - b)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; MATCH_MP_TAC DIVIDES_ADD THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `2 * b = (a + b) - (a - b)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[]]];
    STRIP_TAC THEN
    SUBGOAL_THEN `q divides gcd(2 * a,2 * b)` MP_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_GCD]; ALL_TAC] THEN
    ASM_SMT_TAC[GCD_LMUL; COPRIME_GCD]]);;

(* ------------------------------------------------------------------------- *)
(* NON-PRIMITIVE VALUATION (via LTE_ODD).                                    *)
(* If p >= 3 divides a^d - b^d for a PROPER divisor d | n (d < n), then the    *)
(* p-adic valuation of a^n - b^n is exactly v_p(a^d - b^d) + v_p(n/d).  This   *)
(* is the LTE-based control of how much a non-primitive prime p contributes    *)
(* to a^n - b^n: beyond a^d - b^d it only gains v_p(n/d), i.e. p must divide   *)
(* n to contribute more.  This is precisely the valuation input the counting   *)
(* argument for the general case consumes.                                     *)
(* ------------------------------------------------------------------------- *)

(* CYCLO_EXPDIFF_NODIV: if exactly one of a,b is divisible by p, then p never  *)
(* divides a^d - b^d (d >= 1).                                                  *)
let CYCLO_EXPDIFF_NODIV = prove
 (`!p a b d. prime p /\ b < a /\ 1 <= d /\
           (p divides a /\ ~(p divides b) \/ ~(p divides a) /\ p divides b)
           ==> ~(p divides (a EXP d - b EXP d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `p divides (b EXP d)` MP_TAC THENL
     [SUBGOAL_THEN `b EXP d = a EXP d - (a EXP d - b EXP d)` SUBST1_TAC THENL
       [ASM_SMT_TAC[EXP_MONO_LE_IMP]; ALL_TAC] THEN
      ASM_SMT_TAC[DIVIDES_SUB; DIVIDES_REXP];
      ASM_MESON_TAC[PRIME_DIVEXP]];
    SUBGOAL_THEN `p divides (a EXP d)` MP_TAC THENL
     [ASM_SMT_TAC[EXP_MONO_LE_IMP; DIVIDES_ADD; DIVIDES_REXP];
      ASM_MESON_TAC[PRIME_DIVEXP]]]);;

let NONPRIMITIVE_VALUATION = prove
 (`!p a b d n. coprime(a,b) /\ b < a /\ prime p /\ 3 <= p /\
              1 <= d /\ d divides n /\ d < n /\ p divides (a EXP d - b EXP d)
        ==> index p (a EXP n - b EXP n) =
            index p (a EXP d - b EXP d) + index p (n DIV d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLO_EXPDIFF_NODIV; coprime; PRIME_1]; ALL_TAC] THEN
  ABBREV_TAC `e = n DIV d` THEN
  SUBGOAL_THEN `n = d * e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= e` ASSUME_TAC THENL
   [ASM_CASES_TAC `e = 0` THENL
     [UNDISCH_TAC `d < n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
  ASM_SMT_TAC[EXP_EXP; LTE_ODD; PRIME_DIVEXP; EXP_MONO_LT_IMP]);;

(* ========================================================================= *)
(* CYCLOTOMIC VALUE cyclo a b n = Phi_n(a,b).                                  *)
(*                                                                            *)
(* Following the standard elementary (Birkhoff-Vandiver) route, we introduce  *)
(* the "cyclotomic value" cyclo a b n, characterised by the product identity  *)
(*   product of cyclo a b d over all divisors d of n  =  a^n - b^n.           *)
(* We DEFINE it by the (nat) DIV recursion cyclo a b n = (a^n - b^n) DIV       *)
(* (product over proper divisors) and prove the product identity CYCLO_PRODUCT *)
(* (which rests on the exactness of this division).                          *)
(* ========================================================================= *)

let cyclo = new_specification ["cyclo"] (prove
 (`?cyclo. !a b n. cyclo a b n =
      if n = 0 then 1
      else (a EXP n - b EXP n) DIV nproduct {d | d divides n /\ ~(d = n)} (\d. cyclo a b d)`,
  REWRITE_TAC[GSYM SKOLEM_THM] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MATCH_MP WF_REC WF_num) THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC NPRODUCT_EQ THEN
  X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[DIVIDES_LE; LE_LT; DIVIDES_ZERO; LT_LE]));;

(* Subset product divides full product (all factors positive). *)
let NPRODUCT_DIVIDES_SUBSET = prove
 (`!(f:A->num) s t. FINITE t /\ s SUBSET t ==> nproduct s f divides nproduct t f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t:A->bool = s UNION (t DIFF s)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nproduct ((s:A->bool) UNION (t DIFF s)) (f:A->num) =
                nproduct s f * nproduct (t DIFF s) f` SUBST1_TAC THENL
   [MATCH_MP_TAC NPRODUCT_UNION THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET];
      ASM_MESON_TAC[FINITE_DIFF];
      SET_TAC[]];
    MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]]);;

(* index p (nproduct s f) = sum of index p (f x), all f x nonzero:  *)
(* INDEX_NPRODUCT of Library/prime.ml.                              *)

(* a^d - b^d >= 1 for b < a, 1 <= d. *)
let EXPDIFF_POS = prove
 (`!a b n. b < a /\ 1 <= n ==> 1 <= a EXP n - b EXP n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `b EXP n < a EXP n` MP_TAC THENL
   [MATCH_MP_TAC EXP_MONO_LT_IMP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ARITH_TAC]);;

(* x - y divides x^k - y^k; hence a^d - b^d divides a^n - b^n for d | n. *)
let SUB_DIVIDES_EXP = prove
 (`!x y k. y <= x ==> (x - y) divides (x EXP k - y EXP k)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[EXP; SUB_REFL; DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `k = SUC(k - 1)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GEOM_SUM_FACTOR] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]);;

let EXPDIFF_DIVIDES = prove
 (`!a b d n. b <= a /\ d divides n ==> (a EXP d - b EXP d) divides (a EXP n - b EXP n)`,
  ASM_SMT_TAC[divides; EXP_EXP; SUB_DIVIDES_EXP; EXP_MONO_LE_IMP]);;

(* Divisors split: all divisors of n  =  n INSERT (proper divisors of n). *)
let DIVISORS_SPLIT = prove
 (`!n. 1 <= n ==> {d | d divides n} = n INSERT {d | d divides n /\ ~(d = n)}`,
  ASM_SMT_TAC[DIVIDES_REFL]);;

let FINITE_PROPER_DIVISORS = prove
 (`!n. 1 <= n ==> FINITE {d | d divides n /\ ~(d = n)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[FINITE_DIVISORS]);;

let CYCLO_1 = prove
 (`!a b. cyclo a b 1 = a - b`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [cyclo] THEN
  REWRITE_TAC[ARITH_EQ; EXP_1] THEN
  SUBGOAL_THEN `{d | d divides 1 /\ ~(d = 1)} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; DIVIDES_ONE] THEN MESON_TAC[];
    REWRITE_TAC[NPRODUCT_CLAUSES; DIV_1]]);;

(* ------------------------------------------------------------------------- *)
(* EXACTNESS of the cyclotomic-value product.                                *)
(*                                                                            *)
(* We prove CYCLO_FULL_PRODUCT (the full divisor-product identity) by strong *)
(* induction on n using the p-adic valuation criterion DIVIDES_INDEX.  The   *)
(* reduction is to the single per-prime valuation bound CYCLO_PPB (below),   *)
(* the statement                                                             *)
(*    sum_{d | n, d < n} v_p(Phi_d)  <=  v_p(a^n - b^n)                        *)
(* for every prime p (given the full-product identity for all proper          *)
(* divisors).  Mathematically this is the "lifting-the-exponent" fact that    *)
(* the proper divisors d contributing p-adically to a^n-b^n all divide a       *)
(* single proper divisor d0 = e * p^j (e = mult. order of a b^{-1} mod p),     *)
(* whence their v_p-sum is v_p(a^{d0}-b^{d0}) <= v_p(a^n-b^n).                 *)
(* ------------------------------------------------------------------------- *)

(* If the full divisor-product for d equals a^d-b^d (>=1) then cyclo a b d>=1. *)
let CYCLO_POS_OF_PROD = prove
 (`!a b d. b < a /\ 1 <= d /\
           nproduct {e | e divides d} (\e. cyclo a b e) = a EXP d - b EXP d
       ==> 1 <= cyclo a b d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `1 <= c <=> ~(c = 0)`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `FINITE {e | e divides d}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[NPRODUCT_EQ_0; DIVIDES_REFL; EXPDIFF_POS]);;

(* cyclo a b m divides a^m - b^m, given the full-product identity holds at m. *)
let CYCLO_DIV_OF_PROD = prove
 (`!a b m. 1 <= m /\
           nproduct {e | e divides m} (\e. cyclo a b e) = a EXP m - b EXP m
       ==> (cyclo a b m) divides (a EXP m - b EXP m)`,
  ASM_SMT_TAC[NPRODUCT_SING; NPRODUCT_DIVIDES_SUBSET; FINITE_DIVISORS; SING_SUBSET; DIVIDES_REFL]);;

(* p-coprime LTE consequence: multiplying the exponent by a prime r <> p       *)
(* (with e | exponent and p | a^e - b^e) does not change v_p.  All primes p.   *)
let LTE_MUL_PRIME = prove
 (`!p a b e r. prime p /\ prime r /\ ~(r = p) /\ b < a /\ ~(p divides b) /\
               1 <= e /\ p divides (a EXP e - b EXP e)
        ==> index p (a EXP (e * r) - b EXP (e * r)) = index p (a EXP e - b EXP e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a EXP (e * r) - b EXP (e * r) = (a EXP e) EXP r - (b EXP e) EXP r`
   SUBST1_TAC THENL [REWRITE_TAC[EXP_EXP]; ALL_TAC] THEN
  SUBGOAL_THEN `?m. r = SUC m` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `r - 1` THEN ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= r ==> r = SUC(r - 1)`];
    ALL_TAC] THEN
  ASM_SMT_TAC[LTE_COPRIME; PRIME_DIVEXP; EXP_MONO_LE_IMP; DIVIDES_PRIME_PRIME]);;

(* Order setup: for coprime a,b with p not dividing a*b, there is a "base      *)
(* order" e with  p | a^k - b^k  <=>  e | k,  1 <= e, p | a^e - b^e.           *)
let CYCLO_ORDER_SETUP = prove
 (`!p a b. prime p /\ coprime(a,b) /\ b < a /\ ~(p divides (a * b))
     ==> ?e. 1 <= e /\ p divides (a EXP e - b EXP e) /\
             (!k. p divides (a EXP k - b EXP k) <=> e divides k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides a) /\ ~(p divides b)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `~(p divides (a * b))` THEN
    REWRITE_TAC[] THENL
     [MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIVIDES_LMUL THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(b,p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p,a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `?c. (b * c == 1) (mod p)` (X_CHOOSE_TAC `c:num`) THENL
   [ASM_SIMP_TAC[CONG_SOLVE]; ALL_TAC] THEN
  SUBGOAL_THEN `b <= a` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p,c)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_FROM_INV; COPRIME_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p, a * c)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_RMUL]; ALL_TAC] THEN
  EXISTS_TAC `order p (a * c)` THEN
  SUBGOAL_THEN `!k. p divides (a EXP k - b EXP k) <=> (order p (a * c)) divides k`
   (LABEL_TAC "br") THENL
   [GEN_TAC THEN MATCH_MP_TAC PDIV_ORDER_BRIDGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= order p (a * c)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= d <=> ~(d = 0)`; ORDER_EQ_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "br" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[DIVIDES_REFL]);;

(* index p (a^m - b^m) = sum over divisors of m of index p (cyclo a b .),      *)
(* given the full-product identity at m and positivity of the factors.        *)
let CYCLO_SUM_INDEX_OF_PROD = prove
 (`!p a b m. prime p /\ b < a /\ 1 <= m /\
             (!d. 1 <= d /\ d divides m ==> 1 <= cyclo a b d) /\
             nproduct {d | d divides m} (\d. cyclo a b d) = a EXP m - b EXP m
       ==> nsum {d | d divides m} (\d. index p (cyclo a b d)) = index p (a EXP m - b EXP m)`,
  ASM_SMT_TAC[INDEX_NPRODUCT; FINITE_DIVISORS; DIVIDES_ZERO]);;

(* ========================================================================= *)
(* Helper lemmas for CYCLO_PPB (per-prime valuation bound).                   *)
(* All proved from CYCLO_PPB's own hypotheses (no CYCLO_FULL_PRODUCT         *)
(* or later lemmas), so no circularity.                                        *)
(* ========================================================================= *)

(* SUMINDEX_HYP: from the proper-divisor product identity at m (m < n), taking *)
(* index p of both sides gives the divisor-sum of v_p(cyclo).                  *)
let SUMINDEX_HYP = prove
 (`!p a b n. prime p /\ b < a /\ 1 <= n /\
          (!d. 1 <= d /\ d < n ==> nproduct {e | e divides d} (\e. cyclo a b e) = a EXP d - b EXP d)
     ==> !m. 1 <= m /\ m < n
             ==> nsum {d | d divides m} (\d. index p (cyclo a b d)) = index p (a EXP m - b EXP m)`,
  ASM_SMT_TAC[CYCLO_SUM_INDEX_OF_PROD; CYCLO_POS_OF_PROD; DIVIDES_LE]);;

(* -- p prime dividing x and n: e = n DIV p gives n divides x e, 1<=e<n ------ *)
let MULT_LT_SELF = prove
 (`!q p:num. 1 <= q /\ 2 <= p ==> q < q * p`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[ARITH_RULE `q < q * p <=> q * 1 < q * p`] THEN
  ASM_SIMP_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let DIV_PROD_LEMMA = prove
 (`!p x n:num. prime p /\ p divides x /\ p divides n /\ 1 <= n
    ==> n divides (x * (n DIV p)) /\ 1 <= n DIV p /\ n DIV p < n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(n DIV p) * p = n` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `(x DIV p) * p = x` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= n DIV p` ASSUME_TAC THENL
   [ASM_CASES_TAC `n DIV p = 0` THENL
     [ASM_SMT_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `x * (n DIV p) = (x DIV p) * n` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL]];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[MULT_LT_SELF; PRIME_GE_2]]);;

(* CYCLO_NO_OTHER_PRIME: with p coprime to a*b and e = mult. order, if a prime *)
(* q <> p divides a proper divisor d (with e | d/q) then p does NOT divide      *)
(* cyclo a b d.  (LTE: multiplying the exponent by q <> p keeps v_p constant.)  *)
let CYCLO_NO_OTHER_PRIME = prove
 (`!p a b n e.
     prime p /\ b < a /\ ~(p divides (a * b)) /\ 1 <= e /\
     (!k. p divides (a EXP k - b EXP k) <=> e divides k) /\
     (!d. 1 <= d /\ d < n
          ==> nproduct {ee | ee divides d} (\ee. cyclo a b ee) = a EXP d - b EXP d)
     ==> !d q. 1 <= d /\ d < n /\ prime q /\ ~(q = p) /\ q divides d /\ e divides (d DIV q)
               ==> ~(p divides (cyclo a b d))`,
 REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `d:num`; `d:num`] DIV_PROD_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d' = d DIV q` THEN STRIP_TAC THEN
  SUBGOAL_THEN `d' * q = d /\ d' divides d` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d'" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT; DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p (a EXP d - b EXP d) = index p (a EXP d' - b EXP d')` ASSUME_TAC THENL
   [ASM_SMT_TAC[LTE_MUL_PRIME; DIVIDES_LMUL]; ALL_TAC] THEN
  ABBREV_TAC `PP = nproduct {ee | ee divides d /\ ~(ee = d)} (\ee. cyclo a b ee)` THEN
  SUBGOAL_THEN
   `cyclo a b d * PP = a EXP d - b EXP d /\ (a EXP d' - b EXP d') divides PP`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVISORS_SPLIT; NPRODUCT_CLAUSES; FINITE_PROPER_DIVISORS; NPRODUCT_DIVIDES_SUBSET;
     DIVIDES_TRANS; DIVIDES_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[EXPDIFF_POS; DIVIDES_INDEX; INDEX_MUL; INDEX_EQ_0; PRIME_1]);;

(* CYCLO_CONTRIB_PPOW: any proper divisor d with p | cyclo a b d is e*p^i.     *)
let CYCLO_CONTRIB_PPOW = prove
 (`!p a b n e.
     prime p /\ b < a /\ ~(p divides (a * b)) /\ 1 <= e /\
     (!k. p divides (a EXP k - b EXP k) <=> e divides k) /\
     (!d. 1 <= d /\ d < n
          ==> nproduct {ee | ee divides d} (\ee. cyclo a b ee) = a EXP d - b EXP d)
     ==> !d. 1 <= d /\ d < n /\ p divides (cyclo a b d) ==> ?i. d = e * p EXP i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  ABBREV_TAC `s = d DIV e` THEN
  SUBGOAL_THEN `d = e * s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM; DIVIDES_TRANS; CYCLO_DIV_OF_PROD];
      ALL_TAC] THEN
  SUBGOAL_THEN `?i. s = p EXP i` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_POWER_EXISTS] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `p':num = p` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `p' divides d` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_LMUL]; ALL_TAC] THEN
    MP_TAC(SPEC_ALL CYCLO_NO_OTHER_PRIME) THEN
    ASM_SMT_TAC[MULT_AC; DIV_MULT; DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;

(* CYCLO_PPB_COPRIME_CASE: the p-adic bound when p is coprime to a*b, via the   *)
(* divisibility chain of p-contributing proper divisors (all of form e*p^i).    *)
let CYCLO_PPB_COPRIME_CASE = prove
 (`!p a b n e.
     prime p /\ b < a /\ ~(p divides (a * b)) /\ 1 <= n /\ 1 <= e /\
     (!k. p divides (a EXP k - b EXP k) <=> e divides k) /\
     (!d. 1 <= d /\ d < n
          ==> nproduct {ee | ee divides d} (\ee. cyclo a b ee) = a EXP d - b EXP d)
     ==> nsum {d | d divides n /\ ~(d = n)} (\d. index p (cyclo a b d))
         <= index p (a EXP n - b EXP n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `DP = {d | d divides n /\ ~(d = n) /\ p divides (cyclo a b d)}` THEN
  SUBGOAL_THEN `FINITE (DP:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides n}` THEN
    ASM_SMT_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
  SUBGOAL_THEN `!d:num. d IN DP ==> 1 <= d /\ d < n /\ d divides n /\ p divides (cyclo a b d)` (LABEL_TAC "dpfull") THENL
   [GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM(ASSUME `{d | d divides n /\ ~(d = n) /\ p divides (cyclo a b d)} = DP`)] THEN
    ASM_SMT_TAC[DIVIDES_ZERO; DIVIDES_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!d:num. d IN DP ==> ?i. d = e * p EXP i` (LABEL_TAC "dppow") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL CYCLO_CONTRIB_PPOW) THEN
    ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d d'. d IN DP /\ d' IN DP ==> d divides d' \/ d' divides d` (LABEL_TAC "chain") THENL
   [ASM_SMT_TAC[DIVIDES_MUL2; DIVIDES_REFL; DIVIDES_EXP_LE_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d:num. d IN DP ==> 1 <= d /\ d < n /\ d divides n` (LABEL_TAC "dpbound") THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `DP SUBSET {d | d divides n /\ ~(d = n)}` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
    `nsum {d | d divides n /\ ~(d = n)} (\d. index p (cyclo a b d)) =
     nsum DP (\d. index p (cyclo a b d))` SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p divides (cyclo a b d))` MP_TAC THENL
     [UNDISCH_TAC `~((d:num) IN DP)` THEN
      REWRITE_TAC[GSYM(ASSUME `{d | d divides n /\ ~(d = n) /\ p divides (cyclo a b d)} = DP`);
        IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[INDEX_EQ_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `DP:num->bool = {}` THENL
   [ASM_REWRITE_TAC[NSUM_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?d0:num. d0 IN DP /\ (!x. x IN DP ==> x <= d0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_MAX] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:num. x IN DP ==> x divides d0` (LABEL_TAC "alldiv") THENL
   [ASM_SMT_TAC[DIVIDES_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= d0 /\ d0 < n /\ d0 divides n` STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "dpbound" (MP_TAC o SPEC `d0:num`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nsum {d | d divides d0} (\d. index p (cyclo a b d)) = index p (a EXP d0 - b EXP d0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUMINDEX_HYP];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p (a EXP d0 - b EXP d0) <= index p (a EXP n - b EXP n)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(a EXP d0 - b EXP d0) divides (a EXP n - b EXP n)` ASSUME_TAC THENL
     [MATCH_MP_TAC EXPDIFF_DIVIDES THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[EXPDIFF_POS; DIVIDES_INDEX]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `nsum {d | d divides d0} (\d. index p (cyclo a b d))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_SUBSET THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIVISORS; ARITH_RULE `1 <= d0 ==> ~(d0 = 0)`]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]]);;

(* Vanishing tactic for the "exactly one of a,b divisible by p" sub-cases:     *)
(* every proper divisor d then has p not dividing cyclo a b d, so the sum is 0. *)
let ZSIG_VANISH_TAC : tactic =
  SUBGOAL_THEN `nsum {d | d divides n /\ ~(d = n)} (\d. index p (cyclo a b d)) = 0`
     (fun th -> REWRITE_TAC[th; LE_0]) THEN
   MATCH_MP_TAC NSUM_EQ_0 THEN X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
   STRIP_TAC THEN REWRITE_TAC[] THEN
   SUBGOAL_THEN `1 <= d` ASSUME_TAC THENL
    [ASM_CASES_TAC `d = 0` THENL
      [UNDISCH_TAC `(d:num) divides n` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_ARITH_TAC;
       ASM_ARITH_TAC];
     ALL_TAC] THEN
   SUBGOAL_THEN `d < n` ASSUME_TAC THENL
    [ASM_MESON_TAC[DIVIDES_LE; LE_LT; ARITH_RULE `1 <= n ==> ~(n = 0)`]; ALL_TAC] THEN
   SUBGOAL_THEN `nproduct {e | e divides d} (\e. cyclo a b e) = a EXP d - b EXP d` ASSUME_TAC THENL
    [FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d:num` th)) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `~(p divides (cyclo a b d))` ASSUME_TAC THENL
    [SUBGOAL_THEN `cyclo a b d divides (a EXP d - b EXP d)` MP_TAC THENL
      [MATCH_MP_TAC CYCLO_DIV_OF_PROD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_TAC THEN
     MP_TAC(ISPECL [`p:num`; `a:num`; `b:num`; `d:num`] CYCLO_EXPDIFF_NODIV) THEN
     ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
   MP_TAC(ISPECL [`p:num`; `cyclo a b d`] INDEX_EQ_0) THEN ASM_REWRITE_TAC[];;

(* --- THE PER-PRIME VALUATION BOUND CYCLO_PPB. ---                          *)
(* With the Zsigmondy hypothesis coprime(a,b) -- threaded down from          *)
(* CYCLO_FULL_PRODUCT (which is only ever applied with coprime a b, since    *)
(* ZSIGMONDY has it) -- the case p | a AND p | b is VACUOUS: a prime p       *)
(* cannot divide both of two coprime numbers (else p | gcd(a,b) = 1, so      *)
(* p | 1, contradicting prime p).  The main content -- the case p coprime    *)
(* to a*b -- is fully proved via CYCLO_PPB_COPRIME_CASE (the                 *)
(* divisibility-chain of p-contributing proper divisors); the two            *)
(* "exactly one of a,b divisible" sub-cases vanish (ZSIG_VANISH_TAC).        *)
let CYCLO_PPB = prove
 (`!p a b n. coprime(a,b) /\ prime p /\ b < a /\ 1 <= n /\
             (!d. 1 <= d /\ d < n
                  ==> nproduct {e | e divides d} (\e. cyclo a b e) = a EXP d - b EXP d)
        ==> nsum {d | d divides n /\ ~(d = n)} (\d. index p (cyclo a b d))
            <= index p (a EXP n - b EXP n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `p divides (a * b)` THENL
   [ASM_CASES_TAC `p divides a /\ p divides b` THENL
     [ASM_MESON_TAC[coprime; PRIME_1]; ALL_TAC] THEN
    SUBGOAL_THEN `p divides a /\ ~(p divides b) \/ ~(p divides a) /\ p divides b`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_DIVPROD]; ZSIG_VANISH_TAC; ZSIG_VANISH_TAC];
    ASM_SMT_TAC[CYCLO_ORDER_SETUP; CYCLO_PPB_COPRIME_CASE]]);;

(* Full divisor-product identity, by strong induction, via DIVIDES_INDEX +     *)
(* CYCLO_PPB.  Carries coprime(a,b) (a,b fixed through the num_WF            *)
(* induction, so coprime is preserved) to supply CYCLO_PPB's vacuity hypothesis. *)
let CYCLO_FULL_PRODUCT = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= n
        ==> nproduct {d | d divides n} (\d. cyclo a b d) = a EXP n - b EXP n`,
  GEN_TAC THEN GEN_TAC THEN ASM_CASES_TAC `coprime(a,b) /\ b < a` THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DIVISORS_SPLIT; NPRODUCT_CLAUSES; IN_ELIM_THM; FINITE_PROPER_DIVISORS] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [cyclo] THEN
  ASM_SMT_TAC[DIVIDES_DIV_MULT; CYCLO_POS_OF_PROD; DIVIDES_LE; NPRODUCT_EQ_0; DIVIDES_INDEX;
    INDEX_NPRODUCT; CYCLO_PPB; FINITE_PROPER_DIVISORS]);;

(* THE FOUNDATIONAL IDENTITY.                                                *)
let CYCLO_PRODUCT = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= n
        ==> nproduct {d | d divides n} (\d. cyclo a b d) = a EXP n - b EXP n`,
  (* FLT/zsigmondy.ml *)
  ACCEPT_TAC CYCLO_FULL_PRODUCT);;

let CYCLO_DIVIDES = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= n ==> (cyclo a b n) divides (a EXP n - b EXP n)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM CYCLO_PRODUCT] THEN
  ASM_SMT_TAC[NPRODUCT_SING; NPRODUCT_DIVIDES_SUBSET; FINITE_DIVISORS; SING_SUBSET; DIVIDES_REFL]);;

let CYCLO_POS = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= n ==> 1 <= cyclo a b n`,
  ASM_SMT_TAC[CYCLO_DIVIDES; DIVIDES_ZERO; EXPDIFF_POS]);;

(* If prime p | cyclo a b n then p divides neither a nor b (uses coprime). *)
let PRIME_CYCLO_COPRIME = prove
 (`!p a b n. prime p /\ coprime(a,b) /\ b < a /\ 1 <= n /\ p divides (cyclo a b n)
        ==> ~(p divides a) /\ ~(p divides b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[CYCLO_EXPDIFF_NODIV; coprime; PRIME_1; DIVIDES_TRANS; CYCLO_DIVIDES]);;

(* Proper-divisor product is nonzero. *)
let CYCLO_PROPER_PRODUCT_NZ = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= n
      ==> ~(nproduct {d | d divides n /\ ~(d = n)} (\d. cyclo a b d) = 0)`,
  ASM_SMT_TAC[NPRODUCT_EQ_0; FINITE_PROPER_DIVISORS; DIVIDES_ZERO;
    CYCLO_POS]);;

(* Valuation split: index p (cyclo n) + index p (proper prod) = index p (a^n-b^n). *)
let CYCLO_INDEX_SPLIT = prove
 (`!p a b n. coprime(a,b) /\ prime p /\ b < a /\ 1 <= n /\ p divides (cyclo a b n)
      ==> index p (cyclo a b n) +
          index p (nproduct {d | d divides n /\ ~(d = n)} (\d. cyclo a b d)) =
          index p (a EXP n - b EXP n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CYCLO_PRODUCT) THEN ASM_SIMP_TAC[DIVISORS_SPLIT; NPRODUCT_CLAUSES; IN_ELIM_THM;
    FINITE_PROPER_DIVISORS] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(GSYM INDEX_MUL) THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[CYCLO_POS];
    ASM_SIMP_TAC[CYCLO_PROPER_PRODUCT_NZ]]);;

(* n DIV d divides n, and index monotone under divides. *)
let DIV_DIVIDES_SELF = prove
 (`!n d. 1 <= n /\ d divides n ==> (n DIV d) divides n`,
  ASM_SMT_TAC[divides; DIVIDES_DIV_MULT]);;

let INDEX_MONO_DIVIDES = prove
 (`!p m n. prime p /\ m divides n /\ 1 <= n ==> index p m <= index p n`,
  ASM_SMT_TAC[DIVIDES_INDEX]);;

(* Q(d) = a^d - b^d divides the proper-divisor product of n, for d | n, d < n. *)
let EXPDIFF_DIVIDES_PROPER_PRODUCT = prove
 (`!a b d n. coprime(a,b) /\ b < a /\ 1 <= d /\ d divides n /\ d < n
      ==> (a EXP d - b EXP d) divides
          nproduct {e | e divides n /\ ~(e = n)} (\e. cyclo a b e)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM CYCLO_PRODUCT] THEN
  ASM_SMT_TAC[NPRODUCT_DIVIDES_SUBSET; FINITE_PROPER_DIVISORS; DIVIDES_TRANS;
    DIVIDES_LE]);;

(* The bound common to the odd and the 2-adic case: if the valuation of       *)
(* a^n - b^n is that of a^d - b^d plus that of n/d for a proper divisor d of  *)
(* n, then p divides cyclo a b n at most as often as it divides n.            *)
let CYCLO_INDEX_BOUND_GEN = prove
 (`!p a b d n. prime p /\ coprime(a,b) /\ b < a /\ p divides (cyclo a b n) /\
               1 <= d /\ d divides n /\ d < n /\
               index p (a EXP n - b EXP n) =
               index p (a EXP d - b EXP d) + index p (n DIV d)
        ==> index p (cyclo a b n) <= index p n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL CYCLO_INDEX_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = nproduct {e | e divides n /\ ~(e = n)} (\e. cyclo a b e)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `index p (a EXP d - b EXP d) <= index p P` ASSUME_TAC THENL
   [MATCH_MP_TAC INDEX_MONO_DIVIDES THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN ASM_SIMP_TAC[EXPDIFF_DIVIDES_PROPER_PRODUCT];
      EXPAND_TAC "P" THEN
      MP_TAC(SPEC_ALL CYCLO_PROPER_PRODUCT_NZ) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p (n DIV d) <= index p n` ASSUME_TAC THENL
   [MATCH_MP_TAC INDEX_MONO_DIVIDES THEN ASM_SIMP_TAC[DIV_DIVIDES_SELF];
    ALL_TAC] THEN
  ASM_ARITH_TAC);;

(* KEY CLASSIFICATION.  For an odd prime p | cyclo a b n that is NON-primitive *)
(* (there is a proper divisor d | n, d < n, with p | a^d - b^d, i.e. the       *)
(* multiplicative order of a*b^{-1} mod p is d < n), the p-adic valuation of   *)
(* cyclo a b n is bounded by that of n; in particular p | n.  This is exactly  *)
(* the counting input for the Birkhoff-Vandiver argument. *)
let CYCLO_NONPRIM_INDEX_BOUND = prove
 (`!p a b d n. prime p /\ 3 <= p /\ coprime(a,b) /\ b < a /\
               p divides (cyclo a b n) /\
               1 <= d /\ d divides n /\ d < n /\ p divides (a EXP d - b EXP d)
        ==> index p (cyclo a b n) <= index p n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CYCLO_INDEX_BOUND_GEN THEN
  EXISTS_TAC `d:num` THEN ASM_SMT_TAC[NONPRIMITIVE_VALUATION]);;

(* p | x when v_p(x) >= 1. *)
let INDEX_GE_1_DIVIDES = prove
 (`!p n. 1 <= index p n ==> p divides n`,
  ASM_SMT_TAC[PRIMEPOW_DIVIDES_INDEX]);;

(* A prime dividing cyclo a b n is either a primitive divisor of a^n - b^n,   *)
(* or the multiplicative order d = ord_p(a b^{-1}) is a proper divisor of n    *)
(* with p | a^d - b^d.  (The base order e of CYCLO_ORDER_SETUP: e = n or e < n.) *)
let CYCLO_PRIME_ORDER_DICHOTOMY = prove
 (`!p a b n. prime p /\ coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n /\
             p divides (cyclo a b n)
      ==> primitive_divisor p a b n \/
          (?d. 1 <= d /\ d divides n /\ d < n /\ p divides (a EXP d - b EXP d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CYCLO_ORDER_SETUP) THEN ASM_SMT_TAC[PRIME_DIVPROD_EQ; CYCLO_DIVIDES;
    DIVIDES_TRANS; primitive_divisor; DIVIDES_LE; PRIME_CYCLO_COPRIME]);;

(* Combining the dichotomy with the valuation bound: an ODD prime factor of   *)
(* cyclo a b n is a primitive divisor unless its cyclo-valuation is <= its     *)
(* valuation in n. *)
let CYCLO_ODD_PRIME_PRIMITIVE_OR_BOUND = prove
 (`!p a b n. prime p /\ 3 <= p /\ coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n /\
             p divides (cyclo a b n)
      ==> primitive_divisor p a b n \/ index p (cyclo a b n) <= index p n`,
  ASM_SMT_TAC[CYCLO_PRIME_ORDER_DICHOTOMY; CYCLO_NONPRIM_INDEX_BOUND]);;

(* MASTER REDUCTION.  If cyclo a b n does NOT divide n (its "excess" prime is  *)
(* forced to be odd by the p=2 valuation bound), then a^n - b^n has a          *)
(* primitive divisor.  This is the heart of the general case:                *)
(* it converts the two remaining analytic facts (a size bound giving           *)
(* n < cyclo a b n, and the p=2 valuation bound) into Zsigmondy for n >= 3.    *)
let CYCLO_PRIMITIVE_FROM_NONDIV = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n /\
           ~(cyclo a b n divides n) /\
           (2 divides (cyclo a b n) ==> index 2 (cyclo a b n) <= index 2 n)
      ==> ?p. primitive_divisor p a b n`,
  ASM_SMT_TAC[CYCLO_POS; DIVIDES_INDEX; PRIME_GE_2; INDEX_GE_1_DIVIDES;
    CYCLO_ODD_PRIME_PRIMITIVE_OR_BOUND]);;

(* ========================================================================= *)
(* GENERAL CASE n >= 3.                                                        *)
(*                                                                            *)
(* Reduced (above) to the master reduction CYCLO_PRIMITIVE_FROM_NONDIV,      *)
(* i.e. to showing that cyclo a b n does not divide n.  Since a proper       *)
(* divisor is <= n, it suffices that  n < cyclo a b n  (the SIZE             *)
(* bound), together with the p=2 valuation bound.  These two facts are:      *)
(*                                                                            *)
(*   CYCLO_SIZE_GT  : n < cyclo a b n  for n >= 3 except (a,b,n) = (2,1,6).    *)
(*       (Classical size bound  Phi_n(a,b) >= (a-b)^phi(n) > n; the exception   *)
(*        (2,1,6) is exactly cyclo 2 1 6 = 3 <= 6, forcing the sole failure.)   *)
(*   CYCLO_INDEX2_BOUND : index 2 (cyclo a b n) <= index 2 n  (the p=2 case of  *)
(*       lifting-the-exponent, which LTE_ODD -- built above for              *)
(*       odd p -- does not cover).                                             *)
(* ========================================================================= *)

(* ========================================================================= *)
(* SIZE BOUND infrastructure (K1-K5): the complex cyclotomic value + Lemma 7  *)
(* + phi-growth. Requires the complex/transcendentals stack                  *)
(* (COMPLEX_ROOTS_UNITY etc).                                                *)
(* ========================================================================= *)


(* A polynomial sum_(k<=n) a(k) x^k times the linear factor x - w, with the *)
(* coefficients (if k = 0 then 0 else a(k - 1)) - w a(k) of the product.    *)
let VSUM_MUL_LINEAR_FACTOR = prove
 (`!n (a:num->complex) w x.
        a(SUC n) = Cx(&0)
        ==> (x - w) * vsum (0..n) (\k. a k * x pow k) =
            vsum (0..SUC n)
             (\k. ((if k = 0 then Cx(&0) else a(k - 1)) - w * a k) *
                  x pow k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. vsum (0..m) (\k. (if k = 0 then Cx(&0) else a(k - 1)) * x pow k) +
        a m * x pow (SUC m) =
        x * vsum (0..m) (\k. a k * x pow k)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THENL
     [REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
      FIRST_X_ASSUM(MP_TAC o SYM) THEN REWRITE_TAC[complex_pow] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB; FINITE_NUMSEG] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [VSUM_CLAUSES_NUMSEG] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [VSUM_CLAUSES_NUMSEG] THEN
  REWRITE_TAC[LE_0; NOT_SUC; SUC_SUB1] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
    GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; COMPLEX_MUL_ASSOC]);;

(* K0: a product of linear factors prod_{z in s}(w - z) is a                 *)
(* monic polynomial of degree CARD s. This is the foundational plumbing.       *)
let PROD_LINEAR_MONIC = prove
 (`!s:complex->bool. FINITE s
   ==> ?c. (!w. cproduct s (\z. w - z) = vsum(0..CARD s) (\i. c i * w pow i)) /\
           c(CARD s) = Cx(&1)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [EXISTS_TAC `\i:num. Cx(&1)` THEN
    REWRITE_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES; VSUM_SING_NUMSEG; complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES] THEN
  ABBREV_TAC `k = CARD(s:complex->bool)` THEN
  ABBREV_TAC `a = \i. if i <= k then (c:num->complex) i else Cx(&0)` THEN
  EXISTS_TAC `\i. (if i = 0 then Cx(&0) else (a:num->complex)(i - 1)) - x * a i` THEN
  SUBGOAL_THEN `(a:num->complex)(SUC k) = Cx(&0) /\ a k = Cx(&1) /\
                !w. vsum(0..k) (\i. c i * w pow i) = vsum(0..k) (\i. a i * w pow i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ_NUMSEG];
    ASM_SIMP_TAC[VSUM_MUL_LINEAR_FACTOR; NOT_SUC; SUC_SUB1; COMPLEX_MUL_RZERO;
                 COMPLEX_SUB_RZERO]]);;

(* -------- helper: x^n - 1 as an explicit vsum polynomial ----------------- *)
let POLY_XN_MINUS_1 = prove
 (`!z:complex n. 1 <= n ==>
     vsum(0..n) (\i. (if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)) * z pow i) =
     z pow n - Cx(&1)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES_RIGHT; ARITH_RULE `1 <= n ==> 0 < n`; LE_0] THEN
  SUBGOAL_THEN
   `vsum(0..n-1) (\i. (if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)) * z pow i) = --Cx(&1)`
   SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[COMPLEX_MUL_LID] THEN CONV_TAC COMPLEX_RING] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_RID] THEN
  SUBGOAL_THEN
   `vsum (0 + 1..n - 1) (\i. (if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)) * z pow i) = Cx(&0)`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    ASM_SMT_TAC[IN_NUMSEG; COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
    CONV_TAC COMPLEX_RING]);;

(* -------- K1 helper: top term of a difference poly ----------------------- *)
(* If c n = e n then the degree-n term of the difference poly vanishes, so the *)
(* poly-value over 0..n equals that over 0..n-1.                               *)
let TOPDROP = prove
 (`!c e:num->complex. !n:num. ~(n = 0) /\ c n = e n ==>
     !z:complex. vsum(0..n)(\i. (c i - e i) * z pow i) =
                 vsum(0..n-1)(\i. (c i - e i) * z pow i)`,
  ASM_SMT_TAC[VSUM_CLAUSES_RIGHT; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]);;

(* -------- K1 helper: coefficient uniqueness ------------------------------ *)
(* Two coefficient functions c,e on 0..n whose polynomials agree on a set s of *)
(* cardinality n, and share the top coefficient (c n = e n), must have all     *)
(* their coefficients equal on 0..n.  Proof: the difference poly has effective  *)
(* degree <= n-1 (top coeff cancels) yet vanishes on the n-element s, so by     *)
(* COMPLEX_POLYFUN_ROOTBOUND all its coefficients up to n-1 vanish.             *)
let COEFF_UNIQUE_ROOTS = prove
 (`!c e:num->complex. !s:complex->bool. !n:num.
      FINITE s /\ CARD s = n /\
      (!z. z IN s ==> vsum(0..n)(\i. c i * z pow i) = vsum(0..n)(\i. e i * z pow i)) /\
      c n = e n
      ==> (!i. i IN 0..n ==> c i - e i = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_SMT_TAC[IN_NUMSEG; COMPLEX_SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:complex. z IN s ==> vsum(0..n)(\i:num. (c i - e i) * z pow i) = Cx(&0)`
   ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB_NUMSEG; COMPLEX_SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:complex. z IN s ==> vsum(0..n-1)(\i:num. (c i - e i) * z pow i) = Cx(&0)`
   ASSUME_TAC THENL [ASM_MESON_TAC[TOPDROP]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i IN 0..n-1 ==> c i - e i = Cx(&0)` ASSUME_TAC THENL
   [ASM_CASES_TAC `!i:num. i IN 0..n-1 ==> (\i:num. (c:num->complex) i - e i) i = Cx(&0)` THENL
     [POP_ASSUM MP_TAC THEN REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`n-1`; `\i:num. (c:num->complex) i - e i`]
                  COMPLEX_POLYFUN_ROOTBOUND) THEN
    ASM_SMT_TAC[CARD_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_SUB_0; TOPDROP; IN_NUMSEG]);;

(* ===== K1: the roots-of-unity product factorization ====================== *)
(* prod_{z : z^n = 1} (w - z) = w^n - 1.  From PROD_LINEAR_MONIC (LHS is a monic *)
(* degree-n poly with CARD roots = n), POLY_XN_MINUS_1 (RHS is the explicit     *)
(* poly), and COEFF_UNIQUE_ROOTS: both polys agree on the n roots (each LHS     *)
(* factor vanishes, each RHS value is z^n-1 = 0) and share the top coeff = 1.   *)
let ROOTS_UNITY_PRODUCT = prove
 (`!n:num w:complex. 1 <= n ==>
      cproduct {z | z pow n = Cx(&1)} (\z. w - z) = w pow n - Cx(&1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {z:complex | z pow n = Cx(&1)}` THEN
  SUBGOAL_THEN `!z:complex. z IN s <=> z pow n = Cx(&1)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:complex->bool) /\ CARD(s:complex->bool) = n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_COMPLEX_ROOTS_UNITY; CARD_COMPLEX_ROOTS_UNITY];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL PROD_LINEAR_MONIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[GSYM POLY_XN_MINUS_1] THEN
  MP_TAC(ISPECL [`c:num->complex`;
                 `\i:num. if i = n then Cx(&1) else if i = 0 then --Cx(&1) else Cx(&0)`;
                 `s:complex->bool`; `n:num`] COEFF_UNIQUE_ROOTS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_EQ_0; COMPLEX_SUB_REFL; POLY_XN_MINUS_1];
    ASM_SIMP_TAC[COMPLEX_SUB_0]]);;

(* ========================================================================= *)
(* K2: partition the n-th roots of unity by multiplicative order.            *)
(*                                                                            *)
(*   corder z    = least e>=1 with z^e = 1 (the multiplicative order).         *)
(*                                                                            *)
(* The set of n-th roots of unity is the disjoint union over d dividing      *)
(* n of the primitive-d-root fibers of corder, since every n-th root has a     *)
(* unique multiplicative order dividing n.                                     *)
(* ========================================================================= *)

let corder = new_definition
  `corder (z:complex) = minimal e. 1 <= e /\ z pow e = Cx(&1)`;;

(* -- corder is a genuine period, and it is minimal ------------------------- *)
let CORDER_ROOT = prove
 (`!z:complex n. 1 <= n /\ z pow n = Cx(&1)
    ==> 1 <= corder z /\ z pow (corder z) = Cx(&1) /\
        (!e. 1 <= e /\ e < corder z ==> ~(z pow e = Cx(&1)))`,
  ASM_SMT_TAC[corder; MINIMAL]);;

(* -- z^d = 1 with d | n forces z^n = 1 ------------------------------------- *)
let COMPLEX_POW_DIVIDES_ONE = prove
 (`!z:complex d n. d divides n /\ z pow d = Cx(&1) ==> z pow n = Cx(&1)`,
  ASM_SMT_TAC[divides; COMPLEX_POW_POW; COMPLEX_POW_ONE]);;

(* -- the order of any n-th root of unity divides n ------------------------- *)
let CORDER_DIVIDES = prove
 (`!z:complex n. 1 <= n /\ z pow n = Cx(&1) ==> (corder z) divides n`,
  ASM_SMT_TAC[CORDER_ROOT; DIVIDES_MOD; COMPLEX_POW_ADD; COMPLEX_MUL_LID; COMPLEX_POW_POW;
    COMPLEX_POW_ONE]);;

(* -- for d | n the corder-fiber over d equals the primitive-d-root set ----- *)
let FIBER_EQ_CYCLO_C_SET = prove
 (`!n:num d:num. 1 <= n /\ d divides n
    ==> {z:complex | z pow n = Cx(&1) /\ corder z = d} =
        {z:complex | z pow d = Cx(&1) /\ (!e. 1 <= e /\ e < d ==> ~(z pow e = Cx(&1)))}`,
  ASM_SMT_TAC[DIVIDES_ZERO; CORDER_ROOT; COMPLEX_POW_DIVIDES_ONE]);;

(* -- corder maps the n-th roots into the divisors of n --------------------- *)
let IMAGE_CORDER_SUBSET = prove
 (`!n:num. 1 <= n
    ==> IMAGE corder {z:complex | z pow n = Cx(&1)} SUBSET {d | d divides n}`,
  ASM_SMT_TAC[IN_IMAGE; CORDER_DIVIDES]);;

(* ========================================================================= *)
(* K3: bridge the NAT cyclo a b n to the homogenized complex cyclotomic      *)
(* product over the primitive n-th roots.                                    *)
(*                                                                            *)
(*   MAIN K3 = CYCLO_NAT_EQ_COMPLEX:                                          *)
(*     coprime(a,b) and b<a and 1<=b and 1<=n imply                           *)
(*       Cx of nat cyclo a b n = cproduct over the primitive n-th roots z of  *)
(*       (Cx a - z times Cx b).                                               *)
(*                                                                            *)
(* NOTE: K1 and K2 above are self-contained; only K3 needs the nat cyclo,    *)
(* CYCLO_FULL_PRODUCT and CYCLO_POS.                                         *)
(*                                                                            *)
(* Proof strategy: both sides, as functions of n, have divisor product        *)
(* a to the n minus b to the n over the complex numbers.  For the nat side    *)
(* this is CYCLO_FULL_PRODUCT pushed through Cx; for the complex side it is    *)
(* the homogenized K2 (HOMOG_DIVISOR_PRODUCT).  A strong induction on n        *)
(* (FACTOR_FROM_DIVPROD) matches the top factor, dividing out the nonzero     *)
(* proper-divisor product.                                                    *)
(* ========================================================================= *)

(* -- scaling: cproduct of (c times f x) = c pow CARD s times cproduct of f - *)
let CPRODUCT_LMUL_CONST = prove
 (`!c:complex f:complex->complex s:complex->bool. FINITE s ==> cproduct s (\x. c * f x) = c pow (CARD s) * cproduct s f`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES; complex_pow; COMPLEX_MUL_LID] THEN
  REPEAT STRIP_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* -- homogeneous K1: cproduct over z pow n = 1 of (A - z B) = A pow n - B    *)
(* pow n (B nonzero).  From ROOTS_UNITY_PRODUCT via A - z B = B times (A/B-z)  *)
(* and CPRODUCT_LMUL_CONST (CARD of the n-th roots = n).                       *)
let HOMOG_ROOTS_PRODUCT = prove
 (`!A B n:num. ~(B = Cx(&0)) /\ 1 <= n
    ==> cproduct {z:complex | z pow n = Cx(&1)} (\z. A - z * B) = A pow n - B pow n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {z:complex | z pow n = Cx(&1)}` THEN
  SUBGOAL_THEN `FINITE(s:complex->bool) /\ CARD(s:complex->bool) = n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_COMPLEX_ROOTS_UNITY; CARD_COMPLEX_ROOTS_UNITY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. A - z * B = B * (A / B - z)` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN UNDISCH_TAC `~(B = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_LMUL_CONST] THEN
  MP_TAC(ISPECL [`n:num`; `A / B:complex`] ROOTS_UNITY_PRODUCT) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "s" THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_POW_DIV] THEN
  SUBGOAL_THEN `~(B pow n = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* -- homogeneous K2: divisor product of the prim-d-root products of          *)
(* (A - z B) equals A pow n - B pow n.  By the partition of K2: the product  *)
(* over the n-th roots (the homogeneous K1, HOMOG_ROOTS_PRODUCT) is the      *)
(* product over IMAGE corder of the fiber products (CPRODUCT_IMAGE_GEN), and *)
(* the index set extends up to all divisors of n, the extra fibers being     *)
(* empty with factor 1 (CPRODUCT_SUPERSET).                                  *)
let HOMOG_DIVISOR_PRODUCT = prove
 (`!A B n:num. ~(B = Cx(&0)) /\ 1 <= n
    ==> cproduct {d | d divides n}
          (\d. cproduct {z:complex | z pow d = Cx(&1) /\ (!e. 1 <= e /\ e < d ==> ~(z pow e = Cx(&1)))}
                        (\z. A - z * B)) =
        A pow n - B pow n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {z:complex | z pow n = Cx(&1)}` THEN
  SUBGOAL_THEN `FINITE(s:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM HOMOG_ROOTS_PRODUCT] THEN
  GEN_REWRITE_TAC RAND_CONV
   [MATCH_MP (ISPECL [`corder`; `\z:complex. A - z * B`; `s:complex->bool`] CPRODUCT_IMAGE_GEN)
             (ASSUME `FINITE(s:complex->bool)`)] THEN
  TRANS_TAC EQ_TRANS
   `cproduct {d:num | d divides n}
             (\d. cproduct {z:complex | z IN s /\ corder z = d} (\z. A - z * B))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM FIBER_EQ_CYCLO_C_SET] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM];
    MP_TAC(ISPECL
     [`\d:num. cproduct {z:complex | z IN s /\ corder z = d} (\z. A - z * B)`;
      `IMAGE corder (s:complex->bool)`;
      `{d:num | d divides n}`] CPRODUCT_SUPERSET) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "s" THEN MATCH_MP_TAC IMAGE_CORDER_SUBSET THEN ASM_SIMP_TAC[];
        X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `{z:complex | z IN s /\ corder z = d} = {}` SUBST1_TAC THENL
         [ASM_SMT_TAC[];
          REWRITE_TAC[CPRODUCT_CLAUSES]]];
      DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN REFL_TAC]]);;

(* -- push Cx . & through a nat product ------------------------------------- *)
let CX_NAT_NPRODUCT = prove
 (`!(f:num->num) (s:num->bool). FINITE s ==> Cx(&(nproduct s f)) = cproduct s (\x. Cx(&(f x)))`,
  ASM_SMT_TAC[REAL_OF_NUM_NPRODUCT; CX_PRODUCT]);;

(* -- nat-side divisor product, pushed to the complex numbers --------------- *)
(* Cx of the nat divisor product of cyclo a b d over d dividing n (which by   *)
(* CYCLO_FULL_PRODUCT is a to the n minus b to the n) equals Cx a pow n minus  *)
(* Cx b pow n (b<a so b to the n < a to the n; the nat subtraction is genuine).*)
let CYCLO_CX_DIVISOR_PRODUCT = prove
 (`!a b n:num. coprime(a,b) /\ b < a /\ 1 <= n
    ==> cproduct {d | d divides n} (\d. Cx(&(cyclo a b d))) = Cx(&a) pow n - Cx(&b) pow n`,
  ASM_SMT_TAC[FINITE_DIVISORS; CYCLO_FULL_PRODUCT; CX_NAT_NPRODUCT; LT_IMP_LE; EXP_MONO_LT;
    REAL_OF_NUM_SUB; CX_SUB; CX_POW; REAL_OF_NUM_POW]);;

(* -- divisor set = n INSERT the proper divisors of n  (for 1<=n) ----------- *)
(* -- if two functions have the SAME divisor product over d dividing m, for   *)
(*    every m>=1, and one is everywhere nonzero, they AGREE (strong induction).*)
let FACTOR_FROM_DIVPROD = prove
 (`!f g:num->complex.
      (!m. 1 <= m ==> cproduct {d | d divides m} f = cproduct {d | d divides m} g) /\
      (!d. 1 <= d ==> ~(f d = Cx(&0)))
      ==> (!n. 1 <= n ==> f n = g n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq") ASSUME_TAC) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "eq" (MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[DIVISORS_SPLIT; CPRODUCT_CLAUSES; FINITE_PROPER_DIVISORS; IN_ELIM_THM] THEN
  SUBGOAL_THEN `!d. d IN {d | d divides n /\ ~(d = n)} ==> 1 <= d /\ d < n` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_LE_STRONG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct {d | d divides n /\ ~(d = n)} (g:num->complex) =
    cproduct {d | d divides n /\ ~(d = n)} f` SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(cproduct {d | d divides n /\ ~(d = n)} (f:num->complex) = Cx(&0))`
  MP_TAC THENL
   [ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_PROPER_DIVISORS] THEN ASM_MESON_TAC[];
    CONV_TAC COMPLEX_FIELD]);;

(* ===== K3 MAIN: the nat/complex bridge (homogenized cyclotomic identity) === *)
let CYCLO_NAT_EQ_COMPLEX = prove
 (`!a b n:num. coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n
     ==> Cx(&(cyclo a b n)) =
         cproduct {z:complex | z pow n = Cx(&1) /\ (!e. 1<=e/\e<n ==> ~(z pow e = Cx(&1)))}
                  (\z. Cx(&a) - z * Cx(&b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\d:num. Cx(&(cyclo a b d))`;
    `\d:num. cproduct {z:complex | z pow d = Cx(&1) /\ (!e. 1<=e/\e<d ==> ~(z pow e = Cx(&1)))}
                      (\z. Cx(&a) - z * Cx(&b))`] FACTOR_FROM_DIVPROD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CYCLO_CX_DIVISOR_PRODUCT] THEN
      ASM_SMT_TAC[HOMOG_DIVISOR_PRODUCT; CX_INJ];
      ASM_SMT_TAC[CX_INJ; CYCLO_POS]];
    ASM_SMT_TAC[]]);;

(* ========================================================================= *)
(* K4: LEMMA 7, the modulus bound.                                           *)
(*                                                                            *)
(*   MAIN K4 = CYCLO_LOWER_STRICT (strict form, for the endgame):            *)
(*     coprime(a,b) and b<a and 1<=b and 3<=n imply                          *)
(*       (a - b) EXP (phi n) < cyclo a b n.                                   *)
(*                                                                            *)
(* Proof: from K3 (CYCLO_NAT_EQ_COMPLEX), Cx of nat cyclo a b n equals the    *)
(* cproduct over the primitive n-th roots z of (Cx a minus z times Cx b).     *)
(* Take complex norms: the nat cyclo (a positive real) equals the real        *)
(* product over the primitive roots of norm(Cx a minus z Cx b).  Each         *)
(* primitive root has norm one (ROOT_UNITY_NORM_1), so by the reverse         *)
(* triangle inequality each factor is at least a minus b (FACTOR_LOWER).      *)
(* The number of primitive n-th roots is phi n (CARD_PRIM_ROOTS, from the     *)
(* cexp enumeration and PHI_ALT).  So the product is at least (a-b) to the    *)
(* power phi n (PRODUCT_LE plus PRODUCT_CONST).  For 3<=n every primitive     *)
(* root has real part below one (PRIM_RE_LT_1: it is not equal to one), so    *)
(* by the strict reverse triangle (FACTOR_STRICT) at least one factor         *)
(* strictly exceeds a minus b, giving the strict bound (PRODUCT_DELETE at any *)
(* one primitive root plus LT_MUL2_MIX).                                      *)
(* ========================================================================= *)

(* -- any n-th root of unity has norm one ----------------------------------- *)
let ROOT_UNITY_NORM_1 = prove
 (`!z:complex n. 1 <= n /\ z pow n = Cx(&1) ==> norm z = &1`,
  ASM_SMT_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_POW_EQ_1_IMP; NORM_POS_LE]);;

(* -- reverse triangle: each factor is at least a minus b ------------------- *)
let FACTOR_LOWER = prove
 (`!a b:num z:complex. norm z = &1 /\ b < a
     ==> &a - &b <= norm(Cx(&a) - z * Cx(&b))`,
  ASM_SMT_TAC[NORM_TRIANGLE_SUB; COMPLEX_NORM_MUL; COMPLEX_NORM_CX]);;

(* -- z to the e where z = cexp(2 pi ii j over n): root iff n divides j e ---- *)
let POW_ROOT_UNITY = prove
 (`!n j e:num. ~(n = 0)
    ==> (cexp(Cx(&2) * Cx pi * ii * Cx(&j / &n)) pow e = Cx(&1) <=> n divides (j * e))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cexp(Cx(&2) * Cx pi * ii * Cx(&j / &n)) pow e =
                cexp(Cx(&2) * Cx pi * ii * Cx(&(j * e) / &n))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_MUL; CX_DIV; GSYM REAL_OF_NUM_MUL] THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ_1]]);;

(* -- the primitive n-th roots are the cexp(2 pi ii j over n), gcd(j,n)=1 ---- *)
let PRIM_ROOTS_IMAGE = prove
 (`!n:num. 1 <= n ==>
     {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} =
     IMAGE (\j. cexp(Cx(&2) * Cx pi * ii * Cx(&j / &n))) {j | j < n /\ coprime(j,n)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
  EQ_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPEC `n:num` COMPLEX_ROOTS_UNITY) THEN ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[COPRIME_PRIME_EQ] THEN GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL DIV_PROD_LEMMA) THEN
    ASM_SMT_TAC[POW_ROOT_UNITY];
    ASM_SMT_TAC[POW_ROOT_UNITY; DIVIDES_RMUL; DIVIDES_REFL; COPRIME_SYM; COPRIME_DIVPROD;
      DIVIDES_LE]]);;

(* -- the count of primitive n-th roots is phi n ---------------------------- *)
let CARD_PRIM_ROOTS = prove
 (`!n:num. 1 <= n ==>
     CARD {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} = phi n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PRIM_ROOTS_IMAGE] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (\j. cexp(Cx(&2) * Cx pi * ii * Cx(&j / &n))) {j:num | j < n /\ coprime(j,n)}) =
    CARD {j:num | j < n /\ coprime(j,n)}` SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
      STRIP_TAC THEN
      MP_TAC(SPEC_ALL COMPLEX_ROOT_UNITY_EQ) THEN
      ASM_SMT_TAC[CONG_IMP_EQ];
      MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_NUMSEG_LT]];
    ALL_TAC] THEN
  REWRITE_TAC[PHI_ALT] THEN ASM_SMT_TAC[EXTENSION]);;

(* -- strict reverse triangle: real part below one gives a strict factor ---- *)
let SQ_LT = prove
 (`!x y:real. &0 <= x /\ &0 <= y /\ x pow 2 < y pow 2 ==> x < y`,
  ASM_SMT_TAC[REAL_LT_SQUARE_ABS]);;

let FACTOR_STRICT = prove
 (`!a b:num z:complex. norm z = &1 /\ Re z < &1 /\ 1 <= b /\ b < a
     ==> &a - &b < norm(Cx(&a) - z * Cx(&b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Re z pow 2 + Im z pow 2 = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SQNORM];
    ALL_TAC] THEN
  MATCH_MP_TAC SQ_LT THEN ASM_SIMP_TAC[NORM_POS_LE; REAL_SUB_LE; REAL_OF_NUM_LE; COMPLEX_SQNORM;
    RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX] THEN
  SUBGOAL_THEN
   `(&a - Re z * &b) pow 2 + (Im z * &b) pow 2 - (&a - &b) pow 2 =
    &2 * &a * &b * (&1 - Re z)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `Re z pow 2 + Im z pow 2 = &1`) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_MUL]);;

(* -- a primitive n-th root for 3<=n has real part strictly below one -------- *)
let PRIM_RE_LT_1 = prove
 (`!n:num z:complex. 3 <= n /\ z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))
     ==> Re z < &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(z:complex) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[ROOT_UNITY_NORM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((z:complex) = Cx(&1))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `Re z pow 2 + Im z pow 2 = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SQNORM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL COMPLEX_NORM_GE_RE_IM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `Re z = &1` THENL
   [UNDISCH_TAC `~((z:complex) = Cx(&1))` THEN
    ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN
    UNDISCH_TAC `Re z pow 2 + Im z pow 2 = &1` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_FIELD;
    ASM_REAL_ARITH_TAC]);;

(* -- mixed strict product monotonicity ------------------------------------- *)
let LT_MUL2_MIX = prove
 (`!p q r s:real. &0 <= p /\ p < q /\ &0 < r /\ r <= s ==> p * r < q * s`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LET_TRANS `p * s:real` THEN ASM_SMT_TAC[REAL_LE_LMUL;
    REAL_LT_RMUL]);;

(* The setting of the size bounds: the set P of the primitive n-th roots of    *)
(* unity is finite of size phi(n), its elements have norm 1, and the           *)
(* cyclotomic value is the product over P of the |a - z b|.                    *)
let CYCLO_NORM_PRODUCT = prove
 (`!a b n P. coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n /\
             P = {z | z pow n = Cx(&1) /\
                      (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))}
             ==> FINITE P /\ CARD P = phi n /\
                 (!z. z IN P ==> norm z = &1) /\
                 &(cyclo a b n) = product P (\z. norm(Cx(&a) - z * Cx(&b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `FINITE {z | z pow n = Cx(&1) /\
                (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{z:complex | z pow n = Cx(&1)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_COMPLEX_ROOTS_UNITY THEN ASM_ARITH_TAC; SET_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_PRIM_ROOTS; ROOT_UNITY_NORM_1; CYCLO_NAT_EQ_COMPLEX;
    COMPLEX_NORM_CX; NORM_CPRODUCT]);;

(* ===== K4 MAIN: the strict Lemma 7 lower bound (for 3<=n) ================ *)
let CYCLO_LOWER_STRICT = prove
 (`!a b n:num. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n
     ==> (a - b) EXP (phi n) < cyclo a b n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `P = {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))}` THEN
  MP_TAC(SPEC_ALL CYCLO_NORM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?z0:complex. z0 IN P` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MEMBER_NOT_EMPTY; CARD_CLAUSES; PHI_LOWERBOUND_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &a - &b /\ &1 <= &a - &b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SUB_LE; REAL_LE_SUB_LADD; REAL_OF_NUM_LE; REAL_OF_NUM_ADD] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
  GEN_REWRITE_TAC (LAND_CONV) [GSYM REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN `&(a - b) = &a - &b` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_SUB; LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(&a - &b) pow (phi n) = product P (\z:complex. &a - &b)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:complex. &a - &b`; `P:complex->bool`; `z0:complex`] PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM PRODUCT_DELETE] THEN
  MATCH_MP_TAC LT_MUL2_MIX THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FACTOR_STRICT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z0:complex) pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z0 pow e = Cx(&1)))`
      STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(z0:complex) IN P` THEN EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SMT_TAC[PRIM_RE_LT_1];
    ASM_SMT_TAC[PRODUCT_POS_LT; FINITE_DELETE];
    ASM_SMT_TAC[PRODUCT_LE; FINITE_DELETE; FACTOR_LOWER]]);;

(* ========================================================================= *)
(* K5: PHI GROWTH  n <= 2^phi(n)  for n<>6 (n>=1).  Needed for CYCLO_SIZE_GT.  *)
(* Proof: multiplicative decomposition n = 2^s * m (m odd).  Odd part via      *)
(* Euler (m | 2^phi(m)-1); 2-part via  s <= 2^(s-1); combine with phi mult.     *)
(* The single exception n=6 is dispatched separately in CYCLO_SIZE_GT.         *)
(* ========================================================================= *)

let LE_TWO_EXP_PRED = prove
 (`!a:num. a <= 2 EXP (a - 1) \/ a = 0`,
  INDUCT_TAC THEN REWRITE_TAC[] THEN DISJ1_TAC THEN
  POP_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
   [SIMP_TAC[ADD1; ADD_SUB] THEN
    ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SMT_TAC[EXP_ADD];
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUM_REDUCE_CONV]);;

let LE_EXP_PRED = prove
 (`!p:num. p <= 2 EXP (p - 1)`,
  MESON_TAC[LE_TWO_EXP_PRED; LE_0]);;

let SUM_LE_PROD = prove
 (`!x y:num. 2 <= x /\ 2 <= y ==> x + y <= x * y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x = (x - 2) + 2 /\ y = (y - 2) + 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* The multiplicative step shared by the phi-growth bounds: for coprime a, b  *)
(* the bounds d * a^j <= B^phi(a) and e * b^j <= B^phi(b) multiply up.        *)
let PHI_MULT_BOUND = prove
 (`!B c d e j a b.
        coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\ ~(B = 0) /\ c <= d * e /\
        d * a EXP j <= B EXP (phi a) /\ e * b EXP j <= B EXP (phi b)
        ==> c * (a * b) EXP j <= B EXP (phi(a * b))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PHI_MULTIPLICATIVE] THEN
  TRANS_TAC LE_TRANS `(d * a EXP j) * (e * b EXP j)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[MULT_EXP; LE_MULT_RCANCEL;
                    ARITH_RULE `(d * x) * (e * y) = (d * e) * x * y`];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `B EXP (phi a) * B EXP (phi b)` THEN
  ASM_SIMP_TAC[LE_MULT2; GSYM EXP_ADD; LE_EXP; SUM_LE_PROD]);;

let MULT_BOTH_PHI2 = prove
 (`!a b. coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\
         a <= 2 EXP (phi a) /\ b <= 2 EXP (phi b)
         ==> a * b <= 2 EXP (phi(a * b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `1`; `1`; `1`; `1`; `a:num`; `b:num`] PHI_MULT_BOUND) THEN
  ASM_REWRITE_TAC[ARITH; EXP_1; MULT_CLAUSES]);;

let LE_FROM_DIVIDES_PRED = prove
 (`!n m. n divides (m - 1) /\ 2 <= m ==> n <= m`,
  ASM_SMT_TAC[DIVIDES_LE]);;

let ODD_BOUND = prove
 (`!n. ODD n /\ 1 <= n ==> n <= 2 EXP (phi n)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 1` THENL [ASM_REWRITE_TAC[PHI_1; EXP_1] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= 2 EXP (phi n)` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `2 EXP 1` THEN
    REWRITE_TAC[LE_EXP; ARITH] THEN
    MP_TAC(SPEC `n:num` PHI_LOWERBOUND_1) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[LE_FROM_DIVIDES_PRED; CONG_IMP_DIVIDES_SUB; FERMAT_LITTLE; COPRIME_2]);;

let TWO_P_LE = prove
 (`!p. 5 <= p ==> 2 * p <= 2 EXP (p - 1)`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(5 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 4` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_SMT_TAC[EXP]);;

let EIGHT_P_LE = prove
 (`!p. 2 <= p ==> 8 * p <= 4 * (p * p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 * p <= p * p` MP_TAC THENL
   [ASM_SMT_TAC[LE_MULT_RCANCEL];
    ARITH_TAC]);;

let TWO_PSQ_LE_4P = prove
 (`!p. 3 <= p ==> 2 * p * p <= 4 EXP p`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(3 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 2` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_SMT_TAC[EXP; EIGHT_P_LE]);;

let TWO_PP_BASE = prove
 (`!p. 3 <= p ==> 2 * p EXP 2 <= 2 EXP (p * (p - 1))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `2 EXP (2 * p)` THEN ASM_SMT_TAC[EXP_MULT; TWO_PSQ_LE_4P;
    LE_EXP]);;

(* The induction shared by the prime-power bounds: c * (p^k)^j <= B^(p^(k-1) * (p-1)) *)
(* holds for every k >= k0 if it holds at k0 and p^j <= B^(p-1).              *)
let PRIMEPOW_EXP_BOUND_INDUCT = prove
 (`!B c j p k0.
        2 <= p /\ 1 <= k0 /\ p EXP j <= B EXP (p - 1) /\
        c * (p EXP k0) EXP j <= B EXP (p EXP (k0 - 1) * (p - 1))
        ==> !k. k0 <= k
                ==> c * (p EXP k) EXP j <= B EXP (p EXP (k - 1) * (p - 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `k0 = SUC k` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `k0 <= k` (ANTE_RES_THEN MP_TAC) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?m. k = SUC m` (CHOOSE_THEN SUBST1_TAC) THENL
   [EXISTS_TAC `k - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= p EXP m * (p - 1)` MP_TAC THENL
   [ASM_SIMP_TAC[LE_1; MULT_EQ_0; EXP_EQ_0;
                 ARITH_RULE `2 <= p ==> ~(p = 0) /\ ~(p - 1 = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p * p EXP m) * (p - 1) =
    p EXP m * (p - 1) + (p - 1) * (p EXP m * (p - 1))`
   (fun th -> REWRITE_TAC[SUC_SUB1; EXP; MULT_EXP; th]) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`p EXP m * (p - 1)`,`t:num`) THEN GEN_TAC THEN
  REWRITE_TAC[EXP_ADD; EXP_MULT] THEN
  UNDISCH_TAC `p EXP j <= B EXP (p - 1)` THEN
  MAP_EVERY SPEC_TAC
   [`B EXP (p - 1)`,`Q:num`; `p EXP j`,`P:num`; `p EXP m EXP j`,`W:num`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c * P * P * W = (c * P * W) * P` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `Q EXP 1` THEN
  ASM_REWRITE_TAC[EXP_1; LE_EXP] THEN ASM_ARITH_TAC);;

let TWO_PP_K2 = prove
 (`!p k. 3 <= p /\ 2 <= k ==> 2 * p EXP k <= 2 EXP (p EXP (k-1) * (p - 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `2`; `1`; `p:num`; `2`] PRIMEPOW_EXP_BOUND_INDUCT) THEN
  ASM_SIMP_TAC[EXP_1; LE_EXP_PRED; TWO_PP_BASE; ARITH;
               ARITH_RULE `3 <= p ==> 2 <= p`]);;

let PRIME_GE_4_5 = prove
 (`!p. prime p /\ 4 <= p ==> 5 <= p`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `p = 4` THENL
   [UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(LAND_CONV PRIME_CONV) THEN REWRITE_TAC[];
    ASM_ARITH_TAC]);;

let PRIMEPOW_STRONG_OR = prove
 (`!p k. prime p /\ 3 <= p /\ 1 <= k
         ==> 2 * p EXP k <= 2 EXP (phi(p EXP k)) \/ p EXP k = 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(p EXP k) = p EXP (k - 1) * (p - 1)` SUBST1_TAC THENL
   [ASM_SMT_TAC[PHI_PRIMEPOW; EXP]; ALL_TAC] THEN
  ASM_SMT_TAC[EXP; TWO_P_LE; PRIME_GE_4_5; TWO_PP_K2]);;

let PHI_GE_2_ODD = prove
 (`!m. ODD m /\ 1 < m ==> 2 <= phi m`,
  ASM_SMT_TAC[PHI_LOWERBOUND_2]);;

let MULT_STRONG = prove
 (`!a b. coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\
         2 * a <= 2 EXP (phi a) /\ b <= 2 EXP (phi b)
         ==> 2 * a * b <= 2 EXP (phi(a * b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `2`; `2`; `1`; `1`; `a:num`; `b:num`] PHI_MULT_BOUND) THEN
  ASM_REWRITE_TAC[ARITH; EXP_1; MULT_CLAUSES]);;

let MULT_STRONG2 = prove
 (`!a b. coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\
         a <= 2 EXP (phi a) /\ 2 * b <= 2 EXP (phi b)
         ==> 2 * a * b <= 2 EXP (phi(a * b))`,
  ASM_SMT_TAC[MULT_STRONG; COPRIME_SYM]);;

let CP_BRANCH = prove
 (`!a b.
     1 < a /\ 1 < b /\ coprime (a,b) /\
     (ODD a ==> 2 * a <= 2 EXP phi a \/ a = 3) /\
     (ODD b ==> 2 * b <= 2 EXP phi b \/ b = 3)
     ==> ODD (a * b) ==> 2 * a * b <= 2 EXP phi (a * b) \/ a * b = 3`,
  ASM_SMT_TAC[ODD_MULT; PHI_GE_2_ODD; ODD_BOUND; MULT_STRONG; MULT_STRONG2; COPRIME_REFL]);;

let PP_BRANCH = prove
 (`!p k. prime p /\ ~(k = 0) ==> ODD (p EXP k)
     ==> 2 * p EXP k <= 2 EXP phi (p EXP k) \/ p EXP k = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD (p EXP k)` THEN ASM_REWRITE_TAC[ODD_EXP; ARITH];
    ALL_TAC] THEN
  ASM_SMT_TAC[PRIME_GE_2; PRIMEPOW_STRONG_OR]);;

let ODD_STRONG = prove
 (`!n. 1 < n ==> (ODD n ==> 2 * n <= 2 EXP (phi n) \/ n = 3)`,
  MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN ASM_SIMP_TAC[CP_BRANCH; PP_BRANCH]);;

let POW2_BOUND = prove
 (`!s. 2 EXP s <= 2 EXP (phi(2 EXP s))`,
  ASM_SMT_TAC[EXP; PHI_PRIMEPOW; PRIME_2; LE_TWO_EXP_PRED]);;

let TWO_POW_PHI = prove
 (`!n. 3 <= n /\ ~(n = 6) ==> n <= 2 EXP (phi n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?s m. ODD m /\ n = 2 EXP s * m` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EVEN_ODD_DECOMPOSITION] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `1 <= m /\ ~(m = 2)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD; LE_1; NUM_REDUCE_CONV `ODD 2`]; ALL_TAC] THEN
  ASM_CASES_TAC `s = 0` THENL
   [ASM_SIMP_TAC[EXP; MULT_CLAUSES; ODD_BOUND]; ALL_TAC] THEN
  ASM_CASES_TAC `m = 1` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; POW2_BOUND]; ALL_TAC] THEN
  ASM_CASES_TAC `s = 1` THENL
   [ASM_REWRITE_TAC[EXP_1] THEN
    ASM_SMT_TAC[EXP_1; PHI_MULTIPLICATIVE; COPRIME_2; PHI_2; ODD_STRONG]; ALL_TAC] THEN
  ASM_SMT_TAC[MULT_BOTH_PHI2; COPRIME_LEXP; COPRIME_2; LE_EXP; PHI_LOWERBOUND_2; POW2_BOUND;
    ODD_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* EXACT SMALL CYCLOTOMIC VALUES and the n=6 size bound.  These dispatch the *)
(* n=6 subcase of CYCLO_SIZE_GT.                                             *)
(* ------------------------------------------------------------------------- *)

(* Robust concrete divisor-set helpers (avoid EXPAND_CASES_CONV fragility). *)
let DIV2 = prove(`!d. d divides 2 <=> d = 1 \/ d = 2`,
  MESON_TAC[PRIME_2; prime; DIVIDES_REFL; DIVIDES_1]);;

let DIV3 = prove(`!d. d divides 3 <=> d = 1 \/ d = 3`,
  MESON_TAC[EQT_ELIM(PRIME_CONV `prime 3`); prime; DIVIDES_REFL; DIVIDES_1]);;

let DIV6 = prove(`!d. d divides 6 <=> d = 1 \/ d = 2 \/ d = 3 \/ d = 6`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(MATCH_MP DIVIDES_LE th)) THEN
    REWRITE_TAC[ARITH_EQ; ARITH_RULE
     `d <= 6 <=> d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let PROPDIV2 = prove(`{d | d divides 2 /\ ~(d = 2)} = {1}`,
  REWRITE_TAC[EXTENSION;IN_ELIM_THM;IN_SING;DIV2] THEN ARITH_TAC);;
let PROPDIV3 = prove(`{d | d divides 3 /\ ~(d = 3)} = {1}`,
  REWRITE_TAC[EXTENSION;IN_ELIM_THM;IN_SING;DIV3] THEN ARITH_TAC);;
let PROPDIV6 = prove(`{d | d divides 6 /\ ~(d = 6)} = {1,2,3}`,
  REWRITE_TAC[EXTENSION;IN_ELIM_THM;IN_INSERT;NOT_IN_EMPTY;DIV6] THEN ARITH_TAC);;

(* Explicit low-degree difference-of-powers factorizations. *)
let A3_B3 = prove(`!a b:num. b <= a ==> a EXP 3 - b EXP 3 = (a - b) * (a EXP 2 + a * b + b EXP 2)`,
  ASM_SMT_TAC[LEFT_SUB_DISTRIB]);;

let A6_B6 = prove(`!a b:num. b <= a ==>
   a EXP 6 - b EXP 6 = (a - b) * (a + b) * (a EXP 2 + a * b + b EXP 2) * (a EXP 2 - a * b + b EXP 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  ASM_SIMP_TAC[ARITH_RULE `(b + k) - b = k`; EXP_2] THEN
  SUBGOAL_THEN `(b + k) EXP 6 = ((b+k)*(b+k)*(b+k))*((b+k)*(b+k)*(b+k))` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b EXP 6 = (b*b*b)*(b*b*b)` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_SUB_DISTRIB; LEFT_ADD_DISTRIB;RIGHT_ADD_DISTRIB] THEN
  ARITH_TAC);;

let NPRODUCT_INSERT_C = CONJUNCT2 NPRODUCT_CLAUSES;;

let NPROD123 = prove(`!f:num->num. nproduct {1,2,3} f = f 1 * f 2 * f 3`,
  ASM_SMT_TAC[NPRODUCT_INSERT_C; FINITE_INSERT; FINITE_EMPTY; NPRODUCT_SING]);;

(* cyclo a b 2 = a + b *)
let CYCLO_2 = prove
 (`!a b. coprime(a,b) /\ b < a ==> cyclo a b 2 = a + b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL[`a:num`;`b:num`;`2`]CYCLO_FULL_PRODUCT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= 2`] THEN
  SUBGOAL_THEN `{d | d divides 2} = 2 INSERT {d | d divides 2 /\ ~(d = 2)}` SUBST1_TAC THENL
   [MATCH_MP_TAC DIVISORS_SPLIT THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[PROPDIV2; NPRODUCT_CLAUSES; FINITE_SING; NPRODUCT_SING; CYCLO_1;
    A2_B2; EQ_MULT_LCANCEL]);;

(* cyclo a b 3 = a^2 + a*b + b^2 *)
let CYCLO_3 = prove
 (`!a b. coprime(a,b) /\ b < a ==> cyclo a b 3 = a EXP 2 + a * b + b EXP 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL[`a:num`;`b:num`;`3`]CYCLO_FULL_PRODUCT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= 3`] THEN
  SUBGOAL_THEN `{d | d divides 3} = 3 INSERT {d | d divides 3 /\ ~(d = 3)}` SUBST1_TAC THENL
   [MATCH_MP_TAC DIVISORS_SPLIT THEN ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[PROPDIV3; NPRODUCT_CLAUSES; FINITE_SING; IN_SING; ARITH_EQ; NPRODUCT_SING; CYCLO_1] THEN
  ASM_SMT_TAC[A3_B3; EQ_MULT_LCANCEL]);;

(* cyclo a b 6 = a^2 - a*b + b^2  (Phi_6 homogenized). *)
let CYCLO_6 = prove
 (`!a b. coprime(a,b) /\ b < a ==> cyclo a b 6 = a EXP 2 - a * b + b EXP 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL[`a:num`;`b:num`;`6`]CYCLO_FULL_PRODUCT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= 6`] THEN
  SUBGOAL_THEN `{d | d divides 6} = 6 INSERT {d | d divides 6 /\ ~(d = 6)}` SUBST1_TAC THENL
   [MATCH_MP_TAC DIVISORS_SPLIT THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[PROPDIV6] THEN
  MP_TAC(ISPECL[`6`;`\d. cyclo a b d`;`{1,2,3}`]NPRODUCT_INSERT_C) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NPROD123; CYCLO_1; CYCLO_2; CYCLO_3; A6_B6; LT_IMP_LE] THEN
  ABBREV_TAC `M = (a - b) * (a + b) * (a EXP 2 + a * b + b EXP 2)` THEN
  SUBGOAL_THEN `(a - b) * (a + b) * (a EXP 2 + a * b + b EXP 2) * (a EXP 2 - a * b + b EXP 2) =
                (a EXP 2 - a * b + b EXP 2) * M` SUBST1_TAC THENL
   [EXPAND_TAC "M" THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[MULT_SYM; MULT_EQ_0; EXP_2; ADD_EQ_0; EQ_MULT_LCANCEL]);;

(* n = 6 size bound: for a-b>=2,  6 < cyclo a b 6 = a(a-b)+b^2 >= 3*2+1 = 7. *)
let CYCLO_SIZE_N6 = prove
 (`!a b. coprime(a,b) /\ b < a /\ 1 <= b /\ 2 <= a - b ==> 6 < cyclo a b 6`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CYCLO_6] THEN
  SUBGOAL_THEN `6 <= a * (a - b)` MP_TAC THENL
   [TRANS_TAC LE_TRANS `3 * 2` THEN CONJ_TAC THENL
     [ARITH_TAC;
      MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  ASM_SMT_TAC[EXP_2; MULT_EQ_0]);;

let CYCLO_SIZE_CASEA = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n /\ ~(n = 6) /\ 2 <= a - b
      ==> n < cyclo a b n`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LET_TRANS `(a - b) EXP (phi n)` THEN ASM_SMT_TAC[LE_TRANS; TWO_POW_PHI; EXP_MONO_LE_IMP;
    CYCLO_LOWER_STRICT]);;


(* ========================================================================= *)
(* THE a - b = 1 BRANCH OF CYCLO_SIZE_GT (Michels Lemma 7, Case 3).           *)
(*                                                                            *)
(* For a - b = 1 the naive bound (a-b)^phi(n) = 1 is useless; we need the      *)
(* genuine analytic growth cyclo a b n ~ a^phi(n).  The core analytic input   *)
(* is  SUM_PRIM_RE_LE_1 :  sum over the primitive n-th roots of Re z  <= 1     *)
(* (this real-part sum equals the Moebius function mu(n) in {-1,0,1};        *)
(* we do it Moebius-free).                                                   *)
(*                                                                            *)
(* Route to SUM_PRIM_RE_LE_1 (all via the complex root-of-unity stack):        *)
(*   two reduction identities on the complex primitive-root vector-sum V(n):   *)
(*     PRIMSUM_SQ_ZERO  : p^2 | n  ==>  V(n) = 0            (coset grouping)    *)
(*     PRIMSUM_REDUCE   : p || n   ==>  V(n) = --V(n DIV p)  (CRT bijection)    *)
(*   PRIMSUM_NORM_LE_1  : norm(V(n)) <= 1   by strong induction on n           *)
(*   then Re z <= norm gives SUM_PRIM_RE_LE_1.                                 *)
(* Helper real-power lemmas RPOW_EXP / RPOW_SUM feed                         *)
(* CYCLO_21_SQ_LOWER (Chebyshev-style 3^s <= 1 + 4s convexity bound).          *)
(* ========================================================================= *)

(* b rpow y = exp (y * log b)   for b > 0. *)
let RPOW_EXP = prove
 (`!b y. &0 < b ==> b rpow y = exp(y * log b)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [rpow] THEN ASM_REWRITE_TAC[]);;

(* b rpow (sum s g) = product over s of (b rpow (g i)),  for b > 0, s finite. *)
let RPOW_SUM = prove
 (`!b:real s:A->bool g:A->real.
      &0 < b /\ FINITE s ==> b rpow (sum s g) = product s (\i. b rpow (g i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPOW_EXP; GSYM SUM_RMUL; REAL_EXP_SUM]);;

(* Geometric sum over the powers of a nontrivial p-th root of unity is 0. *)
let GEOM_ROOT_ZERO = prove
 (`!u:complex p:num. 1 <= p /\ u pow p = Cx(&1) /\ ~(u = Cx(&1))
      ==> vsum {j:num | j < p} (\j. u pow j) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[NUMSEG_LT] THEN
  REWRITE_TAC[VSUM_GP] THEN
  ASM_SMT_TAC[complex_pow; COMPLEX_SUB_REFL; complex_div; COMPLEX_MUL_LZERO]);;

(* Parametrization of the primitive-root vector-sum by coprime residues. *)
let PRIMSUM_PARAM = prove
 (`!n:num. 1 <= n ==>
     vsum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z. z) =
     vsum {j:num | j < n /\ coprime(j,n)} (\j. cexp(Cx(&2) * Cx pi * ii * Cx(&j / &n)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PRIM_ROOTS_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhs o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_NUMSEG_LT];
      REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
      STRIP_TAC THEN
      MP_TAC(SPEC_ALL COMPLEX_ROOT_UNITY_EQ) THEN
      ASM_SMT_TAC[CONG_IMP_EQ]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* Helper: w^(m*x+r) = w^r * (w^m)^x. *)
let POW_SPLIT_HELP = prove
 (`!w:complex m x r. w pow (m * x + r) = w pow r * (w pow m) pow x`,
  ASM_SMT_TAC[COMPLEX_POW_POW; COMPLEX_POW_ADD]);;

(* Coset-grouping core (shared by both reductions).  For p >= 1, m >= 1,       *)
(* n = p*m, and u = w^m a NONTRIVIAL p-th root, the sum of w^k over the         *)
(* residues k < n coprime to m is 0: partition by (k mod m); each coset        *)
(* {r, r+m, ..., r+(p-1)m} contributes  w^r * (sum_{i<p} u^i) = w^r * 0 = 0.    *)
let COSET_SUM_ZERO = prove
 (`!w:complex p m n:num.
      1 <= p /\ 1 <= m /\ n = p * m /\
      (w pow m) pow p = Cx(&1) /\ ~(w pow m = Cx(&1))
      ==> vsum {k:num | k < n /\ coprime(k,m)} (\k. w pow k) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `S = {k:num | k < n /\ coprime(k,m)}` THEN
  SUBGOAL_THEN `FINITE(S:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{k:num | k < n}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\k:num. k MOD m`; `(\k. w pow k):num->complex`; `S:num->bool`] VSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `r:num` THEN
  REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN(X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN
  SUBGOAL_THEN `(j0:num) < n /\ coprime(j0,m)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(j0:num) IN S` THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `{x:num | x IN S /\ x MOD m = r} = IMAGE (\i:num. m * i + r) {i | i < p}`
   SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:num` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [ASM_SMT_TAC[RDIV_LT_EQ];
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `m * (i + 1) <= m * p` MP_TAC THENL
         [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
          ASM_SMT_TAC[]];
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN
        REWRITE_TAC[NUMBER_RULE `coprime(m:num,m*i+r) <=> coprime(m,r)`] THEN
        ASM_MESON_TAC[COPRIME_SYM; COPRIME_LMOD];
        ASM_SMT_TAC[MOD_MULT_ADD]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_IMAGE; FINITE_NUMSEG_LT; EQ_ADD_RCANCEL; EQ_MULT_LCANCEL; o_DEF; POW_SPLIT_HELP;
    VSUM_COMPLEX_LMUL; COMPLEX_MUL_RZERO; GEOM_ROOT_ZERO]);;

(* The exponentials of the n-th roots of unity as powers of the first one.   *)
let ROOT_UNITY_CEXP_POW = prove
 (`!n x. cexp(Cx(&2) * Cx pi * ii * Cx(&x / &n)) =
        cexp(Cx(&2) * Cx pi * ii * Cx(inv(&n))) pow x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
  REWRITE_TAC[real_div; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* COSET_SUM_ZERO for w = exp(2 pi i / (p m)): then w^m = exp(2 pi i / p) is a *)
(* nontrivial p-th root of unity.                                             *)
let ROOT_UNITY_COSET_SUM = prove
 (`!p m. 2 <= p /\ 1 <= m
         ==> vsum {k | k < p * m /\ coprime(k,m)}
                  (\k. cexp(Cx(&2) * Cx pi * ii * Cx(inv(&(p * m)))) pow k) =
             Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COSET_SUM_ZERO THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> 1 <= p`] THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii * Cx(inv(&(p * m)))) pow m =
    cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &p))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `Cx(&m) * Cx(inv(&(p * m))) = Cx(&1 / &p)` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; CX_INJ; GSYM REAL_OF_NUM_MUL] THEN
      SUBGOAL_THEN `~(&p = &0) /\ ~(&m = &0)` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; CONV_TAC REAL_FIELD];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_ROOT_UNITY; COMPLEX_ROOT_UNITY_EQ_1; DIVIDES_LE]);;

(* REDUCTION 1:  p prime, p^2 | n  ==>  V(n) = 0.                              *)
(* Since p^2 | n, m = n/p has p | m, so coprime(-,n) = coprime(-,m); the whole *)
(* sum is then the coset sum COSET_SUM_ZERO with u = w^m = exp(2 pi i / p).     *)
let PRIMSUM_SQ_ZERO = prove
 (`!p n:num. prime p /\ (p * p) divides n /\ 1 <= n
     ==> vsum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z. z) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PRIMSUM_PARAM] THEN
  ABBREV_TAC `m = n DIV p` THEN
  SUBGOAL_THEN `n = p * m` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_DIV_MULT; DIVIDES_RMUL; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `!j:num. coprime(j,n) <=> coprime(j,m)` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN EQ_TAC THENL
     [ASM_SIMP_TAC[] THEN MESON_TAC[COPRIME_LMUL2];
      ASM_SMT_TAC[COPRIME_SYM; COPRIME_LMUL; COPRIME_DIVISORS; DIVIDES_REFL; DIVIDES_LMUL2_EQ]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ROOT_UNITY_CEXP_POW; ROOT_UNITY_COSET_SUM; PRIME_GE_2]);;

(* REDUCTION 2:  p prime, p || n  ==>  V(n) = --V(n/p).                        *)
(* n = p*m with coprime(p,m).  Split the coprime-to-n residues into those      *)
(* coprime to m (whole sum = 0 by COSET_SUM_ZERO) minus those coprime to m and *)
(* divisible by p; reindex the latter k = p*t to get V(m) via w^p = exp(2pi i/m).*)
let PRIMSUM_REDUCE = prove
 (`!p n:num. prime p /\ p divides n /\ ~((p * p) divides n) /\ 1 <= n
     ==> vsum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z. z) =
         --(vsum {z:complex | z pow (n DIV p) = Cx(&1) /\ (!e. 1 <= e /\ e < n DIV p ==> ~(z pow e = Cx(&1)))} (\z. z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  ABBREV_TAC `m = n DIV p` THEN
  SUBGOAL_THEN `n = p * m` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [ASM_SMT_TAC[LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides m)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_MUL2; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p:num,m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRIMSUM_PARAM] THEN
  REWRITE_TAC[ROOT_UNITY_CEXP_POW; GSYM(ASSUME `n = p * m`)] THEN
  ABBREV_TAC `w = cexp(Cx(&2) * Cx pi * ii * Cx(inv(&n)))` THEN
  ABBREV_TAC `wm = cexp(Cx(&2) * Cx pi * ii * Cx(inv(&m)))` THEN
  SUBGOAL_THEN `!j:num. coprime(j,n) <=> coprime(j,m) /\ ~(p divides j)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COPRIME_SYM; COPRIME_LMUL; PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:complex) pow p = wm` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN EXPAND_TAC "wm" THEN
    REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `Cx(&p) * Cx(inv(&n)) = Cx(inv(&m))` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
      SUBGOAL_THEN `~(&p = &0) /\ ~(&m = &0) /\ &n = &p * &m` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_EQ; REAL_OF_NUM_MUL] THEN ASM_ARITH_TAC;
        CONV_TAC REAL_FIELD];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(ASSUME `n = p * m`)] THEN
  SUBGOAL_THEN
   `{j:num | j < n /\ coprime(j,m) /\ ~(p divides j)} =
    {j:num | j < n /\ coprime(j,m)} DIFF {j:num | j < n /\ coprime(j,m) /\ p divides j}`
   SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_DIFF o lhs o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_NUMSEG_LT];
      SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `vsum {j:num | j < n /\ coprime(j,m)} (\x. (w:complex) pow x) = Cx(&0)`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN SUBST1_TAC(ASSUME `n = p * m`) THEN
    MATCH_MP_TAC ROOT_UNITY_COSET_SUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_LZERO] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{j:num | j < n /\ coprime(j,m) /\ p divides j} = IMAGE (\t:num. p * t) {t | t < m /\ coprime(t,m)}`
   SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[divides; LT_MULT_LCANCEL;
      COPRIME_LMUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhs o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_NUMSEG_LT];
      ASM_SMT_TAC[EQ_MULT_LCANCEL]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]] THEN
  ASM_SMT_TAC[VSUM_EQ; COMPLEX_POW_POW]);;

(* norm(V(n)) <= 1 by strong induction on n: base V(1)=Cx 1 (norm 1); step     *)
(* uses R1 (p^2|n ==> V=0) and R2 (p||n ==> V(n)=-V(n/p), norm preserved).      *)
let PRIMSUM_NORM_LE_1 = prove
 (`!n:num. 1 <= n
     ==> norm(vsum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z. z)) <= &1`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{z:complex | z pow 1 = Cx(&1) /\ (!e. 1 <= e /\ e < 1 ==> ~(z pow e = Cx(&1)))} = {Cx(&1)}`
     SUBST1_TAC THENL
     [ASM_SMT_TAC[COMPLEX_POW_1];
      REWRITE_TAC[VSUM_SING; COMPLEX_NORM_CX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[PRIME_FACTOR; PRIMSUM_SQ_ZERO; COMPLEX_NORM_CX; PRIMSUM_REDUCE; NORM_NEG;
    DIV_PROD_LEMMA]);;

(* THE CRUX (Michels Lemma 7 analytic input):  the sum of the real parts of    *)
(* the primitive n-th roots is <= 1  (for n >= 3).  This equals mu(n) in        *)
(* {-1,0,1}; proved Moebius-free as Re(V(n)) <= norm(V(n)) <= 1.                *)
let SUM_PRIM_RE_LE_1 = prove
 (`!n:num. 3 <= n ==>
     sum {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))} (\z. Re z) <= &1`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[FINITE_SUBSET; FINITE_COMPLEX_ROOTS_UNITY; RE_VSUM; PRIMSUM_NORM_LE_1;
    COMPLEX_NORM_GE_RE_IM]);;

(* ========================================================================= *)
(* From SUM_PRIM_RE_LE_1 to the growth bound n < cyclo (b+1) b n.              *)
(* cyclo(b+1,b,n) >= cyclo 2 1 n (CYCLO_MONO_AB1, via the chord bound          *)
(* FACTOR_MONO_AB1), and cyclo 2 1 n grows like 3^(phi n / 2): the key         *)
(* CYCLO_21_EXP_LOWER gives 3^(phi n - 1) <= (cyclo 2 1 n)^2 from the          *)
(* Chebyshev-style convexity 3^s <= 1 + 4s (CHORD_3RPOW) applied per root and  *)
(* SUM_PRIM_RE_LE_1 for the exponent.                                          *)
(* ========================================================================= *)

let SQ_LE = prove
 (`!x y:real. &0 <= x /\ &0 <= y /\ x pow 2 <= y pow 2 ==> x <= y`,
  ASM_SMT_TAC[REAL_LE_SQUARE_ABS]);;

(* For norm z = 1 and b >= 1:  |2 - z| <= |(b+1) - b z|.  (Re z <= 1 chord.) *)
let FACTOR_MONO_AB1 = prove
 (`!b:num z:complex. norm z = &1 /\ 1 <= b
     ==> norm(Cx(&2) - z) <= norm(Cx(&(b+1)) - z * Cx(&b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Re z pow 2 + Im z pow 2 = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SQNORM];
    ALL_TAC] THEN
  MATCH_MP_TAC SQ_LE THEN REWRITE_TAC[NORM_POS_LE; COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_MUL_CX;
    IM_MUL_CX; RE_CX; IM_CX; GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y - x ==> x <= y`) THEN
  SUBGOAL_THEN
   `(((&b + &1) - Re z * &b) pow 2 + (&0 - Im z * &b) pow 2) -
    ((&2 - Re z) pow 2 + (&0 - Im z) pow 2) =
    &2 * (&b + &2) * (&b - &1) * (&1 - Re z)` SUBST1_TAC THENL
   [MP_TAC(ASSUME `Re z pow 2 + Im z pow 2 = &1`) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL; COMPLEX_NORM_GE_RE_IM]);;

(* Monotonicity of cyclo in (a,b) along a-b=1:  cyclo 2 1 n <= cyclo (b+1) b n. *)
let CYCLO_MONO_AB1 = prove
 (`!b n:num. coprime(b+1,b) /\ 1 <= b /\ 1 <= n ==> cyclo 2 1 n <= cyclo (b+1) b n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))}` THEN
  MP_TAC(SPECL [`b + 1`; `b:num`; `n:num`; `P:complex->bool`] CYCLO_NORM_PRODUCT) THEN
  MP_TAC(SPECL [`2`; `1`; `n:num`; `P:complex->bool`] CYCLO_NORM_PRODUCT) THEN
  ASM_REWRITE_TAC[COPRIME_2; ARITH; ARITH_RULE `b < b + 1`] THEN REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[PRODUCT_LE; NORM_POS_LE; COMPLEX_MUL_RID; FACTOR_MONO_AB1]);;

(* Chord bound for the convex exp:  3^s <= 1 + 4 s  on [0,2]. *)
let CHORD_3RPOW = prove
 (`!s:real. &0 <= s /\ s <= &2 ==> &3 rpow s <= &1 + &4 * s`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `s = &0` THENL
   [ASM_REWRITE_TAC[RPOW_0] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real)`; `exp`] REAL_CONVEX_ON_ASYM) THEN
  REWRITE_TAC[REAL_CONVEX_ON_EXP] THEN
  DISCH_THEN(MP_TAC o SPECL [`&0`; `&2 * log(&3)`; `&1 - s / &2`; `s / &2`]) THEN
  REWRITE_TAC[IN_UNIV] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LOG_POS_LT];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_0; REAL_MUL_RID] THEN
  SUBGOAL_THEN `exp((&1 - s / &2) * &0 + s / &2 * &2 * log(&3)) = &3 rpow s` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_EXP; REAL_OF_NUM_LT; ARITH] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&2 * log(&3)) = &9` SUBST1_TAC THENL
   [SUBGOAL_THEN `&2 * log(&3) = log(&3) + log(&3)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_EXP_ADD; EXP_LOG];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* 3^(phi n - 1) <= (cyclo 2 1 n)^2  (via the per-root chord bound + crux). *)
let CYCLO_21_SQ_LOWER = prove
 (`!n:num. 3 <= n ==> &3 rpow (&(phi n) - &1) <= &(cyclo 2 1 n) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `P = {z:complex | z pow n = Cx(&1) /\ (!e. 1 <= e /\ e < n ==> ~(z pow e = Cx(&1)))}` THEN
  MP_TAC(SPECL [`2`; `1`; `n:num`; `P:complex->bool`] CYCLO_NORM_PRODUCT) THEN
  ASM_REWRITE_TAC[COPRIME_2; ARITH; COMPLEX_MUL_RID] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(cyclo 2 1 n) pow 2 = product P (\z:complex. norm(Cx(&2) - z) pow 2)` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2; PRODUCT_MUL; PRODUCT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN P ==> norm(Cx(&2) - z) pow 2 = &1 + &4 * (&1 - Re z)` ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(let tm = `(z:complex) IN P` in fun th -> MP_TAC(MATCH_MP th (ASSUME tm))) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `Re z pow 2 + Im z pow 2 = &1` ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPLEX_SQNORM];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
    MP_TAC(ASSUME `Re z pow 2 + Im z pow 2 = &1`) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `product P (\z:complex. &3 rpow (&1 - Re z))` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `product P (\z:complex. &3 rpow (&1 - Re z)) = &3 rpow (sum P (\z:complex. &1 - Re z))`
      SUBST1_TAC THENL
     [ASM_SIMP_TAC[RPOW_SUM; REAL_OF_NUM_LT; ARITH];
      ALL_TAC] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE; ARITH]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_SUB; SUM_CONST; REAL_MUL_RID] THEN
    ASM_SMT_TAC[SUM_PRIM_RE_LE_1; ETA_AX];
    ASM_SMT_TAC[PRODUCT_LE; RPOW_POS_LE; CHORD_3RPOW; COMPLEX_NORM_GE_RE_IM]]);;

(* Integer form:  3^(phi n - 1) <= (cyclo 2 1 n)^2. *)
let CYCLO_21_EXP_LOWER = prove
 (`!n:num. 3 <= n ==> 3 EXP (phi n - 1) <= (cyclo 2 1 n) EXP 2`,
  ASM_SMT_TAC[CYCLO_21_SQ_LOWER; PHI_LOWERBOUND_2; RPOW_POW; REAL_OF_NUM_POW]);;


(* ========================================================================= *)
(* Explicit small cyclotomic values cyclo 2 1 n for the n where the          *)
(* phi-growth 3^(phi n -1) > n^2 fails, namely n in {3,4,8,10,12,18}.  All are *)
(* > n (7,5,17,11,13,57), computed from the divisor recurrence                 *)
(* nproduct over d dividing n of (cyclo 2 1 d) = 2^n - 1 (CYCLO_FULL_PRODUCT). *)
(* Divisor sets are enumerated by bounding d < n+1 (DIVIDES_LE) and            *)
(* EXPAND_CASES_CONV + DIVIDES_CONV.                                           *)
(* ========================================================================= *)

let DIVSET4 = prove
 (`{d | d divides 4} = {1,2,4}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 4 ==> d < 5` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`4`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 5 ==> (d divides 4 ==> P d)) ==> (!d. (d divides 4 ==> d < 5) ==> d divides 4 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET5 = prove
 (`{d | d divides 5} = {1,5}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 5 ==> d < 6` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`5`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 6 ==> (d divides 5 ==> P d)) ==> (!d. (d divides 5 ==> d < 6) ==> d divides 5 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET8 = prove
 (`{d | d divides 8} = {1,2,4,8}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 8 ==> d < 9` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`8`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 9 ==> (d divides 8 ==> P d)) ==> (!d. (d divides 8 ==> d < 9) ==> d divides 8 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET9 = prove
 (`{d | d divides 9} = {1,3,9}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 9 ==> d < 10` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`9`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 10 ==> (d divides 9 ==> P d)) ==> (!d. (d divides 9 ==> d < 10) ==> d divides 9 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET10 = prove
 (`{d | d divides 10} = {1,2,5,10}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 10 ==> d < 11` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`10`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 11 ==> (d divides 10 ==> P d)) ==> (!d. (d divides 10 ==> d < 11) ==> d divides 10 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET12 = prove
 (`{d | d divides 12} = {1,2,3,4,6,12}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 12 ==> d < 13` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`12`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 13 ==> (d divides 12 ==> P d)) ==> (!d. (d divides 12 ==> d < 13) ==> d divides 12 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let DIVSET18 = prove
 (`{d | d divides 18} = {1,2,3,6,9,18}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [SUBGOAL_THEN `d divides 18 ==> d < 19` MP_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPECL[`d:num`;`18`]DIVIDES_LE) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`d:num`,`d:num`) THEN
    MATCH_MP_TAC(MESON[] `(!d. d < 19 ==> (d divides 18 ==> P d)) ==> (!d. (d divides 18 ==> d < 19) ==> d divides 18 ==> P d)`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let CYCLO_21_1 = prove(`cyclo 2 1 1 = 1`, REWRITE_TAC[CYCLO_1] THEN ARITH_TAC);;
let CYCLO_21_2 = prove(`cyclo 2 1 2 = 3`,
  MP_TAC(SPECL[`2`;`1`]CYCLO_2) THEN REWRITE_TAC[COPRIME_2; ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;
let CYCLO_21_3 = prove(`cyclo 2 1 3 = 7`,
  MP_TAC(SPECL[`2`;`1`]CYCLO_3) THEN REWRITE_TAC[COPRIME_2; ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;
let CYCLO_21_6 = prove(`cyclo 2 1 6 = 3`,
  MP_TAC(SPECL[`2`;`1`]CYCLO_6) THEN REWRITE_TAC[COPRIME_2; ARITH] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Generic extractor: from the divisor-product = 2^n-1 and the explicit         *)
(* divisor set + smaller values, solve for cyclo 2 1 n by arithmetic.          *)
let CYCLO_21_4 = prove(`cyclo 2 1 4 = 5`,
  MP_TAC(SPECL[`2`;`1`;`4`]CYCLO_FULL_PRODUCT) THEN
  ASM_SMT_TAC[COPRIME_2; DIVSET4; NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; ARITH_EQ;
    CYCLO_21_1; CYCLO_21_2]);;
let CYCLO_21_5 = prove(`cyclo 2 1 5 = 31`,
  MP_TAC(SPECL[`2`;`1`;`5`]CYCLO_FULL_PRODUCT) THEN
  ASM_SMT_TAC[COPRIME_2; DIVSET5; NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; ARITH_EQ;
    CYCLO_21_1]);;
let CYCLO_21_9 = prove(`cyclo 2 1 9 = 73`,
  MP_TAC(SPECL[`2`;`1`;`9`]CYCLO_FULL_PRODUCT) THEN
  ASM_SMT_TAC[COPRIME_2; DIVSET9; NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; ARITH_EQ;
    CYCLO_21_1; CYCLO_21_3]);;
let CYCLO_21_8 = prove(`cyclo 2 1 8 = 17`,
  MP_TAC(SPECL[`2`;`1`;`8`]CYCLO_FULL_PRODUCT) THEN
  REWRITE_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 8`; DIVSET8] THEN
  ASM_SMT_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; CYCLO_21_1; CYCLO_21_2; CYCLO_21_4]);;
let CYCLO_21_10 = prove(`cyclo 2 1 10 = 11`,
  MP_TAC(SPECL[`2`;`1`;`10`]CYCLO_FULL_PRODUCT) THEN
  REWRITE_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 10`; DIVSET10] THEN
  ASM_SMT_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; CYCLO_21_1; CYCLO_21_2; CYCLO_21_5]);;
let CYCLO_21_12 = prove(`cyclo 2 1 12 = 13`,
  MP_TAC(SPECL[`2`;`1`;`12`]CYCLO_FULL_PRODUCT) THEN
  SIMP_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 12`; DIVSET12; NPRODUCT_CLAUSES; FINITE_INSERT;
    FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  ASM_SMT_TAC[CYCLO_21_1; CYCLO_21_2; CYCLO_21_3; CYCLO_21_4; CYCLO_21_6]);;
let CYCLO_21_18 = prove(`cyclo 2 1 18 = 57`,
  MP_TAC(SPECL[`2`;`1`;`18`]CYCLO_FULL_PRODUCT) THEN
  SIMP_TAC[COPRIME_2; ARITH_RULE `1 < 2 /\ 1 <= 18`; DIVSET18; NPRODUCT_CLAUSES; FINITE_INSERT;
    FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  REWRITE_TAC[CYCLO_21_1; CYCLO_21_2; CYCLO_21_3; CYCLO_21_6; CYCLO_21_9] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Phi growth.  For n outside the                                            *)
(* finite exceptional set the bound 3^(phi n - 1) > n^2 holds.  Proof mirrors  *)
(* the TWO_POW_PHI skeleton: prime-power base + coprime-multiplicative step +  *)
(* factor-out-the-2-part + finite residual, in two grades (a tight 3*n^2 bound *)
(* and a slack 12*n^2 bound that absorbs the 2-part for small 2-adic valuation *)
(* s in {1,2,3}).  The strict "<" is recovered from the "<=" bound by ruling   *)
(* out equality via a 3-adic parity argument (PHI_CUBE_NOT_EQ).                *)
(* ------------------------------------------------------------------------- *)

(* --- Grade-1 (tight) multiplicative step: 3*n^2 <= 3^phi(n) composes. ------ *)
let PHI_CUBE_MULT = prove
 (`!a b. coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\
         3 * a EXP 2 <= 3 EXP (phi a) /\ 3 * b EXP 2 <= 3 EXP (phi b)
         ==> 3 * (a * b) EXP 2 <= 3 EXP (phi(a * b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `3`; `3`; `3`; `2`; `a:num`; `b:num`] PHI_MULT_BOUND) THEN
  ASM_REWRITE_TAC[ARITH]);;

let SUCC_SQ_LE = prove
 (`!p. 3 <= p ==> (p + 1) EXP 2 <= 3 * p EXP 2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXP_2; ARITH_RULE `(p + 1) * (p + 1) = p * p + 2 * p + 1`] THEN
  SUBGOAL_THEN `3 * p <= p * p` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let THREE_PSQ_BASE = prove
 (`!p. 5 <= p ==> 3 * p EXP 2 <= 3 EXP (p - 1)`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(5 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 4` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_SMT_TAC[EXP; EXP_2]);;

let TWELVE_P4_LE_9P = prove
 (`!p. 5 <= p ==> 12 * p EXP 4 <= 9 EXP p`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(5 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 4` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `5 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(let tm = `5 <= p` in fun th -> MP_TAC(MATCH_MP th (ASSUME tm))) THEN
  REWRITE_TAC[EXP] THEN ABBREV_TAC `t = 9 EXP p` THEN DISCH_TAC THEN
  SUBGOAL_THEN `12 * SUC p EXP 4 <= 108 * p EXP 4` MP_TAC THENL
   [REWRITE_TAC[ADD1] THEN
    SUBGOAL_THEN `(p + 1) EXP 4 <= 9 * p EXP 4` MP_TAC THENL
     [SUBGOAL_THEN `(p + 1) EXP 4 = ((p + 1) EXP 2) * ((p + 1) EXP 2) /\
                    9 * p EXP 4 = (3 * p EXP 2) * (3 * p EXP 2)`
        (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[ARITH_RULE `4 = 2 + 2`; EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[SUCC_SQ_LE; ARITH_RULE `5 <= p ==> 3 <= p`];
      ARITH_TAC];
    ASM_ARITH_TAC]);;

let THREE_PSQ_LE_9P = prove
 (`!p. 3 <= p ==> 3 * p EXP 4 <= 9 EXP p`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `p = 3` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_CASES_TAC `p = 4` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` TWELVE_P4_LE_9P) THEN ASM_ARITH_TAC);;

let THREE_PP_BASE = prove
 (`!p. 3 <= p ==> 3 * p EXP 4 <= 3 EXP (p * (p - 1))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `9 EXP p` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[THREE_PSQ_LE_9P];
    SUBGOAL_THEN `(9:num) EXP p = 3 EXP (2 * p)` SUBST1_TAC THENL
     [REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[LE_EXP; ARITH; ARITH_RULE `2 * p = p * 2`; LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let PSQ_LE_THREE_PRED = prove
 (`!p. 3 <= p ==> p EXP 2 <= 3 EXP (p - 1)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `p = 3` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_CASES_TAC `p = 4` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_SMT_TAC[THREE_PSQ_BASE]);;

let THREE_PP_K2 = prove
 (`!p k. 3 <= p /\ 2 <= k ==> 3 * (p EXP k) EXP 2 <= 3 EXP (p EXP (k-1) * (p - 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `3`; `2`; `p:num`; `2`] PRIMEPOW_EXP_BOUND_INDUCT) THEN
  ASM_SIMP_TAC[EXP_1; PSQ_LE_THREE_PRED; THREE_PP_BASE; EXP_EXP; ARITH;
               ARITH_RULE `3 <= p ==> 2 <= p`]);;

let TWO_POW_12 = prove
 (`!s. 4 <= s ==> 12 * (2 EXP s) EXP 2 <= 3 EXP (2 EXP (s-1))`,
  SUBGOAL_THEN `!t. 12 * (2 EXP (t + 4)) EXP 2 <= 3 EXP (2 EXP (t + 3))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    X_GEN_TAC `t:num` THEN REWRITE_TAC[ADD_CLAUSES; EXP; MULT_EXP] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [MULT_2] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [EXP_ADD] THEN
    SUBGOAL_THEN `~((2 EXP (t + 4)) EXP 2 = 0)` MP_TAC THENL
     [REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
    MAP_EVERY SPEC_TAC
     [`3 EXP (2 EXP (t + 3))`,`X:num`; `(2 EXP (t + 4)) EXP 2`,`Y:num`] THEN
    REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `4 * X` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `s - 4`) THEN
  ASM_SIMP_TAC[ARITH_RULE `4 <= s ==> s - 4 + 4 = s /\ s - 4 + 3 = s - 1`]);;

let TWO_POW_CUBE = prove
 (`!k. 4 <= k ==> 3 * (2 EXP k) EXP 2 <= 3 EXP (2 EXP (k-1))`,
  ASM_SMT_TAC[TWO_POW_12]);;

let CUBE_TIMES3 = prove
 (`!b. coprime(3,b) /\ 2 <= phi b /\ 3 * b EXP 2 <= 3 EXP (phi b)
       ==> 3 * (3 * b) EXP 2 <= 3 EXP (phi(3 * b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `3`; `1`; `3`; `2`; `3`; `b:num`] PHI_MULT_BOUND) THEN
  ASM_SIMP_TAC[PHI_PRIME; PRIME_CONV `prime 3`; MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* --- small phi values (used repeatedly below). ---------------------------- *)
let PHI_3 = prove(`phi 3 = 2`, SIMP_TAC[PHI_PRIME; PRIME_CONV `prime 3`] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_5 = prove(`phi 5 = 4`, SIMP_TAC[PHI_PRIME; PRIME_CONV `prime 5`] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_9 = prove(`phi 9 = 6`,
  SUBGOAL_THEN `9 = 3 EXP 2` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[PHI_PRIMEPOW; PRIME_CONV `prime 3`] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_15 = prove(`phi 15 = 8`,
  SUBGOAL_THEN `15 = 3 * 5` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(3 * 5) = phi 3 * phi 5` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_3; PHI_5] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_45 = prove(`phi 45 = 24`,
  SUBGOAL_THEN `45 = 9 * 5` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(9 * 5) = phi 9 * phi 5` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_9; PHI_5] THEN CONV_TAC NUM_REDUCE_CONV);;

let PHI_4 = prove(`phi 4 = 2`,
  SUBGOAL_THEN `4 = 2 EXP 2` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[PHI_PRIMEPOW; PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_8 = prove(`phi 8 = 4`,
  SUBGOAL_THEN `8 = 2 EXP 3` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[PHI_PRIMEPOW; PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_20 = prove(`phi 20 = 8`,
  SUBGOAL_THEN `20 = 4 * 5` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(4 * 5) = phi 4 * phi 5` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_4; PHI_5] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_24 = prove(`phi 24 = 8`,
  SUBGOAL_THEN `24 = 8 * 3` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(8 * 3) = phi 8 * phi 3` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_8; PHI_3] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_36 = prove(`phi 36 = 12`,
  SUBGOAL_THEN `36 = 4 * 9` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(4 * 9) = phi 4 * phi 9` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_4; PHI_9] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_40 = prove(`phi 40 = 16`,
  SUBGOAL_THEN `40 = 8 * 5` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(8 * 5) = phi 8 * phi 5` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_8; PHI_5] THEN CONV_TAC NUM_REDUCE_CONV);;
let PHI_72 = prove(`phi 72 = 24`,
  SUBGOAL_THEN `72 = 8 * 9` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `phi(8 * 9) = phi 8 * phi 9` SUBST1_TAC THENL
   [MATCH_MP_TAC PHI_MULTIPLICATIVE THEN CONV_TAC COPRIME_CONV; ALL_TAC] THEN
  REWRITE_TAC[PHI_8; PHI_9] THEN CONV_TAC NUM_REDUCE_CONV);;

let NOT_PRIME_4 = prove(`~prime 4`, REWRITE_TAC[PRIME_CONV `prime 4`]);;
let NOT_PRIME_6 = prove(`~prime 6`, REWRITE_TAC[PRIME_CONV `prime 6`]);;
let PRIME_GE_7 = prove
 (`!p. prime p /\ 3 <= p /\ ~(p = 3) /\ ~(p = 5) ==> 7 <= p`,
  ASM_SMT_TAC[NOT_PRIME_4; NOT_PRIME_6]);;

(* Grade-1 prime-power base and coprime induction (tight 3*n^2 bound). ------- *)
let PP_CUBE_ODD_OR = prove
 (`!p k. prime p /\ 3 <= p /\ 1 <= k
         ==> 3 * (p EXP k) EXP 2 <= 3 EXP (phi(p EXP k)) \/ p EXP k = 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(p EXP k) = p EXP (k - 1) * (p - 1)` SUBST1_TAC THENL
   [ASM_SMT_TAC[PHI_PRIMEPOW; EXP]; ALL_TAC] THEN
  ASM_SMT_TAC[EXP; THREE_PSQ_BASE; PRIME_GE_4_5; THREE_PP_K2]);;

let PP_CUBE_BRANCH = prove
 (`!p k. prime p /\ ~(k = 0) ==> ODD (p EXP k)
     ==> 3 * (p EXP k) EXP 2 <= 3 EXP phi (p EXP k) \/ p EXP k = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD (p EXP k)` THEN ASM_REWRITE_TAC[ODD_EXP; ARITH];
    ALL_TAC] THEN
  ASM_SMT_TAC[PRIME_GE_2; PP_CUBE_ODD_OR]);;

let CP_CUBE_BRANCH = prove
 (`!a b.
     1 < a /\ 1 < b /\ coprime (a,b) /\
     (ODD a ==> 3 * a EXP 2 <= 3 EXP phi a \/ a = 3) /\
     (ODD b ==> 3 * b EXP 2 <= 3 EXP phi b \/ b = 3)
     ==> ODD (a * b) ==> 3 * (a * b) EXP 2 <= 3 EXP phi (a * b) \/ a * b = 3`,
  ASM_SMT_TAC[ODD_MULT; PHI_GE_2_ODD; PHI_CUBE_MULT; COPRIME_REFL; CUBE_TIMES3; COPRIME_SYM]);;

let ODD_CUBE_STRONG = prove
 (`!n. 1 < n ==> (ODD n ==> 3 * n EXP 2 <= 3 EXP (phi n) \/ n = 3)`,
  MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN ASM_SIMP_TAC[CP_CUBE_BRANCH; PP_CUBE_BRANCH]);;

(* --- Grade-2 (slack) bound 12*n^2 <= 3^phi(n): composes and absorbs 2-part. *)
let TWELVE_PSQ_BASE = prove
 (`!p. 7 <= p ==> 12 * p EXP 2 <= 3 EXP (p - 1)`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(7 <= 0)`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `p = 6` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_SMT_TAC[EXP; EXP_2]);;

let TWELVE_PP_BASE_P5 = prove
 (`!p. 5 <= p ==> 12 * p EXP 4 <= 3 EXP (p * (p - 1))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `9 EXP p` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TWELVE_P4_LE_9P];
    SUBGOAL_THEN `(9:num) EXP p = 3 EXP (2 * p)` SUBST1_TAC THENL
     [REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[LE_EXP; ARITH; ARITH_RULE `2 * p = p * 2`; LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let TWELVE_PP_K2_P5 = prove
 (`!p k. 5 <= p /\ 2 <= k ==> 12 * (p EXP k) EXP 2 <= 3 EXP (p EXP (k-1) * (p - 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `12`; `2`; `p:num`; `2`] PRIMEPOW_EXP_BOUND_INDUCT) THEN
  ASM_SIMP_TAC[EXP_1; PSQ_LE_THREE_PRED; TWELVE_PP_BASE_P5; EXP_EXP; ARITH;
               ARITH_RULE `5 <= p ==> 2 <= p /\ 3 <= p`]);;

let TWELVE_PP_3 = prove
 (`!k. 3 <= k ==> 12 * (3 EXP k) EXP 2 <= 3 EXP (3 EXP (k-1) * 2)`,
  MP_TAC(SPECL [`3`; `12`; `2`; `3`; `3`] PRIMEPOW_EXP_BOUND_INDUCT) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let PP_CUBE12_OR = prove
 (`!p k. prime p /\ 3 <= p /\ 1 <= k
         ==> 12 * (p EXP k) EXP 2 <= 3 EXP (phi(p EXP k)) \/
             p EXP k = 3 \/ p EXP k = 5 \/ p EXP k = 9`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(p EXP k) = p EXP (k - 1) * (p - 1)` SUBST1_TAC THENL
   [ASM_SMT_TAC[PHI_PRIMEPOW; EXP]; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_SMT_TAC[EXP; TWELVE_PSQ_BASE; PRIME_GE_7];
    ALL_TAC] THEN
  ASM_CASES_TAC `p = 3` THENL
   [ASM_CASES_TAC `k = 2` THENL
     [DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `3 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISJ1_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `3 - 1 = 2`] THEN
    MATCH_MP_TAC TWELVE_PP_3 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[TWELVE_PP_K2_P5; NOT_PRIME_4]);;

let MULT_CUBE12 = prove
 (`!a b. coprime(a,b) /\ 2 <= phi a /\ 2 <= phi b /\
         12 * a EXP 2 <= 3 EXP (phi a) /\ 12 * b EXP 2 <= 3 EXP (phi b)
         ==> 12 * (a * b) EXP 2 <= 3 EXP (phi(a * b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `12`; `12`; `12`; `2`; `a:num`; `b:num`] PHI_MULT_BOUND) THEN
  ASM_REWRITE_TAC[ARITH]);;

let TWELVE_TIMES_C = prove
 (`!c b. (c = 3 \/ c = 5 \/ c = 9) /\ coprime(c,b) /\ 2 <= phi b /\ 12 * b EXP 2 <= 3 EXP (phi b)
       ==> 12 * (c * b) EXP 2 <= 3 EXP (phi(c * b))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC PHI_MULT_BOUND THEN MAP_EVERY EXISTS_TAC [`1`; `12`] THEN
  ASM_REWRITE_TAC[ARITH; MULT_CLAUSES] THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[PHI_3; PHI_5; PHI_9] THEN CONV_TAC NUM_REDUCE_CONV);;

let EXC_EXC = prove
 (`!a b. (a = 3 \/ a = 5 \/ a = 9) /\ (b = 3 \/ b = 5 \/ b = 9) /\ coprime(a,b)
         ==> 12 * (a * b) EXP 2 <= 3 EXP phi(a * b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `a = 3 \/ a = 5 \/ a = 9` THEN
  UNDISCH_TAC `b = 3 \/ b = 5 \/ b = 9` THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  FIRST
   [(FIRST_X_ASSUM(fun th -> MP_TAC th THEN CONV_TAC(LAND_CONV COPRIME_CONV)) THEN
     REWRITE_TAC[] THEN NO_TAC);
    (CONV_TAC NUM_REDUCE_CONV THEN
     REWRITE_TAC[PHI_15; PHI_45] THEN
     CONV_TAC NUM_REDUCE_CONV)]);;

let PP_CUBE12_BRANCH = prove
 (`!p k. prime p /\ ~(k = 0) ==> ODD (p EXP k)
     ==> 12 * (p EXP k) EXP 2 <= 3 EXP phi (p EXP k) \/
         p EXP k = 3 \/ p EXP k = 5 \/ p EXP k = 9`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD (p EXP k)` THEN ASM_REWRITE_TAC[ODD_EXP; ARITH];
    ALL_TAC] THEN
  ASM_SMT_TAC[PRIME_GE_2; PP_CUBE12_OR]);;

let CP_CUBE12_BRANCH = prove
 (`!a b.
     1 < a /\ 1 < b /\ coprime (a,b) /\
     (ODD a ==> 12 * a EXP 2 <= 3 EXP phi a \/ a = 3 \/ a = 5 \/ a = 9) /\
     (ODD b ==> 12 * b EXP 2 <= 3 EXP phi b \/ b = 3 \/ b = 5 \/ b = 9)
     ==> ODD (a * b)
     ==> 12 * (a * b) EXP 2 <= 3 EXP phi (a * b) \/
         a * b = 3 \/ a * b = 5 \/ a * b = 9`,
  ASM_SMT_TAC[ODD_MULT; PHI_GE_2_ODD; MULT_CUBE12; TWELVE_TIMES_C; COPRIME_SYM; EXC_EXC]);;

let ODD_CUBE12_STRONG = prove
 (`!n. 1 < n ==> (ODD n ==> 12 * n EXP 2 <= 3 EXP (phi n) \/ n = 3 \/ n = 5 \/ n = 9)`,
  MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN ASM_SIMP_TAC[CP_CUBE12_BRANCH; PP_CUBE12_BRANCH]);;

let ODD_CUBE12_CLEAN = prove
 (`!m. 3 <= m /\ ODD m /\ ~(m = 3) /\ ~(m = 5) /\ ~(m = 9) ==> 12 * m EXP 2 <= 3 EXP phi m`,
  ASM_SMT_TAC[ODD_CUBE12_STRONG]);;

(* --- combine 2-part with the 12-bounded odd part (any 2-adic valuation s>=1) *)
let LIN_LE_EXPMUL = prove
 (`!s q. 1 <= s /\ 2 <= q ==> 2 * s - 2 + q <= 2 EXP (s - 1) * q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `s:num` LE_EXP_PRED) THEN
  ABBREV_TAC `E = 2 EXP (s - 1)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `s * q <= E * q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
  SUBGOAL_THEN `2 * (s - 1) <= q * (s - 1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let POW_ABSORB = prove
 (`!s q. 1 <= s /\ 2 <= q ==> 2 EXP (2 * s - 2) * 3 EXP q <= 3 EXP (2 EXP (s - 1) * q)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `3 EXP (2 * s - 2) * 3 EXP q` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[LE_MULT_RCANCEL; EXP_MONO_LE_IMP];
    REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH] THEN
    MATCH_MP_TAC LIN_LE_EXPMUL THEN ASM_REWRITE_TAC[]]);;

let CUBE_2S_12 = prove
 (`!s m. 1 <= s /\ 2 <= phi m /\ coprime(2 EXP s, m) /\ 12 * m EXP 2 <= 3 EXP phi m
         ==> 3 * (2 EXP s * m) EXP 2 <= 3 EXP phi(2 EXP s * m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `phi(2 EXP s * m) = 2 EXP (s - 1) * phi m` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PHI_MULTIPLICATIVE] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[PHI_PRIMEPOW; PRIME_2; EXP]; ALL_TAC] THEN
  SUBGOAL_THEN `3 * (2 EXP s * m) EXP 2 = 2 EXP (2 * s - 2) * (12 * m EXP 2)` SUBST1_TAC THENL
   [ASM_SMT_TAC[MULT_EXP; EXP_MULT; EXP_ADD]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `2 EXP (2 * s - 2) * 3 EXP (phi m)` THEN
  ASM_SMT_TAC[LE_MULT_LCANCEL; POW_ABSORB]);;

(* m in {3,5,9}, s>=4: 2^s is 12-bounded, so TWELVE_TIMES_C gives 12-bound on   *)
(* 2^s*m, whence the tight 3-bound follows.                                    *)
let M39_2S = prove
 (`!s m. 4 <= s /\ (m = 3 \/ m = 5 \/ m = 9)
         ==> 3 * (2 EXP s * m) EXP 2 <= 3 EXP phi(2 EXP s * m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `12 * (m * 2 EXP s) EXP 2 <= 3 EXP phi(m * 2 EXP s)` ASSUME_TAC THENL
   [MATCH_MP_TAC TWELVE_TIMES_C THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC I [COPRIME_SYM] THEN REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
      FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN CONV_TAC COPRIME_CONV;
      SUBGOAL_THEN `phi(2 EXP s) = 2 EXP (s - 1)` SUBST1_TAC THENL
       [ASM_SMT_TAC[PHI_PRIMEPOW; PRIME_2; EXP]; ALL_TAC] THEN
      TRANS_TAC LE_TRANS `2 EXP 3` THEN CONJ_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC];
      ASM_SMT_TAC[PHI_PRIMEPOW; PRIME_2; EXP; TWO_POW_12]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let SMALL_RESID = prove
 (`!n. (n = 20 \/ n = 24 \/ n = 36 \/ n = 40 \/ n = 72) ==> 3 * n EXP 2 <= 3 EXP phi(n)`,
  GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[PHI_20; PHI_24; PHI_36; PHI_40; PHI_72] THEN CONV_TAC NUM_REDUCE_CONV);;

(* m in {3,5,9}, s in {1,2,3}: 2^s*m is a concrete small number; it is either   *)
(* an excluded value (contradiction) or one of {20,24,36,40,72} (SMALL_RESID).  *)
let SMALL_2S = prove
 (`!s m. (s = 1 \/ s = 2 \/ s = 3) /\ (m = 3 \/ m = 5 \/ m = 9) /\
         ~(2 EXP s * m = 6) /\ ~(2 EXP s * m = 10) /\ ~(2 EXP s * m = 12) /\ ~(2 EXP s * m = 18)
         ==> 3 * (2 EXP s * m) EXP 2 <= 3 EXP phi(2 EXP s * m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  ASM_SMT_TAC[SMALL_RESID]);;

(* --- main "<=" bound (clean multiplicative form), then strict "<". --------- *)
let PHI_CUBE_LE = prove
 (`!n:num. 3 <= n /\ ~(n = 3) /\ ~(n = 4) /\ ~(n = 6) /\ ~(n = 8) /\
           ~(n = 10) /\ ~(n = 12) /\ ~(n = 18)
      ==> 3 * n EXP 2 <= 3 EXP (phi n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?s m. ODD m /\ n = 2 EXP s * m` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EVEN_ODD_DECOMPOSITION] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_CASES_TAC `s = 0` THENL
   [ASM_SIMP_TAC[EXP; MULT_CLAUSES] THEN
    SUBGOAL_THEN `1 < m` ASSUME_TAC THENL
     [UNDISCH_TAC `3 <= 2 EXP s * m` THEN ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `m:num` ODD_CUBE_STRONG) THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[EXP; MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(2 EXP s, m)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COPRIME_LEXP; COPRIME_2]; ALL_TAC] THEN
  ASM_CASES_TAC `m = 1` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    SUBGOAL_THEN `4 <= s` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(s = 1) /\ ~(s = 2) /\ ~(s = 3)` STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN DISCH_TAC THENL
         [UNDISCH_TAC `3 <= 2 EXP s * m` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
          CONV_TAC NUM_REDUCE_CONV;
          UNDISCH_TAC `~(2 EXP s * m = 4)` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
          CONV_TAC NUM_REDUCE_CONV;
          UNDISCH_TAC `~(2 EXP s * m = 8)` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
          CONV_TAC NUM_REDUCE_CONV];
        ASM_ARITH_TAC]; ALL_TAC] THEN
    ASM_SMT_TAC[PHI_PRIMEPOW; PRIME_2; EXP; TWO_POW_CUBE]; ALL_TAC] THEN
  ASM_SMT_TAC[PHI_GE_2_ODD; M39_2S; SMALL_2S; CUBE_2S_12; ODD_CUBE12_CLEAN]);;

let PHI_CUBE_NOT_EQ = prove
 (`!n:num. 3 <= n /\ ~(n = 3) ==> ~(3 * n EXP 2 = 3 EXP phi n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` EVEN_PHI) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `n divides 3 EXP (phi n)` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[EXP_2] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SIMP_TAC[DIVIDES_PRIMEPOW; PRIME_CONV `prime 3`] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  UNDISCH_TAC `3 * (3 EXP i) EXP 2 = 3 EXP phi (3 EXP i)` THEN
  REWRITE_TAC[EXP_EXP; GSYM(CONJUNCT2 EXP); EQ_EXP; ARITH_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EVEN; EVEN_MULT; ARITH]);;

(* The strict phi-growth bound.                                              *)
let PHI_CUBE_GROWTH = prove
 (`!n:num. 3 <= n /\ ~(n = 3) /\ ~(n = 4) /\ ~(n = 6) /\ ~(n = 8) /\
           ~(n = 10) /\ ~(n = 12) /\ ~(n = 18)
      ==> n EXP 2 < 3 EXP (phi n - 1)`,
  ASM_SMT_TAC[PHI_CUBE_LE; PHI_CUBE_NOT_EQ; EXP_ADD]);;

(* n < cyclo 2 1 n for n >= 3, n <> 6: finite exceptions by explicit values,   *)
(* the rest by PHI_CUBE_GROWTH + CYCLO_21_EXP_LOWER + EXP_MONO_LT.             *)
let CYCLO_21_GT_NON6 = prove
 (`!n:num. 3 <= n /\ ~(n = 6) ==> n < cyclo 2 1 n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 3` THENL [ASM_REWRITE_TAC[CYCLO_21_3] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 4` THENL [ASM_REWRITE_TAC[CYCLO_21_4] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 8` THENL [ASM_REWRITE_TAC[CYCLO_21_8] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 10` THENL [ASM_REWRITE_TAC[CYCLO_21_10] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 12` THENL [ASM_REWRITE_TAC[CYCLO_21_12] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = 18` THENL [ASM_REWRITE_TAC[CYCLO_21_18] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n EXP 2 < 3 EXP (phi n - 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC PHI_CUBE_GROWTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `3 EXP (phi n - 1) <= (cyclo 2 1 n) EXP 2` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLO_21_EXP_LOWER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `n EXP 2 < (cyclo 2 1 n) EXP 2` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[EXP_MONO_LT]);;

(* n=6 sub-case helper for a-b=1, b>=2:  cyclo(b+1,b,6)=b^2+b+1 > 6. *)
let N6_AB1_HELP = prove
 (`!b:num. 2 <= b ==> 6 < (b + 1) EXP 2 - (b + 1) * b + b EXP 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b + 1) EXP 2 - (b + 1) * b + b EXP 2 = b EXP 2 + b + 1` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 * 2 <= b * b` MP_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2] THEN UNDISCH_TAC `2 <= b` THEN ARITH_TAC);;

(* The a-b=1 branch of CYCLO_SIZE_GT: reduce to cyclo 2 1 n (CYCLO_MONO_AB1)    *)
(* for n<>6; the n=6 subcase (only (2,1) excluded) via CYCLO_6 directly.        *)
let CYCLO_SIZE_AB1 = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n /\ ~(n = 6 /\ a = 2 /\ b = 1) /\ a - b = 1
      ==> n < cyclo a b n`,
  ASM_SMT_TAC[CYCLO_6; N6_AB1_HELP; CYCLO_21_GT_NON6; CYCLO_MONO_AB1]);;


(* ------------------------------------------------------------------------- *)
(* CYCLO_SIZE_GT.  Case A (a-b >= 2, n <> 6) is via CYCLO_SIZE_CASEA         *)
(* (TWO_POW_PHI + EXP monotonicity + CYCLO_LOWER_STRICT); the n=6 subcase via   *)
(* CYCLO_6 + CYCLO_SIZE_N6.  The a-b=1 branch is CYCLO_SIZE_AB1, built on the   *)
(* Moebius-free root-sum crux SUM_PRIM_RE_LE_1 and the explicit              *)
(* small cyclotomic values; its remaining input is the standard              *)
(* phi-growth PHI_CUBE_GROWTH (n^2 < 3^(phi n -1) off the finite exceptions).   *)
(* ------------------------------------------------------------------------- *)
let CYCLO_SIZE_GT = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n /\ ~(n = 6 /\ a = 2 /\ b = 1)
      ==> n < cyclo a b n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `2 <= a - b` THENL
   [ASM_SMT_TAC[CYCLO_SIZE_N6; CYCLO_SIZE_CASEA];
    (* a - b = 1 (a = b+1) branch. *)
    ASM_SMT_TAC[CYCLO_SIZE_AB1]]);;

(* ------------------------------------------------------------------------- *)
(* THE p = 2 VALUATION BOUND.                                                *)
(*                                                                            *)
(* This is the 2-adic lifting-the-exponent that LTE_ODD (which requires        *)
(* 3 <= p via the Gauss-sum divisibility) does not cover.  Key observation:    *)
(* whenever 2 | cyclo a b n we have a, b BOTH ODD, and then the SQUARES        *)
(* A = a^2, B = b^2 satisfy 4 | A - B (both a-b and a+b are even), so the      *)
(* clean p=2 LTE holds WITHOUT the +v_2(a+b)-1 correction term:                *)
(*    v_2(A^m - B^m) = v_2(A - B) + v_2(m)   (A,B odd, 4 | A - B).             *)
(* The doubling step v_2(X^2 - Y^2) = v_2(X - Y) + 1 holds because             *)
(* 4 | X - Y forces X + Y == 2 (mod 4), i.e. v_2(X + Y) = 1.                    *)
(* ------------------------------------------------------------------------- *)

(* Doubling step: for odd X,Y with 4 | X-Y, v_2(X^2 - Y^2) = v_2(X-Y) + 1. *)
let LTE_TWO_STEP = prove
 (`!A B. ODD A /\ ODD B /\ B < A /\ 4 divides (A - B)
        ==> index 2 (A EXP 2 - B EXP 2) = index 2 (A - B) + 1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[A2_B2; LT_IMP_LE] THEN
  SUBGOAL_THEN `index 2 ((A - B) * (A + B)) = index 2 (A - B) + index 2 (A + B)` SUBST1_TAC THENL
   [MATCH_MP_TAC INDEX_MUL THEN REWRITE_TAC[PRIME_2] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EQ_ADD_LCANCEL] THEN
  SUBGOAL_THEN `2 divides (A + B) /\ ~(4 divides (A + B))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_2; EVEN_ADD; GSYM NOT_ODD];
      UNDISCH_TAC `4 divides A - B` THEN REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
      UNDISCH_TAC `ODD B` THEN REWRITE_TAC[GSYM NOT_EVEN; EVEN_EXISTS] THEN
      EXISTS_TAC `j - k:num` THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  REWRITE_TAC[INDEX_UNIQUE_ALT] THEN ASM_SMT_TAC[]);;

(* Full clean p=2 LTE: A,B odd, 4 | A-B, 1<=n                                  *)
(*   ==> v_2(A^n - B^n) = v_2(A - B) + v_2(n).   (No correction term.)          *)
(* By LTE_INDUCT, with LTE_TWO_STEP as the step for the pairs (A^m, B^m).       *)
let LTE_TWO = prove
 (`!A B n. ODD A /\ ODD B /\ B < A /\ 4 divides (A - B) /\ 1 <= n
        ==> index 2 (A EXP n - B EXP n) = index 2 (A - B) + index 2 n`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `1 <= n` THEN SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC LTE_INDUCT THEN ASM_SMT_TAC[PRIME_2; DIVIDES_2; DIVIDES_TRANS;
    LTE_TWO_STEP; ODD_EXP; EXP_MONO_LT_IMP; SUB_DIVIDES_EXP]);;

(* p=2 non-primitive valuation: same shape as NONPRIMITIVE_VALUATION but for   *)
(* p=2, via LTE_TWO applied to the base a^d, b^d (needs 4 | a^d - b^d).         *)
let NONPRIMITIVE_VALUATION_2 = prove
 (`!a b d n. ODD a /\ ODD b /\ b < a /\ 1 <= d /\ d divides n /\ d < n /\
             4 divides (a EXP d - b EXP d)
        ==> index 2 (a EXP n - b EXP n) =
            index 2 (a EXP d - b EXP d) + index 2 (n DIV d)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `e = n DIV d` THEN
  SUBGOAL_THEN `n = d * e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= e` ASSUME_TAC THENL
   [ASM_CASES_TAC `e = 0` THENL
     [UNDISCH_TAC `d < n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[EXP_EXP; LTE_TWO; ODD_EXP; EXP_MONO_LT_IMP]);;

(* THE p = 2 VALUATION BOUND.  If 2 | cyclo a b n then a,b are both odd; using  *)
(* the proper divisor d = 2 (n even) or d = 1 (n odd) in CYCLO_INDEX_BOUND_GEN, *)
(* with NONPRIMITIVE_VALUATION_2 / LTE_COPRIME for the valuation, one gets      *)
(* v_2(cyclo) <= v_2(n) (in fact v_2(n)-1 for n even, and 0 for n odd).         *)
let CYCLO_INDEX2_BOUND = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n
      ==> index 2 (cyclo a b n) <= index 2 n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `2 divides (cyclo a b n)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `index 2 (cyclo a b n) = 0` (fun th -> REWRITE_TAC[th; LE_0]) THEN
    ASM_SIMP_TAC[INDEX_EQ_0]] THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ODD a /\ ODD b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_EVEN; GSYM DIVIDES_2] THEN MATCH_MP_TAC PRIME_CYCLO_COPRIME THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[PRIME_2]; ALL_TAC] THEN
  MATCH_MP_TAC CYCLO_INDEX_BOUND_GEN THEN ASM_REWRITE_TAC[PRIME_2] THEN
  ASM_CASES_TAC `2 divides n` THENL
   [EXISTS_TAC `2` THEN
    SUBGOAL_THEN `2 divides (a - b) /\ 2 divides (a + b)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[DIVIDES_2; EVEN_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN `4 divides (a EXP 2 - b EXP 2)` ASSUME_TAC THENL
     [SUBGOAL_THEN `a EXP 2 - b EXP 2 = (a - b) * (a + b)` SUBST1_TAC THENL
       [MATCH_MP_TAC A2_B2 THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `4 = 2 * 2` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[NONPRIMITIVE_VALUATION_2];
    EXISTS_TAC `1` THEN
    SUBGOAL_THEN `index 2 n = 0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INDEX_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `2 divides (a - b)` ASSUME_TAC THENL
     [REWRITE_TAC[DIVIDES_2; EVEN_SUB] THEN ASM_REWRITE_TAC[GSYM NOT_ODD] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[EXP_1; DIV_1; DIVIDES_1; LE_REFL; ADD_CLAUSES] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL[`2`;`a:num`;`b:num`;`n - 1`]LTE_COPRIME) THEN
    ASM_SMT_TAC[PRIME_2; DIVIDES_2]]);;

let ZSIGMONDY_GE3 = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 3 <= n /\
           ~(n = 6 /\ a = 2 /\ b = 1)
           ==> ?p. primitive_divisor p a b n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CYCLO_PRIMITIVE_FROM_NONDIV) THEN
  ASM_SMT_TAC[CYCLO_SIZE_GT; DIVIDES_LE; CYCLO_INDEX2_BOUND]);;

(* ========================================================================= *)
(* MAIN THEOREM: assemble n=1, n=2 and n>=3 (via ZSIGMONDY_GE3).             *)
(* ========================================================================= *)

let ZSIGMONDY = prove
 (`!a b n. coprime(a,b) /\ b < a /\ 1 <= b /\ 1 <= n /\
           ~(n = 1 /\ a - b = 1) /\
           ~(n = 2 /\ (?j. a + b = 2 EXP j)) /\
           ~(n = 6 /\ a = 2 /\ b = 1)
           ==> ?p. primitive_divisor p a b n`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_SMT_TAC[ZSIG_N1];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 2` THENL
   [ASM_SMT_TAC[ZSIG_N2];
    ALL_TAC] THEN
  MATCH_MP_TAC ZSIGMONDY_GE3 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* Restore the interface and the type invention flag. *)
the_interface := zsigmondy_saved_interface;;
type_invention_error := zsigmondy_saved_tie;;
