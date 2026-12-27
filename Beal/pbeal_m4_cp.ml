(* ========================================================================= *)
(* The field C_p.                                                            *)
(*                                                                           *)
(* Source: WINDOWS Section 2.1 (C_p as the completion of an algebraic        *)
(* closure of Q_p); here C_p = pbeal_cp f is the completion of the algebraic *)
(* numbers for an absolute value f above p (Beal/pbeal_m4_defs.ml; its head  *)
(* names the papers).                                                        *)
(*                                                                           *)
(* Main statements (prime p, pbeal_pabs p f throughout):                     *)
(* - PBEAL_M4_CP: pbeal_cp f is a field of characteristic 0 with the         *)
(*   nonarchimedean absolute value pbeal_cnorm f; pbeal_cemb f is a ring     *)
(*   homomorphism from the algebraic numbers with norm f; the norm of p is   *)
(*   1/p.                                                                    *)
(* - PBEAL_M4_CP_ROOT: every element of the unit ball has a p-th root in the *)
(*   unit ball (C_p is algebraically closed).                                *)
(* - PBEAL_M4_CP_DENSE: the algebraic numbers are dense.                     *)
(* - PBEAL_M4_CP_SERIES: a series with terms of norm at most p^-i converges, *)
(*   with the natural bound for the remainder (completeness as it is used).  *)
(* - PBEAL_M4_CP_POW_CONG: for x, y in the unit ball, x = y modulo p^(i+1)   *)
(*   implies x^p = y^p modulo p^(i+2).                                       *)
(*                                                                           *)
(* Calculus:                                                                 *)
(* The calculus of the norm of C_p for all later files. Every lemma of       *)
(* the list down to PBEAL_M4_CP_RMUL_BOUND is derived from PBEAL_M4_CP and   *)
(* generic lemmas of the tree; the further facts at the end rest on the      *)
(* library theorems for the completion and on the other main statements of   *)
(* this file.                                                                *)
(* Notation of this list only: K = pbeal_cp f, N = pbeal_cnorm f,            *)
(* E = pbeal_cemb f, A = algebraic_numbers; "x IN K"                         *)
(* is x IN ring_carrier(pbeal_cp f), "t IN A" is t IN ring_carrier           *)
(* algebraic_numbers; 0, 1, num n, int n, neg x, inv x, x + y, x - y,        *)
(* x * y, x / y, x^n are ring_0 K, ring_1 K, ring_of_num K n,                *)
(* ring_of_int K n, ring_neg K x, ring_inv K x, ring_add K x y,              *)
(* ring_sub K x y, ring_mul K x y, ring_div K x y, ring_pow K x n;           *)
(* x, y, z are elements of C_p, t, u complex numbers, e, a, b, c real        *)
(* numbers, n, i natural numbers unless said.                                *)
(* Every statement is closed by universal quantifiers (!p f ... in the       *)
(* order p f x y z t u n i k e a b c s g as far as they occur) and has the   *)
(* form                                                                      *)
(*   prime p /\ pbeal_pabs p f /\ (hypotheses shown) ==> conclusion shown    *)
(* except those marked [no hyp], which are as shown. Use them with           *)
(* MATCH_MP_TAC and EXISTS_TAC of the prime p, with MP_TAC(SPECL [...] th)   *)
(* or with ASM_SIMP_TAC[...] when the assumptions prime p and pbeal_pabs     *)
(* p f are present with the variable names p and f.                          *)
(*  Structure                                                                *)
(*   PBEAL_M4_CP_FACTS      field K /\ integral_domain K /\                  *)
(*                          ~(ring_1 K = ring_0 K) /\ ring_char K = 0 /\     *)
(*                          absolute_value K N /\                            *)
(*                          nonarchimedean_absolute_value K N /\             *)
(*                          ring_homomorphism(A,K) E /\                      *)
(*                          ring_monomorphism(A,K) E                         *)
(*   PBEAL_M4_CP_FIELD      field K                                          *)
(*   PBEAL_M4_CP_DOMAIN     integral_domain K                                *)
(*  Tactics                                                                  *)
(*   PBEAL_M4_CP_FACTS_TAC  adds the eight facts of PBEAL_M4_CP_FACTS to the *)
(*                          assumptions of a goal that has the assumptions   *)
(*                          prime p and pbeal_pabs p f (variables p and f)   *)
(*   PBEAL_M4_CP_CARRIER_TAC   proves goals t IN K, and conjunctions of      *)
(*                          them, by the closure rules to any depth (the     *)
(*                          simplifier with PBEAL_M4_CP_CARRIER stops at     *)
(*                          depth 3); atoms from the assumptions, also from  *)
(*                          quantified ones such as !n. b n IN K; it knows   *)
(*                          ring_sum, ring_product and E t (for E t it needs *)
(*                          the assumptions pbeal_pabs p f, prime p and      *)
(*                          proves t IN A by PBEAL_M3_ALG_TAC); what it      *)
(*                          cannot prove is left as subgoals                 *)
(*   PBEAL_M4_CP_RING_TAC   proves a goal that follows, in every commutative *)
(*                          ring, from the equations between elements of C_p *)
(*                          among the assumptions (atoms may be any terms,   *)
(*                          also ring_inv K x); the carrier conditions of    *)
(*                          the atoms by PBEAL_M4_CP_CARRIER_TAC, those not  *)
(*                          proved are left as subgoals. Use it in place of  *)
(*                          RING_TAC and RING_RULE, which fail (tryfind)     *)
(*                          when the ring is not a variable; FIELD_TAC needs *)
(*                          the ring to be the variable f:A ring. For        *)
(*                          inverses add the equation x * inv x = 1          *)
(*                          (FIELD_MUL_RINV, FIELD_MUL_LINV) to the          *)
(*                          assumptions first and rewrite with ring_div      *)
(*  Membership in the carrier                                                *)
(*   PBEAL_M4_CP_CARRIER    [no hyp] a conjunction for SIMP_TAC, each        *)
(*                          clause quantified over f and its variables:      *)
(*                          0 IN K; 1 IN K; num n IN K; int n IN K;          *)
(*                          x IN K ==> neg x IN K; x IN K ==> inv x IN K;    *)
(*                          x IN K ==> x^n IN K; x IN K /\ y IN K ==>        *)
(*                          x + y IN K, the same for x - y, x * y, x / y;    *)
(*                          ring_sum K s g IN K; ring_product K s g IN K     *)
(*   PBEAL_M4_CP_CEMB_IN    t IN A ==> E t IN K                              *)
(*  The norm                                                                 *)
(*   PBEAL_M4_CP_NORM_0     N 0 = &0                                         *)
(*   PBEAL_M4_CP_NORM_1     N 1 = &1                                         *)
(*   PBEAL_M4_CP_NORM_POS   x IN K ==> &0 <= N x                             *)
(*   PBEAL_M4_CP_NORM_EQ_0  x IN K ==> (N x = &0 <=> x = 0)                  *)
(*   PBEAL_M4_CP_NORM_POS_LT   x IN K /\ ~(x = 0) ==> &0 < N x               *)
(*   PBEAL_M4_CP_NORM_NEG   x IN K ==> N(neg x) = N x                        *)
(*   PBEAL_M4_CP_NORM_SUB_SYM  x IN K /\ y IN K ==> N(x - y) = N(y - x)      *)
(*   PBEAL_M4_CP_NORM_MUL   x IN K /\ y IN K ==> N(x * y) = N x * N y        *)
(*   PBEAL_M4_CP_NORM_POW   x IN K ==> N(x^n) = N x pow n                    *)
(*   PBEAL_M4_CP_NORM_INV   x IN K ==> N(inv x) = inv(N x)                   *)
(*   PBEAL_M4_CP_NORM_DIV   x IN K /\ y IN K ==> N(x / y) = N x / N y        *)
(*   PBEAL_M4_CP_NORM_CLAUSES  the conjunction of PBEAL_M4_CP_NORM_0,        *)
(*                          _NORM_1, _NORM_POS, _NORM_EQ_0, _NORM_NEG,       *)
(*                          _NORM_MUL, _NORM_POW, _NORM_INV, _NORM_DIV,      *)
(*                          _CEMB_NORM, _NORM_P in this order, each clause   *)
(*                          with its own quantifiers (!x. ..., !x y. ...,    *)
(*                          !x n. ..., !t. ...), for ASM_SIMP_TAC or         *)
(*                          STRIP_ASSUME_TAC                                 *)
(*  The ultrametric inequality (x IN K /\ y IN K is assumed in all)          *)
(*   PBEAL_M4_CP_ADD_LE     N(x + y) <= max (N x) (N y)                      *)
(*   PBEAL_M4_CP_SUB_LE     N(x - y) <= max (N x) (N y)                      *)
(*   PBEAL_M4_CP_ADD_BOUND  N x <= e /\ N y <= e ==> N(x + y) <= e           *)
(*   PBEAL_M4_CP_SUB_BOUND  N x <= e /\ N y <= e ==> N(x - y) <= e           *)
(*   PBEAL_M4_CP_ADD_BOUND_LT  N x < e /\ N y < e ==> N(x + y) < e           *)
(*   PBEAL_M4_CP_SUB_BOUND_LT  N x < e /\ N y < e ==> N(x - y) < e           *)
(*   PBEAL_M4_CP_SUB_STRICT N y < N x ==> N(x - y) = N x /\ N(y - x) = N x   *)
(*   PBEAL_M4_CP_MUL_BOUND  N x <= a /\ N y <= b ==> N(x * y) <= a * b       *)
(*   PBEAL_M4_CP_MUL_LE     N x <= e /\ N y <= &1                            *)
(*                          ==> N(x * y) <= e /\ N(y * x) <= e               *)
(*   PBEAL_M4_CP_POW_BOUND  (x IN K only) N x <= e ==> N(x^n) <= e pow n     *)
(*   PBEAL_M4_CP_SUM_BOUND  (quantifiers !p f s g e, s:K->bool, g:K->cp)     *)
(*                          FINITE s /\ &0 <= e /\                           *)
(*                          (!i. i IN s ==> g i IN K /\ N(g i) <= e)         *)
(*                          ==> N(ring_sum K s g) <= e                       *)
(*  Integers                                                                 *)
(*   PBEAL_M4_CP_NORM_NUM   N(num n) <= &1                                   *)
(*   PBEAL_M4_CP_NORM_INT   N(int n) <= &1          (n an integer)           *)
(*   PBEAL_M4_CP_NORM_NUM_EQ   (!n. N(num n) = f(Cx(&n))) /\                 *)
(*                          (!n. N(int n) = f(Cx(real_of_int n)))            *)
(*   PBEAL_M4_CP_NORM_COPRIME  (!n. ~(p divides n) ==> N(num n) = &1) /\     *)
(*                          (!n. ~(&p divides n) ==> N(int n) = &1)          *)
(*   PBEAL_M4_CP_NORM_P     N(num p) = inv(&p)                               *)
(*   PBEAL_M4_CP_NORM_P_POW N((num p)^i) = inv(&p pow i)                     *)
(*   PBEAL_M4_CP_NORM_PPOW  N(num (p EXP i)) = inv(&p pow i)                 *)
(*   PBEAL_M4_CP_NUM_EQ_0   (!n. num n = 0 <=> n = 0) /\                     *)
(*                          (!n. int n = 0 <=> n = &0) /\ ~(num p = 0)       *)
(*  The embedding of the algebraic numbers                                   *)
(*   PBEAL_M4_CP_CEMB_0     E(Cx(&0)) = 0                                    *)
(*   PBEAL_M4_CP_CEMB_1     E(Cx(&1)) = 1                                    *)
(*   PBEAL_M4_CP_CEMB_NUM   E(Cx(&n)) = num n                                *)
(*   PBEAL_M4_CP_CEMB_INT   E(Cx(real_of_int n)) = int n    (n an integer)   *)
(*   PBEAL_M4_CP_CEMB_ADD   t IN A /\ u IN A ==> E(t + u) = E t + E u        *)
(*   PBEAL_M4_CP_CEMB_SUB   t IN A /\ u IN A ==> E(t - u) = E t - E u        *)
(*   PBEAL_M4_CP_CEMB_MUL   t IN A /\ u IN A ==> E(t * u) = E t * E u        *)
(*   PBEAL_M4_CP_CEMB_POW   t IN A ==> E(t pow n) = (E t)^n                  *)
(*   PBEAL_M4_CP_CEMB_CLAUSES  the conjunction of eleven clauses, each with  *)
(*                          its quantifiers: the eight statements above in   *)
(*                          this order and, as the fifth, the tenth and the  *)
(*                          last clause, t IN A ==> E(--t) = neg(E t),       *)
(*                          t IN A ==> E(inv t) = inv(E t),                  *)
(*                          t IN A /\ u IN A ==> E(t / u) = E t / E u        *)
(*   PBEAL_M4_CP_CEMB_EQ_0  t IN A ==> (E t = 0 <=> t = Cx(&0))              *)
(*   PBEAL_M4_CP_CEMB_NORM  t IN A ==> N(E t) = f t                          *)
(*  The prime as a real number                                               *)
(*   PBEAL_M4_CP_PRIME_REAL [no hyp] !p. prime p ==> &1 < &p /\ &0 < &p /\   *)
(*                          ~(&p = &1) /\ &0 < log(&p) /\                    *)
(*                          ~(log(&p) = &0) /\ &0 < inv(&p) /\               *)
(*                          inv(&p) < &1                                     *)
(*  The unit ball                                                            *)
(*   PBEAL_M4_CP_BALL       a conjunction for ASM_SIMP_TAC: N 0 <= &1;       *)
(*                          N 1 <= &1; !n. N(num n) <= &1;                   *)
(*                          !n. N(int n) <= &1;                              *)
(*                          !t. t IN A /\ f t <= &1 ==> N(E t) <= &1;        *)
(*                          !x. x IN K /\ N x <= &1 ==> N(neg x) <= &1;      *)
(*                          !x n. x IN K /\ N x <= &1 ==> N(x^n) <= &1;      *)
(*                          !x y. x IN K /\ y IN K /\ N x <= &1 /\           *)
(*                          N y <= &1 ==> N(x + y) <= &1, the same for       *)
(*                          x - y and x * y; !s g. FINITE s /\               *)
(*                          (!i. i IN s ==> g i IN K /\ N(g i) <= &1)        *)
(*                          ==> N(ring_sum K s g) <= &1                      *)
(*  Products with an element of the unit ball                                *)
(*   PBEAL_M4_CP_LMUL_BOUND x IN K /\ y IN K /\ N x <= &1 /\ N y <= e        *)
(*                          ==> N(x * y) <= e                                *)
(*   PBEAL_M4_CP_RMUL_BOUND x IN K /\ y IN K /\ N x <= e /\ N y <= &1        *)
(*                          ==> N(x * y) <= e                                *)
(*  Further facts (from the library theorems on the completion)              *)
(*   PBEAL_M4_CP_ALGCLOSED  algebraically_closed_field K                     *)
(*   PBEAL_M4_CP_NTH_ROOT   x IN K /\ ~(n = 0)                               *)
(*                          ==> ?y. y IN K /\ y^n = x /\                     *)
(*                                  N y pow n = N x /\                       *)
(*                                  (N x <= &1 ==> N y <= &1)                *)
(*   PBEAL_M4_CP_MCOMPLETE  mcomplete(absolute_value_metric K N)             *)
(*   PBEAL_M4_CP_COMPLETE   (s:num->cp) (!n. s n IN K) /\                    *)
(*                          (!e. &0 < e ==> ?N. !m n. N <= m /\ N <= n       *)
(*                                          ==> N(s m - s n) < e)            *)
(*                          ==> ?l. l IN K /\                                *)
(*                                  !e. &0 < e ==> ?N. !n. N <= n            *)
(*                                                 ==> N(s n - l) < e        *)
(*   PBEAL_M4_CP_POW_EXPAND x IN K /\ y IN K /\ N x <= &1 /\ N y <= &1       *)
(*                          ==> N((x^(SUC n) - y^(SUC n)) -                  *)
(*                                num(SUC n) * ((x - y) * y^n))              *)
(*                              <= N(x - y) pow 2                            *)
(*   PBEAL_M4_CP_SERIES_TAIL   (c:num->cp)                                   *)
(*                          (!i. c i IN K /\ N(c i) <= inv(&p pow i))        *)
(*                          ==> !m d. N(ring_sum K (0..m+d) c -              *)
(*                                      ring_sum K (0..m) c)                 *)
(*                                    <= inv(&p pow (m + 1))                 *)
(*   PBEAL_M4_CP_POW_CONG_ITER x IN K /\ y IN K /\ N x <= &1 /\ N y <= &1 /\ *)
(*                          N(x - y) <= inv(&p pow (i + 1))                  *)
(*                          ==> N(x^(p EXP k) - y^(p EXP k))                 *)
(*                              <= inv(&p pow (i + k + 1))                   *)
(*   PBEAL_M4_CP_SMALL_EQ_0 x IN K /\ (!k. N x <= inv(&p pow k)) ==> x = 0   *)
(*   PBEAL_M4_CP_SMALL_EQ   x IN K /\ y IN K /\                              *)
(*                          (!k. N(x - y) <= inv(&p pow k)) ==> x = y        *)
(*                                                                           *)
(* Proofs. PBEAL_M4_CP: the library theorems for abv_completion; the         *)
(* characteristic through the embedding, which is injective.                 *)
(* PBEAL_M4_CP_ROOT: the completion is algebraically closed                  *)
(* (PBEAL_M4_CP_ALGCLOSED, _NTH_ROOT). PBEAL_M4_CP_DENSE: an element is the  *)
(* class of a Cauchy sequence, approximated by its terms.                    *)
(* PBEAL_M4_CP_SERIES: the partial sums stay within p^-(m+1) of the m-th     *)
(* one (PBEAL_M4_CP_SERIES_TAIL), so they are a Cauchy sequence, and C_p is  *)
(* complete (PBEAL_M4_CP_COMPLETE). PBEAL_M4_CP_POW_CONG: by the             *)
(* first-order expansion PBEAL_M4_CP_POW_EXPAND: x^p - y^p is                *)
(* p (x - y) y^(p-1) up to an element of norm at most |x - y|^2              *)
(* (RING_FRESHMAN_DIVIDES gives a congruence modulo p only, and              *)
(* divisibility in a field says nothing).                                    *)
(*                                                                           *)
(* Inputs: ABV_COMPLETION_FIELD, ABV_COMPLETION_NORM_COE,                    *)
(* ABV_COMPLETION_COE_HOMOMORPHISM,                                          *)
(* ABV_COMPLETION_ISULTRAMETRICDIST_OF_ISNONARCHIMEDEAN                      *)
(* (FLT/abvcompletion.ml), ABV_COMPLETION_COE_APPROX,                        *)
(* ABV_COMPLETION_MCOMPLETE (FLT/abvcompletioncomplete.ml),                  *)
(* ABV_COMPLETION_ALGEBRAICALLY_CLOSED (FLT/padiccp.ml),                     *)
(* ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS (ANT/algebraic_numbers.ml),  *)
(* PBEAL_M3_PABS_COPRIME, PBEAL_M3_ALG_INT and the tactic                    *)
(* PBEAL_M3_ALG_TAC of Beal/pbeal_m3_coeff_a.ml.                             *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 66 of the 97 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

needs "Beal/pbeal_local_defs.ml";;
needs "Beal/pbeal_m4_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/pbeal_m3_coeff_a.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The field, its norm and the embedding of the algebraic numbers.           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_CP = prove
 (`!p f. prime p /\ pbeal_pabs p f
        ==> field(pbeal_cp f) /\ ring_char(pbeal_cp f) = 0 /\
            nonarchimedean_absolute_value (pbeal_cp f) (pbeal_cnorm f) /\
            ring_homomorphism(algebraic_numbers,pbeal_cp f) (pbeal_cemb f) /\
            (!t. t IN ring_carrier algebraic_numbers
                 ==> pbeal_cnorm f (pbeal_cemb f t) = f t) /\
            pbeal_cnorm f (ring_of_num (pbeal_cp f) p) = inv(&p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_pabs] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REWRITE_TAC[pbeal_cp; pbeal_cnorm; pbeal_cemb] THEN
  ASM_SMT_TAC[ABV_COMPLETION_FIELD;
    ABV_COMPLETION_ISULTRAMETRICDIST_OF_ISNONARCHIMEDEAN;
    ABV_COMPLETION_COE_HOMOMORPHISM; FIELD_ALGEBRAIC_NUMBERS;
    ABV_COMPLETION_NORM_COE; FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
    FIELD_IMP_NONTRIVIAL_RING; RING_CHAR_MONOMORPHIC_IMAGE;
    RING_CHAR_ALGEBRAIC_NUMBERS; RING_HOMOMORPHISM_RING_OF_NUM;
    ALGEBRAIC_NUMBERS_ARITH; ALGEBRAIC_NUMBERS_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* The calculus of the norm (listed in the header). Everything               *)
(* here is derived from PBEAL_M4_CP and generic lemmas of the tree.          *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_CP_FACTS = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> field(pbeal_cp f) /\
             integral_domain(pbeal_cp f) /\
             ~(ring_1(pbeal_cp f) = ring_0(pbeal_cp f)) /\
             ring_char(pbeal_cp f) = 0 /\
             absolute_value (pbeal_cp f) (pbeal_cnorm f) /\
             nonarchimedean_absolute_value (pbeal_cp f) (pbeal_cnorm f) /\
             ring_homomorphism(algebraic_numbers,pbeal_cp f) (pbeal_cemb f) /\
             ring_monomorphism(algebraic_numbers,pbeal_cp f) (pbeal_cemb f)`,
  ASM_SMT_TAC[PBEAL_M4_CP; FIELD_IMP_INTEGRAL_DOMAIN; FIELD_NONTRIVIAL;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
    FIELD_ALGEBRAIC_NUMBERS; FIELD_IMP_NONTRIVIAL_RING]);;

(* The facts as assumptions (the goal must have prime p and pbeal_pabs p f   *)
(* among its assumptions, with these variable names).                        *)

let PBEAL_M4_CP_FACTS_TAC : tactic =
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC];;

let PBEAL_M4_CP_FIELD = prove
 (`!p f. prime p /\ pbeal_pabs p f ==> field(pbeal_cp f)`,
  SIMP_TAC[PBEAL_M4_CP_FACTS]);;

let PBEAL_M4_CP_DOMAIN = prove
 (`!p f. prime p /\ pbeal_pabs p f ==> integral_domain(pbeal_cp f)`,
  SIMP_TAC[PBEAL_M4_CP_FACTS]);;

(* Membership in the carrier.                                                *)

let PBEAL_M4_CP_CARRIER = prove
 (`(!f. ring_0(pbeal_cp f) IN ring_carrier(pbeal_cp f)) /\
   (!f. ring_1(pbeal_cp f) IN ring_carrier(pbeal_cp f)) /\
   (!f n. ring_of_num (pbeal_cp f) n IN ring_carrier(pbeal_cp f)) /\
   (!f n. ring_of_int (pbeal_cp f) n IN ring_carrier(pbeal_cp f)) /\
   (!f x. x IN ring_carrier(pbeal_cp f)
          ==> ring_neg (pbeal_cp f) x IN ring_carrier(pbeal_cp f)) /\
   (!f x. x IN ring_carrier(pbeal_cp f)
          ==> ring_inv (pbeal_cp f) x IN ring_carrier(pbeal_cp f)) /\
   (!f x n. x IN ring_carrier(pbeal_cp f)
            ==> ring_pow (pbeal_cp f) x n IN ring_carrier(pbeal_cp f)) /\
   (!f x y. x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f)
            ==> ring_add (pbeal_cp f) x y IN ring_carrier(pbeal_cp f)) /\
   (!f x y. x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f)
            ==> ring_sub (pbeal_cp f) x y IN ring_carrier(pbeal_cp f)) /\
   (!f x y. x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f)
            ==> ring_mul (pbeal_cp f) x y IN ring_carrier(pbeal_cp f)) /\
   (!f x y. x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f)
            ==> ring_div (pbeal_cp f) x y IN ring_carrier(pbeal_cp f)) /\
   (!f (s:K->bool) g.
        ring_sum (pbeal_cp f) s g IN ring_carrier(pbeal_cp f)) /\
   (!f (s:K->bool) g.
        ring_product (pbeal_cp f) s g IN ring_carrier(pbeal_cp f))`,
  SIMP_TAC[RING_0; RING_1; RING_OF_NUM; RING_OF_INT; RING_NEG; RING_INV;
           RING_POW; RING_ADD; RING_SUB; RING_MUL; RING_DIV; RING_SUM;
           RING_PRODUCT]);;

let PBEAL_M4_CP_CEMB_IN = prove
 (`!p f t. prime p /\ pbeal_pabs p f /\ t IN ring_carrier algebraic_numbers
           ==> pbeal_cemb f t IN ring_carrier(pbeal_cp f)`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* Two tactics. PBEAL_M4_CP_CARRIER_TAC proves goals (or conjunctions of      *)
(* goals) t IN ring_carrier(pbeal_cp f) by the closure rules, to any depth   *)
(* (the simplifier with PBEAL_M4_CP_CARRIER gives up at depth 3); it uses    *)
(* the assumptions for the atoms (also quantified ones, through the          *)
(* simplifier), knows ring_sum and ring_product, and for pbeal_cemb f t it   *)
(* uses an assumption pbeal_pabs p f, prime p and PBEAL_M3_ALG_TAC; what it  *)
(* cannot prove is left as subgoals.                                         *)
(* PBEAL_M4_CP_RING_TAC is for ring identities in pbeal_cp f: RING_RULE and  *)
(* RING_TAC of Library/ringtheory.ml need the ring to be a variable (and     *)
(* FIELD_TAC needs it to be the variable f:A ring), so they fail on goals    *)
(* that mention the ring pbeal_cp f. This tactic proves a goal that is a     *)
(* consequence, in every commutative ring, of the equations between          *)
(* elements of C_p among the assumptions: it replaces the ring by a          *)
(* variable, calls RING_RULE and proves the carrier conditions for the atoms *)
(* with PBEAL_M4_CP_CARRIER_TAC; those it cannot prove are left as subgoals. *)

let PBEAL_M4_CP_CARRIER_TAC : tactic =
  let cemb_tac : tactic = fun (asl,w as gl) ->
    match w with
      Comb(Comb(Const("IN",_),Comb(Comb(Const("pbeal_cemb",_),f),t)),_) ->
        let pth = snd(find (fun (_,th) ->
          match concl th with
            Comb(Comb(Const("pbeal_pabs",_),_),f') -> f' = f
          | _ -> false) asl) in
        (MATCH_MP_TAC PBEAL_M4_CP_CEMB_IN THEN
         EXISTS_TAC (rand(rator(concl pth))) THEN ASM_REWRITE_TAC[] THEN
         TRY PBEAL_M3_ALG_TAC) gl
    | _ -> failwith "PBEAL_M4_CP_CARRIER_TAC" in
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC THEN
  TRY(MATCH_ACCEPT_TAC RING_SUM ORELSE MATCH_ACCEPT_TAC RING_PRODUCT ORELSE
      cemb_tac ORELSE (ASM_SIMP_TAC[] THEN NO_TAC));;

let PBEAL_M4_CP_RING_TAC : tactic =
  let is_cp t =
    match t with Comb(Const("pbeal_cp",_),_) -> true | _ -> false in
  fun (asl,w as gl) ->
    let ktm = find_term is_cp w in
    let kty = type_of ktm in
    let ety = hd(snd(dest_type kty)) in
    let avoid = itlist (union o frees o concl o snd) asl (frees w) in
    let rv = variant avoid (mk_var("r",kty)) in
    let eqs = filter (fun (_,th) ->
      let c = concl th in is_eq c && type_of(lhs c) = ety) asl in
    let w' = itlist (fun (_,th) w -> mk_imp(concl th,w)) eqs w in
    let th = INST [ktm,rv] (RING_RULE (subst [rv,ktm] w')) in
    (MAP_EVERY (fun (_,th) -> MP_TAC th) (rev eqs) THEN
     (MATCH_ACCEPT_TAC th ORELSE
      (MATCH_MP_TAC th THEN PBEAL_M4_CP_CARRIER_TAC))) gl;;

(* The norm of 0, 1, negatives, products, powers, inverses, quotients.       *)

let PBEAL_M4_CP_NORM_0 = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> pbeal_cnorm f (ring_0(pbeal_cp f)) = &0`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_0 THEN ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_NORM_1 = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> pbeal_cnorm f (ring_1(pbeal_cp f)) = &1`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_NORM_POS = prove
 (`!p f x. prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f)
           ==> &0 <= pbeal_cnorm f x`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_POS]);;

let PBEAL_M4_CP_NORM_EQ_0 = prove
 (`!p f x. prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f)
           ==> (pbeal_cnorm f x = &0 <=> x = ring_0(pbeal_cp f))`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_EQ_0 THEN ASM_REWRITE_TAC[ETA_AX]);;

let PBEAL_M4_CP_NORM_POS_LT = prove
 (`!p f x. prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f) /\
           ~(x = ring_0(pbeal_cp f))
           ==> &0 < pbeal_cnorm f x`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_POS_LT]);;

let PBEAL_M4_CP_NORM_NEG = prove
 (`!p f x. prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f)
           ==> pbeal_cnorm f (ring_neg (pbeal_cp f) x) = pbeal_cnorm f x`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_NEG THEN ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_NORM_SUB_SYM = prove
 (`!p f x y. prime p /\ pbeal_pabs p f /\
             x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f)
             ==> pbeal_cnorm f (ring_sub (pbeal_cp f) x y) =
                 pbeal_cnorm f (ring_sub (pbeal_cp f) y x)`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_SUB THEN ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_NORM_MUL = prove
 (`!p f x y. prime p /\ pbeal_pabs p f /\
             x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f)
             ==> pbeal_cnorm f (ring_mul (pbeal_cp f) x y) =
                 pbeal_cnorm f x * pbeal_cnorm f y`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_NORM_POW = prove
 (`!p f x n. prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f)
             ==> pbeal_cnorm f (ring_pow (pbeal_cp f) x n) =
                 pbeal_cnorm f x pow n`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_NORM_INV = prove
 (`!p f x. prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f)
           ==> pbeal_cnorm f (ring_inv (pbeal_cp f) x) =
               inv(pbeal_cnorm f x)`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_INV THEN ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_NORM_DIV = prove
 (`!p f x y. prime p /\ pbeal_pabs p f /\
             x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f)
             ==> pbeal_cnorm f (ring_div (pbeal_cp f) x y) =
                 pbeal_cnorm f x / pbeal_cnorm f y`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_DIV THEN ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_NORM_CLAUSES = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> pbeal_cnorm f (ring_0(pbeal_cp f)) = &0 /\
             pbeal_cnorm f (ring_1(pbeal_cp f)) = &1 /\
             (!x. x IN ring_carrier(pbeal_cp f) ==> &0 <= pbeal_cnorm f x) /\
             (!x. x IN ring_carrier(pbeal_cp f)
                  ==> (pbeal_cnorm f x = &0 <=> x = ring_0(pbeal_cp f))) /\
             (!x. x IN ring_carrier(pbeal_cp f)
                  ==> pbeal_cnorm f (ring_neg (pbeal_cp f) x) =
                      pbeal_cnorm f x) /\
             (!x y. x IN ring_carrier(pbeal_cp f) /\
                    y IN ring_carrier(pbeal_cp f)
                    ==> pbeal_cnorm f (ring_mul (pbeal_cp f) x y) =
                        pbeal_cnorm f x * pbeal_cnorm f y) /\
             (!x n. x IN ring_carrier(pbeal_cp f)
                    ==> pbeal_cnorm f (ring_pow (pbeal_cp f) x n) =
                        pbeal_cnorm f x pow n) /\
             (!x. x IN ring_carrier(pbeal_cp f)
                  ==> pbeal_cnorm f (ring_inv (pbeal_cp f) x) =
                      inv(pbeal_cnorm f x)) /\
             (!x y. x IN ring_carrier(pbeal_cp f) /\
                    y IN ring_carrier(pbeal_cp f)
                    ==> pbeal_cnorm f (ring_div (pbeal_cp f) x y) =
                        pbeal_cnorm f x / pbeal_cnorm f y) /\
             (!t. t IN ring_carrier algebraic_numbers
                  ==> pbeal_cnorm f (pbeal_cemb f t) = f t) /\
             pbeal_cnorm f (ring_of_num (pbeal_cp f) p) = inv(&p)`,
  ASM_SMT_TAC[PBEAL_M4_CP_NORM_0; PBEAL_M4_CP_NORM_1; PBEAL_M4_CP_NORM_POS;
    PBEAL_M4_CP_NORM_EQ_0; PBEAL_M4_CP_NORM_NEG; PBEAL_M4_CP_NORM_MUL;
    PBEAL_M4_CP_NORM_POW; PBEAL_M4_CP_NORM_INV; PBEAL_M4_CP_NORM_DIV;
    PBEAL_M4_CP]);;

(* The ultrametric inequality, with its equality case.                       *)

let PBEAL_M4_CP_ADD_LE = prove
 (`!p f x y. prime p /\ pbeal_pabs p f /\
             x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f)
             ==> pbeal_cnorm f (ring_add (pbeal_cp f) x y)
                 <= max (pbeal_cnorm f x) (pbeal_cnorm f y)`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE THEN
  ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_SUB_LE = prove
 (`!p f x y. prime p /\ pbeal_pabs p f /\
             x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f)
             ==> pbeal_cnorm f (ring_sub (pbeal_cp f) x y)
                 <= max (pbeal_cnorm f x) (pbeal_cnorm f y)`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE THEN
  ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_ADD_BOUND = prove
 (`!p f x y e. prime p /\ pbeal_pabs p f /\
               x IN ring_carrier(pbeal_cp f) /\
               y IN ring_carrier(pbeal_cp f) /\
               pbeal_cnorm f x <= e /\ pbeal_cnorm f y <= e
               ==> pbeal_cnorm f (ring_add (pbeal_cp f) x y) <= e`,
  ASM_SMT_TAC[PBEAL_M4_CP_ADD_LE]);;

let PBEAL_M4_CP_SUB_BOUND = prove
 (`!p f x y e. prime p /\ pbeal_pabs p f /\
               x IN ring_carrier(pbeal_cp f) /\
               y IN ring_carrier(pbeal_cp f) /\
               pbeal_cnorm f x <= e /\ pbeal_cnorm f y <= e
               ==> pbeal_cnorm f (ring_sub (pbeal_cp f) x y) <= e`,
  ASM_SMT_TAC[PBEAL_M4_CP_SUB_LE]);;

let PBEAL_M4_CP_ADD_BOUND_LT = prove
 (`!p f x y e. prime p /\ pbeal_pabs p f /\
               x IN ring_carrier(pbeal_cp f) /\
               y IN ring_carrier(pbeal_cp f) /\
               pbeal_cnorm f x < e /\ pbeal_cnorm f y < e
               ==> pbeal_cnorm f (ring_add (pbeal_cp f) x y) < e`,
  ASM_SMT_TAC[PBEAL_M4_CP_ADD_LE]);;

let PBEAL_M4_CP_SUB_BOUND_LT = prove
 (`!p f x y e. prime p /\ pbeal_pabs p f /\
               x IN ring_carrier(pbeal_cp f) /\
               y IN ring_carrier(pbeal_cp f) /\
               pbeal_cnorm f x < e /\ pbeal_cnorm f y < e
               ==> pbeal_cnorm f (ring_sub (pbeal_cp f) x y) < e`,
  ASM_SMT_TAC[PBEAL_M4_CP_SUB_LE]);;

let PBEAL_M4_CP_SUB_STRICT = prove
 (`!p f x y. prime p /\ pbeal_pabs p f /\
             x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f) /\
             pbeal_cnorm f y < pbeal_cnorm f x
             ==> pbeal_cnorm f (ring_sub (pbeal_cp f) x y) = pbeal_cnorm f x /\
                 pbeal_cnorm f (ring_sub (pbeal_cp f) y x) = pbeal_cnorm f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `y:cp`; `x:cp`]
    PBEAL_M4_CP_NORM_SUB_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_STRICT THEN
  ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_SUM_BOUND = prove
 (`!p f (s:K->bool) (g:K->cp) e.
        prime p /\ pbeal_pabs p f /\ FINITE s /\ &0 <= e /\
        (!i. i IN s ==> g i IN ring_carrier(pbeal_cp f) /\
                        pbeal_cnorm f (g i) <= e)
        ==> pbeal_cnorm f (ring_sum (pbeal_cp f) s g) <= e`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
  ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_SUB_TRANS = prove
 (`!p f x y z e.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f) /\
        z IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) x y) <= e /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) y z) <= e
        ==> pbeal_cnorm f (ring_sub (pbeal_cp f) x z) <= e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f) x z =
    ring_add (pbeal_cp f) (ring_sub (pbeal_cp f) x y)
                          (ring_sub (pbeal_cp f) y z)`
  SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC PBEAL_M4_CP_ADD_BOUND THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[RING_SUB]);;

let PBEAL_M4_CP_MUL_BOUND = prove
 (`!p f x y a b.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f x <= a /\ pbeal_cnorm f y <= b
        ==> pbeal_cnorm f (ring_mul (pbeal_cp f) x y) <= a * b`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_MUL_LE = prove
 (`!p f x y e.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f x <= e /\ pbeal_cnorm f y <= &1
        ==> pbeal_cnorm f (ring_mul (pbeal_cp f) x y) <= e /\
            pbeal_cnorm f (ring_mul (pbeal_cp f) y x) <= e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `x:cp`; `y:cp`; `e:real`; `&1`]
    PBEAL_M4_CP_MUL_BOUND) THEN
  ASM_SMT_TAC[PBEAL_M4_CP_MUL_BOUND; REAL_MUL_RID]);;

let PBEAL_M4_CP_LMUL_BOUND = prove
 (`!p f x y e.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= e
        ==> pbeal_cnorm f (ring_mul (pbeal_cp f) x y) <= e`,
  ASM_SMT_TAC[PBEAL_M4_CP_MUL_LE]);;

let PBEAL_M4_CP_RMUL_BOUND = prove
 (`!p f x y e.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f x <= e /\ pbeal_cnorm f y <= &1
        ==> pbeal_cnorm f (ring_mul (pbeal_cp f) x y) <= e`,
  ASM_SMT_TAC[PBEAL_M4_CP_MUL_LE]);;

let PBEAL_M4_CP_POW_BOUND = prove
 (`!p f x n e.
        prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f x <= e
        ==> pbeal_cnorm f (ring_pow (pbeal_cp f) x n) <= e pow n`,
  ASM_SMT_TAC[PBEAL_M4_CP_NORM_POW; REAL_POW_LE2; PBEAL_M4_CP_NORM_POS]);;

(* The embedding of the algebraic numbers.                                   *)

let PBEAL_M4_CP_CEMB_CLAUSES = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> pbeal_cemb f (Cx(&0)) = ring_0(pbeal_cp f) /\
             pbeal_cemb f (Cx(&1)) = ring_1(pbeal_cp f) /\
             (!n. pbeal_cemb f (Cx(&n)) = ring_of_num (pbeal_cp f) n) /\
             (!n. pbeal_cemb f (Cx(real_of_int n)) =
                  ring_of_int (pbeal_cp f) n) /\
             (!t. t IN ring_carrier algebraic_numbers
                  ==> pbeal_cemb f (--t) =
                      ring_neg (pbeal_cp f) (pbeal_cemb f t)) /\
             (!t u. t IN ring_carrier algebraic_numbers /\
                    u IN ring_carrier algebraic_numbers
                    ==> pbeal_cemb f (t + u) =
                        ring_add (pbeal_cp f) (pbeal_cemb f t)
                                              (pbeal_cemb f u)) /\
             (!t u. t IN ring_carrier algebraic_numbers /\
                    u IN ring_carrier algebraic_numbers
                    ==> pbeal_cemb f (t - u) =
                        ring_sub (pbeal_cp f) (pbeal_cemb f t)
                                              (pbeal_cemb f u)) /\
             (!t u. t IN ring_carrier algebraic_numbers /\
                    u IN ring_carrier algebraic_numbers
                    ==> pbeal_cemb f (t * u) =
                        ring_mul (pbeal_cp f) (pbeal_cemb f t)
                                              (pbeal_cemb f u)) /\
             (!t n. t IN ring_carrier algebraic_numbers
                    ==> pbeal_cemb f (t pow n) =
                        ring_pow (pbeal_cp f) (pbeal_cemb f t) n) /\
             (!t. t IN ring_carrier algebraic_numbers
                  ==> pbeal_cemb f (inv t) =
                      ring_inv (pbeal_cp f) (pbeal_cemb f t)) /\
             (!t u. t IN ring_carrier algebraic_numbers /\
                    u IN ring_carrier algebraic_numbers
                    ==> pbeal_cemb f (t / u) =
                        ring_div (pbeal_cp f) (pbeal_cemb f t)
                                              (pbeal_cemb f u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun l -> MP_TAC(MATCH_MP l th))
     [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
      RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_INT;
      RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB;
      RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW] THEN
    MAP_EVERY (fun l -> MP_TAC(MATCH_MP l (CONJ FIELD_ALGEBRAIC_NUMBERS th)))
     [FIELD_HOMOMORPHISM_INV; FIELD_HOMOMORPHISM_DIV]) THEN
  REWRITE_TAC[CONJUNCT2 ALGEBRAIC_NUMBERS; ALGEBRAIC_NUMBERS_ARITH] THEN
  SIMP_TAC[ALGEBRAIC_NUMBERS_INV; ALGEBRAIC_NUMBERS_DIV]);;

let PBEAL_M4_CP_CEMB_0 = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> pbeal_cemb f (Cx(&0)) = ring_0(pbeal_cp f)`,
  SIMP_TAC[PBEAL_M4_CP_CEMB_CLAUSES]);;

let PBEAL_M4_CP_CEMB_1 = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> pbeal_cemb f (Cx(&1)) = ring_1(pbeal_cp f)`,
  SIMP_TAC[PBEAL_M4_CP_CEMB_CLAUSES]);;

let PBEAL_M4_CP_CEMB_NUM = prove
 (`!p f n. prime p /\ pbeal_pabs p f
           ==> pbeal_cemb f (Cx(&n)) = ring_of_num (pbeal_cp f) n`,
  SIMP_TAC[PBEAL_M4_CP_CEMB_CLAUSES]);;

let PBEAL_M4_CP_CEMB_INT = prove
 (`!p f n. prime p /\ pbeal_pabs p f
           ==> pbeal_cemb f (Cx(real_of_int n)) = ring_of_int (pbeal_cp f) n`,
  SIMP_TAC[PBEAL_M4_CP_CEMB_CLAUSES]);;

let PBEAL_M4_CP_CEMB_ADD = prove
 (`!p f t u. prime p /\ pbeal_pabs p f /\
             t IN ring_carrier algebraic_numbers /\
             u IN ring_carrier algebraic_numbers
             ==> pbeal_cemb f (t + u) =
                 ring_add (pbeal_cp f) (pbeal_cemb f t) (pbeal_cemb f u)`,
  SIMP_TAC[PBEAL_M4_CP_CEMB_CLAUSES]);;

let PBEAL_M4_CP_CEMB_SUB = prove
 (`!p f t u. prime p /\ pbeal_pabs p f /\
             t IN ring_carrier algebraic_numbers /\
             u IN ring_carrier algebraic_numbers
             ==> pbeal_cemb f (t - u) =
                 ring_sub (pbeal_cp f) (pbeal_cemb f t) (pbeal_cemb f u)`,
  SIMP_TAC[PBEAL_M4_CP_CEMB_CLAUSES]);;

let PBEAL_M4_CP_CEMB_MUL = prove
 (`!p f t u. prime p /\ pbeal_pabs p f /\
             t IN ring_carrier algebraic_numbers /\
             u IN ring_carrier algebraic_numbers
             ==> pbeal_cemb f (t * u) =
                 ring_mul (pbeal_cp f) (pbeal_cemb f t) (pbeal_cemb f u)`,
  SIMP_TAC[PBEAL_M4_CP_CEMB_CLAUSES]);;

let PBEAL_M4_CP_CEMB_POW = prove
 (`!p f t n. prime p /\ pbeal_pabs p f /\
             t IN ring_carrier algebraic_numbers
             ==> pbeal_cemb f (t pow n) =
                 ring_pow (pbeal_cp f) (pbeal_cemb f t) n`,
  SIMP_TAC[PBEAL_M4_CP_CEMB_CLAUSES]);;

let PBEAL_M4_CP_CEMB_EQ_0 = prove
 (`!p f t. prime p /\ pbeal_pabs p f /\ t IN ring_carrier algebraic_numbers
           ==> (pbeal_cemb f t = ring_0(pbeal_cp f) <=> t = Cx(&0))`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; ALGEBRAIC_NUMBERS]);;

let PBEAL_M4_CP_CEMB_NORM = prove
 (`!p f t. prime p /\ pbeal_pabs p f /\ t IN ring_carrier algebraic_numbers
           ==> pbeal_cnorm f (pbeal_cemb f t) = f t`,
  SIMP_TAC[PBEAL_M4_CP_NORM_CLAUSES]);;

(* Integers.                                                                 *)

let PBEAL_M4_CP_NORM_NUM = prove
 (`!p f n. prime p /\ pbeal_pabs p f
           ==> pbeal_cnorm f (ring_of_num (pbeal_cp f) n) <= &1`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM THEN
  ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_NORM_INT = prove
 (`!p f n. prime p /\ pbeal_pabs p f
           ==> pbeal_cnorm f (ring_of_int (pbeal_cp f) n) <= &1`,
  REPEAT STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT THEN
  ASM_REWRITE_TAC[]);;

let PBEAL_M4_CP_NORM_NUM_EQ = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> (!n. pbeal_cnorm f (ring_of_num (pbeal_cp f) n) = f(Cx(&n))) /\
             (!n. pbeal_cnorm f (ring_of_int (pbeal_cp f) n) =
                  f(Cx(real_of_int n)))`,
  ASM_SMT_TAC[PBEAL_M4_CP_CEMB_NUM; PBEAL_M4_CP_CEMB_INT; PBEAL_M4_CP_CEMB_NORM;
    ALGEBRAIC_NUMBERS_CLOSED; PBEAL_M3_ALG_INT]);;

let PBEAL_M4_CP_NORM_COPRIME = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> (!n. ~(p divides n)
                  ==> pbeal_cnorm f (ring_of_num (pbeal_cp f) n) = &1) /\
             (!n. ~(&p divides n)
                  ==> pbeal_cnorm f (ring_of_int (pbeal_cp f) n) = &1)`,
  ASM_SMT_TAC[PBEAL_M4_CP_NORM_NUM_EQ; PBEAL_M3_PABS_COPRIME]);;

let PBEAL_M4_CP_NORM_P = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> pbeal_cnorm f (ring_of_num (pbeal_cp f) p) = inv(&p)`,
  SIMP_TAC[PBEAL_M4_CP_NORM_CLAUSES]);;

let PBEAL_M4_CP_NORM_P_POW = prove
 (`!p f i. prime p /\ pbeal_pabs p f
           ==> pbeal_cnorm f (ring_pow (pbeal_cp f)
                                (ring_of_num (pbeal_cp f) p) i) =
               inv(&p pow i)`,
  SIMP_TAC[PBEAL_M4_CP_NORM_POW; RING_OF_NUM; PBEAL_M4_CP_NORM_P;
           REAL_INV_POW]);;

let PBEAL_M4_CP_NORM_PPOW = prove
 (`!p f i. prime p /\ pbeal_pabs p f
           ==> pbeal_cnorm f (ring_of_num (pbeal_cp f) (p EXP i)) =
               inv(&p pow i)`,
  SIMP_TAC[RING_OF_NUM_EXP; PBEAL_M4_CP_NORM_P_POW]);;

let PBEAL_M4_CP_NUM_EQ_0 = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> (!n. ring_of_num (pbeal_cp f) n = ring_0(pbeal_cp f) <=>
                  n = 0) /\
             (!n. ring_of_int (pbeal_cp f) n = ring_0(pbeal_cp f) <=>
                  n = &0) /\
             ~(ring_of_num (pbeal_cp f) p = ring_0(pbeal_cp f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M4_CP_FACTS_TAC THEN
  ASM_SMT_TAC[RING_OF_INT_EQ_0_CHAR_0; RING_CHAR_EQ_0; PRIME_0]);;

(* The prime p as a real number.                                             *)

let PBEAL_M4_CP_PRIME_REAL = prove
 (`!p. prime p
       ==> &1 < &p /\ &0 < &p /\ ~(&p = &1) /\
           &0 < log(&p) /\ ~(log(&p) = &0) /\
           &0 < inv(&p) /\ inv(&p) < &1`,
  ASM_SMT_TAC[PRIME_GE_2; LOG_POS_LT; REAL_INV_LT_1;
    REAL_LT_INV_EQ]);;

(* The unit ball is closed under the ring operations.                        *)

let PBEAL_M4_CP_BALL = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> pbeal_cnorm f (ring_0(pbeal_cp f)) <= &1 /\
             pbeal_cnorm f (ring_1(pbeal_cp f)) <= &1 /\
             (!n. pbeal_cnorm f (ring_of_num (pbeal_cp f) n) <= &1) /\
             (!n. pbeal_cnorm f (ring_of_int (pbeal_cp f) n) <= &1) /\
             (!t. t IN ring_carrier algebraic_numbers /\ f t <= &1
                  ==> pbeal_cnorm f (pbeal_cemb f t) <= &1) /\
             (!x. x IN ring_carrier(pbeal_cp f) /\ pbeal_cnorm f x <= &1
                  ==> pbeal_cnorm f (ring_neg (pbeal_cp f) x) <= &1) /\
             (!x n. x IN ring_carrier(pbeal_cp f) /\ pbeal_cnorm f x <= &1
                    ==> pbeal_cnorm f (ring_pow (pbeal_cp f) x n) <= &1) /\
             (!x y. x IN ring_carrier(pbeal_cp f) /\
                    y IN ring_carrier(pbeal_cp f) /\
                    pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= &1
                    ==> pbeal_cnorm f (ring_add (pbeal_cp f) x y) <= &1) /\
             (!x y. x IN ring_carrier(pbeal_cp f) /\
                    y IN ring_carrier(pbeal_cp f) /\
                    pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= &1
                    ==> pbeal_cnorm f (ring_sub (pbeal_cp f) x y) <= &1) /\
             (!x y. x IN ring_carrier(pbeal_cp f) /\
                    y IN ring_carrier(pbeal_cp f) /\
                    pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= &1
                    ==> pbeal_cnorm f (ring_mul (pbeal_cp f) x y) <= &1) /\
             (!(s:K->bool) (g:K->cp).
                    FINITE s /\
                    (!i. i IN s ==> g i IN ring_carrier(pbeal_cp f) /\
                                    pbeal_cnorm f (g i) <= &1)
                    ==> pbeal_cnorm f (ring_sum (pbeal_cp f) s g) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_NORM_0; PBEAL_M4_CP_NORM_1; PBEAL_M4_CP_NORM_NUM;
               PBEAL_M4_CP_NORM_INT; PBEAL_M4_CP_CEMB_NORM;
               PBEAL_M4_CP_NORM_NEG; REAL_POS; REAL_LE_REFL] THEN
  ASM_SMT_TAC[PBEAL_M4_CP_NORM_POW; REAL_POW_1_LE; PBEAL_M4_CP_NORM_POS;
    PBEAL_M4_CP_ADD_BOUND; PBEAL_M4_CP_SUB_BOUND; PBEAL_M4_CP_MUL_LE;
    PBEAL_M4_CP_SUM_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* Further facts (listed in the header): algebraic closedness,               *)
(* roots, completeness, the first-order expansion of a power. These rest on  *)
(* the library theorems for the completion directly.                         *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_CP_ALGCLOSED = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> algebraically_closed_field(pbeal_cp f)`,
  ASM_SMT_TAC[pbeal_pabs; pbeal_cp; ABV_COMPLETION_ALGEBRAICALLY_CLOSED;
    ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS]);;

let PBEAL_M4_CP_NTH_ROOT = prove
 (`!p f x n. prime p /\ pbeal_pabs p f /\
             x IN ring_carrier(pbeal_cp f) /\ ~(n = 0)
             ==> ?y. y IN ring_carrier(pbeal_cp f) /\
                     ring_pow (pbeal_cp f) y n = x /\
                     pbeal_cnorm f y pow n = pbeal_cnorm f x /\
                     (pbeal_cnorm f x <= &1 ==> pbeal_cnorm f y <= &1)`,
  ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT; PBEAL_M4_CP_ALGCLOSED;
    PBEAL_M4_CP_NORM_POW; REAL_POW_LT_1]);;

let PBEAL_M4_CP_MCOMPLETE = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> mcomplete(absolute_value_metric (pbeal_cp f) (pbeal_cnorm f))`,
  ASM_SMT_TAC[pbeal_pabs; pbeal_cp; pbeal_cnorm; ABV_COMPLETION_MCOMPLETE;
    FIELD_ALGEBRAIC_NUMBERS; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let PBEAL_M4_CP_COMPLETE = prove
 (`!p f (s:num->cp).
        prime p /\ pbeal_pabs p f /\
        (!n. s n IN ring_carrier(pbeal_cp f)) /\
        (!e. &0 < e
             ==> ?N. !m n. N <= m /\ N <= n
                           ==> pbeal_cnorm f
                                 (ring_sub (pbeal_cp f) (s m) (s n)) < e)
        ==> ?l. l IN ring_carrier(pbeal_cp f) /\
                !e. &0 < e
                    ==> ?N. !n. N <= n
                                ==> pbeal_cnorm f
                                      (ring_sub (pbeal_cp f) (s n) l) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_CP_MCOMPLETE) THEN
  ASM_REWRITE_TAC[] THEN PBEAL_M4_CP_FACTS_TAC THEN
  ASM_SIMP_TAC[mcomplete; ABSOLUTE_VALUE_METRIC_FIELD; cauchy_in;
               LIMIT_METRIC] THEN
  ASM_SMT_TAC[EVENTUALLY_SEQUENTIALLY]);;

(* For x, y in the unit ball: x^(n+1) - y^(n+1) is (n+1) (x - y) y^n up to   *)
(* an element of norm at most |x - y|^2.                                     *)

let PBEAL_M4_CP_POW_EXPAND = prove
 (`!p f x y n.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= &1
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f)
                 (ring_sub (pbeal_cp f) (ring_pow (pbeal_cp f) x (SUC n))
                                        (ring_pow (pbeal_cp f) y (SUC n)))
                 (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (SUC n))
                    (ring_mul (pbeal_cp f) (ring_sub (pbeal_cp f) x y)
                                           (ring_pow (pbeal_cp f) y n))))
            <= pbeal_cnorm f (ring_sub (pbeal_cp f) x y) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; ring_of_num] THEN
    SUBGOAL_THEN
     `ring_sub (pbeal_cp f)
        (ring_sub (pbeal_cp f) (ring_mul (pbeal_cp f) x (ring_1 (pbeal_cp f)))
                               (ring_mul (pbeal_cp f) y (ring_1 (pbeal_cp f))))
        (ring_mul (pbeal_cp f)
           (ring_add (pbeal_cp f) (ring_0 (pbeal_cp f)) (ring_1 (pbeal_cp f)))
           (ring_mul (pbeal_cp f) (ring_sub (pbeal_cp f) x y)
                                  (ring_1 (pbeal_cp f)))) =
      ring_0 (pbeal_cp f)`
    SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_NORM_0; REAL_LE_POW_2];
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_sub (pbeal_cp f) x y` THEN
  SUBGOAL_THEN `d IN ring_carrier(pbeal_cp f)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f)
      (ring_sub (pbeal_cp f) (ring_pow (pbeal_cp f) x (SUC (SUC n)))
                             (ring_pow (pbeal_cp f) y (SUC (SUC n))))
      (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (SUC (SUC n)))
         (ring_mul (pbeal_cp f) d (ring_pow (pbeal_cp f) y (SUC n)))) =
    ring_add (pbeal_cp f)
      (ring_mul (pbeal_cp f) x
        (ring_sub (pbeal_cp f)
          (ring_sub (pbeal_cp f) (ring_pow (pbeal_cp f) x (SUC n))
                                 (ring_pow (pbeal_cp f) y (SUC n)))
          (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (SUC n))
             (ring_mul (pbeal_cp f) d (ring_pow (pbeal_cp f) y n)))))
      (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (SUC n))
         (ring_mul (pbeal_cp f) d
            (ring_mul (pbeal_cp f) d (ring_pow (pbeal_cp f) y n))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_pow; ring_of_num] THEN PBEAL_M4_CP_RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC PBEAL_M4_CP_ADD_BOUND THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [PBEAL_M4_CP_CARRIER_TAC;
    PBEAL_M4_CP_CARRIER_TAC;
    MATCH_MP_TAC PBEAL_M4_CP_LMUL_BOUND THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN PBEAL_M4_CP_CARRIER_TAC;
    MATCH_MP_TAC PBEAL_M4_CP_LMUL_BOUND THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_NORM_NUM] THEN
    CONJ_TAC THENL [PBEAL_M4_CP_CARRIER_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [PBEAL_M4_CP_CARRIER_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC PBEAL_M4_CP_MUL_BOUND THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    CONJ_TAC THENL [PBEAL_M4_CP_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_RMUL_BOUND; PBEAL_M4_CP_CARRIER; REAL_LE_REFL;
      PBEAL_M4_CP_BALL]]);;

(* ------------------------------------------------------------------------- *)
(* Roots, density, completeness, and the congruence of p-th powers.          *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_CP_ROOT = prove
 (`!p f x. prime p /\ pbeal_pabs p f /\
          x IN ring_carrier(pbeal_cp f) /\ pbeal_cnorm f x <= &1
          ==> ?y. y IN ring_carrier(pbeal_cp f) /\ pbeal_cnorm f y <= &1 /\
                  ring_pow (pbeal_cp f) y p = x`,
  ASM_SMT_TAC[PBEAL_M4_CP_NTH_ROOT; PRIME_0]);;

(* An element of the completion is the class of a Cauchy sequence a of       *)
(* algebraic numbers, and the constants a n approximate it.                  *)

let PBEAL_M4_CP_DENSE = prove
 (`!p f x e. prime p /\ pbeal_pabs p f /\
            x IN ring_carrier(pbeal_cp f) /\ &0 < e
            ==> ?t. t IN ring_carrier algebraic_numbers /\
                    pbeal_cnorm f
                      (ring_sub (pbeal_cp f) x (pbeal_cemb f t)) < e`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[pbeal_pabs; pbeal_cp; pbeal_cnorm; pbeal_cemb] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABV_CAUCHY_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(abv_completion(algebraic_numbers,f)) =
    {ring_coset (subring_generated (product_ring (:num)
                                      (\i. algebraic_numbers))
                                   (abv_cauchy algebraic_numbers f))
                (abv_null algebraic_numbers f) a | a |
     a IN abv_cauchy algebraic_numbers (f:complex->real)}`
  MP_TAC THENL
   [REWRITE_TAC[abv_completion] THEN
    ASM_SIMP_TAC[ABV_NULL_IDEAL; QUOTIENT_RING;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [th])) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`algebraic_numbers`; `f:complex->real`; `a:num->complex`;
                 `e:real`] ABV_COMPLETION_COE_APPROX) THEN
  ASM_REWRITE_TAC[FIELD_ALGEBRAIC_NUMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o SPEC `n:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  EXISTS_TAC `(a:num->complex) n` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(a:num->complex) IN abv_cauchy algebraic_numbers f` THEN
  SIMP_TAC[abv_cauchy; IN_ELIM_THM]);;

(* The partial sums from m on stay within p^-(m+1) of the m-th one; so they  *)
(* are a Cauchy sequence, and the limit satisfies the same bound.            *)

let PBEAL_M4_CP_SERIES_TAIL = prove
 (`!p f (c:num->cp).
        prime p /\ pbeal_pabs p f /\
        (!i. c i IN ring_carrier(pbeal_cp f) /\
             pbeal_cnorm f (c i) <= inv(&p pow i))
        ==> !m d. pbeal_cnorm f
                    (ring_sub (pbeal_cp f)
                       (ring_sum (pbeal_cp f) (0..m+d) c)
                       (ring_sum (pbeal_cp f) (0..m) c))
                  <= inv(&p pow (m + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` PBEAL_M4_CP_PRIME_REAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[RING_SUB_REFL; RING_SUM; PBEAL_M4_CP_NORM_0;
     REAL_LE_INV_EQ; REAL_POW_LE];
    ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES; RING_SUM_CLAUSES_NUMSEG; LE_0] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f)
      (ring_add (pbeal_cp f) (ring_sum (pbeal_cp f) (0..m + d) c)
                             (c(SUC(m + d))))
      (ring_sum (pbeal_cp f) (0..m) c) =
    ring_add (pbeal_cp f)
      (ring_sub (pbeal_cp f) (ring_sum (pbeal_cp f) (0..m + d) c)
                             (ring_sum (pbeal_cp f) (0..m) c))
      (c(SUC(m + d)))`
  SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC PBEAL_M4_CP_ADD_BOUND THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUM] THEN
  TRANS_TAC REAL_LE_TRANS `inv(&p pow (SUC(m + d)))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_MONO THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ARITH_TAC);;

let PBEAL_M4_CP_SERIES = prove
 (`!p f (c:num->cp).
        prime p /\ pbeal_pabs p f /\
        (!i. c i IN ring_carrier(pbeal_cp f) /\
             pbeal_cnorm f (c i) <= inv(&p pow i))
        ==> ?l. l IN ring_carrier(pbeal_cp f) /\
                !m. pbeal_cnorm f
                      (ring_sub (pbeal_cp f) l
                         (ring_sum (pbeal_cp f) (0..m) c))
                    <= inv(&p pow (m + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` PBEAL_M4_CP_PRIME_REAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_CP_SERIES_TAIL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tail") THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`;
                `\n. ring_sum (pbeal_cp f) (0..n) (c:num->cp)`]
    PBEAL_M4_CP_COMPLETE) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN ANTS_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`inv(&p)`; `e:real`] REAL_ARCH_POW_INV) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC WLOG_LE THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PBEAL_M4_CP_NORM_SUB_SYM; RING_SUM];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`;
                  `ring_sum (pbeal_cp f) (0..m) (c:num->cp)`;
                  `ring_sum (pbeal_cp f) (0..m+d) (c:num->cp)`]
      PBEAL_M4_CP_NORM_SUB_SYM) THEN
    ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "tail" (MP_TAC o SPECL [`m:num`; `d:num`]) THEN
    MATCH_MP_TAC(REAL_ARITH
     `!a b c e:real. b <= c /\ c < e ==> a <= b ==> a < e`) THEN
    EXISTS_TAC `inv(&p) pow N` THEN
    ASM_REWRITE_TAC[REAL_INV_POW] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:cp` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv(&p pow (m + 1))`) THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `m + N:num`)) THEN
  REWRITE_TAC[LE_ADDR] THEN DISCH_TAC THEN
  USE_THEN "tail" (MP_TAC o SPECL [`m:num`; `N:num`]) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f) l (ring_sum (pbeal_cp f) (0..m) c) =
    ring_sub (pbeal_cp f)
      (ring_sub (pbeal_cp f) (ring_sum (pbeal_cp f) (0..m + N) c)
                             (ring_sum (pbeal_cp f) (0..m) c))
      (ring_sub (pbeal_cp f) (ring_sum (pbeal_cp f) (0..m + N) c) l)`
  SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_SUB_BOUND; RING_SUB; RING_SUM; REAL_LT_IMP_LE]);;

(* By PBEAL_M4_CP_POW_EXPAND, x^p - y^p is p (x - y) y^(p-1), of norm at     *)
(* most p^-1 p^-(i+1), up to an element of norm at most p^-(2i+2).           *)

let PBEAL_M4_CP_POW_CONG = prove
 (`!p f x y i.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= &1 /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) x y) <= inv(&p pow (i + 1))
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f) (ring_pow (pbeal_cp f) x p)
                                     (ring_pow (pbeal_cp f) y p))
            <= inv(&p pow (i + 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` PBEAL_M4_CP_PRIME_REAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `SUC(p - 1) = p` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `x:cp`; `y:cp`; `p - 1`]
    PBEAL_M4_CP_POW_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = ring_sub (pbeal_cp f) x y` THEN
  SUBGOAL_THEN `d IN ring_carrier(pbeal_cp f)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  ABBREV_TAC
   `E = ring_sub (pbeal_cp f)
          (ring_sub (pbeal_cp f) (ring_pow (pbeal_cp f) x p)
                                 (ring_pow (pbeal_cp f) y p))
          (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) p)
             (ring_mul (pbeal_cp f) d (ring_pow (pbeal_cp f) y (p - 1))))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `E IN ring_carrier(pbeal_cp f)` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN PBEAL_M4_CP_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f) (ring_pow (pbeal_cp f) x p)
                          (ring_pow (pbeal_cp f) y p) =
    ring_add (pbeal_cp f) E
      (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) p)
         (ring_mul (pbeal_cp f) d (ring_pow (pbeal_cp f) y (p - 1))))`
  SUBST1_TAC THENL
   [EXPAND_TAC "E" THEN PBEAL_M4_CP_RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= pbeal_cnorm f d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PBEAL_M4_CP_NORM_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC PBEAL_M4_CP_ADD_BOUND THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [PBEAL_M4_CP_CARRIER_TAC;
    TRANS_TAC REAL_LE_TRANS `pbeal_cnorm f d pow 2` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `inv(&p pow (i + 1)) pow 2` THEN
    ASM_SMT_TAC[REAL_POW_LE2; REAL_INV_POW; REAL_POW_POW; REAL_POW_MONO_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `pbeal_cnorm f
      (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) p)
         (ring_mul (pbeal_cp f) d (ring_pow (pbeal_cp f) y (p - 1)))) =
    inv(&p) *
    pbeal_cnorm f (ring_mul (pbeal_cp f) d (ring_pow (pbeal_cp f) y (p - 1)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[PBEAL_M4_CP_NORM_MUL; PBEAL_M4_CP_CARRIER;
                 PBEAL_M4_CP_NORM_P];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `i + 2 = SUC(i + 1)`; real_pow; REAL_INV_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_RMUL_BOUND; PBEAL_M4_CP_CARRIER; PBEAL_M4_CP_BALL]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of general use (listed in the header): the                   *)
(* congruence of p-th powers iterated and elements divisible by every power  *)
(* of p.                                                                     *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_CP_POW_CONG_ITER = prove
 (`!p f x y i k.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f x <= &1 /\ pbeal_cnorm f y <= &1 /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) x y) <= inv(&p pow (i + 1))
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f) (ring_pow (pbeal_cp f) x (p EXP k))
                                     (ring_pow (pbeal_cp f) y (p EXP k)))
            <= inv(&p pow (i + k + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[EXP; RING_POW_1; ADD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[RING_POW_MUL] THEN
  REWRITE_TAC[ARITH_RULE `i + SUC k + 1 = (i + k) + 2`] THEN
  MATCH_MP_TAC PBEAL_M4_CP_POW_CONG THEN
  ASM_SIMP_TAC[RING_POW; PBEAL_M4_CP_BALL] THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC]);;

let PBEAL_M4_CP_SMALL_EQ_0 = prove
 (`!p f x. prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f) /\
           (!k. pbeal_cnorm f x <= inv(&p pow k))
           ==> x = ring_0(pbeal_cp f)`,
  ASM_SMT_TAC[PBEAL_M4_CP_NORM_EQ_0; PBEAL_M4_CP_NORM_POS;
    PBEAL_M4_CP_PRIME_REAL; REAL_ARCH_POW_INV; REAL_INV_POW]);;

let PBEAL_M4_CP_SMALL_EQ = prove
 (`!p f x y. prime p /\ pbeal_pabs p f /\
             x IN ring_carrier(pbeal_cp f) /\ y IN ring_carrier(pbeal_cp f) /\
             (!k. pbeal_cnorm f (ring_sub (pbeal_cp f) x y) <= inv(&p pow k))
             ==> x = y`,
  ASM_SMT_TAC[PBEAL_M4_CP_SMALL_EQ_0; RING_SUB; RING_SUB_EQ_0]);;
