(* ========================================================================= *)
(* The theorem of Schneider and Lang.                                        *)
(*                                                                           *)
(* Purpose: let K be a number field in C and f 1, ..., f N functions on an   *)
(* open set u of the complex plane such that every derivative f i' is a      *)
(* polynomial in f 1, ..., f N with coefficients in K, such that f 1 and     *)
(* f 2 are on u quotients of entire functions of growth                      *)
(* exp(C (1 + |z|)^rho), and such that f 1 and f 2 are algebraically         *)
(* independent. Then the set s of the points of u at which all f i take      *)
(* values in K is finite and has at most 4 rho [K:Q] elements.               *)
(*                                                                           *)
(* The field is K = Q(t) for a finite set t of algebraic numbers             *)
(* (subfield_generated complex_ring t). It is Q(theta) for the first root    *)
(* theta = r 1 of an nf_data d c r with d = [K:Q] (SLK_NF_DATA_FIELD), and   *)
(* finitely many elements z of K have a common denominator D: D z is an      *)
(* integer polynomial of degree < d in theta (SLK_COMMON_DENOMINATOR). With  *)
(* a common denominator D0 of the coefficients of the differential           *)
(* equations, a combination of monomials in f 1, ..., f N with coefficients  *)
(* in K is a polynomial with integer coefficients in f 1, ..., f N, theta    *)
(* and 1 / D0 (SLK_FIELD_COMBINATION). So the N + 2 functions f 1, ..., f N, *)
(* theta, 1 / D0, the last two constant, satisfy a system of differential    *)
(* equations with integer coefficients, and their values at finitely many    *)
(* points of s have a common denominator (SLK_INTEGER_SYSTEM): the criterion *)
(* for such systems (SCHNEIDER_LANG_INTEGER) bounds the number of the points *)
(* by 4 rho d (SLK_SCHNEIDER_LANG_POINTS). Hence every finite subset of s    *)
(* has at most 4 rho d elements, and s is finite.                            *)
(*                                                                           *)
(* SCHNEIDER_LANG_EXPLICIT is the theorem with the polynomials written as    *)
(* finite sums of monomials, indexed by a set of any type, and with          *)
(* independence asked for polynomials with integer coefficients only.        *)
(*                                                                           *)
(* Main results: SCHNEIDER_LANG_EXPLICIT;                                    *)
(*   SLK_NF_DATA_FIELD, SLK_COMMON_DENOMINATOR, SLK_FIELD_COMBINATION,       *)
(*   SLK_INTEGER_SYSTEM, SLK_SCHNEIDER_LANG_POINTS.                          *)
(*                                                                           *)
(* Sources: Th. Schneider, Ein Satz ueber ganzwertige Funktionen als Prinzip *)
(*   fuer Transzendenzbeweise; S. Lang, Introduction to Transcendental       *)
(*   Numbers, and S. Lang, Algebra, Appendix 1 (the theorem of Schneider and *)
(*   Lang for meromorphic functions of finite order); M. Waldschmidt,        *)
(*   Auxiliary functions in transcendental number theory, Section 3.1.3 (the *)
(*   criterion of Schneider and Lang, Theorem 3.4, stated there for entire   *)
(*   functions).                                                             *)
(*                                                                           *)
(* Uses: Baker/schneider_lang_core.ml (SCHNEIDER_LANG_INTEGER),              *)
(*   Baker/nf_fields.ml (NF_DATA_EXISTS), Baker/ant_bridge_nf.ml             *)
(*   (NF_DATA_NUMBER_FIELD, NF_DATA_FIELD_CARRIER),                          *)
(*   Baker/ant_bridge_complex.ml (NUMBER_FIELD_COMPLEX_SUBFIELD_GENERATED,   *)
(*   BRIDGE_NF_GEN_IN, BRIDGE_NF_SUBFIELD_RATIONAL), Baker/sharp_tools.ml    *)
(*   (RING_OF_INTEGERS_COMPLEX_SUBFIELD_GENERATED), ANT/integrality.ml       *)
(*   (NUMBER_FIELD_INTEGRAL_PRIMITIVE_ELEMENT_Q), Baker/intpoly.ml (intpoly, *)
(*   INTPOLY_MONO, INTPOLY_VSUM, INTPOLY_CMUL, INTPOLY_MONOMIAL,             *)
(*   INTPOLY_CONST).                                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 13 theorems of this file are kept.  *)

needs "Baker/nf_fields.ml";;
needs "Baker/schneider_lang_core.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Integer polynomials without explicit degrees and sizes: finitely many     *)
(* integer polynomials have common bounds for the degrees and for the        *)
(* coefficient sums; hence a finite sum of integer polynomials, indexed by a *)
(* set of any type, is an integer polynomial, and so is a finite sum of      *)
(* integer multiples of monomials.                                           *)
(* ------------------------------------------------------------------------- *)

let SLK_INTPOLY_UNIFORM = prove
 (`!v (t:A->bool) (g:A->(num->complex)->complex).
        FINITE t /\ (!i. i IN t ==> ?n b. intpoly v n b (g i))
        ==> ?n b. !i. i IN t ==> intpoly v n b (g i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\r:num. nsum t (\i:A. n i r)`; `sum t (b:A->real)`] THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN MATCH_MP_TAC INTPOLY_MONO THEN
  MAP_EVERY EXISTS_TAC [`(n:A->num->num) i`; `(b:A->real) i`] THEN
  ASM_SMT_TAC[NSUM_DELETE; SUM_DELETE; SUM_POS_LE; INTPOLY_BOUND_POS]);;

let SLK_INTPOLY_VSUM = prove
 (`!v (t:A->bool) (g:A->(num->complex)->complex).
        FINITE t /\ (!i. i IN t ==> ?n b. intpoly v n b (g i))
        ==> ?n b. intpoly v n b (\x. vsum t (\i. g i x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SLK_INTPOLY_UNIFORM) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num->num` THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  EXISTS_TAC `sum (t:A->bool) (\i. b:real)` THEN
  MATCH_MP_TAC INTPOLY_VSUM THEN ASM_REWRITE_TAC[]);;

let SLK_INTPOLY_MONOMIAL_SUM = prove
 (`!v (t:A->bool) (a:A->real) (k:A->num->num).
        FINITE v /\ FINITE t /\ (!i. i IN t ==> integer(a i))
        ==> ?n b. intpoly v n b
                    (\x. vsum t (\i. Cx(a i) *
                                     cproduct v (\r. x r pow k i r)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SLK_INTPOLY_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\r:num. if r IN v then (k:A->num->num) i r else 0`;
    `abs((a:A->real) i) * &1`] THEN
  ASM_SIMP_TAC[INTPOLY_CMUL; INTPOLY_MONOMIAL; SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The number field generated by finitely many algebraic numbers is          *)
(* Q(theta) for an algebraic integer theta, the first root of an nf_data     *)
(* whose degree is the degree of the field.                                  *)
(* ------------------------------------------------------------------------- *)

let SLK_NF_DATA_FIELD = prove
 (`!t. FINITE t /\ (!x. x IN t ==> algebraic_number x)
       ==> ?d c r.
              nf_data d c r /\
              subfield_generated complex_ring {r 1} =
              subfield_generated complex_ring t /\
              extension_degree
               (subfield_generated complex_ring {},
                subfield_generated complex_ring t) I = d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `number_field(subfield_generated complex_ring t)` MP_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_COMPLEX_SUBFIELD_GENERATED]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` MP_TAC o
    MATCH_MP NUMBER_FIELD_INTEGRAL_PRIMITIVE_ELEMENT_Q) THEN
  REWRITE_TAC[RING_OF_INTEGERS_COMPLEX_SUBFIELD_GENERATED; IN_ELIM_THM] THEN
  ASM_SMT_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN; NF_DATA_EXISTS;
    NF_DATA_NUMBER_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many elements of Q(theta) have a common denominator.             *)
(* ------------------------------------------------------------------------- *)

let SLK_COMMON_DENOMINATOR = prove
 (`!n c r s.
        nf_data n c r /\ FINITE s /\
        s SUBSET ring_carrier(subfield_generated complex_ring {r 1})
        ==> ?D. integer D /\ ~(D = &0) /\
                !z. z IN s
                    ==> ?q. (!j. integer(q j)) /\
                            Cx D * z =
                            vsum(0..n-1) (\j. Cx(q j) * r 1 pow j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NF_DATA_FIELD_CARRIER th]) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:complex->real`
   (X_CHOOSE_TAC `p:complex->num->real`)) THEN
  EXISTS_TAC `product s (e:complex->real)` THEN
  ASM_SIMP_TAC[INTEGER_PRODUCT; PRODUCT_EQ_0] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  EXISTS_TAC `\j:num. product (s DELETE z) e * (p:complex->num->real) z j` THEN
  MP_TAC(ISPECL [`e:complex->real`; `s:complex->bool`; `z:complex`]
    PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o ONCE_REWRITE_RULE[REAL_MUL_SYM]) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; INTEGER_PRODUCT; IN_DELETE; CX_MUL;
    GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL; FINITE_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* A combination of monomials in x 1, ..., x N with coefficients c j in      *)
(* Q(theta), with a common denominator D, is the value of a polynomial with  *)
(* integer coefficients in the N + 2 variables x 1, ..., x N, theta, 1 / D:  *)
(* if D c j = sum_l q j l theta^l then                                       *)
(*   c j prod_r x r^(e j r) = sum_l q j l (prod_r x r^(e j r)) theta^l / D.  *)
(* ------------------------------------------------------------------------- *)

let SLK_MONOMIAL_EXTEND = prove
 (`!N (x:num->complex) (e:num->num) l.
        cproduct (1..N+2)
          (\r. x r pow (if r <= N then e r else if r = N + 1 then l else 1)) =
        cproduct (1..N) (\r. x r pow e r) * x(N + 1) pow l * x(N + 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `N + 2 = SUC(N + 1)`; CPRODUCT_CLAUSES_NUMSEG;
    GSYM ADD1; ARITH_RULE `1 <= SUC(SUC N) /\ 1 <= SUC N`;
    ARITH_RULE `~(SUC N <= N) /\ ~(SUC(SUC N) <= N) /\ ~(SUC(SUC N) = SUC N)`;
    COMPLEX_POW_1; GSYM COMPLEX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[]);;

let SLK_FIELD_COMBINATION = prove
 (`!N d theta D (m:B->bool) (c:B->complex) (e:B->num->num).
        FINITE m /\ ~(D = &0) /\
        (!j. j IN m
             ==> ?q. (!l. integer(q l)) /\
                     Cx D * c j = vsum(0..d-1) (\l. Cx(q l) * theta pow l))
        ==> ?p s0 P.
               intpoly (1..N+2) p s0 P /\
               !x. x(N + 1) = theta /\ x(N + 2) = inv(Cx D)
                   ==> P x = vsum m (\j. c j * cproduct (1..N)
                                                 (\r. x r pow e j r))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))) THEN
  DISCH_THEN(X_CHOOSE_TAC `q:B->num->real`) THEN
  MP_TAC(ISPECL
   [`1..N+2`; `m:B->bool`;
    `\(j:B) (x:num->complex).
        vsum(0..d-1)
         (\l. Cx(q j l) *
              cproduct(1..N+2)
               (\r. x r pow (if r <= N then (e:B->num->num) j r
                             else if r = N + 1 then l else 1)))`]
   SLK_INTPOLY_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SLK_INTPOLY_MONOMIAL_SUM; FINITE_NUMSEG];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num->num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s0:real` THEN
  DISCH_THEN(fun th -> EXISTS_TAC(rand(concl th)) THEN REWRITE_TAC[th]) THEN
  X_GEN_TAC `x:num->complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SLK_MONOMIAL_EXTEND; COMPLEX_RING `q * p * t * i:complex = (p *
    i) * q * t`; VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  UNDISCH_TAC `~(D = &0)` THEN REWRITE_TAC[GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The reduction to a system over the integers. Let the derivatives of       *)
(* f 1, ..., f N on u be combinations of monomials in f 1, ..., f N with     *)
(* coefficients in Q(theta), theta = r 1 for an nf_data d c r, and let all   *)
(* f i take values in Q(theta) at the points w 1, ..., w m. Then the N + 2   *)
(* functions f 1, ..., f N, theta, 1 / D0, for a common denominator D0 of    *)
(* the coefficients, satisfy a system of differential equations with integer *)
(* coefficients, and their values at the points have a common denominator D. *)
(* ------------------------------------------------------------------------- *)

let SLK_INTEGER_SYSTEM = prove
 (`!d c (r:num->complex) N (f:num->complex->complex) u m (w:num->complex).
     nf_data d c r /\
     (!i. i IN 1..N
          ==> ?(k:B->bool) a e.
                 FINITE k /\
                 (!j. j IN k
                      ==> a j IN ring_carrier
                                  (subfield_generated complex_ring {r 1})) /\
                 !z. z IN u
                     ==> (f i has_complex_derivative
                          vsum k (\j. a j * cproduct (1..N)
                                               (\r. f r z pow (e j r))))
                         (at z)) /\
     (!l i. l IN 1..m /\ i IN 1..N
            ==> f i (w l) IN
                ring_carrier(subfield_generated complex_ring {r 1}))
     ==> ?fx p s0 P D.
            (!i. i <= N ==> fx i = f i) /\
            (!i. i IN 1..N+2 ==> intpoly (1..N+2) p s0 (P i)) /\
            (!i z. i IN 1..N+2 /\ z IN u
                   ==> (fx i has_complex_derivative P i (\r. fx r z))
                       (at z)) /\
            integer D /\ ~(D = &0) /\
            (!l i. l IN 1..m /\ i IN 1..N+2
                   ==> ?q. (!j. integer(q j)) /\
                           Cx D * fx i (w l) =
                           vsum (0..d - 1) (\j. Cx(q j) * r 1 pow j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) ASSUME_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "sys") THEN
  (* a common denominator D0 of the coefficients of the system *)
  MP_TAC(ISPECL
   [`d:num`; `c:num->real`; `r:num->complex`;
    `{(a:num->B->complex) i j | i,j | i IN 1..N /\ j IN k i}`]
   SLK_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; FINITE_NUMSEG; SUBSET;
      FORALL_IN_GSPEC];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D0:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "den"))))] THEN
  (* the functions f 1, ..., f N, theta = r 1, 1 / D0 *)
  SUBGOAL_THEN
   `?fx:num->complex->complex.
        (!i. i <= N ==> fx i = f i) /\
        fx(N + 1) = (\z. r 1) /\ fx(N + 2) = (\z. inv(Cx D0))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\i z. if i <= N then (f:num->complex->complex) i z
            else if i = N + 1 then (r:num->complex) 1 else inv(Cx D0)` THEN
    SIMP_TAC[FUN_EQ_THM; ARITH_RULE `~(N + 1 <= N) /\ ~(N + 2 <= N) /\ ~(N + 2
      = N + 1)`];
    ALL_TAC] THEN
  (* they satisfy a system with integer coefficients *)
  SUBGOAL_THEN
   `?P. (!i. i IN 1..N+2 ==> ?p s0. intpoly (1..N+2) p s0 (P i)) /\
        (!i z. i IN 1..N+2 /\ z IN u
               ==> ((fx:num->complex->complex) i has_complex_derivative
                    P i (\r. fx r z)) (at z))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM FORALL_AND_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM;
      TAUT `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`; GSYM SKOLEM_THM;
      GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i <= N` THENL
     [SUBGOAL_THEN `i IN 1..N` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_NUMSEG];
        ALL_TAC] THEN
      REMOVE_THEN "sys" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`N:num`; `d:num`; `(r:num->complex) 1`; `D0:real`;
        `(k:num->B->bool) i`; `(a:num->B->complex) i`;
        `(e:num->B->num->num) i`] SLK_FIELD_COMBINATION) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN EXISTS_TAC `P:(num->complex)->complex` THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `\r. (fx:num->complex->complex) r z`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `!j. cproduct (1..N) (\r. (fx:num->complex->complex) r z pow
                                 (e:num->B->num->num) i j r) =
            cproduct (1..N) (\r. f r z pow e i j r)`
       (fun th -> REWRITE_TAC[th])
      THENL
       [GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[IN_NUMSEG];
        ASM_SIMP_TAC[]];
      EXISTS_TAC `\x:num->complex. Cx(&0)` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[INTPOLY_CONST; INTEGER_CLOSED];
        SUBGOAL_THEN `i = N + 1 \/ i = N + 2` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[IN_NUMSEG]; ALL_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->(num->complex)->complex`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`1..N+2`; `1..N+2`; `P:num->(num->complex)->complex`]
   SLK_INTPOLY_UNIFORM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->num` (X_CHOOSE_TAC `s0:real`)) THEN
  (* a common denominator D of their values at the points *)
  MP_TAC(ISPECL
   [`d:num`; `c:num->real`; `r:num->complex`;
    `{(fx:num->complex->complex) i ((w:num->complex) l) | i,l |
      i IN 1..N+2 /\ l IN 1..m}`]
   SLK_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN REWRITE_TAC[FINITE_NUMSEG];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_CASES_TAC `i <= N` THENL
       [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[IN_NUMSEG];
        ASM_SMT_TAC[IN_NUMSEG; BRIDGE_NF_GEN_IN; CX_INV;
          BRIDGE_NF_SUBFIELD_RATIONAL; RATIONAL_CLOSED]]];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC)] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for the field Q(theta) of an nf_data d c r and m distinct     *)
(* points w 1, ..., w m: m <= 4 rho d, by the criterion for systems with     *)
(* integer coefficients applied to the N + 2 functions of the reduction.     *)
(* ------------------------------------------------------------------------- *)

let SLK_SCHNEIDER_LANG_POINTS = prove
 (`!d c (r:num->complex) N (f:num->complex->complex) g1 h1 g2 h2 u rho C
    m (w:num->complex).
     nf_data d c r /\ 2 <= N /\ open u /\ &0 < rho /\
     g1 holomorphic_on (:complex) /\ h1 holomorphic_on (:complex) /\
     g2 holomorphic_on (:complex) /\ h2 holomorphic_on (:complex) /\
     (!z. norm(g1 z) <= exp(C * (&1 + norm z) rpow rho) /\
          norm(h1 z) <= exp(C * (&1 + norm z) rpow rho) /\
          norm(g2 z) <= exp(C * (&1 + norm z) rpow rho) /\
          norm(h2 z) <= exp(C * (&1 + norm z) rpow rho)) /\
     (!z. z IN u
          ==> ~(h1 z = Cx(&0)) /\ ~(h2 z = Cx(&0)) /\
              f 1 z = g1 z / h1 z /\ f 2 z = g2 z / h2 z) /\
     (!i. i IN 1..N
          ==> ?(k:B->bool) a e.
                 FINITE k /\
                 (!j. j IN k
                      ==> a j IN ring_carrier
                                  (subfield_generated complex_ring {r 1})) /\
                 !z. z IN u
                     ==> (f i has_complex_derivative
                          vsum k (\j. a j * cproduct (1..N)
                                               (\r. f r z pow (e j r))))
                         (at z)) /\
     (!n x. (!a b. integer(x a b)) /\
            (!z. z IN u
                 ==> vsum (0..n) (\a. vsum (0..n)
                       (\b. Cx(x a b) * f 1 z pow a * f 2 z pow b)) =
                     Cx(&0))
            ==> !a b. a <= n /\ b <= n ==> x a b = &0) /\
     (!l. l IN 1..m ==> w l IN u) /\
     (!j l. j IN 1..m /\ l IN 1..m /\ w j = w l ==> j = l) /\
     (!l i. l IN 1..m /\ i IN 1..N
            ==> f i (w l) IN
                ring_carrier(subfield_generated complex_ring {r 1}))
     ==> &m <= &4 * rho * &d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SLK_INTEGER_SYSTEM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(fx:num->complex->complex) 1 = f 1 /\ fx 2 = f 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST [`N + 2`,`N:num`; `fx:num->complex->complex`,
    `f:num->complex->complex`] (SPEC_ALL SCHNEIDER_LANG_INTEGER)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorem of Schneider and Lang, with the polynomials of the            *)
(* differential equations as finite sums of monomials: every finite subset   *)
(* of s has at most 4 rho [K:Q] elements, so s is finite.                    *)
(* ------------------------------------------------------------------------- *)

let SCHNEIDER_LANG_EXPLICIT = prove
 (`!t N (f:num->complex->complex) g1 h1 g2 h2 u rho C s.
     FINITE t /\ (!x. x IN t ==> algebraic_number x) /\
     2 <= N /\ open u /\ &0 < rho /\
     g1 holomorphic_on (:complex) /\ h1 holomorphic_on (:complex) /\
     g2 holomorphic_on (:complex) /\ h2 holomorphic_on (:complex) /\
     (!z. norm(g1 z) <= exp(C * (&1 + norm z) rpow rho) /\
          norm(h1 z) <= exp(C * (&1 + norm z) rpow rho) /\
          norm(g2 z) <= exp(C * (&1 + norm z) rpow rho) /\
          norm(h2 z) <= exp(C * (&1 + norm z) rpow rho)) /\
     (!z. z IN u
          ==> ~(h1 z = Cx(&0)) /\ ~(h2 z = Cx(&0)) /\
              f 1 z = g1 z / h1 z /\ f 2 z = g2 z / h2 z) /\
     (!i. i IN 1..N
          ==> ?(m:B->bool) c e.
                 FINITE m /\
                 (!j. j IN m
                      ==> c j IN ring_carrier
                                  (subfield_generated complex_ring t)) /\
                 !z. z IN u
                     ==> (f i has_complex_derivative
                          vsum m (\j. c j * cproduct (1..N)
                                               (\r. f r z pow (e j r))))
                         (at z)) /\
     (!n x. (!a b. integer(x a b)) /\
            (!z. z IN u
                 ==> vsum (0..n) (\a. vsum (0..n)
                       (\b. Cx(x a b) * f 1 z pow a * f 2 z pow b)) =
                     Cx(&0))
            ==> !a b. a <= n /\ b <= n ==> x a b = &0) /\
     s SUBSET u /\
     (!w i. w IN s /\ i IN 1..N
            ==> f i w IN ring_carrier(subfield_generated complex_ring t))
     ==> FINITE s /\
         &(CARD s) <=
         &4 * rho *
         &(extension_degree
            (subfield_generated complex_ring {},
             subfield_generated complex_ring t) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SLK_NF_DATA_FIELD) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  (* every finite subset of s has at most 4 rho d elements *)
  SUBGOAL_THEN
   `!s':complex->bool.
        FINITE s' /\ s' SUBSET s ==> &(CARD s') <= &4 * rho * &d`
  ASSUME_TAC THENL
   [X_GEN_TAC `s':complex->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_INDEX_NUMSEG]) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(INST [`CARD(s':complex->bool)`,`m:num`]
     (SPEC_ALL SLK_SCHNEIDER_LANG_POINTS)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    X_CHOOSE_TAC `n:num` (SPEC `&4 * rho * &d` REAL_ARCH_SIMPLE) THEN
    MP_TAC(ISPECL [`n + 1`; `s:complex->bool`] CHOOSE_SUBSET_STRONG) THEN
    ASM_SMT_TAC[HAS_SIZE];
    ASM_SMT_TAC[]]);;
