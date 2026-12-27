(* ========================================================================= *)
(* Diophantine sets over a commutative ring R: the subsets of R^V given by   *)
(* finitely many polynomial equations in the coordinates and finitely many   *)
(* further variables ranging over R.                                         *)
(*                                                                           *)
(* Polynomial functions (ring_polyfun r f: f agrees on R^V with a polynomial *)
(* over R in the variables V): constants, variables, sums, differences,      *)
(* products, negations, powers, finite sums and finite products of them are  *)
(* polynomial functions, and so are compositions (RING_POLYFUN_COMPOSE:      *)
(* substitute the polynomials of the inner functions into that of the outer  *)
(* one with poly_extend).                                                    *)
(*                                                                           *)
(* Diophantine sets (diophantine r s: s is the set of a in R^V for which a   *)
(* finite system of polynomial equations in a and x has a solution x in      *)
(* R^num): any finite system with witnesses indexed by a type that injects   *)
(* into num defines a diophantine set (DIOPHANTINE_SYSTEM). Hence the full   *)
(* carrier set, zero sets of polynomial functions, intersections, unions     *)
(* over an integral domain (all products of an equation of one system with   *)
(* one of the other), preimages under polynomial maps (DIOPHANTINE_PREIMAGE) *)
(* and projections along countably many coordinates (DIOPHANTINE_EXISTS) are *)
(* diophantine. For sets of the form {z | z in R^V /\ P z} these read:       *)
(* conjunctions and finite conjunctions of conditions (DIOPHANTINE_AND,      *)
(* DIOPHANTINE_FORALL_IN), and projection along one or two further variables *)
(* (DIOPHANTINE_EXISTS_1, DIOPHANTINE_EXISTS_2).                             *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 32 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Library/ringtheory.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_diophantine_iface = !the_interface;;
let ellport_diophantine_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

(* A polynomial function on R^V: the evaluation of a polynomial over R.     *)

let ring_polyfun = new_definition
 `ring_polyfun (r:A ring) (f:(V->A)->A) <=>
        ?p. p IN ring_carrier(poly_ring r (:V)) /\
            !x. (!v. x v IN ring_carrier r) ==> f x = poly_evaluate r p x`;;

(* The assignment on V + W that is a on V and x on W.                        *)

let dio_join = define
 `(dio_join (a:V->A) (x:W->A) (INL v) = a v) /\
  (dio_join a x (INR w) = x w)`;;

(* Diophantine subsets of R^V: the a such that a finite system of           *)
(* polynomial equations in a and further variables has a solution in R.     *)

let diophantine = new_definition
 `diophantine (r:A ring) (s:(V->A)->bool) <=>
        ?n:num f. (!i. i < n ==> ring_polyfun r (f i:((V+num)->A)->A)) /\
              s = {a | (!v. a v IN ring_carrier r) /\
                       ?x. (!j. x j IN ring_carrier r) /\
                           !i. i < n ==> f i (dio_join a x) = ring_0 r}`;;

(* ------------------------------------------------------------------------- *)
(* Polynomial functions.                                                     *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_POLY_EVALUATE_UNIV = prove
 (`!(r:A ring) (x:V->A).
        (!v. x v IN ring_carrier r)
        ==> ring_homomorphism (poly_ring r (:V),r) (\p. poly_evaluate r p x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EVALUATE THEN
  ASM SET_TAC[]);;

let RING_POLYFUN_CONST = prove
 (`!(r:A ring) c. c IN ring_carrier r ==> ring_polyfun r (\x:V->A. c)`,
  ASM_SMT_TAC[ring_polyfun; POLY_CONST; POLY_EVALUATE_CONST]);;

let RING_POLYFUN_VAR = prove
 (`!(r:A ring) (v:V). ring_polyfun r (\x:V->A. x v)`,
  ASM_SMT_TAC[ring_polyfun; POLY_VAR_UNIV; POLY_EVALUATE_VAR]);;

let RING_POLYFUN_OF_INT = prove
 (`!(r:A ring) n. ring_polyfun r (\x:V->A. ring_of_int r n)`,
  SIMP_TAC[RING_POLYFUN_CONST; RING_OF_INT]);;

let RING_POLYFUN_ADD = prove
 (`!(r:A ring) (f:(V->A)->A) g.
        ring_polyfun r f /\ ring_polyfun r g
        ==> ring_polyfun r (\x. ring_add r (f x) (g x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_polyfun] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p:(V->num)->A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `q:(V->num)->A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `ring_add (poly_ring r (:V)) p (q:(V->num)->A)` THEN
  ASM_SMT_TAC[RING_ADD; RING_HOMOMORPHISM_ADD;
    RING_HOMOMORPHISM_POLY_EVALUATE_UNIV]);;

let RING_POLYFUN_NEG = prove
 (`!(r:A ring) (f:(V->A)->A).
        ring_polyfun r f ==> ring_polyfun r (\x. ring_neg r (f x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_polyfun] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(V->num)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_neg (poly_ring r (:V)) (p:(V->num)->A)` THEN
  ASM_SMT_TAC[RING_NEG; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_POLY_EVALUATE_UNIV]);;

let RING_POLYFUN_SUB = prove
 (`!(r:A ring) (f:(V->A)->A) g.
        ring_polyfun r f /\ ring_polyfun r g
        ==> ring_polyfun r (\x. ring_sub r (f x) (g x))`,
  SIMP_TAC[ring_sub; RING_POLYFUN_ADD; RING_POLYFUN_NEG]);;

let RING_POLYFUN_MUL = prove
 (`!(r:A ring) (f:(V->A)->A) g.
        ring_polyfun r f /\ ring_polyfun r g
        ==> ring_polyfun r (\x. ring_mul r (f x) (g x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_polyfun] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p:(V->num)->A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `q:(V->num)->A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `ring_mul (poly_ring r (:V)) p (q:(V->num)->A)` THEN
  ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_POLY_EVALUATE_UNIV]);;

let RING_POLYFUN_POW = prove
 (`!(r:A ring) (f:(V->A)->A) n.
        ring_polyfun r f ==> ring_polyfun r (\x. ring_pow r (f x) n)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; RING_POLYFUN_CONST; RING_1; RING_POLYFUN_MUL]);;

let RING_POLYFUN_RING_SUM = prove
 (`!(r:A ring) (s:K->bool) (f:K->(V->A)->A).
        FINITE s /\ (!i. i IN s ==> ring_polyfun r (f i))
        ==> ring_polyfun r (\x. ring_sum r s (\i. f i x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_polyfun] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_TAC `p:K->(V->num)->A`) THEN
  EXISTS_TAC `ring_sum (poly_ring r (:V)) s (p:K->(V->num)->A)` THEN
  REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `x:V->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUM o
    MATCH_MP RING_HOMOMORPHISM_POLY_EVALUATE_UNIV) THEN
  ASM_SMT_TAC[o_DEF; RING_SUM_EQ]);;

let RING_POLYFUN_IN_CARRIER = prove
 (`!(r:A ring) (f:(V->A)->A) x.
        ring_polyfun r f /\ (!v. x v IN ring_carrier r)
        ==> f x IN ring_carrier r`,
  REWRITE_TAC[ring_polyfun] THEN MESON_TAC[POLY_EVALUATE]);;

(* ------------------------------------------------------------------------- *)
(* Composition: substitution of polynomials into a polynomial.              *)
(* ------------------------------------------------------------------------- *)

let POLY_EVALUATE_POLY_EXTEND = prove
 (`!(r:A ring) (p:(W->num)->A) (q:W->(V->num)->A) (x:V->A).
        p IN ring_carrier(poly_ring r (:W)) /\
        (!w. q w IN ring_carrier(poly_ring r (:V))) /\
        (!v. x v IN ring_carrier r)
        ==> poly_evaluate r
              (poly_extend (r,poly_ring r (:V)) (poly_const r) q p) x =
            poly_evaluate r p (\w. poly_evaluate r (q w) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r:A ring`; `(:W)`; `I:A->A`;
    `\w. poly_evaluate r ((q:W->(V->num)->A) w) (x:V->A)`;
    `\p. poly_evaluate r (poly_extend (r,poly_ring r (:V)) (poly_const r)
                           (q:W->(V->num)->A) p) (x:V->A)`;
    `p:(W->num)->A`] POLY_EXTEND_UNIQUE) THEN
  REWRITE_TAC[GSYM poly_evaluate] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; I_THM; POLY_EXTEND_CONST;
    POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST; POLY_EVALUATE_CONST] THEN
  SUBGOAL_THEN
   `(\p. poly_evaluate r (poly_extend (r,poly_ring r (:V)) (poly_const r)
                           (q:W->(V->num)->A) p) (x:V->A)) =
    (\p. poly_evaluate r p x) o
    poly_extend (r,poly_ring r (:V)) (poly_const r) q`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_EVALUATE_UNIV;
    RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST]);;

let RING_POLYFUN_COMPOSE = prove
 (`!(r:A ring) (f:(W->A)->A) (g:(V->A)->W->A).
        ring_polyfun r f /\ (!w. ring_polyfun r (\x. g x w))
        ==> ring_polyfun r (\x. f (g x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_polyfun; SKOLEM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p:(W->num)->A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `q:W->(V->num)->A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `poly_extend (r,poly_ring r (:V)) (poly_const r)
                (q:W->(V->num)->A) (p:(W->num)->A)` THEN
  REWRITE_TAC[POLY_EXTEND] THEN X_GEN_TAC `x:V->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:(V->A)->W->A) x = \w. poly_evaluate r (q w) x`
  SUBST1_TAC THENL [ASM_SIMP_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_EVALUATE; POLY_EVALUATE_POLY_EXTEND]);;

let RING_POLYFUN_DIO_JOIN = prove
 (`!(r:A ring) (f:((V+W)->A)->A) (g:(U->A)->V->A) (h:(U->A)->W->A).
        ring_polyfun r f /\ (!v. ring_polyfun r (\x. g x v)) /\
        (!w. ring_polyfun r (\x. h x w))
        ==> ring_polyfun r (\x. f (dio_join (g x) (h x)))`,
  ASM_SIMP_TAC[RING_POLYFUN_COMPOSE; FORALL_SUM_THM; dio_join]);;

(* ------------------------------------------------------------------------- *)
(* Diophantine sets from finite systems of polynomial equations.             *)
(* ------------------------------------------------------------------------- *)

let DIOPHANTINE_IMP_CARRIER = prove
 (`!(r:A ring) (s:(V->A)->bool) a.
        diophantine r s /\ a IN s ==> !v. a v IN ring_carrier r`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
  REWRITE_TAC[diophantine] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:num->((V+num)->A)->A`
     (SUBST1_TAC o CONJUNCT2)))) THEN
  SIMP_TAC[IN_ELIM_THM]);;

let DIOPHANTINE_UNIV = prove
 (`!(r:A ring). diophantine r {a:V->A | !v. a v IN ring_carrier r}`,
  GEN_TAC THEN REWRITE_TAC[diophantine] THEN
  MAP_EVERY EXISTS_TAC [`0:num`; `\(i:num) (z:(V+num)->A). ring_0 r:A`] THEN
  REWRITE_TAC[LT; EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC(TAUT `q ==> (p <=> p /\ q)`) THEN
  EXISTS_TAC `(\j. ring_0 r):num->A` THEN REWRITE_TAC[RING_0]);;

let DIOPHANTINE_SYSTEM = prove
 (`!(r:A ring) (k:K->bool) (f:K->((V+W)->A)->A) (e:W->num) s.
        FINITE k /\ (!i. i IN k ==> ring_polyfun r (f i)) /\
        (!w w'. e w = e w' ==> w = w') /\
        (!a. a IN s <=>
             (!v. a v IN ring_carrier r) /\
             ?x. (!w. x w IN ring_carrier r) /\
                 !i. i IN k ==> f i (dio_join a x) = ring_0 r)
        ==> diophantine r s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FINITE_HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->K` STRIP_ASSUME_TAC o
    MATCH_MP HAS_SIZE_INDEX) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d:num->W` o
    REWRITE_RULE[INJECTIVE_LEFT_INVERSE]) THEN
  REWRITE_TAC[diophantine] THEN EXISTS_TAC `CARD(k:K->bool)` THEN
  EXISTS_TAC `\i (z:(V+num)->A).
     (f:K->((V+W)->A)->A) ((c:num->K) i)
        (dio_join (\v. z (INL v)) (\w. z (INR ((e:W->num) w))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POLYFUN_DIO_JOIN; RING_POLYFUN_VAR];
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; dio_join; ETA_AX]] THEN
  X_GEN_TAC `a:V->A` THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:W->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\j. (x:W->A) ((d:num->W) j)` THEN ASM_SIMP_TAC[ETA_AX];
    ASM_SMT_TAC[]]);;

let DIO_JOIN_EVEN_ODD_INJ = prove
 (`!(e:V->num) (e':W->num).
        (!v v'. e v = e v' ==> v = v') /\ (!w w'. e' w = e' w' ==> w = w')
        ==> !u u'. dio_join (\v. 2 * e v) (\w. 2 * e' w + 1) u =
                   dio_join (\v. 2 * e v) (\w. 2 * e' w + 1) u'
                   ==> u = u'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m n:num. ~(2 * m = 2 * n + 1) /\ ~(2 * n + 1 = 2 * m)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN CONJ_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FORALL_SUM_THM; dio_join; injectivity "sum";
                  EQ_MULT_LCANCEL; EQ_ADD_RCANCEL; ARITH_EQ] THEN
  ASM_MESON_TAC[]);;

let DIOPHANTINE_POLYFUN = prove
 (`!(r:A ring) (f:(V->A)->A).
        ring_polyfun r f
        ==> diophantine r {a | (!v. a v IN ring_carrier r) /\ f a = ring_0 r}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:K`; `:num`,`:W`] DIOPHANTINE_SYSTEM) THEN
  MAP_EVERY EXISTS_TAC
   [`{0:num}`; `\(i:num) (z:(V+num)->A). (f:(V->A)->A) (\v. z (INL v))`;
    `\j:num. j`] THEN
  REWRITE_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM;
              dio_join; ETA_AX] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POLYFUN_COMPOSE; RING_POLYFUN_VAR];
    X_GEN_TAC `a:V->A` THEN AP_TERM_TAC THEN
    REWRITE_TAC[LEFT_EXISTS_AND_THM] THEN
    MATCH_MP_TAC(TAUT `q ==> (p <=> q /\ p)`) THEN
    EXISTS_TAC `(\j. ring_0 r):num->A` THEN REWRITE_TAC[RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* Closure properties.                                                       *)
(* ------------------------------------------------------------------------- *)

let DIOPHANTINE_INTER = prove
 (`!(r:A ring) (s:(V->A)->bool) t.
        diophantine r s /\ diophantine r t ==> diophantine r (s INTER t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  GEN_REWRITE_TAC LAND_CONV [diophantine] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n1:num`; `f1:num->((V+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [diophantine] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n2:num`; `f2:num->((V+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MATCH_MP_TAC(INST_TYPE [`:num+num`,`:K`; `:num+num`,`:W`]
    DIOPHANTINE_SYSTEM) THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE INL {i:num | i < n1} UNION IMAGE INR {i:num | i < n2}`;
    `dio_join
      (\i (z:(V+(num+num))->A).
         (f1:num->((V+num)->A)->A) i
          (dio_join (\v. z (INL v)) (\j. z (INR (INL j)))))
      (\i z. (f2:num->((V+num)->A)->A) i
          (dio_join (\v. z (INL v)) (\j. z (INR (INR j)))))`;
    `dio_join (\v:num. 2 * v) (\w:num. 2 * w + 1)`] THEN
  SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_UNION;
    FORALL_IN_IMAGE; IN_ELIM_THM; dio_join] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POLYFUN_DIO_JOIN; RING_POLYFUN_VAR];
    ASM_SIMP_TAC[RING_POLYFUN_DIO_JOIN; RING_POLYFUN_VAR];
    MATCH_ACCEPT_TAC(REWRITE_RULE[]
     (ISPECL [`\j:num. j`; `\j:num. j`] DIO_JOIN_EVEN_ODD_INJ));
    ALL_TAC] THEN
  X_GEN_TAC `a:V->A` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM; ETA_AX] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `x1:num->A`))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `x2:num->A`))) THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `dio_join (x1:num->A) (x2:num->A)` THEN
    ASM_REWRITE_TAC[FORALL_SUM_THM; dio_join; ETA_AX];
    ASM_SMT_TAC[]]);;

(* Conjunctions and finite conjunctions of conditions on the points of R^V.  *)

let DIOPHANTINE_AND = prove
 (`!(r:A ring) (P:(V->A)->bool) Q.
        diophantine r {z | (!v. z v IN ring_carrier r) /\ P z} /\
        diophantine r {z | (!v. z v IN ring_carrier r) /\ Q z}
        ==> diophantine r {z | (!v. z v IN ring_carrier r) /\ P z /\ Q z}`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIOPHANTINE_INTER) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN MESON_TAC[]);;

let DIOPHANTINE_FORALL_IN = prove
 (`!(r:A ring) (P:J->(V->A)->bool) s.
        FINITE s /\
        (!j. j IN s
             ==> diophantine r {z | (!v. z v IN ring_carrier r) /\ P j z})
        ==> diophantine r {z | (!v. z v IN ring_carrier r) /\
                               !j. j IN s ==> P j z}`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[NOT_IN_EMPTY; DIOPHANTINE_UNIV; FORALL_IN_INSERT;
    DIOPHANTINE_AND]);;

let DIOPHANTINE_UNION = prove
 (`!(r:A ring) (s:(V->A)->bool) t.
        integral_domain r /\ diophantine r s /\ diophantine r t
        ==> diophantine r (s UNION t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [diophantine] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n1:num`; `f1:num->((V+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [diophantine] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n2:num`; `f2:num->((V+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MATCH_MP_TAC(INST_TYPE [`:num#num`,`:K`; `:num+num`,`:W`]
    DIOPHANTINE_SYSTEM) THEN
  MAP_EVERY EXISTS_TAC
   [`{i:num | i < n1} CROSS {j:num | j < n2}`;
    `\(u:num#num) (z:(V+(num+num))->A).
       ring_mul r
        ((f1:num->((V+num)->A)->A) (FST u)
          (dio_join (\v. z (INL v)) (\j. z (INR (INL j)))))
        ((f2:num->((V+num)->A)->A) (SND u)
          (dio_join (\v. z (INL v)) (\j. z (INR (INR j)))))`;
    `dio_join (\v:num. 2 * v) (\w:num. 2 * w + 1)`] THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FORALL_PAIR_THM; IN_CROSS;
    IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POLYFUN_MUL; RING_POLYFUN_DIO_JOIN; RING_POLYFUN_VAR];
    MATCH_ACCEPT_TAC(REWRITE_RULE[]
     (ISPECL [`\j:num. j`; `\j:num. j`] DIO_JOIN_EVEN_ODD_INJ));
    ALL_TAC] THEN
  X_GEN_TAC `a:V->A` THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; dio_join; ETA_AX] THEN
  ASM_CASES_TAC `!v. (a:V->A) v IN ring_carrier r` THEN
  ASM_SIMP_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(DISJ_CASES_THEN
     (X_CHOOSE_THEN `x:num->A` STRIP_ASSUME_TAC)) THENL
     [EXISTS_TAC `dio_join (x:num->A) (\j:num. ring_0 r)`;
      EXISTS_TAC `dio_join (\j:num. ring_0 r) (x:num->A)`] THEN
    ASM_SIMP_TAC[FORALL_SUM_THM; dio_join; ETA_AX; RING_0; RING_MUL_LZERO;
      RING_MUL_RZERO; RING_POLYFUN_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `y:(num+num)->A` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC
     `!i. i < n1 ==> (f1:num->((V+num)->A)->A) i
                       (dio_join (a:V->A) (\j. (y:(num+num)->A) (INL j))) =
                     ring_0 r`
    THENL
     [ASM_SMT_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `\j. (y:(num+num)->A) (INR j)` THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC o
        REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i0:num`; `j:num`]) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FORALL_SUM_THM; dio_join;
        RING_POLYFUN_IN_CARRIER]]]);;

let DIOPHANTINE_PREIMAGE = prove
 (`!(r:A ring) (t:(W->A)->bool) (g:(V->A)->W->A).
        diophantine r t /\ (!w. ring_polyfun r (\x. g x w))
        ==> diophantine r {a | (!v. a v IN ring_carrier r) /\ g a IN t}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  GEN_REWRITE_TAC LAND_CONV [diophantine] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:K`; `:num`,`:W`] DIOPHANTINE_SYSTEM) THEN
  MAP_EVERY EXISTS_TAC
   [`{i:num | i < n}`;
    `\(i:num) (z:(V+num)->A). (f:num->((W+num)->A)->A) i
        (dio_join ((g:(V->A)->W->A) (\v. z (INL v))) (\j. z (INR j)))`;
    `\j:num. j`] THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; dio_join; ETA_AX] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_POLYFUN_DIO_JOIN THEN
    ASM_SIMP_TAC[RING_POLYFUN_VAR] THEN X_GEN_TAC `w:W` THEN
    MP_TAC(ISPECL [`r:A ring`; `\x:V->A. (g:(V->A)->W->A) x w`;
                   `\(z:(V+num)->A) (v:V). z (INL v)`]
      RING_POLYFUN_COMPOSE) THEN
    ASM_REWRITE_TAC[RING_POLYFUN_VAR];
    ASM_SMT_TAC[RING_POLYFUN_IN_CARRIER]]);;

let DIOPHANTINE_EXISTS = prove
 (`!(r:A ring) (s:((V+W)->A)->bool).
        diophantine r s /\ (?e:W->num. !w w'. e w = e w' ==> w = w')
        ==> diophantine r
             {a | (!v. a v IN ring_carrier r) /\
                  ?b. (!w. b w IN ring_carrier r) /\ dio_join a b IN s}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  GEN_REWRITE_TAC LAND_CONV [diophantine] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  X_GEN_TAC `e:W->num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:K`; `:W+num`,`:W`]
    DIOPHANTINE_SYSTEM) THEN
  MAP_EVERY EXISTS_TAC
   [`{i:num | i < n}`;
    `\(i:num) (z:(V+(W+num))->A). (f:num->(((V+W)+num)->A)->A) i
        (dio_join (dio_join (\v. z (INL v)) (\w. z (INR (INL w))))
                  (\j. z (INR (INR j))))`;
    `dio_join (\w. 2 * (e:W->num) w) (\j:num. 2 * j + 1)`] THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POLYFUN_DIO_JOIN; RING_POLYFUN_VAR; FORALL_SUM_THM;
      dio_join];
    MP_TAC(ISPECL [`e:W->num`; `\j:num. j`] DIO_JOIN_EVEN_ODD_INJ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:V->A` THEN REWRITE_TAC[dio_join; ETA_AX; FORALL_SUM_THM] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:W->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:num->A`
       STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `dio_join (b:W->A) (x:num->A)` THEN
    ASM_REWRITE_TAC[dio_join; ETA_AX];
    ASM_SMT_TAC[]]);;

(* Projection along one or two further variables.                            *)

let DIOPHANTINE_EXISTS_2 = prove
 (`!(r:A ring) (Q:(V->A)->A->A->bool).
        diophantine r
         {e:(V+num)->A | (!x. e x IN ring_carrier r) /\
                         Q (\v. e(INL v)) (e(INR 0)) (e(INR 1))}
        ==> diophantine r
             {a | (!v. a v IN ring_carrier r) /\
                  ?c d. c IN ring_carrier r /\ d IN ring_carrier r /\
                        Q a c d}`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] DIOPHANTINE_EXISTS)) THEN
  ANTS_TAC THENL [EXISTS_TAC `\n:num. n` THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; FORALL_SUM_THM; dio_join; ETA_AX] THEN
  X_GEN_TAC `a:V->A` THEN
  ASM_CASES_TAC `!v. (a:V->A) v IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [MESON_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `\n:num. if n = 0 then c else d:A` THEN
    ASM_SMT_TAC[]]);;

let DIOPHANTINE_EXISTS_1 = prove
 (`!(r:A ring) (Q:(V->A)->A->bool).
        diophantine r
         {e:(V+num)->A | (!x. e x IN ring_carrier r) /\
                         Q (\v. e(INL v)) (e(INR 0))}
        ==> diophantine r
             {a | (!v. a v IN ring_carrier r) /\
                  ?c. c IN ring_carrier r /\ Q a c}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `\(a:V->A) (c:A) (d:A). (Q:(V->A)->A->bool) a c`]
    DIOPHANTINE_EXISTS_2) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(q <=> q') ==> (p ==> q) ==> p ==> q'`) THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[RING_0]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_diophantine_iface;;
type_invention_error := ellport_diophantine_tie;;
