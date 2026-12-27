(* ========================================================================= *)
(* Hilbert's tenth problem over Q: a Diophantine subset of Q is the          *)
(* projection of the zero set of one polynomial with integer coefficients.   *)
(*                                                                           *)
(* A polynomial with integer coefficients in the variables x_0, x_1, ... is  *)
(* a zterm (Elliptic/h10nonstd.ml), and zval_real x t is its value at an     *)
(* assignment x of real numbers. "Diophantine" is the notion of              *)
(* Elliptic/diophantine.ml: a set of tuples over a field that is given by    *)
(* finitely many polynomial equations with coefficients in the field and     *)
(* further unknowns in the field.                                            *)
(*                                                                           *)
(* - Sums of squares. The zterm zand p q is p^2 + q^2, and zallr f n joins   *)
(*   the zterms f i, i < n, in this way. At an assignment of real numbers    *)
(*   zand p q is zero iff p and q are (ZAND_ZERO), and zallr f n is zero     *)
(*   iff every f i, i < n, is (ZALLR_ZERO).                                  *)
(* - A polynomial function over Q is, up to a nonzero integer factor, the    *)
(*   value of a zterm at the rational assignments (HQU_POLY_ZTERM,           *)
(*   HQU_POLYFUN_ZTERM).                                                     *)
(* - DIOPHANTINE_RATIONAL_ZTERM: for a Diophantine set s of rational         *)
(*   numbers, given as a set of functions 1->real, there is a zterm ph such  *)
(*   that b is in s iff ph has a rational zero x with x_0 = b. The           *)
(*   equations of the system are cleared of denominators and joined by sums  *)
(*   of squares.                                                             *)
(*                                                                           *)
(* H10/hilbert_tenth_over_q.ml applies the last theorem to the integers      *)
(* (H10Q_INTEGERS_POLYNOMIAL). The sums of squares are also those of the     *)
(* test polynomials of Elliptic/h10testpoly.ml and of the reduction of       *)
(* H10/undecidability.ml.                                                    *)
(* ========================================================================= *)

needs "Elliptic/diophantine.ml";;
needs "Elliptic/h10nonstd.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Sums of squares. The equation p = 0 is represented by the zterm p, and    *)
(* p = 0 /\ q = 0 by p^2 + q^2 = 0; zallr f n represents the equations       *)
(* f i = 0, i < n.                                                           *)
(* ------------------------------------------------------------------------- *)

let zand = new_definition
 `zand p q = ZAdd (ZMul p p) (ZMul q q)`;;

let zallr = define
 `(zallr (f:num->zterm) 0 = ZConst(&0)) /\
  (zallr f (SUC n) = zand (zallr f n) (f n))`;;

let ZAND_ZERO = prove
 (`!a p q. zval_real a (zand p q) = &0 <=>
          zval_real a p = &0 /\ zval_real a q = &0`,
  REWRITE_TAC[zand; zval_real; GSYM REAL_POW_2; REAL_SOS_EQ_0]);;

let ZALLR_ZERO = prove
 (`!a f n. zval_real a (zallr f n) = &0 <=>
          !i. i < n ==> zval_real a (f i) = &0`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[zallr; zval_real; ZAND_ZERO; int_of_num_th; LT] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial functions over Q and zterms.                                   *)
(* ------------------------------------------------------------------------- *)

(* A polynomial over Q in the variables v:V, evaluated at the rational       *)
(* numbers x(h v), is the value at x of a zterm, divided by a nonzero        *)
(* integer: by induction on the polynomial, with a common denominator in     *)
(* each step.                                                                *)

let HQU_POLY_ZTERM = prove
 (`!(h:V->num) p.
        p IN ring_carrier(poly_ring rational_field (:V))
        ==> ?t (c:int).
              ~(c = &0) /\
              !x. (!j. rational(x j))
                  ==> zval_real x t =
                      real_of_int c *
                      poly_evaluate rational_field p (\v. x(h v))`,
  let tac hom tm =
    MAP_EVERY X_GEN_TAC [`p:(V->num)->real`; `q:(V->num)->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `t1:zterm` (X_CHOOSE_THEN `c1:int` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `t2:zterm`
         (X_CHOOSE_THEN `c2:int` STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [tm; `c1 * c2:int`] THEN
    ASM_REWRITE_TAC[INT_ENTIRE] THEN
    X_GEN_TAC `x:num->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `\v:V. (x:num->real)(h v)`]
      RING_HOMOMORPHISM_POLY_EVALUATE_UNIV) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o SPECL [`p:(V->num)->real`; `q:(V->num)->real`] o
      MATCH_MP hom) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[zval_real; int_mul_th] THEN CONV_TAC REAL_RING in
  GEN_TAC THEN MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  REWRITE_TAC[IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_RATIONAL_FIELD]) THEN
    GEN_REWRITE_TAC LAND_CONV [RATIONAL_INT_FRAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`ZConst m`; `n:int`] THEN
    ASM_SIMP_TAC[POLY_EVALUATE_CONST; zval_real] THEN
    X_GEN_TAC `x:num->real` THEN DISCH_THEN(K ALL_TAC) THEN
    UNDISCH_TAC `~(n:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th] THEN
    CONV_TAC REAL_FIELD;
    X_GEN_TAC `i:V` THEN
    MAP_EVERY EXISTS_TAC [`ZVar((h:V->num) i)`; `&1:int`] THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ; ARITH_EQ; POLY_EVALUATE_VAR; IN_RATIONAL_FIELD;
      zval_real; int_of_num_th; REAL_MUL_LID];
    tac RING_HOMOMORPHISM_ADD
     `ZAdd (ZMul (ZConst c2) t1) (ZMul (ZConst c1) t2)`;
    tac RING_HOMOMORPHISM_MUL `ZMul t1 t2`]);;

let HQU_POLYFUN_ZTERM = prove
 (`!(h:V->num) (f:(V->real)->real).
        ring_polyfun rational_field f
        ==> ?t (c:int).
              ~(c = &0) /\
              !x. (!j. rational(x j))
                  ==> zval_real x t = real_of_int c * f (\v. x(h v))`,
  ASM_SMT_TAC[ring_polyfun; IN_RATIONAL_FIELD; HQU_POLY_ZTERM]);;

(* ------------------------------------------------------------------------- *)
(* A Diophantine subset of Q is the projection of the zero set of one zterm. *)
(* ------------------------------------------------------------------------- *)

(* An assignment composed with a naming of the variables of a sum type.      *)

let HQU_DIO_JOIN_NAMES = prove
 (`!(x:B->A) (g:V->B) (h:W->B).
        (\u. x(dio_join g h u)) = dio_join (\v. x(g v)) (\w. x(h w))`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; dio_join]);;

(* The parameter of the system is the variable 0 and its unknown j is the    *)
(* variable j + 1. The equation i, multiplied by a common denominator,       *)
(* becomes a zterm t i, and the n equations become zallr t n, the iterated   *)
(* sum of squares.                                                           *)

let DIOPHANTINE_RATIONAL_ZTERM = prove
 (`!s:(1->real)->bool.
        diophantine rational_field s
        ==> ?ph. !b. (\u:1. b) IN s <=>
                     ?x. (!j. rational(x j)) /\ x 0 = b /\
                         zval_real x ph = &0`,
  GEN_TAC THEN REWRITE_TAC[diophantine; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?t (c:int).
               ~(c = &0) /\
               !x. (!j. rational(x j))
                   ==> zval_real x t =
                       real_of_int c *
                       (f:num->((1+num)->real)->real) i
                         (dio_join (\u:1. x 0) (\j. x(j + 1)))`
   (X_CHOOSE_THEN `t:num->zterm`
     (X_CHOOSE_THEN `c:num->int` (LABEL_TAC "tc")) o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
  THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`dio_join (\u:1. 0) (\j:num. j + 1)`;
                   `(f:num->((1+num)->real)->real) i`] HQU_POLYFUN_ZTERM) THEN
    ASM_SIMP_TAC[HQU_DIO_JOIN_NAMES];
    ALL_TAC] THEN
  EXISTS_TAC `zallr (t:num->zterm) n` THEN X_GEN_TAC `b:real` THEN
  REWRITE_TAC[IN_ELIM_THM; ZALLR_ZERO; IN_RATIONAL_FIELD;
              RATIONAL_FIELD_CLAUSES] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:num->real` STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `y = \k. if k = 0 then b:real else x(k - 1)` THEN
    SUBGOAL_THEN
     `(!j. rational((y:num->real) j)) /\ y 0 = b /\
      (!j. y(j + 1) = (x:num->real) j)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `y:num->real` THEN ASM_SIMP_TAC[ETA_AX; REAL_MUL_RZERO];
    DISCH_THEN(X_CHOOSE_THEN `y:num->real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z")))) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `\j. (y:num->real)(j + 1)` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "tc" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC `y:num->real`)) THEN
    USE_THEN "z" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[int_eq; int_of_num_th] THEN CONV_TAC REAL_FIELD]);;
