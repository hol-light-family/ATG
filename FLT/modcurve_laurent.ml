(* ========================================================================= *)
(* Laurent series by coefficients: constants, q-expansions and coefficient   *)
(* maps, for the algebraic theory of modular curves.                         *)
(*                                                                           *)
(* Laurent series over a field k are the elements z of laurent_field k of    *)
(* FLT/laurentfield.ml, with coefficients laurent_coeff k i z for integers   *)
(* i. laurent_of k c is the Laurent series with coefficients c, when c is    *)
(* zero below some bound (LAURENT_OF); laurent_const k c                     *)
(* is the constant c (LAURENT_CONST); laurent_qexpand k n z is z(q^n)        *)
(* (LAURENT_QEXPAND); laurent_coeffmap (k,k') h z applies h to the           *)
(* coefficients of z (LAURENT_COEFFMAP).                                     *)
(*                                                                           *)
(* Four new constants: laurent_of, laurent_const, laurent_qexpand and        *)
(* laurent_coeffmap. The local lemma MC_INT_DIV_LMUL (integers) stays        *)
(* with its user. The file needs Elliptic/ecdivisor.ml and                   *)
(* Library/ring_groups.ml.                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 54 theorems of this file are kept.  *)

needs "Elliptic/ecdivisor.ml";;
needs "Library/ring_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* Laurent series with given coefficients.                                   *)
(* ------------------------------------------------------------------------- *)

let laurent_of = new_definition
 `laurent_of (k:A ring) (c:int->A) =
        @z. z IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i z = c i`;;

let LAURENT_COEFF_BOUNDED = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> ?b. !i. i < b ==> laurent_coeff k i z = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LAURENT_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `--(&m):int` THEN ASM_SMT_TAC[LAURENT_COEFF_REP]);;

let LAURENT_OF = prove
 (`!(k:A ring) (c:int->A) b.
        field k /\ (!i. c i IN ring_carrier k) /\
        (!i. i < b ==> c i = ring_0 k)
        ==> laurent_of k c IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (laurent_of k c) = c i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[laurent_of] THEN
  CONV_TAC SELECT_CONV THEN
  ABBREV_TAC `m = num_of_int(abs b)` THEN
  SUBGOAL_THEN `(\v:1->num. (c:int->A)(&(v one) - &m)) IN
                ring_carrier(powser_ring k (:1))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_POWSER_RING_CARRIER_COEFF; COEFF]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_div (laurent_field k)
      (laurent_embed k (\v:1->num. (c:int->A)(&(v one) - &m)))
      (ring_pow (laurent_field k) (laurent_t k) m)` THEN
  ASM_SMT_TAC[LAURENT_COEFF_REP; RING_DIV; LRF_EMBED; LRF_T_POW; COEFF]);;

let LAURENT_COEFF_SUM = prove
 (`!(k:A ring) i f n.
        field k /\ (!j. j <= n ==> f j IN ring_carrier(laurent_field k))
        ==> laurent_coeff k i (ring_sum (laurent_field k) (0..n) f) =
            ring_sum k (0..n) (\j. laurent_coeff k i (f j))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_REFL; LAURENT_COEFF_IN_CARRIER];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= n ==> j <= SUC n`] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_REFL; LE_0;
                 LAURENT_COEFF_IN_CARRIER; LAURENT_COEFF_ADD; RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Constant Laurent series.                                                  *)
(* ------------------------------------------------------------------------- *)

let laurent_const = new_definition
 `laurent_const (k:A ring) (c:A) = laurent_embed k (poly_const k c)`;;

let LAURENT_CONST = prove
 (`!k:A ring.
        field k
        ==> ring_homomorphism(k,laurent_field k) (laurent_const k) /\
            (!c. c IN ring_carrier k
                 ==> laurent_const k c IN ring_carrier(laurent_field k)) /\
            (!c i. c IN ring_carrier k
                   ==> laurent_coeff k i (laurent_const k c) =
                       if i = &0 then c else ring_0 k)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `laurent_const(k:A ring) = laurent_embed k o poly_const k`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; laurent_const]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POWSER_CONST;
      LAURENT_FIELD; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[laurent_const; LRF_EMBED; POWSER_CONST];
    ASM_SMT_TAC[laurent_const; LAURENT_COEFF_EMBED; POWSER_CONST;
      COEFF_POLY_CONST]]);;

let LAURENT_CONST_1 = prove
 (`!k:A ring.
        field k ==> laurent_const k (ring_1 k) = ring_1(laurent_field k)`,
  SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_1]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion z(q) -> z(q^n).                                           *)
(* ------------------------------------------------------------------------- *)

let laurent_qexpand = new_definition
 `laurent_qexpand (k:A ring) (n:num) z =
        laurent_of k (\i. if &n divides i then laurent_coeff k (i div &n) z
                          else ring_0 k)`;;

let MC_INT_DIV_LMUL = prove
 (`!n q. ~(n = 0) ==> (&n * q) div &n = q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN
  ASM_SMT_TAC[]);;

let LAURENT_QEXPAND = prove
 (`!(k:A ring) n z.
        field k /\ ~(n = 0) /\ z IN ring_carrier(laurent_field k)
        ==> laurent_qexpand k n z IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (laurent_qexpand k n z) =
                if &n divides i then laurent_coeff k (i div &n) z
                else ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  REWRITE_TAC[laurent_qexpand] THEN
  MP_TAC(ISPECL [`k:A ring`;
     `\i. if &n divides i
          then laurent_coeff k (i div &n)
                 (z:((1->num)->A)#((1->num)->A)->bool)
          else ring_0 k`; `&n * b:int`] LAURENT_OF) THEN
  ASM_SMT_TAC[LAURENT_COEFF_IN_CARRIER; RING_0; int_divides; MC_INT_DIV_LMUL;
    INT_LT_LMUL_EQ]);;

let LAURENT_QEXPAND_1 = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_qexpand k 1 z = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; ARITH_EQ; INT_DIVIDES_1; INT_DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* Coefficient maps.                                                         *)
(* ------------------------------------------------------------------------- *)

let laurent_coeffmap = new_definition
 `laurent_coeffmap (k:A ring,k':B ring) (h:A->B) z =
        laurent_of k' (\i. h(laurent_coeff k i z))`;;

let LAURENT_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) z.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,k') h z IN ring_carrier(laurent_field k') /\
            !i. laurent_coeff k' i (laurent_coeffmap (k,k') h z) =
                h(laurent_coeff k i z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  REWRITE_TAC[laurent_coeffmap] THEN
  ASM_SMT_TAC[LAURENT_OF; RING_HOMOMORPHISM_IN_CARRIER;
    LAURENT_COEFF_IN_CARRIER; RING_HOMOMORPHISM_0]);;

let LAURENT_COEFFMAP_INJECTIVE = prove
 (`!(k:A ring) (k':B ring) (h:A->B).
        field k /\ field k' /\ ring_homomorphism(k,k') h
        ==> !z w. z IN ring_carrier(laurent_field k) /\
                  w IN ring_carrier(laurent_field k) /\
                  laurent_coeffmap (k,k') h z = laurent_coeffmap (k,k') h w
                  ==> z = w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,k':B ring) h` MP_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k':B ring) i`) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP]);;

let LAURENT_COEFFMAP_QEXPAND = prove
 (`!(k:A ring) (k':B ring) (h:A->B) n z.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\ ~(n = 0) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,k') h (laurent_qexpand k n z) =
            laurent_qexpand k' n (laurent_coeffmap (k,k') h z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `k':B ring` THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_QEXPAND] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let LAURENT_COEFFMAP_CONST = prove
 (`!(k:A ring) (k':B ring) (h:A->B) c.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\
        c IN ring_carrier k
        ==> laurent_coeffmap (k,k') h (laurent_const k c) =
            laurent_const k' (h c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier k'` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_CONST] THEN
  X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let LAURENT_COEFFMAP_REP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) s m.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\
        s IN ring_carrier(powser_ring k (:1))
        ==> laurent_coeffmap (k,k') h
             (ring_div (laurent_field k) (laurent_embed k s)
                (ring_pow (laurent_field k) (laurent_t k) m)) =
            ring_div (laurent_field k') (laurent_embed k' (h o s))
              (ring_pow (laurent_field k') (laurent_t k') m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((h:A->B) o s) IN ring_carrier(powser_ring k' (:1))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_RING_POWERSERIES_CARRIER_COMPOSE]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; RING_DIV; LRF_EMBED; LRF_T_POW;
               LAURENT_COEFF_REP] THEN
  X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[COEFF; o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let RING_HOMOMORPHISM_LAURENT_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B).
        field k /\ field k' /\ ring_homomorphism(k,k') h
        ==> ring_homomorphism(laurent_field k,laurent_field k')
                             (laurent_coeffmap (k,k') h)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; RING_0; LRF_COEFF_0] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    ASM_SIMP_TAC[GSYM LAURENT_CONST_1; LAURENT_COEFFMAP_CONST;
                 RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]);
    X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; RING_NEG; LAURENT_COEFF_NEG] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                                       LAURENT_COEFF_IN_CARRIER]);
    MAP_EVERY X_GEN_TAC [`x:((1->num)->A)#((1->num)->A)->bool`;
                         `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; RING_ADD; LAURENT_COEFF_ADD] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                                       LAURENT_COEFF_IN_CARRIER]);
    MAP_EVERY X_GEN_TAC [`x:((1->num)->A)#((1->num)->A)->bool`;
                         `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`;
                   `y:((1->num)->A)#((1->num)->A)->bool`; `0`]
      LRF_REP_COMMON) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `s':(1->num)->A`; `m:num`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LRF_REP_MUL; LAURENT_COEFFMAP_REP;
                 LRW_POLY_MUL_IN_CARRIER] THEN
    SUBGOAL_THEN
     `((h:A->B) o s) IN ring_carrier(powser_ring k' (:1)) /\
      ((h:A->B) o s') IN ring_carrier(powser_ring k' (:1))`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_RING_POWERSERIES_CARRIER_COMPOSE]; ALL_TAC] THEN
    ASM_SIMP_TAC[LRF_REP_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `(:1)`]
      RING_HOMOMORPHISM_POWSER_RINGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:(1->num)->A`; `s':(1->num)->A`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;
