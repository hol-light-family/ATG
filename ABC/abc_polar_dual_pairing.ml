(* ========================================================================= *)
(* Duality on a truncated range: pairings of polynomials that are perfect    *)
(* on a subspace, the solution (response) of the pairing equation, and       *)
(* pairings respecting a grading on the monomial basis.                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials as in ABC/abc_homogeneous.ml: over a ring k:K ring (with    *)
(*   the hypothesis field k where it is needed), in                          *)
(*   ring_carrier(poly_ring k vs) for a variable set vs:V->bool; the         *)
(*   coefficient of m in f is f m, the support is the set of m with          *)
(*   ~(f m = ring_0 k), the scalar action c . f is                           *)
(*   poly_mul k (poly_const k c) f, the monomial of m with coefficient 1 is  *)
(*   tr_mv_polynomial_monomial k m (ring_1 k).                               *)
(* - The ambient space of a pairing is a polynomial space,                   *)
(*   ring_carrier(poly_ring k vs). A subspace S is a set of polynomials      *)
(*   with abc_polar_poly_subspace k vs S. The bilinear form b is a HOL       *)
(*   function, with abc_polar_poly_bilinear k vs b as a hypothesis where     *)
(*   its linearity is used.                                                  *)
(* - The definitions for linear algebra on polynomials:                      *)
(*     abc_polar_poly_linear k vs ws f   (f is linear from the polynomials   *)
(*                                        on vs to those on ws),             *)
(*     abc_polar_poly_functional k vs l  (l is a linear functional on the    *)
(*                                        polynomials on vs),                *)
(*     abc_polar_poly_bilinear k vs b,  abc_polar_poly_subspace k vs S,      *)
(*     abc_polar_restrict_support k vs M (the polynomials on vs with         *)
(*                                        support in M).                     *)
(* - That b is perfect on S (both curried maps from S to its dual are        *)
(*   bijective) is abc_polar_perfect_on k vs b S: S is a subspace, b is      *)
(*   nondegenerate on S on both sides, and every linear functional on the    *)
(*   whole polynomial space is represented on S on both sides (the same      *)
(*   over a field, since functionals on a subspace extend).                  *)
(* - The response of a functional l is abc_polar_perfect_on_response b S l,  *)
(*   defined by choice (ABC_POLAR_PERFECT_ON_MEM_RESPONSE). Its linearity in *)
(*   l is not a theorem of this file: the files that use it prove it inside  *)
(*   their proofs.                                                           *)
(* - ABC_POLAR_PERFECT_ON_OF_RIGHT (nondegeneracy on the right gives         *)
(*   perfectness) is stated for S = abc_polar_restrict_support k vs M with   *)
(*   M a finite set of multi-indices.                                        *)
(* - ABC_POLAR_DETECT_MONOMIAL is stated for linear functionals.             *)
(* - That b respects the grading by the weights w is                         *)
(*   abc_polar_graded_pair k vs b w, with w:V->real and the weight           *)
(*   abc_witt_weight of ABC/abc_witt_weight.ml, for multi-indices m with     *)
(*   monomial vs m (finite support inside vs).                               *)
(* - The flipped pairing is \x y. b y x (ABC_POLAR_PERFECT_ON_FLIP,          *)
(*   ABC_POLAR_GRADED_PAIR_FLIP).                                            *)
(* - Lemmas, a toolkit used by the later files ABC/abc_polar_*.ml:           *)
(*   carriers and closure (ABC_POLAR_POLY_CARRIER, _POLY_CLOSED,             *)
(*   _POLY_SUPPORT_MONOMIAL, _MONO_IN), coefficients and                     *)
(*   expansions in the monomial basis (_SMUL_MONO_APPLY, _POLY_EXPAND,       *)
(*   _LINCOMB_IN, _LINCOMB_COEFF, _FUNCTIONAL_EXPAND,                        *)
(*   _FUNCTIONAL_EXPAND_GEN, _RESTRICT_EXPAND, _BIL_EXPAND_LEFT,             *)
(*   _BIL_EXPAND_RIGHT), functionals (_FUNCTIONAL_0, _FUNCTIONAL_SUM,        *)
(*   _FUNCTIONAL_SUB, _FUNCTIONAL_IN, _BILINEAR_LEFT, _BILINEAR_RIGHT,       *)
(*   _BILINEAR_IN), subspaces (_RESTRICT_SUPPORT_SUBSPACE, _SUBSPACE_SUB,    *)
(*   _IN_RESTRICT_SUPPORT, _RESTRICT_SUPPORT_BASIS, _LINCOMB_RESTRICT,       *)
(*   _KEEP_IN), the linear system solver ABC_POLAR_LINSYS (field k, finite   *)
(*   index set, via RING_DET_UNIT_INVERSE of Library/ring_det.ml) with       *)
(*   _SUM_ASSOC, and _PERFECT_ON_RESPONSE, _PERFECT_ON_NONDEG,               *)
(*   _OF_RIGHT_KILL; the ring structure of poly_ring                         *)
(*   (ABC_POLAR_POLY_RING_0, _RING_1, _RING_ADD, _RING_MUL) and linear maps  *)
(*   (ABC_POLAR_POLY_LINEAR_0, _LINEAR_SUM; ABC_POLAR_DILATE_LINEAR_COMPOSE; *)
(*   ABC_POLAR_EXTEND_LINEAR_EXPAND: a linear map in terms of its values on  *)
(*   the monomials; ABC_POLAR_EXTEND_BASIS_LINEAR: the linear map with given *)
(*   values B m on the monomials), and the ring laws of poly_mul and         *)
(*   poly_add on a carrier (ABC_POLAR_DIGIT_POLY_MUL_0, _POLY_LDISTRIB,      *)
(*   _POLY_MUL_LCOMM, _POLY_MUL_ASSOC).                                      *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 65 of the 66 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
needs "ABC/abc_witt_weight.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Linear maps, functionals, bilinear forms and subspaces.                   *)
(* ------------------------------------------------------------------------- *)

let abc_polar_poly_linear = new_definition
 `abc_polar_poly_linear (k:K ring) (vs:V->bool) (ws:W->bool)
                        (f:((V->num)->K)->((W->num)->K)) <=>
        (!x. x IN ring_carrier(poly_ring k vs)
             ==> f x IN ring_carrier(poly_ring k ws)) /\
        (!x y. x IN ring_carrier(poly_ring k vs) /\
               y IN ring_carrier(poly_ring k vs)
               ==> f(poly_add k x y) = poly_add k (f x) (f y)) /\
        (!c x. c IN ring_carrier k /\ x IN ring_carrier(poly_ring k vs)
               ==> f(poly_mul k (poly_const k c) x) =
                   poly_mul k (poly_const k c) (f x))`;;

let abc_polar_poly_functional = new_definition
 `abc_polar_poly_functional (k:K ring) (vs:V->bool) (l:((V->num)->K)->K) <=>
        (!x. x IN ring_carrier(poly_ring k vs) ==> l x IN ring_carrier k) /\
        (!x y. x IN ring_carrier(poly_ring k vs) /\
               y IN ring_carrier(poly_ring k vs)
               ==> l(poly_add k x y) = ring_add k (l x) (l y)) /\
        (!c x. c IN ring_carrier k /\ x IN ring_carrier(poly_ring k vs)
               ==> l(poly_mul k (poly_const k c) x) = ring_mul k c (l x))`;;

let abc_polar_poly_bilinear = new_definition
 `abc_polar_poly_bilinear (k:K ring) (vs:V->bool)
                          (b:((V->num)->K)->((V->num)->K)->K) <=>
        (!y. y IN ring_carrier(poly_ring k vs)
             ==> abc_polar_poly_functional k vs (b y)) /\
        (!x. x IN ring_carrier(poly_ring k vs)
             ==> abc_polar_poly_functional k vs (\y. b y x))`;;

let abc_polar_poly_subspace = new_definition
 `abc_polar_poly_subspace (k:K ring) (vs:V->bool) (S:((V->num)->K)->bool) <=>
        S SUBSET ring_carrier(poly_ring k vs) /\
        poly_0 k IN S /\
        (!x y. x IN S /\ y IN S ==> poly_add k x y IN S) /\
        (!c x. c IN ring_carrier k /\ x IN S
               ==> poly_mul k (poly_const k c) x IN S)`;;

let abc_polar_restrict_support = new_definition
 `abc_polar_restrict_support (k:K ring) (vs:V->bool) (M:(V->num)->bool) =
        {f | f IN ring_carrier(poly_ring k vs) /\
             !m. ~(f m = ring_0 k) ==> m IN M}`;;

(* ------------------------------------------------------------------------- *)
(* Perfect pairings on a subspace and the response.                          *)
(* ------------------------------------------------------------------------- *)

let abc_polar_perfect_on = new_definition
 `abc_polar_perfect_on (k:K ring) (vs:V->bool)
                       (b:((V->num)->K)->((V->num)->K)->K) S <=>
        abc_polar_poly_subspace k vs S /\
        (!x. x IN S /\ (!y. y IN S ==> b y x = ring_0 k) ==> x = poly_0 k) /\
        (!y. y IN S /\ (!x. x IN S ==> b y x = ring_0 k) ==> y = poly_0 k) /\
        (!l. abc_polar_poly_functional k vs l
             ==> ?x. x IN S /\ !y. y IN S ==> b y x = l y) /\
        (!l. abc_polar_poly_functional k vs l
             ==> ?y. y IN S /\ !x. x IN S ==> b y x = l x)`;;

let abc_polar_perfect_on_response = new_definition
 `abc_polar_perfect_on_response (b:((V->num)->K)->((V->num)->K)->K) S
                     (l:((V->num)->K)->K) =
        @x. x IN S /\ !y. y IN S ==> b y x = l y`;;

let ABC_POLAR_POLY_CARRIER = prove
 (`!(k:K ring) (vs:V->bool) p.
        p IN ring_carrier(poly_ring k vs) <=>
        (!m. p m IN ring_carrier k) /\ FINITE {m | ~(p m = ring_0 k)} /\
        (!m. ~(p m = ring_0 k) ==> monomial vs m)`,
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN SMT_TAC[]);;

let ABC_POLAR_POLY_CLOSED = prove
 (`!(k:K ring) (vs:V->bool).
     poly_0 k IN ring_carrier(poly_ring k vs) /\
     poly_1 k IN ring_carrier(poly_ring k vs) /\
     (!c. c IN ring_carrier k ==> poly_const k c IN ring_carrier(poly_ring k vs)) /\
     (!i. i IN vs ==> poly_var k i IN ring_carrier(poly_ring k vs)) /\
     (!x y. x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs)
            ==> poly_add k x y IN ring_carrier(poly_ring k vs)) /\
     (!x y. x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs)
            ==> poly_sub k x y IN ring_carrier(poly_ring k vs)) /\
     (!x y. x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs)
            ==> poly_mul k x y IN ring_carrier(poly_ring k vs)) /\
     (!x. x IN ring_carrier(poly_ring k vs)
          ==> poly_neg k x IN ring_carrier(poly_ring k vs))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `poly_0 (k:K ring) = ring_0(poly_ring k (vs:V->bool)) /\
    poly_1 k = ring_1(poly_ring k vs) /\
    poly_add k = ring_add(poly_ring k vs) /\
    poly_sub k = ring_sub(poly_ring k vs) /\
    poly_mul k = ring_mul(poly_ring k vs) /\
    poly_neg k = ring_neg(poly_ring k vs)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_ADD; RING_SUB; RING_MUL; RING_NEG; POLY_CONST; POLY_VAR]);;

let ABC_POLAR_MONO_IN = prove
 (`!(k:K ring) (vs:V->bool) m.
        monomial vs m
        ==> tr_mv_polynomial_monomial k m (ring_1 k) IN
            ring_carrier(poly_ring k vs)`,
  ASM_SMT_TAC[monomial; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1]);;

let ABC_POLAR_SMUL_MONO_APPLY = prove
 (`!(k:K ring) c (m:V->num) n.
        c IN ring_carrier k /\ FINITE(monomial_vars m)
        ==> poly_mul k (poly_const k c) (tr_mv_polynomial_monomial k m (ring_1 k))
              n = if n = m then c else ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `(:V)`; `c:K`;
                 `tr_mv_polynomial_monomial (k:K ring) (m:V->num) (ring_1 k)`;
                 `n:V->num`] TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY) THEN
  ASM_SMT_TAC[ABC_POLAR_MONO_IN; monomial; TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY;
    RING_MUL_RID; RING_MUL_RZERO]);;

let ABC_POLAR_POLY_EXPAND = prove
 (`!(k:K ring) (vs:V->bool) p TS.
        p IN ring_carrier(poly_ring k vs) /\ FINITE TS /\
        (!m. ~(p m = ring_0 k) ==> m IN TS) /\ (!m. m IN TS ==> monomial vs m)
        ==> ring_sum (poly_ring k vs) TS
              (\m. poly_mul k (poly_const k (p m))
                              (tr_mv_polynomial_monomial k m (ring_1 k))) = p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m:V->num. p m IN ring_carrier(k:K ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_POLY_CARRIER]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_MONO_IN]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `n:V->num` THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:K ring) TS (\m:V->num. if m = n then p n else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; monomial; ABC_POLAR_SMUL_MONO_APPLY];
    REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SMT_TAC[]]);;

let ABC_POLAR_POLY_ADD_0 = prove
 (`!(k:K ring). poly_add k (poly_0 k) (poly_0 k):(V->num)->K = poly_0 k`,
  ASM_SIMP_TAC[poly_add; poly_0; poly_const; COND_ID; RING_ADD_LZERO; RING_0]);;

let ABC_POLAR_FUNCTIONAL_0 = prove
 (`!(k:K ring) (vs:V->bool) l.
        abc_polar_poly_functional k vs l ==> l(poly_0 k) = ring_0 k`,
  REWRITE_TAC[abc_polar_poly_functional] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`poly_0 k:(V->num)->K`; `poly_0 k:(V->num)->K`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `poly_0 k:(V->num)->K`) THEN
  REWRITE_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_POLY_ADD_0] THEN
  CONV_TAC RING_RULE);;

let ABC_POLAR_FUNCTIONAL_SUM = prove
 (`!(k:K ring) (vs:V->bool) l (TS:I->bool) f.
        abc_polar_poly_functional k vs l /\ FINITE TS /\
        (!i. i IN TS ==> f i IN ring_carrier(poly_ring k vs))
        ==> l (ring_sum (poly_ring k vs) TS f) = ring_sum k TS (\i. l (f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`TS:I->bool`,`TS:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT] THEN ASM_SMT_TAC[POLY_RING_CLAUSES;
    ABC_POLAR_FUNCTIONAL_0; abc_polar_poly_functional; RING_SUM]);;

let ABC_POLAR_POLY_SUPPORT = prove
 (`!(k:K ring) (vs:V->bool) p.
        p IN ring_carrier(poly_ring k vs)
        ==> FINITE {m | ~(p m = ring_0 k)} /\
            (!m. m IN {m | ~(p m = ring_0 k)} ==> monomial vs m)`,
  SIMP_TAC[ABC_POLAR_POLY_CARRIER; IN_ELIM_THM]);;

let ABC_POLAR_FUNCTIONAL_EXPAND = prove
 (`!(k:K ring) (vs:V->bool) l x.
        abc_polar_poly_functional k vs l /\ x IN ring_carrier(poly_ring k vs)
        ==> l x = ring_sum k {m | ~(x m = ring_0 k)}
                    (\m. ring_mul k (x m)
                           (l (tr_mv_polynomial_monomial k m (ring_1 k))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_POLY_SUPPORT) THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `x:(V->num)->K`;
                 `{m | ~((x:(V->num)->K) m = ring_0 k)}`] ABC_POLAR_POLY_EXPAND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_FUNCTIONAL_SUM o lhand o snd) THEN
  ASM_SMT_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_MONO_IN; RING_SUM_EQ; abc_polar_poly_functional;
    ABC_POLAR_POLY_CARRIER]);;

let ABC_POLAR_SUM_ASSOC = prove
 (`!(k:K ring) (s:A->bool) (t:B->bool) f g h.
        FINITE s /\ FINITE t /\ (!j. j IN s ==> f j IN ring_carrier k) /\
        (!j l. j IN s /\ l IN t ==> g j l IN ring_carrier k) /\
        (!l. l IN t ==> h l IN ring_carrier k)
        ==> ring_sum k s (\j. ring_mul k (f j)
                                (ring_sum k t (\l. ring_mul k (g j l) (h l)))) =
            ring_sum k t (\l. ring_mul k
                                (ring_sum k s (\j. ring_mul k (f j) (g j l)))
                                (h l))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:K ring) (s:A->bool) (\j. ring_sum k (t:B->bool)
      (\l. ring_mul k ((f:A->K) j) (ring_mul k ((g:A->B->K) j l) ((h:B->K) l))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_LMUL; RING_MUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; RING_MUL_ASSOC; RING_SUM_RMUL]);;

let ABC_POLAR_LINSYS = prove
 (`!(k:K ring) (s:A->bool) (a:A->A->K).
        field k /\ FINITE s /\
        (!i j. i IN s /\ j IN s ==> a i j IN ring_carrier k) /\
        (!c. (!j. j IN s ==> c j IN ring_carrier k) /\
             (!i. i IN s
                  ==> ring_sum k s (\j. ring_mul k (a i j) (c j)) = ring_0 k)
             ==> !j. j IN s ==> c j = ring_0 k)
        ==> (!b. (!i. i IN s ==> b i IN ring_carrier k)
                 ==> ?y. (!j. j IN s ==> y j IN ring_carrier k) /\
                         !i. i IN s
                             ==> ring_sum k s (\j. ring_mul k (a i j) (y j)) =
                                 b i) /\
            (!c. (!i. i IN s ==> c i IN ring_carrier k) /\
                 (!j. j IN s
                      ==> ring_sum k s (\i. ring_mul k (c i) (a i j)) = ring_0 k)
                 ==> !i. i IN s ==> c i = ring_0 k) /\
            (!b. (!j. j IN s ==> b j IN ring_carrier k)
                 ==> ?y. (!i. i IN s ==> y i IN ring_carrier k) /\
                         !j. j IN s
                             ==> ring_sum k s (\i. ring_mul k (y i) (a i j)) =
                                 b j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `s:A->bool`; `a:A->A->K`]
    RING_DET_UNIT_INVERSE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_DET; RING_DET_INDEPENDENT_COLUMNS];
    POP_ASSUM(K ALL_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:A->A->K` STRIP_ASSUME_TAC)] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `b:A->K` THEN DISCH_TAC THEN
    EXISTS_TAC `\j. ring_sum k s (\l. ring_mul k ((m:A->A->K) j l) (b l))` THEN
    CONJ_TAC THENL [SIMP_TAC[RING_SUM]; ALL_TAC] THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_SUM_ASSOC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k s (\l. if l = i then (b:A->K) i else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]];
    X_GEN_TAC `c:A->K` THEN STRIP_TAC THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k s (\j. ring_mul k
         (ring_sum k s (\l. ring_mul k ((c:A->K) l) ((a:A->A->K) l j)))
         ((m:A->A->K) j i))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[RING_MUL_LZERO]] THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABC_POLAR_SUM_ASSOC o rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k s (\l. if l = i then (c:A->K) i else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO];
    X_GEN_TAC `b:A->K` THEN DISCH_TAC THEN
    EXISTS_TAC `\i. ring_sum k s (\l. ring_mul k ((b:A->K) l) ((m:A->A->K) l i))` THEN
    CONJ_TAC THENL [SIMP_TAC[RING_SUM]; ALL_TAC] THEN
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k s (\l. ring_mul k ((b:A->K) l)
         (ring_sum k s (\i. ring_mul k ((m:A->A->K) l i) ((a:A->A->K) i j))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      TRANS_TAC EQ_TRANS
       `ring_sum k s (\l. if l = j then (b:A->K) j else ring_0 k)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO];
        ASM_SIMP_TAC[RING_SUM_DELTA]]] THEN
    ASM_SIMP_TAC[ABC_POLAR_SUM_ASSOC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    BETA_TAC THEN REFL_TAC]);;

let ABC_POLAR_POLY_SUPPORT_MONOMIAL = prove
 (`!(k:K ring) (vs:V->bool) p m.
        p IN ring_carrier(poly_ring k vs) /\ ~(p m = ring_0 k)
        ==> monomial vs m`,
  MATCH_ACCEPT_TAC POLY_MONOMIALS);;

let ABC_POLAR_RESTRICT_SUPPORT_SUBSPACE = prove
 (`!(k:K ring) (vs:V->bool) M.
        abc_polar_poly_subspace k vs (abc_polar_restrict_support k vs M)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_polar_poly_subspace; abc_polar_restrict_support; SUBSET;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[ABC_POLAR_POLY_CLOSED; TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY;
    TR_MV_POLYNOMIAL_COEFF_ADD_APPLY; POLY_MONOMIAL_IN_CARRIER; RING_ADD_LZERO;
    TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; RING_MUL_RZERO]);;

let ABC_POLAR_FUNCTIONAL_EXPAND_GEN = prove
 (`!(k:K ring) (vs:V->bool) l x TS.
        abc_polar_poly_functional k vs l /\ x IN ring_carrier(poly_ring k vs) /\
        FINITE TS /\ (!m. ~(x m = ring_0 k) ==> m IN TS) /\
        (!m. m IN TS ==> monomial vs m)
        ==> l x = ring_sum k TS
                    (\m. ring_mul k (x m)
                           (l (tr_mv_polynomial_monomial k m (ring_1 k))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `x:(V->num)->K`;
                 `TS:(V->num)->bool`] ABC_POLAR_POLY_EXPAND) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_FUNCTIONAL_SUM o lhand o snd) THEN
  ASM_SMT_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_MONO_IN; RING_SUM_EQ; abc_polar_poly_functional;
    POLY_MONOMIAL_IN_CARRIER]);;

let ABC_POLAR_LINCOMB_IN = prove
 (`!(k:K ring) (vs:V->bool) TS c.
        ring_sum (poly_ring k vs) TS
          (\m. poly_mul k (poly_const k (c m))
                 (tr_mv_polynomial_monomial k m (ring_1 k))) IN
        ring_carrier(poly_ring k vs)`,
  REWRITE_TAC[RING_SUM]);;

let ABC_POLAR_LINCOMB_COEFF = prove
 (`!(k:K ring) (vs:V->bool) TS c n.
        FINITE TS /\ (!m. m IN TS ==> monomial vs m) /\
        (!m. m IN TS ==> c m IN ring_carrier k)
        ==> ring_sum (poly_ring k vs) TS
              (\m. poly_mul k (poly_const k (c m))
                     (tr_mv_polynomial_monomial k m (ring_1 k))) n =
            if n IN TS then c n else ring_0 k`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_SUM o rator o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_MONO_IN]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:K ring) TS (\m:V->num. if m = n then c n else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; monomial; ABC_POLAR_SMUL_MONO_APPLY];
    ASM_SMT_TAC[RING_SUM_DELTA]]);;

let ABC_POLAR_POLY_NEG_CMUL = prove
 (`!(k:K ring) (vs:V->bool) y.
        y IN ring_carrier(poly_ring k vs)
        ==> poly_mul k (poly_const k (ring_neg k (ring_1 k))) y = poly_neg k y`,
  ASM_SMT_TAC[IN_POLY_RING_CARRIER; POLY_MUL_CONST; RING_NEG; RING_1; poly_neg; FUN_EQ_THM;
    POLY_MONOMIAL_IN_CARRIER; RING_MUL_LNEG; RING_MUL_LID]);;

let ABC_POLAR_POLY_SUB_CMUL = prove
 (`!(k:K ring) (vs:V->bool) x y.
        y IN ring_carrier(poly_ring k vs)
        ==> poly_sub k x y =
            poly_add k x (poly_mul k (poly_const k (ring_neg k (ring_1 k))) y)`,
  SIMP_TAC[ABC_POLAR_POLY_NEG_CMUL; POLY_SUB]);;

let ABC_POLAR_FUNCTIONAL_SUB = prove
 (`!(k:K ring) (vs:V->bool) l x y.
        abc_polar_poly_functional k vs l /\
        x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs)
        ==> l (poly_sub k x y) = ring_sub k (l x) (l y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_POLAR_POLY_SUB_CMUL] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [abc_polar_poly_functional]) THEN
  SUBGOAL_THEN
   `poly_mul k (poly_const k (ring_neg k (ring_1 k))) (y:(V->num)->K) IN
    ring_carrier(poly_ring k vs)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; RING_NEG; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_NEG; RING_1] THEN
  SUBGOAL_THEN `(l:((V->num)->K)->K) x IN ring_carrier k /\
                l y IN ring_carrier k` MP_TAC THENL
   [ASM_SIMP_TAC[]; CONV_TAC RING_RULE]);;

let ABC_POLAR_SUBSPACE_SUB = prove
 (`!(k:K ring) (vs:V->bool) S x y.
        abc_polar_poly_subspace k vs S /\ x IN S /\ y IN S
        ==> poly_sub k x y IN S`,
  REWRITE_TAC[abc_polar_poly_subspace; SUBSET] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_POLY_SUB_CMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_NEG; RING_1]);;

let ABC_POLAR_PERFECT_ON_RESPONSE = prove
 (`!(k:K ring) (vs:V->bool) b S l.
        abc_polar_perfect_on k vs b S /\ abc_polar_poly_functional k vs l
        ==> abc_polar_perfect_on_response b S l IN S /\
            !y. y IN S ==> b y (abc_polar_perfect_on_response b S l) = l y`,
  ASM_SMT_TAC[abc_polar_perfect_on; abc_polar_perfect_on_response]);;

let ABC_POLAR_PERFECT_ON_NONDEG = prove
 (`!(k:K ring) (vs:V->bool) b S.
        abc_polar_perfect_on k vs b S
        ==> abc_polar_poly_subspace k vs S /\
            (!x. x IN S /\ (!y. y IN S ==> b y x = ring_0 k) ==> x = poly_0 k) /\
            (!y. y IN S /\ (!x. x IN S ==> b y x = ring_0 k) ==> y = poly_0 k)`,
  ASM_SMT_TAC[abc_polar_perfect_on]);;

let ABC_POLAR_BILINEAR_LEFT = prove
 (`!(k:K ring) (vs:V->bool) b y.
        abc_polar_poly_bilinear k vs b /\ y IN ring_carrier(poly_ring k vs)
        ==> abc_polar_poly_functional k vs (b y)`,
  SIMP_TAC[abc_polar_poly_bilinear]);;

let ABC_POLAR_BILINEAR_RIGHT = prove
 (`!(k:K ring) (vs:V->bool) b x.
        abc_polar_poly_bilinear k vs b /\ x IN ring_carrier(poly_ring k vs)
        ==> abc_polar_poly_functional k vs (\y. b y x)`,
  SIMP_TAC[abc_polar_poly_bilinear]);;

let ABC_POLAR_SUPPORT_MONO_IN = prove
 (`!(k:K ring) (vs:V->bool) x m.
        x IN ring_carrier(poly_ring k vs) /\ ~(x m = ring_0 k)
        ==> tr_mv_polynomial_monomial k m (ring_1 k) IN
            ring_carrier(poly_ring k vs)`,
  MESON_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL; ABC_POLAR_MONO_IN]);;

let ABC_POLAR_IN_RESTRICT_SUPPORT = prove
 (`!(k:K ring) (vs:V->bool) M x.
        x IN abc_polar_restrict_support k vs M <=>
        x IN ring_carrier(poly_ring k vs) /\ !m. ~(x m = ring_0 k) ==> m IN M`,
  REWRITE_TAC[abc_polar_restrict_support; IN_ELIM_THM]);;

let ABC_POLAR_RESTRICT_SUPPORT_BASIS = prove
 (`!(k:K ring) (vs:V->bool) M.
        FINITE M
        ==> FINITE {m | m IN M /\ monomial vs m} /\
            (!m. m IN {m | m IN M /\ monomial vs m} ==> monomial vs m) /\
            (!x m. x IN abc_polar_restrict_support k vs M /\ ~(x m = ring_0 k)
                   ==> m IN {m | m IN M /\ monomial vs m}) /\
            (!m. m IN {m | m IN M /\ monomial vs m}
                 ==> tr_mv_polynomial_monomial k m (ring_1 k) IN
                     abc_polar_restrict_support k vs M)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ABC_POLAR_IN_RESTRICT_SUPPORT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_SUBSET; ABC_POLAR_POLY_SUPPORT_MONOMIAL; ABC_POLAR_MONO_IN;
    TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY]);;

let ABC_POLAR_LINCOMB_RESTRICT = prove
 (`!(k:K ring) (vs:V->bool) M c.
        FINITE M /\ (!m. m IN {m | m IN M /\ monomial vs m} ==> c m IN ring_carrier k)
        ==> ring_sum (poly_ring k vs) {m | m IN M /\ monomial vs m}
              (\m. poly_mul k (poly_const k (c m))
                     (tr_mv_polynomial_monomial k m (ring_1 k))) IN
            abc_polar_restrict_support k vs M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`k:K ring`; `vs:V->bool`] o
    MATCH_MP ABC_POLAR_RESTRICT_SUPPORT_BASIS) THEN
  REWRITE_TAC[ABC_POLAR_IN_RESTRICT_SUPPORT; ABC_POLAR_LINCOMB_IN] THEN
  ASM_SMT_TAC[ABC_POLAR_LINCOMB_COEFF]);;

let ABC_POLAR_RESTRICT_EXPAND = prove
 (`!(k:K ring) (vs:V->bool) M l x.
        FINITE M /\ abc_polar_poly_functional k vs l /\
        x IN abc_polar_restrict_support k vs M
        ==> l x = ring_sum k {m | m IN M /\ monomial vs m}
                    (\m. ring_mul k (x m)
                           (l (tr_mv_polynomial_monomial k m (ring_1 k))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`k:K ring`; `vs:V->bool`] o
    MATCH_MP ABC_POLAR_RESTRICT_SUPPORT_BASIS) THEN
  ASM_SMT_TAC[ABC_POLAR_FUNCTIONAL_EXPAND_GEN; ABC_POLAR_IN_RESTRICT_SUPPORT]);;

let ABC_POLAR_BILINEAR_IN = prove
 (`!(k:K ring) (vs:V->bool) b x y.
        abc_polar_poly_bilinear k vs b /\
        x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs)
        ==> b x y IN ring_carrier k`,
  SIMP_TAC[abc_polar_poly_bilinear; abc_polar_poly_functional]);;

let ABC_POLAR_OF_RIGHT_KILL = prove
 (`!(k:K ring) (vs:V->bool) b (M:(V->num)->bool) c.
        FINITE M /\ abc_polar_poly_bilinear k vs b /\
        (!j. j IN {m | m IN M /\ monomial vs m} ==> c j IN ring_carrier k) /\
        (!i. i IN {m | m IN M /\ monomial vs m}
             ==> ring_sum k {m | m IN M /\ monomial vs m}
                   (\j. ring_mul k
                          (b (tr_mv_polynomial_monomial k i (ring_1 k))
                             (tr_mv_polynomial_monomial k j (ring_1 k)))
                          (c j)) = ring_0 k)
        ==> !y. y IN abc_polar_restrict_support k vs M
                ==> b y (ring_sum (poly_ring k vs) {m | m IN M /\ monomial vs m}
                           (\m. poly_mul k (poly_const k (c m))
                                  (tr_mv_polynomial_monomial k m (ring_1 k)))) =
                    ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sys")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`k:K ring`; `vs:V->bool`] o
    MATCH_MP ABC_POLAR_RESTRICT_SUPPORT_BASIS) THEN
  ABBREV_TAC
   `x = ring_sum (poly_ring k vs) {m | m IN M /\ monomial vs m}
          (\m. poly_mul k (poly_const k ((c:(V->num)->K) m))
                 (tr_mv_polynomial_monomial k m (ring_1 k)))` THEN
  SUBGOAL_THEN `x IN abc_polar_restrict_support (k:K ring) (vs:V->bool) M`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_LINCOMB_RESTRICT];
    ALL_TAC] THEN
  X_GEN_TAC `y:(V->num)->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:(V->num)->K) IN ring_carrier(poly_ring k vs) /\
                (y:(V->num)->K) IN ring_carrier(poly_ring k vs)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_IN_RESTRICT_SUPPORT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `M:(V->num)->bool`;
                 `\u. (b:((V->num)->K)->((V->num)->K)->K) u x`;
                 `y:(V->num)->K`] ABC_POLAR_RESTRICT_EXPAND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_BILINEAR_RIGHT];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:V->num` THEN STRIP_TAC THEN
  BETA_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `M:(V->num)->bool`;
                 `(b:((V->num)->K)->((V->num)->K)->K)
                    (tr_mv_polynomial_monomial k (i:V->num) (ring_1 k))`;
                 `x:(V->num)->K`] ABC_POLAR_RESTRICT_EXPAND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_BILINEAR_LEFT; ABC_POLAR_MONO_IN];
      DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k {m | m IN M /\ monomial vs m}
      (\m. ring_mul k ((x:(V->num)->K) m)
             ((b:((V->num)->K)->((V->num)->K)->K)
                (tr_mv_polynomial_monomial k (i:V->num) (ring_1 k))
                (tr_mv_polynomial_monomial k m (ring_1 k)))) = ring_0 k`
  SUBST1_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_MUL_RZERO; POLY_MONOMIAL_IN_CARRIER]] THEN
  USE_THEN "sys" (MP_TAC o SPEC `i:V->num`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  ASM_SMT_TAC[RING_MUL_SYM; ABC_POLAR_BILINEAR_IN; ABC_POLAR_MONO_IN;
    ABC_POLAR_LINCOMB_COEFF]);;

let ABC_POLAR_BIL_EXPAND_LEFT = prove
 (`!(k:K ring) (vs:V->bool) b (M:(V->num)->bool) x y.
        FINITE M /\ abc_polar_poly_bilinear k vs b /\
        y IN abc_polar_restrict_support k vs M /\
        x IN ring_carrier(poly_ring k vs)
        ==> b y x = ring_sum k {m | m IN M /\ monomial vs m}
                      (\i. ring_mul k (y i)
                             (b (tr_mv_polynomial_monomial k i (ring_1 k)) x))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_POLAR_RESTRICT_EXPAND THEN
  ASM_SIMP_TAC[ABC_POLAR_BILINEAR_RIGHT]);;

let ABC_POLAR_BIL_EXPAND_RIGHT = prove
 (`!(k:K ring) (vs:V->bool) b (M:(V->num)->bool) x y.
        FINITE M /\ abc_polar_poly_bilinear k vs b /\
        x IN abc_polar_restrict_support k vs M /\
        y IN ring_carrier(poly_ring k vs)
        ==> b y x = ring_sum k {m | m IN M /\ monomial vs m}
                      (\j. ring_mul k (x j)
                             (b y (tr_mv_polynomial_monomial k j (ring_1 k))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_POLAR_RESTRICT_EXPAND THEN
  ASM_SIMP_TAC[ABC_POLAR_BILINEAR_LEFT]);;

let ABC_POLAR_KEEP_IN = prove
 (`!(k:K ring) (vs:V->bool) p (P:(V->num)->bool).
        p IN ring_carrier(poly_ring k vs)
        ==> (\a. if P a then p a else ring_0 k) IN ring_carrier(poly_ring k vs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ABC_POLAR_POLY_CARRIER] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{m | ~((p:(V->num)->K) m = ring_0 k)}` THEN
    ASM_SMT_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let ABC_POLAR_FUNCTIONAL_IN = prove
 (`!(k:K ring) (vs:V->bool) l x.
        abc_polar_poly_functional k vs l /\ x IN ring_carrier(poly_ring k vs)
        ==> l x IN ring_carrier k`,
  SIMP_TAC[abc_polar_poly_functional]);;

let ABC_POLAR_PERFECT_ON_FLIP = prove
 (`!(k:K ring) (vs:V->bool) b S.
        abc_polar_perfect_on k vs b S
        ==> abc_polar_perfect_on k vs (\x y. b y x) S`,
  ASM_SMT_TAC[abc_polar_perfect_on]);;

let ABC_POLAR_PERFECT_ON_OF_RIGHT = prove
 (`!(k:K ring) (vs:V->bool) b (M:(V->num)->bool).
        field k /\ FINITE M /\ abc_polar_poly_bilinear k vs b /\
        (!x. x IN abc_polar_restrict_support k vs M /\
             (!y. y IN abc_polar_restrict_support k vs M ==> b y x = ring_0 k)
             ==> x = poly_0 k)
        ==> abc_polar_perfect_on k vs b (abc_polar_restrict_support k vs M)`,
  (* side: the witness for a functional, with the pairing expanded first by
     ex1 and then by ex2 (the two cases differ only in left and right) *)
  (let side lab ex1 ex2 fin =
    REMOVE_THEN "nondeg" (K ALL_TAC) THEN REMOVE_THEN "rowind" (K ALL_TAC) THEN
    X_GEN_TAC `l:((V->num)->K)->K` THEN DISCH_TAC THEN
    USE_THEN lab (MP_TAC o SPEC
     `\i. (l:((V->num)->K)->K) (tr_mv_polynomial_monomial k i (ring_1 k))`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[abc_polar_poly_functional];
      DISCH_THEN(X_CHOOSE_THEN `c:(V->num)->K`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "csol")))] THEN
    EXISTS_TAC
     `ring_sum (poly_ring k vs) {m | m IN M /\ monomial vs m}
        (\m. poly_mul k (poly_const k ((c:(V->num)->K) m))
               (tr_mv_polynomial_monomial k m (ring_1 k)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABC_POLAR_LINCOMB_RESTRICT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:(V->num)->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `M:(V->num)->bool`;
                   `l:((V->num)->K)->K`; `z:(V->num)->K`]
      ABC_POLAR_RESTRICT_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ex1 o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ABC_POLAR_LINCOMB_IN]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:V->num` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ex2 o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_LINCOMB_RESTRICT];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "csol" (MP_TAC o SPEC `i:V->num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:V->num` THEN DISCH_TAC THEN
    BETA_TAC THEN ASM_SIMP_TAC[ABC_POLAR_LINCOMB_COEFF] THEN fin in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nondeg")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`k:K ring`; `vs:V->bool`] o
    MATCH_MP ABC_POLAR_RESTRICT_SUPPORT_BASIS) THEN
  SUBGOAL_THEN
   `!m. m IN {m | m IN M /\ monomial vs m}
        ==> tr_mv_polynomial_monomial (k:K ring) m (ring_1 k) IN
            ring_carrier(poly_ring k (vs:V->bool))`
  ASSUME_TAC THENL [ASM_SMT_TAC[ABC_POLAR_MONO_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN {m | m IN M /\ monomial vs m} /\
          j IN {m | m IN M /\ monomial vs m}
          ==> (b:((V->num)->K)->((V->num)->K)->K)
                (tr_mv_polynomial_monomial k i (ring_1 k))
                (tr_mv_polynomial_monomial k j (ring_1 k)) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_BILINEAR_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `{m | m IN M /\ monomial (vs:V->bool) m}`;
                 `\i j. (b:((V->num)->K)->((V->num)->K)->K)
                          (tr_mv_polynomial_monomial k i (ring_1 k))
                          (tr_mv_polynomial_monomial k j (ring_1 k))`]
    ABC_POLAR_LINSYS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_OF_RIGHT_KILL; ABC_POLAR_LINCOMB_RESTRICT; ABC_POLAR_LINCOMB_COEFF;
     TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "solr")
      (CONJUNCTS_THEN2 (LABEL_TAC "rowind") (LABEL_TAC "soll")))] THEN
  REWRITE_TAC[abc_polar_perfect_on; ABC_POLAR_RESTRICT_SUPPORT_SUBSPACE] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "nondeg" MATCH_ACCEPT_TAC;
    REMOVE_THEN "nondeg" (K ALL_TAC) THEN
    X_GEN_TAC `y:(V->num)->K` THEN STRIP_TAC THEN
    REMOVE_THEN "rowind" (MP_TAC o SPEC `y:(V->num)->K`) THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; ABC_POLAR_IN_RESTRICT_SUPPORT];
        ALL_TAC] THEN
      X_GEN_TAC `j:V->num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `tr_mv_polynomial_monomial (k:K ring) (j:V->num) (ring_1 k)`) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC ABC_POLAR_BIL_EXPAND_LEFT THEN ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    ASM_SMT_TAC[FUN_EQ_THM; TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY];
    side "solr" ABC_POLAR_BIL_EXPAND_LEFT ABC_POLAR_BIL_EXPAND_RIGHT
     (MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);
    side "soll" ABC_POLAR_BIL_EXPAND_RIGHT ABC_POLAR_BIL_EXPAND_LEFT ALL_TAC]));;

let ABC_POLAR_PERFECT_ON_EXT_RIGHT = prove
 (`!(k:K ring) (vs:V->bool) b S x x'.
        abc_polar_poly_bilinear k vs b /\ abc_polar_perfect_on k vs b S /\
        x IN S /\ x' IN S /\ (!y. y IN S ==> b y x = b y x')
        ==> x = x'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP ABC_POLAR_PERFECT_ON_NONDEG) THEN
  SUBGOAL_THEN `poly_sub k x x':(V->num)->K = poly_0 k` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP ABC_POLAR_PERFECT_ON_NONDEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[ABC_POLAR_SUBSPACE_SUB; abc_polar_poly_bilinear; ABC_POLAR_FUNCTIONAL_SUB;
      RING_SUB_REFL; abc_polar_poly_functional; abc_polar_poly_subspace];
    ASM_SMT_TAC[RING_SUB_EQ_0; POLY_RING_CLAUSES; abc_polar_poly_subspace]]);;

let ABC_POLAR_PERFECT_ON_MEM_RESPONSE = prove
 (`!(k:K ring) (vs:V->bool) b S l.
        abc_polar_perfect_on k vs b S /\ abc_polar_poly_functional k vs l
        ==> abc_polar_perfect_on_response b S l IN S`,
  MESON_TAC[ABC_POLAR_PERFECT_ON_RESPONSE]);;

(* ------------------------------------------------------------------------- *)
(* Detecting a monomial (for functionals).                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_DETECT_MONOMIAL = prove
 (`!(k:K ring) (vs:V->bool) l x.
        abc_polar_poly_functional k vs l /\
        x IN ring_carrier(poly_ring k vs) /\ ~(l x = ring_0 k)
        ==> ?m. ~(x m = ring_0 k) /\
                ~(l (tr_mv_polynomial_monomial k m (ring_1 k)) = ring_0 k)`,
  ASM_SMT_TAC[ABC_POLAR_FUNCTIONAL_EXPAND; RING_SUM_EQ_0; RING_MUL_RZERO;
    ABC_POLAR_POLY_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Pairings respecting a grading.                                            *)
(* ------------------------------------------------------------------------- *)

let abc_polar_graded_pair = new_definition
 `abc_polar_graded_pair (k:K ring) (vs:V->bool)
                        (b:((V->num)->K)->((V->num)->K)->K) (w:V->real) <=>
        !m n. monomial vs m /\ monomial vs n /\
              ~(b (tr_mv_polynomial_monomial k m (ring_1 k))
                  (tr_mv_polynomial_monomial k n (ring_1 k)) = ring_0 k)
              ==> abc_witt_weight w m = abc_witt_weight w n`;;

let ABC_POLAR_GRADED_PAIR_FLIP = prove
 (`!(k:K ring) (vs:V->bool) b w.
        abc_polar_graded_pair k vs b w
        ==> abc_polar_graded_pair k vs (\x y. b y x) w`,
  REWRITE_TAC[abc_polar_graded_pair] THEN MESON_TAC[]);;

let ABC_POLAR_GRADED_PAIR_DETECT_OVERLAP = prove
 (`!(k:K ring) (vs:V->bool) b w x y.
        abc_polar_poly_bilinear k vs b /\ abc_polar_graded_pair k vs b w /\
        x IN ring_carrier(poly_ring k vs) /\
        y IN ring_carrier(poly_ring k vs) /\ ~(b x y = ring_0 k)
        ==> ?m n. ~(x m = ring_0 k) /\ ~(y n = ring_0 k) /\
                  abc_witt_weight w m = abc_witt_weight w n`,
  ASM_SMT_TAC[ABC_POLAR_DETECT_MONOMIAL; ABC_POLAR_BILINEAR_RIGHT; ABC_POLAR_SUPPORT_MONO_IN;
    ABC_POLAR_BILINEAR_LEFT; abc_polar_graded_pair; ABC_POLAR_POLY_SUPPORT_MONOMIAL]);;

let ABC_POLAR_GRADED_PAIR_DETECT_SUPPORT = prove
 (`!(k:K ring) (vs:V->bool) b w (M:(V->num)->bool) x m.
        field k /\ abc_polar_poly_bilinear k vs b /\
        abc_polar_graded_pair k vs b w /\
        abc_polar_perfect_on k vs b (abc_polar_restrict_support k vs M) /\
        x IN abc_polar_restrict_support k vs M /\ ~(x m = ring_0 k)
        ==> ?n. n IN M /\ monomial vs n /\
                abc_witt_weight w n = abc_witt_weight w m /\
                ~(b (tr_mv_polynomial_monomial k n (ring_1 k)) x = ring_0 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gr") (CONJUNCTS_THEN2 (LABEL_TAC "pf")
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(x:(V->num)->K) IN ring_carrier(poly_ring k vs)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_IN_RESTRICT_SUPPORT]; ALL_TAC] THEN
  ABBREV_TAC `x' = \a. if abc_witt_weight (w:V->real) a = abc_witt_weight w m
                       then (x:(V->num)->K) a else ring_0 k` THEN
  SUBGOAL_THEN `(x':(V->num)->K) IN ring_carrier(poly_ring k vs)` ASSUME_TAC THENL
   [EXPAND_TAC "x'" THEN MATCH_MP_TAC ABC_POLAR_KEEP_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?y. y IN abc_polar_restrict_support k vs M /\
                    ~((b:((V->num)->K)->((V->num)->K)->K) y x' = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_PERFECT_ON_NONDEG; TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY;
      ABC_POLAR_IN_RESTRICT_SUPPORT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:(V->num)->K) IN ring_carrier(poly_ring k vs)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_IN_RESTRICT_SUPPORT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`;
                 `\u. (b:((V->num)->K)->((V->num)->K)->K) u x'`;
                 `y:(V->num)->K`] ABC_POLAR_DETECT_MONOMIAL) THEN
  ASM_SIMP_TAC[ABC_POLAR_BILINEAR_RIGHT] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:V->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n:V->num` THEN
  SUBGOAL_THEN `(n:V->num) IN M /\ monomial vs n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_IN_RESTRICT_SUPPORT; ABC_POLAR_POLY_SUPPORT_MONOMIAL];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `abc_polar_poly_functional k vs
      ((b:((V->num)->K)->((V->num)->K)->K)
         (tr_mv_polynomial_monomial k (n:V->num) (ring_1 k)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_POLAR_BILINEAR_LEFT; ABC_POLAR_MONO_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p a. p IN ring_carrier(poly_ring k vs) /\ ~(p a = ring_0 k) /\
          ~((b:((V->num)->K)->((V->num)->K)->K)
              (tr_mv_polynomial_monomial k (n:V->num) (ring_1 k))
              (tr_mv_polynomial_monomial k a (ring_1 k)) = ring_0 k)
          ==> abc_witt_weight (w:V->real) n = abc_witt_weight w a`
  (LABEL_TAC "wt") THENL
   [ASM_SMT_TAC[abc_polar_graded_pair; ABC_POLAR_POLY_SUPPORT_MONOMIAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_DETECT_MONOMIAL];
    DISCH_TAC THEN
    SUBGOAL_THEN `~((b:((V->num)->K)->((V->num)->K)->K)
                     (tr_mv_polynomial_monomial k (n:V->num) (ring_1 k))
                     (poly_sub k x' x) = ring_0 k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABC_POLAR_FUNCTIONAL_SUB; ABC_POLAR_FUNCTIONAL_IN; RING_SUB_RZERO];
      ALL_TAC] THEN
    ASM_SMT_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_DETECT_MONOMIAL;
      TR_MV_POLYNOMIAL_COEFF_SUB_APPLY; RING_SUB_REFL; POLY_MONOMIAL_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Generic facts: ring structure of poly_ring and linear maps.               *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_POLY_RING_0 = prove
 (`!(r:A ring) (s:V->bool). ring_0(poly_ring r s) = poly_0 r`,
  REWRITE_TAC[POLY_RING]);;

let ABC_POLAR_POLY_RING_1 = prove
 (`!(r:A ring) (s:V->bool). ring_1(poly_ring r s) = poly_1 r`,
  REWRITE_TAC[POLY_RING]);;

let ABC_POLAR_POLY_RING_ADD = prove
 (`!(r:A ring) (s:V->bool). ring_add(poly_ring r s) = poly_add r`,
  REWRITE_TAC[POLY_RING]);;

let ABC_POLAR_POLY_RING_MUL = prove
 (`!(r:A ring) (s:V->bool). ring_mul(poly_ring r s) = poly_mul r`,
  REWRITE_TAC[POLY_RING]);;

let ABC_POLAR_POLY_LINEAR_0 = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) L.
        abc_polar_poly_linear k vs ws L ==> L (poly_0 k) = poly_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_poly_linear] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`poly_0 k:(V->num)->K`; `poly_0 k:(V->num)->K`])
    ASSUME_TAC)) THEN
  REWRITE_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_POLY_ADD_0] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (ws:W->bool)`;
                 `(L:((V->num)->K)->((W->num)->K)) (poly_0 k)`;
                 `(L:((V->num)->K)->((W->num)->K)) (poly_0 k)`]
    RING_LZERO_UNIQUE) THEN
  ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_POLY_RING_ADD;
               ABC_POLAR_POLY_RING_0]);;

let ABC_POLAR_POLY_LINEAR_SUM = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) L (f:I->(V->num)->K) s.
        abc_polar_poly_linear k vs ws L /\ FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier(poly_ring k vs))
        ==> L (ring_sum (poly_ring k vs) s f) =
            ring_sum (poly_ring k ws) s (\i. L (f i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES; ABC_POLAR_POLY_RING_0] THEN
    ASM_MESON_TAC[ABC_POLAR_POLY_LINEAR_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `s:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  REMOVE_THEN "ih" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ABC_POLAR_POLY_RING_ADD] THEN
  ASM_SMT_TAC[abc_polar_poly_linear; RING_SUM]);;


let ABC_POLAR_DIGIT_POLY_MUL_0 = prove
 (`!(k:K ring) (vs:V->bool) x.
        x IN ring_carrier(poly_ring k vs)
        ==> poly_mul k x (poly_0 k) = poly_0 k /\
            poly_mul k (poly_0 k) x = poly_0 k`,
  ASM_SMT_TAC[ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_RING_0; RING_MUL_RZERO;
    RING_MUL_LZERO]);;

let ABC_POLAR_DIGIT_POLY_LDISTRIB = prove
 (`!(k:K ring) (vs:V->bool) x y z.
        x IN ring_carrier(poly_ring k vs) /\
        y IN ring_carrier(poly_ring k vs) /\
        z IN ring_carrier(poly_ring k vs)
        ==> poly_mul k x (poly_add k y z) =
            poly_add k (poly_mul k x y) (poly_mul k x z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`k:K ring`; `vs:V->bool`] ABC_POLAR_POLY_RING_MUL);
    GSYM(ISPECL [`k:K ring`; `vs:V->bool`] ABC_POLAR_POLY_RING_ADD); RING_ADD_LDISTRIB]);;

let ABC_POLAR_DIGIT_POLY_MUL_LCOMM = prove
 (`!(k:K ring) (vs:V->bool) x y z.
        x IN ring_carrier(poly_ring k vs) /\
        y IN ring_carrier(poly_ring k vs) /\
        z IN ring_carrier(poly_ring k vs)
        ==> poly_mul k x (poly_mul k y z) = poly_mul k y (poly_mul k x z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(ISPECL [`k:K ring`; `vs:V->bool`] ABC_POLAR_POLY_RING_MUL)] THEN
  ASM_MESON_TAC[RING_MUL_AC]);;

let ABC_POLAR_DIGIT_POLY_MUL_ASSOC = prove
 (`!(k:K ring) (vs:V->bool) x y z.
        x IN ring_carrier(poly_ring k vs) /\
        y IN ring_carrier(poly_ring k vs) /\
        z IN ring_carrier(poly_ring k vs)
        ==> poly_mul k (poly_mul k x y) z = poly_mul k x (poly_mul k y z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(ISPECL [`k:K ring`; `vs:V->bool`] ABC_POLAR_POLY_RING_MUL)] THEN
  ASM_MESON_TAC[RING_MUL_AC]);;

let ABC_POLAR_DILATE_LINEAR_COMPOSE = prove
 (`!(k:K ring) (vs:U->bool) (ws:V->bool) (zs:W->bool) f g.
        abc_polar_poly_linear k vs ws f /\ abc_polar_poly_linear k ws zs g
        ==> abc_polar_poly_linear k vs zs (\x. g (f x))`,
  REWRITE_TAC[abc_polar_poly_linear] THEN MESON_TAC[]);;

let ABC_POLAR_EXTEND_LINEAR_EXPAND = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) Lf f.
        abc_polar_poly_linear k vs ws Lf /\ f IN ring_carrier(poly_ring k vs)
        ==> Lf f =
            ring_sum (poly_ring k ws) {m | ~(f m = ring_0 k)}
              (\m. poly_mul k (poly_const k (f m))
                     (Lf (tr_mv_polynomial_monomial k m (ring_1 k))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `f:(V->num)->K`]
    ABC_POLAR_POLY_SUPPORT) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `f:(V->num)->K`;
                 `{m | ~((f:(V->num)->K) m = ring_0 k)}`]
    ABC_POLAR_POLY_EXPAND) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `ws:W->bool`;
                 `Lf:((V->num)->K)->((W->num)->K)`;
                 `\m. poly_mul (k:K ring) (poly_const k ((f:(V->num)->K) m))
                        (tr_mv_polynomial_monomial k m (ring_1 k))`;
                 `{m | ~((f:(V->num)->K) m = ring_0 k)}`]
    ABC_POLAR_POLY_LINEAR_SUM) THEN
  ASM_SMT_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_MONO_IN; RING_SUM_EQ;
    abc_polar_poly_linear; POLY_MONOMIAL_IN_CARRIER]);;

let ABC_POLAR_EXTEND_BASIS_LINEAR = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) (B:(V->num)->(W->num)->K).
        (!m. monomial vs m ==> B m IN ring_carrier(poly_ring k ws))
        ==> abc_polar_poly_linear k vs ws
              (\f. ring_sum (poly_ring k ws) {m | ~(f m = ring_0 k)}
                     (\m. poly_mul k (poly_const k (f m)) (B m)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f TS. (!m. ~(f m = ring_0 k) ==> m IN TS) /\
           (!m. m IN TS ==> monomial vs m)
           ==> ring_sum (poly_ring k ws) {m | ~((f:(V->num)->K) m = ring_0 k)}
                 (\m. poly_mul k (poly_const k (f m))
                        ((B:(V->num)->(W->num)->K) m)) =
               ring_sum (poly_ring k ws) TS
                 (\m. poly_mul k (poly_const k (f m)) (B m))`
  (LABEL_TAC "sup") THENL
   [ASM_SMT_TAC[RING_SUM_SUPERSET; POLY_CONST_0; RING_MUL_LZERO;
      ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[abc_polar_poly_linear; RING_SUM] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ABBREV_TAC `TS = {m | ~((x:(V->num)->K) m = ring_0 k)} UNION
                     {m | ~((y:(V->num)->K) m = ring_0 k)}` THEN
    SUBGOAL_THEN
     `FINITE(TS:(V->num)->bool) /\ (!m. m IN TS ==> monomial vs m) /\
      (!m. ~((x:(V->num)->K) m = ring_0 k) ==> m IN TS) /\
      (!m. ~((y:(V->num)->K) m = ring_0 k) ==> m IN TS) /\
      (!m. ~(poly_add k x y m = ring_0 k) ==> m IN TS)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "TS" THEN
      REWRITE_TAC[FINITE_UNION; IN_UNION; IN_ELIM_THM; poly_add] THEN
      ASM_MESON_TAC[ABC_POLAR_POLY_CARRIER; RING_ADD_LZERO; RING_0];
      ALL_TAC] THEN
    REMOVE_THEN "sup" (fun th ->
      MAP_EVERY (fun t -> MP_TAC(SPECL [t; `TS:(V->num)->bool`] th))
       [`x:(V->num)->K`; `y:(V->num)->K`; `poly_add k x (y:(V->num)->K)`]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_ADD_APPLY; POLY_CONST_ADD; GSYM(ISPECL [`k:K ring`;
      `ws:W->bool`] ABC_POLAR_POLY_RING_ADD); GSYM(ISPECL [`k:K ring`;
      `ws:W->bool`] ABC_POLAR_POLY_RING_MUL)] THEN
    ASM_SMT_TAC[RING_SUM_ADD; RING_MUL; POLY_CONST; POLY_MONOMIAL_IN_CARRIER; RING_SUM_EQ;
      RING_ADD_RDISTRIB];
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o
      MATCH_MP ABC_POLAR_POLY_SUPPORT) THEN
    SUBGOAL_THEN
     `!m. ~((x:(V->num)->K) m = ring_0 k)
          ==> (B:(V->num)->(W->num)->K) m IN ring_carrier(poly_ring k ws)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "sup" (MP_TAC o SPECL
     [`poly_mul k (poly_const k c) (x:(V->num)->K)`;
      `{m | ~((x:(V->num)->K) m = ring_0 k)}`]) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_MUL_RZERO]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM(ISPECL [`k:K ring`; `ws:W->bool`]
      ABC_POLAR_POLY_RING_MUL)] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL; POLY_CONST; RING_MUL;
                 POLY_MONOMIAL_IN_CARRIER; IN_ELIM_THM] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:V->num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_CONST_MUL; POLY_MONOMIAL_IN_CARRIER] THEN
    ASM_SMT_TAC[ABC_POLAR_POLY_RING_MUL; RING_MUL_ASSOC; POLY_CONST;
      POLY_MONOMIAL_IN_CARRIER]]);;
