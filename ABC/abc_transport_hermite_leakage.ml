(* ========================================================================= *)
(* Leakage of the Hermite move on a line of packets. A line consists of      *)
(* sections F z (z an integer node) with a common left inverse pi, enlarged  *)
(* packets plus z containing the ranges of the F z, of dimension at most (1  *)
(* + eta) card B, and polynomial lifts w b v of degree at most D whose       *)
(* constant terms are the entries of F 0 and whose Taylor coefficients of    *)
(* order below nu at every node z lie in plus z. Then the discrepancy of the *)
(* Hermite matrix at shift t, between the nodes 0, ..., m-1 and t, ...,      *)
(* t+m-1 repeated nu times, has rank at most (2 eta m nu + D) card B: the    *)
(* cost of two packet enlargements plus the degree loss of interpolation     *)
(* (ABC_TRANSPORT_HERMITE_LINE_RANK_BOUND).                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Linear algebra as in ABC/abc_decoder_packet_strong.ml: a subspace of    *)
(*   the vectors on V is a set W with submodule k (free_module k V) W        *)
(*   (vectors of rvector k V, extensional on V); its dimension is            *)
(*   module_dimension k (submodule_generated k (free_module k V) W); the     *)
(*   range of F z is the set of rmatrix_apply k V B (F z) x for x in         *)
(*   rvector k B. Polynomials as in ABC/abc_transport_hermite_matrix.ml;     *)
(*   the vector of the Taylor coefficients of order h at z is the            *)
(*   RESTRICTION to V of \v. coeff h (poly_taylor_shift k (ring_of_int k z)  *)
(*   (w b v)); the node z in k is ring_of_int k z.                           *)
(* - A line is the predicate abc_transport_hermite_line k V B nu dd et FF    *)
(*   prj plus w on the data FF, prj, plus, w; its conjuncts are the          *)
(*   conditions (the left inverse, the ranges in plus z, the dimension       *)
(*   bound, the degree bound, the constant terms, the Taylor coefficients)   *)
(*   and the typing of the data (FF z and prj matrices over k, plus z        *)
(*   submodules, w b v polynomials over k). The hypotheses field k,          *)
(*   FINITE V, FINITE B are those of the theorem. eta, D, F and pi are       *)
(*   written et, dd, FF and prj.                                             *)
(* - The bound is stated as tr_matrix_approx_low_rank (a factorization       *)
(*   through that many columns), which over a field is a bound of the        *)
(*   rank, and is the form used by abc_transport_leaks                       *)
(*   (ABC/abc_transport_defs.ml).                                            *)
(* - The lemmas of the proof have the prefix ABC_TRANSPORT_HERMITE_LK_.      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 47 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_transport_core.ml";;
needs "ABC/abc_transport_hermite_matrix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A line of packets with sections and polynomial lifting at 0.              *)
(* ------------------------------------------------------------------------- *)

let abc_transport_hermite_line = new_definition
 `abc_transport_hermite_line (k:A ring) (V:C->bool) (B:D->bool) (nu:num)
     (dd:num) (et:real) (FF:int->C->D->A) (prj:D->C->A)
     (plus:int->(C->A)->bool) (w:D->C->(1->num)->A) <=>
        (!z. FF z IN rmatrix k V B) /\
        prj IN rmatrix k B V /\
        (!z. rmatrix_mul k B V B prj (FF z) = rmatrix_1 k B) /\
        (!z. submodule k (free_module k V) (plus z)) /\
        (!z x. x IN rvector k B ==> rmatrix_apply k V B (FF z) x IN plus z) /\
        (!z. &(module_dimension k
                 (submodule_generated k (free_module k V) (plus z))) <=
             (&1 + et) * &(CARD B)) /\
        (!b v. b IN B /\ v IN V ==> w b v IN ring_carrier(poly_ring k (:1))) /\
        (!b v. b IN B /\ v IN V ==> poly_deg k (w b v) <= dd) /\
        (!b v. b IN B /\ v IN V ==> coeff 0 (w b v) = FF (&0) v b) /\
        (!b z h. b IN B /\ h < nu
                 ==> RESTRICTION V
                       (\v. coeff h (poly_taylor_shift k (ring_of_int k z)
                                       (w b v))) IN plus z)`;;

(* ------------------------------------------------------------------------- *)
(* Leakage numerator for the Hermite matrix.                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_HERMITE_LK_SUBMOD_GEN = prove
 (`!(k:A ring) (G:B group) e s.
        module k (G,e) /\ submodule k (G,e) s
        ==> submodule_generated k (G,e) s = (subgroup_generated G s,e)`,
  ASM_SMT_TAC[SUBMODULE_GENERATED_PAIR; MODULE_SPAN_EQ_SELF]);;

let ABC_TRANSPORT_HERMITE_LK_SUB_FG = prove
 (`!(k:A ring) (G:B group) e s.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        submodule k (G,e) s
        ==> finitely_generated_module k (subgroup_generated G s,e)`,
  ASM_SMT_TAC[FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD;
    ABC_TRANSPORT_HERMITE_LK_SUBMOD_GEN]);;

let ABC_TRANSPORT_HERMITE_LK_INDEP_CARD_LE = prove
 (`!(k:A ring) (G:B group) e s b.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        submodule k (G,e) s /\ b SUBSET s /\ module_independent k (G,e) b
        ==> FINITE b /\
            CARD b <= module_dimension k (submodule_generated k (G,e) s)`,
  ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_LK_SUBMOD_GEN;
    MODULE_INDEPENDENT_CARD_LE_DIMENSION; MODULE_SUBMODULE;
    ABC_TRANSPORT_HERMITE_LK_SUB_FG; MODULE_INDEPENDENT_SUBGROUP_GENERATED]);;

let ABC_TRANSPORT_HERMITE_LK_BASIS_OF_SUB = prove
 (`!(k:A ring) (G:B group) e s a.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        submodule k (G,e) s /\ a SUBSET s /\ module_independent k (G,e) a
        ==> ?b. a SUBSET b /\ b SUBSET s /\ FINITE b /\
                module_independent k (G,e) b /\
                module_span k (G,e) b = s /\
                CARD b = module_dimension k (submodule_generated k (G,e) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:B group) s`;
                 `e:A->B->B`; `a:B->bool`]
    MODULE_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE;
               MODULE_INDEPENDENT_SUBGROUP_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:B->bool` THEN ASM_SMT_TAC[module_basis; module_independent;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBMODULE_IMP_SUBGROUP;
    MODULE_INDEPENDENT_SUBGROUP_GENERATED; ABC_TRANSPORT_HERMITE_LK_INDEP_CARD_LE;
    MODULE_SPAN_SUBGROUP_GENERATED; ABC_TRANSPORT_HERMITE_LK_SUBMOD_GEN;
    MODULE_DIMENSION_EQ_CARD; MODULE_SUBMODULE; FIELD_IMP_NONTRIVIAL_RING]);;

let ABC_TRANSPORT_HERMITE_LK_LOW_RANK_OF_SUBSPACE = prove
 (`!(k:A ring) (s:K->bool) (t:L->bool) C R (a:K->L->A).
        field k /\ FINITE s /\ FINITE t /\
        submodule k (free_module k s) C /\
        &(module_dimension k (submodule_generated k (free_module k s) C))
          <= R /\
        (!j. j IN t ==> RESTRICTION s (\i. a i j) IN C)
        ==> tr_matrix_approx_low_rank k s t R a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
    REWRITE_RULE[subgroup_of] o CONJUNCT1 o GEN_REWRITE_RULE I [submodule]) THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(free_module (k:A ring) (s:K->bool))`;
                 `SND(free_module (k:A ring) (s:K->bool))`; `C:(K->A)->bool`;
                 `{}:(K->A)->bool`] ABC_TRANSPORT_HERMITE_LK_BASIS_OF_SUB) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               EMPTY_SUBSET; MODULE_INDEPENDENT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(K->A)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   ((=) `CARD(b:(K->A)->bool)` o lhand o concl)) THEN
  MP_TAC(ISPECL [`b:(K->A)->bool`; `CARD(b:(K->A)->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  ABBREV_TAC `n = CARD(b:(K->A)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->K->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!m. m < n ==> (f:num->K->A) m IN C` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `b = IMAGE (f:num->K->A) {m | m < n}` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?c. j IN t
            ==> (!m. m < n ==> c m IN ring_carrier k) /\
                RESTRICTION s (\i. (a:K->L->A) i j) =
                group_sum (FST(free_module k s)) {m | m < n}
                  (\m. SND(free_module k s) (c m) ((f:num->K->A) m))`
  MP_TAC THENL
   [ASM_SMT_TAC[MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:L->num->A`) THEN
  SUBGOAL_THEN
   `!m i. m < n /\ i IN s ==> (f:num->K->A) m i IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:num->K->A) m IN group_carrier(FST(free_module (k:A ring)
       (s:K->bool)))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FREE_MODULE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tr_matrix_approx_low_rank] THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `RESTRICTION s (\i:K. RESTRICTION {m | m < n} (\m. (f:num->K->A) m i))`;
    `RESTRICTION {m | m < n} (\m. RESTRICTION t (\j:L. (c:L->num->A) j m))`]
  THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_RESTRICTION; IN_ELIM_THM];
    ASM_SIMP_TAC[RMATRIX_RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:L`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o C AP_THM `i:K`)) THEN
  ASM_SIMP_TAC[RESTRICTION] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FREE_MODULE_GROUP_SUM_APPLY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[CONJUNCT2 FREE_MODULE] THEN
    MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CONJUNCT2 FREE_MODULE; RESTRICTION] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

let ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE = prove
 (`!m nu. FINITE(abc_transport_hermite_slot m nu) /\
          CARD(abc_transport_hermite_slot m nu) = m * nu`,
  SIMP_TAC[abc_transport_hermite_slot; FINITE_CROSS; FINITE_NUMSEG_LT;
           CARD_CROSS; CARD_NUMSEG_LT]);;

let ABC_TRANSPORT_HERMITE_LK_MPOLY_MODULE = prove
 (`!(k:A ring) (V:C->bool).
        module k (product_module V
          (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)))`,
  ASM_SMT_TAC[MODULE_PRODUCT_MODULE; MODULE_ALGEBRA_MODULE;
    RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_TRANSPORT_HERMITE_LK_MPOLY_CARRIER = prove
 (`!(k:A ring) (V:C->bool).
        group_carrier(FST(product_module V
          (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)))) =
        cartesian_product V (\v. ring_carrier(poly_ring k (:1)))`,
  REWRITE_TAC[product_module; algebra_module; PRODUCT_GROUP;
              RING_ADDITIVE_GROUP]);;

let ABC_TRANSPORT_HERMITE_LK_STACK_HOM = prove
 (`!(k:A ring) m nu (V:C->bool) x.
        FINITE V
        ==> module_homomorphism k
              (product_module V
                 (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)),
               free_module k (abc_transport_hermite_slot m nu CROSS V))
              (\fv. RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
                      (\u. abc_transport_hermite_sample k (ring_of_int k x)
                             (fv (SND u)) (FST u)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(abc_transport_hermite_slot m nu CROSS (V:C->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[abc_transport_hermite_slot; FINITE_CROSS; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
    ABC_TRANSPORT_HERMITE_LK_MPOLY_CARRIER; product_module; algebra_module;
    PRODUCT_GROUP; RING_ADDITIVE_GROUP; CONJUNCT2 FREE_MODULE] THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_FREE_MODULE;
    ABC_TRANSPORT_HERMITE_SAMPLE_IN; RESTRICTION_EXTENSION; IN_CROSS;
    RESTRICTION; ABC_TRANSPORT_HERMITE_SAMPLE_ADD; RING_OF_INT;
    ABC_TRANSPORT_HERMITE_SAMPLE_CMUL]);;

let ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS = prove
 (`!(k:A ring) (M:B group#(A->B->B)) s.
        submodule k M s
        ==> s SUBSET group_carrier(FST M) /\ group_id(FST M) IN s /\
            (!x. x IN s ==> group_inv (FST M) x IN s) /\
            (!x y. x IN s /\ y IN s ==> group_mul (FST M) x y IN s) /\
            (!a x. a IN ring_carrier k /\ x IN s ==> SND M a x IN s)`,
  REWRITE_TAC[submodule; subgroup_of] THEN MESON_TAC[]);;

let ABC_TRANSPORT_HERMITE_LK_SAMPLE_SUB = prove
 (`!(r:A ring) x p q j.
        x IN ring_carrier r /\ p IN ring_carrier(poly_ring r (:1)) /\
        q IN ring_carrier(poly_ring r (:1))
        ==> abc_transport_hermite_sample r x
              (ring_sub (poly_ring r (:1)) p q) j =
            ring_sub r (abc_transport_hermite_sample r x p j)
                       (abc_transport_hermite_sample r x q j)`,
  ASM_SMT_TAC[abc_transport_hermite_sample; RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT;
    RING_ADD; RING_OF_NUM; RING_HOMOMORPHISM_SUB; POLY_RING_CLAUSES;
      COEFF_POLY_SUB]);;

let ABC_TRANSPORT_HERMITE_LK_STACK_INJ = prove
 (`!(k:A ring) m nu (V:C->bool) x fv gv.
        field k /\
        (!i j. i < m /\ j < m /\ ring_of_num k i = ring_of_num k j
               ==> i = j) /\
        fv IN group_carrier(FST(product_module V
                 (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)))) /\
        (!v. v IN V
             ==> fv v IN abc_transport_hermite_degree_lt k (m * nu)) /\
        gv IN group_carrier(FST(product_module V
                 (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)))) /\
        (!v. v IN V
             ==> gv v IN abc_transport_hermite_degree_lt k (m * nu)) /\
        RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
          (\u. abc_transport_hermite_sample k (ring_of_int k x)
                 (fv (SND u)) (FST u)) =
        RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
          (\u. abc_transport_hermite_sample k (ring_of_int k x)
                 (gv (SND u)) (FST u))
        ==> fv = gv`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ABC_TRANSPORT_HERMITE_LK_MPOLY_CARRIER; IN_CARTESIAN_PRODUCT;
              REWRITE_RULE[IN] IN_EXTENSIONAL; RESTRICTION_EXTENSION] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `v:C` THEN
  ASM_CASES_TAC `(v:C) IN V` THENL
   [ALL_TAC; ASM_SMT_TAC[IN]] THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring k (:1)) ((fv:C->(1->num)->A) v) (gv v) =
    poly_0 k`
  MP_TAC THENL
   [MATCH_MP_TAC ABC_TRANSPORT_HERMITE_KER_SAMPLE_LT THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `nu:num`; `ring_of_int k x:A`] THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_sub] THEN
      ASM_MESON_TAC[ABC_TRANSPORT_HERMITE_LK_DEGLT_PROPS; RING_0];
      X_GEN_TAC `j:num#num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_SAMPLE_SUB; RING_OF_INT] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(j:num#num,v:C)`)
            THEN
      ASM_SMT_TAC[IN_CROSS; RING_SUB_REFL; ABC_TRANSPORT_HERMITE_SAMPLE_IN]];
    ASM_SMT_TAC[POLY_RING_CLAUSES; RING_SUB_EQ_0]]);;

let ABC_TRANSPORT_HERMITE_LK_IMAGE_DIM = prove
 (`!(k:A ring) (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g u P0.
        field k /\ module k M /\ module k N /\
        finitely_generated_module k N /\
        module_homomorphism k (M,N) f /\ module_homomorphism k (M,N) g /\
        submodule k M u /\ submodule k N P0 /\
        (!x y. x IN u /\ y IN u /\ f x = f y ==> x = y) /\
        (!x y. x IN u /\ y IN u /\ g x = g y ==> x = y) /\
        (!x. x IN u ==> f x IN P0)
        ==> submodule k N (IMAGE g u) /\
            module_dim k N (IMAGE g u) <= module_dim k N P0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:B->C) u SUBSET P0` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[MODULE_DIM_INJECTIVE_IMAGE; MODULE_DIM_SUBSET;
    FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD]);;

let ABC_TRANSPORT_HERMITE_LK_T_DIM = prove
 (`!(k:A ring) m nu (V:C->bool) P0 x y dom.
        field k /\ FINITE V /\
        (!i j. i < m /\ j < m /\ ring_of_num k i = ring_of_num k j
               ==> i = j) /\
        submodule k (free_module k (abc_transport_hermite_slot m nu CROSS V))
          P0 /\
        submodule k (product_module V
          (\v. algebra_module (k,poly_ring k (:1)) (poly_const k))) dom /\
        (!fv. fv IN dom
              ==> !v. v IN V
                      ==> fv v IN abc_transport_hermite_degree_lt k (m * nu))
                        /\
        (!fv. fv IN dom
              ==> RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
                    (\u. abc_transport_hermite_sample k (ring_of_int k x)
                           (fv (SND u)) (FST u)) IN P0)
        ==> submodule k
              (free_module k (abc_transport_hermite_slot m nu CROSS V))
              (IMAGE (\fv. RESTRICTION (abc_transport_hermite_slot m nu CROSS
                V)
                       (\u. abc_transport_hermite_sample k (ring_of_int k y)
                              (fv (SND u)) (FST u))) dom) /\
            module_dimension k
              (submodule_generated k
                 (free_module k (abc_transport_hermite_slot m nu CROSS V))
                 (IMAGE (\fv. RESTRICTION
                               (abc_transport_hermite_slot m nu CROSS V)
                          (\u. abc_transport_hermite_sample k
                                 (ring_of_int k y) (fv (SND u)) (FST u)))
                    dom)) <=
            module_dimension k
              (submodule_generated k
                 (free_module k (abc_transport_hermite_slot m nu CROSS V))
                 P0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM module_dim] THEN
  MATCH_MP_TAC ABC_TRANSPORT_HERMITE_LK_IMAGE_DIM THEN
  MAP_EVERY EXISTS_TAC
   [`product_module (V:C->bool)
       (\v. algebra_module (k,poly_ring k (:1)) (poly_const (k:A ring)))`;
    `\fv. RESTRICTION (abc_transport_hermite_slot m nu CROSS (V:C->bool))
           (\u. abc_transport_hermite_sample (k:A ring) (ring_of_int k x)
                  ((fv:C->(1->num)->A) (SND u)) (FST u))`] THEN
  ASM_REWRITE_TAC[ABC_TRANSPORT_HERMITE_LK_MPOLY_MODULE;
                  MODULE_FREE_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_CROSS;
                 ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE];
    ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_STACK_HOM];
    ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_STACK_HOM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_TRANSPORT_HERMITE_LK_STACK_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:num`; `nu:num`; `V:C->bool`; `x:int`] THEN
    ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_TRANSPORT_HERMITE_LK_STACK_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:num`; `nu:num`; `V:C->bool`; `y:int`] THEN
    ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS]]);;

let ABC_TRANSPORT_HERMITE_LK_COEFF_SHIFT_X = prove
 (`!(k:A ring) c p h.
        c IN ring_carrier k /\ p IN ring_carrier(poly_ring k (:1))
        ==> coeff h (poly_taylor_shift k c
                       (ring_mul (poly_ring k (:1)) (poly_var k one) p)) =
            ring_add k
              (if h = 0 then ring_0 k
               else coeff (h - 1) (poly_taylor_shift k c p))
              (ring_mul k c (coeff h (poly_taylor_shift k c p)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL; POLY_VAR_UNIV;
    POLY_TAYLOR_SHIFT_VAR; POLY_RING_CLAUSES; RING_ADD_RDISTRIB; POLY_CONST;
    RING_POLYNOMIAL_IMP_POWERSERIES; ABC_TRANSPORT_HERMITE_POLY_OF_IN; COEFF_POLY_ADD;
    COEFF_POLY_VAR_MUL; COEFF_POLY_LMUL]);;

let ABC_TRANSPORT_HERMITE_LK_FAMILY_SAMPLE = prove
 (`!(k:A ring) (V:C->bool) (pz:(C->A)->bool) nu c (g:C->(1->num)->A).
        submodule k (free_module k V) pz /\ c IN ring_carrier k /\
        (!v. v IN V ==> g v IN ring_carrier(poly_ring k (:1))) /\
        (!h. h < nu
             ==> RESTRICTION V (\v. coeff h (poly_taylor_shift k c (g v)))
                 IN pz)
        ==> !j h. h < nu
                  ==> RESTRICTION V
                        (\v. coeff h (poly_taylor_shift k c
                           (ring_mul (poly_ring k (:1))
                              (ring_pow (poly_ring k (:1))
                                 (poly_var k one) j)
                              (g v)))) IN pz`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `free_module (k:A ring) (V:C->bool)`;
                 `pz:(C->A)->bool`] ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THEN X_GEN_TAC `h:num` THEN DISCH_TAC THENL
   [USE_THEN "s" (MP_TAC o C MP (ASSUME `h:num < nu`) o SPEC `h:num`) THEN
    MATCH_MP_TAC(MESON[] `(a:C->A) = b ==> a IN s ==> b IN s`) THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; ring_pow; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION V
      (\v. coeff h (poly_taylor_shift (k:A ring) c
         (ring_mul (poly_ring k (:1))
            (ring_pow (poly_ring k (:1)) (poly_var k one) (SUC j))
            ((g:C->(1->num)->A) v)))) =
    group_mul (FST(free_module k V))
      (if h = 0 then group_id(FST(free_module k V))
       else RESTRICTION V
         (\v. coeff (h - 1) (poly_taylor_shift k c
            (ring_mul (poly_ring k (:1))
               (ring_pow (poly_ring k (:1)) (poly_var k one) j) (g v)))))
      (SND(free_module k V) c
         (RESTRICTION V
           (\v. coeff h (poly_taylor_shift k c
              (ring_mul (poly_ring k (:1))
                 (ring_pow (poly_ring k (:1)) (poly_var k one) j) (g v))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FREE_MODULE; RESTRICTION_EXTENSION] THEN
    ASM_SMT_TAC[RESTRICTION; ring_pow; RING_MUL_ASSOC; RING_POW; POLY_VAR_UNIV;
      RING_MUL; ABC_TRANSPORT_HERMITE_LK_COEFF_SHIFT_X];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[]);;

let ABC_TRANSPORT_HERMITE_LK_FAM_STACK = prove
 (`!(k:A ring) (V:C->bool) (B:D->bool) nu dd et FF prj plus w m t j b.
        FINITE V /\
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\ b IN B
        ==> RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
              (\u. abc_transport_hermite_sample k (ring_of_int k t)
                     (RESTRICTION V
                        (\v. ring_mul (poly_ring k (:1))
                               (ring_pow (poly_ring k (:1)) (poly_var k one) j)
                               (w b v)) (SND u))
                     (FST u)) IN
            {f | f IN group_carrier(FST(free_module k
                       (abc_transport_hermite_slot m nu CROSS V))) /\
                 !i. i IN abc_transport_hermite_slot m nu
                     ==> RESTRICTION V (\v. f(i,v)) IN plus (t + &(FST i))}`,
  REWRITE_TAC[abc_transport_hermite_line] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RESTRICTION_IN_FREE_MODULE; FINITE_CROSS;
     ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE; ABC_TRANSPORT_HERMITE_SAMPLE_IN];
    ALL_TAC] THEN
  X_GEN_TAC `i:num#num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `SND(i:num#num) < nu` ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_transport_hermite_slot; IN_CROSS];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `!a b s. (a:C->A) = b /\ b IN s ==> a IN s`) THEN
  EXISTS_TAC
   `RESTRICTION V (\v. coeff (SND i)
      (poly_taylor_shift k (ring_of_int k (t + &(FST(i:num#num))))
        (ring_mul (poly_ring k (:1))
          (ring_pow (poly_ring k (:1)) (poly_var k one) j)
          ((w:D->C->(1->num)->A) b v))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RESTRICTION_EXTENSION; RESTRICTION; IN_CROSS;
     abc_transport_hermite_sample; RING_OF_INT_ADD; RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `V:C->bool`;
     `(plus:int->(C->A)->bool) (t + &(FST(i:num#num)))`;
    `nu:num`; `ring_of_int (k:A ring) (t + &(FST(i:num#num)))`;
    `(w:D->C->(1->num)->A) b`] ABC_TRANSPORT_HERMITE_LK_FAMILY_SAMPLE) THEN
  ASM_SIMP_TAC[RING_OF_INT]);;

let ABC_TRANSPORT_HERMITE_LK_PR_PROPS = prove
 (`!(k:A ring) p d.
        p IN ring_carrier(poly_ring k (:1))
        ==> ring_powerseries k p /\ coeff d p IN ring_carrier k`,
  MESON_TAC[ABC_TRANSPORT_HERMITE_POLY_OF_IN; COEFF_IN_CARRIER_ALT;
            RING_POLYNOMIAL_IMP_POWERSERIES]);;

let ABC_TRANSPORT_HERMITE_LK_FAM_COEFF = prove
 (`!(k:A ring) p j i.
        p IN ring_carrier(poly_ring k (:1))
        ==> ring_mul (poly_ring k (:1))
              (ring_pow (poly_ring k (:1)) (poly_var k one) j) p IN
            ring_carrier(poly_ring k (:1)) /\
            coeff i (ring_mul (poly_ring k (:1))
                       (ring_pow (poly_ring k (:1)) (poly_var k one) j) p) =
            (if i < j then ring_0 k else coeff (i - j) p)`,
  ASM_SMT_TAC[RING_MUL; RING_POW; POLY_VAR_UNIV; POLY_RING_CLAUSES;
    COEFF_POLY_VARPOW_MUL; ABC_TRANSPORT_HERMITE_LK_PR_PROPS]);;

let ABC_TRANSPORT_HERMITE_LK_FAM_DEG = prove
 (`!(k:A ring) (V:C->bool) (B:D->bool) nu dd et FF prj plus w n j b.
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\ b IN B /\
        j + dd < n
        ==> RESTRICTION V (\v. ring_mul (poly_ring k (:1))
               (ring_pow (poly_ring k (:1)) (poly_var k one) j) (w b v)) IN
            group_carrier(FST(product_module V
              (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)))) /\
            !v. v IN V
                ==> RESTRICTION V (\v. ring_mul (poly_ring k (:1))
                      (ring_pow (poly_ring k (:1)) (poly_var k one) j)
                      (w b v)) v IN abc_transport_hermite_degree_lt k n`,
  REWRITE_TAC[abc_transport_hermite_line] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_MPOLY_CARRIER;
    RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION; ABC_TRANSPORT_HERMITE_LK_FAM_COEFF;
    abc_transport_hermite_degree_lt; IN_ELIM_THM] THEN
  ASM_SMT_TAC[COEFF_ABOVE_DEG; ABC_TRANSPORT_HERMITE_POLY_OF_IN]);;

let ABC_TRANSPORT_HERMITE_LK_D1_SUB = prove
 (`!(k:A ring) (V:C->bool) n.
        submodule k
          (product_module V
             (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)))
          {fv | fv IN group_carrier(FST(product_module V
                  (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)))) /\
                !v. v IN V ==> fv v IN abc_transport_hermite_degree_lt k n}`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM;
    product_module; algebra_module;
    PRODUCT_GROUP; RING_ADDITIVE_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
    IN_CARTESIAN_PRODUCT; RESTRICTION; RING_0; RING_NEG; RING_ADD; RING_MUL;
    POLY_CONST] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[abc_transport_hermite_degree_lt; IN_ELIM_THM; RING_0] THEN
    REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_0];
    ASM_MESON_TAC[ABC_TRANSPORT_HERMITE_LK_DEGLT_PROPS; RING_0];
    ASM_MESON_TAC[ABC_TRANSPORT_HERMITE_LK_DEGLT_PROPS; RING_0];
    ASM_MESON_TAC[ABC_TRANSPORT_HERMITE_LK_DEGLT_PROPS]]);;

let ABC_TRANSPORT_HERMITE_LK_COEFF_FUNCTIONAL = prove
 (`!(k:A ring) (V:C->bool) (q:C->A) j.
        FINITE V /\ (!v. v IN V ==> q v IN ring_carrier k)
        ==> module_homomorphism k
              (product_module V
                 (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)),
               ring_module k)
              (\fv. ring_sum k V (\v. ring_mul k (q v) (coeff j (fv v))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
    product_module; algebra_module;
    PRODUCT_GROUP; RING_ADDITIVE_GROUP; ring_module; IN_CARTESIAN_PRODUCT;
    RING_SUM] THEN ASM_SMT_TAC[RING_SUM_ADD; RING_MUL;
    ABC_TRANSPORT_HERMITE_LK_PR_PROPS; RING_SUM_EQ; RESTRICTION; POLY_RING_CLAUSES;
    COEFF_POLY_ADD; RING_ADD_LDISTRIB; RING_SUM_LMUL; COEFF_POLY_LMUL; RING_MUL_AC]);;

let ABC_TRANSPORT_HERMITE_LK_FAM_D = prove
 (`!(k:A ring) (V:C->bool) (B:D->bool) nu dd et FF prj plus w i j b b'.
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\
        b IN B /\ b' IN B
        ==> (i < j
             ==> ring_sum k V (\v. ring_mul k (prj b v)
                   (coeff i (RESTRICTION V (\v. ring_mul (poly_ring k (:1))
                      (ring_pow (poly_ring k (:1)) (poly_var k one) j)
                      (w b' v)) v))) = ring_0 k) /\
            ring_sum k V (\v. ring_mul k (prj b v)
                   (coeff j (RESTRICTION V (\v. ring_mul (poly_ring k (:1))
                      (ring_pow (poly_ring k (:1)) (poly_var k one) j)
                      (w b' v)) v))) =
            (if b = b' then ring_1 k else ring_0 k)`,
  REWRITE_TAC[abc_transport_hermite_line] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ_0; RESTRICTION; ABC_TRANSPORT_HERMITE_LK_FAM_COEFF;
     RING_MUL_RZERO; RMATRIX_ENTRY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&0:int` o check (fun th ->
    can (find_term (fun u -> is_const u && fst(dest_const u) = "rmatrix_1"))
        (concl th))) THEN
  DISCH_THEN(MP_TAC o C AP_THM `b':D` o C AP_THM `b:D`) THEN
  ASM_SMT_TAC[RMATRIX_1_COMPONENT; RMATRIX_MUL_COMPONENT; RING_SUM_EQ; RESTRICTION;
    ABC_TRANSPORT_HERMITE_LK_FAM_COEFF]);;

let ABC_TRANSPORT_HERMITE_LK_INDEP_TRANSPORT = prove
 (`!(k:A ring) (M:B group#(A->B->B)) (N:C group#(A->C->C)) f u
    (s:I->bool) v.
        module k M /\ module k N /\ module_homomorphism k (M,N) f /\
        submodule k M u /\
        (!x y. x IN u /\ y IN u /\ f x = f y ==> x = y) /\
        FINITE s /\ (!i. i IN s ==> v i IN u) /\
        (!c. (!i. i IN s ==> c i IN ring_carrier k) /\
             group_sum (FST M) s (\i. SND M (c i) (v i)) = group_id (FST M)
             ==> !i. i IN s ==> c i = ring_0 k)
        ==> !c. (!i. i IN s ==> c i IN ring_carrier k) /\
                group_sum (FST N) s (\i. SND N (c i) (f (v i))) =
                group_id (FST N)
                ==> !i. i IN s ==> c i = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")))))))) THEN
  X_GEN_TAC `c:I->A` THEN STRIP_TAC THEN
  REMOVE_THEN "ind" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `u:B->bool`]
    ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS) THEN
  ASM_REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_sum (FST(M:B group#(A->B->B))) s (\i. SND M ((c:I->A) i) ((v:I->B)
     i))
    IN u`
  ASSUME_TAC THENL
   [REMOVE_THEN "inj" (K ALL_TAC) THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC `\x:B. x IN u` GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[module_homomorphism]) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`;
                 `f:B->C`; `s:I->bool`;
                 `\i. SND (M:B group#(A->B->B)) ((c:I->A) i) ((v:I->B) i)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  ASM_SMT_TAC[GROUP_SUM_EQ; o_THM; module_homomorphism]);;

let ABC_TRANSPORT_HERMITE_LK_TRIANGLE_IMAGE = prove
 (`!(k:A ring) (M:B group#(A->B->B)) (N:C group#(A->C->C)) f u
    (s:I->bool) (v:I->B) (w:I->num) (d:I->B->A).
        field k /\ module k M /\ module k N /\
        module_homomorphism k (M,N) f /\ submodule k M u /\
        (!x y. x IN u /\ y IN u /\ f x = f y ==> x = y) /\
        FINITE s /\ (!i. i IN s ==> v i IN u) /\
        (!i. i IN s ==> module_homomorphism k (M,ring_module k) (d i)) /\
        (!i. i IN s ==> ~(d i (v i) = ring_0 k)) /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) /\ w i <= w j
               ==> d i (v j) = ring_0 k)
        ==> (!i j. i IN s /\ j IN s /\ f (v i) = f (v j) ==> i = j) /\
            module_independent k N (IMAGE (\i. f (v i)) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `u:B->bool`]
    ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!i j. i IN s /\ j IN s /\ (f:B->C) ((v:I->B) i) = f (v j) ==> i = j`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(N:C group#(A->C->C))`;
                 `SND(N:C group#(A->C->C))`; `s:I->bool`;
                 `\i. (f:B->C) ((v:I->B) i)`]
    MODULE_INDEPENDENT_IMAGE_INJECTIVE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_HERMITE_LK_INDEP_TRANSPORT) THEN
  ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_INDEPENDENT_TRIANGLE]);;

let ABC_TRANSPORT_HERMITE_LK_FAM_INDEP = prove
 (`!(k:A ring) (V:C->bool) (B:D->bool) nu dd et FF prj plus w m t
    (fam:num#D->C->(1->num)->A) (stk:int->(C->(1->num)->A)->(num#num)#C->A).
        field k /\ FINITE V /\ FINITE B /\
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\
        (!i j. i < m /\ j < m /\ ring_of_num k i = ring_of_num k j
               ==> i = j) /\
        fam = (\x. RESTRICTION V (\v. ring_mul (poly_ring k (:1))
                 (ring_pow (poly_ring k (:1)) (poly_var k one) (FST x))
                 (w (SND x) v))) /\
        stk = (\z fv. RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
                 (\u. abc_transport_hermite_sample k (ring_of_int k z)
                        (fv (SND u)) (FST u)))
        ==> (!x y. x IN {j:num | j < m * nu - dd} CROSS B /\
                   y IN {j:num | j < m * nu - dd} CROSS B /\
                   stk t (fam x) = stk t (fam y) ==> x = y) /\
            module_independent k
              (free_module k (abc_transport_hermite_slot m nu CROSS V))
              (IMAGE (\x. stk t (fam x)) ({j:num | j < m * nu - dd} CROSS B))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [abc_transport_hermite_line]) THEN
  SUBGOAL_THEN
   `!x:num#D. x IN {j:num | j < m * nu - dd} CROSS B
              ==> FST x + dd < m * nu /\ SND x IN B`
  (LABEL_TAC "bx") THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MESON_TAC[ARITH_RULE `a:num < n - d ==> a + d < n`];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`;
    `product_module (V:C->bool)
       (\v. algebra_module (k,poly_ring k (:1)) (poly_const (k:A ring)))`;
    `free_module (k:A ring)
       (abc_transport_hermite_slot m nu CROSS (V:C->bool))`;
    `(stk:int->(C->(1->num)->A)->(num#num)#C->A) t`;
    `{fv | fv IN group_carrier(FST(product_module (V:C->bool)
             (\v. algebra_module (k,poly_ring k (:1))
                                 (poly_const (k:A ring))))) /\
           !v. v IN V ==> fv v IN abc_transport_hermite_degree_lt k (m * nu)}`;
    `{j:num | j < m * nu - dd} CROSS (B:D->bool)`;
    `fam:num#D->C->(1->num)->A`; `FST:num#D->num`;
    `\x:num#D. \fv:C->(1->num)->A. ring_sum (k:A ring) (V:C->bool)
        (\v. ring_mul k ((prj:D->C->A) (SND x) v) (coeff (FST x) (fv v)))`]
   ABC_TRANSPORT_HERMITE_LK_TRIANGLE_IMAGE) THEN
  ASM_REWRITE_TAC[ABC_TRANSPORT_HERMITE_LK_MPOLY_MODULE; MODULE_FREE_MODULE;
    ABC_TRANSPORT_HERMITE_LK_D1_SUB; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_STACK_HOM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_TRANSPORT_HERMITE_LK_STACK_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:num`; `nu:num`; `V:C->bool`; `t:int`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
    X_GEN_TAC `x:num#D` THEN
    DISCH_THEN(fun th -> USE_THEN "bx" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_FAM_DEG];
    X_GEN_TAC `x:num#D` THEN
    DISCH_THEN(fun th -> USE_THEN "bx" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    MATCH_MP_TAC ABC_TRANSPORT_HERMITE_LK_COEFF_FUNCTIONAL THEN
    ASM_SMT_TAC[RMATRIX_ENTRY];
    X_GEN_TAC `x:num#D` THEN
    DISCH_THEN(fun th -> USE_THEN "bx" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_FAM_D; FIELD_NONTRIVIAL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "bx" (fun th ->
      MP_TAC(CONJ (SPEC `x:num#D` th) (SPEC `y:num#D` th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `FST(x:num#D) = FST(y:num#D)` THENL
     [ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_FAM_D] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[PAIR];
      ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_FAM_D; LT_LE]]]);;

let ABC_TRANSPORT_HERMITE_LK_PI_HOM = prove
 (`!(k:A ring) (S:K->bool) (V:C->bool) (B:D->bool) (prj:D->C->A).
        FINITE S /\ FINITE V /\ FINITE B /\
        (!b v. b IN B /\ v IN V ==> prj b v IN ring_carrier k)
        ==> module_homomorphism k
              (free_module k (S CROSS V), free_module k (S CROSS B))
              (\f. RESTRICTION (S CROSS B)
                     (\u. ring_sum k V
                            (\v. ring_mul k (prj (SND u) v) (f (FST u,v)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
    RVECTOR_FREE_MODULE; FINITE_CROSS; CONJUNCT2 FREE_MODULE; RVECTOR_RESTRICTION;
    RING_SUM; IN_RVECTOR] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION_EXTENSION; FORALL_IN_CROSS; RESTRICTION; IN_CROSS;
      RING_SUM_ADD; RING_MUL; RING_ADD_LDISTRIB];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:K#C->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; FORALL_IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`i:K`; `b:D`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_CROSS] THEN
    ASM_SMT_TAC[RING_SUM_LMUL; RING_MUL; IN_CROSS; RING_SUM_EQ; RING_MUL_AC]]);;

let ABC_TRANSPORT_HERMITE_LK_LIFT = prove
 (`!(k:A ring) (S:K->bool) (V:C->bool) (B:D->bool) nu dd et FF prj plus w
    (zf:K->int) y.
        FINITE S /\ FINITE V /\ FINITE B /\
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\
        y IN group_carrier(FST(free_module k (S CROSS B)))
        ==> RESTRICTION (S CROSS V)
              (\u. ring_sum k B
                     (\b. ring_mul k (FF (zf (FST u)) (SND u) b)
                                     (y (FST u,b)))) IN
            {f | f IN group_carrier(FST(free_module k (S CROSS V))) /\
                 !i. i IN S ==> RESTRICTION V (\v. f(i,v)) IN plus (zf i)} /\
            RESTRICTION (S CROSS B)
              (\u. ring_sum k V
                     (\v. ring_mul k (prj (SND u) v)
                            (RESTRICTION (S CROSS V)
                               (\u. ring_sum k B
                                      (\b. ring_mul k (FF (zf (FST u)) (SND u)
                                        b)
                                                      (y (FST u,b))))
                               (FST u,v)))) = y`,
  REWRITE_TAC[abc_transport_hermite_line] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  UNDISCH_TAC `y IN group_carrier(FST(free_module (k:A ring)
                 ((S:K->bool) CROSS (B:D->bool))))` THEN
  ASM_SIMP_TAC[RVECTOR_FREE_MODULE; FINITE_CROSS] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i IN S
        ==> RESTRICTION B (\b. (y:K#D->A) (i,b)) IN rvector k B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RVECTOR_RESTRICTION] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_RVECTOR]) THEN ASM_SIMP_TAC[IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN S
        ==> RESTRICTION V (\v. RESTRICTION (S CROSS V)
              (\u. ring_sum k B
                     (\b. ring_mul k ((FF:int->C->D->A) (zf (FST u)) (SND u) b)
                                     ((y:K#D->A) (FST u,b))))
              (i,v)) =
            rmatrix_apply k V B (FF (zf i)) (RESTRICTION B (\b. y (i,b)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rmatrix_apply; RESTRICTION_EXTENSION; RESTRICTION; IN_CROSS;
     RING_SUM_EQ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RVECTOR_RESTRICTION;
     RING_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC RVECTOR_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `(S:K->bool) CROSS (B:D->bool)`] THEN
  ASM_REWRITE_TAC[RVECTOR_RESTRICTION; RING_SUM; FORALL_IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `c:D`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_CROSS] THEN
  TRANS_TAC EQ_TRANS `rmatrix_apply k B V (prj:D->C->A) (rmatrix_apply k V B
    ((FF:int->C->D->A) (zf(i:K))) (RESTRICTION B (\b. (y:K#D->A) (i,b)))) c` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT] THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RING_SUM_EQ; RESTRICTION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RMATRIX_APPLY_MUL; RMATRIX_APPLY_1; RESTRICTION]);;

let ABC_TRANSPORT_HERMITE_LK_GRASSMANN_LE = prove
 (`!(k:A ring) (G:B group) e s t.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        submodule k (G,e) s /\ submodule k (G,e) t
        ==> module_dimension k (submodule_generated k (G,e)
                                  (group_setmul G s t)) +
            module_dimension k (submodule_generated k (G,e) (s INTER t)) <=
            module_dimension k (submodule_generated k (G,e) s) +
            module_dimension k (submodule_generated k (G,e) t)`,
  ASM_SMT_TAC[MODULE_DIM_SUMS_INTER; module_dim; module_on;
    ABC_TRANSPORT_HERMITE_LK_SUB_FG]);;

let ABC_TRANSPORT_HERMITE_LK_COUNT = prove
 (`!(k:A ring) (M:B group#(A->B->B)) (N:C group#(A->C->C)) pm Tm P0 Pt bs
    n nb dd et.
        field k /\ module k M /\ finitely_generated_module k M /\
        module k N /\ module_homomorphism k (M,N) pm /\
        submodule k M Tm /\ submodule k M P0 /\ submodule k M Pt /\
        module_dimension k (submodule_generated k M Tm) <=
        module_dimension k (submodule_generated k M P0) /\
        &(module_dimension k (submodule_generated k M P0)) <=
        &n * ((&1 + et) * &nb) /\
        &(module_dimension k (submodule_generated k M Pt)) <=
        &n * ((&1 + et) * &nb) /\
        bs SUBSET (Tm INTER Pt) /\ module_independent k M bs /\
        CARD bs = (n - dd) * nb /\
        group_carrier (FST N) SUBSET IMAGE pm Pt /\
        module_dimension k N = n * nb
        ==> submodule k M {x | x IN group_setmul (FST M) Tm Pt /\
                               pm x = group_id (FST N)} /\
            &(module_dimension k (submodule_generated k M
                {x | x IN group_setmul (FST M) Tm Pt /\
                     pm x = group_id (FST N)})) <=
            ((&2 * et) * &n + &dd) * &nb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `Tm INTER Pt:B->bool`;
                 `bs:B->bool`]
    ABC_TRANSPORT_HERMITE_LK_INDEP_CARD_LE) THEN
  ASM_SIMP_TAC[SUBMODULE_INTER] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `pm:B->C`; `group_setmul (FST(M:B group#(A->B->B))) Tm Pt`]
    MODULE_DIM_KERNEL_IMAGE_SUBMODULE) THEN
  ASM_SIMP_TAC[module_dim; module_on; ABC_TRANSPORT_HERMITE_LK_SUB_FG;
    SUBMODULE_GROUP_SETMUL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (pm:B->C) (group_setmul (FST(M:B group#(A->B->B))) Tm Pt) =
    group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS; SUBMODULE_GROUP_SETMUL];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
       `(c:C->bool) SUBSET IMAGE (f:B->C) p ==> p SUBSET j
        ==> c SUBSET IMAGE f j`)) THEN
      ASM_SMT_TAC[IN_GROUP_SETMUL; ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS;
        GROUP_MUL_LID]];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUBMODULE_GENERATED_CARRIER; REAL_OF_NUM_MUL; RIGHT_SUB_DISTRIB;
    SUBMODULE_GROUP_SETMUL;
      ABC_TRANSPORT_HERMITE_LK_GRASSMANN_LE]);;

let ABC_TRANSPORT_HERMITE_LK_SLICE = prove
 (`!(k:A ring) (S:K->bool) (V:C->bool) f g a i.
        i IN S
        ==> RESTRICTION V (\v. group_mul (FST(free_module k (S CROSS V)))
                                 (f:K#C->A) g (i,v)) =
            group_mul (FST(free_module k V)) (RESTRICTION V (\v. f(i,v)))
                                             (RESTRICTION V (\v. g(i,v))) /\
            RESTRICTION V (\v. group_inv (FST(free_module k (S CROSS V))) f
                                 (i,v)) =
            group_inv (FST(free_module k V)) (RESTRICTION V (\v. f(i,v))) /\
            RESTRICTION V (\v. group_id (FST(free_module k (S CROSS V)))
                                 (i,v)) =
            group_id (FST(free_module k V)) /\
            RESTRICTION V (\v. SND(free_module k (S CROSS V)) a f (i,v)) =
            SND(free_module k V) a (RESTRICTION V (\v. f(i,v)))`,
  ASM_SIMP_TAC[FREE_MODULE; RESTRICTION_EXTENSION; RESTRICTION; IN_CROSS]);;

let ABC_TRANSPORT_HERMITE_LK_P_SUB = prove
 (`!(k:A ring) (S:K->bool) (V:C->bool) (pl:K->(C->A)->bool).
        (!i. i IN S ==> submodule k (free_module k V) (pl i))
        ==> submodule k (free_module k (S CROSS V))
              {f | f IN group_carrier(FST(free_module k (S CROSS V))) /\
                   !i. i IN S ==> RESTRICTION V (\v. f(i,v)) IN pl i}`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `(S:K->bool) CROSS (V:C->bool)`]
    MODULE_FREE_MODULE) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[module_def] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL;
               ABC_TRANSPORT_HERMITE_LK_SLICE] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS]);;

let ABC_TRANSPORT_HERMITE_LK_SUB_FG_GEN = prove
 (`!(k:A ring) (M:B group#(A->B->B)) s.
        field k /\ module k M /\ finitely_generated_module k M /\
        submodule k M s
        ==> module k (submodule_generated k M s) /\
            finitely_generated_module k (submodule_generated k M s)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED;
    FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD]);;

let ABC_TRANSPORT_HERMITE_LK_P_DIM = prove
 (`!(k:A ring) (S:K->bool) (V:C->bool) (pl:K->(C->A)->bool).
        field k /\ FINITE S /\ FINITE V /\
        (!i. i IN S ==> submodule k (free_module k V) (pl i))
        ==> module_dimension k
              (submodule_generated k (free_module k (S CROSS V))
                 {f | f IN group_carrier(FST(free_module k (S CROSS V))) /\
                      !i. i IN S ==> RESTRICTION V (\v. f(i,v)) IN pl i}) <=
            nsum S (\i. module_dimension k
                          (submodule_generated k (free_module k V) (pl i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_HERMITE_LK_P_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P = {f | f IN group_carrier(FST(free_module k ((S:K->bool) CROSS V))) /\
             !i. i IN S ==> RESTRICTION V (\v. f(i,v)) IN
                           (pl:K->(C->A)->bool) i}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:K->bool`;
                 `\i. submodule_generated (k:A ring) (free_module k V)
                        ((pl:K->(C->A)->bool) i)`]
    FIELD_MODULE_DIMENSION_PRODUCT_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_LK_SUB_FG_GEN; MODULE_FREE_MODULE;
     FINITELY_GENERATED_FREE_MODULE];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `submodule_generated (k:A ring) (free_module k ((S:K->bool) CROSS
      (V:C->bool)))
       (P:(K#C->A)->bool)`;
    `product_module (S:K->bool)
       (\i. submodule_generated (k:A ring) (free_module k V)
              ((pl:K->(C->A)->bool) i))`;
    `\f:K#C->A. RESTRICTION S (\i. RESTRICTION V (\v:C. f(i,v)))`]
   MODULE_MONOMORPHISM_DIMENSION_LE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE] THEN
  CONJ_TAC THENL
   [SIMP_TAC[MODULE_PRODUCT_MODULE; MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBMODULE_GENERATED_EQ_MODULE_ON; module_on;
    MODULE_MONOMORPHISM_INJECTIVE; module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
    FORALL_IN_IMAGE] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (FST (free_module (k:A ring)
      ((S:K->bool) CROSS (V:C->bool)))) P) = P`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_MESON_TAC[submodule];
    ALL_TAC] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; SUBGROUP_GENERATED;
              CONJUNCT2 SUBMODULE_GENERATED] THEN
  SUBGOAL_THEN
   `!f. f IN P
        ==> f IN group_carrier(FST(free_module (k:A ring)
                ((S:K->bool) CROSS (V:C->bool)))) /\
            !i. i IN S ==> RESTRICTION V (\v. f(i,v)) IN
                           (pl:K->(C->A)->bool) i`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; SUBMODULE_GENERATED_EQ_MODULE_ON;
     module_on; CARRIER_SUBGROUP_GENERATED_SUBGROUP; submodule];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:K` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; ABC_TRANSPORT_HERMITE_LK_SLICE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:K` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; ABC_TRANSPORT_HERMITE_LK_SLICE];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `x IN group_carrier(FST(free_module (k:A ring)
             ((S:K->bool) CROSS (V:C->bool)))) /\
      y IN group_carrier(FST(free_module k (S CROSS V)))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM; IN_EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    ASM_SMT_TAC[IN_CROSS]]);;

let ABC_TRANSPORT_HERMITE_LK_P_SIZE = prove
 (`!(k:A ring) (V:C->bool) (B:D->bool) nu dd et FF prj plus w m z.
        field k /\ FINITE V /\
        abc_transport_hermite_line k V B nu dd et FF prj plus w
        ==> submodule k
              (free_module k (abc_transport_hermite_slot m nu CROSS V))
              {f | f IN group_carrier(FST(free_module k
                       (abc_transport_hermite_slot m nu CROSS V))) /\
                   !i. i IN abc_transport_hermite_slot m nu
                       ==> RESTRICTION V (\v. f(i,v)) IN plus (z + &(FST i))}
                         /\
            &(module_dimension k (submodule_generated k
               (free_module k (abc_transport_hermite_slot m nu CROSS V))
               {f | f IN group_carrier(FST(free_module k
                       (abc_transport_hermite_slot m nu CROSS V))) /\
                    !i. i IN abc_transport_hermite_slot m nu
                        ==> RESTRICTION V (\v. f(i,v)) IN
                            plus (z + &(FST i))})) <=
            &(m * nu) * ((&1 + et) * &(CARD B))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_hermite_line] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `abc_transport_hermite_slot m nu`; `V:C->bool`;
                 `\i:num#num. (plus:int->(C->A)->bool) (z + &(FST i))`]
    ABC_TRANSPORT_HERMITE_LK_P_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `abc_transport_hermite_slot m nu`; `V:C->bool`;
                 `\i:num#num. (plus:int->(C->A)->bool) (z + &(FST i))`]
    ABC_TRANSPORT_HERMITE_LK_P_DIM) THEN
  ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE; REAL_OF_NUM_LE; REAL_OF_NUM_SUM;
    REAL_LE_TRANS; SUM_LE; SUM_CONST]);;

let ABC_TRANSPORT_HERMITE_LK_PI_COL = prove
 (`!(k:A ring) (S:K->bool) (V:C->bool) (B:D->bool) nu dd et FF prj plus w
    (zf:K->int) (r:K->A) b.
        FINITE V /\
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\ b IN B /\
        (!i. i IN S ==> r i IN ring_carrier k)
        ==> RESTRICTION (S CROSS B)
              (\u. ring_sum k V
                     (\v. ring_mul k (prj (SND u) v)
                            (RESTRICTION (S CROSS V)
                               (\u. ring_mul k (r (FST u))
                                      (FF (zf (FST u)) (SND u) b))
                               (FST u,v)))) =
            RESTRICTION (S CROSS B)
              (\u. ring_mul k (r (FST u))
                     (if SND u = b then ring_1 k else ring_0 k))`,
  REWRITE_TAC[abc_transport_hermite_line] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; FORALL_IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `c:D`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ring_mul k ((r:K->A) i) (ring_sum k V (\v. ring_mul k
    ((prj:D->C->A) c v) ((FF:int->C->D->A) (zf i) v b)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_LMUL; RING_MUL; RMATRIX_ENTRY; RING_SUM_EQ; RESTRICTION;
     IN_CROSS; RING_MUL_AC];
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(zf:K->int) i` o check (fun th ->
      can (find_term (fun u -> is_const u &&
        fst(dest_const u) = "rmatrix_1")) (concl th))) THEN
    DISCH_THEN(MP_TAC o C AP_THM `b:D` o C AP_THM `c:D`) THEN
    ASM_SIMP_TAC[RMATRIX_1_COMPONENT; RMATRIX_MUL_COMPONENT]]);;

let ABC_TRANSPORT_HERMITE_LK_A_STACK = prove
 (`!(k:A ring) m nu (V:C->bool) (c:C->A) j z.
        (!v. v IN V ==> c v IN ring_carrier k)
        ==> RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
              (\u. abc_transport_hermite_sample k (ring_of_int k z)
                     (RESTRICTION V
                        (\v. ring_mul (poly_ring k (:1)) (poly_const k (c v))
                               (abc_transport_hermite_fundamental k m nu j))
                        (SND u))
                     (FST u)) =
            RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
              (\u. ring_mul k
                     (abc_transport_hermite_matrix k m nu (ring_of_int k z)
                        (FST u) j)
                     (c (SND u)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; FORALL_IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i:num#num`; `v:C`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; abc_transport_hermite_matrix] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_SAMPLE_CMUL; RING_OF_INT;
    ABC_TRANSPORT_HERMITE_FUND_IN; RING_MUL_SYM; ABC_TRANSPORT_HERMITE_SAMPLE_IN]);;

let ABC_TRANSPORT_HERMITE_LK_COL_IN = prove
 (`!(k:A ring) (V:C->bool) (B:D->bool) nu dd et FF prj plus w z b.
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\ b IN B
        ==> RESTRICTION V (\v. FF z v b) IN plus z`,
  REWRITE_TAC[abc_transport_hermite_line] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION V (\v. (FF:int->C->D->A) z v b) =
    rmatrix_apply k V B (FF z)
      (RESTRICTION B (\j. if j = b then ring_1 k else ring_0 k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[rmatrix_apply; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `v:C` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `ring_sum k B (\j. if j = b then (FF:int->C->D->A) z v b else
      ring_0 k)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SMT_TAC[RMATRIX_ENTRY];
      ASM_SMT_TAC[RING_SUM_EQ; RESTRICTION; RMATRIX_ENTRY; RING_MUL_RID;
        RING_MUL_RZERO]];
    ASM_SMT_TAC[RVECTOR_RESTRICTION; RING_0; RING_1]]);;

let ABC_TRANSPORT_HERMITE_LK_B_IN_P = prove
 (`!(k:A ring) (V:C->bool) (B:D->bool) nu dd et FF prj plus w m
    (r:num#num->A) t b.
        FINITE V /\
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\ b IN B /\
        (!i. i IN abc_transport_hermite_slot m nu ==> r i IN ring_carrier k)
        ==> RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
              (\u. ring_mul k (r (FST u)) (FF (t + &(FST(FST u))) (SND u) b))
            IN {f | f IN group_carrier(FST(free_module k
                       (abc_transport_hermite_slot m nu CROSS V))) /\
                    !i. i IN abc_transport_hermite_slot m nu
                        ==> RESTRICTION V (\v. f(i,v)) IN plus (t + &(FST
                          i))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [abc_transport_hermite_line]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    ASM_SIMP_TAC[FINITE_CROSS; ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE;
                 FORALL_IN_CROSS] THEN
    ASM_SMT_TAC[RING_MUL; RMATRIX_ENTRY];
    ALL_TAC] THEN
  X_GEN_TAC `i:num#num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `free_module (k:A ring) (V:C->bool)`;
                 `(plus:int->(C->A)->bool) (t + &(FST(i:num#num)))`]
    ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[] `!a b s. (a:C->A) = b /\ b IN s ==> a IN s`) THEN
  EXISTS_TAC
   `SND(free_module (k:A ring) (V:C->bool)) ((r:num#num->A) i)
      (RESTRICTION V (\v. (FF:int->C->D->A) (t + &(FST(i:num#num))) v b))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE; RESTRICTION_EXTENSION; RESTRICTION; IN_CROSS];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_COL_IN]]);;

let ABC_TRANSPORT_HERMITE_LK_A_DOM = prove
 (`!(k:A ring) (V:C->bool) (B:D->bool) nu dd et FF prj plus w m j b.
        FINITE V /\
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\
        j IN abc_transport_hermite_slot m nu /\ b IN B
        ==> RESTRICTION V
              (\v. ring_mul (poly_ring k (:1))
                     (poly_const k (FF (&(FST j)) v b))
                     (abc_transport_hermite_fundamental k m nu j)) IN
            group_carrier(FST(product_module V
              (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)))) /\
            (!v. v IN V
                 ==> RESTRICTION V
                       (\v. ring_mul (poly_ring k (:1))
                              (poly_const k (FF (&(FST j)) v b))
                              (abc_transport_hermite_fundamental k m nu j)) v
                     IN abc_transport_hermite_degree_lt k (m * nu)) /\
            RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
              (\u. abc_transport_hermite_sample k (ring_of_int k (&0))
                     (RESTRICTION V
                        (\v. ring_mul (poly_ring k (:1))
                               (poly_const k (FF (&(FST j)) v b))
                               (abc_transport_hermite_fundamental k m nu j))
                        (SND u))
                     (FST u)) IN
            {f | f IN group_carrier(FST(free_module k
                       (abc_transport_hermite_slot m nu CROSS V))) /\
                 !i. i IN abc_transport_hermite_slot m nu
                     ==> RESTRICTION V (\v. f(i,v)) IN plus (&0 + &(FST i))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [abc_transport_hermite_line]) THEN
  SUBGOAL_THEN
   `!z v. v IN V ==> (FF:int->C->D->A) z v b IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[RMATRIX_ENTRY]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_MPOLY_CARRIER;
                 RESTRICTION_IN_CARTESIAN_PRODUCT; RING_MUL; POLY_CONST;
                 ABC_TRANSPORT_HERMITE_FUND_IN];
    ASM_SMT_TAC[RESTRICTION; ABC_TRANSPORT_HERMITE_LK_DEGLT_PROPS;
      ABC_TRANSPORT_HERMITE_FUNDAMENTAL_DEGREE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_A_STACK] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\i. abc_transport_hermite_matrix (k:A ring) m nu (ring_of_int k (&0)) i j`;
    `&0:int`]
   (GENL [`r:num#num->A`; `t:int`]
     (SPEC_ALL ABC_TRANSPORT_HERMITE_LK_B_IN_P)))) THEN
  ASM_REWRITE_TAC[abc_transport_hermite_matrix;
                  ABC_TRANSPORT_HERMITE_SAMPLE_IN] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; FORALL_IN_CROSS] THEN
  ASM_SMT_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0;
    ABC_TRANSPORT_HERMITE_FUNDAMENTAL_OFF; RING_MUL_LZERO]);;

let ABC_TRANSPORT_HERMITE_LK_COL_DECOMP = prove
 (`!(k:A ring) m nu (V:C->bool) (FF:int->C->D->A) t j b.
        (!z v. v IN V ==> FF z v b IN ring_carrier k)
        ==> RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
              (\i. abc_transport_discrepancy k (\j. FF (&(FST j)))
                     (\i. FF (t + &(FST i)))
                     (abc_transport_hermite_matrix k m nu (ring_of_int k t))
                     i (j,b)) =
            group_mul (FST(free_module k
                         (abc_transport_hermite_slot m nu CROSS V)))
              (RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
                 (\u. ring_mul k
                        (abc_transport_hermite_matrix k m nu
                           (ring_of_int k t) (FST u) j)
                        (FF (&(FST j)) (SND u) b)))
              (group_inv (FST(free_module k
                         (abc_transport_hermite_slot m nu CROSS V)))
                 (RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
                   (\u. ring_mul k
                          (abc_transport_hermite_matrix k m nu
                             (ring_of_int k t) (FST u) j)
                          (FF (t + &(FST(FST u))) (SND u) b))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM group_div; FREE_MODULE_INV_DIV; RESTRICTION_EXTENSION;
    FORALL_IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i:num#num`; `v:C`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_CROSS; abc_transport_discrepancy] THEN
  MATCH_MP_TAC RING_SUB_LDISTRIB THEN
  ASM_SIMP_TAC[abc_transport_hermite_matrix;
               ABC_TRANSPORT_HERMITE_SAMPLE_IN]);;

let ABC_TRANSPORT_HERMITE_LK_COL_MEM = prove
 (`!(k:A ring) (V:C->bool) (B:D->bool) nu dd et FF prj plus w m t j b.
        field k /\ FINITE V /\ FINITE B /\
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\
        j IN abc_transport_hermite_slot m nu /\ b IN B
        ==> RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
              (\i. abc_transport_discrepancy k (\j. FF (&(FST j)))
                     (\i. FF (t + &(FST i)))
                     (abc_transport_hermite_matrix k m nu (ring_of_int k t))
                     i (j,b)) IN
            {x | x IN group_setmul
                   (FST(free_module k
                      (abc_transport_hermite_slot m nu CROSS V)))
                   (IMAGE
                     (\fv. RESTRICTION
                             (abc_transport_hermite_slot m nu CROSS V)
                             (\u. abc_transport_hermite_sample k
                                    (ring_of_int k t) (fv (SND u)) (FST u)))
                     {fv | fv IN group_carrier(FST(product_module V
                             (\v. algebra_module (k,poly_ring k (:1))
                                                 (poly_const k)))) /\
                           (!v. v IN V
                                ==> fv v IN
                                    abc_transport_hermite_degree_lt k
                                      (m * nu)) /\
                           RESTRICTION
                             (abc_transport_hermite_slot m nu CROSS V)
                             (\u. abc_transport_hermite_sample k
                                    (ring_of_int k (&0)) (fv (SND u))
                                    (FST u)) IN
                           {f | f IN group_carrier(FST(free_module k
                                  (abc_transport_hermite_slot m nu CROSS V)))
                                    /\
                                !i. i IN abc_transport_hermite_slot m nu
                                    ==> RESTRICTION V (\v. f(i,v)) IN
                                        plus (&0 + &(FST i))}})
                   {f | f IN group_carrier(FST(free_module k
                          (abc_transport_hermite_slot m nu CROSS V))) /\
                        !i. i IN abc_transport_hermite_slot m nu
                            ==> RESTRICTION V (\v. f(i,v)) IN
                                plus (t + &(FST i))} /\
                 RESTRICTION (abc_transport_hermite_slot m nu CROSS B)
                   (\u. ring_sum k V
                          (\v. ring_mul k (prj (SND u) v) (x (FST u,v)))) =
                 group_id (FST(free_module k
                   (abc_transport_hermite_slot m nu CROSS B)))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [abc_transport_hermite_line]) THEN
  SUBGOAL_THEN
   `!z v. v IN V ==> (FF:int->C->D->A) z v b IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[RMATRIX_ENTRY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. abc_transport_hermite_matrix (k:A ring) m nu (ring_of_int k t) i j
        IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[abc_transport_hermite_matrix;
                ABC_TRANSPORT_HERMITE_SAMPLE_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z v i. v IN V
            ==> ring_mul k
                  (abc_transport_hermite_matrix k m nu (ring_of_int k t) i j)
                  ((FF:int->C->D->A) z v b) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_COL_DECOMP] THEN
  MP_TAC(BETA_RULE(ISPEC
   `\i. abc_transport_hermite_matrix (k:A ring) m nu (ring_of_int k t) i j`
   (GEN `r:num#num->A` (SPEC_ALL ABC_TRANSPORT_HERMITE_LK_B_IN_P)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT1(REWRITE_RULE[IN_ELIM_THM] th))) THEN
  GEN_REWRITE_TAC I [IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[IN_GROUP_SETMUL]
     `(x:Z) IN s /\ y IN t ==> group_mul G x y IN group_setmul G s t`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC
       `RESTRICTION (V:C->bool)
          (\v. ring_mul (poly_ring (k:A ring) (:1))
                 (poly_const k ((FF:int->C->D->A) (&(FST(j:num#num))) v b))
                 (abc_transport_hermite_fundamental k m nu j))` THEN
      CONJ_TAC THENL
       [MP_TAC(BETA_RULE(ISPECL
         [`k:A ring`; `m:num`; `nu:num`; `V:C->bool`;
          `\v. (FF:int->C->D->A) (&(FST(j:num#num))) v b`;
          `j:num#num`; `t:int`] ABC_TRANSPORT_HERMITE_LK_A_STACK)) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
        GEN_REWRITE_TAC I [IN_ELIM_THM] THEN
        ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_A_DOM]];
      MATCH_MP_TAC(MESON[ABC_TRANSPORT_HERMITE_LK_SUBMOD_PROPS]
       `submodule (k:A ring) (M:Z group#(A->Z->Z)) s /\ x IN s
        ==> group_inv (FST M) x IN s`) THEN
      ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_P_SIZE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `abc_transport_hermite_slot m nu`;
                 `V:C->bool`; `B:D->bool`; `prj:D->C->A`]
    ABC_TRANSPORT_HERMITE_LK_PI_HOM) THEN
  ASM_REWRITE_TAC[ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RMATRIX_ENTRY]; ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism] THEN DISCH_THEN(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP GROUP_HOMOMORPHISM_MUL (CONJUNCT1 th));
      BETA_RULE(MATCH_MP GROUP_HOMOMORPHISM_INV (CONJUNCT1 th));
      GROUP_INV; RESTRICTION_IN_FREE_MODULE; FINITE_CROSS;
      ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE; FORALL_IN_CROSS]) THEN
  let pic zf = BETA_RULE(ISPECL
   [`abc_transport_hermite_slot m nu`; zf;
    `\i. abc_transport_hermite_matrix (k:A ring) m nu (ring_of_int k t) i j`]
   (GENL [`S:K->bool`; `zf:K->int`; `r:K->A`]
     (SPEC_ALL ABC_TRANSPORT_HERMITE_LK_PI_COL))) in
  MP_TAC(pic `\i:num#num. &(FST(j:num#num)):int`) THEN
  MP_TAC(pic `\i:num#num. t + &(FST i):int`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC GROUP_MUL_RINV THEN
  ASM_SIMP_TAC[RVECTOR_FREE_MODULE; FINITE_CROSS; RVECTOR_RESTRICTION;
               ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE; FORALL_IN_CROSS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let ABC_TRANSPORT_HERMITE_LK_PREIMAGE_GEN = prove
 (`!(k:A ring) (M:B group#(A->B->B)) (N:C group#(A->C->C)) f t.
        module k M /\ module k N /\ module_homomorphism k (M,N) f /\
        submodule k N t
        ==> submodule k M {x | x IN group_carrier(FST M) /\ f x IN t}`,
  ASM_SMT_TAC[FORALL_PAIR_THM; SUBMODULE_HOMOMORPHIC_PREIMAGE]);;

let ABC_TRANSPORT_HERMITE_LK_DOM_SUB = prove
 (`!(k:A ring) m nu (V:C->bool) x P0.
        FINITE V /\
        submodule k (free_module k (abc_transport_hermite_slot m nu CROSS V))
          P0
        ==> submodule k
              (product_module V
                 (\v. algebra_module (k,poly_ring k (:1)) (poly_const k)))
              {fv | fv IN group_carrier(FST(product_module V
                      (\v. algebra_module (k,poly_ring k (:1))
                                          (poly_const k)))) /\
                    (!v. v IN V
                         ==> fv v IN abc_transport_hermite_degree_lt k
                                       (m * nu)) /\
                    RESTRICTION (abc_transport_hermite_slot m nu CROSS V)
                      (\u. abc_transport_hermite_sample k (ring_of_int k x)
                             (fv (SND u)) (FST u)) IN P0}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `V:C->bool`; `(m:num) * nu`]
    ABC_TRANSPORT_HERMITE_LK_D1_SUB) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `product_module (V:C->bool)
       (\v. algebra_module (k,poly_ring k (:1)) (poly_const (k:A ring)))`;
    `free_module (k:A ring)
       (abc_transport_hermite_slot m nu CROSS (V:C->bool))`;
    `\fv. RESTRICTION (abc_transport_hermite_slot m nu CROSS (V:C->bool))
            (\u. abc_transport_hermite_sample (k:A ring) (ring_of_int k x)
                   ((fv:C->(1->num)->A) (SND u)) (FST u))`;
    `P0:((num#num)#C->A)->bool`] ABC_TRANSPORT_HERMITE_LK_PREIMAGE_GEN) THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_MPOLY_MODULE; MODULE_FREE_MODULE;
    ABC_TRANSPORT_HERMITE_LK_STACK_HOM; IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_INTER) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[]);;

let ABC_TRANSPORT_HERMITE_LINE_RANK_BOUND = prove
 (`!(k:A ring) (V:C->bool) (B:D->bool) nu dd et FF prj plus w m t.
        field k /\ FINITE V /\ FINITE B /\
        abc_transport_hermite_line k V B nu dd et FF prj plus w /\
        (!i j. i < m /\ j < m /\ ring_of_num k i = ring_of_num k j
               ==> i = j)
        ==> tr_matrix_approx_low_rank k
              (abc_transport_hermite_slot m nu CROSS V)
              (abc_transport_hermite_slot m nu CROSS B)
              (((&2 * et) * (&m * &nu) + &dd) * &(CARD B))
              (abc_transport_discrepancy k (\j. FF (&(FST j)))
                 (\i. FF (t + &(FST i)))
                 (abc_transport_hermite_matrix k m nu (ring_of_int k t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [abc_transport_hermite_line]) THEN
  let ee = `free_module (k:A ring)
              (abc_transport_hermite_slot m nu CROSS (V:C->bool))`
  and ff = `free_module (k:A ring)
              (abc_transport_hermite_slot m nu CROSS (B:D->bool))`
  and pmt = `\f:(num#num)#C->A.
               RESTRICTION (abc_transport_hermite_slot m nu CROSS (B:D->bool))
                 (\u. ring_sum (k:A ring) (V:C->bool)
                        (\v. ring_mul k ((prj:D->C->A) (SND u) v)
                                        (f (FST u,v))))`
  and famt = `\x:num#D. RESTRICTION (V:C->bool)
                 (\v. ring_mul (poly_ring (k:A ring) (:1))
                        (ring_pow (poly_ring k (:1)) (poly_var k one) (FST x))
                        ((w:D->C->(1->num)->A) (SND x) v))`
  and stkt = `\z:int fv. RESTRICTION
                 (abc_transport_hermite_slot m nu CROSS (V:C->bool))
                 (\u. abc_transport_hermite_sample (k:A ring) (ring_of_int k z)
                        ((fv:C->(1->num)->A) (SND u)) (FST u))` in
  let sth z = ISPECL
   [`k:A ring`; `V:C->bool`; `B:D->bool`; `nu:num`; `dd:num`; `et:real`;
    `FF:int->C->D->A`; `prj:D->C->A`; `plus:int->(C->A)->bool`;
    `w:D->C->(1->num)->A`; `m:num`; z] ABC_TRANSPORT_HERMITE_LK_P_SIZE in
  let pp z = rand(lhand(rand(concl(sth z)))) in
  let dth = ISPECL [`k:A ring`; `m:num`; `nu:num`; `V:C->bool`; `&0:int`;
                    pp `&0:int`] ABC_TRANSPORT_HERMITE_LK_DOM_SUB in
  let tth = ISPECL [`k:A ring`; `m:num`; `nu:num`; `V:C->bool`; pp `&0:int`;
                    `&0:int`; `t:int`; rand(rand(concl dth))]
                   ABC_TRANSPORT_HERMITE_LK_T_DIM in
  let tset = rand(lhand(rand(concl tth))) in
  let ith = BETA_RULE(ISPECL
   [`k:A ring`; `V:C->bool`; `B:D->bool`; `nu:num`; `dd:num`; `et:real`;
    `FF:int->C->D->A`; `prj:D->C->A`; `plus:int->(C->A)->bool`;
    `w:D->C->(1->num)->A`; `m:num`; `t:int`; famt; stkt]
   ABC_TRANSPORT_HERMITE_LK_FAM_INDEP) in
  let bset = rand(rand(rand(concl ith))) in
  let cth = BETA_RULE(ISPECL
   [`k:A ring`; ee; ff; pmt; tset; pp `&0:int`; pp `t:int`; bset;
    `(m:num) * nu`; `CARD(B:D->bool)`; `dd:num`; `et:real`]
   ABC_TRANSPORT_HERMITE_LK_COUNT) in
  let cset = rand(lhand(rand(concl cth))) in
  SUBGOAL_THEN
   `FINITE(abc_transport_hermite_slot m nu CROSS (V:C->bool)) /\
    FINITE(abc_transport_hermite_slot m nu CROSS (B:D->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE];
    ALL_TAC] THEN
  MP_TAC(sth `&0:int`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(sth `t:int`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC dth THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC tth THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [SIMP_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
  MP_TAC ith THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `abc_transport_hermite_slot m nu`;
                 `V:C->bool`; `B:D->bool`; `prj:D->C->A`]
    ABC_TRANSPORT_HERMITE_LK_PI_HOM) THEN
  ASM_REWRITE_TAC[ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RMATRIX_ENTRY]; DISCH_TAC] THEN
  SUBGOAL_THEN (subst [bset,`bs:((num#num)#C->A)->bool`;
                       tset,`tt:((num#num)#C->A)->bool`;
                       pp `t:int`,`pt:((num#num)#C->A)->bool`]
                 `(bs:((num#num)#C->A)->bool) SUBSET
                  ((tt:((num#num)#C->A)->bool) INTER
                   (pt:((num#num)#C->A)->bool))`)
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; FORALL_IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `b:D`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (ASSUME_TAC o GEN_REWRITE_RULE I [IN_ELIM_THM]) ASSUME_TAC) THEN
    SUBGOAL_THEN `(j:num) + dd < m * nu` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `RESTRICTION (V:C->bool)
          (\v. ring_mul (poly_ring (k:A ring) (:1))
                 (ring_pow (poly_ring k (:1)) (poly_var k one) j)
                 ((w:D->C->(1->num)->A) b v))` THEN
      REWRITE_TAC[] THEN GEN_REWRITE_TAC I [IN_ELIM_THM] THEN
      ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_FAM_DEG;
                   ABC_TRANSPORT_HERMITE_LK_FAM_STACK];
      ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_LK_FAM_STACK]];
    ALL_TAC] THEN
  SUBGOAL_THEN (subst [bset,`bs:((num#num)#C->A)->bool`]
                 `CARD(bs:((num#num)#C->A)->bool) =
                  (m * nu - dd) * CARD(B:D->bool)`)
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `CARD({j:num | j < m * nu - dd} CROSS (B:D->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SMT_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
      ASM_SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN (subst [pmt,`pm:((num#num)#C->A)->(num#num)#D->A`;
                       pp `t:int`,`pt:((num#num)#C->A)->bool`]
                 `group_carrier(FST(free_module (k:A ring)
                    (abc_transport_hermite_slot m nu CROSS (B:D->bool))))
                  SUBSET IMAGE (pm:((num#num)#C->A)->(num#num)#D->A)
                               (pt:((num#num)#C->A)->bool)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `y:(num#num)#D->A` THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`abc_transport_hermite_slot m nu`; `\i:num#num. t + &(FST i):int`]
     (GENL [`S:K->bool`; `zf:K->int`]
       (SPEC_ALL ABC_TRANSPORT_HERMITE_LK_LIFT)))) THEN
    ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE];
    ALL_TAC] THEN
  MP_TAC cth THEN ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
                 FIELD_IMP_NONTRIVIAL_RING; CARD_CROSS;
                 ABC_TRANSPORT_HERMITE_LK_SLOT_FINITE];
    STRIP_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_HERMITE_LK_LOW_RANK_OF_SUBSPACE THEN
  EXISTS_TAC cset THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_MUL]) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FORALL_IN_CROSS; ABC_TRANSPORT_HERMITE_LK_COL_MEM]]);;
