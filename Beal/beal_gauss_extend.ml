(* ========================================================================= *)
(* The arena to which every plane price extends: the field of fractions of   *)
(* the polynomials over A in the variables R x N, with the variable (s,n) of *)
(* value exp (-s). A plane price with dense value group is evaluated at      *)
(* generic points (an ultrafilter of tuples of units along which monomials   *)
(* are orthogonal), the evaluations form a model of the fraction field, and  *)
(* the limit price along the model is good, with absolute values bounded in  *)
(* terms of a bound on the given absolute value.                             *)
(*                                                                           *)
(*   beal_gauss_extend_radius         the log radius of the variable (s,n)   *)
(*   beal_gauss_extend_arena ka h     the arena, h the map into the          *)
(*                                    fractions                              *)
(*   beal_gauss_extend_label nu w     the variable of the arena that stands  *)
(*                                    for j                                  *)
(*   :beal_garena                     the type of the arena field            *)
(*   BEAL_GAUSS_MODEL_FRACTION        a model of a ring composed with the    *)
(*                                    passage to fractions                   *)
(*   BEAL_GAUSS_POLY_UPPER, BEAL_GAUSS_POLY_LOWER, BEAL_GAUSS_FRACTION_UPPER *)
(*                                    bounds for the absolute values of      *)
(*                                    polynomials and fractions at           *)
(*                                    orthogonal points                      *)
(*   BEAL_GAUSS_EXTEND_ARENA, _ARENA_CLAUSES                                 *)
(*                                    the pair is an arena; its components   *)
(*   BEAL_GAUSS_EXTEND_LABEL_INJ, _ARENA_EVAL, _INJ                          *)
(*                                    the label is injective; the evaluation *)
(*                                    of the arena is the renaming by the    *)
(*                                    label followed by h, and is injective  *)
(*   BEAL_GAUSS_EXTEND_EXTENDING      the arena is extending                 *)
(*   BEAL_GAUSS_EXISTS_EXTENDING      an extending arena exists              *)
(* (The names of this file have the component extend_: beal_gauss_arena is   *)
(* the validity predicate of an arena, of Beal/beal_gauss_system.ml.)        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Fields, arenas, beal_gauss_good, beal_gauss_extending:                  *)
(*   Beal/beal_gauss_system.ml, Beal/beal_gauss_lift.ml; polynomials,        *)
(*   beal_gauss_orthogonal: Beal/beal_gauss_generic.ml. The value of the     *)
(*   polynomial P at x is poly_evaluate ka P x; an absolute value is v with  *)
(*   absolute_value ka v; an ultrafilter is a net with lib_ultrafilter.      *)
(* - A field of fractions of a domain r is a map h:R->B with                 *)
(*   field_of_fractions (r,kb) h (Library/ringtheory.ml): kb is a field, h   *)
(*   a monomorphism and every element of kb a quotient. The ring of the      *)
(*   polynomials over ka in the variables nu is poly_ring ka nu.             *)
(* - A model along u is ph:I->B->A with rh_price_model kb (\i. ka) u ph      *)
(*   (Tensor/rh_price_limit.ml: the fraction field is the limit field, the   *)
(*   family of fields is constant).                                          *)
(* - The arena: the embedding is c |-> h (poly_const ka c), the variable     *)
(*   s n is h (poly_var ka (s,n)); beal_gauss_extend_label nu w j =          *)
(*   (w j, beal_gauss_arena_num nu j); renaming by the label is              *)
(*   tr_mv_polynomial_rename ka (beal_gauss_extend_label nu w)               *)
(*   (Tensor/tr_shared_mv_polynomial_sum.ml).                                *)
(* - BEAL_GAUSS_EXISTS_EXTENDING: the existential is over a ring kb on the   *)
(*   type of fraction_ring (poly_ring ka (:real#num)), (beal_garena)ring,    *)
(*   beal_garena = ((real#num->num)->A)#((real#num->num)->A)->bool.          *)
(* - BEAL_GAUSS_POLY_UPPER, _POLY_LOWER, BEAL_GAUSS_FRACTION_UPPER: the      *)
(*   index type I of the nets is a type variable outside the existential of  *)
(*   the bound b; the bounds are used at one index type                      *)
(*   (BEAL_GAUSS_EXTEND_LIMIT).                                              *)
(* - BEAL_GAUSS_MODEL_FRACTION: the evaluations are ring homomorphisms       *)
(*   EVENTUALLY (the index type of the generic points, U->A, is larger than  *)
(*   the set of the tuples of units).                                        *)
(* - Typing hypotheses: field ka, polynomials in the carrier of the          *)
(*   polynomial ring, elements in the carriers, FINITE nu, absolute_value    *)
(*   ka v; injectivity and equality of functions on the carriers.            *)
(* Inputs: Beal/beal_gauss_lift.ml, Beal/beal_gauss_limit.ml                 *)
(* (BEAL_GAUSS_PRICE_LIMIT), Beal/beal_gauss_interpolate.ml                  *)
(* (BEAL_GAUSS_ORTHOGONAL_INTERPOLATE; through it                            *)
(* Beal/beal_gauss_generic.ml: beal_gauss_orthogonal,                        *)
(* BEAL_GAUSS_ORTHOGONAL_EVAL at U = real#num, BEAL_GAUSS_ORTHOGONAL_COMAP   *)
(* with e = beal_gauss_extend_label nu w),                                   *)
(* Beal/beal_gauss_support_extend.ml (the model of a fraction field,         *)
(* renaming on a set; it loads Tensor/tr_shared_mv_polynomial_sum.ml).       *)
(* Used in Beal/beal_gauss_constant_tensors.ml                               *)
(* (BEAL_GAUSS_EXISTS_EXTENDING, then BEAL_GAUSS_CORE_OF_PRICES), and        *)
(* through it in Beal/beal_gauss_existence.ml: the arena field of every      *)
(* system built there has the type beal_garena.                              *)
(* Lemmas: BEAL_GAUSS_EXTEND_EVAL_EXPAND (BEAL_GAUSS_EXPAND for              *)
(* poly_evaluate, on the support of a polynomial), _EXTEND_LIM_CONGR (a      *)
(* limit of real prices along a net is not changed when the tensors are      *)
(* changed eventually at each index), _EXTEND_LIMIT (the first half of       *)
(* BEAL_GAUSS_EXTEND_EXTENDING: the bound g, and for every plane price the   *)
(* ultrafilter of generic points, the model of the fraction field and the    *)
(* limit price), _EXTEND_PM_CLAUSES.                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_lift.ml";;
needs "Beal/beal_gauss_limit.ml";;
needs "Beal/beal_gauss_interpolate.ml";;
needs "Beal/beal_gauss_support_extend.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A model of a ring composed with the passage to fractions.                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_MODEL_FRACTION = prove
 (`!(r:R ring) (ka:A ring) (kb:B ring) (h:R->B) (u:(I)net) (ev:I->R->A).
        field ka /\ field_of_fractions (r,kb) h /\ lib_ultrafilter u /\
        eventually (\i. ring_homomorphism (r,ka) (ev i)) u /\
        (!x. x IN ring_carrier r /\ ~(x = ring_0 r)
             ==> eventually (\i. ~(ev i x = ring_0 ka)) u)
        ==> ?ph:I->B->A.
              rh_price_model kb (\i. ka) u ph /\
              !x. x IN ring_carrier r
                  ==> eventually (\i. ph i (h x) = ev i x) u`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_GAUSS_SUPPORT_FRACTION_MODEL THEN
  ASM_REWRITE_TAC[rh_price_model] THEN
  SUBGOAL_THEN
   `!q. (!i. ring_homomorphism (r,ka) ((ev:I->R->A) i) ==> q i)
        ==> eventually q (u:(I)net)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Bounds for the absolute values of polynomials and fractions at            *)
(* orthogonal points.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_EXTEND_EVAL_EXPAND = prove
 (`!(ka:A ring) (nu:V->bool) P y.
        P IN ring_carrier (poly_ring ka nu) /\
        (!j. j IN nu ==> y j IN ring_carrier ka)
        ==> FINITE {m | ~(P m = ring_0 ka)} /\
            (!d. d IN {m | ~(P m = ring_0 ka)} ==> monomial nu d) /\
            poly_evaluate ka P y =
            ring_sum ka {m | ~(P m = ring_0 ka)}
                     (\d. ring_mul ka (beal_gauss_mon ka d y) (P d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIALS_FINITE];
    ASM_SMT_TAC[POLY_MONOMIALS];
    STRIP_TAC THEN REWRITE_TAC[poly_evaluate] THEN
    MP_TAC(ISPECL
     [`ka:A ring`; `ka:A ring`; `nu:V->bool`; `P:(V->num)->A`;
      `{m:V->num | ~((P:(V->num)->A) m = ring_0 ka)}`; `I:A->A`; `y:V->A`]
     BEAL_GAUSS_EXPAND) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM; IN_ELIM_THM]]);;

let BEAL_GAUSS_POLY_UPPER = prove
 (`!(ka:A ring) (nu:V->bool) w f P.
        field ka /\ P IN ring_carrier (poly_ring ka nu)
        ==> ?b. !v (u:(I)net) x.
                  absolute_value ka v /\
                  (!c. c IN ring_carrier ka ==> v c <= f c) /\
                  lib_ultrafilter u /\ beal_gauss_orthogonal ka nu v u x w
                  ==> eventually (\i. v (poly_evaluate ka P (x i)) <= b) u`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `sum {m:V->num | ~((P:(V->num)->A) m = ring_0 ka)}
        (\d. (exp (beal_gauss_wt d w) + &1) * f (P d))` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ABBREV_TAC `D = {m:V->num | ~((P:(V->num)->A) m = ring_0 ka)}` THEN
  SUBGOAL_THEN
   `FINITE (D:(V->num)->bool) /\ (!d. d IN D ==> monomial (nu:V->bool) d)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ka:A ring`; `nu:V->bool`; `P:(V->num)->A`;
                   `(\j. ring_0 ka):V->A`] BEAL_GAUSS_EXTEND_EVAL_EXPAND) THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i:I. (!j. j IN nu ==> (x:I->V->A) i j IN ring_carrier ka) /\
            (!d. d IN D
                 ==> v (beal_gauss_mon ka d (x i)) <=
                     exp (beal_gauss_wt d (w:V->real)) + &1)) u`
  MP_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AND] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_GAUSS_ORTHOGONAL_TYPED]; ALL_TAC] THEN
    ASM_CASES_TAC `D:(V->num)->bool = {}` THENL
     [ASM_REWRITE_TAC[NOT_IN_EMPTY; EVENTUALLY_TRUE]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`u:(I)net`;
      `\(d:V->num) (i:I). (v:A->real) (beal_gauss_mon ka d ((x:I->V->A) i)) <=
                          exp (beal_gauss_wt d (w:V->real)) + &1`;
      `D:(V->num)->bool`] EVENTUALLY_FORALL) THEN
    ASM_SMT_TAC[BEAL_GAUSS_ORTHOGONAL_MON_LIM; tendsto_real; REAL_LT_01;
      EVENTUALLY_MONO];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ka:A ring`; `nu:V->bool`; `P:(V->num)->A`;
                 `(x:I->V->A) i`] BEAL_GAUSS_EXTEND_EVAL_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum D (\d:V->num. (v:A->real)
        (ring_mul ka (beal_gauss_mon ka d ((x:I->V->A) i)) (P d)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ka:A ring`; `v:A->real`;
      `\d:V->num. ring_mul ka (beal_gauss_mon ka d ((x:I->V->A) i))
                              ((P:(V->num)->A) d)`;
      `D:(V->num)->bool`] ABSOLUTE_VALUE_RING_SUM) THEN
    ASM_SIMP_TAC[RING_MUL; BEAL_GAUSS_MON; POLY_MONOMIAL_IN_CARRIER];
    MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `d:V->num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; BEAL_GAUSS_MON;
      POLY_MONOMIAL_IN_CARRIER] THEN ASM_SMT_TAC[REAL_LE_MUL2;
      ABSOLUTE_VALUE_POS; BEAL_GAUSS_MON; POLY_MONOMIAL_IN_CARRIER]]);;

let BEAL_GAUSS_POLY_LOWER = prove
 (`!(ka:A ring) (nu:V->bool) w f P.
        field ka /\ P IN ring_carrier (poly_ring ka nu) /\ ~(P = poly_0 ka)
        ==> ?b. &0 < b /\
                !v (u:(I)net) x.
                  absolute_value ka v /\
                  (!c. c IN ring_carrier ka ==> v c <= f c) /\
                  lib_ultrafilter u /\ beal_gauss_orthogonal ka nu v u x w
                  ==> eventually (\i. b < v (poly_evaluate ka P (x i))) u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?d:V->num. ~((P:(V->num)->A) d = ring_0 ka)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; poly_0; poly_const];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:V->num. (P:(V->num)->A) t IN ring_carrier ka`
  ASSUME_TAC THENL [ASM_MESON_TAC[POLY_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `r = max (f (ring_inv ka ((P:(V->num)->A) d))) (&0) + &1` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `exp (beal_gauss_wt (d:V->num) w) * inv r` THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT; REAL_LT_INV_EQ] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `inv r < (v:A->real) ((P:(V->num)->A) d)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LINV; ABSOLUTE_VALUE_INV; RING_INV;
      ABSOLUTE_VALUE_POS_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ka:A ring`; `nu:V->bool`; `P:(V->num)->A`;
                 `(\j. ring_0 ka):V->A`] BEAL_GAUSS_EXTEND_EVAL_EXPAND) THEN
  ASM_SIMP_TAC[RING_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `nu:V->bool`; `v:A->real`; `u:(I)net`; `x:I->V->A`;
    `w:V->real`; `{m:V->num | ~((P:(V->num)->A) m = ring_0 ka)}`;
    `P:(V->num)->A`; `d:V->num`;
    `exp (beal_gauss_wt (d:V->num) w) * inv r`]
   BEAL_GAUSS_ORTHOGONAL_DOM) THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_EXP_POS_LT] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_GAUSS_ORTHOGONAL_TYPED) THEN
  ASM_SIMP_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SMT_TAC[BEAL_GAUSS_EXTEND_EVAL_EXPAND]);;

let BEAL_GAUSS_FRACTION_UPPER = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) (h:((V->num)->A)->B) w f y.
        field ka /\ field_of_fractions (poly_ring ka nu,kb) h /\
        y IN ring_carrier kb
        ==> ?b. !v (u:(I)net) x ph.
                  absolute_value ka v /\
                  (!c. c IN ring_carrier ka ==> v c <= f c) /\
                  lib_ultrafilter u /\ beal_gauss_orthogonal ka nu v u x w /\
                  rh_price_model kb (\i. ka) u ph /\
                  (!P. P IN ring_carrier (poly_ring ka nu)
                       ==> eventually
                            (\i. ph i (h P) = poly_evaluate ka P (x i)) u)
                  ==> eventually (\i. v (ph i y) <= b) u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS POLY_RING)] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(V->num)->A` (X_CHOOSE_THEN `Q:(V->num)->A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_POLY_UPPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
  MP_TAC(ISPECL [`ka:A ring`; `nu:V->bool`; `w:V->real`; `f:A->real`;
                 `Q:(V->num)->A`] BEAL_GAUSS_POLY_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b1 / c1` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price_model]) THEN
  SUBGOAL_THEN
   `eventually
     (\i:I. (v:A->real) (poly_evaluate ka (P:(V->num)->A) (x i)) <= b1 /\
            c1 < v (poly_evaluate ka (Q:(V->num)->A) (x i)) /\
            (ph:I->B->A) i (ring_mul kb ((h:((V->num)->A)->B) Q) y) =
            ring_mul ka (ph i (h Q)) (ph i y) /\
            ph i (h P) = poly_evaluate ka P (x i) /\
            ph i (h Q) = poly_evaluate ka Q (x i) /\
            ph i y IN ring_carrier ka) u`
  MP_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AND] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  ASM_SMT_TAC[ABSOLUTE_VALUE_MUL; POLY_EVALUATE; ABSOLUTE_VALUE_POS;
    REAL_LE_TRANS; REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The arena on a field of fractions of the polynomials in the variables     *)
(* R x N.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The log radius of the variable (s,n) is -s *)
let beal_gauss_extend_radius = new_definition
 `beal_gauss_extend_radius (j:real#num) = --(FST j)`;;

let beal_gauss_extend_arena = new_definition
 `beal_gauss_extend_arena (ka:A ring) (h:((real#num->num)->A)->B) =
    ((\c. h (poly_const ka c)),(\s n. h (poly_var ka (s,n))))`;;

(* The components *)
let BEAL_GAUSS_EXTEND_ARENA_CLAUSES = prove
 (`(!(ka:A ring) (h:((real#num->num)->A)->B) c.
        beal_gauss_arena_emb (beal_gauss_extend_arena ka h) c =
        h (poly_const ka c)) /\
   (!(ka:A ring) (h:((real#num->num)->A)->B) s n.
        beal_gauss_arena_var (beal_gauss_extend_arena ka h) s n =
        h (poly_var ka (s,n)))`,
  REWRITE_TAC[beal_gauss_extend_arena; beal_gauss_arena_emb;
              beal_gauss_arena_var]);;

(* The pair is an arena *)
let BEAL_GAUSS_EXTEND_ARENA = prove
 (`!(ka:A ring) (kb:B ring) h.
        field ka /\ field_of_fractions (poly_ring ka (:real#num),kb) h
        ==> beal_gauss_arena ka kb (beal_gauss_extend_arena ka h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[beal_gauss_arena; beal_gauss_extend_arena;
                  beal_gauss_arena_emb; beal_gauss_arena_var] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST; o_DEF];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; POLY_VAR]]);;

(* The variable of the arena that stands for j *)
let beal_gauss_extend_label = new_definition
 `beal_gauss_extend_label (nu:V->bool) (w:V->real) (j:V) =
    (w j,beal_gauss_arena_num nu j)`;;

let BEAL_GAUSS_EXTEND_LABEL_INJ = prove
 (`!(nu:V->bool) w j j'.
        FINITE nu /\ j IN nu /\ j' IN nu /\
        beal_gauss_extend_label nu w j = beal_gauss_extend_label nu w j'
        ==> j = j'`,
  ASM_SMT_TAC[beal_gauss_extend_label; BEAL_GAUSS_ARENA_NUM]);;

let BEAL_GAUSS_EXTEND_ARENA_EVAL = prove
 (`!(ka:A ring) (kb:B ring) h (nu:V->bool) w P.
        field ka /\
        ring_homomorphism (poly_ring ka (:real#num),kb) h /\
        FINITE nu /\ P IN ring_carrier (poly_ring ka nu)
        ==> beal_gauss_arena_eval ka kb nu (beal_gauss_extend_arena ka h) w
                                  P =
            h (tr_mv_polynomial_rename ka (beal_gauss_extend_label nu w) P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_arena_eval] THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `kb:B ring`; `nu:V->bool`;
    `beal_gauss_arena_emb
       (beal_gauss_extend_arena (ka:A ring) (h:((real#num->num)->A)->B))`;
    `beal_gauss_arena_x (nu:V->bool)
       (beal_gauss_extend_arena (ka:A ring) (h:((real#num->num)->A)->B))
       (w:V->real)`;
    `\p:(V->num)->A. (h:((real#num->num)->A)->B)
        (tr_mv_polynomial_rename ka (beal_gauss_extend_label nu w) p)`;
    `P:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_gauss_extend_arena; beal_gauss_arena_emb;
     RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST; o_DEF];
    MP_TAC(ISPECL
     [`poly_ring (ka:A ring) (nu:V->bool)`;
      `poly_ring (ka:A ring) (:real#num)`; `kb:B ring`;
      `tr_mv_polynomial_rename (ka:A ring)
         (beal_gauss_extend_label (nu:V->bool) w)`;
      `h:((real#num->num)->A)->B`] RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM; o_DEF];
    SIMP_TAC[TR_MV_POLYNOMIAL_RENAME_CONST;
             BEAL_GAUSS_EXTEND_ARENA_CLAUSES];
    REWRITE_TAC[TR_MV_POLYNOMIAL_RENAME_VAR; beal_gauss_arena_x;
                BEAL_GAUSS_EXTEND_ARENA_CLAUSES; beal_gauss_extend_label]]);;

let BEAL_GAUSS_EXTEND_INJ = prove
 (`!(ka:A ring) (kb:B ring) h (nu:V->bool) w f g.
        field ka /\ field_of_fractions (poly_ring ka (:real#num),kb) h /\
        FINITE nu /\
        f IN ring_carrier (poly_ring ka nu) /\
        g IN ring_carrier (poly_ring ka nu) /\
        beal_gauss_arena_eval ka kb nu (beal_gauss_extend_arena ka h) w f =
        beal_gauss_arena_eval ka kb nu (beal_gauss_extend_arena ka h) w g
        ==> f = g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MATCH_MP_TAC(ISPECL [`ka:A ring`; `nu:V->bool`;
                       `beal_gauss_extend_label (nu:V->bool) w`]
    BEAL_GAUSS_SUPPORT_RENAME_INJ) THEN
  ASM_SMT_TAC[BEAL_GAUSS_EXTEND_LABEL_INJ; TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM;
    RING_HOMOMORPHISM_IN_CARRIER; BEAL_GAUSS_EXTEND_ARENA_EVAL]);;

let BEAL_GAUSS_EXTEND_LIM_CONGR = prove
 (`!(ka:A ring) v (P:plane_price) (u:(I)net) L
    (U:I->idx->A) (U':I->idx->A) l.
        rh_flex_price ka v P /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> eventually
                  (\i. U i x = U' i x /\ U' i x IN ring_carrier ka) u) /\
        ((\i. rh_flex_price_real P L (U i)) ---> l) u
        ==> ((\i. rh_flex_price_real P L (U' i)) ---> l) u`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\i:I. rh_flex_price_real (P:plane_price) L ((U:I->idx->A) i)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `eventually
     (\i:I. !x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
                ==> (U:I->idx->A) i x = U' i x /\
                    U' i x IN ring_carrier ka) u`
  MP_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_LIMIT_FORALL; TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; rh_flex_price_real;
    RH_FLEX_PRICE_CONGR]);;

let BEAL_GAUSS_EXTEND_LIMIT = prove
 (`!(ka:A ring) (kb:B ring) h f.
        field ka /\ field_of_fractions (poly_ring ka (:real#num),kb) h
        ==> ?g:B->real.
              !v P. rh_plane_price ka v P /\
                    (!x. x IN ring_carrier ka ==> v x <= f x) /\
                    (!y e. &0 < e
                           ==> ?x. ring_unit ka x /\ abs (log (v x) - y) < e)
                    ==> ?(u:((real#num)->A)net) ph z Q.
                          lib_ultrafilter u /\
                          eventually (\i. !j. i j IN ring_carrier ka) u /\
                          beal_gauss_orthogonal ka (:real#num) v u (\i. i)
                                                beal_gauss_extend_radius /\
                          rh_price_model kb (\i. ka) u ph /\
                          (!R. R IN ring_carrier (poly_ring ka (:real#num))
                               ==> eventually
                                    (\i. ph i (h R) = poly_evaluate ka R i)
                                    u) /\
                          rh_plane_price kb z Q /\
                          (!y. y IN ring_carrier kb
                               ==> ((\i. v (ph i y)) ---> z y) u) /\
                          (!y. y IN ring_carrier kb ==> z y <= g y) /\
                          (!L U. (!x. x IN tr_tensor_layout_fmt L
                                      ==> U x IN ring_carrier kb)
                                 ==> ((\i. rh_flex_price_real P L
                                             (\x. ph i (U x))) --->
                                      rh_flex_price_real Q L U) u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (GEN `y:B` (ISPECL
   [`ka:A ring`; `kb:B ring`; `(:real#num)`; `h:((real#num->num)->A)->B`;
    `beal_gauss_extend_radius`; `f:A->real`; `y:B`]
   (INST_TYPE [`:(real#num)->A`,`:I`] BEAL_GAUSS_FRACTION_UPPER)))) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:B->real` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PLANE_PRICE_SETTING) THEN
  MP_TAC(ISPECL [`ka:A ring`; `v:A->real`;
                 `beal_gauss_extend_radius`] BEAL_GAUSS_ORTHOGONAL_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((real#num)->A)net` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `eventually (\i:(real#num)->A. !j. i j IN ring_carrier ka) u`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (ka:A ring) (:real#num)`; `ka:A ring`; `kb:B ring`;
    `h:((real#num->num)->A)->B`; `u:((real#num)->A)net`;
    `\(i:(real#num)->A) (R:(real#num->num)->A). poly_evaluate ka R i`]
   BEAL_GAUSS_MODEL_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `eventually (\i:(real#num)->A. !j. i j IN ring_carrier (ka:A ring))
                   u` THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVALUATE; SUBSET; FORALL_IN_IMAGE];
      REWRITE_TAC[el 1 (CONJUNCTS POLY_RING)] THEN
      X_GEN_TAC `R:(real#num->num)->A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`ka:A ring`; `(:real#num)`; `beal_gauss_extend_radius`; `f:A->real`;
        `R:(real#num->num)->A`]
       (INST_TYPE [`:(real#num)->A`,`:I`] BEAL_GAUSS_POLY_LOWER)) THEN
      ASM_SMT_TAC[EVENTUALLY_MONO; ABSOLUTE_VALUE_0]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:((real#num)->A)->B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier kb
        ==> eventually
             (\i:(real#num)->A. (v:A->real) ((ph:((real#num)->A)->B->A) i y) <=
                                (g:B->real) y) u`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:B ring`; `\i:(real#num)->A. (ka:A ring)`; `u:((real#num)->A)net`;
    `ph:((real#num)->A)->B->A`; `\i:(real#num)->A. (v:A->real)`;
    `tr_tensor_flat_width`; `\i:(real#num)->A. (P:plane_price)`]
   BEAL_GAUSS_PRICE_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B->real` (X_CHOOSE_THEN
   `Q:plane_price_b` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`u:((real#num)->A)net`; `ph:((real#num)->A)->B->A`; `z:B->real`;
    `Q:plane_price_b`] THEN
  ASM_REWRITE_TAC[rh_plane_price] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REALLIM_UBOUND; lib_ultrafilter];
    REPEAT STRIP_TAC THEN REWRITE_TAC[tendsto_real_def] THEN
    MP_TAC(ISPECL
     [`kb:B ring`; `\i:(real#num)->A. (ka:A ring)`; `u:((real#num)->A)net`;
      `ph:((real#num)->A)->B->A`; `\i:(real#num)->A. (v:A->real)`;
      `z:B->real`; `\i:(real#num)->A. (P:plane_price)`;
      `Q:plane_price_b`; `L:(real^2)layout`;
      `U:idx->B`] RH_PRICE_CONVERGES_REAL) THEN
    ASM_SMT_TAC[RH_PRICE_FLEX_PRICE]]);;

let BEAL_GAUSS_EXTEND_PM_CLAUSES = prove
 (`!(kb:B ring) v Q.
        beal_cone_pm_ring (kb,v,Q) = kb /\
        beal_cone_pm_av (kb,v,Q) = v /\
        beal_cone_pm_price (kb,v,Q) = Q`,
  REWRITE_TAC[beal_cone_pm_ring; beal_cone_pm_av; beal_cone_pm_price]);;

let BEAL_GAUSS_EXTEND_EXTENDING = prove
 (`!(ka:A ring) (kb:B ring) h.
        field ka /\ field_of_fractions (poly_ring ka (:real#num),kb) h
        ==> beal_gauss_extending ka kb (beal_gauss_extend_arena ka h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_extending] THEN
  X_GEN_TAC `f:A->real` THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_EXTEND_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:B->real` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PLANE_PRICE_SETTING) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->real`; `P:plane_price`]) THEN
  ASM_REWRITE_TAC[] THEN
  INTRO_TAC "@u ph z Q. ultra typ orth mod ev plane av bound lim" THEN
  USE_THEN "ultra" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [lib_ultrafilter]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  SUBGOAL_THEN
   `!s n. (z:B->real) ((h:((real#num->num)->A)->B) (poly_var ka (s,n))) =
          exp (--s)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC(ISPEC `u:((real#num)->A)net` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\i:(real#num)->A. (v:A->real) (i (s:real,n:num))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
      EXISTS_TAC
       `\i:(real#num)->A. (v:A->real)
          ((ph:((real#num)->A)->B->A) i
             ((h:((real#num->num)->A)->B) (poly_var ka (s,n))))` THEN
      ASM_SIMP_TAC[POLY_VAR; IN_UNIV] THEN
      USE_THEN "ev" (MP_TAC o SPEC `poly_var (ka:A ring) (s:real,n:num)`) THEN
      USE_THEN "typ" MP_TAC THEN
      REWRITE_TAC[POLY_VAR; IN_UNIV; IMP_IMP; GSYM EVENTUALLY_AND] THEN
      ASM_SMT_TAC[EVENTUALLY_MONO; POLY_EVALUATE_VAR];
      ASM_SMT_TAC[BEAL_GAUSS_ORTHOGONAL_VARIABLE_LIM;
        beal_gauss_extend_radius]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier ka
        ==> eventually
             (\i:(real#num)->A.
                 (ph:((real#num)->A)->B->A) i
                   ((h:((real#num->num)->A)->B) (poly_const ka y)) = y) u`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    REMOVE_THEN "ev" (MP_TAC o SPEC
      `poly_const (ka:A ring) y:(real#num->num)->A`) THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_EVALUATE_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L TT. (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier ka)
           ==> rh_flex_price_real (Q:plane_price_b) L
                 (\x. (h:((real#num->num)->A)->B) (poly_const ka (TT x))) =
               rh_flex_price_real
                 (P:plane_price) L TT` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(ISPEC `u:((real#num)->A)net` REALLIM_UNIQUE) THEN
    EXISTS_TAC
     `\i:(real#num)->A. rh_flex_price_real (P:plane_price) L (TT:idx->A)` THEN
    ASM_REWRITE_TAC[REALLIM_CONST] THEN
    MATCH_MP_TAC BEAL_GAUSS_EXTEND_LIM_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`ka:A ring`; `v:A->real`;
      `\(i:(real#num)->A) (x:idx).
          (ph:((real#num)->A)->B->A) i
            ((h:((real#num->num)->A)->B) (poly_const ka ((TT:idx->A) x)))`] THEN
    ASM_SIMP_TAC[POLY_CONST];
    ALL_TAC] THEN
  EXISTS_TAC `(kb:B ring,z:B->real, Q:plane_price_b)` THEN
  ASM_SIMP_TAC[BEAL_GAUSS_EXTEND_PM_CLAUSES; beal_cone_price_model;
               BEAL_GAUSS_EXTEND_ARENA_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    EXISTS_TAC
     `(h:((real#num->num)->A)->B) (poly_var ka (--log x,0))` THEN
    ASM_SIMP_TAC[POLY_VAR; IN_UNIV; REAL_NEG_NEG; EXP_LOG];
    ALL_TAC;
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `u:((real#num)->A)net` REALLIM_UNIQUE) THEN
    EXISTS_TAC
     `\i:(real#num)->A. (v:A->real)
        ((ph:((real#num)->A)->B->A) i
           ((h:((real#num->num)->A)->B) (poly_const ka x)))` THEN
    ASM_SMT_TAC[POLY_CONST; REALLIM_EVENTUALLY; EVENTUALLY_MONO]] THEN
  ASM_REWRITE_TAC[beal_gauss_good; BEAL_GAUSS_EXTEND_PM_CLAUSES;
    beal_gauss_arena_generic; BEAL_GAUSS_EXTEND_ARENA_CLAUSES] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_EXTEND_INJ];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> tr_mv_polynomial_rename ka (beal_gauss_extend_label nu w)
              ((P':idx->(idx->num)->A) x) IN
            ring_carrier (poly_ring ka (:real#num))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (ka:A ring) (nu:idx->bool)` THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `(:real#num)`; `nu:idx->bool`; `v:A->real`;
    `u:((real#num)->A)net`; `\i:(real#num)->A. i`;
    `beal_gauss_extend_radius`; `beal_gauss_extend_label (nu:idx->bool) w`]
   BEAL_GAUSS_ORTHOGONAL_COMAP) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_EXTEND_LABEL_INJ]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`P:plane_price`; `L:(real^2)layout`;
    `s:real^2->bool`; `P':idx->(idx->num)->A`; `D:(idx->num)->bool`;
    `d:idx->num`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_GAUSS_ORTHOGONAL_INTERPOLATE)) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o SPEC
   `rh_flex_price_real (Q:plane_price_b) L
      (\x. beal_gauss_arena_eval ka (kb:B ring) nu
             (beal_gauss_extend_arena ka (h:((real#num->num)->A)->B)) w
             ((P':idx->(idx->num)->A) x))`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_GAUSS_EXTEND_LIM_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`ka:A ring`; `v:A->real`;
      `\(i:(real#num)->A) (x:idx).
          (ph:((real#num)->A)->B->A) i
            (beal_gauss_arena_eval ka (kb:B ring) nu
               (beal_gauss_extend_arena ka (h:((real#num->num)->A)->B)) w
               ((P':idx->(idx->num)->A) x))`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[BEAL_GAUSS_EXTEND_ARENA_EVAL; POLY_EVALUATE] THEN
      REMOVE_THEN "ev" (MP_TAC o SPEC
       `tr_mv_polynomial_rename (ka:A ring)
          (beal_gauss_extend_label (nu:idx->bool) w)
          ((P':idx->(idx->num)->A) x)`) THEN
      REMOVE_THEN "typ" MP_TAC THEN
      ASM_SIMP_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      X_GEN_TAC `i:(real#num)->A` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_GAUSS_SUPPORT_EVAL_RENAME THEN
      EXISTS_TAC `nu:idx->bool` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[BEAL_GAUSS_EXTEND_ARENA_EVAL]];
    REWRITE_TAC[beal_gauss_extend_radius; beal_gauss_extend_label;
      BEAL_GAUSS_WT_NEG] THEN
    ASM_SMT_TAC[beal_gauss_coeff; POLY_MONOMIAL_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The existence of an extending arena.                                      *)
(* ------------------------------------------------------------------------- *)

(* The type of the arena field: that of                                      *)
(* fraction_ring (poly_ring ka (:real#num))                                  *)
new_type_abbrev("beal_garena",
 `:((real#num->num)->A)#((real#num->num)->A)->bool`);;

let BEAL_GAUSS_EXISTS_EXTENDING = prove
 (`!ka:A ring.
        field ka /\ ring_char ka = 0
        ==> ?(kb:(beal_garena)ring)
             (a:(A->beal_garena)#(real->num->beal_garena)).
              field kb /\ ring_char kb = 0 /\ beal_gauss_arena ka kb a /\
              beal_gauss_extending ka kb a`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `fraction_ring (poly_ring (ka:A ring) (:real#num))` THEN
  ASM_SMT_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; INTEGRAL_DOMAIN_POLY_RING;
    FIELD_IMP_INTEGRAL_DOMAIN; BEAL_GAUSS_EXTEND_ARENA;
    BEAL_GAUSS_EXTEND_EXTENDING; field_of_fractions; RING_CHAR_MONOMORPHIC_IMAGE;
    RING_CHAR_POLY_RING]);;

type_invention_error := false;;
