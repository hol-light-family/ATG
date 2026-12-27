(* ========================================================================= *)
(* Square-zero Taylor expansion and Newton roots, and                        *)
(* FINITE_SEPARABLE_EXTENSION_FORMALLY_SMOOTH (a finite separable field      *)
(* extension is formally smooth).                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 22 theorems of this file are kept.   *)

needs "FLT/formalsmooth.ml";;

let hochschilddiscr_saved_interface = !the_interface;;
prioritize_real();;

let SQUARE_ZERO_POLY_EXTEND_TAYLOR = prove
 (`!(k:A ring) (b:C ring) (gb:A->C) (y:C) (e:C) p.
        ring_homomorphism(k,b) gb /\ y IN ring_carrier b /\
        e IN ring_carrier b /\ ring_mul b e e = ring_0 b /\
        p IN ring_carrier(poly_ring k (:1))
        ==> poly_extend (k,b) gb (\v. ring_add b y e) p =
            ring_add b (poly_extend (k,b) gb (\v. y) p)
                       (ring_mul b (poly_extend (k,b) gb (\v. y)
                                     (poly_deriv k p)) e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries k (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:C ring`; `(gb:A->C) o (p:(1->num)->A)`; `y:C`; `e:C`]
    POLY_EVALUATE_TAYLOR) THEN
  ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; IN_RING_POLYNOMIAL_CARRIER_COMPOSE;
               POLY_DERIV_HOMOMORPHIC_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_ADD; RING_MUL;
               POLY_EVALUATE]);;
let SQUARE_ZERO_NEWTON_ROOT = prove
 (`!(k:A ring) (b:C ring) (s:B ring) (gb:A->C) (p:C->B) f y0.
        ring_homomorphism(k,b) gb /\ ring_epimorphism(b,s) p /\
        (!x y. x IN ring_kernel(b,s) p /\ y IN ring_kernel(b,s) p
               ==> ring_mul b x y = ring_0 b) /\
        f IN ring_carrier(poly_ring k (:1)) /\ y0 IN ring_carrier b /\
        p(poly_extend (k,b) gb (\v. y0) f) = ring_0 s /\
        ring_unit s (p(poly_extend (k,b) gb (\v. y0) (poly_deriv k f)))
        ==> ?y. y IN ring_carrier b /\ p y = p y0 /\
                poly_extend (k,b) gb (\v. y) f = ring_0 b`,
REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN `!x:C. x IN ring_carrier b ==> (p:C->B) x IN ring_carrier s`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring (k:A ring) (:1))
        ==> poly_extend (k,b) (gb:A->C) (\v:1. y0) q IN ring_carrier b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `a = poly_extend (k,b) (gb:A->C) (\v:1. y0) f` THEN
  ABBREV_TAC `d = poly_extend (k,b) (gb:A->C) (\v:1. y0) (poly_deriv k f)` THEN
  SUBGOAL_THEN `(a:C) IN ring_carrier b /\ (d:C) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "d"] THEN ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit b (d:C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_SQUARE_ZERO_LIFT];
    ALL_TAC] THEN
  ABBREV_TAC `e = ring_neg b (ring_mul b (a:C) (ring_inv b d))` THEN
  SUBGOAL_THEN `(e:C) IN ring_carrier b /\ (p:C->B) e = ring_0 s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_MUL; RING_NEG;
     RING_MUL; RING_INV; RING_MUL_LZERO; RING_NEG_0];
    ALL_TAC] THEN
  EXISTS_TAC `ring_add b y0 (e:C)` THEN ASM_SIMP_TAC[RING_ADD] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul b (e:C) e = ring_0 b` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SQUARE_ZERO_POLY_EXTEND_TAYLOR] THEN
  MP_TAC(ISPECL [`b:C ring`; `d:C`] RING_MUL_RINV) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "e" THEN W(fun (_,w) -> MATCH_MP_TAC(RING_RULE w)) THEN
  ASM_SIMP_TAC[RING_INV]);;

let SEPARABLE_GENERATOR_SQUARE_ZERO_SECTION = prove
 (`!(h:A->B) k l (b:C ring) p gb a.
        field_extension (k,l) h /\
        subring_generated l (a INSERT IMAGE h (ring_carrier k)) = l /\
        algebraic_over (k,l) h a /\ separable_element (k,l) h a /\
        ring_epimorphism (b,l) p /\
        (!x y. x IN ring_kernel (b,l) p /\ y IN ring_kernel (b,l) p
               ==> ring_mul b x y = ring_0 b) /\
        ring_homomorphism (k,b) gb /\
        (!c. c IN ring_carrier k ==> p (gb c) = h c)
        ==> ?v. ring_homomorphism (l,b) v /\
                (!c. c IN ring_carrier k ==> v (h c) = gb c) /\
                (!x. x IN ring_carrier l ==> p (v x) = x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_over]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN `!x:C. x IN ring_carrier b ==> (p:C->B) x IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y q. y IN ring_carrier b /\ q IN ring_carrier(poly_ring k (:1))
          ==> (p:C->B) (poly_extend (k,b) (gb:A->C) (\v:1. y) q) =
              poly_extend (k,l) (h:A->B) (\v:1. p y) q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`;
                   `\v:1. (p:C->B) y`;
                   `(p:C->B) o poly_extend (k,b) (gb:A->C) (\v:1. y)`;
                   `q:(1->num)->A`] POLY_EXTEND_UNIQUE) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `b:C ring` THEN ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[separable_element]) THEN
  ABBREV_TAC `f = minimal_polynomial (k,l) (h:A->B) a` THEN
  SUBGOAL_THEN `f IN ring_carrier(poly_ring (k:A ring) (:1)) /\
                poly_extend (k,l) (h:A->B) (\v:1. a) f = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MINIMAL_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_extend (k,l) (h:A->B) (\v:1. a) (poly_deriv k f) = ring_0 l)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!q. poly_extend (k,l) (h:A->B) (\v:1. a) q = poly_eval l (h o q) a`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; poly_eval]; ALL_TAC] THEN
    MATCH_MP_TAC POLY_SEPARABLE_ROOT_DERIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?y0:C. y0 IN ring_carrier b /\ (p:C->B) y0 = a`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:C ring`; `l:B ring`; `gb:A->C`; `p:C->B`;
                 `f:(1->num)->A`; `y0:C`] SQUARE_ZERO_NEWTON_ROOT) THEN
  ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER; FIELD_UNIT; POLY_EXTEND] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k (:1),b)
      (poly_extend (k,b) (gb:A->C) (\v:1. y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`; `b:C ring`;
                 `poly_extend (k,l) (h:A->B) (\v:1. a)`;
                 `poly_extend (k,b) (gb:A->C) (\v:1. y)`]
         RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ring_epimorphism; RING_HOMOMORPHISM_POLY_EXTEND;
                 IMAGE_POLY_EXTEND_1] THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:B`;
                   `q:(1->num)->A`] MINIMAL_POLYNOMIAL_DIVIDES) THEN
    ASM_SMT_TAC[ring_divides; RING_HOMOMORPHISM_MUL; RING_MUL_LZERO;
      POLY_EXTEND];
    DISCH_THEN(X_CHOOSE_THEN `v:B->C` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `v:B->C` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(h:A->B) c = poly_extend (k,l) h (\v:1. a) (poly_const k c)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[POLY_EXTEND_CONST]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_EXTEND_CONST];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?q. q IN ring_carrier(poly_ring k (:1)) /\
          x = poly_extend (k,l) (h:A->B) (\v:1. a) q`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:B`]
        IMAGE_POLY_EXTEND_1) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ASM_SIMP_TAC[]]]);;
let FINITE_SEPARABLE_EXTENSION_FORMALLY_SMOOTH = prove
 (`!(h:A->B) k l.
        finite_extension (k,l) h /\ separable_extension (k,l) h
        ==> formally_smooth_algebra (k,l) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [separable_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(SPEC_ALL PRIMITIVE_ELEMENT_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORMALLY_SMOOTH_ALGEBRA_EQ_SECTIONS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SEPARABLE_GENERATOR_SQUARE_ZERO_SECTION THEN
    EXISTS_TAC `a:B` THEN ASM_SIMP_TAC[]]);;

the_interface := hochschilddiscr_saved_interface;;
