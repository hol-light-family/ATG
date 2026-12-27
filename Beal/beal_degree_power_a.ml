(* ========================================================================= *)
(* First part of Beal/beal_degree_power.ml: scalars of prescribed absolute   *)
(* value in a price model (beal_cone_pm_scl), multiplication by integral     *)
(* scalars in a module of observations (BEAL_CONE_PM_SHRINK,                 *)
(* _SHRINK_SCL), the monic reduction of powers (BEAL_CONE_PM_POW_SPAN,       *)
(* _POW_MEM), legs closed under multiplication (beal_cone_leg_closed) with   *)
(* their subring, and the tap leg; with the finite sums of legs. The second  *)
(* part (the series leg and the power leg) is Beal/beal_degree_power.ml,     *)
(* which needs this file; other files need that one. Its header has the      *)
(* table of the constants, the encoding and the notes on the statements, for *)
(* both parts.                                                               *)
(*                                                                           *)
(* Constants defined here:                                                   *)
(*   beal_cone_pm_scl L t                a scalar of absolute value exp(-t)  *)
(*   beal_cone_leg_submodule L X M       M is a module of observations       *)
(*   beal_cone_leg_closed L X M          M is closed under multiplication    *)
(*   beal_cone_leg_monoid L X            the monoid of the legs              *)
(*   beal_cone_leg_sum L X s A           the sum of the legs A i, i in s     *)
(*   beal_cone_leg_closed_subring L X M  the subring of a closed leg         *)
(*                                                                           *)
(* Inputs: Beal/beal_cone_leg.ml (legs, spans, generating families, the tap  *)
(* leg, the monoid laws); Beal/beal_cone_price_model.ml (through it);        *)
(* Beal/beal_cone_support.ml (beal_cone_csum); Library/ringtheory.ml         *)
(* (product_ring, subring_generated) through the prelude.                    *)
(* BEAL_CONE_PM_POW_SPAN: the proof has no polynomials: induction on the     *)
(* finite set X and on the exponent. For X = y INSERT X', the combination h  *)
(* of the powers below CARD X' that expresses f^i on X'                      *)
(* (BEAL_CONE_PM_POW_SPAN_EXTEND carries it to X) gives                      *)
(* f^(i+1) = f h + f y f^i - f y h on X, since (f - f y)(f^i - h) vanishes   *)
(* there, and f h is a combination of the powers below CARD X                *)
(* (BEAL_CONE_PM_POW_SPAN_MUL).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 47 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_support.ml";;
needs "Beal/beal_cone_leg.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Scalars with specified valuation.                                         *)
(* ------------------------------------------------------------------------- *)

let beal_cone_pm_scl = new_definition
 `beal_cone_pm_scl (L:beal_pm) (t:real) =
    if t = &0 then ring_1 (beal_cone_pm_ring L)
    else @a. a IN ring_carrier (beal_cone_pm_ring L) /\
             beal_cone_pm_av L a = exp(--t)`;;

(* Typing of beal_cone_pm_scl *)
let BEAL_CONE_PM_SCL = prove
 (`!(L:beal_pm) t.
        beal_cone_price_model L
        ==> beal_cone_pm_scl L t IN ring_carrier (beal_cone_pm_ring L)`,
  ASM_SMT_TAC[beal_cone_pm_scl; RING_1; BEAL_CONE_PM_ONTO; REAL_EXP_POS_LT]);;

let BEAL_CONE_PM_SCL_ZERO = prove
 (`!L:beal_pm. beal_cone_pm_scl L (&0) = ring_1 (beal_cone_pm_ring L)`,
  REWRITE_TAC[beal_cone_pm_scl]);;

let BEAL_CONE_PM_AV_SCL = prove
 (`!(L:beal_pm) t.
        beal_cone_price_model L
        ==> beal_cone_pm_av L (beal_cone_pm_scl L t) = exp(--t)`,
  ASM_SMT_TAC[beal_cone_pm_scl; REAL_EXP_0; ABSOLUTE_VALUE_1;
    BEAL_CONE_PM_ULTRA; BEAL_CONE_PM_FIELD; field; nonarchimedean_absolute_value;
    BEAL_CONE_PM_ONTO; REAL_EXP_POS_LT]);;

let BEAL_CONE_PM_SCL_NE_ZERO = prove
 (`!(L:beal_pm) t.
        beal_cone_price_model L
        ==> ~(beal_cone_pm_scl L t = ring_0 (beal_cone_pm_ring L))`,
  ASM_SMT_TAC[BEAL_CONE_PM_AV_SCL; BEAL_CONE_PM_ULTRA;
    nonarchimedean_absolute_value; ABSOLUTE_VALUE_0; REAL_EXP_POS_LT]);;

let BEAL_CONE_PM_SCL_MEM_INT = prove
 (`!(L:beal_pm) t.
        beal_cone_price_model L
        ==> (beal_cone_pm_scl L t IN beal_cone_pm_int L <=> &0 <= t)`,
  ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT; BEAL_CONE_PM_SCL; BEAL_CONE_PM_AV_SCL;
    REAL_EXP_0; REAL_EXP_MONO_LE]);;

(* ------------------------------------------------------------------------- *)
(* Congruence of spans and of generating families in the observations.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_LEG_SPAN_AGREE = prove
 (`!(L:beal_pm) X S S'.
        (!f. f IN S ==> ?g. g IN S' /\ !x. x IN X ==> f x = g x) /\
        (!g. g IN S' ==> ?f. f IN S /\ !x. x IN X ==> g x = f x)
        ==> beal_cone_leg_span L X S = beal_cone_leg_span L X S'`,
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_AGREE]);;

let BEAL_CONE_LEG_GEN_CONGR = prove
 (`!(L:beal_pm) X M (J:B->bool) f f'.
        beal_cone_leg_gen L X M J f /\
        (!i x. i IN J /\ x IN X ==> f' i x = f i x)
        ==> beal_cone_leg_gen L X M J f'`,
  ASM_SMT_TAC[beal_cone_leg_gen; BEAL_CONE_LEG_SPAN_AGREE]);;

(* ------------------------------------------------------------------------- *)
(* Modules of observations over the integers of the price model.             *)
(* ------------------------------------------------------------------------- *)

let beal_cone_leg_submodule = new_definition
 `beal_cone_leg_submodule (L:beal_pm) (X:idx->bool) (M:beal_leg) <=>
    (!f x. f IN M /\ x IN X ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
    (!f g. f IN M /\ (!x. x IN X ==> g x = f x) ==> g IN M) /\
    (\x. ring_0 (beal_cone_pm_ring L)) IN M /\
    (!f g. f IN M /\ g IN M
           ==> (\x. ring_add (beal_cone_pm_ring L) (f x) (g x)) IN M) /\
    (!a f. a IN beal_cone_pm_int L /\ f IN M
           ==> (\x. ring_mul (beal_cone_pm_ring L) a (f x)) IN M)`;;

(* The space of a leg is a submodule *)
let BEAL_CONE_LEG_SUBMODULE = prove
 (`!(L:beal_pm) X M.
        beal_cone_price_model L /\ beal_cone_leg L X M
        ==> beal_cone_leg_submodule L X M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_leg] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ty") (CONJUNCTS_THEN2 (LABEL_TAC "sat")
     (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "smul")
       (CONJUNCTS_THEN2 (LABEL_TAC "one") (K ALL_TAC))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  ASM_REWRITE_TAC[beal_cone_leg_submodule] THEN
  USE_THEN "sat" MATCH_MP_TAC THEN
  EXISTS_TAC
   `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
              (ring_0 (beal_cone_pm_ring L)) (ring_1 (beal_cone_pm_ring L))` THEN
  ASM_SMT_TAC[RING_MUL_LZERO]);;

(* A span of typed observations is a submodule *)
let BEAL_CONE_LEG_SUBMODULE_SPAN = prove
 (`!(L:beal_pm) X S.
        (!f x. f IN S /\ x IN X
               ==> f x IN ring_carrier (beal_cone_pm_ring L))
        ==> beal_cone_leg_submodule L X (beal_cone_leg_span L X S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cone_leg_submodule; beal_cone_leg_span; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN ASM_SMT_TAC[RING_0; RING_ADD;
      RING_MUL; BEAL_CONE_PM_MEM_INT];
    MESON_TAC[BEAL_CONE_LEG_SPANS_CONGR];
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_ZERO THEN REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ADD];
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_SMUL]]);;

let BEAL_CONE_LEG_SPAN_MINIMAL = prove
 (`!(L:beal_pm) X M S.
        beal_cone_leg_submodule L X M /\ S SUBSET M
        ==> beal_cone_leg_span L X S SUBSET M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_leg_submodule] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "ty") (CONJUNCTS_THEN2 (LABEL_TAC "sat")
     (CONJUNCTS_THEN2 (LABEL_TAC "zero") (CONJUNCTS_THEN2 (LABEL_TAC "add")
       (LABEL_TAC "smul"))))) ASSUME_TAC) THEN
  REWRITE_TAC[SUBSET; beal_cone_leg_span; IN_ELIM_THM] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:idx->A`; `h:idx->A`] THEN
    ASM_SMT_TAC[]]);;

let BEAL_CONE_PM_SMUL_MEM = prove
 (`!(L:beal_pm) X M f a.
        beal_cone_leg_submodule L X M /\ a IN beal_cone_pm_int L /\ f IN M
        ==> (\x. ring_mul (beal_cone_pm_ring L) a (f x)) IN M`,
  REWRITE_TAC[beal_cone_leg_submodule] THEN MESON_TAC[]);;

let BEAL_CONE_PM_SHRINK = prove
 (`!(L:beal_pm) X M f a b.
        beal_cone_price_model L /\ beal_cone_leg_submodule L X M /\
        (!x. x IN X ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
        a IN ring_carrier (beal_cone_pm_ring L) /\
        b IN ring_carrier (beal_cone_pm_ring L) /\
        beal_cone_pm_av L a <= beal_cone_pm_av L b /\
        (\x. ring_mul (beal_cone_pm_ring L) b (f x)) IN M
        ==> (\x. ring_mul (beal_cone_pm_ring L) a (f x)) IN M`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_leg_submodule] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "ty") (CONJUNCTS_THEN2 (LABEL_TAC "sat")
     (CONJUNCTS_THEN2 (LABEL_TAC "zero") (CONJUNCTS_THEN2 (LABEL_TAC "add")
       (LABEL_TAC "smul"))))) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value] o
    MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  ASM_CASES_TAC `a = ring_0 (beal_cone_pm_ring (L:beal_pm))` THENL
   [USE_THEN "sat" MATCH_MP_TAC THEN
    EXISTS_TAC `\x:idx. ring_0 (beal_cone_pm_ring (L:beal_pm))` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b = ring_0 (beal_cone_pm_ring (L:beal_pm)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POS_LT];
    ALL_TAC] THEN
  USE_THEN "sat" MATCH_MP_TAC THEN
  EXISTS_TAC
   `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
              (ring_div (beal_cone_pm_ring L) a b)
              (ring_mul (beal_cone_pm_ring L) b (f x))` THEN
  CONJ_TAC THENL
   [USE_THEN "smul" MATCH_MP_TAC THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_POS_LT;
      BEAL_CONE_PM_MEM_INT; RING_DIV; ABSOLUTE_VALUE_DIV; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(prove
     (`!(k:A ring) a b y.
          field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
          y IN ring_carrier k /\ ~(b = ring_0 k)
          ==> ring_mul k a y = ring_mul k (ring_div k a b) (ring_mul k b y)`,
      REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
    ASM_SIMP_TAC[]]);;

let BEAL_CONE_PM_SHRINK_SCL = prove
 (`!(L:beal_pm) X M f s t.
        beal_cone_price_model L /\ beal_cone_leg_submodule L X M /\
        (!x. x IN X ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
        s <= t /\
        (\x. ring_mul (beal_cone_pm_ring L) (beal_cone_pm_scl L s) (f x)) IN M
        ==> (\x. ring_mul (beal_cone_pm_ring L) (beal_cone_pm_scl L t) (f x))
            IN M`,
  ASM_SMT_TAC[BEAL_CONE_PM_SHRINK; BEAL_CONE_PM_SCL; BEAL_CONE_PM_AV_SCL;
    REAL_EXP_MONO_LE]);;

(* a combination on X' is the restriction of the same combination on any X   *)
let BEAL_CONE_PM_POW_SPAN_EXTEND = prove
 (`!(L:beal_pm) X X' S g.
        beal_cone_leg_spans L X' S g
        ==> ?h. beal_cone_leg_spans L X S h /\ (!x. x IN X' ==> h x = g x)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`g:idx->A`,`g:idx->A`) THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_BASE];
    X_GEN_TAC `g:idx->A` THEN DISCH_TAC THEN
    EXISTS_TAC `\x:idx. ring_0 (beal_cone_pm_ring (L:beal_pm))` THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ZERO];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `f':idx->A` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g':idx->A` STRIP_ASSUME_TAC)
        ASSUME_TAC)) THEN
    EXISTS_TAC
     `\x:idx. ring_add (beal_cone_pm_ring (L:beal_pm)) (f' x) (g' x)` THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ADD];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:idx->A`; `h:idx->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f':idx->A` STRIP_ASSUME_TAC)
        ASSUME_TAC)) THEN
    EXISTS_TAC `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) a (f' x)` THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_SMUL]]);;

(* multiplication by f raises the degree of a combination of powers of f by  *)
(* one                                                                       *)
let BEAL_CONE_PM_POW_SPAN_MUL = prove
 (`!(L:beal_pm) X f n h.
        beal_cone_price_model L /\
        (!x. x IN X ==> f x IN beal_cone_pm_int L) /\
        beal_cone_leg_spans L X
          {(\x. ring_pow (beal_cone_pm_ring L) (f x) j) | j < n} h
        ==> (!x. x IN X ==> h x IN ring_carrier (beal_cone_pm_ring L)) /\
            beal_cone_leg_spans L X
              {(\x. ring_pow (beal_cone_pm_ring L) (f x) j) | j < SUC n}
              (\x. ring_mul (beal_cone_pm_ring L) (f x) (h x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN beal_cone_pm_int L
        ==> (a:A) IN ring_carrier (beal_cone_pm_ring L)`
  ASSUME_TAC THENL [MESON_TAC[BEAL_CONE_PM_MEM_INT]; ALL_TAC] THEN
  ABBREV_TAC `k = beal_cone_pm_ring (L:beal_pm)` THEN
  SPEC_TAC(`h:idx->A`,`h:idx->A`) THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN X_GEN_TAC `g:idx->A` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_BASE THEN
    EXISTS_TAC `\x:idx. ring_pow k ((f:idx->A) x) (SUC j)` THEN
    ASM_SIMP_TAC[ring_pow; IN_ELIM_THM] THEN
    EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[LT_SUC; ring_pow];
    ASM_SMT_TAC[RING_0; BEAL_CONE_LEG_SPANS_ZERO; RING_MUL_RZERO];
    ASM_SMT_TAC[RING_ADD; BEAL_CONE_LEG_SPANS_ADD; RING_ADD_LDISTRIB];
    ASM_SMT_TAC[RING_MUL; BEAL_CONE_LEG_SPANS_SMUL; RING_MUL_AC]]);;

(* Monic reduction *)
let BEAL_CONE_PM_POW_SPAN = prove
 (`!(L:beal_pm) X f i.
        beal_cone_price_model L /\ FINITE X /\
        (!x. x IN X ==> f x IN beal_cone_pm_int L)
        ==> (\x. ring_pow (beal_cone_pm_ring L) (f x) i) IN
            beal_cone_leg_span L X
              {(\x. ring_pow (beal_cone_pm_ring L) (f x) j) | j < CARD X}`,
  REWRITE_TAC[beal_cone_leg_span; IN_ELIM_THM] THEN
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:idx`; `X:idx->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REMOVE_THEN "ih" (fun th -> FIRST_ASSUM(LABEL_TAC "ih" o MATCH_MP th)) THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  ABBREV_TAC `k = beal_cone_pm_ring (L:beal_pm)` THEN
  ABBREV_TAC `n = CARD (X:idx->bool)` THEN
  INDUCT_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_LEG_SPANS_BASE THEN
    ASM_SMT_TAC[LT_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `(y:idx) INSERT X`; `X:idx->bool`;
    `{(\x:idx. ring_pow k ((f:idx->A) x) j) | j < n}`;
    `\x:idx. ring_pow k ((f:idx->A) x) i`]
   BEAL_CONE_PM_POW_SPAN_EXTEND) THEN
  ANTS_TAC THENL
   [USE_THEN "ih" (MP_TAC o SPEC `i:num`) THEN REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:idx->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`L:beal_pm`; `(y:idx) INSERT X`; `f:idx->A`; `n:num`;
                 `h:idx->A`] BEAL_CONE_PM_POW_SPAN_MUL) THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_leg_spans (L:beal_pm) (y INSERT X)
      {(\x. ring_pow k ((f:idx->A) x) j) | j < SUC n} h`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_pm`; `(y:idx) INSERT X`;
      `{(\x:idx. ring_pow k ((f:idx->A) x) j) | j < n}`;
      `{(\x:idx. ring_pow k ((f:idx->A) x) j) | j < SUC n}`]
     BEAL_CONE_LEG_SPANS_MONO) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
      MESON_TAC[LT];
      ASM_SIMP_TAC[SUBSET; beal_cone_leg_span; IN_ELIM_THM]];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_ADD THEN
  EXISTS_TAC `\x:idx. ring_mul k ((f:idx->A) x) (h x)` THEN
  EXISTS_TAC
   `\x:idx. ring_add k (ring_mul k ((f:idx->A) y) (ring_pow k (f x) i))
                       (ring_mul k (ring_neg k (f y)) (h x))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_LEG_SPANS_ADD THEN
    EXISTS_TAC `\x:idx. ring_mul k ((f:idx->A) y) (ring_pow k (f x) i)` THEN
    EXISTS_TAC `\x:idx. ring_mul k (ring_neg k ((f:idx->A) y)) (h x)` THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a p b q:A.
        a IN ring_carrier k /\ p IN ring_carrier k /\ b IN ring_carrier k /\
        q IN ring_carrier k /\ (q = p \/ a = b)
        ==> ring_mul k a p =
            ring_add k (ring_mul k a q)
                       (ring_add k (ring_mul k b p)
                                   (ring_mul k (ring_neg k b) q))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_pow; RING_POW]);;

(* High powers follow from the first CARD X, also with a prefactor           *)
let BEAL_CONE_PM_POW_MEM = prove
 (`!(L:beal_pm) X M f h i.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_leg_submodule L X M /\
        (!x. x IN X ==> f x IN beal_cone_pm_int L) /\
        (!x. x IN X ==> h x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!j. j <= i /\ j < CARD X
             ==> (\x. ring_mul (beal_cone_pm_ring L) (h x)
                        (ring_pow (beal_cone_pm_ring L) (f x) j)) IN M)
        ==> (\x. ring_mul (beal_cone_pm_ring L) (h x)
                   (ring_pow (beal_cone_pm_ring L) (f x) i)) IN M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_leg_submodule] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "ty") (CONJUNCTS_THEN2 (LABEL_TAC "sat")
       (CONJUNCTS_THEN2 (LABEL_TAC "zero") (CONJUNCTS_THEN2 (LABEL_TAC "add")
         (LABEL_TAC "smul")))))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "hm")))))) THEN
  SUBGOAL_THEN
   `!x. x IN X ==> (f:idx->A) x IN ring_carrier (beal_cone_pm_ring L)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT]; ALL_TAC] THEN
  ASM_CASES_TAC `i < CARD (X:idx->bool)` THENL
   [USE_THEN "hm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < CARD (X:idx->bool)
        ==> (\x. ring_mul (beal_cone_pm_ring (L:beal_pm)) (h x)
                   (ring_pow (beal_cone_pm_ring L) ((f:idx->A) x) j)) IN M`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "hm" MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. beal_cone_leg_spans (L:beal_pm) X
          {(\x. ring_pow (beal_cone_pm_ring L) ((f:idx->A) x) j) |
           j < CARD X} g
        ==> (!x. x IN X ==> g x IN ring_carrier (beal_cone_pm_ring L)) /\
            (\x. ring_mul (beal_cone_pm_ring L) (h x) (g x)) IN M`
  MP_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f1:idx->A`; `g1:idx->A`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
      ASM_SIMP_TAC[RING_POW] THEN
      USE_THEN "sat" MATCH_MP_TAC THEN
      EXISTS_TAC
       `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) (h x)
                  (ring_pow (beal_cone_pm_ring L) ((f:idx->A) x) j)` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `g1:idx->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_0] THEN
      USE_THEN "sat" MATCH_MP_TAC THEN
      EXISTS_TAC `\x:idx. ring_0 (beal_cone_pm_ring (L:beal_pm))` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      MAP_EVERY X_GEN_TAC [`f1:idx->A`; `g1:idx->A`; `h1:idx->A`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
      USE_THEN "sat" MATCH_MP_TAC THEN
      EXISTS_TAC
       `\x:idx. ring_add (beal_cone_pm_ring (L:beal_pm))
                  ((\x. ring_mul (beal_cone_pm_ring L) (h x) ((f1:idx->A) x))
                   x)
                  ((\x. ring_mul (beal_cone_pm_ring L) (h x) ((g1:idx->A) x))
                   x)` THEN
      ASM_SIMP_TAC[RING_ADD_LDISTRIB];
      MAP_EVERY X_GEN_TAC [`a:A`; `f1:idx->A`; `h1:idx->A`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier (beal_cone_pm_ring L)`
      ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      USE_THEN "sat" MATCH_MP_TAC THEN
      EXISTS_TAC
       `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) a
                  ((\x. ring_mul (beal_cone_pm_ring L) (h x) ((f1:idx->A) x))
                   x)` THEN
      CONJ_TAC THENL
       [USE_THEN "smul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:idx` THEN ASM_SMT_TAC[RING_MUL_AC]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\x:idx. ring_pow (beal_cone_pm_ring (L:beal_pm)) ((f:idx->A) x) i`) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PM_POW_SPAN) THEN
  ASM_SIMP_TAC[beal_cone_leg_span; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Legs closed under multiplication.                                         *)
(* ------------------------------------------------------------------------- *)

(* Closure under multiplication, expressed as idempotence *)
let beal_cone_leg_closed = new_definition
 `beal_cone_leg_closed (L:beal_pm) (X:idx->bool) (M:beal_leg) <=>
    beal_cone_leg_add L X M M = M`;;

let BEAL_CONE_LEG_CLOSED_MUL_MEM = prove
 (`!(L:beal_pm) X M f g.
        beal_cone_leg_closed L X M /\ f IN M /\ g IN M
        ==> (\x. ring_mul (beal_cone_pm_ring L) (f x) (g x)) IN M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_leg_closed] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[beal_cone_leg_add; beal_cone_leg_span; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_BASE]);;

let BEAL_CONE_LEG_LE_ADD_LEFT = prove
 (`!(L:beal_pm) X M N.
        beal_cone_price_model L /\ beal_cone_leg L X M /\ beal_cone_leg L X N
        ==> M SUBSET beal_cone_leg_add L X M N`,
  ASM_SMT_TAC[BEAL_CONE_LEG_ADD_MONO; BEAL_CONE_LEG_NONNEG;
    BEAL_CONE_LEG_ADD_RZERO]);;

let BEAL_CONE_LEG_LE_ADD_RIGHT = prove
 (`!(L:beal_pm) X M N.
        beal_cone_price_model L /\ beal_cone_leg L X M /\ beal_cone_leg L X N
        ==> N SUBSET beal_cone_leg_add L X M N`,
  ASM_SMT_TAC[BEAL_CONE_LEG_ADD_MONO; BEAL_CONE_LEG_NONNEG;
    BEAL_CONE_LEG_ADD_LZERO]);;

let BEAL_CONE_LEG_CLOSED_OF_LE = prove
 (`!(L:beal_pm) X M.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        beal_cone_leg_add L X M M SUBSET M
        ==> beal_cone_leg_closed L X M`,
  ASM_SMT_TAC[beal_cone_leg_closed; BEAL_CONE_LEG_LE_ADD_LEFT]);;

let BEAL_CONE_LEG_CLOSED_OF_MUL = prove
 (`!(L:beal_pm) X M.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        (!f g. f IN M /\ g IN M
               ==> (\x. ring_mul (beal_cone_pm_ring L) (f x) (g x)) IN M)
        ==> beal_cone_leg_closed L X M`,
  ASM_SMT_TAC[BEAL_CONE_LEG_CLOSED_OF_LE; beal_cone_leg_add;
    BEAL_CONE_LEG_SPAN_MINIMAL; BEAL_CONE_LEG_SUBMODULE]);;

let BEAL_CONE_LEG_CLOSED_POW_MEM = prove
 (`!(L:beal_pm) X M f n.
        beal_cone_leg L X M /\ beal_cone_leg_closed L X M /\ f IN M
        ==> (\x. ring_pow (beal_cone_pm_ring L) (f x) n) IN M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cone_leg]) THEN
    SIMP_TAC[];
    ASM_SMT_TAC[BEAL_CONE_LEG_CLOSED_MUL_MEM]]);;

let BEAL_CONE_LEG_CLOSED_ZERO = prove
 (`!(L:beal_pm) X.
        beal_cone_price_model L
        ==> beal_cone_leg_closed L X (beal_cone_leg_zero L X)`,
  ASM_SMT_TAC[beal_cone_leg_closed; BEAL_CONE_LEG_ADD_LZERO;
    BEAL_CONE_LEG_ZERO]);;

let BEAL_CONE_LEG_CLOSED_ADD = prove
 (`!(L:beal_pm) X M N.
        beal_cone_price_model L /\ beal_cone_leg L X M /\ beal_cone_leg L X N /\
        beal_cone_leg_closed L X M /\ beal_cone_leg_closed L X N
        ==> beal_cone_leg_closed L X (beal_cone_leg_add L X M N)`,
  ASM_SMT_TAC[beal_cone_leg_closed; BEAL_CONE_LEG_ADD_ASSOC;
    BEAL_CONE_LEG_ADD_SYM; BEAL_CONE_LEG_ADD]);;

let BEAL_CONE_LEG_CLOSED_ADD_LE = prove
 (`!(L:beal_pm) X M A B.
        beal_cone_leg_closed L X M /\ A SUBSET M /\ B SUBSET M
        ==> beal_cone_leg_add L X A B SUBSET M`,
  ASM_SMT_TAC[beal_cone_leg_closed; BEAL_CONE_LEG_ADD_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums of legs: the commutative monoid of the legs on its carrier.   *)
(* ------------------------------------------------------------------------- *)

let beal_cone_leg_monoid = new_definition
 `beal_cone_leg_monoid (L:beal_pm) (X:idx->bool) =
    ({M | beal_cone_leg L X M},
     beal_cone_leg_add L X,
     beal_cone_leg_zero L X)`;;

(* Finite sums of legs *)
let beal_cone_leg_sum = new_definition
 `beal_cone_leg_sum (L:beal_pm) (X:idx->bool) (s:I->bool) (A:I->beal_leg) =
    beal_cone_csum (beal_cone_leg_monoid L X) s A`;;

(* The triple is a commutative monoid on the set of legs *)
let BEAL_CONE_LEG_MONOID = prove
 (`!(L:beal_pm) X.
        beal_cone_price_model L
        ==> beal_cone_cmonoid (beal_cone_leg_monoid L X)`,
  ASM_SMT_TAC[beal_cone_leg_monoid; beal_cone_cmonoid; BEAL_CONE_LEG_ZERO;
    BEAL_CONE_LEG_ADD; BEAL_CONE_LEG_ADD_LZERO;
    BEAL_CONE_LEG_ADD_SYM; BEAL_CONE_LEG_ADD_ASSOC]);;

(* The clauses for the empty set and for INSERT *)
let BEAL_CONE_LEG_SUM_CLAUSES = prove
 (`(!(L:beal_pm) X (A:I->beal_leg).
        beal_cone_price_model L
        ==> beal_cone_leg_sum L X {} A = beal_cone_leg_zero L X) /\
   (!(L:beal_pm) X (s:I->bool) A i.
        beal_cone_price_model L /\ FINITE s /\ ~(i IN s) /\
        (!j. j IN i INSERT s ==> beal_cone_leg L X (A j))
        ==> beal_cone_leg_sum L X (i INSERT s) A =
            beal_cone_leg_add L X (A i) (beal_cone_leg_sum L X s A))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `X:idx->bool` o MATCH_MP BEAL_CONE_LEG_MONOID) THEN
  ASM_SIMP_TAC[beal_cone_leg_sum; beal_cone_leg_monoid; BEAL_CONE_CSUM_CLAUSES;
    IN_ELIM_THM; IN_INSERT]);;

(* A sum of legs is a leg *)
let BEAL_CONE_LEG_SUM = prove
 (`!(L:beal_pm) X (s:I->bool) A.
        beal_cone_price_model L /\ FINITE s /\
        (!i. i IN s ==> beal_cone_leg L X (A i))
        ==> beal_cone_leg L X (beal_cone_leg_sum L X s A)`,
  ASM_SMT_TAC[BEAL_CONE_LEG_MONOID; beal_cone_leg_sum; beal_cone_leg_monoid;
    BEAL_CONE_CSUM_IN]);;

(* A summand is contained in the sum *)
let BEAL_CONE_LEG_SINGLE_LE_SUM = prove
 (`!(L:beal_pm) X (s:I->bool) A i.
        beal_cone_price_model L /\ FINITE s /\
        (!j. j IN s ==> beal_cone_leg L X (A j)) /\ i IN s
        ==> A i SUBSET beal_cone_leg_sum L X s A`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `beal_cone_price_model (L:beal_pm)` THEN
  ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[BEAL_CONE_LEG_SUM_CLAUSES;
    BEAL_CONE_LEG_SUM;
    BEAL_CONE_LEG_LE_ADD_LEFT; BEAL_CONE_LEG_LE_ADD_RIGHT]);;

let BEAL_CONE_LEG_CLOSED_SUM = prove
 (`!(L:beal_pm) X (s:I->bool) A.
        beal_cone_price_model L /\ FINITE s /\
        (!i. i IN s
             ==> beal_cone_leg L X (A i) /\ beal_cone_leg_closed L X (A i))
        ==> beal_cone_leg_closed L X (beal_cone_leg_sum L X s A)`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `beal_cone_price_model (L:beal_pm)` THEN
  ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[BEAL_CONE_LEG_SUM_CLAUSES;
    BEAL_CONE_LEG_CLOSED_ZERO; BEAL_CONE_LEG_CLOSED_ADD;
    BEAL_CONE_LEG_SUM]);;

let BEAL_CONE_LEG_CLOSED_SUM_LE = prove
 (`!(L:beal_pm) X M (s:I->bool) A.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        beal_cone_leg_closed L X M /\ FINITE s /\
        (!i. i IN s ==> beal_cone_leg L X (A i) /\ A i SUBSET M)
        ==> beal_cone_leg_sum L X s A SUBSET M`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `beal_cone_price_model (L:beal_pm)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `beal_cone_leg (L:beal_pm) X M` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `beal_cone_leg_closed (L:beal_pm) X M` THEN
  ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[BEAL_CONE_LEG_SUM_CLAUSES;
    BEAL_CONE_LEG_NONNEG; BEAL_CONE_LEG_CLOSED_ADD_LE]);;

(* ------------------------------------------------------------------------- *)
(* Constants, the subring of a closed leg, the tap leg.                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_LEG_CONST_MEM = prove
 (`!(L:beal_pm) X M a.
        beal_cone_leg L X M /\ a IN beal_cone_pm_int L ==> (\x:idx. a) IN M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_leg] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "ty") (CONJUNCTS_THEN2 (LABEL_TAC "sat")
     (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "smul")
       (CONJUNCTS_THEN2 (LABEL_TAC "one") (K ALL_TAC)))))) ASSUME_TAC) THEN
  USE_THEN "sat" MATCH_MP_TAC THEN
  EXISTS_TAC
   `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) a
              (ring_1 (beal_cone_pm_ring L))` THEN
  ASM_SMT_TAC[RING_MUL_RID; BEAL_CONE_PM_MEM_INT]);;

(* The subalgebra of observations available on a closed leg, as a ring       *)
let beal_cone_leg_closed_subring = new_definition
 `beal_cone_leg_closed_subring (L:beal_pm) (X:idx->bool) (M:beal_leg) =
    subring_generated (product_ring X (\x:idx. beal_cone_pm_ring L))
                      {RESTRICTION X f | f IN M}`;;

(* The normalized members of a closed leg form a subring *)
let BEAL_CONE_LEG_CLOSED_SUBRING_OF = prove
 (`!(L:beal_pm) X M.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        beal_cone_leg_closed L X M
        ==> {RESTRICTION X f | f IN M} subring_of
            product_ring X (\x:idx. beal_cone_pm_ring L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_LEG_SUBMODULE o
    CONJ (ASSUME `beal_cone_price_model (L:beal_pm)`)) THEN
  REWRITE_TAC[beal_cone_leg_submodule] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ty") (CONJUNCTS_THEN2
   (LABEL_TAC "sat") (CONJUNCTS_THEN2 (LABEL_TAC "zero") (CONJUNCTS_THEN2
     (LABEL_TAC "add") (LABEL_TAC "smul"))))) THEN
  SUBGOAL_THEN `(\x:idx. ring_1 (beal_cone_pm_ring (L:beal_pm))) IN M`
  (LABEL_TAC "one") THENL
   [ASM_SMT_TAC[beal_cone_leg];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  REWRITE_TAC[subring_of; PRODUCT_RING; SUBSET; IMP_CONJ;
              RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:idx->A` THEN ASM_SMT_TAC[RESTRICTION];
    EXISTS_TAC `\x:idx. ring_0 (beal_cone_pm_ring (L:beal_pm))` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `\x:idx. ring_1 (beal_cone_pm_ring (L:beal_pm))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `f:idx->A` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\i:idx. ring_neg (beal_cone_pm_ring (L:beal_pm)) ((f:idx->A) i)` THEN
    CONJ_TAC THENL
     [USE_THEN "sat" MATCH_MP_TAC THEN
      EXISTS_TAC
       `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
                  (ring_neg (beal_cone_pm_ring L)
                            (ring_1 (beal_cone_pm_ring L)))
                  ((f:idx->A) x)` THEN
      ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID];
      SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION]];
    X_GEN_TAC `f:idx->A` THEN DISCH_TAC THEN
    X_GEN_TAC `g:idx->A` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\i:idx. ring_add (beal_cone_pm_ring (L:beal_pm))
                ((f:idx->A) i) (g i)` THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
    X_GEN_TAC `f:idx->A` THEN DISCH_TAC THEN
    X_GEN_TAC `g:idx->A` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\i:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
                ((f:idx->A) i) (g i)` THEN
    ASM_SIMP_TAC[BEAL_CONE_LEG_CLOSED_MUL_MEM; RESTRICTION_EXTENSION;
      RESTRICTION]]);;

let BEAL_CONE_LEG_CLOSED_MEM_SUBALGEBRA = prove
 (`!(L:beal_pm) X M f.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        beal_cone_leg_closed L X M
        ==> (f IN ring_carrier (beal_cone_leg_closed_subring L X M) <=>
             f IN M /\ f IN EXTENSIONAL X)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_leg_closed_subring] THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_CLOSED_SUBRING_OF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_CONGR; RESTRICTION_UNIQUE; IN]);;

let BEAL_CONE_LEG_CLOSED_MEM_SUBRING = prove
 (`!(L:beal_pm) X M f.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        beal_cone_leg_closed L X M
        ==> (RESTRICTION X f IN
             ring_carrier (beal_cone_leg_closed_subring L X M) <=>
             f IN M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_leg_closed_subring] THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_CLOSED_SUBRING_OF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  ASM_SMT_TAC[RESTRICTION_EXTENSION;
    BEAL_CONE_LEG_SPANS_LEG_CONGR]);;

(* A finite product of members of a closed leg is a member *)
let BEAL_CONE_LEG_CLOSED_PROD_MEM = prove
 (`!(L:beal_pm) X M (s:I->bool) g.
        beal_cone_leg L X M /\ beal_cone_leg_closed L X M /\ FINITE s /\
        (!i. i IN s ==> g i IN M)
        ==> (\x. ring_product (beal_cone_pm_ring L) s (\i. g i x)) IN M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cone_leg]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ty") (CONJUNCTS_THEN2
   (LABEL_TAC "sat") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "one") (K ALL_TAC)))))) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `s:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  USE_THEN "sat" MATCH_MP_TAC THEN
  EXISTS_TAC
   `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) ((g:I->idx->A) a x)
              (ring_product (beal_cone_pm_ring L) s (\i. g i x))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_CLOSED_MUL_MEM];
    ASM_SMT_TAC[RING_PRODUCT_CLAUSES]]);;

let BEAL_CONE_LEG_CLOSED_TAP = prove
 (`!(L:beal_pm) X (p:idx->B).
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_leg_closed L X (beal_cone_leg_tap L X p)`,
  ASM_SMT_TAC[BEAL_CONE_LEG_CLOSED_OF_MUL; BEAL_CONE_LEG_TAP;
    BEAL_CONE_LEG_MEM_TAP; subring_of; BEAL_CONE_PM_INT_SUBRING]);;

type_invention_error := false;;
