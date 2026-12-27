(* ========================================================================= *)
(* Support file of Beal/beal_gauss_extend.ml: models of fraction fields, and *)
(* the renaming of variables along a map that is injective on the set of the *)
(* variables.                                                                *)
(*                                                                           *)
(*   BEAL_GAUSS_SUPPORT_FRACTION_MODEL    a model of a domain extends to a   *)
(*                                        model of its field of fractions    *)
(*   BEAL_GAUSS_SUPPORT_RENAME_INJ        the renaming is injective          *)
(*   BEAL_GAUSS_SUPPORT_EVAL_RENAME       the evaluation of a renamed        *)
(*                                        polynomial                         *)
(*                                                                           *)
(* 1. Models of fraction fields. A model of a domain r                       *)
(*    (Tensor/rh_price_limit.ml: rh_price_model, a family of maps that       *)
(*    satisfy the ring laws eventually) that eventually does not kill any    *)
(*    given nonzero element extends to a model of every field of fractions   *)
(*    of r (field_of_fractions (r,kb) h of Library/ringtheory.ml: a field    *)
(*    kb, a monomorphism h, every element a quotient), with                  *)
(*    ph i (a / b) = ev i a / ev i b for chosen representatives: each ring   *)
(*    law of ph at given elements follows, eventually, from one polynomial   *)
(*    identity between the representatives in r and from the laws of ev at   *)
(*    finitely many elements. The statement is for any family of fields kk i *)
(*    on one type and any net l (no ultrafilter is needed).                  *)
(* 2. Renaming of variables (tr_mv_polynomial_rename of                      *)
(*    Tensor/tr_shared_mv_polynomial_sum.ml) along a map that is injective   *)
(*    on the set nu of the variables (the labels of                          *)
(*    Beal/beal_gauss_extend.ml are injective on nu only): injectivity of    *)
(*    the renaming on poly_ring r nu, and evaluation of a renamed            *)
(*    polynomial. For maps that are injective on the whole type there is     *)
(*    TR_MV_POLYNOMIAL_RENAME_INJ_APPLY.                                     *)
(*                                                                           *)
(* Encoding: eventual statements are eventually along the net l;             *)
(* polynomials as in Beal/beal_gauss_integral.ml.                            *)
(* Inputs: Tensor/tr_shared_mv_polynomial_sum.ml (not in the prelude);       *)
(* Tensor/rh_price_limit.ml through the prelude; Library/ringtheory.ml.      *)
(* Used in Beal/beal_gauss_extend.ml (BEAL_GAUSS_MODEL_FRACTION: 1;          *)
(* BEAL_GAUSS_EXTEND_INJ, BEAL_GAUSS_EXTEND_EXTENDING: 2).                   *)
(* Proofs. BEAL_GAUSS_SUPPORT_FRACTION_MODEL as in 1: representatives n x,   *)
(* d x of every element are chosen, ph i x = ev i (n x) / ev i (d x), and    *)
(* one lemma (in the proof) says that eventually ph i x = ev i a / ev i b    *)
(* for any representation h b * x = h a; each law of a model is that lemma   *)
(* at a suitable representation and a field identity                         *)
(* (BEAL_GAUSS_SUPPORT_EXTEND_DIV_EQ, _DIV_ADD, _DIV_MUL, _REP_EQ, _REP_ADD, *)
(* _REP_MUL). BEAL_GAUSS_SUPPORT_RENAME_INJ and                              *)
(* BEAL_GAUSS_SUPPORT_EVAL_RENAME: the renaming of a polynomial on nu is     *)
(* computed in the polynomial ring on the image of nu                        *)
(* (BEAL_GAUSS_SUPPORT_EXTEND_RENAME_IMAGE, by POLY_EXTEND_UNIQUE), where    *)
(* POLY_EXTEND_COMPOSE applies; a left inverse of the map on nu undoes the   *)
(* renaming (BEAL_GAUSS_SUPPORT_EXTEND_RENAME_RENAME).                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Tensor/tr_shared_mv_polynomial_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Field identities for quotients *)
let BEAL_GAUSS_SUPPORT_EXTEND_DIV_EQ = prove
 (`!f (a:A) b n d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        n IN ring_carrier f /\ d IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f) /\
        ring_mul f a d = ring_mul f b n
        ==> ring_div f n d = ring_div f a b`,
  FIELD_TAC);;

let BEAL_GAUSS_SUPPORT_EXTEND_DIV_ADD = prove
 (`!f (nx:A) dx ny dy.
        field f /\ nx IN ring_carrier f /\ dx IN ring_carrier f /\
        ny IN ring_carrier f /\ dy IN ring_carrier f /\
        ~(dx = ring_0 f) /\ ~(dy = ring_0 f)
        ==> ring_div f (ring_add f (ring_mul f nx dy) (ring_mul f ny dx))
                       (ring_mul f dx dy) =
            ring_add f (ring_div f nx dx) (ring_div f ny dy)`,
  FIELD_TAC);;

let BEAL_GAUSS_SUPPORT_EXTEND_DIV_MUL = prove
 (`!f (nx:A) dx ny dy.
        field f /\ nx IN ring_carrier f /\ dx IN ring_carrier f /\
        ny IN ring_carrier f /\ dy IN ring_carrier f /\
        ~(dx = ring_0 f) /\ ~(dy = ring_0 f)
        ==> ring_div f (ring_mul f nx ny) (ring_mul f dx dy) =
            ring_mul f (ring_div f nx dx) (ring_div f ny dy)`,
  FIELD_TAC);;

(* Identities between representatives of fractions *)
let BEAL_GAUSS_SUPPORT_EXTEND_REP_EQ = prove
 (`!f (x:A) a b n d.
        field f /\ x IN ring_carrier f /\ a IN ring_carrier f /\
        b IN ring_carrier f /\ n IN ring_carrier f /\ d IN ring_carrier f /\
        ring_mul f b x = a /\ ring_mul f d x = n
        ==> ring_mul f a d = ring_mul f b n`,
  FIELD_TAC);;

let BEAL_GAUSS_SUPPORT_EXTEND_REP_ADD = prove
 (`!f (x:A) y nx dx ny dy.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        nx IN ring_carrier f /\ dx IN ring_carrier f /\
        ny IN ring_carrier f /\ dy IN ring_carrier f /\
        ring_mul f dx x = nx /\ ring_mul f dy y = ny
        ==> ring_mul f (ring_mul f dx dy) (ring_add f x y) =
            ring_add f (ring_mul f nx dy) (ring_mul f ny dx)`,
  FIELD_TAC);;

let BEAL_GAUSS_SUPPORT_EXTEND_REP_MUL = prove
 (`!f (x:A) y nx dx ny dy.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        nx IN ring_carrier f /\ dx IN ring_carrier f /\
        ny IN ring_carrier f /\ dy IN ring_carrier f /\
        ring_mul f dx x = nx /\ ring_mul f dy y = ny
        ==> ring_mul f (ring_mul f dx dy) (ring_mul f x y) =
            ring_mul f nx ny`,
  FIELD_TAC);;

(* 1. A model of a domain that eventually does not kill nonzero elements     *)
(* extends to a model of its field of fractions                              *)
let BEAL_GAUSS_SUPPORT_FRACTION_MODEL = prove
 (`!(r:R ring) (kb:B ring) (h:R->B) (kk:I->C ring) (l:(I)net) (ev:I->R->C).
        field_of_fractions (r,kb) h /\ (!i. field (kk i)) /\
        rh_price_model r kk l ev /\
        (!x. x IN ring_carrier r /\ ~(x = ring_0 r)
             ==> eventually (\i. ~(ev i x = ring_0 (kk i))) l)
        ==> ?ph:I->B->C.
              rh_price_model kb kk l ph /\
              !x. x IN ring_carrier r
                  ==> eventually (\i. ph i (h x) = ev i x) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_of_fractions; ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) (LABEL_TAC "rep0")))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mod")
     (LABEL_TAC "nk")))) THEN
  REMOVE_THEN "rep0" (MP_TAC o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:B->R` (X_CHOOSE_THEN `dd:B->R`
    (LABEL_TAC "rep"))) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (h:R->B) x IN ring_carrier kb`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (r:R ring,kb:B ring) h` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
  SUBGOAL_THEN `~(ring_1 (r:R ring) = ring_0 r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier r /\ b IN ring_carrier r /\
          ~(a = ring_0 r) /\ ~(b = ring_0 r)
          ==> ~(ring_mul (r:R ring) a b = ring_0 r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_0];
    ALL_TAC] THEN
  EXISTS_TAC
   `\(i:I) (x:B). ring_div ((kk:I->C ring) i)
                    ((ev:I->R->C) i ((nn:B->R) x)) (ev i ((dd:B->R) x))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x a b. x IN ring_carrier kb /\ a IN ring_carrier r /\
            b IN ring_carrier r /\ ~(b = ring_0 r) /\
            ring_mul kb ((h:R->B) b) x = h a
            ==> eventually
                 (\i. (ev:I->R->C) i a IN ring_carrier (kk i) /\
                      ev i b IN ring_carrier (kk i) /\
                      ~(ev i b = ring_0 (kk i)) /\
                      ring_div (kk i) (ev i ((nn:B->R) x))
                                      (ev i ((dd:B->R) x)) =
                      ring_div (kk i) (ev i a) (ev i b)) (l:(I)net)`
  (LABEL_TAC "K") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r a ((dd:B->R) x) = ring_mul (r:R ring) b ((nn:B->R) x)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL; BEAL_GAUSS_SUPPORT_EXTEND_REP_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC
     `\i. (ev:I->R->C) i a IN ring_carrier (kk i) /\
          ev i b IN ring_carrier (kk i) /\
          ev i ((nn:B->R) x) IN ring_carrier (kk i) /\
          ev i ((dd:B->R) x) IN ring_carrier (kk i) /\
          ~(ev i b = ring_0 (kk i)) /\ ~(ev i (dd x) = ring_0 (kk i)) /\
          ev i (ring_mul r a (dd x)) =
          ring_mul (kk i) (ev i a) (ev i (dd x)) /\
          ev i (ring_mul r b (nn x)) =
          ring_mul (kk i) (ev i b) (ev i (nn x))` THEN
    ASM_SIMP_TAC[EVENTUALLY_AND; RH_PRICE_LIMIT_CARRIER;
                 RH_PRICE_LIMIT_MUL] THEN
    ASM_SMT_TAC[BEAL_GAUSS_SUPPORT_EXTEND_DIV_EQ];
    REMOVE_THEN "inj" (K ALL_TAC)] THEN
  REWRITE_TAC[rh_price_model] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "K" (MP_TAC o SPECL [`x:B`; `(nn:B->R) x`; `(dd:B->R) x`]) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; RING_DIV];
    USE_THEN "K" (MP_TAC o SPECL
     [`ring_0 kb:B`; `ring_0 r:R`; `ring_1 r:R`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO]; ALL_TAC] THEN
    USE_THEN "mod" (MP_TAC o MATCH_MP RH_PRICE_LIMIT_ZERO) THEN
    USE_THEN "mod" (MP_TAC o MATCH_MP RH_PRICE_LIMIT_ONE) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; RING_DIV_1];
    USE_THEN "K" (MP_TAC o SPECL
     [`ring_1 kb:B`; `ring_1 r:R`; `ring_1 r:R`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; RING_MUL_LID]; ALL_TAC] THEN
    USE_THEN "mod" (MP_TAC o MATCH_MP RH_PRICE_LIMIT_ONE) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; RING_DIV_1];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> USE_THEN "rep" (MP_TAC o SPEC t) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) [`x:B`; `y:B`] THEN
    MP_TAC(ISPECL [`r:R ring`; `kk:I->C ring`; `l:(I)net`; `ev:I->R->C`;
                   `ring_mul r ((nn:B->R) x) ((dd:B->R) y):R`;
                   `ring_mul r ((nn:B->R) y) ((dd:B->R) x):R`]
           RH_PRICE_LIMIT_ADD) THEN
    MAP_EVERY (fun (a,b) -> MP_TAC(ISPECL
      [`r:R ring`; `kk:I->C ring`; `l:(I)net`; `ev:I->R->C`; a; b]
      RH_PRICE_LIMIT_MUL))
     [`(nn:B->R) x`,`(dd:B->R) y`; `(nn:B->R) y`,`(dd:B->R) x`;
      `(dd:B->R) x`,`(dd:B->R) y`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "K" (MP_TAC o SPECL
     [`ring_add kb x y:B`;
      `ring_add r (ring_mul r ((nn:B->R) x) ((dd:B->R) y))
                  (ring_mul r (nn y) (dd x)):R`;
      `ring_mul r ((dd:B->R) x) (dd y):R`]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_ADD; RING_MUL; BEAL_GAUSS_SUPPORT_EXTEND_REP_ADD];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> USE_THEN "K" (MP_TAC o SPECL
      [t; mk_comb(`nn:B->R`,t); mk_comb(`dd:B->R`,t)]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) [`x:B`; `y:B`] THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_GAUSS_SUPPORT_EXTEND_DIV_ADD];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> USE_THEN "rep" (MP_TAC o SPEC t) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) [`x:B`; `y:B`] THEN
    USE_THEN "K" (MP_TAC o SPECL
     [`ring_mul kb x y:B`;
      `ring_mul r ((nn:B->R) x) (nn y):R`;
      `ring_mul r ((dd:B->R) x) (dd y):R`]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MUL; BEAL_GAUSS_SUPPORT_EXTEND_REP_MUL];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> USE_THEN "K" (MP_TAC o SPECL
      [t; mk_comb(`nn:B->R`,t); mk_comb(`dd:B->R`,t)]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) [`x:B`; `y:B`] THEN
    MAP_EVERY (fun (a,b) -> MP_TAC(ISPECL
      [`r:R ring`; `kk:I->C ring`; `l:(I)net`; `ev:I->R->C`; a; b]
      RH_PRICE_LIMIT_MUL))
     [`(nn:B->R) x`,`(nn:B->R) y`; `(dd:B->R) x`,`(dd:B->R) y`] THEN
    ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_GAUSS_SUPPORT_EXTEND_DIV_MUL];
    X_GEN_TAC `x:R` THEN DISCH_TAC THEN
    USE_THEN "K" (MP_TAC o SPECL [`(h:R->B) x`; `x:R`; `ring_1 r:R`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; RING_MUL_LID]; ALL_TAC] THEN
    USE_THEN "mod" (MP_TAC o MATCH_MP RH_PRICE_LIMIT_ONE) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; RING_DIV_1]]);;

(* A homomorphism into a polynomial ring is one into the polynomial ring on  *)
(* more variables                                                            *)
let BEAL_GAUSS_SUPPORT_EXTEND_HOM_MONO = prove
 (`!(R:Z ring) (r:A ring) (t:W->bool) t' g.
        ring_homomorphism (R,poly_ring r t) g /\ t SUBSET t'
        ==> ring_homomorphism (R,poly_ring r t') g`,
  ASM_SIMP_TAC[ring_homomorphism; POLY_RING; SUBSET; IN_ELIM_THM]);;

(* A variable of the set is a polynomial on the set *)
let BEAL_GAUSS_SUPPORT_EXTEND_VAR_IN = prove
 (`!(r:A ring) (s:V->bool) v.
        v IN s ==> poly_var r v IN ring_carrier (poly_ring r s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR; POLY_VARS_VAR] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[EMPTY_SUBSET; SING_SUBSET]);;

(* The renaming of a polynomial on nu, computed in the polynomial ring on    *)
(* the image of nu                                                           *)
let BEAL_GAUSS_SUPPORT_EXTEND_RENAME_IMAGE = prove
 (`!(r:A ring) (nu:V->bool) (f:V->W) p.
        p IN ring_carrier (poly_ring r nu)
        ==> tr_mv_polynomial_rename r f p =
            poly_extend (r,poly_ring r (IMAGE f nu)) (poly_const r)
                        (\i. poly_var r (f i)) p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_rename] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `poly_ring (r:A ring) (:W)`; `nu:V->bool`;
    `poly_const (r:A ring):A->(W->num)->A`;
    `\i:V. poly_var (r:A ring) ((f:V->W) i)`;
    `poly_extend (r:A ring,poly_ring r (IMAGE (f:V->W) nu)) (poly_const r)
                 (\i:V. poly_var r (f i))`;
    `p:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST; BEAL_GAUSS_SUPPORT_EXTEND_VAR_IN;
    FUN_IN_IMAGE; BEAL_GAUSS_SUPPORT_EXTEND_HOM_MONO;
    RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_CONST; POLY_EXTEND_VAR]);;

(* Renaming along a left inverse undoes a renaming *)
let BEAL_GAUSS_SUPPORT_EXTEND_RENAME_RENAME = prove
 (`!(r:A ring) (nu:V->bool) (f:V->W) (g:W->V) p.
        (!j. j IN nu ==> g (f j) = j) /\
        p IN ring_carrier (poly_ring r nu)
        ==> tr_mv_polynomial_rename r g (tr_mv_polynomial_rename r f p) = p`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_GAUSS_SUPPORT_EXTEND_RENAME_IMAGE] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[tr_mv_polynomial_rename] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `nu:V->bool`; `r:A ring`; `IMAGE (f:V->W) nu`;
    `poly_ring (r:A ring) (:V)`; `I:A->A`;
    `poly_const (r:A ring):A->(V->num)->A`; `f:V->W`;
    `\w:W. poly_var (r:A ring) ((g:W->V) w)`; `p:(V->num)->A`]
   POLY_EXTEND_COMPOSE) THEN
  ASM_REWRITE_TAC[I_O_ID; SUBSET_REFL; RING_HOMOMORPHISM_POLY_CONST;
    o_DEF] THEN ANTS_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[BEAL_GAUSS_SUPPORT_EXTEND_VAR_IN];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[POLY_EXTEND_UNIQUE; RING_HOMOMORPHISM_POLY_CONST;
    BEAL_GAUSS_SUPPORT_EXTEND_HOM_MONO; RING_HOMOMORPHISM_ID]);;

(* 2. The renaming is injective, for a map injective on the set of the       *)
(* variables                                                                 *)
let BEAL_GAUSS_SUPPORT_RENAME_INJ = prove
 (`!(r:A ring) (nu:V->bool) (f:V->W) p q.
        (!j j'. j IN nu /\ j' IN nu /\ f j = f j' ==> j = j') /\
        p IN ring_carrier (poly_ring r nu) /\
        q IN ring_carrier (poly_ring r nu) /\
        tr_mv_polynomial_rename r f p = tr_mv_polynomial_rename r f q
        ==> p = q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INJECTIVE_ON_LEFT_INVERSE] THEN
  ASM_SMT_TAC[BEAL_GAUSS_SUPPORT_EXTEND_RENAME_RENAME]);;

(* 2. The evaluation of a renamed polynomial *)
let BEAL_GAUSS_SUPPORT_EVAL_RENAME = prove
 (`!(r:A ring) (nu:V->bool) (f:V->W) p x.
        p IN ring_carrier (poly_ring r nu) /\
        (!j. j IN nu ==> x (f j) IN ring_carrier r)
        ==> poly_evaluate r (tr_mv_polynomial_rename r f p) x =
            poly_evaluate r p (\j. x (f j))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[poly_evaluate;
    BEAL_GAUSS_SUPPORT_EXTEND_RENAME_IMAGE] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `nu:V->bool`; `r:A ring`; `IMAGE (f:V->W) nu`; `r:A ring`;
    `I:A->A`; `I:A->A`; `f:V->W`; `x:W->A`; `p:(V->num)->A`]
   POLY_EXTEND_COMPOSE) THEN
  ASM_REWRITE_TAC[I_O_ID; SUBSET_REFL; o_DEF] THEN ASM_SIMP_TAC[I_DEF;
    RING_HOMOMORPHISM_ID; SUBSET; FORALL_IN_IMAGE]);;

type_invention_error := false;;
