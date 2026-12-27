(* ========================================================================= *)
(* Applying the correction formula in a tag test. The matrix criterion of    *)
(* the formula is applied to the pot of RH/rh_clock_tag_grades.ml            *)
(* (RH_CLOCK_TAG_SPEED_POT): the selected low letter is split into three     *)
(* pieces by horizontal cuts; the middle piece has the positive credit       *)
(* required by the criterion (low-band condition) and the side pieces meet   *)
(* the masked full-credit conditions by speed. Letter values are normalized  *)
(* by powers of a scalar unit gamma and the conclusion is scaled back, to    *)
(* compare directly with the integral circuit                                *)
(* (RH_CLOCK_TAG_SPEED_CORRECTION).                                          *)
(*                                                                           *)
(* Encoding (RH/rh_clock_tag_grades.ml, RH/rh_clock_formula_api.ml and       *)
(* the files they load).                                                     *)
(*  - A spectral algebra of level rh_clock_params_m p over k is the data     *)
(*    (k, A, alg, spec) with rh_spectral_algebra k (rh_clock_params_m p) A   *)
(*    alg spec; passing a tag is rh_spectral_algebra_pass spec; the scalar   *)
(*    action c x is ring_mul A (alg c) x; the powers of gamma are            *)
(*    ring_pow k gm n (the variable is gm: gamma is a HOL constant). The     *)
(*    coordinate s of a momentum P is rh_momentum_s P, an extended real      *)
(*    (lib_ereal, with the order lib_ereal_le).                              *)
(*  - The cells are a finite set Cs:C->bool, a scene is                      *)
(*    s:(C)rh_clock_tag_scene, the speed data are forward, target with       *)
(*    rh_clock_tag_speed p Cs s forward target, and the cuts are             *)
(*    proj:C->B->B with rh_clock_tag_cuts k A alg spec Cs                    *)
(*    (rh_clock_tag_scene_cone s) proj; the cut of x is                      *)
(*    rh_clock_tag_cuts_cut proj x and the matrix of u (a matrix of          *)
(*    endomorphisms of A) is rh_clock_tag_end_mat A Cs proj u.               *)
(*  - The letters are rh_clock_letters (rh_clock_params_big_b p)             *)
(*    (constructors rh_clock_letter_bit, _low i, _pad i with i < B); the     *)
(*    letter values are u:rh_clock_letter->B, relevant on the alphabet.      *)
(*  - The letter conditions are the predicate                                *)
(*    rh_clock_tag_letter_conditions p s A alg spec gm u; its first          *)
(*    conjunct says that the values u l are in the carrier of A on the       *)
(*    alphabet, then come the conditions on the spectra of the letters, on   *)
(*    the square of the bit, on low i minus pad i and on a low letter that   *)
(*    passes.                                                                *)
(*  - That f is a correction formula is rh_clock_is_correction p Cs          *)
(*    (rh_clock_tag_scene_time s) f (:B->B) (its criterion quantifies over   *)
(*    all srings on the type of the last argument), at the type B->B of the  *)
(*    sring of endomorphisms rh_clock_tag_end k A alg. The evaluation of f   *)
(*    is rh_clock_expr_eval; a matrix M of endomorphisms acting on a vector  *)
(*    v is ring_sum A Cs (\j. M i j (v j)) at a cell i.                      *)
(*  - The elements confined to a set S of momenta are                        *)
(*    rh_clock_tag_confined A spec (rh_clock_params_m p) S, and the          *)
(*    complement of S is (:momentum) DIFF S.                                 *)
(* RH_CLOCK_TAG_SPEED_CORRECTION assumes rh_clock_params p, the spectral     *)
(* algebra, speed and cut predicates, gm in the carrier of k, y in the       *)
(* carrier of A and a cell i IN Cs. The lemmas                               *)
(* RH_CLOCK_TAG_CORRECTION_NORMALIZE, _APOS and _WINDOW are internal.        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_formula_api.ml";;
needs "RH/rh_clock_tag_grades.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Letter conditions in one job.                                             *)
(* ------------------------------------------------------------------------- *)

let rh_clock_tag_letter_conditions = new_definition
 `rh_clock_tag_letter_conditions (p:rh_clock_params) (s:(C)rh_clock_tag_scene)
      (A:B ring) (alg:K->B) (spec:num->B->momentum->bool)
      (gm:K) (u:rh_clock_letter->B) <=>
    (!l. l IN rh_clock_letters (rh_clock_params_big_b p)
         ==> u l IN ring_carrier A) /\
    (!l. l IN rh_clock_letters (rh_clock_params_big_b p)
         ==> spec (rh_clock_params_m p) (u l) SUBSET
             rh_clock_tag_scene_letter s) /\
    ring_mul A (u rh_clock_letter_bit) (u rh_clock_letter_bit) =
    u rh_clock_letter_bit /\
    (!i. i < rh_clock_params_big_b p
         ==> ring_sub A (u (rh_clock_letter_low i)) (u (rh_clock_letter_pad i)) =
             ring_mul A (alg gm) (u rh_clock_letter_bit)) /\
    (?j. j < rh_clock_params_big_b p /\
         !P. lib_ereal_le (lib_ereal (rh_clock_params_a p / &4))
                          (rh_momentum_s P) /\
             lib_ereal_le (rh_momentum_s P)
                          (lib_ereal (&4 * rh_clock_params_b p))
             ==> rh_spectral_algebra_pass spec 1 (u (rh_clock_letter_low j)) P)`;;

(* ------------------------------------------------------------------------- *)
(* Agreement given by the formula in the spectral model with linear cuts.    *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_CORRECTION_APOS = prove
 (`!p. rh_clock_params p ==> &0 < rh_clock_params_a p`,
  ASM_SMT_TAC[rh_clock_params; rh_clock_params_a; rh_clock_params_k; REAL_LT_DIV; REAL_OF_NUM_MUL;
    MULT_EQ_0; EXP_EQ_0]);;

let RH_CLOCK_TAG_CORRECTION_EVAL_CONG = prove
 (`!(r:R sring) (c:C->bool) (ls:L->bool) TT TT' f.
        rh_clock_formula_over c ls f /\ (!l. l IN ls ==> TT l = TT' l)
        ==> rh_clock_expr_eval r c TT f = rh_clock_expr_eval r c TT' f`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`f:(C,L)rh_clock_expr`,`f:(C,L)rh_clock_expr`) THEN
  MATCH_MP_TAC rh_clock_expr_INDUCT THEN
  ASM_SIMP_TAC[rh_clock_expr_eval; rh_clock_formula_over]);;

let RH_CLOCK_TAG_CORRECTION_MODHOM = prove
 (`!(k:K ring) (A:B ring) alg f.
        module_homomorphism k
          (algebra_module (k,A) alg,algebra_module (k,A) alg) f
        ==> (!x. x IN ring_carrier A ==> f x IN ring_carrier A) /\
            (!x y. x IN ring_carrier A /\ y IN ring_carrier A
                   ==> f (ring_add A x y) = ring_add A (f x) (f y)) /\
            (!x. x IN ring_carrier A ==> f (ring_neg A x) = ring_neg A (f x)) /\
            (!x y. x IN ring_carrier A /\ y IN ring_carrier A
                   ==> f (ring_sub A x y) = ring_sub A (f x) (f y)) /\
            (!c x. c IN ring_carrier k /\ x IN ring_carrier A
                   ==> f (ring_mul A (alg c) x) = ring_mul A (alg c) (f x))`,
  ASM_SIMP_TAC[module_homomorphism; algebra_module; group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
    FORALL_IN_IMAGE; ring_sub; RING_NEG]);;

let RH_CLOCK_TAG_CORRECTION_END_APPLY = prove
 (`!(k:K ring) (A:B ring) alg.
        field k /\ ring_homomorphism (k,A) alg
        ==> (!f. f IN sring_carrier (rh_clock_tag_end k A alg)
                 ==> module_homomorphism k
                       (algebra_module (k,A) alg,algebra_module (k,A) alg) f /\
                     (!x. x IN ring_carrier A ==> f x IN ring_carrier A)) /\
            (!x. x IN ring_carrier A
                 ==> sring_0 (rh_clock_tag_end k A alg) x = ring_0 A) /\
            (!f g x. x IN ring_carrier A
                     ==> sring_add (rh_clock_tag_end k A alg) f g x =
                         ring_add A (f x) (g x)) /\
            (!f x. x IN ring_carrier A
                   ==> sring_neg (rh_clock_tag_end k A alg) f x =
                       ring_neg A (f x)) /\
            (!f g x. x IN ring_carrier A
                     ==> sring_mul (rh_clock_tag_end k A alg) f g x = f (g x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_CLOCK_TAG_END th]) THEN
  ASM_SMT_TAC[RESTRICTION; RH_CLOCK_TAG_CORRECTION_MODHOM]);;

let RH_CLOCK_TAG_CORRECTION_END_EXT = prove
 (`!(k:K ring) (A:B ring) alg f g.
        field k /\ ring_homomorphism (k,A) alg /\
        f IN sring_carrier (rh_clock_tag_end k A alg) /\
        g IN sring_carrier (rh_clock_tag_end k A alg) /\
        (!x. x IN ring_carrier A ==> f x = g x)
        ==> f = g`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_CLOCK_TAG_END
    (CONJ (ASSUME `field (k:K ring)`) th)]) THEN
  ASM_SMT_TAC[EXTENSIONAL_EQ; IN]);;

let RH_CLOCK_TAG_CORRECTION_SCALAR = prove
 (`!(k:K ring) (A:B ring) alg c.
        field k /\ ring_homomorphism (k,A) alg /\ c IN ring_carrier k
        ==> RESTRICTION (ring_carrier A) (\x. ring_mul A (alg c) x) IN
              sring_center (rh_clock_tag_end k A alg) /\
            (!n. sring_pow (rh_clock_tag_end k A alg)
                   (RESTRICTION (ring_carrier A) (\x. ring_mul A (alg c) x)) n =
                 RESTRICTION (ring_carrier A)
                   (\x. ring_mul A (alg (ring_pow k c n)) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier (k:K ring)
        ==> RESTRICTION (ring_carrier A) (\x. ring_mul A ((alg:K->B) c) x) IN
            sring_carrier (rh_clock_tag_end (k:K ring) (A:B ring) alg)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(let tm = `field (k:K ring)` in fun th -> REWRITE_TAC[MATCH_MP RH_CLOCK_TAG_END
      (CONJ (ASSUME tm) th)]) THEN
    ASM_SMT_TAC[MODULE_HOMOMORPHISM_RESTRICTION; MODULE_ALGEBRA_MODULE; algebra_module;
      RING_ADDITIVE_GROUP; MODULE_HOMOMORPHISM_SCALAR; IN; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_TAG_CORRECTION_END_APPLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SRING_CENTER] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `module_homomorphism (k:K ring)
                    (algebra_module (k,A:B ring) alg,
                     algebra_module (k,A) (alg:K->B))
                    (f:B->B)`
    (STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_CORRECTION_MODHOM) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`]
                 RH_CLOCK_TAG_CORRECTION_END_EXT) THEN ASM_SMT_TAC[SRING_MUL; RESTRICTION];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[sring_pow; ring_pow; RH_CLOCK_TAG_END; RESTRICTION_EXTENSION; RING_HOMOMORPHISM_1;
     RING_MUL_LID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[sring_pow; ring_pow] THEN
  MATCH_MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`]
                 RH_CLOCK_TAG_CORRECTION_END_EXT) THEN ASM_SIMP_TAC[SRING_MUL; RING_POW;
                   RING_MUL] THEN
  ASM_SMT_TAC[RESTRICTION; RING_POW; RING_HOMOMORPHISM_MUL; RING_MUL_ASSOC]);;

let RH_CLOCK_TAG_CORRECTION_SUM_APPLY = prove
 (`!(k:K ring) (A:B ring) alg (t:C->bool) f x.
        field k /\ ring_homomorphism (k,A) alg /\ FINITE t /\
        (!l. l IN t ==> f l IN sring_carrier (rh_clock_tag_end k A alg)) /\
        x IN ring_carrier A
        ==> sring_sum (rh_clock_tag_end k A alg) t f x =
            ring_sum A t (\l. f l x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_TAG_CORRECTION_END_APPLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`t:C->bool`,`t:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[SRING_SUM_CLAUSES; RING_SUM_CLAUSES;
    IN_INSERT]);;

(* ------------------------------------------------------------------------- *)
(* The projections of a family of cuts are module homomorphisms.             *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_CORRECTION_PROJ = prove
 (`!(k:K ring) (A:B ring) alg spec (Cs:C->bool) cone proj.
        rh_clock_tag_cuts k A alg spec Cs cone proj
        ==> FINITE Cs /\
            !i. i IN Cs
                ==> (!x. x IN ring_carrier A ==> proj i x IN ring_carrier A) /\
                    (!x y. x IN ring_carrier A /\ y IN ring_carrier A
                           ==> proj i (ring_add A x y) =
                               ring_add A (proj i x) (proj i y)) /\
                    (!x. x IN ring_carrier A
                         ==> proj i (ring_neg A x) = ring_neg A (proj i x)) /\
                    (!x y. x IN ring_carrier A /\ y IN ring_carrier A
                           ==> proj i (ring_sub A x y) =
                               ring_sub A (proj i x) (proj i y)) /\
                    (!c x. c IN ring_carrier k /\ x IN ring_carrier A
                           ==> proj i (ring_mul A (alg c) x) =
                               ring_mul A (alg c) (proj i x))`,
  ASM_SMT_TAC[rh_clock_tag_cuts; RH_CLOCK_TAG_CORRECTION_MODHOM]);;

let RH_CLOCK_TAG_CORRECTION_MAT = prove
 (`!(k:K ring) (A:B ring) alg spec (Cs:C->bool) cone proj.
        field k /\ ring_homomorphism (k,A) alg /\
        rh_clock_tag_cuts k A alg spec Cs cone proj
        ==> (!a b. a IN ring_carrier A /\ b IN ring_carrier A
                   ==> rh_clock_matrix_mul (rh_clock_tag_end k A alg) Cs
                         (rh_clock_tag_end_mat A Cs proj a)
                         (rh_clock_tag_end_mat A Cs proj b) =
                       rh_clock_tag_end_mat A Cs proj (ring_mul A a b)) /\
            (!a b. a IN ring_carrier A /\ b IN ring_carrier A
                   ==> rh_clock_matrix_add (rh_clock_tag_end k A alg) Cs
                         (rh_clock_tag_end_mat A Cs proj a)
                         (rh_clock_tag_end_mat A Cs proj b) =
                       rh_clock_tag_end_mat A Cs proj (ring_add A a b)) /\
            (!a b. a IN ring_carrier A /\ b IN ring_carrier A
                   ==> rh_clock_matrix_add (rh_clock_tag_end k A alg) Cs
                         (rh_clock_tag_end_mat A Cs proj a)
                         (rh_clock_matrix_neg (rh_clock_tag_end k A alg) Cs
                           (rh_clock_tag_end_mat A Cs proj b)) =
                       rh_clock_tag_end_mat A Cs proj (ring_sub A a b)) /\
            (!c a. c IN ring_carrier k /\ a IN ring_carrier A
                   ==> rh_clock_tag_end_mat A Cs proj (ring_mul A (alg c) a) =
                       rh_clock_matrix_smul (rh_clock_tag_end k A alg) Cs
                         (RESTRICTION (ring_carrier A)
                            (\x. ring_mul A (alg c) x))
                         (rh_clock_tag_end_mat A Cs proj a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_CORRECTION_PROJ) THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier A
        ==> rh_clock_tag_end_mat A Cs proj u IN
            rh_clock_matrix (rh_clock_tag_end k A alg) (Cs:C->bool) /\
            (!i j. i IN Cs /\ j IN Cs
                   ==> rh_clock_tag_end_mat A Cs proj u i j IN
                       sring_carrier (rh_clock_tag_end (k:K ring) A alg)) /\
            (!i j x. i IN Cs /\ j IN Cs /\ x IN ring_carrier A
                     ==> rh_clock_tag_end_mat A Cs proj u i j x =
                         (proj:C->B->B) i (ring_mul (A:B ring) u x))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_TAG_END_MAT; RH_CLOCK_MATRIX_IN];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_TAG_CORRECTION_END_APPLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> RESTRICTION (ring_carrier A) (\x. ring_mul A ((alg:K->B) c) x) IN
            sring_carrier (rh_clock_tag_end (k:K ring) (A:B ring) alg)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_TAG_CORRECTION_SCALAR; SRING_CENTER_SUBSET_CARRIER];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`rh_clock_tag_end (k:K ring) (A:B ring) alg`;
                       `Cs:C->bool`] RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
  ASM_SIMP_TAC[RH_CLOCK_MATRIX_OPS_IN; RH_CLOCK_MATRIX_SMUL;
               RING_MUL; RING_ADD; RING_SUB] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_MATRIX_APPLY; RH_CLOCK_MATRIX_SMUL_APPLY] THEN
  MATCH_MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`]
                 RH_CLOCK_TAG_CORRECTION_END_EXT) THEN
  ASM_SIMP_TAC[SRING_SUM; SRING_ADD; SRING_NEG; SRING_MUL; RING_MUL; RING_ADD;
               RING_SUB] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_TAG_CORRECTION_SUM_APPLY; SRING_MUL] THEN
    ASM_SMT_TAC[RING_MUL; RH_CLOCK_TAG_CUTS_SUM_PROJ; RING_MUL_ASSOC];
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_MUL];
    ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_MUL] THEN REWRITE_TAC[ring_sub];
    ASM_SIMP_TAC[RESTRICTION; RING_MUL; GSYM RING_MUL_ASSOC]]);;

let RH_CLOCK_TAG_CORRECTION_UNSCALE = prove
 (`!(k:K ring) (A:B ring) alg gm n x.
        field k /\ ring_homomorphism (k,A) alg /\
        gm IN ring_carrier k /\ ~(gm = ring_0 k) /\ x IN ring_carrier A
        ==> ring_mul A (alg (ring_pow k gm n))
              (ring_mul A (alg (ring_pow k (ring_inv k gm) n)) x) = x`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL_POW; RING_INV; FIELD_MUL_RINV;
    RING_POW_ONE; RING_MUL_ASSOC; RING_POW; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1;
    RING_MUL_LID]);;

let RH_CLOCK_TAG_CORRECTION_UNSCALE_INV = prove
 (`!(k:K ring) (A:B ring) alg gm x.
        field k /\ ring_homomorphism (k,A) alg /\
        gm IN ring_carrier k /\ ~(gm = ring_0 k) /\ x IN ring_carrier A
        ==> ring_mul A (alg (ring_inv k gm)) (ring_mul A (alg gm) x) = x`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL_ASSOC; RING_INV;
    RING_HOMOMORPHISM_MUL; FIELD_MUL_LINV; RING_HOMOMORPHISM_1; RING_MUL_LID]);;

let RH_CLOCK_TAG_CORRECTION_NORMALIZE = prove
 (`!(k:K ring) (A:B ring) alg spec p (s:(C)rh_clock_tag_scene) gm u.
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        gm IN ring_carrier k /\ ~(gm = ring_0 k) /\
        rh_clock_tag_letter_conditions p s A alg spec gm u
        ==> ?v. (!l. v l IN ring_carrier A) /\
                (!l. l IN rh_clock_letters (rh_clock_params_big_b p)
                     ==> spec (rh_clock_params_m p) (v l) SUBSET
                         rh_clock_tag_scene_letter s) /\
                v rh_clock_letter_bit = u rh_clock_letter_bit /\
                ring_mul A (v rh_clock_letter_bit) (v rh_clock_letter_bit) =
                v rh_clock_letter_bit /\
                (!i. i < rh_clock_params_big_b p
                     ==> ring_sub A (v (rh_clock_letter_low i))
                                    (v (rh_clock_letter_pad i)) =
                         v rh_clock_letter_bit) /\
                (?j. j < rh_clock_params_big_b p /\
                     !P. lib_ereal_le (lib_ereal (rh_clock_params_a p / &4))
                                      (rh_momentum_s P) /\
                         lib_ereal_le (rh_momentum_s P)
                                      (lib_ereal (&4 * rh_clock_params_b p))
                         ==> rh_spectral_algebra_pass spec 1
                               (v (rh_clock_letter_low j)) P) /\
                (!l. l IN rh_clock_letters (rh_clock_params_big_b p)
                     ==> u l = ring_mul A (alg (ring_pow k gm
                                 (rh_clock_letter_scaled l))) (v l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_tag_letter_conditions] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  SUBGOAL_THEN
   `rh_clock_letter_bit IN rh_clock_letters (rh_clock_params_big_b p) /\
    (!i. i < rh_clock_params_big_b p
         ==> rh_clock_letter_low i IN
             rh_clock_letters (rh_clock_params_big_b p) /\
             rh_clock_letter_pad i IN
             rh_clock_letters (rh_clock_params_big_b p))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_letters; IN_INSERT; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\l. if l IN rh_clock_letters (rh_clock_params_big_b p)
        then ring_mul A ((alg:K->B) (ring_pow k (ring_inv k gm)
                                       (rh_clock_letter_scaled l))) (u l)
        else ring_0 (A:B ring)` THEN
  ASM_SIMP_TAC[rh_clock_letter_scaled; ring_pow] THEN ASM_SMT_TAC[RING_MUL; RING_POW;
    RING_0; RING_INV; RING_POW_1; RING_SUB_LDISTRIB; RH_CLOCK_TAG_CORRECTION_UNSCALE_INV;
    RH_SPECTRAL_ALGEBRA_PASS_SMUL; RH_CLOCK_TAG_CORRECTION_UNSCALE; RING_HOMOMORPHISM_1;
      RING_MUL_LID]);;

let RH_CLOCK_TAG_CORRECTION_SPLIT = prove
 (`!(k:K ring) m (A:B ring) alg spec t.
        rh_spectral_algebra k m A alg spec
        ==> ?L R. module_homomorphism k
                    (algebra_module (k,A) alg,algebra_module (k,A) alg) L /\
                  module_homomorphism k
                    (algebra_module (k,A) alg,algebra_module (k,A) alg) R /\
                  (!x. x IN ring_carrier A ==> ring_add A (L x) (R x) = x) /\
                  (!i x. x IN ring_carrier A
                         ==> spec i (L x) SUBSET
                             spec i x INTER
                             {P | lib_ereal_le (rh_momentum_s P)
                                               (lib_ereal t)}) /\
                  (!i x. x IN ring_carrier A
                         ==> spec i (R x) SUBSET
                             spec i x INTER
                             {P | lib_ereal_le (lib_ereal t)
                                               (rh_momentum_s P)})`,
  ASM_SIMP_TAC[rh_spectral_algebra; rh_momentum_s]);;

let RH_CLOCK_TAG_CORRECTION_WINDOW = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj v.
        rh_clock_params p /\
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        (!l. v l IN ring_carrier A) /\
        (!l. l IN rh_clock_letters (rh_clock_params_big_b p)
             ==> spec (rh_clock_params_m p) (v l) SUBSET
                 rh_clock_tag_scene_letter s) /\
        ring_mul A (v rh_clock_letter_bit) (v rh_clock_letter_bit) =
        v rh_clock_letter_bit /\
        (!i. i < rh_clock_params_big_b p
             ==> ring_sub A (v (rh_clock_letter_low i))
                            (v (rh_clock_letter_pad i)) =
                 v rh_clock_letter_bit) /\
        (?j. j < rh_clock_params_big_b p /\
             !P. lib_ereal_le (lib_ereal (rh_clock_params_a p / &4))
                              (rh_momentum_s P) /\
                 lib_ereal_le (rh_momentum_s P)
                              (lib_ereal (&4 * rh_clock_params_b p))
                 ==> rh_spectral_algebra_pass spec 1
                       (v (rh_clock_letter_low j)) P)
        ==> ?chunk lo mid hi pool.
              rh_clock_window_test (rh_clock_tag_end k A alg) Cs
                (rh_clock_tag_scene_time s) (rh_clock_params_a p)
                (rh_clock_params_b p) (rh_clock_params_m p)
                (rh_clock_params_big_b p)
                (\l. rh_clock_tag_end_mat A Cs proj (v l))
                (rh_clock_tag_speed_grade k A alg spec p Cs s forward target)
                chunk lo mid hi pool`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_FIELD_HOM) THEN
  MAP_EVERY (fun (t,l,r) ->
    MP_TAC(ISPECL [`k:K ring`; `rh_clock_params_m p`; `A:B ring`; `alg:K->B`;
                   `spec:num->B->momentum->bool`; t]
           RH_CLOCK_TAG_CORRECTION_SPLIT) THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN l (X_CHOOSE_THEN r
      (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP
        RH_CLOCK_TAG_CORRECTION_MODHOM)
       (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP
        RH_CLOCK_TAG_CORRECTION_MODHOM) STRIP_ASSUME_TAC)))))
   [`rh_clock_params_a p / &4`,`L:B->B`,`R:B->B`;
    `&4 * rh_clock_params_b p`,`M:B->B`,`H:B->B`] THEN
  MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`; `Cs:C->bool`;
                 `rh_clock_tag_scene_cone (s:(C)rh_clock_tag_scene)`; `proj:C->B->B`]
         RH_CLOCK_TAG_CORRECTION_MAT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier A
        ==> rh_clock_tag_end_mat A (Cs:C->bool) (proj:C->B->B) u IN
            rh_clock_matrix (rh_clock_tag_end (k:K ring) (A:B ring) alg)
              (Cs:C->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_TAG_END_MAT]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_clock_letter_low j IN
                rh_clock_letters (rh_clock_params_big_b p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_letters];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(L:B->B) ((v:rh_clock_letter->B) (rh_clock_letter_low j)) IN ring_carrier (A:B ring) /\
    (R:B->B) ((v:rh_clock_letter->B) (rh_clock_letter_low j)) IN ring_carrier A /\
    (M:B->B) ((R:B->B) ((v:rh_clock_letter->B) (rh_clock_letter_low j))) IN ring_carrier A /\
    (H:B->B) ((R:B->B) ((v:rh_clock_letter->B) (rh_clock_letter_low j))) IN ring_carrier A`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`j:num`;
    `rh_clock_tag_end_mat (A:B ring) (Cs:C->bool) (proj:C->B->B)
       ((L:B->B) ((v:rh_clock_letter->B) (rh_clock_letter_low j)))`;
    `rh_clock_tag_end_mat (A:B ring) (Cs:C->bool) (proj:C->B->B)
       ((M:B->B) ((R:B->B) ((v:rh_clock_letter->B) (rh_clock_letter_low j))))`;
    `rh_clock_tag_end_mat (A:B ring) (Cs:C->bool) (proj:C->B->B)
       ((H:B->B) ((R:B->B) ((v:rh_clock_letter->B) (rh_clock_letter_low j))))`;
    `IMAGE (rh_clock_tag_end_mat A Cs (proj:C->B->B)) (ring_carrier A)`] THEN
  REWRITE_TAC[rh_clock_window_test] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_MUL_SYM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_ADD] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM RING_ADD_ASSOC];
    ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_GRADE_LETTER];
    MATCH_MP_TAC RH_CLOCK_TAG_SPEED_GRADE_LETTER THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[SUBSET];
    MATCH_MP_TAC RH_CLOCK_TAG_SPEED_GRADE_MID THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    X_GEN_TAC `Q:momentum` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `lib_ereal_le (lib_ereal (rh_clock_params_a p / &4)) (rh_momentum_s Q) /\
      lib_ereal_le (rh_momentum_s Q) (lib_ereal (&4 * rh_clock_params_b p))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `lib_ereal_le (lib_ereal (rh_clock_params_a p / &4))
                     (rh_momentum_s rh_momentum_zero)` THEN
      REWRITE_TAC[RH_MOMENTUM_ZERO_S; LIB_EREAL_LE] THEN
      ASM_SMT_TAC[RH_CLOCK_TAG_CORRECTION_APOS];
      ALL_TAC] THEN
    ASM_SMT_TAC[rh_spectral_algebra_pass];
    MATCH_MP_TAC RH_CLOCK_TAG_SPEED_GRADE_LETTER THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[SUBSET];
    MATCH_MP_TAC RH_CLOCK_TAG_SPEED_GRADE_LO THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBSET];
    MATCH_MP_TAC RH_CLOCK_TAG_SPEED_GRADE_HI THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The entries of a matrix of endomorphisms map the carrier into itself.     *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_TAG_CORRECTION_MATRIX_IN_CARRIER = prove
 (`!(k:K ring) (A:B ring) alg (Cs:C->bool) M i j x.
        field k /\ ring_homomorphism (k,A) alg /\
        M IN rh_clock_matrix (rh_clock_tag_end k A alg) Cs /\
        i IN Cs /\ j IN Cs /\ x IN ring_carrier A
        ==> M i j x IN ring_carrier A`,
  REWRITE_TAC[RH_CLOCK_MATRIX_IN] THEN
  MESON_TAC[RH_CLOCK_TAG_CORRECTION_END_APPLY]);;

let RH_CLOCK_TAG_SPEED_CORRECTION = prove
 (`!(k:K ring) (A:B ring) alg spec p (Cs:C->bool) s forward target proj
    (f:(C,rh_clock_letter)rh_clock_expr) gm u y i.
        rh_clock_params p /\
        rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
        rh_clock_tag_speed p Cs s forward target /\
        rh_clock_tag_cuts k A alg spec Cs (rh_clock_tag_scene_cone s) proj /\
        rh_clock_is_correction p Cs (rh_clock_tag_scene_time s) f (:B->B) /\
        gm IN ring_carrier k /\ ~(gm = ring_0 k) /\
        rh_clock_tag_letter_conditions p s A alg spec gm u /\
        y IN ring_carrier A /\
        spec (rh_clock_params_m p) y SUBSET rh_clock_tag_scene_anchor s /\
        i IN Cs
        ==> ring_sub A
              (rh_clock_tag_cuts_cut proj
                 (ring_mul A (alg (ring_pow k gm (rh_clock_params_d p)))
                    (ring_mul A (u rh_clock_letter_bit) y)) i)
              (ring_sum A Cs
                 (\j. rh_clock_expr_eval (rh_clock_tag_end k A alg) Cs
                        (\l. rh_clock_tag_end_mat A Cs proj (u l)) f i j
                        (rh_clock_tag_cuts_cut proj y j))) IN
            rh_clock_tag_confined A spec (rh_clock_params_m p)
              ((:momentum) DIFF rh_clock_tag_scene_endpoint s)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_FIELD_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_TAG_CORRECTION_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:rh_clock_letter->B` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `rh_clock_is_correction p (Cs:C->bool)
                 (rh_clock_tag_scene_time s) f (:B->B)` THEN
  REWRITE_TAC[rh_clock_is_correction] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`rh_clock_tag_end (k:K ring) (A:B ring) alg`;
    `\l. rh_clock_tag_end_mat (A:B ring) (Cs:C->bool) (proj:C->B->B)
           ((v:rh_clock_letter->B) l)`])) THEN
  (MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`; `Cs:C->bool`;
                 `rh_clock_tag_scene_cone (s:(C)rh_clock_tag_scene)`;
                 `proj:C->B->B`] RH_CLOCK_TAG_END_MAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (REWRITE_TAC[rh_clock_criterion] THEN
  DISCH_THEN(MP_TAC o SPEC
   `rh_clock_tag_speed_grade (k:K ring) (A:B ring) alg spec p (Cs:C->bool) s
      forward target`)) THEN
  (ANTS_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_TAG_SPEED_POT; rh_clock_tag_cuts; RH_CLOCK_TAG_CORRECTION_WINDOW];
    ALL_TAC]) THEN
  (DISCH_THEN(X_CHOOSE_THEN `X:C->C->B->B` (X_CHOOSE_THEN `Y:C->C->B->B`
    STRIP_ASSUME_TAC))) THEN
  (SUBGOAL_THEN `(v:rh_clock_letter->B) rh_clock_letter_bit IN ring_carrier A`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (UNDISCH_THEN
   `(v:rh_clock_letter->B) rh_clock_letter_bit = u rh_clock_letter_bit`
   SUBST_ALL_TAC) THEN
  (MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`; `Cs:C->bool`;
                 `rh_clock_tag_scene_cone (s:(C)rh_clock_tag_scene)`;
                 `proj:C->B->B`] RH_CLOCK_TAG_CORRECTION_MAT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `gm:K`]
         RH_CLOCK_TAG_CORRECTION_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_TAG_CORRECTION_END_APPLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_TAG_CORRECTION_PROJ) THEN
  SUBGOAL_THEN
   `rh_clock_expr_eval (rh_clock_tag_end k A alg) Cs
      (\l. rh_clock_tag_end_mat A Cs proj ((v:rh_clock_letter->B) l)) f IN
    rh_clock_matrix (rh_clock_tag_end (k:K ring) (A:B ring) alg) (Cs:C->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_EXPR_EVAL THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_clock_expr_eval (rh_clock_tag_end k A alg) Cs
      (\l. rh_clock_tag_end_mat A Cs proj ((u:rh_clock_letter->B) l)) f =
    rh_clock_matrix_smul (rh_clock_tag_end k A alg) Cs
      (RESTRICTION (ring_carrier A)
        (\x. ring_mul A ((alg:K->B) (ring_pow k gm (rh_clock_params_d p))) x))
      (rh_clock_expr_eval (rh_clock_tag_end (k:K ring) (A:B ring) alg)
        (Cs:C->bool)
        (\l. rh_clock_tag_end_mat A Cs (proj:C->B->B)
               ((v:rh_clock_letter->B) l)) f)`
  SUBST1_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
      [`rh_clock_tag_end (k:K ring) (A:B ring) alg`; `Cs:C->bool`;
       `rh_clock_letter_scaled`; `f:(C,rh_clock_letter)rh_clock_expr`;
       `rh_clock_params_d p`;
       `\l. rh_clock_tag_end_mat (A:B ring) (Cs:C->bool) (proj:C->B->B)
              ((v:rh_clock_letter->B) l)`;
       `RESTRICTION (ring_carrier A) (\x. ring_mul (A:B ring) ((alg:K->B) gm) x)`]
      RH_CLOCK_EXPR_HOMOGENEOUS_EVAL_SCALE)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_CLOCK_TAG_CORRECTION_EVAL_CONG THEN
    EXISTS_TAC `rh_clock_letters (rh_clock_params_big_b p)` THEN
    ASM_SMT_TAC[RING_POW];
    ALL_TAC]) THEN
  (ABBREV_TAC `E = rh_clock_expr_eval (rh_clock_tag_end (k:K ring) (A:B ring) alg)
        (Cs:C->bool)
        (\l. rh_clock_tag_end_mat A Cs (proj:C->B->B)
               ((v:rh_clock_letter->B) l)) f` THEN
  POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THEN
  (SUBGOAL_THEN
   `X IN rh_clock_matrix (rh_clock_tag_end (k:K ring) (A:B ring) alg)
           (Cs:C->bool) /\
    Y IN rh_clock_matrix (rh_clock_tag_end (k:K ring) (A:B ring) alg)
           (Cs:C->bool)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RH_CLOCK_TAG_SPEED_POT) THEN
    ASM_REWRITE_TAC[rh_clock_pot] THEN ASM SET_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!M jj x. M IN rh_clock_matrix (rh_clock_tag_end (k:K ring) (A:B ring) alg)
                    (Cs:C->bool) /\
             jj IN Cs /\ x IN ring_carrier A
             ==> (M:C->C->B->B) i jj x IN ring_carrier A`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_CLOCK_TAG_CORRECTION_MATRIX_IN_CARRIER]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!jj. jj IN Cs
                     ==> rh_clock_tag_cuts_cut (proj:C->B->B) y jj IN
                         ring_carrier (A:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_clock_tag_cuts_cut]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_sum A Cs
      (\j. rh_clock_matrix_smul (rh_clock_tag_end k A alg) Cs
             (RESTRICTION (ring_carrier A)
               (\x. ring_mul A ((alg:K->B) (ring_pow k gm (rh_clock_params_d p))) x))
             (E:C->C->B->B) i j (rh_clock_tag_cuts_cut (proj:C->B->B) y j)) =
    ring_mul A (alg (ring_pow (k:K ring) gm (rh_clock_params_d p)))
      (ring_sum (A:B ring) (Cs:C->bool)
         (\j. E i j (rh_clock_tag_cuts_cut proj y j)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum A Cs
        (\j. ring_mul A ((alg:K->B) (ring_pow k gm (rh_clock_params_d p)))
               ((E:C->C->B->B) i j (rh_clock_tag_cuts_cut (proj:C->B->B) y j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL_APPLY; RESTRICTION];
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_POW]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_sum A Cs
      (\j. rh_clock_tag_end_mat A Cs proj ((u:rh_clock_letter->B) rh_clock_letter_bit) i j
             (rh_clock_tag_cuts_cut (proj:C->B->B) y j)) =
    rh_clock_tag_cuts_cut proj (ring_mul (A:B ring) (u rh_clock_letter_bit) y) (i:C)`
  (LABEL_TAC "cs") THENL
   [MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
                   `spec:num->B->momentum->bool`; `Cs:C->bool`;
                   `rh_clock_tag_scene_cone (s:(C)rh_clock_tag_scene)`;
                   `proj:C->B->B`; `(u:rh_clock_letter->B) rh_clock_letter_bit`;
                   `y:B`] RH_CLOCK_TAG_CUTS_MAT_SMUL_CUT) THEN
    ASM_SIMP_TAC[RH_CLOCK_TAG_CUTS_MAT_APPLY];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_clock_tag_cuts_cut (proj:C->B->B)
      (ring_mul A ((alg:K->B) (ring_pow k gm (rh_clock_params_d p)))
        (ring_mul A ((u:rh_clock_letter->B) rh_clock_letter_bit) y)) i =
    ring_mul A (alg (ring_pow (k:K ring) gm (rh_clock_params_d p)))
      (rh_clock_tag_cuts_cut proj (ring_mul (A:B ring) (u rh_clock_letter_bit) y)
         (i:C))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[rh_clock_tag_cuts_cut; RING_MUL; RING_POW];
    ALL_TAC]) THEN
  (REMOVE_THEN "cs" (SUBST1_TAC o SYM)) THEN
  (ASM_SIMP_TAC[GSYM RING_SUB_LDISTRIB; RING_POW; RING_SUM]) THEN
  (MP_TAC(ISPECL [`k:K ring`; `rh_clock_params_m p`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`; `rh_clock_params_m p`;
                 `(:momentum) DIFF rh_clock_tag_scene_endpoint (s:(C)rh_clock_tag_scene)`]
         RH_CLOCK_TAG_CONFINED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "conf")) THEN
  (USE_THEN "conf" (fun th -> MATCH_MP_TAC (el 5 (CONJUNCTS th))) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC]) THEN
  (W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  (W(fun (asl,w) ->
   let l = lhand w in
   SUBGOAL_THEN (mk_eq(l,
     `ring_sum (A:B ring) (Cs:C->bool)
        (\j. ring_add A ((X:C->C->B->B) i j
                           (rh_clock_tag_cuts_cut (proj:C->B->B) y j))
                        ((Y:C->C->B->B) i j (rh_clock_tag_cuts_cut proj y j)))`))
   SUBST1_TAC) THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `jj:C` THEN DISCH_TAC THEN
    REWRITE_TAC[ring_sub] THEN
    FIRST_ASSUM(fun th ->
      if is_eq (concl th) && free_in `X:C->C->B->B` (concl th) &&
         free_in `E:C->C->B->B` (concl th)
      then MP_TAC(AP_THM (AP_THM (AP_THM th `i:C`) `jj:C`)
                    `rh_clock_tag_cuts_cut (proj:C->B->B) y jj`)
      else NO_TAC) THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_APPLY];
    ALL_TAC]) THEN
  (ASM_SIMP_TAC[RING_SUM_ADD]) THEN
  (USE_THEN "conf" (fun th -> MATCH_MP_TAC (el 2 (CONJUNCTS th))) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_TAG_SPEED_FULL_DISCARD];
    MATCH_MP_TAC RH_CLOCK_TAG_SPEED_SLOW_DISCARD THEN
    ASM_SMT_TAC[]]));;
