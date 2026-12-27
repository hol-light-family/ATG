(* ========================================================================= *)
(* Basic lemmas on the axioms of virtual spectral algebras (of the ERH       *)
(* paper): spectra of 0, scalar multiples, negation and differences,         *)
(* passing a tag, the tag function tau, and the product rule in terms of     *)
(* tau.                                                                      *)
(*                                                                           *)
(* Encoding (RH/rh_activation_transfer_defs.ml): a spectral algebra is the   *)
(* data (k, m, A, alg, spec) with the polymorphic predicate                  *)
(* rh_spectral_algebra k m A alg spec (a field k on a type K, the carrier    *)
(* ring A on a type B, the algebra map alg, spectra                          *)
(* spec : num -> B -> momentum -> bool). Passing the tag i is                *)
(* rh_spectral_algebra_pass spec i x P and the tag function tau is           *)
(* rh_spectral_algebra_tau spec m x P. The scalar action c x is              *)
(* ring_mul A (alg c) x; -x, x - y, x * y, finite sums are ring_neg,         *)
(* ring_sub, ring_mul, ring_sum (over a FINITE set of any type). The sum     *)
(* relation of momenta is rh_momentum_sums_to X Y P, the zero momentum is    *)
(* rh_momentum_zero.                                                         *)
(* Elements x, y and scalars c are in the carriers; the lemma that does not  *)
(* use the axioms (RH_SPECTRAL_ALGEBRA_PASS_LE_TAU) is stated without the    *)
(* predicate and without carrier hypotheses.                                 *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_momentum.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Spectra of special elements.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_SPECTRAL_ALGEBRA_AXIOMS = prove
 (`!(k:K ring) m (A:B ring) alg spec.
        rh_spectral_algebra k m A alg spec
        ==> field k /\ ring_homomorphism (k,A) alg /\
            (!x. x IN ring_carrier A ==> spec 0 x = {}) /\
            (!i j x. i <= j /\ x IN ring_carrier A
                     ==> spec i x SUBSET spec j x) /\
            (!i x. x IN ring_carrier A ==> spec i x SUBSET spec m x) /\
            (!x. x IN ring_carrier A ==> (spec m x = {} <=> x = ring_0 A)) /\
            spec m (ring_1 A) SUBSET {rh_momentum_zero} /\
            (!i x y. x IN ring_carrier A /\ y IN ring_carrier A
                     ==> spec i (ring_add A x y) SUBSET spec i x UNION spec i y) /\
            (!i c x. c IN ring_carrier k /\ x IN ring_carrier A
                     ==> spec i (ring_mul A (alg c) x) SUBSET spec i x) /\
            (!i x y P. x IN ring_carrier A /\ y IN ring_carrier A /\
                       P IN spec i (ring_mul A x y)
                       ==> ?X Y a b. rh_momentum_sums_to X Y P /\
                                     X IN spec (a + 1) x /\
                                     Y IN spec (b + 1) y /\
                                     a < i /\ b < i /\
                                     (~(X = rh_momentum_zero) \/
                                      ~(Y = rh_momentum_zero)
                                      ==> a + b < i))`,
  ASM_SMT_TAC[rh_spectral_algebra]);;

let RH_SPECTRAL_ALGEBRA_SPEC_ZERO = prove
 (`!(k:K ring) m (A:B ring) alg spec i.
        rh_spectral_algebra k m A alg spec ==> spec i (ring_0 A) = {}`,
  ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS; RING_0]);;

let RH_SPECTRAL_ALGEBRA_SPEC_SMUL = prove
 (`!(k:K ring) m (A:B ring) alg spec i c x.
        rh_spectral_algebra k m A alg spec /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\ x IN ring_carrier A
        ==> spec i (ring_mul A (alg c) x) = spec i x`,
  ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS; FIELD_UNIT;
    RING_HOMOMORPHISM_IN_CARRIER; RING_INV; RING_MUL_ASSOC; RING_HOMOMORPHISM_MUL;
    RING_MUL_LINV; RING_HOMOMORPHISM_1; RING_MUL_LID; RING_MUL]);;

let RH_SPECTRAL_ALGEBRA_SPEC_NEG = prove
 (`!(k:K ring) m (A:B ring) alg spec i x.
        rh_spectral_algebra k m A alg spec /\ x IN ring_carrier A
        ==> spec i (ring_neg A x) = spec i x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_1; RING_1; RING_MUL_LNEG;
              RING_MUL_LID; RH_SPECTRAL_ALGEBRA_SPEC_SMUL; RING_NEG;
              RING_NEG_EQ_0]);;

let RH_SPECTRAL_ALGEBRA_SPEC_SUB = prove
 (`!(k:K ring) m (A:B ring) alg spec i x y.
        rh_spectral_algebra k m A alg spec /\
        x IN ring_carrier A /\ y IN ring_carrier A
        ==> spec i (ring_sub A x y) SUBSET spec i x UNION spec i y`,
  ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS; ring_sub; RH_SPECTRAL_ALGEBRA_SPEC_NEG;
    RING_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Passing tags.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_SPECTRAL_ALGEBRA_PASS_BOT = prove
 (`!(k:K ring) m (A:B ring) alg spec x P.
        rh_spectral_algebra k m A alg spec /\ x IN ring_carrier A
        ==> rh_spectral_algebra_pass spec 0 x P`,
  ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_AXIOMS; rh_spectral_algebra_pass]);;

let RH_SPECTRAL_ALGEBRA_PASS_ZERO = prove
 (`!(k:K ring) m (A:B ring) alg spec i P.
        rh_spectral_algebra k m A alg spec
        ==> rh_spectral_algebra_pass spec i (ring_0 A) P`,
  REWRITE_TAC[rh_spectral_algebra_pass] THEN
  MESON_TAC[RH_SPECTRAL_ALGEBRA_SPEC_ZERO; NOT_IN_EMPTY]);;

let RH_SPECTRAL_ALGEBRA_PASS_SUM = prove
 (`!(k:K ring) m (A:B ring) alg spec i (s:I->bool) f P.
        rh_spectral_algebra k m A alg spec /\ FINITE s /\
        (!u. u IN s ==> f u IN ring_carrier A /\
                        rh_spectral_algebra_pass spec i (f u) P)
        ==> rh_spectral_algebra_pass spec i (ring_sum A s f) P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES; RH_SPECTRAL_ALGEBRA_PASS_ZERO]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:I`; `t:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[RING_SUM_CLAUSES;
    rh_spectral_algebra_pass; RING_SUM]);;

let RH_SPECTRAL_ALGEBRA_PASS_TAU = prove
 (`!(k:K ring) m (A:B ring) alg spec x P.
        rh_spectral_algebra k m A alg spec /\ x IN ring_carrier A
        ==> rh_spectral_algebra_pass spec
              (rh_spectral_algebra_tau spec m x P) x P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  SPEC_TAC(`m:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[rh_spectral_algebra_tau; rh_spectral_algebra_pass]);;

let RH_SPECTRAL_ALGEBRA_PASS_OF_LE = prove
 (`!(k:K ring) m (A:B ring) alg spec i j x P.
        rh_spectral_algebra k m A alg spec /\ x IN ring_carrier A /\
        rh_spectral_algebra_pass spec j x P /\ i <= j
        ==> rh_spectral_algebra_pass spec i x P`,
  ASM_SMT_TAC[rh_spectral_algebra_pass; RH_SPECTRAL_ALGEBRA_AXIOMS]);;

let RH_SPECTRAL_ALGEBRA_PASS_ADD = prove
 (`!(k:K ring) m (A:B ring) alg spec i x y P.
        rh_spectral_algebra k m A alg spec /\
        x IN ring_carrier A /\ y IN ring_carrier A /\
        rh_spectral_algebra_pass spec i x P /\
        rh_spectral_algebra_pass spec i y P
        ==> rh_spectral_algebra_pass spec i (ring_add A x y) P`,
  ASM_SMT_TAC[rh_spectral_algebra_pass; RH_SPECTRAL_ALGEBRA_AXIOMS]);;

let RH_SPECTRAL_ALGEBRA_PASS_SUB = prove
 (`!(k:K ring) m (A:B ring) alg spec i x y P.
        rh_spectral_algebra k m A alg spec /\
        x IN ring_carrier A /\ y IN ring_carrier A /\
        rh_spectral_algebra_pass spec i x P /\
        rh_spectral_algebra_pass spec i y P
        ==> rh_spectral_algebra_pass spec i (ring_sub A x y) P`,
  ASM_SMT_TAC[rh_spectral_algebra_pass; RH_SPECTRAL_ALGEBRA_SPEC_SUB]);;

let RH_SPECTRAL_ALGEBRA_PASS_SMUL = prove
 (`!(k:K ring) m (A:B ring) alg spec i c x P.
        rh_spectral_algebra k m A alg spec /\
        c IN ring_carrier k /\ x IN ring_carrier A /\
        rh_spectral_algebra_pass spec i x P
        ==> rh_spectral_algebra_pass spec i (ring_mul A (alg c) x) P`,
  ASM_SMT_TAC[rh_spectral_algebra_pass; RH_SPECTRAL_ALGEBRA_AXIOMS]);;

let RH_SPECTRAL_ALGEBRA_PASS_LE_TAU = prove
 (`!(spec:num->B->momentum->bool) m i x P.
        rh_spectral_algebra_pass spec i x P /\ i <= m
        ==> i <= rh_spectral_algebra_tau spec m x P`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[rh_spectral_algebra_tau]);;

let RH_SPECTRAL_ALGEBRA_TAU_LT = prove
 (`!(k:K ring) m (A:B ring) alg spec i x P.
        rh_spectral_algebra k m A alg spec /\ x IN ring_carrier A /\
        P IN spec i x
        ==> rh_spectral_algebra_tau spec m x P < i`,
  ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_PASS_OF_LE; RH_SPECTRAL_ALGEBRA_PASS_TAU;
    rh_spectral_algebra_pass]);;

(* ------------------------------------------------------------------------- *)
(* The product rule in terms of tau.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_SPECTRAL_ALGEBRA_SPEC_MUL = prove
 (`!(k:K ring) m (A:B ring) alg spec i x y P.
        rh_spectral_algebra k m A alg spec /\
        x IN ring_carrier A /\ y IN ring_carrier A /\
        P IN spec i (ring_mul A x y)
        ==> ?X Y. X IN spec m x /\ Y IN spec m y /\
                  rh_momentum_sums_to X Y P /\
                  MAX (rh_spectral_algebra_tau spec m x X)
                      (rh_spectral_algebra_tau spec m y Y) < i /\
                  (~(X = rh_momentum_zero) \/ ~(Y = rh_momentum_zero)
                   ==> rh_spectral_algebra_tau spec m x X +
                       rh_spectral_algebra_tau spec m y Y < i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `x:B`; `y:B`; `P:momentum`]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`X:momentum`; `Y:momentum`] THEN
  SUBGOAL_THEN `rh_spectral_algebra_tau spec m (x:B) X < a + 1 /\
                rh_spectral_algebra_tau spec m (y:B) Y < b + 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[RH_SPECTRAL_ALGEBRA_TAU_LT]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_SPECTRAL_ALGEBRA_PASS_MUL_OF_FORALL = prove
 (`!(k:K ring) m (A:B ring) alg spec i x y P.
        rh_spectral_algebra k m A alg spec /\
        x IN ring_carrier A /\ y IN ring_carrier A /\
        (!X Y. X IN spec m x /\ Y IN spec m y /\ rh_momentum_sums_to X Y P
               ==> i <= MAX (rh_spectral_algebra_tau spec m x X)
                            (rh_spectral_algebra_tau spec m y Y) \/
                   ((~(X = rh_momentum_zero) \/ ~(Y = rh_momentum_zero)) /\
                    i <= rh_spectral_algebra_tau spec m x X +
                         rh_spectral_algebra_tau spec m y Y))
        ==> rh_spectral_algebra_pass spec i (ring_mul A x y) P`,
  ASM_SMT_TAC[rh_spectral_algebra_pass; RH_SPECTRAL_ALGEBRA_SPEC_MUL]);;
