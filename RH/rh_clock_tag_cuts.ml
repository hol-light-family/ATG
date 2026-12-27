(* ========================================================================= *)
(* Linear matrices attached to angular cuts (used within a tag test on a     *)
(* high-digit job, section Commuting operators and the integral circuit of   *)
(* the ERH paper). The cuts preserve spectral bounds at every tag;           *)
(* idempotence and orthogonality are not required.                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A spectral algebra is the data (k, A, alg, spec) of                    *)
(*    RH/rh_activation_transfer_defs.ml (k:K ring, the carrier ring          *)
(*    A:B ring, the algebra map alg, the spectra spec). The predicate        *)
(*    rh_clock_tag_cuts uses neither the level m nor the spectral algebra    *)
(*    axioms, so it takes neither; the theorems that use it assume           *)
(*    rh_spectral_algebra k m A alg spec.                                    *)
(*  - The cells are a finite set Cs:C->bool; the cuts are a function         *)
(*    proj:C->B->B, k-linear on the cells (module_homomorphism of            *)
(*    algebra_module (k,A) alg). That they are cuts for the cones is the     *)
(*    predicate rh_clock_tag_cuts k A alg spec Cs cone proj (FINITE Cs,      *)
(*    linearity, then: the cuts of x sum to x, and the spectrum of a cut     *)
(*    of x lies in that of x and in the cone of the cell), stated for        *)
(*    cells in Cs and elements of the carrier.                               *)
(*  - The vector of the cuts of x is rh_clock_tag_cuts_cut proj x =          *)
(*    \i. proj i x.                                                          *)
(*  - The matrix of u is rh_clock_tag_cuts_mat A proj u = \i j x. proj i     *)
(*    (u times x), a matrix of k-linear maps of A. A matrix M acting on a    *)
(*    vector v is the ring_sum over j of M i j (v j).                        *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_defs.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let rh_clock_tag_cuts = new_definition
 `rh_clock_tag_cuts (k:K ring) (A:B ring) (alg:K->B)
                    (spec:num->B->momentum->bool) (Cs:C->bool)
                    (cone:C->momentum->bool) (proj:C->B->B) <=>
    FINITE Cs /\
    (!i. i IN Cs
         ==> module_homomorphism k
               (algebra_module (k,A) alg,algebra_module (k,A) alg) (proj i)) /\
    (!x. x IN ring_carrier A ==> ring_sum A Cs (\i. proj i x) = x) /\
    (!i r x. i IN Cs /\ x IN ring_carrier A
             ==> spec r (proj i x) SUBSET spec r x INTER cone i)`;;

let rh_clock_tag_cuts_cut = new_definition
 `rh_clock_tag_cuts_cut (proj:C->B->B) (x:B) = \i. proj i x`;;

let rh_clock_tag_cuts_mat = new_definition
 `rh_clock_tag_cuts_mat (A:B ring) (proj:C->B->B) (u:B) =
    \(i:C) (j:C) (x:B). proj i (ring_mul A u x)`;;

let RH_CLOCK_TAG_CUTS_HOM_SUM = prove
 (`!(A:B ring) (f:B->B) (s:C->bool) g.
        group_homomorphism (ring_additive_group A,ring_additive_group A) f /\
        FINITE s /\ (!l. l IN s ==> g l IN ring_carrier A)
        ==> f (ring_sum A s g) = ring_sum A s (\l. f (g l))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; RING_SUM]);;

let RH_CLOCK_TAG_CUTS_SUM_PROJ = prove
 (`!(k:K ring) (A:B ring) (alg:K->B) spec (Cs:C->bool) cone proj i u y.
        rh_clock_tag_cuts k A alg spec Cs cone proj /\ i IN Cs /\
        u IN ring_carrier A /\ y IN ring_carrier A
        ==> ring_sum A Cs (\l. proj i (ring_mul A u (proj l y))) =
            proj i (ring_mul A u y)`,
  REWRITE_TAC[rh_clock_tag_cuts; module_homomorphism; algebra_module] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. l IN Cs ==> group_homomorphism
                      (ring_additive_group A,ring_additive_group A)
                      ((proj:C->B->B) l)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!l y. l IN Cs /\ y IN ring_carrier A
                      ==> (proj:C->B->B) l y IN ring_carrier A`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `l:C`) THEN
    ASM_REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                    FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_CLOCK_TAG_CUTS_HOM_SUM; RING_MUL] THEN
  ASM_SMT_TAC[RING_SUM_LMUL]);;

let RH_CLOCK_TAG_CUTS_MAT_APPLY = prove
 (`!(A:B ring) (proj:C->B->B) u x i j.
        rh_clock_tag_cuts_mat A proj u i j x = proj i (ring_mul A u x)`,
  REWRITE_TAC[rh_clock_tag_cuts_mat]);;

let RH_CLOCK_TAG_CUTS_MAT_SMUL_CUT = prove
 (`!(k:K ring) (A:B ring) (alg:K->B) spec (Cs:C->bool) cone proj u x.
        field k /\ ring_homomorphism (k,A) alg /\
        rh_clock_tag_cuts k A alg spec Cs cone proj /\
        u IN ring_carrier A /\ x IN ring_carrier A
        ==> !i. i IN Cs
                ==> ring_sum A Cs
                      (\j. rh_clock_tag_cuts_mat A proj u i j
                             (rh_clock_tag_cuts_cut proj x j)) =
                    rh_clock_tag_cuts_cut proj (ring_mul A u x) i`,
  ASM_SIMP_TAC[rh_clock_tag_cuts_mat; rh_clock_tag_cuts_cut;
    RH_CLOCK_TAG_CUTS_SUM_PROJ]);;
