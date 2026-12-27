(* ========================================================================= *)
(* Support file of Beal/beal_jets_stage_rings.ml and the files above it:     *)
(* THE DECODING OF A FINITE RING ON CODES.                                   *)
(* The stage rings of Beal/beal_jets_stage_rings.ml (truncated Witt vectors  *)
(* of R/p, the quotients R/p^n, their tensor products with the ring of       *)
(* integers) are value rings of probes and of frames: they must be           *)
(* (idx)rings, and they are built as rings of cosets, of sequences and of    *)
(* tensors. Beal/beal_lib_ix.ml moves a finite ring r:A ring to its copy     *)
(* beal_ix_ring r on idx by the code beal_ix_code (ring_carrier r). This     *)
(* file adds the inverse of the code and the statements with which a map of  *)
(* the rings is moved to the copies.                                         *)
(*                                                                           *)
(*   beal_jets_ix_dec r c          the element of the finite ring r:A ring   *)
(*                                 with the code c (chosen by @)             *)
(*                                                                           *)
(* Encoding. beal_jets_ix_dec r c = @x. x IN ring_carrier r /\               *)
(* beal_ix_code (ring_carrier r) x = c. For a finite ring the code and its   *)
(* inverse are ring isomorphisms between r and beal_ix_ring r                *)
(* (BEAL_JETS_IX_ISO): every statement about a map that is conjugated with   *)
(* codes reduces by it to the statement about the map of the rings.          *)
(* A map f from r into s is moved as follows (no further constants):         *)
(*   from the copy of r to the copy of s   \c. beal_ix_code (ring_carrier s) *)
(*                                             (f (beal_jets_ix_dec r c))    *)
(*   from a ring on idx to the copy of s   \x. beal_ix_code (ring_carrier s) *)
(*                                             (f x)                         *)
(*   from the copy of r to a ring on idx   \c. f (beal_jets_ix_dec r c)      *)
(* Junk. For an infinite ring, and for c outside the carrier of the copy,    *)
(* the value is unspecified: every statement has FINITE (ring_carrier r)     *)
(* and the element in the carrier.                                           *)
(* Inputs: Beal/beal_lib_ix.ml (beal_ix_code, beal_ix_ring, BEAL_IX_RING,    *)
(* BEAL_IX_CODE_INJ); Library/ringtheory.ml.                                 *)
(* Used in Beal/beal_jets_stage_rings.ml (the rings T, X, Q on codes and     *)
(* the maps between them), Beal/beal_jets_main.ml, Beal/beal_jets_tap.ml.    *)
(* Arithmetic priority: real. The natural-number binder n is annotated.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_ix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The inverse of the code of a finite ring.                                 *)
(* ------------------------------------------------------------------------- *)

(* The element with a given code *)
let beal_jets_ix_dec = new_definition
 `beal_jets_ix_dec (r:A ring) (c:idx) =
    @x. x IN ring_carrier r /\ beal_ix_code (ring_carrier r) x = c`;;

(* The code of an element lies in the copy *)
let BEAL_JETS_IX_CODE_IN = prove
 (`!(r:A ring) x.
        FINITE (ring_carrier r) /\ x IN ring_carrier r
        ==> beal_ix_code (ring_carrier r) x IN ring_carrier (beal_ix_ring r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_IX_RING) THEN
  REWRITE_TAC[RING_ISOMORPHISM] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE]);;

(* The inverse of the code on the codes of elements *)
let BEAL_JETS_IX_DEC_CODE = prove
 (`!(r:A ring) x.
        FINITE (ring_carrier r) /\ x IN ring_carrier r
        ==> beal_jets_ix_dec r (beal_ix_code (ring_carrier r) x) = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_ix_dec] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:A` THEN REWRITE_TAC[] THEN
  EQ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN STRIP_TAC THEN
  ASM_MESON_TAC[BEAL_IX_CODE_INJ]);;

(* The inverse of the code on the copy: typing, and the code of the value *)
let BEAL_JETS_IX_DEC = prove
 (`!(r:A ring) c.
        FINITE (ring_carrier r) /\ c IN ring_carrier (beal_ix_ring r)
        ==> beal_jets_ix_dec r c IN ring_carrier r /\
            beal_ix_code (ring_carrier r) (beal_jets_ix_dec r c) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_IX_RING) THEN
  REWRITE_TAC[RING_ISOMORPHISM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `c:idx`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[BEAL_JETS_IX_DEC_CODE]);;

(* The code and its inverse are ring isomorphisms between a finite ring and  *)
(* its copy on idx                                                           *)
let BEAL_JETS_IX_ISO = prove
 (`!r:A ring.
        FINITE (ring_carrier r)
        ==> ring_isomorphisms (r,beal_ix_ring r)
              (beal_ix_code (ring_carrier r),beal_jets_ix_dec r)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[RING_ISOMORPHISMS] THEN
  ASM_SIMP_TAC[BEAL_JETS_IX_DEC_CODE; BEAL_JETS_IX_DEC] THEN
  MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
  ASM_SIMP_TAC[BEAL_IX_RING]);;

(* The inverse of the code is a ring homomorphism from the copy *)
let BEAL_JETS_IX_DEC_HOM = prove
 (`!r:A ring.
        FINITE (ring_carrier r)
        ==> ring_homomorphism (beal_ix_ring r,r) (beal_jets_ix_dec r)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BEAL_JETS_IX_ISO) THEN
  SIMP_TAC[ring_isomorphisms]);;

(* The natural numbers of the copy *)
let BEAL_JETS_IX_OF_NUM = prove
 (`!(r:A ring) (n:num).
        FINITE (ring_carrier r)
        ==> ring_of_num (beal_ix_ring r) n =
            beal_ix_code (ring_carrier r) (ring_of_num r n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_IX_RING) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* The code of an element is zero only for zero *)
let BEAL_JETS_IX_CODE_EQ_ZERO = prove
 (`!(r:A ring) x.
        FINITE (ring_carrier r) /\ x IN ring_carrier r
        ==> (beal_ix_code (ring_carrier r) x = ring_0 (beal_ix_ring r) <=>
             x = ring_0 r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0 (beal_ix_ring (r:A ring)) =
    beal_ix_code (ring_carrier r) (ring_0 r)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_IX_RING) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    SIMP_TAC[ring_homomorphism];
    MATCH_MP_TAC BEAL_IX_CODE_INJ THEN ASM_REWRITE_TAC[RING_0]]);;

type_invention_error := false;;
