(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: the cyclic frame. For an      *)
(* inverse-stable finite set r of algebraic numbers and a Galois number      *)
(* field k containing a root w of the shape, the rows                        *)
(* beal_cyclic_shape_row s w z of the n-th roots z in k of the elements of r *)
(* form a tight frame in every complex embedding: every such row is framed   *)
(* with the constant CARD zz / 2 <= n CARD r / 2                             *)
(* (BEAL_CYCLIC_BRIDGE_CYCLIC_FRAMED).                                       *)
(*                                                                           *)
(*   beal_cyclic_bridge_orbit_closed k s w zz                                *)
(*                                     the symmetries and exclusions of a    *)
(*                                     finite set zz in k that are needed    *)
(*                                     for a frame                           *)
(*   beal_cyclic_bridge_k z            inv(1 + |z|^2)                        *)
(*   beal_cyclic_bridge_u w            the pair (1,w)                        *)
(*   BEAL_CYCLIC_BRIDGE_FRAME_EQ       the four entries of the frame sum     *)
(*   BEAL_CYCLIC_BRIDGE_ORBIT_FRAMED   the rows of the elements of zz are    *)
(*                                     framed with the constant CARD zz / 2  *)
(*   BEAL_CYCLIC_BRIDGE_CYCLIC_FRAMED  the cyclic frame                      *)
(*                                                                           *)
(* Encoding: as in Beal/beal_cyclic_bridge_frame.ml. In addition:            *)
(* - The set of the roots is a FINITE set zz of complex numbers inside k;    *)
(*   sums over it are vsum zz.                                               *)
(* - k is inside the algebraic numbers (BEAL_SPECTRAL_FIELD_ALGEBRAIC), so   *)
(*   the inverse stability is beal_cyclic_inverse_stable w r and that z^n is *)
(*   in r is z pow n IN r.                                                   *)
(* - The entries of a matrix equation are written out: two equations for a   *)
(*   row (BEAL_CYCLIC_BRIDGE_ROW_EQ), four for a matrix                      *)
(*   (BEAL_CYCLIC_BRIDGE_TARGET_EQ, _FRAME_EQ).                              *)
(* - beal_cyclic_bridge_orbit_closed is not beal_cyclic_bridge_orbit of      *)
(*   Beal/beal_cyclic_bridge_frame.ml. Its conjuncts are the typing (w in k, *)
(*   zz a finite set of elements of k) and then four conditions, called      *)
(*   root, regular, rotate, galois in the comments.                          *)
(* - BEAL_CYCLIC_BRIDGE_SUM_PERM is for sets of complex numbers and a map g  *)
(*   that is injective on the set.                                           *)
(* - BEAL_CYCLIC_BRIDGE_K_ID, _K_INV, _ROW_EQ, _TARGET_EQ, _SLOPE_SWAP are   *)
(*   identities of complex numbers.                                          *)
(* - The extension of an automorphism of k to the algebraic numbers that     *)
(*   BEAL_CYCLIC_BRIDGE_CYCLIC_FRAMED needs is                               *)
(*   BEAL_CYCLIC_SUPPORT_EXTEND_ENDO (Beal/beal_cyclic_support_extend.ml).   *)
(* - BEAL_CYCLIC_BRIDGE_CYCLIC_FRAMED: when zz is empty the constant is 0    *)
(*   and nothing is asserted.                                                *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_bridge_frame.ml (beal_cyclic_bridge_framed,      *)
(* beal_cyclic_bridge_size), Beal/beal_cyclic_global.ml                      *)
(* (beal_cyclic_inverse_stable), Beal/beal_cyclic_shape.ml                   *)
(* (BEAL_CYCLIC_SHAPE_ROOT_CASES, _ROOT_CONJ, _ROOT_CONJ_NE),                *)
(* Beal/beal_cyclic_support_extend.ml. The lemmas _ROOT_MAP, _ROW_IN,        *)
(* _MAP_ROW of this file are BEAL_CYCLIC_BRIDGE_BOUNDS_ROOT_MAP, _ROW_IN,    *)
(* _MAP_ROW of Beal/beal_cyclic_bridge_frame.ml.                             *)
(* Lemmas of the proofs: BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_HOM_INJ, _HOM_NORM, *)
(* _ROOT_MAP, _CONJ_AUT, _ROW_IN, _MAP_ROW, _ROWS, _POINT, _SPLIT, _ENTRY,   *)
(* _REINDEX, _GAL_SLOPE.                                                     *)
(* The proofs.                                                               *)
(* - BEAL_CYCLIC_BRIDGE_SUM_ROTATE: the invariance of the sum S under        *)
(*   z -> eta z reads (sg eta) S = S, and sg eta /= 1 gives S = 0; the norm  *)
(*   of sg eta and the injectivity of sg are                                 *)
(*   BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_HOM_NORM and _HOM_INJ.                  *)
(* - BEAL_CYCLIC_BRIDGE_SUM_DIAG: the automorphism ta with                   *)
(*   sg (ta x) = conj (sg x) is BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_CONJ_AUT: sg *)
(*   and its conjugate agree on k with elements ta1, ta2 of the Galois group *)
(*   (BEAL_SPECTRAL_GAL_OF_EMBEDDING) and ta = inverse ta1 o ta2.            *)
(* - BEAL_CYCLIC_BRIDGE_FRAME_EQ: one entry is the lemma _ENTRY for          *)
(*   arbitrary complex a, b, used four times; its summand is _POINT and the  *)
(*   sum _SPLIT; the image of a row of the cover under a homomorphism and    *)
(*   BEAL_CYCLIC_SHAPE_ROOT_MAP are stated for homomorphisms of k (_MAP_ROW, *)
(*   _ROOT_MAP; with BEAL_CYCLIC_BRIDGE_ROW_EQ and BEAL_CYCLIC_SHAPE_Q_ROW:  *)
(*   _ROWS; _ROW_IN for the typing).                                         *)
(* - BEAL_CYCLIC_BRIDGE_ORBIT_FRAMED: the family is                          *)
(*   zf i = beal_cyclic_shape_row s w (f i) for an enumeration f of zz by    *)
(*   the indices i < CARD zz (HAS_SIZE_INDEX); the sums over the indices are *)
(*   the sums over zz (_REINDEX); the two cases of ta w = w are _GAL_SLOPE.  *)
(* - BEAL_CYCLIC_BRIDGE_CYCLIC_FRAMED: zz is {z | z in k, z^n in r}; it is   *)
(*   finite with at most n CARD r elements by HAS_SIZE_COMPLEX_ROOTS and     *)
(*   CARD_UNIONS_LE. The hypothesis t /= -1 is not used.                     *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_bridge_frame.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_support_extend.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* A sum over a finite set is invariant under a map of the set into itself   *)
(* that is injective on it                                                   *)
let BEAL_CYCLIC_BRIDGE_SUM_PERM = prove
 (`!(zz:complex->bool) (h:complex->complex) (g:complex->complex).
        FINITE zz /\
        (!x. x IN zz ==> g x IN zz) /\
        (!x y. x IN zz /\ y IN zz /\ g x = g y ==> x = y)
        ==> vsum zz (\x. h(g x)) = vsum zz h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (g:complex->complex) zz = zz` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[VSUM_IMAGE; o_DEF]);;

(* Symmetries and exclusions needed for a frame (the conjuncts: the typing,  *)
(* then root, regular, rotate, galois)                                       *)
let beal_cyclic_bridge_orbit_closed = new_definition
 `beal_cyclic_bridge_orbit_closed (k:complex ring) (s:beal_cyclic_shape)
                                  (w:complex) (zz:complex->bool) <=>
        w IN ring_carrier k /\ FINITE zz /\ zz SUBSET ring_carrier k /\
        beal_cyclic_shape_root s w /\
        (!z. z IN zz ==> ~(z = Cx(&0)) /\ ~(z = Cx(&1))) /\
        (!eta z. eta IN ring_carrier k /\
                 eta pow (beal_cyclic_shape_n s) = Cx(&1) /\ z IN zz
                 ==> eta * z IN zz) /\
        (!ta z. ta IN group_carrier
                       (galois_group (subfield_generated k {},k) I) /\
                z IN zz
                ==> (ta w = w ==> ta z IN zz) /\
                    (~(ta w = w) ==> inv(ta z) IN zz))`;;

let BEAL_CYCLIC_BRIDGE_EXISTS_ROTATION = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex).
        beal_spectral_field k /\ w IN ring_carrier k /\
        beal_cyclic_shape_root s w
        ==> ?eta:complex.
                eta IN ring_carrier k /\
                eta pow (beal_cyclic_shape_n s) = Cx(&1) /\
                ~(eta = Cx(&1))`,
  GEN_TAC THEN MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_n; beal_cyclic_shape_root;
              beal_cyclic_shape_e] THEN
  CONJ_TAC THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THENL
   [EXISTS_TAC `--Cx(&1)` THEN
    ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_CLOSED] THEN
    CONV_TAC COMPLEX_RING;
    EXISTS_TAC `w:complex` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    CONV_TAC COMPLEX_RING]);;

let beal_cyclic_bridge_k = new_definition
 `beal_cyclic_bridge_k (z:complex) = inv(Cx(&1) + Cx(norm z) pow 2)`;;

(* Ring homomorphisms of k into C: they are injective, map roots of unity    *)
(* to the unit circle, and map roots of the shape to roots                   *)
(* (BEAL_CYCLIC_SHAPE_ROOT_MAP of Beal/beal_cyclic_shape.ml is for           *)
(* homomorphisms of the algebraic numbers)                                   *)
let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_HOM_INJ = prove
 (`!(k:complex ring) (sg:complex->complex) (x:complex) (y:complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ sg x = sg y
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`x:complex`; `y:complex`] (el 6 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `x - y:complex` (el 11 (CONJUNCTS th)))) THEN
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_CLOSED; COMPLEX_SUB_0]);;

let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_HOM_NORM = prove
 (`!(k:complex ring) (sg:complex->complex) (eta:complex) (n:num).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        eta IN ring_carrier k /\ eta pow n = Cx(&1) /\ ~(n = 0)
        ==> norm(sg eta) = &1`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_HOM_CLAUSES; REAL_POW_EQ_1_IMP;
    REAL_ABS_NORM; COMPLEX_NORM_POW; COMPLEX_NORM_CX]);;

let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ROOT_MAP = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (sg:complex->complex) (w:complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        w IN ring_carrier k /\ beal_cyclic_shape_root s w
        ==> beal_cyclic_shape_root s (sg w)`,
  MATCH_ACCEPT_TAC BEAL_CYCLIC_BRIDGE_BOUNDS_ROOT_MAP);;

let BEAL_CYCLIC_BRIDGE_SUM_ROTATE = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex) (zz:complex->bool)
    (sg:complex->complex).
        beal_spectral_field k /\
        beal_cyclic_bridge_orbit_closed k s w zz /\
        ring_homomorphism (k,complex_ring) sg
        ==> vsum zz (\z. sg z * beal_cyclic_bridge_k (sg z)) = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_bridge_orbit_closed] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_EXISTS_ROTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "s1" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "smul" (el 7 (CONJUNCTS th))) THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FIELD_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `1` o el 0 o CONJUNCTS) THEN
  SUBGOAL_THEN `norm((sg:complex->complex) eta) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_HOM_NORM;
      BEAL_CYCLIC_SHAPE_N_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(eta = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_POW_ZERO; BEAL_CYCLIC_SHAPE_N_POS];
    ALL_TAC] THEN
  (* the sum is invariant under z -> eta z *)
  MP_TAC(ISPECL
   [`zz:complex->bool`;
    `\z:complex. (sg:complex->complex) z * beal_cyclic_bridge_k (sg z)`;
    `\z:complex. eta * z`] BEAL_CYCLIC_BRIDGE_SUM_PERM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_EQ_MUL_LCANCEL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum zz (\x. (sg:complex->complex)(eta * x) *
                 beal_cyclic_bridge_k (sg(eta * x))) =
    sg eta * vsum zz (\z. sg z * beal_cyclic_bridge_k (sg z))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN ASM_SMT_TAC[VSUM_EQ;
     beal_cyclic_bridge_k; COMPLEX_NORM_MUL; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((sg:complex->complex) eta = Cx(&1))` MP_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_HOM_INJ];
    CONV_TAC COMPLEX_RING]);;

let BEAL_CYCLIC_BRIDGE_K_ID = prove
 (`!z:complex.
        beal_cyclic_bridge_k z + Cx(norm z) pow 2 * beal_cyclic_bridge_k z =
        Cx(&1)`,
  GEN_TAC THEN REWRITE_TAC[beal_cyclic_bridge_k] THEN
  SUBGOAL_THEN `~(Cx(&1) + Cx(norm(z:complex)) pow 2 = Cx(&0))` MP_TAC THENL
   [ASM_SMT_TAC[CX_POW; CX_ADD; CX_INJ; REAL_LE_POW_2];
    CONV_TAC COMPLEX_FIELD]);;

let BEAL_CYCLIC_BRIDGE_K_INV = prove
 (`!z:complex.
        ~(z = Cx(&0))
        ==> beal_cyclic_bridge_k (inv(cnj z)) =
            Cx(norm z) pow 2 * beal_cyclic_bridge_k z`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cyclic_bridge_k; COMPLEX_NORM_INV; COMPLEX_NORM_CNJ;
              CX_INV] THEN
  SUBGOAL_THEN
   `~(Cx(norm(z:complex)) = Cx(&0)) /\
    ~(Cx(&1) + Cx(norm z) pow 2 = Cx(&0))`
  MP_TAC THENL
   [ASM_SMT_TAC[CX_INJ; COMPLEX_NORM_ZERO; CX_POW; CX_ADD; REAL_LE_POW_2];
    CONV_TAC COMPLEX_FIELD]);;

(* The automorphism ta with sg (ta x) = conj (sg x), for a Galois field: sg  *)
(* and its conjugate are automorphisms ta1, ta2 of k                         *)
(* (BEAL_SPECTRAL_GAL_OF_EMBEDDING) and ta = inverse ta1 o ta2               *)
let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_CONJ_AUT = prove
 (`!(k:complex ring) (sg:complex->complex).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        ring_homomorphism (k,complex_ring) sg
        ==> ?ta:complex->complex.
                ta IN group_carrier
                       (galois_group (subfield_generated k {},k) I) /\
                !x. x IN ring_carrier k ==> sg(ta x) = cnj(sg x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_RESTRICTION) THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:complex ring`; `g1:complex->complex`]
    BEAL_SPECTRAL_GAL_OF_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ta1:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`k:complex ring`;
    `RESTRICTION (ring_carrier k) (cnj o (g1:complex->complex))`]
    BEAL_SPECTRAL_GAL_OF_EMBEDDING) THEN
  ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `ta2:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `inverse (ta1:complex->complex) o (ta2:complex->complex)` THEN
  ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `inverse (ta1:complex->complex) (ta2 (x:complex)) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SPECTRAL_GAL_HOM; GALOIS_GROUP_INVERSE]; ALL_TAC] THEN
  ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES; RESTRICTION; o_THM]);;

let BEAL_CYCLIC_BRIDGE_SUM_DIAG = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex) (zz:complex->bool)
    (sg:complex->complex).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cyclic_bridge_orbit_closed k s w zz /\
        ring_homomorphism (k,complex_ring) sg
        ==> vsum zz (\z. beal_cyclic_bridge_k (sg z)) =
            Cx(&(CARD zz)) / Cx(&2) /\
            vsum zz (\z. Cx(norm(sg z)) pow 2 * beal_cyclic_bridge_k (sg z)) =
            Cx(&(CARD zz)) / Cx(&2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_CONJ_AUT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cj"))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cyclic_bridge_orbit_closed]) THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "sinv" (el 9 (CONJUNCTS th)) THEN
    LABEL_TAC "s0" (el 11 (CONJUNCTS th))) THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_GAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "tin" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "tinj" (el 3 (CONJUNCTS th))) THEN
  (* ta moves w *)
  SUBGOAL_THEN `~((ta:complex->complex) w = w)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_ROOT_CONJ_NE;
     BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ROOT_MAP];
    ALL_TAC] THEN
  (* the two sums are equal, by the permutation z -> inv(ta z) *)
  SUBGOAL_THEN
   `vsum zz (\z. Cx(norm((sg:complex->complex) z)) pow 2 *
                 beal_cyclic_bridge_k (sg z)) =
    vsum zz (\z. beal_cyclic_bridge_k (sg z))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`zz:complex->bool`;
      `\z:complex. beal_cyclic_bridge_k ((sg:complex->complex) z)`;
      `\z:complex. inv((ta:complex->complex) z)`]
     BEAL_CYCLIC_BRIDGE_SUM_PERM) THEN
    ASM_SMT_TAC[COMPLEX_EQ_INV2; VSUM_EQ; BEAL_CYCLIC_BRIDGE_K_INV];
    ALL_TAC] THEN
  (* the two sums add up to the cardinality *)
  SUBGOAL_THEN
   `vsum zz (\z. beal_cyclic_bridge_k ((sg:complex->complex) z)) +
    vsum zz (\z. Cx(norm(sg z)) pow 2 * beal_cyclic_bridge_k (sg z)) =
    Cx(&(CARD(zz:complex->bool)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_ADD; BEAL_CYCLIC_BRIDGE_K_ID; VSUM_CONST;
      COMPLEX_CMUL; COMPLEX_MUL_RID];
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD]);;

(* The vector (1,w) *)
let beal_cyclic_bridge_u = new_definition
 `beal_cyclic_bridge_u (w:complex) = (Cx(&1),w)`;;

let BEAL_CYCLIC_BRIDGE_ROW_EQ = prove
 (`!(s:beal_cyclic_shape) (w:complex) (z:complex).
        beal_cyclic_shape_root s w
        ==> FST(beal_cyclic_shape_row s w z) =
            FST(beal_cyclic_bridge_u w) -
            cnj(FST(beal_cyclic_bridge_u w)) * z /\
            SND(beal_cyclic_shape_row s w z) =
            SND(beal_cyclic_bridge_u w) -
            cnj(SND(beal_cyclic_bridge_u w)) * z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_SHAPE_ROOT_CONJ) THEN
  ASM_REWRITE_TAC[beal_cyclic_shape_row; beal_cyclic_bridge_u; CNJ_CX] THEN
  CONV_TAC COMPLEX_RING);;

(* The four entries of the target *)
let BEAL_CYCLIC_BRIDGE_TARGET_EQ = prove
 (`!(s:beal_cyclic_shape) (w:complex).
        beal_cyclic_shape_root s w
        ==> FST(FST(beal_cyclic_shape_target s)) =
            inv(Cx(beal_cyclic_shape_d s)) *
            (cnj(FST(beal_cyclic_bridge_u w)) * FST(beal_cyclic_bridge_u w) +
             FST(beal_cyclic_bridge_u w) * cnj(FST(beal_cyclic_bridge_u w))) /\
            SND(FST(beal_cyclic_shape_target s)) =
            inv(Cx(beal_cyclic_shape_d s)) *
            (cnj(FST(beal_cyclic_bridge_u w)) * SND(beal_cyclic_bridge_u w) +
             FST(beal_cyclic_bridge_u w) * cnj(SND(beal_cyclic_bridge_u w))) /\
            FST(SND(beal_cyclic_shape_target s)) =
            inv(Cx(beal_cyclic_shape_d s)) *
            (cnj(SND(beal_cyclic_bridge_u w)) * FST(beal_cyclic_bridge_u w) +
             SND(beal_cyclic_bridge_u w) * cnj(FST(beal_cyclic_bridge_u w))) /\
            SND(SND(beal_cyclic_shape_target s)) =
            inv(Cx(beal_cyclic_shape_d s)) *
            (cnj(SND(beal_cyclic_bridge_u w)) * SND(beal_cyclic_bridge_u w) +
             SND(beal_cyclic_bridge_u w) * cnj(SND(beal_cyclic_bridge_u w)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_SHAPE_ROOT_CONJ) THEN
  ASM_REWRITE_TAC[beal_cyclic_shape_target; beal_cyclic_bridge_u; CNJ_CX] THEN
  UNDISCH_TAC `beal_cyclic_shape_root s w` THEN
  REWRITE_TAC[beal_cyclic_shape_root] THEN CONV_TAC COMPLEX_RING);;

(* The rows of the cover under a homomorphism of k (with                     *)
(* BEAL_CYCLIC_BRIDGE_ROW_EQ and BEAL_CYCLIC_SHAPE_Q_ROW at the root sg w):  *)
(* the entries are in k, their images are u - conj u * sg z for              *)
(* u = u (sg w), and the size is D (1 + |sg z|^2)                            *)
let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ROW_IN = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex) (z:complex).
        beal_spectral_field k /\ w IN ring_carrier k /\ z IN ring_carrier k
        ==> FST(beal_cyclic_shape_row s w z) IN ring_carrier k /\
            SND(beal_cyclic_shape_row s w z) IN ring_carrier k`,
  MATCH_ACCEPT_TAC BEAL_CYCLIC_BRIDGE_BOUNDS_ROW_IN);;

let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_MAP_ROW = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (sg:complex->complex) (w:complex)
    (z:complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        w IN ring_carrier k /\ z IN ring_carrier k
        ==> sg(FST(beal_cyclic_shape_row s w z)) =
            FST(beal_cyclic_shape_row s (sg w) (sg z)) /\
            sg(SND(beal_cyclic_shape_row s w z)) =
            SND(beal_cyclic_shape_row s (sg w) (sg z))`,
  ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_BOUNDS_MAP_ROW]);;

let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ROWS = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (sg:complex->complex) (w:complex)
    (z:complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        w IN ring_carrier k /\ z IN ring_carrier k /\
        beal_cyclic_shape_root s w
        ==> sg(FST(beal_cyclic_shape_row s w z)) =
            FST(beal_cyclic_bridge_u (sg w)) -
            cnj(FST(beal_cyclic_bridge_u (sg w))) * sg z /\
            sg(SND(beal_cyclic_shape_row s w z)) =
            SND(beal_cyclic_bridge_u (sg w)) -
            cnj(SND(beal_cyclic_bridge_u (sg w))) * sg z /\
            beal_cyclic_bridge_size s sg (beal_cyclic_shape_row s w z) =
            beal_cyclic_shape_d s * (&1 + norm(sg z) pow 2)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ROOT_MAP;
    BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_MAP_ROW; beal_cyclic_bridge_size;
      BEAL_CYCLIC_SHAPE_Q_ROW; BEAL_CYCLIC_BRIDGE_ROW_EQ]);;

(* The summand of the frame sum, for arbitrary a, b in place of the entries  *)
(* of u (sg w)                                                               *)
let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_POINT = prove
 (`!(d:real) (a:complex) (b:complex) (x:complex).
        &0 < d
        ==> cnj(a - cnj a * x) * (b - cnj b * x) /
            Cx(d * (&1 + norm x pow 2)) =
            inv(Cx d) *
            (cnj a * b * beal_cyclic_bridge_k x +
             a * cnj b * Cx(norm x) pow 2 * beal_cyclic_bridge_k x -
             cnj a * cnj b * x * beal_cyclic_bridge_k x -
             a * b * cnj x * beal_cyclic_bridge_k x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cyclic_bridge_k; CX_MUL; CX_ADD; CX_POW; CNJ_SUB;
              CNJ_MUL; CNJ_CNJ] THEN
  MP_TAC(CONJUNCT2(SPEC `x:complex` COMPLEX_MUL_CNJ)) THEN
  SUBGOAL_THEN
   `~(Cx d = Cx(&0)) /\ ~(Cx(&1) + Cx(norm(x:complex)) pow 2 = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ; GSYM CX_POW; GSYM CX_ADD] THEN
    MP_TAC(SPEC `norm(x:complex)` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    CONV_TAC COMPLEX_FIELD]);;

let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_SPLIT = prove
 (`!(d:real) (zz:complex->bool) (sg:complex->complex) (a:complex)
    (b:complex).
        &0 < d /\ FINITE zz
        ==> vsum zz
              (\z. cnj(a - cnj a * sg z) * (b - cnj b * sg z) /
                   Cx(d * (&1 + norm(sg z) pow 2))) =
            inv(Cx d) *
            (cnj a * b * vsum zz (\z. beal_cyclic_bridge_k (sg z)) +
             a * cnj b *
             vsum zz (\z. Cx(norm(sg z)) pow 2 *
                          beal_cyclic_bridge_k (sg z)) -
             cnj a * cnj b *
             vsum zz (\z. sg z * beal_cyclic_bridge_k (sg z)) -
             a * b * vsum zz (\z. cnj(sg z) * beal_cyclic_bridge_k (sg z)))`,
  ASM_SMT_TAC[VSUM_COMPLEX_LMUL; VSUM_ADD; VSUM_SUB; VSUM_EQ;
    BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_POINT]);;

(* One entry of the frame sum, for arbitrary a, b *)
let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ENTRY = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex) (zz:complex->bool)
    (sg:complex->complex) (a:complex) (b:complex).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cyclic_bridge_orbit_closed k s w zz /\
        ring_homomorphism (k,complex_ring) sg
        ==> vsum zz
              (\z. cnj(a - cnj a * sg z) * (b - cnj b * sg z) /
                   Cx(beal_cyclic_shape_d s * (&1 + norm(sg z) pow 2))) =
            Cx(&(CARD zz)) / Cx(&2) *
            inv(Cx(beal_cyclic_shape_d s)) * (cnj a * b + a * cnj b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(zz:complex->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `beal_cyclic_bridge_orbit_closed k s w zz` THEN
    SIMP_TAC[beal_cyclic_bridge_orbit_closed];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_SPLIT;
               BEAL_CYCLIC_SHAPE_D_POS] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_SUM_DIAG) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_SUM_ROTATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `cnj` th) THEN
    ASM_SIMP_TAC[CNJ_VSUM; CNJ_MUL; CNJ_CX] THEN
    REWRITE_TAC[beal_cyclic_bridge_k; CNJ_INV; CNJ_ADD; CNJ_POW; CNJ_CX] THEN
    REWRITE_TAC[GSYM beal_cyclic_bridge_k] THEN
    DISCH_THEN SUBST1_TAC THEN SUBST1_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

(* The four entries of the frame sum over the orbit *)
let BEAL_CYCLIC_BRIDGE_FRAME_EQ = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex) (zz:complex->bool)
    (sg:complex->complex).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cyclic_bridge_orbit_closed k s w zz /\
        ring_homomorphism (k,complex_ring) sg
        ==> vsum zz
              (\z. cnj(sg(FST(beal_cyclic_shape_row s w z))) *
                   sg(FST(beal_cyclic_shape_row s w z)) /
                   Cx(beal_cyclic_bridge_size s sg
                        (beal_cyclic_shape_row s w z))) =
            Cx(&(CARD zz)) / Cx(&2) * FST(FST(beal_cyclic_shape_target s)) /\
            vsum zz
              (\z. cnj(sg(FST(beal_cyclic_shape_row s w z))) *
                   sg(SND(beal_cyclic_shape_row s w z)) /
                   Cx(beal_cyclic_bridge_size s sg
                        (beal_cyclic_shape_row s w z))) =
            Cx(&(CARD zz)) / Cx(&2) * SND(FST(beal_cyclic_shape_target s)) /\
            vsum zz
              (\z. cnj(sg(SND(beal_cyclic_shape_row s w z))) *
                   sg(FST(beal_cyclic_shape_row s w z)) /
                   Cx(beal_cyclic_bridge_size s sg
                        (beal_cyclic_shape_row s w z))) =
            Cx(&(CARD zz)) / Cx(&2) * FST(SND(beal_cyclic_shape_target s)) /\
            vsum zz
              (\z. cnj(sg(SND(beal_cyclic_shape_row s w z))) *
                   sg(SND(beal_cyclic_shape_row s w z)) /
                   Cx(beal_cyclic_bridge_size s sg
                        (beal_cyclic_shape_row s w z))) =
            Cx(&(CARD zz)) / Cx(&2) * SND(SND(beal_cyclic_shape_target s))`,
  let tac : tactic =
    W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand)
      BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ENTRY (rand w))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ROWS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cyclic_bridge_orbit_closed]) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ROOT_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_CYCLIC_BRIDGE_TARGET_EQ th]) THEN
  REPEAT CONJ_TAC THEN tac);;

let BEAL_CYCLIC_BRIDGE_SLOPE_SWAP = prove
 (`!(s:beal_cyclic_shape) (w:complex) (z:complex).
        ~(z = Cx(&0))
        ==> SND(beal_cyclic_shape_row s
                  (--w - Cx(&(beal_cyclic_shape_e s))) z) /
            FST(beal_cyclic_shape_row s
                  (--w - Cx(&(beal_cyclic_shape_e s))) z) =
            SND(beal_cyclic_shape_row s w (inv z)) /
            FST(beal_cyclic_shape_row s w (inv z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_cyclic_shape_row] THEN
  ASM_CASES_TAC `z = Cx(&1)` THENL
   [ASM_REWRITE_TAC[COMPLEX_INV_1; COMPLEX_SUB_REFL; complex_div;
                    COMPLEX_INV_0; COMPLEX_MUL_RZERO];
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD]);;

(* For BEAL_CYCLIC_BRIDGE_ORBIT_FRAMED: a sum over the indices j < n of an   *)
(* enumeration f of a finite set is the sum over the set, and the slope of   *)
(* a row is carried by an automorphism to the slope of a row (the two cases  *)
(* ta w = w and ta w /= w)                                                   *)
let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_REINDEX = prove
 (`!(f:num->complex) (n:num) (zz:complex->bool) (h:complex->complex).
        IMAGE f {j:num | j < n} = zz /\
        (!i j. i < n /\ j < n /\ f i = f j ==> i = j)
        ==> vsum {j:num | j < n} (\j. h(f j)) = vsum zz h`,
  ASM_SMT_TAC[VSUM_IMAGE; FINITE_NUMSEG_LT; o_DEF]);;

let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_GAL_SLOPE = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex) (zz:complex->bool)
    (z:complex) (ta:complex->complex).
        beal_spectral_field k /\
        beal_cyclic_bridge_orbit_closed k s w zz /\ z IN zz /\
        ta IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> ?z':complex.
                z' IN zz /\
                ta(SND(beal_cyclic_shape_row s w z) /
                   FST(beal_cyclic_shape_row s w z)) =
                SND(beal_cyclic_shape_row s w z') /
                FST(beal_cyclic_shape_row s w z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cyclic_bridge_orbit_closed]) THEN
  SUBGOAL_THEN `(z:complex) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_GAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th))) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ROW_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `ta:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`SND(beal_cyclic_shape_row s w z)`;
                  `FST(beal_cyclic_shape_row s w z)`]
      (el 10 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `z:complex` (el 11 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `s:beal_cyclic_shape`;
                `ta:complex->complex`; `w:complex`; `z:complex`]
    BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_MAP_ROW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ta:complex->complex`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(ta:complex->complex) w = w` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THENL
   [EXISTS_TAC `(ta:complex->complex) z` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `inv((ta:complex->complex) z)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`s:beal_cyclic_shape`; `w:complex`;
                `(ta:complex->complex) w`] BEAL_CYCLIC_SHAPE_ROOT_CASES) THEN
  ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ROOT_MAP;
    BEAL_CYCLIC_BRIDGE_SLOPE_SWAP]);;

let BEAL_CYCLIC_BRIDGE_ORBIT_FRAMED = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex) (zz:complex->bool)
    (z:complex).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_cyclic_bridge_orbit_closed k s w zz /\ z IN zz
        ==> beal_cyclic_bridge_framed k s (beal_cyclic_shape_row s w z)
              (&(CARD zz) / &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cyclic_bridge_orbit_closed]) THEN
  (* the enumeration f of zz by the indices j < CARD zz *)
  MP_TAC(ISPECL [`zz:complex->bool`; `CARD(zz:complex->bool)`]
    HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `IMAGE (f:num->complex) {j:num | j < CARD(zz:complex->bool)} = zz /\
    (!i j. i < CARD zz /\ j < CARD zz /\ f i = f j ==> i = j)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cyclic_bridge_framed] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(zz:complex->bool)`;
    `\i:num. beal_cyclic_shape_row s w ((f:num->complex) i)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* the rows have their entries in k *)
    ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_ROW_IN];
    (* the row of z is one of them *)
    ASM_SMT_TAC[];
    (* the first entries 1 - f i are not zero *)
    ASM_SMT_TAC[beal_cyclic_shape_row; COMPLEX_SUB_0];
    (* the conjugates of the slope *)
    ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_GAL_SLOPE];
    (* the frame: the sums over the indices are the sums over zz *)
    X_GEN_TAC `sg:complex->complex` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_FRAME_EQ) THEN
    ASM_REWRITE_TAC[beal_cyclic_bridge_frame; beal_cyclic_bridge_msmul;
      PAIR_EQ; CX_DIV] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      MP_TAC(ISPECL
       [`f:num->complex`; `CARD(zz:complex->bool)`; `zz:complex->bool`;
        rand(rand w)] BEAL_CYCLIC_BRIDGE_CYCLIC_FRAME_REINDEX)) THEN
    ASM_REWRITE_TAC[]]);;

(* The cyclic frame for a number field k: it suffices to take the roots      *)
(* lying in k                                                                *)
let BEAL_CYCLIC_BRIDGE_CYCLIC_FRAMED = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (r:complex->bool) (w:complex).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        w IN ring_carrier k /\ beal_cyclic_shape_root s w /\
        FINITE r /\ r SUBSET ring_carrier algebraic_numbers /\
        beal_cyclic_inverse_stable w r /\
        (!t. t IN r ==> ~(t = Cx(&0)) /\ ~(t = Cx(&1)) /\ ~(t = --Cx(&1)))
        ==> ?L:real.
                L <= &(beal_cyclic_shape_n s) * &(CARD r) / &2 /\
                !z. z IN ring_carrier k /\
                    z pow (beal_cyclic_shape_n s) IN r
                    ==> beal_cyclic_bridge_framed k s
                          (beal_cyclic_shape_row s w z) L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = beal_cyclic_shape_n s` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_CYCLIC_SHAPE_N_POS; LT_REFL]; ALL_TAC] THEN
  (* zz: the n-th roots in k of the elements of r *)
  ABBREV_TAC `zz = {z:complex | z IN ring_carrier k /\ z pow n IN r}` THEN
  SUBGOAL_THEN
   `FINITE(zz:complex->bool) /\ CARD zz <= CARD(r:complex->bool) * n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:complex->bool`; `\t:complex. {z:complex | z pow n = t}`;
      `CARD(r:complex->bool)`; `n:num`] CARD_UNIONS_LE) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN
    SUBGOAL_THEN
     `!t:complex. t IN r
                  ==> FINITE {z:complex | z pow n = t} /\
                      CARD {z:complex | z pow n = t} = n`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[HAS_SIZE; HAS_SIZE_COMPLEX_ROOTS];
      ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[LE_REFL]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `FINITE(UNIONS {{z:complex | z pow n = t} | t IN r}) /\
      zz SUBSET UNIONS {{z:complex | z pow n = t} | t IN r}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FORALL_IN_IMAGE;
          FINITE_IMAGE];
        ASM_SMT_TAC[IN_UNIONS]];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_MESON_TAC[LE_TRANS; CARD_SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FIELD_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "kmul" (el 5 (CONJUNCTS th)) THEN
    LABEL_TAC "kpow" (el 6 (CONJUNCTS th)) THEN
    LABEL_TAC "kinv" (el 7 (CONJUNCTS th))) THEN
  (* zz has the symmetries and exclusions *)
  SUBGOAL_THEN `beal_cyclic_bridge_orbit_closed k s w zz` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_cyclic_bridge_orbit_closed] THEN
    EXPAND_TAC "zz" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      (* regular *)
      ASM_SMT_TAC[COMPLEX_POW_ZERO; COMPLEX_POW_ONE];
      (* rotate *)
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_LID];
      (* galois: the automorphism extends to the algebraic numbers *)
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      MP_TAC(SPEC_ALL BEAL_SPECTRAL_GAL_HOM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
        LABEL_TAC "tin" (el 1 (CONJUNCTS th))) THEN
      MP_TAC(SPECL [`k:complex ring`; `ta:complex->complex`]
        BEAL_CYCLIC_SUPPORT_EXTEND_ENDO) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gt"))) THEN
      UNDISCH_TAC `beal_cyclic_inverse_stable w r` THEN
      REWRITE_TAC[beal_cyclic_inverse_stable] THEN
      DISCH_THEN(MP_TAC o
        SPECL [`(z:complex) pow n`; `g:complex->complex`]) THEN
      ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_HOM_CLAUSES; COMPLEX_POW_INV]];
    ALL_TAC] THEN
  EXISTS_TAC `&(CARD(zz:complex->bool)) / &2` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_MUL];
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_ORBIT_FRAMED THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "zz" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

type_invention_error := false;;
