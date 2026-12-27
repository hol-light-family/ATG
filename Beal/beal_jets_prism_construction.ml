(* ========================================================================= *)
(* The construction of the prisms: the factors eta s g of xi s, the kernels  *)
(* of the evaluations, the three contact estimates, the first-order          *)
(* evaluation with the lemma BEAL_JETS_FONTAINE_DUAL_SQ, and the prism of a  *)
(* Galois number field K at p with its lifting properties: the theorem       *)
(* BEAL_JETS_PRISMS.                                                         *)
(*                                                                           *)
(*   beal_jets_fontaine_eta k p f s g   eta s g: the factors of xi s         *)
(*                              (BEAL_JETS_FONTAINE_XI_EQ, _ETA_DVD,         *)
(*                              _EV_ETA; BEAL_JETS_FONTAINE_KERNEL,          *)
(*                              _TEST_DVD, _EV_ETA_NE)                       *)
(*   BEAL_JETS_FONTAINE_CONTACT_UNRAM, _CONTACT_FROB, _CONTACT_DISCR         *)
(*                              the three contact estimates                  *)
(*   beal_jets_fontaine_dual_ev k p f s g                                    *)
(*                              the first-order evaluation at (s,g)          *)
(*                              (BEAL_JETS_FONTAINE_DUAL_EV_INCL,            *)
(*                              _DUAL_EV_CONST, _FST_DUAL_EV, _DUAL_EV_XI)   *)
(*   beal_jets_fontaine_teich k p f s x   teich s x                          *)
(*                              (BEAL_JETS_FONTAINE_DUAL_SQ)                 *)
(*   beal_jets_fontaine_prism k p f   the prism, with                        *)
(*                              BEAL_JETS_FONTAINE_PRISM (it is a prism; its *)
(*                              condition BEAL_JETS_PRISM_CLEAR is           *)
(*                              BEAL_JETS_FONTAINE_CLEAR)                    *)
(*   BEAL_JETS_FONTAINE_LIFTS   its lifting properties                       *)
(*   BEAL_JETS_PRISMS           the prism and its lifting properties         *)
(*                                                                           *)
(* Encoding (as Beal/beal_jets_prism_tensor.ml and                           *)
(* Beal/beal_jets_prism_separation.ml; R, incl, const, pair, ev s g, xi s    *)
(* are the short names of the first of them).                                *)
(* - The absolute value f is a parameter, with beal_pabs p f.                *)
(* - eta is chosen by @ from BEAL_JETS_FONTAINE_FACTOR; the chosen family    *)
(*   lies in R (BEAL_JETS_FONTAINE_ETA).                                     *)
(* - NO DUAL NUMBERS. The target of the first-order evaluation is the        *)
(*   thickening beal_font_thk p f s = A_inf[1/p] / (xi_s^2) of               *)
(*   Beal/beal_lib_fontaine_clear.ml:                                        *)
(*     beal_jets_fontaine_dual_ev k p f s g =                                *)
(*       pair (beal_font_dual p f s) (\x. beal_font_dual_alg p f s (g x)),   *)
(*   and the first component is beal_font_dual_fst p f s. The statements are *)
(*   in these terms:                                                         *)
(*     BEAL_JETS_FONTAINE_DUAL_EV_CONST: the value at const x is             *)
(*       beal_font_dual_alg p f s (g x);                                     *)
(*     BEAL_JETS_FONTAINE_DUAL_EV_XI: for Y in the thickening, the value at  *)
(*       xi s times Y is 0 <=> the first component of Y is 0 (this is the    *)
(*       form in which BEAL_JETS_FONTAINE_DUAL_SQ uses it).                  *)
(* - The prism is a constant, the tuple                                      *)
(*     (R, const, (\i. ev (FST i) (SND i)), (\x. ?y. pbeal_rootsys p f y /\  *)
(*      incl y = x), teich, xi, (\i. eta (FST i) (SND i)), beal_font_d p f)  *)
(*   of type beal_prism at R = ((int->cp)#K->int)->bool. Its D is            *)
(*   beal_font_d p f : complex->cp on the algebraic numbers (see the note on *)
(*   the domain of D in the header of Beal/beal_jets_prism.ml).              *)
(* - BEAL_JETS_PRISMS names the prism (the constant): an existential over    *)
(*   prisms on a type variable R would assert a prism on EVERY type. The     *)
(*   lifting properties are beal_jets_prism_lifts k p f P (:A) (:B) (:C) for *)
(*   all types A, B, C (Beal/beal_jets_prism_lift.ml): the theorems are      *)
(*   polymorphic.                                                            *)
(* - That K is Galois over the rationals is                                  *)
(*   galois_extension (subfield_generated k {},k) I.                         *)
(* - Typing hypotheses are explicit.                                         *)
(* Typing and existence: BEAL_JETS_FONTAINE_ETA_SPEC (the existence theorem  *)
(* of the choice in eta), _ETA (typing), _DUAL_EV (the first-order           *)
(* evaluation is a ring homomorphism), _PRISM_CLAUSES (the components of the *)
(* tuple).                                                                   *)
(* Inputs: Beal/beal_jets_prism_lift.ml, Beal/beal_jets_prism_separation.ml; *)
(* Beal/beal_lib_fontaine_witt.ml (BEAL_FONT_LIFT, BEAL_FONT_HOM_EXT) and    *)
(* Beal/beal_lib_fontaine_clear.ml (beal_font_d, the thickening,             *)
(* BEAL_FONT_CLEAR).                                                         *)
(* Used in Beal/beal_jet_bounds_local_jets.ml (BEAL_JETS_PRISMS).            *)
(* Lemmas: BEAL_JETS_PRISM_CONSTRUCTION_XI_SPLIT (xi s = eta s g times the   *)
(* product of the other factors), _CANCEL_RING, _SQ_RING (ring identities),  *)
(* _VANISH (an evaluation that kills e kills the multiples of e),            *)
(* _TEST_NORM (the values of the test elements are bounded by those of       *)
(* eta), _RLOG_PRODUCT (lib_rlog of a product of positive numbers), _DIAG    *)
(* (the evaluation of a product of factors eta: the rows of the triangular   *)
(* matrix of the third contact estimate), _NORM_POS, _TRIANGULAR (the        *)
(* logarithms of the entries below the diagonal of a triangular matrix       *)
(* against the norm of its determinant), _BRANCH_HOM (a branch               *)
(* is a ring homomorphism from the integers of k to the algebraic numbers),  *)
(* _DUAL_HOMS (the two homomorphisms that the first-order evaluation pairs), *)
(* _CLEAR_HOM (the element of the condition BEAL_JETS_PRISM_CLEAR under a    *)
(* ring homomorphism).                                                       *)
(* Proofs: BEAL_JETS_FONTAINE_CONTACT_DISCR is _TRIANGULAR (which uses       *)
(* BEAL_TENSOR_NORM_DET_TRIANGULAR) for the matrix                           *)
(* ev s g (prod_(u < h) eta s u), with BEAL_JETS_FONTAINE_EV_DET_BOUND;      *)
(* BEAL_JETS_FONTAINE_DUAL_SQ uses BEAL_FONT_DUAL_XI through                 *)
(* BEAL_JETS_FONTAINE_DUAL_EV_XI; BEAL_JETS_FONTAINE_CLEAR is                *)
(* BEAL_JETS_FONTAINE_DUAL_SQ applied to BEAL_FONT_CLEAR.                    *)
(* The proofs use the lemmas BEAL_JETS_PRISM_SEPARATION_BR, _EV_TEICH,       *)
(* _NORM_PRODUCT and BEAL_JETS_FONTAINE_EV_PRODUCT of                        *)
(* Beal/beal_jets_prism_separation.ml.                                       *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 39 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_prism_lift.ml";;
needs "Beal/beal_lib_fontaine_witt.ml";;
needs "Beal/beal_lib_fontaine_clear.ml";;
needs "Beal/beal_jets_prism_separation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The factors of xi s and the kernels of the evaluations.                   *)
(* ------------------------------------------------------------------------- *)

(* eta s: the factors chosen from the factorization theorem *)
let beal_jets_fontaine_eta = new_definition
 `beal_jets_fontaine_eta (k:K ring) (p:num) (f:complex->real) (s:num) =
    @e. (!g. g IN complex_embeddings k
             ==> e g IN ring_carrier (beal_jets_fontaine_r k p f)) /\
        beal_jets_fontaine_xi k p f s =
        ring_product (beal_jets_fontaine_r k p f) (complex_embeddings k) e /\
        (!g. g IN complex_embeddings k
             ==> beal_jets_fontaine_ev k p f s g (e g) =
                 ring_0 (pbeal_cp f))`;;

(* The existence theorem of the choice *)
let BEAL_JETS_FONTAINE_ETA_SPEC = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f
        ==> (!g. g IN complex_embeddings k
                 ==> beal_jets_fontaine_eta k p f s g IN
                     ring_carrier (beal_jets_fontaine_r k p f)) /\
            beal_jets_fontaine_xi k p f s =
            ring_product (beal_jets_fontaine_r k p f) (complex_embeddings k)
                         (beal_jets_fontaine_eta k p f s) /\
            (!g. g IN complex_embeddings k
                 ==> beal_jets_fontaine_ev k p f s g
                       (beal_jets_fontaine_eta k p f s g) =
                     ring_0 (pbeal_cp f))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_jets_fontaine_eta] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC BEAL_JETS_FONTAINE_FACTOR THEN
  ASM_REWRITE_TAC[]);;

(* eta s g is an element of R *)
let BEAL_JETS_FONTAINE_ETA = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k
        ==> beal_jets_fontaine_eta k p f s g IN
            ring_carrier (beal_jets_fontaine_r k p f)`,
  MESON_TAC[BEAL_JETS_FONTAINE_ETA_SPEC]);;

let BEAL_JETS_FONTAINE_XI_EQ = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f
        ==> beal_jets_fontaine_xi k p f s =
            ring_product (beal_jets_fontaine_r k p f) (complex_embeddings k)
                         (beal_jets_fontaine_eta k p f s)`,
  MESON_TAC[BEAL_JETS_FONTAINE_ETA_SPEC]);;

(* xi s = eta s g * (the product of the other factors) *)
let BEAL_JETS_PRISM_CONSTRUCTION_XI_SPLIT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k
        ==> beal_jets_fontaine_xi k p f s =
            ring_mul (beal_jets_fontaine_r k p f)
              (beal_jets_fontaine_eta k p f s g)
              (ring_product (beal_jets_fontaine_r k p f)
                 (complex_embeddings k DELETE g)
                 (beal_jets_fontaine_eta k p f s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_XI_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_ETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `complex_embeddings (k:K ring) =
    g INSERT (complex_embeddings k DELETE g)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE;
               FINITE_COMPLEX_EMBEDDINGS; IN_DELETE]);;

let BEAL_JETS_FONTAINE_ETA_DVD = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k
        ==> ring_divides (beal_jets_fontaine_r k p f)
              (beal_jets_fontaine_eta k p f s g)
              (beal_jets_fontaine_xi k p f s)`,
REPEAT STRIP_TAC THEN REWRITE_TAC[ring_divides] THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_ETA; BEAL_JETS_FONTAINE_XI] THEN
  EXISTS_TAC
   `ring_product (beal_jets_fontaine_r (k:K ring) p f)
      (complex_embeddings k DELETE g) (beal_jets_fontaine_eta k p f s)` THEN
  REWRITE_TAC[RING_PRODUCT] THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_CONSTRUCTION_XI_SPLIT THEN
  ASM_REWRITE_TAC[]);;

let BEAL_JETS_FONTAINE_EV_ETA = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k
        ==> beal_jets_fontaine_ev k p f s g
              (beal_jets_fontaine_eta k p f s g) =
            ring_0 (pbeal_cp f)`,
  MESON_TAC[BEAL_JETS_FONTAINE_ETA_SPEC]);;

(* a ring identity for the cancellation in BEAL_JETS_FONTAINE_KERNEL *)
let BEAL_JETS_PRISM_CONSTRUCTION_CANCEL_RING = prove
 (`!(r:A ring) e c x y.
        e IN ring_carrier r /\ c IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r x c = ring_mul r (ring_mul r e c) y
        ==> ring_mul r c x = ring_mul r c (ring_mul r e y)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let BEAL_JETS_FONTAINE_KERNEL = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (beal_jets_fontaine_r k p f)
        ==> (beal_jets_fontaine_ev k p f s g x = ring_0 (pbeal_cp f) <=>
             ring_divides (beal_jets_fontaine_r k p f)
                          (beal_jets_fontaine_eta k p f s g) x)`,
REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_ETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EQ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:((int->cp)#K->int)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES; BEAL_JETS_FONTAINE_EV_ETA;
                 RING_MUL_LZERO]] THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `c = ring_product (beal_jets_fontaine_r (k:K ring) p f)
          (complex_embeddings k DELETE g) (beal_jets_fontaine_eta k p f s)` THEN
  SUBGOAL_THEN `c IN ring_carrier (beal_jets_fontaine_r (k:K ring) p f)`
  ASSUME_TAC THENL [EXPAND_TAC "c" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PRISM_CONSTRUCTION_XI_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* c is regular *)
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_XI_REGULAR) THEN
  ASM_SIMP_TAC[RING_REGULAR_MUL_EQ] THEN STRIP_TAC THEN
  (* x * c vanishes at every branch of the shift s *)
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
     `ring_mul (beal_jets_fontaine_r (k:K ring) p f) x c`]
    BEAL_JETS_FONTAINE_XI_DVD) THEN
  ASM_SIMP_TAC[RING_MUL] THEN ANTS_TAC THENL
   [X_GEN_TAC `l:K->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES] THEN
    ASM_CASES_TAC `l:K->complex = g` THENL
     [ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES; RING_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `beal_jets_fontaine_ev (k:K ring) p f s l c = ring_0 (pbeal_cp f)`
    SUBST1_TAC THENL
     [EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_PRODUCT; FINITE_DELETE;
                   FINITE_COMPLEX_EMBEDDINGS; IN_DELETE;
                   BEAL_JETS_FONTAINE_ETA] THEN
      MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `l:K->complex` THEN
      ASM_SIMP_TAC[FINITE_DELETE; FINITE_COMPLEX_EMBEDDINGS; IN_DELETE;
                   BEAL_JETS_FONTAINE_EV_ETA];
      ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES; RING_MUL_RZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((int->cp)#K->int)->bool` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `y:((int->cp)#K->int)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`beal_jets_fontaine_r (k:K ring) p f`; `c:((int->cp)#K->int)->bool`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_CONSTRUCTION_CANCEL_RING THEN
  ASM_REWRITE_TAC[]);;

let BEAL_JETS_FONTAINE_TEST_DVD = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> ring_divides (beal_jets_fontaine_r k p f)
              (beal_jets_fontaine_eta k p f s g)
              (beal_jets_fontaine_test k p f s g x)`,
REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `g:K->complex`; `beal_jets_fontaine_test (k:K ring) p f s g x`]
    BEAL_JETS_FONTAINE_KERNEL) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_TEST; BEAL_JETS_FONTAINE_EV_TEST_SELF]);;

(* an evaluation that kills e kills the multiples of e *)
let BEAL_JETS_PRISM_CONSTRUCTION_VANISH = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) e x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        ring_divides (beal_jets_fontaine_r k p f) e x /\
        beal_jets_fontaine_ev k p f s g e = ring_0 (pbeal_cp f)
        ==> beal_jets_fontaine_ev k p f s g x = ring_0 (pbeal_cp f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES; RING_MUL_LZERO]);;

let BEAL_JETS_FONTAINE_EV_ETA_NE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (t:num) (g:K->complex)
    (h:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        ~((s,g) = (t,h))
        ==> ~(beal_jets_fontaine_ev k p f s g
                (beal_jets_fontaine_eta k p f t h) = ring_0 (pbeal_cp f))`,
REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [PAIR_EQ]) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  ASM_CASES_TAC `s:num = t` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC BEAL_JETS_FONTAINE_BRANCH_EXT THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `t:num`;
                   `g:K->complex`; `beal_jets_fontaine_eta (k:K ring) p f t h`;
                   `beal_jets_fontaine_test (k:K ring) p f t h x`]
      BEAL_JETS_PRISM_CONSTRUCTION_VANISH) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_TEST_DVD; BEAL_JETS_FONTAINE_EV_TEST] THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `t:num`;
                   `g:K->complex`; `x:K`] BEAL_JETS_PRISM_SEPARATION_BR) THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `t:num`;
                   `h:K->complex`; `x:K`] BEAL_JETS_PRISM_SEPARATION_BR) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `f:complex->real`;
                   `(g:K->complex) x - (h:K->complex) x`]
      PBEAL_M4_CP_CEMB_EQ_0) THEN
    ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED] THEN CONV_TAC COMPLEX_RING;
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                   `g:K->complex`; `beal_jets_fontaine_eta (k:K ring) p f t h`;
                   `beal_jets_fontaine_xi (k:K ring) p f t`]
      BEAL_JETS_PRISM_CONSTRUCTION_VANISH) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_ETA_DVD] THEN
    REWRITE_TAC[beal_jets_fontaine_xi] THEN
    MP_TAC(ISPECL [`p:num`; `f:complex->real`; `t:num`] BEAL_FONT_XI) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_INCL] THEN
    MATCH_MP_TAC BEAL_FONT_AT_SHIFT_XI_NE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The contacts.                                                             *)
(* ------------------------------------------------------------------------- *)

(* the values of a test element are no larger than those of eta *)
let BEAL_JETS_PRISM_CONSTRUCTION_TEST_NORM = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (l:K->complex) x.
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\
        g IN complex_embeddings k /\ l IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> f (l x - g x) <=
            pbeal_cnorm f (beal_jets_fontaine_ev k p f s l
                             (beal_jets_fontaine_eta k p f s g)) /\
            f (l x - g x pow p) <=
            pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) l
                             (beal_jets_fontaine_eta k p f s g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `g:K->complex`; `x:K`] BEAL_JETS_PRISM_SEPARATION_BR) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `l:K->complex`; `x:K`] BEAL_JETS_PRISM_SEPARATION_BR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                   `l:K->complex`; `beal_jets_fontaine_eta (k:K ring) p f s g`;
                   `beal_jets_fontaine_test (k:K ring) p f s g x`]
      BEAL_JETS_FONTAINE_NORM_EV_LE_OF_DVD) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_TEST_DVD; BEAL_JETS_FONTAINE_EV_TEST;
                 PBEAL_M4_CP_CEMB_NORM; ALGEBRAIC_NUMBERS_CLOSED];
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s + 1`;
                   `l:K->complex`; `beal_jets_fontaine_eta (k:K ring) p f s g`;
                   `beal_jets_fontaine_test (k:K ring) p f s g x`]
      BEAL_JETS_FONTAINE_NORM_EV_LE_OF_DVD) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_TEST_DVD;
                 BEAL_JETS_FONTAINE_EV_SUCC_TEST;
                 PBEAL_M4_CP_CEMB_NORM; ALGEBRAIC_NUMBERS_CLOSED]]);;

let BEAL_JETS_FONTAINE_CONTACT_UNRAM = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (h:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\
        f (Cx (real_of_int (number_field_discriminant k))) = &1 /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\ ~(g = h)
        ==> pbeal_cnorm f
              (beal_jets_fontaine_ev k p f s g
                 (beal_jets_fontaine_eta k p f s h)) = &1`,
REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `g:K->complex`; `beal_jets_fontaine_eta (k:K ring) p f s h`]
    BEAL_JETS_FONTAINE_NORM_EV_LE) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_ETA] THEN
  MATCH_MP_TAC(REAL_ARITH `~(x < &1) ==> x <= &1 ==> x = &1`) THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(g:K->complex = h)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_JETS_FONTAINE_UNRAM_EXT THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`; `f:complex->real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `h:K->complex`; `g:K->complex`; `x:K`]
    BEAL_JETS_PRISM_CONSTRUCTION_TEST_NORM) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let BEAL_JETS_FONTAINE_CONTACT_FROB = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (h:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\
        f (Cx (real_of_int (number_field_discriminant k))) = &1 /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        beal_jets_fontaine_match k p f g h
        ==> pbeal_cnorm f
              (beal_jets_fontaine_ev k p f (s + 1) h
                 (beal_jets_fontaine_eta k p f s g)) =
            pbeal_cnorm f (ring_of_num (pbeal_cp f) p)`,
REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                   `g:K->complex`; `beal_jets_fontaine_eta (k:K ring) p f s g`]
      BEAL_JETS_FONTAINE_KERNEL_PROD_BOUND) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_ETA; BEAL_JETS_FONTAINE_EV_ETA] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN
    MP_TAC(ISPECL
     [`\l:K->complex.
         pbeal_cnorm f (beal_jets_fontaine_ev (k:K ring) p f (s + 1) l
                          (beal_jets_fontaine_eta k p f s g))`;
      `complex_embeddings (k:K ring)`; `h:K->complex`] PRODUCT_DELETE) THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REAL_RING `b = &1 ==> a * b = a`) THEN
    MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `l:K->complex` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s + 1`;
                   `l:K->complex`; `beal_jets_fontaine_eta (k:K ring) p f s g`]
      BEAL_JETS_FONTAINE_NORM_EV_LE) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_ETA] THEN
    MATCH_MP_TAC(REAL_ARITH `~(x < &1) ==> x <= &1 ==> x = &1`) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(l:K->complex = h)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_JETS_FONTAINE_UNRAM_EXT THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`; `f:complex->real`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_JETS_FONTAINE_MATCH_OVERLAP THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`; `g:K->complex`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[beal_jets_fontaine_match] THEN
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                   `g:K->complex`; `l:K->complex`; `y:K`]
      BEAL_JETS_PRISM_CONSTRUCTION_TEST_NORM) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s + 1`;
                   `h:K->complex`; `beal_jets_fontaine_eta (k:K ring) p f s g`;
                   `beal_jets_fontaine_xi (k:K ring) p f s`]
      BEAL_JETS_FONTAINE_NORM_EV_LE_OF_DVD) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_ETA_DVD;
                 BEAL_JETS_FONTAINE_NORM_EV_XI_SUCC]]);;

(* the logarithm of a finite product of positive numbers *)
let BEAL_JETS_PRISM_CONSTRUCTION_RLOG_PRODUCT = prove
 (`!(a:X->real) s.
        FINITE s /\ (!x. x IN s ==> &0 < a x)
        ==> &0 < product s a /\
            lib_rlog (product s a) = sum s (\x. lib_rlog (a x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[LIB_RLOG_POS; LOG_PRODUCT] THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[LIB_RLOG_POS]);;

(* the evaluation at (s,g) of a product of factors eta s h *)
let BEAL_JETS_PRISM_CONSTRUCTION_DIAG = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (tt:(K->complex)->bool).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k /\
        tt SUBSET complex_embeddings k
        ==> beal_jets_fontaine_ev k p f s g
              (ring_product (beal_jets_fontaine_r k p f) tt
                            (beal_jets_fontaine_eta k p f s)) IN
            ring_carrier (pbeal_cp f) /\
            pbeal_cnorm f
              (beal_jets_fontaine_ev k p f s g
                 (ring_product (beal_jets_fontaine_r k p f) tt
                               (beal_jets_fontaine_eta k p f s))) =
            product tt
              (\h. pbeal_cnorm f
                     (beal_jets_fontaine_ev k p f s g
                        (beal_jets_fontaine_eta k p f s h))) /\
            (g IN tt
             ==> beal_jets_fontaine_ev k p f s g
                   (ring_product (beal_jets_fontaine_r k p f) tt
                                 (beal_jets_fontaine_eta k p f s)) =
                 ring_0 (pbeal_cp f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tt:(K->complex)->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:K->complex. h IN tt
        ==> beal_jets_fontaine_eta (k:K ring) p f s h IN
            ring_carrier (beal_jets_fontaine_r k p f) /\
            beal_jets_fontaine_ev k p f s g
              (beal_jets_fontaine_eta k p f s h) IN ring_carrier (pbeal_cp f)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_ETA; BEAL_JETS_FONTAINE_EV_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_PRODUCT; RING_PRODUCT;
               BEAL_JETS_PRISM_SEPARATION_NORM_PRODUCT] THEN
  DISCH_TAC THEN MATCH_MP_TAC RING_PRODUCT_ZERO THEN
  EXISTS_TAC `g:K->complex` THEN ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_ETA]);;

(* the off-diagonal values of the factors are nonzero *)
let BEAL_JETS_PRISM_CONSTRUCTION_NORM_POS = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (h:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\ ~(g = h)
        ==> &0 < pbeal_cnorm f
                   (beal_jets_fontaine_ev k p f s g
                      (beal_jets_fontaine_eta k p f s h))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MATCH_MP_TAC PBEAL_M4_CP_NORM_POS_LT THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `beal_jets_fontaine_r (k:K ring) p f` THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV; BEAL_JETS_FONTAINE_ETA];
    MATCH_MP_TAC BEAL_JETS_FONTAINE_EV_ETA_NE THEN
    ASM_REWRITE_TAC[PAIR_EQ]]);;

(* a triangular matrix m over C_p whose entry m g h has the norm of the      *)
(* product of the n g u with u < h: twice the sum of the logarithms of the   *)
(* n g h with h < g is at most the logarithm of every bound of the square    *)
(* of the norm of its determinant                                            *)
let BEAL_JETS_PRISM_CONSTRUCTION_TRIANGULAR = prove
 (`!(p:num) (f:complex->real) (t:X->bool) (lt:X->X->bool) (m:X->X->cp)
    (n:X->X->real) (b:real).
        beal_pabs p f /\ FINITE t /\ beal_jets_linear_order t lt /\
        (!g h. g IN t /\ h IN t
               ==> m g h IN ring_carrier (pbeal_cp f) /\
                   pbeal_cnorm f (m g h) =
                   product {u | u IN t /\ lt u h} (\u. n g u) /\
                   (lt g h ==> m g h = ring_0 (pbeal_cp f))) /\
        (!g h. g IN t /\ h IN t /\ ~(g = h) ==> &0 < n g h) /\
        pbeal_cnorm f (ring_det (pbeal_cp f) t m) pow 2 <= b
        ==> &2 * sum t (\g. sum {h | h IN t /\ lt h g}
                                (\h. lib_rlog (n g h)))
            <= lib_rlog b`,
  REWRITE_TAC[beal_jets_linear_order] THEN REPEAT STRIP_TAC THEN
  (* the determinant is the product of the diagonal *)
  SUBGOAL_THEN
   `pbeal_cnorm f (ring_det (pbeal_cp f) t (m:X->X->cp)) =
    product t (\g. product {u | u IN t /\ lt u g} (\u. n g u))`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`pbeal_cp f`; `t:X->bool`; `lt:X->X->bool`; `m:X->X->cp`]
      BEAL_TENSOR_NORM_DET_TRIANGULAR) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[BEAL_JETS_PRISM_SEPARATION_NORM_PRODUCT];
    ALL_TAC] THEN
  (* the logarithm of a diagonal entry is the sum over its row *)
  SUBGOAL_THEN
   `!g:X. g IN t
          ==> &0 < product {u | u IN t /\ lt u g} (\u. n g u) /\
              sum {h | h IN t /\ lt h g} (\h. lib_rlog (n g h)) =
              lib_rlog (product {u | u IN t /\ lt u g} (\u. n g u))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:X` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
    MATCH_MP_TAC BEAL_JETS_PRISM_CONSTRUCTION_RLOG_PRODUCT THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\g:X. product {u | u IN t /\ lt u g} (\u. (n:X->X->real) g u)`;
    `t:X->bool`] BEAL_JETS_PRISM_CONSTRUCTION_RLOG_PRODUCT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    REWRITE_TAC[SYM th; GSYM LIB_RLOG_POW])) THEN
  MATCH_MP_TAC LIB_RLOG_MONO_LE THEN ASM_SIMP_TAC[REAL_POW_LT]);;

let BEAL_JETS_FONTAINE_CONTACT_DISCR = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num)
    (lt:(K->complex)->(K->complex)->bool).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\
        beal_jets_linear_order (complex_embeddings k) lt
        ==> &2 * sum (complex_embeddings k)
                   (\g. sum {h | h IN complex_embeddings k /\ lt h g}
                            (\h. lib_rlog
                                   (pbeal_cnorm f
                                      (beal_jets_fontaine_ev k p f s g
                                         (beal_jets_fontaine_eta k p f s h)))))
            <= lib_rlog (f (Cx (real_of_int (number_field_discriminant k))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_CONSTRUCTION_TRIANGULAR THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `f:complex->real`;
    `\(g:K->complex) (h:K->complex).
        beal_jets_fontaine_ev (k:K ring) p f s g
          (ring_product (beal_jets_fontaine_r k p f)
             {u | u IN complex_embeddings k /\ lt u h}
             (beal_jets_fontaine_eta k p f s))`] THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; SUBSET_RESTRICT; IN_ELIM_THM;
               BEAL_JETS_PRISM_CONSTRUCTION_NORM_POS;
               BEAL_JETS_PRISM_CONSTRUCTION_DIAG] THEN
  MATCH_MP_TAC BEAL_JETS_FONTAINE_EV_DET_BOUND THEN
  ASM_REWRITE_TAC[RING_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* First-order formula.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The first-order evaluation at (s,g), into the thickening *)
let beal_jets_fontaine_dual_ev = new_definition
 `beal_jets_fontaine_dual_ev (k:K ring) (p:num) (f:complex->real) (s:num)
                             (g:K->complex) =
    beal_jets_fontaine_pair k p f (beal_font_thk p f s)
      (beal_font_dual p f s) (\x. beal_font_dual_alg p f s (g x))`;;

(* a branch is a ring homomorphism from the integers of k to the algebraic   *)
(* numbers                                                                   *)
let BEAL_JETS_PRISM_CONSTRUCTION_BRANCH_HOM = prove
 (`!(k:K ring) (g:K->complex).
        number_field k /\ g IN complex_embeddings k
        ==> ring_homomorphism (ring_of_integers k,algebraic_numbers) g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [complex_embeddings]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ring_homomorphism; RING_OF_INTEGERS; CONJUNCT2 ALGEBRAIC_NUMBERS;
              COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET;
                BEAL_JETS_FONTAINE_BRANCH_ALGEBRAIC]);;

(* the two homomorphisms that the first-order evaluation pairs *)
let BEAL_JETS_PRISM_CONSTRUCTION_DUAL_HOMS = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> ring_homomorphism (pbeal_ainf p f,beal_font_thk p f s)
                              (beal_font_dual p f s) /\
            ring_homomorphism (ring_of_integers k,beal_font_thk p f s)
                              (\x. beal_font_dual_alg p f s (g x))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_FONT_DUAL] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`; `algebraic_numbers`;
    `beal_font_thk p f s`; `g:K->complex`; `beal_font_dual_alg p f s`]
   RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[BEAL_JETS_PRISM_CONSTRUCTION_BRANCH_HOM; BEAL_FONT_DUAL_ALG;
               o_DEF]);;

(* The first-order evaluation is a ring homomorphism into the thickening *)
let BEAL_JETS_FONTAINE_DUAL_EV = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> ring_homomorphism
              (beal_jets_fontaine_r k p f,beal_font_thk p f s)
              (beal_jets_fontaine_dual_ev k p f s g)`,
REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_dual_ev] THEN
  MATCH_MP_TAC BEAL_JETS_FONTAINE_PAIR THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_CONSTRUCTION_DUAL_HOMS THEN
  ASM_REWRITE_TAC[]);;

let BEAL_JETS_FONTAINE_DUAL_EV_INCL = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (pbeal_ainf p f)
        ==> beal_jets_fontaine_dual_ev k p f s g
              (beal_jets_fontaine_incl k p f x) =
            beal_font_dual p f s x`,
REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_dual_ev] THEN
  MATCH_MP_TAC BEAL_JETS_FONTAINE_PAIR_INCL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_CONSTRUCTION_DUAL_HOMS THEN
  ASM_REWRITE_TAC[]);;

(* At const x: the constant g x in the thickening *)
let BEAL_JETS_FONTAINE_DUAL_EV_CONST = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_fontaine_dual_ev k p f s g
              (beal_jets_fontaine_const k p f x) =
            beal_font_dual_alg p f s (g x)`,
REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_dual_ev] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `p:num`; `f:complex->real`; `beal_font_thk p f s`;
    `beal_font_dual p f s`;
    `\x:K. beal_font_dual_alg p f s ((g:K->complex) x)`; `x:K`]
   BEAL_JETS_FONTAINE_PAIR_CONST) THEN
  ASM_SIMP_TAC[BEAL_JETS_PRISM_CONSTRUCTION_DUAL_HOMS]);;

let BEAL_JETS_FONTAINE_FST_DUAL_EV = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (beal_jets_fontaine_r k p f)
        ==> beal_font_dual_fst p f s
              (beal_jets_fontaine_dual_ev k p f s g x) =
            beal_jets_fontaine_ev k p f s g x`,
REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `p:num`; `f:complex->real`; `pbeal_cp f`;
    `(beal_font_dual_fst p f s) o
     (beal_jets_fontaine_dual_ev (k:K ring) p f s g)`;
    `beal_jets_fontaine_ev (k:K ring) p f s g`]
   BEAL_JETS_FONTAINE_PAIR_EXT) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `beal_font_thk p f s` THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_DUAL_EV; BEAL_FONT_DUAL_FST];
    X_GEN_TAC `y:int->cp` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_DUAL_EV_INCL;
                 BEAL_JETS_FONTAINE_EV_INCL; BEAL_FONT_FST_DUAL];
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_DUAL_EV_CONST;
                 BEAL_JETS_FONTAINE_EV_CONST] THEN
    MATCH_MP_TAC BEAL_FONT_FST_DUAL_ALG THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[BEAL_JETS_PRISM_SEPARATION_BR]]);;

(* At xi s, in the form in which BEAL_JETS_FONTAINE_DUAL_SQ uses it: the     *)
(* annihilator of the value at xi s is the kernel of the first component     *)
let BEAL_JETS_FONTAINE_DUAL_EV_XI = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (Y:(int->cp)->bool).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        Y IN ring_carrier (beal_font_thk p f s)
        ==> (ring_mul (beal_font_thk p f s)
               (beal_jets_fontaine_dual_ev k p f s g
                  (beal_jets_fontaine_xi k p f s)) Y =
             ring_0 (beal_font_thk p f s) <=>
             beal_font_dual_fst p f s Y = ring_0 (pbeal_cp f))`,
REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_xi] THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`; `s:num`] BEAL_FONT_XI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_DUAL_EV_INCL] THEN
  MATCH_MP_TAC BEAL_FONT_DUAL_XI THEN ASM_REWRITE_TAC[]);;

(* teich s x = incl (br s x) *)
let beal_jets_fontaine_teich = new_definition
 `beal_jets_fontaine_teich (k:K ring) (p:num) (f:complex->real) (s:num)
                           (x:cp) =
    beal_jets_fontaine_incl k p f (beal_font_br p f s x)`;;

(* two ring identities for BEAL_JETS_FONTAINE_DUAL_SQ *)
let BEAL_JETS_PRISM_CONSTRUCTION_SQ_RING = prove
 (`(!(r:A ring) e z y.
        e IN ring_carrier r /\ z IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_mul r e z) y = ring_mul r (ring_mul r e y) z) /\
   (!(r:A ring) e w.
        e IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_mul r e (ring_mul r e w) = ring_mul r (ring_pow r e 2) w)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let BEAL_JETS_FONTAINE_DUAL_SQ = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (beal_jets_fontaine_r k p f) /\
        beal_jets_fontaine_dual_ev k p f s g x =
        ring_0 (beal_font_thk p f s)
        ==> ring_divides (beal_jets_fontaine_r k p f)
              (ring_pow (beal_jets_fontaine_r k p f)
                        (beal_jets_fontaine_eta k p f s g) 2) x`,
REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_ETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_DUAL_EV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_XI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* x = eta * y *)
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_FST_DUAL_EV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`; `s:num`] BEAL_FONT_DUAL_FST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((int->cp)#K->int)->bool` STRIP_ASSUME_TAC o
    last o CONJUNCTS) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  (* xi = eta * z *)
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_ETA_DVD) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:((int->cp)#K->int)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) o last o CONJUNCTS) THEN
  (* the evaluation of y vanishes *)
  SUBGOAL_THEN
   `beal_jets_fontaine_ev (k:K ring) p f s g y = ring_0 (pbeal_cp f)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                   `g:K->complex`; `y:((int->cp)#K->int)->bool`]
      BEAL_JETS_FONTAINE_FST_DUAL_EV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                   `g:K->complex`;
                   `beal_jets_fontaine_dual_ev (k:K ring) p f s g y`]
      BEAL_JETS_FONTAINE_DUAL_EV_XI) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    SUBGOAL_THEN
     `ring_mul (beal_jets_fontaine_r (k:K ring) p f)
        (beal_jets_fontaine_xi k p f s) y =
      ring_mul (beal_jets_fontaine_r k p f)
        (ring_mul (beal_jets_fontaine_r k p f)
           (beal_jets_fontaine_eta k p f s g) y) z`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(CONJUNCT1 BEAL_JETS_PRISM_CONSTRUCTION_SQ_RING) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `g:K->complex`; `y:((int->cp)#K->int)->bool`]
    BEAL_JETS_FONTAINE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((int->cp)#K->int)->bool` STRIP_ASSUME_TAC o
    last o CONJUNCTS) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
  EXISTS_TAC `w:((int->cp)#K->int)->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(CONJUNCT2 BEAL_JETS_PRISM_CONSTRUCTION_SQ_RING) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prism.                                                                *)
(* ------------------------------------------------------------------------- *)

(* The prism: the tuple of its components *)
let beal_jets_fontaine_prism = new_definition
 `beal_jets_fontaine_prism (k:K ring) (p:num) (f:complex->real) =
    (beal_jets_fontaine_r k p f,
     beal_jets_fontaine_const k p f,
     (\i:num#(K->complex). beal_jets_fontaine_ev k p f (FST i) (SND i)),
     (\x. ?y. pbeal_rootsys p f y /\ beal_jets_fontaine_incl k p f y = x),
     beal_jets_fontaine_teich k p f,
     beal_jets_fontaine_xi k p f,
     (\i:num#(K->complex). beal_jets_fontaine_eta k p f (FST i) (SND i)),
     beal_font_d p f)`;;

(* The components of the prism *)
let BEAL_JETS_FONTAINE_PRISM_CLAUSES = prove
 (`!(k:K ring) (p:num) (f:complex->real).
        beal_jets_prism_ring (beal_jets_fontaine_prism k p f) =
        beal_jets_fontaine_r k p f /\
        beal_jets_prism_of (beal_jets_fontaine_prism k p f) =
        beal_jets_fontaine_const k p f /\
        (!i. beal_jets_prism_ev (beal_jets_fontaine_prism k p f) i =
             beal_jets_fontaine_ev k p f (FST i) (SND i)) /\
        (!x. beal_jets_prism_is_teich (beal_jets_fontaine_prism k p f) x <=>
             ?y. pbeal_rootsys p f y /\ beal_jets_fontaine_incl k p f y = x) /\
        beal_jets_prism_teich (beal_jets_fontaine_prism k p f) =
        beal_jets_fontaine_teich k p f /\
        beal_jets_prism_xi (beal_jets_fontaine_prism k p f) =
        beal_jets_fontaine_xi k p f /\
        (!i. beal_jets_prism_eta (beal_jets_fontaine_prism k p f) i =
             beal_jets_fontaine_eta k p f (FST i) (SND i)) /\
        beal_jets_prism_d (beal_jets_fontaine_prism k p f) = beal_font_d p f`,
  REWRITE_TAC[beal_jets_fontaine_prism; beal_jets_prism_ring;
              beal_jets_prism_of; beal_jets_prism_ev;
              beal_jets_prism_is_teich; beal_jets_prism_teich;
              beal_jets_prism_xi; beal_jets_prism_eta; beal_jets_prism_d]);;

(* the element of BEAL_JETS_FONTAINE_CLEAR under a ring homomorphism *)
let BEAL_JETS_PRISM_CONSTRUCTION_CLEAR_HOM = prove
 (`!(r:A ring) (r':B ring) (ph:A->B) t b a u w v.
        ring_homomorphism (r,r') ph /\
        t IN ring_carrier r /\ b IN ring_carrier r /\ a IN ring_carrier r /\
        u IN ring_carrier r /\ w IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_sub r (ring_mul r t b)
              (ring_mul r a
                 (ring_add r (ring_mul r t u) (ring_mul r w v))) IN
            ring_carrier r /\
            ph (ring_sub r (ring_mul r t b)
                  (ring_mul r a
                     (ring_add r (ring_mul r t u) (ring_mul r w v)))) =
            ring_sub r' (ring_mul r' (ph t) (ph b))
              (ring_mul r' (ph a)
                 (ring_add r' (ring_mul r' (ph t) (ph u))
                              (ring_mul r' (ph w) (ph v))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul r t b IN ring_carrier (r:A ring) /\
    ring_mul r t u IN ring_carrier r /\ ring_mul r w v IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add r (ring_mul r t u) (ring_mul r w v) IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r a (ring_add r (ring_mul r t u) (ring_mul r w v)) IN
    ring_carrier (r:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_ADD th]));;

(* The condition BEAL_JETS_PRISM_CLEAR for the prism:                        *)
(* BEAL_JETS_FONTAINE_DUAL_SQ applied to the computation BEAL_FONT_CLEAR     *)
let BEAL_JETS_FONTAINE_CLEAR = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) a b
    (x:complex) (z:cp).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k /\
        a IN ring_carrier (ring_of_integers k) /\
        b IN ring_carrier (ring_of_integers k) /\
        x IN ring_carrier algebraic_numbers /\ f x <= &1 /\
        z IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f z <= &1 /\
        pbeal_cnorm f (ring_mul (pbeal_cp f) z (beal_font_d p f x)) <= &1 /\
        g b = g a * x
        ==> ring_divides (beal_jets_fontaine_r k p f)
              (ring_pow (beal_jets_fontaine_r k p f)
                        (beal_jets_fontaine_eta k p f s g) 2)
              (ring_sub (beal_jets_fontaine_r k p f)
                 (ring_mul (beal_jets_fontaine_r k p f)
                    (beal_jets_fontaine_teich k p f s z)
                    (beal_jets_fontaine_const k p f b))
                 (ring_mul (beal_jets_fontaine_r k p f)
                    (beal_jets_fontaine_const k p f a)
                    (ring_add (beal_jets_fontaine_r k p f)
                       (ring_mul (beal_jets_fontaine_r k p f)
                          (beal_jets_fontaine_teich k p f s z)
                          (beal_jets_fontaine_teich k p f s
                                                    (pbeal_cemb f x)))
                       (ring_mul (beal_jets_fontaine_r k p f)
                          (beal_jets_fontaine_xi k p f s)
                          (beal_jets_fontaine_teich k p f s
                             (ring_mul (pbeal_cp f) z
                                       (beal_font_d p f x)))))))`,
REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `g:K->complex`] BEAL_JETS_FONTAINE_DUAL_EV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the Teichmuller elements *)
  SUBGOAL_THEN
   `!c:cp. beal_jets_fontaine_teich (k:K ring) p f s c IN
           ring_carrier (beal_jets_fontaine_r k p f) /\
           beal_jets_fontaine_dual_ev k p f s g
             (beal_jets_fontaine_teich k p f s c) =
           beal_font_dual p f s (beal_font_br p f s c)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[beal_jets_fontaine_teich] THEN
    SUBGOAL_THEN `beal_font_br p f s c IN ring_carrier (pbeal_ainf p f)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_FONT_BR_MEM; BEAL_FONT_T]; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_DUAL_EV_INCL;
                 BEAL_JETS_PRISM_TENSOR_INCL_IN];
    ALL_TAC] THEN
  (* the constants *)
  SUBGOAL_THEN
   `!c:K. c IN ring_carrier (ring_of_integers k)
          ==> beal_jets_fontaine_const k p f c IN
              ring_carrier (beal_jets_fontaine_r k p f) /\
              beal_jets_fontaine_dual_ev k p f s g
                (beal_jets_fontaine_const k p f c) =
              beal_font_dual_alg p f s (g c) /\
              g c IN ring_carrier algebraic_numbers`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FONTAINE_DUAL_EV_CONST] THEN
    ASM_MESON_TAC[BEAL_JETS_PRISM_SEPARATION_BR];
    ALL_TAC] THEN
  (* xi s *)
  SUBGOAL_THEN
   `beal_jets_fontaine_xi (k:K ring) p f s IN
    ring_carrier (beal_jets_fontaine_r k p f) /\
    beal_jets_fontaine_dual_ev k p f s g (beal_jets_fontaine_xi k p f s) =
    beal_font_dual p f s (pbeal_xi p f s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FONTAINE_XI] THEN
    REWRITE_TAC[beal_jets_fontaine_xi] THEN
    MATCH_MP_TAC BEAL_JETS_FONTAINE_DUAL_EV_INCL THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[BEAL_FONT_XI];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_FONTAINE_DUAL_SQ THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP
   (REWRITE_RULE[IMP_CONJ] BEAL_JETS_PRISM_CONSTRUCTION_CLEAR_HOM) th]) THEN
  MATCH_MP_TAC BEAL_FONT_CLEAR THEN
  ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]);;

(* The tuple is a prism (the labels in the proof are the projections of      *)
(* beal_jets_prism in Beal/beal_jets_prism.ml, or the conjunct in words)     *)
let BEAL_JETS_FONTAINE_PRISM = prove
 (`!(k:K ring) (p:num) (f:complex->real).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f
        ==> beal_jets_prism k p f (beal_jets_fontaine_prism k p f)`,
REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_prism; BEAL_JETS_FONTAINE_PRISM_CLAUSES] THEN
  ASM_REWRITE_TAC[beal_jets_slot; IN_ELIM_THM; FORALL_PAIR_THM; FST; SND] THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`] BEAL_FONT_T) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`]
    BEAL_JETS_FONTAINE_INCL) THEN
  (* BEAL_JETS_PRISM_OF, _EV, _EV_OF, _NORM_EV_LE_ONE, _ETA, _XI_REGULAR,   *)
  (* _D with the value at zero, _D_ADD, _D_MUL, _CLEAR and the three         *)
  (* contacts: citations                                                     *)
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_CONST; BEAL_JETS_FONTAINE_EV;
               BEAL_JETS_FONTAINE_EV_CONST; BEAL_JETS_FONTAINE_NORM_EV_LE;
               BEAL_JETS_FONTAINE_ETA; BEAL_JETS_FONTAINE_XI_REGULAR;
               BEAL_FONT_D; BEAL_FONT_D_ZERO; BEAL_FONT_D_ADD;
               BEAL_FONT_D_MUL; BEAL_JETS_FONTAINE_CLEAR;
               BEAL_JETS_FONTAINE_CONTACT_DISCR;
               BEAL_JETS_FONTAINE_CONTACT_UNRAM;
               BEAL_JETS_FONTAINE_CONTACT_FROB; beal_jets_fontaine_match] THEN
  REPEAT CONJ_TAC THENL
   [(* BEAL_JETS_PRISM_IS_TEICH *)
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `pbeal_ainf p f` THEN ASM_SIMP_TAC[];
    (* zero is a Teichmuller element *)
    EXISTS_TAC `ring_0 (pbeal_ainf p f)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    (* BEAL_JETS_PRISM_TEICH_ONE *)
    EXISTS_TAC `ring_1 (pbeal_ainf p f)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
    (* BEAL_JETS_PRISM_TEICH_MUL *)
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:int->cp` (CONJUNCTS_THEN2 ASSUME_TAC
        (SUBST1_TAC o SYM)))
     (X_CHOOSE_THEN `v:int->cp` (CONJUNCTS_THEN2 ASSUME_TAC
        (SUBST1_TAC o SYM)))) THEN
    EXISTS_TAC `ring_mul (pbeal_ainf p f) u v` THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
    (* BEAL_JETS_PRISM_TEICH_NE *)
    MAP_EVERY X_GEN_TAC
     [`x:((int->cp)#K->int)->bool`; `t:num`; `g:K->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:int->cp` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    UNDISCH_THEN `beal_jets_fontaine_incl (k:K ring) p f u = x`
     (SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_INCL] THEN
    MATCH_MP_TAC BEAL_FONT_AT_SHIFT_T_NE THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    (* BEAL_JETS_PRISM_TEICH_CONSISTENT *)
    MAP_EVERY X_GEN_TAC
     [`x:((int->cp)#K->int)->bool`; `t:num`; `n:num`; `g:K->complex`;
      `h:K->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:int->cp` (CONJUNCTS_THEN2 ASSUME_TAC
        (SUBST1_TAC o SYM))) STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_INCL] THEN
    MATCH_MP_TAC BEAL_FONT_AT_SHIFT_ADD_T THEN ASM_REWRITE_TAC[];
    (* BEAL_JETS_PRISM_IS_TEICH_TEICH *)
    REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_teich] THEN
    EXISTS_TAC `beal_font_br p f s x` THEN
    ASM_SIMP_TAC[BEAL_FONT_BR_MEM];
    (* BEAL_JETS_PRISM_EV_TEICH *)
    REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_teich] THEN
    ASM_SIMP_TAC[BEAL_JETS_PRISM_SEPARATION_EV_TEICH];
    (* BEAL_JETS_PRISM_XI_DEF *)
    GEN_TAC THEN
    REWRITE_TAC[beal_jets_fontaine_xi; beal_jets_fontaine_teich] THEN
    MP_TAC(ISPECL [`p:num`; `f:complex->real`; `s:num`] BEAL_FONT_XI) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [CONJUNCT2 th]) THEN
    SUBGOAL_THEN
     `beal_font_br p f s (ring_of_num (pbeal_cp f) p) IN
      ring_carrier (pbeal_ainf p f)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_FONT_BR_MEM]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th; RING_OF_NUM;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    (* BEAL_JETS_PRISM_XI_EQ_PROD *)
    GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC BEAL_JETS_FONTAINE_XI_EQ THEN ASM_REWRITE_TAC[];
    (* BEAL_JETS_PRISM_KER *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_FONTAINE_KERNEL THEN
    ASM_REWRITE_TAC[];
    (* BEAL_JETS_PRISM_EV_ETA_NE *)
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `p1:num`;
                   `p1':num`; `p2:K->complex`; `p2':K->complex`]
      BEAL_JETS_FONTAINE_EV_ETA_NE) THEN
    ASM_REWRITE_TAC[]]);;

(* The lifting properties, polymorphic in the types A, B, C of the rings *)
let BEAL_JETS_FONTAINE_LIFTS = prove
 (`!(k:K ring) (p:num) (f:complex->real).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f
        ==> beal_jets_prism_lifts k p f (beal_jets_fontaine_prism k p f)
                                  (:A) (:B) (:C)`,
REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_prism_lifts; BEAL_JETS_FONTAINE_PRISM_CLAUSES] THEN
  REWRITE_TAC[FST; SND] THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`] BEAL_FONT_T) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`]
    BEAL_JETS_FONTAINE_INCL) THEN
  CONJ_TAC THENL
   [(* BEAL_JETS_PRISM_LIFTS_LIFT *)
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `f:complex->real`; `b:B ring`; `c:cp->B`;
                   `m:num`; `n:num`] BEAL_FONT_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:(int->cp)->num->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_homomorphism (pbeal_ainf p f,(a:A ring))
        ((fw:(num->B)->A) o (h:(int->cp)->num->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `beal_witt p n (b:B ring)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `beal_jets_fontaine_pair (k:K ring) p f (a:A ring)
        ((fw:(num->B)->A) o (h:(int->cp)->num->B)) (oo:K->A)` THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_PAIR; BEAL_JETS_FONTAINE_PAIR_CONST] THEN
    X_GEN_TAC `x:((int->cp)#K->int)->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `u:int->cp` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:int->cp` o check (fun th ->
      free_in `beal_witt_teich:B ring->num->B->num->B` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `z:cp` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_PAIR_INCL; BEAL_JETS_FONTAINE_EV_INCL;
                 o_THM];
    (* BEAL_JETS_PRISM_LIFTS_HOM_EXT *)
    MAP_EVERY X_GEN_TAC
     [`a:C ring`; `N:num`; `h:(((int->cp)#K->int)->bool)->C`;
      `g:(((int->cp)#K->int)->bool)->C`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC BEAL_JETS_FONTAINE_PAIR_EXT THEN
    EXISTS_TAC `a:C ring` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`p:num`; `f:complex->real`; `a:C ring`;
      `(h:(((int->cp)#K->int)->bool)->C) o beal_jets_fontaine_incl (k:K ring) p f`;
      `(g:(((int->cp)#K->int)->bool)->C) o beal_jets_fontaine_incl (k:K ring) p f`;
      `N:num`] BEAL_FONT_HOM_EXT) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `beal_jets_fontaine_r (k:K ring) p f` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `beal_jets_fontaine_r (k:K ring) p f` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `u:int->cp` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `u:int->cp` THEN
      ASM_REWRITE_TAC[]]]);;

(* The coefficient prisms for the local jet construction (the prism is the   *)
(* constant)                                                                 *)
let BEAL_JETS_PRISMS = prove
 (`!(k:K ring) (p:num) (f:complex->real).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f
        ==> beal_jets_prism k p f (beal_jets_fontaine_prism k p f) /\
            beal_jets_prism_lifts k p f (beal_jets_fontaine_prism k p f)
                                  (:A) (:B) (:C)`,
  SIMP_TAC[BEAL_JETS_FONTAINE_PRISM; BEAL_JETS_FONTAINE_LIFTS]);;

type_invention_error := false;;
