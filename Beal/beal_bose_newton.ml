(* ========================================================================= *)
(* The Vandermonde rescue. A leg that contains, for every letter w, a spike  *)
(* (an observation of absolute value exp(-s) at w that vanishes at the other *)
(* letters) dominates the tap of the identity up to the fee s                *)
(* (BEAL_BOSE_SLICE_RESCUE_OF_SPIKES); power legs of labels with distinct    *)
(* residues contain such spikes (products of the differences x - x i), for   *)
(* one coordinate (BEAL_BOSE_SLICE_RESCUE_LABEL) and for the slices of words *)
(* (BEAL_BOSE_SLICE_RESCUE_SLICE). The file has no definition.               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A price model is L:beal_pm with beal_cone_price_model L, with the field *)
(*   beal_cone_pm_ring L and the absolute value beal_cone_pm_av L. A leg is  *)
(*   M:beal_leg with beal_cone_leg L X M; it is the set of its observations  *)
(*   (g IN M), and a closed leg has beal_cone_leg_closed L X M. The leg at   *)
(*   the site c is beal_cone_leg_at_site L X M c, the tap of f at c is       *)
(*   beal_cone_body_tap L X c f (the identity is \x. x), domination up to a  *)
(*   fee is beal_cone_body_frame_le L X, the power leg of f is               *)
(*   beal_cone_leg_power L X f. Observations u . y, y - z are written out    *)
(*   with ring_mul, ring_sub; they are constrained on X only.                *)
(* - That the labels have absolute value at most 1 is                        *)
(*   !i. i IN X ==> x i IN beal_cone_pm_int L (it carries the typing of x,   *)
(*   as in Beal/beal_degree_power.ml); pairwise conditions are written out   *)
(*   (!i j. i IN X /\ j IN X /\ ~(i = j) ==> ..); the number of elements of  *)
(*   X is CARD X, with FINITE X.                                             *)
(* - BEAL_BOSE_SLICE_SPIKE: the index set of the factors is a finite set     *)
(*   D:E->bool of any type (the proofs apply it with X DELETE w and with a   *)
(*   set of pairs of numbers), t:E->idx->A.                                  *)
(* - BEAL_BOSE_SLICE_RESCUE_LABEL: the labels are indexed by a finite set Y  *)
(*   of idx (the proof uses BEAL_BOSE_SLICE_RESCUE_LABEL_ID with the carrier *)
(*   Y).                                                                     *)
(* - BEAL_BOSE_SLICE_RESCUE_SLICE: the labels are x:idx->A on ixnums m (the  *)
(*   labels of Beal/beal_bose_residue_labels.ml); the slice is the carrier   *)
(*   beal_bose_slice_slice m n k of Beal/beal_bose_slice.ml; the letter i of *)
(*   a word v is ixapp {i | i < n} v i; the sum over the coordinates is      *)
(*   beal_cone_body_sum .. {i | i < n}; k is a natural number with           *)
(*   k < n * m + 1.                                                          *)
(* - The file needs the cost laws of Beal/beal_cone.ml                       *)
(*   (BEAL_BOSE_SLICE_RESCUE_OF_SPIKES uses the law                          *)
(*   BEAL_CONE_COSTS_LEG_DISCOUNT; no theorem of this file stands below      *)
(*   Beal/beal_cone.ml).                                                     *)
(* - Typing is explicit: u, z in the carrier of the field; in                *)
(*   BEAL_BOSE_SLICE_FACTOR_MEM y is typed on X; in BEAL_BOSE_SLICE_SPIKE t  *)
(*   is typed on D and X.                                                    *)
(* - BEAL_BOSE_SLICE_SPIKE has FINITE D and w IN X; its conclusion on the    *)
(*   letters v other than w is for v IN X.                                   *)
(* - The placement of a sum at a site is BEAL_CONE_LEG_PLACE_SUM of          *)
(*   Beal/beal_degree_leg_sum.ml (the file has the needs line of             *)
(*   Beal/beal_degree_leg_sum.ml, which stands below it).                    *)
(* Inputs: Beal/beal_cone_costs.ml (through it Beal/beal_cone_price.ml:      *)
(* beal_cone_body_frame_le), Beal/beal_cone.ml (the laws                     *)
(* BEAL_CONE_COSTS_...), Beal/beal_degree_power.ml, Beal/beal_bose_slice.ml. *)
(* Support lemmas of the proofs: BEAL_BOSE_NEWTON_AV (field and absolute     *)
(* value of a price model), _CANCEL, _MUL_SUB (ring identities), _SUM_MEM (a *)
(* finite sum of observations of a leg is an observation of the leg),        *)
(* _INT_MUL, _SIGMA (the pairs (i,j) with i < n and j < f i: finite, of      *)
(* cardinality the sum).                                                     *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_degree_power.ml";;
needs "Beal/beal_degree_leg_sum.ml";;
needs "Beal/beal_bose_slice.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Support lemmas of the proofs.                                             *)
(* ------------------------------------------------------------------------- *)

(* the field and the absolute value of a price model *)
let BEAL_BOSE_NEWTON_AV = prove
 (`!L:beal_pm.
        beal_cone_price_model L
        ==> field (beal_cone_pm_ring L) /\
            ~(ring_1 (beal_cone_pm_ring L) = ring_0 (beal_cone_pm_ring L)) /\
            absolute_value (beal_cone_pm_ring L) (beal_cone_pm_av L)`,
  MESON_TAC[BEAL_CONE_PM_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
            BEAL_CONE_PM_FIELD; FIELD_NONTRIVIAL]);;

(* two ring identities *)
let BEAL_BOSE_NEWTON_CANCEL = prove
 (`!(r:A ring) u i f g.
        u IN ring_carrier r /\ i IN ring_carrier r /\ f IN ring_carrier r /\
        g IN ring_carrier r /\ ring_mul r i g = ring_1 r
        ==> ring_mul r (ring_mul r (ring_mul r u i) f) g = ring_mul r u f`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let BEAL_BOSE_NEWTON_MUL_SUB = prove
 (`!(r:A ring) u y z.
        u IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_mul r u (ring_sub r y z) =
            ring_add r (ring_mul r u y) (ring_neg r (ring_mul r u z))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* a finite sum of observations of a leg is an observation of the leg        *)
let BEAL_BOSE_NEWTON_SUM_MEM = prove
 (`!(L:beal_pm) X M (D:E->bool) h.
        beal_cone_price_model L /\ beal_cone_leg L X M /\ FINITE D /\
        (!w. w IN D ==> h w IN M)
        ==> (\x. ring_sum (beal_cone_pm_ring L) D (\w. h w x)) IN M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`D:E->bool`,`D:E->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES; NOT_IN_EMPTY] THEN
    MATCH_MP_TAC BEAL_CONE_LEG_CONST_MEM THEN
    MAP_EVERY EXISTS_TAC [`L:beal_pm`; `X:idx->bool`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_0 THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_INT_SUBRING];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w0:E`; `D:E->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `\x:idx. ring_add (beal_cone_pm_ring (L:beal_pm)) ((h:E->idx->A) w0 x)
               (ring_sum (beal_cone_pm_ring L) D (\w. h w x))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_LEG_SPANS_LEG_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(h:E->idx->A) w0`;
      `\x:idx. ring_sum (beal_cone_pm_ring (L:beal_pm)) (D:E->bool)
                 (\w. (h:E->idx->A) w x)`] o
     CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
    SUBGOAL_THEN
     `(h:E->idx->A) w0 x IN ring_carrier (beal_cone_pm_ring (L:beal_pm))`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_TYPED]]);;

let BEAL_BOSE_SLICE_RESCUE_OF_SPIKES = prove
 (`!(L:beal_pm) X M c s.
        beal_cone_price_model L /\ FINITE X /\ beal_cone_leg L X M /\
        (!w. w IN X
             ==> ?g. g IN M /\ beal_cone_pm_av L (g w) = exp(--s) /\
                     !v. v IN X /\ ~(v = w)
                         ==> g v = ring_0 (beal_cone_pm_ring L))
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_tap L X c (\x:idx. x))
              (beal_cone_leg_at_site L X M c) s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_NEWTON_AV) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `g:idx->idx->A` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    check (is_forall o concl)) THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_leg_tap (L:beal_pm) X (\x:idx. x)`; `M:(idx->A)->bool`;
    `c:real^2`; `beal_cone_pm_scl (L:beal_pm) s`]
   BEAL_CONE_COSTS_LEG_DISCOUNT) THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_TAP; BEAL_CONE_PM_SCL; BEAL_CONE_PM_SCL_NE_ZERO;
               BEAL_CONE_PM_AV_SCL; LIB_RLOG_EXP; REAL_NEG_NEG;
               BEAL_CONE_LEG_TAP_AT_SITE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `f:idx->A` THEN REWRITE_TAC[BEAL_CONE_LEG_MEM_TAP] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `beal_cone_pm_scl (L:beal_pm) s IN ring_carrier (beal_cone_pm_ring L) /\
    beal_cone_pm_av L (beal_cone_pm_scl L s) = exp(--s)`
  MP_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_PM_SCL; BEAL_CONE_PM_AV_SCL]; ALL_TAC] THEN
  SPEC_TAC(`beal_cone_pm_scl (L:beal_pm) s`,`u:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:idx. w IN X
            ==> (g:idx->idx->A) w w IN ring_carrier (beal_cone_pm_ring L) /\
                ring_inv (beal_cone_pm_ring L) (g w w) IN
                ring_carrier (beal_cone_pm_ring L) /\
                ~(g w w = ring_0 (beal_cone_pm_ring L)) /\
                (f:idx->A) w IN ring_carrier (beal_cone_pm_ring L) /\
                beal_cone_pm_av L (f w) <= &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:idx->idx->A) w w IN ring_carrier (beal_cone_pm_ring L)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_TYPED]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV; GSYM BEAL_CONE_PM_MEM_INT] THEN
    MP_TAC(ISPECL
     [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`;
      `(g:idx->idx->A) w w`] ABSOLUTE_VALUE_EQ_0) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_EXP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = \w:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
                  (ring_mul (beal_cone_pm_ring L) u
                     (ring_inv (beal_cone_pm_ring L) ((g:idx->idx->A) w w)))
                  ((f:idx->A) w)` THEN
  SUBGOAL_THEN
   `!w:idx. w IN X
            ==> (a:idx->A) w IN beal_cone_pm_int L /\
                ring_mul (beal_cone_pm_ring L) (a w) ((g:idx->idx->A) w w) =
                ring_mul (beal_cone_pm_ring L) u ((f:idx->A) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:idx` THEN DISCH_TAC THEN EXPAND_TAC "a" THEN
    REWRITE_TAC[BEAL_CONE_PM_MEM_INT] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:idx` o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_inv")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_MUL; ABSOLUTE_VALUE_INV] THEN
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_EXP_NZ; REAL_MUL_LID];
      MATCH_MP_TAC BEAL_BOSE_NEWTON_CANCEL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `\x:idx. ring_sum (beal_cone_pm_ring (L:beal_pm)) X
               (\w. ring_mul (beal_cone_pm_ring L) ((a:idx->A) w)
                      ((g:idx->idx->A) w x))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_pm`; `X:idx->bool`; `M:(idx->A)->bool`; `X:idx->bool`;
      `\(w:idx) (x:idx). ring_mul (beal_cone_pm_ring (L:beal_pm))
                           ((a:idx->A) w) ((g:idx->idx->A) w x)`]
     BEAL_BOSE_NEWTON_SUM_MEM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_pm`; `X:idx->bool`; `M:(idx->A)->bool`; `(a:idx->A) w`;
      `(g:idx->idx->A) w`] BEAL_CONE_LEG_SPANS_LEG_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum (beal_cone_pm_ring (L:beal_pm)) X
      (\w:idx. if w = v
               then ring_mul (beal_cone_pm_ring L) u ((f:idx->A) v)
               else ring_0 (beal_cone_pm_ring L))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:idx->idx->A) w v = ring_0 (beal_cone_pm_ring L)`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RZERO THEN
    ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT]]);;

(* A spike built from as many factors as the degree                          *)
let BEAL_BOSE_SLICE_SPIKE = prove
 (`!(L:beal_pm) X (D:E->bool) M w u s t.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        beal_cone_leg_closed L X M /\ w IN X /\ FINITE D /\
        u IN ring_carrier (beal_cone_pm_ring L) /\
        beal_cone_pm_av L u = exp(--s) /\
        (!d x. d IN D /\ x IN X
               ==> t d x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!d. d IN D
             ==> (\x. ring_mul (beal_cone_pm_ring L) u (t d x)) IN M) /\
        (!d. d IN D ==> beal_cone_pm_av L (t d w) = &1) /\
        (!v. v IN X /\ ~(v = w)
             ==> ?d. d IN D /\ t d v = ring_0 (beal_cone_pm_ring L))
        ==> ?g. g IN M /\
                beal_cone_pm_av L (g w) = exp(--(&(CARD D) * s)) /\
                !v. v IN X /\ ~(v = w)
                    ==> g v = ring_0 (beal_cone_pm_ring L)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_NEWTON_AV) THEN
  EXISTS_TAC
   `\x:idx. ring_product (beal_cone_pm_ring (L:beal_pm)) (D:E->bool)
              (\d. ring_mul (beal_cone_pm_ring L) u ((t:E->idx->A) d x))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_pm`; `X:idx->bool`; `M:(idx->A)->bool`; `D:E->bool`;
      `\(d:E) (x:idx). ring_mul (beal_cone_pm_ring (L:beal_pm)) u
                         ((t:E->idx->A) d x)`]
     BEAL_CONE_LEG_CLOSED_PROD_MEM) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`;
      `\d:E. ring_mul (beal_cone_pm_ring (L:beal_pm)) u
               ((t:E->idx->A) d w)`; `D:E->bool`]
     ABSOLUTE_VALUE_RING_PRODUCT) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `product (D:E->bool) (\d. exp(--s))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `d:E` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; REAL_MUL_RID];
      ASM_SIMP_TAC[PRODUCT_CONST; GSYM REAL_EXP_N] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC];
    X_GEN_TAC `v:idx` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_PRODUCT_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:idx`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:E` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO]]);;

let BEAL_BOSE_SLICE_FACTOR_MEM = prove
 (`!(L:beal_pm) X M u y z.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        u IN ring_carrier (beal_cone_pm_ring L) /\
        z IN ring_carrier (beal_cone_pm_ring L) /\
        (!x. x IN X ==> y x IN ring_carrier (beal_cone_pm_ring L)) /\
        (\x. ring_mul (beal_cone_pm_ring L) u (y x)) IN M /\
        beal_cone_pm_av L (ring_mul (beal_cone_pm_ring L) u z) <= &1
        ==> (\v. ring_mul (beal_cone_pm_ring L) u
                   (ring_sub (beal_cone_pm_ring L) (y v) z)) IN M`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `\x:idx. ring_add (beal_cone_pm_ring (L:beal_pm))
               (ring_mul (beal_cone_pm_ring L) u ((y:idx->A) x))
               (ring_neg (beal_cone_pm_ring L)
                  (ring_mul (beal_cone_pm_ring L) u z))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_LEG_SPANS_LEG_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) u ((y:idx->A) x)`;
      `\x:idx. ring_neg (beal_cone_pm_ring (L:beal_pm))
                 (ring_mul (beal_cone_pm_ring L) u (z:A))`] o
     CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC BEAL_CONE_LEG_CONST_MEM THEN
    MAP_EVERY EXISTS_TAC [`L:beal_pm`; `X:idx->bool`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_NEG THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_INT_SUBRING; BEAL_CONE_PM_MEM_INT; RING_MUL];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_BOSE_NEWTON_MUL_SUB THEN ASM_SIMP_TAC[]]);;

let BEAL_BOSE_SLICE_INT_MUL = prove
 (`!(L:beal_pm) u z s.
        beal_cone_price_model L /\
        u IN ring_carrier (beal_cone_pm_ring L) /\
        z IN ring_carrier (beal_cone_pm_ring L) /\
        &0 <= s /\ beal_cone_pm_av L u = exp(--s) /\
        beal_cone_pm_av L z <= &1
        ==> beal_cone_pm_av L (ring_mul (beal_cone_pm_ring L) u z) <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (beal_cone_pm_ring L) u z IN beal_cone_pm_int (L:beal_pm)`
  MP_TAC THENL [ALL_TAC; SIMP_TAC[BEAL_CONE_PM_MEM_INT]] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN
  ASM_SIMP_TAC[BEAL_CONE_PM_INT_SUBRING; BEAL_CONE_PM_MEM_INT] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC);;

(* u . z is in the ring of integers (the form of BEAL_BOSE_SLICE_INT_MUL     *)
(* used below)                                                               *)
let BEAL_BOSE_NEWTON_INT_MUL = prove
 (`!(L:beal_pm) u z s.
        beal_cone_price_model L /\
        u IN ring_carrier (beal_cone_pm_ring L) /\ &0 <= s /\
        beal_cone_pm_av L u = exp(--s) /\ z IN beal_cone_pm_int L
        ==> ring_mul (beal_cone_pm_ring L) u z IN beal_cone_pm_int L`,
  REWRITE_TAC[BEAL_CONE_PM_MEM_INT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL] THEN MATCH_MP_TAC BEAL_BOSE_SLICE_INT_MUL THEN
  EXISTS_TAC `s:real` THEN ASM_REWRITE_TAC[]);;

let BEAL_BOSE_SLICE_RESCUE_LABEL_ID = prove
 (`!(L:beal_pm) X c s u x.
        beal_cone_price_model L /\ FINITE X /\ &0 <= s /\
        u IN ring_carrier (beal_cone_pm_ring L) /\
        beal_cone_pm_av L u = exp(--s) /\
        (!i. i IN X ==> x i IN beal_cone_pm_int L) /\
        (!i j. i IN X /\ j IN X /\ ~(i = j)
               ==> beal_cone_pm_av L
                     (ring_sub (beal_cone_pm_ring L) (x i) (x j)) = &1)
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_tap L X c (\x:idx. x))
              (beal_cone_leg_at_site L X
                 (beal_cone_leg_power L X
                    (\z. ring_mul (beal_cone_pm_ring L) u (x z))) c)
              ((&(CARD X) - &1) * s)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_SLICE_RESCUE_OF_SPIKES THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_POWER] THEN
  X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i:idx. i IN X
            ==> (x:idx->A) i IN ring_carrier (beal_cone_pm_ring L) /\
                ring_mul (beal_cone_pm_ring L) u (x i) IN beal_cone_pm_int L`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_CONE_PM_MEM_INT];
      MATCH_MP_TAC BEAL_BOSE_NEWTON_INT_MUL THEN EXISTS_TAC `s:real` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `X DELETE (w:idx)`;
    `beal_cone_leg_power (L:beal_pm) X
       (\z. ring_mul (beal_cone_pm_ring L) u ((x:idx->A) z))`;
    `w:idx`; `u:A`; `s:real`;
    `\(i:idx) (v:idx). ring_sub (beal_cone_pm_ring (L:beal_pm))
                         ((x:idx->A) v) (x i)`]
   BEAL_BOSE_SLICE_SPIKE) THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_POWER; BEAL_CONE_LEG_CLOSED_POWER;
               FINITE_DELETE; IN_DELETE; RING_SUB; CARD_DELETE] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `d:idx` THEN STRIP_TAC THEN
      MATCH_MP_TAC BEAL_BOSE_SLICE_FACTOR_MEM THEN
      EXISTS_TAC `X:idx->bool` THEN
      ASM_SIMP_TAC[BEAL_CONE_LEG_POWER; GSYM BEAL_CONE_PM_MEM_INT] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_CONE_LEG_MEM_POWER THEN ASM_SIMP_TAC[];
        ASM_MESON_TAC[BEAL_CONE_PM_MEM_INT]];
      X_GEN_TAC `v:idx` THEN STRIP_TAC THEN EXISTS_TAC `v:idx` THEN
      ASM_SIMP_TAC[RING_SUB_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(CARD(X:idx->bool)) - &1 = &(CARD X - 1)` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= n`) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[];
    REWRITE_TAC[]]);;

(* Single-coordinate rescue *)
let BEAL_BOSE_SLICE_RESCUE_LABEL = prove
 (`!(L:beal_pm) X (Y:idx->bool) c f s u x.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        (!z. z IN X ==> f z IN Y) /\ &0 <= s /\
        u IN ring_carrier (beal_cone_pm_ring L) /\
        beal_cone_pm_av L u = exp(--s) /\
        (!i. i IN Y ==> x i IN beal_cone_pm_int L) /\
        (!i j. i IN Y /\ j IN Y /\ ~(i = j)
               ==> beal_cone_pm_av L
                     (ring_sub (beal_cone_pm_ring L) (x i) (x j)) = &1)
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_tap L X c f)
              (beal_cone_leg_at_site L X
                 (beal_cone_leg_power L X
                    (\z. ring_mul (beal_cone_pm_ring L) u (x (f z)))) c)
              ((&(CARD Y) - &1) * s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:idx. i IN Y
            ==> ring_mul (beal_cone_pm_ring L) u ((x:idx->A) i) IN
                beal_cone_pm_int L`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_BOSE_NEWTON_INT_MUL THEN
    EXISTS_TAC `s:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `Y:idx->bool`; `c:real^2`; `s:real`; `u:A`; `x:idx->A`]
   BEAL_BOSE_SLICE_RESCUE_LABEL_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `Y:idx->bool`; `X:idx->bool`;
    `beal_cone_body_tap (L:beal_pm) Y c (\x:idx. x)`;
    `beal_cone_leg_at_site (L:beal_pm) Y
       (beal_cone_leg_power L Y
          (\z. ring_mul (beal_cone_pm_ring L) u ((x:idx->A) z))) c`;
    `(&(CARD(Y:idx->bool)) - &1) * s`; `f:idx->idx`]
   BEAL_CONE_BODY_FRAME_LE_COMAP) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER;
               BEAL_CONE_BODY_COMAP_TAP; BEAL_CONE_LEG_COMAP_AT_SITE;
               BEAL_CONE_LEG_COMAP_POWER; ETA_AX]);;

(* the index set of the spike of BEAL_BOSE_SLICE_RESCUE_SLICE (the pairs     *)
(* (i,j) with j below the letter i of w) and its cardinality                 *)
let BEAL_BOSE_NEWTON_SIGMA = prove
 (`!(n:num) f.
        FINITE {(i:num),(j:num) | i < n /\ j < f i} /\
        CARD {(i:num),(j:num) | i < n /\ j < f i} = nsum {i | i < n} f`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{i:num | i < n}`; `\i:num. {j:num | j < f i}`]
    CARD_PRODUCT_DEPENDENT_NSUM) THEN
  MP_TAC(ISPECL [`\(i:num) (j:num). i,j`; `{i:num | i < n}`;
                 `\i:num. {j:num | j < f i}`] FINITE_PRODUCT_DEPENDENT) THEN
  REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; ETA_AX] THEN
  SIMP_TAC[]);;

(* Multivariate rescue at the total degree of the slice                      *)
let BEAL_BOSE_SLICE_RESCUE_SLICE = prove
 (`!(L:beal_pm) (m:num) (n:num) c s u x (k:num).
        beal_cone_price_model L /\ &0 <= s /\
        u IN ring_carrier (beal_cone_pm_ring L) /\
        beal_cone_pm_av L u = exp(--s) /\
        (!i. i IN ixnums m ==> x i IN beal_cone_pm_int L) /\
        (!i j. i IN ixnums m /\ j IN ixnums m /\ ~(i = j)
               ==> beal_cone_pm_av L
                     (ring_sub (beal_cone_pm_ring L) (x i) (x j)) = &1) /\
        k < n * m + 1
        ==> beal_cone_body_frame_le L (beal_bose_slice_slice m n k)
              (beal_cone_body_tap L (beal_bose_slice_slice m n k) c
                                  (\x:idx. x))
              (beal_cone_body_sum L (beal_bose_slice_slice m n k)
                 {i | i < n}
                 (\i. beal_cone_leg_at_site L (beal_bose_slice_slice m n k)
                        (beal_cone_leg_power L (beal_bose_slice_slice m n k)
                           (\v. ring_mul (beal_cone_pm_ring L) u
                                  (x (ixapp {i | i < n} v i)))) c))
              (&k * s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!v (i:num). v IN beal_bose_slice_slice m n k /\ i < n
                ==> ixapp {i | i < n} v i = Ixn (beal_wc_val n v i) /\
                    beal_wc_val n v i < m`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_bose_slice_slice; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_BOSE_SLICE_WORD_COORD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:num. j < m
            ==> (x:idx->A) (Ixn j) IN beal_cone_pm_int L /\
                x (Ixn j) IN ring_carrier (beal_cone_pm_ring L) /\
                ring_mul (beal_cone_pm_ring L) u (x (Ixn j)) IN
                beal_cone_pm_int L`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:idx->A) (Ixn j) IN beal_cone_pm_int L` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT];
      MATCH_MP_TAC BEAL_BOSE_NEWTON_INT_MUL THEN EXISTS_TAC `s:real` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(i:num) (j:num).
        i < m /\ j < m /\ ~(i = j)
        ==> beal_cone_pm_av L
              (ring_sub (beal_cone_pm_ring L) ((x:idx->A) (Ixn i))
                        (x (Ixn j))) = &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `SL = beal_bose_slice_slice m n k` THEN
  SUBGOAL_THEN `FINITE (SL:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "SL" THEN REWRITE_TAC[BEAL_BOSE_SLICE_SLICE_FINITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `SL:idx->bool`; `{i:num | i < n}`;
    `\i:num. beal_cone_leg_power (L:beal_pm) SL
               (\v. ring_mul (beal_cone_pm_ring L) u
                      ((x:idx->A) (ixapp {i | i < n} v i)))`; `c:real^2`]
   BEAL_CONE_LEG_PLACE_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC
   `M = beal_cone_leg_sum (L:beal_pm) SL {i:num | i < n}
          (\i. beal_cone_leg_power L SL
                 (\v. ring_mul (beal_cone_pm_ring L) u
                        ((x:idx->A) (ixapp {i | i < n} v i))))` THEN
  SUBGOAL_THEN
   `beal_cone_leg (L:beal_pm) SL M /\ beal_cone_leg_closed L SL M /\
    (!i:num. i < n
             ==> (\v. ring_mul (beal_cone_pm_ring L) u
                        ((x:idx->A) (ixapp {i | i < n} v i))) IN M)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_LEG_SUM THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER];
      MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_SUM THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER;
                   BEAL_CONE_LEG_CLOSED_POWER];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`L:beal_pm`; `SL:idx->bool`; `{i:num | i < n}`;
        `\i:num. beal_cone_leg_power (L:beal_pm) SL
                   (\v. ring_mul (beal_cone_pm_ring L) u
                          ((x:idx->A) (ixapp {i | i < n} v i)))`; `i:num`]
       BEAL_CONE_LEG_SINGLE_LE_SUM) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER; IN_ELIM_THM;
                   SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC BEAL_CONE_LEG_MEM_POWER THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_BOSE_SLICE_RESCUE_OF_SPIKES THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`n:num`; `beal_wc_val n w`] BEAL_BOSE_NEWTON_SIGMA) THEN
  SUBGOAL_THEN `nsum {i:num | i < n} (beal_wc_val n w) = k` SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_BOSE_SLICE_SUM_VAL THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `SL:idx->bool`;
    `{(i:num),(j:num) | i < n /\ j < beal_wc_val n w i}`;
    `M:(idx->A)->bool`; `w:idx`; `u:A`; `s:real`;
    `\(q:num#num) (v:idx).
        ring_sub (beal_cone_pm_ring (L:beal_pm))
          ((x:idx->A) (ixapp {i | i < n} v (FST q))) (x (Ixn (SND q)))`]
   BEAL_BOSE_SLICE_SPIKE) THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM;
                  FST; SND] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `v:idx`] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_SUB THEN
    SUBGOAL_THEN `j:num < m` ASSUME_TAC THENL
     [ASM_SMT_TAC[LT_TRANS]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `j:num < m` ASSUME_TAC THENL
     [ASM_SMT_TAC[LT_TRANS]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:beal_pm`; `SL:idx->bool`; `M:(idx->A)->bool`; `u:A`;
      `\v:idx. (x:idx->A) (ixapp {i:num | i < n} v i)`;
      `(x:idx->A) (Ixn j)`]
     BEAL_BOSE_SLICE_FACTOR_MEM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[LT_TRANS]; ASM_ARITH_TAC];
    X_GEN_TAC `v:idx` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:num`; `n:num`; `k:num`; `v:idx`; `w:idx`]
      BEAL_BOSE_SLICE_DESCENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`i:num`; `beal_wc_val n v i`] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[]]);;

type_invention_error := false;;
