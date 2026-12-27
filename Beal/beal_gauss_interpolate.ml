(* ========================================================================= *)
(* Interpolation along orthogonal points: the price of a coefficient tensor  *)
(* of a polynomial tensor is bounded by the limit of the prices of its       *)
(* evaluations at points along which the monomials are orthogonal. The       *)
(* coefficients are recovered from finitely many evaluations by inverting a  *)
(* matrix of monomial values chosen with almost maximal determinant.         *)
(*                                                                           *)
(* The file has no definition.                                               *)
(*   BEAL_GAUSS_DET_ROW       the determinant after replacing one row        *)
(*   BEAL_GAUSS_MATRIX        a matrix with rows in S whose inverse has      *)
(*                            entries bounded by t / r                       *)
(*   BEAL_GAUSS_ORTHOGONAL_INTERPOLATE                                       *)
(*                            the interpolation                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Matrices (as in Beal/beal_degree_action.ml): the index set of           *)
(*   BEAL_GAUSS_DET_ROW and BEAL_GAUSS_MATRIX is a finite set s:N->bool of   *)
(*   any type N; a matrix is M:N->N->A with M IN rmatrix k s s               *)
(*   (Library/rmatrix.ml), a vector is a function with values in the carrier *)
(*   on s (in rvector k s when it is a row of a matrix); the determinant is  *)
(*   ring_det k s M, invertibility is ring_unit k, the inverse is            *)
(*   rmatrix_inv k s M, and M with the row d replaced by x is                *)
(*   \i. if i = d then x else M i.                                           *)
(* - BEAL_GAUSS_MATRIX: the set S of vectors is a set of elements of         *)
(*   rvector k s (S SUBSET rvector k s), so that the rows M j of a matrix of *)
(*   rmatrix k s s can be members of S; the sums are ring_sum k s. v is an   *)
(*   absolute value on the field k (not necessarily ultrametric):            *)
(*   absolute_value k v.                                                     *)
(* - BEAL_GAUSS_ORTHOGONAL_INTERPOLATE: orthogonality, polynomials,          *)
(*   coefficient tensors as in Beal/beal_gauss_generic.ml and                *)
(*   Beal/beal_gauss_lift.ml. The plane price is its value function Q with   *)
(*   rh_plane_price k v Q (the letter P is the polynomial tensor); the       *)
(*   evaluation of the polynomial tensor at x i is                           *)
(*   \z. poly_evaluate k (P z) (x i); the net u is not trivial               *)
(*   (~trivial_limit u) and the limit is --->; the finite sets s and D as in *)
(*   BEAL_GAUSS_GOOD_LOWER (Beal/beal_gauss_lift.ml); the logarithm of the   *)
(*   size of D is log (&(CARD D)), D being nonempty (it contains d).         *)
(* - The typing of the points x is the eventual typing inside                *)
(*   beal_gauss_orthogonal.                                                  *)
(* - Typing is explicit: field k; the vectors and the functions a of the     *)
(*   hypothesis of BEAL_GAUSS_MATRIX are in the carrier.                     *)
(* Proofs. BEAL_GAUSS_DET_ROW: by the cofactor expansion of the replaced row *)
(* (RING_DET_ROW_COFACTOR_EXPANSION) and the entries of the inverse.         *)
(* BEAL_GAUSS_MATRIX: a matrix with rows in S and nonzero determinant by     *)
(* exchanging rows (BEAL_GAUSS_INTERPOLATE_SEED), then one whose determinant *)
(* is within the factor t of the supremum; the bound of a determinant by its *)
(* entries is BEAL_GAUSS_INTERPOLATE_DET_LE (number of permutations times    *)
(* C^n), proved from the definition of ring_det.                             *)
(* BEAL_GAUSS_ORTHOGONAL_INTERPOLATE: BEAL_GAUSS_EXPAND,                     *)
(* RH_PRICE_VAL_SUM_LE, RH_FLEX_PRICE_VAL_SMUL; the coefficients are         *)
(* recovered by cancelling the matrix against its inverse                    *)
(* (RMATRIX_MUL_LINV_CANCEL) in BEAL_GAUSS_INTERPOLATE_RECON.                *)
(* Lemmas: BEAL_GAUSS_INTERPOLATE_FIELD_LEMMA, _DET_LE, _UPDATE,             *)
(* _SEED, _INV, _SUM_MEMBER, _RECON.                                         *)
(* Inputs: Beal/beal_gauss_generic.ml, Beal/beal_gauss_lift.ml;              *)
(* Tensor/rh_price_sum.ml through the prelude; Library/rmatrix.ml,           *)
(* Library/ring_det.ml.                                                      *)
(* Used in Beal/beal_gauss_extend.ml (BEAL_GAUSS_EXTEND_EXTENDING: the       *)
(* condition BEAL_GAUSS_GOOD_LOWER of beal_gauss_good).                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_generic.ml";;
needs "Beal/beal_gauss_lift.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A field identity for the entries of the inverse *)
let BEAL_GAUSS_INTERPOLATE_FIELD_LEMMA = prove
 (`!f (a:A) b c.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_mul f (ring_mul f a (ring_mul f (ring_inv f c) b)) c =
            ring_mul f a b`,
  FIELD_TAC);;

(* The determinant after replacing one row *)
let BEAL_GAUSS_DET_ROW = prove
 (`!(k:A ring) (s:N->bool) M d x.
        field k /\ FINITE s /\ M IN rmatrix k s s /\
        ring_unit k (ring_det k s M) /\
        d IN s /\ (!j. j IN s ==> x j IN ring_carrier k)
        ==> ring_det k s (\i. if i = d then x else M i) =
            ring_mul k
              (ring_sum k s (\j. ring_mul k (x j) (rmatrix_inv k s M j d)))
              (ring_det k s M)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_det k s (\i j. if i = d then (x:N->A) j else M i j)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DET_ROW_COFACTOR_EXPANSION] THEN
  ASM_SMT_TAC[RING_SUM_RMUL; RING_MUL; RMATRIX_INV_COMPONENT; RING_INV;
    RING_COFACTOR; RING_SUM_EQ; BEAL_GAUSS_INTERPOLATE_FIELD_LEMMA; FIELD_UNIT]);;

(* The bound of a determinant by its entries: the number of permutations of  *)
(* the index set times C^n                                                   *)
let BEAL_GAUSS_INTERPOLATE_DET_LE = prove
 (`!(k:A ring) v (s:N->bool) M C.
        field k /\ absolute_value k v /\ FINITE s /\
        (!i j. i IN s /\ j IN s
               ==> M i j IN ring_carrier k /\ v (M i j) <= C)
        ==> v (ring_det k s M) <=
            &(CARD {p:N->N | p permutes s}) * C pow (CARD s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_det] THEN
  TRANS_TAC REAL_LE_TRANS `sum {p:N->N | p permutes s} (\p. (v:A->real) (ring_mul
    k (ring_sign k p) (ring_product k s (\i. (M:N->N->A) i (p i)))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`;
      `\p:N->N. ring_mul k (ring_sign k p)
                  (ring_product k s (\i. (M:N->N->A) i (p i)))`;
      `{p:N->N | p permutes s}`] ABSOLUTE_VALUE_RING_SUM) THEN
    ASM_SIMP_TAC[FINITE_PERMUTATIONS; RING_MUL; RING_SIGN; RING_PRODUCT];
    ALL_TAC] THEN
  MATCH_MP_TAC SUM_BOUND THEN ASM_SIMP_TAC[FINITE_PERMUTATIONS] THEN
  X_GEN_TAC `p:N->N` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i:N. i IN s ==> (p:N->N) i IN s` ASSUME_TAC THENL
   [ASM_MESON_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->real) (ring_sign k (p:N->N)) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_sign; ABSOLUTE_VALUE_NEG; RING_1; ABSOLUTE_VALUE_1;
     FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTE_VALUE_MUL; RING_SIGN; RING_PRODUCT; REAL_MUL_LID;
    ABSOLUTE_VALUE_RING_PRODUCT; FIELD_NONTRIVIAL; PRODUCT_CONST; PRODUCT_LE;
    ABSOLUTE_VALUE_POS]);;

(* A matrix with one row replaced by a typed vector *)
let BEAL_GAUSS_INTERPOLATE_UPDATE = prove
 (`!(k:A ring) (s:N->bool) M j x.
        M IN rmatrix k s s /\ x IN rvector k s /\ j IN s
        ==> (\i. if i = j then x else M i) IN rmatrix k s s`,
  REWRITE_TAC[IN_RMATRIX; IN_RVECTOR; EXTENSIONAL; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* The seed in the proof of BEAL_GAUSS_MATRIX: a matrix with unit            *)
(* determinant whose rows of a given finite set are in S                     *)
let BEAL_GAUSS_INTERPOLATE_SEED = prove
 (`!(k:A ring) v (s:N->bool) S r.
        field k /\ absolute_value k v /\ FINITE s /\
        S SUBSET rvector k s /\
        (!d. d IN s ==> &0 < r d) /\
        (!a d c. (!j. j IN s ==> a j IN ring_carrier k) /\ d IN s /\
                 c < r d * v (a d)
                 ==> ?x. x IN S /\
                         c < v (ring_sum k s (\j. ring_mul k (x j) (a j))))
        ==> !s'. FINITE s'
                 ==> s' SUBSET s
                     ==> ?M. M IN rmatrix k s s /\
                             ring_unit k (ring_det k s M) /\
                             (!j. j IN s' ==> M j IN S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RMATRIX_1; RING_DET_RMATRIX_1; RING_UNIT_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:N`; `s':N->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:N->N->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i l. i IN s /\ l IN s
          ==> (M:N->N->A) i l IN ring_carrier k /\
              rmatrix_inv k s M i l IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_INV; IN_RMATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN `?d:N. d IN s /\ ~(rmatrix_inv k s (M:N->N->A) d j = ring_0 k)`
   (X_CHOOSE_THEN `d:N` STRIP_ASSUME_TAC)
  THENL
   [REWRITE_TAC[MESON[] `(?d:N. P d /\ ~Q d) <=> ~(!d. P d ==> Q d)`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:N->bool`; `M:N->N->A`] RMATRIX_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `j:N` o C AP_THM `j:N`) THEN
    ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT; FIELD_NONTRIVIAL;
      RING_SUM_EQ_0; RING_MUL_RZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\d':N. rmatrix_inv k s (M:N->N->A) d' j`; `d:N`; `&0`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; ABSOLUTE_VALUE_POS_LT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:N->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x:N->A) IN rvector k s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!l:N. l IN s ==> (x:N->A) l IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:N->A) IN rvector k s` THEN SIMP_TAC[IN_RVECTOR];
    ALL_TAC] THEN
  EXISTS_TAC `\i:N. if i = j then (x:N->A) else M i` THEN
  ASM_SIMP_TAC[BEAL_GAUSS_INTERPOLATE_UPDATE; BEAL_GAUSS_DET_ROW] THEN
  ASM_SMT_TAC[FIELD_UNIT; RING_MUL; RING_SUM; INTEGRAL_DOMAIN_MUL_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; ABSOLUTE_VALUE_0]);;

(* The entries of the inverse matrix are in the carrier *)
let BEAL_GAUSS_INTERPOLATE_INV = prove
 (`!(k:A ring) (s:N->bool) M i j.
        i IN s /\ j IN s ==> rmatrix_inv k s M i j IN ring_carrier k`,
  ASM_SMT_TAC[RMATRIX_INV; IN_RMATRIX]);;

(* A matrix with rows in S whose inverse has entries bounded by t / r        *)
let BEAL_GAUSS_MATRIX = prove
 (`!(k:A ring) v (s:N->bool) S r C t.
        field k /\ absolute_value k v /\ FINITE s /\
        S SUBSET rvector k s /\
        (!d. d IN s ==> &0 < r d) /\
        (!x d. x IN S /\ d IN s ==> v (x d) <= C) /\
        (!a d c. (!j. j IN s ==> a j IN ring_carrier k) /\ d IN s /\
                 c < r d * v (a d)
                 ==> ?x. x IN S /\
                         c < v (ring_sum k s (\j. ring_mul k (x j) (a j)))) /\
        &1 < t
        ==> ?M. M IN rmatrix k s s /\ (!j. j IN s ==> M j IN S) /\
                ring_unit k (ring_det k s M) /\
                !d j. d IN s /\ j IN s
                      ==> r d * v (rmatrix_inv k s M d j) <= t`,
  REPEAT GEN_TAC THEN INTRO_TAC "fld av fin sub rpos bnd dom t1" THEN
  ABBREV_TAC
   `R = {(v:A->real) (ring_det k s M) | M |
         M IN rmatrix k s s /\ (!j:N. j IN s ==> M j IN S)}` THEN
  SUBGOAL_THEN
   `!y. y IN R ==> y <= &(CARD {p:N->N | p permutes s}) * C pow (CARD s)`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[FORALL_IN_GSPEC;
      BEAL_GAUSS_INTERPOLATE_DET_LE; IN_RMATRIX];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_INTERPOLATE_SEED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `s:N->bool`) THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:N->N->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(v:A->real) (ring_det k s (M0:N->N->A)) IN R /\
    &0 < v (ring_det k s M0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "R" THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; FIELD_UNIT]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `R:real->bool` SUP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[]]; ALL_TAC] THEN
  ABBREV_TAC `sg = sup (R:real->bool)` THEN INTRO_TAC "ub least" THEN
  SUBGOAL_THEN `&0 < sg /\ &0 < t` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?y. y IN R /\ sg / t < y` MP_TAC THENL
   [REWRITE_TAC[MESON[REAL_NOT_LE]
     `(?y:real. y IN R /\ a < y) <=> ~(!y. y IN R ==> y <= a)`] THEN
    DISCH_TAC THEN
    REMOVE_THEN "least" (MP_TAC o SPEC `sg / t`) THEN
    ASM_SIMP_TAC[REAL_NOT_LE; REAL_LT_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x * (t - &1) ==> x < x * t`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "R" THEN REWRITE_TAC[EXISTS_IN_GSPEC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:N->N->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit k (ring_det k s (M:N->N->A))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_DET; ABSOLUTE_VALUE_0; REAL_LT_DIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?x:N->A. x IN S /\
             t < v (ring_sum k s
                     (\l. ring_mul k (x l) (rmatrix_inv k s (M:N->N->A) l j)))`
   (X_CHOOSE_THEN `x:N->A` STRIP_ASSUME_TAC)
  THENL
   [ASM_SIMP_TAC[BEAL_GAUSS_INTERPOLATE_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:N->A) IN rvector k s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!l:N. l IN s ==> (x:N->A) l IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:N->A) IN rvector k s` THEN SIMP_TAC[IN_RVECTOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:A->real) (ring_det k s (\i:N. if i = j then (x:N->A) else M i)) <= sg`
  MP_TAC THENL
   [USE_THEN "ub" MATCH_MP_TAC THEN EXPAND_TAC "R" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `\i:N. if i = j then (x:N->A) else M i` THEN
    ASM_SIMP_TAC[BEAL_GAUSS_INTERPOLATE_UPDATE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_GAUSS_DET_ROW; ABSOLUTE_VALUE_MUL; RING_SUM; RING_DET;
    REAL_NOT_LE] THEN
  TRANS_TAC REAL_LT_TRANS `t * (v:A->real) (ring_det k s (M:N->N->A))` THEN
  ASM_SMT_TAC[REAL_DIV_LMUL; REAL_LT_RMUL; REAL_LT_DIV]);;

(* A term of a sum of nonnegative reals *)
let BEAL_GAUSS_INTERPOLATE_SUM_MEMBER = prove
 (`!(D:T->bool) f t.
        FINITE D /\ t IN D /\ (!t. t IN D ==> &0 <= f t)
        ==> f t <= sum D f`,
  ASM_SMT_TAC[SUM_DELETE; SUM_POS_LE]);;

(* A vector is recovered from its image under an invertible matrix (by       *)
(* RMATRIX_MUL_LINV_CANCEL at the matrix whose columns are the vector; for   *)
(* BEAL_GAUSS_ORTHOGONAL_INTERPOLATE)                                        *)
let BEAL_GAUSS_INTERPOLATE_RECON = prove
 (`!(k:A ring) (D:N->bool) M c g d.
        FINITE D /\ M IN rmatrix k D D /\ ring_unit k (ring_det k D M) /\
        d IN D /\ (!t. t IN D ==> c t IN ring_carrier k) /\
        (!j. j IN D
             ==> g j = ring_sum k D (\t. ring_mul k (M j t) (c t)))
        ==> ring_sum k D (\j. ring_mul k (rmatrix_inv k D M d j) (g j)) = c d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `D:N->bool`; `D:N->bool`; `M:N->N->A`;
    `RESTRICTION D (\i:N. RESTRICTION D (\j:N. (c:N->A) i))`]
   RMATRIX_MUL_LINV_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_RMATRIX; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
                 RESTRICTION];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `d:N` o C AP_THM `d:N`) THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; RESTRICTION] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `j:N` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION]);;

let BEAL_GAUSS_ORTHOGONAL_INTERPOLATE = prove
 (`!(k:A ring) (nu:V->bool) v (u:(I)net) x w
    (Q:plane_price) L s
    (P:idx->(V->num)->A) D d b.
        beal_gauss_orthogonal k nu v u x w /\ ~trivial_limit u /\
        rh_plane_price k v Q /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        (!z. z IN tr_tensor_layout_fmt L
             ==> P z IN ring_carrier (poly_ring k nu)) /\
        FINITE D /\ (!t. t IN D ==> monomial nu t) /\
        (!z t. z IN tr_tensor_layout_fmt L /\ ~(P z t = ring_0 k)
               ==> t IN D) /\
        (?z. z IN tr_tensor_layout_fmt L /\
             ~(beal_gauss_coeff P d z = ring_0 k)) /\
        ((\i. rh_flex_price_real Q L (\z. poly_evaluate k (P z) (x i))) --->
         b) u
        ==> rh_flex_price_real Q L (beal_gauss_coeff P d) +
            beal_gauss_wt d w <=
            b + tr_tensor_flat_width s * log (&(CARD D))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "orth ntriv plane fins sne supp typP finD monD suppP ex lim" THEN
  REMOVE_THEN "ex" (X_CHOOSE_THEN `z0:idx` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BEAL_GAUSS_COEFF_APPLY]) THEN
  USE_THEN "orth" (fun th ->
    let th' = GEN_REWRITE_RULE I [beal_gauss_orthogonal] th in
    LABEL_TAC "typ" (CONJUNCT1 th') THEN
    LABEL_TAC "monlim" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th'))) THEN
    LABEL_TAC "dom" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th')))) THEN
  USE_THEN "plane" (STRIP_ASSUME_TAC o MATCH_MP RH_PLANE_PRICE_SETTING) THEN
  SUBGOAL_THEN
   `!z t. z IN tr_tensor_layout_fmt (L:(real^2)layout)
          ==> (P:idx->(V->num)->A) z t IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC
   `Cb = sum (D:(V->num)->bool) (\t. exp (beal_gauss_wt t (w:V->real))) + &1` THEN
  SUBGOAL_THEN
   `eventually
     (\i:I. !t. t IN D
                ==> (v:A->real) (beal_gauss_mon k t ((x:I->V->A) i)) <= Cb) u`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:V->num` THEN DISCH_TAC THEN
    USE_THEN "monlim" (MP_TAC o SPEC `t:V->num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[tendsto_real] THEN DISCH_THEN(MP_TAC o SPEC `&1`) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO;
      BEAL_GAUSS_INTERPOLATE_SUM_MEMBER; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PRICE_JOINT_EPS THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `eventually
     (\i:I. (!j. j IN nu ==> (x:I->V->A) i j IN ring_carrier k) /\
            (!t. t IN D ==> (v:A->real) (beal_gauss_mon k t (x i)) <= Cb) /\
            rh_flex_price_real (Q:plane_price) L
              (\z. poly_evaluate k ((P:idx->(V->num)->A) z) (x i)) <=
            b + e / &2) u`
  (LABEL_TAC "ev") THENL
   [REWRITE_TAC[EVENTUALLY_AND] THEN ASM_SMT_TAC[tendsto_real; REAL_HALF;
     EVENTUALLY_MONO];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {RESTRICTION D (\t:V->num. beal_gauss_mon k t ((x:I->V->A) i)) | i |
         (!j. j IN nu ==> x i j IN ring_carrier k) /\
         (!t. t IN D ==> (v:A->real) (beal_gauss_mon k t (x i)) <= Cb) /\
         rh_flex_price_real (Q:plane_price) L
           (\z. poly_evaluate k ((P:idx->(V->num)->A) z) (x i)) <=
         b + e / &2}` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `D:(V->num)->bool`; `S:((V->num)->A)->bool`;
    `\t:V->num. exp (beal_gauss_wt t (w:V->real))`; `Cb:real`;
    `exp (e / &2)`] BEAL_GAUSS_MATRIX) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "S" THEN
      SIMP_TAC[SUBSET; FORALL_IN_GSPEC; IN_RVECTOR;
        REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION; BEAL_GAUSS_MON];
      EXPAND_TAC "S" THEN
      SIMP_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC; RESTRICTION];
      MAP_EVERY X_GEN_TAC [`a:(V->num)->A`; `d1:V->num`; `c:real`] THEN
      STRIP_TAC THEN
      USE_THEN "dom" (MP_TAC o SPECL
       [`D:(V->num)->bool`; `a:(V->num)->A`; `d1:V->num`; `c:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "ev" MP_TAC THEN
      REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
      DISCH_THEN(MP_TAC o MATCH_MP EVENTUALLY_HAPPENS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:I` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `RESTRICTION D (\t:V->num. beal_gauss_mon k t ((x:I->V->A) i))` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "S" THEN ASM_SMT_TAC[];
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
          (REAL_ARITH `c < x ==> x = y ==> c < y`)) THEN
        AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
        SIMP_TAC[RESTRICTION]];
      MATCH_MP_TAC REAL_EXP_LT_1 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  INTRO_TAC "@M. Mmat MS Mdet Minv" THEN
  USE_THEN "MS" MP_TAC THEN EXPAND_TAC "S" THEN
  REWRITE_TAC[IN_ELIM_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `isel:(V->num)->I` (LABEL_TAC "rows")) THEN
  SUBGOAL_THEN
   `!j z. j IN D /\ z IN tr_tensor_layout_fmt (L:(real^2)layout)
          ==> poly_evaluate k ((P:idx->(V->num)->A) z) ((x:I->V->A) (isel j)) =
              ring_sum k D (\t. ring_mul k ((M:(V->num)->(V->num)->A) j t)
                                           (P z t))`
  (LABEL_TAC "expand") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[poly_evaluate] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k:A ring`; `nu:V->bool`; `(P:idx->(V->num)->A) z`;
      `D:(V->num)->bool`; `I:A->A`; `(x:I->V->A) (isel (j:V->num))`]
     BEAL_GAUSS_EXPAND) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[I_DEF; RING_HOMOMORPHISM_ID];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[I_THM; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (P:idx->(V->num)->A) z d =
            ring_sum k D
              (\j. ring_mul k (rmatrix_inv k D (M:(V->num)->(V->num)->A) d j)
                     (poly_evaluate k (P z) ((x:I->V->A) (isel j))))`
  (LABEL_TAC "recon") THENL
   [X_GEN_TAC `z1:idx` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC BEAL_GAUSS_INTERPOLATE_RECON THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "expand" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `tr_tensor_flat_width`; `v:A->real`;
    `Q:plane_price`; `D:(V->num)->bool`; `s:real^2->bool`; `L:(real^2)layout`;
    `\(j:V->num) (z:idx).
        ring_mul k (rmatrix_inv k D (M:(V->num)->(V->num)->A) d j)
          (poly_evaluate k ((P:idx->(V->num)->A) z) ((x:I->V->A) (isel j)))`;
    `SOME ((e / &2 - beal_gauss_wt d (w:V->real)) + (b + e / &2))`]
   RH_PRICE_VAL_SUM_LE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL; POLY_EVALUATE; BEAL_GAUSS_INTERPOLATE_INV];
      ALL_TAC] THEN
    X_GEN_TAC `j:V->num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `Q:plane_price`;
      `L:(real^2)layout`;
      `rmatrix_inv k D (M:(V->num)->(V->num)->A) d j`;
      `\z:idx. poly_evaluate k ((P:idx->(V->num)->A) z)
                              ((x:I->V->A) (isel (j:V->num)))`]
     RH_FLEX_PRICE_VAL_SMUL) THEN
    ASM_SIMP_TAC[POLY_EVALUATE; BEAL_GAUSS_INTERPOLATE_INV] THEN
    ASM_SMT_TAC[RH_BOT_ADD; RH_BOT_LE_ADD2; RH_LOG_BOT_EXP; RH_LOG_BOT_MONO;
      ABSOLUTE_VALUE_POS; REAL_EXP_SUB; REAL_LE_RDIV_EQ; REAL_EXP_POS_LT;
      BEAL_GAUSS_INTERPOLATE_INV; RH_BOT_LE_TRANS; RH_FLEX_PRICE_VAL_LE_REAL;
      RH_BOT_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; BEAL_GAUSS_COEFF_APPLY;
    RH_FLEX_PRICE_VAL_EQ_REAL; RH_BOT_ADD; RH_BOT_LE;
    RH_PRICE_SUM_RLOG_CARD_LEMMA]);;

type_invention_error := false;;
