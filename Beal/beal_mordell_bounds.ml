(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,k), k >= 11: the archimedean tests of   *)
(* the certificates. Here t stands for a solution of F(t) = T and p for a    *)
(* witness vector.                                                           *)
(*                                                                           *)
(* - beal_mordell_score f p = H(p)^3 + (z + |z|) F(p)^2, with z the          *)
(*   discriminant: homogeneous of degree six in p; it equals                 *)
(*   G(p)^2 + |z| F(p)^2 (BEAL_MORDELL_SCORE_EQ).                            *)
(* - beal_mordell_far f t p: h(p,t)^2 < -z det(p,t)^2 (possible only for     *)
(*   z < 0: p makes an angle of more than 45 degrees with t in the Hessian   *)
(*   metric).                                                                *)
(* - BEAL_MORDELL_SCORE_BOUND: (|z| det(p,t)^2)^3 <= score(p) score(t).      *)
(* - BEAL_MORDELL_RADIAL: a witness p whose score is small against a lower   *)
(*   bound M for |det(p,t)| improves a lower bound for H(t).                 *)
(* - BEAL_MORDELL_ANGULAR: a witness with small F(p) forces                  *)
(*   beal_mordell_far f t p when L < H(t) <= U; BEAL_MORDELL_FAR_NEG and     *)
(*   BEAL_MORDELL_FAR_TRIPLE refute that (for z >= 0 at once, for z < 0 with *)
(*   three spread witnesses).                                                *)
(*                                                                           *)
(* Main results: BEAL_MORDELL_SCORE_EQ, _SCORE_NONNEG, _SCORE_BOUND,         *)
(* _RADIAL, _ANGULAR_LOWER, _ANGULAR, _FAR_NEG, _FAR_PAIR, _FAR_TRIPLE.      *)
(*                                                                           *)
(* Lemmas (statements about integer variables only; the main results apply   *)
(* them at the values of the covariants, with the identities                 *)
(* BEAL_MORDELL_DOT_SQ, _BRACKET, _SYZYGY, _POLAR of                         *)
(* Beal/beal_mordell_cubic.ml as hypotheses):                                *)
(*   BEAL_MORDELL_BOUNDS_CUBE_MONO      x <= y ==> x^3 <= y^3                *)
(*   BEAL_MORDELL_BOUNDS_DET_BOUND      &M <= |x| ==> (&M)^2 <= x^2          *)
(*   BEAL_MORDELL_BOUNDS_SCORE_LEMMA    the content of _SCORE_BOUND          *)
(*   BEAL_MORDELL_BOUNDS_ANGULAR_LEMMA  the content of _ANGULAR_LOWER        *)
(*   BEAL_MORDELL_BOUNDS_BAND_LEMMA     the content of _ANGULAR              *)
(*   BEAL_MORDELL_BOUNDS_PAIR_LEMMA     the content of _FAR_PAIR             *)
(*   BEAL_MORDELL_BOUNDS_TRIPLE_LEMMA   the content of _FAR_TRIPLE           *)
(*                                                                           *)
(* Statements: M is a natural number, cast by & into the integers and        *)
(* compared with the integer abs(beal_mordell_det p t). Proofs: a case split *)
(* on the sign of z, squares and products of inequalities; the product facts *)
(* are proved one by one (INT_LE_LMUL, INT_LE_MUL2, INT_POW_LE2, ...) and    *)
(* the linear step is INT_ARITH on the monomials; cubes are compared by      *)
(* BEAL_MORDELL_BOUNDS_CUBE_MONO (INT_POW_LE2_ODD). In                       *)
(* BEAL_MORDELL_SCORE_BOUND the two scores are rewritten by the syzygy       *)
(* directly, not through BEAL_MORDELL_SCORE_EQ.                              *)
(* BEAL_MORDELL_BOUNDS_TRIPLE_LEMMA ends with INT_MUL_POS_LT (a product with *)
(* a non-negative factor is positive only if the other factor is).           *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_cubic.ml (BEAL_MORDELL_DOT_SQ, _POLAR, _BRACKET, *)
(* _SYZYGY are the identities the proofs use).                               *)
(* Priority: num; integers annotated.                                        *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;

prioritize_real();;
prioritize_num();;

let beal_mordell_score = new_definition
 `beal_mordell_score (f:int#int#int#int#int) (p:int#int) =
        beal_mordell_hval f p pow 3 +
        (beal_mordell_disc f + abs(beal_mordell_disc f)) *
        beal_mordell_fval f p pow 2`;;

let beal_mordell_far = new_definition
 `beal_mordell_far (f:int#int#int#int#int) (t:int#int) (p:int#int) <=>
        beal_mordell_hdot f p t pow 2 <
        --(beal_mordell_disc f) * beal_mordell_det p t pow 2`;;

let BEAL_MORDELL_SCORE_EQ = prove
 (`!f p. beal_mordell_valid f
         ==> beal_mordell_score f p =
             beal_mordell_gval f p pow 2 +
             abs(beal_mordell_disc f) * beal_mordell_fval f p pow 2`,
  ASM_SMT_TAC[BEAL_MORDELL_SYZYGY; beal_mordell_score]);;

let BEAL_MORDELL_SCORE_NONNEG = prove
 (`!f p. beal_mordell_valid f ==> &0 <= beal_mordell_score f p`,
  ASM_SMT_TAC[BEAL_MORDELL_SCORE_EQ; INT_LE_POW_2; INT_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Two monotonicity facts: of cubes, and of squares against a natural bound  *)
(* (used for the determinant).                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_BOUNDS_CUBE_MONO = prove
 (`!x y:int. x <= y ==> x pow 3 <= y pow 3`,
  ASM_SMT_TAC[INT_POW_LE2_ODD]);;

let BEAL_MORDELL_BOUNDS_DET_BOUND = prove
 (`!(M:num) (x:int). &M <= abs x ==> &M pow 2 <= x pow 2`,
  ASM_SMT_TAC[INT_POW2_ABS; INT_POW_LE2]);;

(* ------------------------------------------------------------------------- *)
(* The content of BEAL_MORDELL_SCORE_BOUND: z the discriminant,              *)
(* d = det(p,t), h = h(p,t), hp, ht, fp, ft, gp, gt the values of H, F, G    *)
(* at p and t. For z <= 0 the scores are hp^3 and ht^3 and                   *)
(* -z d^2 <= hp ht because h^2 >= 0. For z >= 0, with w = z d^2 and          *)
(* u = 3 hp ht + 4 w = 3 h^2 + w >= w >= 0:                                  *)
(* w^3 <= w u^2 = z (ft gp - fp gt)^2                                        *)
(*      = (gp^2 + z fp^2) (gt^2 + z ft^2) - (gp gt + z fp ft)^2.             *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_BOUNDS_SCORE_LEMMA = prove
 (`!z d h hp ht fp ft gp gt:int.
        h pow 2 = hp * ht + z * d pow 2 /\
        ft * gp - fp * gt = d * (&3 * hp * ht + &4 * z * d pow 2) /\
        gp pow 2 = hp pow 3 + z * fp pow 2 /\
        gt pow 2 = ht pow 3 + z * ft pow 2
        ==> (abs z * d pow 2) pow 3
            <= (hp pow 3 + (z + abs z) * fp pow 2) *
               (ht pow 3 + (z + abs z) * ft pow 2)`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(SPECL [`z:int`; `&0:int`] INT_LE_TOTAL) THENL
   [SUBGOAL_THEN `abs(z:int) = --z` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[INT_ADD_RINV; INT_MUL_LZERO; INT_ADD_RID; INT_POW_MUL;
      BEAL_MORDELL_BOUNDS_CUBE_MONO; INT_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(z:int) = z` SUBST1_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(hp pow 3 + (z + z) * fp pow 2) * (ht pow 3 + (z + z) * ft pow 2) =
    ((gp:int) pow 2 + z * fp pow 2) * (gt pow 2 + z * ft pow 2)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `((z:int) * d pow 2) * (z * d pow 2) pow 2 <=
    (z * d pow 2) * (&3 * hp * ht + &4 * z * d pow 2) pow 2`
  MP_TAC THENL
   [ASM_SMT_TAC[INT_LE_LMUL; INT_POW_LE2; INT_LE_POW_2; INT_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((z:int) * d pow 2) * (&3 * hp * ht + &4 * z * d pow 2) pow 2 =
    z * (ft * gp - fp * gt) pow 2`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `(gp:int) * gt + z * fp * ft` INT_LE_POW_2) THEN
  INT_ARITH_TAC);;

let BEAL_MORDELL_SCORE_BOUND = prove
 (`!f p t.
        beal_mordell_valid f
        ==> (abs(beal_mordell_disc f) * beal_mordell_det p t pow 2) pow 3
            <= beal_mordell_score f p * beal_mordell_score f t`,
  ASM_SMT_TAC[beal_mordell_score; BEAL_MORDELL_BOUNDS_SCORE_LEMMA;
    BEAL_MORDELL_DOT_SQ; BEAL_MORDELL_BRACKET; BEAL_MORDELL_SYZYGY]);;

let BEAL_MORDELL_RADIAL = prove
 (`!f p t (L:int) (M:num).
        beal_mordell_valid f /\
        &M <= abs(beal_mordell_det p t) /\
        beal_mordell_score f p *
        (L pow 3 +
         (beal_mordell_disc f + abs(beal_mordell_disc f)) *
         beal_mordell_fval f t pow 2)
        < (abs(beal_mordell_disc f) * &M pow 2) pow 3
        ==> L < beal_mordell_hval f t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(abs(beal_mordell_disc f) * &M pow 2) pow 3 <=
    (abs(beal_mordell_disc f) * beal_mordell_det p t pow 2) pow 3`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_MORDELL_BOUNDS_CUBE_MONO; INT_LE_LMUL;
     BEAL_MORDELL_BOUNDS_DET_BOUND];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`p:int#int`; `t:int#int`] o
    MATCH_MP BEAL_MORDELL_SCORE_BOUND) THEN
  SUBGOAL_THEN
   `beal_mordell_score f p * beal_mordell_score f t <=
    beal_mordell_score f p *
    (L pow 3 +
     (beal_mordell_disc f + abs(beal_mordell_disc f)) *
     beal_mordell_fval f t pow 2)`
  MP_TAC THENL
   [ASM_SMT_TAC[INT_LE_LMUL; BEAL_MORDELL_SCORE_NONNEG; beal_mordell_score;
     INT_LE_RADD; BEAL_MORDELL_BOUNDS_CUBE_MONO];
    ALL_TAC] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The content of BEAL_MORDELL_ANGULAR_LOWER (same letters; m stands for     *)
(* &M). Not far means h^2 + z d^2 >= 0, so with                              *)
(* u = 3 hp ht + 4 z d^2 = 3 h^2 + z d^2:                                    *)
(* u^2 - (hp ht)^2 = 8 h^2 (h^2 + z d^2) >= 0, hence                         *)
(* m^2 (hp ht)^2 <= d^2 u^2 = (ft gp - fp gt)^2                              *)
(*               <= 2 (ft^2 gp^2 + fp^2 gt^2), and z <= |z|.                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_BOUNDS_ANGULAR_LEMMA = prove
 (`!z d h hp ht fp ft gp gt m:int.
        h pow 2 = hp * ht + z * d pow 2 /\
        ft * gp - fp * gt = d * (&3 * hp * ht + &4 * z * d pow 2) /\
        gp pow 2 = hp pow 3 + z * fp pow 2 /\
        gt pow 2 = ht pow 3 + z * ft pow 2 /\
        ~(h pow 2 < --z * d pow 2) /\
        m pow 2 <= d pow 2
        ==> m pow 2 * (hp * ht) pow 2
            <= &2 * (ht pow 3 * fp pow 2 +
                     ft pow 2 * (hp pow 3 + (z + abs z) * fp pow 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_NOT_LT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((hp:int) * ht) pow 2 <= (&3 * hp * ht + &4 * z * d pow 2) pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(hp:int) * ht = h pow 2 - z * d pow 2` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`(h:int) pow 2`; `--z * (d:int) pow 2`; `(h:int) pow 2`]
      INT_LE_LMUL) THEN
    ASM_REWRITE_TAC[INT_LE_POW_2] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:int) pow 2 * (hp * ht) pow 2 <=
    d pow 2 * (&3 * hp * ht + &4 * z * d pow 2) pow 2`
  MP_TAC THENL
   [MATCH_MP_TAC INT_LE_MUL2 THEN ASM_REWRITE_TAC[INT_LE_POW_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_POW_MUL] THEN
  SUBGOAL_THEN
   `((ft:int) * gp - fp * gt) pow 2 <=
    &2 * (ft pow 2 * gp pow 2 + fp pow 2 * gt pow 2)`
  MP_TAC THENL
   [MP_TAC(SPEC `(ft:int) * gp + fp * gt` INT_LE_POW_2) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`z:int`; `abs(z:int)`; `((fp:int) * ft) pow 2`]
    INT_LE_RMUL) THEN
  REWRITE_TAC[INT_ABS_LE; INT_LE_POW_2] THEN INT_ARITH_TAC);;

let BEAL_MORDELL_ANGULAR_LOWER = prove
 (`!f p t (M:num).
        beal_mordell_valid f /\
        ~beal_mordell_far f t p /\
        &M <= abs(beal_mordell_det p t)
        ==> &M pow 2 * (beal_mordell_hval f p * beal_mordell_hval f t) pow 2
            <= &2 * (beal_mordell_hval f t pow 3 *
                     beal_mordell_fval f p pow 2 +
                     beal_mordell_fval f t pow 2 * beal_mordell_score f p)`,
  ASM_SMT_TAC[beal_mordell_far; beal_mordell_score;
    BEAL_MORDELL_BOUNDS_ANGULAR_LEMMA; BEAL_MORDELL_DOT_SQ;
    BEAL_MORDELL_BRACKET; BEAL_MORDELL_SYZYGY;
    BEAL_MORDELL_BOUNDS_DET_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* The content of BEAL_MORDELL_ANGULAR (sp stands for the score of p, m for  *)
(* &M): the lower bound of BEAL_MORDELL_ANGULAR_LOWER and the hypothesis of  *)
(* BEAL_MORDELL_ANGULAR contradict each other when 0 <= L < ht <= U.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_BOUNDS_BAND_LEMMA = prove
 (`!hp ht fp ft sp L U m:int.
        &0 <= L /\ L < ht /\ ht <= U /\ &0 <= sp /\
        m pow 2 * (hp * ht) pow 2
        <= &2 * (ht pow 3 * fp pow 2 + ft pow 2 * sp)
        ==> ~(&2 * (L pow 2 * U * fp pow 2 + ft pow 2 * sp)
              < (m * L * hp) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (ht:int) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_POW_LT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ht:int) pow 2 * (&2 * (L pow 2 * U * fp pow 2 + ft pow 2 * sp)) <
    ht pow 2 * (m * L * hp) pow 2`
  MP_TAC THENL
   [MATCH_MP_TAC INT_LT_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L:int) pow 2 * (m pow 2 * (hp * ht) pow 2) <=
    L pow 2 * (&2 * (ht pow 3 * fp pow 2 + ft pow 2 * sp))`
  MP_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((ht:int) * L * fp) pow 2 * ht <= (ht * L * fp) pow 2 * U`
  MP_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(L:int) pow 2 * (ft pow 2 * sp) <= ht pow 2 * (ft pow 2 * sp)`
  MP_TAC THENL
   [ASM_SMT_TAC[INT_LE_RMUL; INT_POW_LE2; INT_LE_MUL;
     INT_LE_POW_2];
    ALL_TAC] THEN
  INT_ARITH_TAC);;

let BEAL_MORDELL_ANGULAR = prove
 (`!f p t (L:int) (U:int) (M:num).
        beal_mordell_valid f /\
        &0 <= L /\ L < beal_mordell_hval f t /\
        beal_mordell_hval f t <= U /\
        &M <= abs(beal_mordell_det p t) /\
        &2 * (L pow 2 * U * beal_mordell_fval f p pow 2 +
              beal_mordell_fval f t pow 2 * beal_mordell_score f p)
        < (&M * L * beal_mordell_hval f p) pow 2
        ==> beal_mordell_far f t p`,
  ASM_SMT_TAC[BEAL_MORDELL_BOUNDS_BAND_LEMMA; BEAL_MORDELL_SCORE_NONNEG;
    BEAL_MORDELL_ANGULAR_LOWER]);;

let BEAL_MORDELL_FAR_NEG = prove
 (`!f t p. beal_mordell_far f t p ==> beal_mordell_disc f < &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_mordell_far] THEN
  ASM_SMT_TAC[INT_LE_MUL; INT_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The content of BEAL_MORDELL_FAR_PAIR: x = h(p,t), y = h(q,t),             *)
(* dp = det(p,t), dq = det(q,t). The product of the two hypotheses gives     *)
(* (x y)^2 < (z dp dq)^2, and (x y - z dp dq)^2 >= 0.                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_BOUNDS_PAIR_LEMMA = prove
 (`!z x y dp dq:int.
        x pow 2 < --z * dp pow 2 /\ y pow 2 < --z * dq pow 2
        ==> &0 < (x * y - z * dp * dq) * (--z * dp * dq)`,
  ASM_SMT_TAC[INT_LT_MUL2; INT_LE_POW_2]);;

let BEAL_MORDELL_FAR_PAIR = prove
 (`!f t p q.
        beal_mordell_far f t p /\ beal_mordell_far f t q
        ==> &0 < (beal_mordell_hval f t * beal_mordell_hdot f p q) *
                 (--(beal_mordell_disc f) *
                  beal_mordell_det p t * beal_mordell_det q t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_mordell_far; BEAL_MORDELL_POLAR] THEN
  MATCH_ACCEPT_TAC BEAL_MORDELL_BOUNDS_PAIR_LEMMA);;

(* ------------------------------------------------------------------------- *)
(* The content of BEAL_MORDELL_FAR_TRIPLE: x = h(p,q), y = h(q,r),           *)
(* w = h(r,p). The product of the three positive numbers is                  *)
(* (x y w) (ht (-z))^3 (dp dq dr)^2 with a non-negative second factor.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_BOUNDS_TRIPLE_LEMMA = prove
 (`!z ht x y w dp dq dr:int.
        z < &0 /\ &0 <= ht /\
        &0 < (ht * x) * (--z * dp * dq) /\
        &0 < (ht * y) * (--z * dq * dr) /\
        &0 < (ht * w) * (--z * dr * dp)
        ==> &0 < x * y * w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < ((ht * x) * (--z * dp * dq)) *
         ((ht * y) * (--z * dq * dr)) *
         ((ht * w) * (--z * dr * dp):int)`
  MP_TAC THENL
   [ASM_SMT_TAC[INT_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((ht * x) * (--z * dp * dq)) *
    ((ht * y) * (--z * dq * dr)) *
    ((ht * w) * (--z * dr * dp):int) =
    (x * y * w) * ((ht * --z) pow 3 * (dp * dq * dr) pow 2)`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[INT_LE_MUL; INT_LE_POW_2; INT_POW_LE; INT_MUL_POS_LT]);;

let BEAL_MORDELL_FAR_TRIPLE = prove
 (`!f t p q r.
        beal_mordell_far f t p /\ beal_mordell_far f t q /\
        beal_mordell_far f t r /\ &0 <= beal_mordell_hval f t
        ==> &0 < beal_mordell_hdot f p q * beal_mordell_hdot f q r *
                 beal_mordell_hdot f r p`,
  ASM_SMT_TAC[BEAL_MORDELL_BOUNDS_TRIPLE_LEMMA; BEAL_MORDELL_FAR_PAIR;
    BEAL_MORDELL_FAR_NEG]);;
