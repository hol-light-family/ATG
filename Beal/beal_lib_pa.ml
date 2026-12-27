(* ========================================================================= *)
(* Library file of the measurement calculus: the coefficient matrix of a     *)
(* polynomial substitution on two lists of monomials (beal_pa_sub_mat), the  *)
(* closure condition under which such matrices compose and act on columns of *)
(* monomial values (beal_pa_closed_on), and the linear and affine            *)
(* substitutions (beal_pa_affine).                                           *)
(*                                                                           *)
(*   tr_poly_action_eval_vec r x m       the value of the monomial m at x    *)
(*                                    (Tensor/tr_shared_poly_action_defs.ml) *)
(*   beal_pa_sub_mat k s rs cs out inp f the coefficient matrix of the       *)
(*                                       substitution f on the lists out,    *)
(*                                       inp of monomials                    *)
(*   beal_pa_affine k s M b              the affine substitution with matrix *)
(*                                       M and translation b                 *)
(*   beal_pa_closed_on k s rs cs out inp f   the closure condition           *)
(*                                                                           *)
(* Encoding (that of Tensor/tr_shared_mv_polynomial_coefficient.ml and       *)
(* Tensor/tr_shared_poly_action_defs.ml).                                    *)
(* - Polynomials are those of Library/ringtheory.ml: p:(W->num)->A in        *)
(*   ring_carrier (poly_ring k s), s:W->bool the set of variables (that it   *)
(*   is finite is the hypothesis FINITE s); a multi-index is a monomial      *)
(*   m:W->num with monomial s m; the coefficient of p at m is p m; the       *)
(*   variable i is poly_var k i, the constant a is poly_const k a, the       *)
(*   monomial m with coefficient a is tr_mv_polynomial_monomial k m a, the   *)
(*   image of p under a homomorphism phi of the coefficients is phi o p, the *)
(*   value of p at x is poly_evaluate k p x, and the substitution of g in p  *)
(*   is poly_extend (k,poly_ring k s') (poly_const k) g p, as in the files   *)
(*   of Tensor/.                                                             *)
(* - The value of a monomial m at x is tr_poly_action_eval_vec r x m, a      *)
(*   product in the ring r; with r = poly_ring k s it is the value of m at a *)
(*   family of polynomials.                                                  *)
(* - A substitution is f:V->(W->num)->A with f v a polynomial for v in the   *)
(*   set t:V->bool of the variables that the output monomials use            *)
(*   (hypotheses monomial t (out i), i IN rs).                               *)
(* - The two lists of monomials are indexed by sets rs:K->bool, cs:L->bool   *)
(*   of any types, with the index maps out, inp; the matrix is that of       *)
(*   Library/rmatrix.ml (extensional outside rs, cs), the product of         *)
(*   matrices is rmatrix_mul, the product of a matrix and a column is        *)
(*   rmatrix_apply, the image of a matrix under a map of its entries is      *)
(*   rmatrix_map, the unit matrix is rmatrix_1.                              *)
(* - Rings are commutative rings k:A ring.                                   *)
(* - BEAL_PA_DEGREE_EQ_OF_MEM_SUPPORT_MONO_EVAL_AFFINE is stated for the     *)
(*   translation 0: the monomials of the value of m at                       *)
(*   beal_pa_affine k s M (\i. ring_0 k) have the degree of m.               *)
(* - BEAL_PA_MAP_AFFINE is stated for the image rmatrix_map phi t s M of the *)
(*   matrix (the form in which Beal/beal_degree_action.ml applies it).       *)
(* Lemmas: BEAL_PA_SUB_MAT, BEAL_PA_AFFINE, BEAL_PA_MONO_EVAL (typing),      *)
(* BEAL_PA_MONO_EVAL_CONGR, BEAL_PA_SUB_MAT_CONGR (congruence: needed        *)
(* because BEAL_PA_AFFINE_ONE and the other equations between substitutions  *)
(* hold at the variables in s or t only), BEAL_PA_MONO_EVAL_HOM (the image   *)
(* of a monomial value under a ring homomorphism), BEAL_PA_MONO_EVAL_VAR     *)
(* (the value of a monomial at the variables), BEAL_PA_SUM_CLOSED (a sum     *)
(* over an injective list that covers a support), BEAL_PA_AFFINE_ALT,        *)
(* BEAL_PA_AFFINE_HOM (the image of an affine form under a ring              *)
(* homomorphism), BEAL_PA_CONST_SUM, BEAL_PA_AFFINE_DIAGONAL_APPLY,          *)
(* BEAL_PA_HOMOG_MUL, _HOMOG_POW, _HOMOG_PRODUCT, _HOMOG_AFFINE (products of *)
(* homogeneous polynomials: the route to the degree statement).              *)
(* Inputs: Tensor/tr_shared_poly_action_defs.ml,                             *)
(* Tensor/tr_shared_mv_polynomial_coefficient.ml, Library/rmatrix.ml, all    *)
(* through Beal/beal_prelude.ml.                                             *)
(* The proofs use POLY_EXTEND_... and POLY_EVALUATE_... of                   *)
(* Library/ringtheory.ml.                                                    *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The coefficient matrix of a substitution on two lists of monomials *)
let beal_pa_sub_mat = new_definition
 `beal_pa_sub_mat (k:A ring) (s:W->bool) (rs:K->bool) (cs:L->bool)
                  (out:K->V->num) (inp:L->W->num) (f:V->(W->num)->A) =
    RESTRICTION rs (\i. RESTRICTION cs (\j.
       tr_poly_action_eval_vec (poly_ring k s) f (out i) (inp j)))`;;

(* The affine substitution with matrix M and translation b *)
let beal_pa_affine = new_definition
 `beal_pa_affine (k:A ring) (s:W->bool) (M:V->W->A) (b:V->A) =
    \i. poly_add k
          (ring_sum (poly_ring k s) s
             (\j. poly_mul k (poly_const k (M i j)) (poly_var k j)))
          (poly_const k (b i))`;;

let beal_pa_closed_on = new_definition
 `beal_pa_closed_on (k:A ring) (s:W->bool) (rs:K->bool) (cs:L->bool)
                    (out:K->V->num) (inp:L->W->num) (f:V->(W->num)->A) <=>
    !i m. i IN rs /\
          ~(tr_poly_action_eval_vec (poly_ring k s) f (out i) m = ring_0 k)
          ==> ?j. j IN cs /\ m = inp j`;;

(* ------------------------------------------------------------------------- *)
(* Monomial values and substitution matrices.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_PA_MONO_EVAL_PROD = prove
 (`!(r:A ring) (s:V->bool) x m.
        FINITE s /\ monomial s m /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> tr_poly_action_eval_vec r x m =
            ring_product r s (\i. ring_pow r (x i) (m i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_poly_action_eval_vec] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_SUPERSET THEN
  RULE_ASSUM_TAC(REWRITE_RULE[monomial]) THEN ASM_SIMP_TAC[monomial_vars;
    IN_ELIM_THM; ring_pow]);;

(* Typing of beal_pa_sub_mat: the entries are coefficients of polynomials *)
let BEAL_PA_SUB_MAT = prove
 (`!(k:A ring) (s:W->bool) (rs:K->bool) (cs:L->bool)
    (out:K->V->num) (inp:L->W->num) (f:V->(W->num)->A).
        beal_pa_sub_mat k s rs cs out inp f IN rmatrix k rs cs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pa_sub_mat; RMATRIX_RESTRICTION] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (s:W->bool)`;
                 `monomial_vars ((out:K->V->num) i)`;
                 `\v. ring_pow (poly_ring (k:A ring) (s:W->bool))
                         ((f:V->(W->num)->A) v) ((out:K->V->num) i v)`]
        RING_PRODUCT) THEN
  ASM_SIMP_TAC[tr_poly_action_eval_vec; RING_CARRIER_POLY_RING; IN_ELIM_THM]);;

let BEAL_PA_SUB_MAT_APPLY = prove
 (`!(k:A ring) (s:W->bool) (rs:K->bool) (cs:L->bool)
    (out:K->V->num) (inp:L->W->num) (f:V->(W->num)->A) i j.
        i IN rs /\ j IN cs
        ==> beal_pa_sub_mat k s rs cs out inp f i j =
            tr_poly_action_eval_vec (poly_ring k s) f (out i) (inp j)`,
  SIMP_TAC[beal_pa_sub_mat; RESTRICTION]);;

(* Congruence: a monomial value depends on the values at the variables of    *)
(* the monomial only, and a substitution matrix on the polynomials f v for v *)
(* in the set t of the variables of the output monomials only                *)
let BEAL_PA_MONO_EVAL_CONGR = prove
 (`!(r:A ring) (x:V->A) y m.
        (!i. i IN monomial_vars m ==> x i = y i)
        ==> tr_poly_action_eval_vec r x m = tr_poly_action_eval_vec r y m`,
  ASM_SMT_TAC[tr_poly_action_eval_vec; RING_PRODUCT_EQ]);;

let BEAL_PA_SUB_MAT_CONGR = prove
 (`!(k:A ring) (s:W->bool) (t:V->bool) (rs:K->bool) (cs:L->bool)
    (out:K->V->num) (inp:L->W->num) (f:V->(W->num)->A) g.
        (!i. i IN rs ==> monomial t (out i)) /\
        (!v. v IN t ==> f v = g v)
        ==> beal_pa_sub_mat k s rs cs out inp f =
            beal_pa_sub_mat k s rs cs out inp g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pa_sub_mat; RMATRIX_RESTRICTION_EQ] THEN
  ASM_SMT_TAC[BEAL_PA_MONO_EVAL_CONGR; monomial]);;

let BEAL_PA_MONO_EVAL = prove
 (`!(r:A ring) (x:V->A) m. tr_poly_action_eval_vec r x m IN ring_carrier r`,
  REWRITE_TAC[tr_poly_action_eval_vec; RING_PRODUCT]);;

let BEAL_PA_MONO_EVAL_HOM = prove
 (`!(r:A ring) (r':B ring) h (t:V->bool) x m.
        ring_homomorphism (r,r') h /\ monomial t m /\
        (!i. i IN t ==> x i IN ring_carrier r)
        ==> h (tr_poly_action_eval_vec r x m) =
            tr_poly_action_eval_vec r' (\i. h (x i)) m`,
  ASM_SMT_TAC[monomial; tr_poly_action_eval_vec;
    RING_HOMOMORPHISM_PRODUCT_POW]);;

let BEAL_PA_MONO_EVAL_VAR = prove
 (`!(k:A ring) (s:W->bool) m.
        monomial s m
        ==> tr_poly_action_eval_vec (poly_ring k s) (poly_var k) m =
            tr_mv_polynomial_monomial k m (ring_1 k)`,
  REWRITE_TAC[monomial] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_poly_action_eval_vec; tr_mv_polynomial_monomial;
    POLY_RING_PRODUCT_VAR_POW; monomial_vars; IN_ELIM_THM;
    MESON[] `(if ~(m = 0) then m else 0) = m`; ETA_AX]);;

let BEAL_PA_MAP_SUB_MAT = prove
 (`!(k:A ring) (k':B ring) phi (s:W->bool) (t:V->bool) (rs:K->bool)
    (cs:L->bool) (out:K->V->num) (inp:L->W->num) (f:V->(W->num)->A).
        ring_homomorphism (k,k') phi /\
        (!i. i IN rs ==> monomial t (out i)) /\
        (!v. v IN t ==> f v IN ring_carrier (poly_ring k s))
        ==> rmatrix_map phi rs cs (beal_pa_sub_mat k s rs cs out inp f) =
            beal_pa_sub_mat k' s rs cs out inp (\v. phi o f v)`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `k':B ring`; `ph:A->B`] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rmatrix_map; beal_pa_sub_mat; RMATRIX_RESTRICTION_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (s:W->bool)`; `poly_ring (k':B ring) (s:W->bool)`;
    `\p:(W->num)->A. (ph:A->B) o p`; `t:V->bool`;
    `f:V->(W->num)->A`; `(out:K->V->num) i`] BEAL_PA_MONO_EVAL_HOM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[o_THM]);;

let BEAL_PA_SUB_MAT_X = prove
 (`!(k:A ring) (s:W->bool) (cs:L->bool) (inp:L->W->num).
        (!j. j IN cs ==> monomial s (inp j)) /\
        (!j j'. j IN cs /\ j' IN cs /\ inp j = inp j' ==> j = j')
        ==> beal_pa_sub_mat k s cs cs inp inp (poly_var k) = rmatrix_1 k cs`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rmatrix_1; beal_pa_sub_mat; RMATRIX_RESTRICTION_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PA_MONO_EVAL_VAR; tr_mv_polynomial_monomial] THEN
  ASM_SMT_TAC[]);;

let BEAL_PA_SUM_CLOSED = prove
 (`!(k:A ring) (cs:L->bool) (inp:L->W->num) (p:(W->num)->A) e.
        (!j j'. j IN cs /\ j' IN cs /\ inp j = inp j' ==> j = j') /\
        (!m. ~(p m = ring_0 k) ==> ?j. j IN cs /\ m = inp j) /\
        (!m. e m IN ring_carrier k)
        ==> ring_sum k cs (\j. ring_mul k (p (inp j)) (e (inp j))) =
            ring_sum k {m | ~(p m = ring_0 k)} (\m. ring_mul k (p m) (e m))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (IMAGE (inp:L->W->num) cs)
             (\m. ring_mul k (p m) (e m))` THEN
  ASM_SMT_TAC[RING_SUM_IMAGE; o_DEF; RING_SUM_SUPERSET; IN_IMAGE;
    RING_MUL_LZERO]);;

let BEAL_PA_SUB_MAT_MUL_OF_CLOSED = prove
 (`!(k:A ring) (s:W->bool) (s':U->bool) (t:V->bool) (rs:K->bool)
    (cs:L->bool) (ds:M->bool) (out:K->V->num) (inp:L->W->num)
    (inp':M->U->num) (f:V->(W->num)->A) (g:W->(U->num)->A).
        FINITE cs /\
        (!i. i IN rs ==> monomial t (out i)) /\
        (!j. j IN cs ==> monomial s (inp j)) /\
        (!v. v IN t ==> f v IN ring_carrier (poly_ring k s)) /\
        (!w. w IN s ==> g w IN ring_carrier (poly_ring k s')) /\
        (!j j'. j IN cs /\ j' IN cs /\ inp j = inp j' ==> j = j') /\
        beal_pa_closed_on k s rs cs out inp f
        ==> rmatrix_mul k rs cs ds (beal_pa_sub_mat k s rs cs out inp f)
                                   (beal_pa_sub_mat k s' cs ds inp inp' g) =
            beal_pa_sub_mat k s' rs ds out inp'
              (\v. poly_extend (k,poly_ring k s') (poly_const k) g (f v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rmatrix_mul] THEN
  GEN_REWRITE_TAC RAND_CONV [beal_pa_sub_mat] THEN
  REWRITE_TAC[RMATRIX_RESTRICTION_EQ] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `l:M`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `P = tr_poly_action_eval_vec (poly_ring (k:A ring) (s:W->bool))
          (f:V->(W->num)->A) ((out:K->V->num) i)` THEN
  SUBGOAL_THEN `(P:(W->num)->A) IN ring_carrier (poly_ring k s)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[BEAL_PA_MONO_EVAL]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (cs:L->bool)
      (\j. ring_mul k ((P:(W->num)->A) ((inp:L->W->num) j))
             ((\m. tr_poly_action_eval_vec (poly_ring k (s':U->bool))
                     (g:W->(U->num)->A) m ((inp':M->U->num) l)) (inp j)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; BEAL_PA_SUB_MAT_APPLY];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PA_SUM_CLOSED o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[beal_pa_closed_on]) THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; BEAL_PA_MONO_EVAL]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (s:W->bool)`; `poly_ring (k:A ring) (s':U->bool)`;
    `poly_extend (k:A ring,poly_ring k (s':U->bool)) (poly_const k)
                 (g:W->(U->num)->A)`;
    `t:V->bool`; `f:V->(W->num)->A`; `(out:K->V->num) i`]
   BEAL_PA_MONO_EVAL_HOM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[poly_extend; GSYM tr_poly_action_eval_vec] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_SUM o rator o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIALS_FINITE; RING_MUL; BEAL_PA_MONO_EVAL; POLY_CONST;
     POLY_MONOMIAL_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `m:W->num` THEN DISCH_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_SMT_TAC[POLY_MUL_CONST; POLY_MONOMIAL_IN_CARRIER; BEAL_PA_MONO_EVAL;
    IN_POLY_RING_CARRIER]);;

let BEAL_PA_SUB_MAT_MUL_VEC_MONO_EVAL = prove
 (`!(k:A ring) (s:W->bool) (t:V->bool) (rs:K->bool) (cs:L->bool)
    (out:K->V->num) (inp:L->W->num) (f:V->(W->num)->A) x.
        FINITE cs /\
        (!i. i IN rs ==> monomial t (out i)) /\
        (!j. j IN cs ==> monomial s (inp j)) /\
        (!v. v IN t ==> f v IN ring_carrier (poly_ring k s)) /\
        (!j j'. j IN cs /\ j' IN cs /\ inp j = inp j' ==> j = j') /\
        beal_pa_closed_on k s rs cs out inp f /\
        (!w. w IN s ==> x w IN ring_carrier k)
        ==> rmatrix_apply k rs cs (beal_pa_sub_mat k s rs cs out inp f)
              (\j. tr_poly_action_eval_vec k x (inp j)) =
            RESTRICTION rs
              (\i. tr_poly_action_eval_vec k
                     (\v. poly_evaluate k (f v) x) (out i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rmatrix_apply; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  ABBREV_TAC
   `P = tr_poly_action_eval_vec (poly_ring (k:A ring) (s:W->bool))
          (f:V->(W->num)->A) ((out:K->V->num) i)` THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (cs:L->bool)
      (\j. ring_mul k ((P:(W->num)->A) ((inp:L->W->num) j))
             (tr_poly_action_eval_vec k (x:W->A) (inp j)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; BEAL_PA_SUB_MAT_APPLY];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PA_SUM_CLOSED o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PA_MONO_EVAL; beal_pa_closed_on];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (s:W->bool)`; `k:A ring`;
    `\p:(W->num)->A. poly_evaluate k p (x:W->A)`;
    `t:V->bool`; `f:V->(W->num)->A`; `(out:K->V->num) i`]
   BEAL_PA_MONO_EVAL_HOM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVALUATE; SUBSET; FORALL_IN_IMAGE];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[poly_evaluate; poly_extend; I_THM; tr_poly_action_eval_vec]);;

(* ------------------------------------------------------------------------- *)
(* Affine substitutions.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PA_AFFINE_ALT = prove
 (`!(k:A ring) (s:W->bool) (M:V->W->A) b i.
        beal_pa_affine k s M b i =
        ring_add (poly_ring k s)
          (ring_sum (poly_ring k s) s
             (\j. ring_mul (poly_ring k s) (poly_const k (M i j))
                                           (poly_var k j)))
          (poly_const k (b i))`,
  REWRITE_TAC[beal_pa_affine; POLY_RING_CLAUSES]);;

(* Typing of beal_pa_affine *)
let BEAL_PA_AFFINE = prove
 (`!(k:A ring) (s:W->bool) (M:V->W->A) b i.
        FINITE s /\ (!j. j IN s ==> M i j IN ring_carrier k) /\
        b i IN ring_carrier k
        ==> beal_pa_affine k s M b i IN ring_carrier (poly_ring k s)`,
  ASM_SMT_TAC[BEAL_PA_AFFINE_ALT; RING_ADD; RING_SUM; POLY_CONST]);;

let BEAL_PA_AFFINE_HOM = prove
 (`!(k:A ring) (r':B ring) h (s:W->bool) (M:V->W->A) b i.
        ring_homomorphism (poly_ring k s,r') h /\ FINITE s /\
        (!j. j IN s ==> M i j IN ring_carrier k) /\ b i IN ring_carrier k
        ==> h (beal_pa_affine k s M b i) =
            ring_add r'
              (ring_sum r' s
                 (\j. ring_mul r' (h (poly_const k (M i j)))
                                  (h (poly_var k j))))
              (h (poly_const k (b i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PA_AFFINE_ALT] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_ADD th) o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_SUM; POLY_CONST]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ASM_SMT_TAC[RING_MUL; POLY_CONST; POLY_VAR; RING_SUM_EQ; o_THM;
    RING_HOMOMORPHISM_MUL]);;

let BEAL_PA_EVAL_AFFINE = prove
 (`!(k:A ring) (s:W->bool) (M:V->W->A) b x i.
        FINITE s /\
        (!j. j IN s ==> M i j IN ring_carrier k /\ x j IN ring_carrier k) /\
        b i IN ring_carrier k
        ==> poly_evaluate k (beal_pa_affine k s M b i) x =
            ring_add k (ring_sum k s (\j. ring_mul k (M i j) (x j))) (b i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k:A ring`; `\p:(W->num)->A. poly_evaluate k p (x:W->A)`;
    `s:W->bool`; `M:V->W->A`; `b:V->A`; `i:V`] BEAL_PA_AFFINE_HOM) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVALUATE; SUBSET; FORALL_IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[POLY_EVALUATE_CONST] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  ASM_SIMP_TAC[POLY_EVALUATE_CONST; POLY_EVALUATE_VAR]);;

let BEAL_PA_MAP_AFFINE = prove
 (`!(k:A ring) (k':B ring) phi (s:W->bool) (t:V->bool) (M:V->W->A) b i.
        ring_homomorphism (k,k') phi /\ FINITE s /\ i IN t /\
        (!j. j IN s ==> M i j IN ring_carrier k) /\ b i IN ring_carrier k
        ==> phi o beal_pa_affine k s M b i =
            beal_pa_affine k' s (rmatrix_map phi t s M) (\i. phi (b i)) i`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `k':B ring`; `ph:A->B`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `poly_ring (k':B ring) (s:W->bool)`;
    `\p:(W->num)->A. (ph:A->B) o p`;
    `s:W->bool`; `M:V->W->A`; `b:V->A`; `i:V`] BEAL_PA_AFFINE_HOM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(INST_TYPE [`:W`,`:V`]
   (ISPECL [`k:A ring`; `k':B ring`; `ph:A->B`] POLY_MAP_CLAUSES)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PA_AFFINE_ALT] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_MAP_COMPONENT]);;

let BEAL_PA_CONST_SUM = prove
 (`!(k:A ring) (s':U->bool) (s:W->bool) u.
        FINITE s /\ (!j. j IN s ==> u j IN ring_carrier k)
        ==> ring_sum (poly_ring k s') s (\j. poly_const k (u j)) =
            poly_const k (ring_sum k s u)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_SUM; RING_HOMOMORPHISM_POLY_CONST; o_DEF]);;

let BEAL_PA_BIND_AFFINE_AFFINE = prove
 (`!(k:A ring) (s:W->bool) (s':U->bool) (t:V->bool) (M:V->W->A) b
    (N:W->U->A) c i.
        FINITE s /\ FINITE s' /\ i IN t /\
        (!j. j IN s ==> M i j IN ring_carrier k) /\ b i IN ring_carrier k /\
        (!j l. j IN s /\ l IN s' ==> N j l IN ring_carrier k) /\
        (!j. j IN s ==> c j IN ring_carrier k)
        ==> poly_extend (k,poly_ring k s') (poly_const k)
              (beal_pa_affine k s' N c) (beal_pa_affine k s M b i) =
            beal_pa_affine k s' (rmatrix_mul k t s s' M N)
              (\i. ring_add k (rmatrix_apply k t s M c i) (b i)) i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN s
        ==> beal_pa_affine k s' (N:W->U->A) c j IN
            ring_carrier (poly_ring k s')`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PA_AFFINE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `poly_ring (k:A ring) (s':U->bool)`;
    `poly_extend (k:A ring,poly_ring k (s':U->bool)) (poly_const k)
       (beal_pa_affine k s' (N:W->U->A) c)`;
    `s:W->bool`; `M:V->W->A`; `b:V->A`; `i:V`] BEAL_PA_AFFINE_HOM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST] THEN
  TRANS_TAC EQ_TRANS
   `ring_add (poly_ring (k:A ring) (s':U->bool))
     (ring_sum (poly_ring k s') (s:W->bool)
       (\j. ring_add (poly_ring k s')
              (ring_sum (poly_ring k s') s'
                 (\l. ring_mul (poly_ring k s')
                        (poly_const k
                           (ring_mul k ((M:V->W->A) i j) ((N:W->U->A) j l)))
                        (poly_var k l)))
              (poly_const k (ring_mul k (M i j) (c j)))))
     (poly_const k ((b:V->A) i))` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `j:W` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR;
      RING_HOMOMORPHISM_POLY_CONST; BEAL_PA_AFFINE_ALT; RING_ADD_LDISTRIB;
      POLY_CONST; RING_SUM] THEN
    BINOP_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[POLY_CONST; RING_MUL; POLY_VAR];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:U` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; POLY_CONST; POLY_VAR] THEN
      ASM_SMT_TAC[POLY_CONST_MUL; POLY_RING_CLAUSES];
      ASM_SIMP_TAC[POLY_CONST_MUL; POLY_RING_CLAUSES]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_ADD; RING_SUM; POLY_CONST; RING_MUL;
    BEAL_PA_CONST_SUM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o
    lhand o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; POLY_CONST; POLY_VAR];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[BEAL_PA_AFFINE_ALT; POLY_CONST_ADD; GSYM(ISPECL [`k:A ring`;
    `s':U->bool`] (el 4 (CONJUNCTS POLY_RING_CLAUSES)))] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_ADD_ASSOC o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUM; POLY_CONST; RMATRIX_APPLY_COMPONENT];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT;
    RING_SUM_RMUL; POLY_CONST; POLY_VAR; RING_MUL; BEAL_PA_CONST_SUM]);;

let BEAL_PA_AFFINE_ONE = prove
 (`!(k:A ring) (s:W->bool) i.
        FINITE s /\ i IN s
        ==> beal_pa_affine k s (rmatrix_1 k s) (\i. ring_0 k) i =
            poly_var k i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PA_AFFINE_ALT] THEN
  TRANS_TAC EQ_TRANS
   `ring_add (poly_ring (k:A ring) (s:W->bool))
      (ring_sum (poly_ring k s) s
         (\j. if j = i then poly_var k i else ring_0 (poly_ring k s)))
      (ring_0 (poly_ring k s))` THEN
  CONJ_TAC THENL
   [BINOP_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_1_COMPONENT; POLY_RING_CLAUSES;
       poly_1; RING_MUL_LID; POLY_VAR; poly_0; RING_MUL_LZERO];
      REWRITE_TAC[POLY_RING_CLAUSES; poly_0]];
    ASM_SIMP_TAC[RING_SUM_DELTA; POLY_VAR; RING_ADD_RZERO]]);;

let BEAL_PA_AFFINE_DIAGONAL_APPLY = prove
 (`!(k:A ring) (s:W->bool) a i.
        FINITE s /\ i IN s /\ a i IN ring_carrier k
        ==> beal_pa_affine k s (rmatrix_diagonal k s a) (\i. ring_0 k) i =
            ring_mul (poly_ring k s) (poly_const k (a i)) (poly_var k i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PA_AFFINE_ALT] THEN
  TRANS_TAC EQ_TRANS
   `ring_add (poly_ring (k:A ring) (s:W->bool))
      (ring_sum (poly_ring k s) s
         (\j. if j = i
              then ring_mul (poly_ring k s) (poly_const k (a i)) (poly_var k i)
              else ring_0 (poly_ring k s)))
      (ring_0 (poly_ring k s))` THEN
  CONJ_TAC THENL
   [BINOP_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_DIAGONAL_COMPONENT; POLY_RING_CLAUSES;
       poly_0; RING_MUL_LZERO; POLY_VAR];
      REWRITE_TAC[POLY_RING_CLAUSES; poly_0]];
    ASM_SIMP_TAC[RING_SUM_DELTA; POLY_VAR; POLY_CONST; RING_MUL;
      RING_ADD_RZERO]]);;

let BEAL_PA_MONO_EVAL_AFFINE_DIAGONAL = prove
 (`!(k:A ring) (s:W->bool) a m.
        FINITE s /\ monomial s m /\ (!i. i IN s ==> a i IN ring_carrier k)
        ==> tr_poly_action_eval_vec (poly_ring k s)
              (beal_pa_affine k s (rmatrix_diagonal k s a) (\i. ring_0 k)) m =
            tr_mv_polynomial_monomial k m (tr_poly_action_eval_vec k a m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (poly_ring (k:A ring) (s:W->bool))
      (ring_product (poly_ring k s) (monomial_vars m)
         (\i. ring_pow (poly_ring k s) (poly_const k (a i)) (m i)))
      (ring_product (poly_ring k s) (monomial_vars m)
         (\i. ring_pow (poly_ring k s) (poly_var k i) (m i)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_poly_action_eval_vec; RING_PRODUCT_MUL; RING_POW; POLY_CONST;
     POLY_VAR; RING_PRODUCT_EQ; BEAL_PA_AFFINE_DIAGONAL_APPLY; RING_MUL_POW];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PA_MONO_EVAL_VAR) THEN
  ASM_REWRITE_TAC[tr_poly_action_eval_vec] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `poly_ring (k:A ring) (s:W->bool)`;
    `poly_const (k:A ring):A->(W->num)->A`; `monomial_vars (m:W->num)`;
    `a:W->A`; `m:W->num`] RING_HOMOMORPHISM_PRODUCT_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN ASM SET_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_MUL_CONST o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1;
     IN_POLY_RING_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_mv_polynomial_monomial; FUN_EQ_THM] THEN
  ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_PRODUCT]);;

let BEAL_PA_HOMOG_MUL = prove
 (`!(k:A ring) (p:(W->num)->A) q (d:num) (e:num).
        ring_polynomial k p /\ ring_polynomial k q /\
        (!n. ~(p n = ring_0 k) ==> monomial_deg n = d) /\
        (!n. ~(q n = ring_0 k) ==> monomial_deg n = e)
        ==> !n. ~(poly_mul k p q n = ring_0 k) ==> monomial_deg n = d + e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_polynomial; ring_powerseries] THEN
  STRIP_TAC THEN X_GEN_TAC `n:W->num` THEN REWRITE_TAC[poly_mul] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO; MONOMIAL_DEG_MUL; monomial;
    INFINITE]);;

let BEAL_PA_HOMOG_POW = prove
 (`!(k:A ring) (s:W->bool) p (d:num) (e:num).
        p IN ring_carrier (poly_ring k s) /\
        (!n. ~(p n = ring_0 k) ==> monomial_deg n = d)
        ==> !n. ~(ring_pow (poly_ring k s) p e n = ring_0 k)
                ==> monomial_deg n = e * d`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[ring_pow; POLY_RING_CLAUSES; poly_1; poly_const; MONOMIAL_DEG_1];
    REWRITE_TAC[ring_pow; el 6 (CONJUNCTS POLY_RING_CLAUSES);
      ARITH_RULE `SUC e * d = d + e * d`] THEN
    ASM_SMT_TAC[BEAL_PA_HOMOG_MUL; RING_POW; IN_POLY_RING_CARRIER]]);;

let BEAL_PA_HOMOG_PRODUCT = prove
 (`!(k:A ring) (s:W->bool) (ff:V->(W->num)->A) (dd:V->num) (u:V->bool).
        FINITE u /\
        (!i. i IN u
             ==> ff i IN ring_carrier (poly_ring k s) /\
                 (!n. ~(ff i n = ring_0 k) ==> monomial_deg n = dd i))
        ==> !n. ~(ring_product (poly_ring k s) u ff n = ring_0 k)
                ==> monomial_deg n = nsum u dd`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[POLY_RING_CLAUSES; poly_1; poly_const;
    MONOMIAL_DEG_1; BEAL_PA_HOMOG_MUL; RING_PRODUCT;
    IN_POLY_RING_CARRIER]);;

let BEAL_PA_HOMOG_AFFINE = prove
 (`!(k:A ring) (s:W->bool) (M:V->W->A) i.
        FINITE s /\ (!j. j IN s ==> M i j IN ring_carrier k)
        ==> !n. ~(beal_pa_affine k s M (\i. ring_0 k) i n = ring_0 k)
                ==> monomial_deg n = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:W->num` THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_pa_affine; poly_add] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_SUM o
    rator o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM(ISPECL [`k:A ring`; `s:W->bool`]
      (el 6 (CONJUNCTS POLY_RING_CLAUSES)))] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[POLY_CONST; POLY_VAR];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM poly_0; POLY_0] THEN
  SUBGOAL_THEN
   `ring_sum k s
      (\j. poly_mul k (poly_const k ((M:V->W->A) i j)) (poly_var k j)
             (n:W->num)) =
    ring_0 k`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `j:W` THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_MUL_CONST; RING_POLYNOMIAL_VAR] THEN
    ASM_SMT_TAC[poly_var; MONOMIAL_DEG_VAR; RING_MUL_RZERO];
    SIMP_TAC[RING_ADD_LZERO; RING_0]]);;

(* A linear substitution keeps the degree of a monomial *)
let BEAL_PA_DEGREE_EQ_OF_MEM_SUPPORT_MONO_EVAL_AFFINE = prove
 (`!(k:A ring) (s:W->bool) (t:V->bool) (M:V->W->A) m n.
        FINITE s /\ monomial t m /\
        (!i j. i IN t /\ j IN s ==> M i j IN ring_carrier k) /\
        ~(tr_poly_action_eval_vec (poly_ring k s)
            (beal_pa_affine k s M (\i. ring_0 k)) m n = ring_0 k)
        ==> monomial s n /\ monomial_deg n = monomial_deg m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIALS; BEAL_PA_MONO_EVAL]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:W->bool`;
    `\i. ring_pow (poly_ring (k:A ring) (s:W->bool))
           (beal_pa_affine k s (M:V->W->A) (\i. ring_0 k) i) ((m:V->num) i)`;
    `\i:V. (m:V->num) i * 1`; `monomial_vars (m:V->num)`]
   BEAL_PA_HOMOG_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PA_AFFINE; RING_0; RING_POW; BEAL_PA_HOMOG_POW;
     BEAL_PA_HOMOG_AFFINE];
    RULE_ASSUM_TAC(REWRITE_RULE[tr_poly_action_eval_vec]) THEN
    ASM_SIMP_TAC[monomial_deg; MULT_CLAUSES]]);;

type_invention_error := false;;
