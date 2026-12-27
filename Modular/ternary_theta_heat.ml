(* ========================================================================= *)
(* The Gaussian of a binary quadratic form as a function of the point of the *)
(* upper half-plane: its partial derivatives, its Wirtinger derivative and   *)
(* its hyperbolic Laplacian; the regularity of the sums over the forms of    *)
(* one discriminant; and the heat equation that links the function of Kudla  *)
(* and Millson with the Gaussian.                                            *)
(*                                                                           *)
(* Notation of Modular/ternary_theta.ml: a form is q = (a,b,c):int#int#int,  *)
(* z = x + i y is a point of the upper half-plane, Q = form_qz q z,          *)
(* D = form_disc q, and in the coordinates                                   *)
(*     A = a y,   B = 2 a x + b,   C = (a x^2 + b x + c) / y                 *)
(* one has Q = (A - C)^2 + B^2, D = B^2 - 4 A C, Q - D = (A + C)^2 and       *)
(* 2 Q - D = 2 A^2 + B^2 + 2 C^2. The number t > 0 is the Gaussian           *)
(* parameter, W is a weight on the forms that is bounded,                    *)
(* !q. norm(W q) <= B, and Lap f = hyperbolic_laplacian (&0) f is the        *)
(* Laplacian -y^2 (f_xx + f_yy) of Modular/horocycle_coefficients.ml. The    *)
(* partial derivatives f_x and f_y of f:complex->complex at z are            *)
(* frechet_derivative f (at z) (Cx(&1)) and frechet_derivative f (at z) ii.  *)
(*                                                                           *)
(* One form at a point (&0 < Im z), with a constant factor w:                *)
(*                                                                           *)
(*   KMH_FORM_PARTIALS: the partial derivatives of the first and of the      *)
(*     second order of f = w exp(-t Q). With                                 *)
(*       Q_x = 2 B (A + C) / y,          Q_y = 2 (A^2 - C^2) / y,            *)
(*       Q_xx = 2 (2 A^2 + 2 A C + B^2) / y^2,    Q_xy = -4 B C / y^2,       *)
(*       Q_yy = 2 (A^2 + 3 C^2) / y^2                                        *)
(*     they are f_x = -t Q_x f, f_y = -t Q_y f,                              *)
(*     f_xx = (t^2 Q_x^2 - t Q_xx) f, f_xy = f_yx = (t^2 Q_x Q_y - t Q_xy) f *)
(*     and f_yy = (t^2 Q_y^2 - t Q_yy) f.                                    *)
(*   KMH_FORM_PARTIALS_BOUND: for norm w <= M and u = (1 + 2 Q - D) / y the  *)
(*     first ones are at most M t u exp(-t Q) and the second ones at most    *)
(*     M (t^2 + 4 t) u^2 exp(-t Q) in norm.                                  *)
(*   KMH_FORM_WIRTINGER_DZ: the Wirtinger derivative,                        *)
(*       d/dz (w exp(-t Q)) =                                                *)
(*       -t i (a |z|^2 + b x + c) cnj(a z^2 + b z + c) / y^3 * w exp(-t Q).  *)
(*   KMH_FORM_LAPLACIAN:                                                     *)
(*       Lap (w exp(-t Q)) = (t (6 Q - 4 D) - 4 t^2 Q (Q - D)) w exp(-t Q).  *)
(*   KMH_KM_SCHWARTZ_DT, KMH_HEAT_TERM: the heat equation of one form. The   *)
(*     derivative in t of                                                    *)
(*     km_schwartz t q z = ((t / pi) (Q - D) - 1 / (2 pi)) exp(-t Q) is      *)
(*       (1 / (4 pi t)) (t (6 Q - 4 D) - 4 t^2 Q (Q - D)) exp(-t Q),         *)
(*     which is (1 / (4 pi t)) Lap exp(-t Q) by KMH_FORM_LAPLACIAN.          *)
(*                                                                           *)
(* The sums over the forms of one discriminant D (bounded W, &0 < t):        *)
(*                                                                           *)
(*   SG_COEFF_SMOOTH: sg_coeff W D t is twice continuously differentiable on *)
(*     the upper half-plane (continuously_differentiable 2).                 *)
(*   SG_COEFF_WIRTINGER_DZ: its Wirtinger derivative at z is the sum of the  *)
(*     family of the Wirtinger derivatives of the terms W q exp(-t Q).       *)
(*   KMH_SG_COEFF_LAPLACIAN: its Laplacian at z is the sum of the family of  *)
(*     the Laplacians of the terms.                                          *)
(*   KM_HEAT: the heat equation of the sums,                                 *)
(*       d/dt km_coeff W D t z = (1 / (4 pi t)) Lap (sg_coeff W D t) z,      *)
(*     stated as a vector derivative of u |-> km_coeff W D (drop u) z at     *)
(*     lift t.                                                               *)
(*   SG_COEFF_LAPLACIAN_BOUNDED: Lap (sg_coeff W D t) z is bounded for       *)
(*     t1 <= t <= t2 (&0 < t1) and z in a compact subset of the upper        *)
(*     half-plane.                                                           *)
(*                                                                           *)
(* Method. The partial derivatives of a function that is given by a real     *)
(* function of x and y are derivatives of functions of one real variable     *)
(* (KMH_FRECHET_DERIVATIVE_CX, KMH_FRECHET_DERIVATIVE_II, with               *)
(* HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_CX, _II); the Gaussian is twice  *)
(* continuously differentiable as a composition (KMH_SMOOTH_GAUSSIAN), so    *)
(* its Frechet derivatives exist, and their values come from the calculus of *)
(* one variable (KMH_GAUSSIAN_PARTIALS_1, _2, for real coefficients). The    *)
(* five partial derivatives of Q are quadratic forms in A, B, C over powers  *)
(* of y and are bounded by the majorant 2 Q - D (KMH_PARTIAL_BOUNDS). On the *)
(* forms of discriminant D one has exp(-t Q) =                               *)
(* exp(-t D / 2) exp(-(t / 2) (2 Q - D)), so the family of the terms and the *)
(* families of their partial derivatives up to the second order are normally *)
(* summable on the upper half-plane (KMH_NORMALLY_SUMMABLE, from             *)
(* KM_NORMALLY_SUMMABLE); so the family is twice continuously differentiable *)
(* in the sense of Modular/family_derivatives.ml (KMH_FAMILY_SMOOTH), and    *)
(* its sum is differentiated term by term. For a twice continuously          *)
(* differentiable family on an open set the derivatives of the sum up to the *)
(* second order, its Wirtinger derivative and its Laplacian are the sums of  *)
(* the families of those of the terms (KMH_FAMILY_SUMS_FRECHET_DERIVATIVE,   *)
(* _2, KMH_WIRTINGER_DZ_FAMILY_SUM, KMH_HYPERBOLIC_LAPLACIAN_FAMILY_SUM).    *)
(* The heat equation of the sums is FAMILY_SUM_HAS_VECTOR_DERIVATIVE in t:   *)
(* the family of the derivatives in t is normally summable on the half-line  *)
(* t > 0 (KMH_KMDOT_NORMALLY_SUMMABLE), and its sum is identified with the   *)
(* Laplacian of the sum of the Gaussians term by term.                       *)
(*                                                                           *)
(* Sources: S. Kudla and J. Millson, The theta correspondence and harmonic   *)
(* forms I (Mathematische Annalen 274, 1986), for the function; J. H.        *)
(* Bruinier and J. Funke, On two geometric theta lifts (Duke Mathematical    *)
(* Journal 125, 2004), where the heat equation appears, for the two theta    *)
(* kernels as functions of the second variable w, as the identity            *)
(* "L theta_KM = -dd^c theta_Siegel" (L the lowering operator in w), and     *)
(* Traces of CM values of modular functions (Journal fuer die reine und      *)
(* angewandte Mathematik 594, 2006), for the kernel on the lattice of the    *)
(* integral binary quadratic forms.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 35 theorems of this file are kept.  *)

needs "Modular/ternary_theta_sums.ml";;
needs "Modular/harmonic_weight_one.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the partial derivatives of a function on the complex      *)
(* plane that is given by a real function of the coordinates x and y. If     *)
(* f = c p(x,y) on an open set and f is differentiable at z, then the        *)
(* derivative of f at z along 1 (along i) is c times the derivative of p in  *)
(* x (in y), a derivative of a real function of one real variable. The       *)
(* Wirtinger derivative is (f_x - i f_y) / 2.                                *)
(* ------------------------------------------------------------------------- *)

let KMH_HAS_VECTOR_DERIVATIVE_CX = prove
 (`!g g' c x.
        (g has_real_derivative g') (atreal x)
        ==> ((\u. c * Cx(g(drop u))) has_vector_derivative c * Cx g')
            (at(lift x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT] THEN
  DISCH_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[has_vector_derivative] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`lift o (g:real->real) o drop`; `\v:real^1. Cx(drop v)`;
    `\h:real^1. drop h % lift g'`; `\v:real^1. Cx(drop v)`; `lift x`]
   DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF; LIFT_DROP; DROP_CMUL; COMPLEX_CMUL; CX_MUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]);;

let KMH_FRECHET_DERIVATIVE_CX = prove
 (`!f p c s z d.
        open s /\ z IN s /\ f differentiable (at z) /\
        (!w. w IN s ==> f w = c * Cx(p (Re w) (Im w))) /\
        ((\u. p u (Im z)) has_real_derivative d) (atreal(Re z))
        ==> frechet_derivative f (at z) (Cx(&1)) = c * Cx d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx(Im z))`;
    `lift(Re z)`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_CX; LIFT_DROP;
     COMPLEX_EXPAND];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:complex` o
    MATCH_MP KMH_HAS_VECTOR_DERIVATIVE_CX) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\u. c * Cx((p:real->real->real) (drop u) (Im z))`;
    `{x | Cx(drop x) + ii * Cx(Im z) IN (s:complex->bool)}`] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; LIFT_DROP; GSYM COMPLEX_EXPAND; RE_ADD; IM_ADD;
    RE_CX; IM_CX; RE_MUL_II; IM_MUL_II; REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID;
    CONTINUOUS_OPEN_PREIMAGE_UNIV; CONTINUOUS_ADD; CONTINUOUS_CONST;
    CONTINUOUS_CX_DROP; CONTINUOUS_AT_ID]);;

let KMH_FRECHET_DERIVATIVE_II = prove
 (`!f p c s z d.
        open s /\ z IN s /\ f differentiable (at z) /\
        (!w. w IN s ==> f w = c * Cx(p (Re w) (Im w))) /\
        ((\u. p (Re z) u) has_real_derivative d) (atreal(Im z))
        ==> frechet_derivative f (at z) ii = c * Cx d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\y. (f:complex->complex)(Cx(Re z) + ii * Cx(drop y))`;
    `lift(Im z)`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_II; LIFT_DROP;
     COMPLEX_EXPAND];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:complex` o
    MATCH_MP KMH_HAS_VECTOR_DERIVATIVE_CX) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\u. c * Cx((p:real->real->real) (Re z) (drop u))`;
    `{y | Cx(Re z) + ii * Cx(drop y) IN (s:complex->bool)}`] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; LIFT_DROP; GSYM COMPLEX_EXPAND; RE_ADD; IM_ADD;
    RE_CX; IM_CX; RE_MUL_II; IM_MUL_II; REAL_NEG_0; REAL_ADD_RID;
    REAL_ADD_LID] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_SIMP_TAC[CONTINUOUS_ADD;
    CONTINUOUS_CONST; CONTINUOUS_CX_DROP; CONTINUOUS_AT_ID;
    CONTINUOUS_COMPLEX_LMUL]);;

let KMH_WIRTINGER_DZ_PARTIALS = prove
 (`!f z. f differentiable (at z)
         ==> wirtinger_dz f z =
             (frechet_derivative f (at z) (Cx(&1)) -
              ii * frechet_derivative f (at z) ii) / Cx(&2)`,
  SIMP_TAC[WIRTINGER_DZ_FRECHET]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the derivatives of the sum of a family that is            *)
(* continuously differentiable in the sense of Modular/family_derivatives.ml *)
(* on an open set, as sums of families (so with the summability of the       *)
(* families of the derivatives): the derivatives of the first and of the     *)
(* second order in given directions, the Wirtinger derivative and the        *)
(* hyperbolic Laplacian of weight c.                                         *)
(* ------------------------------------------------------------------------- *)

let KMH_FAMILY_SUMS_FRECHET_DERIVATIVE = prove
 (`!n k s (f:A->real^M->real^N) x h.
        open s /\ family_continuously_differentiable (SUC n) k s f /\ x IN s
        ==> ((\i. frechet_derivative (f i) (at x) h) family_sums
             frechet_derivative (\x. family_sum k (\i. f i x)) (at x) h) k`,
  ASM_SMT_TAC[FAMILY_SUM_FRECHET_DERIVATIVE; FAMILY_SUMS_FAMILY_SUM;
    NORMALLY_SUMMABLE_IMP_SUMMABLE;
    FAMILY_CONTINUOUSLY_DIFFERENTIABLE_IMP_NORMALLY_SUMMABLE;
    FAMILY_CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE]);;

let KMH_FAMILY_SUMS_FRECHET_DERIVATIVE_2 = prove
 (`!n k s (f:A->real^M->real^N) x h h'.
        open s /\ family_continuously_differentiable (SUC(SUC n)) k s f /\
        x IN s
        ==> ((\i. frechet_derivative
                    (\x. frechet_derivative (f i) (at x) h) (at x) h')
             family_sums
             frechet_derivative
               (\x. frechet_derivative (\x. family_sum k (\i. f i x)) (at x) h)
               (at x) h') k`,
  ASM_SMT_TAC[FAMILY_SUM_FRECHET_DERIVATIVE_2; FAMILY_SUMS_FAMILY_SUM;
    NORMALLY_SUMMABLE_IMP_SUMMABLE;
    FAMILY_CONTINUOUSLY_DIFFERENTIABLE_IMP_NORMALLY_SUMMABLE;
    FAMILY_CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE]);;

let KMH_WIRTINGER_DZ_FAMILY_SUM = prove
 (`!n k s (f:A->complex->complex) z.
        open s /\ family_continuously_differentiable (SUC n) k s f /\ z IN s
        ==> ((\i. wirtinger_dz (f i) z) family_sums
             wirtinger_dz (\z. family_sum k (\i. f i z)) z) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. family_sum k (\i. (f:A->complex->complex) i z)) differentiable (at z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[differentiable; FAMILY_SUM_HAS_FRECHET_DERIVATIVE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[KMH_WIRTINGER_DZ_PARTIALS] THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\i. (frechet_derivative ((f:A->complex->complex) i) (at z) (Cx(&1)) -
         ii * frechet_derivative (f i) (at z) ii) / Cx(&2)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[KMH_WIRTINGER_DZ_PARTIALS; family_continuously_differentiable];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_DIV THEN
  ASM_SIMP_TAC[FAMILY_SUMS_SUB; FAMILY_SUMS_COMPLEX_LMUL;
               KMH_FAMILY_SUMS_FRECHET_DERIVATIVE]);;

let KMH_HYPERBOLIC_LAPLACIAN_FAMILY_SUM = prove
 (`!c n k s (f:A->complex->complex) z.
        open s /\ family_continuously_differentiable (SUC(SUC n)) k s f /\
        z IN s
        ==> ((\i. hyperbolic_laplacian c (f i) z) family_sums
             hyperbolic_laplacian c (\z. family_sum k (\i. f i z)) z) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hyperbolic_laplacian] THEN
  MATCH_MP_TAC FAMILY_SUMS_ADD THEN ASM_SIMP_TAC[FAMILY_SUMS_COMPLEX_LMUL;
    FAMILY_SUMS_ADD; KMH_FAMILY_SUMS_FRECHET_DERIVATIVE_2;
    KMH_FAMILY_SUMS_FRECHET_DERIVATIVE]);;

(* ------------------------------------------------------------------------- *)
(* The partial derivatives of the first and of the second order of           *)
(* w exp(-t Q), for the function Q = (A - C)^2 + B^2 of the point            *)
(* z = x + i y in the coordinates A = a y, B = 2 a x + b,                    *)
(* C = (a x^2 + b x + c) / y of a real quadratic form (a,b,c). With          *)
(*   Q_x = 2 B (A + C) / y,           Q_y = 2 (A^2 - C^2) / y,               *)
(*   Q_xx = 2 (2 A^2 + 2 A C + B^2) / y^2,   Q_xy = -4 B C / y^2,            *)
(*   Q_yy = 2 (A^2 + 3 C^2) / y^2                                            *)
(* (dA/dx = 0, dA/dy = A / y, dB/dx = 2 A / y, dB/dy = 0, dC/dx = B / y,     *)
(* dC/dy = -C / y) they are -t Q_x w exp(-t Q),                              *)
(* (t^2 Q_x^2 - t Q_xx) w exp(-t Q) and so on.                               *)
(* ------------------------------------------------------------------------- *)

let KMH_GAUSSIAN_PARTIALS_1 = prove
 (`!f w t a b c z A B C.
        f differentiable (at z) /\
        (!z. &0 < Im z
             ==> f z =
                 w * Cx(exp(--(t * ((a * Im z -
                                     (a * Re z pow 2 + b * Re z + c) / Im z)
                                    pow 2 +
                                    (&2 * a * Re z + b) pow 2))))) /\
        &0 < Im z /\ A = a * Im z /\ B = &2 * a * Re z + b /\
        C = (a * Re z pow 2 + b * Re z + c) / Im z
        ==> frechet_derivative f (at z) (Cx(&1)) =
            w * Cx(--t * (&2 * B * (A + C) / Im z) *
                   exp(--(t * ((A - C) pow 2 + B pow 2)))) /\
            frechet_derivative f (at z) ii =
            w * Cx(--t * (&2 * (A pow 2 - C pow 2) / Im z) *
                   exp(--(t * ((A - C) pow 2 + B pow 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC KMH_FRECHET_DERIVATIVE_CX;
    MATCH_MP_TAC KMH_FRECHET_DERIVATIVE_II] THEN
  MAP_EVERY EXISTS_TAC
   [`\x y. exp(--(t * ((a * y - (a * x pow 2 + b * x + c) / y) pow 2 +
                       (&2 * a * x + b) pow 2)))`;
    `upper_halfplane`] THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE] THEN
  REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  UNDISCH_TAC `&0 < Im z` THEN CONV_TAC REAL_FIELD);;

let KMH_GAUSSIAN_PARTIALS_2 = prove
 (`!f w t a b c z A B C.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. &0 < Im z
             ==> f z =
                 w * Cx(exp(--(t * ((a * Im z -
                                     (a * Re z pow 2 + b * Re z + c) / Im z)
                                    pow 2 +
                                    (&2 * a * Re z + b) pow 2))))) /\
        &0 < Im z /\ A = a * Im z /\ B = &2 * a * Re z + b /\
        C = (a * Re z pow 2 + b * Re z + c) / Im z
        ==> frechet_derivative
              (\z. frechet_derivative f (at z) (Cx(&1))) (at z) (Cx(&1)) =
            w * Cx((t pow 2 * (&2 * B * (A + C) / Im z) pow 2 -
                    t * &2 * (&2 * A pow 2 + &2 * A * C + B pow 2) /
                        Im z pow 2) *
                   exp(--(t * ((A - C) pow 2 + B pow 2)))) /\
            frechet_derivative
              (\z. frechet_derivative f (at z) (Cx(&1))) (at z) ii =
            w * Cx((t pow 2 * (&2 * B * (A + C) / Im z) *
                    (&2 * (A pow 2 - C pow 2) / Im z) -
                    t * -- &4 * B * C / Im z pow 2) *
                   exp(--(t * ((A - C) pow 2 + B pow 2)))) /\
            frechet_derivative
              (\z. frechet_derivative f (at z) ii) (at z) (Cx(&1)) =
            w * Cx((t pow 2 * (&2 * B * (A + C) / Im z) *
                    (&2 * (A pow 2 - C pow 2) / Im z) -
                    t * -- &4 * B * C / Im z pow 2) *
                   exp(--(t * ((A - C) pow 2 + B pow 2)))) /\
            frechet_derivative
              (\z. frechet_derivative f (at z) ii) (at z) ii =
            w * Cx((t pow 2 * (&2 * (A pow 2 - C pow 2) / Im z) pow 2 -
                    t * &2 * (A pow 2 + &3 * C pow 2) / Im z pow 2) *
                   exp(--(t * ((A - C) pow 2 + B pow 2))))`,
  let px =
   `\x y. --t *
          (&2 * (&2 * a * x + b) *
           (a * y + (a * x pow 2 + b * x + c) / y) / y) *
          exp(--(t * ((a * y - (a * x pow 2 + b * x + c) / y) pow 2 +
                      (&2 * a * x + b) pow 2)))`
  and py =
   `\x y. --t *
          (&2 * ((a * y) pow 2 - ((a * x pow 2 + b * x + c) / y) pow 2) /
           y) *
          exp(--(t * ((a * y - (a * x pow 2 + b * x + c) / y) pow 2 +
                      (&2 * a * x + b) pow 2)))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE] o
    GEN_REWRITE_RULE I [CONTINUOUSLY_DIFFERENTIABLE_2]) THEN
  SUBGOAL_THEN
   `(!z. &0 < Im z
         ==> frechet_derivative f (at z) (Cx(&1)) =
             w * Cx(--t *
                    (&2 * (&2 * a * Re z + b) *
                     (a * Im z + (a * Re z pow 2 + b * Re z + c) / Im z) /
                     Im z) *
                    exp(--(t * ((a * Im z -
                                 (a * Re z pow 2 + b * Re z + c) / Im z)
                                pow 2 +
                                (&2 * a * Re z + b) pow 2))))) /\
    (!z. &0 < Im z
         ==> frechet_derivative f (at z) ii =
             w * Cx(--t *
                    (&2 * ((a * Im z) pow 2 -
                           ((a * Re z pow 2 + b * Re z + c) / Im z) pow 2) /
                     Im z) *
                    exp(--(t * ((a * Im z -
                                 (a * Re z pow 2 + b * Re z + c) / Im z)
                                pow 2 +
                                (&2 * a * Re z + b) pow 2)))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[KMH_GAUSSIAN_PARTIALS_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC KMH_FRECHET_DERIVATIVE_CX THEN EXISTS_TAC px;
    MATCH_MP_TAC KMH_FRECHET_DERIVATIVE_II THEN EXISTS_TAC px;
    MATCH_MP_TAC KMH_FRECHET_DERIVATIVE_CX THEN EXISTS_TAC py;
    MATCH_MP_TAC KMH_FRECHET_DERIVATIVE_II THEN EXISTS_TAC py] THEN
  EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE] THEN
  REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  UNDISCH_TAC `&0 < Im z` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Bounds for the five partial derivatives of Q by its majorant              *)
(* 2 Q - D = 2 A^2 + B^2 + 2 C^2, where D = B^2 - 4 A C: with                *)
(* u = (1 + 2 Q - D) / y the first ones are at most u and the second ones at *)
(* most 4 u^2 in absolute value; hence the bounds t u exp(-t Q) and          *)
(* (t^2 + 4 t) u^2 exp(-t Q) for the partial derivatives of exp(-t Q).       *)
(* ------------------------------------------------------------------------- *)

let KMH_PARTIAL_BOUNDS = prove
 (`!A B C Q D y (u:real).
        &0 < y /\ Q = (A - C) pow 2 + B pow 2 /\
        D = B pow 2 - &4 * A * C /\ u = (&1 + &2 * Q - D) / y
        ==> abs(&2 * B * (A + C) / y) <= u /\
            abs(&2 * (A pow 2 - C pow 2) / y) <= u /\
            abs(&2 * (&2 * A pow 2 + &2 * A * C + B pow 2) / y pow 2)
            <= &4 * u pow 2 /\
            abs(-- &4 * B * C / y pow 2) <= &4 * u pow 2 /\
            abs(&2 * (A pow 2 + &3 * C pow 2) / y pow 2) <= &4 * u pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `E = &2 * A pow 2 + B pow 2 + &2 * C pow 2` THEN
  SUBGOAL_THEN `u = (&1 + E) * inv y` SUBST1_TAC THENL
   [ASM_SMT_TAC[real_div];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= E /\ abs(&2 * B * (A + C)) <= E /\
    abs(&2 * (A pow 2 - C pow 2)) <= E /\
    abs(&2 * (&2 * A pow 2 + &2 * A * C + B pow 2)) <= &4 * E /\
    abs(-- &4 * B * C) <= &4 * E /\
    abs(&2 * (A pow 2 + &3 * C pow 2)) <= &4 * E`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t REAL_LE_POW_2))
     [`A:real`; `B:real`; `C:real`; `A - C:real`; `A + C:real`;
      `B - (A + C):real`; `B + (A + C):real`; `B - C:real`; `B + C:real`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `i = inv y` THEN
  SUBGOAL_THEN `&0 < i` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[real_div; REAL_INV_POW] THEN
  SUBGOAL_THEN
   `!N. abs(N * i) = abs N * i /\ abs(N * i pow 2) = abs N * i pow 2`
   (fun th -> REWRITE_TAC[REAL_MUL_ASSOC; th])
  THENL
   [ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_POW;
      REAL_ARITH `&0 < i ==> abs i = i`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * ((&1 + E) * i) pow 2 = (&4 * (&1 + E) pow 2) * i pow 2`
  SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `&4 * E <= &4 * (&1 + E) pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `E:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE]);;

let KMH_BOUND_1 = prove
 (`!t e X U. &0 < t /\ abs X <= U
             ==> abs(--t * X * exp e) <= t * U * exp e`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_EXP;
    REAL_ARITH `&0 < t ==> abs t = t`; REAL_LE_RMUL; REAL_LE_LMUL_EQ;
    REAL_EXP_POS_LE]);;

let KMH_BOUND_2 = prove
 (`!t e X Y Z U.
        &0 < t /\ abs X <= U /\ abs Y <= U /\ abs Z <= &4 * U pow 2
        ==> abs((t pow 2 * X * Y - t * Z) * exp e)
            <= (t pow 2 + &4 * t) * U pow 2 * exp e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE;
    GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs a <= t2 * u2 /\ abs b <= t * &4 * u2
    ==> abs(a - b) <= (t2 + &4 * t) * u2`) THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_POW2_ABS] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2; REAL_POW_2;
    REAL_LE_MUL2]);;

let KMH_FORALL_2 = prove
 (`(!P. (!j. 1 <= j /\ j <= 2 ==> P j) <=> P 1 /\ P 2) /\
   (!P. (!j l. 1 <= j /\ j <= 2 /\ 1 <= l /\ l <= 2 ==> P j l) <=>
        P 1 1 /\ P 1 2 /\ P 2 1 /\ P 2 2)`,
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian exp(-t Q) of an integral form q = (a,b,c) at the points of   *)
(* the upper half-plane, Q = form_qz q z, with a constant factor w: it is    *)
(* smooth; its partial derivatives in the coordinates A, B, C of the form at *)
(* the point; their bounds; its Wirtinger derivative and its Laplacian.      *)
(* ------------------------------------------------------------------------- *)

let KMH_SMOOTH_FORM_QZ = prove
 (`!n q. continuously_differentiable n upper_halfplane
           (\z. Cx(form_qz q z))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
  EXISTS_TAC
   `\z. ((Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
          Cx(real_of_int c)) *
         cnj(Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
             Cx(real_of_int c))) *
        Cx(Im z rpow (-- &2))` THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN CONJ_TAC THENL
   [SIMP_TAC[form_qz; RPOW_NEG; RPOW_POW; CX_DIV; CX_POW;
      COMPLEX_NORM_POW_2; CX_INV; complex_div];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE;
              CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL;
                 HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_CNJ; OPEN_UPPER_HALFPLANE]]);;

let KMH_SMOOTH_GAUSSIAN = prove
 (`!n w t q. continuously_differentiable n upper_halfplane
               (\z. w * Cx(exp(--(t * form_qz q z))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CX_EXP; CX_NEG; CX_MUL] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
  MP_TAC(ISPECL
   [`n:num`; `\z. --(Cx t * Cx(form_qz q z))`; `cexp`; `upper_halfplane`;
    `(:complex)`] CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC_COMPOSE) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; OPEN_UNIV; IN_UNIV; HOLOMORPHIC_ON_CEXP;
               GSYM COMPLEX_MUL_LNEG; CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL;
               KMH_SMOOTH_FORM_QZ]);;

let KMH_FORM_COORDINATES = prove
 (`!a b c z A B C.
        &0 < Im z /\ A = real_of_int a * Im z /\
        B = &2 * real_of_int a * Re z + real_of_int b /\
        C = (real_of_int a * Re z pow 2 + real_of_int b * Re z +
             real_of_int c) / Im z
        ==> form_qz (a,b,c) z = (A - C) pow 2 + B pow 2 /\
            real_of_int(form_disc(a,b,c)) = B pow 2 - &4 * A * C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FORM_QZ_SUB_DISC) THEN
  ASM_SIMP_TAC[FORM_QZ] THEN CONV_TAC REAL_RING);;

let KMH_FORM_PARTIALS = prove
 (`!w t a b c z A B C.
        &0 < Im z /\ A = real_of_int a * Im z /\
        B = &2 * real_of_int a * Re z + real_of_int b /\
        C = (real_of_int a * Re z pow 2 + real_of_int b * Re z +
             real_of_int c) / Im z
        ==> frechet_derivative
              (\z. w * Cx(exp(--(t * form_qz (a,b,c) z)))) (at z) (Cx(&1)) =
            w * Cx(--t * (&2 * B * (A + C) / Im z) *
                   exp(--(t * form_qz (a,b,c) z))) /\
            frechet_derivative
              (\z. w * Cx(exp(--(t * form_qz (a,b,c) z)))) (at z) ii =
            w * Cx(--t * (&2 * (A pow 2 - C pow 2) / Im z) *
                   exp(--(t * form_qz (a,b,c) z))) /\
            frechet_derivative
              (\z. frechet_derivative
                     (\z. w * Cx(exp(--(t * form_qz (a,b,c) z))))
                     (at z) (Cx(&1))) (at z) (Cx(&1)) =
            w * Cx((t pow 2 * (&2 * B * (A + C) / Im z) pow 2 -
                    t * &2 * (&2 * A pow 2 + &2 * A * C + B pow 2) /
                        Im z pow 2) *
                   exp(--(t * form_qz (a,b,c) z))) /\
            frechet_derivative
              (\z. frechet_derivative
                     (\z. w * Cx(exp(--(t * form_qz (a,b,c) z))))
                     (at z) (Cx(&1))) (at z) ii =
            w * Cx((t pow 2 * (&2 * B * (A + C) / Im z) *
                    (&2 * (A pow 2 - C pow 2) / Im z) -
                    t * -- &4 * B * C / Im z pow 2) *
                   exp(--(t * form_qz (a,b,c) z))) /\
            frechet_derivative
              (\z. frechet_derivative
                     (\z. w * Cx(exp(--(t * form_qz (a,b,c) z))))
                     (at z) ii) (at z) (Cx(&1)) =
            w * Cx((t pow 2 * (&2 * B * (A + C) / Im z) *
                    (&2 * (A pow 2 - C pow 2) / Im z) -
                    t * -- &4 * B * C / Im z pow 2) *
                   exp(--(t * form_qz (a,b,c) z))) /\
            frechet_derivative
              (\z. frechet_derivative
                     (\z. w * Cx(exp(--(t * form_qz (a,b,c) z))))
                     (at z) ii) (at z) ii =
            w * Cx((t pow 2 * (&2 * (A pow 2 - C pow 2) / Im z) pow 2 -
                    t * &2 * (A pow 2 + &3 * C pow 2) / Im z pow 2) *
                   exp(--(t * form_qz (a,b,c) z)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z. w * Cx(exp(--(t * form_qz (a,b,c) z)))`; `w:complex`; `t:real`;
    `real_of_int a`; `real_of_int b`; `real_of_int c`; `z:complex`;
    `A:real`; `B:real`; `C:real`] KMH_GAUSSIAN_PARTIALS_2) THEN
  MP_TAC(ISPECL
   [`\z. w * Cx(exp(--(t * form_qz (a,b,c) z)))`; `w:complex`; `t:real`;
    `real_of_int a`; `real_of_int b`; `real_of_int c`; `z:complex`;
    `A:real`; `B:real`; `C:real`] KMH_GAUSSIAN_PARTIALS_1) THEN
  ASM_SIMP_TAC[KMH_SMOOTH_GAUSSIAN; FORM_QZ] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`2`; `upper_halfplane`] THEN
    ASM_REWRITE_TAC[KMH_SMOOTH_GAUSSIAN; IN_UPPER_HALFPLANE; ARITH];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let KMH_FORM_PARTIALS_BOUND = prove
 (`!w M t a b c z.
        norm w <= M /\ &0 < t /\ &0 < Im z
        ==> (!j. 1 <= j /\ j <= 2
                 ==> norm(frechet_derivative
                            (\z. w * Cx(exp(--(t * form_qz (a,b,c) z))))
                            (at z) (basis j))
                     <= (M * t) *
                        ((&1 + &2 * form_qz (a,b,c) z -
                          real_of_int(form_disc(a,b,c))) / Im z) pow 1 *
                        exp(--(t * form_qz (a,b,c) z))) /\
            (!j l. 1 <= j /\ j <= 2 /\ 1 <= l /\ l <= 2
                   ==> norm(frechet_derivative
                             (\z. frechet_derivative
                                   (\z. w * Cx(exp(--(t * form_qz (a,b,c) z))))
                                   (at z) (basis j)) (at z) (basis l))
                       <= (M * (t pow 2 + &4 * t)) *
                          ((&1 + &2 * form_qz (a,b,c) z -
                            real_of_int(form_disc(a,b,c))) / Im z) pow 2 *
                          exp(--(t * form_qz (a,b,c) z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[KMH_FORALL_2; COMPLEX_BASIS] THEN
  MP_TAC(SPECL
   [`w:complex`; `t:real`; `a:int`; `b:int`; `c:int`; `z:complex`;
    `real_of_int a * Im z`; `&2 * real_of_int a * Re z + real_of_int b`;
    `(real_of_int a * Re z pow 2 + real_of_int b * Re z + real_of_int c) /
     Im z`] KMH_FORM_PARTIALS) THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `c:int`; `z:complex`;
    `real_of_int a * Im z`; `&2 * real_of_int a * Re z + real_of_int b`;
    `(real_of_int a * Re z pow 2 + real_of_int b * Re z + real_of_int c) /
     Im z`] KMH_FORM_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`A = real_of_int a * Im z`;
    `B = &2 * real_of_int a * Re z + real_of_int b`;
    `C = (real_of_int a * Re z pow 2 + real_of_int b * Re z +
          real_of_int c) / Im z`;
    `u = (&1 + &2 * form_qz (a,b,c) z - real_of_int(form_disc(a,b,c))) /
         Im z`] THEN
  STRIP_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPECL
   [`A:real`; `B:real`; `C:real`; `form_qz (a,b,c) z`;
    `real_of_int(form_disc(a,b,c))`; `Im z`; `u:real`]
   KMH_PARTIAL_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_1;
    REAL_ARITH `t pow 2 * x pow 2 - y = t pow 2 * x * x - y`] THEN
  REPEAT CONJ_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[REAL_LE_MUL2; NORM_POS_LE; REAL_ABS_POS; KMH_BOUND_1;
               KMH_BOUND_2]);;

let KMH_FORM_WIRTINGER_DZ = prove
 (`!w t a b c z.
        &0 < Im z
        ==> wirtinger_dz (\z. w * Cx(exp(--(t * form_qz (a,b,c) z)))) z =
            w *
            --(Cx t * ii *
               Cx(real_of_int a * norm z pow 2 + real_of_int b * Re z +
                  real_of_int c) *
               cnj(Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
                   Cx(real_of_int c)) / Cx(Im z pow 3)) *
            Cx(exp(--(t * form_qz (a,b,c) z)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. w * Cx(exp(--(t * form_qz (a,b,c) z)))`; `z:complex`]
    KMH_WIRTINGER_DZ_PARTIALS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`2`; `upper_halfplane`] THEN
    ASM_REWRITE_TAC[KMH_SMOOTH_GAUSSIAN; IN_UPPER_HALFPLANE; ARITH];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`w:complex`; `t:real`; `a:int`; `b:int`; `c:int`; `z:complex`;
    `real_of_int a * Im z`; `&2 * real_of_int a * Re z + real_of_int b`;
    `(real_of_int a * Re z pow 2 + real_of_int b * Re z + real_of_int c) /
     Im z`] KMH_FORM_PARTIALS) THEN
  ASM_REWRITE_TAC[COMPLEX_SQNORM; CNJ_ADD; CNJ_MUL; CNJ_POW; CNJ_CX] THEN
  SUBGOAL_THEN `cnj z = Cx(Re z) - ii * Cx(Im z)` SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; RE_SUB; IM_SUB; RE_CX; IM_CX;
     RE_MUL_II; IM_MUL_II];
    ALL_TAC] THEN
  REWRITE_TAC[CX_MUL; CX_ADD; CX_SUB; CX_NEG; CX_DIV; CX_POW] THEN
  SUBGOAL_THEN `~(Cx(Im z) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let KMH_FORM_LAPLACIAN = prove
 (`!w t q z.
        &0 < Im z
        ==> hyperbolic_laplacian (&0)
              (\z. w * Cx(exp(--(t * form_qz q z)))) z =
            w *
            Cx((t * (&6 * form_qz q z - &4 * real_of_int(form_disc q)) -
                &4 * t pow 2 * form_qz q z *
                (form_qz q z - real_of_int(form_disc q))) *
               exp(--(t * form_qz q z)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`w:complex`; `t:real`; `a:int`; `b:int`; `c:int`; `z:complex`] THEN
  DISCH_TAC THEN REWRITE_TAC[hyperbolic_laplacian] THEN
  MP_TAC(SPECL
   [`w:complex`; `t:real`; `a:int`; `b:int`; `c:int`; `z:complex`;
    `real_of_int a * Im z`; `&2 * real_of_int a * Re z + real_of_int b`;
    `(real_of_int a * Re z pow 2 + real_of_int b * Re z + real_of_int c) /
     Im z`] KMH_FORM_PARTIALS) THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `c:int`; `z:complex`;
    `real_of_int a * Im z`; `&2 * real_of_int a * Re z + real_of_int b`;
    `(real_of_int a * Re z pow 2 + real_of_int b * Re z + real_of_int c) /
     Im z`] KMH_FORM_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`A = real_of_int a * Im z`;
    `B = &2 * real_of_int a * Re z + real_of_int b`;
    `C = (real_of_int a * Re z pow 2 + real_of_int b * Re z +
          real_of_int c) / Im z`] THEN
  STRIP_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
    COMPLEX_ADD_RID; GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD; GSYM CX_NEG] THEN
  MATCH_MP_TAC(COMPLEX_RING `y * p = q ==> y * w * p = w * q:complex`) THEN
  REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
  UNDISCH_TAC `&0 < Im z` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The heat equation of one form, in two steps: the derivative in t of the   *)
(* function of Kudla and Millson, and the identity by which it is            *)
(* 1 / (4 pi t) times the expression of the Laplacian of the Gaussian.       *)
(* ------------------------------------------------------------------------- *)

let KMH_HEAT_TERM = prove
 (`!t Q D.
        &0 < t
        ==> ((Q - D) / pi - Q * (t / pi * (Q - D) - inv(&2 * pi))) *
            exp(--(t * Q)) =
            inv(&4 * pi * t) *
            (t * (&6 * Q - &4 * D) - &4 * t pow 2 * Q * (Q - D)) *
            exp(--(t * Q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MP_TAC PI_POS THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;

let KMH_KM_SCHWARTZ_DT = prove
 (`!t q z.
        ((\t. km_schwartz t q z) has_real_derivative
         ((form_qz q z - real_of_int(form_disc q)) / pi -
          form_qz q z *
          (t / pi * (form_qz q z - real_of_int(form_disc q)) -
           inv(&2 * pi))) *
         exp(--(t * form_qz q z))) (atreal t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[km_schwartz] THEN
  REAL_DIFF_TAC THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The sums over the forms of one discriminant D. A family g of functions on *)
(* the upper half-plane with                                                 *)
(*   |g q z| <= K ((1 + 2 Q - D) / y)^n exp(-t Q)                            *)
(* on these forms is normally summable there, because exp(-t Q) =            *)
(* exp(-t D / 2) exp(-(t / 2) (2 Q - D)). So the family of the terms         *)
(* W q exp(-t Q) is twice continuously differentiable on the upper           *)
(* half-plane, and so is its sum; and the Wirtinger derivative of the sum is *)
(* the sum of the family of those of the terms.                              *)
(* ------------------------------------------------------------------------- *)

let KMH_NORMALLY_SUMMABLE = prove
 (`!(g:int#int#int->complex->complex) D t K n.
        &0 < t /\
        (!q z. form_disc q = D /\ &0 < Im z
               ==> norm(g q z) <=
                   K *
                   ((&1 + &2 * form_qz q z - real_of_int(form_disc q)) /
                    Im z) pow n *
                   exp(--(t * form_qz q z)))
        ==> normally_summable {q | form_disc q = D} upper_halfplane g`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC KM_NORMALLY_SUMMABLE THEN MAP_EVERY EXISTS_TAC [`\z:complex. z`;
    `\z:complex. t / &2`; `\z:complex. K * exp(--(t / &2 * real_of_int D)) / Im
    z pow n`; `n:num`] THEN ASM_REWRITE_TAC[CONTINUOUS_ON_ID;
      CONTINUOUS_ON_CONST; REAL_HALF; IN_ELIM_THM; IN_UPPER_HALFPLANE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM CONTINUOUS_ON_CX_LIFT; CX_MUL; CX_DIV; CX_POW] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
      REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_CX_IM];
      REWRITE_TAC[IN_UPPER_HALFPLANE; COMPLEX_POW_EQ_0; CX_INJ] THEN
      REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`q:int#int#int`; `z:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:int#int#int`; `z:complex`]) THEN
    ASM_REWRITE_TAC[REAL_POW_DIV] THEN
    SUBGOAL_THEN
     `exp(--(t * form_qz q z)) =
      exp(--(t / &2 * real_of_int D)) *
      exp(--(t / &2 * (&2 * form_qz q z - real_of_int D)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

let KMH_SG_COEFF = prove
 (`!W D t. sg_coeff W D t =
           \z. family_sum {q | form_disc q = D}
                          (\q. W q * Cx(exp(--(t * form_qz q z))))`,
  REWRITE_TAC[FUN_EQ_THM; sg_coeff]);;

let KMH_FAMILY_SMOOTH = prove
 (`!W B D t.
        (!q. norm(W q) <= B) /\ &0 < t
        ==> family_continuously_differentiable 2
              {q | form_disc q = D} upper_halfplane
              (\q z. W q * Cx(exp(--(t * form_qz q z))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FAMILY_CONTINUOUSLY_DIFFERENTIABLE_2_BASIS THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; KMH_SMOOTH_GAUSSIAN; DIMINDEX_2] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC KMH_NORMALLY_SUMMABLE THEN
    MAP_EVERY EXISTS_TAC [`t:real`; `B:real`; `0`] THEN
    ASM_SMT_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP; real_pow;
      REAL_MUL_LID; REAL_LE_RMUL];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC KMH_NORMALLY_SUMMABLE THEN
    MAP_EVERY EXISTS_TAC [`t:real`; `B * t`; `1`] THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
    ASM_SIMP_TAC[KMH_FORM_PARTIALS_BOUND];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC KMH_NORMALLY_SUMMABLE THEN
    MAP_EVERY EXISTS_TAC [`t:real`; `B * (t pow 2 + &4 * t)`; `2`] THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
    ASM_SIMP_TAC[KMH_FORM_PARTIALS_BOUND]]);;

let SG_COEFF_SMOOTH = prove
 (`!W B D t.
        (!q. norm(W q) <= B) /\ &0 < t
        ==> continuously_differentiable 2 upper_halfplane (sg_coeff W D t)`,
  ASM_SMT_TAC[KMH_SG_COEFF; FAMILY_SUM_CONTINUOUSLY_DIFFERENTIABLE;
    OPEN_UPPER_HALFPLANE; KMH_FAMILY_SMOOTH]);;

let SG_COEFF_WIRTINGER_DZ = prove
 (`!W B D t z.
        (!q. norm(W q) <= B) /\ &0 < t /\ z IN upper_halfplane
        ==> ((\(a,b,c).
                W(a,b,c) *
                --(Cx t * ii *
                   Cx(real_of_int a * norm z pow 2 + real_of_int b * Re z +
                      real_of_int c) *
                   cnj(Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
                       Cx(real_of_int c)) / Cx(Im z pow 3)) *
                Cx(exp(--(t * form_qz (a,b,c) z))))
             family_sums wirtinger_dz (sg_coeff W D t) z)
            {q:int#int#int | form_disc q = D}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[KMH_SG_COEFF] THEN
  MP_TAC(ISPECL
   [`1`; `{q:int#int#int | form_disc q = D}`; `upper_halfplane`;
    `\(q:int#int#int) z. W q * Cx(exp(--(t * form_qz q z)))`; `z:complex`]
   KMH_WIRTINGER_DZ_FAMILY_SUM) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; ARITH_RULE `SUC 1 = 2`] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[KMH_FAMILY_SMOOTH];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; KMH_FORM_WIRTINGER_DZ;
               GSYM IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The Laplacian of the sum is the sum of the family of the Laplacians of    *)
(* the terms,                                                                *)
(*   W q (t (6 Q - 4 D) - 4 t^2 Q (Q - D)) exp(-t Q),                        *)
(* and these are 4 pi t times the derivatives in t of the terms              *)
(* W q km_schwartz t q z of km_coeff W D t z. From 0 <= Q <= 2 Q - D and     *)
(* 0 <= Q - D <= 2 Q - D, for t1 <= t <= t2:                                 *)
(*   |(t (6 Q - 4 D) - 4 t^2 Q (Q - D)) exp(-t Q)| <=                        *)
(*   (6 t2 + 4 t2^2) exp(t2 |D| / 2) (1 + 2 Q - D)^2                         *)
(*   exp(-(t1 / 2) (2 Q - D)).                                               *)
(* This gives the bound of the Laplacian on compact sets and the normal      *)
(* summability in t of the derivatives, hence the heat equation of the sums. *)
(* ------------------------------------------------------------------------- *)

let KMH_SG_COEFF_LAPLACIAN = prove
 (`!W B D t z.
        (!q. norm(W q) <= B) /\ &0 < t /\ z IN upper_halfplane
        ==> ((\q. W q *
                  Cx((t * (&6 * form_qz q z -
                           &4 * real_of_int(form_disc q)) -
                      &4 * t pow 2 * form_qz q z *
                      (form_qz q z - real_of_int(form_disc q))) *
                     exp(--(t * form_qz q z))))
             family_sums hyperbolic_laplacian (&0) (sg_coeff W D t) z)
            {q:int#int#int | form_disc q = D}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[KMH_SG_COEFF] THEN
  MP_TAC(ISPECL
   [`&0`; `0`; `{q:int#int#int | form_disc q = D}`; `upper_halfplane`;
    `\(q:int#int#int) z. W q * Cx(exp(--(t * form_qz q z)))`; `z:complex`]
   KMH_HYPERBOLIC_LAPLACIAN_FAMILY_SUM) THEN
  ASM_SMT_TAC[OPEN_UPPER_HALFPLANE; KMH_FAMILY_SMOOTH; FAMILY_SUMS_EQ;
    KMH_FORM_LAPLACIAN; IN_UPPER_HALFPLANE]);;

let KMH_LAPLACIAN_TERM_BOUND = prove
 (`!t t1 t2 Q D.
        &0 < t1 /\ t1 <= t /\ t <= t2 /\ &0 <= Q /\ &0 <= Q - D
        ==> abs((t * (&6 * Q - &4 * D) - &4 * t pow 2 * Q * (Q - D)) *
                exp(--(t * Q)))
            <= ((&6 * t2 + &4 * t2 pow 2) * exp(t2 / &2 * abs D)) *
               (&1 + &2 * Q - D) pow 2 *
               exp(--(t1 / &2 * (&2 * Q - D)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = Q - D` THEN
  SUBGOAL_THEN `D = Q - P` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x * e <= (c * u) * e1 * e2 ==> x * e <= (c * e1) * u * e2`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_ABS_POS; REAL_EXP_POS_LE] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `&0 <= t * (&2 * Q + &4 * P) /\
      t * (&2 * Q + &4 * P) <= t2 * &6 * (&1 + Q + P) pow 2 /\
      &0 <= t pow 2 * Q * P /\
      t pow 2 * Q * P <= t2 pow 2 * (&1 + Q + P) pow 2`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL2 THEN
        MP_TAC(SPEC `Q + P:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2];
        MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
          ASM_SMT_TAC[REAL_LE_POW_2]]];
      REAL_ARITH_TAC];
    REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`t1:real`; `t:real`; `Q + P:real`] REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`t:real`; `t2:real`; `abs(Q - P)`] REAL_LE_RMUL) THEN
    MP_TAC(SPECL [`t:real`; `P - Q:real`; `abs(Q - P)`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC]);;

let SG_COEFF_LAPLACIAN_BOUNDED = prove
 (`!W B D t1 t2 k.
        (!q. norm(W q) <= B) /\ &0 < t1 /\ t1 <= t2 /\
        compact k /\ k SUBSET upper_halfplane
        ==> ?M. !t z. t1 <= t /\ t <= t2 /\ z IN k
                      ==> norm(hyperbolic_laplacian (&0) (sg_coeff W D t) z)
                          <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:complex->bool`; `t1 / &2`; `2`] KM_GAUSS_BOUND_COMPACT) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real`
   (X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]; ALL_TAC] THEN
  ABBREV_TAC
   `C1 = (&6 * t2 + &4 * t2 pow 2) * exp(t2 / &2 * abs(real_of_int D))` THEN
  SUBGOAL_THEN `&0 <= C1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  EXISTS_TAC
   `(B * C1 * K) * (&2 + &2 / c) * (&2 + &2 / c) * (&2 + &2 / c)` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t /\ z IN upper_halfplane` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM SET_TAC[]]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL KMH_SG_COEFF_LAPLACIAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  MP_TAC(ISPECL
   [`\q. (W:int#int#int->complex) q *
         Cx((t * (&6 * form_qz q z - &4 * real_of_int(form_disc q)) -
             &4 * t pow 2 * form_qz q z *
             (form_qz q z - real_of_int(form_disc q))) *
            exp(--(t * form_qz q z)))`;
    `{q:int#int#int | form_disc q = D}`; `B * C1 * K`;
    `c:real`; `c:real`; `c:real`; `&0`; `\i:int. &0`;
    `\(i:int) (j:int). &0`] FAMILY_SUMMABLE_GAUSSIAN_INT_TRIPLES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; IN_ELIM_THM; REAL_ADD_RID;
               GSYM REAL_ADD_LDISTRIB] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c':int`] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x * y <= B * (C1 * (K * e)) ==> x * y <= (B * C1 * K) * e`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
  TRANS_TAC REAL_LE_TRANS `C1 * (&1 + &2 * form_qz (a,b,c') z - real_of_int D)
    pow 2 * exp(--(t1 / &2 * (&2 * form_qz (a,b,c') z - real_of_int D)))` THEN
  ASM_SMT_TAC[KMH_LAPLACIAN_TERM_BOUND; KMS_FORM_QZ_POS; IN_UPPER_HALFPLANE;
    REAL_LE_LMUL]);;

let KMH_OPEN_POSITIVE = prove
 (`open {u:real^1 | &0 < drop u}`,
  REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

let KMH_KMDOT_NORMALLY_SUMMABLE = prove
 (`!W B D z.
        (!q. norm(W q) <= B) /\ z IN upper_halfplane
        ==> normally_summable {q | form_disc q = D} {u:real^1 | &0 < drop u}
              (\q u. W q *
                     Cx(((form_qz q z - real_of_int(form_disc q)) / pi -
                         form_qz q z *
                         (drop u / pi *
                          (form_qz q z - real_of_int(form_disc q)) -
                          inv(&2 * pi))) *
                        exp(--(drop u * form_qz q z))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC KM_NORMALLY_SUMMABLE THEN
  MAP_EVERY EXISTS_TAC [`\u:real^1. z:complex`; `\u:real^1. drop u / &2`;
    `\u:real^1. B * (&6 + &4 * drop u) / (&4 * pi) * exp(drop u / &2 *
    abs(real_of_int D))`; `2`] THEN ASM_REWRITE_TAC[CONTINUOUS_ON_CONST;
      IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [KMS_LIFT_CONTINUOUS_TAC THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    REAL_ARITH_TAC;
    KMS_LIFT_CONTINUOUS_TAC THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:int#int#int`; `u:real^1`] THEN STRIP_TAC THEN
  ABBREV_TAC `t = drop u` THEN
  ASM_SIMP_TAC[KMH_HEAT_TERM; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [REAL_ABS_MUL] THEN
  SUBGOAL_THEN `&0 <= inv(&4 * pi * t)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_POS; PI_POS_LE;
                 REAL_LE_INV_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  SUBGOAL_THEN
   `(B * (&6 + &4 * t) / (&4 * pi) * exp(t / &2 * abs(real_of_int D))) *
    (&1 + &2 * form_qz q z - real_of_int D) pow 2 *
    exp(--(t / &2 * (&2 * form_qz q z - real_of_int D))) =
    B * inv(&4 * pi * t) *
    ((&6 * t + &4 * t pow 2) * exp(t / &2 * abs(real_of_int D))) *
    (&1 + &2 * form_qz q z - real_of_int D) pow 2 *
    exp(--(t / &2 * (&2 * form_qz q z - real_of_int D)))`
  SUBST1_TAC THENL
   [MP_TAC PI_POS THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE; REAL_LE_MUL; KMH_LAPLACIAN_TERM_BOUND;
    KMS_FORM_QZ_POS;
    IN_UPPER_HALFPLANE]);;

let KM_HEAT = prove
 (`!W B D t z.
        (!q. norm(W q) <= B) /\ &0 < t /\ z IN upper_halfplane
        ==> ((\u. km_coeff W D (drop u) z) has_vector_derivative
             Cx(inv(&4 * pi * t)) *
             hyperbolic_laplacian (&0) (sg_coeff W D t) z)
            (at(lift t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(inv(&4 * pi * t)) * hyperbolic_laplacian (&0) (sg_coeff W D t) z =
    family_sum {q | form_disc q = D}
      (\q. W q *
           Cx(((form_qz q z - real_of_int(form_disc q)) / pi -
               form_qz q z *
               (t / pi * (form_qz q z - real_of_int(form_disc q)) -
                inv(&2 * pi))) *
              exp(--(t * form_qz q z))))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MP_TAC(SPEC_ALL KMH_SG_COEFF_LAPLACIAN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(inv(&4 * pi * t))` o
      MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
    ASM_SIMP_TAC[KMH_HEAT_TERM] THEN REWRITE_TAC[CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[km_coeff] THEN
  MP_TAC(ISPECL
   [`\(q:int#int#int) (u:real^1). W q * Cx(km_schwartz (drop u) q z)`;
    `\(q:int#int#int) (u:real^1).
         W q *
         Cx(((form_qz q z - real_of_int(form_disc q)) / pi -
             form_qz q z *
             (drop u / pi * (form_qz q z - real_of_int(form_disc q)) -
              inv(&2 * pi))) *
            exp(--(drop u * form_qz q z)))`;
    `{q:int#int#int | form_disc q = D}`; `{u:real^1 | &0 < drop u}`;
    `lift t`] FAMILY_SUM_HAS_VECTOR_DERIVATIVE) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[KMH_OPEN_POSITIVE; IN_ELIM_THM; LIFT_DROP] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\t. km_schwartz t q z`;
      `((form_qz q z - real_of_int(form_disc q)) / pi -
        form_qz q z *
        (drop u / pi * (form_qz q z - real_of_int(form_disc q)) -
         inv(&2 * pi))) *
       exp(--(drop u * form_qz q z))`;
      `(W:int#int#int->complex) q`; `drop u`]
     KMH_HAS_VECTOR_DERIVATIVE_CX) THEN
    REWRITE_TAC[KMH_KM_SCHWARTZ_DT; LIFT_DROP];
    ASM_MESON_TAC[KMH_KMDOT_NORMALLY_SUMMABLE];
    ASM_MESON_TAC[KM_COEFF_SUMMABLE]]);;
