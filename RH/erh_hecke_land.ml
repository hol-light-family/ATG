(* ========================================================================= *)
(* L(om,1) is not 0 for every nontrivial finite-order Hecke character om     *)
(* of every number field (the nontrivial case of ERH_HECKE_L_ORDER_ONE),     *)
(* by Landau positivity on the cycle product.                                *)
(*                                                                           *)
(* Exported theorems (for ERH_HECKE_L_ORDER_ONE of                           *)
(* RH/erh_hecke_theory.ml):                                                  *)
(*   ERH_HECKE_LAND_ONE_NONZERO: for number_field k, a finite-order Hecke    *)
(*     character om that is not trivial and a finite set S of finite         *)
(*     places, erh_hecke_l k om S is analytic at 1 and not 0 there.          *)
(*   ERH_HECKE_LAND_ORDER_ONE: under the same hypotheses the order of        *)
(*     erh_hecke_l k om S at 1 is 0 (the else branch of                      *)
(*     ERH_HECKE_L_ORDER_ONE).                                               *)
(* Reusable internal results: ERH_HECKE_LAND_LANDAU (an entire function      *)
(* whose restriction to the ray is in the cone has Re F(2) <= Re F(0), F(0)  *)
(* real), ERH_HECKE_LAND_MAIN and ERH_HECKE_LAND_ONE_NONZERO_COND (the       *)
(* nonvanishing from the two continuation hypotheses H1, H2 below).          *)
(*                                                                           *)
(* Internal definitions.                                                     *)
(*  - erh_hecke_land_ndiff hs f: the iterated negative forward difference    *)
(*    (-D_h1)...(-D_hm) f for the list hs of steps, where                    *)
(*    (-D_h) f x = f x - f(x + h).                                           *)
(*  - erh_hecke_land_cone f (f:real->complex): every iterated negative       *)
(*    difference with nonnegative steps is real and nonnegative at every     *)
(*    x > 1.                                                                 *)
(*                                                                           *)
(* Proofs.                                                                   *)
(*  - The cone. erh_hecke_land_cone is closed under pointwise limits along   *)
(*    any proper net (ERH_HECKE_LAND_CONE_LIMIT), sums, products,            *)
(*    nonnegative multiples, shifts and negative differences by              *)
(*    definition, and contains the terms exp(-a x), a >= 0                   *)
(*    (ERH_HECKE_LAND_CONE_EXP); this is all that Landau positivity uses.    *)
(*  - Landau positivity: the negative derivative is the sequential limit     *)
(*    of the n (F x - F(x + 1/n)); the Taylor expansion at 2                 *)
(*    (HOLOMORPHIC_POWER_SERIES) then gives Re F(0) >= Re F(2)               *)
(*    (ERH_HECKE_LAND_LANDAU).                                               *)
(*  - The local factor, by the logarithmic series:                           *)
(*    prod_(i<n) (1 - z^i y)^-1 = cexp(sum_k (y^k / k) S_k) with             *)
(*    S_k = sum_(i<n) z^(i k) equal to n or 0 (ERH_HECKE_LAND_LOCAL).        *)
(*  - The cycle product is prod_(i<n) L(om^i,S) with n the exact order of    *)
(*    om (ERH_HECKE_LAND_ORDER) and S the ramified places plus one place     *)
(*    above 2; L(om^i,S) is the L-function of om^i for the empty set times   *)
(*    the Euler factors of S (ERH_HECKE_IS_L_EXCISE).                        *)
(*  - Assuming L(om,1) = 0, an explicit entire E equal to the cycle          *)
(*    product off 1 is built from the simple-pole removal of L(1)            *)
(*    (ERH_HECKE_MERO_SIMPLE_POLE_REMOVE) and the removable zero of L(om) at *)
(*    1 (POLE_THEOREM_OPEN); E(0) = 0 by the Euler factor of the trivial     *)
(*    character at the place above 2, E(2) is not 0 (ERH_HECKE_IS_L_NONZERO) *)
(*    and real nonnegative, contradicting ERH_HECKE_LAND_LANDAU.             *)
(*  - The continuations are used only through two hypotheses: H1 (every      *)
(*    nontrivial finite-order character has an entire L-function,            *)
(*    ERH_TATE_EULER_L_NONTRIVIAL of RH/erh_tate_euler.ml) and H2 (the       *)
(*    trivial character has an L-function of order -1 at 1,                  *)
(*    ERH_TATE_POLAR_L_EXISTS of RH/erh_tate_polar.ml).                      *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_hecke_l.ml";;
needs "RH/erh_tate_euler.ml";;
needs "RH/erh_tate_polar.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cone on the ray (1,oo): iterated differences (internal).              *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_land_ndiff = define
 `(!f:real->complex. erh_hecke_land_ndiff [] f = f) /\
  (!h t (f:real->complex). erh_hecke_land_ndiff (CONS h t) f =
        erh_hecke_land_ndiff t (\x. f x - f(x + h)))`;;

let erh_hecke_land_cone = new_definition
 `erh_hecke_land_cone (f:real->complex) <=>
        !hs x. ALL (\h. &0 <= h) hs /\ &1 < x
               ==> real(erh_hecke_land_ndiff hs f x) /\
                   &0 <= Re(erh_hecke_land_ndiff hs f x)`;;

let ERH_HECKE_LAND_NDIFF_ADD = prove
 (`!hs (f:real->complex) g.
        erh_hecke_land_ndiff hs (\x. f x + g x) =
        (\x. erh_hecke_land_ndiff hs f x + erh_hecke_land_ndiff hs g x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[erh_hecke_land_ndiff] THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_RING `(a + b) - (c + d):complex = (a - c) + (b - d)`]);;

let ERH_HECKE_LAND_NDIFF_CMUL = prove
 (`!hs c (f:real->complex).
        erh_hecke_land_ndiff hs (\x. c * f x) =
        (\x. c * erh_hecke_land_ndiff hs f x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[erh_hecke_land_ndiff] THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_RING `c * a - c * b:complex = c * (a - b)`]);;

let ERH_HECKE_LAND_NDIFF_CONST = prove
 (`!hs (c:complex).
        erh_hecke_land_ndiff hs (\x:real. c) =
        (\x. if hs = [] then c else Cx(&0))`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[erh_hecke_land_ndiff; COMPLEX_SUB_REFL; NOT_CONS_NIL; COND_ID]);;

let ERH_HECKE_LAND_NDIFF_SHIFT = prove
 (`!hs (f:real->complex) a.
        erh_hecke_land_ndiff hs (\x. f(x + a)) =
        (\x. erh_hecke_land_ndiff hs f (x + a))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[erh_hecke_land_ndiff] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`\y. (f:real->complex) y - f(y + h)`; `a:real`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[]);;

let ERH_HECKE_LAND_NDIFF_LIM = prove
 (`!hs net (f:B->real->complex) g x.
        ALL (\h. &0 <= h) hs /\
        (!y. x <= y ==> ((\a. f a y) --> g y) net)
        ==> ((\a. erh_hecke_land_ndiff hs (f a) x) -->
             erh_hecke_land_ndiff hs g x) net`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[erh_hecke_land_ndiff; ALL] THENL
   [MESON_TAC[REAL_LE_REFL];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`net:B net`; `\a y. (f:B->real->complex) a y - f a (y + h)`;
      `\y. (g:real->complex) y - g(y + h)`; `x:real`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_SUB THEN ASM_SMT_TAC[]]);;

let ERH_HECKE_LAND_RNN_ADD = prove
 (`!z w. (real z /\ &0 <= Re z) /\ (real w /\ &0 <= Re w)
         ==> real(z + w) /\ &0 <= Re(z + w)`,
  SIMP_TAC[REAL_ADD; RE_ADD; REAL_LE_ADD]);;

let ERH_HECKE_LAND_RNN_MUL = prove
 (`!z w. (real z /\ &0 <= Re z) /\ (real w /\ &0 <= Re w)
         ==> real(z * w) /\ &0 <= Re(z * w)`,
  ASM_SMT_TAC[real; complex_mul; RE; IM; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Closure of the cone: limits, sums, products, shifts, differences.         *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_LAND_CONE_LIMIT = prove
 (`!net (f:B->real->complex) g.
        ~trivial_limit net /\
        eventually (\a. erh_hecke_land_cone (f a)) net /\
        (!x. &1 < x ==> ((\a. f a x) --> g x) net)
        ==> erh_hecke_land_cone g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[erh_hecke_land_cone] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`net:B net`;
                 `\a. erh_hecke_land_ndiff hs ((f:B->real->complex) a) x`;
                 `{z | real z /\ &0 <= Re z}`; `erh_hecke_land_ndiff hs g x`]
    LIM_IN_CLOSED_SET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE `{z:complex | P z /\ Q z} = {z | P z} INTER {z | Q z}`] THEN
    MATCH_MP_TAC CLOSED_INTER THEN REWRITE_TAC[CLOSED_REAL_SET; GSYM real_ge;
      CLOSED_HALFSPACE_RE_GE];
    ASM_SMT_TAC[EVENTUALLY_MONO; erh_hecke_land_cone];
    ASM_SMT_TAC[ERH_HECKE_LAND_NDIFF_LIM]]);;

let ERH_HECKE_LAND_CONE_EQ = prove
 (`!f g. erh_hecke_land_cone f /\ (!x. &1 < x ==> g x = f x)
         ==> erh_hecke_land_cone g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sequentially`; `\n:num. (f:real->complex)`; `g:real->complex`]
    ERH_HECKE_LAND_CONE_LIMIT) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_TRUE; LIM_CONST]);;

let ERH_HECKE_LAND_CONE_CONST = prove
 (`!c. &0 <= c ==> erh_hecke_land_cone (\x. Cx c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[erh_hecke_land_cone; ERH_HECKE_LAND_NDIFF_CONST] THEN
  ASM_SMT_TAC[REAL_CX; RE_CX]);;

let ERH_HECKE_LAND_CONE_ADD = prove
 (`!f g. erh_hecke_land_cone f /\ erh_hecke_land_cone g
         ==> erh_hecke_land_cone (\x. f x + g x)`,
  ASM_SIMP_TAC[erh_hecke_land_cone; ERH_HECKE_LAND_NDIFF_ADD; ERH_HECKE_LAND_RNN_ADD]);;

let ERH_HECKE_LAND_CONE_CMUL = prove
 (`!c f. &0 <= c /\ erh_hecke_land_cone f
         ==> erh_hecke_land_cone (\x. Cx c * f x)`,
  REWRITE_TAC[erh_hecke_land_cone; ERH_HECKE_LAND_NDIFF_CMUL] THEN
  ASM_SMT_TAC[ERH_HECKE_LAND_RNN_MUL; REAL_CX; RE_CX]);;

let ERH_HECKE_LAND_CONE_SHIFT = prove
 (`!f a. &0 <= a /\ erh_hecke_land_cone f
         ==> erh_hecke_land_cone (\x. f(x + a))`,
  REWRITE_TAC[erh_hecke_land_cone; ERH_HECKE_LAND_NDIFF_SHIFT] THEN
  ASM_SMT_TAC[]);;

let ERH_HECKE_LAND_CONE_DIFF = prove
 (`!f h. &0 <= h /\ erh_hecke_land_cone f
         ==> erh_hecke_land_cone (\x. f x - f(x + h))`,
  REWRITE_TAC[erh_hecke_land_cone] THEN ASM_SMT_TAC[erh_hecke_land_ndiff; ALL]);;

let ERH_HECKE_LAND_CONE_MUL = prove
 (`!f g. erh_hecke_land_cone f /\ erh_hecke_land_cone g
         ==> erh_hecke_land_cone (\x. f x * g x)`,
  SUBGOAL_THEN
   `!hs (f:real->complex) g x.
        erh_hecke_land_cone f /\ erh_hecke_land_cone g /\
        ALL (\h. &0 <= h) hs /\ &1 < x
        ==> real(erh_hecke_land_ndiff hs (\x. f x * g x) x) /\
            &0 <= Re(erh_hecke_land_ndiff hs (\x. f x * g x) x)`
   (fun th -> REPEAT GEN_TAC THEN STRIP_TAC THEN
              GEN_REWRITE_TAC I [erh_hecke_land_cone] THEN
              REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC th THEN
              ASM_REWRITE_TAC[]) THEN
  LIST_INDUCT_TAC THENL
   [ASM_SMT_TAC[erh_hecke_land_ndiff; erh_hecke_land_cone; ERH_HECKE_LAND_RNN_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[ALL; erh_hecke_land_ndiff] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. (f:real->complex) x * g x - f(x + h) * g(x + h)) =
    (\x. (\x. f x - f(x + h)) x * (\x. g(x + h)) x +
         f x * (\x. g x - g(x + h)) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_HECKE_LAND_NDIFF_ADD; ERH_HECKE_LAND_RNN_ADD; ERH_HECKE_LAND_CONE_DIFF;
    ERH_HECKE_LAND_CONE_SHIFT]);;

let ERH_HECKE_LAND_CONE_CPRODUCT = prove
 (`!s (f:B->real->complex).
        FINITE s /\ (!i. i IN s ==> erh_hecke_land_cone (f i))
        ==> erh_hecke_land_cone (\y. cproduct s (\i. f i y))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; IN_INSERT] THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC ERH_HECKE_LAND_CONE_CONST THEN REWRITE_TAC[REAL_POS];
    ASM_SMT_TAC[ERH_HECKE_LAND_CONE_MUL]]);;

let ERH_HECKE_LAND_CONE_VSUM = prove
 (`!s (f:B->real->complex).
        FINITE s /\ (!i. i IN s ==> erh_hecke_land_cone (f i))
        ==> erh_hecke_land_cone (\y. vsum s (\i. f i y))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; IN_INSERT; COMPLEX_VEC_0] THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC ERH_HECKE_LAND_CONE_CONST THEN REWRITE_TAC[REAL_LE_REFL];
    ASM_SMT_TAC[ERH_HECKE_LAND_CONE_ADD]]);;

let ERH_HECKE_LAND_CONE_POW = prove
 (`!f n. erh_hecke_land_cone f ==> erh_hecke_land_cone (\x. f x pow n)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow; ERH_HECKE_LAND_CONE_CONST; REAL_POS;
    ERH_HECKE_LAND_CONE_MUL]);;

let ERH_HECKE_LAND_CONE_EXP = prove
 (`!a. &0 <= a ==> erh_hecke_land_cone (\x. Cx(exp(--(a * x))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!hs c x. &0 <= c /\ ALL (\h. &0 <= h) hs
             ==> real(erh_hecke_land_ndiff hs (\x. Cx(c * exp(--(a * x)))) x) /\
                 &0 <= Re(erh_hecke_land_ndiff hs (\x. Cx(c * exp(--(a * x)))) x)`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[erh_hecke_land_ndiff; ALL] THENL
     [SIMP_TAC[REAL_CX; RE_CX; REAL_LE_MUL; REAL_EXP_POS_LE]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x. Cx(c * exp(--(a * x))) - Cx(c * exp(--(a * (x + h))))) =
      (\x. Cx((c * (&1 - exp(--(a * h)))) * exp(--(a * x))))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[CX_SUB; REAL_ADD_LDISTRIB; REAL_NEG_ADD; REAL_EXP_ADD];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_SUB_LE; REAL_EXP_0; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  REWRITE_TAC[erh_hecke_land_cone] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`hs:real list`; `&1`; `x:real`]) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_POS]);;

let ERH_HECKE_LAND_CONE_CEXP = prove
 (`!f. erh_hecke_land_cone f ==> erh_hecke_land_cone (\x. cexp(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sequentially`;
                 `\n x. vsum(0..n) (\j. (f:real->complex) x pow j /
                                        Cx(&(FACT j)))`;
                 `\x. cexp((f:real->complex) x)`] ERH_HECKE_LAND_CONE_LIMIT) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\x. vsum(0..n) (\j. (f:real->complex) x pow j / Cx(&(FACT j)))) =
      (\x. vsum(0..n) (\j. (\j x. Cx(inv(&(FACT j))) * f x pow j) j x))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; complex_div; CX_INV; COMPLEX_MUL_SYM];
      ALL_TAC] THEN
    MATCH_MP_TAC ERH_HECKE_LAND_CONE_VSUM THEN ASM_SMT_TAC[FINITE_NUMSEG; ERH_HECKE_LAND_CONE_CMUL;
      ERH_HECKE_LAND_CONE_POW; REAL_LE_INV_EQ];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC `(f:real->complex) x` CEXP_CONVERGES) THEN
    REWRITE_TAC[sums; FROM_0; INTER_UNIV]]);;

let ERH_HECKE_LAND_CONE_SERIES = prove
 (`!a (r:num->real) G.
        &0 <= a /\ (!k. &0 <= r k) /\
        (!x. &1 < x
             ==> ((\k. Cx(r k) * Cx(exp(--((a * &k) * x)))) sums G x) (from 1))
        ==> erh_hecke_land_cone G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sequentially`;
                 `\n x. vsum(from 1 INTER (0..n))
                         (\k. Cx((r:num->real) k) * Cx(exp(--((a * &k) * x))))`;
                 `G:real->complex`] ERH_HECKE_LAND_CONE_LIMIT) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC ERH_HECKE_LAND_CONE_VSUM THEN
    SIMP_TAC[FINITE_INTER; FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ERH_HECKE_LAND_CONE_CMUL THEN ASM_SMT_TAC[ERH_HECKE_LAND_CONE_EXP; REAL_LE_MUL];
    ASM_SIMP_TAC[GSYM sums]]);;

(* ------------------------------------------------------------------------- *)
(* Negative derivatives and Landau positivity.                               *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_LAND_CONE_DERIV = prove
 (`!Fh. Fh holomorphic_on (:complex) /\ erh_hecke_land_cone (\x. Fh(Cx x))
       ==> erh_hecke_land_cone (\x. --(complex_derivative Fh (Cx x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sequentially`;
                 `\n x. Cx(&n + &1) *
                        ((Fh:complex->complex)(Cx x) - Fh(Cx(x + inv(&n + &1))))`;
                 `\x. --(complex_derivative (Fh:complex->complex) (Cx x))`]
    ERH_HECKE_LAND_CONE_LIMIT) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC ERH_HECKE_LAND_CONE_CMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[ERH_HECKE_LAND_CONE_DIFF; REAL_LE_INV_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(Fh:complex->complex) complex_differentiable at (Cx x)`
  MP_TAC THENL
   [ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
              HAS_COMPLEX_DERIVATIVE_AT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`sequentially`; `\n. Cx(x + inv(&n + &1))`;
                 `\w. ((Fh:complex->complex) w - Fh(Cx x)) / (w - Cx x)`;
                 `Cx x`; `complex_derivative (Fh:complex->complex) (Cx x)`]
    LIM_COMPOSE_AT) THEN
  ASM_REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `Cx(&1)` LIM_INV_N_OFFSET) THEN
      REWRITE_TAC[GSYM CX_ADD; GSYM CX_INV] THEN
      MP_TAC(ISPECL [`sequentially`; `Cx x`] LIM_CONST) THEN
      REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP LIM_ADD) THEN
      REWRITE_TAC[GSYM CX_ADD; REAL_ADD_RID];
      ASM_SMT_TAC[ALWAYS_EVENTUALLY; CX_INJ; REAL_INV_EQ_0]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LIM_NEG) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[GSYM CX_SUB; REAL_ARITH `(x + i) - x:real = i`; complex_div;
              GSYM CX_INV; REAL_INV_INV] THEN
  CONV_TAC COMPLEX_RING);;

let ERH_HECKE_LAND_CONE_HIGHER = prove
 (`!Fh n. Fh holomorphic_on (:complex) /\ erh_hecke_land_cone (\x. Fh(Cx x))
         ==> erh_hecke_land_cone
               (\x. Cx(--(&1) pow n) * higher_complex_derivative n Fh (Cx x))`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[higher_complex_derivative; real_pow; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(SPEC `\w. Cx(--(&1) pow n) *
                   higher_complex_derivative n (Fh:complex->complex) w`
    ERH_HECKE_LAND_CONE_DERIV) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; ETA_AX;
      HOLOMORPHIC_HIGHER_COMPLEX_DERIVATIVE; OPEN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] ERH_HECKE_LAND_CONE_EQ) THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `higher_complex_derivative n (Fh:complex->complex)
      complex_differentiable at (Cx x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV;
      HOLOMORPHIC_HIGHER_COMPLEX_DERIVATIVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`higher_complex_derivative n (Fh:complex->complex)`;
                 `Cx(--(&1) pow n)`; `Cx x`] COMPLEX_DERIVATIVE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[higher_complex_derivative; real_pow; CX_MUL; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let ERH_HECKE_LAND_LANDAU = prove
 (`!Fh. Fh holomorphic_on (:complex) /\ erh_hecke_land_cone (\x. Fh(Cx x))
       ==> real(Fh(Cx(&0))) /\ Re(Fh(Cx(&2))) <= Re(Fh(Cx(&0)))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Fh:complex->complex`; `Cx(&2)`; `Cx(&0)`; `&3`]
    HOLOMORPHIC_POWER_SERIES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; IN_BALL; dist; COMPLEX_SUB_RZERO;
     COMPLEX_NORM_CX];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = \n. higher_complex_derivative n (Fh:complex->complex) (Cx(&2)) /
            Cx(&(FACT n)) * (Cx(&0) - Cx(&2)) pow n` THEN
  REWRITE_TAC[sums; FROM_0; INTER_UNIV] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. real((t:num->complex) n) /\ &0 <= Re(t n)` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN EXPAND_TAC "t" THEN
    SUBGOAL_THEN
     `higher_complex_derivative n (Fh:complex->complex) (Cx(&2)) /
      Cx(&(FACT n)) * (Cx(&0) - Cx(&2)) pow n =
      (Cx(--(&1) pow n) * higher_complex_derivative n Fh (Cx(&2))) *
      Cx(&2 pow n / &(FACT n))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(Cx(&0) - Cx(&2)) pow n = Cx(--(&1) pow n) * Cx(&2 pow n)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[CX_SUB; CX_POW; CX_MUL; REAL_POW_MUL];
        ALL_TAC] THEN
      REWRITE_TAC[CX_DIV] THEN
      MP_TAC(SPEC `n:num` FACT_NZ) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC ERH_HECKE_LAND_RNN_MUL THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL ERH_HECKE_LAND_CONE_HIGHER) THEN
      ASM_SMT_TAC[erh_hecke_land_cone; ALL; erh_hecke_land_ndiff];
      ASM_SMT_TAC[REAL_CX; RE_CX; REAL_LE_DIV; REAL_POW_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:num->complex) 0 = Fh(Cx(&2))` ASSUME_TAC THENL
   [ASM_SMT_TAC[higher_complex_derivative; complex_pow; COMPLEX_DIV_1; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sequentially`; `\N. vsum(0..N) (t:num->complex)`;
                 `{z | real z /\ Re(Fh(Cx(&2))) <= Re z}`; `Fh(Cx(&0)):complex`]
    LIM_IN_CLOSED_SET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE `{z:complex | P z /\ Q z} = {z | P z} INTER {z | Q z}`] THEN
    MATCH_MP_TAC CLOSED_INTER THEN REWRITE_TAC[CLOSED_REAL_SET; GSYM real_ge;
      CLOSED_HALFSPACE_RE_GE];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
    ASM_SMT_TAC[REAL_VSUM; FINITE_NUMSEG; RE_VSUM; SUM_CLAUSES_LEFT; SUM_POS_LE_NUMSEG]]);;

(* ------------------------------------------------------------------------- *)
(* The local factor prod_i (1 - z^i y)^-1 as an exponential.                 *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_LAND_LOG_SERIES = prove
 (`!w. norm w < &1
       ==> ((\k. w pow k / Cx(&k)) sums --clog(Cx(&1) - w)) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `--w:complex` CLOG_CONVERGES) THEN
  ASM_REWRITE_TAC[NORM_NEG] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SERIES_NEG) THEN
  REWRITE_TAC[GSYM complex_sub] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_POW_NEG; COMPLEX_POW_ONE; EVEN_ADD;
    ARITH_EVEN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let ERH_HECKE_LAND_INV_CEXP = prove
 (`!u. ~(u = Cx(&0)) ==> inv u = cexp(--clog u)`,
  SIMP_TAC[CEXP_NEG; CEXP_CLOG]);;

let ERH_HECKE_LAND_ROOT_SUM = prove
 (`!z n k. 1 <= n /\ z pow n = Cx(&1)
           ==> vsum(0..n-1) (\i. (z pow k) pow i) =
               Cx(if z pow k = Cx(&1) then &n else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VSUM_GP; ARITH_RULE `~(n - 1 < 0)`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> SUC(n - 1) = n`] THEN
    SUBGOAL_THEN `((z:complex) pow k) pow n = Cx(&1)` SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE];
      REWRITE_TAC[complex_pow; COMPLEX_SUB_REFL; complex_div;
                  COMPLEX_MUL_LZERO]]]);;

let ERH_HECKE_LAND_LOCAL_TERM = prove
 (`!z n k y. 1 <= n /\ z pow n = Cx(&1)
             ==> vsum(0..n-1) (\i. (z pow i * Cx y) pow k / Cx(&k)) =
                 Cx((if z pow k = Cx(&1) then &n else &0) / &k) * Cx(y pow k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (z pow i * Cx y) pow k / Cx(&k) =
        ((z:complex) pow k) pow i * (Cx(y pow k) / Cx(&k))`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[COMPLEX_POW_MUL; CX_POW; COMPLEX_POW_POW; complex_div; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG; ERH_HECKE_LAND_ROOT_SUM; CX_DIV; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let ERH_HECKE_LAND_LOCAL = prove
 (`!z n a. 1 <= n /\ z pow n = Cx(&1) /\ &0 < a
           ==> erh_hecke_land_cone
                 (\x. cproduct(0..n-1)
                        (\i. inv(Cx(&1) - z pow i * Cx(exp(--(a * x))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm(z:complex) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_POW_EQ_1; REAL_ABS_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x i. &0 < x ==> norm((z:complex) pow i * Cx(exp(--(a * x)))) < &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_ONE;
                    REAL_MUL_LID; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
    ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LT; REAL_LT_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \x. vsum(0..n-1)
              (\i. --clog(Cx(&1) - (z:complex) pow i * Cx(exp(--(a * x)))))` THEN
  MATCH_MP_TAC ERH_HECKE_LAND_CONE_EQ THEN
  EXISTS_TAC `\x. cexp((G:real->complex) x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_LAND_CONE_CEXP THEN
    MATCH_MP_TAC ERH_HECKE_LAND_CONE_SERIES THEN
    MAP_EVERY EXISTS_TAC
     [`a:real`; `\k. (if (z:complex) pow k = Cx(&1) then &n else &0) / &k`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV];
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN EXPAND_TAC "G" THEN
    MP_TAC(ISPECL
     [`\i k. ((z:complex) pow i * Cx(exp(--(a * x)))) pow k / Cx(&k)`;
      `\i. --clog(Cx(&1) - (z:complex) pow i * Cx(exp(--(a * x))))`;
      `from 1`; `0..n-1`] SERIES_VSUM_FINITE) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[ERH_HECKE_LAND_LOG_SERIES];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[ERH_HECKE_LAND_LOCAL_TERM] THEN
    ASM_SMT_TAC[REAL_EXP_N];
    ALL_TAC] THEN
  ASM_SMT_TAC[CEXP_VSUM; FINITE_NUMSEG; CPRODUCT_EQ; ERH_HECKE_LAND_INV_CEXP; COMPLEX_SUB_0;
    COMPLEX_NORM_CX]);;

(* ------------------------------------------------------------------------- *)
(* Hecke characters: the order, Euler values, local factors.                 *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_LAND_ORDER = prove
 (`!(k:A ring) om.
        finite_order_hecke_character k om /\ ~erh_hecke_trivial k om
        ==> ?n. 2 <= n /\
                (!x. ring_unit (adele_ring k) x ==> om x pow n = Cx(&1)) /\
                (!i. 0 < i /\ i < n ==> ~erh_hecke_trivial k (\x. om x pow i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_order_hecke_character; UNIT_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?n. 0 < n /\ !x. ring_unit (adele_ring (k:A ring)) x ==> om x pow n = Cx(&1)`
  MP_TAC THENL
   [EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[LE_1]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min")) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `0 < m /\ ~(m = 1) ==> 2 <= m`) THEN
    ASM_SMT_TAC[erh_hecke_trivial; COMPLEX_POW_1];
    ASM_SMT_TAC[erh_hecke_trivial]]);;

let ERH_HECKE_LAND_EULER_ROOT = prove
 (`!(k:A ring) om P n.
        number_field k /\ P IN tr_arith_fin_place k /\
        hecke_unramified_at k om P /\
        (!x. ring_unit (adele_ring k) x ==> om x pow n = Cx(&1))
        ==> erh_hecke_euler k om P pow n = Cx(&1)`,
  ASM_SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM; erh_hecke_euler; HCA_UNIFORMIZER_IDELE_VALUATION]);;

let ERH_HECKE_LAND_INV_CPOW = prove
 (`!N x. 2 <= N ==> inv(Cx(&N) cpow Cx x) = Cx(exp(--(log(&N) * x)))`,
  ASM_SMT_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX; CX_INV; REAL_EXP_NEG]);;

let ERH_HECKE_LAND_LOCAL_HECKE = prove
 (`!(k:A ring) om P n.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ hecke_unramified_at k om P /\ 1 <= n /\
        (!x. ring_unit (adele_ring k) x ==> om x pow n = Cx(&1))
        ==> erh_hecke_land_cone
              (\x. cproduct(0..n-1)
                     (\i. inv(erh_hecke_euler_den k (\y. om y pow i) P (Cx x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`erh_hecke_euler (k:A ring) om P`; `n:num`;
                 `log(&(ideal_norm (ring_of_integers k) (P:A->bool)))`]
    ERH_HECKE_LAND_LOCAL) THEN
  ASM_SMT_TAC[ERH_HECKE_LAND_EULER_ROOT; LOG_POS_LT; ERH_HECKE_IDEAL_NORM_GE_2;
    ERH_HECKE_LAND_CONE_EQ; CPRODUCT_EQ; erh_hecke_euler_den; ERH_HECKE_EULER_POW;
    ERH_HECKE_LAND_INV_CPOW]);;

let ERH_HECKE_LAND_PLACES_UPTO = prove
 (`!(k:A ring) N.
        number_field k
        ==> FINITE {P | P IN tr_arith_fin_place k /\
                        tr_arith_fin_place_res_prime k P <= N}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `UNIONS (IMAGE (\p. tr_arith_p_place (k:A ring) p) (0..N))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE;
      TR_ARITH_FIN_PLACE_FINITE_RES_PRIME];
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG;
                TR_ARITH_MEM_P_PLACES] THEN
    MESON_TAC[LE_0]]);;

let ERH_HECKE_LAND_FAMILY_PRODUCTS_CPRODUCT = prove
 (`!(s:A->bool) (t:num->bool) (f:num->A->complex) z.
        FINITE t /\ (!i. i IN t ==> (f i family_products z i) s)
        ==> ((\P. cproduct t (\i. f i P)) family_products cproduct t z) s`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; IN_INSERT; FAMILY_PRODUCTS_1] THEN
  ASM_SMT_TAC[FAMILY_PRODUCTS_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The cycle product on the ray is in the cone.                              *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_LAND_CYCLE_CONE = prove
 (`!(k:A ring) om n S (f:num->complex->complex).
        number_field k /\ finite_order_hecke_character k om /\ 1 <= n /\
        (!x. ring_unit (adele_ring k) x ==> om x pow n = Cx(&1)) /\
        S SUBSET tr_arith_fin_place k /\
        (!P. P IN tr_arith_fin_place k /\ ~(P IN S)
             ==> hecke_unramified_at k om P) /\
        (!i. i < n ==> erh_hecke_is_l k (\x. om x pow i) S (f i))
        ==> erh_hecke_land_cone (\x. cproduct(0..n-1) (\i. f i (Cx x)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `u = \N. {P | P IN tr_arith_fin_place (k:A ring) /\
                 tr_arith_fin_place_res_prime k P <= N}` THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\N x. cproduct ((u:num->(A->bool)->bool) N)
             (\P. cproduct(0..n-1)
                   (\i. if P IN S then Cx(&1)
                        else inv(erh_hecke_euler_den (k:A ring)
                                   (\y. om y pow i) P (Cx x))))`;
    `\x. cproduct(0..n-1) (\i. (f:num->complex->complex) i (Cx x))`]
    ERH_HECKE_LAND_CONE_LIMIT) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ERH_HECKE_LAND_CONE_CPRODUCT THEN CONJ_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[ERH_HECKE_LAND_PLACES_UPTO]; ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN EXPAND_TAC "u" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(P:A->bool) IN S` THEN ASM_SIMP_TAC[CPRODUCT_1; ERH_HECKE_LAND_CONE_CONST;
      REAL_POS; ERH_HECKE_LAND_LOCAL_HECKE];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC FAMILY_PRODUCTS_SEQUENTIALLY THEN
  EXISTS_TAC `tr_arith_fin_place (k:A ring)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_LAND_FAMILY_PRODUCTS_CPRODUCT THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ASM_SMT_TAC[erh_hecke_is_l; RE_CX];
    ALL_TAC] THEN
  EXPAND_TAC "u" THEN
  ASM_SIMP_TAC[ERH_HECKE_LAND_PLACES_UPTO] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[] THEN ARITH_TAC; MESON_TAC[LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Landau positivity on the cycle product: L(om,1) is not 0, given the       *)
(* continuations (hypotheses H1, H2 below).                                  *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_LAND_FUN_POW_0 = prove
 (`!om:B->complex. (\x. om x pow 0) = (\x. Cx(&1))`,
  REWRITE_TAC[complex_pow]);;

let ERH_HECKE_LAND_FUN_POW_1 = prove
 (`!om:B->complex. (\x. om x pow 1) = om`,
  REWRITE_TAC[COMPLEX_POW_1; ETA_AX]);;

let ERH_HECKE_LAND_CPOW_0 = prove
 (`!N. 2 <= N ==> inv(Cx(&N) cpow Cx(&0)) = Cx(&1)`,
  SIMP_TAC[ERH_HECKE_LAND_INV_CPOW; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0]);;

let ERH_HECKE_LAND_EXISTS_PLACE = prove
 (`!k:A ring. number_field k ==> ?P. P IN tr_arith_fin_place k`,
  ASM_SMT_TAC[TR_ARITH_P_PLACES_NONEMPTY; PRIME_2; TR_ARITH_MEM_P_PLACES]);;

let ERH_HECKE_LAND_MAIN = prove
 (`!(k:A ring) om.
        number_field k /\ finite_order_hecke_character k om /\
        ~erh_hecke_trivial k om /\
        (!chi. finite_order_hecke_character k chi /\ ~erh_hecke_trivial k chi
               ==> ?f. f holomorphic_on (:complex) /\
                       erh_hecke_is_l k chi {} f) /\
        (?f. erh_hecke_is_l k (\x. Cx(&1)) {} f /\
             erh_hecke_mero_order f (Cx(&1)) = --(&1))
        ==> ~(erh_hecke_l k om {} (Cx(&1)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "H1")
     (X_CHOOSE_THEN `f0:complex->complex` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `&1 < Re(Cx(&2))` ASSUME_TAC THENL
   [REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_HECKE_L_EQ) THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` ERH_HECKE_LAND_ORDER)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  (* The L-functions of the powers of om. *)
  SUBGOAL_THEN
   `!i. i < n
        ==> erh_hecke_is_l (k:A ring) (\x. om x pow i) {}
              (erh_hecke_l k (\x. om x pow i) {}) /\
            (0 < i
             ==> erh_hecke_l k (\x. om x pow i) {} holomorphic_on (:complex))`
  (LABEL_TAC "L") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i = 0` THENL
     [ASM_REWRITE_TAC[LT_REFL; ERH_HECKE_LAND_FUN_POW_0]; ALL_TAC] THEN
    ASM_SMT_TAC[ERH_HECKE_L_EQ; ERH_HECKE_FINITE_ORDER_POW];
    ALL_TAC] THEN
  (* The set S: the ramified places and one more place. *)
  MP_TAC(SPEC `k:A ring` ERH_HECKE_LAND_EXISTS_PLACE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `P0:A->bool`) THEN
  ABBREV_TAC
   `S = (P0:A->bool) INSERT
        {P | P IN tr_arith_fin_place k /\ ~hecke_unramified_at k om P}` THEN
  SUBGOAL_THEN
   `FINITE (S:(A->bool)->bool) /\ S SUBSET tr_arith_fin_place k /\ P0 IN S /\
    (!P. P IN tr_arith_fin_place k /\ ~(P IN S)
         ==> hecke_unramified_at k om P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; ERH_HECKE_FINITELY_RAMIFIED;
     finite_order_hecke_character];
    ALL_TAC] THEN
  (* The S-imprimitive L-functions. *)
  SUBGOAL_THEN
   `!i. i < n
        ==> erh_hecke_is_l (k:A ring) (\x. om x pow i) S
              (\s. erh_hecke_l k (\x. om x pow i) {} s *
                   cproduct S (\P. erh_hecke_euler_den k (\x. om x pow i) P s))`
  (LABEL_TAC "LS") THENL
   [ASM_SMT_TAC[ERH_HECKE_IS_L_EXCISE; ERH_HECKE_FINITE_ORDER_POW];
    ALL_TAC] THEN
  (* The cycle product on the ray is in the cone. *)
  USE_THEN "LS" (MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
    (REWRITE_RULE[CONJ_ASSOC] ERH_HECKE_LAND_CYCLE_CONE))) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> 1 <= n`] THEN DISCH_TAC THEN
  (* Suppose L(om,1) = 0. *)
  SUBGOAL_THEN
   `erh_hecke_l (k:A ring) om {} = erh_hecke_l k (\x. om x pow 1) {}`
  SUBST1_TAC THENL [REWRITE_TAC[ERH_HECKE_LAND_FUN_POW_1]; ALL_TAC] THEN
  DISCH_TAC THEN
  (* The pole of the trivial L-function at 1 is removable after (s - 1). *)
  SUBGOAL_THEN `~((f0:complex->complex) (Cx(&2)) = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_IS_L_NONZERO; ERH_HECKE_FINITE_ORDER_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?g0. g0 holomorphic_on (:complex) /\
         !s. ~(s = Cx(&1)) ==> g0 s = (s - Cx(&1)) * f0 s`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f0:complex->complex`; `Cx(&1)`]
      ERH_HECKE_MERO_SIMPLE_POLE_REMOVE) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    ASM_SMT_TAC[erh_hecke_is_l; ERH_HECKE_MERO_NOT_EVENTUALLY_ZERO; CX_INJ];
    ALL_TAC] THEN
  (* The zero of L(om) at 1 divides out. *)
  SUBGOAL_THEN
   `?h1. h1 holomorphic_on (:complex) /\
         !s. ~(s = Cx(&1))
             ==> h1 s = erh_hecke_l (k:A ring) (\x. om x pow 1) {} s /
                        (s - Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\z. if z = Cx(&1)
          then complex_derivative (erh_hecke_l (k:A ring) (\x. om x pow 1) {})
                                  (Cx(&1))
          else erh_hecke_l k (\x. om x pow 1) {} z / (z - Cx(&1)) -
               erh_hecke_l k (\x. om x pow 1) {} (Cx(&1)) / (z - Cx(&1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLE_THEOREM_OPEN THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      CONJ_TAC THENL
       [USE_THEN "L" (MP_TAC o SPEC `1`) THEN
        ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> 1 < n`; ARITH];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        UNDISCH_TAC `~(z = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD];
      ASM_SMT_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO]];
    ALL_TAC] THEN
  (* The entire function E agreeing with the cycle product off 1. *)
  ABBREV_TAC
   `E = \s. g0 s * h1 s *
            cproduct(2..n-1) (\i. erh_hecke_l (k:A ring) (\x. om x pow i) {} s) *
            cproduct(0..n-1)
              (\i. cproduct S (\P. erh_hecke_euler_den k (\x. om x pow i) P s))` THEN
  SUBGOAL_THEN `(E:complex->complex) holomorphic_on (:complex)` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; ETA_AX] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN ASM_SMT_TAC[ERH_HECKE_EULER_DEN_HOLOMORPHIC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. ~(s = Cx(&1))
        ==> E s = cproduct(0..n-1)
                    (\i. erh_hecke_l (k:A ring) (\x. om x pow i) {} s *
                         cproduct S
                           (\P. erh_hecke_euler_den k (\x. om x pow i) P s))`
  (LABEL_TAC "Eeq") THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN EXPAND_TAC "E" THEN
    SIMP_TAC[CPRODUCT_MUL; FINITE_NUMSEG] THEN
    SUBGOAL_THEN
     `cproduct(0..n-1) (\i. erh_hecke_l (k:A ring) (\x. om x pow i) {} s) =
      erh_hecke_l k (\x. om x pow 0) {} s *
      erh_hecke_l k (\x. om x pow 1) {} s *
      cproduct(2..n-1) (\i. erh_hecke_l k (\x. om x pow i) {} s)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[CPRODUCT_CLAUSES_LEFT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ERH_HECKE_LAND_FUN_POW_0] THEN
    UNDISCH_TAC `~(s = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  (* E on the ray is in the cone. *)
  SUBGOAL_THEN `erh_hecke_land_cone (\x. (E:complex->complex) (Cx x))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_LAND_CONE_EQ; CX_INJ];
    ALL_TAC] THEN
  (* E(0) = 0: the Euler factor of the trivial character at P0 vanishes. *)
  SUBGOAL_THEN `(E:complex->complex) (Cx(&0)) = Cx(&0)` ASSUME_TAC THENL
   [USE_THEN "Eeq" (MP_TAC o SPEC `Cx(&0)`) THEN
    REWRITE_TAC[CX_INJ; REAL_ARITH `~(&0 = &1)`] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[CPRODUCT_EQ_0; FINITE_NUMSEG] THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0; COMPLEX_ENTIRE] THEN ASM_SMT_TAC[CPRODUCT_EQ_0;
      erh_hecke_euler_den; ERH_HECKE_LAND_FUN_POW_0; ERH_HECKE_EULER_ONE; COMPLEX_MUL_LID;
      ERH_HECKE_LAND_CPOW_0; ERH_HECKE_IDEAL_NORM_GE_2; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  (* E(2) is not 0, and real nonnegative by the cone. *)
  SUBGOAL_THEN `~((E:complex->complex) (Cx(&2)) = Cx(&0))` ASSUME_TAC THENL
   [USE_THEN "Eeq" (MP_TAC o SPEC `Cx(&2)`) THEN
    REWRITE_TAC[CX_INJ; REAL_ARITH `~(&2 = &1)`] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[CPRODUCT_EQ_0; FINITE_NUMSEG; NOT_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN STRIP_TAC THEN
    USE_THEN "LS" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[ERH_HECKE_IS_L_NONZERO; ERH_HECKE_FINITE_ORDER_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `real((E:complex->complex)(Cx(&2))) /\ &0 <= Re(E(Cx(&2)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `erh_hecke_land_cone (\x. (E:complex->complex) (Cx x))` THEN
    REWRITE_TAC[erh_hecke_land_cone] THEN
    DISCH_THEN(MP_TAC o SPECL [`[]:real list`; `&2`]) THEN
    REWRITE_TAC[ALL; erh_hecke_land_ndiff] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* Landau: Re E(2) <= Re E(0) = 0. *)
  ASM_SMT_TAC[ERH_HECKE_LAND_LANDAU; REAL; CX_INJ]);;

let ERH_HECKE_LAND_ONE_NONZERO_COND = prove
 (`!(k:A ring) om S.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\ ~erh_hecke_trivial k om /\
        (!chi. finite_order_hecke_character k chi /\ ~erh_hecke_trivial k chi
               ==> ?f. f holomorphic_on (:complex) /\
                       erh_hecke_is_l k chi {} f) /\
        (?f. erh_hecke_is_l k (\x. Cx(&1)) {} f /\
             erh_hecke_mero_order f (Cx(&1)) = --(&1))
        ==> erh_hecke_l k om S analytic_on {Cx(&1)} /\
            ~(erh_hecke_l k om S (Cx(&1)) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_HECKE_LAND_MAIN) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `?g. g holomorphic_on (:complex) /\ erh_hecke_is_l (k:A ring) om {} g`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `erh_hecke_l (k:A ring) om {} = g` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_L_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_hecke_l (k:A ring) om S =
    (\s. g s * cproduct S (\P. erh_hecke_euler_den k om P s))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_L_EQ; ERH_HECKE_IS_L_EXCISE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UNIV; SUBSET_UNIV] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN ASM_SMT_TAC[ERH_HECKE_EULER_DEN_HOLOMORPHIC];
    ASM_SMT_TAC[COMPLEX_ENTIRE; CPRODUCT_EQ_0; ERH_HECKE_L_DEN_NONZERO; RE_CX]]);;

(* ------------------------------------------------------------------------- *)
(* The exported theorems.                                                    *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_LAND_ONE_NONZERO = prove
 (`!(k:A ring) om S.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\ ~erh_hecke_trivial k om
        ==> erh_hecke_l k om S analytic_on {Cx(&1)} /\
            ~(erh_hecke_l k om S (Cx(&1)) = Cx(&0))`,
  ASM_SMT_TAC[ERH_HECKE_LAND_ONE_NONZERO_COND; ERH_TATE_EULER_L_NONTRIVIAL; ERH_TATE_POLAR_L_EXISTS;
    ERH_HECKE_FINITE_ORDER_ONE; ERH_HECKE_TRIVIAL_ONE]);;

let ERH_HECKE_LAND_ORDER_ONE = prove
 (`!(k:A ring) om S.
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\ ~erh_hecke_trivial k om
        ==> erh_hecke_mero_order (erh_hecke_l k om S) (Cx(&1)) = &0`,
  ASM_SMT_TAC[ERH_HECKE_MERO_ORDER_ANALYTIC; ERH_HECKE_LAND_ONE_NONZERO]);;
