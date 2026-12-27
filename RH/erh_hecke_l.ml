(* ========================================================================= *)
(* Hecke L-functions of finite-order Hecke characters (the definitions),     *)
(* the residue function of their logarithmic derivatives and the boundary    *)
(* behaviour of prime sums.                                                  *)
(*                                                                           *)
(* The properties of the L-function are the theorems of                      *)
(* RH/erh_hecke_theory.ml and RH/erh_hecke_prime.ml.                         *)
(*                                                                           *)
(* Encodings (see also RH/erh_hecke_defs.ml and RH/erh_hecke_mero.ml).       *)
(*  - A set of places is S:(A->bool)->bool; statements assume FINITE S       *)
(*    and S SUBSET tr_arith_fin_place k.                                     *)
(*  - The inverse Euler factor is                                            *)
(*    erh_hecke_euler_den k om P s = 1 - euler times inv(N(P) cpow s), the   *)
(*    form of the library Euler product (DEDEKIND_ZETA_EULER_PRODUCT); N(P)  *)
(*    is a positive integer, so inv(Cx(&N) cpow s) = Cx(&N) cpow (--s).      *)
(*  - A product over the places is family_products over                      *)
(*    tr_arith_fin_place k (Multivariate/family_sums.ml: the limit over the  *)
(*    net of finite subsets).                                                *)
(*  - The specification erh_hecke_is_l k om S f says that f is analytic at   *)
(*    every point other than 1, in normal form at 1 (erh_hecke_mero_nf),     *)
(*    and the Euler product over the places outside S for Re s > 1.          *)
(*    Analyticity off 1 is part of the specification, so that the            *)
(*    specified function is unique by the identity theorem on the            *)
(*    connected set C minus {1} (ERH_HECKE_IS_L_UNIQUE) and the choice       *)
(*    below is canonical.                                                    *)
(*  - erh_hecke_l k om S is the chosen f with erh_hecke_is_l k om S f,       *)
(*    else 0.                                                                *)
(*  - erh_hecke_res k om s is minus the order of erh_hecke_l k om {} at s    *)
(*    (an integer).                                                          *)
(*  - erh_hecke_boundary_at w a has w:num->complex used at primes and the    *)
(*    sum over the primes in increasing order (sums over the set of primes,  *)
(*    the convention of RH/rh_primes_dirichlet.ml); the series converges     *)
(*    absolutely in every use. Its summand is w p log p exp(-s log p).       *)
(*                                                                           *)
(* The L-function depends on the character only through its Euler values     *)
(* (ERH_HECKE_IS_L_EULER_EQ).                                                *)
(*                                                                           *)
(* Auxiliary lemmas usable by later files (the end of the file): the Euler   *)
(* factors are entire (ERH_HECKE_EULER_DEN_HOLOMORPHIC) and nonzero off      *)
(* Re s = 0 (ERH_HECKE_L_DEN_NONZERO); ERH_HECKE_IS_L_EXCISE (a function     *)
(* specified for S = {} times the Euler factors over S is specified for S);  *)
(* ERH_HECKE_IS_L_NONZERO (a specified function does not vanish for          *)
(* Re s > 1); ERH_HECKE_PRIME_NORM_SUM_BOUND (bounded sums of N(P)^-s over   *)
(* finite sets of places, s > 1); ERH_HECKE_L_NF_MUL_ANALYTIC and            *)
(* ERH_HECKE_L_ORDER_MUL_ANALYTIC (normal form and order are unchanged by an *)
(* analytic factor nonzero at the point).                                    *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "Multivariate/paths.ml";;
needs "RH/erh_hecke_mero.ml";;
needs "RH/erh_hecke_defs.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The inverse Euler factor.                                                 *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_euler_den = new_definition
 `erh_hecke_euler_den (k:A ring) om (P:A->bool) (s:complex) =
        Cx(&1) - erh_hecke_euler k om P *
                 inv(Cx(&(ideal_norm (ring_of_integers k) P)) cpow s)`;;

(* ------------------------------------------------------------------------- *)
(* The specification of the S-imprimitive L-function and the L-function.     *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_is_l = new_definition
 `erh_hecke_is_l (k:A ring) om (S:(A->bool)->bool) (f:complex->complex) <=>
        (!z. ~(z = Cx(&1)) ==> f analytic_on {z}) /\
        erh_hecke_mero_nf f (Cx(&1)) /\
        (!s. &1 < Re s
             ==> ((\P. if P IN S then Cx(&1)
                       else inv(erh_hecke_euler_den k om P s))
                  family_products f s) (tr_arith_fin_place k))`;;

let erh_hecke_l = new_definition
 `erh_hecke_l (k:A ring) om (S:(A->bool)->bool) =
        if ?f. erh_hecke_is_l k om S f then @f. erh_hecke_is_l k om S f
        else \s. Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* Residues of the log derivative of the inverse L-function.                 *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_res = new_definition
 `erh_hecke_res (k:A ring) om (s:complex) =
        --(erh_hecke_mero_order (erh_hecke_l k om {}) s)`;;

(* ------------------------------------------------------------------------- *)
(* Boundary behaviour at Re s = 1 of a prime sum.                            *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_boundary_at = new_definition
 `erh_hecke_boundary_at (w:num->complex) (a:complex) <=>
        ?f. f continuous_on {s | &1 <= Re s} /\
            !s. &1 < Re s
                ==> ((\p. w p * Cx(log(&p)) * cexp(--s * Cx(log(&p)))) sums
                     (f s + a / (s - Cx(&1)))) {p | prime p}`;;

(* ------------------------------------------------------------------------- *)
(* The L-function depends only on the Euler values.                          *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_IS_L_EULER_EQ = prove
 (`!(k:A ring) om1 om2 S.
        (!P. P IN tr_arith_fin_place k
             ==> erh_hecke_euler k om1 P = erh_hecke_euler k om2 P)
        ==> erh_hecke_is_l k om1 S = erh_hecke_is_l k om2 S`,
  ASM_SMT_TAC[FUN_EQ_THM; erh_hecke_is_l; FAMILY_PRODUCTS_IFF; erh_hecke_euler_den]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the specified function, and the choice.                     *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_IS_L_UNIQUE = prove
 (`!(k:A ring) om S f g.
        erh_hecke_is_l k om S f /\ erh_hecke_is_l k om S g ==> f = g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_hecke_is_l] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. ~(z = Cx(&1)) ==> (f:complex->complex) z = g z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\z. (f:complex->complex) z - g z`;
                   `(:complex) DIFF {Cx(&1)}`;
                   `{z:complex | &1 < Re z}`; `Cx(&2)`] ANALYTIC_CONTINUATION) THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING] THEN ANTS_TAC THENL
     [ALL_TAC; REWRITE_TAC[COMPLEX_SUB_0] THEN MESON_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING];
      ASM_SIMP_TAC[CONNECTED_PUNCTURED_UNIVERSE; DIMINDEX_2; LE_REFL];
      SIMP_TAC[GSYM ANALYTIC_ON_OPEN; OPEN_DIFF; OPEN_UNIV; CLOSED_SING; analytic_on;
        IN_DIFF; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(\z. (f:complex->complex) z - g z) analytic_on {z}`
      MP_TAC THENL
       [MATCH_MP_TAC ANALYTIC_ON_SUB THEN ASM_SIMP_TAC[];
        REWRITE_TAC[analytic_on; IN_SING] THEN MESON_TAC[]];
      ASM_SMT_TAC[RE_CX];
      REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LIMPT_OF_OPEN THEN
      REWRITE_TAC[IN_ELIM_THM; RE_CX; GSYM real_gt; OPEN_HALFSPACE_RE_GT] THEN
      REAL_ARITH_TAC;
      ASM_SMT_TAC[COMPLEX_SUB_0; FAMILY_PRODUCTS_UNIQUE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[FUN_EQ_THM; ERH_HECKE_MERO_NF_EVAL; EVENTUALLY_AT; REAL_LT_01; DIST_NZ]);;

let ERH_HECKE_L_EQ = prove
 (`!(k:A ring) om S f.
        erh_hecke_is_l k om S f ==> erh_hecke_l k om S = f`,
  ASM_SMT_TAC[erh_hecke_l; ERH_HECKE_IS_L_UNIQUE]);;

(* ------------------------------------------------------------------------- *)
(* Properties of the specification that do not need the existence of L:      *)
(* Euler factors (entire, nonzero off Re s = 0, close to 1 for Re s > 1),    *)
(* excision of finitely many places, nonvanishing for Re s > 1. Auxiliary    *)
(* lemmas; the files loaded before RH/erh_hecke_theory.ml may use them.      *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_L_DEN_NONZERO = prove
 (`!(k:A ring) om P s.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ ~(Re s = &0)
        ==> ~(erh_hecke_euler_den k om P s = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_HECKE_EULER_NORM) THEN
  MP_TAC(SPEC_ALL ERH_HECKE_IDEAL_NORM_GE_2) THEN
  ASM_SMT_TAC[erh_hecke_euler_den; COMPLEX_SUB_0; COMPLEX_NORM_MUL; COMPLEX_NORM_INV;
    COMPLEX_NORM_CX; NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_INV_EQ_1; REAL_EXP_EQ_1;
    REAL_ENTIRE; LOG_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* The point 1: normal form and order.                                       *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_EULER_DEN_HOLOMORPHIC = prove
 (`!(k:A ring) om P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> (\s. erh_hecke_euler_den k om P s) holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_euler_den] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_SMT_TAC[HOLOMORPHIC_ON_MUL;
    HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_INV; HOLOMORPHIC_ON_CPOW_RIGHT;
    HOLOMORPHIC_ON_ID; CPOW_EQ_0; CX_INJ; ERH_HECKE_IDEAL_NORM_GE_2]);;

let ERH_HECKE_L_NF_MUL_ANALYTIC = prove
 (`!(f:complex->complex) h z.
        erh_hecke_mero_nf f z /\ h analytic_on {z} /\ ~(h z = Cx(&0))
        ==> erh_hecke_mero_nf (\w. f w * h w) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_hecke_mero_nf] THEN STRIP_TAC THENL
   [ASM_SMT_TAC[COMPLEX_MUL_LZERO];
    DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `\w. (h':complex->complex) w * h w`; `r:real`] THEN
    ASM_SIMP_TAC[ANALYTIC_ON_MUL; COMPLEX_ENTIRE; COMPLEX_MUL_ASSOC]]);;

let ERH_HECKE_L_ORDER_MUL_ANALYTIC = prove
 (`!(f:complex->complex) h z.
        erh_hecke_mero_nf f z /\ ~(eventually (\w. f w = Cx(&0)) (at z)) /\
        h analytic_on {z} /\ ~(h z = Cx(&0))
        ==> erh_hecke_mero_order (\w. f w * h w) z = erh_hecke_mero_order f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_HECKE_MERO_NF_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC ERH_HECKE_MERO_ORDER_UNIQUE THEN
  EXISTS_TAC `\w. (g:complex->complex) w * h w` THEN
  ASM_SMT_TAC[ANALYTIC_ON_MUL; COMPLEX_ENTIRE; ERH_HECKE_MERO_EVENTUALLY_BALL;
    COMPLEX_MUL_ASSOC]);;

let ERH_HECKE_L_FAMILY_PRODUCTS_FINITE_SUPPORT = prove
 (`!(s:A->bool) t (h:A->complex).
        FINITE t /\ t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> h x = Cx(&1))
        ==> (h family_products cproduct t h) s`,
  ASM_SMT_TAC[family_products; CPRODUCT_SUPERSET; DIST_REFL]);;

let ERH_HECKE_IS_L_EXCISE = prove
 (`!(k:A ring) om S (f:complex->complex).
        number_field k /\ finite_order_hecke_character k om /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\ erh_hecke_is_l k om {} f
        ==> erh_hecke_is_l k om S
              (\s. f s * cproduct S (\P. erh_hecke_euler_den k om P s))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `erh_hecke_is_l (k:A ring) om {} f` THEN
  REWRITE_TAC[erh_hecke_is_l; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. cproduct S (\P. erh_hecke_euler_den (k:A ring) om P s))
    holomorphic_on (:complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
   ASM_SMT_TAC[ERH_HECKE_EULER_DEN_HOLOMORPHIC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ANALYTIC_ON_MUL; ANALYTIC_ON_SUBSET; ANALYTIC_ON_OPEN; OPEN_UNIV];
    ASM_SMT_TAC[ERH_HECKE_L_NF_MUL_ANALYTIC; CPRODUCT_EQ_0; ERH_HECKE_L_DEN_NONZERO;
      RE_CX; ANALYTIC_ON_SUBSET; ANALYTIC_ON_OPEN; OPEN_UNIV];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC FAMILY_PRODUCTS_EQ THEN
    EXISTS_TAC `\P. inv(erh_hecke_euler_den (k:A ring) om P s) *
                    (if P IN S then erh_hecke_euler_den k om P s else Cx(&1))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_LINV; ERH_HECKE_L_DEN_NONZERO];
      SUBGOAL_THEN
       `cproduct S (\P. erh_hecke_euler_den (k:A ring) om P s) =
        cproduct S (\P. if P IN S then erh_hecke_euler_den k om P s else Cx(&1))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[FAMILY_PRODUCTS_MUL; ERH_HECKE_L_FAMILY_PRODUCTS_FINITE_SUPPORT]]]);;

let ERH_HECKE_PRIME_NORM_SUM_BOUND = prove
 (`!(k:A ring) s.
        number_field k /\ &1 < s
        ==> ?B. !t. FINITE t /\ t SUBSET tr_arith_fin_place k
                    ==> sum t (\P. inv(&(ideal_norm (ring_of_integers k) P) rpow s))
                        <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ZETA_LOG_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC
   `real_infsum (from 1)
     (\m. &(CARD {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) (P:A->bool) = m}) /
          &m rpow s)` THEN
  X_GEN_TAC `t:(A->bool)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P:A->bool. P IN t ==> 1 <= ideal_norm (ring_of_integers k) P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_IDEAL_NORM_GE_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\P:A->bool. ideal_norm (ring_of_integers k) P`;
                 `\P:A->bool. inv(&(ideal_norm (ring_of_integers k) P) rpow s)`;
                 `t:(A->bool)->bool`;
                 `IMAGE (\P:A->bool. ideal_norm (ring_of_integers k) P) t`]
    SUM_GROUP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS `sum (IMAGE (\P:A->bool. ideal_norm (ring_of_integers k) P) t)
    (\m. &(CARD {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
    ideal_norm (ring_of_integers k) (P:A->bool) = m}) / &m rpow s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    ABBREV_TAC `m = ideal_norm (ring_of_integers k) (Q:A->bool)` THEN
    SUBGOAL_THEN `FINITE {P | P IN t /\ ideal_norm (ring_of_integers k) P = m} /\
                  FINITE {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\
                              ideal_norm (ring_of_integers k) (P:A->bool) = m}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:(A->bool)->bool` THEN
        ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                         ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
        ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[PRIME_IMP_RING_IDEAL; LE_REFL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CONST; real_div] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    UNDISCH_TAC `t SUBSET tr_arith_fin_place (k:A ring)` THEN
    REWRITE_TAC[SUBSET; tr_arith_fin_place; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM_GEN THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_FROM];
      ASM_SMT_TAC[REAL_LE_DIV; RPOW_POS_LE]]]);;

let ERH_HECKE_L_DEN_BOUND = prove
 (`!e w:complex.
        norm e <= &1 /\ norm w <= &1 / &2
        ==> norm(inv(Cx(&1) - e * w) - Cx(&1)) <= &2 * norm w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(e * w:complex) <= norm w` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * y ==> x * y <= y`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 <= norm(Cx(&1) - e * w)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_TRIANGLE_SUB; COMPLEX_NORM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&1) - e * w = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(Cx(&1) - e * w) - Cx(&1) = (e * w) / (Cx(&1) - e * w)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(Cx(&1) - e * w = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV] THEN
  SUBGOAL_THEN `&0 < norm(Cx(&1) - e * w)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `&0 <= norm(w:complex) * (&2 * norm(Cx(&1) - e * w) - &1)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; NORM_POS_LE];
    ASM_REAL_ARITH_TAC]);;

let ERH_HECKE_L_EULER_FACTOR_BOUND = prove
 (`!(k:A ring) om S P s.
        number_field k /\ finite_order_hecke_character k om /\
        P IN tr_arith_fin_place k /\ &1 < Re s
        ==> norm((if P IN S then Cx(&1) else inv(erh_hecke_euler_den k om P s)) -
                 Cx(&1)) <=
            &2 * inv(&(ideal_norm (ring_of_integers k) P) rpow Re s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_euler_den] THEN
  MP_TAC(SPEC_ALL ERH_HECKE_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ideal_norm (ring_of_integers k) (P:A->bool)`,`N:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &N rpow Re s /\ &2 <= &N rpow Re s` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= N` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    ASM_SMT_TAC[RPOW_POS_LT; RPOW_POW; RPOW_MONO_LE];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0; REAL_LE_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(inv(Cx(&N) cpow s)) = inv(&N rpow Re s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_INV; NORM_CPOW_REAL; REAL_CX; RE_CX; rpow];
    ALL_TAC] THEN
  ASM_SMT_TAC[ERH_HECKE_L_DEN_BOUND; ERH_HECKE_EULER_NORM_LE; REAL_LE_INV2]);;

let ERH_HECKE_IS_L_NONZERO = prove
 (`!(k:A ring) om S (f:complex->complex) s.
        number_field k /\ finite_order_hecke_character k om /\
        erh_hecke_is_l k om S f /\ &1 < Re s
        ==> ~(f s = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_arith_fin_place (k:A ring)`;
                 `\P. if P IN S then Cx(&1)
                      else inv(erh_hecke_euler_den (k:A ring) om P s)`]
    FAMILY_PRODUCTS_ABSCONV) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\P. &2 * inv(&(ideal_norm (ring_of_integers k) (P:A->bool))
                             rpow Re s)` THEN
    ASM_SIMP_TAC[ERH_HECKE_L_EULER_FACTOR_BOUND; FAMILY_SUMMABLE_BOUNDED; NORM_LIFT] THEN
    MP_TAC(ISPECL [`k:A ring`; `Re s`] ERH_HECKE_PRIME_NORM_SUM_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    EXISTS_TAC `&2 * B` THEN X_GEN_TAC `t:(A->bool)->bool` THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `sum t (\P. &2 * inv(&(ideal_norm (ring_of_integers k)
      (P:A->bool)) rpow Re s))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_EQ_IMP_LE; SUM_EQ; REAL_LE_INV_EQ;
       RPOW_POS_LE];
      ASM_SMT_TAC[SUM_LMUL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[FAMILY_PRODUCTS_UNIQUE; erh_hecke_is_l; CX_INJ; COMPLEX_INV_EQ_0;
    ERH_HECKE_L_DEN_NONZERO]);;
