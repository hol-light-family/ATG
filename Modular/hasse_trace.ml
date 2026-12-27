(* ========================================================================= *)
(* The trace of a function on the upper half-plane over the lattices of      *)
(* prime index, weighted with the quotients of discriminants.                *)
(*                                                                           *)
(* Let p be a prime and z a point of the upper half-plane. The lattice       *)
(* Z z + Z has p + 1 sublattices of index p; up to scaling they are the      *)
(* lattices of the points p z and (z + i) / p, i < p                         *)
(* (LATTICE_SUBLATTICES_PRIME of Modular/lattice_pairs.ml), and the          *)
(* quotients of the discriminants of the lattice and of these sublattices    *)
(* are Delta(z) / Delta(p z) and p^12 Delta(z) / Delta((z + i) / p)          *)
(* (LATTICE_DELTA_SUBLATTICE_TAU of Modular/lattice_functions.ml), where     *)
(* Delta = modular_discriminant. One constant is defined:                    *)
(*                                                                           *)
(*   hasse_trace p f z = f(p z) Delta(z) / Delta(p z) +                      *)
(*                       p^12 sum_(i < p) f((z + i) / p) Delta(z) /          *)
(*                                        Delta((z + i) / p),                *)
(*                                                                           *)
(* the sum of the values of f at the p + 1 points, each multiplied by its    *)
(* quotient of discriminants. The difference                                 *)
(* hasse_trace p f - f^p hasse_trace p 1 is the sum of the                   *)
(* (f(z') - f(z)^p) y over the p + 1 points z' with their quotients y. For   *)
(* f = j (klein_j) it is, up to the sign, the value at t = 0 of the          *)
(* polynomial                                                                *)
(*                                                                           *)
(*   G_p(t) = sum_nu (j^p - j o P_nu) prod_(mu /= nu) (t - phi_mu),          *)
(*                                                                           *)
(* phi_mu = p^12 Delta o P_mu / Delta, of Hasse's proof of the congruence of *)
(* Kronecker (Satz 11; P_nu runs through the p + 1 transformations of degree *)
(* p, and the product of the phi_mu, mu /= nu, is up to the sign the         *)
(* quotient Delta / Delta o P_nu). Here the function f is left free. For a   *)
(* function f with integer coefficients at +i oo the difference is divisible *)
(* by p as a series in q = nome (&1) z, and at a point z where all quotients *)
(* but one are divisible by a prime above p this leads to the congruence     *)
(* f(z') = f(z)^p modulo that prime for the remaining point z'.              *)
(*                                                                           *)
(* Main results (for a prime p; the second and the fourth for every p > 0):  *)
(*   HASSE_TRACE_HECKE_OPERATOR: hasse_trace p f = p^13 Delta T_p(f / Delta) *)
(*     on the upper half-plane, where T_p is the Hecke operator of weight    *)
(*     -12 (hecke_operator of Modular/hecke.ml).                             *)
(*   HOLOMORPHIC_ON_HASSE_TRACE: the trace of a holomorphic function is      *)
(*     holomorphic on the upper half-plane.                                  *)
(*   HASSE_TRACE_INVARIANT: if f is invariant under Gamma_0(M) and p does    *)
(*     not divide M, then hasse_trace p f is invariant under Gamma_0(M)      *)
(*     (for M = 1: under the modular group).                                 *)
(*   HALFPLANE_GROWTH_HASSE_TRACE: the trace of a function of at most        *)
(*     exponential growth in the height (halfplane_growth of                 *)
(*     Modular/halfplane_growth.ml) is of the same kind.                     *)
(*   HASSE_TRACE_QSERIES: if f is the sum of a series in q with integer      *)
(*     coefficients on the upper half-plane, then so is                      *)
(*     q^(p-1) hasse_trace p f.                                              *)
(*   HASSE_TRACE_FROBENIUS_QSERIES: for such a function f,                   *)
(*     q^(p-1) (hasse_trace p f - f^p hasse_trace p 1) is the sum of a       *)
(*     series in q whose coefficients are integers divisible by p.           *)
(*                                                                           *)
(* Method. The Hecke operator: for a prime p the matrices of                 *)
(* hecke_matrices p are those with the rows (p,0), (0,1) and (1,i), (0,p),   *)
(* i < p; the factor d^12 of the slash of weight -12 by a matrix with the    *)
(* lower row (0,d) is the factor p^12 of the sum, and T_p of weight k has    *)
(* the factor p^(k-1) = p^-13.                                               *)
(*                                                                           *)
(* Invariance: if f is invariant under Gamma_0(M), then f / Delta is         *)
(* invariant under the slash of weight -12 by Gamma_0(M), because            *)
(* Delta(g z) = (c z + d)^12 Delta(z) for g in the modular group with the    *)
(* lower row (c,d). For m prime to M the operator T_m of level one agrees on *)
(* such functions with the operator T_m of level M (hecke_operator_level of  *)
(* Modular/hecke_level.ml: every matrix of hecke_matrices m has its upper    *)
(* left entry prime to M, and the diamond operators act as the identity),    *)
(* and this operator commutes with the slash by the elements of Gamma_0(M)   *)
(* (MODULAR_SLASH_HECKE_OPERATOR_LEVEL). So T_p(f / Delta) is invariant      *)
(* under the slash of weight -12, and its product with Delta is invariant.   *)
(*                                                                           *)
(* Growth and holomorphy: the maps z -> p z and z -> (z + i) / p carry the   *)
(* upper half-plane to itself and are affine, and 1 / Delta is holomorphic   *)
(* and of at most exponential growth in the height.                          *)
(*                                                                           *)
(* The series. Delta / q and q / Delta are sums of series in q with integer  *)
(* coefficients (INTEGER_QSERIES_MODULAR_DISCRIMINANT of                     *)
(* Modular/qseries_frobenius.ml). Hence so is                                *)
(*                                                                           *)
(*   q^(p-1) Delta(z) / Delta(p z) = (Delta(z) / q) (q^p / Delta(p z)),      *)
(*                                                                           *)
(* and, for g with integer coefficients, q g / Delta is such a series, so    *)
(* that S_g = q sum_(i < p) g((z + i) / p) / Delta((z + i) / p) is one too   *)
(* (INTEGER_QSERIES_TRACE: the sum over the points (z + i) / p keeps the     *)
(* coefficients at the exponents divisible by p). For a prime p,             *)
(*                                                                           *)
(*   q^(p-1) hasse_trace p f =                                               *)
(*     f(p z) q^(p-1) Delta(z) / Delta(p z) + p^12 Delta(z) q^(p-2) S_f      *)
(*                                                                           *)
(* which gives HASSE_TRACE_QSERIES, and                                      *)
(*                                                                           *)
(*   q^(p-1) (hasse_trace p f - f^p hasse_trace p 1) =                       *)
(*     (f(p z) - f(z)^p) q^(p-1) Delta(z) / Delta(p z) +                     *)
(*     p^12 Delta(z) q^(p-2) (S_f - f^p S_1),                                *)
(*                                                                           *)
(* where f(p z) - f(z)^p is p times a series with integer coefficients       *)
(* (INTEGER_QSERIES_FROBENIUS: f(q^p) = f(q)^p modulo p), and the second     *)
(* term has the factor p^12.                                                 *)
(*                                                                           *)
(* Sources: H. Hasse, "Neue Begruendung der komplexen Multiplikation, Erster *)
(* Teil: Einordnung in die allgemeine Klassenkoerpertheorie", J. reine       *)
(* angew. Math. 157 (1927), the proof of Satz 11, for the weighted sum over  *)
(* the transformations of degree p and its divisibility by p (there for j,   *)
(* by a comparison of the expansions of the p + 1 terms); for Hecke          *)
(* operators and their action on series, J.-P. Serre, "A Course in           *)
(* Arithmetic", chapter VII, and F. Diamond and J. Shurman, "A First Course  *)
(* in Modular Forms", sections 5.2 and 5.3.                                  *)
(* ========================================================================= *)

needs "Modular/qseries_frobenius.ml";;
needs "Modular/hecke_level.ml";;
needs "Modular/halfplane_growth.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The trace over the points p z and (z + i) / p, i < p.                     *)
(* ------------------------------------------------------------------------- *)

let hasse_trace = new_definition
 `hasse_trace (p:num) (f:complex->complex) (z:complex) =
        f(Cx(&p) * z) * modular_discriminant z /
        modular_discriminant(Cx(&p) * z) +
        Cx(&p) pow 12 *
        vsum (0..p-1)
             (\i. f((z + Cx(&i)) / Cx(&p)) * modular_discriminant z /
                  modular_discriminant((z + Cx(&i)) / Cx(&p)))`;;

(* ------------------------------------------------------------------------- *)
(* The trace as a Hecke operator of weight -12: for a prime p the sum over   *)
(* hecke_matrices p has the term of the divisor a = p (the point p z) and    *)
(* the terms of the divisor a = 1 (the points (z + i) / p, each with the     *)
(* factor p^12 of the slash of weight -12).                                  *)
(* ------------------------------------------------------------------------- *)

let HSTR_DIVISORS_PRIME = prove
 (`!p. prime p ==> {a | a divides p} = {1,p}`,
  REWRITE_TAC[prime; EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  MESON_TAC[DIVIDES_1; DIVIDES_REFL]);;

let HSTR_VSUM_QUOTIENT = prove
 (`!m n c g h. vsum (m..n) (\i. g i * c / h i) =
               c * vsum (m..n) (\i. g i / h i:complex)`,
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; complex_div;
    COMPLEX_MUL_AC]);;

let HASSE_TRACE_HECKE_OPERATOR = prove
 (`!p f z. prime p /\ z IN upper_halfplane
           ==> hasse_trace p f z =
               Cx(&p) pow 13 * modular_discriminant z *
               hecke_operator p (-- &12)
                              (\w. f w / modular_discriminant w) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_EXPLICIT; HSTR_DIVISORS_PRIME; VSUM_CLAUSES;
    FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; COMPLEX_VEC_0;
    COMPLEX_ADD_RID] THEN
  ASM_SIMP_TAC[DIV_1; DIV_REFL] THEN
  ASM_REWRITE_TAC[NUMSEG_LT; ARITH_EQ; SUB_REFL; VSUM_SING_NUMSEG] THEN
  REWRITE_TAC[INT_ARITH `-- &12 - &1:int = -- &13`; COMPLEX_ZPOW_POW;
              COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_DIV_1; COMPLEX_MUL_LID;
              COMPLEX_ADD_RID; hasse_trace; HSTR_VSUM_QUOTIENT] THEN
  ABBREV_TAC
   `X = vsum (0..p-1)
             (\i. f((z + Cx(&i)) / Cx(&p)) /
                  modular_discriminant((z + Cx(&i)) / Cx(&p)))` THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Invariance. For m prime to M every matrix of hecke_matrices m has its     *)
(* upper left entry prime to M, so that on functions invariant under the     *)
(* slash by Gamma_0(M) the Hecke operator T_m of level one is that of level  *)
(* M; hence T_m maps these functions to themselves, in every weight.         *)
(* ------------------------------------------------------------------------- *)

let HSTR_HECKE_MATRICES_COPRIME = prove
 (`!M m. coprime(m,M)
         ==> {g | g IN hecke_matrices m /\ coprime(g$1$1,&M)} =
             hecke_matrices m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:int^2^2` THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> (p /\ q <=> p)`) THEN
  REWRITE_TAC[IN_HECKE_MATRICES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; GSYM num_coprime] THEN
  UNDISCH_TAC `coprime(m:num,M)` THEN EXPAND_TAC "m" THEN
  CONV_TAC NUMBER_RULE);;

let HSTR_MODULAR_SLASH_HECKE_OPERATOR = prove
 (`!M m k f x z.
        ~(m = 0) /\ coprime(m,M) /\
        (!g w. g IN congruence_subgroup_0 M /\ w IN upper_halfplane
               ==> modular_slash k g f w = f w) /\
        x IN congruence_subgroup_0 M /\ z IN upper_halfplane
        ==> modular_slash k x (hecke_operator m k f) z =
            hecke_operator m k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> hecke_operator m k f w = hecke_operator_level M m k f w`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CONGRUENCE_SUBGROUP_0;
      HSTR_HECKE_MATRICES_COPRIME; hecke_operator];
    ALL_TAC] THEN
  ASM_SMT_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
    IN_CONGRUENCE_SUBGROUP_0; MODULAR_SLASH_HECKE_OPERATOR_LEVEL;
    IN_CONGRUENCE_SUBGROUP_1_ALT; HECKE_OPERATOR_LEVEL_EQ; MODULAR_SLASH]);;

let HASSE_TRACE_INVARIANT = prove
 (`!M p f g z.
        prime p /\ coprime(p,M) /\
        (!g z. g IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        g IN congruence_subgroup_0 M /\ z IN upper_halfplane
        ==> hasse_trace p f (fractional_linear g z) = hasse_trace p f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!h w. h IN congruence_subgroup_0 M /\ w IN upper_halfplane
          ==> h IN group_carrier modular_group /\
              fractional_linear h w IN upper_halfplane /\
              ~(automorphy_factor h w = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0;
     FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE; AUTOMORPHY_FACTOR_NONZERO;
     IN_UPPER_HALFPLANE; IN_MODULAR_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HASSE_TRACE_HECKE_OPERATOR;
               MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
  MP_TAC(SPECL
   [`M:num`; `p:num`; `-- &12:int`; `\w. f w / modular_discriminant w`;
    `g:int^2^2`; `z:complex`] HSTR_MODULAR_SLASH_HECKE_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`h:int^2^2`; `w:complex`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULAR_SLASH; COMPLEX_ZPOW_POW;
      MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:int^2^2`; `w:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `w:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH; COMPLEX_ZPOW_POW] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g:int^2^2`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The points p z and (z + i) / p are in the upper half-plane, and the trace *)
(* of a holomorphic function is holomorphic.                                 *)
(* ------------------------------------------------------------------------- *)

let HSTR_NEIGHBOURS_IN_UPPER_HALFPLANE = prove
 (`!p i z. ~(p = 0) /\ z IN upper_halfplane
           ==> Cx(&p) * z IN upper_halfplane /\
               (z + Cx(&i)) / Cx(&p) IN upper_halfplane`,
  ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; IM_DIV_CX; IM_ADD; IM_CX;
    REAL_LT_MUL; REAL_LT_DIV]);;

let HSTR_HOLOMORPHIC_ON_NEIGHBOURS = prove
 (`!p i g. ~(p = 0) /\ g holomorphic_on upper_halfplane
           ==> (\z. g(Cx(&p) * z)) holomorphic_on upper_halfplane /\
               (\z. g((z + Cx(&i)) / Cx(&p))) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  (GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
   MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
   EXISTS_TAC `upper_halfplane` THEN
   ASM_SIMP_TAC[HSTR_NEIGHBOURS_IN_UPPER_HALFPLANE] THEN
   SIMP_TAC[complex_div; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ADD;
            HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST]));;

let HOLOMORPHIC_ON_HASSE_TRACE = prove
 (`!p f. ~(p = 0) /\ f holomorphic_on upper_halfplane
         ==> hasse_trace p f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN REWRITE_TAC[hasse_trace] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC] THEN
  (MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
   ASM_SIMP_TAC[HSTR_HOLOMORPHIC_ON_NEIGHBOURS] THEN
   MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
   ASM_SIMP_TAC[HSTR_HOLOMORPHIC_ON_NEIGHBOURS;
     HOLOMORPHIC_ON_MODULAR_DISCRIMINANT;
                MODULAR_DISCRIMINANT_NONZERO]));;

(* ------------------------------------------------------------------------- *)
(* Growth: z -> p z and z -> (z + i) / p are affine maps with a positive     *)
(* real coefficient of z, and Delta and 1 / Delta are of at most exponential *)
(* growth in the height.                                                     *)
(* ------------------------------------------------------------------------- *)

let HSTR_HALFPLANE_GROWTH_NEIGHBOURS = prove
 (`!p i g. ~(p = 0) /\ halfplane_growth g
           ==> halfplane_growth (\z. g(Cx(&p) * z)) /\
               halfplane_growth (\z. g((z + Cx(&i)) / Cx(&p)))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`g:complex->complex`; `&p:real`; `&0:real`]
      HALFPLANE_GROWTH_AFFINE);
    MP_TAC(ISPECL [`g:complex->complex`; `inv(&p):real`; `&i / &p:real`]
      HALFPLANE_GROWTH_AFFINE)] THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_NZ; COMPLEX_ADD_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_INV; CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING);;

let HALFPLANE_GROWTH_HASSE_TRACE = prove
 (`!p f. ~(p = 0) /\ halfplane_growth f
         ==> halfplane_growth (hasse_trace p f)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[hasse_trace; MESON[complex_div]
   `!z w. modular_discriminant z / w = modular_discriminant z * inv w`] THEN
  SUBGOAL_THEN
   `halfplane_growth (\z. inv(modular_discriminant(Cx(&p) * z))) /\
    !i. halfplane_growth
         (\z. inv(modular_discriminant((z + Cx(&i)) / Cx(&p))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HSTR_HALFPLANE_GROWTH_NEIGHBOURS;
     HALFPLANE_GROWTH_MODULAR_DISCRIMINANT];
    ALL_TAC] THEN
  MATCH_MP_TAC HALFPLANE_GROWTH_ADD THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC HALFPLANE_GROWTH_MUL THEN
    REWRITE_TAC[HALFPLANE_GROWTH_CONST] THEN
    MATCH_MP_TAC HALFPLANE_GROWTH_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC] THEN
  (MATCH_MP_TAC HALFPLANE_GROWTH_MUL THEN
   ASM_SIMP_TAC[HSTR_HALFPLANE_GROWTH_NEIGHBOURS] THEN
   MATCH_MP_TAC HALFPLANE_GROWTH_MUL THEN
   ASM_REWRITE_TAC[HALFPLANE_GROWTH_MODULAR_DISCRIMINANT]));;

(* ------------------------------------------------------------------------- *)
(* Series in the nome with integer coefficients (in the form of the lemmas   *)
(* INTEGER_QSERIES_ADD, INTEGER_QSERIES_MUL, ... of                          *)
(* Multivariate/periodic_holomorphic.ml and QSFR_DILATION,                   *)
(* QSFR_INTEGER_NOME_POW_MUL of Modular/qseries_frobenius.ml): the property  *)
(* depends only on the values on the half-plane; if the coefficients of f    *)
(* are d times integers, d not 0, then f / d has integer coefficients; and   *)
(* d f has coefficients that are d times integers if f has integer           *)
(* coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let HSTR_INTEGER_QSERIES_EQ = prove
 (`!h b f g.
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)) /\
        (!z. b < Im z ==> g z = f z)
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0)`,
  ASM_SMT_TAC[]);;

let HSTR_INTEGER_QSERIES_DIV_NUM = prove
 (`!h f b d.
        ~(d = 0) /\
        (?c. (!n. integer(c n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(&d * c n) * nome h z pow n) sums f z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z / Cx(&d))
                        (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `c:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(Cx(&d))` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CX_MUL] THEN GEN_TAC THEN
    SUBGOAL_THEN `~(Cx(&d) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    REWRITE_TAC[complex_div; COMPLEX_MUL_SYM]]);;

let HSTR_INTEGER_QSERIES_MUL_NUM = prove
 (`!h f g b d.
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)) /\
        (!z. b < Im z ==> g z = Cx(&d) * f z)
        ==> ?c. (!n. integer(c n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(&d * c n) * nome h z pow n) sums g z)
                        (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC `a:num->real` THEN
  ASM_SIMP_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  ASM_SMT_TAC[SERIES_COMPLEX_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The two kinds of series in the trace:                                     *)
(*   q^(p-1) Delta(z) / Delta(p z) = (Delta(z) / q) (q^p / Delta(p z)),      *)
(*   q sum_(i < p) g((z + i) / p) / Delta((z + i) / p), for g with integer   *)
(*   coefficients (the sum over the points (z + i) / p of g / Delta, where   *)
(*   q g / Delta has integer coefficients).                                  *)
(* ------------------------------------------------------------------------- *)

let HSTR_POW_PRED = prove
 (`!x:complex. !p. ~(p = 0) ==> x pow p = x pow (p - 1) * x`,
  ASM_SMT_TAC[complex_pow; COMPLEX_MUL_SYM]);;

let HSTR_QSERIES_DISCRIMINANT_QUOTIENT = prove
 (`!p. ~(p = 0)
       ==> ?a. (!n. integer(a n)) /\
               !z. &0 < Im z
                   ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                        nome (&1) z pow (p - 1) * modular_discriminant z /
                        modular_discriminant(Cx(&p) * z)) (from 0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HSTR_INTEGER_QSERIES_EQ THEN
  EXISTS_TAC
   `\z. modular_discriminant z / nome (&1) z pow 1 *
        nome (&1) (Cx(&p) * z) / modular_discriminant(Cx(&p) * z)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGER_QSERIES_MUL THEN REWRITE_TAC[REAL_LT_01] THEN
    CONJ_TAC THENL
     [X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC
       (CONJUNCT1 INTEGER_QSERIES_MODULAR_DISCRIMINANT) THEN
      EXISTS_TAC `\n. (a:num->real)(n + 1)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC QSERIES_DIV_NOME_POW THEN
      ASM_SMT_TAC[];
      MP_TAC(ISPECL
       [`&1:real`; `\z. nome (&1) z / modular_discriminant z`; `&0:real`;
        `p:num`] QSFR_DILATION) THEN
      ASM_SMT_TAC[INTEGER_QSERIES_MODULAR_DISCRIMINANT]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM NOME_POW; COMPLEX_POW_1; HSTR_POW_PRED] THEN
    MP_TAC(ISPECL [`&1:real`; `z:complex`] NOME_NZ) THEN
    SPEC_TAC(`nome (&1) z pow (p - 1)`,`w:complex`) THEN
    CONV_TAC COMPLEX_FIELD]);;

let HSTR_QSERIES_TRACE = prove
 (`!p g. ~(p = 0) /\
         (?a. (!n. integer(a n)) /\
              !z. &0 < Im z
                  ==> ((\n. Cx(a n) * nome (&1) z pow n) sums g z) (from 0))
         ==> ?a. (!n. integer(a n)) /\
                 !z. &0 < Im z
                     ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                          nome (&1) z *
                          vsum (0..p-1)
                               (\i. g((z + Cx(&i)) / Cx(&p)) /
                                    modular_discriminant
                                      ((z + Cx(&i)) / Cx(&p))))
                         (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `1`; `\w:complex. g w / modular_discriminant w`]
    INTEGER_QSERIES_TRACE) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_1] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HSTR_INTEGER_QSERIES_EQ THEN
    EXISTS_TAC `\z. nome (&1) z / modular_discriminant z * g z` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTEGER_QSERIES_MUL THEN
      ASM_SMT_TAC[INTEGER_QSERIES_MODULAR_DISCRIMINANT];
      REWRITE_TAC[complex_div; COMPLEX_MUL_AC]];
    DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\n. &p * (c:num->real) n` THEN
    ASM_SIMP_TAC[INTEGER_CLOSED]]);;

(* ------------------------------------------------------------------------- *)
(* q^(p-1) times the trace, and q^(p-1) times the difference                 *)
(* hasse_trace p f - f^p hasse_trace p 1, in terms of these series (two      *)
(* identities, for p >= 2 and every z).                                      *)
(* ------------------------------------------------------------------------- *)

let HSTR_NOME_POW_HASSE_TRACE = prove
 (`!p f z.
        2 <= p
        ==> nome (&1) z pow (p - 1) * hasse_trace p f z =
            f(Cx(&p) * z) *
            (nome (&1) z pow (p - 1) * modular_discriminant z /
             modular_discriminant(Cx(&p) * z)) +
            Cx(&p pow 12) *
            modular_discriminant z *
            nome (&1) z pow (p - 2) *
            nome (&1) z *
            vsum (0..p-1)
                 (\i. f((z + Cx(&i)) / Cx(&p)) /
                      modular_discriminant((z + Cx(&i)) / Cx(&p)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hasse_trace; HSTR_VSUM_QUOTIENT; CX_POW] THEN
  SUBGOAL_THEN
   `nome (&1) z pow (p - 1) = nome (&1) z pow (p - 2) * nome (&1) z`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[HSTR_POW_PRED];
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING]);;

let HSTR_NOME_POW_HASSE_TRACE_FROBENIUS = prove
 (`!p f z.
        2 <= p
        ==> nome (&1) z pow (p - 1) *
            (hasse_trace p f z -
             f z pow p * hasse_trace p (\z. Cx(&1)) z) =
            Cx(&p) *
            ((f(Cx(&p) * z) - f z pow p) / Cx(&p) *
             (nome (&1) z pow (p - 1) * modular_discriminant z /
              modular_discriminant(Cx(&p) * z)) +
             Cx(&p pow 11) *
             modular_discriminant z *
             nome (&1) z pow (p - 2) *
             (nome (&1) z *
              vsum (0..p-1)
                   (\i. f((z + Cx(&i)) / Cx(&p)) /
                        modular_discriminant((z + Cx(&i)) / Cx(&p))) -
              f z pow p *
              nome (&1) z *
              vsum (0..p-1)
                   (\i. Cx(&1) /
                        modular_discriminant((z + Cx(&i)) / Cx(&p)))))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV
   [COMPLEX_RING `q * (h - x * k):complex = q * h - x * q * k`] THEN
  ASM_SIMP_TAC[HSTR_NOME_POW_HASSE_TRACE; CX_POW] THEN
  ABBREV_TAC
   `A = nome (&1) z pow (p - 1) * modular_discriminant z /
        modular_discriminant(Cx(&p) * z)` THEN
  ABBREV_TAC
   `X = vsum (0..p-1)
             (\i. f((z + Cx(&i)) / Cx(&p)) /
                  modular_discriminant((z + Cx(&i)) / Cx(&p)))` THEN
  ABBREV_TAC
   `Y = vsum (0..p-1)
             (\i. Cx(&1) / modular_discriminant((z + Cx(&i)) / Cx(&p)))` THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The series of q^(p-1) times the trace has integer coefficients.           *)
(* ------------------------------------------------------------------------- *)

let HASSE_TRACE_QSERIES = prove
 (`!p f. prime p /\
         (?a. (!n. integer(a n)) /\
              !z. &0 < Im z
                  ==> ((\n. Cx(a n) * nome (&1) z pow n) sums f z) (from 0))
         ==> ?c. (!n. integer(c n)) /\
                 !z. &0 < Im z
                     ==> ((\n. Cx(c n) * nome (&1) z pow n) sums
                          nome (&1) z pow (p - 1) * hasse_trace p f z)
                         (from 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_GE_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[HSTR_NOME_POW_HASSE_TRACE] THEN
  MATCH_MP_TAC INTEGER_QSERIES_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGER_QSERIES_MUL THEN
   ASM_SMT_TAC[HSTR_QSERIES_DISCRIMINANT_QUOTIENT; QSFR_DILATION];
    MATCH_MP_TAC INTEGER_QSERIES_CMUL THEN
    SIMP_TAC[INTEGER_CLOSED] THEN
    MATCH_MP_TAC INTEGER_QSERIES_MUL THEN REWRITE_TAC[REAL_LT_01] THEN
    CONJ_TAC THENL
     [MP_TAC(CONJUNCT1 INTEGER_QSERIES_MODULAR_DISCRIMINANT) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QSFR_INTEGER_NOME_POW_MUL; HSTR_QSERIES_TRACE]]);;

(* ------------------------------------------------------------------------- *)
(* The formal congruence: the series of                                      *)
(* q^(p-1) (hasse_trace p f - f^p hasse_trace p 1) is divisible by p.        *)
(* ------------------------------------------------------------------------- *)

let HASSE_TRACE_FROBENIUS_QSERIES = prove
 (`!p f. prime p /\
         (?a. (!n. integer(a n)) /\
              !z. &0 < Im z
                  ==> ((\n. Cx(a n) * nome (&1) z pow n) sums f z) (from 0))
         ==> ?c. (!n. integer(c n)) /\
                 !z. &0 < Im z
                     ==> ((\n. Cx(&p * c n) * nome (&1) z pow n) sums
                          nome (&1) z pow (p - 1) *
                          (hasse_trace p f z -
                           f z pow p * hasse_trace p (\z. Cx(&1)) z))
                         (from 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_GE_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[HSTR_NOME_POW_HASSE_TRACE_FROBENIUS] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`h:real`; `f:complex->complex`; `\z. Cx(&d) * (f:complex->complex) z`;
    `b:real`; `d:num`] HSTR_INTEGER_QSERIES_MUL_NUM)) THEN
  MATCH_MP_TAC INTEGER_QSERIES_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGER_QSERIES_MUL THEN ASM_SIMP_TAC[REAL_LT_01;
      HSTR_QSERIES_DISCRIMINANT_QUOTIENT] THEN
    MATCH_MP_TAC HSTR_INTEGER_QSERIES_DIV_NUM THEN
    ASM_SMT_TAC[INTEGER_QSERIES_FROBENIUS];
    MATCH_MP_TAC INTEGER_QSERIES_CMUL THEN
    SIMP_TAC[INTEGER_CLOSED] THEN
    MATCH_MP_TAC INTEGER_QSERIES_MUL THEN REWRITE_TAC[REAL_LT_01] THEN
    CONJ_TAC THENL
     [MP_TAC(CONJUNCT1 INTEGER_QSERIES_MODULAR_DISCRIMINANT) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC QSFR_INTEGER_NOME_POW_MUL THEN
    MATCH_MP_TAC INTEGER_QSERIES_SUB THEN ASM_SIMP_TAC[HSTR_QSERIES_TRACE;
      INTEGER_QSERIES_MUL; REAL_LT_01; INTEGER_QSERIES_POW;
      INTEGER_QSERIES_CONST; INTEGER_CLOSED]]);;
