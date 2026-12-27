(* ========================================================================= *)
(* The Weierstrass sigma function of a lattice in the complex plane.         *)
(*                                                                           *)
(*   weierstrass_factor w     the primary factor (1 - w) exp(w + w^2 / 2)    *)
(*   lattice_sigma w1 w2 z    z times the product of the factors of z / l    *)
(*                            over the nonzero lattice points l              *)
(*   lattice_sigma_cofactor w1 w2 z   that product, sigma(z) / z: the limit  *)
(*                            of the products lattice_sigma_product over     *)
(*                            the boxes max(|m|,|n|) <= N                    *)
(*   lattice_psi w1 w2 l      1 if l / 2 is a lattice point, otherwise -1    *)
(*                                                                           *)
(* The lattice, the functions wp and zeta and the quasi-periods eta are      *)
(* those of Modular/weierstrass.ml.                                          *)
(*                                                                           *)
(* The product: for z in a disc, the finite products of factors over sets of *)
(* nonzero lattice points are bounded, and they are close to 1 for sets      *)
(* outside a large box (LATTICE_FACTOR_PRODUCT_BOUND,                        *)
(* LATTICE_FACTOR_PRODUCT_TAIL), because |E(w) - 1| <=                       *)
(* |w|^3 exp(|w| + |w|^2 / 2) for the primary factor E                       *)
(* (WEIERSTRASS_FACTOR_BOUND). So the partial products converge uniformly on *)
(* discs (LATTICE_SIGMA_PRODUCT_UNIFORM); sigma is entire                    *)
(* (HOLOMORPHIC_ON_LATTICE_SIGMA) and odd (LATTICE_SIGMA_NEG), its zeros are *)
(* exactly the lattice points (LATTICE_SIGMA_EQ_0), and its logarithmic      *)
(* derivative is zeta: sigma' = sigma zeta off the lattice                   *)
(* (HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA).                                   *)
(*                                                                           *)
(* Quasi-periodicity (LATTICE_SIGMA_PERIODIC): for lattice points l,         *)
(* sigma(z + l) = psi(l) exp(eta(l) (z + l / 2)) sigma(z).                   *)
(*                                                                           *)
(* The addition formula (LATTICE_SIGMA_ADDITION): for u and v off the        *)
(* lattice, sigma(u + v) sigma(u - v) =                                      *)
(* -sigma(u)^2 sigma(v)^2 (wp(u) - wp(v)). For fixed v the difference of the *)
(* two sides divided by sigma(u)^2 is elliptic in u with a removable         *)
(* singularity at the origin, hence constant, and it vanishes at u = v.      *)
(* Consequences: wp(u) = wp(v) exactly when u + v or u - v is a lattice      *)
(* point (LATTICE_WP_EQ); the duplication formula sigma(2 z) =               *)
(* -wp'(z) sigma(z)^4 (LATTICE_SIGMA_DUPLICATION); the values of wp at the   *)
(* half periods w1 / 2, w2 / 2 and (w1 + w2) / 2 are distinct roots of       *)
(* 4 x^3 - g2 x - g3 (LATTICE_WP_HALF_PERIODS_DISTINCT,                      *)
(* LATTICE_WP_HALF_PERIOD_ROOT), so that g2^3 - 27 g3^2 is not zero          *)
(* (LATTICE_DISCRIMINANT_NZ).                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 60 of the 75 theorems of this file are kept.  *)

needs "Modular/weierstrass.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Weierstrass primary factor (1 - w) exp(w + w^2 / 2).                  *)
(* ------------------------------------------------------------------------- *)

let weierstrass_factor = new_definition
 `weierstrass_factor w = (Cx(&1) - w) * cexp(w + w pow 2 / Cx(&2))`;;

let WEIERSTRASS_FACTOR_0 = prove
 (`weierstrass_factor(Cx(&0)) = Cx(&1)`,
  REWRITE_TAC[weierstrass_factor; COMPLEX_POW_ZERO; ARITH_EQ; complex_div;
              COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; CEXP_0] THEN
  CONV_TAC COMPLEX_RING);;

let WEIERSTRASS_FACTOR_EQ_0 = prove
 (`!w. weierstrass_factor w = Cx(&0) <=> w = Cx(&1)`,
  REWRITE_TAC[weierstrass_factor; COMPLEX_ENTIRE; CEXP_NZ] THEN
  CONV_TAC COMPLEX_RING);;

let HAS_COMPLEX_DERIVATIVE_WEIERSTRASS_FACTOR = prove
 (`!w. (weierstrass_factor has_complex_derivative
        --(w pow 2) * cexp(w + w pow 2 / Cx(&2))) (at w)`,
  GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[GSYM FUN_EQ_THM; ETA_AX] weierstrass_factor] THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_FIELD);;

let HOLOMORPHIC_ON_WEIERSTRASS_FACTOR = prove
 (`!s. weierstrass_factor holomorphic_on s`,
  ASM_SMT_TAC[holomorphic_on; HAS_COMPLEX_DERIVATIVE_WEIERSTRASS_FACTOR;
    HAS_COMPLEX_DERIVATIVE_AT_WITHIN]);;

let WEIERSTRASS_FACTOR_BOUND = prove
 (`!w. norm(weierstrass_factor w - Cx(&1)) <=
       norm w pow 3 * exp(norm w + norm w pow 2 / &2)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`weierstrass_factor`;
    `\t. --(t pow 2) * cexp(t + t pow 2 / Cx(&2))`;
    `cball(Cx(&0),norm(w:complex))`;
    `norm(w:complex) pow 2 * exp(norm w + norm w pow 2 / &2)`]
   COMPLEX_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_CBALL] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:complex` THEN
    REWRITE_TAC[IN_CBALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
    DISCH_TAC THEN
    SIMP_TAC[HAS_COMPLEX_DERIVATIVE_AT_WITHIN;
      HAS_COMPLEX_DERIVATIVE_WEIERSTRASS_FACTOR; COMPLEX_NORM_MUL; NORM_NEG;
      COMPLEX_NORM_POW; NORM_CEXP] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_POW_LE2; NORM_POS_LE; REAL_POW_LE; REAL_EXP_POS_LE;
                 REAL_EXP_MONO_LE] THEN
    TRANS_TAC REAL_LE_TRANS `norm(t + t pow 2 / Cx(&2))` THEN CONJ_TAC THENL
     [MP_TAC(SPEC `t + t pow 2 / Cx(&2)` COMPLEX_NORM_GE_RE_IM) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) <= x /\ norm(b:complex) <= y
      ==> norm(a + b) <= x + y`) THEN
    ASM_SMT_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
      REAL_LE_DIV2_EQ; REAL_POW_LE2; NORM_POS_LE];
    ASM_SMT_TAC[IN_CBALL; dist; COMPLEX_SUB_LZERO; COMPLEX_SUB_RZERO; NORM_NEG;
      COMPLEX_NORM_0; NORM_POS_LE; WEIERSTRASS_FACTOR_0]]);;

(* ------------------------------------------------------------------------- *)
(* The majorant 1 / max(|m|,|n|)^3: bounded finite sums and small tails.     *)
(* ------------------------------------------------------------------------- *)

let INT_PAIRS_INV_CUBE_BOUND = prove
 (`?B. !u. FINITE u
           ==> sum u (\p. inv(max (abs(real_of_int(FST p)))
                                  (abs(real_of_int(SND p))) pow 3)) <= B`,
  MP_TAC(SPECL [`&1`; `3`] INT_PAIRS_INV_POW_SUMMABLE) THEN
  REWRITE_TAC[LE_REFL; REAL_MUL_LID; FAMILY_SUMMABLE_BOUNDED; SUBSET_UNIV;
              NORM_LIFT; REAL_ABS_INV; REAL_ABS_POW;
              REAL_ARITH `abs(max (abs a) (abs b)) = max (abs a) (abs b)`]);;

let INT_PAIRS_INV_CUBE_TAIL = prove
 (`!e. &0 < e
       ==> ?N0. !u. FINITE u /\ (!p. p IN u ==> ~(p IN int_box N0))
                    ==> sum u (\p. inv(max (abs(real_of_int(FST p)))
                                           (abs(real_of_int(SND p))) pow 3))
                        < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `3`] INT_PAIRS_INV_POW_SUMMABLE) THEN
  REWRITE_TAC[LE_REFL; REAL_MUL_LID; FAMILY_SUMMABLE_CAUCHY] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[SUBSET_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int#int->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INT_BOX_EXHAUSTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (MP_TAC o SPEC `N0:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  EXISTS_TAC `N0:num` THEN X_GEN_TAC `u:int#int->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:int#int->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[LIFT_SUM; o_DEF; NORM_LIFT]);;

let LATTICE_FACTOR_TERM_BOUND = prove
 (`!w1 w2 R.
        lattice_basis w1 w2
        ==> ?C. &0 <= C /\
                !z p. norm z <= R /\ ~(p = (&0,&0))
                      ==> norm(weierstrass_factor(z / lattice_point w1 w2 p) -
                               Cx(&1))
                          <= C * inv(max (abs(real_of_int(FST p)))
                                         (abs(real_of_int(SND p))) pow 3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o
    MATCH_MP LATTICE_POINT_LOWER_BOUND) THEN
  ABBREV_TAC `r = abs R / d` THEN
  SUBGOAL_THEN `&0 <= r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `r pow 3 * exp(r + r pow 2 / &2)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; `m:int`; `n:int`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL INT_PAIR_MAX_GE_1) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `n:int`]) THEN
  ABBREV_TAC `M = max (abs(real_of_int m)) (abs(real_of_int n))` THEN
  ABBREV_TAC `l = lattice_point w1 w2 (m,n)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `norm(z / l:complex) <= r / M` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_DIV] THEN
    SUBGOAL_THEN `r / M = abs R / (d * M)` SUBST1_TAC THENL
     [ASM_SMT_TAC[real_div; REAL_INV_MUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[real_div; REAL_LE_MUL2; NORM_POS_LE; REAL_LE_INV_EQ;
      REAL_LE_INV2; REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `r / M <= r` ASSUME_TAC THENL
   [REWRITE_TAC[real_div] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_INV_LE_1];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `norm(z / l:complex) pow 3 * exp(norm(z / l:complex)
    + norm(z / l:complex) pow 2 / &2)` THEN
  REWRITE_TAC[WEIERSTRASS_FACTOR_BOUND] THEN
  SUBGOAL_THEN
   `(r pow 3 * exp(r + r pow 2 / &2)) * inv(M pow 3) =
    (r / M) pow 3 * exp(r + r pow 2 / &2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_DIV; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; REAL_POW_LE2; NORM_POS_LE; REAL_POW_LE;
    REAL_EXP_POS_LE; REAL_EXP_MONO_LE; REAL_LE_ADD2; REAL_LE_DIV2_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Finite products of Weierstrass factors over nonzero lattice points:       *)
(* a uniform bound, and tails uniformly close to 1, for z in a disc.         *)
(* ------------------------------------------------------------------------- *)

let LATTICE_FACTOR_SUM_BOUND = prove
 (`!w1 w2 R.
        lattice_basis w1 w2
        ==> ?C. &0 <= C /\
                !u z. FINITE u /\ ~((&0,&0) IN u) /\ norm z <= R
                      ==> sum u (\p. norm(weierstrass_factor
                                           (z / lattice_point w1 w2 p) -
                                          Cx(&1)))
                          <= C * sum u (\p. inv(max (abs(real_of_int(FST p)))
                                                 (abs(real_of_int(SND p)))
                                                pow 3))`,
  ASM_SMT_TAC[LATTICE_FACTOR_TERM_BOUND; SUM_LMUL; SUM_LE]);;

let LATTICE_FACTOR_PRODUCT_BOUND = prove
 (`!w1 w2 R.
        lattice_basis w1 w2
        ==> ?B. &0 < B /\
                !u z. FINITE u /\ ~((&0,&0) IN u) /\ norm z <= R
                      ==> norm(cproduct u
                                (\p. weierstrass_factor
                                      (z / lattice_point w1 w2 p)))
                          <= B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC o SPEC `R:real` o
    MATCH_MP LATTICE_FACTOR_SUM_BOUND) THEN
  X_CHOOSE_TAC `B0:real` INT_PAIRS_INV_CUBE_BOUND THEN
  EXISTS_TAC `exp(C * B0)` THEN ASM_SMT_TAC[REAL_EXP_POS_LT;
    NORM_CPRODUCT_EXP_SUM_BOUND; REAL_EXP_MONO_LE; REAL_LE_TRANS;
    REAL_LE_LMUL]);;

let LATTICE_FACTOR_PRODUCT_TAIL = prove
 (`!w1 w2 R e.
        lattice_basis w1 w2 /\ &0 < e
        ==> ?N0. !u z. FINITE u /\ (!p. p IN u ==> ~(p IN int_box N0)) /\
                       norm z <= R
                       ==> norm(cproduct u
                                 (\p. weierstrass_factor
                                       (z / lattice_point w1 w2 p)) -
                                Cx(&1)) < e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC o SPEC `R:real` o
    MATCH_MP LATTICE_FACTOR_SUM_BOUND) THEN
  MP_TAC(SPEC `min (&1) e / (&4 * (C + &1))` INT_PAIRS_INV_CUBE_TAIL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((&0:int,&0:int) IN u)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_INT_BOX];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = sum u (\p:int#int. inv(max (abs(real_of_int(FST p)))
                                  (abs(real_of_int(SND p))) pow 3))` THEN
  SUBGOAL_THEN `&0 <= C * t /\ C * t <= min (&1) e / &4`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LT_RDIV_EQ; SUM_POS_LE;
      REAL_LE_INV_EQ; REAL_POW_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p. weierstrass_factor(z / lattice_point w1 w2 p)`;
    `u:int#int->bool`] NORM_CPRODUCT_EXP_SUM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `b < e ==> a <= b ==> a < e`) THEN
  TRANS_TAC REAL_LET_TRANS `exp(C * t) - &1` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `a - &1 <= b - &1 <=> a <= b`;
                REAL_EXP_MONO_LE] THEN
    EXPAND_TAC "t" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC `C * t:real` REAL_EXP_BOUND_LEMMA) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The partial products over boxes, and the sigma function.                  *)
(* ------------------------------------------------------------------------- *)

let lattice_sigma_product = new_definition
 `lattice_sigma_product w1 w2 N z =
        cproduct (int_box N DELETE (&0,&0))
                 (\p. weierstrass_factor(z / lattice_point w1 w2 p))`;;

let lattice_sigma_cofactor = new_definition
 `lattice_sigma_cofactor w1 w2 z =
        lim sequentially (\N. lattice_sigma_product w1 w2 N z)`;;

let lattice_sigma = new_definition
 `lattice_sigma w1 w2 z = z * lattice_sigma_cofactor w1 w2 z`;;

let LATTICE_SIGMA_PRODUCT_ALT = prove
 (`!w1 w2 N.
        lattice_sigma_product w1 w2 N =
        \z. cproduct (int_box N DELETE (&0,&0))
                     (\p. weierstrass_factor(z / lattice_point w1 w2 p))`,
  REWRITE_TAC[FUN_EQ_THM; lattice_sigma_product]);;

let LATTICE_SIGMA_PRODUCT_SPLIT = prove
 (`!w1 w2 M N z.
        M <= N
        ==> lattice_sigma_product w1 w2 N z =
            lattice_sigma_product w1 w2 M z *
            cproduct (int_box N DIFF int_box M)
                     (\p. weierstrass_factor(z / lattice_point w1 w2 p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_sigma_product] THEN
  TRANS_TAC EQ_TRANS `cproduct ((int_box M DELETE (&0,&0)) UNION (int_box N
    DIFF int_box M)) (\p. weierstrass_factor(z / lattice_point w1 w2 p))` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[INT_BOX_MONO; IN_INT_BOX];
    MATCH_MP_TAC CPRODUCT_UNION THEN
    SIMP_TAC[FINITE_DELETE; FINITE_DIFF; INT_BOX_FINITE] THEN SET_TAC[]]);;

let LATTICE_SIGMA_PRODUCT_BOUND = prove
 (`!w1 w2 R.
        lattice_basis w1 w2
        ==> ?B. &0 < B /\
                !N z. norm z <= R
                      ==> norm(lattice_sigma_product w1 w2 N z) <= B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `R:real` o
    MATCH_MP LATTICE_FACTOR_PRODUCT_BOUND) THEN
  ASM_SMT_TAC[lattice_sigma_product; FINITE_DELETE; INT_BOX_FINITE]);;

let LATTICE_SIGMA_PRODUCT_CAUCHY = prove
 (`!w1 w2 R e.
        lattice_basis w1 w2 /\ &0 < e
        ==> ?N0. !M N z. N0 <= M /\ M <= N /\ norm z <= R
                         ==> norm(lattice_sigma_product w1 w2 N z -
                                  lattice_sigma_product w1 w2 M z) < e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o SPEC `R:real` o
    MATCH_MP LATTICE_SIGMA_PRODUCT_BOUND) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `R:real`; `(e:real) / B`]
    LATTICE_FACTOR_PRODUCT_TAIL) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_SIGMA_PRODUCT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_RING `a * b - a = a * (b - Cx(&1))`;
              COMPLEX_NORM_MUL] THEN
  TRANS_TAC REAL_LET_TRANS `B * norm(cproduct (int_box N DIFF int_box M) (\p.
    weierstrass_factor(z / lattice_point w1 w2 p)) - Cx(&1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[NORM_POS_LE]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[FINITE_DIFF; INT_BOX_FINITE; INT_BOX_MONO]);;

let LATTICE_SIGMA_PRODUCT_LIM = prove
 (`!w1 w2 z.
        lattice_basis w1 w2
        ==> ((\N. lattice_sigma_product w1 w2 N z) -->
             lattice_sigma_cofactor w1 w2 z) sequentially`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_sigma_cofactor; lim] THEN
  CONV_TAC SELECT_CONV THEN
  REWRITE_TAC[CONVERGENT_EQ_CAUCHY; cauchy; GE] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `norm(z:complex)`; `e:real`]
    LATTICE_SIGMA_PRODUCT_CAUCHY) THEN
  ASM_SMT_TAC[DIST_SYM; dist]);;

let LATTICE_SIGMA_PRODUCT_UNIFORM = prove
 (`!w1 w2 R e.
        lattice_basis w1 w2 /\ &0 < e
        ==> ?N0. !N z. N0 <= N /\ norm z <= R
                       ==> norm(lattice_sigma_product w1 w2 N z -
                                lattice_sigma_cofactor w1 w2 z) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `R:real`; `e / &2`]
    LATTICE_SIGMA_PRODUCT_CAUCHY) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N0:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`M:num`; `z:complex`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < e /\ x <= e / &2 ==> x < e`) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC
   `\N. lattice_sigma_product w1 w2 N z -
        lattice_sigma_product w1 w2 M z` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LIM_SUB; LATTICE_SIGMA_PRODUCT_LIM; LIM_CONST];
    ASM_SMT_TAC[EVENTUALLY_SEQUENTIALLY]]);;

let LATTICE_SIGMA_PRODUCT_UNIFORM_CBALL = prove
 (`!w1 w2 x d e.
        lattice_basis w1 w2 /\ &0 < e
        ==> eventually
             (\n. !y. y IN cball(x,d)
                      ==> norm(lattice_sigma_product w1 w2 n y -
                               lattice_sigma_cofactor w1 w2 y) < e)
             sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `norm(x:complex) + d`; `e:real`]
    LATTICE_SIGMA_PRODUCT_UNIFORM) THEN
  ASM_REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N0:num` THEN DISCH_TAC THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `y:complex` THEN
  REWRITE_TAC[IN_CBALL] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `dist(x:complex,y) <= d` THEN
  CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* The cofactor sigma(z) / z is entire, even and 1 at the origin.            *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_WEIERSTRASS_FACTOR_DIV = prove
 (`!l s. (\z. weierstrass_factor(z / l)) holomorphic_on s`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\z:complex. z / l`; `weierstrass_factor`;
                 `s:complex->bool`] HOLOMORPHIC_ON_COMPOSE) THEN
  REWRITE_TAC[o_DEF; HOLOMORPHIC_ON_WEIERSTRASS_FACTOR] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[complex_div; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ID;
           HOLOMORPHIC_ON_CONST]);;

let HOLOMORPHIC_ON_LATTICE_SIGMA_PRODUCT = prove
 (`!w1 w2 N s. lattice_sigma_product w1 w2 N holomorphic_on s`,
  ASM_SIMP_TAC[LATTICE_SIGMA_PRODUCT_ALT; HOLOMORPHIC_ON_CPRODUCT;
    FINITE_DELETE; INT_BOX_FINITE; HOLOMORPHIC_ON_WEIERSTRASS_FACTOR_DIV]);;

let HOLOMORPHIC_ON_LATTICE_SIGMA_COFACTOR = prove
 (`!w1 w2 s. lattice_basis w1 w2
             ==> lattice_sigma_cofactor w1 w2 holomorphic_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
  EXISTS_TAC `(:complex)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  MATCH_MP_TAC HOLOMORPHIC_UNIFORM_SEQUENCE THEN
  EXISTS_TAC `lattice_sigma_product w1 w2` THEN
  ASM_SMT_TAC[OPEN_UNIV; HOLOMORPHIC_ON_LATTICE_SIGMA_PRODUCT; REAL_LT_01;
    LATTICE_SIGMA_PRODUCT_UNIFORM_CBALL]);;

let LATTICE_SIGMA_PRODUCT_0 = prove
 (`!w1 w2 N. lattice_sigma_product w1 w2 N (Cx(&0)) = Cx(&1)`,
  ASM_SMT_TAC[lattice_sigma_product; complex_div; COMPLEX_MUL_LZERO;
    WEIERSTRASS_FACTOR_0; CPRODUCT_EQ_1]);;

let LATTICE_SIGMA_COFACTOR_0 = prove
 (`!w1 w2. lattice_sigma_cofactor w1 w2 (Cx(&0)) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[lattice_sigma_cofactor; LATTICE_SIGMA_PRODUCT_0] THEN
  MATCH_MP_TAC TENDSTO_LIM THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; LIM_CONST]);;

let LATTICE_SIGMA_0 = prove
 (`!w1 w2. lattice_sigma w1 w2 (Cx(&0)) = Cx(&0)`,
  REWRITE_TAC[lattice_sigma; COMPLEX_MUL_LZERO]);;

let LATTICE_SIGMA_PRODUCT_NEG = prove
 (`!w1 w2 N z.
        lattice_sigma_product w1 w2 N (--z) = lattice_sigma_product w1 w2 N z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lattice_sigma_product] THEN
  SUBGOAL_THEN
   `int_box N DELETE (&0,&0) =
    IMAGE (\p:int#int. (--FST p,--SND p)) (int_box N DELETE (&0,&0))`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th])
  THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; EXISTS_PAIR_THM;
                IN_DELETE; PAIR_EQ; IN_INT_BOX] THEN
    ASM_SMT_TAC[INT_ABS_NEG];
    ALL_TAC] THEN
  ASM_SMT_TAC[CPRODUCT_IMAGE; CPRODUCT_EQ; o_THM;
    LATTICE_POINT_NEG; complex_div; COMPLEX_INV_NEG; COMPLEX_MUL_LNEG;
    COMPLEX_MUL_RNEG]);;

let LATTICE_SIGMA_COFACTOR_NEG = prove
 (`!w1 w2 z.
        lattice_sigma_cofactor w1 w2 (--z) = lattice_sigma_cofactor w1 w2 z`,
  REWRITE_TAC[lattice_sigma_cofactor; LATTICE_SIGMA_PRODUCT_NEG]);;

let LATTICE_SIGMA_NEG = prove
 (`!w1 w2 z. lattice_sigma w1 w2 (--z) = --(lattice_sigma w1 w2 z)`,
  REWRITE_TAC[lattice_sigma; LATTICE_SIGMA_COFACTOR_NEG;
              COMPLEX_MUL_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of sigma are exactly the lattice points.                        *)
(* ------------------------------------------------------------------------- *)

let LATTICE_SIGMA_PRODUCT_EQ_0 = prove
 (`!w1 w2 N z.
        lattice_basis w1 w2
        ==> (lattice_sigma_product w1 w2 N z = Cx(&0) <=>
             ?p. p IN int_box N /\ ~(p = (&0,&0)) /\
                 z = lattice_point w1 w2 p)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[lattice_sigma_product; CPRODUCT_EQ_0; FINITE_DELETE;
           INT_BOX_FINITE; IN_DELETE; WEIERSTRASS_FACTOR_EQ_0;
           GSYM CONJ_ASSOC] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `p:int#int` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `p:int#int = (&0,&0)` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_POINT_EQ_0_PAIR) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let LATTICE_SIGMA_COFACTOR_EQ_0 = prove
 (`!w1 w2 z.
        lattice_basis w1 w2
        ==> (lattice_sigma_cofactor w1 w2 z = Cx(&0) <=>
             z IN period_lattice w1 w2 /\ ~(z = Cx(&0)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `norm(z:complex)`; `&1 / &2`]
      LATTICE_FACTOR_PRODUCT_TAIL) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
    SUBGOAL_THEN `~(lattice_sigma_product w1 w2 N0 z = Cx(&0))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[LATTICE_SIGMA_PRODUCT_EQ_0; LATTICE_POINT_IN_PERIOD_LATTICE;
       LATTICE_POINT_EQ_0_PAIR];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN
    TRANS_TAC REAL_LTE_TRANS `norm(lattice_sigma_product w1 w2 N0 z) / &2` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_HALF; COMPLEX_NORM_NZ]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_LBOUND) THEN
    EXISTS_TAC `\N. lattice_sigma_product w1 w2 N z` THEN
    ASM_SIMP_TAC[LATTICE_SIGMA_PRODUCT_LIM; TRIVIAL_LIMIT_SEQUENTIALLY;
      EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N0:num` THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LATTICE_SIGMA_PRODUCT_SPLIT; COMPLEX_NORM_MUL; real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`int_box N DIFF int_box N0`; `z:complex`]) THEN
    SIMP_TAC[FINITE_DIFF; INT_BOX_FINITE; IN_DIFF; REAL_LE_REFL] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) = &1
      ==> norm(q - a) < &1 / &2 ==> inv(&2) <= norm q`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    REWRITE_TAC[IN_PERIOD_LATTICE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    EXISTS_TAC
     `\N. lattice_sigma_product w1 w2 N (lattice_point w1 w2 (m,n))` THEN
    ASM_SIMP_TAC[LATTICE_SIGMA_PRODUCT_LIM; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC LIM_EVENTUALLY THEN ASM_SMT_TAC[EVENTUALLY_SEQUENTIALLY;
      INT_BOX_EXHAUSTS; FINITE_SING; LATTICE_SIGMA_PRODUCT_EQ_0;
      LATTICE_POINT_EQ_0_PAIR]]);;

let LATTICE_SIGMA_EQ_0 = prove
 (`!w1 w2 z.
        lattice_basis w1 w2
        ==> (lattice_sigma w1 w2 z = Cx(&0) <=> z IN period_lattice w1 w2)`,
  ASM_SMT_TAC[lattice_sigma; COMPLEX_ENTIRE; LATTICE_SIGMA_COFACTOR_EQ_0;
    PERIOD_LATTICE_0]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative of sigma is zeta.                              *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_WEIERSTRASS_FACTOR_DIV = prove
 (`!l z. ~(l = Cx(&0)) /\ ~(z = l)
         ==> ((\z. weierstrass_factor(z / l)) has_complex_derivative
              weierstrass_factor(z / l) *
              (inv(z - l) + inv l + z / l pow 2)) (at z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[weierstrass_factor] THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY UNDISCH_TAC [`~(l = Cx(&0))`; `~(z:complex = l)`] THEN
  CONV_TAC COMPLEX_FIELD);;

let HAS_COMPLEX_DERIVATIVE_LATTICE_FACTOR_PRODUCT = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2 DELETE Cx(&0))
        ==> !u. FINITE u
                ==> ~((&0,&0) IN u)
                    ==> ((\z. cproduct u
                               (\p. weierstrass_factor
                                     (z / lattice_point w1 w2 p)))
                         has_complex_derivative
                         cproduct u
                          (\p. weierstrass_factor
                                (z / lattice_point w1 w2 p)) *
                         vsum u
                          (\p. inv(z - lattice_point w1 w2 p) +
                               inv(lattice_point w1 w2 p) +
                               z / lattice_point w1 w2 p pow 2)) (at z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CPRODUCT_CLAUSES; VSUM_CLAUSES; COMPLEX_VEC_0;
                COMPLEX_MUL_RZERO; HAS_COMPLEX_DERIVATIVE_CONST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:int#int`; `u:int#int->bool`] THEN
  REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES; VSUM_CLAUSES] THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z. weierstrass_factor(z / lattice_point w1 w2 q)`;
    `weierstrass_factor(z / lattice_point w1 w2 q) *
     (inv(z - lattice_point w1 w2 q) + inv(lattice_point w1 w2 q) +
      z / lattice_point w1 w2 q pow 2)`;
    `\z. cproduct u (\p. weierstrass_factor(z / lattice_point w1 w2 p))`;
    `cproduct u (\p. weierstrass_factor(z / lattice_point w1 w2 p)) *
     vsum u (\p. inv(z - lattice_point w1 w2 p) +
                 inv(lattice_point w1 w2 p) +
                 z / lattice_point w1 w2 p pow 2)`;
    `z:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_WEIERSTRASS_FACTOR_DIV;
     LATTICE_POINT_EQ_0_PAIR; LATTICE_POINT_IN_PERIOD_LATTICE];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING]);;

let HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA_COFACTOR = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2 DELETE Cx(&0))
        ==> (lattice_sigma_cofactor w1 w2 has_complex_derivative
             lattice_sigma_cofactor w1 w2 z *
             (lattice_zeta w1 w2 z - inv z)) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`lattice_sigma_product w1 w2`;
    `\N z. lattice_sigma_product w1 w2 N z *
           vsum (int_box N DELETE (&0,&0))
                (\p. inv(z - lattice_point w1 w2 p) +
                     inv(lattice_point w1 w2 p) +
                     z / lattice_point w1 w2 p pow 2)`;
    `lattice_sigma_cofactor w1 w2`;
    `(:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0))`]
   HAS_COMPLEX_DERIVATIVE_UNIFORM_SEQUENCE) THEN
  ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; IN_DIFF; IN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_LATTICE_FACTOR_PRODUCT; FINITE_DELETE;
       INT_BOX_FINITE; LATTICE_SIGMA_PRODUCT_ALT];
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `(:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0))`
        OPEN_CONTAINS_CBALL) THEN
      ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; IN_DIFF; IN_UNIV;
        LATTICE_SIGMA_PRODUCT_UNIFORM_CBALL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':complex->complex`
   (MP_TAC o SPEC `z:complex`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `lattice_sigma_cofactor w1 w2 z * (lattice_zeta w1 w2 z - inv z) =
    (g':complex->complex) z`
  SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\N. lattice_sigma_product w1 w2 N z *
        vsum (int_box N DELETE (&0,&0))
             (\p. inv(z - lattice_point w1 w2 p) +
                  inv(lattice_point w1 w2 p) +
                  z / lattice_point w1 w2 p pow 2)` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN
  ASM_SIMP_TAC[LATTICE_SIGMA_PRODUCT_LIM; lattice_zeta;
    COMPLEX_RING `(a + b) - a:complex = b`] THEN
  MATCH_MP_TAC FAMILY_SUMS_EXHAUSTION THEN
  EXISTS_TAC `(:int#int) DELETE (&0,&0)` THEN
  REWRITE_TAC[FINITE_DELETE; INT_BOX_FINITE; FAMILY_SUMS_FAMILY_SUM] THEN
  ASM_SMT_TAC[LATTICE_ZETA_FAMILY; INT_BOX_EXHAUSTS]);;

let HOLOMORPHIC_ON_LATTICE_SIGMA = prove
 (`!w1 w2 s. lattice_basis w1 w2 ==> lattice_sigma w1 w2 holomorphic_on s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[GSYM FUN_EQ_THM; ETA_AX] lattice_sigma] THEN
  ASM_SMT_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ID;
    HOLOMORPHIC_ON_LATTICE_SIGMA_COFACTOR]);;

let HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2)
        ==> (lattice_sigma w1 w2 has_complex_derivative
             lattice_sigma w1 w2 z * lattice_zeta w1 w2 z) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[PERIOD_LATTICE_0]; ALL_TAC] THEN
  REWRITE_TAC[REWRITE_RULE[GSYM FUN_EQ_THM; ETA_AX] lattice_sigma] THEN
  MP_TAC(ISPECL
   [`\z:complex. z`; `Cx(&1)`; `lattice_sigma_cofactor w1 w2`;
    `lattice_sigma_cofactor w1 w2 z * (lattice_zeta w1 w2 z - inv z)`;
    `z:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA_COFACTOR; IN_DELETE];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The quasi-periodicity of sigma.                                           *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_QUOTIENT_ZERO = prove
 (`!f g a z.
        (f has_complex_derivative f z * a) (at z) /\
        (g has_complex_derivative g z * a) (at z) /\ ~(g z = Cx(&0))
        ==> ((\z. f z / g z) has_complex_derivative Cx(&0)) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `(f:complex->complex) z * a`;
    `g:complex->complex`; `(g:complex->complex) z * a`; `z:complex`]
   HAS_COMPLEX_DERIVATIVE_DIV_AT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let LATTICE_SIGMA_PERIODIC_LEMMA = prove
 (`!w1 w2 l.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2
        ==> ?c. !z. lattice_sigma w1 w2 (z + l) =
                    c * cexp(lattice_eta w1 w2 l * (z + l / Cx(&2))) *
                    lattice_sigma w1 w2 z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. lattice_sigma w1 w2 (z + l) /
         (cexp(lattice_eta w1 w2 l * (z + l / Cx(&2))) *
          lattice_sigma w1 w2 z)`;
    `(:complex) DIFF period_lattice w1 w2`]
   HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT) THEN
  ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; CONNECTED_DIFF_PERIOD_LATTICE;
               IN_DIFF; IN_UNIV] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_QUOTIENT_ZERO THEN
    EXISTS_TAC `lattice_zeta w1 w2 z + lattice_eta w1 w2 l` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[LATTICE_ZETA_PERIODIC; HAS_COMPLEX_DERIVATIVE_SHIFT;
       HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA; PERIOD_LATTICE_ADD_EQ];
      MP_TAC(ISPECL
       [`\z. cexp(lattice_eta w1 w2 l * (z + l / Cx(&2)))`;
        `cexp(lattice_eta w1 w2 l * (z + l / Cx(&2))) *
         lattice_eta w1 w2 l`;
        `lattice_sigma w1 w2`;
        `lattice_sigma w1 w2 z * lattice_zeta w1 w2 z`; `z:complex`]
       HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
      ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA] THEN
      ANTS_TAC THENL
       [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[COMPLEX_ENTIRE; CEXP_NZ; LATTICE_SIGMA_EQ_0]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `z IN period_lattice w1 w2` THENL
   [ASM_SMT_TAC[COMPLEX_MUL_RZERO; LATTICE_SIGMA_EQ_0; PERIOD_LATTICE_ADD];
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `~(cexp(lattice_eta w1 w2 l * (z + l / Cx(&2))) *
        lattice_sigma w1 w2 z = Cx(&0))`
    MP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_ENTIRE; CEXP_NZ; LATTICE_SIGMA_EQ_0]; ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD]);;

let LATTICE_SIGMA_PERIODIC_SQUARE = prove
 (`!w1 w2 l c.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2 /\
        (!z. lattice_sigma w1 w2 (z + l) =
             c * cexp(lattice_eta w1 w2 l * (z + l / Cx(&2))) *
             lattice_sigma w1 w2 z)
        ==> c pow 2 = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `--((w1 + w2) / Cx(&2) + l)`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(w1 + w2) / Cx(&2)`) THEN
  REWRITE_TAC[COMPLEX_RING `--(z + l) + l:complex = --z`;
              COMPLEX_RING
               `e * (--(z + l) + l / Cx(&2)) = --(e * (z + l / Cx(&2)))`;
              LATTICE_SIGMA_NEG; CEXP_NEG] THEN
  MP_TAC(SPEC `lattice_eta w1 w2 l * ((w1 + w2) / Cx(&2) + l / Cx(&2))`
    CEXP_NZ) THEN
  SUBGOAL_THEN `~(lattice_sigma w1 w2 ((w1 + w2) / Cx(&2)) = Cx(&0))`
  MP_TAC THENL
   [ASM_SIMP_TAC[LATTICE_SIGMA_EQ_0; LATTICE_HALF_PERIODS]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

let LATTICE_SIGMA_PERIODIC_DOUBLE = prove
 (`!w1 w2 l z.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2
        ==> lattice_sigma w1 w2 (z + (l + l)) =
            cexp(lattice_eta w1 w2 (l + l) * (z + (l + l) / Cx(&2))) *
            lattice_sigma w1 w2 z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_SIGMA_PERIODIC_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  MP_TAC(SPEC_ALL LATTICE_SIGMA_PERIODIC_SQUARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[LATTICE_ETA_ADD; COMPLEX_RING `z + (l + l):complex = (z + l) +
    l`] THEN
  SUBGOAL_THEN
   `(lattice_eta w1 w2 l + lattice_eta w1 w2 l) * (z + (l + l) / Cx(&2)) =
    lattice_eta w1 w2 l * ((z + l) + l / Cx(&2)) +
    lattice_eta w1 w2 l * (z + l / Cx(&2))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[CEXP_ADD] THEN UNDISCH_TAC `c pow 2 = Cx(&1)` THEN
  CONV_TAC COMPLEX_RING);;

let lattice_psi = new_definition
 `lattice_psi w1 w2 l =
        if l / Cx(&2) IN period_lattice w1 w2 then Cx(&1) else --Cx(&1)`;;

let LATTICE_PSI_NZ = prove
 (`!w1 w2 l. ~(lattice_psi w1 w2 l = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lattice_psi] THEN COND_CASES_TAC THEN
  CONV_TAC COMPLEX_RING);;

let LATTICE_SIGMA_PERIODIC = prove
 (`!w1 w2 z l.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2
        ==> lattice_sigma w1 w2 (z + l) =
            lattice_psi w1 w2 l *
            cexp(lattice_eta w1 w2 l * (z + l / Cx(&2))) *
            lattice_sigma w1 w2 z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_psi] THEN COND_CASES_TAC THENL
   [MP_TAC(SPECL [`w1:complex`; `w2:complex`; `l / Cx(&2)`; `z:complex`]
      LATTICE_SIGMA_PERIODIC_DOUBLE) THEN
    ASM_REWRITE_TAC[COMPLEX_RING `l / Cx(&2) + l / Cx(&2) = l`;
                    COMPLEX_MUL_LID];
    MP_TAC(SPEC_ALL LATTICE_SIGMA_PERIODIC_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `--(l / Cx(&2))`) THEN
    REWRITE_TAC[COMPLEX_RING `--(l / Cx(&2)) + l = l / Cx(&2)`;
                COMPLEX_ADD_LINV; COMPLEX_MUL_RZERO; CEXP_0;
                LATTICE_SIGMA_NEG] THEN
    SUBGOAL_THEN `~(lattice_sigma w1 w2 (l / Cx(&2)) = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[LATTICE_SIGMA_EQ_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The addition formula                                                      *)
(*   sigma(u + v) sigma(u - v) = -sigma(u)^2 sigma(v)^2 (wp(u) - wp(v)).     *)
(* For fixed v, the difference of the two sides divided by sigma(u)^2 is     *)
(* elliptic in u with a removable singularity at the origin, so it is        *)
(* constant; and it vanishes at u = v.                                       *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_DOUBLE_ZERO_LIMIT = prove
 (`!f. f holomorphic_on (:complex) /\ f(Cx(&0)) = Cx(&0) /\
       (f has_complex_derivative Cx(&0)) (at (Cx(&0)))
       ==> ?c. ((\z. f z / z pow 2) --> c) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
  ABBREV_TAC
   `f1 = \z. if z = Cx(&0) then complex_derivative f (Cx(&0))
             else (f z - f(Cx(&0))) / (z - Cx(&0))` THEN
  ABBREV_TAC
   `f2 = \z. if z = Cx(&0) then complex_derivative f1 (Cx(&0))
             else (f1 z - f1(Cx(&0))) / (z - Cx(&0))` THEN
  EXISTS_TAC `(f2:complex->complex) (Cx(&0))` THEN
  MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC [`f2:complex->complex`; `(:complex)`] THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; GSYM CONTINUOUS_AT] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["f2"; "f1"] THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
      CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; POLE_LEMMA_OPEN]]);;

let HOLOMORPHIC_ON_LATTICE_SIGMA_COMPOSE = prove
 (`!w1 w2 h s.
        lattice_basis w1 w2 /\ h holomorphic_on s
        ==> (\z. lattice_sigma w1 w2 (h z)) holomorphic_on s`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_COMPOSE; o_DEF; HOLOMORPHIC_ON_LATTICE_SIGMA]);;

let HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA_SHIFT_0 = prove
 (`!w1 w2 a.
        lattice_basis w1 w2 /\ ~(a IN period_lattice w1 w2)
        ==> ((\u. lattice_sigma w1 w2 (u + a)) has_complex_derivative
             lattice_sigma w1 w2 a * lattice_zeta w1 w2 a) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SHIFT THEN
  ASM_SMT_TAC[COMPLEX_ADD_LID; HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA]);;

let LIM_LATTICE_SIGMA_COFACTOR_0 = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> (lattice_sigma_cofactor w1 w2 --> Cx(&1)) (at (Cx(&0)))`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
    HOLOMORPHIC_ON_LATTICE_SIGMA_COFACTOR; CONTINUOUS_ON_EQ_CONTINUOUS_AT;
    OPEN_UNIV; CONTINUOUS_AT; LATTICE_SIGMA_COFACTOR_0]);;

let LIM_LATTICE_WP_REGULAR_0 = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> ((\z. lattice_wp w1 w2 z - inv(z pow 2)) --> Cx(&0))
               (at (Cx(&0)))`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; LATTICE_WP_PRINCIPAL_PART;
    CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_DIFF_PERIOD_LATTICE; CONTINUOUS_AT;
    LATTICE_WP_0; COMPLEX_POW_ZERO; COMPLEX_INV_0; COMPLEX_SUB_REFL]);;

let LATTICE_SIGMA_ADDITION_LIMIT = prove
 (`!w1 w2 v.
        lattice_basis w1 w2 /\ ~(v IN period_lattice w1 w2)
        ==> ?c. ((\u. (lattice_sigma w1 w2 (u + v) *
                       lattice_sigma w1 w2 (u + --v)) /
                      lattice_sigma w1 w2 u pow 2 +
                      lattice_sigma w1 w2 v pow 2 *
                      (lattice_wp w1 w2 u - lattice_wp w1 w2 v)) --> c)
                (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\u. lattice_sigma w1 w2 (u + v) * lattice_sigma w1 w2 (u + --v) +
        lattice_sigma w1 w2 v pow 2 * lattice_sigma_cofactor w1 w2 u pow 2`
   HOLOMORPHIC_DOUBLE_ZERO_LIMIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL;
        HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_LATTICE_SIGMA_COMPOSE;
        HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID;
        HOLOMORPHIC_ON_LATTICE_SIGMA_COFACTOR; ETA_AX];
      REWRITE_TAC[COMPLEX_ADD_LID; LATTICE_SIGMA_NEG;
                  LATTICE_SIGMA_COFACTOR_0] THEN
      CONV_TAC COMPLEX_RING;
      MP_TAC(SPECL [`w1:complex`; `w2:complex`; `Cx(&0)`]
        HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA_COFACTOR) THEN
      MP_TAC(SPECL [`w1:complex`; `w2:complex`; `--v:complex`]
        HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA_SHIFT_0) THEN
      MP_TAC(SPECL [`w1:complex`; `w2:complex`; `v:complex`]
        HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA_SHIFT_0) THEN
      ASM_REWRITE_TAC[PERIOD_LATTICE_NEG; IN_DELETE] THEN
      DISCH_THEN(LABEL_TAC "a") THEN DISCH_THEN(LABEL_TAC "b") THEN
      DISCH_THEN(LABEL_TAC "g") THEN
      USE_THEN "a" (fun a -> USE_THEN "b" (fun b ->
        MP_TAC(MATCH_MP HAS_COMPLEX_DERIVATIVE_MUL_AT (CONJ a b)))) THEN
      USE_THEN "g" (fun g ->
        MP_TAC(SPEC `lattice_sigma w1 w2 v pow 2`
         (MATCH_MP HAS_COMPLEX_DERIVATIVE_LMUL_AT
           (SPEC `2` (MATCH_MP HAS_COMPLEX_DERIVATIVE_POW_AT g))))) THEN
      REWRITE_TAC[IMP_IMP] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
      DISCH_THEN(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_ADD) THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[COMPLEX_ADD_LID; LATTICE_SIGMA_NEG; LATTICE_ZETA_0;
        COMPLEX_INV_0; COMPLEX_SUB_REFL; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
        LATTICE_ZETA_NEG; IN_DELETE] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c0:complex`) THEN
  EXISTS_TAC
   `c0 / Cx(&1) pow 2 +
    (lattice_sigma w1 w2 v pow 2 * Cx(&0) -
     lattice_sigma w1 w2 v pow 2 * lattice_wp w1 w2 v)` THEN
  MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\u. ((lattice_sigma w1 w2 (u + v) * lattice_sigma w1 w2 (u + --v) +
           lattice_sigma w1 w2 v pow 2 *
           lattice_sigma_cofactor w1 w2 u pow 2) / u pow 2) /
         lattice_sigma_cofactor w1 w2 u pow 2 +
         (lattice_sigma w1 w2 v pow 2 *
          (lattice_wp w1 w2 u - inv(u pow 2)) -
          lattice_sigma w1 w2 v pow 2 * lattice_wp w1 w2 v)`;
    `(:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0))`] THEN
  ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; IN_DIFF; IN_UNIV; IN_DELETE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:complex` THEN STRIP_TAC THEN REWRITE_TAC[lattice_sigma] THEN
    SUBGOAL_THEN `~(lattice_sigma_cofactor w1 w2 x = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[LATTICE_SIGMA_COFACTOR_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC `~(x = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_DIV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LIM_COMPLEX_POW; LIM_LATTICE_SIGMA_COFACTOR_0; ETA_AX];
      CONV_TAC COMPLEX_RING];
    ASM_SIMP_TAC[LIM_SUB; LIM_CONST; LIM_COMPLEX_LMUL;
      LIM_LATTICE_WP_REGULAR_0]]);;

let LATTICE_SIGMA_ADDITION = prove
 (`!w1 w2 u v.
        lattice_basis w1 w2 /\
        ~(u IN period_lattice w1 w2) /\ ~(v IN period_lattice w1 w2)
        ==> lattice_sigma w1 w2 (u + v) * lattice_sigma w1 w2 (u - v) =
            --(lattice_sigma w1 w2 u pow 2 * lattice_sigma w1 w2 v pow 2 *
               (lattice_wp w1 w2 u - lattice_wp w1 w2 v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
  MP_TAC(SPEC_ALL LATTICE_SIGMA_ADDITION_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  MP_TAC(ISPECL
   [`\u. (lattice_sigma w1 w2 (u + v) * lattice_sigma w1 w2 (u + --v)) /
         lattice_sigma w1 w2 u pow 2 +
         lattice_sigma w1 w2 v pow 2 *
         (lattice_wp w1 w2 u - lattice_wp w1 w2 v)`;
    `w1:complex`; `w2:complex`; `c:complex`] ELLIPTIC_LIOUVILLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL;
          HOLOMORPHIC_ON_LATTICE_SIGMA_COMPOSE; HOLOMORPHIC_ON_ADD;
          HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_POW;
          IN_DIFF; COMPLEX_POW_EQ_0;
          LATTICE_SIGMA_EQ_0];
        ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
          HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_LATTICE_WP; ETA_AX]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(z + l) + v:complex = (z + v) + l /\
        (z + l) + --v:complex = (z + --v) + l`
       (fun th -> REWRITE_TAC[th])
      THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      ASM_SIMP_TAC[LATTICE_SIGMA_PERIODIC; LATTICE_WP_PERIODIC] THEN
      SUBGOAL_THEN
       `cexp(lattice_eta w1 w2 l * ((z + v) + l / Cx(&2))) *
        cexp(lattice_eta w1 w2 l * ((z + --v) + l / Cx(&2))) =
        cexp(lattice_eta w1 w2 l * (z + l / Cx(&2))) pow 2`
      MP_TAC THENL
       [REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_POW_2] THEN AP_TERM_TAC THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MP_TAC(SPEC_ALL LATTICE_PSI_NZ) THEN
      MP_TAC(SPEC `lattice_eta w1 w2 l * (z + l / Cx(&2))` CEXP_NZ) THEN
      SUBGOAL_THEN `~(lattice_sigma w1 w2 z = Cx(&0))` MP_TAC THENL
       [ASM_SIMP_TAC[LATTICE_SIGMA_EQ_0]; ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `u:complex` th) THEN MP_TAC(SPEC `v:complex` th)) THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_RINV; LATTICE_SIGMA_0; COMPLEX_MUL_RZERO;
                  complex_div; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                  COMPLEX_SUB_REFL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `~(lattice_sigma w1 w2 u = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[LATTICE_SIGMA_EQ_0]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the addition formula: when wp takes equal values, the     *)
(* duplication formula, the half periods and the discriminant.               *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_EQ = prove
 (`!w1 w2 u v.
        lattice_basis w1 w2 /\
        ~(u IN period_lattice w1 w2) /\ ~(v IN period_lattice w1 w2)
        ==> (lattice_wp w1 w2 u = lattice_wp w1 w2 v <=>
             u + v IN period_lattice w1 w2 \/
             u - v IN period_lattice w1 w2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_SIGMA_ADDITION) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`] LATTICE_SIGMA_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM th] THEN
    MP_TAC(SPEC `u:complex` th) THEN MP_TAC(SPEC `v:complex` th)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let HOLOMORPHIC_ON_LATTICE_SIGMA_COFACTOR_COMPOSE = prove
 (`!w1 w2 h s.
        lattice_basis w1 w2 /\ h holomorphic_on s
        ==> (\z. lattice_sigma_cofactor w1 w2 (h z)) holomorphic_on s`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_COMPOSE; o_DEF;
    HOLOMORPHIC_ON_LATTICE_SIGMA_COFACTOR]);;

let LATTICE_SIGMA_DUPLICATION = prove
 (`!w1 w2 z.
        lattice_basis w1 w2
        ==> lattice_sigma w1 w2 (Cx(&2) * z) =
            --(lattice_wp_deriv w1 w2 z * lattice_sigma w1 w2 z pow 4)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `z IN period_lattice w1 w2` THENL
   [SUBGOAL_THEN
     `lattice_sigma w1 w2 z = Cx(&0) /\
      lattice_sigma w1 w2 (Cx(&2) * z) = Cx(&0)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [ASM_SIMP_TAC[LATTICE_SIGMA_EQ_0; COMPLEX_RING `Cx(&2) * z = z + z`;
                   PERIOD_LATTICE_ADD];
      REWRITE_TAC[COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_MUL_RZERO;
                  COMPLEX_NEG_0]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `at (z:complex)` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\v. --(lattice_sigma w1 w2 z pow 2 * lattice_sigma w1 w2 v pow 2 *
           (lattice_wp w1 w2 v - lattice_wp w1 w2 z) / (v - z))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\v. lattice_sigma w1 w2 (z + v) *
           lattice_sigma_cofactor w1 w2 (z - v)`;
      `(:complex) DIFF period_lattice w1 w2`] THEN
    ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; IN_DIFF; IN_UNIV] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `v:complex` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`w1:complex`; `w2:complex`; `z:complex`; `v:complex`]
        LATTICE_SIGMA_ADDITION) THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [lattice_sigma] THEN
      UNDISCH_TAC `~(v:complex = z)` THEN CONV_TAC COMPLEX_FIELD;
      SUBGOAL_THEN
       `lattice_sigma w1 w2 (Cx(&2) * z) =
        (\v. lattice_sigma w1 w2 (z + v) *
             lattice_sigma_cofactor w1 w2 (z - v)) z`
      SUBST1_TAC THENL
       [REWRITE_TAC[COMPLEX_SUB_REFL; LATTICE_SIGMA_COFACTOR_0;
                    COMPLEX_MUL_RID; COMPLEX_RING `Cx(&2) * z = z + z`];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
      SUBGOAL_THEN
       `(\v. lattice_sigma w1 w2 (z + v) *
             lattice_sigma_cofactor w1 w2 (z - v)) holomorphic_on (:complex)`
      MP_TAC THENL
       [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_LATTICE_SIGMA_COMPOSE;
          HOLOMORPHIC_ON_LATTICE_SIGMA_COFACTOR_COMPOSE; HOLOMORPHIC_ON_ADD;
          HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
      SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]];
    SUBGOAL_THEN
     `--(lattice_wp_deriv w1 w2 z * lattice_sigma w1 w2 z pow 4) =
      --(lattice_sigma w1 w2 z pow 2 * lattice_sigma w1 w2 z pow 2 *
         lattice_wp_deriv w1 w2 z)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC LIM_NEG THEN MATCH_MP_TAC LIM_COMPLEX_LMUL THEN
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
     [ASM_SMT_TAC[LIM_COMPLEX_POW; CONTINUOUS_AT; ETA_AX;
       HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_LATTICE_SIGMA;
       CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV];
      ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_AT; LATTICE_WP_DERIVATIVE]]]);;

let LATTICE_WP_DERIV_HALF_PERIOD = prove
 (`!w1 w2 l.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2 /\
        ~(l / Cx(&2) IN period_lattice w1 w2)
        ==> lattice_wp_deriv w1 w2 (l / Cx(&2)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `--(l / Cx(&2))`; `l:complex`]
    LATTICE_WP_DERIV_PERIODIC) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `l / Cx(&2)`]
    LATTICE_WP_DERIV_NEG) THEN
  ASM_REWRITE_TAC[IN_DELETE;
                  COMPLEX_RING `--(l / Cx(&2)) + l = l / Cx(&2)`] THEN
  CONV_TAC COMPLEX_RING);;

let LATTICE_WP_HALF_PERIOD_ROOT = prove
 (`!w1 w2 l.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2 /\
        ~(l / Cx(&2) IN period_lattice w1 w2)
        ==> Cx(&4) * lattice_wp w1 w2 (l / Cx(&2)) pow 3 -
            lattice_g2 w1 w2 * lattice_wp w1 w2 (l / Cx(&2)) -
            lattice_g3 w1 w2 = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `l / Cx(&2)`]
    LATTICE_WP_DIFFERENTIAL_EQUATION) THEN
  ASM_SIMP_TAC[LATTICE_WP_DERIV_HALF_PERIOD] THEN CONV_TAC COMPLEX_RING);;

let LATTICE_WP_HALF_PERIODS_DISTINCT = prove
 (`!w1 w2.
        lattice_basis w1 w2
        ==> ~(lattice_wp w1 w2 (w1 / Cx(&2)) =
              lattice_wp w1 w2 (w2 / Cx(&2))) /\
            ~(lattice_wp w1 w2 (w1 / Cx(&2)) =
              lattice_wp w1 w2 ((w1 + w2) / Cx(&2))) /\
            ~(lattice_wp w1 w2 (w2 / Cx(&2)) =
              lattice_wp w1 w2 ((w1 + w2) / Cx(&2)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LATTICE_HALF_PERIODS) THEN
  ASM_SIMP_TAC[LATTICE_WP_EQ; COMPLEX_RING `w1 / Cx(&2) + w2 / Cx(&2) = (w1 +
    w2) / Cx(&2) /\ w1 / Cx(&2) - w2 / Cx(&2) = (w1 + w2) / Cx(&2) - w2 /\ w1 /
    Cx(&2) + (w1 + w2) / Cx(&2) = w2 / Cx(&2) + w1 /\ w1 / Cx(&2) - (w1 + w2) /
    Cx(&2) = --(w2 / Cx(&2)) /\ w2 / Cx(&2) + (w1 + w2) / Cx(&2) = w1 / Cx(&2)
    + w2 /\ w2 / Cx(&2) - (w1 + w2) / Cx(&2) = --(w1 / Cx(&2))`;
    PERIOD_LATTICE_ADD_EQ; PERIOD_LATTICE_SUB_EQ; PERIOD_LATTICE_NEG;
    PERIOD_LATTICE_BASIS]);;

let LATTICE_DISCRIMINANT_NZ = prove
 (`!w1 w2.
        lattice_basis w1 w2
        ==> ~(lattice_g2 w1 w2 pow 3 - Cx(&27) * lattice_g3 w1 w2 pow 2 =
              Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LATTICE_WP_HALF_PERIODS_DISTINCT) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `w1:complex`]
    LATTICE_WP_HALF_PERIOD_ROOT) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `w2:complex`]
    LATTICE_WP_HALF_PERIOD_ROOT) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `w1 + w2:complex`]
    LATTICE_WP_HALF_PERIOD_ROOT) THEN
  ASM_SIMP_TAC[LATTICE_HALF_PERIODS; PERIOD_LATTICE_BASIS;
               PERIOD_LATTICE_ADD] THEN
  SPEC_TAC(`lattice_wp w1 w2 (w1 / Cx(&2))`,`a:complex`) THEN
  SPEC_TAC(`lattice_wp w1 w2 (w2 / Cx(&2))`,`b:complex`) THEN
  SPEC_TAC(`lattice_wp w1 w2 ((w1 + w2) / Cx(&2))`,`c:complex`) THEN
  SPEC_TAC(`lattice_g2 w1 w2`,`g2:complex`) THEN
  SPEC_TAC(`lattice_g3 w1 w2`,`g3:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;
