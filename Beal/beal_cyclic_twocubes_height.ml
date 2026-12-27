(* ========================================================================= *)
(* Beal's conjecture, the bridge: the height bound for two cubes. For a      *)
(* normalized solution of the Eisenstein equation                            *)
(* (Beal/beal_twocubes_data.ml) the degree-four cover applied to the two     *)
(* conjugate points X / Y, Z / Y gives N(alpha)^n <= 2^177.                  *)
(*                                                                           *)
(* Main result: BEAL_TWOCUBES_BOUND_NORM,                                    *)
(*   |- !n e al s. beal_twocubes_solution n e al s                           *)
(*                 ==> (norm al pow 2) pow n <= &2 pow 177                   *)
(* from BEAL_TWOCUBES_HEIGHT_SMALL.                                          *)
(*                                                                           *)
(* Encoding (Beal/beal_twocubes_data.ml and Beal/beal_cyclic_jets.ml).       *)
(* - A solution is a quadruple n, e, al, s with                              *)
(*   beal_twocubes_solution n e al s; the Eisenstein integers are complex    *)
(*   numbers (imag_quadratic_integers 3), omega is pbeal_zeta, the           *)
(*   conjugation is cnj, the norm of al is the real number norm al pow 2;    *)
(*   where a valuation of the norm is taken, it is a natural number nn with  *)
(*   &nn = norm al pow 2.                                                    *)
(* - The Eisenstein integers are algebraic numbers. The statements at the    *)
(*   infinite places take an embedding em of the algebraic numbers into C,   *)
(*   those at the finite places an absolute value f above p (beal_pabs p f). *)
(*   A ring homomorphism of the algebraic numbers is the identity or cnj on  *)
(*   the Eisenstein integers (BEAL_CYCLIC_TWOCUBES_HEIGHT_OPTIONS, from      *)
(*   BEAL_CYCLIC_TWOCUBES_HEIGHT_ROOT: pbeal_zeta is a root of the hex       *)
(*   shape).                                                                 *)
(* - beal_twocubes_height_num n e al i, for a natural number i, is X for     *)
(*   i = 0 and Z otherwise; the index set is {0,1}.                          *)
(* - beal_twocubes_height n al is the common log magnitude of X and Z,       *)
(*   beal_twocubes_height_overhead the archimedean overhead.                 *)
(*                                                                           *)
(* The proofs.                                                               *)
(* - The Eisenstein integers are algebraic numbers, so that no lift into     *)
(*   the algebraic numbers is needed;                                        *)
(* - BEAL_TWOCUBES_HEIGHT_ARCH_BOUND: the common absolute value x of X and Z *)
(*   is norm(al pow n);                                                      *)
(* - the norm of al as a natural number nn exists by PBEAL_EIS_NORM_INT      *)
(*   (BEAL_CYCLIC_TWOCUBES_HEIGHT_NORM_NAT).                                 *)
(*                                                                           *)
(* The three numerical statements are proved by the numeric tool of          *)
(* Beal/beal_numerics.ml; sizes:                                             *)
(* - BEAL_TWOCUBES_HEIGHT_VALID,                                             *)
(*   beal_cyclic_fiber_valid beal_cyclic_fiber_four (&5) (&56758 / &100000): *)
(*   the last clause is 1.13516 <= 1.1351784... (margin 1.8e-5).             *)
(* - BEAL_TWOCUBES_HEIGHT_ENOUGH: 4.143515... <= 4.145595... (margin         *)
(*   2.1e-3); log(1 + sqrt 2), log 2, log 3, log 13, log 21, with            *)
(*   log 8 + budget(21/8) = 1.3265... > 0.                                   *)
(* - BEAL_TWOCUBES_HEIGHT_BIG: 9 <= 31.55...                                 *)
(*                                                                           *)
(* Inputs: BEAL_CYCLIC_FIBER_BOUND (index set {0,1}), the theorems of        *)
(* Beal/beal_twocubes_data.ml (BEAL_TWOCUBES_EQUATION, _PROD, _Q_POS,        *)
(* _COP_XZ), BEAL_CYCLIC_SHAPE_ROOT_JET, _ROOT_JET_DET, the jet algebra,     *)
(* the prime sums, PBEAL_EIS_... of Beal/pbeal_eisenstein.ml.                *)
(* Used in Beal/beal_twocubes_main.ml (BEAL_TWOCUBES_EXCLUDE cites           *)
(* BEAL_TWOCUBES_BOUND_NORM, so that file needs this one).                   *)
(* Priority: num (integer, real and complex quantities are annotated).       *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/beal_twocubes_data.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_shape.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_valuation.ml";;
needs "Beal/beal_cyclic_jets_algebra.ml";;
needs "Beal/beal_cyclic_jets_cast.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_prime_sum.ml";;
needs "Beal/beal_cyclic_local_root.ml";;
needs "Beal/beal_cyclic_fiber_local.ml";;
needs "Beal/beal_cyclic_fiber_global.ml";;
needs "Beal/beal_cyclic_fiber_numbers.ml";;
needs "Beal/beal_numerics.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein integers under a homomorphism of the algebraic numbers: it *)
(* is the identity or the conjugation.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_TWOCUBES_HEIGHT_ROOT = prove
 (`beal_cyclic_shape_root beal_cyclic_hex pbeal_zeta`,
  REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e] THEN
  MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_TWOCUBES_HEIGHT_OPTIONS = prove
 (`!g. ring_homomorphism(algebraic_numbers,complex_ring) g
       ==> (!b. b IN ring_carrier(imag_quadratic_integers 3) ==> g b = b) \/
           (!b. b IN ring_carrier(imag_quadratic_integers 3)
                ==> g b = cnj b)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`beal_cyclic_hex`; `pbeal_zeta`; `(g:complex->complex) pbeal_zeta`]
    BEAL_CYCLIC_SHAPE_ROOT_CASES) THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_ROOT; beal_cyclic_shape_e;
    BEAL_CYCLIC_SHAPE_ROOT_MAP] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_QBAR_HOM_CLAUSES) THEN
  STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[PBEAL_EIS_IN_ZETA] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` SUBST1_TAC)) THEN
  ASM_SIMP_TAC[PBEAL_M3_ALG_INT; PBEAL_M3_ALG_CONSTS; ALGEBRAIC_NUMBERS_CLOSED;
    CNJ_ADD; CNJ_MUL; CNJ_CX; PBEAL_EIS_ZETA_CNJ] THEN
  MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_TWOCUBES_HEIGHT_HOM_NORM = prove
 (`!g b. ring_homomorphism(algebraic_numbers,complex_ring) g /\
         b IN ring_carrier(imag_quadratic_integers 3)
         ==> norm(g b) = norm b`,
  ASM_SMT_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_OPTIONS; COMPLEX_NORM_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* The two marked terms and the family of the two ratios.                    *)
(* ------------------------------------------------------------------------- *)

let beal_twocubes_height_num = new_definition
 `beal_twocubes_height_num (n:num) (e:num) (al:complex) (i:num) =
        if i = 0 then beal_twocubes_x n al else beal_twocubes_z n e al`;;

(* The three terms: membership, nonvanishing, conjugates, differences.       *)

let BEAL_CYCLIC_TWOCUBES_HEIGHT_FACTS = prove
 (`!n e al s.
     beal_twocubes_solution n e al s
     ==> beal_twocubes_x n al IN ring_carrier(imag_quadratic_integers 3) /\
         beal_twocubes_z n e al IN ring_carrier(imag_quadratic_integers 3) /\
         beal_twocubes_y n e al IN ring_carrier(imag_quadratic_integers 3) /\
         ~(beal_twocubes_x n al = Cx(&0)) /\
         ~(beal_twocubes_z n e al = Cx(&0)) /\
         ~(beal_twocubes_y n e al = Cx(&0)) /\
         cnj(beal_twocubes_x n al) =
         (--Cx(&1)) pow e * beal_twocubes_z n e al /\
         cnj(beal_twocubes_z n e al) =
         (--Cx(&1)) pow e * beal_twocubes_x n al /\
         cnj(beal_twocubes_y n e al) =
         (--Cx(&1)) pow e * beal_twocubes_y n e al /\
         ~((--Cx(&1)) pow e = Cx(&0)) /\
         beal_twocubes_x n al - beal_twocubes_y n e al =
         --(beal_twocubes_z n e al) /\
         beal_twocubes_z n e al - beal_twocubes_y n e al =
         --(beal_twocubes_x n al)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_TWOCUBES_EQUATION) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_twocubes_solution]) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(al = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((--Cx(&1)) pow e = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[beal_twocubes_y; beal_twocubes_z; beal_twocubes_x;
    COMPLEX_ENTIRE; CNJ_EQ_0; COMPLEX_POW_EQ_0] THEN
  REPEAT CONJ_TAC THENL
   [PBEAL_EIS_CARRIER_TAC;
    PBEAL_EIS_CARRIER_TAC;
    PBEAL_EIS_CARRIER_TAC;
    DISCH_TAC THEN
    UNDISCH_TAC
     `pbeal_rho pow e * beal_twocubes_y n e al =
      --(Cx(&3) pow (e * (n - 1)) * Cx(real_of_int s) pow n)` THEN
    ASM_REWRITE_TAC[beal_twocubes_y; beal_twocubes_z; beal_twocubes_x;
      COMPLEX_MUL_RZERO; COMPLEX_RING `Cx(&0) = --x <=> x = Cx(&0)`;
      COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; CX_INJ] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[CNJ_POW] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[CNJ_MUL; CNJ_POW; CNJ_NEG; CNJ_CX; CNJ_CNJ];
    REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_POW; CNJ_NEG; CNJ_CX; CNJ_CNJ] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING]);;

let BEAL_TWOCUBES_HEIGHT_FAMILY = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> beal_cyclic_fiber_family beal_cyclic_fiber_four {0,1}
              (\i. beal_twocubes_height_num n e al i)
              (\i. beal_twocubes_y n e al)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP
    BEAL_CYCLIC_TWOCUBES_HEIGHT_FACTS) THEN
  REWRITE_TAC[beal_cyclic_fiber_family; BEAL_CYCLIC_FIBER_DISTINCT;
              beal_twocubes_height_num] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[PBEAL_M3_ALG_EISENSTEIN];
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN COND_CASES_TAC THENL
     [UNDISCH_TAC
       `beal_twocubes_x n al - beal_twocubes_y n e al =
        --(beal_twocubes_z n e al)` THEN
      UNDISCH_TAC `~(beal_twocubes_z n e al = Cx(&0))`;
      UNDISCH_TAC
       `beal_twocubes_z n e al - beal_twocubes_y n e al =
        --(beal_twocubes_x n al)` THEN
      UNDISCH_TAC `~(beal_twocubes_x n al = Cx(&0))`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_QBAR_ENDO_HOM o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier(imag_quadratic_integers 3) /\
          b IN ring_carrier(imag_quadratic_integers 3)
          ==> (g:complex->complex)(a / b) = g a / g b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_QBAR_HOM_CLAUSES; PBEAL_M3_ALG_EISENSTEIN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
    BEAL_CYCLIC_TWOCUBES_HEIGHT_OPTIONS) THENL
   [EXISTS_TAC `if i = 0 then 0 else 1` THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_INSERT; ARITH_EQ];
    EXISTS_TAC `if i = 0 then 1 else 0` THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_INSERT; ARITH_EQ] THEN
    UNDISCH_TAC `~((--Cx(&1)) pow e = Cx(&0))` THEN
    UNDISCH_TAC `~(beal_twocubes_y n e al = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* Common log magnitude of both marked terms; the archimedean overhead.      *)

let beal_twocubes_height = new_definition
 `beal_twocubes_height (n:num) (al:complex) =
        &n * log(norm al pow 2) / &2`;;

let beal_twocubes_height_overhead = new_definition
 `beal_twocubes_height_overhead = log(&1 + sqrt(&2))`;;

(* The height is the logarithm of the common absolute value of X and Z.      *)

let BEAL_CYCLIC_TWOCUBES_HEIGHT_LOG = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> beal_twocubes_height n al = log(norm(beal_twocubes_x n al))`,
  ASM_SMT_TAC[beal_twocubes_solution; beal_twocubes_height; beal_twocubes_x;
    COMPLEX_NORM_POW; COMPLEX_NORM_NZ; COMPLEX_NORM_CX; LOG_POW]);;

let BEAL_TWOCUBES_HEIGHT_ARCH_BOUND = prove
 (`!n e al s em i.
        beal_twocubes_solution n e al s /\
        ring_homomorphism(algebraic_numbers,complex_ring) em
        ==> beal_cyclic_fiber_arch beal_cyclic_fiber_four
              (em(beal_twocubes_height_num n e al i))
              (em(beal_twocubes_y n e al))
            <= beal_twocubes_height_overhead + beal_twocubes_height n al / &2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    BEAL_CYCLIC_TWOCUBES_HEIGHT_FACTS) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_CYCLIC_TWOCUBES_HEIGHT_LOG) THEN
  ABBREV_TAC `x = norm(beal_twocubes_x n al)` THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(beal_twocubes_z n e al) = x` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_CNJ; COMPLEX_NORM_MUL; COMPLEX_NORM_POW; NORM_NEG;
     COMPLEX_NORM_CX; REAL_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((em:complex->complex)(beal_twocubes_height_num n e al i)) = x`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_twocubes_height_num] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_HOM_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((em:complex->complex)(beal_twocubes_y n e al)) <= &2 * x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_HOM_NORM; beal_twocubes_y;
     NORM_TRIANGLE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cyclic_fiber_arch; BEAL_CYCLIC_FIBER_D_FOUR;
    beal_twocubes_height_overhead; REAL_ARITH `&2 / &4 = &1 / &2`; RPOW_SQRT;
    NORM_POS_LE; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&0 < sqrt x /\ &0 < sqrt(&2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `log(&1 + sqrt(&2)) + log x / &2 = log((&1 + sqrt(&2)) * sqrt x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < s ==> &0 < &1 + s`; LOG_SQRT];
    ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  SUBGOAL_THEN
   `&0 <= sqrt(norm((em:complex->complex)(beal_twocubes_y n e al))) /\
    sqrt(norm((em:complex->complex)(beal_twocubes_y n e al))) <=
    sqrt(&2) * sqrt x`
  MP_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LE; NORM_POS_LE; SQRT_MUL; SQRT_MONO_LE];
    UNDISCH_TAC `&0 < sqrt x` THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The finite places.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_HEIGHT_BASIC = prove
 (`!p f a.
        beal_pabs p f /\ a IN ring_carrier(imag_quadratic_integers 3)
        ==> beal_jbound p f a (&0)
                        (--(beal_cyclic_shape_vd beal_cyclic_hex p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PBEAL_EIS_IN_ZETA] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` SUBST1_TAC)) THEN
  MATCH_MP_TAC BEAL_JBOUND_ADD THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`; `Cx(real_of_int v)`; `pbeal_zeta`;
    `&0`; `&0`; `--(beal_cyclic_shape_vd beal_cyclic_hex p)`;
    `--(beal_cyclic_shape_vd beal_cyclic_hex p)`] BEAL_JBOUND_MUL) THEN
  ASM_SMT_TAC[BEAL_JEXACT_BOUND; BEAL_CYCLIC_SHAPE_ROOT_JET;
    BEAL_CYCLIC_TWOCUBES_HEIGHT_ROOT; BEAL_JBOUND_MONO; BEAL_JBOUND_INTCAST;
      BEAL_CYCLIC_SHAPE_VD_NONNEG]);;

(* The valuation of an Eisenstein integer is nonnegative.                    *)

let BEAL_CYCLIC_TWOCUBES_HEIGHT_VAL_NONNEG = prove
 (`!p f a x.
        beal_pabs p f /\ a IN ring_carrier(imag_quadratic_integers 3) /\
        beal_vexact p f a x
        ==> &0 <= x`,
  ASM_SMT_TAC[BEAL_TWOCUBES_HEIGHT_BASIC; beal_jbound;
    BEAL_VEXACT_BOUND_IFF]);;

let BEAL_TWOCUBES_HEIGHT_COP = prove
 (`!p f a b x y.
        beal_pabs p f /\
        a IN ring_carrier(imag_quadratic_integers 3) /\
        b IN ring_carrier(imag_quadratic_integers 3) /\
        ring_coprime (imag_quadratic_integers 3) (a,b) /\
        beal_vexact p f a x /\ beal_vexact p f b y
        ==> min x y = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PBEAL_EIS_COPRIME] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_TWOCUBES_HEIGHT_VAL_NONNEG) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `b:complex`; `y:real`]
    BEAL_CYCLIC_TWOCUBES_HEIGHT_VAL_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `beal_vbound p f (s * a + t * b) (min (&0 + x) (&0 + y))`
  MP_TAC THENL
   [MATCH_MP_TAC BEAL_VBOUND_ADD_MIN THEN ASM_SMT_TAC[BEAL_VBOUND_MUL;
     BEAL_VEXACT_BOUND; BEAL_TWOCUBES_HEIGHT_BASIC; beal_jbound];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_VEXACT_BOUND_IFF; BEAL_VEXACT_ONE]);;

let BEAL_CYCLIC_TWOCUBES_HEIGHT_UNIT_PAYS = prove
 (`!p f a.
        beal_pabs p f /\ a IN ring_carrier(imag_quadratic_integers 3) /\
        beal_vexact p f a (&0)
        ==> beal_cyclic_fiber_pays beal_cyclic_fiber_four p f a (&0)
              (beal_cyclic_shape_vd beal_cyclic_hex p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cyclic_fiber_pays; REAL_LE_REFL] THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_JEXACT_MONO THEN
  EXISTS_TAC `--(beal_cyclic_shape_vd beal_cyclic_hex p)` THEN
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_VD_LE; BEAL_JBOUND_EXACT;
    BEAL_TWOCUBES_HEIGHT_BASIC]);;

let BEAL_CYCLIC_TWOCUBES_HEIGHT_PAYS = prove
 (`!p f a x.
        beal_pabs p f /\ a IN ring_carrier(imag_quadratic_integers 3) /\
        beal_jexact p f a x (x - &1) /\
        (x = &0 \/ &1 <= beal_cyclic_shape_vd beal_cyclic_hex p + x / &4)
        ==> beal_cyclic_fiber_pays beal_cyclic_fiber_four p f a x
              (beal_cyclic_shape_vd beal_cyclic_hex p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_jexact]) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o
    check (is_disj o concl)) THENL
   [ASM_SIMP_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_UNIT_PAYS];
    ASM_REWRITE_TAC[beal_cyclic_fiber_pays; BEAL_CYCLIC_FIBER_D_FOUR] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_VAL_NONNEG];
      MATCH_MP_TAC BEAL_JEXACT_MONO THEN ASM_SMT_TAC[]]]);;

let BEAL_CYCLIC_TWOCUBES_HEIGHT_PAYS_SPLIT = prove
 (`!p f a b v x y.
        beal_pabs p f /\
        a IN ring_carrier(imag_quadratic_integers 3) /\
        b IN ring_carrier(imag_quadratic_integers 3) /\
        ring_coprime (imag_quadratic_integers 3) (a,b) /\
        beal_jexact p f (a * b) v (v - &1) /\ (v = &0 \/ &5 <= v) /\
        beal_vexact p f a x /\ beal_vexact p f b y
        ==> beal_cyclic_fiber_pays beal_cyclic_fiber_four p f a x
              (beal_cyclic_shape_vd beal_cyclic_hex p) /\
            (x = &0 \/ &5 <= x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_TWOCUBES_HEIGHT_COP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_TWOCUBES_HEIGHT_VAL_NONNEG) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `b:complex`; `y:real`]
    BEAL_CYCLIC_TWOCUBES_HEIGHT_VAL_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `x = &0` THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_UNIT_PAYS];
    ALL_TAC] THEN
  SUBGOAL_THEN `y = &0` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `v:real = x` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC BEAL_VEXACT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `f:complex->real`; `(a:complex) * b`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [beal_jexact]);
      ASM_MESON_TAC[BEAL_VEXACT_MUL; REAL_ADD_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_jexact p f a x (x - &1)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `(a:complex) * b`;
                  `b:complex`; `x:real`; `&0`; `&1`]
      BEAL_JEXACT_DIV_LOSS) THEN
    ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
    SUBGOAL_THEN `((a:complex) * b) / b = a` SUBST1_TAC THENL
     [MP_TAC(SPECL [`p:num`; `f:complex->real`; `b:complex`; `&0`]
        BEAL_VEXACT_NE) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_UNIT_PAYS; beal_cyclic_fiber_pays];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_PAYS; BEAL_CYCLIC_SHAPE_VD_NONNEG]);;

let BEAL_CYCLIC_TWOCUBES_HEIGHT_ORDER_BIG = prove
 (`!n k. 5 <= n ==> &n * &k = &0 \/ &5 <= &n * &k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_EQ; REAL_OF_NUM_LE] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  DISJ2_TAC THEN TRANS_TAC LE_TRANS `n * 1` THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let BEAL_CYCLIC_TWOCUBES_HEIGHT_PAID = prove
 (`!p n e k x.
        5 <= n /\ (e = 0 \/ e = 1) /\
        x = (&(e * (n - 1)) * (&2 * beal_cyclic_shape_vd beal_cyclic_hex p) +
             &n * &k) - &e * beal_cyclic_shape_vd beal_cyclic_hex p
        ==> x = &0 \/
            &1 <= beal_cyclic_shape_vd beal_cyclic_hex p + x / &4`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST1_TAC)) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_TWOCUBES_HEIGHT_ORDER_BIG) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&4 <= &(n - 1)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &n * &k` MP_TAC THENL
   [SIMP_TAC[REAL_LE_MUL; REAL_POS]; ALL_TAC] THEN
  REWRITE_TAC[beal_cyclic_shape_vd; beal_cyclic_shape_wild;
              beal_cyclic_shape_n] THEN
  ASM_SMT_TAC[]);;

let BEAL_TWOCUBES_HEIGHT_PAYS_Y = prove
 (`!p f n e al s.
        beal_pabs p f /\ beal_twocubes_solution n e al s
        ==> ?y. beal_cyclic_fiber_pays beal_cyclic_fiber_four p f
                  (beal_twocubes_y n e al) y
                  (beal_cyclic_shape_vd beal_cyclic_hex p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    BEAL_CYCLIC_TWOCUBES_HEIGHT_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_TWOCUBES_EQUATION) THEN
  SUBGOAL_THEN `5 <= n /\ (e = 0 \/ e = 1) /\ ~(s:int = &0)`
  (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_SMT_TAC[beal_twocubes_solution];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jexact p f pbeal_rho (beal_cyclic_shape_vd beal_cyclic_hex p)
                (beal_cyclic_shape_vd beal_cyclic_hex p - &1)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`beal_cyclic_hex`; `p:num`; `f:complex->real`;
                  `pbeal_zeta`] BEAL_CYCLIC_SHAPE_ROOT_JET_DET) THEN
    ASM_REWRITE_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_ROOT] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[beal_cyclic_shape_det; beal_cyclic_shape_vel;
                beal_cyclic_shape_e; PBEAL_EIS_RHO_ZETA_ALT] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jexact p f (Cx(&3))
      (&2 * beal_cyclic_shape_vd beal_cyclic_hex p)
      (&2 * beal_cyclic_shape_vd beal_cyclic_hex p - &1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JEXACT_POW_LOSS; PBEAL_EIS_RHO_SQUARE; BEAL_JEXACT_NEG;
     COMPLEX_NEG_NEG];
    ALL_TAC] THEN
  ABBREV_TAC `k = index p (num_of_int(abs(s:int)))` THEN
  SUBGOAL_THEN `beal_jexact p f (Cx(real_of_int s)) (&k) (&k - &1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ASM_SIMP_TAC[BEAL_JEXACT_INTCAST]; ALL_TAC] THEN
  EXISTS_TAC
   `(&(e * (n - 1)) * (&2 * beal_cyclic_shape_vd beal_cyclic_hex p) +
     &n * &k) - &e * beal_cyclic_shape_vd beal_cyclic_hex p` THEN
  MATCH_MP_TAC BEAL_CYCLIC_TWOCUBES_HEIGHT_PAYS THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL
     [`p:num`; `f:complex->real`;
      `--(Cx(&3) pow (e * (n - 1)) * Cx(real_of_int s) pow n)`;
      `pbeal_rho pow e`;
      `&(e * (n - 1)) * (&2 * beal_cyclic_shape_vd beal_cyclic_hex p) +
       &n * &k`;
      `&e * beal_cyclic_shape_vd beal_cyclic_hex p`; `&1`]
      BEAL_JEXACT_DIV_LOSS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_JEXACT_NEG THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC RAND_CONV
         [REAL_ARITH `((a:real) + b) - d = a + b - d`] THEN
        ASM_SIMP_TAC[BEAL_JEXACT_MUL_LOSS; BEAL_JEXACT_POW_LOSS];
        MATCH_MP_TAC BEAL_JEXACT_POW_LOSS THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC
     `pbeal_rho pow e * beal_twocubes_y n e al =
      --(Cx(&3) pow (e * (n - 1)) * Cx(real_of_int s) pow n)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(r = Cx(&0)) ==> (r * y) / r = y`) THEN
    REWRITE_TAC[COMPLEX_POW_EQ_0; PBEAL_EIS_RHO_NZ];
    ASM_MESON_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_PAID]]);;

(* The product X Z at a prime, the coprimality of X and of Z with            *)
(* Y = X + Z, a sum over two indices.                                        *)

let BEAL_CYCLIC_TWOCUBES_HEIGHT_PROD = prove
 (`!p f n e al s nn.
        beal_pabs p f /\ beal_twocubes_solution n e al s /\
        &nn = norm al pow 2
        ==> beal_jexact p f (beal_twocubes_x n al * beal_twocubes_z n e al)
              (&n * &(index p nn)) (&n * &(index p nn) - &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o SYM))) THEN
  ASM_REWRITE_TAC[BEAL_TWOCUBES_PROD] THEN
  SUBGOAL_THEN `(e = 0 \/ e = 1) /\ ~(nn = 0)`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_SMT_TAC[beal_twocubes_solution];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
  ASM_SIMP_TAC[real_pow; REAL_POW_1; REAL_MUL_LID; REAL_MUL_LNEG; CX_NEG;
    CX_POW; BEAL_JEXACT_NEG; BEAL_JEXACT_POW_LOSS; BEAL_JEXACT_NATCAST]);;

let BEAL_CYCLIC_TWOCUBES_HEIGHT_COP_Y = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> ring_coprime (imag_quadratic_integers 3)
              (beal_twocubes_x n al,beal_twocubes_y n e al) /\
            ring_coprime (imag_quadratic_integers 3)
              (beal_twocubes_z n e al,beal_twocubes_y n e al)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_TWOCUBES_COP_XZ) THEN
  REWRITE_TAC[PBEAL_EIS_COPRIME; beal_twocubes_y] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:complex` (X_CHOOSE_THEN `v:complex`
     STRIP_ASSUME_TAC)))) THEN
  ASM_SIMP_TAC[PBEAL_EIS_CLOSED] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`u - v:complex`; `v:complex`];
    MAP_EVERY EXISTS_TAC [`v - u:complex`; `u:complex`]] THEN
  ASM_SIMP_TAC[PBEAL_EIS_CLOSED] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `Cx(&1)`)) THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_TWOCUBES_HEIGHT_SUM2 = prove
 (`!u:num->real. sum {0,1} u = u 0 + u 1`,
  GEN_TAC THEN SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
    NOT_IN_EMPTY; ARITH_EQ; REAL_ADD_RID]);;

let BEAL_TWOCUBES_HEIGHT_FINITE_BOUND = prove
 (`!p f n e al s nn j.
        beal_pabs p f /\ beal_twocubes_solution n e al s /\
        &nn = norm al pow 2
        ==> ?u:num->real.
               (!i. i IN {0,1}
                    ==> beal_cyclic_fiber_input beal_cyclic_fiber_four p f
                          (&5) j (beal_twocubes_height_num n e al i)
                          (beal_twocubes_y n e al) (u i)) /\
               &2 * (j * (&n * &(index p nn) / &2) -
                     beal_cyclic_shape_vd beal_cyclic_hex p)
               <= sum {0,1} u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    BEAL_CYCLIC_TWOCUBES_HEIGHT_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    BEAL_CYCLIC_TWOCUBES_HEIGHT_COP_Y) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_TWOCUBES_COP_XZ) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_TWOCUBES_HEIGHT_PROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `beal_twocubes_x n al`]
    BEAL_VEXACT_EXISTS) THEN
  ASM_SIMP_TAC[PBEAL_M3_ALG_EISENSTEIN] THEN
  DISCH_THEN(X_CHOOSE_TAC `vx:real`) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `beal_twocubes_z n e al`]
    BEAL_VEXACT_EXISTS) THEN
  ASM_SIMP_TAC[PBEAL_M3_ALG_EISENSTEIN] THEN
  DISCH_THEN(X_CHOOSE_TAC `vz:real`) THEN
  SUBGOAL_THEN `&n * &(index p nn) = &0 \/ &5 <= &n * &(index p nn)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_ORDER_BIG; beal_twocubes_solution];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `beal_twocubes_x n al`;
                `beal_twocubes_z n e al`; `&n * &(index p nn)`;
                `vx:real`; `vz:real`]
    BEAL_CYCLIC_TWOCUBES_HEIGHT_PAYS_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `beal_twocubes_z n e al`;
                `beal_twocubes_x n al`; `&n * &(index p nn)`;
                `vz:real`; `vx:real`]
    BEAL_CYCLIC_TWOCUBES_HEIGHT_PAYS_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[PBEAL_EIS_COPRIME_SYM; COMPLEX_MUL_SYM];
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(SPEC_ALL BEAL_TWOCUBES_HEIGHT_PAYS_Y) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y:real`) THEN
  SUBGOAL_THEN `beal_vexact p f (beal_twocubes_y n e al) y` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cyclic_fiber_pays; beal_jexact];
    ALL_TAC] THEN
  EXISTS_TAC
   `\i:num. if i = 0
            then j * vz - beal_cyclic_shape_vd beal_cyclic_hex p
            else j * vx - beal_cyclic_shape_vd beal_cyclic_hex p` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[beal_twocubes_height_num; beal_cyclic_fiber_input] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [MAP_EVERY EXISTS_TAC
       [`vz:real`; `vx:real`; `y:real`;
        `beal_cyclic_shape_vd beal_cyclic_hex p`];
      MAP_EVERY EXISTS_TAC
       [`vx:real`; `vz:real`; `y:real`;
        `beal_cyclic_shape_vd beal_cyclic_hex p`]] THEN
    ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_VD_NONNEG;
      BEAL_TWOCUBES_HEIGHT_COP; BEAL_JEXACT_NEG; beal_cyclic_fiber_pays];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n * &(index p nn) = vx + vz` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_VEXACT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `f:complex->real`;
      `beal_twocubes_x n al * beal_twocubes_z n e al`] THEN
    ASM_SMT_TAC[BEAL_VEXACT_MUL; beal_jexact];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_SUM2; ARITH_EQ] THEN
  SUBGOAL_THEN `&n * &(index p nn) / &2 = (vx + vz) / &2` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* The prime sum of the exponents vd of the hex shape is (log 3) / 2.        *)

let BEAL_CYCLIC_TWOCUBES_HEIGHT_SUM_VD = prove
 (`beal_cyclic_has_prime_sum (\p. beal_cyclic_shape_vd beal_cyclic_hex p)
                             (log(&3) / &2)`,
  ASM_SIMP_TAC[BEAL_CYCLIC_HAS_PRIME_SUM_DIV_CONST;
    BEAL_CYCLIC_HAS_PRIME_SUM_THREE;
    beal_cyclic_shape_vd; beal_cyclic_shape_wild; beal_cyclic_shape_n]);;

let BEAL_TWOCUBES_HEIGHT_PRIME_SUM = prove
 (`!n e al s nn j.
        beal_twocubes_solution n e al s /\ &nn = norm al pow 2
        ==> beal_cyclic_has_prime_sum
              (\p. j * (&n * &(index p nn) / &2) -
                   beal_cyclic_shape_vd beal_cyclic_hex p)
              (j * beal_twocubes_height n al - log(&3) / &2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN `~(nn = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_twocubes_solution];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_twocubes_height] THEN
  ASM_SMT_TAC[BEAL_CYCLIC_HAS_PRIME_SUM_SUB;
    BEAL_CYCLIC_TWOCUBES_HEIGHT_SUM_VD; BEAL_CYCLIC_HAS_PRIME_SUM_CONST_MUL;
    BEAL_CYCLIC_HAS_PRIME_SUM_DIV_CONST;
    BEAL_CYCLIC_HAS_PRIME_SUM_FACTORIZATION]);;

(* ------------------------------------------------------------------------- *)
(* The numbers.                                                              *)
(* ------------------------------------------------------------------------- *)

(* By the numeric tool of Beal/beal_numerics.ml.                             *)

let BEAL_TWOCUBES_HEIGHT_VALID = prove
 (`beal_cyclic_fiber_valid beal_cyclic_fiber_four (&5) (&56758 / &100000)`,
  REWRITE_TAC[beal_cyclic_fiber_valid; beal_cyclic_fiber_s;
              beal_cyclic_fiber_q; beal_cyclic_fiber_min_m;
              beal_cyclic_fiber_cap; beal_cyclic_fiber_same;
              beal_cyclic_fiber_unit_gain; BEAL_CYCLIC_FIBER_DISTINCT;
              beal_cyclic_shape_score; beal_cyclic_shape_weight_log] THEN
  BEAL_NUM_TAC);;

let BEAL_TWOCUBES_HEIGHT_ENOUGH = prove
 (`beal_twocubes_height_overhead +
   beal_cyclic_fiber_expense beal_cyclic_fiber_four 2 + log(&3) / &2
   <= &6758 / &100000 * (&177 * log(&2) / &2)`,
  REWRITE_TAC[beal_twocubes_height_overhead; beal_cyclic_fiber_expense;
              beal_cyclic_fiber_total_loss; beal_cyclic_fiber_s;
              beal_cyclic_fiber_d; beal_cyclic_fiber_k; beal_cyclic_fiber_q;
              BEAL_CYCLIC_FIBER_DISTINCT; beal_cyclic_shape_delta;
              beal_cyclic_shape_e; beal_cyclic_shape_n;
              beal_cyclic_budget] THEN
  BEAL_NUM_TAC);;

let BEAL_TWOCUBES_HEIGHT_BIG = prove
 (`&9 <= beal_twocubes_height_overhead + (&177 * log(&2) / &2) / &2`,
  REWRITE_TAC[beal_twocubes_height_overhead] THEN BEAL_NUM_TAC);;

(* ------------------------------------------------------------------------- *)
(* Applying the degree-four cyclic inequality to the Eisenstein equation.    *)
(* ------------------------------------------------------------------------- *)

(* The norm of an Eisenstein integer as a natural number.                    *)

let BEAL_CYCLIC_TWOCUBES_HEIGHT_NORM_NAT = prove
 (`!b. b IN ring_carrier(imag_quadratic_integers 3)
       ==> ?nn. &nn = norm b pow 2`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP PBEAL_EIS_NORM_INT) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `num_of_int m` THEN
  ASM_SMT_TAC[]);;

let BEAL_TWOCUBES_HEIGHT_SMALL = prove
 (`!n e al s. beal_twocubes_solution n e al s
                  ==> beal_twocubes_height n al <= &177 * log(&2) / &2`,
  ASSUME_TAC BEAL_CYCLIC_FIBER_BOUND THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?nn. &nn = norm(al:complex) pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_TWOCUBES_HEIGHT_NORM_NAT; beal_twocubes_solution];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&56758 / &100000 * beal_twocubes_height n al - log(&3) / &2 <=
    (beal_twocubes_height_overhead + beal_twocubes_height n al / &2) +
    beal_cyclic_fiber_expense beal_cyclic_fiber_four 2`
  MP_TAC THENL
   [ALL_TAC;
    MP_TAC BEAL_TWOCUBES_HEIGHT_ENOUGH THEN ASM_REAL_ARITH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`beal_cyclic_fiber_four`; `&5`; `&56758 / &100000`; `{0,1}`;
    `\i:num. beal_twocubes_height_num n e al i`;
    `\i:num. beal_twocubes_y n e al`;
    `beal_twocubes_height_overhead + beal_twocubes_height n al / &2`;
    `&56758 / &100000 * beal_twocubes_height n al - log(&3) / &2`;
    `\p:num. &56758 / &100000 * (&n * &(index p nn) / &2) -
             beal_cyclic_shape_vd beal_cyclic_hex p`]) THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
    NOT_IN_EMPTY; ARITH] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[BEAL_TWOCUBES_HEIGHT_VALID; NOT_INSERT_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_TWOCUBES_HEIGHT_FAMILY];
    ASM_SIMP_TAC[BEAL_TWOCUBES_HEIGHT_PRIME_SUM];
    MP_TAC BEAL_TWOCUBES_HEIGHT_BIG THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[BEAL_TWOCUBES_HEIGHT_ARCH_BOUND];
    ASM_SMT_TAC[BEAL_TWOCUBES_HEIGHT_FINITE_BOUND]]);;

let BEAL_TWOCUBES_BOUND_NORM = prove
 (`!n e al s. beal_twocubes_solution n e al s
                   ==> (norm al pow 2) pow n <= &2 pow 177`,
  ASSUME_TAC BEAL_TWOCUBES_HEIGHT_SMALL THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `e:num`; `al:complex`; `s:int`]) THEN
  ASM_REWRITE_TAC[beal_twocubes_height] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `log((norm(al:complex) pow 2) pow n) <= log(&2 pow 177)`
  MP_TAC THENL
   [ASM_SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &2`; BEAL_TWOCUBES_Q_POS] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[LOG_MONO_LE]]);;
