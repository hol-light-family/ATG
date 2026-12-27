(* ========================================================================= *)
(* Eisenstein integers in the notation of the Beal development: basic facts. *)
(*                                                                           *)
(* The Eisenstein integers are E = imag_quadratic_integers 3, a subring of   *)
(* complex_ring with generator r = quad_omega 3 = (1 + sqrt(-3))/2 (as in    *)
(* Baker/flt3.ml). Here everything is phrased with the constants of          *)
(* Beal/pbeal_defs.ml: pbeal_zeta = r - 1 (a primitive cube root of unity)   *)
(* and pbeal_rho = 2 r - 1 = zeta - zeta^2 (a square root of -3). The        *)
(* results on norms and units are proved here from Baker/flt3.ml and         *)
(* Baker/quadint_ring.ml.                                                    *)
(*                                                                           *)
(* Main results (all names start with PBEAL_EIS_):                           *)
(* - zeta, rho: PBEAL_EIS_ZETA_QUADRATIC, _ZETA_CUBE, _RHO_SQUARE,           *)
(*   _RHO_ZETA_ALT, _RHO_II, _ZETA_CNJ, _RHO_CNJ, _ZETA_IN, _RHO_IN,         *)
(*   _ZETA_UNIT, _ZETA_NORM, _RHO_NORM, _RHO_NZ.                             *)
(* - the ring: PBEAL_EIS_CLAUSES (the ring operations are the complex ones), *)
(*   _CLOSED and the tactic PBEAL_EIS_CARRIER_TAC (membership in the         *)
(*   carrier), _CNJ_IN, _PID, _BEZOUT_RING.                                  *)
(* - coordinates: PBEAL_EIS_IN_ZETA (b = u + v zeta, u, v integers), _IN_RHO *)
(*   (2 b = a + d rho, a = d mod 2), _ZETA_COORDS, _RHO_COORDS (uniqueness), *)
(*   _NORM_ZETA, _NORM_ZETA_INT, _NORM_RHO, _TRACE_RHO, _COORDS (trace,      *)
(*   b - cnj b and norm in the coordinates a, d), _NORM_INT, _MUL_CNJ.       *)
(* - units: PBEAL_EIS_UNIT_CASES (the six units), _UNIT_CUBE, _UNIT_IN.      *)
(* - divisibility: PBEAL_EIS_DIVIDES, _DIVIDES_CNJ.                          *)
(* - coprimality: PBEAL_EIS_COPRIME (Bezout form: s a + t b = 1),            *)
(*   _COPRIME_IN, _COPRIME_SYM, _COPRIME_LMUL, _COPRIME_RMUL, _COPRIME_POW,  *)
(*   _COPRIME_DIVISORS, _COPRIME_NORM (norm of b coprime to n in Z gives b   *)
(*   coprime to n in E), _COPRIME_MUL_POW (a b = c^n with a, b coprime: a is *)
(*   a unit times an n-th power; UFD_COPRIME_MUL_POW of ANT/ufd.ml in        *)
(*   complex notation).                                                      *)
(* - the element bt = zeta x + zeta^2 y of x^3 + y^3 = (x + y) bt (cnj bt):  *)
(*   PBEAL_EIS_TWOCUBE_CNJ, _TWOCUBE_TRACE (bt + cnj bt = -(x + y)).         *)
(* - negation: PBEAL_EIS_NEG_IN, _DIVIDES_NEG, _COPRIME_NEG;                 *)
(*   trace and norm in the coordinates u, v: _TRACE_ZETA, _COORDS_ZETA.      *)
(*                                                                           *)
(* The norm of b is norm b pow 2 (a real number, the cast of a nonnegative   *)
(* integer for b in E), conjugation is cnj.                                  *)
(* Priority: num (integer variables are annotated).                          *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 98 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The constants zeta and rho.                                               *)
(* ------------------------------------------------------------------------- *)

let PBEAL_EIS_ZETA_QUADRATIC = prove
 (`pbeal_zeta pow 2 + pbeal_zeta + Cx(&1) = Cx(&0)`,
  REWRITE_TAC[pbeal_zeta] THEN MP_TAC FLT3_OMEGA_SQUARE THEN
  CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_ZETA_CUBE = prove
 (`pbeal_zeta pow 3 = Cx(&1)`,
  MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_RHO_ZETA_ALT = prove
 (`pbeal_rho = Cx(&2) * pbeal_zeta + Cx(&1)`,
  REWRITE_TAC[pbeal_zeta; pbeal_rho] THEN CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_RHO_SQUARE = prove
 (`pbeal_rho pow 2 = --Cx(&3)`,
  REWRITE_TAC[pbeal_rho] THEN MP_TAC FLT3_OMEGA_SQUARE THEN
  CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_RHO_II = prove
 (`pbeal_rho = ii * Cx(sqrt(&3))`,
  REWRITE_TAC[pbeal_rho; quad_omega] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC COMPLEX_FIELD);;

let PBEAL_EIS_ZETA_CNJ = prove
 (`cnj pbeal_zeta = pbeal_zeta pow 2`,
  REWRITE_TAC[pbeal_zeta; CNJ_SUB; CNJ_CX; QUAD_OMEGA_CNJ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC FLT3_OMEGA_SQUARE THEN CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_RHO_CNJ = prove
 (`cnj pbeal_rho = --pbeal_rho`,
  REWRITE_TAC[pbeal_rho; CNJ_SUB; CNJ_MUL; CNJ_CX; QUAD_OMEGA_CNJ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_ZETA_IN = prove
 (`pbeal_zeta IN ring_carrier(imag_quadratic_integers 3)`,
  REWRITE_TAC[pbeal_zeta] THEN SIMP_TAC[FLT3_CLOSED]);;

let PBEAL_EIS_RHO_IN = prove
 (`pbeal_rho IN ring_carrier(imag_quadratic_integers 3)`,
  REWRITE_TAC[pbeal_rho] THEN SIMP_TAC[FLT3_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* The ring: operations, closure, the unit zeta, the norm of rho.            *)
(* ------------------------------------------------------------------------- *)

let PBEAL_EIS_CLAUSES = prove
 (`ring_0 (imag_quadratic_integers 3) = Cx(&0) /\
   ring_1 (imag_quadratic_integers 3) = Cx(&1) /\
   ring_neg (imag_quadratic_integers 3) = (--) /\
   ring_add (imag_quadratic_integers 3) = (+) /\
   ring_mul (imag_quadratic_integers 3) = ( * ) /\
   ring_sub (imag_quadratic_integers 3) = (-) /\
   ring_pow (imag_quadratic_integers 3) = (pow)`,
  REWRITE_TAC[IMAG_QUADRATIC_INTEGERS_CLAUSES;
              IMAG_QUADRATIC_INTEGERS_SUB_POW]);;

let PBEAL_EIS_CNJ_IN = prove
 (`!b. cnj b IN ring_carrier(imag_quadratic_integers 3) <=>
       b IN ring_carrier(imag_quadratic_integers 3)`,
  MESON_TAC[IMAG_QUADRATIC_INTEGERS_CNJ; CNJ_CNJ]);;

let PBEAL_EIS_CLOSED = prove
 (`(!n:int. Cx(real_of_int n) IN ring_carrier(imag_quadratic_integers 3)) /\
   (!n:num. Cx(&n) IN ring_carrier(imag_quadratic_integers 3)) /\
   (!x. integer x ==> Cx x IN ring_carrier(imag_quadratic_integers 3)) /\
   quad_omega 3 IN ring_carrier(imag_quadratic_integers 3) /\
   pbeal_zeta IN ring_carrier(imag_quadratic_integers 3) /\
   pbeal_rho IN ring_carrier(imag_quadratic_integers 3) /\
   (!x y. x IN ring_carrier(imag_quadratic_integers 3) /\
          y IN ring_carrier(imag_quadratic_integers 3)
          ==> x + y IN ring_carrier(imag_quadratic_integers 3)) /\
   (!x y. x IN ring_carrier(imag_quadratic_integers 3) /\
          y IN ring_carrier(imag_quadratic_integers 3)
          ==> x - y IN ring_carrier(imag_quadratic_integers 3)) /\
   (!x y. x IN ring_carrier(imag_quadratic_integers 3) /\
          y IN ring_carrier(imag_quadratic_integers 3)
          ==> x * y IN ring_carrier(imag_quadratic_integers 3)) /\
   (!x. x IN ring_carrier(imag_quadratic_integers 3)
        ==> --x IN ring_carrier(imag_quadratic_integers 3)) /\
   (!x n. x IN ring_carrier(imag_quadratic_integers 3)
          ==> x pow n IN ring_carrier(imag_quadratic_integers 3)) /\
   (!x. x IN ring_carrier(imag_quadratic_integers 3)
        ==> cnj x IN ring_carrier(imag_quadratic_integers 3))`,
  ASM_SMT_TAC[FLT3_INT_IN; PBEAL_EIS_ZETA_IN; PBEAL_EIS_RHO_IN;
    PBEAL_EIS_CNJ_IN; FLT3_CLOSED]);;

(* Membership in the carrier by the closure rules, applied one by one (as    *)
(* FLT3_CARRIER_TAC of Baker/flt3.ml, with zeta, rho, integer casts and      *)
(* conjugates); it fails unless it solves the goal.                          *)

let PBEAL_EIS_CARRIER_TAC : tactic =
  let cths = CONJUNCTS PBEAL_EIS_CLOSED and iths = CONJUNCTS INTEGER_CLOSED in
  let acc = [el 0 cths; el 1 cths; el 3 cths; el 4 cths; el 5 cths;
             el 0 iths; INTEGER_REAL_OF_INT] in
  let mps = [el 6 cths; el 7 cths; el 8 cths; el 9 cths; el 10 cths;
             el 11 cths; el 2 cths] @ tl iths in
  REPEAT(CONJ_TAC ORELSE FIRST_ASSUM ACCEPT_TAC ORELSE
         FIRST(map MATCH_ACCEPT_TAC acc) ORELSE
         FIRST(map MATCH_MP_TAC mps)) THEN NO_TAC;;

let PBEAL_EIS_ZETA_UNIT = prove
 (`ring_unit (imag_quadratic_integers 3) pbeal_zeta`,
  REWRITE_TAC[pbeal_zeta; FLT3_UNIT_OMEGA]);;

let PBEAL_EIS_ZETA_NORM = prove
 (`norm pbeal_zeta = &1`,
  MP_TAC PBEAL_EIS_ZETA_UNIT THEN
  SIMP_TAC[IMAG_QUADRATIC_INTEGERS_UNIT]);;

let PBEAL_EIS_RHO_NORM = prove
 (`norm pbeal_rho pow 2 = &3`,
  REWRITE_TAC[GSYM CX_INJ; CX_POW; COMPLEX_NORM_POW_2; PBEAL_EIS_RHO_CNJ] THEN
  MP_TAC PBEAL_EIS_RHO_SQUARE THEN CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_RHO_NZ = prove
 (`~(pbeal_rho = Cx(&0))`,
  ASM_SMT_TAC[PBEAL_EIS_RHO_NORM; COMPLEX_NORM_0]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates, norm and trace.                                              *)
(* ------------------------------------------------------------------------- *)

let PBEAL_EIS_IN_ZETA = prove
 (`!b. b IN ring_carrier(imag_quadratic_integers 3) <=>
       ?u v:int. b = Cx(real_of_int u) + Cx(real_of_int v) * pbeal_zeta`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[FLT3_IN] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:real` (X_CHOOSE_THEN `q:real`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`int_of_real(p + q)`; `int_of_real q`] THEN
    SUBGOAL_THEN
     `real_of_int(int_of_real(p + q)) = p + q /\
      real_of_int(int_of_real q) = q`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM int_rep] THEN ASM_SIMP_TAC[INTEGER_ADD]; ALL_TAC] THEN
    ASM_REWRITE_TAC[pbeal_zeta; CX_ADD] THEN CONV_TAC COMPLEX_RING;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN PBEAL_EIS_CARRIER_TAC]);;

let PBEAL_EIS_ZETA_COORDS = prove
 (`!u v u' v'. Cx u + Cx v * pbeal_zeta = Cx u' + Cx v' * pbeal_zeta <=>
               u = u' /\ v = v'`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`3`; `u - v:real`; `v:real`; `u' - v':real`; `v':real`]
    QUAD_OMEGA_COORDS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ARITH] THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[pbeal_zeta; CX_SUB] THEN CONV_TAC COMPLEX_RING;
    REAL_ARITH_TAC]);;

let PBEAL_EIS_RHO_COORDS = prove
 (`!a d a' d'. Cx a + Cx d * pbeal_rho = Cx a' + Cx d' * pbeal_rho <=>
               a = a' /\ d = d'`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`a + d:real`; `&2 * d`; `a' + d':real`; `&2 * d'`]
    PBEAL_EIS_ZETA_COORDS) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[PBEAL_EIS_RHO_ZETA_ALT; CX_ADD; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    REAL_ARITH_TAC]);;

let PBEAL_EIS_NORM_ZETA = prove
 (`!u v. norm(Cx u + Cx v * pbeal_zeta) pow 2 = u pow 2 - u * v + v pow 2`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `Cx u + Cx v * pbeal_zeta = Cx(u - v) + Cx v * quad_omega 3`
  SUBST1_TAC THENL
   [REWRITE_TAC[pbeal_zeta; CX_SUB] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SMT_TAC[QUAD_OMEGA_NORM]);;

let PBEAL_EIS_NORM_RHO = prove
 (`!a d. norm(Cx a + Cx d * pbeal_rho) pow 2 = a pow 2 + &3 * d pow 2`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `Cx a + Cx d * pbeal_rho = Cx(a + d) + Cx(&2 * d) * pbeal_zeta`
  SUBST1_TAC THENL
   [REWRITE_TAC[PBEAL_EIS_RHO_ZETA_ALT; CX_ADD; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[PBEAL_EIS_NORM_ZETA] THEN CONV_TAC REAL_RING);;

let PBEAL_EIS_NORM_ZETA_INT = prove
 (`!u v:int.
        norm(Cx(real_of_int u) + Cx(real_of_int v) * pbeal_zeta) pow 2 =
        real_of_int(u pow 2 - u * v + v pow 2)`,
  REWRITE_TAC[PBEAL_EIS_NORM_ZETA; int_add_th; int_sub_th; int_mul_th;
              int_pow_th]);;

let PBEAL_EIS_TRACE_RHO = prove
 (`!b a d. Cx(&2) * b = Cx a + Cx d * pbeal_rho
           ==> b + cnj b = Cx a /\
               b - cnj b = Cx d * pbeal_rho /\
               &4 * norm b pow 2 = a pow 2 + &3 * d pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `cnj`) THEN
  REWRITE_TAC[CNJ_MUL; CNJ_ADD; CNJ_CX; PBEAL_EIS_RHO_CNJ] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
    POP_ASSUM(K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\z:complex. norm z pow 2`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM;
                REAL_POW_MUL; PBEAL_EIS_NORM_RHO] THEN
    REAL_ARITH_TAC]);;

let PBEAL_EIS_IN_RHO = prove
 (`!b. b IN ring_carrier(imag_quadratic_integers 3) <=>
       ?a d:int. (a == d) (mod &2) /\
                 Cx(&2) * b =
                 Cx(real_of_int a) + Cx(real_of_int d) * pbeal_rho`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[PBEAL_EIS_IN_ZETA] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`&2 * u - v:int`; `v:int`] THEN
    CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL;
                PBEAL_EIS_RHO_ZETA_ALT] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[int_congruent; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `d:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k:int`) ASSUME_TAC) THEN
    SUBGOAL_THEN
     `b = Cx(real_of_int k) + Cx(real_of_int d) * quad_omega 3`
    SUBST1_TAC THENL [ALL_TAC; PBEAL_EIS_CARRIER_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `Cx o real_of_int`) THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[o_THM; int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL;
                pbeal_rho] THEN
    CONV_TAC COMPLEX_RING]);;

let PBEAL_EIS_COORDS = prove
 (`!b. b IN ring_carrier(imag_quadratic_integers 3)
       ==> ?a d:int.
              (a == d) (mod &2) /\
              Cx(&2) * b =
              Cx(real_of_int a) + Cx(real_of_int d) * pbeal_rho /\
              b + cnj b = Cx(real_of_int a) /\
              b - cnj b = Cx(real_of_int d) * pbeal_rho /\
              &4 * norm b pow 2 = real_of_int(a pow 2 + &3 * d pow 2)`,
  ASM_SMT_TAC[PBEAL_EIS_IN_RHO; PBEAL_EIS_TRACE_RHO]);;

let PBEAL_EIS_NORM_INT = prove
 (`!b. b IN ring_carrier(imag_quadratic_integers 3)
       ==> ?m:int. &0 <= m /\ real_of_int m = norm b pow 2`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `n:num` o
    MATCH_MP IMAG_QUADRATIC_INTEGERS_NORM_POW_2) THEN
  EXISTS_TAC `&n:int` THEN ASM_REWRITE_TAC[int_of_num_th; INT_POS]);;

let PBEAL_EIS_MUL_CNJ = prove
 (`!b. b * cnj b = Cx(norm b pow 2) /\ cnj b * b = Cx(norm b pow 2)`,
  REWRITE_TAC[CX_POW; COMPLEX_MUL_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* Units.                                                                    *)
(* ------------------------------------------------------------------------- *)

let PBEAL_EIS_UNIT_NORM_INT = prove
 (`!a b:int. a pow 2 - a * b + b pow 2 = &1
             ==> a = &1 /\ b = &0 \/ a = -- &1 /\ b = &0 \/
                 a = &0 /\ b = &1 \/ a = &0 /\ b = -- &1 \/
                 a = &1 /\ b = &1 \/ a = -- &1 /\ b = -- &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(a:int) <= abs(&1:int) /\ abs(b:int) <= abs(&1:int)`
  MP_TAC THENL
   [REWRITE_TAC[INT_LE_SQUARE_ABS] THEN
    MP_TAC(SPEC `a - &2 * b:int` INT_LE_SQUARE) THEN
    MP_TAC(SPEC `b - &2 * a:int` INT_LE_SQUARE) THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let PBEAL_EIS_UNIT_CASES = prove
 (`!u. ring_unit (imag_quadratic_integers 3) u <=>
       u = Cx(&1) \/ u = --Cx(&1) \/
       u = pbeal_zeta \/ u = --pbeal_zeta \/
       u = pbeal_zeta pow 2 \/ u = --(pbeal_zeta pow 2)`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[IMAG_QUADRATIC_INTEGERS_UNIT; PBEAL_EIS_IN_ZETA] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` ASSUME_TAC))
     (MP_TAC o AP_TERM `\x:real. x pow 2`)) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[PBEAL_EIS_NORM_ZETA_INT; REAL_POW_ONE] THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PBEAL_EIS_UNIT_NORM_INT) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG] THEN
    MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING;
    STRIP_TAC THEN ASM_REWRITE_TAC[IMAG_QUADRATIC_INTEGERS_UNIT] THEN
    (CONJ_TAC THENL [PBEAL_EIS_CARRIER_TAC; ALL_TAC]) THEN
    REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; COMPLEX_NORM_POW;
                PBEAL_EIS_ZETA_NORM; REAL_ABS_NUM; REAL_POW_ONE]]);;

let PBEAL_EIS_UNIT_CUBE = prove
 (`!u. ring_unit (imag_quadratic_integers 3) u
       ==> u pow 3 = Cx(&1) \/ u pow 3 = --Cx(&1)`,
  GEN_TAC THEN REWRITE_TAC[PBEAL_EIS_UNIT_CASES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MP_TAC PBEAL_EIS_ZETA_CUBE THEN
  CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_UNIT_IN = prove
 (`!u. ring_unit (imag_quadratic_integers 3) u
       ==> u IN ring_carrier(imag_quadratic_integers 3)`,
  SIMP_TAC[IMAG_QUADRATIC_INTEGERS_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility, coprimality (Bezout form), powers.                          *)
(* ------------------------------------------------------------------------- *)

let PBEAL_EIS_PID = prove
 (`PID(imag_quadratic_integers 3)`,
  MATCH_MP_TAC IMAG_QUADRATIC_INTEGERS_PID THEN REWRITE_TAC[IN_INSERT]);;

let PBEAL_EIS_BEZOUT_RING = prove
 (`bezout_ring(imag_quadratic_integers 3)`,
  SIMP_TAC[PID_IMP_BEZOUT_RING; PBEAL_EIS_PID]);;

let PBEAL_EIS_DIVIDES = prove
 (`!a b. ring_divides (imag_quadratic_integers 3) a b <=>
         a IN ring_carrier(imag_quadratic_integers 3) /\
         b IN ring_carrier(imag_quadratic_integers 3) /\
         ?c. c IN ring_carrier(imag_quadratic_integers 3) /\ b = a * c`,
  REWRITE_TAC[IMAG_QUADRATIC_INTEGERS_DIVIDES]);;

let PBEAL_EIS_DIVIDES_CNJ = prove
 (`!a b. ring_divides (imag_quadratic_integers 3) (cnj a) (cnj b) <=>
         ring_divides (imag_quadratic_integers 3) a b`,
  SUBGOAL_THEN
   `!a b. ring_divides (imag_quadratic_integers 3) a b
          ==> ring_divides (imag_quadratic_integers 3) (cnj a) (cnj b)`
   (fun th -> MESON_TAC[th; CNJ_CNJ]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[PBEAL_EIS_DIVIDES; PBEAL_EIS_CNJ_IN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `cnj c` THEN
  ASM_REWRITE_TAC[PBEAL_EIS_CNJ_IN; CNJ_MUL]);;

let PBEAL_EIS_COPRIME = prove
 (`!a b. ring_coprime (imag_quadratic_integers 3) (a,b) <=>
         a IN ring_carrier(imag_quadratic_integers 3) /\
         b IN ring_carrier(imag_quadratic_integers 3) /\
         ?s t. s IN ring_carrier(imag_quadratic_integers 3) /\
               t IN ring_carrier(imag_quadratic_integers 3) /\
               s * a + t * b = Cx(&1)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[BEZOUT_RING_COPRIME; PBEAL_EIS_BEZOUT_RING] THEN
  ASM_SMT_TAC[PBEAL_EIS_CLAUSES; COMPLEX_MUL_SYM]);;

let PBEAL_EIS_COPRIME_IN = prove
 (`!a b. ring_coprime (imag_quadratic_integers 3) (a,b)
         ==> a IN ring_carrier(imag_quadratic_integers 3) /\
             b IN ring_carrier(imag_quadratic_integers 3)`,
  SIMP_TAC[ring_coprime]);;

let PBEAL_EIS_COPRIME_SYM = prove
 (`!a b. ring_coprime (imag_quadratic_integers 3) (a,b) <=>
         ring_coprime (imag_quadratic_integers 3) (b,a)`,
  MESON_TAC[RING_COPRIME_SYM]);;

let PBEAL_EIS_COPRIME_LMUL = prove
 (`!a b c. ring_coprime (imag_quadratic_integers 3) (a,c) /\
           ring_coprime (imag_quadratic_integers 3) (b,c)
           ==> ring_coprime (imag_quadratic_integers 3) (a * b,c)`,
  ASM_SMT_TAC[RING_COPRIME_LMUL; FLT3_UFD; PBEAL_EIS_CLAUSES;
    PBEAL_EIS_COPRIME_IN]);;

let PBEAL_EIS_COPRIME_RMUL = prove
 (`!a b c. ring_coprime (imag_quadratic_integers 3) (a,b) /\
           ring_coprime (imag_quadratic_integers 3) (a,c)
           ==> ring_coprime (imag_quadratic_integers 3) (a,b * c)`,
  ONCE_REWRITE_TAC[PBEAL_EIS_COPRIME_SYM] THEN
  REWRITE_TAC[PBEAL_EIS_COPRIME_LMUL]);;

let PBEAL_EIS_COPRIME_POW = prove
 (`!a b m n. ring_coprime (imag_quadratic_integers 3) (a,b)
             ==> ring_coprime (imag_quadratic_integers 3)
                   (a pow m,b pow n)`,
  ASM_SMT_TAC[PBEAL_EIS_COPRIME_IN; RING_COPRIME_LPOW; RING_COPRIME_RPOW;
    FLT3_UFD; PBEAL_EIS_CLAUSES]);;

let PBEAL_EIS_COPRIME_DIVISORS = prove
 (`!a b c d. ring_coprime (imag_quadratic_integers 3) (a,b) /\
             ring_divides (imag_quadratic_integers 3) c a /\
             ring_divides (imag_quadratic_integers 3) d b
             ==> ring_coprime (imag_quadratic_integers 3) (c,d)`,
  MESON_TAC[RING_COPRIME_DIVISORS]);;

let PBEAL_EIS_COPRIME_NORM = prove
 (`!b m n:int.
        b IN ring_carrier(imag_quadratic_integers 3) /\
        real_of_int m = norm b pow 2 /\ coprime(m,n)
        ==> ring_coprime (imag_quadratic_integers 3)
              (b,Cx(real_of_int n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_coprime] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:int` (X_CHOOSE_TAC `v:int`)))) THEN
  ASM_REWRITE_TAC[PBEAL_EIS_COPRIME; FLT3_INT_IN] THEN
  MAP_EVERY EXISTS_TAC
   [`cnj b * Cx(real_of_int u)`; `Cx(real_of_int v)`] THEN
  REPEAT(CONJ_TAC THENL [PBEAL_EIS_CARRIER_TAC; ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Cx o real_of_int`) THEN
  ASM_REWRITE_TAC[o_THM; int_add_th; int_mul_th; int_of_num_th; CX_ADD;
                  CX_MUL; GSYM PBEAL_EIS_MUL_CNJ] THEN
  CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_COPRIME_MUL_POW = prove
 (`!a b c n. a IN ring_carrier(imag_quadratic_integers 3) /\
             b IN ring_carrier(imag_quadratic_integers 3) /\
             c IN ring_carrier(imag_quadratic_integers 3) /\
             ring_coprime (imag_quadratic_integers 3) (a,b) /\
             a * b = c pow n
             ==> ?u g. ring_unit (imag_quadratic_integers 3) u /\
                       g IN ring_carrier(imag_quadratic_integers 3) /\
                       a = u * g pow n`,
  MP_TAC(ISPEC `imag_quadratic_integers 3` UFD_COPRIME_MUL_POW) THEN
  REWRITE_TAC[FLT3_UFD; PBEAL_EIS_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The element zeta x + zeta^2 y: conjugate and trace (x, y real; the uses   *)
(* have casts of integers).                                                  *)
(* ------------------------------------------------------------------------- *)

let PBEAL_EIS_TWOCUBE_CNJ = prove
 (`!x y. cnj(pbeal_zeta * Cx x + pbeal_zeta pow 2 * Cx y) =
         pbeal_zeta pow 2 * Cx x + pbeal_zeta * Cx y`,
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_POW; CNJ_CX; PBEAL_EIS_ZETA_CNJ] THEN
  MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_TWOCUBE_TRACE = prove
 (`!x y. (pbeal_zeta * Cx x + pbeal_zeta pow 2 * Cx y) +
         cnj(pbeal_zeta * Cx x + pbeal_zeta pow 2 * Cx y) =
         --Cx(x + y)`,
  REWRITE_TAC[PBEAL_EIS_TWOCUBE_CNJ; CX_ADD] THEN
  MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Negation; trace and norm in the coordinates u, v (b = u + v zeta).        *)
(* ------------------------------------------------------------------------- *)

let PBEAL_EIS_NEG_IN = prove
 (`!a. --a IN ring_carrier(imag_quadratic_integers 3) <=>
       a IN ring_carrier(imag_quadratic_integers 3)`,
  ASM_SMT_TAC[PBEAL_EIS_CLOSED; COMPLEX_NEG_NEG]);;

let PBEAL_EIS_DIVIDES_NEG = prove
 (`(!a b. ring_divides (imag_quadratic_integers 3) (--a) b <=>
          ring_divides (imag_quadratic_integers 3) a b) /\
   (!a b. ring_divides (imag_quadratic_integers 3) a (--b) <=>
          ring_divides (imag_quadratic_integers 3) a b)`,
  REWRITE_TAC[PBEAL_EIS_DIVIDES; PBEAL_EIS_NEG_IN] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `--c:complex` THEN ASM_REWRITE_TAC[PBEAL_EIS_NEG_IN] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_COPRIME_NEG = prove
 (`(!a b. ring_coprime (imag_quadratic_integers 3) (--a,b) <=>
          ring_coprime (imag_quadratic_integers 3) (a,b)) /\
   (!a b. ring_coprime (imag_quadratic_integers 3) (a,--b) <=>
          ring_coprime (imag_quadratic_integers 3) (a,b))`,
  REWRITE_TAC[ring_coprime; PBEAL_EIS_NEG_IN; PBEAL_EIS_DIVIDES_NEG]);;

let PBEAL_EIS_TRACE_ZETA = prove
 (`!u v. (Cx u + Cx v * pbeal_zeta) + cnj(Cx u + Cx v * pbeal_zeta) =
         Cx(&2 * u - v)`,
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; PBEAL_EIS_ZETA_CNJ; CX_SUB;
              CX_MUL] THEN
  MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING);;

let PBEAL_EIS_COORDS_ZETA = prove
 (`!b. b IN ring_carrier(imag_quadratic_integers 3)
       ==> ?u v:int.
              b = Cx(real_of_int u) + Cx(real_of_int v) * pbeal_zeta /\
              b + cnj b = Cx(real_of_int(&2 * u - v)) /\
              norm b pow 2 = real_of_int(u pow 2 - u * v + v pow 2)`,
  ASM_SMT_TAC[PBEAL_EIS_IN_ZETA; PBEAL_EIS_TRACE_ZETA;
    PBEAL_EIS_NORM_ZETA_INT]);;
