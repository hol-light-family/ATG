(* ========================================================================= *)
(* The completed zeta function of a lattice: continuity off the lattice and  *)
(* the pole at the origin.                                                   *)
(*                                                                           *)
(* The function lattice_zeta_hat w1 w2 u = zeta(u) - s2 u - (pi / A) cnj(u)  *)
(* of Modular/weierstrass_zeta_hat.ml is the sum of the Weierstrass zeta     *)
(* function, which is holomorphic off the lattice with the principal part    *)
(* 1 / u at the origin, and of a function that is linear over the reals.     *)
(* Hence:                                                                    *)
(*                                                                           *)
(*   LATTICE_ZETA_HAT_CONTINUOUS_ON, LATTICE_ZETA_HAT_CONTINUOUS_AT: it is   *)
(*     continuous on the complement of the lattice.                          *)
(*   LATTICE_ZETA_HAT_POLE: zeta_hat(u) - 1 / u tends to 0 as u tends to 0.  *)
(*     (The difference is 0 at u = 0 itself, since zeta(0) = 0 and           *)
(*     inv(Cx(&0)) = Cx(&0), so the limit may be composed with any function  *)
(*     that tends to 0.)                                                     *)
(*                                                                           *)
(* The pole in the nome. Let u be the sum of a series a(1) q + a(2) q^2 +    *)
(* ... in the nome q = nome h z on a half-plane b < Im z, with a(1) = 1.     *)
(* Then u = q (1 + psi q) with psi = (u - q) / q^2, a function that tends to *)
(* a(2) at the cusp, so that                                                 *)
(*                                                                           *)
(*   1 / u - 1 / q = -psi / (1 + psi q) --> -a(2)       (QSERIES_INV_POLE),  *)
(*                                                                           *)
(* and with the pole of zeta_hat at the origin                               *)
(*                                                                           *)
(*   zeta_hat(u(z)) - 1 / q --> -a(2)   (LATTICE_ZETA_HAT_QSERIES_POLE_GEN). *)
(*                                                                           *)
(* LATTICE_ZETA_HAT_QSERIES_POLE is the case a(2) = 0, that is,              *)
(* u = q + O(q^3): then zeta_hat(u(z)) - 1 / q tends to 0 at the cusp.       *)
(* ========================================================================= *)

needs "Modular/weierstrass_zeta_hat.ml";;
needs "Multivariate/periodic_holomorphic.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Continuity off the lattice.                                               *)
(* ------------------------------------------------------------------------- *)

let LATTICE_ZETA_HAT_CONTINUOUS_ON = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> lattice_zeta_hat w1 w2 continuous_on
               ((:complex) DIFF period_lattice w1 w2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[GSYM FUN_EQ_THM; ETA_AX] lattice_zeta_hat] THEN
  REPEAT(MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_COMPLEX_LMUL; CONTINUOUS_ON_ID; CONTINUOUS_ON_CNJ;
    ETA_AX; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_LATTICE_ZETA]);;

let LATTICE_ZETA_HAT_CONTINUOUS_AT = prove
 (`!w1 w2 u. lattice_basis w1 w2 /\ ~(u IN period_lattice w1 w2)
             ==> lattice_zeta_hat w1 w2 continuous (at u)`,
  ASM_SMT_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_DIFF_PERIOD_LATTICE;
    LATTICE_ZETA_HAT_CONTINUOUS_ON]);;

(* ------------------------------------------------------------------------- *)
(* The pole at the origin.                                                   *)
(* ------------------------------------------------------------------------- *)

let LATTICE_ZETA_HAT_POLE = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> ((\u. lattice_zeta_hat w1 w2 u - inv u) --> Cx(&0))
               (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[lattice_zeta_hat;
    COMPLEX_RING `(a - b - c) - d:complex = (a - d) - b - c`] THEN
  MP_TAC(ISPECL
   [`\u. (lattice_zeta w1 w2 u - inv u) - lattice_s2 w1 w2 * u -
         Cx(pi / abs(Im(cnj w1 * w2))) * cnj u`; `Cx(&0)`]
   CONTINUOUS_AT) THEN
  REWRITE_TAC[LATTICE_ZETA_0; COMPLEX_INV_0; CNJ_CX; COMPLEX_MUL_RZERO;
              COMPLEX_SUB_REFL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CONTINUOUS_SUB THEN
  SIMP_TAC[CONTINUOUS_COMPLEX_LMUL; CONTINUOUS_AT_CNJ] THEN
  MATCH_MP_TAC CONTINUOUS_SUB THEN
  ASM_SMT_TAC[CONTINUOUS_COMPLEX_LMUL; CONTINUOUS_AT_ID;
    CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_DIFF_PERIOD_LATTICE;
    LATTICE_ZETA_PRINCIPAL_PART; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of a function u = q + a(2) q^2 + ... of the nome q.           *)
(* ------------------------------------------------------------------------- *)

let QSERIES_INV_POLE = prove
 (`!h (u:complex->complex) a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums u z) (from 0)) /\
        a 0 = Cx(&0) /\ a 1 = Cx(&1)
        ==> ((\z. inv(u z) - inv(nome h z)) --> --(a 2)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?c. (!z. b < Im z
             ==> ((\n. c n * nome h z pow n) sums (u z - nome h z pow 1))
                 (from 0)) /\
        c 0 = Cx(&0) /\ c 1 = Cx(&0) /\ c 2 = a 2`
  (X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `\n. (a:num->complex) n - (if n = 1 then Cx(&1) else Cx(&0))` THEN
    ASM_SIMP_TAC[ARITH_EQ; COMPLEX_SUB_REFL; COMPLEX_SUB_RZERO;
      COMPLEX_SUB_RDISTRIB; SERIES_SUB; QSERIES_NOME_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. (u z - nome h z pow 1) / nome h z pow 2) --> a 2) at_im_posinfinity`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`h:real`; `\z. (u z - nome h z pow 1) / nome h z pow 2`;
      `\n. (c:num->complex)(n + 2)`; `b:real`] QSERIES_LIMIT) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC QSERIES_DIV_NOME_POW THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `psi = \z. (u z - nome h z pow 1) / nome h z pow 2` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `((\z. Cx(&1) + psi z * nome h z) --> Cx(&1)) at_im_posinfinity`
  (LABEL_TAC "den") THENL
   [SUBGOAL_THEN `Cx(&1) = Cx(&1) + a 2 * Cx(&0)`
     (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
    THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SIMP_TAC[LIM_ADD; LIM_CONST; LIM_COMPLEX_MUL;
      LIM_NOME_AT_IM_POSINFINITY; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\z. --(psi z) / (Cx(&1) + psi z * nome h z)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `eventually
       (\z. b < Im z /\ dist(Cx(&1) + psi z * nome h z,Cx(&1)) < &1)
       at_im_posinfinity`
    MP_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AND] THEN
     ASM_SMT_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT; tendsto; REAL_LT_01];
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(Cx(&1) + psi z * nome h z = Cx(&0))` MP_TAC THENL
       [ASM_SMT_TAC[dist; COMPLEX_SUB_LZERO; NORM_NEG; COMPLEX_NORM_CX];
        ALL_TAC] THEN
      MP_TAC(SPEC_ALL NOME_NZ) THEN
      EXPAND_TAC "psi" THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `--(a 2) = --((a:num->complex) 2) / Cx(&1)`
   (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
  THENL [REWRITE_TAC[COMPLEX_DIV_1]; ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_DIV THEN
  ASM_SMT_TAC[LIM_NEG; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The pole in the nome.                                                     *)
(* ------------------------------------------------------------------------- *)

let LATTICE_ZETA_HAT_QSERIES_POLE_GEN = prove
 (`!w1 w2 h (u:complex->complex) a b.
        lattice_basis w1 w2 /\ &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums u z) (from 0)) /\
        a 0 = Cx(&0) /\ a 1 = Cx(&1)
        ==> ((\z. lattice_zeta_hat w1 w2 (u z) - inv(nome h z)) --> --(a 2))
            at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. lattice_zeta_hat w1 w2 (u z) - inv(nome h z)) =
    (\z. (lattice_zeta_hat w1 w2 (u z) - inv(u z)) +
         (inv(u z) - inv(nome h z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_ADD_LID] THEN
  MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`at_im_posinfinity`; `u:complex->complex`;
      `\v. lattice_zeta_hat w1 w2 v - inv v`; `Cx(&0)`; `Cx(&0)`]
     LIM_COMPOSE_AT) THEN
    ASM_SMT_TAC[o_DEF; LATTICE_ZETA_HAT_POLE; QSERIES_LIMIT; ALWAYS_EVENTUALLY;
      lattice_zeta_hat; LATTICE_ZETA_0; COMPLEX_INV_0; CNJ_CX;
      COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    ASM_SMT_TAC[QSERIES_INV_POLE]]);;

let LATTICE_ZETA_HAT_QSERIES_POLE = prove
 (`!w1 w2 h (u:complex->complex) a b.
        lattice_basis w1 w2 /\ &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums u z) (from 0)) /\
        a 0 = Cx(&0) /\ a 1 = Cx(&1) /\ a 2 = Cx(&0)
        ==> ((\z. lattice_zeta_hat w1 w2 (u z) - inv(nome h z)) --> Cx(&0))
            at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_ZETA_HAT_QSERIES_POLE_GEN) THEN
  ASM_REWRITE_TAC[COMPLEX_NEG_0]);;
