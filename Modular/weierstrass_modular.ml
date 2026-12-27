(* ========================================================================= *)
(* The invariants of a lattice and the modular forms of level one.           *)
(*                                                                           *)
(* For a lattice with basis w1, w2: the Eisenstein sums are those of         *)
(* Modular/eisenstein.ml, lattice_eisenstein w1 w2 k = w2^-k G_k(w1 / w2)    *)
(* for k >= 3 (LATTICE_EISENSTEIN_EISENSTEIN_G), so that for Im(w1 / w2) > 0 *)
(* g2 = (4 / 3) (pi / w2)^4 E_4(w1 / w2) and g3 = (8 / 27) (pi / w2)^6       *)
(* E_6(w1 / w2) (LATTICE_G2_EISENSTEIN_E, LATTICE_G3_EISENSTEIN_E, with      *)
(* zeta(4) and zeta(6) = pi^6 / 945, RIEMANN_ZETA_6), and by the identity    *)
(* 1728 Delta = E_4^3 - E_6^2 of Modular/level_one.ml g2^3 - 27 g3^2 = (2 pi *)
(* / w2)^12 Delta(w1 / w2) (LATTICE_DISCRIMINANT_MODULAR). For a lattice     *)
(* a (Z tau + Z) with any basis: g2^3 - 27 g3^2 = (2 pi / a)^12 Delta(tau)   *)
(* (LATTICE_DISCRIMINANT_TAU), where Delta is modular_discriminant of        *)
(* Modular/discriminant.ml.                                                  *)
(* ========================================================================= *)

needs "Modular/weierstrass_addition.ml";;
needs "Modular/level_one.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein sums of a lattice and the Eisenstein series.               *)
(* ------------------------------------------------------------------------- *)

let LATTICE_BASIS_TAU = prove
 (`!a t. ~(a = Cx(&0)) /\ ~(Im t = &0) ==> lattice_basis (a * t) a`,
  ONCE_REWRITE_TAC[GSYM LATTICE_BASIS_SYM] THEN
  SIMP_TAC[lattice_basis; COMPLEX_FIELD `~(a = Cx(&0)) ==> (a * t) / a = t`]);;

let LATTICE_EISENSTEIN_EISENSTEIN_G = prove
 (`!w1 w2 k.
        lattice_basis w1 w2 /\ 3 <= k
        ==> lattice_eisenstein w1 w2 k =
            inv(w2 pow k) * eisenstein_g k (w1 / w2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(w2 = Cx(&0)) /\ ~(Im(w1 / w2) = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LATTICE_BASIS_SYM; lattice_basis];
    ALL_TAC] THEN
  ASM_SIMP_TAC[lattice_eisenstein; eisenstein_g; GSYM FAMILY_SUM_COMPLEX_LMUL;
    FAMILY_SUMMABLE_EISENSTEIN_G] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; LATTICE_POINT] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN
  REWRITE_TAC[GSYM COMPLEX_INV_MUL; GSYM COMPLEX_POW_MUL] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(w2 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let RIEMANN_ZETA_6 = prove
 (`riemann_zeta(Cx(&6)) = Cx(pi pow 6 / &945)`,
  MP_TAC(SPEC `3` RIEMANN_ZETA_EVEN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV BERNOULLI_CONV) THEN
  ASM_SMT_TAC[]);;

let LATTICE_G2_EISENSTEIN_E = prove
 (`!w1 w2.
        lattice_basis w1 w2 /\ &0 < Im(w1 / w2)
        ==> lattice_g2 w1 w2 =
            Cx(&4 / &3) * (Cx pi / w2) pow 4 * eisenstein_e 4 (w1 / w2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[lattice_g2; LATTICE_EISENSTEIN_EISENSTEIN_G; ARITH;
    EISENSTEIN_G_EISENSTEIN_E; RIEMANN_ZETA_4; CX_DIV; CX_POW] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP LATTICE_BASIS_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

let LATTICE_G3_EISENSTEIN_E = prove
 (`!w1 w2.
        lattice_basis w1 w2 /\ &0 < Im(w1 / w2)
        ==> lattice_g3 w1 w2 =
            Cx(&8 / &27) * (Cx pi / w2) pow 6 * eisenstein_e 6 (w1 / w2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[lattice_g3; LATTICE_EISENSTEIN_EISENSTEIN_G; ARITH;
    EISENSTEIN_G_EISENSTEIN_E; RIEMANN_ZETA_6; CX_DIV; CX_POW] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP LATTICE_BASIS_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The discriminant g2^3 - 27 g3^2 and the modular discriminant.             *)
(* ------------------------------------------------------------------------- *)

let LATTICE_DISCRIMINANT_MODULAR = prove
 (`!w1 w2.
        lattice_basis w1 w2 /\ &0 < Im(w1 / w2)
        ==> lattice_g2 w1 w2 pow 3 - Cx(&27) * lattice_g3 w1 w2 pow 2 =
            (Cx(&2) * Cx pi / w2) pow 12 * modular_discriminant (w1 / w2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LATTICE_G2_EISENSTEIN_E; LATTICE_G3_EISENSTEIN_E] THEN
  MP_TAC(SPEC `w1 / w2` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; CX_DIV] THEN
  SPEC_TAC(`Cx pi / w2`,`p:complex`) THEN GEN_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let LATTICE_DISCRIMINANT_TAU = prove
 (`!w1 w2 a t.
        lattice_basis w1 w2 /\ ~(a = Cx(&0)) /\ &0 < Im t /\
        period_lattice (a * t) a = period_lattice w1 w2
        ==> lattice_g2 w1 w2 pow 3 - Cx(&27) * lattice_g3 w1 w2 pow 2 =
            (Cx(&2) * Cx pi / a) pow 12 * modular_discriminant t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lattice_basis (a * t) a` ASSUME_TAC THENL
   [ASM_SMT_TAC[LATTICE_BASIS_TAU];
    ALL_TAC] THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `a * t:complex`; `a:complex`]
    LATTICE_FUNCTIONS_BASIS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[LATTICE_DISCRIMINANT_MODULAR;
    COMPLEX_FIELD `~(a = Cx(&0)) ==> (a * t) / a = t`]);;
