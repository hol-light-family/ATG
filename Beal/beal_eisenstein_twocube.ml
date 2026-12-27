(* ========================================================================= *)
(* Beal's conjecture: two statements on the Eisenstein integers and on the   *)
(* split of two cubes that Beal/pbeal_eisenstein.ml (PBEAL_EIS_...) and      *)
(* Beal/pbeal_twocube.ml (PBEAL_TWOCUBE_...) do not have, in the notation of *)
(* these files: the Eisenstein integers are imag_quadratic_integers 3 in     *)
(* complex_ring, omega is pbeal_zeta, the square root of -3 is pbeal_rho,    *)
(* the conjugate is cnj, the norm of b is norm b pow 2, coprime is           *)
(* ring_coprime.                                                             *)
(*                                                                           *)
(*   BEAL_EISENSTEIN_COPRIME_COORD   if al and cnj al are coprime then the   *)
(*                                   coordinates u, v of al = u + v omega    *)
(*                                   (integer variables) are coprime         *)
(*   BEAL_EISENSTEIN_SPLIT           PBEAL_TWOCUBE_SPLIT for an odd exponent *)
(*                                                                           *)
(* Used in Beal/beal_twocubes_data.ml (BEAL_TWOCUBES_OFF_DIAG, _SEVEN,       *)
(* _EXISTS_SOLUTION).                                                        *)
(* Priority: num (integer variables are annotated).                          *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/pbeal_twocube.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The coordinates of an element coprime to its conjugate are coprime.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_EISENSTEIN_COPRIME_COORD = prove
 (`!al (u:int) (v:int).
        ring_coprime (imag_quadratic_integers 3) (al,cnj al) /\
        al = Cx(real_of_int u) + Cx(real_of_int v) * pbeal_zeta
        ==> coprime(u,v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  REWRITE_TAC[PBEAL_EIS_COPRIME] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[PBEAL_EIS_IN_ZETA; LEFT_IMP_EXISTS_THM; LEFT_AND_EXISTS_THM;
              RIGHT_AND_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`s:complex`; `t:complex`; `u1:int`; `v1:int`; `u2:int`; `v2:int`] THEN
  REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`(real_of_int u1 + real_of_int u2) * real_of_int u +
     (real_of_int v2 - real_of_int v1 - real_of_int u2) * real_of_int v`;
    `real_of_int u1 * real_of_int v + real_of_int v1 * real_of_int u -
     real_of_int v1 * real_of_int v - real_of_int u2 * real_of_int v +
     real_of_int v2 * real_of_int u`;
    `&1`; `&0`] PBEAL_EIS_ZETA_COORDS) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; PBEAL_EIS_ZETA_CNJ; CX_MUL; CX_ADD;
                CX_SUB] THEN
    MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[int_mul_th; int_add_th; int_sub_th; int_coprime]]);;

(* ------------------------------------------------------------------------- *)
(* The split of two cubes (odd exponent prime to 3: no sign).                *)
(* ------------------------------------------------------------------------- *)

let BEAL_EISENSTEIN_SPLIT = prove
 (`!(x:int) (y:int) (z:int) (n:num).
        ~(3 divides n) /\ ODD n /\ coprime(x,y) /\ &0 < z /\
        x pow 3 + y pow 3 = z pow n
        ==> ?(e:num) (s:int) (m:int) (b:complex).
               e <= 1 /\
               (e = 1 <=> &3 divides (x + y)) /\
               (e = 1 <=> &3 divides z) /\
               x + y = &3 pow (e * (n - 1)) * s pow n /\
               x pow 2 - x * y + y pow 2 = &3 pow e * m pow n /\
               z = &3 pow e * s * m /\
               &0 < s /\ &0 < m /\
               b IN ring_carrier(imag_quadratic_integers 3) /\
               real_of_int m = norm b pow 2 /\
               ring_coprime (imag_quadratic_integers 3) (b,cnj b) /\
               coprime(m,&3) /\ coprime(m,x + y) /\
               pbeal_zeta * Cx(real_of_int x) +
               pbeal_zeta pow 2 * Cx(real_of_int y) =
               pbeal_rho pow e * b pow n`,
  ASM_SMT_TAC[PBEAL_TWOCUBE_SPLIT]);;
