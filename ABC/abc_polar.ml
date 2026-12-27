(* ========================================================================= *)
(* Entry point for paper section 5: equivariant polarization, jet-           *)
(* compatible form (ABC_POLAR_POLAR). For all large primes p, the linear     *)
(* retraction theorem and the triangular retraction theorem give a           *)
(* retraction of the Witt distribution presentation through                  *)
(* D = (card I q p^(s-1)) DIV 10000, and its transpose (transfer) is the     *)
(* polarization.                                                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The statement has no constant of its own: ABC_POLAR_POLAR states it,    *)
(*   with universe sets u, v in the place of a quantification over types     *)
(*   (encoding: ABC/abc_polar_statement.ml). Users take u = (:A), v = (:B)   *)
(*   for their index types. The sign matrices are ABC_POLAR_SIGNS            *)
(*   (ABC/abc_polar_signs.ml), also loaded here.                             *)
(* Proof. For p > card I * q from ABC_POLAR_LINE_RETRACTION,                 *)
(* ABC_POLAR_TRI_RETRACTION_THEOREM applied to the image system              *)
(* (ABC_POLAR_IMAGE_IN, _IMAGE_COEFF, _IMAGE_IS_WEIGHTED_HOMOGENEOUS) with   *)
(* D = card I * q * p^(s-1) DIV 10000 gives a triangular retraction; the     *)
(* polarization is abc_polar_transfer (ABC_POLAR_TRANSFER_LINEAR, _ONE,      *)
(* _AXIS, ABC_POLAR_JET_TRANSFER), after converting the real degree bound to *)
(* D (ABC_POLAR_WEIGHT_WT).                                                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_statement.ml";;
needs "ABC/abc_polar_signs.ml";;
needs "ABC/abc_polar_dual_transfer.ml";;
needs "ABC/abc_polar_retraction_triangular.ml";;
needs "ABC/abc_polar_linear.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_POLAR_POLAR = prove
 (`!(u:A->bool) (v:B->bool).
        !II JJ (A:A->B->int) s q.
          FINITE II /\ ~(II = {}) /\ II SUBSET u /\
          FINITE JJ /\ JJ SUBSET v /\
          abc_polar_moments II JJ A /\ 0 < s /\ 2 <= q
          ==> ?N. !p. N <= p /\ prime p /\ ~(p = 2)
                      ==> ?Tr. abc_polar_polarization II JJ A p s
                                ((&(CARD II) * &q * &p pow (s - 1)) / &10000)
                                (&s * &q * &p pow (s - 1)) Tr`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_LINE_RETRACTION) THEN
  REWRITE_TAC[abc_polar_line_retraction_statement] THEN
  DISCH_THEN(MP_TAC o SPECL [`II:A->bool`; `JJ:B->bool`; `A:A->B->int`;
                             `q:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  EXISTS_TAC `MAX N0 (CARD(II:A->bool) * q + 1)` THEN
  X_GEN_TAC `p:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= p <=> a <= p /\ b <= p`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `b:B->A->int` STRIP_ASSUME_TAC)
    (X_CHOOSE_TAC `L:((A->num)->int)->((B->num)->int)`)) THEN
  ABBREV_TAC `D = (CARD(II:A->bool) * q * p EXP (s - 1)) DIV 10000` THEN
  SUBGOAL_THEN `&D < &p pow s` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT; LET_TRANS; DIV_LE; EXP;
     LT_MULT_RCANCEL; EXP_EQ_0; MULT_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:(B#num->num)->int.
      abc_witt_deg (integer_mod_ring p) (abc_witt_wt p)
        ((&(CARD(II:A->bool)) * &q * &p pow (s - 1)) / &10000) f
      ==> abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) (&D) f`
  (LABEL_TAC "hdeg") THENL
   [GEN_TAC THEN REWRITE_TAC[abc_witt_deg; abc_witt_on_supp] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `m:B#num->num` THEN
    MATCH_MP_TAC(TAUT `(a ==> b) ==> (c ==> a) ==> (c ==> b)`) THEN
    SIMP_TAC[ABC_POLAR_WEIGHT_WT; REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &10000`] THEN
    ASM_SMT_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_TRI_RETRACTION_THEOREM) THEN
  REWRITE_TAC[abc_polar_tri_retraction_statement] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`II:A->bool`; `JJ:B->bool`; `p:num`; `s:num`;
    `(CARD(II:A->bool) * q) DIV 10000`; `q:num`; `D:num`;
    `\i j. ring_of_int (integer_mod_ring p) ((A:A->B->int) i j)`;
    `b:B->A->int`;
    `abc_polar_image (integer_mod_ring p) p s (II:A->bool) (JJ:B->bool)
       (A:A->B->int)`;
    `L:((A->num)->int)->((B->num)->int)`]) THEN
  SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_INT; ABC_POLAR_IMAGE_IN;
     ABC_POLAR_IMAGE_IS_WEIGHTED_HOMOGENEOUS; ABC_POLAR_IMAGE_COEFF;
       FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; EXP_EQ_0; DIV_DIV; MULT_AC;
         DIV_MULT2];
    DISCH_THEN(X_CHOOSE_TAC `L':((A#num->num)->int)->((B#num->num)->int)`)] THEN
  EXISTS_TAC `abc_polar_transfer p s (II:A->bool) (JJ:B->bool) D L'` THEN
  REWRITE_TAC[abc_polar_polarization] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_TRANSFER_LINEAR];
    ASM_SMT_TAC[ABC_POLAR_TRANSFER_ONE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_POLAR_TRANSFER_AXIS THEN
    EXISTS_TAC `A:A->B->int` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `s:num`; `II:A->bool`; `JJ:B->bool`; `A:A->B->int`;
                   `D:num`; `q:num`;
                   `L':((A#num->num)->int)->((B#num->num)->int)`;
                   `f:(B#num->num)->int`; `g:(B#num->num)->int`;
                   `z:B->num->int`; `rho:real`] ABC_POLAR_JET_TRANSFER) THEN
    ASM_SIMP_TAC[abc_polar_encode]]);;
