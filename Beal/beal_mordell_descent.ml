(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,k), k >= 11: from a solution of         *)
(* y^2 = x^3 + z^(2m+1) to a reduced binary cubic form of discriminant z     *)
(* that represents |z|^m at a primitive vector.                              *)
(*                                                                           *)
(* The main theorem is BEAL_MORDELL_FINITE: |- beal_mordell_problem. Its     *)
(* proof cites the exclusion (BEAL_MORDELL_EXCLUSION of                      *)
(* Beal/beal_mordell_certificate.ml).                                        *)
(*                                                                           *)
(* The idea (classical; Mordell): write z^(2m+1) = z T^2 with T = |z|^m      *)
(* (BEAL_MORDELL_POW_SPLIT), so y^2 = x^3 + z T^2. BEAL_MORDELL_LIFT gives a *)
(* valid cubic with leading coefficient a = T, Hessian coefficient A = x     *)
(* and discriminant z (then g = y by the syzygy at (1,0)).                   *)
(* BEAL_MORDELL_REDUCE makes it normal by a unimodular change of variables;  *)
(* the vector (1,0), where F = T and H = x, becomes a primitive vector t     *)
(* (BEAL_MORDELL_INVERSE) with F(t) = |z|^m, H(t) = x <= 2^64 and H(t)       *)
(* coprime to z: a case in the sense of beal_mordell_case, which the         *)
(* exclusion forbids.                                                        *)
(*                                                                           *)
(* The cubic of BEAL_MORDELL_LIFT is given by its components; its leading    *)
(* coefficient is the given number u (the T above, a name that HOL           *)
(* reserves): with x s + u^2 w = 1,  b = s y,                                *)
(* c = (s^2 z - w x (s x + 1)) u,  d = b c' - 2 B',  B = B' u,  where        *)
(* c' = c / u and B' = -w y; the three claims are then polynomial identities *)
(* modulo the two relations, and INT_RING proves all three.                  *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_cubic.ml, Beal/beal_mordell_equations.ml,        *)
(* Beal/beal_mordell_reduction.ml (BEAL_MORDELL_REDUCE),                     *)
(* Beal/beal_mordell_certificate.ml (BEAL_MORDELL_EXCLUSION).                *)
(* Used in Beal/beal_mordell_signature34.ml (BEAL_MORDELL_FINITE).           *)
(* Priority: num; integers annotated.                                        *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;
needs "Beal/beal_mordell_equations.ml";;
needs "Beal/beal_mordell_reduction.ml";;
needs "Beal/beal_mordell_certificate.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_MORDELL_LIFT = prove
 (`!x y z u:int.
        y pow 2 = x pow 3 + z * u pow 2 /\
        coprime(x,u pow 2) /\ ~(u = &0)
        ==> ?b c d B.
                beal_mordell_valid (u,b,c,d,B) /\
                beal_mordell_disc (u,b,c,d,B) = z /\
                beal_mordell_hess_a (u,b,c,d,B) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_coprime] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s:int` (X_CHOOSE_TAC `w:int`)) ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`s * y:int`;
    `(s pow 2 * z - w * x * (s * x + &1)) * u:int`;
    `(s * y) * (s pow 2 * z - w * x * (s * x + &1)) - &2 * (--w * y):int`;
    `(--w * y) * u:int`] THEN
  REWRITE_TAC[beal_mordell_valid; beal_mordell_disc; beal_mordell_hess_a;
              beal_mordell_hess_c] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let BEAL_MORDELL_INVERSE = prove
 (`!p q. beal_mordell_det p q pow 2 = &1
         ==> ?t1 t2. coprime(t1,t2) /\
                     beal_mordell_combo p q (t1,t2) = (&1,&0)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_mordell_det; beal_mordell_combo;
              PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`p1:int`; `p2:int`; `q1:int`; `q2:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`q2 * (p1 * q2 - p2 * q1):int`; `--p2 * (p1 * q2 - p2 * q1):int`] THEN
  ASM_SMT_TAC[int_coprime]);;

(* z^(2m+1) = z (|z|^m)^2 (the first step of the descent) *)

let BEAL_MORDELL_POW_SPLIT = prove
 (`!(z:int) m. z pow (2 * m + 1) = z * (abs z pow m) pow 2`,
  ASM_SMT_TAC[INT_POW_ADD; INT_POW_POW; INT_POW2_ABS]);;

(* The descent, with the exclusion BEAL_MORDELL_EXCLUSION cited *)

let BEAL_MORDELL_FINITE = prove
 (`beal_mordell_problem`,
  MP_TAC BEAL_MORDELL_EXCLUSION THEN
  REWRITE_TAC[beal_mordell_problem] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(y:int) pow 2 = x pow 3 + z pow (2 * m + 1)` THEN
  REWRITE_TAC[BEAL_MORDELL_POW_SPLIT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?b c d B. beal_mordell_valid (abs(z:int) pow m,b,c,d,B) /\
              beal_mordell_disc (abs z pow m,b,c,d,B) = z /\
              beal_mordell_hess_a (abs z pow m,b,c,d,B) = x`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MORDELL_LIFT THEN EXISTS_TAC `y:int` THEN
    ASM_SMT_TAC[INT_POW_EQ_0; INT_COPRIME_ABS; INT_COPRIME_POW];
    ALL_TAC] THEN
  ABBREV_TAC `f:int#int#int#int#int = (abs(z:int) pow m,b,c,d,B)` THEN
  SUBGOAL_THEN
   `?p q. beal_mordell_det p q pow 2 = &1 /\
          beal_mordell_normal (beal_mordell_trans f p q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_MORDELL_REDUCE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t1 t2. coprime(t1,t2) /\ beal_mordell_combo p q (t1,t2) = (&1,&0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MORDELL_INVERSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`beal_mordell_trans f p q`; `m:num`; `(t1:int,t2:int)`]) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
  ASM_SIMP_TAC[beal_mordell_case; BEAL_MORDELL_TRANS_VALID;
               BEAL_MORDELL_TRANS_DISC; BEAL_MORDELL_TRANS_F;
               BEAL_MORDELL_TRANS_H; BEAL_MORDELL_H_ONE] THEN
  ASM_SMT_TAC[BEAL_MORDELL_F_ONE]);;
