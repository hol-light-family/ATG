(* ========================================================================= *)
(* Hilbert's tenth problem over Q is undecidable: the reduction of the       *)
(* problem over Z to the problem over Q, from the Diophantine definition of  *)
(* Z in Q.                                                                   *)
(*                                                                           *)
(* Hilbert's tenth problem over Z is undecidable (M. Davis, H. Putnam,       *)
(* J. Robinson and Y. Matiyasevich): no Sigma-1 set of natural numbers       *)
(* contains exactly the codes of the polynomials with integer coefficients   *)
(* that have no integer zero (H10Z_NONSOLVABLE_NOT_SIGMA1 of                 *)
(* Elliptic/h10zundec.ml). That a definition of Z in Q carries               *)
(* undecidability over to Q goes back to J. Robinson, "Definability and      *)
(* decision problems in arithmetic"; for Diophantine definitions and         *)
(* Hilbert's tenth problem see B. Poonen, "Hilbert's tenth problem over      *)
(* rings of number-theoretic interest". This file has the reduction and the  *)
(* theorems that follow from it. It stands on H10/hilbert_tenth_over_q.ml,   *)
(* which proves                                                              *)
(*                                                                           *)
(*   diophantine rational_field {a:1->real | integer(a one)}                 *)
(*                                                                           *)
(* in the sense of Elliptic/diophantine.ml (H10Q_INTEGERS_DIOPHANTINE), and  *)
(* which does not load this file: this is the top file of the link between   *)
(* that theorem and logic. It loads H10/hilbert_tenth_over_q.ml, and with it *)
(* the whole proof of the theorem, and then six files that                   *)
(* H10/hilbert_tenth_over_q.ml does not load, on first-order arithmetic,     *)
(* Sigma-1 definability and Hilbert's tenth problem over Z:                  *)
(* Elliptic/h10qundec.ml and, below it, Elliptic/h10zundec.ml,               *)
(* Elliptic/h10testpoly.ml, Elliptic/h10reduction.ml, Elliptic/arithlib.ml   *)
(* and Library/rstc.ml.                                                      *)
(*                                                                           *)
(* - A Diophantine subset of Q is the projection of the zero set of one      *)
(*   polynomial with integer coefficients, a zterm                           *)
(*   (DIOPHANTINE_RATIONAL_ZTERM of H10/zterm.ml, where the sums of squares  *)
(*   zand and zallr are defined).                                            *)
(* - The reduction. Let ph be a zterm such that a rational number b is an    *)
(*   integer iff ph has a rational zero x with x_0 = b. The variables of a   *)
(*   zterm f are smaller than its code c. The zterm h10q_red ph f joins, by  *)
(*   sums of squares, f and one copy of ph for each j < c, in which x_0 is   *)
(*   replaced by x_j and x_i, i > 0, by a variable of its own,               *)
(*   x_(c + NPAIR j i). It has a rational zero iff f has an integer zero     *)
(*   (H10Q_RED_CORRECT), and its code is a Sigma-1 function of the code of   *)
(*   f (H10Q_RED_SIGMA1).                                                    *)
(* - The theorems, from these with H10Q_INTEGERS_DIOPHANTINE and             *)
(*   H10Z_NONSOLVABLE_NOT_SIGMA1:                                            *)
(*   - there is a map G of zterms whose graph on codes is Sigma-1, such      *)
(*     that f has an integer zero iff G f has a rational zero                *)
(*     (H10Q_REDUCTION);                                                     *)
(*   - no Sigma-1 set contains exactly the codes of the zterms without a     *)
(*     rational zero (H10Q_NOT_SIGMA1);                                      *)
(*   - the set of the codes of the zterms with a rational zero is not        *)
(*     Delta-1: it and its complement are not both Sigma-1 definable in the  *)
(*     standard model of arithmetic (delta1 of Elliptic/h10zundec.ml;        *)
(*     H10Q_NOT_DELTA1). By the classical characterization of the            *)
(*     recursively enumerable sets, which is not formalized here, this says  *)
(*     that the set is undecidable.                                          *)
(* ========================================================================= *)

needs "H10/hilbert_tenth_over_q.ml";;
needs "H10/zterm.ml";;
needs "Elliptic/h10qundec.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Renaming of the variables of a zterm; the variables are smaller than the  *)
(* code.                                                                     *)
(* ------------------------------------------------------------------------- *)

let zren = define
 `(zren (r:num->num) (ZVar j) = ZVar(r j)) /\
  (zren r (ZConst c) = ZConst c) /\
  (zren r (ZAdd s t) = ZAdd (zren r s) (zren r t)) /\
  (zren r (ZMul s t) = ZMul (zren r s) (zren r t))`;;

let HQU_ZVAL_ZREN = prove
 (`!r t a. zval_real a (zren r t) = zval_real (\j. a(r j)) t`,
  GEN_TAC THEN MATCH_MP_TAC zterm_INDUCT THEN SIMP_TAC[zren; zval_real]);;

let HQU_ZVARS_LT_ZCODE = prove
 (`!f j. j IN zvars f ==> j < zcode f`,
  MATCH_MP_TAC zterm_INDUCT THEN
  REWRITE_TAC[zvars; zcode; IN_SING; IN_UNION; NOT_IN_EMPTY] THEN
  MESON_TAC[NPAIR_LT; LT_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of f to h10q_red ph f.                                      *)
(* ------------------------------------------------------------------------- *)

(* The names of the variables in the copy of ph for the variable j of a      *)
(* zterm with code c: the variable 0 becomes j and the variable i > 0        *)
(* becomes c + NPAIR j i. The copies run over all j < c, a range that        *)
(* contains the variables of f.                                              *)

let h10q_nm = new_definition
 `h10q_nm (c:num) (j:num) (i:num) = if i = 0 then j else c + NPAIR j i`;;

let h10q_red = new_definition
 `h10q_red (ph:zterm) (f:zterm) =
        zand f (zallr (\j. zren (h10q_nm (zcode f) j) ph) (zcode f))`;;

(* The pairing function NPAIR has projections.                               *)

let HQU_UNPAIR = prove
 (`?p q. !j i. p(NPAIR j i) = j /\ q(NPAIR j i) = i`,
  MP_TAC(ISPEC `\z:num#num. NPAIR (FST z) (SND z)` INJECTIVE_LEFT_INVERSE) THEN
  REWRITE_TAC[FORALL_PAIR_THM; NPAIR_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:num->num#num`) THEN
  EXISTS_TAC `\n. FST((g:num->num#num) n)` THEN
  EXISTS_TAC `\n. SND((g:num->num#num) n)` THEN ASM_REWRITE_TAC[]);;

(* If the integers are the projection to the variable 0 of the rational      *)
(* zeros of ph, then f has an integer zero iff h10q_red ph f has a rational  *)
(* zero. From an integer zero y of f and rational zeros X j of ph that have  *)
(* the value y j at the variable 0, a rational zero of h10q_red ph f is the  *)
(* assignment with the value y j at j < c and the value X j i at             *)
(* c + NPAIR j i. Conversely, the values x j, j < c, of a rational zero x    *)
(* are integers, and the value of f depends on these only.                   *)

let H10Q_RED_CORRECT = prove
 (`!ph. (!b. integer b <=>
             ?x. (!j. rational(x j)) /\ x 0 = b /\ zval_real x ph = &0)
        ==> !f. (?y. zval_int y f = &0) <=>
                (?x. (!j. rational(x j)) /\
                     zval_real x (h10q_red ph f) = &0)`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "ph") THEN X_GEN_TAC `f:zterm` THEN
  REWRITE_TAC[h10q_red; ZAND_ZERO; ZALLR_ZERO; HQU_ZVAL_ZREN] THEN
  MP_TAC(SPEC `f:zterm` HQU_ZVARS_LT_ZCODE) THEN
  ABBREV_TAC `c = zcode f` THEN DISCH_THEN(LABEL_TAC "vars") THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `y:num->int`) THEN
    SUBGOAL_THEN
     `?X:num->num->real.
          !j. (!i. rational(X j i)) /\ X j 0 = real_of_int(y j) /\
              zval_real (X j) ph = &0`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[INTEGER_REAL_OF_INT];
      ALL_TAC] THEN
    X_CHOOSE_THEN `p:num->num` (X_CHOOSE_THEN `q:num->num` ASSUME_TAC)
      HQU_UNPAIR THEN
    ABBREV_TAC
     `x = \k:num. if k < c then real_of_int(y k)
                  else (X:num->num->real) (p(k - c)) (q(k - c))` THEN
    EXISTS_TAC `x:num->real` THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "x" THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[ZVAL_AGREE; ZVAL_REAL_INT; int_of_num_th];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(\i. (x:num->real)(h10q_nm c j i)) = X j`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[h10q_nm]];
    DISCH_THEN(X_CHOOSE_THEN `x:num->real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!k. k < c ==> integer((x:num->real) k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[h10q_nm];
      ALL_TAC] THEN
    EXISTS_TAC `\j. int_of_real((x:num->real) j)` THEN
    ASM_SMT_TAC[ZVAL_REAL_INT; ZVAL_AGREE;
      REAL_OF_INT_OF_REAL]]);;

(* ------------------------------------------------------------------------- *)
(* The code of h10q_red ph f is a Sigma-1 function of the code of f.         *)
(* ------------------------------------------------------------------------- *)

(* The code of the copy of a fixed zterm ph is a Sigma-1 function of c and   *)
(* j, by induction on ph.                                                    *)

let HQU_ZREN_CODE = prove
 (`!ph. ?cf. (!c j. zcode(zren (h10q_nm c j) ph) = cf c j) /\
             sigma1v (\v. v 2 = cf (v 0) (v 1))`,
  MATCH_MP_TAC zterm_INDUCT THEN REWRITE_TAC[zren; zcode] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN
    EXISTS_TAC `\(c:num) (j:num). NPAIR 0 (h10q_nm c j i)` THEN
    REWRITE_TAC[h10q_nm] THEN ASM_CASES_TAC `i = 0` THEN
    ASM_REWRITE_TAC[] THEN SIGMA1V_TAC[];
    X_GEN_TAC `k:int` THEN
    EXISTS_TAC `\(c:num) (j:num). NPAIR 1 (zicode k)` THEN
    REWRITE_TAC[] THEN SIGMA1V_TAC[];
    ALL_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:zterm`; `t:zterm`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `cf1:num->num->num`
     (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) ASSUME_TAC))
   (X_CHOOSE_THEN `cf2:num->num->num`
     (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) ASSUME_TAC))) THENL
   [EXISTS_TAC
     `\(c:num) (j:num). NPAIR 2 (NPAIR (cf1 c j:num) (cf2 c j))`;
    EXISTS_TAC
     `\(c:num) (j:num). NPAIR 3 (NPAIR (cf1 c j:num) (cf2 c j))`] THEN
  REWRITE_TAC[] THEN SIGMA1V_TAC[]);;

(* The code of the sum of squares of the copies is a recursion over their    *)
(* number (SAE_ZALLR_SIGMA1); the code of the reduction is composed of it    *)
(* and of the code of zand.                                                  *)

let H10Q_RED_SIGMA1 = prove
 (`!ph. ?g. (!f. zcode(h10q_red ph f) = g(zcode f)) /\
            sigma1v (\v. v 1 = g (v 0))`,
  GEN_TAC THEN
  X_CHOOSE_THEN `zc:num->num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "zand") ASSUME_TAC) SAC_ZAND_CODE THEN
  X_CHOOSE_THEN `cf:num->num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "cf") ASSUME_TAC)
   (SPEC `ph:zterm` HQU_ZREN_CODE) THEN
  SUBGOAL_THEN
   `?hc. (!c n. zcode(zallr (\j. zren (h10q_nm c j) ph) n) = hc c n) /\
         sigma1v (\v. v 2 = hc (v 0) (v 1))`
  (X_CHOOSE_THEN `hc:num->num->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "hc") ASSUME_TAC))
  THENL
   [EXISTS_TAC `\c n. zcode(zallr (\j. zren (h10q_nm c j) ph) n)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`zc:num->num->num`;
                   `\(c:num) (j:num). zren (h10q_nm c j) ph`]
      SAE_ZALLR_SIGMA1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\n:num. (zc:num->num->num) n (hc n n)` THEN
  ASM_REWRITE_TAC[h10q_red] THEN SIGMA1V_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert's tenth problem over Q is undecidable.                            *)
(* ------------------------------------------------------------------------- *)

(* The reduction of Hilbert's tenth problem over Z to the problem over Q.    *)

let H10Q_REDUCTION = prove
 (`?(G:zterm->zterm) g.
      sigma1v (\v. v 1 = g (v 0)) /\
      (!f. zcode(G f) = g(zcode f)) /\
      (!f. (?y. zval_int y f = &0) <=>
           (?x. (!j. rational(x j)) /\ zval_real x (G f) = &0))`,
  MP_TAC(MATCH_MP DIOPHANTINE_RATIONAL_ZTERM H10Q_INTEGERS_DIOPHANTINE) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `ph:zterm`) THEN
  X_CHOOSE_THEN `g:num->num` STRIP_ASSUME_TAC
   (SPEC `ph:zterm` H10Q_RED_SIGMA1) THEN
  MAP_EVERY EXISTS_TAC [`h10q_red ph`; `g:num->num`] THEN
  ASM_SMT_TAC[H10Q_RED_CORRECT]);;

(* A Sigma-1 set d that contains exactly the codes of the zterms without a   *)
(* rational zero would have the Sigma-1 preimage {n | g n IN d}, which       *)
(* contains exactly the codes of the zterms without an integer zero.         *)

let H10Q_NOT_SIGMA1 = prove
 (`~(?d. definable_by (SIGMA 1) d /\
         !f. zcode f IN d <=>
             ~(?x. (!j. rational(x j)) /\ zval_real x f = &0))`,
  MP_TAC H10Q_REDUCTION THEN
  DISCH_THEN(X_CHOOSE_THEN `G:zterm->zterm` (X_CHOOSE_THEN `g:num->num`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "code") (LABEL_TAC "red"))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d"))) THEN
  MP_TAC H10Z_NONSOLVABLE_NOT_SIGMA1 THEN REWRITE_TAC[] THEN
  EXISTS_TAC `{n:num | (g:num->num) n IN d}` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `sigma1v (\v. v 2 = (g:num->num) (v 0))` ASSUME_TAC THENL
     [SIGMA1V_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\(n:num) (b:num) (k:num). k = (g:num->num) n`;
                   `d:num->bool`] SAG_SIGMA1_COMPOSE) THEN
    ASM_REWRITE_TAC[UNWIND_THM2];
    ASM_SMT_TAC[]]);;

(* Hence the set of the codes of the zterms with a rational zero is not      *)
(* Delta-1: its complement would be such a set d.                            *)

let H10Q_NOT_DELTA1 = prove
 (`~delta1 {zcode f | ?x. (!j. rational(x j)) /\ zval_real x f = &0}`,
  ASM_SMT_TAC[H10Q_NOT_SIGMA1; delta1; ZCODE_INJ]);;
