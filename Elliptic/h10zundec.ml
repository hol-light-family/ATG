(* ========================================================================= *)
(* Church's theorem and the undecidability of Hilbert's tenth problem        *)
(* over Z.                                                                   *)
(*                                                                           *)
(* Decidability is Delta-1 definability in first-order arithmetic: a set     *)
(* of natural numbers is decidable (delta1) if it and its complement are     *)
(* both defined by Sigma-1 formulas of HOL Light's Arithmetic library        *)
(* (arithlib.ml, taken from it with renamings). Integral polynomials (zterm, *)
(* h10nonstd.ml) are coded by numbers with the library's pairing (zcode).    *)
(*                                                                           *)
(* - Church's theorem: the theorems of Robinson arithmetic form a Sigma-1    *)
(*   set whose complement is not Sigma-1 (ROBINSON_THEOREMS_SIGMA1,          *)
(*   ROBINSON_NONTHEOREMS_NOT_SIGMA1), from the library's diagonal sentences *)
(*   and Sigma-1 completeness.                                               *)
(* - Sets defined by Sigma-1 formulas are diophantine                        *)
(*   (SIGMA1_NDIOPHANTINE), by induction on the classes sigmapi with         *)
(*   mrdp.ml's closure lemmas, bounded universal quantification among them   *)
(*   (NDIOPHANTINE_BOUNDED_FORALL).                                          *)
(* - With four squares, every Sigma-1 set is the set of n for which a        *)
(*   polynomial h n with integer coefficients has an integer zero, where     *)
(*   the code of h n is a term in n (SIGMA1_ZTERM_REDUCTION).                *)
(* - H10 over Z: no Sigma-1 set contains exactly the codes of the            *)
(*   polynomials without integer zero (H10Z_NONSOLVABLE_NOT_SIGMA1), so      *)
(*   the set of codes of polynomials with an integer zero is not decidable.  *)
(*                                                                           *)
(* arithlib.ml makes ar_V, ar_Z, Suc, Not, True and False constants, so it   *)
(* is loaded after all other project files: in a needs list it comes last.   *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 45 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mrdp.ml";;
needs "Elliptic/h10nonstd.ml";;
needs "Elliptic/arithlib.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_h10zundec_iface = !the_interface;;
let ellport_h10zundec_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Decidability, and codes of integers and integral polynomials.             *)
(* ------------------------------------------------------------------------- *)

(* A set of natural numbers is decidable if it and its complement are both *)
(* defined by Sigma-1 formulas of first-order arithmetic.                   *)

let delta1 = new_definition
 `delta1 (s:num->bool) <=>
        definable_by (SIGMA 1) s /\ definable_by (SIGMA 1) (UNIV DIFF s)`;;

(* The code of an integer c is 2 c if c >= 0 and 2 |c| - 1 otherwise.      *)

let zicode = new_definition
 `zicode (c:int) = if &0 <= c then 2 * num_of_int c
                   else 2 * num_of_int(--c) - 1`;;

(* Codes of integral polynomials, with the library's pairing              *)
(* NPAIR x y = (x + y)^2 + x + 1.                                           *)

let zcode = define
 `(zcode (ZVar j) = NPAIR 0 j) /\
  (zcode (ZConst c) = NPAIR 1 (zicode c)) /\
  (zcode (ZAdd s t) = NPAIR 2 (NPAIR (zcode s) (zcode t))) /\
  (zcode (ZMul s t) = NPAIR 3 (NPAIR (zcode s) (zcode t)))`;;

(* ------------------------------------------------------------------------- *)
(* Church's theorem for Robinson arithmetic; Sigma-1 preimages.              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Robinson's axioms are true in the standard model.                         *)
(* ------------------------------------------------------------------------- *)

let SCH_ROBINSON_TRUE = prove
 (`arithtrue robinson`,
  REWRITE_TAC[arithtrue; robinson; holds; termval; VALMOD; ARITH_EQ] THEN
  ASM_SMT_TAC[LE_EXISTS; num_CASES]);;

let SCH_ROBINSON_SOUND = prove
 (`!p. {robinson} |-- p ==> arithtrue p`,
  ASM_SMT_TAC[THEOREMS_TRUE; SCH_ROBINSON_TRUE]);;

(* ------------------------------------------------------------------------- *)
(* The theorems of Robinson arithmetic are Sigma-1.                          *)
(* ------------------------------------------------------------------------- *)

let ROBINSON_THEOREMS_SIGMA1 = prove
 (`definable_by (SIGMA 1) {gform p | {robinson} |-- p}`,
  MP_TAC(ISPECL [`IMAGE gform {robinson}`;
                 `\t. t === numeral(gform robinson)`] ARITH_PROV) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[holds; TERMVAL_NUMERAL; IMAGE; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[];
    REWRITE_TAC[PROV_THM_STRONG] THEN DISCH_TAC] THEN
  MP_TAC(INST [`\t. t === numeral(gform robinson)`,`A:term->form`]
              SIGMAPI_PROV) THEN
  REWRITE_TAC[SIGMAPI_CLAUSES] THEN DISCH_TAC THEN
  REWRITE_TAC[definable_by; SIGMA] THEN
  EXISTS_TAC `arith_prov (\t. t === numeral(gform robinson)) (ar_V 0)` THEN
  EXISTS_TAC `0` THEN ASM_REWRITE_TAC[termval; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The non-theorems are not Sigma-1: the fixed point of a Sigma-1 definition *)
(* of them says "I am not provable", and Sigma-1 completeness and soundness *)
(* of Robinson arithmetic make it neither true nor false.                   *)
(* ------------------------------------------------------------------------- *)

let ROBINSON_NONTHEOREMS_NOT_SIGMA1 = prove
 (`~definable_by (SIGMA 1) (UNIV DIFF {gform p | {robinson} |-- p})`,
  REWRITE_TAC[DEFINABLE_BY_ONEVAR; NOT_EXISTS_THM; SIGMA] THEN
  MAP_EVERY X_GEN_TAC [`fm:form`; `x:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. holds v (fixpoint x fm) <=> ~({robinson} |-- fixpoint x fm)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HOLDS_FIXPOINT; VALMOD_BASIC; IN_DIFF; IN_UNIV;
                    IN_ELIM_THM; GFORM_INJ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SIGMAPI_FIXPOINT; sentence; FV_FIXPOINT; SCH_ROBINSON_SOUND;
    SIGMAPI1_COMPLETE; arithtrue]);;

(* ------------------------------------------------------------------------- *)
(* Preimages of Sigma-1 sets under functions given by terms.                 *)
(* ------------------------------------------------------------------------- *)

let SIGMA1_PREIMAGE = prove
 (`!s t x g. definable_by (SIGMA 1) s /\ FVT t SUBSET {x} /\
            (!v. termval v t = g(v x))
            ==> definable_by (SIGMA 1) {n | g n IN s}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[definable_by; SIGMA] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:form` (X_CHOOSE_THEN `y:num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `formsubst ((y |-> t) ar_V) fm` THEN EXISTS_TAC `x:num` THEN
  ASM_SIMP_TAC[SIGMAPI_FORMSUBST; HOLDS_FORMSUBST; o_THM; VALMOD_BASIC;
    IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Sets defined by Sigma-1 formulas are diophantine.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Library terms as nterms.                                                  *)
(* ------------------------------------------------------------------------- *)

let sbr_nterm = new_recursive_definition term_RECURSION
 `(sbr_nterm ar_Z = Nconst 0) /\
  (sbr_nterm (ar_V n) = Nvar n) /\
  (sbr_nterm (Suc t) = Nadd (sbr_nterm t) (Nconst 1)) /\
  (sbr_nterm (s ++++ t) = Nadd (sbr_nterm s) (sbr_nterm t)) /\
  (sbr_nterm (s *** t) = Nmul (sbr_nterm s) (sbr_nterm t))`;;

let SBR_NVAL_NTERM = prove
 (`!v t. nval v (sbr_nterm t) = termval v t`,
  GEN_TAC THEN MATCH_MP_TAC term_INDUCT THEN
  SIMP_TAC[sbr_nterm; nval; termval; ADD1]);;

(* ------------------------------------------------------------------------- *)
(* Closure of ndiophantine sets under disjunction, constants, unbounded      *)
(* existential quantification and bounded quantification with a term bound. *)
(* ------------------------------------------------------------------------- *)

let SBR_NDIOPH_OR = prove
 (`!P Q. ndiophantine {v:num->num | P v} /\ ndiophantine {v | Q v}
         ==> ndiophantine {v | P v \/ Q v}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{v:num->num | P v \/ Q v} = {v | P v} UNION {v | Q v}`
  SUBST1_TAC THENL
   [SET_TAC[]; MATCH_MP_TAC NDIOPHANTINE_UNION THEN ASM_REWRITE_TAC[]]);;

let SBR_NDIOPH_CONST = prove
 (`!c. ndiophantine {v:num->num | c}`,
  REWRITE_TAC[FORALL_BOOL_THM; SBU_NDIOPH_TRUE] THEN
  MP_TAC(SPECL [`Nconst 0`; `Nconst 1`] NDIOPHANTINE_NTERM_EQ) THEN
  REWRITE_TAC[nval; ARITH_EQ]);;

let SBR_NDIOPH_EXISTS = prove
 (`!s x. ndiophantine s ==> ndiophantine {v | ?a. (x |-> a) v IN s}`,
  ASM_SIMP_TAC[NDIOPHANTINE_EXISTS_VAR; valmod]);;

(* A variable that an ndiophantine set does not depend on.                   *)

let SBR_NDIOPH_FRESH = prove
 (`!s x. ndiophantine s ==> ?y. ~(y = x) /\ !v a. (y |-> a) v IN s <=> v IN s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `N:num` o MATCH_MP SNA_NDIOPHANTINE_FINITE) THEN
  EXISTS_TAC `(N:num) + x + 1` THEN ASM_SMT_TAC[valmod]);;

let SBR_NDIOPH_SUBST_VAR = prove
 (`!s y t. ndiophantine s ==> ndiophantine {v | (y |-> termval v t) v IN s}`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. if i = y then sbr_nterm t else Nvar i` o
    MATCH_MP NDIOPHANTINE_SUBST) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `v:num->num` THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; valmod] THEN
  ASM_SMT_TAC[nval; SBR_NVAL_NTERM]);;

(* Bounded universal quantification: bound by a fresh variable y           *)
(* (NDIOPHANTINE_BOUNDED_FORALL), then substitute the term for y.            *)

let SBR_NDIOPH_BALL = prove
 (`!s x t. ndiophantine s
           ==> ndiophantine {v | !a. a < termval v t ==> (x |-> a) v IN s}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `y:num` STRIP_ASSUME_TAC o SPEC `x:num` o
    MATCH_MP SBR_NDIOPH_FRESH) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:num`; `t:term`] o
    MATCH_MP SBR_NDIOPH_SUBST_VAR o SPECL [`x:num`; `y:num`] o
    MATCH_MP NDIOPHANTINE_BOUNDED_FORALL) THEN
  SUBGOAL_THEN
   `!v:num->num n m. (\i. if i = x then n else (y |-> m) v i) =
                     (y |-> m) ((x |-> n) v)`
   (fun th -> ASM_REWRITE_TAC[th; IN_ELIM_THM; VALMOD_BASIC]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; valmod] THEN
  ASM_SMT_TAC[]);;

let SBR_NDIOPH_BEX = prove
 (`!s x t. ndiophantine s /\ ~(x IN FVT t)
           ==> ndiophantine {v | ?a. a < termval v t /\ (x |-> a) v IN s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{u | nval u (Nvar x) < nval u (sbr_nterm t)} INTER s`; `x:num`]
   SBR_NDIOPH_EXISTS) THEN
  ASM_SIMP_TAC[NDIOPHANTINE_INTER; NDIOPHANTINE_NTERM_LT; IN_INTER; IN_ELIM_THM;
    nval; SBR_NVAL_NTERM; VALMOD_BASIC; TERMVAL_VALMOD_OTHER]);;

(* ------------------------------------------------------------------------- *)
(* The polarity sets {v | holds v p <=> c} of the formula constructors.      *)
(* ------------------------------------------------------------------------- *)

let SBR_POL_FALSE = prove
 (`!c. ndiophantine {v | holds v False <=> c}`,
  REWRITE_TAC[holds; SBR_NDIOPH_CONST]);;

let SBR_POL_TRUE = prove
 (`!c. ndiophantine {v | holds v True <=> c}`,
  REWRITE_TAC[holds; SBR_NDIOPH_CONST]);;

let SBR_POL_EQ = prove
 (`!s t c. ndiophantine {v | holds v (s === t) <=> c}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[holds; GSYM SBR_NVAL_NTERM] THEN
  BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[NDIOPHANTINE_NTERM_EQ;
    ARITH_RULE `~((a:num) = b) <=> a < b \/ b < a`] THEN
  MATCH_MP_TAC SBR_NDIOPH_OR THEN REWRITE_TAC[NDIOPHANTINE_NTERM_LT]);;

let SBR_POL_LT = prove
 (`!s t c. ndiophantine {v | holds v (s << t) <=> c}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[holds; GSYM SBR_NVAL_NTERM] THEN
  BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[NOT_LT; NDIOPHANTINE_NTERM_LT; SBU_NDIOPH_LE]);;

let SBR_POL_LE = prove
 (`!s t c. ndiophantine {v | holds v (s <<= t) <=> c}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[holds; GSYM SBR_NVAL_NTERM] THEN
  BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[NOT_LE; NDIOPHANTINE_NTERM_LT; SBU_NDIOPH_LE]);;

let SBR_POL_NOT = prove
 (`!p c. ndiophantine {v | holds v p <=> ~c}
         ==> ndiophantine {v | holds v (Not p) <=> c}`,
  REWRITE_TAC[holds; TAUT `(~a <=> b) <=> (a <=> ~b)`]);;

let SBR_POL_AND = prove
 (`!p q c. ndiophantine {v | holds v p <=> c} /\
           ndiophantine {v | holds v q <=> c}
           ==> ndiophantine {v | holds v (p && q) <=> c}`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN
  ASM_SIMP_TAC[holds; DE_MORGAN_THM; SBU_NDIOPH_AND; SBR_NDIOPH_OR]);;

let SBR_POL_OR = prove
 (`!p q c. ndiophantine {v | holds v p <=> c} /\
           ndiophantine {v | holds v q <=> c}
           ==> ndiophantine {v | holds v (p || q) <=> c}`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN
  ASM_SIMP_TAC[holds; DE_MORGAN_THM; SBR_NDIOPH_OR; SBU_NDIOPH_AND]);;

let SBR_POL_IMP = prove
 (`!p q c. ndiophantine {v | holds v p <=> ~c} /\
           ndiophantine {v | holds v q <=> c}
           ==> ndiophantine {v | holds v (p ->> q) <=> c}`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[holds] THEN
  STRIP_TAC THEN REWRITE_TAC[NOT_IMP; TAUT `(a ==> b) <=> ~a \/ b`] THENL
   [MATCH_MP_TAC SBR_NDIOPH_OR; MATCH_MP_TAC SBU_NDIOPH_AND] THEN
  ASM_REWRITE_TAC[]);;

let SBR_POL_IFF = prove
 (`!p q c. (!d. ndiophantine {v | holds v p <=> d}) /\
           (!d. ndiophantine {v | holds v q <=> d})
           ==> ndiophantine {v | holds v (p <-> q) <=> c}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_BOOL_THM] THEN
  BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[holds] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TAUT `(a <=> b) <=> a /\ b \/ ~a /\ ~b`;
    TAUT `~(a <=> b) <=> a /\ ~b \/ ~a /\ b`; SBR_NDIOPH_OR; SBU_NDIOPH_AND]);;

let SBR_POL_EXISTS = prove
 (`!x p. ndiophantine {v | holds v p}
         ==> ndiophantine {v | holds v (??x p)}`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num` o MATCH_MP SBR_NDIOPH_EXISTS) THEN
  REWRITE_TAC[holds; IN_ELIM_THM]);;

let SBR_POL_FORALL = prove
 (`!x p. ndiophantine {v | ~holds v p}
         ==> ndiophantine {v | ~holds v (!!x p)}`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num` o MATCH_MP SBR_NDIOPH_EXISTS) THEN
  REWRITE_TAC[holds; IN_ELIM_THM; NOT_FORALL_THM]);;

let SBR_POL_BEX_LT = prove
 (`!x t p c. ~(x IN FVT t) /\ ndiophantine {v | holds v p <=> c}
             ==> ndiophantine {v | holds v (??x (ar_V x << t && p)) <=> c}`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[holds; termval; VALMOD_BASIC] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TERMVAL_VALMOD_OTHER] THENL
   [MP_TAC(ISPECL [`{v | holds v p}`; `x:num`; `t:term`] SBR_NDIOPH_BEX);
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
    MP_TAC(ISPECL [`{v | ~holds v p}`; `x:num`; `t:term`]
      SBR_NDIOPH_BALL)] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let SBR_POL_BALL_LT = prove
 (`!x t p c. ~(x IN FVT t) /\ ndiophantine {v | holds v p <=> c}
             ==> ndiophantine {v | holds v (!!x (ar_V x << t ->> p)) <=> c}`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `c:bool` THEN
  REWRITE_TAC[holds; termval; VALMOD_BASIC] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TERMVAL_VALMOD_OTHER] THENL
   [MP_TAC(ISPECL [`{v | holds v p}`; `x:num`; `t:term`] SBR_NDIOPH_BALL);
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MP_TAC(ISPECL [`{v | ~holds v p}`; `x:num`; `t:term`]
      SBR_NDIOPH_BEX)] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let SBR_POL_BEX_LE = prove
 (`!x t p c. ~(x IN FVT t) /\ ndiophantine {v | holds v p <=> c}
             ==> ndiophantine {v | holds v (??x (ar_V x <<= t && p)) <=> c}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `Suc t`; `p:form`; `c:bool`] SBR_POL_BEX_LT) THEN
  ASM_REWRITE_TAC[FVT; holds; termval; LT_SUC_LE]);;

let SBR_POL_BALL_LE = prove
 (`!x t p c. ~(x IN FVT t) /\ ndiophantine {v | holds v p <=> c}
             ==> ndiophantine {v | holds v (!!x (ar_V x <<= t ->> p)) <=> c}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `Suc t`; `p:form`; `c:bool`] SBR_POL_BALL_LT) THEN
  ASM_REWRITE_TAC[FVT; holds; termval; LT_SUC_LE]);;

(* ------------------------------------------------------------------------- *)
(* The invariant, by induction over sigmapi: at level 0 both polarities, at  *)
(* level 1 the polarity b (the cumulative rule uses both at level 0).        *)
(* ------------------------------------------------------------------------- *)

let SBR_SIGMAPI_NDIOPHANTINE = prove
 (`!b n p. sigmapi b n p
           ==> (n = 0 ==> !c. ndiophantine {v | holds v p <=> c}) /\
               (n = 1 ==> ndiophantine {v | holds v p <=> b})`,
  let tac th =
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC th THEN ASM_SIMP_TAC[]
  and qtac th =
    REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC th THEN
    ASM_SIMP_TAC[] in
  MATCH_MP_TAC sigmapi_INDUCT THEN
  REWRITE_TAC[SBR_POL_FALSE; SBR_POL_TRUE; SBR_POL_EQ; SBR_POL_LT;
              SBR_POL_LE] THEN
  REPEAT CONJ_TAC THENL
   [tac SBR_POL_NOT; tac SBR_POL_AND; tac SBR_POL_OR; tac SBR_POL_IMP;
    tac SBR_POL_IFF; qtac SBR_POL_EXISTS; qtac SBR_POL_FORALL;
    tac SBR_POL_BEX_LT; tac SBR_POL_BEX_LE; tac SBR_POL_BALL_LT;
    tac SBR_POL_BALL_LE;
    REPEAT GEN_TAC THEN
    REWRITE_TAC[ARITH_RULE `~((n:num) + 1 = 0) /\ (n + 1 = 1 <=> n = 0)`] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let SIGMA1_NDIOPHANTINE = prove
 (`!p. SIGMA 1 p ==> ndiophantine {v | holds v p}`,
  ASM_SMT_TAC[SIGMA; SBR_SIGMAPI_NDIOPHANTINE]);;

(* ------------------------------------------------------------------------- *)
(* Codes of polynomials, and H10 over Z.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The codes of integers and of zterms are injective.                        *)
(* ------------------------------------------------------------------------- *)

let SZR_ZICODE_NUM = prove
 (`!m. zicode(&m) = 2 * m`,
  REWRITE_TAC[zicode; INT_POS; NUM_OF_INT_OF_NUM]);;

let SZR_ZICODE_INT = prove
 (`!c. &(zicode c):int = if &0 <= c then &2 * c else --(&2 * c) - &1`,
  ASM_SMT_TAC[zicode]);;

let SZR_ZICODE_INJ = prove
 (`!c d. zicode c = zicode d <=> c = d`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN REWRITE_TAC[SZR_ZICODE_INT] THEN
  DISJ_CASES_TAC(INT_ARITH `c + d:int <= -- &1 \/ &0 <= c + d`) THEN
  ASM_SMT_TAC[]);;

let ZCODE_INJ = prove
 (`!f g. zcode f = zcode g <=> f = g`,
  MATCH_MP_TAC zterm_INDUCT THEN REPEAT CONJ_TAC THENL
   [GEN_TAC; GEN_TAC; REPEAT GEN_TAC THEN DISCH_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC] THEN
  MATCH_MP_TAC zterm_INDUCT THEN
  ASM_REWRITE_TAC[zcode; NPAIR_INJ; ARITH_EQ; injectivity "zterm";
                  distinctness "zterm"; SZR_ZICODE_INJ]);;

(* ------------------------------------------------------------------------- *)
(* An nterm with parameter n in the even variables becomes a zterm: n is a  *)
(* constant, and the odd variable 2 j + 1 is the sum of the squares of      *)
(* ZVar(4 j), ..., ZVar(4 j + 3). The code of the zterm is a term in n.     *)
(* ------------------------------------------------------------------------- *)

let SZR_NTERM_ZTERM = prove
 (`!x p. ?(f:num->zterm) (t:term).
        FVT t SUBSET {x} /\
        (!v. termval v t = zcode(f(v x))) /\
        (!n y w. (!j. &(w j) = y(4 * j) pow 2 + y(4 * j + 1) pow 2 +
                               y(4 * j + 2) pow 2 + y(4 * j + 3) pow 2)
                 ==> zval_int y (f n) =
                     &(nval (\i. if EVEN i then n else w(i DIV 2)) p))`,
  GEN_TAC THEN MATCH_MP_TAC nterm_INDUCT THEN REWRITE_TAC[nval] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `EVEN i` THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `\n:num. ZConst(&n)` THEN
      EXISTS_TAC `arith_pair (numeral 1) (numeral 2 *** ar_V x)` THEN
      REWRITE_TAC[FVT_PAIR; FVT_NUMERAL; FVT; ARITH_PAIR; TERMVAL_NUMERAL;
                  termval; zcode; SZR_ZICODE_NUM; zval_int] THEN
      SET_TAC[];
      ABBREV_TAC `j = i DIV 2` THEN
      EXISTS_TAC
       `\n:num. ZAdd (ZMul (ZVar(4 * j)) (ZVar(4 * j)))
                 (ZAdd (ZMul (ZVar(4 * j + 1)) (ZVar(4 * j + 1)))
                  (ZAdd (ZMul (ZVar(4 * j + 2)) (ZVar(4 * j + 2)))
                        (ZMul (ZVar(4 * j + 3)) (ZVar(4 * j + 3)))))` THEN
      EXISTS_TAC
       `numeral(zcode(ZAdd (ZMul (ZVar(4 * j)) (ZVar(4 * j)))
                 (ZAdd (ZMul (ZVar(4 * j + 1)) (ZVar(4 * j + 1)))
                  (ZAdd (ZMul (ZVar(4 * j + 2)) (ZVar(4 * j + 2)))
                        (ZMul (ZVar(4 * j + 3)) (ZVar(4 * j + 3)))))))` THEN
      ASM_SIMP_TAC[FVT_NUMERAL; TERMVAL_NUMERAL; EMPTY_SUBSET; zval_int; INT_POW_2]];
    X_GEN_TAC `c:num` THEN EXISTS_TAC `\n:num. ZConst(&c)` THEN
    EXISTS_TAC `numeral(zcode(ZConst(&c)))` THEN
    REWRITE_TAC[FVT_NUMERAL; TERMVAL_NUMERAL; EMPTY_SUBSET; zval_int];
    ALL_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:nterm`; `u:nterm`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f1:num->zterm` (X_CHOOSE_THEN `t1:term`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1")))))
   (X_CHOOSE_THEN `f2:num->zterm` (X_CHOOSE_THEN `t2:term`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2")))))) THENL
   [EXISTS_TAC `\n:num. ZAdd ((f1:num->zterm) n) (f2 n)` THEN
    EXISTS_TAC `arith_pair (numeral 2) (arith_pair t1 t2)`;
    EXISTS_TAC `\n:num. ZMul ((f1:num->zterm) n) (f2 n)` THEN
    EXISTS_TAC `arith_pair (numeral 3) (arith_pair t1 t2)`] THEN
  ASM_REWRITE_TAC[FVT_PAIR; FVT_NUMERAL; ARITH_PAIR; TERMVAL_NUMERAL; zcode;
                  zval_int; UNION_SUBSET; EMPTY_SUBSET] THEN
  ASM_SMT_TAC[INT_OF_NUM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Every Sigma-1 set is the set of n for which a zterm h n has an integer   *)
(* zero, where the code of h n is given by a term in n.                      *)
(* ------------------------------------------------------------------------- *)

let SZR_MOD4 = prove
 (`!j. (4 * j) MOD 4 = 0 /\ (4 * j) DIV 4 = j /\
       (4 * j + 1) MOD 4 = 1 /\ (4 * j + 1) DIV 4 = j /\
       (4 * j + 2) MOD 4 = 2 /\ (4 * j + 2) DIV 4 = j /\
       (4 * j + 3) MOD 4 = 3 /\ (4 * j + 3) DIV 4 = j`,
  ASM_SMT_TAC[DIV_UNIQ]);;

let SIGMA1_ZTERM_REDUCTION = prove
 (`!s. definable_by (SIGMA 1) s
      ==> ?h t x. FVT t SUBSET {x} /\
                  (!v. termval v t = zcode(h(v x))) /\
                  (!n. n IN s <=> ?y. zval_int y (h n) = &0)`,
  GEN_TAC THEN REWRITE_TAC[DEFINABLE_BY_ONEVAR] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:form` (X_CHOOSE_THEN `x:num`
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "def")))))
  THEN DISCH_THEN(MP_TAC o MATCH_MP SIGMA1_NDIOPHANTINE) THEN
  REWRITE_TAC[ndiophantine; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `pn:nterm` (X_CHOOSE_THEN `qn:nterm`
    (LABEL_TAC "dio"))) THEN
  X_CHOOSE_THEN `f:num->zterm` (X_CHOOSE_THEN `tf:term`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ef"))))
   (SPECL [`x:num`; `pn:nterm`] SZR_NTERM_ZTERM) THEN
  X_CHOOSE_THEN `g:num->zterm` (X_CHOOSE_THEN `tg:term`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eg"))))
   (SPECL [`x:num`; `qn:nterm`] SZR_NTERM_ZTERM) THEN
  EXISTS_TAC
   `\n:num. ZAdd ((f:num->zterm) n) (ZMul (ZConst(--(&1))) (g n))` THEN
  EXISTS_TAC
   `arith_pair (numeral 2)
     (arith_pair tf (arith_pair (numeral 3)
       (arith_pair (numeral(zcode(ZConst(--(&1))))) tg)))` THEN
  EXISTS_TAC `x:num` THEN
  ASM_REWRITE_TAC[FVT_PAIR; FVT_NUMERAL; ARITH_PAIR; TERMVAL_NUMERAL; zcode;
                  UNION_SUBSET; EMPTY_SUBSET] THEN
  X_GEN_TAC `n:num` THEN
  REMOVE_THEN "def" (MP_TAC o SPEC `\i:num. (n:num)`) THEN
  REMOVE_THEN "dio" (MP_TAC o SPEC `\i:num. (n:num)`) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[zval_int; INT_ARITH `!a b:int. a + --(&1) * b = &0 <=> a = b`]
  THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `w:num->num`) THEN
    MP_TAC(GEN `j:num` (SPEC `&((w:num->num) j):int` INT_FOUR_SQUARES)) THEN
    REWRITE_TAC[INT_POS; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->int` (X_CHOOSE_THEN `b:num->int`
     (X_CHOOSE_THEN `c:num->int` (X_CHOOSE_THEN `d:num->int`
       (LABEL_TAC "sq"))))) THEN
    ABBREV_TAC
     `y = \k. if k MOD 4 = 0 then (a:num->int)(k DIV 4)
              else if k MOD 4 = 1 then (b:num->int)(k DIV 4)
              else if k MOD 4 = 2 then (c:num->int)(k DIV 4)
              else (d:num->int)(k DIV 4)` THEN
    SUBGOAL_THEN
     `!j. &((w:num->num) j) =
          (y:num->int)(4 * j) pow 2 + y(4 * j + 1) pow 2 +
          y(4 * j + 2) pow 2 + y(4 * j + 3) pow 2`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "y" THEN ASM_SIMP_TAC[SZR_MOD4; ARITH_EQ];
      REMOVE_THEN "sq" (K ALL_TAC)] THEN
    EXISTS_TAC `y:num->int` THEN
    ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `y:num->int`) THEN
    ABBREV_TAC
     `w = \j. num_of_int((y:num->int)(4 * j) pow 2 + y(4 * j + 1) pow 2 +
                         y(4 * j + 2) pow 2 + y(4 * j + 3) pow 2)` THEN
    ASM_SMT_TAC[INT_FOUR_SQUARES]]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert's tenth problem over Z: no Sigma-1 set contains exactly the codes *)
(* of the zterms without an integer zero.                                    *)
(* ------------------------------------------------------------------------- *)

let H10Z_NONSOLVABLE_NOT_SIGMA1 = prove
 (`~(?d. definable_by (SIGMA 1) d /\
        !f. zcode f IN d <=> ~(?y. zval_int y f = &0))`,
  DISCH_THEN(X_CHOOSE_THEN `d:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d"))) THEN
  X_CHOOSE_THEN `h:num->zterm` (X_CHOOSE_THEN `t:term` (X_CHOOSE_THEN `x:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")))))
   (MATCH_MP SIGMA1_ZTERM_REDUCTION ROBINSON_THEOREMS_SIGMA1) THEN
  MP_TAC(ISPECL [`d:num->bool`; `t:term`; `x:num`;
                 `\n:num. zcode((h:num->zterm) n)`] SIGMA1_PREIMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `{n | zcode((h:num->zterm) n) IN d} =
    UNIV DIFF {gform p | {robinson} |-- p}`
   (fun th -> REWRITE_TAC[th; ROBINSON_NONTHEOREMS_NOT_SIGMA1]) THEN
  ASM_SMT_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_h10zundec_iface;;
type_invention_error := ellport_h10zundec_tie;;
