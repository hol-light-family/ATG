(* ========================================================================= *)
(* Descent by 2-isogeny on the curves y^2 = x^3 + a x^2 + b x over Q, with   *)
(* obstructions at 2; the curves                                             *)
(*   W10: y^2 = x^3 + 4x^2 - 16x,   W12: y^2 = x^3 - 4x^2 + 16x.             *)
(*                                                                           *)
(* A rational point (x,y) with x <> 0 has x = d m^2 / e^2 with d | b and m,  *)
(* e coprime, and then d m^4 + a m^2 e^2 + (b / d) e^4 is a square           *)
(* (EC_ISOG2_QUARTIC). The equation N^2 = A M^4 + B M^2 e^2 + C e^4 has no   *)
(* solution with M, e coprime when 4 divides B and none of A, C and          *)
(* A + B + C is a square modulo 16 (SRA_QUARTIC_2ADIC). E(Q) is finite once  *)
(* the classes d of its points are those of finitely many points of order    *)
(* at most 2, and the classes on the isogenous curve those of finitely many  *)
(* points of finite order (SRA_EC_ISOG2_FINITE).                             *)
(*                                                                           *)
(* The torsion of W10 has 6 points (SRA_W10_TORSION). W12(Q) is finite       *)
(* (SRA_W12_FINITE), and every point of it is killed by 8                    *)
(* (SRA_W12_EXPONENT).                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 72 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mazur.ml";;
needs "Elliptic/ectors.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mazur2_iface = !the_interface;;
let ellport_mazur2_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The descent quartic of a point on y^2 = x^3 + a x^2 + b x.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A rational point (x,y) with x <> 0 has x = d m^2 / e^2 with d | b and m,  *)
(* e coprime, and then d m^4 + a m^2 e^2 + (b / d) e^4 is a square.          *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_QUARTIC = prove
 (`!a b:int x y.
        ~(b = &0) /\ rational x /\ rational y /\ ~(x = &0) /\
        y pow 2 = x pow 3 + real_of_int a * x pow 2 + real_of_int b * x
        ==> ?d m e n:int.
              d divides b /\ ~(e = &0) /\ coprime(m,e) /\
              x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2 /\
              n pow 2 = d * m pow 4 + a * m pow 2 * e pow 2 +
                        (b div d) * e pow 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `x:real`; `y:real`]
    RATIONAL_ISOG2_ALPHA_LEMMA) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `w:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int d = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  MP_TAC(SPEC `w / real_of_int d` RATIONAL_COPRIME_FRAC) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RATIONAL_DIV THEN ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `e:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`x * real_of_int d = w pow 2`;
      `w / real_of_int d = real_of_int m / real_of_int e`;
      `~(real_of_int d = &0)`; `~(real_of_int e = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int m = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2` THEN
    ASM_REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_MUL_RZERO; REAL_ENTIRE;
                    REAL_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int b = real_of_int d * real_of_int(b div d)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_mul_th; GSYM int_eq] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[INT_MUL_DIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = y * real_of_int e pow 3 / (real_of_int d * real_of_int m)` THEN
  SUBGOAL_THEN
   `k pow 2 = real_of_int d * real_of_int m pow 4 +
              real_of_int a * real_of_int m pow 2 * real_of_int e pow 2 +
              real_of_int(b div d) * real_of_int e pow 4`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    MAP_EVERY UNDISCH_TAC
     [`y pow 2 = x pow 3 + real_of_int a * x pow 2 + real_of_int b * x`;
      `x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2`;
      `real_of_int b = real_of_int d * real_of_int(b div d)`;
      `~(real_of_int d = &0)`; `~(real_of_int e = &0)`;
      `~(real_of_int m = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `integer k` MP_TAC THENL
   [MATCH_MP_TAC RATIONAL_SQUARE_INTEGER THEN CONJ_TAC THENL
     [EXPAND_TAC "k" THEN
      REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RATIONAL_MUL ORELSE
             MATCH_MP_TAC RATIONAL_DIV ORELSE MATCH_MP_TAC RATIONAL_POW) THEN
      ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT];
      ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC INTEGER_ADD ORELSE MATCH_MP_TAC INTEGER_MUL ORELSE
             MATCH_MP_TAC INTEGER_POW ORELSE CONJ_TAC) THEN
      REWRITE_TAC[INTEGER_REAL_OF_INT]];
    DISCH_THEN(ASSUME_TAC o MATCH_MP REAL_OF_INT_OF_REAL)] THEN
  MAP_EVERY EXISTS_TAC [`d:int`; `m:int`; `e:int`; `int_of_real k`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th]);;

(* ------------------------------------------------------------------------- *)
(* Descent with obstructions at 2, and the curves W10 and W12.               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Finiteness of E(Q) from a 2-isogeny descent whose second set of           *)
(* representatives consists of points of finite order on the isogenous       *)
(* curve (EC_ISOG2_FINITE_POINTS asks that their duals have order 2).        *)
(* ------------------------------------------------------------------------- *)

let SRA_GROUP_TORSION_LEMMA = prove
 (`!G H (f:A->B) t s k.
        abelian_group H /\ group_homomorphism(G,H) f /\
        t IN group_carrier H /\ group_mul H t t = group_id H /\
        s IN group_carrier G /\ group_pow G s k = group_id G
        ==> group_pow H (group_mul H t (f(group_inv G s))) (2 * k) =
            group_id H`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`s:A`; `k:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `(f:A->B) s IN group_carrier H` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GROUP_POW_MUL;
               GROUP_POW_2; GROUP_POW_ID] THEN
  ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_MUL_LID; GROUP_POW; GROUP_INV] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID; GROUP_INV_ID; GROUP_MUL_LID;
               GROUP_ID]);;

let SRA_EC_ISOG2_FINITE = prove
 (`!a b:int t0 s0.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\ FINITE t0 /\ FINITE s0 /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        (!p. ec_curve(rational_field,&0,real_of_int a,&0,
                      real_of_int b,&0) p
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) p *
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t =
                       w pow 2) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s /\
                 ?n. ~(n = 0) /\
                     group_pow (ec_group(rational_field,&0,
                                         --(&2 * real_of_int a),&0,
                                         real_of_int a pow 2 -
                                         &4 * real_of_int b,&0)) s n =
                     NONE) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2)
        ==> FINITE(group_carrier(ec_group(rational_field,&0,real_of_int a,&0,
                                          real_of_int b,&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] ISOG2_INT_HYPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] MORDELL_WEIL_ISOG2) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_FACTS) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,real_of_int a,&0,
                           real_of_int b,&0)` THEN
  ABBREV_TAC `H = ec_group(rational_field,&0,--(&2 * real_of_int a),&0,
                           real_of_int a pow 2 - &4 * real_of_int b,&0)` THEN
  ABBREV_TAC `fi = ec_isog2 rational_field (real_of_int a,real_of_int b)` THEN
  ABBREV_TAC
   `fd = ec_isog2_dual rational_field (real_of_int a,real_of_int b)` THEN
  DISCH_THEN(fun gth ->
    let ths = CONJUNCTS gth in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 5 ths; el 10 ths; el 11 ths] THEN
    let gr = REWRITE_RULE[IN] (end_itlist CONJ
              [el 1 ths; el 2 ths; el 3 ths; el 4 ths;
               el 6 ths; el 7 ths; el 8 ths; el 9 ths]) in
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(t0:(real#real)option->bool) SUBSET group_carrier G /\
      (s0:(real#real)option->bool) SUBSET group_carrier H /\
      (!t. t IN t0 ==> group_mul G t t = group_id G) /\
      (!s. s IN s0 ==> ?n. ~(n = 0) /\ group_pow H s n = group_id H) /\
      (!y. y IN group_carrier G ==> fd(fi y) = group_mul G y y) /\
      (!y. y IN group_carrier G
           ==> ?t q. t IN t0 /\ q IN group_carrier H /\
                     y = group_mul G t (fd q)) /\
      (!q. q IN group_carrier H
           ==> ?s r. s IN IMAGE (group_inv H) s0 /\ r IN group_carrier G /\
                     q = group_mul H s (fi r))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[gr; SUBSET; IN_IMAGE] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `t:(real#real)option` THEN DISCH_TAC THEN
        REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
        X_GEN_TAC `s:(real#real)option` THEN DISCH_TAC THEN
        REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        X_GEN_TAC `y:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fi" THEN EXPAND_TAC "fd" THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `y:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fd" THEN
        MP_TAC(ISPECL [`a:int`; `b:int`; `t0:(real#real)option->bool`;
                       `y:(real#real)option`] EC_ISOG2_DUAL_COVER) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[IN] THEN MESON_TAC[];
        X_GEN_TAC `q:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fi" THEN
        MP_TAC(ISPECL [`a:int`; `b:int`; `s0:(real#real)option->bool`;
                       `q:(real#real)option`] EC_ISOG2_COVER) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[IN] THEN MESON_TAC[]];
      ALL_TAC]) THEN
  MATCH_MP_TAC GROUP_FG_DOUBLING_FINITE THEN
  EXISTS_TAC `{group_mul G t ((fd:(real#real)option->(real#real)option)
                (group_inv H s)) | t IN t0 /\ s IN s0}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `group_homomorphism(H,G)
      (fd:(real#real)option->(real#real)option)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC GROUP_INV THEN ASM SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN
     `(t:(real#real)option) IN group_carrier G /\
      (s:(real#real)option) IN group_carrier H`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:(real#real)option` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_id(H:((real#real)option)group)`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `2 * k` THEN ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
    MATCH_MP_TAC SRA_GROUP_TORSION_LEMMA THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:((real#real)option)group`; `H:((real#real)option)group`;
                   `fi:(real#real)option->(real#real)option`;
                   `fd:(real#real)option->(real#real)option`;
                   `t0:(real#real)option->bool`;
                   `IMAGE (group_inv H) (s0:(real#real)option->bool)`;
                   `x:(real#real)option`] GROUP_ISOGENY_HALVING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(s0:(real#real)option->bool) SUBSET group_carrier H` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[GROUP_INV];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The 2-adic obstruction: N^2 = A M^4 + B M^2 e^2 + C e^4 has no solution   *)
(* with M, e coprime when 4 divides B and none of A, C and A + B + C is a    *)
(* square modulo 16. SRA_QUARTIC_RULE [A; B; C] instantiates it for integer  *)
(* literals, checking the side conditions by evaluation.                     *)
(* ------------------------------------------------------------------------- *)

let SRA_INT_ODD_SQUARE = prove
 (`!x:int. ~(&2 divides x) ==> ?q. x pow 2 = &8 * q + &1`,
  GEN_TAC THEN MP_TAC(SPECL [`x:int`; `&4:int`] INT_DIVISION) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  ABBREV_TAC `r = x rem &4` THEN ABBREV_TAC `k = x div &4` THEN
  REWRITE_TAC[INT_ARITH `&0:int <= r /\ r < &4 <=>
                         r = &0 \/ r = &1 \/ r = &2 \/ r = &3`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[int_divides] THENL
   [MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN EXISTS_TAC `&2 * k:int` THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN EXISTS_TAC `&2 * k pow 2 + k:int` THEN INT_ARITH_TAC;
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN EXISTS_TAC `&2 * k + &1:int` THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN EXISTS_TAC `&2 * k pow 2 + &3 * k + &1:int` THEN
    INT_ARITH_TAC]);;

let SRA_INT_ODD_FOURTH = prove
 (`!x:int. ~(&2 divides x) ==> ?q. x pow 4 = &16 * q + &1`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SRA_INT_ODD_SQUARE) THEN
  DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN
  EXISTS_TAC `&4 * q pow 2 + q:int` THEN
  REWRITE_TAC[INT_ARITH `(x:int) pow 4 = (x pow 2) pow 2`] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let SRA_INT_SQUARE_MOD16 = prove
 (`!x:int. (x pow 2) rem &16 = &0 \/ (x pow 2) rem &16 = &1 \/
           (x pow 2) rem &16 = &4 \/ (x pow 2) rem &16 = &9`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  MP_TAC(SPECL [`x:int`; `&16:int`] INT_DIVISION) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SPEC_TAC(`x rem &16`,`r:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_LT] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let SRA_QUARTIC_2ADIC = prove
 (`!A B C:int.
        B rem &4 = &0 /\
        ~(A rem &16 = &0) /\ ~(A rem &16 = &1) /\
        ~(A rem &16 = &4) /\ ~(A rem &16 = &9) /\
        ~(C rem &16 = &0) /\ ~(C rem &16 = &1) /\
        ~(C rem &16 = &4) /\ ~(C rem &16 = &9) /\
        ~((A + B + C) rem &16 = &0) /\ ~((A + B + C) rem &16 = &1) /\
        ~((A + B + C) rem &16 = &4) /\ ~((A + B + C) rem &16 = &9)
        ==> !m e n. coprime(m,e)
                    ==> ~(n pow 2 = A * m pow 4 + B * m pow 2 * e pow 2 +
                                    C * e pow 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `?B1:int. B = &4 * B1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[INT_REM_EQ_0; int_divides]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&2 divides (m:int) /\ &2 divides (e:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&2:int` o GEN_REWRITE_RULE I [INT_COPRIME])
    THEN ASM_REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPEC `n:int` SRA_INT_SQUARE_MOD16) THEN
  SUBGOAL_THEN
   `((n:int) pow 2 == C) (mod &16) \/ (n pow 2 == A) (mod &16) \/
    (n pow 2 == A + &4 * B1 + C) (mod &16)`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM INT_REM_EQ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `&2 divides (m:int)` THENL
   [SUBGOAL_THEN `~(&2 divides (e:int))` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISJ1_TAC THEN
    UNDISCH_TAC `&2 divides (m:int)` THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `q:int` o MATCH_MP SRA_INT_ODD_FOURTH) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `A * k pow 4 + B1 * k pow 2 * e pow 2 + C * q:int` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `&2 divides (e:int)` THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN
    UNDISCH_TAC `&2 divides (e:int)` THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `q:int` o MATCH_MP SRA_INT_ODD_FOURTH) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `(A:int) * q + B1 * m pow 2 * l pow 2 + C * l pow 4` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  MP_TAC(SPEC `m:int` SRA_INT_ODD_FOURTH) THEN
  MP_TAC(SPEC `e:int` SRA_INT_ODD_FOURTH) THEN
  MP_TAC(SPEC `m:int` SRA_INT_ODD_SQUARE) THEN
  MP_TAC(SPEC `e:int` SRA_INT_ODD_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `r2:int`) THEN DISCH_THEN(X_CHOOSE_TAC `r1:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `q2:int`) THEN DISCH_THEN(X_CHOOSE_TAC `q1:int`) THEN
  REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `A * q1 + B1 * (&16 * r1 * r2 + &2 * r1 + &2 * r2) +
              C * q2:int` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let SRA_QUARTIC_RULE tms =
  let th = SPECL tms SRA_QUARTIC_2ADIC in
  MP th (EQT_ELIM(INT_REDUCE_CONV(lhand(concl th))));;

(* ------------------------------------------------------------------------- *)
(* Divisors of 16 and 48.                                                    *)
(* ------------------------------------------------------------------------- *)

let SRA_INT_ABS_CASES = prove
 (`!d k:int. abs d = k ==> d = k \/ d = --k`,
  INT_ARITH_TAC);;

let SRA_INT_DIVIDES_16 = prove
 (`!d:int. d divides &16
           ==> d = &1 \/ d = --(&1) \/ d = &2 \/ d = --(&2) \/
               d = &4 \/ d = --(&4) \/ d = &8 \/ d = --(&8) \/
               d = &16 \/ d = --(&16)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:int`; `16`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(n:num) = 1 \/ n = 2 \/ n = 4 \/ n = 8 \/ n = 16` MP_TAC THENL
   [UNDISCH_TAC `n divides 16` THEN UNDISCH_TAC `n <= 16` THEN
    SPEC_TAC(`n:num`,`n:num`) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 16 <=> n < 17`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP SRA_INT_ABS_CASES) THEN
    CONV_TAC INT_REDUCE_CONV]);;

let SRA_INT_DIVIDES_48 = prove
 (`!d:int. d divides &48
           ==> d = &1 \/ d = --(&1) \/ d = &2 \/ d = --(&2) \/
               d = &3 \/ d = --(&3) \/ d = &4 \/ d = --(&4) \/
               d = &6 \/ d = --(&6) \/ d = &8 \/ d = --(&8) \/
               d = &12 \/ d = --(&12) \/ d = &16 \/ d = --(&16) \/
               d = &24 \/ d = --(&24) \/ d = &48 \/ d = --(&48)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:int`; `48`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(n:num) = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6 \/ n = 8 \/ n = 12 \/
    n = 16 \/ n = 24 \/ n = 48`
  MP_TAC THENL
   [UNDISCH_TAC `n divides 48` THEN UNDISCH_TAC `n <= 48` THEN
    SPEC_TAC(`n:num`,`n:num`) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 48 <=> n < 49`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP SRA_INT_ABS_CASES) THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The descent images: a point (x,y) with x <> 0 has class d, a divisor of   *)
(* b, with x e^2 = d m^2 and the quartic of EC_ISOG2_QUARTIC; so it is       *)
(* enough to cover each class d that has a solution. Classes d < 0 are       *)
(* impossible when x^2 + a x + b has no real root.                           *)
(* ------------------------------------------------------------------------- *)

let SRA_ALPHA_COVER = prove
 (`!a b:int t0.
        ~(b = &0) /\
        (?t w. t IN t0 /\ rational w /\
               ec_isog2_alpha rational_field (real_of_int a,real_of_int b) t =
               w pow 2) /\
        (?t w. t IN t0 /\ rational w /\
               real_of_int b *
               ec_isog2_alpha rational_field (real_of_int a,real_of_int b) t =
               w pow 2) /\
        (!d m e n x y.
             d divides b /\ ~(e = &0) /\ coprime(m,e) /\
             rational x /\ rational y /\ ~(x = &0) /\
             y pow 2 = x pow 3 + real_of_int a * x pow 2 +
                       real_of_int b * x /\
             x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2 /\
             n pow 2 = d * m pow 4 + a * m pow 2 * e pow 2 +
                       (b div d) * e pow 4
             ==> ?t w. t IN t0 /\ rational w /\
                       real_of_int d *
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t = w pow 2)
        ==> !p. ec_curve(rational_field,&0,real_of_int a,&0,
                         real_of_int b,&0) p
                ==> ?t w. t IN t0 /\ rational w /\
                          ec_isog2_alpha rational_field
                           (real_of_int a,real_of_int b) p *
                          ec_isog2_alpha rational_field
                           (real_of_int a,real_of_int b) t = w pow 2`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    REWRITE_TAC[CONJUNCT1 ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
                REAL_MUL_LID] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2 ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `x:real`; `y:real`] EC_ISOG2_QUARTIC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `m:int`; `e:int`; `n:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`d:int`; `m:int`; `e:int`; `n:int`; `x:real`; `y:real`] o check
   (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(real#real)option` (X_CHOOSE_THEN `w:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`t:(real#real)option`; `w * real_of_int m / real_of_int e`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_MUL; RATIONAL_DIV; RATIONAL_REAL_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `(w:real) pow 2`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `real_of_int d * real_of_int m pow 2`)) THEN
  CONV_TAC REAL_FIELD);;

let SRA_POSITIVE_CLASS = prove
 (`!a b x y:real d m e:int.
        a pow 2 < &4 * b /\ ~(x = &0) /\
        y pow 2 = x pow 3 + a * x pow 2 + b * x /\ ~(e = &0) /\
        x * real_of_int e pow 2 = real_of_int d * real_of_int m pow 2
        ==> &0 < d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x`; `(x + a / &2) pow 2 + (b - a pow 2 / &4)`]
      REAL_LT_MUL) THEN
    MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `x + a / &2` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[int_lt; int_of_num_th] THEN
  SUBGOAL_THEN `&0 < x * real_of_int e pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_LT_POW_2] THEN
    ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`--(real_of_int d)`; `real_of_int m pow 2`] REAL_LE_MUL) THEN
  MP_TAC(SPEC `real_of_int m` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the classes: SRA_QUARTIC_TAC refutes a quartic assumption by  *)
(* SRA_QUARTIC_RULE, SRA_WITNESS_TAC tvals proves                            *)
(* ?t w. t IN t0 /\ rational w /\ c * alpha t = w pow 2 from a list of       *)
(* points t of t0 with their alpha values (integers), and SRA_CLASS_TAC      *)
(* closes a class goal by a false assumption or one of the two.              *)
(* SRA_TORSION_TAC proves                                                    *)
(* ?n. ~(n = 0) /\ group_pow G P n = NONE for explicit P, and                *)
(* SRA_POINT_FACT_TAC the hypotheses of SRA_EC_ISOG2_FINITE on t0 and s0.    *)
(* ------------------------------------------------------------------------- *)

let SRA_QUARTIC_TAC : tactic =
  let pat = `(n:int) pow 2 = A * m pow 4 + B * m pow 2 * e pow 2 +
                             C * e pow 4` in
  FIRST_ASSUM(fun th ->
    let i = term_match [] pat (concl th) in
    let qth = SRA_QUARTIC_RULE
                (map (instantiate i) [`A:int`; `B:int`; `C:int`]) in
    MP_TAC(SPECL (map (instantiate i) [`m:int`; `e:int`; `n:int`]) qth) THEN
    ASM_REWRITE_TAC[]);;

let SRA_WITNESS_TAC tvals : tactic = fun (asl,w as gl) ->
  let _,bod = dest_exists w in
  let _,bod2 = dest_exists bod in
  let ctm = lhand(lhs(rand(rand bod2))) in
  let cth = (REWRITE_CONV[int_of_num_th; int_neg_th] THENC
             REAL_RAT_REDUCE_CONV) ctm in
  let c = Num.int_of_num(rat_of_term(rhs(concl cth))) in
  let isqrt v =
    let rec isq k =
      if k * k > v then failwith "SRA_WITNESS_TAC"
      else if k * k = v then k else isq (k + 1) in
    isq 0 in
  let ttm,k = tryfind (fun (ttm,a) ->
    let v = c * a in
    if v <= 0 then failwith "SRA_WITNESS_TAC" else ttm,isqrt v) tvals in
  (MAP_EVERY EXISTS_TAC [ttm; mk_comb(`real_of_num`,mk_small_numeral k)] THEN
   REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ec_isog2_alpha;
               RATIONAL_FIELD_CLAUSES; int_of_num_th; int_neg_th;
               RATIONAL_NUM] THEN
   CONV_TAC(DEPTH_CONV REAL_RAT_EQ_CONV) THEN REWRITE_TAC[] THEN
   CONV_TAC REAL_RAT_REDUCE_CONV) gl;;

let SRA_CLASS_TAC tvals =
  FIRST [FIRST_ASSUM(CONTR_TAC o check ((=) `F` o concl));
         SRA_QUARTIC_TAC;
         SRA_WITNESS_TAC tvals];;

let SRA_TORSION_TAC : tactic = fun (asl,w as gl) ->
  let _,bod = dest_exists w in
  let gp = lhs(rand bod) in
  let g = rand(rator(rator gp)) and pt = rand(rator gp) in
  let cs = tl(striplist dest_pair (rand g)) in
  let ths = SXA_EC_POWERS cs pt in
  (EXISTS_TAC(mk_small_numeral(length ths - 1)) THEN
   REWRITE_TAC[last ths; ARITH_EQ]) gl;;

let SRA_POINT_FACT_TAC =
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
              NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun tac -> tac THEN NO_TAC)
   [CONV_TAC SXC_EC_CURVE_CONV;
    REWRITE_TAC[CONJUNCT1 ec_add; EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    SRA_TORSION_TAC]);;

(* ------------------------------------------------------------------------- *)
(* W10: y^2 = x^3 + 4x^2 - 16x. The torsion has 6 points and so has W10      *)
(* modulo 3.                                                                 *)
(* ------------------------------------------------------------------------- *)

let SRA_W10_TORSION = prove
 (`{P | ec_curve(rational_field,&0,&4,&0,--(&16),&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,&4,&0,--(&16),&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(&4,&8), SOME(&4,--(&8)), SOME(--(&4),&8),
    SOME(--(&4),--(&8))}`,
  MATCH_MP_TAC EC_TORSION_FROM_REDUCTION_ODD THEN EXISTS_TAC `3` THEN
  REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM;
              FINITE_INSERT; FINITE_EMPTY] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun tac -> tac THEN NO_TAC)
   [CONV_TAC SXC_EC_CURVE_CONV; SRA_TORSION_TAC;
    CONV_TAC(RAND_CONV SXA_CARD_CONV) THEN SXC_EC_FACT_TAC;
    SXC_EC_FACT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* W12: y^2 = x^3 - 4x^2 + 16x, isogenous to y^2 = x^3 + 8x^2 - 48x, whose   *)
(* points of order 4, (-4,16) and (12,48), have the classes -1 and 3. Every  *)
(* point of W12 is killed by 8 (the reduction mod 5 has 8 points).           *)
(* ------------------------------------------------------------------------- *)

let SRA_W12_COVER = prove
 (`!p. ec_curve(rational_field,&0,--(&4),&0,&16,&0) p
       ==> ?t w. t IN {NONE} /\ rational w /\
                 ec_isog2_alpha rational_field (--(&4),&16) p *
                 ec_isog2_alpha rational_field (--(&4),&16) t = w pow 2`,
  let tvals = [`NONE:(real#real)option`,1] in
  MP_TAC(SPECL [`--(&4):int`; `&16:int`; `{NONE:(real#real)option}`]
    SRA_ALPHA_COVER) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INT_REDUCE_CONV;
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
    REWRITE_TAC[IN_INSERT; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
                RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    SRA_WITNESS_TAC tvals;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`--(&4)`; `&16`; `x:real`; `y:real`; `d:int`; `m:int`;
                  `e:int`] SRA_POSITIVE_CLASS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SRA_INT_DIVIDES_16 o
      REWRITE_RULE[INT_DIVIDES_RNEG]) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN
    SRA_CLASS_TAC tvals]);;

let SRA_W12_COVER2 = prove
 (`!q. ec_curve(rational_field,&0,&8,&0,--(&48),&0) q
       ==> ?s w. s IN {NONE, SOME(&0,&0), SOME(--(&4),&16), SOME(&12,&48)} /\
                 rational w /\
                 ec_isog2_alpha rational_field (&8,--(&48)) q *
                 ec_isog2_alpha rational_field (&8,--(&48)) s = w pow 2`,
  let tvals = [`NONE:(real#real)option`,1; `SOME(&0:real,&0:real)`,-48;
               `SOME(--(&4):real,&16:real)`,-4;
               `SOME(&12:real,&48:real)`,12] in
  MP_TAC(SPECL [`&8:int`; `--(&48):int`;
                `{NONE, SOME(&0:real,&0:real), SOME(--(&4),&16),
                  SOME(&12,&48)}`] SRA_ALPHA_COVER) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INT_REDUCE_CONV;
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
    REWRITE_TAC[IN_INSERT; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
                RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    SRA_WITNESS_TAC tvals;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SRA_INT_DIVIDES_48 o
      REWRITE_RULE[INT_DIVIDES_RNEG]) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV INT_REDUCE_CONV)) THEN
    SRA_CLASS_TAC tvals]);;

let SRA_W12_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,--(&4),&0,&16,&0)))`,
  MP_TAC(SPECL [`--(&4):int`; `&16:int`; `{NONE:(real#real)option}`;
                `{NONE, SOME(&0:real,&0:real), SOME(--(&4),&16),
                  SOME(&12,&48)}`] SRA_EC_ISOG2_FINITE) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * --(&4)) = &8`;
              REAL_ARITH `(--(&4)) pow 2 - &4 * &16 = --(&48)`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SRA_W12_COVER; SRA_W12_COVER2] THEN SRA_POINT_FACT_TAC);;

let SRA_W12_EXPONENT = prove
 (`!Q. ec_curve(rational_field,&0,--(&4),&0,&16,&0) Q
       ==> group_pow (ec_group(rational_field,&0,--(&4),&0,&16,&0)) Q 8 =
           NONE`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `prime 5 /\ rat_pint 5 (&0) /\ rat_pint 5 (--(&4)) /\ rat_pint 5 (&16) /\
    ~rat_pmult 5 1 (ec_disc(rational_field,&0,--(&4),&0,&16,&0))`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN SXC_EC_FACT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`5`; `&0`; `--(&4)`; `&0`; `&16`; `&0`]
    EC_TORSION_REDUCTION_DIVIDES_ODD) THEN
  MP_TAC(SPECL [`5`; `&0`; `--(&4)`; `&0`; `&16`; `&0`]
    EC_REDUCE_GROUP_CARRIER) THEN
  MP_TAC(SPECL [`&0`; `--(&4)`; `&0`; `&16`; `&0`]
    EC_RATIONAL_FINITE_TORSION) THEN
  MP_TAC(SPECL [`&0`; `--(&4)`; `&0`; `&16`; `&0`] EC_RATIONAL_GROUP) THEN
  REWRITE_TAC[SRA_W12_FINITE; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
  ASM_REWRITE_TAC[ARITH_EQ; EC_DISC_ISOG2_FORM] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV(RAND_CONV SXC_MODP_CARD_CONV))) THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `group_pow (ec_group(rational_field,&0,--(&4),&0,&16,&0)) Q
     (CARD(ec_curve(rational_field,&0,--(&4),&0,&16,&0))) = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(rational_field,&0,--(&4),&0,&16,&0)`;
                   `Q:(real#real)option`] GROUP_POW_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[SRA_W12_FINITE] THEN ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,--(&4),&0,&16,&0)`;
                 `Q:(real#real)option`;
                 `CARD(ec_curve(rational_field,&0,--(&4),&0,&16,&0))`;
                 `k:num`] GROUP_POW_MUL) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC
   `group_id(ec_group(rational_field,&0,--(&4),&0,&16,&0)) = NONE` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GROUP_POW_ID]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mazur2_iface;;
type_invention_error := ellport_mazur2_tie;;
