(* ========================================================================= *)
(* Support file of Beal/beal_neutral_substitution_periods.ml: simultaneous   *)
(* Dirichlet approximation by the pigeonhole principle.                      *)
(*                                                                           *)
(* In the product of the circles R / L i Z (i in a finite set) 0 is a        *)
(* cluster point of the multiples n a of the point a with all coordinates    *)
(* 1, that is, for every e > 0 there are arbitrarily large natural numbers   *)
(* n that are within e of an integer multiple of L i, for all i at once. No  *)
(* circle, no topological group and no cluster point is needed: the          *)
(* statement is                                                              *)
(*   BEAL_NS_SUPPORT_RECURRENCE                                              *)
(*     FINITE J /\ (!i. i IN J ==> &0 < L i) /\ &0 < e                       *)
(*     ==> ?n. N <= n /\                                                     *)
(*             !i. i IN J ==> ?z:int. abs(&n - real_of_int z * L i) < e      *)
(* (the index type I is arbitrary, J a finite set). It is proved here:       *)
(*   BEAL_NS_SUPPORT_PIGEON        Dirichlet's approximation of one real     *)
(*                                 number th with a bound on the             *)
(*                                 denominator: 0 < q <= Q and an integer z  *)
(*                                 with |q th - z| < 1 / Q                   *)
(*   BEAL_NS_SUPPORT_SIMULTANEOUS  a positive q within e of a multiple of    *)
(*                                 every L i: induction on J (a multiple     *)
(*                                 m q0, m <= M, of the number q0 found for  *)
(*                                 J with precision e / M, M > L j / e)      *)
(* A related theorem, for one real number: DIRICHLET_APPROX                  *)
(* (Sieve/expsum.ml).                                                        *)
(* Inputs: the real numbers of the prelude (FLOOR, FRAC_FLOOR, REAL_ARCH,    *)
(* CARD_IMAGE_INJ, INTEGER_CLOSED, REAL_OF_INT_OF_REAL).                     *)
(* Used in Beal/beal_neutral_substitution_periods.ml (BEAL_NS_ADD_PERIOD).   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* One real number, with a bound on the denominator.                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_SUPPORT_PIGEON = prove
 (`!th Q. ~(Q = 0)
          ==> ?q z. ~(q = 0) /\ q <= Q /\ integer z /\
                    abs(&q * th - z) < inv(&Q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &Q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < j /\ j <= Q /\
          floor(&Q * frac(&i * th)) = floor(&Q * frac(&j * th))
          ==> ?q z. ~(q = 0) /\ q <= Q /\ integer z /\
                    abs(&q * th - z) < inv(&Q)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`j - i:num`; `floor(&j * th) - floor(&i * th)`] THEN
    ASM_SIMP_TAC[INTEGER_CLOSED; FLOOR; ARITH_RULE `i < j ==> ~(j - i = 0)`;
                 GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(CONJUNCT2(SPEC `&Q * frac(&i * th)` FLOOR)) THEN
    MP_TAC(CONJUNCT2(SPEC `&Q * frac(&j * th)` FLOOR)) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`floor(&Q * frac(&j * th))`,`f:real`) THEN
    ASM_SIMP_TAC[FRAC_FLOOR; REAL_ARITH `inv x = &1 / x`; REAL_LT_RDIV_EQ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i. floor(&Q * frac(&i * th))`; `0..Q`] CARD_IMAGE_INJ) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; SUB_0] THEN
  MATCH_MP_TAC(TAUT `~q /\ (~p ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `n <= Q ==> ~(n = Q + 1)`) THEN
    TRANS_TAC LE_TRANS `CARD(IMAGE (&) {n:num | n < Q})` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
        IN_NUMSEG; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `&Q * frac(&i * th)` FLOOR_POS) THEN
      MP_TAC(SPEC `&i * th` FLOOR_FRAC) THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN STRIP_TAC THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
      MP_TAC(SPEC `&Q * frac(&i * th)` FLOOR) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&Q * frac(&i * th) < &Q * &1` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_LMUL_EQ]; REAL_ARITH_TAC];
      ASM_SMT_TAC[CARD_IMAGE_LE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]];
    ASM_SMT_TAC[IN_NUMSEG]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many periods at once.                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_SUPPORT_SIMULTANEOUS = prove
 (`!(J:I->bool) (L:I->real).
        FINITE J /\ (!i. i IN J ==> &0 < L i)
        ==> !e. &0 < e
                ==> ?q. ~(q = 0) /\
                        !i. i IN J
                            ==> ?z. integer z /\ abs(&q - z * L i) < e`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `1` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `J:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` REAL_ARCH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num` o SPEC `(L:I->real) j`) THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &M` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &M`) THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`&q0 / (L:I->real) j`; `M:num`] BEAL_NS_SUPPORT_PIGEON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `z:real`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `m * q0:num` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
   [EXISTS_TAC `z:real` THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN `&m * &q0 - z * (L:I->real) j = (&m * &q0 / L j - z) * L j`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < (L:I->real) j` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < l ==> abs l = l`] THEN
    TRANS_TAC REAL_LTE_TRANS `inv(&M) * (L:I->real) j` THEN
    ASM_SMT_TAC[REAL_LT_RMUL; REAL_MUL_SYM; real_div; REAL_LE_LDIV_EQ];
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `&m * w:real` THEN ASM_SIMP_TAC[INTEGER_CLOSED;
      GSYM REAL_OF_NUM_MUL; REAL_ARITH `m * q - (m * w) * l = m * (q - w * l)`;
      REAL_ABS_MUL; REAL_ABS_NUM] THEN
    TRANS_TAC REAL_LTE_TRANS `&m * e / &M` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LT_LMUL];
      REWRITE_TAC[REAL_ARITH `m * e / M = (m * e) / M`] THEN
      ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_RMUL]]]);;

(* The form that BEAL_NS_ADD_PERIOD uses: arbitrarily large n, integers z    *)
let BEAL_NS_SUPPORT_RECURRENCE = prove
 (`!(J:I->bool) (L:I->real) e N.
        FINITE J /\ (!i. i IN J ==> &0 < L i) /\ &0 < e
        ==> ?n:num. N <= n /\
                    !i. i IN J
                        ==> ?z:int. abs(&n - real_of_int z * L i) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_SUPPORT_SIMULTANEOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e / &(N + 1)`) THEN
  SUBGOAL_THEN `&0 < &(N + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(N + 1) * q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `N + 1 <= m ==> N <= m`) THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = n * 1`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `int_of_real(&(N + 1) * z)` THEN
  ASM_SMT_TAC[REAL_OF_INT_OF_REAL; INTEGER_CLOSED; REAL_OF_NUM_MUL;
    REAL_ABS_MUL; REAL_LT_RDIV_EQ]);;

type_invention_error := false;;
