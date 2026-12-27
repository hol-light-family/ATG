(* ========================================================================= *)
(* Discrete subgroups of real vector spaces are lattices: a discrete         *)
(* subgroup is the set of the integer combinations of finitely many of its   *)
(* elements that are independent over the reals; their number, the rank, is  *)
(* at most the real dimension.                                               *)
(*                                                                           *)
(* The function setting with real coordinates (ANT/zlattice.ml with real     *)
(* values): a subgroup L of the real functions on a finite set s (zero       *)
(* outside s, with pointwise operations) such that no element other than 0   *)
(* has all its values of absolute value below some d > 0:                    *)
(*   REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS     L is the set of the   *)
(*     integer combinations of m real independent elements, m <= CARD s      *)
(*   REAL_COORDINATE_DISCRETE_SUBGROUP_INTEGER_BASIS   the same for a set L  *)
(*     of any type with a coordinate map f into the real functions on s      *)
(* with the linear algebra of real functions on a finite set that they use   *)
(* (REAL_FUNCTIONS_INDEPENDENT_CARD_LE, REAL_FUNCTIONS_INDEPENDENT_SPAN:     *)
(* the real forms of the theorems of Library/ring_det.ml).                   *)
(*                                                                           *)
(* Proof of the first theorem. Take a real independent family v of elements  *)
(* of L with the largest number m of members (m <= CARD s); every element of *)
(* L is a real combination of it. The map x |-> (floor(x i / d)) is one to   *)
(* one on L, and on the elements with coefficients in [0,1) its values lie   *)
(* in a finite set Q of integer vectors; so for x = sum u k * v k in L two   *)
(* of the elements sum frac(j * u k) * v k, j <= CARD Q, coincide, and       *)
(* N * u k is an integer for N = FACT(CARD Q). The integer vectors z with    *)
(* inv N * sum z k * v k in L form an integer lattice, the image of an       *)
(* integer matrix M (INT_LATTICE_MATRIX_IMAGE); the elements w j = inv N *   *)
(* sum M k j * v k generate L over the integers. They are independent: the   *)
(* v k are integer combinations of them with a matrix Y whose rows are real  *)
(* independent, so span everything, and a real relation among the w j gives  *)
(* one among the v k.                                                        *)
(*                                                                           *)
(* The file sets no numeral priority: every term carries its types.          *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 21 theorems of this file are kept.  *)

needs "Library/floor.ml";;
needs "Algebra/vectorspaces.ml";;
needs "ANT/zlattice.ml";;
needs "Multivariate/complex_ring.ml";;

(* ------------------------------------------------------------------------- *)
(* Linear algebra of real functions on a finite set: the real forms of       *)
(* FUNCTIONS_INDEPENDENT_CARD_LE and FUNCTIONS_INDEPENDENT_SPAN.             *)
(* ------------------------------------------------------------------------- *)

let REAL_FUNCTIONS_INDEPENDENT_CARD_LE = prove
 (`!(f:J->K->real) (k:J->bool) (s:K->bool).
        FINITE k /\ FINITE s /\
        (!c:J->real.
            (!i. i IN s ==> sum k (\j. c j * f j i) = &0)
            ==> !j. j IN k ==> c j = &0)
        ==> CARD k <= CARD s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `f:J->K->real`; `k:J->bool`; `s:K->bool`]
    FUNCTIONS_INDEPENDENT_CARD_LE) THEN
  ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV;
                  REAL_RING_SUM]);;

let REAL_FUNCTIONS_INDEPENDENT_SPAN = prove
 (`!(e:num->K->real) (s:K->bool).
        FINITE s /\
        (!a:num->real.
            (!x. x IN s ==> sum {i | i < CARD s} (\i. a i * e i x) = &0)
            ==> !i. i < CARD s ==> a i = &0)
        ==> !f:K->real.
              ?a:num->real.
                !x. x IN s ==> f x = sum {i | i < CARD s} (\i. a i * e i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`real_ring`; `e:num->K->real`; `{i:num | i < CARD(s:K->bool)}`;
    `s:K->bool`]
    FUNCTIONS_INDEPENDENT_SPAN) THEN
  ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV;
                  REAL_RING_SUM; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL;
                  IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* A subgroup is closed under integer multiples and under finite integer   *)
(* combinations.                                                           *)
let REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_CLOS = prove
 (`!L:(K->real)->bool.
      (\i. &0) IN L /\
      (!x y. x IN L /\ y IN L ==> (\i. x i - y i) IN L)
      ==> (!a x. integer a /\ x IN L ==> (\i. a * x i) IN L) /\
          (!(t:num->bool) (a:num->real) (y:num->K->real).
              FINITE t /\ (!k. k IN t ==> integer(a k) /\ y k IN L)
              ==> (\i. sum t (\k. a k * y k i)) IN L)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sub")) THEN
  SUBGOAL_THEN `!x:K->real. x IN L ==> (\i. --(x i)) IN L`
  (LABEL_TAC "neg") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "sub" (MP_TAC o SPECL [`(\i. &0):K->real`; `x:K->real`]) THEN
    ASM_REWRITE_TAC[REAL_SUB_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:K->real. x IN L /\ y IN L ==> (\i. x i + y i) IN L`
  (LABEL_TAC "add") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "sub" (MP_TAC o SPECL
     [`x:K->real`; `(\i. --(y i)):K->real`]) THEN
    ASM_SIMP_TAC[REAL_SUB_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n (x:K->real). x IN L ==> (\i. &n * x i) IN L`
  (LABEL_TAC "nmul") THENL
   [INDUCT_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO; GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB;
                 REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a (x:K->real). integer a /\ x IN L ==> (\i. a * x i) IN L`
  (LABEL_TAC "cmul") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_CASES] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_LNEG];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[SUM_CLAUSES; FORALL_IN_INSERT; ETA_AX]);;

(* Equal floors of a / d and b / d: a and b are closer than d.             *)
let REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_NEAR = prove
 (`!d a b. &0 < d /\ floor(a / d) = floor(b / d) ==> abs(a - b) < d`,
  ASM_SMT_TAC[FLOOR; REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ]);;

(* A real independent family of elements of L with the largest number of   *)
(* members (at most CARD s by REAL_FUNCTIONS_INDEPENDENT_CARD_LE): every   *)
(* element of L is a real combination of it on s.                          *)
let REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_MAXIND = prove
 (`!(s:K->bool) (L:(K->real)->bool).
      FINITE s
      ==> ?m (v:num->K->real).
            m <= CARD s /\
            (!k. k < m ==> v k IN L) /\
            (!r:num->real.
                (!i. i IN s ==> sum {k | k < m} (\k. r k * v k i) = &0)
                ==> !k. k < m ==> r k = &0) /\
            (!x. x IN L
                 ==> ?u:num->real.
                       !i. i IN s
                           ==> x i = sum {k | k < m} (\k. u k * v k i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m (v:num->K->real).
      (!r:num->real.
          (!i. i IN s ==> sum {k | k < m} (\k. r k * v k i) = &0)
          ==> !k. k < m ==> r k = &0)
      ==> m <= CARD(s:K->bool)`
  (LABEL_TAC "bnd") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`v:num->K->real`; `{k:num | k < m}`; `s:K->bool`]
      REAL_FUNCTIONS_INDEPENDENT_CARD_LE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\m. ?v:num->K->real.
          (!k. k < m ==> v k IN L) /\
          (!r:num->real.
              (!i. i IN s ==> sum {k | k < m} (\k. r k * v k i) = &0)
              ==> !k. k < m ==> r k = &0)` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `0` THEN REWRITE_TAC[CONJUNCT1 LT];
      EXISTS_TAC `CARD(s:K->bool)` THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `v:num->K->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")))
   (LABEL_TAC "max"))) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `v:num->K->real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:K->real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "max" (MP_TAC o SPEC `SUC m`) THEN
  REWRITE_TAC[ARITH_RULE `~(SUC m <= m)`] THEN
  EXISTS_TAC `\k. if k < m then (v:num->K->real) k else x` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `r:num->real` THEN
  SUBGOAL_THEN
   `!i:K. sum {k | k < SUC m}
              (\k. r k * (if k < m then (v:num->K->real) k else x) i) =
          r m * x i + sum {k | k < m} (\k. r k * v k i)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SIMP_TAC[NUMSEG_CLAUSES_LT; SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
             LT_REFL] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_CASES_TAC `(r:num->real) m = &0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_exists o rand o concl) o
    check (is_neg o concl)) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  EXISTS_TAC `\k:num. --(inv((r:num->real) m)) * r k` THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
  MATCH_MP_TAC(REAL_FIELD
   `~(c:real = &0) /\ c * a + q = &0 ==> a = --(inv c) * q`) THEN
  REMOVE_THEN "ind" (K ALL_TAC) THEN ASM_SIMP_TAC[]);;

(* The map x |-> (floor(x i / d)) is one to one on L, and it maps the      *)
(* combinations of v with coefficients in [0,1) into a finite set of       *)
(* integer vectors.                                                        *)
let REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_GRIDFIN = prove
 (`!(s:K->bool) (L:(K->real)->bool) d m (v:num->K->real).
      FINITE s /\
      (!x y. x IN L /\ y IN L ==> (\i. x i - y i) IN L) /\
      &0 < d /\
      (!x. x IN L /\ (!i. i IN s ==> abs(x i) < d) ==> x = (\i. &0))
      ==> ?(Q:(K->real)->bool) (gm:(K->real)->K->real).
            FINITE Q /\
            (!x y. x IN L /\ y IN L /\ gm x = gm y ==> x = y) /\
            (!u:num->real.
                (!k. k < m ==> &0 <= u k /\ u k < &1)
                ==> gm (\i. sum {k | k < m} (\k. u k * v k i)) IN Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dis")))) THEN
  ABBREV_TAC
   `bd = sum s (\i:K. sum {k:num | k < m}
                          (\k. abs((v:num->K->real) k i)))` THEN
  EXISTS_TAC
   `{q:K->real | (!i. i IN s
                      ==> q i IN {t | integer t /\
                                      --(bd / d + &1) <= t /\
                                      t <= bd / d + &1}) /\
                 (!i. ~(i IN s) ==> q i = &0)}` THEN
  EXISTS_TAC
   `\(x:K->real) (i:K). if i IN s then floor(x i / d) else &0` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_INTSEG];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\i. (x:K->real) i - y i) = (\i. &0)` MP_TAC THENL
     [USE_THEN "dis" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_NEAR THEN
          ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o C AP_THM `i:K`) THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[FUN_EQ_THM; REAL_SUB_0]];
    ALL_TAC] THEN
  X_GEN_TAC `u:num->real` THEN DISCH_TAC THEN
  SIMP_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[FLOOR] THEN
  SUBGOAL_THEN
   `abs(sum {k | k < m} (\k. (u:num->real) k * (v:num->K->real) k i)) <= bd`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum {k:num | k < m} (\k. abs((v:num->K->real) k i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_ABS_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_ABS_MUL] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      ASM_SMT_TAC[REAL_LE_RMUL];
      EXPAND_TAC "bd" THEN
      MP_TAC(ISPECL
       [`{i:K}`; `s:K->bool`;
        `\i:K. sum {k:num | k < m} (\k. abs((v:num->K->real) k i))`]
       SUM_SUBSET_SIMPLE) THEN
      SIMP_TAC[SUM_SING; SING_SUBSET; SUM_POS_LE; REAL_ABS_POS;
               ASSUME `FINITE(s:K->bool)`; ASSUME `(i:K) IN s`]];
    ALL_TAC] THEN
  MP_TAC(SPEC
   `sum {k | k < m} (\k. (u:num->real) k * (v:num->K->real) k i) / d`
   FLOOR) THEN
  SUBGOAL_THEN
   `abs(sum {k | k < m} (\k. (u:num->real) k * (v:num->K->real) k i) / d)
    <= bd / d`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LE_DIV2_EQ;
                 REAL_ARITH `&0 < (d:real) ==> abs d = d`];
    REAL_ARITH_TAC]);;

(* For x = sum u k * v k in L the elements sum frac(j * u k) * v k, j <=   *)
(* CARD Q, are in L and are mapped into Q: two of them coincide, and then  *)
(* (b - a) * u k is an integer for all k; so is FACT(CARD Q) * u k.        *)
let REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_PIGEON = prove
 (`!(s:K->bool) (L:(K->real)->bool) m (v:num->K->real)
   (Q:(K->real)->bool) (gm:(K->real)->K->real).
      (\i. &0) IN L /\
      (!x y. x IN L /\ y IN L ==> (\i. x i - y i) IN L) /\
      (!k. k < m ==> v k IN L) /\
      (!r:num->real.
          (!i. i IN s ==> sum {k | k < m} (\k. r k * v k i) = &0)
          ==> !k. k < m ==> r k = &0) /\
      FINITE Q /\
      (!x y. x IN L /\ y IN L /\ gm x = gm y ==> x = y) /\
      (!u:num->real.
          (!k. k < m ==> &0 <= u k /\ u k < &1)
          ==> gm (\i. sum {k | k < m} (\k. u k * v k i)) IN Q)
      ==> ?N. ~(N = 0) /\
              !u:num->real.
                 (\i. sum {k | k < m} (\k. u k * v k i)) IN L
                 ==> !k. k < m ==> integer(&N * u k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "vl") (CONJUNCTS_THEN2 (LABEL_TAC "ind")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (LABEL_TAC "rng"))))))) THEN
  MP_TAC(SPEC_ALL REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_CLOS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cmul") (LABEL_TAC "csum"))] THEN
  EXISTS_TAC `FACT(CARD(Q:(K->real)->bool))` THEN REWRITE_TAC[FACT_NZ] THEN
  X_GEN_TAC `u:num->real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `pt = \(j:num) (i:K). sum {k:num | k < m}
                          (\k. frac(&j * u k) * (v:num->K->real) k i)` THEN
  SUBGOAL_THEN `!j:num. (pt j:K->real) IN L` (LABEL_TAC "yl") THENL
   [GEN_TAC THEN EXPAND_TAC "pt" THEN
    SIMP_TAC[FRAC_FLOOR; REAL_SUB_RDISTRIB; SUM_SUB; FINITE_NUMSEG_LT;
      GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
    ASM_SIMP_TAC[INTEGER_CLOSED; FINITE_NUMSEG_LT; IN_ELIM_THM; FLOOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:num. (gm:(K->real)->K->real) (pt j) IN Q`
  (LABEL_TAC "yq") THENL
   [GEN_TAC THEN EXPAND_TAC "pt" THEN
    USE_THEN "rng" MATCH_MP_TAC THEN REWRITE_TAC[FLOOR_FRAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a b. a <= CARD(Q:(K->real)->bool) /\ b <= CARD Q /\ a < b /\
          (pt:num->K->real) a = pt b`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\j:num. (gm:(K->real)->K->real) (pt j)`;
                   `0..CARD(Q:(K->real)->bool)`] CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(pt:num->K->real) a = pt b` ASSUME_TAC THENL
       [USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[LT_CASES];
      REWRITE_TAC[CARD_NUMSEG] THEN DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`IMAGE (\j:num. (gm:(K->real)->K->real) (pt j))
             (0..CARD(Q:(K->real)->bool))`;
      `Q:(K->real)->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < m ==> frac(&b * (u:num->real) k) = frac(&a * u k)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\k:num. frac(&b * (u:num->real) k) - frac(&a * u k)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN SIMP_TAC[REAL_SUB_RDISTRIB; SUM_SUB;
      FINITE_NUMSEG_LT; REAL_SUB_0] THEN
    UNDISCH_TAC `(pt:num->K->real) a = pt b` THEN EXPAND_TAC "pt" THEN
    REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`CARD(Q:(K->real)->bool)`; `b - a:num`] DIVIDES_FACT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(p * q) * x:real = q * p * x`] THEN
  MATCH_MP_TAC INTEGER_MUL THEN SIMP_TAC[INTEGER_CLOSED; GSYM REAL_OF_NUM_SUB;
    LT_IMP_LE; ASSUME `(a:num) < b`] THEN
  SUBGOAL_THEN
   `(&b - &a) * (u:num->real) k = floor(&b * u k) - floor(&a * u k)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FRAC_FLOOR];
    MATCH_MP_TAC INTEGER_SUB THEN REWRITE_TAC[FLOOR]]);;

(* Together: some N > 0 makes N * u k an integer for every element sum u k *)
(* * v k of L.                                                             *)
let REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_GRID = prove
 (`!(s:K->bool) (L:(K->real)->bool) d m (v:num->K->real).
      FINITE s /\
      (\i. &0) IN L /\
      (!x y. x IN L /\ y IN L ==> (\i. x i - y i) IN L) /\
      &0 < d /\
      (!x. x IN L /\ (!i. i IN s ==> abs(x i) < d) ==> x = (\i. &0)) /\
      (!k. k < m ==> v k IN L) /\
      (!r:num->real.
          (!i. i IN s ==> sum {k | k < m} (\k. r k * v k i) = &0)
          ==> !k. k < m ==> r k = &0)
      ==> ?N. ~(N = 0) /\
              !u:num->real.
                 (\i. sum {k | k < m} (\k. u k * v k i)) IN L
                 ==> !k. k < m ==> integer(&N * u k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_GRIDFIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(K->real)->bool`
   (X_CHOOSE_THEN `gm:(K->real)->K->real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_PIGEON) THEN
  ASM_REWRITE_TAC[]);;

(* The element with the coefficients u k as inv N times the combination    *)
(* with the integers N * u k.                                              *)
let REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_SCALE = prove
 (`!N m (u:num->real) (v:num->K->real).
      ~(N = 0) /\ (!k. k < m ==> integer(&N * u k))
      ==> (\i. inv(&N) *
               sum {k | k < m}
                   (\k. real_of_int(if k < m then int_of_real(&N * u k)
                                    else &0) * v k i)) =
          (\i. sum {k | k < m} (\k. u k * v k i))`,
  ASM_SMT_TAC[SUM_EQ; REAL_OF_INT_OF_REAL; SUM_LMUL; REAL_MUL_ASSOC;
    REAL_MUL_LINV; REAL_MUL_LID]);;

(* Exchange of the two sums in a combination of combinations.              *)
let REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_REGROUP = prove
 (`!m (M:num->num->int) (y:num->int) (v:num->K->real) c i.
      c * sum {k | k < m}
              (\k. real_of_int(isum {j | j < m} (\j. M k j * y j)) *
                   v k i) =
      sum {j | j < m}
          (\j. real_of_int(y j) *
               (c * sum {k | k < m} (\k. real_of_int(M k j) * v k i)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_isum; int_mul_th; GSYM SUM_LMUL; GSYM SUM_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; SUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Discrete subgroups of the real functions on a finite set.                 *)
(* ------------------------------------------------------------------------- *)

let REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS =
  prove
   (`!(s:K->bool) (L:(K->real)->bool).
      FINITE s /\
      L SUBSET {x | !i. ~(i IN s) ==> x i = &0} /\
      (\i. &0) IN L /\
      (!x y. x IN L /\ y IN L ==> (\i. x i - y i) IN L) /\
      (?d. &0 < d /\
           !x. x IN L /\ (!i. i IN s ==> abs(x i) < d) ==> x = (\i. &0))
      ==> ?m (w:num->K->real).
            m <= CARD s /\
            (!k. k < m ==> w k IN L) /\
            (!r:num->real.
                (!i. i IN s ==> sum {k | k < m} (\k. r k * w k i) = &0)
                ==> !k. k < m ==> r k = &0) /\
            (!x. x IN L <=>
                 ?c:num->int.
                    x = (\i. sum {k | k < m}
                                 (\k. real_of_int(c k) * w k i)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sup")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
       (X_CHOOSE_THEN `d:real`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dis"))))))) THEN
    MP_TAC(ISPEC `L:(K->real)->bool`
           REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_CLOS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cmul") (LABEL_TAC "csum")) THEN
    MP_TAC(ISPECL [`s:K->bool`; `L:(K->real)->bool`]
           REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_MAXIND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `v:num->K->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "vl")
       (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "spn")))))) THEN
    SUBGOAL_THEN
     `!x:K->real.
        x IN L
        ==> ?u:num->real.
              x = (\i. sum {k | k < m} (\k. u k * (v:num->K->real) k i))`
    (LABEL_TAC "lit") THENL
     [X_GEN_TAC `x:K->real` THEN DISCH_TAC THEN
      REMOVE_THEN "spn" (MP_TAC o SPEC `x:K->real`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:num->real` THEN
      DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
      ASM_CASES_TAC `(i:K) IN s` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `!y:K->real. y IN L ==> y (i:K) = &0` ASSUME_TAC THENL
       [REMOVE_THEN "sup" (fun th -> MESON_TAC[th; ASSUME `~((i:K) IN s)`]);
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(x:K->real) IN L`)]) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_EQ_0 THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
      USE_THEN "vl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REMOVE_THEN "sup" (K ALL_TAC) THEN REMOVE_THEN "spn" (K ALL_TAC)] THEN
    MP_TAC(ISPECL [`s:K->bool`; `L:(K->real)->bool`; `d:real`; `m:num`;
                   `v:num->K->real`]
                     REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_GRID) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int"))) THEN
    REMOVE_THEN "dis" (K ALL_TAC) THEN
    ABBREV_TAC
     `lp = {z:num->int |
              (!k. ~(k < m) ==> z k = &0) /\
              (\i. inv(&N) *
                   sum {k | k < m}
                       (\k. real_of_int(z k) * (v:num->K->real) k i)) IN L}`
    THEN
    SUBGOAL_THEN
     `!z:num->int.
        z IN lp <=>
        (!k. ~(k < m) ==> z k = &0) /\
        (\i. inv(&N) *
             sum {k | k < m}
                 (\k. real_of_int(z k) * (v:num->K->real) k i)) IN L`
    (LABEL_TAC "lpm") THENL
     [EXPAND_TAC "lp" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `int_lattice {k:num | k < m} lp` ASSUME_TAC THENL
     [REWRITE_TAC[int_lattice; SUBSET; IN_ELIM_THM] THEN
      USE_THEN "lpm" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT CONJ_TAC THENL
       [SIMP_TAC[];
        ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO; SUM_0;
                        REAL_MUL_RZERO];
        MAP_EVERY X_GEN_TAC [`y:num->int`; `z:num->int`] THEN STRIP_TAC THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[INT_SUB_REFL]; ALL_TAC] THEN
        REWRITE_TAC[int_sub_th; REAL_SUB_RDISTRIB] THEN
        SIMP_TAC[SUM_SUB; FINITE_NUMSEG_LT; REAL_SUB_LDISTRIB] THEN
        USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{k:num | k < m}`; `lp:(num->int)->bool`]
      INT_LATTICE_MATRIX_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num->num->int` (LABEL_TAC "mi")) THEN
    ABBREV_TAC
     `w = \(j:num) (i:K).
            inv(&N) * sum {k:num | k < m}
                          (\k. real_of_int((M:num->num->int) k j) *
                               (v:num->K->real) k i)` THEN
    SUBGOAL_THEN `!j. j < m ==> (w:num->K->real) j IN L`
    (LABEL_TAC "wl") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`{k:num | k < m}`; `M:num->num->int`; `j:num`]
        INT_MATRIX_IMAGE_COLUMN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      USE_THEN "mi" (SUBST1_TAC o SYM) THEN
      USE_THEN "lpm" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
      AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:K->real.
        x IN L
        ==> ?c:num->int.
              x = (\i. sum {j | j < m}
                           (\j. real_of_int(c j) * (w:num->K->real) j i))`
    (LABEL_TAC "gen") THENL
     [X_GEN_TAC `x:K->real` THEN DISCH_TAC THEN
      USE_THEN "lit" (X_CHOOSE_THEN `u:num->real` SUBST_ALL_TAC o
        C MATCH_MP (ASSUME `(x:K->real) IN L`)) THEN
      USE_THEN "int" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
      MP_TAC(ISPECL [`N:num`; `m:num`; `u:num->real`; `v:num->K->real`]
        REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_SCALE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sc") THEN
      SUBGOAL_THEN
       `(\k. if k < m then int_of_real(&N * (u:num->real) k) else &0) IN
        (lp:(num->int)->bool)`
      MP_TAC THENL
       [USE_THEN "lpm" (fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
        USE_THEN "sc" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "mi" SUBST1_TAC THEN
      REWRITE_TAC[INT_MATRIX_IMAGE_IN; IN_ELIM_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:num->int` THEN
      REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(LABEL_TAC "zy") THEN
      X_GEN_TAC `i:K` THEN
      USE_THEN "sc" (fun th ->
        REWRITE_TAC[GSYM(REWRITE_RULE[FUN_EQ_THM] th)]) THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[GSYM
        REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_REGROUP] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REMOVE_THEN "zy" (MP_TAC o SPEC `k:num`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?cf:num->num->int.
        !k. k < m
            ==> (v:num->K->real) k =
                (\i. sum {j | j < m}
                         (\j. real_of_int(cf k j) * (w:num->K->real) j i))`
    (X_CHOOSE_THEN `cf:num->num->int` (LABEL_TAC "cf")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN USE_THEN "gen" MATCH_MP_TAC THEN
      USE_THEN "vl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(c:num->real) (i:K).
        sum {k | k < m} (\k. c k * (v:num->K->real) k i) =
        sum {j | j < m}
            (\j. sum {k | k < m}
                     (\k. c k * real_of_int((cf:num->num->int) k j)) *
                 (w:num->K->real) j i)`
    (LABEL_TAC "vw") THENL
     [REPEAT GEN_TAC THEN
      TRANS_TAC EQ_TRANS
       `sum {k:num | k < m}
            (\k. sum {j:num | j < m}
                     (\j. (c:num->real) k *
                          real_of_int((cf:num->num->int) k j) *
                          (w:num->K->real) j i))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        REWRITE_TAC[SUM_LMUL] THEN AP_TERM_TAC THEN
        REMOVE_THEN "cf" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o C AP_THM `i:K`) THEN REWRITE_TAC[];
        W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        REWRITE_TAC[GSYM SUM_RMUL; REAL_MUL_ASSOC]];
      REMOVE_THEN "cf" (K ALL_TAC)] THEN
    MP_TAC(ISPECL
     [`\(k:num) (j:num). real_of_int((cf:num->num->int) k j)`;
      `{j:num | j < m}`] REAL_FUNCTIONS_INDEPENDENT_SPAN) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `c:num->real` THEN DISCH_TAC THEN
      USE_THEN "ind" MATCH_MP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      USE_THEN "vw" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(j:num) < m`); REAL_MUL_LZERO]);
      DISCH_THEN(LABEL_TAC "rs")] THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `w:num->K->real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `r:num->real` THEN DISCH_TAC THEN
      REMOVE_THEN "rs" (MP_TAC o SPEC `r:num->real`) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->real` (LABEL_TAC "ra")) THEN
      SUBGOAL_THEN `!k. k < m ==> (a:num->real) k = &0` ASSUME_TAC THENL
       [USE_THEN "ind" MATCH_MP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        USE_THEN "vw" (fun th -> REWRITE_TAC[th]) THEN
        TRANS_TAC EQ_TRANS
         `sum {j:num | j < m} (\j. (r:num->real) j * (w:num->K->real) j i)`
        THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN
          REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
          USE_THEN "ra" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REMOVE_THEN "ra" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(k:num) < m`); REAL_MUL_LZERO]);
      X_GEN_TAC `x:K->real` THEN EQ_TAC THENL
       [DISCH_TAC THEN USE_THEN "gen" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
        USE_THEN "csum" (MP_TAC o SPECL
         [`{j:num | j < m}`; `\j:num. real_of_int((c:num->int) j)`;
          `w:num->K->real`]) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; INTEGER_REAL_OF_INT] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The same for a set L of any type with a coordinate map f into the real    *)
(* functions on s: the coordinate vectors of L, made zero outside s, form a  *)
(* discrete subgroup. (real^N: f x i = x$i; complex vectors: the real and    *)
(* the imaginary parts.)                                                     *)
(* ------------------------------------------------------------------------- *)

let REAL_COORDINATE_DISCRETE_SUBGROUP_INTEGER_BASIS = prove
 (`!(s:K->bool) (f:A->K->real) (L:A->bool).
        FINITE s /\
        (?z. z IN L /\ !i. i IN s ==> f z i = &0) /\
        (!x y. x IN L /\ y IN L
               ==> ?z. z IN L /\ !i. i IN s ==> f z i = f x i - f y i) /\
        (?d. &0 < d /\
             !x. x IN L /\ (!i. i IN s ==> abs(f x i) < d)
                 ==> !i. i IN s ==> f x i = &0)
        ==> ?m (w:num->A).
              m <= CARD s /\
              (!k. k < m ==> w k IN L) /\
              (!r:num->real.
                  (!i. i IN s
                       ==> sum {k | k < m} (\k. r k * f (w k) i) = &0)
                  ==> !k. k < m ==> r k = &0) /\
              (!x. x IN L
                   ==> ?c:num->int.
                          !i. i IN s
                              ==> f x i =
                                  sum {k | k < m}
                                      (\k. real_of_int(c k) * f (w k) i)) /\
              (!c:num->int.
                   ?x. x IN L /\
                       !i. i IN s
                           ==> f x i =
                               sum {k | k < m}
                                   (\k. real_of_int(c k) * f (w k) i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zero")
   (CONJUNCTS_THEN2 (LABEL_TAC "sub") (X_CHOOSE_THEN `d:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dis")))))) THEN
  ABBREV_TAC
   `nf = \(x:A) (i:K). if i IN s then (f:A->K->real) x i else &0` THEN
  MP_TAC(ISPECL [`s:K->bool`; `IMAGE (nf:A->K->real) L`]
    REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      EXPAND_TAC "nf" THEN SIMP_TAC[];
      ASM_SMT_TAC[IN_IMAGE];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      USE_THEN "sub" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "nf" THEN ASM_SMT_TAC[];
      EXISTS_TAC `d:real` THEN
      ASM_REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:A` THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `w1:num->K->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `w:num->A` (LABEL_TAC "wf") o
      REWRITE_RULE[IN_IMAGE; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
     (CONJUNCTS_THEN2 (LABEL_TAC "ind1") (LABEL_TAC "gen1")))))) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `w:num->A`] THEN
  SUBGOAL_THEN
   `!(c:num->real) (i:K).
        i IN s
        ==> sum {k | k < m} (\k. c k * (w1:num->K->real) k i) =
            sum {k | k < m} (\k. c k * (f:A->K->real) (w k) i)`
  (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
    REMOVE_THEN "wf" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN EXPAND_TAC "nf" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "gen1" (MP_TAC o SPEC `(nf:A->K->real) x`) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `i:K`) THEN
    USE_THEN "eq" (fun th -> SIMP_TAC[th; ASSUME `(i:K) IN s`]) THEN
    EXPAND_TAC "nf" THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:num->int` THEN
    USE_THEN "gen1" (MP_TAC o SPEC
     `(\i. sum {k | k < m}
               (\k. real_of_int((c:num->int) k) *
                    (w1:num->K->real) k i)):K->real`) THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [EXISTS_TAC `c:num->int` THEN REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `x:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xe") ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REMOVE_THEN "xe" (MP_TAC o C AP_THM `i:K`) THEN
    USE_THEN "eq" (fun th -> SIMP_TAC[th; ASSUME `(i:K) IN s`]) THEN
    EXPAND_TAC "nf" THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;
