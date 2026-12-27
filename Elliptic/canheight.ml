(* ========================================================================= *)
(* The Neron-Tate canonical height on E(Q) for an elliptic curve over Q in   *)
(* Weierstrass form, obtained by Tate's limit from the logarithmic naive     *)
(* height h(P) = log H(x(P)). It is a quadratic form that differs from h by  *)
(* a bounded amount, vanishes exactly at the torsion points and has only     *)
(* finitely many points below any bound.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 57 of the 67 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecqheight.ml";;
needs "Elliptic/ecmorph.ml";;

(* Limits of real sequences (reallim, --->) and log: Multivariate.           *)

needs "Multivariate/realanalysis.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_canheight_iface = !the_interface;;
let ellport_canheight_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tate's normalization of a function h on a group with h(x^2) ~ 4 h(x).     *)
(* ------------------------------------------------------------------------- *)

let tate_height = new_definition
 `tate_height (G:A group) (h:A->real) x =
        reallim sequentially (\n. h(group_pow G x (2 EXP n)) / &4 pow n)`;;

let TATE_POW_SQUARE = prove
 (`!G (x:A) n.
        x IN group_carrier G
        ==> group_pow G x (2 EXP SUC n) =
            group_mul G (group_pow G x (2 EXP n)) (group_pow G x (2 EXP n))`,
  SIMP_TAC[EXP; MULT_2; GROUP_POW_ADD]);;

let TATE_POW_SQUARE_ALT = prove
 (`!G (x:A) n.
        x IN group_carrier G
        ==> group_pow G (group_mul G x x) (2 EXP n) =
            group_pow G x (2 EXP SUC n)`,
  SIMP_TAC[GSYM GROUP_POW_2; GROUP_POW_POW; EXP]);;

let TATE_GEOM_BOUND = prove
 (`!f c. (!n. abs(f(SUC n) - f n) <= c / &4 pow SUC n)
         ==> !n k. abs(f(n + k) - f n) <=
                   c / &3 * (inv(&4 pow n) - inv(&4 pow (n + k)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; REAL_SUB_REFL; REAL_ABS_0; REAL_MUL_RZERO;
              REAL_LE_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n + k:num`) THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[real_pow; real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;

let TATE_LIMIT_BOUND = prove
 (`!f l a b. (f ---> l) sequentially /\ (!n. abs(f n - a) <= b)
             ==> abs(l - a) <= b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `abs(l - a) - b:real`) THEN
  ASM_SMT_TAC[]);;

let TATE_SEQ_DIV_POW4 = prove
 (`!d. ((\n. d / &4 pow n) ---> &0) sequentially`,
  GEN_TAC THEN REWRITE_TAC[real_div; GSYM REAL_POW_INV] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
   [GSYM(SPEC `d:real` REAL_MUL_RZERO)] THEN
  MATCH_MP_TAC REALLIM_LMUL THEN
  MATCH_MP_TAC REALLIM_POWN THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

(* Real sequences: the Cauchy criterion, the limit of a convergent           *)
(* sequence, and shifting the index.                                         *)

let TATE_REAL_CAUCHY = prove
 (`!f:num->real.
        (!e. &0 < e ==> ?N. !m n. N <= m /\ N <= n ==> abs(f m - f n) < e)
        ==> ?l. (f ---> l) sequentially`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `lift o (f:num->real)` CONVERGENT_EQ_CAUCHY) THEN
  ASM_REWRITE_TAC[cauchy; o_THM; DIST_LIFT; GE] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:real^1`) THEN EXISTS_TAC `drop l` THEN
  ASM_REWRITE_TAC[TENDSTO_REAL; LIFT_DROP]);;

let TATE_REALLIM = prove
 (`!f:num->real l.
        (f ---> l) sequentially
        ==> (f ---> reallim sequentially f) sequentially`,
  ASM_SMT_TAC[reallim]);;

let TATE_REALLIM_SUC = prove
 (`!f:num->real l.
        (f ---> l) sequentially ==> ((\n. f(SUC n)) ---> l) sequentially`,
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  MESON_TAC[ARITH_RULE `N <= n ==> N <= SUC n`]);;

let TATE_HEIGHT_STEP = prove
 (`!G (h:A->real) c x n.
        (!x. x IN group_carrier G
             ==> abs(h(group_mul G x x) - &4 * h x) <= c) /\
        x IN group_carrier G
        ==> abs(h(group_pow G x (2 EXP SUC n)) / &4 pow SUC n -
                h(group_pow G x (2 EXP n)) / &4 pow n) <= c / &4 pow SUC n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TATE_POW_SQUARE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_pow G (x:A) (2 EXP n)`) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN
  SUBGOAL_THEN `&0 < &4 pow n` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_pow] THEN SPEC_TAC(`&4 pow n`,`z:real`) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_FIELD `&0 < z ==> a / (&4 * z) - b / z = (a - &4 * b) / (&4
    * z)`; REAL_ABS_DIV; REAL_LE_DIV2_EQ;
    REAL_ARITH `&0 < z ==> abs(&4 * z) = &4 * z`;
    REAL_ARITH `&0 < z ==> &0 < &4 * z`]);;

let TATE_ABELIAN_SQUARE = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_mul G x y) (group_mul G x (group_inv G y)) =
            group_mul G x x`,
  ASM_SMT_TAC[abelian_group; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL;
    GROUP_MUL_RINV; GROUP_MUL_LID]);;

let TATE_ABELIAN_SQUARE_ALT = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_mul G x y)
                        (group_inv G (group_mul G x (group_inv G y))) =
            group_mul G y y`,
  ASM_SMT_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; abelian_group;
    TATE_ABELIAN_SQUARE]);;

let TATE_DIV_LE_LEMMA = prove
 (`!a b c d e z.
        &0 < z /\ a + b <= &2 * c + &2 * d + e
        ==> a / z + b / z <= (&2 * c / z + &2 * d / z) + e / z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a / z + b / z = (a + b) / z /\
    (&2 * c / z + &2 * d / z) + e / z = (&2 * c + &2 * d + e) / z`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ]]);;

let TATE_HEIGHT_CONVERGES = prove
 (`!G (h:A->real) c.
        (!x. x IN group_carrier G
             ==> abs(h(group_mul G x x) - &4 * h x) <= c)
        ==> !x. x IN group_carrier G
                ==> ((\n. h(group_pow G x (2 EXP n)) / &4 pow n) --->
                     tate_height G h x) sequentially /\
                    abs(tate_height G h x - h x) <= c / &3`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[tate_height] THEN
  ABBREV_TAC `f = \n. h(group_pow G (x:A) (2 EXP n)) / &4 pow n` THEN
  MP_TAC(SPEC_ALL TATE_GEOM_BOUND) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SIMP_TAC[TATE_HEIGHT_STEP]; DISCH_TAC] THEN
  SUBGOAL_THEN `!k. &0 <= c * inv(&4 pow k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_POW_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!N n. N <= n ==> abs(f n - f N) <= c / &3 * inv(&4 pow N)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LE_EXISTS]; ALL_TAC] THEN
  SUBGOAL_THEN `?l. ((f:num->real) ---> l) sequentially` ASSUME_TAC THENL
   [MATCH_MP_TAC TATE_REAL_CAUCHY THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&4`; `c / e`] REAL_ARCH_POW) THEN
    ASM_SMT_TAC[REAL_POW_LT; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `l:real`
    (ASSUME_TAC o MATCH_MP TATE_REALLIM)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TATE_LIMIT_BOUND THEN
  EXISTS_TAC `f:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `h(x:A) = (f:num->real) 0` SUBST1_TAC THENL
   [EXPAND_TAC "f" THEN
    ASM_SIMP_TAC[EXP; GROUP_POW_1; real_pow; REAL_DIV_1]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TATE_HEIGHT_DOUBLE = prove
 (`!G (h:A->real) c.
        (!x. x IN group_carrier G
             ==> abs(h(group_mul G x x) - &4 * h x) <= c)
        ==> !x. x IN group_carrier G
                ==> tate_height G h (group_mul G x x) =
                    &4 * tate_height G h x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP TATE_HEIGHT_CONVERGES) THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\n. (h:A->real)(group_pow G (group_mul G (x:A) x) (2 EXP n)) /
                  &4 pow n` THEN
  ASM_SIMP_TAC[GROUP_MUL; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TATE_REALLIM_SUC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPEC `&4` o MATCH_MP REALLIM_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[TATE_POW_SQUARE_ALT; real_pow] THEN
  CONV_TAC REAL_FIELD);;

let TATE_HEIGHT_PARALLELOGRAM = prove
 (`!G (h:A->real) c d.
        abelian_group G /\
        (!x. x IN group_carrier G
             ==> abs(h(group_mul G x x) - &4 * h x) <= c) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> h(group_mul G x y) + h(group_mul G x (group_inv G y)) <=
                   &2 * h x + &2 * h y + d)
        ==> !x y. x IN group_carrier G /\ y IN group_carrier G
                  ==> tate_height G h (group_mul G x y) +
                      tate_height G h (group_mul G x (group_inv G y)) =
                      &2 * tate_height G h x + &2 * tate_height G h y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TATE_HEIGHT_DOUBLE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TATE_HEIGHT_CONVERGES) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> tate_height G h (group_mul G x y) +
              tate_height G h (group_mul G x (group_inv G y)) <=
              &2 * tate_height G h x + &2 * tate_height G h (y:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b + &0 ==> a <= b`) THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
    MAP_EVERY EXISTS_TAC
     [`\n. (h:A->real)(group_pow G (group_mul G x y) (2 EXP n)) /
           &4 pow n +
           h(group_pow G (group_mul G x (group_inv G y)) (2 EXP n)) /
           &4 pow n`;
      `\n. (&2 * (h:A->real)(group_pow G x (2 EXP n)) / &4 pow n +
            &2 * h(group_pow G (y:A) (2 EXP n)) / &4 pow n) +
           d / &4 pow n`] THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_ADD THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      MATCH_MP_TAC REALLIM_ADD THEN ASM_SIMP_TAC[TATE_SEQ_DIV_POW4;
        REALLIM_ADD; REALLIM_MUL; REALLIM_CONST];
      EXISTS_TAC `0` THEN ASM_SMT_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV;
        GROUP_INV_POW; TATE_DIV_LE_LEMMA; GROUP_POW; REAL_POW_LT]];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_MUL; GROUP_INV; TATE_ABELIAN_SQUARE;
    TATE_ABELIAN_SQUARE_ALT]);;

(* ------------------------------------------------------------------------- *)
(* A real function on an abelian group satisfying the parallelogram law      *)
(* vanishes at the identity, is even, satisfies q(x^n) = n^2 q(x) and has a  *)
(* biadditive associated pairing q(x + y) - q(x) - q(y).                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_PARALLELOGRAM_QUADRATIC = prove
 (`!G (q:A->real).
        abelian_group G /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> q(group_mul G x y) + q(group_mul G x (group_inv G y)) =
                   &2 * q x + &2 * q y)
        ==> q(group_id G) = &0 /\
            (!x. x IN group_carrier G ==> q(group_inv G x) = q x) /\
            (!x n. x IN group_carrier G
                   ==> q(group_pow G x n) = &n pow 2 * q x) /\
            (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                     z IN group_carrier G
                     ==> q(group_mul G (group_mul G x y) z) -
                         q(group_mul G x y) - q z =
                         (q(group_mul G x z) - q x - q z) +
                         (q(group_mul G y z) - q y - q z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q:A->real)(group_id G) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> (q:A->real)(group_inv G x) = q x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_INV];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `!n. (q:A->real)(group_pow G x n) = &n pow 2 * q x /\
          q(group_pow G x (SUC n)) = &(SUC n) pow 2 * q x`
     (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL
     [ASM_SMT_TAC[group_pow; GROUP_MUL_RID];
      ASM_REWRITE_TAC[]] THEN
    ASM_SMT_TAC[group_pow; abelian_group; GROUP_POW; GROUP_INV_MUL; GROUP_INV;
      GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID];
    ASM_SMT_TAC[ABELIAN_GROUP_MUL_AC; GROUP_MUL; GROUP_INV; GROUP_INV_MUL;
      GROUP_INV_INV]]);;

(* ------------------------------------------------------------------------- *)
(* Consequences for Tate's limit of a height with the parallelogram bound.   *)
(* ------------------------------------------------------------------------- *)

let TATE_HEIGHT_QUADRATIC = prove
 (`!G (h:A->real) c d.
        abelian_group G /\
        (!x. x IN group_carrier G
             ==> abs(h(group_mul G x x) - &4 * h x) <= c) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> h(group_mul G x y) + h(group_mul G x (group_inv G y)) <=
                   &2 * h x + &2 * h y + d)
        ==> tate_height G h (group_id G) = &0 /\
            (!x. x IN group_carrier G
                 ==> tate_height G h (group_inv G x) = tate_height G h x) /\
            (!x n. x IN group_carrier G
                   ==> tate_height G h (group_pow G x n) =
                       &n pow 2 * tate_height G h x) /\
            (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                     z IN group_carrier G
                     ==> tate_height G h (group_mul G (group_mul G x y) z) -
                         tate_height G h (group_mul G x y) -
                         tate_height G h z =
                         (tate_height G h (group_mul G x z) -
                          tate_height G h x - tate_height G h z) +
                         (tate_height G h (group_mul G y z) -
                          tate_height G h y - tate_height G h z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_PARALLELOGRAM_QUADRATIC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TATE_HEIGHT_PARALLELOGRAM THEN
  MAP_EVERY EXISTS_TAC [`c:real`; `d:real`] THEN ASM_REWRITE_TAC[]);;

let TATE_HEIGHT_POS = prove
 (`!G (h:A->real) c.
        (!x. x IN group_carrier G
             ==> abs(h(group_mul G x x) - &4 * h x) <= c) /\
        (!x. x IN group_carrier G ==> &0 <= h x)
        ==> !x. x IN group_carrier G ==> &0 <= tate_height G h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\n:num. &0`;
    `\n. (h:A->real)(group_pow G x (2 EXP n)) / &4 pow n`] THEN
  REWRITE_TAC[REALLIM_CONST; TRIVIAL_LIMIT_SEQUENTIALLY;
              EVENTUALLY_SEQUENTIALLY] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o MATCH_MP TATE_HEIGHT_CONVERGES) THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `0` THEN ASM_SMT_TAC[REAL_LE_DIV; GROUP_POW; REAL_POW_LE]]);;

let TATE_HEIGHT_FINITE = prove
 (`!G (h:A->real) c.
        (!x. x IN group_carrier G
             ==> abs(h(group_mul G x x) - &4 * h x) <= c) /\
        (!B. FINITE {x | x IN group_carrier G /\ h x <= B})
        ==> !B. FINITE {x | x IN group_carrier G /\ tate_height G h x <= B}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `B:real` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `B + c / &3`) THEN
  ASM_SMT_TAC[FINITE_SUBSET; TATE_HEIGHT_CONVERGES]);;

let TATE_HEIGHT_EQ_0 = prove
 (`!G (h:A->real) c d.
        abelian_group G /\
        (!x. x IN group_carrier G
             ==> abs(h(group_mul G x x) - &4 * h x) <= c) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> h(group_mul G x y) + h(group_mul G x (group_inv G y)) <=
                   &2 * h x + &2 * h y + d) /\
        (!B. FINITE {x | x IN group_carrier G /\ h x <= B})
        ==> !x. x IN group_carrier G
                ==> (tate_height G h x = &0 <=>
                     ?n. ~(n = 0) /\ group_pow G x n = group_id G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TATE_HEIGHT_QUADRATIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(?n. ~(n = 0) /\ group_pow G x n = group_id G) <=>
    ~(group_element_order G (x:A) = 0)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0] THEN MESON_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `!m n. group_pow G (x:A) m = group_pow G x n ==> m = n`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_EQ] THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (IMAGE (group_pow G (x:A)) (:num))` MP_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{y:A | y IN group_carrier G /\ h y <= c / &3}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
      X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[GROUP_POW] THEN
      FIRST_ASSUM(MP_TAC o SPEC `group_pow G (x:A) n` o
        MATCH_MP TATE_HEIGHT_CONVERGES) THEN
      ASM_SMT_TAC[GROUP_POW];
      ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ; INFINITE; num_INFINITE]];
    ASM_SMT_TAC[GROUP_POW_ELEMENT_ORDER; REAL_ENTIRE; REAL_POW_EQ_0]]);;

let GROUP_HOMOMORPHISM_HEIGHT_BOUNDS = prove
 (`!G G' (f:A->B) (h:A->real) (h':B->real) c d e.
        group_homomorphism(G,G') f /\
        (!x. x IN group_carrier G ==> abs(h'(f x) - h x) <= e) /\
        (!x. x IN group_carrier G'
             ==> abs(h'(group_mul G' x x) - &4 * h' x) <= c) /\
        (!x y. x IN group_carrier G' /\ y IN group_carrier G'
               ==> h'(group_mul G' x y) + h'(group_mul G' x (group_inv G' y))
                   <= &2 * h' x + &2 * h' y + d)
        ==> (!x. x IN group_carrier G
                 ==> abs(h(group_mul G x x) - &4 * h x) <= c + &5 * e) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> h(group_mul G x y) + h(group_mul G x (group_inv G y))
                       <= &2 * h x + &2 * h y + d + &6 * e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Upper bounds for the naive height on an integral model: the duplication   *)
(* bound H(2P) <= d H(P)^4 and H(P + Q) H(P - Q) <= C H(P)^2 H(Q)^2.         *)
(* ------------------------------------------------------------------------- *)

let INT_MAX2_BOUND_LEMMA = prove
 (`!u v c1 c2 X:int.
        abs u <= c1 * X /\ abs v <= c2 * X /\
        &0 <= c1 /\ &0 <= c2 /\ &0 <= X
        ==> max (abs u) (abs v) <= (c1 + c2) * X`,
  ASM_SMT_TAC[]);;

let EC_DUPLICATION_INT_UPPER = prove
 (`!a1 a2 a3 a4 a6:int.
        ?c. &0 <= c /\
            !p q. ~(q = &0)
                  ==> max (abs(ec_phi2(integer_ring,a1,a2,a3,a4,a6) (p,q)))
                          (abs(ec_psi2(integer_ring,a1,a2,a3,a4,a6) (p,q))) <=
                      c * max (abs p) (abs q) pow 4`,
  let mtm = `max (abs p) (abs q):int` in
  let bound t =
    let th = (REWRITE_CONV[ec_phi2; ec_psi2] THENC INTEGER_RING_OPS_CONV) t in
    let b,pos = INT_FORM_BOUNDS [`p:int`; `q:int`] [] mtm `&1:int`
                  (rhs(concl th)) in
    let b' = CONV_RULE(RAND_CONV(RAND_CONV
               (REWRITE_CONV[INT_POW; INT_MUL_RID])))
              (PROVE_HYP (SPEC `&1:int` INT_LE_REFL) b) in
    GEN_REWRITE_RULE (LAND_CONV o RAND_CONV) [SYM th] b',pos in
  let bs = map bound
   [`ec_phi2(integer_ring,a1,a2,a3,a4,a6) (p,q)`;
    `ec_psi2(integer_ring,a1,a2,a3,a4,a6) (p,q)`] in
  let cs = map (fun (b,_) -> lhand(rand(concl b))) bs in
  REPEAT GEN_TAC THEN
  EXISTS_TAC (end_itlist (fun x y -> mk_binop `(+):int->int->int` x y) cs) THEN
  CONJ_TAC THENL
   [MATCH_ACCEPT_TAC(end_itlist (fun a b -> MATCH_MP INT_LE_ADD (CONJ a b))
                      (map snd bs));
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs p <= max (abs p) (abs q) /\ abs q <= max (abs p) (abs q) /\
                &1 <= max (abs p) (abs (q:int))`
  STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INT_MAX2_BOUND_LEMMA THEN
  REWRITE_TAC(map fst bs @ map snd bs) THEN
  MATCH_MP_TAC INT_POW_LE THEN ASM_INT_ARITH_TAC);;

let EC_DOUBLE_X_FORMS = prove
 (`!a1 a2 a3 a4 a6:int p q y x3 y3.
        ~(q = &0) /\
        ec_curve(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                 real_of_int a4,real_of_int a6)
                (SOME(real_of_int p / real_of_int q,y)) /\
        ec_add(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
               real_of_int a4,real_of_int a6)
              (SOME(real_of_int p / real_of_int q,y))
              (SOME(real_of_int p / real_of_int q,y)) = SOME(x3,y3)
        ==> ~(ec_psi2(integer_ring,a1,a2,a3,a4,a6) (p,q) = &0) /\
            x3 = real_of_int(ec_phi2(integer_ring,a1,a2,a3,a4,a6) (p,q)) /
                 real_of_int(ec_psi2(integer_ring,a1,a2,a3,a4,a6) (p,q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int q = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `rational_field`; `real_of_int`;
                 `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`;
                 `p:int`; `q:int`; `p:int`; `q:int`]
    EC_KUMMER_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_REAL_OF_INT; INTEGER_RING; IN_UNIV] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                 `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                 `real_of_int p / real_of_int q`; `&1:real`;
                 `&0:real`; `&1:real`; `&0:real`; `&1:real`;
                 `real_of_int q`; `real_of_int q`]
    EC_FORMS_HOMOGENEOUS) THEN
  ASM_SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT; RATIONAL_NUM;
    RATIONAL_EC_CURVE; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
    REAL_DIV_LMUL; REAL_MUL_RID] THEN STRIP_TAC THEN
  ABBREV_TAC `u = ec_phi2(integer_ring,a1,a2,a3,a4,a6) (p,q)` THEN
  ABBREV_TAC `v = ec_psi2(integer_ring,a1,a2,a3,a4,a6) (p,q)` THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                 `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                 `real_of_int p / real_of_int q`; `y:real`]
    EC_PSI2_SQUARE) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT;
    RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(&2 * y + real_of_int a1 * real_of_int p / real_of_int q +
      real_of_int a3 = &0)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ec_add(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
             real_of_int a4,real_of_int a6)
            (SOME(real_of_int p / real_of_int q,y))
            (SOME(real_of_int p / real_of_int q,y)) = SOME(x3,y3)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(MESON[option_DISTINCT]
     `z = NONE ==> ~(z = SOME(x3:real,y3:real))`) THEN
    REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                 `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                 `real_of_int p / real_of_int q`; `y:real`;
                 `x3:real`; `y3:real`] EC_DUPLICATION_IDENTITY) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
    RATIONAL_REAL_OF_INT; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(v:int = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_ENTIRE; REAL_POW_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_FIELD
   `!x a b c:real. ~(c = &0) /\ ~(b = &0) /\ x * b = a
                   ==> x = (c * a) / (c * b)`) THEN
  ASM_REWRITE_TAC[REAL_POW_EQ_0]);;

let EC_QHEIGHT_DOUBLE_UPPER = prove
 (`!a1 a2 a3 a4 a6:int.
        ?d. 1 <= d /\
            !P. ec_curve(rational_field,real_of_int a1,real_of_int a2,
                         real_of_int a3,real_of_int a4,real_of_int a6) P
                ==> ec_qheight(ec_add(rational_field,real_of_int a1,
                                      real_of_int a2,real_of_int a3,
                                      real_of_int a4,real_of_int a6) P P)
                    <= d * ec_qheight P EXP 4`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC
   (SPEC_ALL EC_DUPLICATION_INT_UPPER) THEN
  EXISTS_TAC `num_of_int c + 1` THEN REWRITE_TAC[ARITH_RULE `1 <= n + 1`;
    FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_add; ec_qheight] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `rational x` ASSUME_TAC THENL
   [ASM_MESON_TAC[RATIONAL_EC_CURVE]; ALL_TAC] THEN
  MP_TAC(SPEC `x:real` RAT_HEIGHT_LOWEST_TERMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)))) THEN
  REWRITE_TAC[ec_qheight] THEN
  SUBGOAL_THEN `1 <= rat_height(real_of_int p / real_of_int q) EXP 4`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0; RAT_HEIGHT_POS];
    ALL_TAC] THEN
  MP_TAC(ISPEC `ec_add(rational_field,real_of_int a1,real_of_int a2,
                       real_of_int a3,real_of_int a4,real_of_int a6)
                      (SOME(real_of_int p / real_of_int q,y))
                      (SOME(real_of_int p / real_of_int q,y))`
         (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  ASM_SMT_TAC[ec_qheight; EC_DOUBLE_X_FORMS;
    INT_OF_NUM_MUL; INT_OF_NUM_POW; RAT_HEIGHT_LE; RAT_HEIGHT_COPRIME]);;

let EC_QHEIGHT_NEG = prove
 (`!a1 a2 a3 a4 a6 P.
        ec_qheight(ec_neg(rational_field,a1,a2,a3,a4,a6) P) = ec_qheight P`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; ec_qheight]);;

let EC_QHEIGHT_PARALLELOGRAM_UPPER = prove
 (`!a1 a2 a3 a4 a6:int.
        ?C. 1 <= C /\
            !P Q. ec_curve(rational_field,real_of_int a1,real_of_int a2,
                           real_of_int a3,real_of_int a4,real_of_int a6) P /\
                  ec_curve(rational_field,real_of_int a1,real_of_int a2,
                           real_of_int a3,real_of_int a4,real_of_int a6) Q
                  ==> ec_qheight(ec_add(rational_field,real_of_int a1,
                                   real_of_int a2,real_of_int a3,
                                   real_of_int a4,real_of_int a6) P Q) *
                      ec_qheight(ec_add(rational_field,real_of_int a1,
                                   real_of_int a2,real_of_int a3,
                                   real_of_int a4,real_of_int a6) P
                                 (ec_neg(rational_field,real_of_int a1,
                                   real_of_int a2,real_of_int a3,
                                   real_of_int a4,real_of_int a6) Q)) <=
                      C * ec_qheight P EXP 2 * ec_qheight Q EXP 2`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_TAC `K:num`
   (SPEC_ALL EC_QHEIGHT_KUMMER) THEN
  X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC
   (SPEC_ALL EC_QHEIGHT_DOUBLE_UPPER) THEN
  EXISTS_TAC `K + d + 1` THEN REWRITE_TAC[ARITH_RULE `1 <= K + d + 1`] THEN
  SUBGOAL_THEN `!h. h EXP 2 <= (K + d + 1) * h EXP 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; CONJUNCT1 ec_add;
    CONJUNCT1(CONJUNCT2 ec_add); CONJUNCT1 ec_neg; EC_QHEIGHT_NEG; ec_qheight;
    GSYM EXP_2; ARITH_RULE `1 EXP 2 = 1`; MULT_CLAUSES;
    ARITH_RULE `1 <= K + d + 1`] THEN
  MAP_EVERY X_GEN_TAC [`x1:real`; `y1:real`; `x2:real`; `y2:real`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `x1:real = x2` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`rational_field`; `real_of_int a1`; `real_of_int a2`;
                   `real_of_int a3`; `real_of_int a4`; `real_of_int a6`;
                   `x1:real`; `y1:real`; `y2:real`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_RATIONAL_FIELD;
                 IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[EC_ADD_NEG; IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT;
        ec_qheight; MULT_CLAUSES] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x1:real,y1:real)`) THEN
      ASM_REWRITE_TAC[ec_qheight] THEN
      ASM_SMT_TAC[];
      SUBGOAL_THEN
       `ec_add(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
               real_of_int a4,real_of_int a6) (SOME(x1,y1)) (SOME(x1,y2)) =
        NONE /\
        ec_neg(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
               real_of_int a4,real_of_int a6) (SOME(x1,y2)) = SOME(x1,y1)`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[EC_ADD_EQ_NONE; ec_neg; option_INJ; PAIR_EQ] THEN
        POP_ASSUM MP_TAC THEN REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ec_qheight; MULT_CLAUSES] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x1:real,y1:real)`) THEN
      ASM_REWRITE_TAC[ec_qheight] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `ec_add(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
           real_of_int a4,real_of_int a6) (SOME(x1,y1)) (SOME(x2,y2))`
   (cases "option")) THEN
  ASM_REWRITE_TAC[EC_ADD_EQ_NONE; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:real` (X_CHOOSE_TAC `y3:real`)) THEN
  MP_TAC(ISPEC
   `ec_add(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
           real_of_int a4,real_of_int a6) (SOME(x1,y1))
          (ec_neg(rational_field,real_of_int a1,real_of_int a2,
                  real_of_int a3,real_of_int a4,real_of_int a6)
                 (SOME(x2,y2)))`
   (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC
   (X_CHOOSE_THEN `x4:real` (X_CHOOSE_TAC `y4:real`))) THENL
   [ASM_REWRITE_TAC[ec_neg; EC_ADD_EQ_NONE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x1:real`; `y1:real`; `x2:real`; `y2:real`;
    `x3:real`; `y3:real`; `x4:real`; `y4:real`]) THEN
  ASM_SMT_TAC[ec_qheight]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic naive height h(P) = log H(x(P)), with h(O) = 0.           *)
(* ------------------------------------------------------------------------- *)

let ec_logheight = new_definition
 `ec_logheight P = log(&(ec_qheight P))`;;

let LOG_NUM_POS = prove
 (`!n. 1 <= n ==> &0 <= log(&n)`,
  SIMP_TAC[LOG_POS; REAL_OF_NUM_LE]);;

let LOG_NUM_MONO = prove
 (`!m n. 1 <= m /\ m <= n ==> log(&m) <= log(&n)`,
  ASM_SMT_TAC[LOG_MONO_LE]);;

let LOG_NUM_MUL = prove
 (`!m n. 1 <= m /\ 1 <= n ==> log(&(m * n)) = log(&m) + log(&n)`,
  ASM_SMT_TAC[REAL_OF_NUM_MUL; LOG_MUL]);;

let LOG_NUM_EXP = prove
 (`!m k. 1 <= m ==> log(&(m EXP k)) = &k * log(&m)`,
  ASM_SMT_TAC[REAL_OF_NUM_POW; LOG_POW]);;

let ONE_LE_MULT = prove
 (`!m n. 1 <= m * n <=> 1 <= m /\ 1 <= n`,
  REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0; DE_MORGAN_THM]);;

let EC_LOGHEIGHT_POS = prove
 (`!a1 a2 a3 a4 a6 P.
        ec_curve(rational_field,a1,a2,a3,a4,a6) P ==> &0 <= ec_logheight P`,
  ASM_SMT_TAC[ec_logheight; LOG_NUM_POS; EC_QHEIGHT_POS]);;

let EC_LOGHEIGHT_FINITE = prove
 (`!a1 a2 a3 a4 a6 B.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> FINITE {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                        ec_logheight P <= B}`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `N:num` (SPEC `exp B` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                   ec_qheight P <= N}` THEN
  ASM_SIMP_TAC[EC_QHEIGHT_FINITE; SUBSET; IN_ELIM_THM; ec_logheight] THEN
  X_GEN_TAC `P:(real#real)option` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  TRANS_TAC REAL_LE_TRANS `exp B` THEN ASM_SMT_TAC[REAL_EXP_MONO_LE; EXP_LOG;
    EC_QHEIGHT_POS]);;

let EC_QHEIGHT_DOUBLE_LOWER = prove
 (`!a1 a2 a3 a4 a6:int.
        ~(ec_disc(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                  real_of_int a4,real_of_int a6) = &0)
        ==> ?d. 1 <= d /\
                !P. ec_curve(rational_field,real_of_int a1,real_of_int a2,
                             real_of_int a3,real_of_int a4,real_of_int a6) P
                    ==> ec_qheight P EXP 4 <=
                        d * ec_qheight(ec_add(rational_field,real_of_int a1,
                                              real_of_int a2,real_of_int a3,
                                              real_of_int a4,real_of_int a6)
                                             P P)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d:num` o MATCH_MP EC_QHEIGHT_DOUBLE) THEN
  EXISTS_TAC `d + 1` THEN REWRITE_TAC[ARITH_RULE `1 <= d + 1`;
    FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_add; ec_qheight; EXP_ONE] THEN ARITH_TAC;
    ASM_SMT_TAC[ec_qheight]]);;

let EC_LOGHEIGHT_DOUBLE_INTEGRAL = prove
 (`!a1 a2 a3 a4 a6:int.
        ~(ec_disc(rational_field,real_of_int a1,real_of_int a2,real_of_int a3,
                  real_of_int a4,real_of_int a6) = &0)
        ==> ?c. !P. ec_curve(rational_field,real_of_int a1,real_of_int a2,
                             real_of_int a3,real_of_int a4,real_of_int a6) P
                    ==> abs(ec_logheight(ec_add(rational_field,real_of_int a1,
                                                real_of_int a2,real_of_int a3,
                                                real_of_int a4,real_of_int a6)
                                               P P) -
                            &4 * ec_logheight P) <= c`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d1:num` STRIP_ASSUME_TAC o
    MATCH_MP EC_QHEIGHT_DOUBLE_LOWER) THEN
  X_CHOOSE_THEN `d2:num` STRIP_ASSUME_TAC
   (SPEC_ALL EC_QHEIGHT_DOUBLE_UPPER) THEN
  EXISTS_TAC `log(&d1) + log(&d2)` THEN
  X_GEN_TAC `P:(real#real)option` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `1 <= ec_qheight P /\
    1 <= ec_qheight(ec_add(rational_field,real_of_int a1,real_of_int a2,
                           real_of_int a3,real_of_int a4,real_of_int a6) P P)`
  MP_TAC THENL
   [ASM_SMT_TAC[EC_QHEIGHT_POS; EC_CURVE_ADD; FIELD_RATIONAL_FIELD;
      IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `P:(real#real)option`)) THEN
  ASM_REWRITE_TAC[ec_logheight] THEN
  SPEC_TAC(`ec_qheight(ec_add(rational_field,real_of_int a1,real_of_int a2,
                              real_of_int a3,real_of_int a4,real_of_int a6)
                             P P)`,`H2:num`) THEN
  SPEC_TAC(`ec_qheight P`,`H:num`) THEN REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`H2:num`; `d2 * H EXP 4`] LOG_NUM_MONO) THEN
  MP_TAC(SPECL [`H EXP 4`; `(d1:num) * H2`] LOG_NUM_MONO) THEN
  ASM_SMT_TAC[LOG_NUM_MUL; LOG_NUM_EXP; ONE_LE_MULT; LOG_NUM_POS]);;

let EC_LOGHEIGHT_PARALLELOGRAM_INTEGRAL = prove
 (`!a1 a2 a3 a4 a6:int.
        ?d. !P Q. ec_curve(rational_field,real_of_int a1,real_of_int a2,
                           real_of_int a3,real_of_int a4,real_of_int a6) P /\
                  ec_curve(rational_field,real_of_int a1,real_of_int a2,
                           real_of_int a3,real_of_int a4,real_of_int a6) Q
                  ==> ec_logheight(ec_add(rational_field,real_of_int a1,
                                   real_of_int a2,real_of_int a3,
                                   real_of_int a4,real_of_int a6) P Q) +
                      ec_logheight(ec_add(rational_field,real_of_int a1,
                                   real_of_int a2,real_of_int a3,
                                   real_of_int a4,real_of_int a6) P
                                 (ec_neg(rational_field,real_of_int a1,
                                   real_of_int a2,real_of_int a3,
                                   real_of_int a4,real_of_int a6) Q)) <=
                      &2 * ec_logheight P + &2 * ec_logheight Q + d`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `C:num` STRIP_ASSUME_TAC
   (SPEC_ALL EC_QHEIGHT_PARALLELOGRAM_UPPER) THEN
  EXISTS_TAC `log(&C)` THEN
  ASM_SMT_TAC[EC_QHEIGHT_POS; EC_CURVE_ADD; EC_CURVE_NEG; FIELD_RATIONAL_FIELD;
    IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT; ec_logheight; LOG_NUM_MONO;
    LOG_NUM_MUL; LOG_NUM_EXP; ONE_LE_MULT]);;

(* ------------------------------------------------------------------------- *)
(* Change of Weierstrass coordinates changes h by a bounded amount, and      *)
(* every curve over Q is isomorphic to an integral model. Hence the two      *)
(* basic estimates hold on any curve over Q.                                 *)
(* ------------------------------------------------------------------------- *)

let RAT_HEIGHT_AFFINE = prove
 (`!a b. rational a /\ rational b
         ==> ?K. 1 <= K /\
                 !x. rational x ==> rat_height(a * x + b) <= K * rat_height x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(EQ_MP (SPEC `b:real` RATIONAL_INT_FRAC) (ASSUME `rational b`)) THEN
  MP_TAC(EQ_MP (SPEC `a:real` RATIONAL_INT_FRAC) (ASSUME `rational a`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:int` (X_CHOOSE_THEN `a2:int`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:int` (X_CHOOSE_THEN `b2:int`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  EXISTS_TAC `num_of_int(abs(a1 * b2) + abs(b1 * a2) + abs(a2 * b2)) + 1` THEN
  REWRITE_TAC[ARITH_RULE `1 <= n + 1`] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RAT_HEIGHT_WORKS) THEN
  SPEC_TAC(`rat_height x`,`H:num`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
      STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `(real_of_int a1 / real_of_int a2) * (real_of_int p / real_of_int q) +
    real_of_int b1 / real_of_int b2 =
    real_of_int((a1 * b2) * p + (b1 * a2) * q) / real_of_int((a2 * b2) * q)`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_add_th; int_mul_th] THEN
    SUBGOAL_THEN
     `~(real_of_int a2 = &0) /\ ~(real_of_int b2 = &0) /\
      ~(real_of_int q = &0)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(a1 * b2) * p + (b1 * a2) * q:int`; `(a2 * b2) * q:int`]
    RAT_HEIGHT_LE) THEN
  ASM_SIMP_TAC[INT_ENTIRE; GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL;
    GSYM INT_OF_NUM_ADD; INT_OF_NUM_OF_INT;
    INT_ARITH `&0 <= abs x + abs y + abs z:int`] THEN
  MATCH_MP_TAC(INT_ARITH `y <= z ==> x <= y ==> x <= z:int`) THEN
  REWRITE_TAC[INT_ADD_RDISTRIB; INT_MUL_LID] THEN
  MATCH_MP_TAC(INT_ARITH
   `abs x <= u + v /\ abs y <= w /\ &0 <= u /\ &0 <= v /\ &0 <= w /\ &0 <= h
    ==> max (abs x) (abs y) <= (u + v + w) + h:int`) THEN
  REWRITE_TAC[INT_POS] THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_ABS_POS; INT_POS] THEN
      NO_TAC) THEN
  TRY(MATCH_MP_TAC(INT_ARITH
       `abs x <= u /\ abs y <= v ==> abs(x + y) <= u + v:int`)) THEN
  REWRITE_TAC[INT_ABS_MUL] THEN ASM_SMT_TAC[INT_LE_LMUL; INT_LE_MUL]);;

let EC_LOGHEIGHT_COV = prove
 (`!a1 a2 a3 a4 a6 u r s t.
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0)
        ==> ?e. !P. ec_curve(rational_field,a1,a2,a3,a4,a6) P
                    ==> abs(ec_logheight
                             (ec_cov_point rational_field (u,r,s,t) P) -
                            ec_logheight P) <= e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`inv(u pow 2)`; `--(r / u pow 2)`] RAT_HEIGHT_AFFINE) THEN
  MP_TAC(ISPECL [`u pow 2`; `r:real`] RAT_HEIGHT_AFFINE) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_THEN `K2:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `K1:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `log(&K1) + log(&K2)` THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LOG_NUM_POS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATIONAL_EC_CURVE) THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
               ec_logheight; ec_qheight] THEN
  SUBGOAL_THEN
   `rational((x - r) / u pow 2) /\
    inv(u pow 2) * x + --(r / u pow 2) = (x - r) / u pow 2 /\
    u pow 2 * ((x - r) / u pow 2) + r = x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
    UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x - r) / u pow 2`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `x:real` RAT_HEIGHT_POS) THEN
  MP_TAC(SPEC `(x - r) / u pow 2` RAT_HEIGHT_POS) THEN
  ASM_SMT_TAC[LOG_NUM_MONO; LOG_NUM_MUL; LOG_NUM_POS]);;

let EC_INTEGRAL_MODEL = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> ?u b1 b2 b3 b4 b6.
                rational u /\ ~(u = &0) /\
                ec_cov(rational_field,a1,a2,a3,a4,a6) (u,&0,&0,&0) =
                (rational_field,real_of_int b1,real_of_int b2,real_of_int b3,
                 real_of_int b4,real_of_int b6)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(EQ_MP (SPEC t RATIONAL_INT_FRAC)
                                   (ASSUME(mk_comb(`rational`,t)))))
   [`a6:real`; `a4:real`; `a3:real`; `a2:real`; `a1:real`] THEN
  MAP_EVERY (fun (p,q) ->
    DISCH_THEN(X_CHOOSE_THEN p (X_CHOOSE_THEN q
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
   [`p1:int`,`q1:int`; `p2:int`,`q2:int`; `p3:int`,`q3:int`;
    `p4:int`,`q4:int`; `p6:int`,`q6:int`] THEN
  ABBREV_TAC `D:int = q1 * q2 * q3 * q4 * q6` THEN
  EXISTS_TAC `inv(real_of_int D)` THEN
  MAP_EVERY EXISTS_TAC
   [`p1 * q2 * q3 * q4 * q6:int`;
    `(p2:int) * (q1 * q3 * q4 * q6) * D`;
    `(p3:int) * (q1 * q2 * q4 * q6) * D pow 2`;
    `(p4:int) * (q1 * q2 * q3 * q6) * D pow 3`;
    `(p6:int) * (q1 * q2 * q3 * q4) * D pow 5`] THEN
  SUBGOAL_THEN
   `~(real_of_int q1 = &0) /\ ~(real_of_int q2 = &0) /\
    ~(real_of_int q3 = &0) /\ ~(real_of_int q4 = &0) /\
    ~(real_of_int q6 = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int D = &0)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_REWRITE_TAC[int_mul_th; REAL_ENTIRE]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INV_EQ_0; RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
  MP_TAC(ISPECL
   [`rational_field`; `real_of_int p1 / real_of_int q1`;
    `real_of_int p2 / real_of_int q2`; `real_of_int p3 / real_of_int q3`;
    `real_of_int p4 / real_of_int q4`; `real_of_int p6 / real_of_int q6`;
    `inv(real_of_int D)`] EC_COV_SCALE) THEN
  ASM_SIMP_TAC[CONJUNCT1 RATIONAL_FIELD_CLAUSES; FIELD_RATIONAL_FIELD;
    IN_RATIONAL_FIELD; RATIONAL_CLOSED; RATIONAL_REAL_OF_INT;
    REAL_INV_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
    RATIONAL_REAL_OF_INT; PAIR_EQ; int_mul_th; int_pow_th] THEN
  SUBGOAL_THEN `real_of_int D = real_of_int q1 * real_of_int q2 *
                real_of_int q3 * real_of_int q4 * real_of_int q6`
  SUBST1_TAC THENL [EXPAND_TAC "D" THEN REWRITE_TAC[int_mul_th]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && type_of(rand(rand(concl th))) = `:real`))) THEN
  CONV_TAC REAL_FIELD);;

let EC_LOGHEIGHT_BOUNDS = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (?c. !P. ec_curve(rational_field,a1,a2,a3,a4,a6) P
                     ==> abs(ec_logheight
                              (ec_add(rational_field,a1,a2,a3,a4,a6) P P) -
                             &4 * ec_logheight P) <= c) /\
            (?d. !P Q. ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                       ec_curve(rational_field,a1,a2,a3,a4,a6) Q
                       ==> ec_logheight
                            (ec_add(rational_field,a1,a2,a3,a4,a6) P Q) +
                           ec_logheight
                            (ec_add(rational_field,a1,a2,a3,a4,a6) P
                              (ec_neg(rational_field,a1,a2,a3,a4,a6) Q)) <=
                           &2 * ec_logheight P + &2 * ec_logheight Q + d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `u:real`; `&0`; `&0`; `&0`]
    EC_COV_GROUP_ISOMORPHISM) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `u:real`; `&0`; `&0`; `&0`]
    EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
                  CONJUNCT1 RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD; RATIONAL_CLOSED] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc(rational_field,real_of_int b1,real_of_int b2,real_of_int b3,
              real_of_int b4,real_of_int b6) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_POW_EQ_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c:real` o
    MATCH_MP EC_LOGHEIGHT_DOUBLE_INTEGRAL) THEN
  X_CHOOSE_TAC `d:real`
   (SPECL [`b1:int`; `b2:int`; `b3:int`; `b4:int`; `b6:int`]
     EC_LOGHEIGHT_PARALLELOGRAM_INTEGRAL) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `&0`; `&0`; `&0`] EC_LOGHEIGHT_COV) THEN
  ASM_REWRITE_TAC[RATIONAL_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:real`) THEN
  MP_TAC(SPEC_ALL EC_RATIONAL_GROUP) THEN
  MP_TAC(SPECL [`real_of_int b1`; `real_of_int b2`; `real_of_int b3`;
                `real_of_int b4`; `real_of_int b6`] EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
    `ec_group(rational_field,real_of_int b1,real_of_int b2,real_of_int b3,
              real_of_int b4,real_of_int b6)`;
    `ec_cov_point rational_field (u,&0,&0,&0)`;
    `ec_logheight`; `ec_logheight`; `c:real`; `d:real`; `e:real`]
   GROUP_HOMOMORPHISM_HEIGHT_BOUNDS) THEN
  ASM_REWRITE_TAC[IN] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The canonical height ^h(P) = lim h(2^n P) / 4^n and its basic properties. *)
(* This is the normalization of Silverman and Tate; Silverman's AEC (2nd     *)
(* edition) also divides by deg(x) = 2. The results hold for any curve       *)
(* over Q with nonzero discriminant.                                         *)
(* ------------------------------------------------------------------------- *)

let ec_canheight = new_definition
 `ec_canheight (E:real ring#real#real#real#real#real) P =
        tate_height (ec_group E) ec_logheight P`;;

let EC_LOGHEIGHT_TATE = prove
 (`!a1 a2 a3 a4 a6 G.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        G = ec_group(rational_field,a1,a2,a3,a4,a6)
        ==> ?c d. abelian_group G /\
                  (!x. x IN group_carrier G
                       ==> abs(ec_logheight(group_mul G x x) -
                               &4 * ec_logheight x) <= c) /\
                  (!x y. x IN group_carrier G /\ y IN group_carrier G
                         ==> ec_logheight(group_mul G x y) +
                             ec_logheight(group_mul G x (group_inv G y)) <=
                             &2 * ec_logheight x + &2 * ec_logheight y + d) /\
                  (!B. FINITE {x | x IN group_carrier G /\
                                   ec_logheight x <= B}) /\
                  (!x. x IN group_carrier G ==> &0 <= ec_logheight x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_LOGHEIGHT_BOUNDS) THEN
  ASM_SIMP_TAC[IN; EC_RATIONAL_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:real`)
    (X_CHOOSE_TAC `d:real`)) THEN
  MAP_EVERY EXISTS_TAC [`c:real`; `d:real`] THEN
  ASM_SIMP_TAC[EC_LOGHEIGHT_FINITE; EC_LOGHEIGHT_POS]);;

let EC_CANHEIGHT_GROUP = prove
 (`!a1 a2 a3 a4 a6 G.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        G = ec_group(rational_field,a1,a2,a3,a4,a6)
        ==> ?c. (!x. x IN group_carrier G
                     ==> abs(tate_height G ec_logheight x - ec_logheight x)
                         <= c) /\
                (!x. x IN group_carrier G
                     ==> tate_height G ec_logheight (group_mul G x x) =
                         &4 * tate_height G ec_logheight x) /\
                (!x y. x IN group_carrier G /\ y IN group_carrier G
                       ==> tate_height G ec_logheight (group_mul G x y) +
                           tate_height G ec_logheight
                             (group_mul G x (group_inv G y)) =
                           &2 * tate_height G ec_logheight x +
                           &2 * tate_height G ec_logheight y) /\
                tate_height G ec_logheight (group_id G) = &0 /\
                (!x. x IN group_carrier G
                     ==> tate_height G ec_logheight (group_inv G x) =
                         tate_height G ec_logheight x) /\
                (!x n. x IN group_carrier G
                       ==> tate_height G ec_logheight (group_pow G x n) =
                           &n pow 2 * tate_height G ec_logheight x) /\
                (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                         z IN group_carrier G
                         ==> tate_height G ec_logheight
                               (group_mul G (group_mul G x y) z) -
                             tate_height G ec_logheight (group_mul G x y) -
                             tate_height G ec_logheight z =
                             (tate_height G ec_logheight (group_mul G x z) -
                              tate_height G ec_logheight x -
                              tate_height G ec_logheight z) +
                             (tate_height G ec_logheight (group_mul G y z) -
                              tate_height G ec_logheight y -
                              tate_height G ec_logheight z)) /\
                (!x. x IN group_carrier G
                     ==> &0 <= tate_height G ec_logheight x) /\
                (!B. FINITE {x | x IN group_carrier G /\
                                 tate_height G ec_logheight x <= B}) /\
                (!x. x IN group_carrier G
                     ==> (tate_height G ec_logheight x = &0 <=>
                          ?n. ~(n = 0) /\ group_pow G x n = group_id G))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_LOGHEIGHT_TATE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `c / &3` THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
    [`G:((real#real)option)group`; `ec_logheight`; `c:real`] th))
   [TATE_HEIGHT_CONVERGES; TATE_HEIGHT_DOUBLE; TATE_HEIGHT_POS;
    TATE_HEIGHT_FINITE] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
    [`G:((real#real)option)group`; `ec_logheight`; `c:real`; `d:real`] th))
   [TATE_HEIGHT_PARALLELOGRAM; TATE_HEIGHT_QUADRATIC; TATE_HEIGHT_EQ_0] THEN
  ASM_SIMP_TAC[]);;

(* Sets up the group-level facts above for (rational_field,a1,...,a6).     *)

let EC_CANHEIGHT_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `ec_group(rational_field,a1,a2,a3,a4,a6)`]
    EC_CANHEIGHT_GROUP) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN; GSYM ec_canheight] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC);;

let EC_CANHEIGHT_DOUBLE = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !P. ec_curve(rational_field,a1,a2,a3,a4,a6) P
                ==> ec_canheight(rational_field,a1,a2,a3,a4,a6)
                     (ec_add(rational_field,a1,a2,a3,a4,a6) P P) =
                    &4 * ec_canheight(rational_field,a1,a2,a3,a4,a6) P`,
  EC_CANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let EC_CANHEIGHT_PARALLELOGRAM = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !P Q. ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                  ec_curve(rational_field,a1,a2,a3,a4,a6) Q
                  ==> ec_canheight(rational_field,a1,a2,a3,a4,a6)
                       (ec_add(rational_field,a1,a2,a3,a4,a6) P Q) +
                      ec_canheight(rational_field,a1,a2,a3,a4,a6)
                       (ec_add(rational_field,a1,a2,a3,a4,a6) P
                         (ec_neg(rational_field,a1,a2,a3,a4,a6) Q)) =
                      &2 * ec_canheight(rational_field,a1,a2,a3,a4,a6) P +
                      &2 * ec_canheight(rational_field,a1,a2,a3,a4,a6) Q`,
  EC_CANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let EC_CANHEIGHT_NONE = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ec_canheight(rational_field,a1,a2,a3,a4,a6) NONE = &0`,
  EC_CANHEIGHT_TAC);;

let EC_CANHEIGHT_POW = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !P n. ec_curve(rational_field,a1,a2,a3,a4,a6) P
                  ==> ec_canheight(rational_field,a1,a2,a3,a4,a6)
                       (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                  P n) =
                      &n pow 2 *
                      ec_canheight(rational_field,a1,a2,a3,a4,a6) P`,
  EC_CANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let EC_CANHEIGHT_POS = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !P. ec_curve(rational_field,a1,a2,a3,a4,a6) P
                ==> &0 <= ec_canheight(rational_field,a1,a2,a3,a4,a6) P`,
  EC_CANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

let EC_CANHEIGHT_FINITE = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !B. FINITE {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                            ec_canheight(rational_field,a1,a2,a3,a4,a6) P
                            <= B}`,
  EC_CANHEIGHT_TAC THEN ASM_REWRITE_TAC[]);;

let EC_CANHEIGHT_EQ_0 = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !P. ec_curve(rational_field,a1,a2,a3,a4,a6) P
                ==> (ec_canheight(rational_field,a1,a2,a3,a4,a6) P = &0 <=>
                     ?n. ~(n = 0) /\
                         group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                   P n = NONE)`,
  EC_CANHEIGHT_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The canonical height pairing <P,Q> = (^h(P + Q) - ^h(P) - ^h(Q)) / 2,     *)
(* which is symmetric and biadditive, and is zero at torsion points.         *)
(* ------------------------------------------------------------------------- *)

let ec_height_pairing = new_definition
 `ec_height_pairing (E:real ring#real#real#real#real#real) P Q =
        (ec_canheight E (ec_add E P Q) - ec_canheight E P -
         ec_canheight E Q) / &2`;;

let EC_HEIGHT_PAIRING = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (!P Q. ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                   ec_curve(rational_field,a1,a2,a3,a4,a6) Q
                   ==> ec_height_pairing(rational_field,a1,a2,a3,a4,a6) P Q =
                       ec_height_pairing(rational_field,a1,a2,a3,a4,a6) Q P) /\
            (!P. ec_curve(rational_field,a1,a2,a3,a4,a6) P
                 ==> ec_height_pairing(rational_field,a1,a2,a3,a4,a6) P P =
                     ec_canheight(rational_field,a1,a2,a3,a4,a6) P) /\
            (!P Q R. ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                     ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                     ec_curve(rational_field,a1,a2,a3,a4,a6) R
                     ==> ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
                          (ec_add(rational_field,a1,a2,a3,a4,a6) P Q) R =
                         ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
                          P R +
                         ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
                          Q R)`,
  EC_CANHEIGHT_TAC THEN ASM_SMT_TAC[ec_height_pairing; EC_ADD_SYM;
    FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD]);;

let EC_HEIGHT_PAIRING_TORSION = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !P Q n. ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                    ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                    ~(n = 0) /\
                    group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q n =
                    NONE
                    ==> ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
                         P Q = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_HEIGHT_PAIRING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EC_CANHEIGHT_NONE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_RATIONAL_GROUP) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
         (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q k) P =
        &k * ec_height_pairing(rational_field,a1,a2,a3,a4,a6) Q P`
  MP_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[group_pow; ec_height_pairing; ec_add;
     GROUP_POW; IN];
    ASM_SMT_TAC[ec_height_pairing; ec_add; REAL_ENTIRE]]);;

let EC_CANHEIGHT_ADD_TORSION = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !P Q n. ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                    ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                    ~(n = 0) /\
                    group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q n =
                    NONE
                    ==> ec_canheight(rational_field,a1,a2,a3,a4,a6)
                         (ec_add(rational_field,a1,a2,a3,a4,a6) P Q) =
                        ec_canheight(rational_field,a1,a2,a3,a4,a6) P`,
  ASM_SMT_TAC[EC_HEIGHT_PAIRING_TORSION; ec_height_pairing;
    EC_CANHEIGHT_EQ_0]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_canheight_iface;;
type_invention_error := ellport_canheight_tie;;
