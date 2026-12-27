(* ========================================================================= *)
(* Modeling a read (RH_BOSE_INSERTION_SETUP_PATH_BOUND). Finitely many paths *)
(* read the same signal z as sums of tapped summands from one finite pool    *)
(* with distinct placement intercepts; each path gets a pivot (its summand   *)
(* of lowest intercept), the model taps the relation to a reference path at  *)
(* the pivot, and after extrusion by the negative differences of placements  *)
(* each path gives a tap read on a convexified profile (toggle trick). With  *)
(* the insertion bound (RH_BOSE_INSERTION_SETUP_INSERTION): adding taps of z *)
(* costs at most the Bose integral of the excess of their envelope over g.   *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_proof_insertion.ml).                        *)
(*  - The pool and the paths are FINITE sets Ys and Is of idx (they become   *)
(*    the rows and taps of the model in the proof); the summands x y and z   *)
(*    are signals of TT; the path i has the summands s i, with               *)
(*    s i SUBSET Ys and ~(s i = {}) for i IN Is, and their sum is            *)
(*    ring_sum (rh_bose_signals r TT) (s i) x.                               *)
(*  - That the placement intercepts rh_pair_b (rw y) are distinct is         *)
(*    injectivity on Ys; the values of g and of the placement of y at p are  *)
(*    rh_pl_fun g p and rh_pair_eval (rw y) p.                               *)
(*  - The added taps Js are FINITE and nonempty; the system TT is valid with *)
(*    FINITE labels and rows, w in the weight ring. The tap envelope and the *)
(*    excess integral are as in RH/rh_pressure_mask_proof_scalar.ml.         *)
(*  - Auxiliary lemmas RH_BOSE_INSERTION_PATH_...: _DIFFERENCES, _MEM_BOX,   *)
(*    _BELOW_OF_LE, _COMMON_AT, _COMMON_TAPS (the set Ds of common           *)
(*    placements is a FINITE set of idx, of pairs                            *)
(*    ixpair y (rh_bose_insertion_pair_code x)), _LIN_COEFF and _LIN_SUB     *)
(*    (the coefficients of a set s of summands are the indicator form        *)
(*    (\u. if u IN s then ring_1 r else ring_0 r)); also _SIG_C_ONE,         *)
(*    _SIG_C_ZERO, _SIG_C_SUB, _EXISTS_MIN, _EXISTS_MAX, _COEFF_IN,          *)
(*    _REGULAR, _REGULAR_B, _HA, _HTAP (the hypotheses of the insertion      *)
(*    bound for the path model).                                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_proof_insertion.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_INSERTION_PATH_SIG_C_ONE = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        (rh_signal_c r Ls (\l. ring_1 r):L->(X->num)->A) =
        ring_1 (rh_signal_ring r Ls Xs)`,
  REWRITE_TAC[rh_signal_c; RH_SIGNAL_RING; poly_1]);;

let RH_BOSE_INSERTION_PATH_SIG_C_ZERO = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        (rh_signal_c r Ls (\l. ring_0 r):L->(X->num)->A) =
        ring_0 (rh_signal_ring r Ls Xs)`,
  ASM_SIMP_TAC[rh_signal_c; RH_SIGNAL_RING; poly_0]);;

let RH_BOSE_INSERTION_PATH_SIG_C_SUB = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) a b.
        (rh_signal_c r Ls (\l. ring_sub r a b):L->(X->num)->A) =
        ring_sub (rh_signal_ring r Ls Xs) (rh_signal_c r Ls (\l. a))
                 (rh_signal_c r Ls (\l. b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_sub; RH_SIGNAL_RING; rh_signal_c] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; POLY_CONST_ADD; POLY_CONST_NEG]);;

let RH_BOSE_INSERTION_PATH_LIN_COEFF = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (Ys:K->bool) s z.
        FINITE Ys /\ s SUBSET Ys /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs))
        ==> rh_signal_lin r Ls Xs Ys (\u. if u IN s then ring_1 r else ring_0 r) z =
            ring_sum (rh_signal_ring r Ls Xs) s z`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RH_BOSE_SIGNAL_LIN_SUM
                     (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  BETA_TAC THEN TRANS_TAC EQ_TRANS `ring_sum (rh_signal_ring (r:A ring) (Ls:L->bool)
    (Xs:X->bool)) s (\i:K. ring_mul (rh_signal_ring r Ls Xs) (rh_signal_c r Ls (\l. if i IN s
    then ring_1 r else ring_0 r)) (z i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_SMT_TAC[RH_BOSE_INSERTION_PATH_SIG_C_ZERO;
     RING_MUL_LZERO];
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RH_BOSE_INSERTION_PATH_SIG_C_ONE; RING_MUL_LID]]);;

let RH_BOSE_INSERTION_PATH_LIN_SUB = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (Ys:K->bool) c1 c2 z.
        FINITE Ys /\
        (!y. y IN Ys ==> c1 y IN ring_carrier r /\ c2 y IN ring_carrier r) /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs))
        ==> rh_signal_lin r Ls Xs Ys (\u. ring_sub r (c1 u) (c2 u)) z =
            ring_sub (rh_signal_ring r Ls Xs) (rh_signal_lin r Ls Xs Ys c1 z)
                     (rh_signal_lin r Ls Xs Ys c2 z)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_SIGNAL_LIN_SUM; RING_SUB] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand) RING_SUM_SUB (rand w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RH_BOSE_SIGNAL_C_IN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_BOSE_INSERTION_PATH_SIG_C_SUB] THEN
  ASM_SIMP_TAC[RING_SUB_RDISTRIB; RH_BOSE_SIGNAL_C_IN]);;

let RH_BOSE_INSERTION_PATH_EXISTS_MIN = prove
 (`!(s:K->bool) (f:K->real).
        FINITE s /\ ~(s = {}) ==> ?x. x IN s /\ !y. y IN s ==> f x <= f y`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `IMAGE (f:K->real) s` INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
  MESON_TAC[]);;

let RH_BOSE_INSERTION_PATH_EXISTS_MAX = prove
 (`!(s:K->bool) (f:K->real).
        FINITE s /\ ~(s = {}) ==> ?x. x IN s /\ !y. y IN s ==> f y <= f x`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `IMAGE (f:K->real) s` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
  MESON_TAC[]);;

let RH_BOSE_INSERTION_PATH_BELOW_OF_LE = prove
 (`!(Ys:idx->bool) (rw:idx->real^(2,1)finite_sum) x y.
        (!y y'. y IN Ys /\ y' IN Ys /\ rh_pair_b (rw y) = rh_pair_b (rw y')
                ==> y = y') /\
        x IN Ys /\ y IN Ys /\ rh_pair_b (rw x) <= rh_pair_b (rw y)
        ==> rh_bose_insertion_below (rw x) (rw y)`,
  REWRITE_TAC[rh_bose_insertion_below; REAL_LE_LT] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_PATH_MEM_BOX = prove
 (`!(l:(real^(2,1)finite_sum)list) d. MEM d l ==> d IN rh_bose_insertion_box l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [VECTOR_ARITH `d:real^N = vec 0 + d`] THEN
    ASM_SIMP_TAC[RH_BOSE_INSERTION_BOX_CONS_RIGHT; RH_BOSE_INSERTION_ZERO_BOX];
    MATCH_MP_TAC RH_BOSE_INSERTION_BOX_CONS_LEFT THEN ASM_SIMP_TAC[]]);;

let RH_BOSE_INSERTION_PATH_COMMON_AT = prove
 (`!(Ys:idx->bool) (rw:idx->real^(2,1)finite_sum) l s p.
        (!y y'. y IN Ys /\ y' IN Ys /\ rh_pair_b (rw y) = rh_pair_b (rw y')
                ==> y = y') /\
        (!y z. y IN Ys /\ z IN Ys /\ rh_pair_b (rw y) < rh_pair_b (rw z)
               ==> MEM (rw y - rw z) l) /\
        FINITE s /\ s SUBSET Ys /\ ~(s = {})
        ==> ?y. y IN s /\
                ?x. x IN rh_bose_insertion_box l /\
                    rh_pair_eval x p = rh_pl_fun (rh_hinges l) p /\
                    !z. z IN s ==> rw y + x - rw z IN rh_bose_insertion_box l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:idx->bool`; `\y:idx. rh_pair_eval ((rw:idx->real^(2,1)finite_sum) y) p`]
    RH_BOSE_INSERTION_PATH_EXISTS_MIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `y0:idx` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`{y | y IN s /\ rh_pair_eval ((rw:idx->real^(2,1)finite_sum) y) p =
                             rh_pair_eval (rw y0) p}`;
                 `\y:idx. rh_pair_b ((rw:idx->real^(2,1)finite_sum) y)`]
    RH_BOSE_INSERTION_PATH_EXISTS_MIN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:idx` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_BOX_GREEDY) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^(2,1)finite_sum` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:real^(2,1)finite_sum` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[VECTOR_ARITH `a + (x - b):real^N = x + (a - b)`] THEN
  ASM_SMT_TAC[RH_PAIR_SUB_APPLY; VECTOR_SUB_REFL; VECTOR_ADD_RID; REAL_NOT_LE; REAL_LT_LE;
              VECTOR_NEG_SUB]);;

let RH_BOSE_INSERTION_PATH_DIFFERENCES = prove
 (`!(Ys:idx->bool) (rw:idx->real^(2,1)finite_sum).
        FINITE Ys
        ==> ?l. (!a. MEM a l ==> rh_pair_b a < &0) /\
                (!y z. y IN Ys /\ z IN Ys /\ rh_pair_b (rw y) < rh_pair_b (rw z)
                       ==> MEM (rw y - rw z) l)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S0 = IMAGE (\q:idx#idx. (rw:idx->real^(2,1)finite_sum) (FST q) - rw (SND q))
                     {q | q IN Ys CROSS Ys /\ rh_pair_b (rw (FST q) - rw (SND q)) < &0}` THEN
  SUBGOAL_THEN `FINITE (S0:real^(2,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S0" THEN ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT; FINITE_CROSS];
    ALL_TAC] THEN
  EXISTS_TAC `list_of_set (S0:real^(2,1)finite_sum->bool)` THEN
  ASM_SIMP_TAC[MEM_LIST_OF_SET] THEN EXPAND_TAC "S0" THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_CROSS; EXISTS_PAIR_THM] THEN
  ASM_SMT_TAC[RH_PAIR_SUB_B]);;

let RH_BOSE_INSERTION_PATH_COMMON_TAPS = prove
 (`!(Ys:idx->bool) (rw:idx->real^(2,1)finite_sum) (Is:idx->bool) s g d i0.
        FINITE Ys /\ FINITE Is /\
        (!y y'. y IN Ys /\ y' IN Ys /\ rh_pair_b (rw y) = rh_pair_b (rw y')
                ==> y = y') /\
        (!i. i IN Is ==> s i SUBSET Ys /\ ~(s i = {})) /\
        (!p. ?i. i IN Is /\
                 !y. y IN s i ==> rh_pl_fun g p <= rh_pair_eval (rw y) p) /\
        (!i. i IN Is
             ==> d i IN s i /\
                 !y. y IN s i ==> rh_pair_b (rw (d i)) <= rh_pair_b (rw y)) /\
        i0 IN Is /\
        (!i. i IN Is ==> rh_pair_b (rw (d i)) <= rh_pair_b (rw (d i0)))
        ==> ?l (Ds:idx->bool) v.
              (!a. MEM a l ==> rh_pair_b a < &0) /\ FINITE Ds /\
              rh_bose_insertion_top_tap Ds v (rw (d i0)) /\
              rh_pl_le (rh_pl_add g (rh_hinges l)) (rh_bose_insertion_env Ds v) /\
              (!k. k IN Ds
                   ==> ?i. i IN Is /\
                           !y. y IN s i ==> v k - rw y IN rh_bose_insertion_box l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_PATH_DIFFERENCES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(real^(2,1)finite_sum)list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `l:(real^(2,1)finite_sum)list` THEN
  ABBREV_TAC `Ds = IMAGE (\q:idx#real^(2,1)finite_sum.
                      ixpair (FST q) (rh_bose_insertion_pair_code (SND q)))
                {q | q IN Ys CROSS rh_bose_insertion_box l /\
                     ?i. i IN (Is:idx->bool) /\
                         !y'. y' IN (s:idx->idx->bool) i
                              ==> (rw:idx->real^(2,1)finite_sum) (FST q) + SND q - rw y' IN
                                  rh_bose_insertion_box l}` THEN
  ABBREV_TAC `v = \k. (rw:idx->real^(2,1)finite_sum) (ixfst k) +
                      rh_bose_insertion_pair_decode (ixsnd k)` THEN
  MAP_EVERY EXISTS_TAC [`Ds:idx->bool`; `v:idx->real^(2,1)finite_sum`] THEN
  SUBGOAL_THEN `!y x. (v:idx->real^(2,1)finite_sum)
                        (ixpair y (rh_bose_insertion_pair_code x)) = rw y + x`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; RH_BOSE_INSERTION_PAIR_DECODE_CODE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN Ds <=>
        ?y x. y IN Ys /\ x IN rh_bose_insertion_box l /\
              (?i. i IN (Is:idx->bool) /\
                   !y'. y' IN (s:idx->idx->bool) i
                        ==> (rw:idx->real^(2,1)finite_sum) y + x - rw y' IN
                            rh_bose_insertion_box l) /\
              k = ixpair y (rh_bose_insertion_pair_code x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Ds" THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM; IN_CROSS] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Ds:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Ds" THEN ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT; FINITE_CROSS;
      RH_BOSE_INSERTION_BOX_FINITE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_insertion_top_tap] THEN CONJ_TAC THENL
     [EXISTS_TAC `ixpair (d (i0:idx)) (rh_bose_insertion_pair_code (vec 0))` THEN
      ASM_REWRITE_TAC[VECTOR_ADD_RID] THEN
      MAP_EVERY EXISTS_TAC [`d (i0:idx):idx`; `vec 0:real^(2,1)finite_sum`] THEN
      REWRITE_TAC[RH_BOSE_INSERTION_ZERO_BOX] THEN CONJ_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `i0:idx` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y':idx` THEN DISCH_TAC THEN
      REWRITE_TAC[VECTOR_ARITH `a + (vec 0 - b):real^N = a - b`] THEN
      ASM_SMT_TAC[RH_BOSE_INSERTION_PATH_BELOW_OF_LE; rh_bose_insertion_below; VECTOR_SUB_REFL;
        RH_BOSE_INSERTION_ZERO_BOX; RH_BOSE_INSERTION_PATH_MEM_BOX];
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`k:idx`; `y:idx`; `x:real^(2,1)finite_sum`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) SUBST1_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(rw:idx->real^(2,1)finite_sum) y + x - rw ((d:idx->idx) i)`;
                     `vec 0:real^(2,1)finite_sum`;
                     `(rw:idx->real^(2,1)finite_sum) ((d:idx->idx) i)`;
                     `(rw:idx->real^(2,1)finite_sum) ((d:idx->idx) i0)`]
        RH_BOSE_INSERTION_BELOW_ADD) THEN
      REWRITE_TAC[VECTOR_ARITH `(a + (x - b)) + b:real^N = a + x`;
                  VECTOR_ADD_LID] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[RH_BOSE_INSERTION_BOX_BELOW;
        RH_BOSE_INSERTION_PATH_BELOW_OF_LE]];
    REWRITE_TAC[rh_pl_le; RH_PL_ADD_APPLY] THEN X_GEN_TAC `P:real^2` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC o SPEC `P:real^2`) THEN
    MP_TAC(ISPECL [`Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`;
                   `l:(real^(2,1)finite_sum)list`; `(s:idx->idx->bool) i`; `P:real^2`]
      RH_BOSE_INSERTION_PATH_COMMON_AT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:idx` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `x:real^(2,1)finite_sum` STRIP_ASSUME_TAC))) THEN
    TRANS_TAC REAL_LE_TRANS `rh_pair_eval ((v:idx->real^(2,1)finite_sum) (ixpair y
      (rh_bose_insertion_pair_code x))) P` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_PAIR_ADD_APPLY];
      MP_TAC(ISPECL [`Ds:idx->bool`; `v:idx->real^(2,1)finite_sum`;
                     `ixpair y (rh_bose_insertion_pair_code x)`]
        RH_BOSE_INSERTION_LE_ENV) THEN
      ASM_SMT_TAC[rh_pl_le; RH_PAIR_PL_APPLY]];
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) SUBST1_TAC))) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `i:idx` THEN
    ASM_SIMP_TAC[VECTOR_ARITH `(a + x) - b:real^N = a + (x - b)`]]);;

let RH_BOSE_INSERTION_PATH_COEFF_IN = prove
 (`!(r:A ring) (s:K->bool) (u:K). (if u IN s then ring_1 r else ring_0 r) IN ring_carrier r`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let RH_BOSE_INSERTION_PATH_REGULAR = prove
 (`!(r:A ring) (Ys:idx->bool) (rw:idx->real^(2,1)finite_sum) (Is:idx->bool) s d i0.
        (!y y'. y IN Ys /\ y' IN Ys /\ rh_pair_b (rw y) = rh_pair_b (rw y')
                ==> y = y') /\
        (!i. i IN Is ==> s i SUBSET Ys) /\
        (!i. i IN Is
             ==> d i IN s i /\
                 !y. y IN s i ==> rh_pair_b (rw (d i)) <= rh_pair_b (rw y)) /\
        i0 IN Is /\
        (!i. i IN Is ==> rh_pair_b (rw (d i)) <= rh_pair_b (rw (d i0)))
        ==> rh_bose_insertion_regular r Ys rw (ixsum Ys Is)
              (ixcase rw (\i. rw (d i)))
              (ixcase (\y. rh_bose_insertion_coord r y)
                 (\i u. ring_sub r (if u IN s i0 then ring_1 r else ring_0 r)
                                   (if u IN s i then ring_1 r else ring_0 r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_bose_insertion_regular; TR_BASIC_IN_IXSUM] THEN
  MAP_EVERY X_GEN_TAC [`j:idx`; `u:idx`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_BASIC_IXCASE]) THEN
  ASM_SMT_TAC[TR_BASIC_IXCASE; RH_BOSE_INSERTION_BELOW_REFL; RH_BOSE_INSERTION_COORD_NE;
    RH_BOSE_INSERTION_PATH_BELOW_OF_LE; RING_SUB_REFL; RING_0]);;

let RH_BOSE_INSERTION_PATH_REGULAR_B = prove
 (`!(r:A ring) (Ys:idx->bool) (rw:idx->real^(2,1)finite_sum) (Is:idx->bool)
    s d i0 ig (Js:idx->bool) b g.
        FINITE Js /\
        rh_pl_fun (rh_bose_insertion_env Js b) (vec 0) < rh_pl_fun g (vec 0) /\
        ig IN Is /\
        (!y. y IN s ig ==> rh_pl_fun g (vec 0) <= rh_pair_eval (rw y) (vec 0)) /\
        (!i. i IN Is
             ==> d i IN s i /\
                 !y. y IN s i ==> rh_pair_b (rw (d i)) <= rh_pair_b (rw y)) /\
        i0 IN Is /\
        (!i. i IN Is ==> rh_pair_b (rw (d i)) <= rh_pair_b (rw (d i0)))
        ==> rh_bose_insertion_regular r Ys rw Js b
              (\j u. if u IN s i0 then ring_1 r else ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_bose_insertion_regular] THEN
  ASM_SMT_TAC[rh_bose_insertion_below; RH_BOSE_INSERTION_LE_ENV; rh_pl_le; RH_PAIR_PL_APPLY;
    RH_PAIR_APPLY_ZERO]);;

let RH_BOSE_INSERTION_PATH_HA = prove
 (`!(r:A ring) TT (Ys:idx->bool) (rw:idx->real^(2,1)finite_sum) (Is:idx->bool)
    s d i0 x z.
        rh_bose r TT /\ FINITE Ys /\
        (!y. y IN Ys ==> x y IN ring_carrier (rh_bose_signals r TT)) /\
        (!y. y IN Ys ==> rh_bose_taps r TT (x y) (rw y)) /\
        (!i. i IN Is ==> s i SUBSET Ys) /\
        (!i. i IN Is ==> ring_sum (rh_bose_signals r TT) (s i) x = z) /\
        i0 IN Is
        ==> !j. j IN ixsum Ys Is
                ==> rh_bose_taps r TT
                      (rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys
                         (ixcase (\y. rh_bose_insertion_coord r y)
                            (\i u. ring_sub r
                                     (if u IN s i0 then ring_1 r else ring_0 r)
                                     (if u IN s i then ring_1 r else ring_0 r)) j)
                         x)
                      (ixcase rw (\i. rw (d i)) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RH_BOSE_INSERTION_EXT_FORALL_IXSUM; TR_BASIC_IXCASE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_signals]) THEN CONJ_TAC THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_INSERTION_LIN_COORD];
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RH_BOSE_INSERTION_PATH_LIN_SUB
                       (rand(rator w)))) THEN
    ASM_REWRITE_TAC[RH_BOSE_INSERTION_PATH_COEFF_IN] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RH_BOSE_INSERTION_PATH_LIN_COEFF] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM rh_bose_signals]) THEN
    REWRITE_TAC[GSYM rh_bose_signals] THEN
    SUBGOAL_THEN `ring_sum (rh_bose_signals (r:A ring) TT) ((s:idx->idx->bool) i0)
                     (x:idx->idx->(idx->num)->A) = z /\
                  ring_sum (rh_bose_signals r TT) (s (y:idx)) x = z`
    (fun th -> REWRITE_TAC[]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:idx->(idx->num)->A) IN ring_carrier (rh_bose_signals r TT)`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_SUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RH_BOSE_TAPS_ZERO_RULE]]);;

let RH_BOSE_INSERTION_PATH_HTAP = prove
 (`!(r:A ring) (Ys:idx->bool) (rw:idx->real^(2,1)finite_sum) (Is:idx->bool)
    s d i0 l (Ds:idx->bool) v.
        FINITE Ys /\ FINITE Is /\
        (!i. i IN Is ==> s i SUBSET Ys /\ d i IN s i) /\
        (!k. k IN Ds
             ==> ?i. i IN Is /\
                     !y. y IN s i ==> v k - rw y IN rh_bose_insertion_box l)
        ==> !k. k IN Ds
                ==> rh_bose_taps r
                      (rh_bose_model r Ys rw
                         (rh_bose_insertion_box_index (ixsum Ys Is) l)
                         (rh_bose_insertion_boxed (ixcase rw (\i. rw (d i))))
                         (\ix. ixcase (\y. rh_bose_insertion_coord r y)
                                 (\i u. ring_sub r
                                          (if u IN s i0 then ring_1 r else ring_0 r)
                                          (if u IN s i then ring_1 r else ring_0 r))
                                 (ixfst ix)))
                      (rh_signal_lin r {ixunit} Ys Ys
                         (\u. if u IN s i0 then ring_1 r else ring_0 r)
                         (rh_signal_var r {ixunit}))
                      (v k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(k:idx) IN Ds`)) THEN
  SUBGOAL_THEN
   `rh_signal_lin (r:A ring) {ixunit} Ys Ys
      (\u. if u IN (s:idx->idx->bool) i0 then ring_1 r else ring_0 r)
      (rh_signal_var r {ixunit}) =
    ring_add (rh_signal_ring r {ixunit} Ys)
      (rh_signal_lin r {ixunit} Ys Ys
         (\u. ring_sub r (if u IN s i0 then ring_1 r else ring_0 r)
                         (if u IN s i then ring_1 r else ring_0 r))
         (rh_signal_var r {ixunit}))
      (ring_sum (rh_signal_ring r {ixunit} Ys) (s i) (rh_signal_var r {ixunit}))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_INSERTION_PATH_LIN_SUB; RH_BOSE_INSERTION_PATH_COEFF_IN; RH_SIGNAL_VAR;
      RH_BOSE_INSERTION_PATH_LIN_COEFF] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(RING_RULE
     `(a:K) IN ring_carrier r /\ b IN ring_carrier r
      ==> ring_add r (ring_sub r a b) b = a`) THEN
    REWRITE_TAC[RH_SIGNAL_LIN; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_signal_ring (r:A ring) {ixunit} (Ys:idx->bool) =
    rh_bose_signals r
      (rh_bose_model r Ys rw
         (rh_bose_insertion_box_index (ixsum Ys Is) l)
         (rh_bose_insertion_boxed (ixcase rw (\i. rw ((d:idx->idx) i))))
         (\ix. ixcase (\y. rh_bose_insertion_coord r y)
                 (\i u. ring_sub r
                          (if u IN (s:idx->idx->bool) i0 then ring_1 r
                           else ring_0 r)
                          (if u IN s i then ring_1 r else ring_0 r))
                 (ixfst ix)))` SUBST1_TAC THENL
   [REWRITE_TAC[RH_BOSE_INSERTION_EXT_MODEL_SIGNALS]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_ADD_RULE THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_MODEL_TAPS_OF_MEM THEN
    EXISTS_TAC `ixpair (ixinr i) (rh_bose_insertion_pair_code
                  ((v:idx->real^(2,1)finite_sum) k - rw ((d:idx->idx) i)))` THEN
    REWRITE_TAC[RH_BOSE_INSERTION_BOXED_APPLY; TR_BASIC_IXPAIR; TR_BASIC_IXCASE;
      RH_BOSE_INSERTION_BOX_INDEX; VECTOR_ARITH `a + (b - a):real^N = b`] THEN
    ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_SUM THEN
  ASM_SIMP_TAC[RH_BOSE_MODEL; RH_BOSE_INSERTION_BOX_INDEX_FINITE;
               TR_BASIC_FINITE_IXSUM] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{ixunit}`; `Ys:idx->bool`; `Ys:idx->bool`; `y:idx`;
                 `rh_signal_var (r:A ring) {ixunit}:idx->idx->(idx->num)->A`]
    RH_BOSE_INSERTION_LIN_COORD) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RH_SIGNAL_VAR]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_MODEL_TAPS_OF_MEM THEN
  EXISTS_TAC `ixpair (ixinl y) (rh_bose_insertion_pair_code
                ((v:idx->real^(2,1)finite_sum) k - rw y))` THEN
  REWRITE_TAC[RH_BOSE_INSERTION_BOXED_APPLY; TR_BASIC_IXPAIR; TR_BASIC_IXCASE;
    RH_BOSE_INSERTION_BOX_INDEX; VECTOR_ARITH `a + (b - a):real^N = b`] THEN
  ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_INSERTION_SETUP_PATH_BOUND = prove
 (`!(r:A ring) (k:B ring) pr t TT w Js b z g (Ys:idx->bool) x rw
    (Is:idx->bool) s.
        rh_bose_insertion_setup r k pr t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE Js /\ ~(Js = {}) /\ FINITE Ys /\ FINITE Is /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        (!y. y IN Ys ==> x y IN ring_carrier (rh_bose_signals r TT)) /\
        rh_pl_fun (rh_bose_insertion_env Js b) (vec 0) < rh_pl_fun g (vec 0) /\
        (!y y'. y IN Ys /\ y' IN Ys /\ rh_pair_b (rw y) = rh_pair_b (rw y')
                ==> y = y') /\
        (!y. y IN Ys ==> rh_bose_taps r TT (x y) (rw y)) /\
        (!i. i IN Is ==> s i SUBSET Ys /\ ~(s i = {})) /\
        (!i. i IN Is ==> ring_sum (rh_bose_signals r TT) (s i) x = z) /\
        (!p. ?i. i IN Is /\
                 !y. y IN s i ==> rh_pl_fun g p <= rh_pair_eval (rw y) p)
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_add_taps TT Js b (\j. z)) pr t w)
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (lib_ereal
                    (rh_bose_integral t
                       (\p. max (rh_pl_fun (rh_bose_insertion_env Js b) p -
                                 rh_pl_fun g p) (&0)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ig:idx` STRIP_ASSUME_TAC o SPEC `vec 0:real^2`) THEN
  SUBGOAL_THEN
   `?d:idx->idx. !i. i IN (Is:idx->bool)
            ==> d i IN (s:idx->idx->bool) i /\
                !y. y IN s i
                    ==> rh_pair_b ((rw:idx->real^(2,1)finite_sum) (d i)) <=
                        rh_pair_b (rw y)`
  (X_CHOOSE_TAC `d:idx->idx`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_BOSE_INSERTION_PATH_EXISTS_MIN THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Is:idx->bool`;
    `\i:idx. rh_pair_b ((rw:idx->real^(2,1)finite_sum) ((d:idx->idx) i))`]
    RH_BOSE_INSERTION_PATH_EXISTS_MAX) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; BETA_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:idx` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_PATH_COMMON_TAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_signal_lin (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT) Ys
      (\u. if u IN (s:idx->idx->bool) i0 then ring_1 r else ring_0 r) x = z`
  (SUBST1_TAC o SYM) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_signals]) THEN
    ASM_SIMP_TAC[RH_BOSE_INSERTION_PATH_LIN_COEFF];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_INSERTION THEN
  MAP_EVERY EXISTS_TAC
   [`rw:idx->real^(2,1)finite_sum`; `ixsum Ys Is`;
    `ixcase rw (\i. (rw:idx->real^(2,1)finite_sum) ((d:idx->idx) i))`;
    `ixcase (\y. rh_bose_insertion_coord (r:A ring) y)
       (\i u. ring_sub r (if u IN (s:idx->idx->bool) i0 then ring_1 r else ring_0 r)
                         (if u IN s i then ring_1 r else ring_0 r))`;
    `l:(real^(2,1)finite_sum)list`; `Ds:idx->bool`;
    `v:idx->real^(2,1)finite_sum`;
    `(rw:idx->real^(2,1)finite_sum) ((d:idx->idx) i0)`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_BOSE_INSERTION_PATH_COEFF_IN] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN BETA_TAC THEN
    SIMP_TAC[RING_SUB; RH_BOSE_INSERTION_PATH_COEFF_IN; rh_bose_insertion_coord] THEN
    ASM_SMT_TAC[RING_0; RING_1];
    MATCH_MP_TAC RH_BOSE_INSERTION_PATH_REGULAR THEN ASM_SMT_TAC[];
    REWRITE_TAC[rh_bose_insertion_full] THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    EXISTS_TAC `ixinl y:idx` THEN
    ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
    MP_TAC(SPEC_ALL RH_BOSE_INSERTION_PATH_REGULAR_B) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[]];
    MP_TAC(SPEC_ALL RH_BOSE_INSERTION_PATH_HTAP) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[]];
    MP_TAC(SPEC_ALL RH_BOSE_INSERTION_PATH_HA) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[]]]);;
