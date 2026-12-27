(* ========================================================================= *)
(* Approximation theorems over a number field: weak approximation at         *)
(* finitely many places (TR_ARITH_PLACE_WEAK_APPROX), the Chinese remainder  *)
(* theorem at finite places (TR_ARITH_FIN_PLACE_CRT), an integral element    *)
(* close to 1 at some finite places and small at the others                  *)
(* (TR_ARITH_FIN_PLACE_INTEGRAL_CUTOFF), and strong approximation at the     *)
(* finite places (TR_ARITH_FIN_PLACE_STRONG_APPROX).                         *)
(*                                                                           *)
(* Conventions: see the header of Tensor/tr_arith_place_defs.ml.             *)
(*                                                                           *)
(* ENCODING. The targets of the weak and of the strong approximation are     *)
(* elements of k; by the density of k in its completions this is the same    *)
(* as targets in the completions, up to the radii. The places of the weak    *)
(* approximation are a finite set s of places.                               *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_arith_place_value.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_ARITH_PLACE_WEAK_APPROX = prove
 (`!(k:A ring) s (a:(A->real)+(A->bool)->A) (e:(A->real)+(A->bool)->real).
        number_field k /\ FINITE s /\ s SUBSET tr_arith_place k /\
        (!v. v IN s ==> a v IN ring_carrier k /\ &0 < e v)
        ==> ?x. x IN ring_carrier k /\
                !v. v IN s
                    ==> tr_arith_place_abv k v (ring_sub k x (a v)) < e v`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `s:((A->real)+(A->bool))->bool = {}` THENL
   [EXISTS_TAC `ring_0 k:A` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_arith_place_abv (k:A ring)`;
                 `a:(A->real)+(A->bool)->A`; `s:((A->real)+(A->bool))->bool`;
                 `inf(IMAGE (e:(A->real)+(A->bool)->real) s)`]
    ABSOLUTE_VALUE_WEAK_APPROXIMATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_ARITH_PLACE_ABSOLUTE_VALUE; TR_ARITH_PLACE_IS_NONTRIVIAL];
      ASM_SMT_TAC[TR_ARITH_PLACE_EQUIV_IMP_EQ];
      ASM_SIMP_TAC[REAL_LT_INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
                   FORALL_IN_IMAGE]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:(A->real)+(A->bool)` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LTE_TRANS `inf(IMAGE (e:(A->real)+(A->bool)->real) s)` THEN
    ASM_SIMP_TAC[REAL_INF_LE_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
      EXISTS_IN_IMAGE] THEN
    EXISTS_TAC `v:(A->real)+(A->bool)` THEN ASM_REWRITE_TAC[REAL_LE_REFL]]);;

let TR_ARITH_FIN_PLACE_EXISTS_SMALL_STEP = prove
 (`!(k:A ring) P r.
        number_field k /\ P IN tr_arith_fin_place k /\ &0 < r
        ==> ?n. tr_arith_fin_place_step k P zpow --(&(n:num)) < r`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; GSYM REAL_POW_INV; REAL_ARCH_POW_INV;
    TR_ARITH_FIN_PLACE_ONE_LT_STEP; REAL_INV_LT_1]);;

let TR_ARITH_FIN_PLACE_CRT = prove
 (`!(k:A ring) s (a:(A->bool)->A) (e:(A->bool)->real).
        number_field k /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        (!P. P IN s ==> a P IN ring_carrier(ring_of_integers k) /\ &0 < e P)
        ==> ?b. b IN ring_carrier(ring_of_integers k) /\
                !P. P IN s
                    ==> tr_arith_fin_place_abv k P (ring_sub k b (a P)) < e P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?n. !P. P IN s
            ==> tr_arith_fin_place_step (k:A ring) P zpow --(&(n P)) <
                (e:(A->bool)->real) P`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_EXISTS_SMALL_STEP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `s:(A->bool)->bool`;
                 `\P. ideal_pow (ring_of_integers k) P ((n:(A->bool)->num) P)`;
                 `a:(A->bool)->A`] CHINESE_REMAINDER_IDEALS) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN ANTS_TAC THENL
   [REWRITE_TAC[pairwise] THEN
    MAP_EVERY X_GEN_TAC [`P:A->bool`; `Q:A->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(P:A->bool) IN tr_arith_fin_place k /\ (Q:A->bool) IN tr_arith_fin_place k`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
    ASM_SMT_TAC[DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL; DEDEKIND_RING_OF_INTEGERS;
      RING_OF_INTEGERS; COMAXIMAL_IDEAL_POW; MAXIMAL_IMP_RING_IDEAL;
      MAXIMAL_IDEAL_COMAXIMAL; maximal_ideal; PSUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; RING_SUB;
    TR_ARITH_FIN_PLACE_MEM_POW_IFF]);;

let TR_ARITH_FIN_PLACE_INTEGRAL_CUTOFF = prove
 (`!(k:A ring) s (e:(A->bool)->real) (R:(A->bool)->real).
        number_field k /\ FINITE s /\ s SUBSET tr_arith_fin_place k /\
        (!P. P IN s ==> &0 < e P) /\
        (!P. P IN tr_arith_fin_place k ==> &0 < R P) /\
        FINITE {P | P IN tr_arith_fin_place k /\ ~(&1 <= R P)}
        ==> ?b. b IN ring_carrier(ring_of_integers k) /\
                (!P. P IN s
                     ==> tr_arith_fin_place_abv k P (ring_sub k b (ring_1 k)) <
                         e P) /\
                (!P. P IN tr_arith_fin_place k /\ ~(P IN s)
                     ==> tr_arith_fin_place_abv k P b <= R P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `s UNION {P | P IN tr_arith_fin_place k /\
                  ~(&1 <= (R:(A->bool)->real) P)}`;
    `\P:A->bool. if P IN s then ring_1 k else ring_0 k:A`;
    `\P:A->bool. if P IN s then (e:(A->bool)->real) P else R P`]
   TR_ARITH_FIN_PLACE_CRT) THEN
  ASM_SMT_TAC[FINITE_UNION; TR_ARITH_FIN_PLACE_ABV_LE_ONE; RING_SUB_RZERO; RING_0;
    RING_1;
    RING_OF_INTEGERS]);;

let TR_ARITH_FIN_PLACE_STRONG_APPROX = prove
 (`!(k:A ring) (a:(A->bool)->A) (R:(A->bool)->real).
        number_field k /\
        (!P. P IN tr_arith_fin_place k ==> a P IN ring_carrier k /\ &0 < R P) /\
        FINITE {P | P IN tr_arith_fin_place k /\
                    ~(tr_arith_fin_place_abv k P (a P) <= &1)} /\
        FINITE {P | P IN tr_arith_fin_place k /\ ~(&1 <= R P)}
        ==> ?x. x IN ring_carrier k /\
                !P. P IN tr_arith_fin_place k
                    ==> tr_arith_fin_place_abv k P (ring_sub k x (a P)) <= R P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`;
     `{P | P IN tr_arith_fin_place k /\
           ~(tr_arith_fin_place_abv k P ((a:(A->bool)->A) P) <= &1)} UNION
      {P | P IN tr_arith_fin_place k /\ ~(&1 <= (R:(A->bool)->real) P)}`;
     `a:(A->bool)->A`] RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN tr_arith_fin_place k ==> &0 < tr_arith_fin_place_abv k P (d:A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; TR_ARITH_FIN_PLACE_ABV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
     `{P | P IN tr_arith_fin_place k /\
           ~(tr_arith_fin_place_abv k P ((a:(A->bool)->A) P) <= &1)} UNION
      {P | P IN tr_arith_fin_place k /\ ~(&1 <= (R:(A->bool)->real) P)} UNION
      {P | P IN tr_arith_fin_place k /\ ~(tr_arith_fin_place_abv k P (d:A) = &1)}`;
     `\P. if ~(tr_arith_fin_place_abv k P ((a:(A->bool)->A) P) <= &1) \/
             ~(&1 <= (R:(A->bool)->real) P)
          then ring_mul k (d:A) (a P) else ring_0 k`;
     `\P. (R:(A->bool)->real) P * tr_arith_fin_place_abv k P (d:A)`]
    TR_ARITH_FIN_PLACE_CRT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; TR_ARITH_FIN_PLACE_EVENTUALLY_ONE; REAL_LT_MUL;
     RING_0; RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `ring_div k (y:A) d` THEN ASM_SIMP_TAC[RING_DIV] THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul k d (ring_sub k (ring_div k y d) ((a:(A->bool)->A) P)) =
    ring_sub k y (ring_mul k d (a P))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_div; RING_INV; RING_MUL_RID;
      RING_RULE `ring_mul r d (ring_sub r (ring_mul r y i) a) = ring_sub r
      (ring_mul r y (ring_mul r d i)) (ring_mul r d (a:A))`; FIELD_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_arith_fin_place_abv k P (d:A) *
    tr_arith_fin_place_abv k P
     (ring_sub k (ring_div k y d) ((a:(A->bool)->A) P)) =
    tr_arith_fin_place_abv k P (ring_sub k y (ring_mul k d (a P)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_MUL; TR_ARITH_FIN_PLACE_ABV; RING_SUB; RING_DIV];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `~(tr_arith_fin_place_abv k P ((a:(A->bool)->A) P) <= &1) \/
    ~(&1 <= (R:(A->bool)->real) P)` THENL
   [ASM_SMT_TAC[REAL_LT_LMUL_EQ];
    POP_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND THEN
    ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN; RING_DIV] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; TR_ARITH_FIN_PLACE_ABV; REAL_LE_LDIV_EQ] THEN
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_LE_ONE;
      RING_SUB_RZERO]]);;
