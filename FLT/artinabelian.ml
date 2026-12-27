(* ========================================================================= *)
(* Abelian Artin characters: the definitions artin_unramified_at,            *)
(* artin_local_value, artin_ideal_value, artin_abelian_coeff and             *)
(* artin_abelian_lseries.                                                    *)
(*                                                                           *)
(* The last part: the Euler product of a multiplicative weight on the ideals *)
(* of a number field (NUMBER_FIELD_IDEAL_WEIGHT_EULER_PRODUCT_BOUND), the    *)
(* ideal value of an Artin character on a product of prime powers, and the   *)
(* bound Re zeta_k(s) for the finite products of Euler factors of the        *)
(* Dedekind zeta function at real s > 1.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 60 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "FLT/cft_local_odd.ml";;
needs "FLT/torusfe.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "FLT/linepoisson.ml";;
needs "FLT/hermite_class.ml";;
needs "ANT/power_basis_extension.ml";;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Data: artin_unramified_at, artin_local_value, artin_ideal_value,          *)
(* artin_abelian_coeff and artin_abelian_lseries; the inertia group and      *)
(* Frobenius at P are taken at the chosen prime above P.                     *)
(* ------------------------------------------------------------------------- *)

let artin_unramified_at = new_definition
 `artin_unramified_at (k:A ring,l:B ring) (h:A->B) (psi:(B->B)->complex)
                      (P:A->bool) <=>
    !s. s IN group_carrier(inertia_group(k,l) h (ring_of_integers l)
                            (@Q. prime_ideal (ring_of_integers l) Q /\
                                 IMAGE h P SUBSET Q))
        ==> psi s = Cx(&1)`;;

let artin_local_value = new_definition
 `artin_local_value (k:A ring,l:B ring) (h:A->B) (psi:(B->B)->complex)
                    (P:A->bool) =
    if artin_unramified_at (k,l) h psi P
    then psi(frobenius_element (k,l) h (ring_of_integers l)
              (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q))
    else Cx(&0)`;;

let artin_ideal_value = new_definition
 `artin_ideal_value (k:A ring,l:B ring) (h:A->B) (psi:(B->B)->complex)
                    (J:A->bool) =
    cproduct {P | prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k}) /\ J SUBSET P}
             (\P. artin_local_value (k,l) h psi P pow
                  ideal_valuation (ring_of_integers k) P J)`;;

let artin_abelian_coeff = new_definition
 `artin_abelian_coeff (k:A ring,l:B ring) (h:A->B) (psi:(B->B)->complex)
                      (n:num) =
    if n = 0 then Cx(&0)
    else vsum {J | ring_ideal (ring_of_integers k) J /\
                   ~(J = {ring_0 k}) /\
                   ideal_norm (ring_of_integers k) J = n}
              (artin_ideal_value (k,l) h psi)`;;

let artin_abelian_lseries = new_definition
 `artin_abelian_lseries (k:A ring,l:B ring) (h:A->B) (psi:(B->B)->complex)
                        (s:complex) =
    infsum (from 1) (\n. artin_abelian_coeff (k,l) h psi n / Cx(&n) cpow s)`;;

(* ========================================================================= *)
(* The Euler product of a multiplicative weight on the ideals of a number    *)
(* field, the ideal value of an Artin character on a product of prime        *)
(* powers, and the finite products of Euler factors of the Dedekind zeta     *)
(* function at real s > 1. Numeral priorities are pinned for this part and   *)
(* the interface is restored at its end.                                     *)
(* ========================================================================= *)

let artinabelian_euler_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The finite product over a set t of nonzero primes of the truncated        *)
(* geometric series of w P * N(P)^-s is the sum of w j * N(j)^-s over the    *)
(* ideals j that are products of powers P^e, P in t, e <= E.                 *)
(* ------------------------------------------------------------------------- *)

let IDEAL_WEIGHT_FINITE_EULER_PRODUCT = prove
 (`!r t E s (w:(A->bool)->complex).
        dedekind_domain r /\ FINITE t /\
        (!P. P IN t ==> prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        FINITE(ring_carrier(quotient_ring r P))) /\
        (!e. w(ideal_product r t (\P. ideal_pow r P (e P))) =
             cproduct t (\P. w P pow e P))
        ==> cproduct t (\P. vsum(0..E)
                 (\i. (w P * inv(Cx(&(ideal_norm r P)) cpow s)) pow i)) =
            vsum (IMAGE (\e. ideal_product r t (\P. ideal_pow r P (e P)))
                        {e | (!P. P IN t ==> e P <= E) /\
                             (!P. ~(P IN t) ==> e P = 0)})
                 (\j:A->bool. w j * inv(Cx(&(ideal_norm r j)) cpow s))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_VSUM_POW] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{e:(A->bool)->num | (!P. P IN t ==> e P IN 0..E) /\
                                      (!P. ~(P IN t) ==> e P = 0)}` THEN
      ASM_SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG; SUBSET; IN_NUMSEG; LE_0];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:(A->bool)->num`; `f:(A->bool)->num`] THEN
    ASM_SMT_TAC[FUN_EQ_THM; DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[o_THM; DEDEKIND_IDEAL_NORM_PRIME_POWERS;
    CPOW_NPRODUCT; CPOW_NUM_EXP; CPRODUCT_INV; CPRODUCT_MUL; COMPLEX_POW_INV;
    COMPLEX_POW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The finite Euler product over a set t of primes that holds every prime of *)
(* norm <= n differs from the Dirichlet series of w by at most the tail from *)
(* n + 1 of the series of the numbers of ideals of norm m over m^(Re s).     *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_IDEAL_WEIGHT_EULER_PRODUCT_BOUND = prove
 (`!k:A ring (w:(A->bool)->complex) s n t.
        number_field k /\ &1 < Re s /\
        (!j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})
             ==> norm(w j) <= &1) /\
        (!e. w(ideal_product (ring_of_integers k) t
                 (\P. ideal_pow (ring_of_integers k) P (e P))) =
             cproduct t (\P. w P pow e P)) /\
        FINITE t /\
        (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) P <= n ==> P IN t)
        ==> norm(cproduct t
                   (\P. inv(Cx(&1) -
                            w P * inv(Cx(&(ideal_norm (ring_of_integers k) P))
                                      cpow s))) -
                 infsum (from 1)
                   (\m. vsum {j | ring_ideal (ring_of_integers k) j /\
                                  ~(j = {ring_0 k}) /\
                                  ideal_norm (ring_of_integers k) j = m} w /
                        Cx(&m) cpow s))
            <= real_infsum (from (n + 1))
                 (\m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                                  ~(j = {ring_0 k}) /\
                                  ideal_norm (ring_of_integers k) j = m}) /
                      &m rpow Re s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `g = \m. &(CARD {j | ring_ideal (ring_of_integers k) j /\
                        ~(j = {ring_0 k}) /\
                        ideal_norm (ring_of_integers k) (j:A->bool) = m}) /
            &m rpow Re s` THEN
  ABBREV_TAC
   `a = \m. CARD {j | ring_ideal (ring_of_integers k) j /\
                      ~(j = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
  ABBREV_TAC
   `c = \m. vsum {j | ring_ideal (ring_of_integers k) j /\
                      ~(j = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) (j:A->bool) = m}
                 (w:(A->bool)->complex)` THEN
  SUBGOAL_THEN
   `!m. vsum {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (j:A->bool) = m}
             (w:(A->bool)->complex) = (c:num->complex) m`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN t
        ==> FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            2 <= ideal_norm (ring_of_integers k) (P:A->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT; IDEAL_NORM_GT_1;
     PROPER_IDEAL_ALT; prime_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN t
        ==> norm((w:(A->bool)->complex) P *
                 inv(Cx(&(ideal_norm (ring_of_integers k) (P:A->bool)))
                     cpow s)) < &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL]
     THEN
    TRANS_TAC REAL_LET_TRANS
     `norm(inv(Cx(&(ideal_norm (ring_of_integers k) (P:A->bool))) cpow s))`
       THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * y ==> x * y <= y:real`) THEN
      ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    ASM_SMT_TAC[COMPLEX_NORM_INV; REAL_INV_LT_1; NORM_CPOW; REAL_CX; RE_CX; COMPLEX_NORM_CX;
      RPOW_LT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_summable (from 1) g /\ !m. &0 <= (g:num->real) m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IDEAL_DIRICHLET_SUMMABLE; REAL_LE_DIV; RPOW_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `summable (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUMMABLE_COMPARISON THEN EXISTS_TAC `g:num->real` THEN
    ASM_REWRITE_TAC[GSYM REAL_SUMMABLE] THEN EXISTS_TAC `1:num` THEN
    REWRITE_TAC[IN_FROM; GE] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["c"; "g"] THEN ASM_SIMP_TAC[COMPLEX_NORM_DIV; NORM_CPOW; REAL_CX; RE_CX;
      REAL_OF_NUM_LT; LE_1; COMPLEX_NORM_CX; REAL_ABS_NUM; real_div] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y * &1 ==> x <= y:real`) THEN
    MATCH_MP_TAC VSUM_NORM_BOUND THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
             ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM; SUBSET; IN_ELIM_THM; LE_REFL];
      ASM_SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!E. n <= E
        ==> norm(cproduct t (\P. vsum(0..E)
                   (\i. ((w:(A->bool)->complex) P *
                         inv(Cx(&(ideal_norm (ring_of_integers k)
                                   (P:A->bool))) cpow s)) pow i)) -
                 infsum (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s))
            <= real_infsum (from (n + 1)) g`
  ASSUME_TAC THENL
   [X_GEN_TAC `E:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IDEAL_WEIGHT_FINITE_EULER_PRODUCT; RING_OF_INTEGERS] THEN
    ABBREV_TAC
     `EF = {e | (!P. P IN t ==> e P <= E) /\
               (!P:A->bool. ~(P IN t) ==> e P = 0)}` THEN
    ABBREV_TAC
     `IM = IMAGE (\e. ideal_product (ring_of_integers k) t
                       (\P:A->bool. ideal_pow (ring_of_integers k) P (e P)))
                 EF` THEN
    SUBGOAL_THEN `FINITE(EF:((A->bool)->num)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{e:(A->bool)->num | (!P. P IN t ==> e P IN 0..E) /\
                                      (!P. ~(P IN t) ==> e P = 0)}` THEN
      ASM_SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG; SUBSET; IN_NUMSEG; LE_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(IM:(A->bool)->bool) /\
      !j. j IN IM
          ==> ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
              FINITE(ring_carrier(quotient_ring (ring_of_integers k) j)) /\
              1 <= ideal_norm (ring_of_integers k) j`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "IM" THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `e:(A->bool)->num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:(A->bool)->bool`;
                     `e:(A->bool)->num`]
        DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
      ASM_SMT_TAC[RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_QUOTIENT; IDEAL_NORM_POS];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o
      ISPEC `ideal_norm (ring_of_integers k):(A->bool)->num` o
      MATCH_MP UPPER_BOUND_FINITE_SET) THEN
    DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
    ABBREV_TAC
     `b = \m. CARD {j | j IN IM /\
                        ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
    SUBGOAL_THEN
     `!m. m <= n
          ==> {j | j IN IM /\ ideal_norm (ring_of_integers k) j = m} =
              {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                   ideal_norm (ring_of_integers k) (j:A->bool) = m}`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [ASM_SMT_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC_ALL NUMBER_FIELD_IDEAL_PRIME_POWER_PRODUCT) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:(A->bool)->num` STRIP_ASSUME_TAC) THEN
        EXPAND_TAC "IM" THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `e:(A->bool)->num` THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN CONJ_TAC THENL
         [ASM_SMT_TAC[IDEAL_PRODUCT_SUPERSET; RING_IDEAL_IDEAL_POW; IDEAL_POW_0];
          EXPAND_TAC "EF" THEN ASM_SMT_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m. m <= n ==> (b:num->num) m = (a:num->num) m`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. 1 <= m
          ==> norm(vsum {j | j IN IM /\
                             ideal_norm (ring_of_integers k) (j:A->bool) = m}
                     (\j. (w:(A->bool)->complex) j * inv(Cx(&m) cpow s)) -
                   (c:num->complex) m / Cx(&m) cpow s)
              <= (&((a:num->num) m) - &((b:num->num) m)) / &m rpow Re s`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `FINITE {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                    ideal_norm (ring_of_integers k) (j:A->bool) = m}`
      ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
               ideal_norm (ring_of_integers k) (j:A->bool) <= m}` THEN
        ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM; SUBSET; IN_ELIM_THM; LE_REFL];
        ALL_TAC] THEN
      ABBREV_TAC
       `F1 = {j | j IN IM /\
                  ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
      ABBREV_TAC
       `F0 = {j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                  ideal_norm (ring_of_integers k) (j:A->bool) = m}` THEN
      SUBGOAL_THEN `FINITE(F0:(A->bool)->bool) /\ F1 SUBSET F0`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(c:num->complex) m = vsum F0 (w:(A->bool)->complex) /\
        (a:num->num) m = CARD(F0:(A->bool)->bool) /\
        (b:num->num) m = CARD(F1:(A->bool)->bool)`
      (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
       [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"; "F0"; "F1"] THEN REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_SUBSET; complex_div; GSYM COMPLEX_SUB_RDISTRIB;
        COMPLEX_NORM_MUL; COMPLEX_NORM_INV; NORM_CPOW; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1;
        COMPLEX_NORM_CX; REAL_ABS_NUM; real_div] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_POS] THEN
      ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_SIMP_TAC[GSYM VSUM_DIFF; REAL_OF_NUM_SUB; CARD_SUBSET;
        GSYM CARD_DIFF] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y * &1 ==> x <= y:real`) THEN
      MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
      EXPAND_TAC "F0" THEN ASM_SIMP_TAC[IN_DIFF; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC
     `\N. vsum (IM:(A->bool)->bool)
            (\j. (w:(A->bool)->complex) j *
                 inv(Cx(&(ideal_norm (ring_of_integers k) j)) cpow s)) -
          vsum(1..N) (\m. (c:num->complex) m / Cx(&m) cpow s)` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
      UNDISCH_TAC
       `summable (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s)` THEN
      REWRITE_TAC[GSYM SUMS_INFSUM; sums; FROM_INTER_NUMSEG];
      ALL_TAC] THEN
    EXISTS_TAC `M + n:num` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ideal_norm (ring_of_integers k):(A->bool)->num`;
                   `\j. (w:(A->bool)->complex) j *
                        inv(Cx(&(ideal_norm (ring_of_integers k) j)) cpow s)`;
                   `IM:(A->bool)->bool`; `1..N`] VSUM_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
      ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_NORM o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z:real`) THEN
    TRANS_TAC REAL_LE_TRANS
     `sum(1..N) (\m. (&((a:num->num) m) - &((b:num->num) m)) /
                     &m rpow Re s)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_LE_NUMSEG];
      ALL_TAC] THEN
    SUBGOAL_THEN `N:num = n + (N - n)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[SUM_ADD_SPLIT; ARITH_RULE `1 <= (n:num) + 1`] THEN
    SUBGOAL_THEN
     `sum(1..n) (\m. (&((a:num->num) m) - &((b:num->num) m)) /
                     &m rpow Re s) = &0`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[SUM_EQ_0_NUMSEG; REAL_SUB_REFL; real_div; REAL_MUL_LZERO];
      REWRITE_TAC[REAL_ADD_LID]] THEN
    TRANS_TAC REAL_LE_TRANS `sum(n + 1..n + (N - n)) (g:num->real)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE_NUMSEG THEN ASM_SMT_TAC[real_div; REAL_LE_RMUL; REAL_LE_INV_EQ;
       RPOW_POS_LE];
      MP_TAC(ISPECL [`g:num->real`; `from (n + 1)`; `n + (N - n):num`]
        REAL_PARTIAL_SUMS_LE_INFSUM) THEN
      ASM_SMT_TAC[FROM_INTER_NUMSEG; REAL_SUMMABLE_FROM_ELSEWHERE_EQ]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC
   `\E. cproduct t (\P. vsum(0..E)
          (\i. ((w:(A->bool)->complex) P *
                inv(Cx(&(ideal_norm (ring_of_integers k) (P:A->bool)))
                    cpow s)) pow i)) -
        infsum (from 1) (\m. (c:num->complex) m / Cx(&m) cpow s)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
  CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_CPRODUCT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `0:num` o MATCH_MP SUMS_GP) THEN
  ASM_SIMP_TAC[sums; FROM_0; INTER_UNIV; complex_pow; complex_div; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A product over the primes containing an ideal of powers c Q to the        *)
(* valuations of the ideal, for the product of the P^(e P) over a finite set *)
(* t of nonzero primes: the product over t of the c P^(e P).                 *)
(* ------------------------------------------------------------------------- *)

let IDEAL_VALUATION_WEIGHT_PRIME_POWERS = prove
 (`!r t (e:(A->bool)->num) (c:(A->bool)->complex).
        dedekind_domain r /\ FINITE t /\
        (!P. P IN t ==> prime_ideal r P /\ ~(P = {ring_0 r}))
        ==> cproduct {Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\
                          ideal_product r t (\P. ideal_pow r P (e P))
                          SUBSET Q}
              (\Q. c Q pow ideal_valuation r Q
                             (ideal_product r t (\P. ideal_pow r P (e P)))) =
            cproduct t (\P. c P pow e P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_IDEAL_PRODUCT_PRIME_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = ideal_product r t (\P:A->bool. ideal_pow r P (e P))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\ J SUBSET Q} =
    {P:A->bool | P IN t /\ ~(e P = 0)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IDEAL_VALUATION_EQ_0];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cproduct {P:A->bool | P IN t /\ ~(e P = 0)} (\P. c P pow e P)` THEN
  ASM_SMT_TAC[CPRODUCT_EQ; CPRODUCT_SUPERSET; complex_pow]);;

let NUMBER_FIELD_IDEAL_WEIGHT_EULER_PRODUCT_TAIL = prove
 (`!g:num->real.
        real_summable (from 1) g
        ==> ((\n. real_infsum (from (n + 1)) g) ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM REAL_SUMS_INFSUM]) THEN
  ABBREV_TAC `L = real_infsum (from 1) (g:num->real)` THEN DISCH_TAC THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\n. L - sum(1..n) (g:num->real)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    ASM_SMT_TAC[REAL_INFSUM_UNIQUE; REAL_SUMS_OFFSET];
    SUBST1_TAC(REAL_ARITH `&0 = (L:real) - L`) THEN
    MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[REALLIM_CONST; GSYM REAL_SERIES_FROM]]);;

(* ------------------------------------------------------------------------- *)
(* The ideal value of an Artin character on a product of prime powers and on *)
(* a prime.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ARTIN_IDEAL_VALUE_PRIME_POWERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) t
    (e:(A->bool)->num).
        number_field k /\ FINITE t /\
        (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}))
        ==> artin_ideal_value (k,l) h psi
              (ideal_product (ring_of_integers k) t
                 (\P. ideal_pow (ring_of_integers k) P (e P))) =
            cproduct t (\P. artin_local_value (k,l) h psi P pow e P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artin_ideal_value] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `t:(A->bool)->bool`;
                 `e:(A->bool)->num`;
                 `artin_local_value (k,l) (h:A->B) psi`]
    IDEAL_VALUATION_WEIGHT_PRIME_POWERS) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let ARTIN_IDEAL_VALUE_PRIME = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> artin_ideal_value (k,l) h psi P =
            artin_local_value (k,l) h psi P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `psi:(B->B)->complex`;
                 `{P:A->bool}`; `\Q:A->bool. 1`]
    ARTIN_IDEAL_VALUE_PRIME_POWERS) THEN
  ASM_SIMP_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY; CPRODUCT_SING;
               IDEAL_PRODUCT_SING; IDEAL_POW_1; PRIME_IMP_RING_IDEAL;
               COMPLEX_POW_1]);;

(* ------------------------------------------------------------------------- *)
(* Products of factors >= 1 are monotone in the index set; N(P)^(-x) lies in *)
(* (0,1/2); a finite product of Euler factors of the Dedekind zeta function  *)
(* at real s > 1 is at most Re zeta_k(s).                                    *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_MONO_SUBSET_GE_1 = prove
 (`!(f:A->real) s t.
        FINITE t /\ s SUBSET t /\ (!x. x IN t ==> &1 <= f x)
        ==> product s f <= product t f`,
  ASM_SMT_TAC[PRODUCT_SUPERSET_LE]);;

let NUMBER_FIELD_PRIME_NORM_RPOW_NEG = prove
 (`!(k:A ring) P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ &1 < x
        ==> &2 <= &(ideal_norm (ring_of_integers k) P) /\
            &(ideal_norm (ring_of_integers k) P) rpow (--x) = inv(&(ideal_norm
                (ring_of_integers k) P) rpow x) /\
            &1 < &(ideal_norm (ring_of_integers k) P) rpow x /\
            &0 < &(ideal_norm (ring_of_integers k) P) rpow (--x) /\
            &(ideal_norm (ring_of_integers k) P) rpow (--x) < &1 / &2 /\
            &0 < inv(&(ideal_norm (ring_of_integers k) P) rpow x) /\
            inv(&(ideal_norm (ring_of_integers k) P) rpow x) < &1 / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RPOW_NEG] THEN
  SUBGOAL_THEN `&2 < &(ideal_norm (ring_of_integers (k:A ring)) P) rpow x`
      ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `&(ideal_norm (ring_of_integers (k:A ring)) P) rpow &1` THEN
        ASM_SMT_TAC[RPOW_POW; RPOW_MONO_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_INV; REAL_LT_INV2]);;

let ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT_B2A_ZETA_PARTIAL_PRODUCT_LE = prove
 (`!k:A ring s t.
        number_field k /\ &1 < s /\ FINITE t /\
        (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}))
        ==> product t (\P. inv(&1 - inv(&(ideal_norm (ring_of_integers k) P)
                                        rpow s)))
            <= Re(dedekind_zeta k (Cx s))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
  EXISTS_TAC
   `\n. product {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                     ~(P = {ring_0 k}) /\
                     ideal_norm (ring_of_integers k) P <= n}
                (\P:A->bool. inv(&1 - inv(&(ideal_norm (ring_of_integers k) P)
                    rpow s)))` THEN
  ASM_SIMP_TAC[DEDEKIND_ZETA_EULER_PRODUCT_REAL; TRIVIAL_LIMIT_SEQUENTIALLY;
    EVENTUALLY_SEQUENTIALLY] THEN
  MP_TAC(ISPECL
   [`\q:A->bool. ideal_norm (ring_of_integers (k:A ring)) q`;
    `t:(A->bool)->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SMT_TAC[PRODUCT_MONO_SUBSET_GE_1;
    NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM;
    NUMBER_FIELD_PRIME_NORM_RPOW_NEG; REAL_INV_1_LE]);;

the_interface := artinabelian_euler_interface;;
