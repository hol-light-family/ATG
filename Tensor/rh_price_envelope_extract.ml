(* ========================================================================= *)
(* The orbit cone of a function p on a commutative monoid (the functions     *)
(* satisfying every homogeneous linear inequality satisfied by all shifts of *)
(* p), its basic inequalities, and multiplicative extraction: a normalized   *)
(* multiplicative function in the orbit cone realizing the growth of p along *)
(* the powers of one element (RH_ENVELOPE_ORBIT_CONE_EXTRACT).               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The commutative monoid is a carrier set ms:M->bool with an operation   *)
(*    mul:M->M->M (and a unit one where needed); functions on M matter on    *)
(*    ms only. The monoid laws are hypotheses of the theorems that use them  *)
(*    (RH_ENVELOPE_ORBIT_CONE_BOUND, _EXTRACT).                              *)
(*  - rh_envelope_orbit_cone ms mul p q quantifies over finite index sets    *)
(*    J:num->bool (every finite set is in bijection with one). The form for  *)
(*    a finite index set of any type is RH_ENVELOPE_ORBIT_CONE_ANY.          *)
(*  - A normalized multiplicative function is a function q with q one = &1   *)
(*    and q (mul y w) = q y times q w on ms.                                 *)
(*  - The power x^n is ITER n (mul x) one; for all large n is written with   *)
(*    an explicit N in RH_ENVELOPE_ORBIT_CONE_EXTRACT.                       *)
(*  - The extraction is TR_SCHANUEL_THERMAL_PRICE_EXTRACT_FIND of            *)
(*    Tensor/tr_schanuel_thermal_price_eigenvector.ml.                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_thermal_price_eigenvector.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_envelope_orbit_cone = new_definition
 `rh_envelope_orbit_cone (ms:M->bool) (mul:M->M->M) (p:M->real) (q:M->real) <=>
    !(J:num->bool) a b x y.
        FINITE J /\ x IN ms /\ (!i. i IN J ==> y i IN ms) /\
        (!t. t IN ms ==> a * p (mul x t) <= sum J (\i. b i * p (mul (y i) t)))
        ==> a * q x <= sum J (\i. b i * q (y i))`;;

let RH_ENVELOPE_SUM_REINDEX = prove
 (`!J:K->bool.
        FINITE J
        ==> ?(g:num->K) n.
              (!m. m < n ==> g m IN J) /\
              (!h:K->real. sum J h = sum {m | m < n} (\m. h (g m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`J:K->bool`; `CARD(J:K->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->K` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`g:num->K`; `CARD(J:K->bool)`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:K->real` THEN
  SUBGOAL_THEN `J = IMAGE (g:num->K) {m | m < CARD(J:K->bool)}`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_IMAGE; o_DEF]);;

let RH_ENVELOPE_ORBIT_CONE_ANY = prove
 (`!(ms:M->bool) mul p q (J:K->bool) a b x y.
        rh_envelope_orbit_cone ms mul p q /\
        FINITE J /\ x IN ms /\ (!i. i IN J ==> y i IN ms) /\
        (!t. t IN ms ==> a * p (mul x t) <= sum J (\i. b i * p (mul (y i) t)))
        ==> a * q x <= sum J (\i. b i * q (y i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_envelope_orbit_cone] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ENVELOPE_SUM_REINDEX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->K` (X_CHOOSE_THEN `n:num`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`{m:num | m < n}`; `a:real`; `\m. (b:K->real) ((g:num->K) m)`; `x:M`;
    `\m. (y:K->M) ((g:num->K) m)`]) THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT]);;

let RH_ENVELOPE_ORBIT_CONE_COEFF_LE = prove
 (`!(ms:M->bool) mul p q a b x y.
        rh_envelope_orbit_cone ms mul p q /\ x IN ms /\ y IN ms /\
        (!t. t IN ms ==> a * p (mul x t) <= b * p (mul y t))
        ==> a * q x <= b * q y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_envelope_orbit_cone] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`{0:num}`; `a:real`; `\i:num. (b:real)`; `x:M`; `\i:num. (y:M)`]) THEN
  ASM_SIMP_TAC[SUM_SING; FINITE_SING]);;

let RH_ENVELOPE_ORBIT_CONE_LE_MUL = prove
 (`!(ms:M->bool) mul p q b x y.
        rh_envelope_orbit_cone ms mul p q /\ x IN ms /\ y IN ms /\
        (!t. t IN ms ==> p (mul x t) <= b * p (mul y t))
        ==> q x <= b * q y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ms:M->bool`; `mul:M->M->M`; `p:M->real`; `q:M->real`;
                 `&1`; `b:real`; `x:M`; `y:M`]
    RH_ENVELOPE_ORBIT_CONE_COEFF_LE) THEN
  ASM_SIMP_TAC[REAL_MUL_LID]);;

let RH_ENVELOPE_ORBIT_CONE_LE = prove
 (`!(ms:M->bool) mul p q x y.
        rh_envelope_orbit_cone ms mul p q /\ x IN ms /\ y IN ms /\
        (!t. t IN ms ==> p (mul x t) <= p (mul y t))
        ==> q x <= q y`,
  ASM_SMT_TAC[RH_ENVELOPE_ORBIT_CONE_LE_MUL; REAL_MUL_LID]);;

let RH_ENVELOPE_ORBIT_CONE_BOUND = prove
 (`!(ms:M->bool) mul one p q x b.
        rh_envelope_orbit_cone ms mul p q /\
        one IN ms /\ (!t. t IN ms ==> mul one t = t) /\ q one = &1 /\
        x IN ms /\ (!t. t IN ms ==> p (mul x t) <= b * p t)
        ==> q x <= b`,
  ASM_SMT_TAC[RH_ENVELOPE_ORBIT_CONE_LE_MUL]);;

let RH_ENVELOPE_ORBIT_CONE_LE_SUM = prove
 (`!(ms:M->bool) mul p q (J:K->bool) x y.
        rh_envelope_orbit_cone ms mul p q /\
        FINITE J /\ x IN ms /\ (!i. i IN J ==> y i IN ms) /\
        (!t. t IN ms ==> p (mul x t) <= sum J (\i. p (mul (y i) t)))
        ==> q x <= sum J (\i. q (y i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ms:M->bool`; `mul:M->M->M`; `p:M->real`; `q:M->real`;
                 `J:K->bool`; `&1`; `\i:K. &1`; `x:M`; `y:K->M`]
    RH_ENVELOPE_ORBIT_CONE_ANY) THEN
  ASM_SIMP_TAC[REAL_MUL_LID]);;

let RH_ENVELOPE_ORBIT_CONE_NONNEG = prove
 (`!(ms:M->bool) mul p q x.
        rh_envelope_orbit_cone ms mul p q /\
        (!y w. y IN ms /\ w IN ms ==> mul y w IN ms) /\
        (!y. y IN ms ==> &0 <= p y) /\ x IN ms
        ==> &0 <= q x`,
  ASM_SMT_TAC[RH_ENVELOPE_ORBIT_CONE_COEFF_LE; REAL_MUL_LID]);;

let RH_ENVELOPE_ORBIT_CONE_REFL = prove
 (`!(ms:M->bool) mul one p.
        one IN ms /\ (!t. t IN ms ==> mul t one = t)
        ==> rh_envelope_orbit_cone ms mul p p`,
  MAP_EVERY X_GEN_TAC [`ms:M->bool`; `mul:M->M->M`; `e:M`; `p:M->real`] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_envelope_orbit_cone] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:M`) THEN
  ASM_SMT_TAC[SUM_EQ]);;

let RH_ENVELOPE_ORBIT_CONE_CLOSED = prove
 (`!(ms:M->bool) mul p.
        closed_in (product_topology ms (\i. euclideanreal))
                  {q | EXTENSIONAL ms q /\ rh_envelope_orbit_cone ms mul p q}`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `top = product_topology (ms:M->bool) (\i. euclideanreal)` THEN
  SUBGOAL_THEN `topspace top = {q:M->real | EXTENSIONAL ms q}` ASSUME_TAC THENL
   [EXPAND_TAC "top" THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; o_DEF;
                TOPSPACE_EUCLIDEANREAL; IN_UNIV];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = \(J:num->bool,a:real,b:num->real,x:M,y:num->M).
          {q:M->real | q IN topspace top /\
                       (FINITE J /\ x IN ms /\ (!i. i IN J ==> y i IN ms) /\
                        (!t. t IN ms ==> a * (p:M->real) ((mul:M->M->M) x t) <=
                                         sum J (\i. b i * p (mul (y i) t)))
                        ==> a * q x <= sum J (\i. b i * q (y i)))}` THEN
  SUBGOAL_THEN
   `{q:M->real | EXTENSIONAL ms q /\
                 rh_envelope_orbit_cone ms (mul:M->M->M) (p:M->real) q} =
    INTERS (IMAGE (S:(num->bool)#real#(num->real)#M#(num->M)->(M->real)->bool)
                  (:(num->bool)#real#(num->real)#M#(num->M)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTERS_IMAGE; IN_UNIV; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `q:M->real` THEN EXPAND_TAC "S" THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; rh_envelope_orbit_cone] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTERS THEN
  REWRITE_TAC[IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY; FORALL_IN_IMAGE; IN_UNIV;
    FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`J:num->bool`; `a:real`; `b:num->real`; `x:M`;
                       `y:num->M`] THEN
  EXPAND_TAC "S" THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `FINITE (J:num->bool) /\ (x:M) IN ms /\ (!i. i IN J ==> (y:num->M) i IN ms) /\
    (!t. t IN ms ==> a * (p:M->real) ((mul:M->M->M) x t) <=
                     sum J (\i. b i * p (mul (y i) t)))` THEN
  POP_ASSUM(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [ALL_TAC; REWRITE_TAC[SET_RULE `{x:M->real | x IN s} = s`; CLOSED_IN_TOPSPACE]] THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_REAL_LE THEN
  SUBGOAL_THEN `!k:M. k IN ms ==> continuous_map (top,euclideanreal) (\q:M->real. q k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_SMT_TAC[CONTINUOUS_MAP_REAL_LMUL]]);;

let RH_ENVELOPE_ORBIT_CONE_IS_EXTRACT = prove
 (`!(ms:M->bool) mul e p.
        e IN ms /\
        (!y w. y IN ms /\ w IN ms ==> mul y w IN ms) /\
        (!y w u. y IN ms /\ w IN ms /\ u IN ms
                 ==> mul y (mul w u) = mul (mul y w) u) /\
        (!y w. y IN ms /\ w IN ms ==> mul y w = mul w y) /\
        (!y. y IN ms ==> mul e y = y) /\
        (!y. y IN ms ==> &0 <= p y) /\
        (!y. y IN ms ==> ?C. !t. t IN ms ==> p (mul y t) <= C * p t)
        ==> tr_schanuel_thermal_price_extract ms
              (rh_envelope_orbit_cone ms mul p) e mul`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cl")
   (CONJUNCTS_THEN2 (LABEL_TAC "assoc") (CONJUNCTS_THEN2 (LABEL_TAC "comm")
    (CONJUNCTS_THEN2 (LABEL_TAC "lunit") (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "bd"))))))) THEN
  SUBGOAL_THEN `!y. y IN ms ==> (mul:M->M->M) y e = y` (LABEL_TAC "runit")
  THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z w t. z IN ms /\ w IN ms /\ t IN ms
                        ==> (mul:M->M->M) w (mul z t) = mul (mul z w) t`
  (LABEL_TAC "swap") THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[tr_schanuel_thermal_price_extract;
    RH_ENVELOPE_ORBIT_CONE_CLOSED] THEN REPEAT CONJ_TAC THENL
   [(* locality *)
    MAP_EVERY X_GEN_TAC [`q1:M->real`; `q2:M->real`] THEN
    REWRITE_TAC[rh_envelope_orbit_cone] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(q2:M->real) x = q1 x /\
                  sum J (\i. b i * q2 ((y:num->M) i)) =
                  sum J (\i. b i * q1 (y i))`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[SUM_EQ];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* nonneg *)
    ASM_SMT_TAC[RH_ENVELOPE_ORBIT_CONE_NONNEG];
    (* scalar multiples *)
    MAP_EVERY X_GEN_TAC [`q1:M->real`; `c:real`] THEN
    REWRITE_TAC[rh_envelope_orbit_cone] THEN STRIP_TAC THEN
    REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[REAL_ARITH `a * c * q = c * (a * q)`] THEN
    REWRITE_TAC[SUM_LMUL] THEN ASM_SMT_TAC[REAL_LE_LMUL];
    (* add *)
    MAP_EVERY X_GEN_TAC [`q1:M->real`; `q2:M->real`] THEN
    REWRITE_TAC[rh_envelope_orbit_cone] THEN STRIP_TAC THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD] THEN
    ASM_SMT_TAC[];
    (* shift *)
    MAP_EVERY X_GEN_TAC [`q1:M->real`; `z:M`] THEN
    REWRITE_TAC[rh_envelope_orbit_cone] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`J:num->bool`; `a:real`; `b:num->real`; `(mul:M->M->M) z x`;
      `\i. (mul:M->M->M) z ((y:num->M) i)`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:M` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(mul:M->M->M) z t`) THEN
    ANTS_TAC THENL [USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(mul:M->M->M) x (mul z t) = mul (mul z x) t /\
                  sum J (\i. b i * (p:M->real) (mul ((y:num->M) i) (mul z t))) =
                  sum J (\i. b i * p (mul (mul z (y i)) t))`
    (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[SUM_EQ];
    (* unit *)
    ASM_SMT_TAC[];
    (* commute *)
    ASM_SMT_TAC[];
    (* bound *)
    X_GEN_TAC `z:M` THEN DISCH_TAC THEN
    USE_THEN "bd" (MP_TAC o SPEC `z:M`) THEN
    ASM_SMT_TAC[RH_ENVELOPE_ORBIT_CONE_LE_MUL]]);;

let RH_ENVELOPE_ORBIT_CONE_EXTRACT = prove
 (`!(ms:M->bool) mul one p x.
        one IN ms /\
        (!y w. y IN ms /\ w IN ms ==> mul y w IN ms) /\
        (!y w u. y IN ms /\ w IN ms /\ u IN ms
                 ==> mul y (mul w u) = mul (mul y w) u) /\
        (!y w. y IN ms /\ w IN ms ==> mul y w = mul w y) /\
        (!y. y IN ms ==> mul one y = y) /\
        (!y. y IN ms ==> &0 <= p y) /\ p one = &1 /\
        (!y. y IN ms ==> ?C. !t. t IN ms ==> p (mul y t) <= C * p t) /\
        x IN ms
        ==> ?q. rh_envelope_orbit_cone ms mul p q /\
                q one = &1 /\
                (!y w. y IN ms /\ w IN ms ==> q (mul y w) = q y * q w) /\
                !b. q x < b
                    ==> ?N. !n. N <= n ==> p (ITER n (mul x) one) < b pow n`,
  MAP_EVERY X_GEN_TAC [`ms:M->bool`; `mul:M->M->M`; `e:M`; `p:M->real`;
                       `x:M`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ms:M->bool`; `rh_envelope_orbit_cone (ms:M->bool) mul p`;
                 `e:M`; `mul:M->M->M`; `p:M->real`; `x:M`]
    TR_SCHANUEL_THERMAL_PRICE_EXTRACT_FIND) THEN
  REWRITE_TAC[tr_schanuel_thermal_price_extract_slice; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_ENVELOPE_ORBIT_CONE_IS_EXTRACT;
    RH_ENVELOPE_ORBIT_CONE_REFL]);;
