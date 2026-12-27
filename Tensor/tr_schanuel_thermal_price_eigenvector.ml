(* ========================================================================= *)
(* Common eigenvector lemma (multiplicative extraction, in the spirit of     *)
(* Perron-Frobenius): a closed cone of nonnegative functions on X, closed    *)
(* under the shifts of a commuting action with unit e and with orbit         *)
(* coordinates bounded by multiples of the coordinate at e, contains a       *)
(* normalized multiplicative function realizing (at least) the growth rate   *)
(* of a given element along one orbit                                        *)
(* (TR_SCHANUEL_THERMAL_PRICE_EXTRACT_FIND).                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The set X is a carrier set xs:X->bool (with xs = (:X) for a whole      *)
(*    type); functions p:X->real matter on xs only, and the topology on      *)
(*    them is product_topology xs (\i. euclideanreal), whose points are      *)
(*    the functions EXTENSIONAL on xs.                                       *)
(*  - The cone with its action is the predicate                              *)
(*    tr_schanuel_thermal_price_extract xs ok e act on the data              *)
(*    ok:(X->real)->bool, e:X, act:X->X->X. It contains the conditions       *)
(*    with all quantifiers over X restricted to xs, the typing               *)
(*    e IN xs and act xs xs SUBSET xs, and the locality of ok (ok depends    *)
(*    only on the values on xs); closedness is the closedness of the         *)
(*    functions EXTENSIONAL on xs that satisfy ok. The multiple of p by c    *)
(*    is (\y. c * p y), the sum of p and q is (\y. p y + q y), the shift     *)
(*    of p by x is (\y. p (act x y)).                                        *)
(*  - The normalized functions are the slice                                 *)
(*    tr_schanuel_thermal_price_extract_slice ok e; its compactness is       *)
(*    the compactness of its functions EXTENSIONAL on xs                     *)
(*    (TR_SCHANUEL_THERMAL_PRICE_EXTRACT_COMPACT).                           *)
(*  - The n-th iterate of act x at e is ITER n (act x) e. The growth         *)
(*    (b^n <= p (ITER n (act x) e) for infinitely many n) is                 *)
(*    tr_schanuel_thermal_price_extract_growth e act p x b; the eventual     *)
(*    bound of TR_SCHANUEL_THERMAL_PRICE_EXTRACT_FIND has an explicit N.     *)
(*  - TR_SCHANUEL_THERMAL_PRICE_EXTRACT_FIND is used in                      *)
(*    Tensor/rh_price_envelope_extract.ml. The other lemmas                  *)
(*    TR_SCHANUEL_THERMAL_PRICE_EXTRACT_... are steps of its proof and       *)
(*    internal.                                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/metric.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_schanuel_thermal_price_extract = new_definition
 `tr_schanuel_thermal_price_extract (xs:X->bool) (ok:(X->real)->bool) (e:X)
                                    (act:X->X->X) <=>
        e IN xs /\
        (!x y. x IN xs /\ y IN xs ==> act x y IN xs) /\
        (!p q. ok p /\ (!y. y IN xs ==> p y = q y) ==> ok q) /\
        (!p y. ok p /\ y IN xs ==> &0 <= p y) /\
        (!p c. ok p /\ &0 <= c ==> ok (\y. c * p y)) /\
        (!p q. ok p /\ ok q ==> ok (\y. p y + q y)) /\
        (!p x. ok p /\ x IN xs ==> ok (\y. p (act x y))) /\
        (!p x. ok p /\ x IN xs ==> p (act x e) = p x) /\
        (!p x y w. ok p /\ x IN xs /\ y IN xs /\ w IN xs
                   ==> p (act x (act y w)) = p (act y (act x w))) /\
        (!x. x IN xs ==> ?C. !p. ok p ==> p x <= C * p e) /\
        closed_in (product_topology xs (\i. euclideanreal))
                  {p | EXTENSIONAL xs p /\ ok p}`;;

let tr_schanuel_thermal_price_extract_slice = new_definition
 `tr_schanuel_thermal_price_extract_slice (ok:(X->real)->bool) (e:X) =
        {p | ok p /\ p e = &1}`;;

(* Labels the clauses of a hypothesis tr_schanuel_thermal_price_extract.     *)
let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_CLAUSES_TAC =
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["e_in"; "act_in"; "ok_ext"; "ok_pos"; "ok_scale"; "ok_add";
           "ok_shift"; "act_e"; "act_comm"; "ok_bound"; "ok_closed"]
          (CONJUNCTS(GEN_REWRITE_RULE I
            [tr_schanuel_thermal_price_extract] th))));;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the product topology on functions EXTENSIONAL on xs.     *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_TOPSPACE = prove
 (`!xs:X->bool.
        topspace (product_topology xs (\i. euclideanreal)) =
        {p | EXTENSIONAL xs p}`,
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEANREAL;
              cartesian_product; IN_UNIV]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_PROJ = prove
 (`!(xs:X->bool) y.
        y IN xs
        ==> continuous_map (product_topology xs (\i. euclideanreal),
                            euclideanreal) (\r. r y)`,
  ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_COMPACT = prove
 (`!(xs:X->bool) ok e act.
        tr_schanuel_thermal_price_extract xs ok e act
        ==> compact_in (product_topology xs (\i. euclideanreal))
                       {p | p IN tr_schanuel_thermal_price_extract_slice ok e /\
                            EXTENSIONAL xs p}`,
  REWRITE_TAC[tr_schanuel_thermal_price_extract_slice; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  TR_SCHANUEL_THERMAL_PRICE_EXTRACT_CLAUSES_TAC THEN
  USE_THEN "ok_bound" (X_CHOOSE_THEN `C:X->real` (LABEL_TAC "C") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  ABBREV_TAC `PT = product_topology (xs:X->bool) (\i. euclideanreal)` THEN
  SUBGOAL_THEN
   `{p | ((ok:(X->real)->bool) p /\ p e = &1) /\ EXTENSIONAL xs p} =
    (({p | EXTENSIONAL xs p /\ ok p} INTER
      {r | r IN topspace PT /\ (\r:X->real. r e) r <= (\r. &1) r}) INTER
     {r | r IN topspace PT /\ (\r. &1) r <= (\r:X->real. r e) r}) INTER
    cartesian_product xs (\x. real_interval[&0,max (&0) (C x)])`
  SUBST1_TAC THENL
   [EXPAND_TAC "PT" THEN
    REWRITE_TAC[TR_SCHANUEL_THERMAL_PRICE_EXTRACT_TOPSPACE; EXTENSION; IN_INTER;
      IN_ELIM_THM; IN_CARTESIAN_PRODUCT; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `p:X->real` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
      X_GEN_TAC `x:X` THEN ASM_SMT_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC) THENL
     [ASM_SMT_TAC[];
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_REAL_LE THEN
      ASM_SMT_TAC[TR_SCHANUEL_THERMAL_PRICE_EXTRACT_PROJ;
        CONTINUOUS_MAP_REAL_CONST];
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_REAL_LE THEN
      ASM_SMT_TAC[TR_SCHANUEL_THERMAL_PRICE_EXTRACT_PROJ;
        CONTINUOUS_MAP_REAL_CONST]];
    ASM_SMT_TAC[COMPACT_IN_CARTESIAN_PRODUCT;
      COMPACT_IN_EUCLIDEANREAL_INTERVAL]]);;

let tr_schanuel_thermal_price_extract_growth = new_definition
 `tr_schanuel_thermal_price_extract_growth (e:X) (act:X->X->X) (p:X->real)
                                           (x:X) (b:real) <=>
        !N. ?n. N <= n /\ b pow n <= p (ITER n (act x) e)`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas for the proof of TR_SCHANUEL_THERMAL_PRICE_EXTRACT_FIND.  *)
(* _EXTRACT_CLUSTER: a sequence in a compact set has a point in every        *)
(* closed set that contains a tail. _EXTRACT_STEP_SEQ: the sequences         *)
(* f n = p o (act x)^n / b^n and t n = f 0 + ... + f n. _EXTRACT_LE_CLOSED   *)
(* and _EXTRACT_HALF_CLOSED: sets of functions given by inequalities         *)
(* between their values are closed. _EXTRACT_STEP: a normalized q that       *)
(* keeps the inequalities a * p z <= c * p (act x' z) of p and is            *)
(* comparable with its shift by x at the ratio b. _EXTRACT_SPLIT_MUL: a      *)
(* normalized q that is comparable with its shift by y at every ratio        *)
(* a > 0 is multiplicative in y.                                             *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_CLUSTER = prove
 (`!(top:A topology) k (g:num->A).
        compact_in top k /\ (!n. g n IN k)
        ==> ?q. q IN k /\
                !N h. closed_in top h /\ (!n. N <= n ==> g n IN h) ==> q IN h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COMPACT_IN_FIP]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (\N. top closure_of (IMAGE (g:num->A) {n | N <= n})) (:num)` o
    CONJUNCT2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE; CLOSED_IN_CLOSURE_OF]; ALL_TAC] THEN
    REWRITE_TAC[FINITE_SUBSET_IMAGE] THEN
    X_GEN_TAC `f':(A->bool)->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `ns:num->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_FINITE]) THEN
    DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; INTERS_IMAGE;
                    IN_ELIM_THM] THEN
    EXISTS_TAC `(g:num->A) M` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE `!s. (x:A) IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `IMAGE (g:num->A) {n | N <= n}` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC CLOSURE_OF_SUBSET THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; INTERS_IMAGE; IN_ELIM_THM;
              IN_UNIV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num` o check (fun th ->
    can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "closure_of")) (concl th))) THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:A) IN s ==> x IN t`) THEN
  ASM_SIMP_TAC[CLOSURE_OF_MINIMAL; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_ITER_IN = prove
 (`!(xs:X->bool) ok e act x.
        tr_schanuel_thermal_price_extract xs ok e act /\ x IN xs
        ==> !n v. v IN xs ==> ITER n (act x) v IN xs`,
  REWRITE_TAC[tr_schanuel_thermal_price_extract] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ITER]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_ITER_OK = prove
 (`!(xs:X->bool) ok e act x.
        tr_schanuel_thermal_price_extract xs ok e act /\ x IN xs
        ==> !n r. ok r ==> ok (\y. r (ITER n (act x) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TR_SCHANUEL_THERMAL_PRICE_EXTRACT_CLAUSES_TAC THEN
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[ITER; ETA_AX];
    ALL_TAC] THEN
  USE_THEN "ok_ext" MATCH_MP_TAC THEN
  EXISTS_TAC `\y. (r:X->real) (ITER n ((act:X->X->X) x) (act x y))` THEN
  REWRITE_TAC[ITER_ALT] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_ITER_COMMUTE = prove
 (`!(xs:X->bool) ok e act x x'.
        tr_schanuel_thermal_price_extract xs ok e act /\ x IN xs /\ x' IN xs
        ==> !n r u. ok r /\ u IN xs
                    ==> r (act x' (ITER n (act x) u)) =
                        r (ITER n (act x) (act x' u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TR_SCHANUEL_THERMAL_PRICE_EXTRACT_CLAUSES_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THEN
  ASM_SMT_TAC[TR_SCHANUEL_THERMAL_PRICE_EXTRACT_ITER_IN]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_STEP_SEQ = prove
 (`!(xs:X->bool) ok e act p x b f t.
        tr_schanuel_thermal_price_extract xs ok e act /\
        ok p /\ p e = &1 /\ x IN xs /\ &0 < b /\
        (!n y. f n y = p (ITER n (act x) y) / b pow n) /\
        (!n y. t n y = sum (0..n) (\i. f i y))
        ==> (!n. ok (f n)) /\ (!n. ok (t n)) /\
            (!n y. y IN xs ==> &0 <= f n y) /\
            (!n. &1 <= t n e) /\
            (!n y. t (SUC n) y = t n y + f (SUC n) y) /\
            (!y. t 0 y = p y) /\
            (!n x' a c.
                x' IN xs /\ (!z. z IN xs ==> a * p z <= c * p (act x' z))
                ==> !z. z IN xs ==> a * t n z <= c * t n (act x' z)) /\
            (!n y. y IN xs
                   ==> t n (act x y) = b * (t n y + f (SUC n) y - p y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let fdef = el 5 ths and tdef = el 6 ths in
    MAP_EVERY ASSUME_TAC (butlast(butlast ths)) THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_THERMAL_PRICE_EXTRACT_ITER_IN) THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_THERMAL_PRICE_EXTRACT_ITER_OK) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    TR_SCHANUEL_THERMAL_PRICE_EXTRACT_CLAUSES_TAC THEN
    SUBGOAL_THEN `!n. &0 < b pow n` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. (ok:(X->real)->bool) ((f:num->X->real) n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN USE_THEN "ok_ext" MATCH_MP_TAC THEN
      EXISTS_TAC
       `\y. inv(b pow n) * (\y. p (ITER n ((act:X->X->X) x) y)) y` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
        REPEAT STRIP_TAC THEN REWRITE_TAC[fdef; real_div] THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n y. y IN xs ==> &0 <= (f:num->X->real) n y` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y. (f:num->X->real) 0 y = p y` ASSUME_TAC THENL
     [REWRITE_TAC[fdef; ITER; real_pow; REAL_DIV_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i y. y IN xs
            ==> (f:num->X->real) i ((act:X->X->X) x y) = b * f (SUC i) y`
    (LABEL_TAC "fstep") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[fdef; ITER_ALT; real_pow; real_div;
        REAL_INV_MUL] THEN
      SUBGOAL_THEN `~(b = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m x' a c z. x' IN xs /\
                   (!z. z IN xs ==> a * p z <= c * p ((act:X->X->X) x' z)) /\
                   z IN xs
                   ==> a * (f:num->X->real) m z <= c * f m (act x' z)`
    (LABEL_TAC "fmono") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[fdef] THEN
      MP_TAC(SPEC_ALL TR_SCHANUEL_THERMAL_PRICE_EXTRACT_ITER_COMMUTE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`m:num`; `p:X->real`; `z:X`]) THEN
      ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_LE_INV_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n y. (t:num->X->real) (SUC n) y = t n y + f (SUC n) y`
    ASSUME_TAC THENL
     [REWRITE_TAC[tdef; SUM_CLAUSES_NUMSEG; LE_0]; ALL_TAC] THEN
    SUBGOAL_THEN `!y. (t:num->X->real) 0 y = p y` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[tdef; SUM_SING_NUMSEG]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!n. (ok:(X->real)->bool) ((t:num->X->real) n)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN USE_THEN "ok_ext" MATCH_MP_TAC THENL
       [EXISTS_TAC `p:X->real` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `\y. (t:num->X->real) n y + f (SUC n) y` THEN
        ASM_SIMP_TAC[ETA_AX]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [INDUCT_TAC THEN ASM_SMT_TAC[];
      X_GEN_TAC `n:num` THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SPEC_TAC(`n:num`,`n:num`) THEN
      INDUCT_TAC THEN ASM_SMT_TAC[REAL_ADD_LDISTRIB; REAL_LE_ADD2];
      INDUCT_TAC THEN ASM_SMT_TAC[]]));;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_LE_CLOSED = prove
 (`!(xs:X->bool) u v a c d.
        u IN xs /\ v IN xs
        ==> closed_in (product_topology xs (\i. euclideanreal))
              {r | r IN topspace (product_topology xs (\i. euclideanreal)) /\
                   a * r u <= c * r v + d}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_REAL_LE THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_LMUL; TR_SCHANUEL_THERMAL_PRICE_EXTRACT_PROJ;
    CONTINUOUS_MAP_REAL_ADD; CONTINUOUS_MAP_REAL_CONST]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_HALF_CLOSED = prove
 (`!(xs:X->bool) (act:X->X->X) y a c.
        ~(xs = {}) /\ (!z. z IN xs ==> act y z IN xs)
        ==> closed_in (product_topology xs (\i. euclideanreal))
              {r | r IN topspace (product_topology xs (\i. euclideanreal)) /\
                   !z. z IN xs ==> a * r z <= c * r (act y z)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{r | r IN topspace (product_topology xs (\i. euclideanreal)) /\
         !z. z IN xs ==> a * r z <= c * r ((act:X->X->X) y z)} =
    INTERS (IMAGE (\z. {r | r IN topspace (product_topology xs
                                             (\i. euclideanreal)) /\
                           a * r z <= c * r (act y z) + &0}) xs)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; INTERS_IMAGE; IN_ELIM_THM; REAL_ADD_RID] THEN
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[CLOSED_IN_INTERS; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE;
      TR_SCHANUEL_THERMAL_PRICE_EXTRACT_LE_CLOSED]]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_MONO = prove
 (`!s:num->real. (!n. s n <= s (SUC n)) ==> !m n. m <= n ==> s m <= s n`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPEC `\m n. (s:num->real) m <= s n` TRANSITIVE_STEPWISE_LE)) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN MESON_TAC[REAL_LE_TRANS]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_COUNT = prove
 (`!(s:num->real) d eps.
        &0 < eps /\ (!n. &0 <= d n) /\ (!n. s (SUC n) = s n + d (SUC n)) /\
        &0 <= s 0 /\ (!N. ?n. N <= n /\ eps <= d n)
        ==> !M. ?n. M < s n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m n. n < m ==> (s:num->real) n + d m <= s m` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. ?n. &k * eps <= (s:num->real) n` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[REAL_MUL_LZERO];
      FIRST_X_ASSUM(X_CHOOSE_TAC `n:num`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC n` o check (fun th ->
        is_forall(concl th) && is_exists(snd(dest_forall(concl th))))) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `M:real` THEN
  MP_TAC(SPEC `eps:real` REAL_ARCH) THEN ASM_SMT_TAC[]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_EPS = prove
 (`!x y. (!eps. &0 < eps ==> x <= y + eps) ==> x <= y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x - y) / &2`) THEN
  UNDISCH_TAC `y < x` THEN REAL_ARITH_TAC);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_EPS_UP = prove
 (`!u lam s. &0 <= s /\ (!a. lam < a ==> u <= a * s) ==> u <= lam * s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (u - lam * s) / (s + &1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lam + (u - lam * s) / (s + &1)`) THEN
  SUBGOAL_THEN
   `(lam + (u - lam * s) / (s + &1)) * s = u - (u - lam * s) / (s + &1)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(s + &1 = &0)` MP_TAC THENL
     [UNDISCH_TAC `&0 <= s` THEN REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < (u - lam * s) / (s + &1)` THEN REAL_ARITH_TAC);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_EPS_DOWN = prove
 (`!u lam s. &0 <= s /\ &0 <= u /\ (!a. &0 < a /\ a < lam ==> a * s <= u)
             ==> lam * s <= u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ASM_CASES_TAC `s = &0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 < lam` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`--lam`; `s:real`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(lam + u / s) / &2`) THEN
  SUBGOAL_THEN `((lam + u / s) / &2) * s = (lam * s + u) / &2` SUBST1_TAC THENL
   [UNDISCH_TAC `~(s = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_LDIV_EQ; REAL_LE_DIV]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_STEP = prove
 (`!(xs:X->bool) ok e act p x b.
        tr_schanuel_thermal_price_extract xs ok e act /\
        ok p /\ p e = &1 /\ x IN xs /\ &0 < b
        ==> ?q. ok q /\ q e = &1 /\ EXTENSIONAL xs q /\
                (!x' a c. x' IN xs /\
                          (!z. z IN xs ==> a * p z <= c * p (act x' z))
                          ==> !z. z IN xs ==> a * q z <= c * q (act x' z)) /\
                ((!z. z IN xs ==> b * q z <= q (act x z)) \/
                 (!z. z IN xs ==> q (act x z) <= b * q z)) /\
                (tr_schanuel_thermal_price_extract_growth e act p x b
                 ==> !z. z IN xs ==> b * q z <= q (act x z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?f:num->X->real. !n y. f n y = p (ITER n ((act:X->X->X) x) y) / b pow n`
  MP_TAC THENL
   [EXISTS_TAC `\n y. (p:X->real) (ITER n ((act:X->X->X) x) y) / b pow n` THEN
    REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f:num->X->real` (LABEL_TAC "fdef"))] THEN
  SUBGOAL_THEN
   `?t:num->X->real. !n y. t n y = sum (0..n) (\i. (f:num->X->real) i y)`
  MP_TAC THENL
   [EXISTS_TAC `\n y. sum (0..n) (\i. (f:num->X->real) i y)` THEN
    REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:num->X->real` (LABEL_TAC "tdef"))] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_THERMAL_PRICE_EXTRACT_STEP_SEQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
   (zip ["fok"; "tok"; "fpos"; "tone"; "tsuc"; "tzero"; "tmono"; "tact"]
        (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!n. b pow n <= p (ITER n ((act:X->X->X) x) e) <=>
        &1 <= (f:num->X->real) n e`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT; REAL_MUL_LID];
    ALL_TAC] THEN
  REMOVE_THEN "tdef" (K ALL_TAC) THEN REMOVE_THEN "fdef" (K ALL_TAC) THEN
  TR_SCHANUEL_THERMAL_PRICE_EXTRACT_CLAUSES_TAC THEN
  SUBGOAL_THEN `~(xs:X->bool = {})` ASSUME_TAC THENL
   [USE_THEN "e_in" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. &0 < (t:num->X->real) n e` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&1 <= x ==> &0 < x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m n. m <= n ==> (t:num->X->real) m e <= t n e`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[] (ISPEC `\n. (t:num->X->real) n e`
      TR_SCHANUEL_THERMAL_PRICE_EXTRACT_MONO)) THEN
    GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= b ==> a <= a + b`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?g:num->X->real.
        (!n. g n IN {r | r IN tr_schanuel_thermal_price_extract_slice ok e /\
                         EXTENSIONAL xs r}) /\
        (!n. EXTENSIONAL xs (g n)) /\
        (!n y. y IN xs ==> g n y = inv((t:num->X->real) n e) * t n y)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\n. RESTRICTION xs (\y. inv((t:num->X->real) n e) * t n y)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; tr_schanuel_thermal_price_extract_slice;
      REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED;
      REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN
    GEN_TAC THEN USE_THEN "ok_ext" MATCH_MP_TAC THEN
    EXISTS_TAC `\y. inv((t:num->X->real) n e) * t n y` THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; REAL_LE_INV_EQ; ETA_AX];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:num->X->real` o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
               TR_SCHANUEL_THERMAL_PRICE_EXTRACT_CLUSTER) o
    MATCH_MP TR_SCHANUEL_THERMAL_PRICE_EXTRACT_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:X->real` (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o
    REWRITE_RULE[IN_ELIM_THM; tr_schanuel_thermal_price_extract_slice])
   (LABEL_TAC "cl"))) THEN
  EXISTS_TAC `q:X->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "cl" (MP_TAC o SPECL
     [`0`; `{r | r IN topspace (product_topology xs (\i. euclideanreal)) /\
                 !z. z IN xs ==> a * r z <= c * r ((act:X->X->X) x' z)}`]) THEN
    REWRITE_TAC[IN_ELIM_THM; LE_0] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[TR_SCHANUEL_THERMAL_PRICE_EXTRACT_HALF_CLOSED];
        X_GEN_TAC `n:num` THEN
        ASM_REWRITE_TAC[TR_SCHANUEL_THERMAL_PRICE_EXTRACT_TOPSPACE;
                        IN_ELIM_THM] THEN
        X_GEN_TAC `z:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH
         `i * (a * u) <= i * (c * v) ==> a * (i * u) <= c * (i * v)`) THEN
        ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_INV_EQ]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `?M. !n. (t:num->X->real) n e <= M` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `M:real` (LABEL_TAC "bdd")) THEN
    SUBGOAL_THEN
     `!eps. &0 < eps ==> ?N. !n. N <= n ==> (f:num->X->real) n e < eps`
    (LABEL_TAC "small") THENL
     [X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE
        [NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP; REAL_NOT_LT]) THEN
      MP_TAC(BETA_RULE(ISPECL [`\n. (t:num->X->real) n e`;
                               `\n. (f:num->X->real) n e`; `eps:real`]
                       TR_SCHANUEL_THERMAL_PRICE_EXTRACT_COUNT)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC o SPEC `M:real`) THEN
      USE_THEN "bdd" (MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~tr_schanuel_thermal_price_extract_growth (e:X) (act:X->X->X) p x b`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[tr_schanuel_thermal_price_extract_growth;
                      NOT_FORALL_THM; NOT_EXISTS_THM] THEN
      USE_THEN "small" (MP_TAC o SPEC `&1`) THEN
      REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `N:num` THEN MATCH_MP_TAC MONO_FORALL THEN
      X_GEN_TAC `n:num` THEN
      REWRITE_TAC[GSYM REAL_NOT_LE] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN xs ==> (q:X->real) ((act:X->X->X) x z) <= b * q z`
    ASSUME_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `z:X` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_THERMAL_PRICE_EXTRACT_EPS THEN
    X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
    USE_THEN "ok_bound" (X_CHOOSE_THEN `C:real` (LABEL_TAC "C") o
      C MP (ASSUME `(z:X) IN xs`) o SPEC `z:X`) THEN
    SUBGOAL_THEN `&0 < b * (abs C + &1)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < eps / (b * (abs C + &1))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
    USE_THEN "small" (X_CHOOSE_TAC `N:num` o
      C MP (ASSUME `&0 < eps / (b * (abs C + &1))`) o
      SPEC `eps / (b * (abs C + &1))`) THEN
    USE_THEN "cl" (MP_TAC o SPECL
     [`N:num`; `{r | r IN topspace (product_topology xs (\i. euclideanreal)) /\
                     &1 * r ((act:X->X->X) x z) <= b * r z + eps}`]) THEN
    REWRITE_TAC[IN_ELIM_THM; REAL_MUL_LID] THEN ANTS_TAC THENL
     [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`xs:X->bool`; `(act:X->X->X) x z`; `z:X`; `&1`; `b:real`;
                     `eps:real`]
        TR_SCHANUEL_THERMAL_PRICE_EXTRACT_LE_CLOSED) THEN
      ASM_SIMP_TAC[REAL_MUL_LID];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 <= inv((t:num->X->real) n e) * (b * (p:X->real) z) /\
      inv(t n e) * (b * (f:num->X->real) (SUC n) z) <= b * f (SUC n) z /\
      b * f (SUC n) z <= b * ((abs C + &1) * f (SUC n) e) /\
      b * ((abs C + &1) * f (SUC n) e) < eps`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
        MATCH_MP_TAC(REAL_ARITH `i * u <= &1 * u ==> i * u <= u`) THEN
        ASM_SIMP_TAC[REAL_LE_RMUL; REAL_INV_LE_1; REAL_LE_MUL; REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
        TRANS_TAC REAL_LE_TRANS `C * (f:num->X->real) (SUC n) e` THEN
        ASM_SIMP_TAC[ETA_AX] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
        SUBGOAL_THEN `(f:num->X->real) (SUC n) e < eps / (b * (abs C + &1))`
        MP_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `N <= n:num` THEN
          ARITH_TAC;
          ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_THERMAL_PRICE_EXTRACT_TOPSPACE; IN_ELIM_THM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "unb" o REWRITE_RULE[NOT_FORALL_THM; REAL_NOT_LE] o
    GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `!z. z IN xs ==> b * (q:X->real) z <= q ((act:X->X->X) x z)`
  (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `z:X` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_THERMAL_PRICE_EXTRACT_EPS THEN
  X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
  USE_THEN "unb" (X_CHOOSE_TAC `n0:num` o SPEC `(b * (p:X->real) z) / eps`) THEN
  USE_THEN "cl" (MP_TAC o SPECL
   [`n0:num`; `{r | r IN topspace (product_topology xs (\i. euclideanreal)) /\
                    b * r z <= &1 * r ((act:X->X->X) x z) + eps}`]) THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_MUL_LID] THEN ANTS_TAC THENL
   [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`xs:X->bool`; `z:X`; `(act:X->X->X) x z`; `b:real`; `&1`;
                   `eps:real`] TR_SCHANUEL_THERMAL_PRICE_EXTRACT_LE_CLOSED) THEN
    ASM_SIMP_TAC[REAL_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `b * (p:X->real) z < (t:num->X->real) n e * eps` ASSUME_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `(t:num->X->real) n0 e * eps` THEN CONJ_TAC THENL
     [UNDISCH_TAC `(b * (p:X->real) z) / eps < (t:num->X->real) n0 e` THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv((t:num->X->real) n e) * (b * (p:X->real) z) <= eps`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[GSYM real_div;
      REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `b * (p:X->real) z < (t:num->X->real) n e * eps` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= inv((t:num->X->real) n e) * (b * (f:num->X->real) (SUC n) z)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_THERMAL_PRICE_EXTRACT_TOPSPACE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_SPLIT_MUL = prove
 (`!(xs:X->bool) ok e act q y.
        tr_schanuel_thermal_price_extract xs ok e act /\
        ok q /\ q e = &1 /\ y IN xs /\
        (!a. &0 < a
             ==> (!z. z IN xs ==> a * q z <= q (act y z)) \/
                 (!z. z IN xs ==> q (act y z) <= a * q z))
        ==> !w. w IN xs ==> q (act y w) = q y * q w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [tr_schanuel_thermal_price_extract]) THEN
  X_GEN_TAC `w:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= (q:X->real) y /\ &0 <= q w /\ &0 <= q ((act:X->X->X) y w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_THERMAL_PRICE_EXTRACT_EPS_UP THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:real`) THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC TR_SCHANUEL_THERMAL_PRICE_EXTRACT_EPS_DOWN THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:real`) THEN
    ASM_SMT_TAC[]]);;

let TR_SCHANUEL_THERMAL_PRICE_EXTRACT_FIND = prove
 (`!(xs:X->bool) ok e act p x.
        tr_schanuel_thermal_price_extract xs ok e act /\
        p IN tr_schanuel_thermal_price_extract_slice ok e /\ x IN xs
        ==> ?q. q IN tr_schanuel_thermal_price_extract_slice ok e /\
                (!y w. y IN xs /\ w IN xs ==> q (act y w) = q y * q w) /\
                !b. q x < b
                    ==> ?N. !n. N <= n ==> p (ITER n (act x) e) < b pow n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; tr_schanuel_thermal_price_extract_slice] THEN
  STRIP_TAC THEN
  TR_SCHANUEL_THERMAL_PRICE_EXTRACT_CLAUSES_TAC THEN
  SUBGOAL_THEN `~(xs:X->bool = {})` ASSUME_TAC THENL
   [USE_THEN "e_in" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `hh = \(y:X) (a:real) (c:real).
          {r:X->real | r IN topspace (product_topology xs
                                          (\i. euclideanreal)) /\
                       !z. z IN xs
                           ==> a * r z <= c * r ((act:X->X->X) y z)}` THEN
  SUBGOAL_THEN
   `!bs jj. FINITE bs /\
            bs SUBSET {b | &0 < b /\
                           tr_schanuel_thermal_price_extract_growth (e:X)
                             (act:X->X->X) p x b} /\
            FINITE jj /\ jj SUBSET {ya:X#real | FST ya IN xs /\ &0 < SND ya}
            ==> ?r. r IN {p | p IN tr_schanuel_thermal_price_extract_slice
                                     ok e /\
                              EXTENSIONAL xs p} /\
                    (!b. b IN bs
                         ==> r IN (hh:X->real->real->(X->real)->bool)
                                    x b (&1)) /\
                    (!ya. ya IN jj
                          ==> r IN hh (FST ya) (SND ya) (&1) UNION
                                   hh (FST ya) (--(SND ya)) (--(&1)))`
  (LABEL_TAC "fin") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?r0. r0 IN {p | p IN tr_schanuel_thermal_price_extract_slice ok e /\
                      EXTENSIONAL xs p} /\
           (!b. b IN bs
                ==> r0 IN (hh:X->real->real->(X->real)->bool) x b (&1))`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `bs:real->bool = {}` THENL
       [MP_TAC(ISPECL [`xs:X->bool`; `ok:(X->real)->bool`; `e:X`;
                       `act:X->X->X`; `p:X->real`; `x:X`; `&1`]
          TR_SCHANUEL_THERMAL_PRICE_EXTRACT_STEP) THEN
        ASM_REWRITE_TAC[REAL_LT_01] THEN
        DISCH_THEN(X_CHOOSE_THEN `r0:X->real`
          (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
        EXISTS_TAC `r0:X->real` THEN
        ASM_REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM;
                        tr_schanuel_thermal_price_extract_slice];
        ALL_TAC] THEN
      MP_TAC(ISPEC `bs:real->bool` SUP_FINITE) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `&0 < sup bs /\
        tr_schanuel_thermal_price_extract_growth (e:X) (act:X->X->X) p x
          (sup bs)`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`xs:X->bool`; `ok:(X->real)->bool`; `e:X`;
                     `act:X->X->X`; `p:X->real`; `x:X`; `sup bs`]
        TR_SCHANUEL_THERMAL_PRICE_EXTRACT_STEP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `r0:X->real`
          (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
      EXISTS_TAC `r0:X->real` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; tr_schanuel_thermal_price_extract_slice] THEN
      X_GEN_TAC `b:real` THEN DISCH_TAC THEN EXPAND_TAC "hh" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; TR_SCHANUEL_THERMAL_PRICE_EXTRACT_TOPSPACE;
        REAL_MUL_LID] THEN X_GEN_TAC `z:X` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `sup bs * (r0:X->real) z` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `jj SUBSET {ya:X#real | FST ya IN xs /\ &0 < SND ya}` THEN
    UNDISCH_TAC `FINITE (jj:X#real->bool)` THEN
    SPEC_TAC(`jj:X#real->bool`, `jj:X#real->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `r0:X->real` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`ya:X#real`; `jj:X#real->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:X->real` (CONJUNCTS_THEN2
     (STRIP_ASSUME_TAC o
      REWRITE_RULE[IN_ELIM_THM; tr_schanuel_thermal_price_extract_slice])
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rjj")))) THEN
    SUBGOAL_THEN `FST (ya:X#real) IN xs /\ &0 < SND ya` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(ya:X#real) IN {ya | FST ya IN xs /\ &0 < SND ya}` THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`xs:X->bool`; `ok:(X->real)->bool`; `e:X`; `act:X->X->X`;
                   `r:X->real`; `FST (ya:X#real)`; `SND (ya:X#real)`]
      TR_SCHANUEL_THERMAL_PRICE_EXTRACT_STEP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r':X->real`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!y a c. y IN xs /\
              (r:X->real) IN (hh:X->real->real->(X->real)->bool) y a c
              ==> (r':X->real) IN hh y a c`
    (LABEL_TAC "tr") THENL
     [EXPAND_TAC "hh" THEN
      ASM_SIMP_TAC[IN_ELIM_THM; TR_SCHANUEL_THERMAL_PRICE_EXTRACT_TOPSPACE];
      ALL_TAC] THEN
    EXISTS_TAC `r':X->real` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM; tr_schanuel_thermal_price_extract_slice];
      X_GEN_TAC `b:real` THEN DISCH_TAC THEN
      USE_THEN "tr" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_IN_INSERT] THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_UNION] THEN EXPAND_TAC "hh" THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; TR_SCHANUEL_THERMAL_PRICE_EXTRACT_TOPSPACE;
          REAL_MUL_LID; REAL_ARITH `--a * v <= --(&1) * u <=> u <= a * v`];
        X_GEN_TAC `yb:X#real` THEN DISCH_TAC THEN
        SUBGOAL_THEN `FST (yb:X#real) IN xs` ASSUME_TAC THENL
         [UNDISCH_TAC `(yb:X#real) IN jj` THEN
          UNDISCH_TAC `jj SUBSET {ya:X#real | FST ya IN xs /\ &0 < SND ya}` THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
          ALL_TAC] THEN
        REMOVE_THEN "rjj" (MP_TAC o SPEC `yb:X#real`) THEN
        ASM_REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_THERMAL_PRICE_EXTRACT_COMPACT) THEN
  ASM_REWRITE_TAC[COMPACT_IN_FIP] THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (\b. (hh:X->real->real->(X->real)->bool) x b (&1))
          {b | &0 < b /\
               tr_schanuel_thermal_price_extract_growth (e:X) (act:X->X->X)
                 p x b} UNION
    IMAGE (\ya:X#real. hh (FST ya) (SND ya) (&1) UNION
                       hh (FST ya) (--(SND ya)) (--(&1)))
          {ya:X#real | FST ya IN xs /\ &0 < SND ya}` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [X_GEN_TAC `b:real` THEN DISCH_TAC THEN EXPAND_TAC "hh" THEN
        ASM_SIMP_TAC[TR_SCHANUEL_THERMAL_PRICE_EXTRACT_HALF_CLOSED];
        X_GEN_TAC `ya:X#real` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        MATCH_MP_TAC CLOSED_IN_UNION THEN EXPAND_TAC "hh" THEN
        ASM_SIMP_TAC[TR_SCHANUEL_THERMAL_PRICE_EXTRACT_HALF_CLOSED]];
      ALL_TAC] THEN
    X_GEN_TAC `f':((X->real)->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\b. (hh:X->real->real->(X->real)->bool) x b (&1)`;
      `{b | &0 < b /\
            tr_schanuel_thermal_price_extract_growth (e:X) (act:X->X->X)
              p x b}`;
      `f' INTER
       IMAGE (\b. (hh:X->real->real->(X->real)->bool) x b (&1))
             {b | &0 < b /\
                  tr_schanuel_thermal_price_extract_growth (e:X) (act:X->X->X)
                    p x b}`]
      FINITE_SUBSET_IMAGE) THEN
    MP_TAC(ISPECL
     [`\ya:X#real. (hh:X->real->real->(X->real)->bool) (FST ya) (SND ya) (&1)
                   UNION hh (FST ya) (--(SND ya)) (--(&1))`;
      `{ya:X#real | FST ya IN xs /\ &0 < SND ya}`;
      `f' INTER
       IMAGE (\ya:X#real. (hh:X->real->real->(X->real)->bool) (FST ya)
                            (SND ya) (&1) UNION
                          hh (FST ya) (--(SND ya)) (--(&1)))
             {ya:X#real | FST ya IN xs /\ &0 < SND ya}`]
      FINITE_SUBSET_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET] THEN
    DISCH_THEN(X_CHOOSE_THEN `jj:X#real->bool` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `bs:real->bool` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "fin" (MP_TAC o SPECL [`bs:real->bool`; `jj:X#real->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:X->real` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_INTERS] THEN
    EXISTS_TAC `r:X->real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:(X->real)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `c IN f' INTER
           IMAGE (\b. (hh:X->real->real->(X->real)->bool) x b (&1))
                 {b | &0 < b /\
                      tr_schanuel_thermal_price_extract_growth (e:X)
                        (act:X->X->X) p x b} \/
      c IN f' INTER
           IMAGE (\ya:X#real. hh (FST ya) (SND ya) (&1) UNION
                              hh (FST ya) (--(SND ya)) (--(&1)))
                 {ya:X#real | FST ya IN xs /\ &0 < SND ya}`
    MP_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_INTERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:X->real` (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o
    REWRITE_RULE[IN_ELIM_THM; tr_schanuel_thermal_price_extract_slice])
   ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(!b. &0 < b /\
         tr_schanuel_thermal_price_extract_growth (e:X) (act:X->X->X) p x b
         ==> (q:X->real) IN (hh:X->real->real->(X->real)->bool) x b (&1)) /\
    (!y a. y IN xs /\ &0 < a ==> q IN hh y a (&1) UNION hh y (--a) (--(&1)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "qb") (LABEL_TAC "qy")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THENL
     [DISJ1_TAC THEN EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      DISJ2_TAC THEN EXISTS_TAC `(y:X,a:real)` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  EXISTS_TAC `q:X->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_THERMAL_PRICE_EXTRACT_SPLIT_MUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `a:real` THEN DISCH_TAC THEN
      REMOVE_THEN "qy" (MP_TAC o SPECL [`y:X`; `a:real`]) THEN
      ASM_REWRITE_TAC[IN_UNION] THEN EXPAND_TAC "hh" THEN
      ASM_SMT_TAC[];
      DISCH_THEN(MP_TAC o SPEC `w:X`) THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `b:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
      [NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP; REAL_NOT_LT]) THEN
    SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 <= (q:X->real) x` MP_TAC THENL
       [ASM_SIMP_TAC[];
        UNDISCH_TAC `(q:X->real) x < b` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REMOVE_THEN "qb" (MP_TAC o SPEC `b:real`) THEN
    ASM_REWRITE_TAC[tr_schanuel_thermal_price_extract_growth] THEN
    EXPAND_TAC "hh" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `e:X` o CONJUNCT2) THEN
    ASM_SIMP_TAC[REAL_MUL_RID; REAL_MUL_LID] THEN
    UNDISCH_TAC `(q:X->real) x < b` THEN REAL_ARITH_TAC]);;
