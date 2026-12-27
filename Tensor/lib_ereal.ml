(* ========================================================================= *)
(* The extended real line (a shared library file).                           *)
(*                                                                           *)
(* Encoding. The type lib_ereal has three constructors: lib_ereal_bot        *)
(* (bottom), lib_ereal x (the real x) and lib_ereal_top (top).               *)
(* LIB_EREAL_CASES, LIB_EREAL_DISTINCT and LIB_EREAL_INJ give the case       *)
(* split and the constructor facts.                                          *)
(*                                                                           *)
(* Order: lib_ereal_le s t and lib_ereal_lt s t (bot below everything, top   *)
(* above everything, the reals ordered as usual); lib_ereal_max and          *)
(* lib_ereal_min are the binary sup and inf.                                 *)
(*                                                                           *)
(* Arithmetic, with these conventions:                                       *)
(*   lib_ereal_add s t: bot + t = s + bot = bot (so bot + top = bot),        *)
(*                      top + t = t + top = top for t not bot;               *)
(*   lib_ereal_neg: exchanges bot and top; lib_ereal_sub s t = s + (neg t);  *)
(*   lib_ereal_cmul c t: the product of the real c and t (c times top is     *)
(*                      top, bot or 0 as c > 0, c < 0, c = 0);               *)
(*   lib_ereal_to_real: the real x at lib_ereal x, 0 at bot and top.         *)
(*                                                                           *)
(* Sup and inf: lib_ereal_sup s and lib_ereal_inf s are the least upper and  *)
(* greatest lower bounds of any set s (a complete lattice; the sup of the    *)
(* empty set is bot); for finite nonempty sets they are attained.            *)
(*                                                                           *)
(* Topology: lib_ereal_topology is the order topology (LIB_EREAL_OPEN_IN     *)
(* describes its open sets; the topspace is UNIV). It is defined through the *)
(* order isomorphism lib_ereal_unit onto real_interval[-1,1] (bot to -1, x   *)
(* to x / (1 + abs x), top to 1), a homeomorphism onto that interval with    *)
(* its euclidean topology (LIB_EREAL_UNIT_HOMEOMORPHIC_MAP). The space is    *)
(* compact and Hausdorff. Limits: LIB_EREAL_LIMIT (the order criterion),     *)
(* LIB_EREAL_LIMIT_COE (convergence of coerced reals is real convergence),   *)
(* continuity of addition away from (bot,top) and (top,bot), of negation.    *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 74 of the 82 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type.                                                                 *)
(* ------------------------------------------------------------------------- *)

let lib_ereal_INDUCT,lib_ereal_RECURSION = define_type
 "lib_ereal = lib_ereal_bot | lib_ereal real | lib_ereal_top";;

let lib_ereal_le = define
 `(lib_ereal_le lib_ereal_bot t <=> T) /\
  (lib_ereal_le (lib_ereal x) lib_ereal_bot <=> F) /\
  (lib_ereal_le (lib_ereal x) (lib_ereal y) <=> x <= y) /\
  (lib_ereal_le (lib_ereal x) lib_ereal_top <=> T) /\
  (lib_ereal_le lib_ereal_top t <=> t = lib_ereal_top)`;;

let lib_ereal_lt = new_definition
 `lib_ereal_lt s t <=> lib_ereal_le s t /\ ~(s = t)`;;

let lib_ereal_max = new_definition
 `lib_ereal_max s t = if lib_ereal_le s t then t else s`;;

let lib_ereal_min = new_definition
 `lib_ereal_min s t = if lib_ereal_le s t then s else t`;;

let lib_ereal_add = define
 `(lib_ereal_add lib_ereal_bot t = lib_ereal_bot) /\
  (lib_ereal_add (lib_ereal x) lib_ereal_bot = lib_ereal_bot) /\
  (lib_ereal_add (lib_ereal x) (lib_ereal y) = lib_ereal (x + y)) /\
  (lib_ereal_add (lib_ereal x) lib_ereal_top = lib_ereal_top) /\
  (lib_ereal_add lib_ereal_top lib_ereal_bot = lib_ereal_bot) /\
  (lib_ereal_add lib_ereal_top (lib_ereal y) = lib_ereal_top) /\
  (lib_ereal_add lib_ereal_top lib_ereal_top = lib_ereal_top)`;;

let lib_ereal_neg = define
 `(lib_ereal_neg lib_ereal_bot = lib_ereal_top) /\
  (lib_ereal_neg (lib_ereal x) = lib_ereal (--x)) /\
  (lib_ereal_neg lib_ereal_top = lib_ereal_bot)`;;

let lib_ereal_sub = new_definition
 `lib_ereal_sub s t = lib_ereal_add s (lib_ereal_neg t)`;;

let lib_ereal_cmul = define
 `(lib_ereal_cmul c lib_ereal_bot =
     if &0 < c then lib_ereal_bot
     else if c < &0 then lib_ereal_top else lib_ereal (&0)) /\
  (lib_ereal_cmul c (lib_ereal x) = lib_ereal (c * x)) /\
  (lib_ereal_cmul c lib_ereal_top =
     if &0 < c then lib_ereal_top
     else if c < &0 then lib_ereal_bot else lib_ereal (&0))`;;

let lib_ereal_to_real = define
 `(lib_ereal_to_real lib_ereal_bot = &0) /\
  (lib_ereal_to_real (lib_ereal x) = x) /\
  (lib_ereal_to_real lib_ereal_top = &0)`;;

let lib_ereal_sup = new_definition
 `lib_ereal_sup (s:lib_ereal->bool) =
        if lib_ereal_top IN s \/ ~(?b. !x. lib_ereal x IN s ==> x <= b)
        then lib_ereal_top
        else if ?x. lib_ereal x IN s then lib_ereal (sup {x | lib_ereal x IN s})
        else lib_ereal_bot`;;

let lib_ereal_inf = new_definition
 `lib_ereal_inf (s:lib_ereal->bool) =
        if lib_ereal_bot IN s \/ ~(?b. !x. lib_ereal x IN s ==> b <= x)
        then lib_ereal_bot
        else if ?x. lib_ereal x IN s then lib_ereal (inf {x | lib_ereal x IN s})
        else lib_ereal_top`;;

let lib_ereal_unit = define
 `(lib_ereal_unit lib_ereal_bot = -- &1) /\
  (lib_ereal_unit (lib_ereal x) = x / (&1 + abs x)) /\
  (lib_ereal_unit lib_ereal_top = &1)`;;

let lib_ereal_topology = new_definition
 `lib_ereal_topology =
    topology {u | open_in (subtopology euclideanreal (real_interval[-- &1,&1]))
                          (IMAGE lib_ereal_unit u)}`;;

let LIB_EREAL_INJ = prove
 (`!x y. lib_ereal x = lib_ereal y <=> x = y`,
  REWRITE_TAC[injectivity "lib_ereal"]);;

let LIB_EREAL_DISTINCT = prove
 (`(!x. ~(lib_ereal x = lib_ereal_bot)) /\
   (!x. ~(lib_ereal x = lib_ereal_top)) /\
   ~(lib_ereal_top = lib_ereal_bot)`,
  MESON_TAC[distinctness "lib_ereal"]);;

let LIB_EREAL_CASES = prove
 (`!t. t = lib_ereal_bot \/ t = lib_ereal_top \/ ?x. t = lib_ereal x`,
  MATCH_MP_TAC lib_ereal_INDUCT THEN MESON_TAC[]);;

let LIB_EREAL_FORALL_THM = prove
 (`!P. (!t. P t) <=> P lib_ereal_bot /\ P lib_ereal_top /\ (!x. P (lib_ereal x))`,
  ASM_SMT_TAC[lib_ereal_INDUCT]);;

let LIB_EREAL_DISTINCT_ALL = prove
 (`(!x. ~(lib_ereal x = lib_ereal_bot)) /\
   (!x. ~(lib_ereal x = lib_ereal_top)) /\
   ~(lib_ereal_top = lib_ereal_bot) /\
   (!x. ~(lib_ereal_bot = lib_ereal x)) /\
   (!x. ~(lib_ereal_top = lib_ereal x)) /\
   ~(lib_ereal_bot = lib_ereal_top) /\
   (!x y. lib_ereal x = lib_ereal y <=> x = y)`,
  MESON_TAC[distinctness "lib_ereal"; injectivity "lib_ereal"]);;

let LIB_EREAL_ORDER_TAC =
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_le; lib_ereal_lt;
              LIB_EREAL_DISTINCT_ALL] THEN
  REAL_ARITH_TAC;;

let LIB_EREAL_LE = prove
 (`(!t. lib_ereal_le lib_ereal_bot t) /\
   (!t. lib_ereal_le t lib_ereal_top) /\
   (!x y. lib_ereal_le (lib_ereal x) (lib_ereal y) <=> x <= y) /\
   (!t. lib_ereal_le t lib_ereal_bot <=> t = lib_ereal_bot) /\
   (!t. lib_ereal_le lib_ereal_top t <=> t = lib_ereal_top) /\
   (!x. ~lib_ereal_le (lib_ereal x) lib_ereal_bot) /\
   (!x. ~lib_ereal_le lib_ereal_top (lib_ereal x))`,
  LIB_EREAL_ORDER_TAC);;

let LIB_EREAL_LT = prove
 (`(!x y. lib_ereal_lt (lib_ereal x) (lib_ereal y) <=> x < y) /\
   (!x. lib_ereal_lt lib_ereal_bot (lib_ereal x)) /\
   (!x. lib_ereal_lt (lib_ereal x) lib_ereal_top) /\
   lib_ereal_lt lib_ereal_bot lib_ereal_top /\
   (!t. ~lib_ereal_lt t lib_ereal_bot) /\
   (!t. ~lib_ereal_lt lib_ereal_top t)`,
  LIB_EREAL_ORDER_TAC);;

let LIB_EREAL_LE_REFL = prove
 (`!t. lib_ereal_le t t`,
  LIB_EREAL_ORDER_TAC);;

let LIB_EREAL_LE_TRANS = prove
 (`!s t u. lib_ereal_le s t /\ lib_ereal_le t u ==> lib_ereal_le s u`,
  LIB_EREAL_ORDER_TAC);;

let LIB_EREAL_LE_ANTISYM = prove
 (`!s t. lib_ereal_le s t /\ lib_ereal_le t s <=> s = t`,
  LIB_EREAL_ORDER_TAC);;

let LIB_EREAL_LE_TOTAL = prove
 (`!s t. lib_ereal_le s t \/ lib_ereal_le t s`,
  LIB_EREAL_ORDER_TAC);;

let LIB_EREAL_NOT_LE = prove
 (`!s t. ~lib_ereal_le s t <=> lib_ereal_lt t s`,
  LIB_EREAL_ORDER_TAC);;

let LIB_EREAL_NOT_LT = prove
 (`!s t. ~lib_ereal_lt s t <=> lib_ereal_le t s`,
  LIB_EREAL_ORDER_TAC);;

let LIB_EREAL_LT_IMP_LE = prove
 (`!s t. lib_ereal_lt s t ==> lib_ereal_le s t`,
  LIB_EREAL_ORDER_TAC);;

let LIB_EREAL_LT_TRANS = prove
 (`!s t u. (lib_ereal_lt s t /\ lib_ereal_le t u ==> lib_ereal_lt s u) /\
           (lib_ereal_le s t /\ lib_ereal_lt t u ==> lib_ereal_lt s u)`,
  LIB_EREAL_ORDER_TAC);;

let LIB_EREAL_DENSE = prove
 (`!s t. lib_ereal_lt s t ==> ?x. lib_ereal_lt s (lib_ereal x) /\
                                  lib_ereal_lt (lib_ereal x) t`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; LIB_EREAL_LT] THEN
  MESON_TAC[REAL_LT_BETWEEN; REAL_ARITH `!y. y - &1 < y`;
            REAL_ARITH `!y. y < y + &1`]);;

let LIB_EREAL_MIN = prove
 (`!s t u. (lib_ereal_le u (lib_ereal_min s t) <=>
            lib_ereal_le u s /\ lib_ereal_le u t) /\
           (lib_ereal_le (lib_ereal_min s t) u <=>
            lib_ereal_le s u \/ lib_ereal_le t u) /\
           (lib_ereal_min s t = s \/ lib_ereal_min s t = t)`,
  ASM_SMT_TAC[lib_ereal_min; LIB_EREAL_LE_TRANS; LIB_EREAL_LE_TOTAL]);;

let LIB_EREAL_MAX_MIN_COE = prove
 (`!x y. lib_ereal_max (lib_ereal x) (lib_ereal y) = lib_ereal (max x y) /\
         lib_ereal_min (lib_ereal x) (lib_ereal y) = lib_ereal (min x y)`,
  ASM_SMT_TAC[lib_ereal_max; lib_ereal_min; lib_ereal_le; real_max; real_min]);;

let LIB_EREAL_ARITH_TAC =
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_add; lib_ereal_neg;
              lib_ereal_le; lib_ereal_lt; LIB_EREAL_DISTINCT_ALL] THEN
  REAL_ARITH_TAC;;

let LIB_EREAL_ADD_BOT = prove
 (`!t. lib_ereal_add lib_ereal_bot t = lib_ereal_bot /\
       lib_ereal_add t lib_ereal_bot = lib_ereal_bot`,
  LIB_EREAL_ARITH_TAC);;

let LIB_EREAL_ADD_TOP = prove
 (`!t. ~(t = lib_ereal_bot)
       ==> lib_ereal_add lib_ereal_top t = lib_ereal_top /\
           lib_ereal_add t lib_ereal_top = lib_ereal_top`,
  LIB_EREAL_ARITH_TAC);;

let LIB_EREAL_ADD_SYM = prove
 (`!s t. lib_ereal_add s t = lib_ereal_add t s`,
  LIB_EREAL_ARITH_TAC);;

let LIB_EREAL_ADD_ASSOC = prove
 (`!s t u. lib_ereal_add s (lib_ereal_add t u) =
           lib_ereal_add (lib_ereal_add s t) u`,
  LIB_EREAL_ARITH_TAC);;

let LIB_EREAL_ADD_LID = prove
 (`!t. lib_ereal_add (lib_ereal (&0)) t = t /\
       lib_ereal_add t (lib_ereal (&0)) = t`,
  LIB_EREAL_ARITH_TAC);;

let LIB_EREAL_LE_ADD2 = prove
 (`!s t s' t'. lib_ereal_le s s' /\ lib_ereal_le t t'
               ==> lib_ereal_le (lib_ereal_add s t) (lib_ereal_add s' t')`,
  LIB_EREAL_ARITH_TAC);;

let LIB_EREAL_NEG_NEG = prove
 (`!t. lib_ereal_neg (lib_ereal_neg t) = t`,
  LIB_EREAL_ARITH_TAC);;

let LIB_EREAL_LE_NEG = prove
 (`!s t. lib_ereal_le (lib_ereal_neg s) (lib_ereal_neg t) <=>
         lib_ereal_le t s`,
  LIB_EREAL_ARITH_TAC);;

let LIB_EREAL_SUB_COE = prove
 (`!x y. lib_ereal_sub (lib_ereal x) (lib_ereal y) = lib_ereal (x - y)`,
  REWRITE_TAC[lib_ereal_sub; lib_ereal_neg; lib_ereal_add; real_sub]);;

let LIB_EREAL_LE_CMUL = prove
 (`!c s t. &0 <= c /\ lib_ereal_le s t
           ==> lib_ereal_le (lib_ereal_cmul c s) (lib_ereal_cmul c t)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = &0` THENL
   [ASM_REWRITE_TAC[] THEN SPEC_TAC(`t:lib_ereal`,`t:lib_ereal`) THEN
    SPEC_TAC(`s:lib_ereal`,`s:lib_ereal`) THEN
    REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_cmul; REAL_LT_REFL;
                REAL_MUL_LZERO; LIB_EREAL_LE_REFL];
    STRIP_TAC THEN SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `lib_ereal_le s t` THEN SPEC_TAC(`t:lib_ereal`,`t:lib_ereal`) THEN
    SPEC_TAC(`s:lib_ereal`,`s:lib_ereal`) THEN
    ASM_SIMP_TAC[LIB_EREAL_FORALL_THM; lib_ereal_cmul; LIB_EREAL_LE;
                 REAL_LE_LMUL_EQ]]);;

let LIB_EREAL_SUP = prove
 (`!s. (!t. t IN s ==> lib_ereal_le t (lib_ereal_sup s)) /\
       (!b. (!t. t IN s ==> lib_ereal_le t b)
            ==> lib_ereal_le (lib_ereal_sup s) b)`,
  GEN_TAC THEN REWRITE_TAC[lib_ereal_sup] THEN
  MP_TAC(ISPEC `{x | lib_ereal x IN s}` SUP) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[LIB_EREAL_FORALL_THM; LIB_EREAL_LE; LIB_EREAL_DISTINCT_ALL] THEN
  ASM_MESON_TAC[]);;

let LIB_EREAL_SUP_EMPTY = prove
 (`lib_ereal_sup {} = lib_ereal_bot /\ lib_ereal_inf {} = lib_ereal_top`,
  REWRITE_TAC[lib_ereal_sup; lib_ereal_inf; NOT_IN_EMPTY]);;

let LIB_EREAL_SUP_COE = prove
 (`!s. FINITE s /\ ~(s = {})
       ==> lib_ereal_sup (IMAGE lib_ereal s) = lib_ereal (sup s) /\
           lib_ereal_inf (IMAGE lib_ereal s) = lib_ereal (inf s)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `{x | lib_ereal x IN IMAGE lib_ereal s} = s` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; LIB_EREAL_DISTINCT_ALL] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUP_FINITE; INF_FINITE; lib_ereal_sup; lib_ereal_inf;
    IN_IMAGE]);;

let LIB_EREAL_UNIT_REAL = prove
 (`(!x. -- &1 < x / (&1 + abs x) /\ x / (&1 + abs x) < &1) /\
   (!x y. x / (&1 + abs x) <= y / (&1 + abs y) <=> x <= y)`,
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ];
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `&0 < &1 + abs x /\ &0 < &1 + abs y` STRIP_ASSUME_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `a / b * c = (a * c) / b`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ASM_CASES_TAC `&0 <= x` THEN ASM_CASES_TAC `&0 <= y` THEN
    ASM_REWRITE_TAC[real_abs] THENL
     [ALL_TAC;
      MP_TAC(SPECL [`x:real`; `--y`] REAL_LE_MUL) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`--x`; `y:real`] REAL_LE_MUL) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

let LIB_EREAL_UNIT = prove
 (`(!s t. lib_ereal_le s t <=> lib_ereal_unit s <= lib_ereal_unit t) /\
   (!s t. lib_ereal_unit s = lib_ereal_unit t <=> s = t) /\
   IMAGE lib_ereal_unit (:lib_ereal) = real_interval[-- &1,&1]`,
  MP_TAC LIB_EREAL_UNIT_REAL THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_unit; lib_ereal_le;
                LIB_EREAL_DISTINCT_ALL] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[LIB_EREAL_LE_ANTISYM];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `v:real` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `t:lib_ereal` SUBST1_TAC) THEN
      SPEC_TAC(`t:lib_ereal`,`t:lib_ereal`) THEN
      REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_unit] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_MESON_TAC[REAL_LT_IMP_LE];
      STRIP_TAC THEN ASM_CASES_TAC `v = -- &1` THENL
       [EXISTS_TAC `lib_ereal_bot` THEN ASM_REWRITE_TAC[lib_ereal_unit];
        ALL_TAC] THEN
      ASM_CASES_TAC `v = &1` THENL
       [EXISTS_TAC `lib_ereal_top` THEN ASM_REWRITE_TAC[lib_ereal_unit];
        ALL_TAC] THEN
      EXISTS_TAC `lib_ereal(v / (&1 - abs v))` THEN
      REWRITE_TAC[lib_ereal_unit] THEN
      SUBGOAL_THEN `abs v < &1` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `abs(v / (&1 - abs v)) = abs v / (&1 - abs v)`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ABS_DIV] THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `abs v < &1` THEN CONV_TAC REAL_FIELD]]);;

let LIB_EREAL_REL_OPEN = prove
 (`!w. open_in (subtopology euclideanreal (real_interval[-- &1,&1])) w <=>
       w SUBSET real_interval[-- &1,&1] /\
       !a. a IN w
           ==> ?e. &0 < e /\
                   !b. b IN real_interval[-- &1,&1] /\ abs(b - a) < e
                       ==> b IN w`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC; GSYM MTOPOLOGY_SUBMETRIC;
              OPEN_IN_MTOPOLOGY; SUBMETRIC; REAL_EUCLIDEAN_METRIC; INTER_UNIV;
              SUBSET; IN_MBALL] THEN
  MESON_TAC[]);;

let LIB_EREAL_OPEN_IN_UNIT = prove
 (`!u. open_in lib_ereal_topology u <=>
       open_in (subtopology euclideanreal (real_interval[-- &1,&1]))
               (IMAGE lib_ereal_unit u)`,
  SUBGOAL_THEN
   `open_in lib_ereal_topology =
    {u | open_in (subtopology euclideanreal (real_interval[-- &1,&1]))
                 (IMAGE lib_ereal_unit u)}`
   (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
  REWRITE_TAC[lib_ereal_topology; GSYM(CONJUNCT2 topology_tybij); istopology;
    IN_ELIM_THM; IMAGE_CLAUSES; OPEN_IN_EMPTY] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IMAGE_INTER_INJ; LIB_EREAL_UNIT; OPEN_IN_INTER];
    REPEAT STRIP_TAC THEN REWRITE_TAC[IMAGE_UNIONS] THEN
    MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    ASM SET_TAC[]]);;

let LIB_EREAL_TOPSPACE = prove
 (`topspace lib_ereal_topology = (:lib_ereal)`,
  ASM_SMT_TAC[OPEN_IN_SUBSET; LIB_EREAL_OPEN_IN_UNIT;
    LIB_EREAL_UNIT; OPEN_IN_TOPSPACE; TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEANREAL;
    INTER_UNIV]);;

let LIB_EREAL_UNIT_HOMEOMORPHIC_MAP = prove
 (`homeomorphic_map
     (lib_ereal_topology,
      subtopology euclideanreal (real_interval[-- &1,&1])) lib_ereal_unit`,
  MATCH_MP_TAC BIJECTIVE_OPEN_IMP_HOMEOMORPHIC_MAP THEN
  REWRITE_TAC[LIB_EREAL_TOPSPACE; TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEANREAL;
    INTER_UNIV; LIB_EREAL_UNIT; continuous_map; open_map; LIB_EREAL_OPEN_IN_UNIT;
    IN_UNIV] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 LIB_EREAL_UNIT))] THEN SET_TAC[];
    X_GEN_TAC `v:real->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    SUBGOAL_THEN `IMAGE lib_ereal_unit {x | lib_ereal_unit x IN v} = v`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(CONJUNCT2(CONJUNCT2 LIB_EREAL_UNIT)) THEN
    UNDISCH_TAC `v SUBSET topspace
                  (subtopology euclideanreal (real_interval[-- &1,&1]))` THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEANREAL; INTER_UNIV] THEN
    SET_TAC[]]);;

let LIB_EREAL_COMPACT_SPACE = prove
 (`compact_space lib_ereal_topology`,
  ASM_SMT_TAC[HOMEOMORPHIC_MAP_IMP_HOMEOMORPHIC_SPACE;
    LIB_EREAL_UNIT_HOMEOMORPHIC_MAP; HOMEOMORPHIC_COMPACT_SPACE;
    COMPACT_SPACE_SUBTOPOLOGY; COMPACT_IN_EUCLIDEANREAL_INTERVAL]);;

let LIB_EREAL_HAUSDORFF_SPACE = prove
 (`hausdorff_space lib_ereal_topology`,
  ASM_SMT_TAC[HOMEOMORPHIC_MAP_IMP_HOMEOMORPHIC_SPACE;
    LIB_EREAL_UNIT_HOMEOMORPHIC_MAP; HOMEOMORPHIC_HAUSDORFF_SPACE;
    HAUSDORFF_SPACE_SUBTOPOLOGY; HAUSDORFF_SPACE_EUCLIDEANREAL]);;

let LIB_EREAL_UNIT_LT = prove
 (`!s t. lib_ereal_lt s t <=> lib_ereal_unit s < lib_ereal_unit t`,
  REWRITE_TAC[GSYM LIB_EREAL_NOT_LE; GSYM REAL_NOT_LE; LIB_EREAL_UNIT]);;

let LIB_EREAL_UNIT_BOUNDS = prove
 (`(!t. -- &1 <= lib_ereal_unit t /\ lib_ereal_unit t <= &1) /\
   lib_ereal_unit lib_ereal_bot = -- &1 /\ lib_ereal_unit lib_ereal_top = &1 /\
   (!x. -- &1 < lib_ereal_unit(lib_ereal x) /\ lib_ereal_unit(lib_ereal x) < &1)`,
  REWRITE_TAC[lib_ereal_unit; LIB_EREAL_UNIT_REAL] THEN
  ASM_SMT_TAC[LIB_EREAL_UNIT; IN_IMAGE; IN_UNIV; IN_REAL_INTERVAL]);;

let LIB_EREAL_UNIT_SURJ = prove
 (`!b. -- &1 <= b /\ b <= &1 ==> ?t. lib_ereal_unit t = b`,
  MP_TAC(CONJUNCT2(CONJUNCT2 LIB_EREAL_UNIT)) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_REAL_INTERVAL] THEN
  MESON_TAC[]);;

let LIB_EREAL_UNIT_FINITE = prove
 (`!t. -- &1 < lib_ereal_unit t /\ lib_ereal_unit t < &1 <=>
       ?x. t = lib_ereal x`,
  ASM_SMT_TAC[LIB_EREAL_FORALL_THM; LIB_EREAL_UNIT_BOUNDS]);;

let LIB_EREAL_UNIT_SURJ_COE = prove
 (`!b. -- &1 < b /\ b < &1 ==> ?y. lib_ereal_unit(lib_ereal y) = b`,
  ASM_SMT_TAC[LIB_EREAL_UNIT_SURJ; LIB_EREAL_UNIT_FINITE]);;

let LIB_EREAL_OPEN_ORDER_IMP = prove
 (`!u. (!t. t IN u
            ==> ?e. &0 < e /\
                    !s. abs(lib_ereal_unit s - lib_ereal_unit t) < e ==> s IN u)
       ==> (lib_ereal_bot IN u
            ==> ?y. !s. lib_ereal_lt s (lib_ereal y) ==> s IN u) /\
           (lib_ereal_top IN u
            ==> ?y. !s. lib_ereal_lt (lib_ereal y) s ==> s IN u) /\
           (!x. lib_ereal x IN u
                ==> ?e. &0 < e /\ !y. abs(y - x) < e ==> lib_ereal y IN u)`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "U") THEN
  STRIP_ASSUME_TAC LIB_EREAL_UNIT_BOUNDS THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "U" (MP_TAC o SPEC `lib_ereal_bot`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `-- &1 + min e (&1) / &2` LIB_EREAL_UNIT_SURJ_COE) THEN
    ASM_SMT_TAC[LIB_EREAL_UNIT_LT];
    DISCH_TAC THEN REMOVE_THEN "U" (MP_TAC o SPEC `lib_ereal_top`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `&1 - min e (&1) / &2` LIB_EREAL_UNIT_SURJ_COE) THEN
    ASM_SMT_TAC[LIB_EREAL_UNIT_LT];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    REMOVE_THEN "U" (MP_TAC o SPEC `lib_ereal x`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(\y. y / (&1 + abs y)) real_continuous atreal x` MP_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_DIV_ATREAL THEN
      REWRITE_TAC[REAL_CONTINUOUS_AT_ID] THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN
      ASM_SMT_TAC[REAL_CONTINUOUS_CONST; REAL_CONTINUOUS_ABS; REAL_CONTINUOUS_AT_ID;
        ETA_AX];
      ALL_TAC] THEN
    ASM_SMT_TAC[real_continuous_atreal; lib_ereal_unit]]);;

let LIB_EREAL_OPEN_ORDER_REV = prove
 (`!u. (lib_ereal_bot IN u
        ==> ?y. !s. lib_ereal_lt s (lib_ereal y) ==> s IN u) /\
       (lib_ereal_top IN u
        ==> ?y. !s. lib_ereal_lt (lib_ereal y) s ==> s IN u) /\
       (!x. lib_ereal x IN u
            ==> ?e. &0 < e /\ !y. abs(y - x) < e ==> lib_ereal y IN u)
       ==> !t. t IN u
               ==> ?e. &0 < e /\
                       !s. abs(lib_ereal_unit s - lib_ereal_unit t) < e
                           ==> s IN u`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Hb")
    (CONJUNCTS_THEN2 (LABEL_TAC "Ht") (LABEL_TAC "Hf"))) THEN
  STRIP_ASSUME_TAC LIB_EREAL_UNIT_BOUNDS THEN
  MATCH_MP_TAC lib_ereal_INDUCT THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "Hb" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y:real`) THEN
    EXISTS_TAC `lib_ereal_unit(lib_ereal y) + &1` THEN
    ASM_SMT_TAC[LIB_EREAL_UNIT_LT];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    REMOVE_THEN "Hf" (MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `lib_ereal_unit(lib_ereal(x - d / &2)) < lib_ereal_unit(lib_ereal x) /\
      lib_ereal_unit(lib_ereal x) < lib_ereal_unit(lib_ereal(x + d / &2))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM LIB_EREAL_UNIT_LT; LIB_EREAL_LT] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC
     `min (lib_ereal_unit(lib_ereal x) - lib_ereal_unit(lib_ereal(x - d / &2)))
          (lib_ereal_unit(lib_ereal(x + d / &2)) - lib_ereal_unit(lib_ereal x))` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `s:lib_ereal` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `lib_ereal_lt (lib_ereal(x - d / &2)) s /\
      lib_ereal_lt s (lib_ereal(x + d / &2))`
    MP_TAC THENL
     [REWRITE_TAC[LIB_EREAL_UNIT_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `s:lib_ereal` LIB_EREAL_CASES) THEN
    ASM_SMT_TAC[LIB_EREAL_LT];
    DISCH_TAC THEN REMOVE_THEN "Ht" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y:real`) THEN
    EXISTS_TAC `&1 - lib_ereal_unit(lib_ereal y)` THEN
    ASM_SMT_TAC[LIB_EREAL_UNIT_LT]]);;

let LIB_EREAL_OPEN_IN = prove
 (`!u. open_in lib_ereal_topology u <=>
       (lib_ereal_bot IN u
        ==> ?y. !s. lib_ereal_lt s (lib_ereal y) ==> s IN u) /\
       (lib_ereal_top IN u
        ==> ?y. !s. lib_ereal_lt (lib_ereal y) s ==> s IN u) /\
       (!x. lib_ereal x IN u
            ==> ?e. &0 < e /\ !y. abs(y - x) < e ==> lib_ereal y IN u)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `open_in lib_ereal_topology u <=>
    !t. t IN u
        ==> ?e. &0 < e /\
                !s. abs(lib_ereal_unit s - lib_ereal_unit t) < e ==> s IN u`
  SUBST1_TAC THENL
   [REWRITE_TAC[LIB_EREAL_OPEN_IN_UNIT; LIB_EREAL_REL_OPEN] THEN
    SUBGOAL_THEN `IMAGE lib_ereal_unit u SUBSET real_interval[-- &1,&1]`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL; LIB_EREAL_UNIT_BOUNDS];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
     [GSYM(CONJUNCT2(CONJUNCT2 LIB_EREAL_UNIT))] THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; IN_UNIV] THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[LIB_EREAL_UNIT];
    EQ_TAC THEN REWRITE_TAC[LIB_EREAL_OPEN_ORDER_IMP; LIB_EREAL_OPEN_ORDER_REV]]);;

let LIB_EREAL_LT_LT_TRANS = prove
 (`!a b c. lib_ereal_lt a b /\ lib_ereal_lt b c ==> lib_ereal_lt a c`,
  MESON_TAC[LIB_EREAL_LT_TRANS; LIB_EREAL_LT_IMP_LE]);;

let LIB_EREAL_OPEN_HALFLINES = prove
 (`!t. open_in lib_ereal_topology {s | lib_ereal_lt s t} /\
       open_in lib_ereal_topology {s | lib_ereal_lt t s}`,
  GEN_TAC THEN
  REWRITE_TAC[LIB_EREAL_OPEN_IN_UNIT; OPEN_IN_SUBTOPOLOGY; GSYM REAL_OPEN_IN] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `{x | x < lib_ereal_unit t}`;
    EXISTS_TAC `{x | x > lib_ereal_unit t}`] THEN
  REWRITE_TAC[REAL_OPEN_HALFSPACE_LT; REAL_OPEN_HALFSPACE_GT; real_gt;
              GSYM(CONJUNCT2(CONJUNCT2 LIB_EREAL_UNIT)); LIB_EREAL_UNIT_LT] THEN
  SET_TAC[]);;

let LIB_EREAL_CLOSED_HALFLINES = prove
 (`!t. closed_in lib_ereal_topology {s | lib_ereal_le s t} /\
       closed_in lib_ereal_topology {s | lib_ereal_le t s}`,
  GEN_TAC THEN REWRITE_TAC[closed_in; LIB_EREAL_TOPSPACE; SUBSET_UNIV] THEN
  SUBGOAL_THEN `(:lib_ereal) DIFF {s | lib_ereal_le s t} = {s | lib_ereal_lt t s} /\
                (:lib_ereal) DIFF {s | lib_ereal_le t s} = {s | lib_ereal_lt s t}`
   (fun th -> REWRITE_TAC[th; LIB_EREAL_OPEN_HALFLINES]) THEN
  REWRITE_TAC[EXTENSION; IN_DIFF; IN_UNIV; IN_ELIM_THM; LIB_EREAL_NOT_LE]);;

let LIB_EREAL_LIMIT = prove
 (`!(f:A->lib_ereal) t net.
        limit lib_ereal_topology f t net <=>
        (!y. lib_ereal_lt (lib_ereal y) t
             ==> eventually (\a. lib_ereal_lt (lib_ereal y) (f a)) net) /\
        (!y. lib_ereal_lt t (lib_ereal y)
             ==> eventually (\a. lib_ereal_lt (f a) (lib_ereal y)) net)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[limit; LIB_EREAL_TOPSPACE; IN_UNIV] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[LIB_EREAL_OPEN_HALFLINES];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "C1") (LABEL_TAC "C2")) THEN
    X_GEN_TAC `u:lib_ereal->bool` THEN REWRITE_TAC[LIB_EREAL_OPEN_IN] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (LABEL_TAC "Ob")
        (CONJUNCTS_THEN2 (LABEL_TAC "Ot") (LABEL_TAC "Of")))
      ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL LIB_EREAL_CASES) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[LIB_EREAL_LT; EVENTUALLY_MONO];
      ASM_SMT_TAC[LIB_EREAL_LT; EVENTUALLY_MONO];
      REMOVE_THEN "Of" (MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `!s. lib_ereal_lt (lib_ereal(x - e)) s /\
                        lib_ereal_lt s (lib_ereal(x + e)) ==> s IN u`
      ASSUME_TAC THENL
       [REWRITE_TAC[LIB_EREAL_FORALL_THM; LIB_EREAL_LT] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "C1" (MP_TAC o SPEC `x - e`) THEN
      REMOVE_THEN "C2" (MP_TAC o SPEC `x + e`) THEN
      REWRITE_TAC[LIB_EREAL_LT] THEN
      ASM_SMT_TAC[EVENTUALLY_AND; EVENTUALLY_MONO]]]);;

let LIB_EREAL_LIMIT_COE = prove
 (`!(f:A->real) x net.
        limit lib_ereal_topology (\a. lib_ereal (f a)) (lib_ereal x) net <=>
        (f ---> x) net`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIB_EREAL_LIMIT; LIB_EREAL_LT; tendsto_real] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x + e`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x - e`) THEN
    ASM_SMT_TAC[EVENTUALLY_AND; EVENTUALLY_MONO];
    DISCH_TAC THEN CONJ_TAC THEN ASM_SMT_TAC[REAL_SUB_LT; EVENTUALLY_MONO]]);;

let LIB_EREAL_LT_NEG_COE = prove
 (`(!s y. lib_ereal_lt (lib_ereal y) (lib_ereal_neg s) <=>
          lib_ereal_lt s (lib_ereal(--y))) /\
   (!s y. lib_ereal_lt (lib_ereal_neg s) (lib_ereal y) <=>
          lib_ereal_lt (lib_ereal(--y)) s)`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_neg; LIB_EREAL_LT] THEN
  REAL_ARITH_TAC);;

let LIB_EREAL_LIMIT_NEG = prove
 (`!(f:A->lib_ereal) t net.
        limit lib_ereal_topology (\a. lib_ereal_neg (f a)) (lib_ereal_neg t) net
        <=> limit lib_ereal_topology f t net`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIB_EREAL_LIMIT; LIB_EREAL_LT_NEG_COE] THEN
  EQ_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "b")) THEN
  CONJ_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THENL
   [REMOVE_THEN "b" (MP_TAC o SPEC `--y`);
    REMOVE_THEN "a" (MP_TAC o SPEC `--y`);
    REMOVE_THEN "b" (MP_TAC o SPEC `--y`);
    REMOVE_THEN "a" (MP_TAC o SPEC `--y`)] THEN
  ASM_REWRITE_TAC[REAL_NEG_NEG]);;

let LIB_EREAL_LT_ADD_LOWER = prove
 (`!s t y1 y2. lib_ereal_lt (lib_ereal y1) s /\ lib_ereal_lt (lib_ereal y2) t
               ==> lib_ereal_lt (lib_ereal(y1 + y2)) (lib_ereal_add s t)`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_add; LIB_EREAL_LT] THEN
  REAL_ARITH_TAC);;

let LIB_EREAL_LT_ADD_UPPER = prove
 (`!s t z1 z2. lib_ereal_lt s (lib_ereal z1) /\ lib_ereal_lt t (lib_ereal z2)
               ==> lib_ereal_lt (lib_ereal_add s t) (lib_ereal(z1 + z2))`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_add; LIB_EREAL_LT] THEN
  REAL_ARITH_TAC);;

let LIB_EREAL_ADD_SPLIT_LOWER = prove
 (`!s t y. lib_ereal_lt (lib_ereal y) (lib_ereal_add s t)
           ==> ?y1 y2. y1 + y2 = y /\ lib_ereal_lt (lib_ereal y1) s /\
                       lib_ereal_lt (lib_ereal y2) t`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `s:lib_ereal` LIB_EREAL_CASES) THEN
  MP_TAC(SPEC_ALL LIB_EREAL_CASES) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[lib_ereal_add; LIB_EREAL_LT] THEN
  REPEAT STRIP_TAC THEN
  FIRST (map (fun (a,b) -> MAP_EVERY EXISTS_TAC [a;b] THEN ASM_REAL_ARITH_TAC)
    [`y:real`,`&0`;
     `y - x + &1`,`x - &1`;
     `x - &1`,`y - x + &1`;
     `x - (x + x' - y) / &2`,`x' - (x + x' - y) / &2`;
     `x' - (x + x' - y) / &2`,`x - (x + x' - y) / &2`]));;

let LIB_EREAL_ADD_SPLIT_UPPER = prove
 (`!s t z. lib_ereal_lt (lib_ereal_add s t) (lib_ereal z) /\
           ~(s = lib_ereal_bot /\ t = lib_ereal_top) /\
           ~(s = lib_ereal_top /\ t = lib_ereal_bot)
           ==> ?z1 z2. z1 + z2 = z /\ lib_ereal_lt s (lib_ereal z1) /\
                       lib_ereal_lt t (lib_ereal z2)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `s:lib_ereal` LIB_EREAL_CASES) THEN
  MP_TAC(SPEC_ALL LIB_EREAL_CASES) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[lib_ereal_add; LIB_EREAL_LT; LIB_EREAL_DISTINCT_ALL] THEN
  REPEAT STRIP_TAC THEN
  FIRST (map (fun (a,b) -> MAP_EVERY EXISTS_TAC [a;b] THEN ASM_REAL_ARITH_TAC)
    [`z / &2`,`z / &2`;
     `z - x - &1`,`x + &1`;
     `x + &1`,`z - x - &1`;
     `x + (z - x - x') / &2`,`x' + (z - x - x') / &2`;
     `x' + (z - x - x') / &2`,`x + (z - x - x') / &2`]));;

let LIB_EREAL_LIMIT_ADD = prove
 (`!(f:A->lib_ereal) g s t net.
        limit lib_ereal_topology f s net /\ limit lib_ereal_topology g t net /\
        ~(s = lib_ereal_bot /\ t = lib_ereal_top) /\
        ~(s = lib_ereal_top /\ t = lib_ereal_bot)
        ==> limit lib_ereal_topology (\a. lib_ereal_add (f a) (g a))
                  (lib_ereal_add s t) net`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIB_EREAL_LIMIT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "F1") (LABEL_TAC "F2"))
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "G1") (LABEL_TAC "G2"))
       STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP LIB_EREAL_ADD_SPLIT_LOWER) THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:real` (X_CHOOSE_THEN `y2:real`
      (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC))) THEN
    REMOVE_THEN "F1" (MP_TAC o SPEC `y1:real`) THEN
    REMOVE_THEN "G1" (MP_TAC o SPEC `y2:real`) THEN
    ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    MESON_TAC[LIB_EREAL_LT_ADD_LOWER];
    MP_TAC(SPECL [`s:lib_ereal`; `t:lib_ereal`; `y:real`]
      LIB_EREAL_ADD_SPLIT_UPPER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z1:real` (X_CHOOSE_THEN `z2:real`
      (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC))) THEN
    REMOVE_THEN "F2" (MP_TAC o SPEC `z1:real`) THEN
    REMOVE_THEN "G2" (MP_TAC o SPEC `z2:real`) THEN
    ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    MESON_TAC[LIB_EREAL_LT_ADD_UPPER]]);;
