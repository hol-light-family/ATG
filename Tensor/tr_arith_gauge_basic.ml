(* ========================================================================= *)
(* Calculus of the gauge system of the places of a number field: the         *)
(* archimedean costs, the laws of the mean (positivity, linearity, the       *)
(* product formula), light functions and functions with a given mean.        *)
(*                                                                           *)
(* Conventions: see the headers of Tensor/tr_arith_place_defs.ml and         *)
(* Tensor/tr_arith_gauge_defs.ml (the system is that of the places of a      *)
(* number field k).                                                          *)
(*                                                                           *)
(*   tr_arith_gauge_has_mean k f m <=> f is light and its mean is m          *)
(*                                                                           *)
(* The laws of the system are the theorems TR_ARITH_GAUGE_LIGHT_ARCH,        *)
(* TR_ARITH_GAUGE_LIGHT_LOG, TR_ARITH_GAUGE_LIGHT_ADD,                       *)
(* TR_ARITH_GAUGE_LIGHT_MUL, TR_ARITH_GAUGE_MEAN_ARCH,                       *)
(* TR_ARITH_GAUGE_PRODUCT_FORMULA, TR_ARITH_GAUGE_MEAN_MONO,                 *)
(* TR_ARITH_GAUGE_MEAN_ADD and TR_ARITH_GAUGE_MEAN_MUL, stated here because  *)
(* the lemmas of this file use them; hypotheses quantified over all places   *)
(* are over v IN tr_arith_place k. The statements with log assume that x is  *)
(* not zero (log 0 is unspecified).                                          *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 48 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_arith_gauge_defs.ml";;
needs "Tensor/tr_arith_place_product.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_arith_gauge_has_mean = new_definition
 `tr_arith_gauge_has_mean (k:A ring) (f:(A->real)+(A->bool)->real) (m:real) <=>
        tr_arith_gauge_light k f /\ tr_arith_gauge_mean k f = m`;;

(* ------------------------------------------------------------------------- *)
(* Archimedean costs.                                                        *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_GAUGE_ARCH_EQ = prove
 (`!(v:(A->real)+(A->bool)) c.
        tr_arith_place_is_inf v ==> tr_arith_gauge_arch v c = c`,
  SIMP_TAC[tr_arith_gauge_arch]);;

let TR_ARITH_GAUGE_ARCH_EQ_ZERO = prove
 (`!(v:(A->real)+(A->bool)) c.
        ~tr_arith_place_is_inf v ==> tr_arith_gauge_arch v c = &0`,
  SIMP_TAC[tr_arith_gauge_arch]);;

let TR_ARITH_GAUGE_ARCH_ADD = prove
 (`!(v:(A->real)+(A->bool)) a b.
        tr_arith_gauge_arch v (a + b) =
        tr_arith_gauge_arch v a + tr_arith_gauge_arch v b`,
  ASM_SMT_TAC[tr_arith_gauge_arch]);;

let TR_ARITH_GAUGE_ARCH_SUB = prove
 (`!(v:(A->real)+(A->bool)) a b.
        tr_arith_gauge_arch v (a - b) =
        tr_arith_gauge_arch v a - tr_arith_gauge_arch v b`,
  ASM_SMT_TAC[tr_arith_gauge_arch]);;

let TR_ARITH_GAUGE_ARCH_CONST_MUL = prove
 (`!(v:(A->real)+(A->bool)) a b.
        tr_arith_gauge_arch v (a * b) = a * tr_arith_gauge_arch v b`,
  ASM_SMT_TAC[tr_arith_gauge_arch]);;

let TR_ARITH_GAUGE_ARCH_MONO = prove
 (`!(v:(A->real)+(A->bool)) a b.
        a <= b ==> tr_arith_gauge_arch v a <= tr_arith_gauge_arch v b`,
  ASM_SMT_TAC[tr_arith_gauge_arch]);;

let TR_ARITH_GAUGE_ARCH_NONNEG = prove
 (`!(v:(A->real)+(A->bool)) a.
        &0 <= a ==> &0 <= tr_arith_gauge_arch v a`,
  ASM_SMT_TAC[tr_arith_gauge_arch]);;

(* ------------------------------------------------------------------------- *)
(* The laws of the system.                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PLACE_WEIGHT_NONNEG = prove
 (`!(k:A ring) v. &0 <= tr_arith_place_weight k v`,
  SIMP_TAC[tr_arith_place_weight; REAL_LE_DIV; REAL_POS]);;

let TR_ARITH_GAUGE_LIGHT_SUPPORT = prove
 (`!(k:A ring) f g h.
        tr_arith_gauge_light k f /\ tr_arith_gauge_light k g /\
        (!v. v IN tr_arith_place k /\ ~(h v = &0)
             ==> ~(f v = &0) \/ ~(g v = &0))
        ==> tr_arith_gauge_light k h`,
  REWRITE_TAC[tr_arith_gauge_light] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[FINITE_UNION]);;

let TR_ARITH_GAUGE_MEAN_SUPERSET = prove
 (`!(k:A ring) f t.
        t SUBSET tr_arith_place k /\
        (!v. v IN tr_arith_place k /\ ~(v IN t) ==> f v = &0)
        ==> tr_arith_gauge_mean k f =
            sum t (\v. tr_arith_place_weight k v * f v)`,
  ASM_SMT_TAC[tr_arith_gauge_mean; SUM_SUPERSET]);;

let TR_ARITH_GAUGE_LIGHT_ARCH = prove
 (`!(k:A ring) c.
        number_field k ==> tr_arith_gauge_light k (\v. tr_arith_gauge_arch v c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_arith_gauge_light] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{v | v IN tr_arith_place (k:A ring) /\ tr_arith_place_is_inf v}` THEN
  ASM_SMT_TAC[TR_ARITH_PLACE_FINITE_IS_INF; tr_arith_gauge_arch]);;

let TR_ARITH_GAUGE_LIGHT_LOG = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> tr_arith_gauge_light k (\v. log(tr_arith_place_abv k v x))`,
  SIMP_TAC[tr_arith_gauge_light; TR_ARITH_PLACE_HAS_FINITE_SUPPORT_LOG]);;

let TR_ARITH_GAUGE_LIGHT_ADD = prove
 (`!(k:A ring) f g.
        tr_arith_gauge_light k f /\ tr_arith_gauge_light k g
        ==> tr_arith_gauge_light k (\v. f v + g v)`,
  ASM_SMT_TAC[TR_ARITH_GAUGE_LIGHT_SUPPORT]);;

let TR_ARITH_GAUGE_LIGHT_MUL = prove
 (`!(k:A ring) c f.
        tr_arith_gauge_light k f ==> tr_arith_gauge_light k (\v. c * f v)`,
  ASM_SMT_TAC[TR_ARITH_GAUGE_LIGHT_SUPPORT]);;

let TR_ARITH_GAUGE_MEAN_ARCH = prove
 (`!(k:A ring) c.
        number_field k ==> tr_arith_gauge_mean k (\v. tr_arith_gauge_arch v c) = c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_arith_gauge_mean] THEN
  MP_TAC(ISPECL [`k:A ring`;
     `\v. tr_arith_place_weight (k:A ring) v * tr_arith_gauge_arch v c`]
    TR_ARITH_PLACE_FINSUM_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{v | v IN tr_arith_place (k:A ring) /\ tr_arith_place_is_inf v}` THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_FINITE_IS_INF; tr_arith_gauge_arch];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[tr_arith_gauge_arch; tr_arith_place_is_inf; REAL_MUL_RZERO; SUM_0; REAL_ADD_RID;
    SUM_RMUL; TR_ARITH_PLACE_SUM_WEIGHT_INF; REAL_MUL_LID]);;

let TR_ARITH_GAUGE_PRODUCT_FORMULA = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> tr_arith_gauge_mean k (\v. log(tr_arith_place_abv k v x)) = &0`,
  SIMP_TAC[tr_arith_gauge_mean; TR_ARITH_PLACE_PRODUCT_FORMULA]);;

let TR_ARITH_GAUGE_LIGHT_WEIGHTED = prove
 (`!(k:A ring) f.
        tr_arith_gauge_light k f
        ==> FINITE {v | v IN tr_arith_place k /\
                        ~(tr_arith_place_weight k v * f v = &0)}`,
  REWRITE_TAC[tr_arith_gauge_light] THEN ASM_SMT_TAC[FINITE_SUBSET]);;

let TR_ARITH_GAUGE_MEAN_MONO = prove
 (`!(k:A ring) f g.
        number_field k /\ tr_arith_gauge_light k f /\ tr_arith_gauge_light k g /\
        (!v. v IN tr_arith_place k ==> f v <= g v)
        ==> tr_arith_gauge_mean k f <= tr_arith_gauge_mean k g`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_gauge_light]) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:(A->real)+(A->bool)->real`;
    `{v | v IN tr_arith_place k /\
          ~((f:(A->real)+(A->bool)->real) v = &0)} UNION
     {v | v IN tr_arith_place (k:A ring) /\
          ~((g:(A->real)+(A->bool)->real) v = &0)}`]
    TR_ARITH_GAUGE_MEAN_SUPERSET) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:(A->real)+(A->bool)->real`;
    `{v | v IN tr_arith_place k /\
          ~((f:(A->real)+(A->bool)->real) v = &0)} UNION
     {v | v IN tr_arith_place (k:A ring) /\
          ~((g:(A->real)+(A->bool)->real) v = &0)}`]
    TR_ARITH_GAUGE_MEAN_SUPERSET) THEN
  ASM_SMT_TAC[SUM_LE; FINITE_UNION; REAL_LE_LMUL;
    TR_ARITH_PLACE_WEIGHT_NONNEG]);;

let TR_ARITH_GAUGE_MEAN_ADD = prove
 (`!(k:A ring) f g.
        tr_arith_gauge_light k f /\ tr_arith_gauge_light k g
        ==> tr_arith_gauge_mean k (\v. f v + g v) =
            tr_arith_gauge_mean k f + tr_arith_gauge_mean k g`,
  ASM_SIMP_TAC[tr_arith_gauge_mean; REAL_ADD_LDISTRIB; SUM_ADD_GEN;
    TR_ARITH_GAUGE_LIGHT_WEIGHTED]);;

let TR_ARITH_GAUGE_MEAN_MUL = prove
 (`!(k:A ring) c f.
        tr_arith_gauge_light k f
        ==> tr_arith_gauge_mean k (\v. c * f v) = c * tr_arith_gauge_mean k f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_arith_gauge_mean] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `w * (c * f:real) = c * w * f`] THEN
  REWRITE_TAC[SUM_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Light functions.                                                          *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_GAUGE_LIGHT_ABS = prove
 (`!(k:A ring) f.
        tr_arith_gauge_light k f ==> tr_arith_gauge_light k (\v. abs(f v))`,
  ASM_SMT_TAC[TR_ARITH_GAUGE_LIGHT_SUPPORT]);;

let TR_ARITH_GAUGE_LIGHT_NEG = prove
 (`!(k:A ring) f.
        tr_arith_gauge_light k f ==> tr_arith_gauge_light k (\v. --(f v))`,
  ASM_SMT_TAC[TR_ARITH_GAUGE_LIGHT_SUPPORT]);;

let TR_ARITH_GAUGE_LIGHT_SUB = prove
 (`!(k:A ring) f g.
        tr_arith_gauge_light k f /\ tr_arith_gauge_light k g
        ==> tr_arith_gauge_light k (\v. f v - g v)`,
  ASM_SMT_TAC[TR_ARITH_GAUGE_LIGHT_SUPPORT]);;

let TR_ARITH_GAUGE_LIGHT_SUM = prove
 (`!(k:A ring) (s:B->bool) (f:B->(A->real)+(A->bool)->real).
        FINITE s /\ (!i. i IN s ==> tr_arith_gauge_light k (f i))
        ==> tr_arith_gauge_light k (\v. sum s (\i. f i v))`,
  REWRITE_TAC[tr_arith_gauge_light] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\i. {v | v IN tr_arith_place (k:A ring) /\
                            ~((f:B->(A->real)+(A->bool)->real) i v = &0)}) s)` THEN
  ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[SUM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The mean.                                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_GAUGE_MEAN_NEG = prove
 (`!(k:A ring) f.
        tr_arith_gauge_light k f
        ==> tr_arith_gauge_mean k (\v. --(f v)) = --(tr_arith_gauge_mean k f)`,
  REWRITE_TAC[tr_arith_gauge_mean; REAL_MUL_RNEG; SUM_NEG]);;

let TR_ARITH_GAUGE_MEAN_SUB = prove
 (`!(k:A ring) f g.
        tr_arith_gauge_light k f /\ tr_arith_gauge_light k g
        ==> tr_arith_gauge_mean k (\v. f v - g v) =
            tr_arith_gauge_mean k f - tr_arith_gauge_mean k g`,
  ASM_SIMP_TAC[TR_ARITH_GAUGE_MEAN_ADD; TR_ARITH_GAUGE_LIGHT_NEG; TR_ARITH_GAUGE_MEAN_NEG;
    real_sub]);;

let TR_ARITH_GAUGE_MEAN_SUM = prove
 (`!(k:A ring) (s:B->bool) (f:B->(A->real)+(A->bool)->real).
        FINITE s /\ (!i. i IN s ==> tr_arith_gauge_light k (f i))
        ==> tr_arith_gauge_mean k (\v. sum s (\i. f i v)) =
            sum s (\i. tr_arith_gauge_mean k (f i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?t. FINITE t /\ t SUBSET tr_arith_place k /\
        !i v. i IN s /\ v IN tr_arith_place k /\ ~(v IN t)
              ==> (f:B->(A->real)+(A->bool)->real) i v = &0`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `UNIONS (IMAGE (\i. {v | v IN tr_arith_place (k:A ring) /\
                              ~((f:B->(A->real)+(A->bool)->real) i v = &0)}) s)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_gauge_light]) THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE; UNIONS_SUBSET; UNIONS_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `\v. sum s (\i. (f:B->(A->real)+(A->bool)->real) i v)`;
                 `t:((A->real)+(A->bool))->bool`]
    TR_ARITH_GAUGE_MEAN_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[SUM_EQ_0];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[TR_ARITH_GAUGE_MEAN_SUPERSET]);;

(* ------------------------------------------------------------------------- *)
(* Functions with a given mean.                                              *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_GAUGE_LIGHT_HAS_MEAN = prove
 (`!(k:A ring) f.
        tr_arith_gauge_light k f
        ==> tr_arith_gauge_has_mean k f (tr_arith_gauge_mean k f)`,
  SIMP_TAC[tr_arith_gauge_has_mean]);;

let TR_ARITH_GAUGE_HAS_MEAN_LE = prove
 (`!(k:A ring) f g a b.
        number_field k /\
        tr_arith_gauge_has_mean k f a /\ tr_arith_gauge_has_mean k g b /\
        (!v. v IN tr_arith_place k ==> f v <= g v)
        ==> a <= b`,
  ASM_SMT_TAC[tr_arith_gauge_has_mean; TR_ARITH_GAUGE_MEAN_MONO]);;

let TR_ARITH_GAUGE_HAS_MEAN_ARCH = prove
 (`!(k:A ring) c.
        number_field k
        ==> tr_arith_gauge_has_mean k (\v. tr_arith_gauge_arch v c) c`,
  SIMP_TAC[tr_arith_gauge_has_mean; TR_ARITH_GAUGE_LIGHT_ARCH;
           TR_ARITH_GAUGE_MEAN_ARCH]);;

let TR_ARITH_GAUGE_HAS_MEAN_LOG = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> tr_arith_gauge_has_mean k (\v. log(tr_arith_place_abv k v x)) (&0)`,
  SIMP_TAC[tr_arith_gauge_has_mean; TR_ARITH_GAUGE_LIGHT_LOG;
           TR_ARITH_GAUGE_PRODUCT_FORMULA]);;

let TR_ARITH_GAUGE_HAS_MEAN_ADD = prove
 (`!(k:A ring) f g a b.
        tr_arith_gauge_has_mean k f a /\ tr_arith_gauge_has_mean k g b
        ==> tr_arith_gauge_has_mean k (\v. f v + g v) (a + b)`,
  ASM_SMT_TAC[tr_arith_gauge_has_mean; TR_ARITH_GAUGE_LIGHT_ADD; TR_ARITH_GAUGE_MEAN_ADD]);;

let TR_ARITH_GAUGE_HAS_MEAN_SUB = prove
 (`!(k:A ring) f g a b.
        tr_arith_gauge_has_mean k f a /\ tr_arith_gauge_has_mean k g b
        ==> tr_arith_gauge_has_mean k (\v. f v - g v) (a - b)`,
  ASM_SMT_TAC[tr_arith_gauge_has_mean; TR_ARITH_GAUGE_LIGHT_SUB; TR_ARITH_GAUGE_MEAN_SUB]);;

let TR_ARITH_GAUGE_HAS_MEAN_CONST_MUL = prove
 (`!(k:A ring) c f a.
        tr_arith_gauge_has_mean k f a
        ==> tr_arith_gauge_has_mean k (\v. c * f v) (c * a)`,
  ASM_SMT_TAC[tr_arith_gauge_has_mean; TR_ARITH_GAUGE_LIGHT_MUL; TR_ARITH_GAUGE_MEAN_MUL]);;

let TR_ARITH_GAUGE_HAS_MEAN_SUM = prove
 (`!(k:A ring) (s:B->bool) (f:B->(A->real)+(A->bool)->real) (m:B->real).
        FINITE s /\ (!i. i IN s ==> tr_arith_gauge_has_mean k (f i) (m i))
        ==> tr_arith_gauge_has_mean k (\v. sum s (\i. f i v)) (sum s m)`,
  ASM_SMT_TAC[tr_arith_gauge_has_mean; TR_ARITH_GAUGE_LIGHT_SUM; TR_ARITH_GAUGE_MEAN_SUM;
    SUM_EQ]);;
