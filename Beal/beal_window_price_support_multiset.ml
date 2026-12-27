(* ========================================================================= *)
(* Support file of Beal/beal_window_price_test.ml and the files above it:    *)
(* finite multisets as multiplicity functions.                               *)
(*                                                                           *)
(*   beal_wp_multiset t              t:P->num is a multiset: it has finite   *)
(*                                   support; t p is the multiplicity of p   *)
(*   (\p. 0), (\p. if p = a then 1 else 0), (\p. s p + t p)                  *)
(*                                   the empty multiset, the singleton of a, *)
(*                                   the sum of s and t (no constants)       *)
(*   ~(t a = 0)                      a is a member of t                      *)
(*   !p. s p <= t p                  the order of multisets                  *)
(*   beal_wp_multiset_map g t        the image of t under g                  *)
(*   beal_wp_multiset_sum w t        the sum of w over t (w real)            *)
(*   (\p. nsum J (\j. f j p))        the finite sum of the multisets f j     *)
(*   beal_wp_multiset_bind mm ff     the sum of the multisets ff z over the  *)
(*                                   multiset mm                             *)
(*   BEAL_WP_MULTISET_INDUCT         induction: zero, singletons, sums       *)
(*   BEAL_WP_MULTISET_MEM_MAP, _MAP_MAP, ...   the laws of the map           *)
(*                                                                           *)
(* Encoding. As RH/rh_clock_window_series.ml (rh_clock_window_multiset,      *)
(* which is not in the prelude): a multiset on a type P is its multiplicity  *)
(* function P->num, and it is a multiset when its support is finite.         *)
(* Equality of multisets is equality of the functions. beal_wp_multiset_map  *)
(* g and beal_wp_multiset_sum w are additive: BEAL_WP_MULTISET_MAP_ADD,      *)
(* _SUM_ADD (and _MAP_ZERO, _SUM_ZERO, _MAP_NSUM, _SUM_NSUM for zero and for *)
(* finite sums). For a function with infinite support the map and the sum    *)
(* are whatever nsum and sum give (0 on an infinite fibre); every statement  *)
(* that needs finiteness has the hypothesis beal_wp_multiset. The statements *)
(* without that hypothesis hold for all functions.                           *)
(* Inputs: the sums of the core (nsum, sum) only.                            *)
(* Used in Beal/beal_window_price_test.ml (tests are multisets of pairs      *)
(* (command, top); pull, scale, discount are maps and fee is a sum) and in   *)
(* Beal/beal_window_price_recession.ml (strip, premium).                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

(* A multiset: the multiplicity function has finite support *)
let beal_wp_multiset = new_definition
 `beal_wp_multiset (t:P->num) <=> FINITE {p | ~(t p = 0)}`;;

(* The image of a multiset under g *)
let beal_wp_multiset_map = new_definition
 `beal_wp_multiset_map (g:P->Q) (t:P->num) = \q. nsum {p | g p = q} t`;;

(* The sum of a real function w over a multiset *)
let beal_wp_multiset_sum = new_definition
 `beal_wp_multiset_sum (w:P->real) (t:P->num) = sum (:P) (\p. &(t p) * w p)`;;

(* ------------------------------------------------------------------------- *)
(* Multisets: zero, singletons, sums, induction.                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MULTISET_ZERO = prove
 (`beal_wp_multiset (\p:P. 0)`,
  REWRITE_TAC[beal_wp_multiset; EMPTY_GSPEC; FINITE_EMPTY]);;

let BEAL_WP_MULTISET_SING = prove
 (`!a:P. beal_wp_multiset (\p. if p = a then 1 else 0)`,
  GEN_TAC THEN REWRITE_TAC[beal_wp_multiset] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a:P}` THEN
  ASM_SMT_TAC[FINITE_SING]);;

let BEAL_WP_MULTISET_ADD = prove
 (`!(s:P->num) t.
        beal_wp_multiset s /\ beal_wp_multiset t
        ==> beal_wp_multiset (\p. s p + t p)`,
  REWRITE_TAC[beal_wp_multiset; ADD_EQ_0; DE_MORGAN_THM;
              SET_RULE `{p:A | P p \/ Q p} = {p | P p} UNION {p | Q p}`;
              FINITE_UNION]);;

(* Finite sums of multisets *)
let BEAL_WP_MULTISET_NSUM = prove
 (`!(J:I->bool) (f:I->P->num).
        FINITE J /\ (!j. j IN J ==> beal_wp_multiset (f j))
        ==> beal_wp_multiset (\p. nsum J (\j. f j p))`,
  REWRITE_TAC[beal_wp_multiset] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `UNIONS (IMAGE (\j:I. {p:P | ~(f j p = 0)}) J)` THEN
  ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE; SUBSET; IN_UNIONS;
    EXISTS_IN_IMAGE; IN_ELIM_THM; NSUM_EQ_0_IFF] THEN MESON_TAC[]);;

(* Induction on multisets: zero, singletons, sums *)
let BEAL_WP_MULTISET_INDUCT = prove
 (`!R. R (\p:P. 0) /\
       (!a. R (\p. if p = a then 1 else 0)) /\
       (!s t. beal_wp_multiset s /\ beal_wp_multiset t /\ R s /\ R t
              ==> R (\p. s p + t p))
       ==> !t. beal_wp_multiset t ==> R t`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n (a:P). R (\p. if p = a then n else 0) /\
              beal_wp_multiset (\p. if p = a then n else 0)`
  STRIP_ASSUME_TAC THENL
   [INDUCT_TAC THEN GEN_TAC THENL
     [ASM_REWRITE_TAC[COND_ID; BEAL_WP_MULTISET_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\p:P. if p = a then SUC n else 0) =
      (\p. (\p. if p = a then n else 0) p + (\p. if p = a then 1 else 0) p)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_WP_MULTISET_SING; BEAL_WP_MULTISET_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. FINITE u
        ==> !t:P->num. (!p. ~(t p = 0) ==> p IN u)
                       ==> R t /\ beal_wp_multiset t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FUN_EQ_THM; BEAL_WP_MULTISET_ZERO];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:P`; `u:P->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `t:P->num` THEN REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `t = (\p:P. (\p. if p = a then 0 else t p) p +
                 (\p. if p = a then t a else 0) p)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\p:P. if p = a then 0 else t p`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_WP_MULTISET_ADD];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_wp_multiset]);;

(* ------------------------------------------------------------------------- *)
(* Maps.                                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MULTISET_MAP = prove
 (`!(g:P->Q) t. beal_wp_multiset t ==> beal_wp_multiset (beal_wp_multiset_map g t)`,
  REWRITE_TAC[beal_wp_multiset; beal_wp_multiset_map] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (g:P->Q) {p | ~(t p = 0)}` THEN
  ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE; NSUM_EQ_0]);;

let BEAL_WP_MULTISET_MAP_ZERO = prove
 (`!g:P->Q. beal_wp_multiset_map g (\p. 0) = (\q. 0)`,
  REWRITE_TAC[beal_wp_multiset_map; NSUM_0]);;

let BEAL_WP_MULTISET_MAP_SING = prove
 (`!(g:P->Q) a.
        beal_wp_multiset_map g (\p. if p = a then 1 else 0) =
        (\q. if q = g a then 1 else 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_wp_multiset_map; NSUM_DELTA; IN_ELIM_THM; FUN_EQ_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let BEAL_WP_MULTISET_MAP_ADD = prove
 (`!(g:P->Q) s t.
        beal_wp_multiset s /\ beal_wp_multiset t
        ==> beal_wp_multiset_map g (\p. s p + t p) =
            (\q. beal_wp_multiset_map g s q + beal_wp_multiset_map g t q)`,
  REWRITE_TAC[beal_wp_multiset; beal_wp_multiset_map; FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_ADD_GEN THEN ASM_SMT_TAC[FINITE_SUBSET]);;

(* The map of a finite sum *)
let BEAL_WP_MULTISET_MAP_NSUM = prove
 (`!(g:P->Q) (J:I->bool) f.
        FINITE J /\ (!j. j IN J ==> beal_wp_multiset (f j))
        ==> beal_wp_multiset_map g (\p. nsum J (\j. f j p)) =
            (\q. nsum J (\j. beal_wp_multiset_map g (f j) q))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NSUM_CLAUSES; FORALL_IN_INSERT; BEAL_WP_MULTISET_MAP_ZERO] THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_MAP_ADD; BEAL_WP_MULTISET_NSUM]);;

let BEAL_WP_MULTISET_MEM_MAP = prove
 (`!(g:P->Q) t q.
        beal_wp_multiset t
        ==> (~(beal_wp_multiset_map g t q = 0) <=>
             ?p. ~(t p = 0) /\ g p = q)`,
  REWRITE_TAC[beal_wp_multiset; beal_wp_multiset_map] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM NSUM_SUPPORT] THEN
  REWRITE_TAC[support; NEUTRAL_ADD; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_SUBSET; NSUM_EQ_0_IFF]);;

let BEAL_WP_MULTISET_MAP_MAP = prove
 (`!(g:P->Q) (h:Q->R) t.
        beal_wp_multiset t
        ==> beal_wp_multiset_map h (beal_wp_multiset_map g t) =
            beal_wp_multiset_map (\p. h (g p)) t`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC BEAL_WP_MULTISET_INDUCT THEN
  SIMP_TAC[BEAL_WP_MULTISET_MAP_ZERO; BEAL_WP_MULTISET_MAP_SING;
    BEAL_WP_MULTISET_MAP_ADD; BEAL_WP_MULTISET_MAP; ETA_AX]);;

let BEAL_WP_MULTISET_MAP_ID = prove
 (`!t:P->num. beal_wp_multiset_map (\p. p) t = t`,
  REWRITE_TAC[beal_wp_multiset_map; FUN_EQ_THM; SING_GSPEC; NSUM_SING]);;

let BEAL_WP_MULTISET_MAP_CONGR = prove
 (`!(g:P->Q) g' t.
        (!p. ~(t p = 0) ==> g p = g' p)
        ==> beal_wp_multiset_map g t = beal_wp_multiset_map g' t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_multiset_map; FUN_EQ_THM] THEN
  X_GEN_TAC `q:Q` THEN ONCE_REWRITE_TAC[GSYM NSUM_SUPPORT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[support; NEUTRAL_ADD; EXTENSION; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sums of a real function over a multiset.                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MULTISET_SUM_ZERO = prove
 (`!w:P->real. beal_wp_multiset_sum w (\p. 0) = &0`,
  REWRITE_TAC[beal_wp_multiset_sum; REAL_MUL_LZERO; SUM_0]);;

let BEAL_WP_MULTISET_SUM_SING = prove
 (`!(w:P->real) a.
        beal_wp_multiset_sum w (\p. if p = a then 1 else 0) = w a`,
  SIMP_TAC[beal_wp_multiset_sum; COND_RAND; COND_RATOR; REAL_MUL_LZERO; REAL_MUL_LID;
    SUM_DELTA; IN_UNIV]);;

let BEAL_WP_MULTISET_SUM_ADD = prove
 (`!(w:P->real) s t.
        beal_wp_multiset s /\ beal_wp_multiset t
        ==> beal_wp_multiset_sum w (\p. s p + t p) =
            beal_wp_multiset_sum w s + beal_wp_multiset_sum w t`,
  REWRITE_TAC[beal_wp_multiset; beal_wp_multiset_sum; GSYM REAL_OF_NUM_ADD;
              REAL_ADD_RDISTRIB] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_ADD_GEN THEN ASM_SMT_TAC[FINITE_SUBSET]);;

(* The sum over a finite sum of multisets *)
let BEAL_WP_MULTISET_SUM_NSUM = prove
 (`!(w:P->real) (J:I->bool) f.
        FINITE J /\ (!j. j IN J ==> beal_wp_multiset (f j))
        ==> beal_wp_multiset_sum w (\p. nsum J (\j. f j p)) =
            sum J (\j. beal_wp_multiset_sum w (f j))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NSUM_CLAUSES; SUM_CLAUSES; FORALL_IN_INSERT; BEAL_WP_MULTISET_SUM_ZERO] THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_SUM_ADD; BEAL_WP_MULTISET_NSUM]);;

(* The sum over an image *)
let BEAL_WP_MULTISET_SUM_MAP = prove
 (`!(g:P->Q) (w:Q->real) t.
        beal_wp_multiset t
        ==> beal_wp_multiset_sum w (beal_wp_multiset_map g t) =
            beal_wp_multiset_sum (\p. w (g p)) t`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC BEAL_WP_MULTISET_INDUCT THEN
  REWRITE_TAC[BEAL_WP_MULTISET_MAP_ZERO; BEAL_WP_MULTISET_MAP_SING;
              BEAL_WP_MULTISET_SUM_ZERO; BEAL_WP_MULTISET_SUM_SING] THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_MAP_ADD; BEAL_WP_MULTISET_SUM_ADD;
    BEAL_WP_MULTISET_MAP]);;

(* The sum depends on w on the members of t only *)
let BEAL_WP_MULTISET_SUM_CONGR = prove
 (`!(w:P->real) w' t.
        (!p. ~(t p = 0) ==> w p = w' p)
        ==> beal_wp_multiset_sum w t = beal_wp_multiset_sum w' t`,
  ASM_SMT_TAC[beal_wp_multiset_sum; SUM_EQ]);;

(* The sum as a finite sum over the support *)
let BEAL_WP_MULTISET_SUM_SUPPORT = prove
 (`!(w:P->real) t.
        beal_wp_multiset_sum w t = sum {p | ~(t p = 0)} (\p. &(t p) * w p)`,
  ASM_SMT_TAC[beal_wp_multiset_sum; SUM_SUPERSET]);;

(* ------------------------------------------------------------------------- *)
(* The sum of a multiset of multisets: for multisets of tests indexed by a   *)
(* multiset of slots.                                                        *)
(* ------------------------------------------------------------------------- *)

let beal_wp_multiset_bind = new_definition
 `beal_wp_multiset_bind (mm:Z->num) (ff:Z->P->num) =
    \p. nsum (:Z) (\z. mm z * ff z p)`;;

let BEAL_WP_MULTISET_BIND_ZERO = prove
 (`!ff:Z->P->num. beal_wp_multiset_bind (\z. 0) ff = (\p. 0)`,
  REWRITE_TAC[beal_wp_multiset_bind; MULT_CLAUSES; NSUM_0]);;

let BEAL_WP_MULTISET_BIND_SING = prove
 (`!(ff:Z->P->num) a.
        beal_wp_multiset_bind (\z. if z = a then 1 else 0) ff = ff a`,
  SIMP_TAC[beal_wp_multiset_bind; FUN_EQ_THM; COND_RAND; COND_RATOR; MULT_CLAUSES;
    NSUM_DELTA; IN_UNIV]);;

let BEAL_WP_MULTISET_BIND_ADD = prove
 (`!(ff:Z->P->num) mm mm'.
        beal_wp_multiset mm /\ beal_wp_multiset mm'
        ==> beal_wp_multiset_bind (\z. mm z + mm' z) ff =
            (\p. beal_wp_multiset_bind mm ff p +
                 beal_wp_multiset_bind mm' ff p)`,
  REWRITE_TAC[beal_wp_multiset; beal_wp_multiset_bind; FUN_EQ_THM;
              RIGHT_ADD_DISTRIB] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_ADD_GEN THEN ASM_SMT_TAC[FINITE_SUBSET]);;

let BEAL_WP_MULTISET_BIND_CONGR = prove
 (`!(ff:Z->P->num) ff' mm.
        (!z. ~(mm z = 0) ==> ff z = ff' z)
        ==> beal_wp_multiset_bind mm ff = beal_wp_multiset_bind mm ff'`,
  ASM_SMT_TAC[beal_wp_multiset_bind; FUN_EQ_THM; NSUM_EQ]);;

let BEAL_WP_MULTISET_MEM_BIND = prove
 (`!(ff:Z->P->num) mm p.
        beal_wp_multiset mm
        ==> (~(beal_wp_multiset_bind mm ff p = 0) <=>
             ?z. ~(mm z = 0) /\ ~(ff z p = 0))`,
  REWRITE_TAC[beal_wp_multiset; beal_wp_multiset_bind] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM NSUM_SUPPORT] THEN
  REWRITE_TAC[support; NEUTRAL_ADD; IN_UNIV] THEN
  ASM_SMT_TAC[NSUM_EQ_0_IFF; MULT_EQ_0; FINITE_SUBSET]);;

(* The sum of a multiset of multisets is a multiset *)
let BEAL_WP_MULTISET_BIND = prove
 (`!(ff:Z->P->num) mm.
        beal_wp_multiset mm /\ (!z. ~(mm z = 0) ==> beal_wp_multiset (ff z))
        ==> beal_wp_multiset (beal_wp_multiset_bind mm ff)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC BEAL_WP_MULTISET_INDUCT THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_BIND_ZERO; BEAL_WP_MULTISET_BIND_SING;
    BEAL_WP_MULTISET_ZERO; BEAL_WP_MULTISET_BIND_ADD;
    BEAL_WP_MULTISET_ADD]);;

(* The map of a sum of a multiset of multisets *)
let BEAL_WP_MULTISET_MAP_BIND = prove
 (`!(g:P->Q) (ff:Z->P->num) mm.
        beal_wp_multiset mm /\ (!z. ~(mm z = 0) ==> beal_wp_multiset (ff z))
        ==> beal_wp_multiset_map g (beal_wp_multiset_bind mm ff) =
            beal_wp_multiset_bind mm (\z. beal_wp_multiset_map g (ff z))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_INDUCT THEN
  ASM_SIMP_TAC[BEAL_WP_MULTISET_BIND_ZERO; BEAL_WP_MULTISET_BIND_SING;
    BEAL_WP_MULTISET_MAP_ZERO; ADD_EQ_0; BEAL_WP_MULTISET_BIND_ADD;
    BEAL_WP_MULTISET_MAP_ADD; BEAL_WP_MULTISET_BIND; ETA_AX]);;

(* The sum of a real function over a sum of a multiset of multisets *)
let BEAL_WP_MULTISET_SUM_BIND = prove
 (`!(w:P->real) (ff:Z->P->num) mm.
        beal_wp_multiset mm /\ (!z. ~(mm z = 0) ==> beal_wp_multiset (ff z))
        ==> beal_wp_multiset_sum w (beal_wp_multiset_bind mm ff) =
            beal_wp_multiset_sum (\z. beal_wp_multiset_sum w (ff z)) mm`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_INDUCT THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_BIND_ZERO; BEAL_WP_MULTISET_BIND_SING;
    BEAL_WP_MULTISET_SUM_ZERO; BEAL_WP_MULTISET_SUM_SING; BEAL_WP_MULTISET_BIND_ADD;
      BEAL_WP_MULTISET_SUM_ADD; BEAL_WP_MULTISET_BIND]);;

type_invention_error := false;;
