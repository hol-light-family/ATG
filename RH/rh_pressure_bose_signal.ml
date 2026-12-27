(* ========================================================================= *)
(* Signals of a Bose system: one multivariate polynomial for each label,     *)
(* with the pointwise maps C, var, rename, map, comap and linear             *)
(* combinations (rh_signal_c, rh_signal_var, rh_signal_rename,               *)
(* rh_signal_map, rh_signal_comap, rh_signal_lin).                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Polynomials and power series are those of Library/ringtheory.ml: over  *)
(*    a ring r:A ring, in variables of type X, they are functions            *)
(*    p:(X->num)->A from monomials; the polynomials with variables in a set  *)
(*    Xs form poly_ring r Xs, the power series powser_ring r Xs. A           *)
(*    polynomial is literally a power series. The constant polynomials, the  *)
(*    variables and the map of the coefficients by f are poly_const r,       *)
(*    poly_var r and (\p. f o p), as in                                      *)
(*    Tensor/tr_shared_mv_polynomial_coefficient.ml.                         *)
(*  - The renaming of the variables by f, of a polynomial or of a power      *)
(*    series (the latter is used in RH/rh_pressure_bose_weight.ml), is the   *)
(*    constant rh_mv_rename r f, defined by its coefficients: the            *)
(*    coefficient at a monomial n is the sum of the coefficients at the      *)
(*    monomials m with rh_mv_push f m = n, where rh_mv_push f m is the image *)
(*    monomial y |-> sum of m x over f x = y. For a polynomial, or a power   *)
(*    series in finitely many variables, only finitely many terms are        *)
(*    nonzero; otherwise the value is unspecified.                           *)
(*  - Carriers. The labels and the rows are a label set Ls:L->bool and a     *)
(*    variable set Xs:X->bool (in the files that use this one, finite sets   *)
(*    of idx). The signals form the ring                                     *)
(*      rh_signal_ring r Ls Xs = product_ring Ls (\l. poly_ring r Xs)        *)
(*    whose elements are the functions z on labels, EXTENSIONAL on Ls (the   *)
(*    value ARB off Ls), with z l in poly_ring r Xs for l IN Ls;             *)
(*    RH_SIGNAL_RING gives the carrier and the operations explicitly. The    *)
(*    operations C, var, rename, map, comap, lin are pointwise on Ls and     *)
(*    take the label set (RESTRICTION Ls). No theorem needs FINITE Ls.       *)
(*  - The maps C, rename f, map h, comap g are functions on signals; that    *)
(*    they are ring homomorphisms is stated by RH_SIGNAL_C,                  *)
(*    RH_SIGNAL_RENAME, RH_SIGNAL_MAP, RH_SIGNAL_COMAP. The domain of C is   *)
(*    the ring of the functions from the labels to r,                        *)
(*    product_ring Ls (\l. r). That rename and comap are linear over r is    *)
(*    stated as their commuting with C (RH_SIGNAL_RENAME_C,                  *)
(*    RH_SIGNAL_COMAP_C).                                                    *)
(*  - The typing is explicit: labels in the label set in the apply theorems  *)
(*    (RH_SIGNAL_C_APPLY, _VAR_APPLY, _RENAME_APPLY, _MAP_APPLY,             *)
(*    _COMAP_APPLY), maps f that take Xs into Ys and g that take Ms into     *)
(*    Ls, signals in the carrier (RH_SIGNAL_RENAME_ID, _RENAME_RENAME,       *)
(*    _MAP_RENAME), constants in the carrier of r (RH_SIGNAL_RENAME_C), a    *)
(*    ring homomorphism for map. RH_SIGNAL_VAR and RH_SIGNAL_LIN say that    *)
(*    var and lin are signals.                                               *)
(*  - The linear combination rh_signal_lin r Ls Xs s a z is over a set s;    *)
(*    the action a i of a scalar is multiplication by poly_const r (a i).    *)
(*  - The second label type is the type variable M with label set Ms; the    *)
(*    identity map is I.                                                     *)
(*  - Lemmas on rh_mv_push and rh_mv_rename: RH_MV_PUSH_... and              *)
(*    RH_MV_RENAME_... (rename is a ring homomorphism, composition, change   *)
(*    of coefficients); RH_SIGNAL_PRODUCT_HOM (pointwise maps of product     *)
(*    rings).                                                                *)
(*  - The last section holds general facts on the power series and the       *)
(*    polynomials of the library (no signals in them): the coefficients of   *)
(*    a finite sum, of a product and of a power, the order of a product and  *)
(*    of a power (RH_BOSE_POWSER_..., RH_BOSE_POLY_POW_CONST,                *)
(*    RH_BOSE_PRODUCTS_POLY_MUL_...).                                        *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Renaming the variables of polynomials and power series.                   *)
(* ------------------------------------------------------------------------- *)

let rh_mv_push = new_definition
 `rh_mv_push (f:X->Y) (m:X->num) =
        \y. nsum {x | f x = y /\ ~(m x = 0)} m`;;

let rh_mv_rename = new_definition
 `rh_mv_rename (r:A ring) (f:X->Y) (p:(X->num)->A) =
        \n. ring_sum r {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n} p`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas on push and rename. Rename is a ring homomorphism on polynomials,  *)
(* and on power series whose fibres of rh_mv_push are finite (for instance   *)
(* in finitely many variables, used in RH/rh_pressure_bose_weight.ml).       *)
(* ------------------------------------------------------------------------- *)

let RH_MV_PUSH_EQ_0 = prove
 (`!(f:X->Y) m y.
        FINITE(monomial_vars m)
        ==> (rh_mv_push f m y = 0 <=> !x. f x = y ==> m x = 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_push] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_EQ_0_IFF o lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars(m:X->num)` THEN
    ASM_REWRITE_TAC[monomial_vars] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

let RH_MV_PUSH_VARS = prove
 (`!(f:X->Y) m.
        FINITE(monomial_vars m)
        ==> monomial_vars(rh_mv_push f m) SUBSET IMAGE f (monomial_vars m)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM; monomial_vars;
               RH_MV_PUSH_EQ_0] THEN
  ASM_SMT_TAC[]);;

let RH_MV_PUSH_FINITE = prove
 (`!(f:X->Y) m.
        FINITE(monomial_vars m) ==> FINITE(monomial_vars(rh_mv_push f m))`,
  ASM_SMT_TAC[FINITE_SUBSET; FINITE_IMAGE; RH_MV_PUSH_VARS]);;

let RH_MV_PUSH_MUL = prove
 (`!(f:X->Y) m1 m2.
        FINITE(monomial_vars m1) /\ FINITE(monomial_vars m2)
        ==> rh_mv_push f (monomial_mul m1 m2) =
            monomial_mul (rh_mv_push f m1) (rh_mv_push f m2)`,
  REWRITE_TAC[monomial_vars] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; rh_mv_push; monomial_mul] THEN
  X_GEN_TAC `y:Y` THEN REWRITE_TAC[ADD_EQ_0; DE_MORGAN_THM] THEN
  SUBGOAL_THEN
   `FINITE {x:X | (f:X->Y) x = y /\ (~(m1 x = 0) \/ ~(m2 x = 0))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_UNION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD] THEN BINOP_TAC THEN
  MATCH_MP_TAC NSUM_SUPERSET THEN SET_TAC[]);;

let RH_MV_PUSH_1 = prove
 (`!f:X->Y. rh_mv_push f monomial_1 = monomial_1`,
  REWRITE_TAC[FUN_EQ_THM; rh_mv_push; monomial_1; NSUM_0]);;

let RH_MV_PUSH_VAR = prove
 (`!(f:X->Y) x. rh_mv_push f (monomial_var x) = monomial_var (f x)`,
  REWRITE_TAC[FUN_EQ_THM; rh_mv_push; monomial_var] THEN
  ASM_SMT_TAC[NSUM_DELTA]);;

let RH_MV_PUSH_I = prove
 (`!m:X->num. rh_mv_push I m = m`,
  REWRITE_TAC[FUN_EQ_THM; rh_mv_push; I_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:X->num`; `y:X`] THEN
  ASM_CASES_TAC `(m:X->num) y = 0` THENL
   [SUBGOAL_THEN `{x:X | x = y /\ ~(m x = 0)} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[NSUM_CLAUSES]];
    SUBGOAL_THEN `{x:X | x = y /\ ~(m x = 0)} = {y}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[NSUM_SING]]]);;

let RH_MV_PUSH_PUSH = prove
 (`!(f:X->Y) (g:Y->Z) m.
        FINITE(monomial_vars m)
        ==> rh_mv_push g (rh_mv_push f m) = rh_mv_push (g o f) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:Z` THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [rh_mv_push] THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV) [rh_mv_push] THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `FINITE {x:X | (g:Y->Z)(f x) = z /\ ~(m x = 0)}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars(m:X->num)` THEN
    ASM_REWRITE_TAC[monomial_vars] THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [MATCH_MP (ISPEC `f:X->Y` NSUM_IMAGE_GEN) th]) THEN
  SUBGOAL_THEN
   `IMAGE (f:X->Y) {x | (g:Y->Z)(f x) = z /\ ~(m x = 0)} =
    {y | (g:Y->Z) y = z /\ ~(rh_mv_push f m y = 0)}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_MV_PUSH_EQ_0; EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `y:Y` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_mv_push] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[]);;

let RH_MV_RENAME_IN = prove
 (`!(r:A ring) (f:X->Y) p n. rh_mv_rename r f p n IN ring_carrier r`,
  REWRITE_TAC[rh_mv_rename; RING_SUM]);;

let RH_MV_RENAME_NONZERO = prove
 (`!(r:A ring) (f:X->Y) p n.
        ~(rh_mv_rename r f p n = ring_0 r)
        ==> ?m. FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                ~(p m = ring_0 r)`,
  ASM_SMT_TAC[rh_mv_rename; RING_SUM_EQ_0]);;

let RH_BOSE_SB_PUSH_DEG = prove
 (`!(f:X->Y) m.
        FINITE(monomial_vars m)
        ==> monomial_deg (rh_mv_push f m) = monomial_deg m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[monomial_deg] THEN
  TRANS_TAC EQ_TRANS
   `nsum (IMAGE (f:X->Y) (monomial_vars m)) (rh_mv_push f m)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_SUPERSET THEN
    ASM_SIMP_TAC[RH_MV_PUSH_VARS; monomial_vars; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:X->Y`; `m:X->num`; `monomial_vars (m:X->num)`;
                 `IMAGE (f:X->Y) (monomial_vars m)`] NSUM_GROUP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_EQ THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_mv_push] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; monomial_vars] THEN MESON_TAC[]);;

let RH_BOSE_SB_RENAME_CONST_TERM = prove
 (`!(k:B ring) (e:X->Y) h.
        h monomial_1 IN ring_carrier k
        ==> rh_mv_rename k e h monomial_1 = h monomial_1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_rename] THEN
  SUBGOAL_THEN
   `{m:X->num | FINITE(monomial_vars m) /\
                rh_mv_push (e:X->Y) m = monomial_1} = {monomial_1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `m:X->num` THEN EQ_TAC THENL
     [STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[RH_MV_PUSH_EQ_0;
       monomial_1];
      ASM_SIMP_TAC[RH_MV_PUSH_1; MONOMIAL_VARS_1; FINITE_EMPTY]];
    ASM_REWRITE_TAC[RING_SUM_SING]]);;

let RH_SIGNAL_VANISHES_RENAME_LEMMA = prove
 (`!(r:A ring) (f:X->Y) p.
        p monomial_1 = ring_0 r ==> rh_mv_rename r f p monomial_1 = ring_0 r`,
  SIMP_TAC[RH_BOSE_SB_RENAME_CONST_TERM; RING_0]);;

let RH_MV_RENAME_POWERSERIES = prove
 (`!(r:A ring) (f:X->Y) p. ring_powerseries r (rh_mv_rename r f p)`,
  ASM_SMT_TAC[ring_powerseries; RH_MV_RENAME_IN; INFINITE; RH_MV_RENAME_NONZERO;
    RH_MV_PUSH_FINITE]);;

let RH_MV_RENAME_POLY_VARS = prove
 (`!(r:A ring) (f:X->Y) p.
        poly_vars r (rh_mv_rename r f p) SUBSET IMAGE f (poly_vars r p)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [poly_vars] THEN
  REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `n:Y->num` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:X->num` STRIP_ASSUME_TAC o
    MATCH_MP RH_MV_RENAME_NONZERO) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  TRANS_TAC SUBSET_TRANS `IMAGE (f:X->Y) (monomial_vars m)` THEN
  ASM_SIMP_TAC[RH_MV_PUSH_VARS] THEN
  MATCH_MP_TAC IMAGE_SUBSET THEN
  REWRITE_TAC[poly_vars; SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let RH_MV_RENAME_POLYNOMIAL = prove
 (`!(r:A ring) (f:X->Y) p.
        ring_polynomial r p ==> ring_polynomial r (rh_mv_rename r f p)`,
  REWRITE_TAC[ring_polynomial; RH_MV_RENAME_POWERSERIES] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (rh_mv_push (f:X->Y)) {m | ~(p m = ring_0 (r:A ring))}` THEN
  ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE; RH_MV_RENAME_NONZERO]);;

let RH_MV_RENAME_CONST = prove
 (`!(r:A ring) (f:X->Y) c.
        c IN ring_carrier r
        ==> rh_mv_rename r f (poly_const r c) = poly_const r c`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[rh_mv_rename; poly_const] THEN
  X_GEN_TAC `n:Y->num` THEN REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
  ASM_SMT_TAC[MONOMIAL_VARS_1; FINITE_EMPTY; RH_MV_PUSH_1]);;

let RH_MV_RENAME_VAR = prove
 (`!(r:A ring) (f:X->Y) x.
        rh_mv_rename r f (poly_var r x) = poly_var r (f x)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[rh_mv_rename; poly_var] THEN
  X_GEN_TAC `n:Y->num` THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_1] THEN
  ASM_SMT_TAC[MONOMIAL_VARS_VAR; FINITE_SING; RH_MV_PUSH_VAR]);;

let RH_MV_RENAME_ID = prove
 (`!(r:A ring) (p:(X->num)->A).
        ring_powerseries r p ==> rh_mv_rename r I p = p`,
  REWRITE_TAC[ring_powerseries; INFINITE] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[rh_mv_rename; RH_MV_PUSH_I] THEN
  X_GEN_TAC `n:X->num` THEN
  ASM_CASES_TAC `FINITE(monomial_vars(n:X->num))` THENL
   [SUBGOAL_THEN `{m:X->num | FINITE(monomial_vars m) /\ m = n} = {n}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[RING_SUM_SING]];
    SUBGOAL_THEN `{m:X->num | FINITE(monomial_vars m) /\ m = n} = {}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[RING_SUM_CLAUSES]]]);;

let RH_MV_RENAME_NEG = prove
 (`!(r:A ring) (f:X->Y) p.
        (!m. p m IN ring_carrier r) /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(p m = ring_0 r)})
        ==> rh_mv_rename r f (poly_neg r p) = poly_neg r (rh_mv_rename r f p)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[rh_mv_rename; poly_neg] THEN
  X_GEN_TAC `n:Y->num` THEN
  FIRST_X_ASSUM(ASSUME_TAC o SPEC `n:Y->num`) THEN
  TRANS_TAC EQ_TRANS `ring_sum (r:A ring) {m | FINITE(monomial_vars m) /\
    rh_mv_push (f:X->Y) m = n /\ ~((p:(X->num)->A) m = ring_0 r)} (\m. ring_neg r
    (p m))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_SUPERSET; RING_NEG_0];
    ASM_SIMP_TAC[RING_SUM_NEG] THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_SUM_SUPPORT] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC]]);;

let RH_MV_RENAME_ADD = prove
 (`!(r:A ring) (f:X->Y) p q.
        (!m. p m IN ring_carrier r) /\ (!m. q m IN ring_carrier r) /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(p m = ring_0 r)}) /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(q m = ring_0 r)})
        ==> rh_mv_rename r f (poly_add r p q) =
            poly_add r (rh_mv_rename r f p) (rh_mv_rename r f q)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[rh_mv_rename; poly_add] THEN
  X_GEN_TAC `n:Y->num` THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SPEC `n:Y->num`)) THEN
  ABBREV_TAC
   `t = {m | FINITE(monomial_vars m) /\ rh_mv_push (f:X->Y) m = n /\
             (~((p:(X->num)->A) m = ring_0 r) \/ ~(q m = ring_0 r))}` THEN
  SUBGOAL_THEN `FINITE(t:(X->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:(X->num)->A.
        (!m. FINITE(monomial_vars m) /\ rh_mv_push (f:X->Y) m = n /\
             ~(m IN t) ==> g m = ring_0 (r:A ring))
        ==> ring_sum r {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n} g =
            ring_sum r t g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    CONJ_TAC THENL
     [EXPAND_TAC "t" THEN SET_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. FINITE(monomial_vars m) /\ rh_mv_push (f:X->Y) m = n /\ ~(m IN t)
        ==> (p:(X->num)->A) m = ring_0 r /\ (q:(X->num)->A) m = ring_0 r`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_ADD_LZERO; RING_SUM_ADD]);;

let RH_MV_RENAME_FF_DIVISORS = prove
 (`!(r:A ring) (f:X->Y) p n.
        FINITE(monomial_vars n) /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(p m = ring_0 r)})
        ==> FINITE {m | FINITE(monomial_vars m) /\
                        monomial_divides (rh_mv_push f m) n /\
                        ~(p m = ring_0 r)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\d. {m | FINITE(monomial_vars m) /\
                            rh_mv_push (f:X->Y) m = d /\
                            ~((p:(X->num)->A) m = ring_0 r)})
                  {d | monomial_divides d (n:Y->num)})` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; FINITE_IMAGE;
      MONOMIAL_FINITE_DIVISORS];
    REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

let RH_MV_RENAME_MUL_FINITE = prove
 (`!(r:A ring) (f:X->Y) p q n.
        FINITE(monomial_vars n) /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(p m = ring_0 r)}) /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(q m = ring_0 r)})
        ==> FINITE {x | FINITE(monomial_vars(FST x)) /\
                        FINITE(monomial_vars(SND x)) /\
                        monomial_mul (rh_mv_push f (FST x))
                                     (rh_mv_push f (SND x)) = n /\
                        ~(p(FST x) = ring_0 r) /\ ~(q(SND x) = ring_0 r)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{m | FINITE(monomial_vars m) /\
         monomial_divides (rh_mv_push (f:X->Y) m) n /\
         ~((p:(X->num)->A) m = ring_0 r)} CROSS
    {m | FINITE(monomial_vars m) /\
         monomial_divides (rh_mv_push (f:X->Y) m) n /\
         ~((q:(X->num)->A) m = ring_0 r)}` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_CROSS; RH_MV_RENAME_FF_DIVISORS];
    ASM_SMT_TAC[IN_CROSS; MONOMIAL_DIVIDES_RMUL; MONOMIAL_DIVIDES_LMUL;
      MONOMIAL_DIVIDES_REFL]]);;

let RH_MV_RENAME_MUL_LEFT = prove
 (`!(r:A ring) (f:X->Y) p q n.
        ring_powerseries r p /\ ring_powerseries r q /\
        FINITE {x | FINITE(monomial_vars(FST x)) /\
                    FINITE(monomial_vars(SND x)) /\
                    monomial_mul (rh_mv_push f (FST x))
                                 (rh_mv_push f (SND x)) = n /\
                    ~(p(FST x) = ring_0 r) /\ ~(q(SND x) = ring_0 r)}
        ==> rh_mv_rename r f (poly_mul r p q) n =
            ring_sum r {x | FINITE(monomial_vars(FST x)) /\
                            FINITE(monomial_vars(SND x)) /\
                            monomial_mul (rh_mv_push f (FST x))
                                         (rh_mv_push f (SND x)) = n /\
                            ~(p(FST x) = ring_0 r) /\ ~(q(SND x) = ring_0 r)}
                       (\(m1,m2). ring_mul r (p m1) (q m2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_powerseries] THEN
  ABBREV_TAC
   `t = {x | FINITE(monomial_vars(FST x)) /\
             FINITE(monomial_vars(SND x)) /\
             monomial_mul (rh_mv_push (f:X->Y) (FST x))
                          (rh_mv_push f (SND x)) = n /\
             ~((p:(X->num)->A)(FST x) = ring_0 r) /\
             ~((q:(X->num)->A)(SND x) = ring_0 r)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. (a,b) IN t <=>
          FINITE(monomial_vars a) /\ FINITE(monomial_vars b) /\
          monomial_mul (rh_mv_push (f:X->Y) a) (rh_mv_push f b) = n /\
          ~((p:(X->num)->A) a = ring_0 r) /\ ~((q:(X->num)->A) b = ring_0 r)`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[rh_mv_rename] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `\x:(X->num)#(X->num). monomial_mul (FST x) (SND x)`;
    `(\(m1,m2). ring_mul r ((p:(X->num)->A) m1) ((q:(X->num)->A) m2))`;
    `t:(X->num)#(X->num)->bool`] RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `ring_sum r {m | FINITE(monomial_vars m) /\ rh_mv_push
    (f:X->Y) m = n} (\m. ring_sum r {x | x IN t /\ monomial_mul (FST x) (SND x) =
    m} (\(m1,m2). ring_mul r ((p:(X->num)->A) m1) ((q:(X->num)->A) m2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:X->num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[poly_mul] THEN
    MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; RH_MV_PUSH_MUL; RING_MUL_LZERO;
      RING_MUL_RZERO];
    MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_ELIM_THM;
        MONOMIAL_VARS_MUL; FINITE_UNION; RH_MV_PUSH_MUL];
      ASM_SMT_TAC[IN_IMAGE; RING_SUM_EQ_0]]]);;

let RH_MV_RENAME_MUL_RIGHT_STEP = prove
 (`!(r:A ring) (f:X->Y) p q n1 n2.
        (!m. p m IN ring_carrier r) /\ (!m. q m IN ring_carrier r) /\
        FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n1 /\
                    ~(p m = ring_0 r)} /\
        FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n2 /\
                    ~(q m = ring_0 r)}
        ==> ring_mul r (rh_mv_rename r f p n1) (rh_mv_rename r f q n2) =
            ring_sum r {x | (FINITE(monomial_vars(FST x)) /\
                             rh_mv_push f (FST x) = n1 /\
                             ~(p(FST x) = ring_0 r)) /\
                            (FINITE(monomial_vars(SND x)) /\
                             rh_mv_push f (SND x) = n2 /\
                             ~(q(SND x) = ring_0 r))}
                       (\(m1,m2). ring_mul r (p m1) (q m2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_rename] THEN
  SUBGOAL_THEN
   `ring_sum r {m | FINITE(monomial_vars m) /\ rh_mv_push (f:X->Y) m = n1}
      (p:(X->num)->A) =
    ring_sum r {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n1 /\
                    ~(p m = ring_0 r)} p /\
    ring_sum r {m | FINITE(monomial_vars m) /\ rh_mv_push (f:X->Y) m = n2}
      (q:(X->num)->A) =
    ring_sum r {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n2 /\
                    ~(q m = ring_0 r)} q`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM RING_SUM_SUPPORT] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_MUL_SUMS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUM_PRODUCT o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM]);;

let RH_MV_RENAME_MUL_RIGHT = prove
 (`!(r:A ring) (f:X->Y) p q n.
        ring_powerseries r p /\ ring_powerseries r q /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(p m = ring_0 r)}) /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(q m = ring_0 r)}) /\
        FINITE {x | FINITE(monomial_vars(FST x)) /\
                    FINITE(monomial_vars(SND x)) /\
                    monomial_mul (rh_mv_push f (FST x))
                                 (rh_mv_push f (SND x)) = n /\
                    ~(p(FST x) = ring_0 r) /\ ~(q(SND x) = ring_0 r)}
        ==> poly_mul r (rh_mv_rename r f p) (rh_mv_rename r f q) n =
            ring_sum r {x | FINITE(monomial_vars(FST x)) /\
                            FINITE(monomial_vars(SND x)) /\
                            monomial_mul (rh_mv_push f (FST x))
                                         (rh_mv_push f (SND x)) = n /\
                            ~(p(FST x) = ring_0 r) /\ ~(q(SND x) = ring_0 r)}
                       (\(m1,m2). ring_mul r (p m1) (q m2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_powerseries] THEN
  ABBREV_TAC
   `t = {x | FINITE(monomial_vars(FST x)) /\
             FINITE(monomial_vars(SND x)) /\
             monomial_mul (rh_mv_push (f:X->Y) (FST x))
                          (rh_mv_push f (SND x)) = n /\
             ~((p:(X->num)->A)(FST x) = ring_0 r) /\
             ~((q:(X->num)->A)(SND x) = ring_0 r)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. (a,b) IN t <=>
          FINITE(monomial_vars a) /\ FINITE(monomial_vars b) /\
          monomial_mul (rh_mv_push (f:X->Y) a) (rh_mv_push f b) = n /\
          ~((p:(X->num)->A) a = ring_0 r) /\ ~((q:(X->num)->A) b = ring_0 r)`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\x:(X->num)#(X->num). (rh_mv_push (f:X->Y) (FST x),
                            rh_mv_push f (SND x))`;
    `(\(m1,m2). ring_mul r ((p:(X->num)->A) m1) ((q:(X->num)->A) m2))`;
    `t:(X->num)#(X->num)->bool`] RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[poly_mul] THEN
  TRANS_TAC EQ_TRANS `ring_sum r {(n1,n2) | monomial_mul n1 n2 = n} (\z. ring_sum
    r {x | x IN t /\ (rh_mv_push (f:X->Y) (FST x), rh_mv_push f (SND x)) = z}
    (\(m1,m2). ring_mul r ((p:(X->num)->A) m1) ((q:(X->num)->A) m2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`n1:Y->num`; `n2:Y->num`] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RH_MV_RENAME_MUL_RIGHT_STEP] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_SMT_TAC[IN_IMAGE; RING_SUM_EQ_0]]);;

let RH_MV_RENAME_MUL = prove
 (`!(r:A ring) (f:X->Y) p q.
        ring_powerseries r p /\ ring_powerseries r q /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(p m = ring_0 r)}) /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(q m = ring_0 r)})
        ==> rh_mv_rename r f (poly_mul r p q) =
            poly_mul r (rh_mv_rename r f p) (rh_mv_rename r f q)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `n:Y->num` THEN
  ASM_CASES_TAC `FINITE(monomial_vars(n:Y->num))` THENL
   [MP_TAC(SPEC_ALL RH_MV_RENAME_MUL_FINITE) THEN
    ASM_SMT_TAC[RH_MV_RENAME_MUL_LEFT; RH_MV_RENAME_MUL_RIGHT];
    SUBGOAL_THEN
     `ring_powerseries r (rh_mv_rename r (f:X->Y) (poly_mul r p q)) /\
      ring_powerseries r (poly_mul r (rh_mv_rename r f p)
                                     (rh_mv_rename r f (q:(X->num)->A)))`
    MP_TAC THENL
     [SIMP_TAC[RING_POWERSERIES_MUL; RH_MV_RENAME_POWERSERIES];
      ASM_SMT_TAC[ring_powerseries; INFINITE]]]);;

let RH_MV_RENAME_SUPPORT = prove
 (`!(r:A ring) (f:X->Y) p n.
        rh_mv_rename r f p n =
        ring_sum r {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                        ~(p m = ring_0 r)} p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_mv_rename] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM RING_SUM_SUPPORT] THEN
  ASM_SMT_TAC[EXTENSION]);;

let RH_BOSE_YONEDA_PUSH_CONG = prove
 (`!(f:X->Y) g m. (!x. ~(m x = 0) ==> f x = g x)
                  ==> rh_mv_push f m = rh_mv_push g m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_push; FUN_EQ_THM] THEN
  X_GEN_TAC `y:Y` THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let RH_BOSE_YONEDA_RENAME_CONG = prove
 (`!(r:A ring) (f:X->Y) g (Xs:X->bool) p.
        poly_vars r p SUBSET Xs /\ (!x. x IN Xs ==> f x = g x)
        ==> rh_mv_rename r f p = rh_mv_rename r g p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:Y->num` THEN
  REWRITE_TAC[RH_MV_RENAME_SUPPORT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `m:X->num` THEN
  ASM_CASES_TAC `(p:(X->num)->A) m = ring_0 r` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rh_mv_push (f:X->Y) m = rh_mv_push g m`
    (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC RH_BOSE_YONEDA_PUSH_CONG THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[poly_vars; IN_UNIONS; IN_ELIM_THM] THEN
  EXISTS_TAC `monomial_vars (m:X->num)` THEN
  REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let RH_MV_RENAME_FF_POLY = prove
 (`!(r:A ring) (f:X->Y) p n.
        ring_polynomial r p
        ==> FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                        ~(p m = ring_0 r)}`,
  REWRITE_TAC[ring_polynomial] THEN ASM_SMT_TAC[FINITE_SUBSET]);;

let RH_MV_RENAME_FF_POWSER = prove
 (`!(r:A ring) (Xs:X->bool) (f:X->Y) p n.
        FINITE Xs /\ ring_powerseries r p /\ poly_vars r p SUBSET Xs
        ==> FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                        ~(p m = ring_0 r)}`,
  REWRITE_TAC[poly_vars; UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{m:X->num | (!x. x IN Xs
                     ==> m x IN UNIONS (IMAGE (\x. 0..(n:Y->num)(f x)) Xs)) /\
                (!x. ~(x IN Xs) ==> m x = 0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_FUNSPACE THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE; FINITE_NUMSEG];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `m:X->num` THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    EXISTS_TAC `x:X` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[rh_mv_push] THEN
    ASM_CASES_TAC `(m:X->num) x = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
    TRANS_TAC LE_TRANS `nsum {x:X} m` THEN CONJ_TAC THENL
     [REWRITE_TAC[NSUM_SING; LE_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC NSUM_SUBSET_SIMPLE THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `monomial_vars(m:X->num)` THEN
      ASM_REWRITE_TAC[monomial_vars] THEN SET_TAC[];
      ASM SET_TAC[]];
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:X->num`) THEN
    ASM_REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]]);;

let RH_MV_RENAME_RENAME = prove
 (`!(r:A ring) (f:X->Y) (g:Y->Z) p.
        (!n. FINITE {m | FINITE(monomial_vars m) /\
                         rh_mv_push (g o f) m = n /\ ~(p m = ring_0 r)})
        ==> rh_mv_rename r g (rh_mv_rename r f p) = rh_mv_rename r (g o f) p`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `n:Z->num` THEN
  FIRST_X_ASSUM(ASSUME_TAC o SPEC `n:Z->num`) THEN
  ABBREV_TAC
   `s = {m | FINITE(monomial_vars m) /\
             rh_mv_push ((g:Y->Z) o (f:X->Y)) m = n /\
             ~((p:(X->num)->A) m = ring_0 r)}` THEN
  SUBGOAL_THEN
   `!m. m IN s <=>
        FINITE(monomial_vars m) /\
        rh_mv_push ((g:Y->Z) o (f:X->Y)) m = n /\
        ~((p:(X->num)->A) m = ring_0 r)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [RH_MV_RENAME_SUPPORT] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
   [MATCH_MP (ISPECL [`r:A ring`; `rh_mv_push (f:X->Y)`]
                     RING_SUM_IMAGE_GEN) th]) THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [rh_mv_rename] THEN
  REWRITE_TAC[] THEN TRANS_TAC EQ_TRANS `ring_sum r (IMAGE (rh_mv_push (f:X->Y))
    s) (rh_mv_rename r f (p:(X->num)->A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RH_MV_PUSH_FINITE;
        RH_MV_PUSH_PUSH];
      ALL_TAC] THEN
    X_GEN_TAC `k:Y->num` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    STRIP_TAC THEN REWRITE_TAC[rh_mv_rename] THEN
    ASM_SMT_TAC[RING_SUM_EQ_0; RH_MV_PUSH_PUSH];
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `m:X->num` THEN DISCH_TAC THEN
    REWRITE_TAC[RH_MV_RENAME_SUPPORT] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RH_MV_PUSH_PUSH]]);;

let RH_MV_RENAME_MAP = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (f:X->Y) p.
        ring_homomorphism(r,r') h /\ (!m. p m IN ring_carrier r) /\
        (!n. FINITE {m | FINITE(monomial_vars m) /\ rh_mv_push f m = n /\
                         ~(p m = ring_0 r)})
        ==> h o rh_mv_rename r f p = rh_mv_rename r' f (h o p)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `n:Y->num` THEN
  REWRITE_TAC[o_THM] THEN ONCE_REWRITE_TAC[RH_MV_RENAME_SUPPORT] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_SUM_SUPERSET; o_THM;
    RING_HOMOMORPHISM_0]);;

let RH_MV_RENAME_POLY_HOM = prove
 (`!(r:A ring) (Xs:X->bool) (Ys:Y->bool) f.
        (!x. x IN Xs ==> f x IN Ys)
        ==> ring_homomorphism(poly_ring r Xs,poly_ring r Ys)
                             (rh_mv_rename r f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; POLY_RING_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x:C. x IN s ==> (f:C->D) x IN t) ==> IMAGE f s SUBSET t`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:(X->num)->A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_MV_RENAME_POLYNOMIAL] THEN
    TRANS_TAC SUBSET_TRANS `IMAGE (f:X->Y) (poly_vars r (p:(X->num)->A))` THEN
    REWRITE_TAC[RH_MV_RENAME_POLY_VARS] THEN ASM SET_TAC[];
    SIMP_TAC[poly_0; RH_MV_RENAME_CONST; RING_0];
    SIMP_TAC[poly_1; RH_MV_RENAME_CONST; RING_1];
    ASM_SMT_TAC[RH_MV_RENAME_NEG; RH_MV_RENAME_FF_POLY; ring_polynomial;
      ring_powerseries];
    ASM_SIMP_TAC[IN_ELIM_THM; RH_MV_RENAME_ADD; RH_MV_RENAME_FF_POLY;
      ring_polynomial; ring_powerseries];
    ASM_SIMP_TAC[IN_ELIM_THM; RH_MV_RENAME_MUL; RH_MV_RENAME_FF_POLY;
      RING_POLYNOMIAL_IMP_POWERSERIES]]);;

let RH_MV_RENAME_POWSER_HOM = prove
 (`!(r:A ring) (Xs:X->bool) (Ys:Y->bool) f.
        FINITE Xs /\ (!x. x IN Xs ==> f x IN Ys)
        ==> ring_homomorphism(powser_ring r Xs,powser_ring r Ys)
                             (rh_mv_rename r f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; POWSER_RING_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x:C. x IN s ==> (f:C->D) x IN t) ==> IMAGE f s SUBSET t`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:(X->num)->A` THEN STRIP_TAC THEN
    REWRITE_TAC[RH_MV_RENAME_POWERSERIES] THEN
    TRANS_TAC SUBSET_TRANS `IMAGE (f:X->Y) (poly_vars r (p:(X->num)->A))` THEN
    REWRITE_TAC[RH_MV_RENAME_POLY_VARS] THEN ASM SET_TAC[];
    SIMP_TAC[poly_0; RH_MV_RENAME_CONST; RING_0];
    SIMP_TAC[poly_1; RH_MV_RENAME_CONST; RING_1];
    ASM_SMT_TAC[RH_MV_RENAME_NEG; ring_powerseries; RH_MV_RENAME_FF_POWSER];
    ASM_SIMP_TAC[IN_ELIM_THM; RH_MV_RENAME_ADD; ring_powerseries;
      RH_MV_RENAME_FF_POWSER];
    ASM_SIMP_TAC[IN_ELIM_THM; RH_MV_RENAME_MUL; RH_MV_RENAME_FF_POWSER]]);;

let RH_MV_MAP_CONST = prove
 (`!(r:A ring) (r':B ring) h a.
        ring_homomorphism(r,r') h
        ==> h o (poly_const r a:(X->num)->A) = poly_const r' (h a)`,
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; poly_const; RING_HOMOMORPHISM_0]);;

let RH_SIGNAL_PRODUCT_HOM = prove
 (`!(Ls:L->bool) (R:A ring) (R':B ring) phi.
        ring_homomorphism(R,R') phi
        ==> ring_homomorphism(product_ring Ls (\l. R),product_ring Ls (\l. R'))
                             (\z. RESTRICTION Ls (\l. phi (z l)))`,
  ASM_SIMP_TAC[ring_homomorphism; PRODUCT_RING; SUBSET; FORALL_IN_IMAGE;
    RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION;
    RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The ring of signals.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_signal_ring = new_definition
 `rh_signal_ring (r:A ring) (Ls:L->bool) (Xs:X->bool) =
        product_ring Ls (\l. poly_ring r Xs)`;;

let RH_SIGNAL_RING = prove
 (`(!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_carrier(rh_signal_ring r Ls Xs) =
        {z | EXTENSIONAL Ls z /\
             !l. l IN Ls ==> z l IN ring_carrier(poly_ring r Xs)}) /\
   (!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_0(rh_signal_ring r Ls Xs) = RESTRICTION Ls (\l. poly_0 r)) /\
   (!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_1(rh_signal_ring r Ls Xs) = RESTRICTION Ls (\l. poly_1 r)) /\
   (!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_neg(rh_signal_ring r Ls Xs) =
        \z. RESTRICTION Ls (\l. poly_neg r (z l))) /\
   (!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_add(rh_signal_ring r Ls Xs) =
        \z1 z2. RESTRICTION Ls (\l. poly_add r (z1 l) (z2 l))) /\
   (!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_mul(rh_signal_ring r Ls Xs) =
        \z1 z2. RESTRICTION Ls (\l. poly_mul r (z1 l) (z2 l)))`,
  REWRITE_TAC[rh_signal_ring; PRODUCT_RING; POLY_RING_CLAUSES;
              cartesian_product]);;

let RH_SIGNAL_RING_APPLY = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) z l.
        z IN ring_carrier(rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> z l IN ring_carrier(poly_ring r Xs)`,
  SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Constants and variables.                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_signal_c = new_definition
 `rh_signal_c (r:A ring) (Ls:L->bool) (f:L->A) =
        RESTRICTION Ls (\l. (poly_const r (f l):(X->num)->A))`;;

let RH_SIGNAL_C = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_homomorphism(product_ring Ls (\l. r),rh_signal_ring r Ls Xs)
                         (rh_signal_c r Ls)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_signal_c; rh_signal_ring] THEN
  ASM_SIMP_TAC[RH_SIGNAL_PRODUCT_HOM; ETA_AX; RING_HOMOMORPHISM_POLY_CONST]);;

let RH_SIGNAL_C_APPLY = prove
 (`!(r:A ring) (Ls:L->bool) (f:L->A) l.
        l IN Ls ==> (rh_signal_c r Ls f l:(X->num)->A) = poly_const r (f l)`,
  SIMP_TAC[rh_signal_c; RESTRICTION]);;

let rh_signal_var = new_definition
 `rh_signal_var (r:A ring) (Ls:L->bool) (x:X) =
        RESTRICTION Ls (\l. poly_var r x)`;;

let RH_SIGNAL_VAR = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x.
        x IN Xs ==> rh_signal_var r Ls x IN ring_carrier(rh_signal_ring r Ls Xs)`,
  SIMP_TAC[rh_signal_var; rh_signal_ring; PRODUCT_RING;
           RESTRICTION_IN_CARTESIAN_PRODUCT; POLY_VAR]);;

let RH_SIGNAL_VAR_APPLY = prove
 (`!(r:A ring) (Ls:L->bool) (x:X) l.
        l IN Ls ==> rh_signal_var r Ls x l = poly_var r x`,
  SIMP_TAC[rh_signal_var; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Rename rows, change coefficients, pull back on labels.                    *)
(* ------------------------------------------------------------------------- *)

let rh_signal_rename = new_definition
 `rh_signal_rename (r:A ring) (Ls:L->bool) (f:X->Y) (z:L->(X->num)->A) =
        RESTRICTION Ls (\l. rh_mv_rename r f (z l))`;;

let RH_SIGNAL_RENAME = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (Ys:Y->bool) f.
        (!x. x IN Xs ==> f x IN Ys)
        ==> ring_homomorphism(rh_signal_ring r Ls Xs,rh_signal_ring r Ls Ys)
                             (rh_signal_rename r Ls f)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_signal_rename; rh_signal_ring] THEN
  ASM_SIMP_TAC[RH_SIGNAL_PRODUCT_HOM; ETA_AX; RH_MV_RENAME_POLY_HOM]);;

let RH_SIGNAL_RENAME_APPLY = prove
 (`!(r:A ring) (Ls:L->bool) (f:X->Y) (z:L->(X->num)->A) l.
        l IN Ls ==> rh_signal_rename r Ls f z l = rh_mv_rename r f (z l)`,
  SIMP_TAC[rh_signal_rename; RESTRICTION]);;

let rh_signal_map = new_definition
 `rh_signal_map (Ls:L->bool) (h:A->B) (z:L->(X->num)->A) =
        RESTRICTION Ls (\l. h o z l)`;;

let RH_SIGNAL_MAP = prove
 (`!(r:A ring) (r':B ring) (Ls:L->bool) (Xs:X->bool) h.
        ring_homomorphism(r,r') h
        ==> ring_homomorphism(rh_signal_ring r Ls Xs,rh_signal_ring r' Ls Xs)
                             (rh_signal_map Ls h)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  ASM_SIMP_TAC[rh_signal_map; rh_signal_ring; RH_SIGNAL_PRODUCT_HOM;
    RING_HOMOMORPHISM_POLY_RINGS]);;

let RH_SIGNAL_MAP_APPLY = prove
 (`!(Ls:L->bool) (h:A->B) (z:L->(X->num)->A) l.
        l IN Ls ==> rh_signal_map Ls h z l = h o z l`,
  SIMP_TAC[rh_signal_map; RESTRICTION]);;

let rh_signal_comap = new_definition
 `rh_signal_comap (Ms:M->bool) (g:M->L) (z:L->(X->num)->A) =
        RESTRICTION Ms (\l. z (g l))`;;

let RH_SIGNAL_COMAP = prove
 (`!(r:A ring) (Ls:L->bool) (Ms:M->bool) (Xs:X->bool) g.
        (!l. l IN Ms ==> g l IN Ls)
        ==> ring_homomorphism(rh_signal_ring r Ls Xs,rh_signal_ring r Ms Xs)
                             (rh_signal_comap Ms g)`,
  ASM_SIMP_TAC[ring_homomorphism; rh_signal_ring; PRODUCT_RING;
    rh_signal_comap; SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_CARTESIAN_PRODUCT;
    IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_SIGNAL_COMAP_APPLY = prove
 (`!(Ms:M->bool) (g:M->L) (z:L->(X->num)->A) l.
        l IN Ms ==> rh_signal_comap Ms g z l = z (g l)`,
  SIMP_TAC[rh_signal_comap; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Composition and commutation laws.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_SIGNAL_RENAME_ID = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) z.
        z IN ring_carrier(rh_signal_ring r Ls Xs)
        ==> rh_signal_rename r Ls I z = z`,
  ASM_SIMP_TAC[rh_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
    POLY_RING_CLAUSES; IN_ELIM_THM; rh_signal_rename; RESTRICTION_UNIQUE;
    RH_MV_RENAME_ID; RING_POLYNOMIAL_IMP_POWERSERIES]);;

let RH_SIGNAL_RENAME_RENAME = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (f:X->Y) (g:Y->Z) z.
        z IN ring_carrier(rh_signal_ring r Ls Xs)
        ==> rh_signal_rename r Ls g (rh_signal_rename r Ls f z) =
            rh_signal_rename r Ls (g o f) z`,
  REWRITE_TAC[rh_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
              POLY_RING_CLAUSES; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_signal_rename; RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[RESTRICTION; RH_MV_RENAME_RENAME; RH_MV_RENAME_FF_POLY]);;

let RH_SIGNAL_MAP_RENAME = prove
 (`!(r:A ring) (r':B ring) (Ls:L->bool) (Xs:X->bool) (f:X->Y) h z.
        ring_homomorphism(r,r') h /\ z IN ring_carrier(rh_signal_ring r Ls Xs)
        ==> rh_signal_map Ls h (rh_signal_rename r Ls f z) =
            rh_signal_rename r' Ls f (rh_signal_map Ls h z)`,
  ASM_SIMP_TAC[rh_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
    POLY_RING_CLAUSES; IN_ELIM_THM; rh_signal_map; rh_signal_rename;
    RESTRICTION_EXTENSION; RESTRICTION; RH_MV_RENAME_MAP; RH_MV_RENAME_FF_POLY;
    ring_polynomial; ring_powerseries]);;

let RH_SIGNAL_COMAP_RENAME = prove
 (`!(r:A ring) (Ls:L->bool) (Ms:M->bool) (f:X->Y) (g:M->L)
    (z:L->(X->num)->A).
        (!l. l IN Ms ==> g l IN Ls)
        ==> rh_signal_comap Ms g (rh_signal_rename r Ls f z) =
            rh_signal_rename r Ms f (rh_signal_comap Ms g z)`,
  ASM_SIMP_TAC[rh_signal_comap; rh_signal_rename; RESTRICTION_EXTENSION;
    RESTRICTION]);;

let RH_SIGNAL_RENAME_C = prove
 (`!(r:A ring) (Ls:L->bool) (f:X->Y) (c:L->A).
        (!l. l IN Ls ==> c l IN ring_carrier r)
        ==> rh_signal_rename r Ls f (rh_signal_c r Ls c) = rh_signal_c r Ls c`,
  ASM_SIMP_TAC[rh_signal_rename; rh_signal_c; RESTRICTION_EXTENSION; RESTRICTION;
    RH_MV_RENAME_CONST]);;

let RH_SIGNAL_RENAME_VAR = prove
 (`!(r:A ring) (Ls:L->bool) (f:X->Y) x.
        rh_signal_rename r Ls f (rh_signal_var r Ls x) =
        rh_signal_var r Ls (f x)`,
  ASM_SIMP_TAC[rh_signal_rename; rh_signal_var; RESTRICTION_EXTENSION;
    RESTRICTION; RH_MV_RENAME_VAR]);;

let RH_SIGNAL_MAP_C = prove
 (`!(r:A ring) (r':B ring) (Ls:L->bool) h (c:L->A).
        ring_homomorphism(r,r') h
        ==> rh_signal_map Ls h (rh_signal_c r Ls c:L->(X->num)->A) =
            rh_signal_c r' Ls (h o c)`,
  ASM_SIMP_TAC[rh_signal_map; rh_signal_c; RESTRICTION_EXTENSION; RESTRICTION;
    RH_MV_MAP_CONST; o_THM]);;

let RH_SIGNAL_MAP_VAR = prove
 (`!(r:A ring) (r':B ring) (Ls:L->bool) h (x:X).
        ring_homomorphism(r,r') h
        ==> rh_signal_map Ls h (rh_signal_var r Ls x) = rh_signal_var r' Ls x`,
  ASM_SIMP_TAC[rh_signal_map; rh_signal_var; RESTRICTION_EXTENSION; RESTRICTION;
    POLY_COMPOSE_HOMOMORPHISM_VAR]);;

let RH_SIGNAL_COMAP_C = prove
 (`!(r:A ring) (Ls:L->bool) (Ms:M->bool) (g:M->L) (c:L->A).
        (!l. l IN Ms ==> g l IN Ls)
        ==> rh_signal_comap Ms g (rh_signal_c r Ls c:L->(X->num)->A) =
            rh_signal_c r Ms (c o g)`,
  ASM_SIMP_TAC[rh_signal_comap; rh_signal_c; RESTRICTION_EXTENSION; RESTRICTION;
    o_THM]);;

let RH_SIGNAL_COMAP_VAR = prove
 (`!(r:A ring) (Ls:L->bool) (Ms:M->bool) (g:M->L) (x:X).
        (!l. l IN Ms ==> g l IN Ls)
        ==> rh_signal_comap Ms g (rh_signal_var r Ls x) = rh_signal_var r Ms x`,
  ASM_SIMP_TAC[rh_signal_comap; rh_signal_var; RESTRICTION_EXTENSION;
    RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Linear combinations with constant coefficients.                           *)
(* ------------------------------------------------------------------------- *)

let rh_signal_lin = new_definition
 `rh_signal_lin (r:A ring) (Ls:L->bool) (Xs:X->bool) (s:I->bool) (a:I->A)
                (z:I->L->(X->num)->A) =
        RESTRICTION Ls
          (\l. ring_sum (poly_ring r Xs) s
                        (\i. poly_mul r (poly_const r (a i)) (z i l)))`;;

let RH_SIGNAL_LIN = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (s:I->bool) a z.
        rh_signal_lin r Ls Xs s a z IN ring_carrier(rh_signal_ring r Ls Xs)`,
  REWRITE_TAC[rh_signal_lin; rh_signal_ring; PRODUCT_RING;
              RESTRICTION_IN_CARTESIAN_PRODUCT; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* General facts on power series and polynomials: the coefficients of a      *)
(* finite sum, of a product and of a power; the order of a product and of a  *)
(* power; high powers of a series with nilpotent constant term vanish in     *)
(* low degrees.                                                              *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_POWSER_RING_SUM_COEFF = prove
 (`!(r:A ring) (vs:V->bool) (s:K->bool) x m.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier(powser_ring r vs))
        ==> ring_sum (powser_ring r vs) s x m = ring_sum r s (\i. x i m)`,
  SIMP_TAC[POWSER_SUM]);;

let RH_BOSE_POWSER_ORDER_MUL = prove
 (`!(r:A ring) (p:(V->num)->A) y k.
        ring_powerseries r p /\ ring_powerseries r y /\
        (!m. FINITE(monomial_vars m) /\ monomial_deg m < k ==> p m = ring_0 r)
        ==> !m. FINITE(monomial_vars m) /\ monomial_deg m < k
                ==> poly_mul r p y m = ring_0 r`,
  REWRITE_TAC[ring_powerseries] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[poly_mul] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_DEG_MUL; monomial;
    RING_MUL_LZERO]);;

let RH_BOSE_POWSER_POW_COEFF_IN = prove
 (`!(r:A ring) (h:(V->num)->A) j m.
        ring_powerseries r h ==> poly_pow r h j m IN ring_carrier r`,
  SIMP_TAC[POLY_POW_MONOMIAL_IN_CARRIER]);;

let RH_BOSE_POWSER_ORDER_POW = prove
 (`!(r:A ring) (h:(V->num)->A) k.
        ring_powerseries r h /\ h monomial_1 = ring_0 r
        ==> !m. FINITE(monomial_vars m) /\ monomial_deg m < k
                ==> poly_pow r h k m = ring_0 r`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[POLY_POW] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[LT_SUC_LE] THEN STRIP_TAC THEN
  REWRITE_TAC[poly_mul] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_DEG_MUL; monomial;
    RING_MUL_LZERO; RH_BOSE_POWSER_POW_COEFF_IN; MONOMIAL_DEG_EQ_0;
    ring_powerseries; RING_MUL_RZERO]);;

let RH_BOSE_POLY_POW_CONST = prove
 (`!(r:A ring) c n.
        c IN ring_carrier r
        ==> poly_pow r (poly_const r c:(V->num)->A) n =
            poly_const r (ring_pow r c n)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_POLY_CONST;
    POLY_POW_ALT]);;

let RH_BOSE_POWSER_BINOMIAL_COEFF = prove
 (`!(r:A ring) (p:(V->num)->A) q n m.
        ring_powerseries r p /\ ring_powerseries r q
        ==> poly_pow r (poly_add r p q) n m =
            ring_sum r (0..n)
              (\k. ring_mul r (ring_of_num r (binom(n,k)))
                     (poly_mul r (poly_pow r p k) (poly_pow r q (n - k)) m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:(V->num)->A) IN ring_carrier(powser_ring r (:V)) /\
    q IN ring_carrier(powser_ring r (:V))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_CLAUSES; RING_BINOMIAL_THEOREM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_POWSER_RING_SUM_COEFF o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW; RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_OF_NUM_POWSER_RING; POWSER_RING_CLAUSES; POWSER_MUL_CONST;
    RING_OF_NUM; RING_POWERSERIES_MUL; RING_POWERSERIES_POW]);;

let RH_BOSE_POWSER_POW_VANISH = prove
 (`!(r:A ring) (h:(V->num)->A) N n m.
        ring_powerseries r h /\
        ring_pow r (h monomial_1) N = ring_0 r /\
        FINITE(monomial_vars m) /\ N + monomial_deg m <= n
        ==> poly_pow r h n m = ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:(V->num)->A) monomial_1 IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_powerseries]; ALL_TAC] THEN
  SUBGOAL_THEN
   `h = poly_add r (poly_sub r h (poly_const r (h monomial_1)))
                   (poly_const r (h monomial_1)):(V->num)->A`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; poly_add; poly_sub; ring_powerseries; poly_const;
     RING_0; ring_sub; RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG; RING_ADD_RZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `h0 = poly_sub r h (poly_const r (h monomial_1)):(V->num)->A` THEN
  SUBGOAL_THEN `ring_powerseries r (h0:(V->num)->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POWERSERIES_SUB; RING_POWERSERIES_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h0:(V->num)->A) monomial_1 = ring_0 r` ASSUME_TAC THENL
   [ASM_SMT_TAC[poly_sub; poly_const; RING_SUB_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_POWSER_BINOMIAL_COEFF; RING_POWERSERIES_CONST] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_CASES_TAC `monomial_deg(m:V->num) < k` THENL
   [MP_TAC(ISPECL [`r:A ring`; `poly_pow r (h0:(V->num)->A) k`;
                   `poly_pow r (poly_const r ((h:(V->num)->A) monomial_1):
                                (V->num)->A) (n - k)`;
                   `k:num`] RH_BOSE_POWSER_ORDER_MUL) THEN
    ASM_SIMP_TAC[RING_POWERSERIES_POW; RING_POWERSERIES_CONST;
                 RH_BOSE_POWSER_ORDER_POW; RING_MUL_RZERO; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r ((h:(V->num)->A) monomial_1) (n - k) = ring_0 r`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `n - k = N + (n - k - N)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_POLY_POW_CONST; POLY_CONST_0; poly_mul; POLY_0;
    RING_MUL_RZERO; RING_OF_NUM;
    RING_SUM_EQ_0; FORALL_PAIR_THM; RH_BOSE_POWSER_POW_COEFF_IN]);;

let RH_BOSE_PRODUCTS_POLY_MUL_IN = prove
 (`!(k:B ring) (p:(V->num)->B) q m. poly_mul k p q m IN ring_carrier k`,
  REWRITE_TAC[poly_mul; RING_SUM]);;

let RH_BOSE_PRODUCTS_POLY_MUL_AC4 = prove
 (`!(k:B ring) (a:(V->num)->B) b c d.
        ring_powerseries k a /\ ring_powerseries k b /\
        ring_powerseries k c /\ ring_powerseries k d
        ==> poly_mul k (poly_mul k a b) (poly_mul k c d) =
            poly_mul k (poly_mul k a c) (poly_mul k b d)`,
  ASM_SMT_TAC[POLY_MUL_ASSOC; RING_POWERSERIES_MUL; POLY_MUL_SYM]);;

let RH_BOSE_GATES_POLY_RING_POW = prove
 (`!(k:A ring) (Xs:V->bool) p n. ring_pow (poly_ring k Xs) p n = poly_pow k p n`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;
