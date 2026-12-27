(* ========================================================================= *)
(* Row translations. A family z of signals in the old rows translates the    *)
(* new rows y to y + z y; this acts on signals (substitution of              *)
(* polynomials), on the taps of a system, and on weights (substitution of    *)
(* power series).                                                            *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_signal.ml,                                  *)
(* RH/rh_pressure_bose_weight.ml).                                           *)
(*  - The rows are the idx format ixsum Xs Ys (old rows Xs, new rows Ys);    *)
(*    the translation is a function z:idx->idx->(idx->num)->A (meaningful    *)
(*    on Ys, where z y is a signal in the rows Xs); the signals that replace *)
(*    the row variables are rh_signal_shift_var r Ls z (meaningful on        *)
(*    ixsum Xs Ys).                                                          *)
(*  - The translation of signals is rh_signal_shift r Ls z, labelwise        *)
(*    poly_extend (Library/ringtheory.ml) with the constants poly_const r,   *)
(*    into poly_ring r (:idx) (all polynomials over idx, a ring containing   *)
(*    the signals of every row set). RH_SIGNAL_SHIFT: it is an algebra       *)
(*    endomorphism of the signals over ixsum Xs Ys (a ring homomorphism      *)
(*    that fixes the constants rh_signal_c r Ls c).                          *)
(*  - The substitution of power series is rh_mv_subst r a f, with the        *)
(*    condition rh_mv_has_subst r Xs a on the substituted series a x. The    *)
(*    substitution is defined coefficientwise by the sum over the finite     *)
(*    monomials n of f n times the coefficient of the product of the powers  *)
(*    a x ^ (n x) (in powser_ring r (:Y)); this is the substitution          *)
(*    whenever rh_mv_has_subst r Xs a holds and f has its variables in Xs.   *)
(*    rh_mv_has_subst r Xs a, for the variables of a set Xs: the constant    *)
(*    coefficients of the a x are nilpotent and, for each monomial m, only   *)
(*    finitely many a x (x IN Xs) have a nonzero coefficient at m.           *)
(*  - The translation of a system is rh_bose_shift r TT z (taps shifted,     *)
(*    normalized to the tap set; its typing is RH_BOSE_SHIFT); the           *)
(*    translation of a weight is rh_bose_weight_shift r Ls z w               *)
(*    (RESTRICTION Ls as for all weights).                                   *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_defs.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Multivariate substitution of power series.                                *)
(* ------------------------------------------------------------------------- *)

let rh_mv_has_subst = new_definition
 `rh_mv_has_subst (r:A ring) (Xs:X->bool) (a:X->(Y->num)->A) <=>
    (!x. x IN Xs ==> ?n. ring_pow r (a x monomial_1) n = ring_0 r) /\
    (!m. FINITE {x | x IN Xs /\ ~(a x m = ring_0 r)})`;;

let rh_mv_subst = new_definition
 `rh_mv_subst (r:A ring) (a:X->(Y->num)->A) (f:(X->num)->A) =
    \m:Y->num.
      ring_sum r {n:X->num | FINITE (monomial_vars n)}
        (\n. ring_mul r (f n)
               (ring_product (powser_ring r (:Y)) (monomial_vars n)
                  (\x. ring_pow (powser_ring r (:Y)) (a x) (n x)) m))`;;

(* ------------------------------------------------------------------------- *)
(* The substitution on power series in finitely many variables: only the     *)
(* monomials of bounded degree matter at a given monomial, it extends the    *)
(* polynomial evaluation poly_extend, and it is a ring homomorphism.         *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_MV_SUBST_FINITE_DEG = prove
 (`!(V:X->bool) KK.
        FINITE V
        ==> FINITE {n:X->num | monomial_vars n SUBSET V /\ monomial_deg n <= KK}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:X->bool`; `SUC KK`] FINITE_MONOMIALS_DEG_LT) THEN
  ASM_SMT_TAC[monomial; FINITE_SUBSET]);;

let RH_BOSE_MV_SUBST_VANISH = prove
 (`!(r:A ring) (a:X->(Y->num)->A) V NN D m n.
        FINITE V /\
        (!x. x IN V
             ==> a x IN ring_carrier (powser_ring r (:Y)) /\
                 ring_pow r (a x monomial_1) (NN x) = ring_0 r) /\
        FINITE(monomial_vars m) /\ monomial_deg m <= D /\
        monomial_vars n SUBSET V /\ nsum V (\x. NN x + D) < monomial_deg n
        ==> ring_product (powser_ring r (:Y)) (monomial_vars n)
              (\x. ring_pow (powser_ring r (:Y)) (a x) (n x)) m = ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(!x:X. x IN monomial_vars n ==> (n:X->num) x < NN x + D)`
  MP_TAC THENL
   [ASM_SMT_TAC[monomial_deg; NSUM_LE; NSUM_SUBSET_SIMPLE; FINITE_SUBSET];
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; NOT_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(x:X) IN V` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries r ((a:X->(Y->num)->A) x)` ASSUME_TAC THENL
   [UNDISCH_TAC `!x:X. x IN V
         ==> (a:X->(Y->num)->A) x IN ring_carrier (powser_ring r (:Y)) /\
             ring_pow r (a x monomial_1) (NN x) = ring_0 r` THEN
    ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `monomial_vars (n:X->num) = x INSERT (monomial_vars n DELETE x)`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE; RING_POW; FINITE_SUBSET] THEN
  REWRITE_TAC[CONJUNCT2 POWSER_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `poly_pow (r:A ring) ((a:X->(Y->num)->A) x) ((n:X->num) x)`;
                 `ring_product (powser_ring (r:A ring) (:Y))
                    (monomial_vars n DELETE x)
                    (\x. poly_pow r ((a:X->(Y->num)->A) x) ((n:X->num) x))`;
                 `D + 1`] RH_BOSE_POWSER_ORDER_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POWERSERIES_POW] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`powser_ring (r:A ring) (:Y)`;
                     `monomial_vars (n:X->num) DELETE x`;
                     `\x. poly_pow r ((a:X->(Y->num)->A) x) ((n:X->num) x)`]
                    RING_PRODUCT) THEN
      SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
      X_GEN_TAC `m':Y->num` THEN STRIP_TAC THEN
      MATCH_MP_TAC RH_BOSE_POWSER_POW_VANISH THEN
      EXISTS_TAC `(NN:X->num) x` THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC];
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC]);;
let RH_BOSE_MV_SUBST_TRUNC_EQ = prove
 (`!(r:A ring) (a:X->(Y->num)->A) V NN D KK f g m.
        FINITE V /\
        (!x. x IN V
             ==> a x IN ring_carrier (powser_ring r (:Y)) /\
                 ring_pow r (a x monomial_1) (NN x) = ring_0 r) /\
        FINITE(monomial_vars m) /\ monomial_deg m <= D /\
        nsum V (\x. NN x + D) <= KK /\
        f IN ring_carrier (powser_ring r V) /\
        g IN ring_carrier (powser_ring r V) /\
        (!n. FINITE(monomial_vars n) /\ monomial_vars n SUBSET V /\
             monomial_deg n <= KK ==> f n = g n)
        ==> rh_mv_subst r a f m = rh_mv_subst r a g m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_subst] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:X->num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!m. (f:(X->num)->A) m IN ring_carrier r) /\
    (!m. (g:(X->num)->A) m IN ring_carrier r) /\
    (!m. ~(f m = ring_0 r) ==> monomial_vars m SUBSET V) /\
    (!m. ~(g m = ring_0 r) ==> monomial_vars m SUBSET V)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(X->num)->A) IN ring_carrier (powser_ring r V)` THEN
    UNDISCH_TAC `(g:(X->num)->A) IN ring_carrier (powser_ring r V)` THEN
    ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries; poly_vars; UNIONS_SUBSET;
      FORALL_IN_GSPEC];
    ALL_TAC] THEN
  ASM_CASES_TAC `monomial_vars (n:X->num) SUBSET V` THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  ASM_CASES_TAC `monomial_deg (n:X->num) <= KK` THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_MV_SUBST_VANISH) THEN
  ASM_SMT_TAC[RING_MUL_RZERO]);;

let RH_BOSE_MV_SUBST_POLY = prove
 (`!(r:A ring) (a:X->(Y->num)->A) p.
        ring_polynomial r p
        ==> rh_mv_subst r a p =
            poly_extend (r,powser_ring r (:Y)) (poly_const r) a p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!m. (p:(X->num)->A) m IN ring_carrier r) /\
    (!m. INFINITE(monomial_vars m) ==> p m = ring_0 r) /\
    FINITE {m | ~(p m = ring_0 r)}`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:X->num. ring_powerseries r
       (ring_product (powser_ring r (:Y)) (monomial_vars n)
          (\x. poly_pow r ((a:X->(Y->num)->A) x) (n x)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`powser_ring (r:A ring) (:Y)`; `monomial_vars (n:X->num)`;
                   `\x. poly_pow (r:A ring) ((a:X->(Y->num)->A) x) ((n:X->num) x)`]
                  RING_PRODUCT) THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:Y->num` THEN
  REWRITE_TAC[poly_extend] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_POWSER_RING_SUM_COEFF o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_PRODUCT; POWSER_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_mv_subst; CONJUNCT2 POWSER_RING_CLAUSES] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST] THEN
  ASM_SMT_TAC[RING_SUM_SUPERSET; INFINITE; RING_MUL_LZERO; ring_powerseries]);;
let RH_BOSE_MV_SUBST_TRUNC_IN = prove
 (`!(r:A ring) (V:X->bool) f KK.
        FINITE V /\ f IN ring_carrier (powser_ring r V)
        ==> (\n. if monomial_deg n <= KK then f n else ring_0 r) IN
            ring_carrier (poly_ring r V)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES; POWSER_RING_CLAUSES; IN_ELIM_THM;
              ring_polynomial; ring_powerseries; poly_vars; UNIONS_SUBSET;
              FORALL_IN_GSPEC] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{n:X->num | monomial_vars n SUBSET V /\ monomial_deg n <= KK}` THEN
    ASM_SMT_TAC[RH_BOSE_MV_SUBST_FINITE_DEG];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]]);;

let RH_BOSE_MV_SUBST_IN = prove
 (`!(r:A ring) (a:X->(Y->num)->A) f.
        ring_powerseries r f
        ==> rh_mv_subst r a f IN ring_carrier (powser_ring r (:Y))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
  REWRITE_TAC[ring_powerseries; rh_mv_subst; RING_SUM] THEN
  X_GEN_TAC `m:Y->num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  X_GEN_TAC `n:X->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (:Y)`; `monomial_vars (n:X->num)`;
                 `\x. ring_pow (powser_ring (r:A ring) (:Y))
                        ((a:X->(Y->num)->A) x) ((n:X->num) x)`]
                RING_PRODUCT) THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries] THEN
  ASM_SMT_TAC[RING_MUL_RZERO; ring_powerseries]);;
let RH_BOSE_MV_SUBST_MUL_DIVIDES = prove
 (`!(n1:V->num) n2.
        FINITE(monomial_vars(monomial_mul n1 n2))
        ==> FINITE(monomial_vars n1) /\ FINITE(monomial_vars n2) /\
            monomial_deg n1 <= monomial_deg (monomial_mul n1 n2) /\
            monomial_deg n2 <= monomial_deg (monomial_mul n1 n2)`,
  ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_DEG_MUL; monomial]);;
let RH_BOSE_MV_SUBST_MUL = prove
 (`!(r:A ring) (a:X->(Y->num)->A) V f g.
        FINITE V /\
        (!x. x IN V
             ==> a x IN ring_carrier (powser_ring r (:Y)) /\
                 ?N. ring_pow r (a x monomial_1) N = ring_0 r) /\
        f IN ring_carrier (powser_ring r V) /\
        g IN ring_carrier (powser_ring r V)
        ==> rh_mv_subst r a (poly_mul r f g) =
            poly_mul r (rh_mv_subst r a f) (rh_mv_subst r a g)`,
  REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `NN:X->num`) THEN
  SUBGOAL_THEN `ring_powerseries r (f:(X->num)->A) /\ ring_powerseries r (g:(X->num)->A)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(f:(X->num)->A) IN ring_carrier (powser_ring r V)` THEN
      UNDISCH_TAC `(g:(X->num)->A) IN ring_carrier (powser_ring r V)` THEN
      SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:Y->num` THEN
  ASM_CASES_TAC `FINITE(monomial_vars(m:Y->num))` THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`r:A ring`; `a:X->(Y->num)->A`; `poly_mul (r:A ring) f (g:(X->num)->A)`]
        RH_BOSE_MV_SUBST_IN) THEN
      MP_TAC(SPEC_ALL RH_BOSE_MV_SUBST_IN) THEN
      MP_TAC(ISPECL [`r:A ring`; `a:X->(Y->num)->A`; `g:(X->num)->A`]
        RH_BOSE_MV_SUBST_IN) THEN
      ASM_SIMP_TAC[RING_POWERSERIES_MUL; POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_POWERSERIES_MUL; ring_powerseries; INFINITE]] THEN
  ABBREV_TAC `D = monomial_deg(m:Y->num)` THEN
    ABBREV_TAC `KK = nsum V (\x:X. NN x + D)` THEN
    ABBREV_TAC `fT = \n:X->num. if monomial_deg n <= KK then (f:(X->num)->A) n else ring_0 (r:A ring)` THEN
    ABBREV_TAC `gT = \n:X->num. if monomial_deg n <= KK then (g:(X->num)->A) n else ring_0 (r:A ring)` THEN
  SUBGOAL_THEN `(fT:(X->num)->A) IN ring_carrier (poly_ring r V) /\
                  (gT:(X->num)->A) IN ring_carrier (poly_ring r V)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["fT"; "gT"] THEN
      ASM_SIMP_TAC[RH_BOSE_MV_SUBST_TRUNC_IN];
      ALL_TAC] THEN
  (TRANS_TAC EQ_TRANS `rh_mv_subst (r:A ring) (a:X->(Y->num)->A) (poly_mul r fT gT) m` THEN
    CONJ_TAC) THENL
   [MATCH_MP_TAC RH_BOSE_MV_SUBST_TRUNC_EQ THEN
    MAP_EVERY EXISTS_TAC [`V:X->bool`; `NN:X->num`; `D:num`; `KK:num`] THEN
    ASM_SIMP_TAC[LE_REFL] THEN
  REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL; POWSER_RING_CLAUSES];
      ASM_SMT_TAC[RING_MUL; POLY_IN_POWSER_RING; POWSER_RING_CLAUSES];
      X_GEN_TAC `n:X->num` THEN STRIP_TAC THEN REWRITE_TAC[poly_mul] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
      ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_DEG_MUL; monomial]];
    ALL_TAC] THEN
  SUBGOAL_THEN
     `rh_mv_subst (r:A ring) (a:X->(Y->num)->A) (poly_mul r fT gT) =
      poly_mul r (rh_mv_subst r a fT) (rh_mv_subst r a gT)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_MV_SUBST_POLY; RING_POLYNOMIAL_MUL; POLY_EXTEND_MUL; POWSER_RING_CLAUSES;
       RING_HOMOMORPHISM_POWSER_CONST; IN_POLY_RING_CARRIER];
      ALL_TAC] THEN
  REWRITE_TAC[poly_mul] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`m1:Y->num`; `m2:Y->num`] THEN DISCH_TAC THEN
    BINOP_TAC THEN MATCH_MP_TAC RH_BOSE_MV_SUBST_TRUNC_EQ THEN
    MAP_EVERY EXISTS_TAC [`V:X->bool`; `NN:X->num`; `D:num`; `KK:num`] THEN
    ASM_SMT_TAC[POLY_IN_POWSER_RING; RH_BOSE_MV_SUBST_MUL_DIVIDES]);;
let RH_BOSE_MV_SUBST_ADD = prove
 (`!(r:A ring) (a:X->(Y->num)->A) V f g.
        FINITE V /\
        (!x. x IN V
             ==> a x IN ring_carrier (powser_ring r (:Y)) /\
                 ?N. ring_pow r (a x monomial_1) N = ring_0 r) /\
        f IN ring_carrier (powser_ring r V) /\
        g IN ring_carrier (powser_ring r V)
        ==> rh_mv_subst r a (poly_add r f g) =
            poly_add r (rh_mv_subst r a f) (rh_mv_subst r a g)`,
  REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `NN:X->num`) THEN
  SUBGOAL_THEN `ring_powerseries r (f:(X->num)->A) /\ ring_powerseries r (g:(X->num)->A)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(f:(X->num)->A) IN ring_carrier (powser_ring r V)` THEN
      UNDISCH_TAC `(g:(X->num)->A) IN ring_carrier (powser_ring r V)` THEN
      SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:Y->num` THEN
  ASM_CASES_TAC `FINITE(monomial_vars(m:Y->num))` THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`r:A ring`; `a:X->(Y->num)->A`; `poly_add (r:A ring) f (g:(X->num)->A)`]
        RH_BOSE_MV_SUBST_IN) THEN
      MP_TAC(SPEC_ALL RH_BOSE_MV_SUBST_IN) THEN
      MP_TAC(ISPECL [`r:A ring`; `a:X->(Y->num)->A`; `g:(X->num)->A`]
        RH_BOSE_MV_SUBST_IN) THEN
      ASM_SIMP_TAC[RING_POWERSERIES_ADD; POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ring_powerseries; INFINITE; poly_add; RING_ADD_LZERO]] THEN
  ABBREV_TAC `D = monomial_deg(m:Y->num)` THEN
    ABBREV_TAC `KK = nsum V (\x:X. NN x + D)` THEN
    ABBREV_TAC `fT = \n:X->num. if monomial_deg n <= KK then (f:(X->num)->A) n else ring_0 (r:A ring)` THEN
    ABBREV_TAC `gT = \n:X->num. if monomial_deg n <= KK then (g:(X->num)->A) n else ring_0 (r:A ring)` THEN
  SUBGOAL_THEN `(fT:(X->num)->A) IN ring_carrier (poly_ring r V) /\
                  (gT:(X->num)->A) IN ring_carrier (poly_ring r V)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["fT"; "gT"] THEN
      ASM_SIMP_TAC[RH_BOSE_MV_SUBST_TRUNC_IN];
      ALL_TAC] THEN
  (TRANS_TAC EQ_TRANS `rh_mv_subst (r:A ring) (a:X->(Y->num)->A) (poly_add r fT gT) m` THEN
    CONJ_TAC) THENL
   [MATCH_MP_TAC RH_BOSE_MV_SUBST_TRUNC_EQ THEN
    MAP_EVERY EXISTS_TAC [`V:X->bool`; `NN:X->num`; `D:num`; `KK:num`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
  REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_ADD; POWSER_RING_CLAUSES];
      ASM_SMT_TAC[RING_ADD; POLY_IN_POWSER_RING; POWSER_RING_CLAUSES];
      ASM_SMT_TAC[poly_add]];
    ALL_TAC] THEN
  SUBGOAL_THEN
     `rh_mv_subst (r:A ring) (a:X->(Y->num)->A) (poly_add r fT gT) =
      poly_add r (rh_mv_subst r a fT) (rh_mv_subst r a gT)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_MV_SUBST_POLY; RING_POLYNOMIAL_ADD; POLY_EXTEND_ADD; POWSER_RING_CLAUSES;
       RING_HOMOMORPHISM_POWSER_CONST; IN_POLY_RING_CARRIER];
      ALL_TAC] THEN
  REWRITE_TAC[poly_add] THEN BINOP_TAC THEN
    MATCH_MP_TAC RH_BOSE_MV_SUBST_TRUNC_EQ THEN
    MAP_EVERY EXISTS_TAC [`V:X->bool`; `NN:X->num`; `D:num`; `KK:num`] THEN
    ASM_SMT_TAC[POLY_IN_POWSER_RING]);;
let RH_BOSE_MV_SUBST_CONST = prove
 (`!(r:A ring) (a:X->(Y->num)->A) c.
        c IN ring_carrier r
        ==> rh_mv_subst r a (poly_const r c) = poly_const r c`,
  ASM_SMT_TAC[RH_BOSE_MV_SUBST_POLY; RING_POLYNOMIAL_CONST; POLY_EXTEND_CONST;
    RING_HOMOMORPHISM_POWSER_CONST]);;

let RH_BOSE_MV_SUBST_HOM = prove
 (`!(r:A ring) (a:X->(Y->num)->A) V.
        FINITE V /\
        (!x. x IN V
             ==> a x IN ring_carrier (powser_ring r (:Y)) /\
                 ?N. ring_pow r (a x monomial_1) N = ring_0 r)
        ==> ring_homomorphism (powser_ring r V,powser_ring r (:Y))
                              (rh_mv_subst r a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_HOMOMORPHISM; CONJUNCT2 POWSER_RING_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; POWSER_RING_CLAUSES; IN_ELIM_THM; RH_BOSE_MV_SUBST_IN];
    ASM_SMT_TAC[POLY_CONST_1; RH_BOSE_MV_SUBST_CONST; RING_1];
    ASM_SMT_TAC[RH_BOSE_MV_SUBST_ADD];
    ASM_SMT_TAC[RH_BOSE_MV_SUBST_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Row translations.                                                         *)
(* ------------------------------------------------------------------------- *)

let rh_signal_shift_var = new_definition
 `rh_signal_shift_var (r:A ring) (Ls:idx->bool)
                      (z:idx->idx->(idx->num)->A) =
    ixcase (\x. rh_signal_var r Ls (ixinl x))
           (\y. ring_add (rh_signal_ring r Ls (:idx))
                  (rh_signal_var r Ls (ixinr y))
                  (rh_signal_rename r Ls ixinl (z y)))`;;

let rh_signal_shift = new_definition
 `rh_signal_shift (r:A ring) (Ls:idx->bool) (z:idx->idx->(idx->num)->A)
                  (p:idx->(idx->num)->A) =
    RESTRICTION Ls
      (\l. poly_extend (r,poly_ring r (:idx)) (poly_const r)
             (\i. rh_signal_shift_var r Ls z i l) (p l))`;;

let RH_BOSE_SHIFT_VAR_IN = prove
 (`!(r:A ring) Ls Xs Ys z i.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        i IN ixsum Xs Ys
        ==> rh_signal_shift_var r Ls z i IN
            ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_signal_shift_var; TR_BASIC_IXCASE] THENL
   [MATCH_MP_TAC RH_SIGNAL_VAR THEN ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add (rh_signal_ring (r:A ring) (Ls:idx->bool) (:idx)) =
                ring_add (rh_signal_ring r Ls (ixsum Xs Ys))`
  SUBST1_TAC THENL [REWRITE_TAC[RH_SIGNAL_RING]; ALL_TAC] THEN
  MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_SIGNAL_VAR THEN ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
    ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]]);;

let RH_BOSE_POLY_EXTEND_IN = prove
 (`!(r:A ring) (V:idx->bool) x p.
        p IN ring_carrier (poly_ring r V) /\
        (!i. i IN V ==> x i IN ring_carrier (poly_ring r V))
        ==> poly_extend (r,poly_ring r (:idx)) (poly_const r) x p IN
            ring_carrier (poly_ring r V)`,
  let OPS = CONJUNCT2 POLY_RING_CLAUSES in
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_extend] THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPECL [`poly_ring (r:A ring) (:idx)`;
            `\q:(idx->num)->A. q IN ring_carrier (poly_ring r (V:idx->bool))`]
           (INST_TYPE [`:idx->num`,`:K`] RING_SUM_CLOSED))) THEN
  REWRITE_TAC[OPS] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (r:A ring) (V:idx->bool)`] RING_0) THEN
    REWRITE_TAC[OPS];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (V:idx->bool)`] RING_ADD) THEN
    REWRITE_TAC[OPS] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:idx->num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (V:idx->bool)`] RING_MUL) THEN
  REWRITE_TAC[OPS] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[POLY_CONST] THEN
    UNDISCH_TAC `(p:(idx->num)->A) IN ring_carrier (poly_ring (r:A ring) (V:idx->bool))` THEN
    ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPECL [`poly_ring (r:A ring) (:idx)`;
            `\q:(idx->num)->A. q IN ring_carrier (poly_ring r (V:idx->bool))`]
           (INST_TYPE [`:idx`,`:K`] RING_PRODUCT_CLOSED))) THEN
  REWRITE_TAC[OPS] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (r:A ring) (V:idx->bool)`] RING_1) THEN
    REWRITE_TAC[OPS];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (V:idx->bool)`] RING_MUL) THEN
    REWRITE_TAC[OPS] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (V:idx->bool)`] RING_POW) THEN
  REWRITE_TAC[OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `m IN {m | ~((p:(idx->num)->A) m = ring_0 (r:A ring))}` THEN
  UNDISCH_TAC `(p:(idx->num)->A) IN ring_carrier (poly_ring (r:A ring) (V:idx->bool))` THEN
  REWRITE_TAC[POLY_RING; IN_ELIM_THM; poly_vars; SUBSET; IN_UNIONS] THEN
  ASM_MESON_TAC[]);;

let RH_BOSE_POLY_HOM_INTO = prove
 (`!(B:C ring) (r:A ring) (V:idx->bool) f.
        ring_homomorphism(B,poly_ring r (:idx)) f /\
        (!x. x IN ring_carrier B ==> f x IN ring_carrier (poly_ring r V))
        ==> ring_homomorphism(B,poly_ring r V) f`,
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; POLY_RING_CLAUSES]);;

let RH_BOSE_POLY_CARRIER_UNIV = prove
 (`!(r:A ring) (V:idx->bool) p.
        p IN ring_carrier (poly_ring r V)
        ==> p IN ring_carrier (poly_ring r (:idx))`,
  SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let RH_BOSE_SHIFT_COMPONENT = prove
 (`!(r:A ring) Ls Xs Ys z l.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        l IN Ls
        ==> ring_homomorphism (poly_ring r (ixsum Xs Ys),
                               poly_ring r (ixsum Xs Ys))
              (poly_extend (r,poly_ring r (:idx)) (poly_const r)
                 (\i. rh_signal_shift_var r Ls z i l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN ixsum Xs Ys
        ==> rh_signal_shift_var (r:A ring) Ls z i l IN
            ring_carrier (poly_ring r (ixsum Xs Ys))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_BOSE_SHIFT_VAR_IN) THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_POLY_HOM_INTO; RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST;
    RH_BOSE_POLY_CARRIER_UNIV; RH_BOSE_POLY_EXTEND_IN]);;

let RH_SIGNAL_SHIFT = prove
 (`!(r:A ring) Ls Xs Ys z.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs))
        ==> ring_homomorphism (rh_signal_ring r Ls (ixsum Xs Ys),
                               rh_signal_ring r Ls (ixsum Xs Ys))
                              (rh_signal_shift r Ls z) /\
            (!c. (!l. l IN Ls ==> c l IN ring_carrier r)
                 ==> rh_signal_shift r Ls z (rh_signal_c r Ls c) =
                     rh_signal_c r Ls c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[rh_signal_ring; RING_HOMOMORPHISM_COMPONENTWISE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; rh_signal_shift;
                  RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `poly_extend (r,poly_ring r (:idx)) (poly_const r)
        (\i. rh_signal_shift_var (r:A ring) Ls z i l) o
      (\x:idx->(idx->num)->A. x l)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (r:A ring) (ixsum Xs Ys)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION; RH_BOSE_SHIFT_COMPONENT];
      ASM_SIMP_TAC[rh_signal_shift; RESTRICTION; o_THM]];
    ASM_SMT_TAC[rh_signal_shift; rh_signal_c; RESTRICTION_EXTENSION; RH_SIGNAL_C_APPLY;
      POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST]]);;

let rh_bose_shift = new_definition
 `rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A) =
    RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT) (rh_bose_i TT)
           (rh_bose_loc TT)
           (RESTRICTION (rh_bose_i TT)
              (\i. rh_signal_shift r (rh_bose_l TT) z (rh_bose_tap TT i)))`;;

let RH_BOSE_SHIFT = prove
 (`!(r:A ring) TT Xs Ys z.
        rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r (rh_bose_l TT) Xs))
        ==> rh_bose r (rh_bose_shift r TT z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_shift] THEN RH_BOSE_UNFOLD_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[RESTRICTION] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RH_SIGNAL_SHIFT]);;

let rh_bose_weight_shift = new_definition
 `rh_bose_weight_shift (r:A ring) (Ls:idx->bool) (z:idx->idx->(idx->num)->A)
                       (w:idx->(idx->num)->A) =
    RESTRICTION Ls
      (\l. rh_mv_subst r (\i. rh_signal_shift_var r Ls z i l) (w l))`;;
