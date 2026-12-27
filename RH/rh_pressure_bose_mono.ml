(* ========================================================================= *)
(* Pressure monotonicity. If a system embeds into another (preserving taps,  *)
(* possibly renaming rows) its pressure is at most that of the other, with   *)
(* the weight renamed (RH_BOSE_PRESS_MONO); and pressure is jointly convex   *)
(* in the placements of the rows and taps (RH_BOSE_PRESS_CONVEX).            *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_gates.ml).                                  *)
(*  - The graded law is not a hypothesis: RH_BOSE_MONO_LAWS gives the laws   *)
(*    rh_graded_laws at a pricing from the theorem RH_GRADED_LAW             *)
(*    (RH/rh_pressure_sector_proof.ml) at the field type B; the typing is    *)
(*    explicit (valid systems and pricing, FINITE labels and rows, weights   *)
(*    in the weight ring); that TT embeds into UU along the map f of the     *)
(*    rows is rh_bose_embeds r TT UU f.                                      *)
(*  - The convex combination of the placements r1, r2 is                     *)
(*    (\x. u % r1 x + v % r2 x); the multiple of an extended real by u is    *)
(*    lib_ereal_cmul u.                                                      *)
(*  - Lemmas: RH_BOSE_MONO_... (the table of a system and its projections,   *)
(*    placements, the literal comparison along renamed rows and taps, free   *)
(*    taps by strong induction on tap derivations, realization of finitely   *)
(*    many taps); the conjuncts of the sector laws are the theorems          *)
(*    RH_BOSE_MONO_..._FIELD of RH/rh_pressure_sector_law.ml.                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 35 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_gates.ml";;
needs "RH/rh_pressure_sector_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tables of systems and the sector laws at a pricing.                       *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_MONO_TABLE = prove
 (`!(r:A ring) (k:B ring) TT pr t w.
        rh_graded_label (rh_bose_table r k TT pr t w) = rh_bose_label TT /\
        rh_graded_x (rh_bose_table r k TT pr t w) = rh_bose_x TT /\
        rh_graded_row (rh_bose_table r k TT pr t w) =
          (\x. rh_pair_site (rh_bose_row TT x)) /\
        rh_graded_i (rh_bose_table r k TT pr t w) = rh_bose_i TT /\
        rh_graded_tap (rh_bose_table r k TT pr t w) =
          (\i. rh_pair_site (rh_bose_loc TT i)) /\
        rh_graded_score (rh_bose_table r k TT pr t w) = rh_bose_score TT t /\
        rh_graded_coeff (rh_bose_table r k TT pr t w) =
          (\l d. rh_bose_entry r k TT pr w l d) /\
        rh_graded_l (rh_bose_table r k TT pr t w) = rh_bose_l TT /\
        rh_graded_degrees (rh_bose_table r k TT pr t w) = rh_bose_degrees TT`,
  REWRITE_TAC[rh_bose_table; rh_graded_label; rh_graded_x; rh_graded_row;
              rh_graded_i; rh_graded_tap; rh_graded_score; rh_graded_coeff;
              rh_graded_l; rh_graded_degrees; rh_bose_degrees; rh_bose_l]);;

let RH_BOSE_MONO_TABLE_GRADED = prove
 (`!(r:A ring) (k:B ring) TT pr t w.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT)
        ==> rh_graded k (rh_bose_table r k TT pr t w)`,
  SIMP_TAC[RH_BOSE_BRIDGE_TABLE_FACTS]);;

let RH_BOSE_MONO_LAWS = prove
 (`!(r:A ring) (k:B ring) pr.
        rh_pricing r k pr
        ==> rh_graded_laws k (rh_pricing_v pr) (rh_pricing_price pr)`,
  ASM_SMT_TAC[RH_GRADED_LAW; rh_pricing]);;

let RH_BOSE_PRESS_CONVEX = prove
 (`!(r:A ring) (k:B ring) TT pr t r1 r2 a1 a2 u v w.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        &0 <= u /\ &0 <= v /\ u + v = &1 /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> lib_ereal_le
              (rh_bose_press k
                 (rh_bose_place TT (\x. u % r1 x + v % r2 x)
                                   (\i. u % a1 i + v % a2 i)) pr t w)
              (lib_ereal_add
                 (lib_ereal_cmul u (rh_bose_press k (rh_bose_place TT r1 a1) pr t w))
                 (lib_ereal_cmul v
                    (rh_bose_press k (rh_bose_place TT r2 a2) pr t w)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_TABLE_PRESSURE; RH_BOSE_MONO_PLACE; RH_BOSE_PLACE] THEN
  MP_TAC(SPEC_ALL RH_BOSE_MONO_LAWS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP RH_BOSE_MONO_CONVEX_FIELD) THEN
  ASM_SIMP_TAC[RH_BOSE_MONO_TABLE_GRADED; RH_BOSE_MONO_PLACE; RH_BOSE_MONO_TABLE;
               RH_BOSE_MONO_PLACE_ENTRY; RH_BOSE_PLACE] THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RESTRICTION; RH_PAIR_ADD_SITE; RH_PAIR_SMUL_SITE];
    SIMP_TAC[RESTRICTION; RH_PAIR_ADD_SITE; RH_PAIR_SMUL_SITE];
    ALL_TAC] THEN
  X_GEN_TAC `d:(idx->num)#(idx->num)` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  ASM_SIMP_TAC[RH_BOSE_SCORE_FINITE; RH_BOSE_MONO_PLACE] THEN
  SUBGOAL_THEN
   `(!f:idx->real^(2,1)finite_sum.
       sum (rh_bose_i (TT:(A)rh_bose))
         (\i. &(SND (d:(idx->num)#(idx->num)) i) *
              rh_pair_b (RESTRICTION (rh_bose_i TT) f i)) =
       sum (rh_bose_i TT) (\i. &(SND d i) * rh_pair_b (f i))) /\
    (!f:idx->real^(2,1)finite_sum.
       sum (rh_bose_x (TT:(A)rh_bose))
         (\x. &(FST (d:(idx->num)#(idx->num)) x) *
              rh_pair_b (RESTRICTION (rh_bose_x TT) f x)) =
       sum (rh_bose_x TT) (\x. &(FST d x) * rh_pair_b (f x)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PAIR_ADD_B; RH_PAIR_SMUL_B; REAL_ARITH `&n * (u * p + v * q) = u * (&n * p) + v *
    (&n * q)`; SUM_ADD; SUM_LMUL; real_div] THEN REAL_ARITH_TAC);;

let RH_BOSE_MONO_PUSH_APPLY = prove
 (`!(f:idx->idx) S m x.
        (!x y. x IN S /\ y IN S /\ f x = f y ==> x = y) /\
        monomial_vars m SUBSET S /\ x IN S
        ==> rh_mv_push f m (f x) = m x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_mv_push] THEN
  ASM_CASES_TAC `(m:idx->num) x = 0` THENL
   [SUBGOAL_THEN `{x':idx | f x' = (f:idx->idx) x /\ ~(m x' = 0)} = {}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[NSUM_CLAUSES]];
    SUBGOAL_THEN `{x':idx | f x' = (f:idx->idx) x /\ ~(m x' = 0)} = {x}`
    SUBST1_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[NSUM_SING]]]);;

let RH_BOSE_MONO_PUSH_INJ = prove
 (`!(f:idx->idx) S m m'.
        (!x y. x IN S /\ y IN S /\ f x = f y ==> x = y) /\
        monomial_vars m SUBSET S /\ monomial_vars m' SUBSET S /\
        rh_mv_push f m = rh_mv_push f m'
        ==> m = m'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:idx` THEN
  ASM_CASES_TAC `(x:idx) IN S` THENL
   [ASM_SMT_TAC[RH_BOSE_MONO_PUSH_APPLY];
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; monomial_vars; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[]]);;

let RH_BOSE_MONO_RENAME_INJ_COEFF = prove
 (`!(k:B ring) (f:idx->idx) S p m.
        (!x y. x IN S /\ y IN S /\ f x = f y ==> x = y) /\
        ring_powerseries k p /\ poly_vars k p SUBSET S /\
        FINITE (monomial_vars m) /\ monomial_vars m SUBSET S
        ==> rh_mv_rename k f p (rh_mv_push f m) = p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_rename] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:B ring)
      {m':idx->num | FINITE (monomial_vars m') /\ rh_mv_push (f:idx->idx) m' =
                                          rh_mv_push f (m:idx->num)}
      (\m'. if m' = m then (p:(idx->num)->B) m else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RH_BOSE_MONO_PUSH_INJ; poly_vars;
      IN_UNIONS];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ring_powerseries]]);;

let RH_BOSE_MONO_POWERS_MAP = prove
 (`!(r:A ring) TT VV (f:idx->idx) g n.
        rh_bose r TT /\ rh_bose r VV /\ rh_bose_l VV = rh_bose_l TT /\
        (!x. x IN rh_bose_x TT ==> f x IN rh_bose_x VV) /\
        (!i. i IN rh_bose_i TT
             ==> g i IN rh_bose_i VV /\
                 rh_bose_tap VV (g i) =
                 rh_signal_rename r (rh_bose_l TT) f (rh_bose_tap TT i))
        ==> rh_bose_powers r VV (\j. nsum {i | i IN rh_bose_i TT /\ g i = j} n) =
            rh_signal_rename r (rh_bose_l TT) f (rh_bose_powers r TT n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose)) /\ FINITE (rh_bose_i (VV:(A)rh_bose)) /\
                (!i. i IN rh_bose_i TT
                     ==> rh_bose_tap TT i IN ring_carrier (rh_bose_signals r TT)) /\
                (!i. i IN rh_bose_i VV
                     ==> rh_bose_tap VV i IN ring_carrier (rh_bose_signals r VV))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_bose_signals (r:A ring) TT, rh_bose_signals r VV)
                      (rh_signal_rename r (rh_bose_l TT) (f:idx->idx))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_powers] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT th) o rand o snd)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_product (rh_bose_signals (r:A ring) VV) (rh_bose_i (TT:(A)rh_bose))
      (rh_signal_rename r (rh_bose_l TT) (f:idx->idx) o
       (\i. ring_pow (rh_bose_signals r TT) (rh_bose_tap TT i) ((n:idx->num) i))) =
    ring_product (rh_bose_signals r VV) (rh_bose_i TT)
      (\i. ring_pow (rh_bose_signals r VV) (rh_bose_tap VV ((g:idx->idx) i)) (n i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ; o_THM; RING_HOMOMORPHISM_POW];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product (rh_bose_signals (r:A ring) VV) (rh_bose_i VV)
      (\j. ring_product (rh_bose_signals r VV)
             {i | i IN rh_bose_i (TT:(A)rh_bose) /\ (g:idx->idx) i = j}
             (\i. ring_pow (rh_bose_signals r VV) (rh_bose_tap VV (g i))
                    ((n:idx->num) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    BETA_TAC THEN ASM_SIMP_TAC[RING_PRODUCT_NSUM; FINITE_RESTRICT] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_bose_signals (r:A ring) VV`; `g:idx->idx`;
                 `\i. ring_pow (rh_bose_signals (r:A ring) VV)
                        (rh_bose_tap VV ((g:idx->idx) i)) ((n:idx->num) i)`;
                 `rh_bose_i (TT:(A)rh_bose)`] RING_PRODUCT_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_SUPERSET THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `j:idx` THEN STRIP_TAC THEN
  SUBGOAL_THEN `{i | i IN rh_bose_i (TT:(A)rh_bose) /\ (g:idx->idx) i = j} = {}`
  SUBST1_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[RING_PRODUCT_CLAUSES]]);;

let RH_BOSE_MONO_SERIES_VARS = prove
 (`!(r:A ring) (k:B ring) pr (Ls:L->bool) (Xs:X->bool) z l.
        rh_pricing r k pr /\ z IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> ring_powerseries k (rh_bose_series pr l z) /\
            poly_vars k (rh_bose_series pr l z) SUBSET Xs`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC_ALL RH_BOSE_GATES_SERIES_IN) THEN
  ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM]);;

let RH_BOSE_MONO_PUSH_EQ = prove
 (`!(f:idx->idx) S m.
        monomial_vars m SUBSET S
        ==> rh_mv_push f m = (\y. nsum {x | x IN S /\ f x = y} m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; rh_mv_push] THEN
  X_GEN_TAC `y:idx` THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_SUPERSET THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; monomial_vars; IN_ELIM_THM]) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let RH_BOSE_MONO_ENTRY_MAP = prove
 (`!(r:A ring) (k:B ring) TT VV pr (f:idx->idx) g w l d.
   rh_pricing r k pr /\ rh_bose r TT /\ rh_bose r VV /\
   rh_bose_l VV = rh_bose_l TT /\ FINITE (rh_bose_x TT) /\
   (!x. x IN rh_bose_x TT ==> f x IN rh_bose_x VV) /\
   (!x y. x IN rh_bose_x TT /\ y IN rh_bose_x TT /\ f x = f y ==> x = y) /\
   (!i. i IN rh_bose_i TT
        ==> g i IN rh_bose_i VV /\
            rh_bose_tap VV (g i) =
            rh_signal_rename r (rh_bose_l TT) f (rh_bose_tap TT i)) /\
   w IN ring_carrier (rh_bose_weights k TT) /\ l IN rh_bose_l TT /\
   d IN rh_bose_degrees TT
   ==> rh_bose_entry r k VV pr (rh_bose_weight_rename k (rh_bose_l TT) f w) l
         ((\y. nsum {x | x IN rh_bose_x TT /\ f x = y} (FST d)),
          (\j. nsum {i | i IN rh_bose_i TT /\ g i = j} (SND d))) =
       rh_bose_entry r k TT pr w l d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_entry] THEN
  ASM_SIMP_TAC[RH_BOSE_WEIGHT_RENAME_APPLY; RH_BOSE_MONO_POWERS_MAP] THEN
  SUBGOAL_THEN `rh_bose_powers (r:A ring) TT (SND (d:(idx->num)#(idx->num))) IN
                ring_carrier (rh_signal_ring r (rh_bose_l TT) (rh_bose_x TT))`
  ASSUME_TAC THENL [REWRITE_TAC[GSYM rh_bose_signals; RH_BOSE_POWERS_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_SERIES_RENAME] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                 `rh_bose_powers (r:A ring) TT (SND (d:(idx->num)#(idx->num)))`;
                 `l:idx`] RH_BOSE_MONO_SERIES_VARS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_powerseries (k:B ring) ((w:idx->(idx->num)->B) l) /\
    poly_vars k (w l) SUBSET rh_bose_x (TT:(A)rh_bose)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w:idx->(idx->num)->B) IN
                 ring_carrier (rh_bose_weights k (TT:(A)rh_bose))` THEN
    ASM_SIMP_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING; IN_ELIM_THM; POWSER_RING];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RH_MV_RENAME_MUL o rator o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_MV_RENAME_FF_POWSER; ETA_AX];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `monomial_vars (FST (d:(idx->num)#(idx->num))) SUBSET
                rh_bose_x (TT:(A)rh_bose)` ASSUME_TAC THENL
   [UNDISCH_TAC `d IN rh_bose_degrees (TT:(A)rh_bose)` THEN
    REWRITE_TAC[rh_bose_degrees; rh_graded_degs; IN_ELIM_THM; SUBSET;
                monomial_vars] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_MONO_PUSH_EQ; RH_BOSE_MONO_RENAME_INJ_COEFF; RING_POWERSERIES_MUL;
    POLY_VARS_MUL; FINITE_SUBSET]);;

let RH_BOSE_MONO_SUM_PUSH = prove
 (`!(g:idx->idx) S Ts (n:idx->num) (c:idx->real) (c':idx->real).
        FINITE S /\ FINITE Ts /\ (!i. i IN S ==> g i IN Ts /\ c (g i) = c' i)
        ==> sum Ts (\j. &(nsum {i | i IN S /\ g i = j} n) * c j) =
            sum S (\i. &(n i) * c' i)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum Ts (\j:idx. sum {i | i IN S /\ (g:idx->idx) i = j}
                     (\i. &((n:idx->num) i) * (c:idx->real) (g i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUM; FINITE_RESTRICT; GSYM SUM_RMUL] THEN
    MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum (IMAGE (g:idx->idx) S)
      (\j:idx. sum {i | i IN S /\ g i = j}
                 (\i. &((n:idx->num) i) * (c:idx->real) (g i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUPERSET THEN ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `j:idx` THEN STRIP_TAC THEN
    SUBGOAL_THEN `{i | i IN S /\ (g:idx->idx) i = j} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[SUM_CLAUSES]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_IMAGE_GEN] THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]);;

let RH_BOSE_MONO_SCORE_MAP = prove
 (`!(TT:(A)rh_bose) (VV:(A)rh_bose) (f:idx->idx) g t d.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT) /\
        FINITE (rh_bose_x VV) /\ FINITE (rh_bose_i VV) /\
        (!x. x IN rh_bose_x TT
             ==> f x IN rh_bose_x VV /\ rh_bose_row VV (f x) = rh_bose_row TT x) /\
        (!i. i IN rh_bose_i TT
             ==> g i IN rh_bose_i VV /\ rh_bose_loc VV (g i) = rh_bose_loc TT i)
        ==> rh_bose_score VV t
              ((\y. nsum {x | x IN rh_bose_x TT /\ f x = y} (FST d)),
               (\j. nsum {i | i IN rh_bose_i TT /\ g i = j} (SND d))) =
            rh_bose_score TT t d`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_BOSE_SCORE_FINITE] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`g:idx->idx`; `rh_bose_i (TT:(A)rh_bose)`; `rh_bose_i (VV:(A)rh_bose)`;
      `SND (d:(idx->num)#(idx->num))`;
      `\j. rh_pair_b (rh_bose_loc (VV:(A)rh_bose) j)`;
      `\i. rh_pair_b (rh_bose_loc (TT:(A)rh_bose) i)`] RH_BOSE_MONO_SUM_PUSH));
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`f:idx->idx`; `rh_bose_x (TT:(A)rh_bose)`; `rh_bose_x (VV:(A)rh_bose)`;
      `FST (d:(idx->num)#(idx->num))`;
      `\j. rh_pair_b (rh_bose_row (VV:(A)rh_bose) j)`;
      `\i. rh_pair_b (rh_bose_row (TT:(A)rh_bose) i)`] RH_BOSE_MONO_SUM_PUSH))] THEN
  ASM_SIMP_TAC[]);;

let RH_BOSE_MONO_SEAT_CODE = prove
 (`!(TT:(A)rh_bose) c.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT) /\
        c IN rh_view_carrier (rh_bose_seat TT)
        ==> rh_bose_deg_decode TT c IN rh_bose_degrees TT /\
            c = rh_bose_deg_code TT (rh_bose_deg_decode TT c)`,
  MESON_TAC[RH_BOSE_SEAT_CODE]);;

let RH_BOSE_MONO_SEAT_LE = prove
 (`!(TT:(A)rh_bose) (UU:(A)rh_bose) req.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT) /\
        FINITE (rh_bose_x UU) /\ FINITE (rh_bose_i UU) /\
        (!s d e. d IN rh_bose_degrees UU /\ e IN rh_bose_degrees UU /\
                 rh_view_rel (rh_bose_seat UU) s (rh_bose_deg_code UU d)
                   (rh_bose_deg_code UU e)
                 ==> rh_view_rel (rh_bose_seat TT) s
                       (rh_bose_deg_code TT (req d)) (rh_bose_deg_code TT (req e)))
        ==> rh_view_le
              (rh_view_comap (rh_view_carrier (rh_bose_seat UU)) (rh_bose_seat TT)
                 (\c. rh_bose_deg_code TT (req (rh_bose_deg_decode UU c))))
              (rh_bose_seat UU)`,
  ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_IN; RH_BOSE_MONO_SEAT_CODE]);;

let RH_BOSE_MONO_REQ_DEGREES = prove
 (`!(TT:(A)rh_bose) (VV:(A)rh_bose) (f:idx->idx) g d.
        (!x. x IN rh_bose_x TT ==> f x IN rh_bose_x VV) /\
        (!i. i IN rh_bose_i TT ==> g i IN rh_bose_i VV)
        ==> ((\y. nsum {x | x IN rh_bose_x TT /\ f x = y} (FST d)),
             (\j. nsum {i | i IN rh_bose_i TT /\ g i = j} (SND d))) IN
            rh_bose_degrees VV`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_degrees; rh_graded_degs; IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC(SMT[NSUM_CLAUSES]
   `!s:idx->bool (f:idx->num). s = {} ==> nsum s f = 0`) THEN
  ASM SET_TAC[]);;

let RH_BOSE_MONO_SEAT_MAP = prove
 (`!(TT:(A)rh_bose) (VV:(A)rh_bose) (f:idx->idx) g s d e.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT) /\
        FINITE (rh_bose_x VV) /\ FINITE (rh_bose_i VV) /\
        (!x. x IN rh_bose_x TT
             ==> f x IN rh_bose_x VV /\ rh_bose_row VV (f x) = rh_bose_row TT x) /\
        (!i. i IN rh_bose_i TT
             ==> g i IN rh_bose_i VV /\ rh_bose_loc VV (g i) = rh_bose_loc TT i) /\
        d IN rh_bose_degrees TT /\ e IN rh_bose_degrees TT /\
        rh_view_rel (rh_bose_seat TT) s (rh_bose_deg_code TT d)
          (rh_bose_deg_code TT e)
        ==> rh_view_rel (rh_bose_seat VV) s
              (rh_bose_deg_code VV
                 ((\y. nsum {x | x IN rh_bose_x TT /\ f x = y} (FST d)),
                  (\j. nsum {i | i IN rh_bose_i TT /\ g i = j} (SND d))))
              (rh_bose_deg_code VV
                 ((\y. nsum {x | x IN rh_bose_x TT /\ f x = y} (FST e)),
                  (\j. nsum {i | i IN rh_bose_i TT /\ g i = j} (SND e))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `rh_view_rel (rh_bose_seat (TT:(A)rh_bose)) s
                 (rh_bose_deg_code TT d) (rh_bose_deg_code TT e)` THEN
  MP_TAC(SPEC_ALL RH_BOSE_SEAT_REL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`VV:(A)rh_bose`; `s:real^2`;
                 `((\y. nsum {x | x IN rh_bose_x (TT:(A)rh_bose) /\ (f:idx->idx) x = y}
                          (FST (d:(idx->num)#(idx->num)))),
                   (\j. nsum {i | i IN rh_bose_i TT /\ (g:idx->idx) i = j} (SND d)))`;
                 `((\y. nsum {x | x IN rh_bose_x (TT:(A)rh_bose) /\ (f:idx->idx) x = y}
                          (FST (e:(idx->num)#(idx->num)))),
                   (\j. nsum {i | i IN rh_bose_i TT /\ (g:idx->idx) i = j} (SND e)))`]
         RH_BOSE_SEAT_REL) THEN
  ASM_SIMP_TAC[RH_BOSE_MONO_REQ_DEGREES] THEN ASM_SMT_TAC[NSUM_EQ]);;

let RH_BOSE_MONO_LITERAL = prove
 (`!(r:A ring) (k:B ring) TT VV pr t (f:idx->idx) g w.
     rh_pricing r k pr /\ rh_bose r TT /\ rh_bose r VV /\
     FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x VV) /\
     rh_bose_l VV = rh_bose_l TT /\
     (!x. x IN rh_bose_x TT
          ==> f x IN rh_bose_x VV /\ rh_bose_row VV (f x) = rh_bose_row TT x) /\
     (!x y. x IN rh_bose_x TT /\ y IN rh_bose_x TT /\ f x = f y ==> x = y) /\
     rh_view_le (rh_view_center (rh_bose_label TT))
                (rh_view_center (rh_bose_label VV)) /\
     (!i. i IN rh_bose_i TT
          ==> g i IN rh_bose_i VV /\
              rh_bose_tap VV (g i) =
              rh_signal_rename r (rh_bose_l TT) f (rh_bose_tap TT i) /\
              rh_bose_loc VV (g i) = rh_bose_loc TT i) /\
     w IN ring_carrier (rh_bose_weights k TT)
     ==> lib_ereal_le (rh_bose_press k TT pr t w)
           (rh_bose_press k VV pr t (rh_bose_weight_rename k (rh_bose_l TT) f w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose)) /\ FINITE (rh_bose_i (VV:(A)rh_bose))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_PRESS_LE_COPY THEN EXISTS_TAC `r:A ring` THEN
  EXISTS_TAC
   `\d:(idx->num)#(idx->num).
      ((\y. nsum {x | x IN rh_bose_x (TT:(A)rh_bose) /\ (f:idx->idx) x = y} (FST d)),
       (\j. nsum {i | i IN rh_bose_i TT /\ (g:idx->idx) i = j} (SND d)))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RH_BOSE_MONO_REQ_DEGREES] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_weights] THEN
    MP_TAC(ISPECL [`k:B ring`; `rh_bose_l (TT:(A)rh_bose)`;
                   `rh_bose_x (TT:(A)rh_bose)`; `rh_bose_x (VV:(A)rh_bose)`;
                   `f:idx->idx`] RH_BOSE_WEIGHT_RENAME) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_weights]) THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RH_BOSE_MONO_SEAT_LE; RH_BOSE_MONO_SEAT_MAP];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RH_BOSE_MONO_ENTRY_MAP THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[REAL_EQ_IMP_LE; RH_BOSE_MONO_SCORE_MAP]]);;

let RH_BOSE_MONO_ADD_TAP_PROJ = prove
 (`!(r:A ring) (k:B ring) (TT:(A)rh_bose) a z.
        rh_bose_label (rh_bose_add_tap TT a z) = rh_bose_label TT /\
        rh_bose_l (rh_bose_add_tap TT a z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_tap TT a z) = rh_bose_x TT /\
        rh_bose_row (rh_bose_add_tap TT a z) = rh_bose_row TT /\
        rh_bose_i (rh_bose_add_tap TT a z) = ixsum (rh_bose_i TT) {ixunit} /\
        rh_bose_loc (rh_bose_add_tap TT a z) =
          RESTRICTION (ixsum (rh_bose_i TT) {ixunit}) (ixcase (rh_bose_loc TT) (\j. a)) /\
        rh_bose_tap (rh_bose_add_tap TT a z) =
          RESTRICTION (ixsum (rh_bose_i TT) {ixunit}) (ixcase (rh_bose_tap TT) (\j. z)) /\
        rh_bose_signals r (rh_bose_add_tap TT a z) = rh_bose_signals r TT /\
        rh_bose_weights k (rh_bose_add_tap TT a z) = rh_bose_weights k TT`,
  REWRITE_TAC[rh_bose_add_tap; rh_bose_add_taps; rh_bose_label; rh_bose_l;
              rh_bose_x; rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap;
              rh_bose_signals; rh_bose_weights]);;

let RH_BOSE_MONO_FORALL_IXSUM = prove
 (`!X Y (P:idx->bool).
        (!x. x IN ixsum X Y ==> P x) <=>
        (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_BOSE_MONO_INCLUDES = prove
 (`!(r:A ring) (k:B ring) UU pr t w a z j.
        rh_pricing r k pr /\ rh_bose r UU /\
        FINITE (rh_bose_l UU) /\ FINITE (rh_bose_x UU) /\
        w IN ring_carrier (rh_bose_weights k UU) /\
        j IN rh_bose_i UU /\ rh_bose_tap UU j = z /\ rh_bose_loc UU j = a
        ==> lib_ereal_le (rh_bose_press k (rh_bose_add_tap UU a z) pr t w)
                         (rh_bose_press k UU pr t w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose (r:A ring) (rh_bose_add_tap UU a z)` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_BOSE_ADD_TAP THEN ASM_MESON_TAC[rh_bose]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `rh_bose_add_tap (UU:(A)rh_bose) a z`;
                 `UU:(A)rh_bose`; `pr:pricing`;
                 `t:real`; `I:idx->idx`; `ixcase (I:idx->idx) (\u:idx. j)`;
                 `w:idx->(idx->num)->B`] RH_BOSE_MONO_LITERAL) THEN
  ASM_SIMP_TAC[RH_BOSE_MONO_ADD_TAP_PROJ; I_THM; RH_VIEW_LE_REFL] THEN
  SUBGOAL_THEN `rh_bose_weight_rename (k:B ring) (rh_bose_l (UU:(A)rh_bose))
                  (I:idx->idx) (w:idx->(idx->num)->B) = w` SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RENAME_ID];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_MONO_FORALL_IXSUM; RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE;
    I_THM; IN_SING] THEN
  ASM_SMT_TAC[RH_SIGNAL_RENAME_ID; rh_bose_signals; rh_bose]);;

let RH_BOSE_MONO_LOWER = prove
 (`!(r:A ring) (k:B ring) UU pr t w z s a b.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r UU /\ FINITE (rh_bose_l UU) /\ FINITE (rh_bose_x UU) /\
        z IN ring_carrier (rh_bose_signals r UU) /\
        w IN ring_carrier (rh_bose_weights k UU) /\ b <= a
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_add_tap UU (rh_pair_mk s b) z) pr t w)
              (rh_bose_press k (rh_bose_add_tap UU (rh_pair_mk s a) z) pr t w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (UU:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_seat (rh_bose_add_tap (UU:(A)rh_bose) (rh_pair_mk s b) z) =
    rh_bose_seat (rh_bose_add_tap UU (rh_pair_mk s a) z) /\
    rh_bose_deg_code (rh_bose_add_tap (UU:(A)rh_bose) (rh_pair_mk s b) z) =
    rh_bose_deg_code (rh_bose_add_tap UU (rh_pair_mk s a) z) /\
    rh_bose_deg_decode (rh_bose_add_tap (UU:(A)rh_bose) (rh_pair_mk s b) z) =
    rh_bose_deg_decode (rh_bose_add_tap UU (rh_pair_mk s a) z) /\
    rh_bose_degrees (rh_bose_add_tap (UU:(A)rh_bose) (rh_pair_mk s b) z) =
    rh_bose_degrees (rh_bose_add_tap UU (rh_pair_mk s a) z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_bose_seat; FUN_EQ_THM; rh_bose_deg_code; rh_bose_deg_decode;
                rh_bose_degrees; RH_BOSE_MONO_ADD_TAP_PROJ] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RESTRICTION; TR_BASIC_IN_IXSUM;
      TR_BASIC_IXCASE; RH_PAIR_MK_PROJ];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_PRESS_LE_COPY THEN EXISTS_TAC `r:A ring` THEN
  EXISTS_TAC `I:(idx->num)#(idx->num)->(idx->num)#(idx->num)` THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_TAP; RH_BOSE_MONO_ADD_TAP_PROJ; RH_VIEW_LE_REFL; I_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_MONO_SEAT_LE; RH_BOSE_MONO_ADD_TAP_PROJ; TR_BASIC_FINITE_IXSUM;
      FINITE_SING];
    REWRITE_TAC[rh_bose_entry; rh_bose_powers; RH_BOSE_MONO_ADD_TAP_PROJ];
    ASM_SMT_TAC[RH_BOSE_SCORE_SPLIT; rh_bose_degrees; RH_BOSE_MONO_ADD_TAP_PROJ; REAL_LE_LADD;
      RH_PAIR_MK_PROJ; REAL_LE_DIV2_EQ; REAL_LE_LMUL]]);;

let RH_BOSE_MONO_EREAL_CONVEX = prove
 (`!u v c. &0 <= u /\ &0 <= v /\ u + v = &1
           ==> lib_ereal_add (lib_ereal_cmul u c) (lib_ereal_cmul v c) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`c:lib_ereal`,`c:lib_ereal`) THEN
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_cmul] THEN
  ASM_SMT_TAC[lib_ereal_add; REAL_ADD_RDISTRIB; REAL_MUL_LID]);;

let RH_BOSE_MONO_PLACE_ADD_TAP = prove
 (`!(r:A ring) UU a z rw l a'.
        rh_bose r UU /\ z IN ring_carrier (rh_bose_signals r UU) /\
        (!x. x IN rh_bose_x UU ==> rw x = rh_bose_row UU x) /\
        (!j. j IN rh_bose_i UU ==> l (ixinl j) = rh_bose_loc UU j) /\
        l (ixinr ixunit) = a'
        ==> rh_bose_place (rh_bose_add_tap UU a z) rw l =
            rh_bose_add_tap UU a' z`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_EXT o snd) THEN
  ASM_SIMP_TAC[RH_BOSE_PLACE; RH_BOSE_ADD_TAP; RH_BOSE_MONO_PLACE; RH_BOSE_MONO_ADD_TAP_PROJ;
    RH_BOSE_MONO_FORALL_IXSUM; RESTRICTION; TR_BASIC_IXCASE; IN_SING]);;

let RH_BOSE_MONO_COMBO = prove
 (`!(r:A ring) (k:B ring) UU pr t w z a b u v c.
        rh_pricing r k pr /\
        rh_bose r UU /\ FINITE (rh_bose_l UU) /\ FINITE (rh_bose_x UU) /\
        z IN ring_carrier (rh_bose_signals r UU) /\
        w IN ring_carrier (rh_bose_weights k UU) /\
        &0 <= u /\ &0 <= v /\ u + v = &1 /\
        lib_ereal_le (rh_bose_press k (rh_bose_add_tap UU a z) pr t w) c /\
        lib_ereal_le (rh_bose_press k (rh_bose_add_tap UU b z) pr t w) c
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_add_tap UU (u % a + v % b) z) pr t w) c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `rh_bose_add_tap (UU:(A)rh_bose) a z`;
                 `pr:pricing`;
                 `t:real`; `rh_bose_row (rh_bose_add_tap (UU:(A)rh_bose) a z)`;
                 `rh_bose_row (rh_bose_add_tap (UU:(A)rh_bose) a z)`;
                 `rh_bose_loc (rh_bose_add_tap (UU:(A)rh_bose) a z)`;
                 `rh_bose_loc (rh_bose_add_tap (UU:(A)rh_bose) b z)`;
                 `u:real`; `v:real`; `w:idx->(idx->num)->B`]
         RH_BOSE_PRESS_CONVEX) THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_TAP; RH_BOSE_MONO_ADD_TAP_PROJ] THEN
  SUBGOAL_THEN
   `rh_bose_place (rh_bose_add_tap (UU:(A)rh_bose) a z)
      (\x. u % rh_bose_row UU x + v % rh_bose_row UU x)
      (\i. u % RESTRICTION (ixsum (rh_bose_i UU) {ixunit})
                 (ixcase (rh_bose_loc UU) (\j. a)) i +
           v % RESTRICTION (ixsum (rh_bose_i UU) {ixunit})
                 (ixcase (rh_bose_loc UU) (\j. b)) i) =
    rh_bose_add_tap UU (u % a + v % b) z /\
    rh_bose_place (rh_bose_add_tap (UU:(A)rh_bose) a z) (rh_bose_row UU)
      (RESTRICTION (ixsum (rh_bose_i UU) {ixunit})
         (ixcase (rh_bose_loc UU) (\j. a))) =
    rh_bose_add_tap UU a z /\
    rh_bose_place (rh_bose_add_tap (UU:(A)rh_bose) a z) (rh_bose_row UU)
      (RESTRICTION (ixsum (rh_bose_i UU) {ixunit})
         (ixcase (rh_bose_loc UU) (\j. b))) =
    rh_bose_add_tap UU b z`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RH_BOSE_MONO_PLACE_ADD_TAP THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE; IN_SING;
      VECTOR_ARITH `u % p + v % p:real^N = (u + v) % p`; VECTOR_MUL_LID];
    ALL_TAC] THEN
  ASM_SMT_TAC[LIB_EREAL_LE_TRANS; LIB_EREAL_LE_ADD2; LIB_EREAL_LE_CMUL;
    RH_BOSE_MONO_EREAL_CONVEX]);;

let RH_BOSE_MONO_TAPS_SIGNAL = prove
 (`!(r:A ring) TT x a.
        rh_bose r TT /\ rh_bose_taps r TT x a
        ==> x IN ring_carrier (rh_bose_signals r TT)`,
  MATCH_ACCEPT_TAC RH_BOSE_TAPS_SIGNAL);;

let RH_BOSE_MONO_TAPS_STRONG =
  derive_strong_induction(RH_BOSE_TAPS_RULES,RH_BOSE_TAPS_INDUCT);;

let RH_BOSE_MONO_SUB_ADD_TAP = prove
 (`!(TT:(A)rh_bose) UU a z.
        rh_bose_label UU = rh_bose_label TT /\ rh_bose_x UU = rh_bose_x TT /\
        (!x. x IN rh_bose_x TT ==> rh_bose_row UU x = rh_bose_row TT x) /\
        (!i. i IN rh_bose_i TT
             ==> ?j. j IN rh_bose_i UU /\ rh_bose_tap UU j = rh_bose_tap TT i /\
                     rh_bose_loc UU j = rh_bose_loc TT i)
        ==> rh_bose_label (rh_bose_add_tap UU a z) = rh_bose_label TT /\
            rh_bose_x (rh_bose_add_tap UU a z) = rh_bose_x TT /\
            (!x. x IN rh_bose_x TT
                 ==> rh_bose_row (rh_bose_add_tap UU a z) x = rh_bose_row TT x) /\
            (!i. i IN rh_bose_i TT
                 ==> ?j. j IN rh_bose_i (rh_bose_add_tap UU a z) /\
                         rh_bose_tap (rh_bose_add_tap UU a z) j = rh_bose_tap TT i /\
                         rh_bose_loc (rh_bose_add_tap UU a z) j = rh_bose_loc TT i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RH_BOSE_MONO_ADD_TAP_PROJ] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:idx`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ixinl j` THEN
  ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; RESTRICTION; TR_BASIC_IXCASE]);;

let RH_BOSE_MONO_HYPS_ADD_TAP = prove
 (`!(r:A ring) (k:B ring) TT UU w a x.
        (rh_bose r UU /\
         FINITE (rh_bose_l UU) /\ FINITE (rh_bose_x UU) /\
         w IN ring_carrier (rh_bose_weights k UU) /\
         rh_bose_label UU = rh_bose_label TT /\ rh_bose_x UU = rh_bose_x TT /\
         (!x. x IN rh_bose_x TT ==> rh_bose_row UU x = rh_bose_row TT x) /\
         (!i. i IN rh_bose_i TT
              ==> ?j. j IN rh_bose_i UU /\ rh_bose_tap UU j = rh_bose_tap TT i /\
                      rh_bose_loc UU j = rh_bose_loc TT i)) /\
        x IN ring_carrier (rh_bose_signals r UU)
        ==> rh_bose r (rh_bose_add_tap UU a x) /\
            FINITE (rh_bose_l (rh_bose_add_tap UU a x)) /\
            FINITE (rh_bose_x (rh_bose_add_tap UU a x)) /\
            w IN ring_carrier (rh_bose_weights k (rh_bose_add_tap UU a x)) /\
            rh_bose_label (rh_bose_add_tap UU a x) = rh_bose_label TT /\
            rh_bose_x (rh_bose_add_tap UU a x) = rh_bose_x TT /\
            (!x'. x' IN rh_bose_x TT
                  ==> rh_bose_row (rh_bose_add_tap UU a x) x' = rh_bose_row TT x') /\
            (!i. i IN rh_bose_i TT
                 ==> ?j. j IN rh_bose_i (rh_bose_add_tap UU a x) /\
                         rh_bose_tap (rh_bose_add_tap UU a x) j = rh_bose_tap TT i /\
                         rh_bose_loc (rh_bose_add_tap UU a x) j = rh_bose_loc TT i)`,
  ASM_SMT_TAC[RH_BOSE_MONO_SUB_ADD_TAP; RH_BOSE_ADD_TAP; RH_BOSE_MONO_ADD_TAP_PROJ]);;

let RH_BOSE_MONO_FREE = prove
 (`!(r:A ring) (k:B ring) pr t TT z a.
   rh_pricing r k pr /\ &0 < t /\ rh_bose r TT /\
   rh_bose_taps r TT z a
   ==> !UU w. rh_bose r UU /\ FINITE (rh_bose_l UU) /\ FINITE (rh_bose_x UU) /\
              w IN ring_carrier (rh_bose_weights k UU) /\
              rh_bose_label UU = rh_bose_label TT /\ rh_bose_x UU = rh_bose_x TT /\
              (!x. x IN rh_bose_x TT ==> rh_bose_row UU x = rh_bose_row TT x) /\
              (!i. i IN rh_bose_i TT
                   ==> ?j. j IN rh_bose_i UU /\ rh_bose_tap UU j = rh_bose_tap TT i /\
                           rh_bose_loc UU j = rh_bose_loc TT i)
              ==> lib_ereal_le (rh_bose_press k (rh_bose_add_tap UU a z) pr t w)
                               (rh_bose_press k UU pr t w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `rh_bose_taps (r:A ring) TT z a` THEN
  SPEC_TAC(`a:real^(2,1)finite_sum`,`a:real^(2,1)finite_sum`) THEN
  SPEC_TAC(`z:idx->(idx->num)->A`,`z:idx->(idx->num)->A`) THEN
  MATCH_MP_TAC RH_BOSE_MONO_TAPS_STRONG THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_MONO_INCLUDES];
    ASM_SMT_TAC[rh_bose_l; RH_BOSE_PRESS_ADD_TAP_ROW];
    ASM_SMT_TAC[rh_bose_l; RH_BOSE_PRESS_ADD_TAP_C; RH_PAIR_MK_PROJ];
    X_GEN_TAC `a:real^(2,1)finite_sum` THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_0 (rh_bose_signals (r:A ring) TT) =
                  rh_signal_c r (rh_bose_l (UU:(A)rh_bose)) (\l. ring_0 r)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[rh_bose_signals; RH_SIGNAL_RING; rh_signal_c; POLY_CONST_0; rh_bose_l];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_BOSE_PRESS_ADD_TAP_C THEN ASM_REWRITE_TAC[RING_0; rh_view_has];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihx"))
                               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihy"))) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "hyps" th THEN STRIP_ASSUME_TAC th) THEN
    TRANS_TAC LIB_EREAL_LE_TRANS `rh_bose_press (k:B ring) (rh_bose_add_tap (rh_bose_add_tap
      (UU:(A)rh_bose) a (x:idx->(idx->num)->A)) (a:real^(2,1)finite_sum) (y:idx->(idx->num)->A))
      (pr:pricing) t w` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_PRESS_ADD_TAP_ADD; RH_BOSE_MONO_TAPS_SIGNAL; rh_bose_signals; rh_bose_l];
      MATCH_MP_TAC LIB_EREAL_LE_TRANS THEN
      ASM_SMT_TAC[RH_BOSE_MONO_HYPS_ADD_TAP; RH_BOSE_MONO_TAPS_SIGNAL; rh_bose_signals; rh_bose_l]];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihx"))
                               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ihy"))) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "hyps" th THEN STRIP_ASSUME_TAC th) THEN
    TRANS_TAC LIB_EREAL_LE_TRANS `rh_bose_press (k:B ring) (rh_bose_add_tap (rh_bose_add_tap
      (UU:(A)rh_bose) (rh_pair_mk s a) (x:idx->(idx->num)->A)) (rh_pair_mk s b)
      (y:idx->(idx->num)->A)) (pr:pricing) t w`
      THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_PRESS_ADD_TAP_MUL; RH_BOSE_MONO_TAPS_SIGNAL; rh_bose_signals; rh_bose_l];
      MATCH_MP_TAC LIB_EREAL_LE_TRANS THEN
      EXISTS_TAC `rh_bose_press (k:B ring) (rh_bose_add_tap (UU:(A)rh_bose) (rh_pair_mk s a)
                    (x:idx->(idx->num)->A)) (pr:pricing) t w` THEN
      CONJ_TAC THENL
       [USE_THEN "ihy" MATCH_MP_TAC THEN ASM_SMT_TAC[RH_BOSE_MONO_HYPS_ADD_TAP;
          RH_BOSE_MONO_TAPS_SIGNAL; rh_bose_signals; rh_bose_l];
        USE_THEN "ihx" MATCH_MP_TAC THEN USE_THEN "hyps" ACCEPT_TAC]];
    ASM_SMT_TAC[rh_bose_signals; rh_bose_l; RH_BOSE_MONO_TAPS_SIGNAL; RH_BOSE_MONO_COMBO];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iha"))
                               ASSUME_TAC) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "hyps" th THEN STRIP_ASSUME_TAC th) THEN
    MATCH_MP_TAC LIB_EREAL_LE_TRANS THEN
    ASM_SMT_TAC[RH_BOSE_MONO_LOWER; RH_BOSE_MONO_TAPS_SIGNAL; rh_bose_signals; rh_bose_l]]);;

let RH_BOSE_MONO_REALIZE = prove
 (`!(r:A ring) (k:B ring) pr t TT (J:idx->bool) aJ zJ w.
     rh_pricing r k pr /\ &0 < t /\ rh_bose r TT /\
     FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
     w IN ring_carrier (rh_bose_weights k TT) /\ FINITE J /\
     (!j. j IN J ==> rh_bose_taps r TT (zJ j) (aJ j))
     ==> ?VV. (rh_bose r VV /\
               FINITE (rh_bose_l VV) /\ FINITE (rh_bose_x VV) /\
               w IN ring_carrier (rh_bose_weights k VV) /\
               rh_bose_label VV = rh_bose_label TT /\ rh_bose_x VV = rh_bose_x TT /\
               (!x. x IN rh_bose_x TT ==> rh_bose_row VV x = rh_bose_row TT x) /\
               (!i. i IN rh_bose_i TT
                    ==> ?j. j IN rh_bose_i VV /\ rh_bose_tap VV j = rh_bose_tap TT i /\
                            rh_bose_loc VV j = rh_bose_loc TT i)) /\
              (!j. j IN J
                   ==> ?i. i IN rh_bose_i VV /\ rh_bose_tap VV i = zJ j /\
                           rh_bose_loc VV i = aJ j) /\
              lib_ereal_le (rh_bose_press k VV pr t w) (rh_bose_press k TT pr t w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 6 DISCH_TAC THEN
  SPEC_TAC(`J:idx->bool`,`J:idx->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LIB_EREAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j0:idx`; `J:idx->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" (MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `VV:(A)rh_bose`
    (CONJUNCTS_THEN2 (LABEL_TAC "hyps") STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `rh_bose_add_tap (VV:(A)rh_bose)
                ((aJ:idx->real^(2,1)finite_sum) j0) (zJ j0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_MONO_HYPS_ADD_TAP; rh_bose_signals; rh_bose_l; RH_BOSE_MONO_TAPS_SIGNAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `ixinr ixunit` THEN
      REWRITE_TAC[RH_BOSE_MONO_ADD_TAP_PROJ; TR_BASIC_IXINL_IN_IXSUM; IN_SING;
                  RESTRICTION; TR_BASIC_IXCASE];
      X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:idx`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ixinl i` THEN
      ASM_REWRITE_TAC[RH_BOSE_MONO_ADD_TAP_PROJ; TR_BASIC_IXINL_IN_IXSUM;
                      RESTRICTION; TR_BASIC_IXCASE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[LIB_EREAL_LE_TRANS; RH_BOSE_MONO_FREE]);;

let RH_BOSE_PRESS_MONO = prove
 (`!(r:A ring) (k:B ring) TT UU pr t f w.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ rh_bose r UU /\ FINITE (rh_bose_l TT) /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
        rh_bose_embeds r TT UU f /\ w IN ring_carrier (rh_bose_weights k TT)
        ==> lib_ereal_le (rh_bose_press k TT pr t w)
              (rh_bose_press k UU pr t
                 (rh_bose_weight_rename k (rh_bose_l TT) f w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_bose_embeds]) THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (f:idx->idx)
      (w:idx->(idx->num)->B) IN ring_carrier (rh_bose_weights k (UU:(A)rh_bose))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_weights] THEN
    ASM_MESON_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RENAME; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `t:real`; `UU:(A)rh_bose`; `rh_bose_i (TT:(A)rh_bose)`;
                 `rh_bose_loc (TT:(A)rh_bose)`;
                 `\i. rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (f:idx->idx)
                        (rh_bose_tap TT i)`;
                 `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose))
                    (f:idx->idx) (w:idx->(idx->num)->B)`] RH_BOSE_MONO_REALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `VV:(A)rh_bose` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:idx->idx` ASSUME_TAC) THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `rh_bose_press (k:B ring) (VV:(A)rh_bose)
    (pr:pricing) t (rh_bose_weight_rename k
    (rh_bose_l (TT:(A)rh_bose)) (f:idx->idx) (w:idx->(idx->num)->B))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RH_BOSE_MONO_LITERAL THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `g:idx->idx`] THEN
  ASM_SMT_TAC[rh_bose_l]);;
