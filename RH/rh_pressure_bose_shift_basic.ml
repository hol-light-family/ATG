(* ========================================================================= *)
(* Substitution after renaming                                               *)
(* (RH_SERIES_BLOCKS_SUBST_RENAME_OF_EQ), and the algebra of row             *)
(* translations of signals and weights: values on variables, old rows are    *)
(* fixed, change of coefficients, substitution and multiplicativity,         *)
(* inverse translation.                                                      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_shift.ml).                                  *)
(*  - The substitution of power series and its condition are rh_mv_subst     *)
(*    and rh_mv_has_subst r Xs (for the variables of a set Xs); the          *)
(*    variable set Ss of the series that is renamed is finite (FINITE Ss);   *)
(*    the variables are poly_var, renaming is rh_mv_rename.                  *)
(*  - The rows are ixsum Xs Ys; the translation z is typed on Ys (values in  *)
(*    rh_signal_ring r Ls Xs); the opposite translation is                   *)
(*    (\y. ring_neg (rh_signal_ring r Ls Xs) (z y)); that the z y have       *)
(*    constant coefficient 0 is z y l monomial_1 = ring_0 r.                 *)
(*  - The identities of weights hold in rh_bose_weight_ring r Ls (ixsum Xs   *)
(*    Ys) (multiplication pointwise in the labels), with the weights in its  *)
(*    carrier.                                                               *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_shift.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: homomorphisms out of polynomial rings agree when they   *)
(* agree on constants and variables, the translation variables are           *)
(* polynomials with constant coefficient 0, a translated weight stays in the *)
(* weight ring (RH_TAG_PAIRED_WEIGHT_SHIFT_IN). That renaming keeps degrees  *)
(* and constant terms is RH_BOSE_SB_PUSH_DEG, RH_BOSE_SB_RENAME_CONST_TERM   *)
(* of RH/rh_pressure_bose_signal.ml.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_SB_POLY_HOM_POWSER = prove
 (`!(R:B ring) (r:A ring) (s:V->bool) t f.
        ring_homomorphism(R,poly_ring r s) f /\ s SUBSET t
        ==> ring_homomorphism(R,powser_ring r t) f`,
  REWRITE_TAC[RING_HOMOMORPHISM; POLY_RING_CLAUSES; POWSER_RING_CLAUSES] THEN
  ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES]);;

let RH_BOSE_SB_HOM_EQ = prove
 (`!(r:A ring) (s:V->bool) (R':B ring) k1 k2 p.
        ring_homomorphism(poly_ring r s,R') k1 /\
        ring_homomorphism(poly_ring r s,R') k2 /\
        (!c. c IN ring_carrier r ==> k1 (poly_const r c) = k2 (poly_const r c)) /\
        (!i. i IN s ==> k1 (poly_var r i) = k2 (poly_var r i)) /\
        p IN ring_carrier (poly_ring r s)
        ==> k1 p = k2 p`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `poly_extend (r,R') ((k2:((V->num)->A)->B) o poly_const r) (k2 o
    poly_var r) (p:(V->num)->A)` THEN
  ASM_SMT_TAC[POLY_EXTEND_UNIQUE; o_THM; RING_HOMOMORPHISM_COMPOSE;
    RING_HOMOMORPHISM_POLY_CONST]);;

let RH_BOSE_SB_SUBST_POLY = prove
 (`!(r:A ring) (s:X->bool) (a:X->(Y->num)->A) p.
        p IN ring_carrier (poly_ring r s) /\
        (!x. x IN s ==> a x IN ring_carrier (poly_ring r (:Y)))
        ==> rh_mv_subst r a p =
            poly_extend (r,poly_ring r (:Y)) (poly_const r) a p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial r (p:(X->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_POLY_RING_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_MV_SUBST_POLY] THEN
  MATCH_MP_TAC RH_BOSE_SB_HOM_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s:X->bool`; `powser_ring (r:A ring) (:Y)`] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POWSER_CONST;
     POLY_IN_POWSER_RING];
    ASM_SMT_TAC[RH_BOSE_SB_POLY_HOM_POWSER; RING_HOMOMORPHISM_POLY_EXTEND;
      RING_HOMOMORPHISM_POLY_CONST];
    ASM_SMT_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POWSER_CONST;
      RING_HOMOMORPHISM_POLY_CONST];
    ASM_SMT_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POWSER_CONST;
      RING_HOMOMORPHISM_POLY_CONST; POLY_IN_POWSER_RING]]);;

let RH_BOSE_SB_SHIFT_VAR_POLY = prove
 (`!(r:A ring) Ls Xs Ys z i l.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        i IN ixsum Xs Ys /\ l IN Ls
        ==> rh_signal_shift_var r Ls z i l IN
            ring_carrier (poly_ring r (ixsum Xs Ys))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_SHIFT_VAR_IN) THEN
  ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM]);;

let RH_BOSE_SB_SHIFT_VAR_CONST_TERM = prove
 (`!(r:A ring) Ls Xs Ys z i l.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> z y l monomial_1 = ring_0 r) /\
        i IN ixsum Xs Ys /\ l IN Ls
        ==> rh_signal_shift_var r Ls z i l monomial_1 = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE; RH_SIGNAL_VAR_APPLY;
    POLY_VAR_MONOMIAL_1; RH_SIGNAL_RING; RESTRICTION; RH_SIGNAL_RENAME_APPLY; poly_add;
    RH_BOSE_SB_RENAME_CONST_TERM; RING_ADD_LZERO; RING_0]);;

let RH_BOSE_SB_SHIFT_VAR_SUBST_OK = prove
 (`!(r:A ring) Ls Xs Ys z l.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> z y l monomial_1 = ring_0 r) /\
        l IN Ls
        ==> !i. i IN ixsum Xs Ys
                ==> rh_signal_shift_var r Ls z i l IN
                    ring_carrier (powser_ring r (:idx)) /\
                    ?N. ring_pow r (rh_signal_shift_var r Ls z i l monomial_1) N =
                        ring_0 r`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPEC_ALL RH_BOSE_SB_SHIFT_VAR_POLY) THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
      RING_POLYNOMIAL_IMP_POWERSERIES];
    ASM_SMT_TAC[RH_BOSE_SB_SHIFT_VAR_CONST_TERM; RING_POW_1; RING_0]]);;

let RH_BOSE_SB_POWSER_SUBRING = prove
 (`!(r:A ring) (W:V->bool).
        ring_carrier (powser_ring r W) subring_of powser_ring r (:V)`,
  SIMP_TAC[POWSER_RING_SUBRING_MONO; SUBSET_UNIV]);;

let RH_BOSE_SB_SUBST_IN_VARS = prove
 (`!(r:A ring) (a:X->(Y->num)->A) V W f.
        (!x. x IN V ==> a x IN ring_carrier (powser_ring r W)) /\
        f IN ring_carrier (powser_ring r V)
        ==> rh_mv_subst r a f IN ring_carrier (powser_ring r W)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries r (f:(X->num)->A) /\
                (!n. ~(f n = ring_0 r) ==> monomial_vars n SUBSET V)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(X->num)->A) IN ring_carrier (powser_ring r V)` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; poly_vars; UNIONS_SUBSET; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_MV_SUBST_IN) THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[poly_vars; UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `m:Y->num` THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> (~p ==> q)`) THEN DISCH_TAC THEN
  REWRITE_TAC[rh_mv_subst] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  X_GEN_TAC `n:X->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_product (powser_ring r (:Y)) (monomial_vars n)
      (\x. ring_pow (powser_ring r (:Y)) ((a:X->(Y->num)->A) x) (n x)) IN
    ring_carrier (powser_ring r (:Y))`
  ASSUME_TAC THENL [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  ASM_CASES_TAC `(f:(X->num)->A) n = ring_0 r` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    UNDISCH_TAC
     `ring_product (powser_ring r (:Y)) (monomial_vars n)
        (\x. ring_pow (powser_ring r (:Y)) ((a:X->(Y->num)->A) x) (n x)) IN
      ring_carrier (powser_ring r (:Y))` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product (powser_ring r (:Y)) (monomial_vars n)
      (\x. ring_pow (powser_ring r (:Y)) ((a:X->(Y->num)->A) x) (n x)) IN
    ring_carrier (powser_ring r W)`
  MP_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_PRODUCT; RH_BOSE_SB_POWSER_SUBRING; IN_SUBRING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; poly_vars; UNIONS_SUBSET;
              FORALL_IN_GSPEC; ring_powerseries] THEN
  ASM_SMT_TAC[RING_MUL_RZERO; ring_powerseries]);;

let RH_TAG_PAIRED_WEIGHT_SHIFT_IN = prove
 (`!(k:B ring) Ls Xs Ys (z:idx->idx->(idx->num)->B) w.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring k Ls Xs)) /\
        w IN ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys))
        ==> rh_bose_weight_shift k Ls z w IN
            ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_bose_weight_shift; REWRITE_RULE[IN]
    RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RH_BOSE_SB_SUBST_IN_VARS THEN EXISTS_TAC `ixsum (Xs:idx->bool) Ys` THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC POLY_IN_POWSER_RING THEN
  MP_TAC(ISPECL [`k:B ring`; `Ls:idx->bool`; `Xs:idx->bool`; `Ys:idx->bool`;
                 `z:idx->idx->(idx->num)->B`; `i:idx`] RH_BOSE_SHIFT_VAR_IN) THEN
  ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Substitution after renaming.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_SERIES_BLOCKS_SUBST_RENAME_OF_EQ = prove
 (`!(r:A ring) (Ss:X->bool) (Ts:Y->bool) (e:X->Y) (a:Y->(Y->num)->A) f.
        FINITE Ss /\ (!x. x IN Ss ==> e x IN Ts) /\
        rh_mv_has_subst r Ts a /\
        (!y. y IN Ts ==> a y IN ring_carrier (powser_ring r (:Y))) /\
        (!x. x IN Ss ==> a (e x) = poly_var r (e x)) /\
        f IN ring_carrier (powser_ring r Ss)
        ==> rh_mv_subst r a (rh_mv_rename r e f) = rh_mv_rename r e f`,
  REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[rh_mv_has_subst]) THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `NN:Y->num`) THEN
  SUBGOAL_THEN `ring_powerseries r (f:(X->num)->A) /\ poly_vars r f SUBSET Ss`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(f:(X->num)->A) IN ring_carrier (powser_ring r Ss)` THEN
      SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (IMAGE (e:X->Y) Ss) /\ IMAGE e Ss SUBSET Ts`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
     `!g:(X->num)->A. ring_powerseries (r:A ring) g /\ poly_vars r g SUBSET Ss
          ==> rh_mv_rename r (e:X->Y) g IN ring_carrier (powser_ring r (IMAGE e Ss))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; RH_MV_RENAME_POWERSERIES] THEN
      TRANS_TAC SUBSET_TRANS `IMAGE (e:X->Y) (poly_vars r (g:(X->num)->A))` THEN
      REWRITE_TAC[RH_MV_RENAME_POLY_VARS] THEN ASM SET_TAC[];
      ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:Y->num` THEN
    ASM_CASES_TAC `FINITE(monomial_vars(m:Y->num))` THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`r:A ring`; `a:Y->(Y->num)->A`;
                     `rh_mv_rename (r:A ring) (e:X->Y) f`] RH_BOSE_MV_SUBST_IN) THEN
      REWRITE_TAC[RH_MV_RENAME_POWERSERIES; POWSER_RING_CLAUSES; IN_ELIM_THM;
        ring_powerseries; INFINITE] THEN
      ASM_SMT_TAC[RH_MV_RENAME_POWERSERIES; ring_powerseries; INFINITE]] THEN
  ABBREV_TAC `D = monomial_deg(m:Y->num)` THEN
    ABBREV_TAC `KK = nsum (IMAGE (e:X->Y) Ss) (\y. (NN:Y->num) y + D) +
                     D` THEN
    ABBREV_TAC `fT = \n:X->num. if monomial_deg n <= KK then (f:(X->num)->A) n
                                 else ring_0 (r:A ring)` THEN
  SUBGOAL_THEN `(fT:(X->num)->A) IN ring_carrier (poly_ring r Ss)` ASSUME_TAC THENL
     [EXPAND_TAC "fT" THEN ASM_SIMP_TAC[RH_BOSE_MV_SUBST_TRUNC_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial r (fT:(X->num)->A) /\ poly_vars r fT SUBSET Ss`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_POLY_RING_CARRIER]; ALL_TAC] THEN
  (TRANS_TAC EQ_TRANS `rh_mv_subst (r:A ring) (a:Y->(Y->num)->A) (rh_mv_rename r (e:X->Y)
     fT) m` THEN
    CONJ_TAC) THENL
   [MATCH_MP_TAC RH_BOSE_MV_SUBST_TRUNC_EQ THEN
    MAP_EVERY EXISTS_TAC [`IMAGE (e:X->Y) Ss`; `NN:Y->num`; `D:num`; `KK:num`] THEN
    ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; rh_mv_rename; RING_SUM_EQ;
      RH_BOSE_SB_PUSH_DEG];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `rh_mv_rename (r:A ring) (e:X->Y) fT m` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN
      ASM_SIMP_TAC[RH_BOSE_MV_SUBST_POLY; RH_MV_RENAME_POLYNOMIAL] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `Ss:X->bool`; `powser_ring (r:A ring) (:Y)`;
        `poly_extend (r,powser_ring r (:Y)) (poly_const r) (a:Y->(Y->num)->A) o
         rh_mv_rename r (e:X->Y)`;
        `rh_mv_rename (r:A ring) (e:X->Y)`;
        `fT:(X->num)->A`] RH_BOSE_SB_HOM_EQ) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `poly_ring (r:A ring) (Ts:Y->bool)` THEN
        ASM_SMT_TAC[RH_MV_RENAME_POLY_HOM; RING_HOMOMORPHISM_POLY_EXTEND;
          RING_HOMOMORPHISM_POWSER_CONST];
        MATCH_MP_TAC RH_BOSE_SB_POLY_HOM_POWSER THEN
        EXISTS_TAC `(:Y)` THEN ASM_SMT_TAC[RH_MV_RENAME_POLY_HOM];
        ASM_SMT_TAC[RH_MV_RENAME_CONST; POLY_EXTEND_CONST;
          RING_HOMOMORPHISM_POWSER_CONST];
        ASM_SMT_TAC[RH_MV_RENAME_VAR; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POWSER_CONST]];
      ALL_TAC] THEN
  REWRITE_TAC[rh_mv_rename] THEN ASM_SMT_TAC[RING_SUM_EQ; RH_BOSE_SB_PUSH_DEG]);;

(* ------------------------------------------------------------------------- *)
(* Shifts of signals.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_SIGNAL_SHIFT_APPLY = prove
 (`!(r:A ring) Ls z p l.
        l IN Ls
        ==> rh_signal_shift r Ls z p l =
            poly_extend (r,poly_ring r (:idx)) (poly_const r)
              (\i. rh_signal_shift_var r Ls z i l) (p l)`,
  SIMP_TAC[rh_signal_shift; RESTRICTION]);;

let RH_SIGNAL_SHIFT_VAR = prove
 (`!(r:A ring) Ls Xs Ys z i.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        i IN ixsum Xs Ys
        ==> rh_signal_shift r Ls z (rh_signal_var r Ls i) =
            rh_signal_shift_var r Ls z i`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `Ls:idx->bool` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_signal_shift; RESTRICTION_IN_EXTENSIONAL];
    MP_TAC(SPEC_ALL RH_BOSE_SHIFT_VAR_IN) THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM; IN];
    X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[rh_signal_shift; RESTRICTION; RH_SIGNAL_VAR_APPLY] THEN
    ASM_SMT_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST; RH_BOSE_POLY_CARRIER_UNIV;
      RH_BOSE_SB_SHIFT_VAR_POLY]]);;

let RH_SIGNAL_SHIFT_RENAME = prove
 (`!(r:A ring) Ls Xs Ys z p.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        p IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_signal_shift r Ls z (rh_signal_rename r Ls ixinl p) =
            rh_signal_rename r Ls ixinl p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `Ls:idx->bool` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_signal_shift; RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[rh_signal_rename; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_SIGNAL_SHIFT_APPLY; RH_SIGNAL_RENAME_APPLY] THEN
  SUBGOAL_THEN `(p:idx->(idx->num)->A) l IN ring_carrier (poly_ring r Xs)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(p:idx->(idx->num)->A) IN ring_carrier (rh_signal_ring r Ls Xs)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN ixsum Xs Ys
        ==> rh_signal_shift_var (r:A ring) Ls z i l IN
            ring_carrier (poly_ring r (:idx))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_POLY_CARRIER_UNIV; RH_BOSE_SB_SHIFT_VAR_POLY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `Xs:idx->bool`; `poly_ring (r:A ring) (:idx)`;
                 `poly_extend (r,poly_ring r (:idx)) (poly_const r)
                    (\i. rh_signal_shift_var (r:A ring) Ls z i l) o
                  rh_mv_rename r (ixinl:idx->idx)`;
                 `rh_mv_rename (r:A ring) (ixinl:idx->idx)`;
                 `(p:idx->(idx->num)->A) l`] RH_BOSE_SB_HOM_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (ixsum Xs Ys)` THEN
    ASM_SMT_TAC[RH_MV_RENAME_POLY_HOM; TR_BASIC_IXINL_IN_IXSUM;
      RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST];
    MATCH_MP_TAC RH_MV_RENAME_POLY_HOM THEN REWRITE_TAC[IN_UNIV];
    ASM_SMT_TAC[RH_MV_RENAME_CONST; POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[RH_MV_RENAME_VAR; POLY_EXTEND_VAR;
      RING_HOMOMORPHISM_POLY_CONST; TR_BASIC_IXINL_IN_IXSUM] THEN
    ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE; RH_SIGNAL_VAR_APPLY]]);;

let RH_SIGNAL_MAP_SHIFT_VAR = prove
 (`!(r:A ring) (r':B ring) Ls Xs Ys z h i.
        ring_homomorphism(r,r') h /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        i IN ixsum Xs Ys
        ==> rh_signal_map Ls h (rh_signal_shift_var r Ls z i) =
            rh_signal_shift_var r' Ls (\y. rh_signal_map Ls h (z y)) i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_signal_shift_var; TR_BASIC_IXCASE] THENL
   [MATCH_MP_TAC RH_SIGNAL_MAP_VAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_signal_ring (r:A ring) (Ls:idx->bool) (:idx),
                       rh_signal_ring (r':B ring) Ls (:idx))
                      (rh_signal_map Ls (h:A->B))`
  ASSUME_TAC THENL [MATCH_MP_TAC RH_SIGNAL_MAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RH_SIGNAL_VAR THEN REWRITE_TAC[IN_UNIV];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
      ASM_SMT_TAC[RH_SIGNAL_RENAME]];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC RH_SIGNAL_MAP_VAR THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RH_SIGNAL_MAP_RENAME]]);;

let RH_SIGNAL_MAP_SHIFT = prove
 (`!(r:A ring) (r':B ring) Ls Xs Ys z h p.
        ring_homomorphism(r,r') h /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        p IN ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))
        ==> rh_signal_map Ls h (rh_signal_shift r Ls z p) =
            rh_signal_shift r' Ls (\y. rh_signal_map Ls h (z y))
                            (rh_signal_map Ls h p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `Ls:idx->bool` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_signal_map; RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[rh_signal_shift; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_SIGNAL_MAP_APPLY; RH_SIGNAL_SHIFT_APPLY] THEN
  SUBGOAL_THEN
   `(p:idx->(idx->num)->A) l IN ring_carrier (poly_ring r (ixsum Xs Ys))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(p:idx->(idx->num)->A) IN
                 ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))` THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN Ys
        ==> rh_signal_map Ls (h:A->B) ((z:idx->idx->(idx->num)->A) y) IN
            ring_carrier (rh_signal_ring r' Ls Xs)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN ixsum Xs Ys
         ==> rh_signal_shift_var (r:A ring) Ls z i l IN
             ring_carrier (poly_ring r (:idx))) /\
    (!i. i IN ixsum Xs Ys
         ==> rh_signal_shift_var (r':B ring) Ls
               (\y. rh_signal_map Ls (h:A->B) (z y)) i l IN
             ring_carrier (poly_ring r' (:idx)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_BOSE_POLY_CARRIER_UNIV THEN
    EXISTS_TAC `ixsum Xs Ys` THEN ASM_SMT_TAC[RH_BOSE_SB_SHIFT_VAR_POLY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ixsum Xs Ys`; `poly_ring (r':B ring) (:idx)`;
    `(\q:(idx->num)->A. (h:A->B) o q) o
     poly_extend (r,poly_ring r (:idx)) (poly_const r)
       (\i. rh_signal_shift_var (r:A ring) Ls z i l)`;
    `poly_extend (r',poly_ring r' (:idx)) (poly_const r')
       (\i. rh_signal_shift_var (r':B ring) Ls
              (\y. rh_signal_map Ls (h:A->B) (z y)) i l) o
     (\q:(idx->num)->A. (h:A->B) o q)`;
    `(p:idx->(idx->num)->A) l`] RH_BOSE_SB_HOM_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (:idx)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST;
      RING_HOMOMORPHISM_POLY_RINGS];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r':B ring) (ixsum Xs Ys)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS; RING_HOMOMORPHISM_POLY_EXTEND;
      RING_HOMOMORPHISM_POLY_CONST];
    ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST; RH_MV_MAP_CONST;
      RING_HOMOMORPHISM_IN_CARRIER];
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
                 POLY_COMPOSE_HOMOMORPHISM_VAR] THEN
    MP_TAC(SPEC_ALL RH_SIGNAL_MAP_SHIFT_VAR) THEN
    ASM_SMT_TAC[RH_SIGNAL_MAP_APPLY]]);;

let RH_SIGNAL_SUBST_SHIFT_VAR = prove
 (`!(r:A ring) Ls Xs Ys z p l.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        p IN ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys)) /\ l IN Ls
        ==> rh_mv_subst r (\i. rh_signal_shift_var r Ls z i l) (p l) =
            rh_signal_shift r Ls z p l`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_SIGNAL_SHIFT_APPLY] THEN
  MATCH_MP_TAC RH_BOSE_SB_SUBST_POLY THEN EXISTS_TAC `ixsum Xs Ys` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(p:idx->(idx->num)->A) IN
                 ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))` THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM];
    ASM_SMT_TAC[RH_BOSE_POLY_CARRIER_UNIV; RH_BOSE_SB_SHIFT_VAR_POLY]]);;

let RH_SIGNAL_HAS_SUBST_SHIFT_VAR = prove
 (`!(r:A ring) Ls Xs Ys z l.
        FINITE Xs /\ FINITE Ys /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> z y l monomial_1 = ring_0 r) /\
        l IN Ls
        ==> rh_mv_has_subst r (ixsum Xs Ys) (\i. rh_signal_shift_var r Ls z i l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_has_subst] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_SB_SHIFT_VAR_CONST_TERM; RING_POW_1; RING_0];
    ASM_SMT_TAC[FINITE_SUBSET; TR_BASIC_FINITE_IXSUM]]);;

(* ------------------------------------------------------------------------- *)
(* Shifts of weights.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_WEIGHT_SHIFT_APPLY = prove
 (`!(r:A ring) Ls z w l.
        l IN Ls
        ==> rh_bose_weight_shift r Ls z w l =
            rh_mv_subst r (\i. rh_signal_shift_var r Ls z i l) (w l)`,
  SIMP_TAC[rh_bose_weight_shift; RESTRICTION]);;

let RH_BOSE_WEIGHT_SHIFT_MUL = prove
 (`!(r:A ring) Ls Xs Ys z w w'.
        FINITE Xs /\ FINITE Ys /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> z y l monomial_1 = ring_0 r) /\
        w IN ring_carrier (rh_bose_weight_ring r Ls (ixsum Xs Ys)) /\
        w' IN ring_carrier (rh_bose_weight_ring r Ls (ixsum Xs Ys))
        ==> rh_bose_weight_shift r Ls z
              (ring_mul (rh_bose_weight_ring r Ls (ixsum Xs Ys)) w w') =
            ring_mul (rh_bose_weight_ring r Ls (ixsum Xs Ys))
              (rh_bose_weight_shift r Ls z w) (rh_bose_weight_shift r Ls z w')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `Ls:idx->bool` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_weight_shift; RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[RH_BOSE_WEIGHT_RING; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; rh_bose_weight_shift; RESTRICTION] THEN
  MATCH_MP_TAC RH_BOSE_MV_SUBST_MUL THEN EXISTS_TAC `ixsum Xs Ys` THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_SB_SHIFT_VAR_SUBST_OK THEN ASM_SMT_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[RH_BOSE_WEIGHT_RING; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[]]);;

let RH_BOSE_WEIGHT_SHIFT_RENAME = prove
 (`!(r:A ring) Ls Xs Ys z w.
        FINITE Xs /\ FINITE Ys /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> z y l monomial_1 = ring_0 r) /\
        w IN ring_carrier (rh_bose_weight_ring r Ls Xs)
        ==> rh_bose_weight_shift r Ls z (rh_bose_weight_rename r Ls ixinl w) =
            rh_bose_weight_rename r Ls ixinl w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `Ls:idx->bool` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_weight_shift; RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[rh_bose_weight_rename; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[rh_bose_weight_shift; rh_bose_weight_rename; RESTRICTION] THEN
  MATCH_MP_TAC RH_SERIES_BLOCKS_SUBST_RENAME_OF_EQ THEN
  MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `ixsum Xs Ys`] THEN
  ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_SIGNAL_HAS_SUBST_SHIFT_VAR THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL RH_BOSE_SB_SHIFT_VAR_SUBST_OK) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE; RH_SIGNAL_VAR_APPLY];
    UNDISCH_TAC `(w:idx->(idx->num)->A) IN
                 ring_carrier (rh_bose_weight_ring r Ls Xs)` THEN
    ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM]]);;

let RH_BOSE_SB_NEG_SHIFT_POLY = prove
 (`!(r:A ring) Ls Xs Ys z l q.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        l IN Ls /\ q IN ring_carrier (poly_ring r (ixsum Xs Ys))
        ==> rh_mv_subst r
              (\i. rh_signal_shift_var r Ls
                     (\y. ring_neg (rh_signal_ring r Ls Xs) (z y)) i l)
              (rh_mv_subst r (\i. rh_signal_shift_var r Ls z i l) q) = q`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z' = \y. ring_neg (rh_signal_ring r Ls Xs)
                         ((z:idx->idx->(idx->num)->A) y)` THEN
  SUBGOAL_THEN
   `!y. y IN Ys ==> (z':idx->idx->(idx->num)->A) y IN
                    ring_carrier (rh_signal_ring r Ls Xs)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!zz:idx->idx->(idx->num)->A.
      (!y. y IN Ys ==> zz y IN ring_carrier (rh_signal_ring r Ls Xs))
      ==> (!i. i IN ixsum Xs Ys
               ==> rh_signal_shift_var r Ls zz i l IN
                   ring_carrier (poly_ring r (ixsum Xs Ys))) /\
          (!i. i IN ixsum Xs Ys
               ==> rh_signal_shift_var r Ls zz i l IN
                   ring_carrier (poly_ring r (:idx))) /\
          (!p. p IN ring_carrier (poly_ring r (ixsum Xs Ys))
               ==> rh_mv_subst r (\i. rh_signal_shift_var r Ls zz i l) p =
                   poly_extend (r,poly_ring r (:idx)) (poly_const r)
                     (\i. rh_signal_shift_var r Ls zz i l) p)`
  (fun th -> MP_TAC(SPEC `z:idx->idx->(idx->num)->A` th) THEN
             MP_TAC(SPEC `z':idx->idx->(idx->num)->A` th))
  THENL
   [ASM_SMT_TAC[RH_BOSE_SB_SHIFT_VAR_POLY; RH_BOSE_POLY_CARRIER_UNIV;
      RH_BOSE_SB_SUBST_POLY];
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC)] THEN
  ASM_SIMP_TAC[RH_BOSE_POLY_EXTEND_IN] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ixsum Xs Ys`; `poly_ring (r:A ring) (:idx)`;
    `poly_extend (r,poly_ring r (:idx)) (poly_const r)
       (\i. rh_signal_shift_var (r:A ring) Ls z' i l) o
     poly_extend (r,poly_ring r (:idx)) (poly_const r)
       (\i. rh_signal_shift_var r Ls z i l)`;
    `I:((idx->num)->A)->((idx->num)->A)`; `q:(idx->num)->A`]
   RH_BOSE_SB_HOM_EQ) THEN
  REWRITE_TAC[o_THM; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[POLY_RING_HOMOMORPHISM_I; SUBSET_UNIV; POLY_EXTEND_CONST;
               RING_HOMOMORPHISM_POLY_CONST; POLY_EXTEND_VAR] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (ixsum Xs Ys)` THEN
    ASM_SIMP_TAC[RH_BOSE_SHIFT_COMPONENT; RING_HOMOMORPHISM_POLY_EXTEND;
                 RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE; RH_SIGNAL_VAR_APPLY;
                 POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST; POLY_VAR; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_mv_rename r ixinl ((z:idx->idx->(idx->num)->A) y l) IN
    ring_carrier (poly_ring r (ixsum Xs Ys)) /\
    rh_mv_rename r ixinl (z y l) IN ring_carrier (poly_ring r (:idx)) /\
    rh_mv_rename r ixinl (z' y l) = poly_neg r (rh_mv_rename r ixinl (z y l)) /\
    poly_extend (r,poly_ring r (:idx)) (poly_const r)
      (\i. rh_signal_shift_var r Ls z' i l) (rh_mv_rename r ixinl (z y l)) =
    rh_mv_rename r ixinl (z y l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `Xs:idx->bool`; `ixsum Xs Ys`; `ixinl:idx->idx`]
           RH_MV_RENAME_POLY_HOM) THEN
    REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(z:idx->idx->(idx->num)->A) y l IN ring_carrier (poly_ring r Xs)`
    ASSUME_TAC THENL [ASM_MESON_TAC[RH_SIGNAL_RING_APPLY]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`; `Ys:idx->bool`;
                   `z':idx->idx->(idx->num)->A`;
                   `(z:idx->idx->(idx->num)->A) y`] RH_SIGNAL_SHIFT_RENAME) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `l:idx`) THEN
    ASM_SIMP_TAC[RH_SIGNAL_SHIFT_APPLY; RH_SIGNAL_RENAME_APPLY] THEN
    DISCH_THEN(K ALL_TAC) THEN
    EXPAND_TAC "z'" THEN ASM_SIMP_TAC[RH_SIGNAL_RING; RESTRICTION] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RH_BOSE_POLY_CARRIER_UNIV;
                  RING_HOMOMORPHISM_NEG; POLY_RING_CLAUSES];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ONCE_DEPTH_CONV)
   [rh_signal_shift_var] THEN
  ASM_SIMP_TAC[TR_BASIC_IXCASE; RH_SIGNAL_RING; RESTRICTION;
               RH_SIGNAL_VAR_APPLY; RH_SIGNAL_RENAME_APPLY] THEN
  MP_TAC(INST [`z':idx->idx->(idx->num)->A`,`z:idx->idx->(idx->num)->A`]
              (SPEC_ALL RH_BOSE_SHIFT_COMPONENT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`poly_var (r:A ring) (ixinr y:idx)`;
    `rh_mv_rename (r:A ring) ixinl ((z:idx->idx->(idx->num)->A) y l)`] o
   MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  ASM_SIMP_TAC[POLY_VAR; TR_BASIC_IXINL_IN_IXSUM; CONJUNCT2 POLY_RING_CLAUSES;
               POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE; RH_SIGNAL_RING; RESTRICTION;
               RH_SIGNAL_VAR_APPLY; RH_SIGNAL_RENAME_APPLY] THEN
  SUBGOAL_THEN
   `poly_var (r:A ring) (ixinr y:idx) IN ring_carrier (poly_ring r (:idx))`
  ASSUME_TAC THENL [REWRITE_TAC[POLY_VAR; IN_UNIV]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG; RING_ADD_RZERO;
    POLY_RING_CLAUSES]);;

let RH_BOSE_WEIGHT_SHIFT_NEG_SHIFT = prove
 (`!(r:A ring) Ls Xs Ys z w.
        FINITE Xs /\ FINITE Ys /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> z y l monomial_1 = ring_0 r) /\
        w IN ring_carrier (rh_bose_weight_ring r Ls (ixsum Xs Ys))
        ==> rh_bose_weight_shift r Ls
              (\y. ring_neg (rh_signal_ring r Ls Xs) (z y))
              (rh_bose_weight_shift r Ls z w) = w`,
  REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `Ls:idx->bool`; `Xs:idx->bool`; `Ys:idx->bool`;
                  `z:idx->idx->(idx->num)->A`] RH_BOSE_SB_NEG_SHIFT_POLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `z' = \y. ring_neg (rh_signal_ring r Ls Xs)
                           ((z:idx->idx->(idx->num)->A) y)` THEN
    SUBGOAL_THEN
     `!y. y IN Ys ==> (z':idx->idx->(idx->num)->A) y IN
                      ring_carrier (rh_signal_ring r Ls Xs)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y l. y IN Ys /\ l IN Ls
            ==> (z':idx->idx->(idx->num)->A) y l monomial_1 = ring_0 r`
    ASSUME_TAC THENL
     [EXPAND_TAC "z'" THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RH_SIGNAL_RING; RESTRICTION; poly_neg; RING_NEG_0];
      ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `Ls:idx->bool` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[rh_bose_weight_shift; RESTRICTION_IN_EXTENSIONAL];
      UNDISCH_TAC `(w:idx->(idx->num)->A) IN
                   ring_carrier (rh_bose_weight_ring r Ls (ixsum Xs Ys))` THEN
      SIMP_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM; IN];
      ALL_TAC] THEN
    X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[rh_bose_weight_shift; RESTRICTION] THEN
  SUBGOAL_THEN `FINITE (ixsum Xs Ys)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(w:idx->(idx->num)->A) l IN ring_carrier (powser_ring r (ixsum Xs Ys))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(w:idx->(idx->num)->A) IN
                   ring_carrier (rh_bose_weight_ring r Ls (ixsum Xs Ys))` THEN
      ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!zz:idx->idx->(idx->num)->A.
        (!y. y IN Ys ==> zz y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> zz y l monomial_1 = ring_0 r)
        ==> !i. i IN ixsum Xs Ys
                ==> rh_signal_shift_var r Ls zz i l IN
                    ring_carrier (powser_ring r (ixsum Xs Ys)) /\
                    rh_signal_shift_var r Ls zz i l IN
                    ring_carrier (powser_ring r (:idx)) /\
                    ring_pow r (rh_signal_shift_var r Ls zz i l monomial_1)
                      ((\x:idx. 1) i) = ring_0 r`
    MP_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_SB_SHIFT_VAR_POLY; POLY_IN_POWSER_RING;
       RH_BOSE_POLY_CARRIER_UNIV; RH_BOSE_SB_SHIFT_VAR_CONST_TERM; RING_POW_1; RING_0];
      DISCH_THEN(fun th ->
        MP_TAC(SPEC `z:idx->idx->(idx->num)->A` th) THEN
        MP_TAC(SPEC `z':idx->idx->(idx->num)->A` th)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC] THEN
  ABBREV_TAC `f = (w:idx->(idx->num)->A) l` THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:idx->num` THEN
    ASM_CASES_TAC `FINITE(monomial_vars(m:idx->num))` THENL
     [ALL_TAC;
      SUBGOAL_THEN `ring_powerseries r (f:(idx->num)->A)` ASSUME_TAC THENL
       [UNDISCH_TAC `(f:(idx->num)->A) IN ring_carrier (powser_ring r (ixsum Xs Ys))` THEN
        SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `\i. rh_signal_shift_var (r:A ring) Ls z i l`;
                     `f:(idx->num)->A`] RH_BOSE_MV_SUBST_IN) THEN
      ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `\i. rh_signal_shift_var (r:A ring) Ls z' i l`;
                     `rh_mv_subst r (\i. rh_signal_shift_var (r:A ring) Ls z i l) f`]
                    RH_BOSE_MV_SUBST_IN) THEN
      ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
        INFINITE] THEN
      ASM_SMT_TAC[ring_powerseries; INFINITE]] THEN
  ABBREV_TAC `D = monomial_deg(m:idx->num)` THEN
    ABBREV_TAC `KKb = nsum (ixsum Xs Ys) (\x:idx. (\x:idx. 1) x + D)` THEN
    ABBREV_TAC `KKa = nsum (ixsum Xs Ys) (\x:idx. (\x:idx. 1) x + KKb) + D` THEN
    ABBREV_TAC `fT = \n:idx->num. if monomial_deg n <= KKa then (f:(idx->num)->A) n
                                   else ring_0 (r:A ring)` THEN
    SUBGOAL_THEN `(fT:(idx->num)->A) IN ring_carrier (poly_ring r (ixsum Xs Ys))`
    ASSUME_TAC THENL
     [EXPAND_TAC "fT" THEN ASM_SIMP_TAC[RH_BOSE_MV_SUBST_TRUNC_IN]; ALL_TAC] THEN
  (TRANS_TAC EQ_TRANS `rh_mv_subst r (\i. rh_signal_shift_var (r:A ring) Ls z' i l)
     (rh_mv_subst r (\i. rh_signal_shift_var r Ls z i l) fT) m` THEN
    CONJ_TAC) THENL
   [MATCH_MP_TAC RH_BOSE_MV_SUBST_TRUNC_EQ THEN
    MAP_EVERY EXISTS_TAC [`ixsum Xs Ys`; `\x:idx. 1`; `D:num`; `KKb:num`] THEN
    ASM_SIMP_TAC[LE_REFL] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_SB_SUBST_IN_VARS];
      ASM_SMT_TAC[RH_BOSE_SB_SUBST_IN_VARS; POLY_IN_POWSER_RING];
      X_GEN_TAC `n:idx->num` THEN STRIP_TAC THEN
      MATCH_MP_TAC RH_BOSE_MV_SUBST_TRUNC_EQ THEN
      MAP_EVERY EXISTS_TAC [`ixsum Xs Ys`; `\x:idx. 1`; `KKb:num`; `KKa:num`] THEN
      ASM_SMT_TAC[POLY_IN_POWSER_RING]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;
