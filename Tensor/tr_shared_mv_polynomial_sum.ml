(* ========================================================================= *)
(* Splitting the variables of a polynomial into two blocks: a polynomial in  *)
(* the variables S+T is a polynomial in S whose coefficients are             *)
(* polynomials in T (tr_mv_polynomial_sum_alg_equiv), with renaming of       *)
(* variables (tr_mv_polynomial_rename) and the images of the variables and   *)
(* of renamings under the splitting.                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials as in Tensor/tr_shared_mv_polynomial_coefficient.ml. The    *)
(*   polynomials in all the variables of the type S are poly_ring r (:S); a  *)
(*   polynomial in S whose coefficients are polynomials in T is an element   *)
(*   of poly_ring (poly_ring r (:T)) (:S), a function                        *)
(*   (S->num)->(T->num)->A. The variables of the two blocks together are     *)
(*   the sum type S+T.                                                       *)
(* - The constants: tr_sum_elim f g (f on INL, g on INR; also the join of    *)
(*   two multi-indices), tr_sum_swap (the exchange of INL and INR),          *)
(*   tr_mv_polynomial_rename r f p (the substitution of poly_var r (f i)     *)
(*   for the variable i, with poly_extend),                                  *)
(*   tr_mv_polynomial_sum_alg_equiv p, the function of a and b with value    *)
(*   p (tr_sum_elim a b), and its inverse                                    *)
(*   tr_mv_polynomial_sum_alg_equiv_symm. That the maps are ring             *)
(*   isomorphisms of the polynomial rings is                                 *)
(*   TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_ISOMORPHISMS.                            *)
(* - The change of coefficients by f is f o p (as in                         *)
(*   Tensor/tr_shared_mv_polynomial_coefficient.ml).                         *)
(* - The images of the variables: TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_X_INL and   *)
(*   _X_INR. For the renaming: TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM,         *)
(*   _RENAME_VAR, _RENAME_CONST and TR_MV_POLYNOMIAL_RENAME_INJ_APPLY (the   *)
(*   coefficients of a renaming by an injective map).                        *)
(* Priority: num, multi-indices are natural numbers.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 43 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_shared_mv_polynomial_coeffs_subring.ml";;
needs "Tensor/tr_shared_mv_polynomial_norm.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* tr_sum_elim and tr_sum_swap.                                              *)
(* ------------------------------------------------------------------------- *)

let tr_sum_elim = new_recursive_definition sum_RECURSION
 `(!(f:S->C) (g:T->C) x. tr_sum_elim f g (INL x) = f x) /\
  (!(f:S->C) (g:T->C) y. tr_sum_elim f g (INR y) = g y)`;;

let tr_sum_swap = new_recursive_definition sum_RECURSION
 `(!x:S. (tr_sum_swap (INL x):T+S) = INR x) /\
  (!y:T. (tr_sum_swap (INR y):T+S) = INL y)`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas on tr_sum_elim of multi-indices and on tr_sum_swap.      *)
(* ------------------------------------------------------------------------- *)

let TR_SUM_ELIM_EQ = prove
 (`!(a:S->C) (b:T->C) f.
        tr_sum_elim a b = f <=> (!x. a x = f (INL x)) /\ (!y. b y = f (INR y))`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; tr_sum_elim]);;

let TR_SUM_ELIM_COMPONENTS = prove
 (`!m:(S+T)->C. tr_sum_elim (\i. m (INL i)) (\j. m (INR j)) = m`,
  REWRITE_TAC[TR_SUM_ELIM_EQ]);;

let TR_SUM_ELIM_MONOMIAL_VARS = prove
 (`!(a:S->num) (b:T->num).
        monomial_vars (tr_sum_elim a b) =
        IMAGE INL (monomial_vars a) UNION IMAGE INR (monomial_vars b)`,
  REWRITE_TAC[EXTENSION; FORALL_SUM_THM; monomial_vars; IN_ELIM_THM;
              IN_UNION; IN_IMAGE; tr_sum_elim] THEN
  SMT_TAC[sum_DISTINCT; sum_INJECTIVE]);;

let TR_SUM_ELIM_MONOMIAL_FINITE = prove
 (`!(a:S->num) (b:T->num).
        FINITE(monomial_vars (tr_sum_elim a b)) <=>
        FINITE(monomial_vars a) /\ FINITE(monomial_vars b)`,
  REWRITE_TAC[TR_SUM_ELIM_MONOMIAL_VARS; FINITE_UNION] THEN
  SIMP_TAC[FINITE_IMAGE_INJ_EQ; sum_INJECTIVE]);;

let TR_SUM_ELIM_EXT_L = prove
 (`!(a:S->num).
        (\v:S+T. if v IN IMAGE INL (:S) then a (OUTL v) else 0) =
        tr_sum_elim a (\j:T. 0)`,
  GEN_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[TR_SUM_ELIM_EQ] THEN
  REWRITE_TAC[IN_IMAGE; IN_UNIV; OUTL; sum_INJECTIVE] THEN
  MESON_TAC[sum_DISTINCT]);;

let TR_SUM_ELIM_EXT_R = prove
 (`!(b:T->num).
        (\v:S+T. if v IN IMAGE INR (:T) then b (OUTR v) else 0) =
        tr_sum_elim (\i:S. 0) b`,
  GEN_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[TR_SUM_ELIM_EQ] THEN
  REWRITE_TAC[IN_IMAGE; IN_UNIV; OUTR; sum_INJECTIVE] THEN
  MESON_TAC[sum_DISTINCT]);;

let TR_SUM_ELIM_MONOMIAL_MUL = prove
 (`!(a:S->num) (b:T->num).
        monomial_mul (tr_sum_elim a (\j. 0)) (tr_sum_elim (\i. 0) b) =
        tr_sum_elim a b`,
  REWRITE_TAC[monomial_mul; FUN_EQ_THM; FORALL_SUM_THM; tr_sum_elim;
              ADD_CLAUSES]);;

let TR_SUM_ELIM_MONOMIAL_INL = prove
 (`!(a:S->num).
        monomial (IMAGE INL (:S)) (tr_sum_elim a (\j:T. 0)) <=>
        FINITE(monomial_vars a)`,
  GEN_TAC THEN REWRITE_TAC[monomial; TR_SUM_ELIM_MONOMIAL_FINITE] THEN
  REWRITE_TAC[TR_SUM_ELIM_MONOMIAL_VARS] THEN
  REWRITE_TAC[monomial_vars; EMPTY_GSPEC; IMAGE_CLAUSES; UNION_EMPTY] THEN
  REWRITE_TAC[GSYM monomial_vars] THEN
  SIMP_TAC[IMAGE_SUBSET; SUBSET_UNIV] THEN
  REWRITE_TAC[monomial_vars; FINITE_EMPTY]);;

let TR_SUM_ELIM_MONOMIAL_INR = prove
 (`!(b:T->num).
        monomial (IMAGE INR (:T)) (tr_sum_elim (\i:S. 0) b) <=>
        FINITE(monomial_vars b)`,
  GEN_TAC THEN REWRITE_TAC[monomial; TR_SUM_ELIM_MONOMIAL_FINITE] THEN
  REWRITE_TAC[TR_SUM_ELIM_MONOMIAL_VARS] THEN
  REWRITE_TAC[monomial_vars; EMPTY_GSPEC; IMAGE_CLAUSES; UNION_EMPTY] THEN
  REWRITE_TAC[GSYM monomial_vars] THEN
  SIMP_TAC[IMAGE_SUBSET; SUBSET_UNIV] THEN
  REWRITE_TAC[monomial_vars; FINITE_EMPTY]);;

let TR_SUM_DISTINCT_SYM = prove
 (`!(a:S) (b:T). ~((INR b:S+T) = INL a)`,
  MESON_TAC[sum_DISTINCT]);;

let TR_SUM_ELIM_EQ_MONOMIAL_1 = prove
 (`!(a:S->num) (b:T->num).
        tr_sum_elim a b = monomial_1 <=> a = monomial_1 /\ b = monomial_1`,
  REWRITE_TAC[TR_SUM_ELIM_EQ; monomial_1; FUN_EQ_THM]);;

let TR_SUM_ELIM_EQ_VAR_INL = prove
 (`!(a:S->num) (b:T->num) i.
        tr_sum_elim a b = monomial_var (INL i) <=>
        a = monomial_var i /\ b = monomial_1`,
  REWRITE_TAC[TR_SUM_ELIM_EQ; monomial_var; monomial_1; FUN_EQ_THM;
              sum_INJECTIVE; TR_SUM_DISTINCT_SYM]);;

let TR_SUM_ELIM_EQ_VAR_INR = prove
 (`!(a:S->num) (b:T->num) j.
        tr_sum_elim a b = monomial_var (INR j) <=>
        a = monomial_1 /\ b = monomial_var j`,
  REWRITE_TAC[TR_SUM_ELIM_EQ; monomial_var; monomial_1; FUN_EQ_THM;
              sum_INJECTIVE; sum_DISTINCT]);;

let TR_SUM_SWAP_INJ = prove
 (`!x y:S+T. tr_sum_swap x = tr_sum_swap y ==> x = y`,
  REWRITE_TAC[FORALL_SUM_THM; tr_sum_swap; sum_INJECTIVE; sum_DISTINCT;
              TR_SUM_DISTINCT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Renaming of variables (tr_mv_polynomial_rename). For an injective map     *)
(* the renaming is the reindexing isomorphism RING_ISOMORPHISMS_POLY_RINGS   *)
(* of Library/ringtheory.ml onto the image                                   *)
(* (TR_MV_POLYNOMIAL_RENAME_INJ_APPLY).                                      *)
(* ------------------------------------------------------------------------- *)

let tr_mv_polynomial_rename = new_definition
 `tr_mv_polynomial_rename (r:A ring) (f:V->W) (p:(V->num)->A) =
        poly_extend (r,poly_ring r (:W)) (poly_const r)
                    (\i. poly_var r (f i)) p`;;

let TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM = prove
 (`!(r:A ring) (f:V->W) (s:V->bool).
        ring_homomorphism (poly_ring r s,poly_ring r (:W))
                          (tr_mv_polynomial_rename r f)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_rename (r:A ring) (f:V->W) =
    poly_extend (r,poly_ring r (:W)) (poly_const r) (\i. poly_var r (f i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; tr_mv_polynomial_rename]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV]);;

let TR_MV_POLYNOMIAL_RENAME_VAR = prove
 (`!(r:A ring) (f:V->W) i.
        tr_mv_polynomial_rename r f (poly_var r i) = poly_var r (f i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_mv_polynomial_rename] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_VAR o lhand o snd) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV]);;

let TR_MV_POLYNOMIAL_RENAME_CONST = prove
 (`!(r:A ring) (f:V->W) c.
        c IN ring_carrier r
        ==> tr_mv_polynomial_rename r f (poly_const r c) =
            poly_const r c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_rename] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_CONST o lhand o snd) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST]);;

let TR_MV_POLYNOMIAL_HOM_POLY_RING_UNIV = prove
 (`!(R:B ring) (r:A ring) (t:W->bool) k.
        ring_homomorphism (R,poly_ring r t) k
        ==> ring_homomorphism (R,poly_ring r (:W)) k`,
  REWRITE_TAC[ring_homomorphism; POLY_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM; SUBSET_UNIV] THEN
  SMT_TAC[]);;

let TR_MV_POLYNOMIAL_PUSH_CONST = prove
 (`!(r:A ring) (f:V->W) a.
        (\m. if monomial_vars m SUBSET IMAGE f (:V)
             then poly_const r a (\v. m (f v)) else ring_0 r) =
        poly_const r a`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:W->num` THEN REWRITE_TAC[poly_const] THEN
  ASM_CASES_TAC `m:W->num = monomial_1` THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[monomial_1; monomial_vars; EMPTY_GSPEC; EMPTY_SUBSET];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~(m:W->num = monomial_1)` THEN
    UNDISCH_TAC `(\v. (m:W->num) (f(v:V))) = monomial_1` THEN
    UNDISCH_TAC `monomial_vars (m:W->num) SUBSET IMAGE (f:V->W) (:V)` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_IMAGE; IN_UNIV;
                monomial_1; FUN_EQ_THM] THEN
    MESON_TAC[]]);;

let TR_MV_POLYNOMIAL_PUSH_VAR = prove
 (`!(r:A ring) (f:V->W) i.
        (!x y. f x = f y ==> x = y)
        ==> (\m. if monomial_vars m SUBSET IMAGE f (:V)
                 then poly_var r i (\v. m (f v)) else ring_0 r) =
            poly_var r (f i)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:W->num` THEN REWRITE_TAC[poly_var] THEN
  ASM_CASES_TAC `m:W->num = monomial_var((f:V->W) i)` THENL
   [ASM_REWRITE_TAC[MONOMIAL_VARS_VAR; SING_SUBSET; IN_IMAGE; IN_UNIV] THEN
    ASM_SMT_TAC[monomial_var];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~(m:W->num = monomial_var((f:V->W) i))` THEN
    UNDISCH_TAC `(\v. (m:W->num) (f(v:V))) = monomial_var i` THEN
    UNDISCH_TAC `monomial_vars (m:W->num) SUBSET IMAGE (f:V->W) (:V)` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_IMAGE; IN_UNIV;
                monomial_var; FUN_EQ_THM] THEN
    ASM_SMT_TAC[]]);;

let TR_MV_POLYNOMIAL_RENAME_INJ_APPLY = prove
 (`!(r:A ring) (f:V->W) (p:(V->num)->A) n.
        (!x y. f x = f y ==> x = y) /\ p IN ring_carrier(poly_ring r (:V))
        ==> tr_mv_polynomial_rename r f p n =
            if !w. ~(w IN IMAGE f (:V)) ==> n w = 0
            then p (\v. n (f v)) else ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `(:V)`; `IMAGE (f:V->W) (:V)`;
                 `I:A->A`; `I:A->A`; `f:V->W`; `\w:W. @v:V. f v = w`]
                RING_ISOMORPHISMS_POLY_RINGS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISMS_I; IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNIV; I_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP TR_MV_POLYNOMIAL_HOM_POLY_RING_UNIV) THEN
  REWRITE_TAC[tr_mv_polynomial_rename] THEN
  FIRST_ASSUM(fun th ->
    let k = rand(concl th) in
    MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:W)`; `(:V)`;
                   `poly_const (r:A ring):A->(W->num)->A`;
                   `\i:V. poly_var (r:A ring) ((f:V->W) i)`; k;
                   `p:(V->num)->A`] POLY_EXTEND_UNIQUE)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_PUSH_CONST;
               MATCH_MP TR_MV_POLYNOMIAL_PUSH_VAR
                 (ASSUME `!x y. (f:V->W) x = f y ==> x = y`)] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Splitting the variables (tr_mv_polynomial_sum_alg_equiv): it agrees on    *)
(* the polynomials with the composite of RING_ISOMORPHISMS_POLY_POLY_RING    *)
(* (blocks INL and INR of S+T) and RING_ISOMORPHISMS_POLY_RINGS (reindexing  *)
(* both levels), so it is a ring isomorphism.                                *)
(* ------------------------------------------------------------------------- *)

let tr_mv_polynomial_sum_alg_equiv = new_definition
 `tr_mv_polynomial_sum_alg_equiv (p:((S+T)->num)->A) =
        \a b. p (tr_sum_elim a b)`;;

let tr_mv_polynomial_sum_alg_equiv_symm = new_definition
 `tr_mv_polynomial_sum_alg_equiv_symm (q:(S->num)->(T->num)->A) =
        \m:(S+T)->num. q (\i. m (INL i)) (\j. m (INR j))`;;

let TR_MV_POLYNOMIAL_SUM_ISO_EXISTS = prove
 (`!r:A ring.
     ?f g. ring_isomorphisms
             (poly_ring r (:S+T),poly_ring (poly_ring r (:T)) (:S)) (f,g) /\
           !p. p IN ring_carrier(poly_ring r (:S+T))
               ==> f p = tr_mv_polynomial_sum_alg_equiv p`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `IMAGE (INR:T->S+T) (:T)`;
                 `IMAGE (INL:S->S+T) (:S)`] RING_ISOMORPHISMS_POLY_POLY_RING) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_UNIV;
                NOT_IN_EMPTY] THEN MESON_TAC[sum_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (INR:T->S+T) (:T) UNION IMAGE (INL:S->S+T) (:S) = (:S+T)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_UNIV; FORALL_SUM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o ONCE_REWRITE_RULE[RING_ISOMORPHISMS_SYM]) THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `IMAGE (INR:T->S+T) (:T)`; `(:T)`;
                 `I:A->A`; `I:A->A`; `OUTR:S+T->T`; `INR:T->S+T`]
                RING_ISOMORPHISMS_POLY_RINGS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISMS_I; OUTR; IN_IMAGE];
    DISCH_TAC] THEN
  FIRST_ASSUM(fun th ->
    let fi,gi = dest_pair(rand(concl th)) in
    MP_TAC(ISPECL [`poly_ring (r:A ring) (IMAGE (INR:T->S+T) (:T))`;
                   `poly_ring (r:A ring) (:T)`; `IMAGE (INL:S->S+T) (:S)`;
                   `(:S)`; fi; gi; `OUTL:S+T->S`; `INL:S->S+T`]
                  RING_ISOMORPHISMS_POLY_RINGS)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[OUTL; IN_IMAGE];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(fun outer -> FIRST_X_ASSUM(fun inner -> FIRST_X_ASSUM(fun b ->
    MP_TAC(MATCH_MP RING_ISOMORPHISMS_COMPOSE (CONJ b outer))))) THEN
  DISCH_THEN(fun th ->
    let f,g = dest_pair(rand(concl th)) in
    MAP_EVERY EXISTS_TAC [f; g] THEN REWRITE_TAC[th]) THEN
  X_GEN_TAC `p:((S+T)->num)->A` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; FUN_EQ_THM; tr_mv_polynomial_sum_alg_equiv;
              SUBSET_UNIV; I_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:S->num`; `b:T->num`] THEN
  REWRITE_TAC[TR_SUM_ELIM_EXT_L; TR_SUM_ELIM_EXT_R; TR_SUM_ELIM_MONOMIAL_MUL;
              TR_SUM_ELIM_MONOMIAL_INL; TR_SUM_ELIM_MONOMIAL_INR] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `(p:((S+T)->num)->A) IN ring_carrier (poly_ring r (:S+T))` THEN
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; MONOMIAL] THEN
  ASM_SMT_TAC[TR_SUM_ELIM_MONOMIAL_FINITE]);;

let TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_ISOMORPHISMS = prove
 (`!r:A ring.
        ring_isomorphisms
          (poly_ring r (:S+T),poly_ring (poly_ring r (:T)) (:S))
          (tr_mv_polynomial_sum_alg_equiv,tr_mv_polynomial_sum_alg_equiv_symm)`,
  GEN_TAC THEN
  X_CHOOSE_THEN `f:(((S+T)->num)->A)->(S->num)->(T->num)->A`
   (X_CHOOSE_THEN `g:((S->num)->(T->num)->A)->((S+T)->num)->A`
     STRIP_ASSUME_TAC) (SPEC_ALL TR_MV_POLYNOMIAL_SUM_ISO_EXISTS) THEN
  SUBGOAL_THEN
   `(!p:((S+T)->num)->A.
       tr_mv_polynomial_sum_alg_equiv_symm
         (tr_mv_polynomial_sum_alg_equiv p) = p) /\
    (!q:(S->num)->(T->num)->A.
       tr_mv_polynomial_sum_alg_equiv
         (tr_mv_polynomial_sum_alg_equiv_symm q) = q)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[tr_mv_polynomial_sum_alg_equiv;
                tr_mv_polynomial_sum_alg_equiv_symm] THEN
    REWRITE_TAC[TR_SUM_ELIM_COMPONENTS; tr_sum_elim; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[RING_ISOMORPHISMS] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `f:(((S+T)->num)->A)->(S->num)->(T->num)->A` THEN
    ASM_SMT_TAC[RING_ISOMORPHISMS];
    ASM_SMT_TAC[RING_ISOMORPHISMS]]);;

(* ------------------------------------------------------------------------- *)
(* The splitting: the images of the variables and of renamings.              *)
(* ------------------------------------------------------------------------- *)

let TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_CONST = prove
 (`!(r:A ring) c.
        tr_mv_polynomial_sum_alg_equiv (poly_const r c:((S+T)->num)->A) =
        poly_const (poly_ring r (:T)) (poly_const r c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_mv_polynomial_sum_alg_equiv] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `a:S->num` THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `b:T->num` THEN
  REWRITE_TAC[poly_const; TR_SUM_ELIM_EQ_MONOMIAL_1; POLY_RING; poly_0] THEN
  ASM_CASES_TAC `a:S->num = monomial_1` THEN ASM_REWRITE_TAC[COND_ID]);;

let TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_X_INL = prove
 (`!(r:A ring) (i:S).
        tr_mv_polynomial_sum_alg_equiv (poly_var r (INL i:S+T)) =
        poly_var (poly_ring r (:T)) i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_mv_polynomial_sum_alg_equiv] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `a:S->num` THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `b:T->num` THEN
  REWRITE_TAC[poly_var; TR_SUM_ELIM_EQ_VAR_INL; POLY_RING; poly_1; poly_0;
              poly_const] THEN
  ASM_CASES_TAC `a:S->num = monomial_var i` THEN ASM_REWRITE_TAC[COND_ID]);;

let TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_X_INR = prove
 (`!(r:A ring) (j:T).
        tr_mv_polynomial_sum_alg_equiv (poly_var r (INR j:S+T)) =
        poly_const (poly_ring r (:T)) (poly_var r j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_mv_polynomial_sum_alg_equiv] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `a:S->num` THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `b:T->num` THEN
  REWRITE_TAC[poly_var; TR_SUM_ELIM_EQ_VAR_INR; POLY_RING; poly_0;
              poly_const] THEN
  ASM_CASES_TAC `a:S->num = monomial_1` THEN ASM_REWRITE_TAC[COND_ID]);;

let TR_MV_POLYNOMIAL_EVAL2_HOM_SUM_ALG_EQUIV = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (x:S->B) (y:T->B) p.
        ring_homomorphism(r,r') f /\
        (!i. x i IN ring_carrier r') /\ (!j. y j IN ring_carrier r') /\
        p IN ring_carrier(poly_ring r (:S+T))
        ==> poly_extend (poly_ring r (:T),r') (poly_extend (r,r') f y) x
                        (tr_mv_polynomial_sum_alg_equiv p) =
            poly_extend (r,r') f (tr_sum_elim x y) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring r (:T),r')
                      (poly_extend ((r:A ring),(r':B ring)) f (y:T->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `(:S+T)`;
    `poly_extend (poly_ring r (:T),r')
       (poly_extend ((r:A ring),(r':B ring)) f (y:T->B)) (x:S->B) o
     tr_mv_polynomial_sum_alg_equiv`;
    `poly_extend ((r:A ring),(r':B ring)) f (tr_sum_elim (x:S->B) (y:T->B))`]
   POLY_RING_HOMOMORPHISM_UNIQUE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (poly_ring (r:A ring) (:T)) (:S)` THEN
      CONJ_TAC THENL
       [SMT_TAC[ring_isomorphisms;
                  TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_ISOMORPHISMS];
        MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[FORALL_SUM_THM; tr_sum_elim];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      REWRITE_TAC[TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_CONST] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_CONST o lhand o snd) THEN
      ASM_SIMP_TAC[POLY_CONST; SUBSET_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST];
      REWRITE_TAC[FORALL_SUM_THM; IN_UNIV] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:S` THEN
        REWRITE_TAC[TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_X_INL] THEN
        ASM_SIMP_TAC[POLY_EXTEND_VAR; tr_sum_elim];
        X_GEN_TAC `j:T` THEN
        REWRITE_TAC[TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_X_INR] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_CONST o lhand o snd) THEN
        ASM_SIMP_TAC[POLY_VAR_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[POLY_EXTEND_VAR; tr_sum_elim]]];
    DISCH_THEN(MP_TAC o SPEC `p:((S+T)->num)->A`) THEN
    ASM_REWRITE_TAC[o_THM]]);;

let TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_RENAME_INR = prove
 (`!(r:A ring) (p:(T->num)->A).
        p IN ring_carrier(poly_ring r (:T))
        ==> tr_mv_polynomial_sum_alg_equiv
              (tr_mv_polynomial_rename r (INR:T->S+T) p) =
            poly_const (poly_ring r (:T)) p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_sum_alg_equiv] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `a:S->num` THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `b:T->num` THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_RENAME_INJ_APPLY o
    lhand o snd) THEN
  ASM_REWRITE_TAC[sum_INJECTIVE] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[poly_const; POLY_RING; poly_0] THEN
  SUBGOAL_THEN
   `(!w. ~(w IN IMAGE (INR:T->S+T) (:T))
         ==> tr_sum_elim (a:S->num) (b:T->num) w = 0) <=>
    a = monomial_1`
  SUBST1_TAC THENL
   [REWRITE_TAC[FORALL_SUM_THM; IN_IMAGE; IN_UNIV; sum_INJECTIVE;
                sum_DISTINCT; tr_sum_elim; monomial_1; FUN_EQ_THM] THEN
    MESON_TAC[];
    ASM_CASES_TAC `a:S->num = monomial_1` THEN
    ASM_REWRITE_TAC[tr_sum_elim; ETA_AX; COND_ID]]);;
